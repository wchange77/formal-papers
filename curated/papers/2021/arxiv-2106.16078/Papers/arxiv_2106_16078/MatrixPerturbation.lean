module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Xing, Benjamin Gravell, Xingkang He,
   Karl Henrik Johansson, Tyler Summers, "Identification of Linear Systems with Multiplicative
   Noise from Multiple Trajectory Data", arXiv:2106.16078 (v1),
   https://arxiv.org/abs/2106.16078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import PaperLib.Analysis.Approximation.SoftplusNetwork.Covering
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Matrix Perturbation, Covering Numbers, Union Bounds, and Least-Squares Error Bounds

This module formalizes the matrix-analytic, metric-entropy, probabilistic union-bound, and
least-squares perturbation inequalities from Section 3.3 and Appendices E, F, and G of Yu Xing,
Benjamin Gravell, Xingkang He, Karl Henrik Johansson, and Tyler Summers, *Identification of Linear
Systems with Multiplicative Noise from Multiple Trajectory Data* (`arXiv:2106.16078v1`):

1. **Euclidean operator norm, Kronecker products, Frobenius/zero-row bounds, and inverse
   perturbation**: submultiplicativity, transpose and Gram norm identities, the Kronecker product
   spectral norm identity `‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖`, Frobenius domination
   `‖A‖ ≤ √(∑ i, ∑ j, (A i j) ^ 2)`, zero-row padding invariance (`l2_opNorm_submatrix_zero_rows`
   and `l2_opNorm_fromRows_zero`), positivity of `Matrix.lambdaMin` on positive-definite matrices,
   exact inverse spectral-norm formulas `‖A⁻¹‖ = (A.lambdaMin)⁻¹` (positive definite) and
   `‖A⁻¹‖ = 1 / √((A * Aᵀ).lambdaMin)` (general invertible), resolvent/inverse difference
   identities, and Weyl perturbation stability for `lambdaMin` and `‖Mhat⁻¹‖`.
2. **Variational quadratic-form $\gamma$-net bounds on the Euclidean unit sphere**:
   Cauchy–Schwarz, quadratic-form Lipschitz control, spectral-norm attainment on
   `Metric.sphere 0 1`, and $\gamma$-net bounds for `‖A‖` and `A.lambdaMin`.
3. **Least-squares estimation error decompositions and deterministic perturbation bounds**:
   exact two-term and three-term error decompositions for `Yhat * Zhatᵀ * (Zhat * Zhatᵀ)⁻¹ - Θ`
   when `Y = Θ * Z`, cross-Gram and auto-Gram perturbation bounds, and master least-squares error
   bounds in terms of Gram perturbations and factor perturbations.
4. **Finite-sum and nonnegative-product probability union bounds**:
   weighted and uniform union bounds for finite sums of real random variables and two-term product
   union bounds for nonnegative random variables.
5. **Covering numbers of the Euclidean unit sphere and closed ball**:
   the volumetric upper bound `Metric.coveringNumber γ (Metric.sphere 0 1) ≤ ⌊(2 / γ + 1)^d⌋`,
   existence of an explicit finite internal $\gamma$-net on `Metric.sphere 0 1` of cardinality at
   most `(2 / γ + 1) ^ Fintype.card d`, the 1D counterexample at `d = Fin 1` to the lower bound
   `(1 / γ) ^ d` on the unit sphere for `0 < γ < 1 / 2`, and the repaired volumetric lower bound
   `(1 / γ) ^ Fintype.card d ≤ N.card` for finite $\gamma$-coverings of the unit closed ball.

## Main declarations

* `Papers.arxiv_2106_16078.l2_opNorm_mul_le`,
  `Papers.arxiv_2106_16078.l2_opNorm_transpose`,
  `Papers.arxiv_2106_16078.l2_opNorm_mul_transpose_self`,
  `Papers.arxiv_2106_16078.l2_opNorm_transpose_mul_self`,
  `Papers.arxiv_2106_16078.l2_opNorm_kronecker`,
  `Papers.arxiv_2106_16078.l2_opNorm_le_frobenius`,
  `Papers.arxiv_2106_16078.l2_opNorm_submatrix_zero_rows`,
  `Papers.arxiv_2106_16078.l2_opNorm_fromRows_zero`,
  `Papers.arxiv_2106_16078.isSymm_mul_transpose_self`,
  `Papers.arxiv_2106_16078.posSemidef_mul_transpose_self`,
  `Papers.arxiv_2106_16078.inv_sub_inv_of_isUnit`,
  `Papers.arxiv_2106_16078.l2_opNorm_inv_sub_inv_le`,
  `Papers.arxiv_2106_16078.l2_opNorm_inv_sub_add_inv_le`,
  `Papers.arxiv_2106_16078.posDef_lambdaMin_pos`,
  `Papers.arxiv_2106_16078.isSymm_posDef_of_lambdaMin_pos`,
  `Papers.arxiv_2106_16078.l2_opNorm_inv_eq_inv_lambdaMin`,
  `Papers.arxiv_2106_16078.l2_opNorm_inv_eq_one_div_lambdaMin`,
  `Papers.arxiv_2106_16078.l2_opNorm_inv_eq_one_div_sqrt_lambdaMin`,
  `Papers.arxiv_2106_16078.lambdaMin_sub_norm_sub_le`,
  `Papers.arxiv_2106_16078.lambdaMin_pos_of_norm_sub_lt_lambdaMin`,
  `Papers.arxiv_2106_16078.posDef_of_norm_sub_lt_lambdaMin`,
  `Papers.arxiv_2106_16078.isUnit_of_norm_sub_lt_lambdaMin`,
  `Papers.arxiv_2106_16078.l2_opNorm_inv_le_of_norm_sub_lt_lambdaMin`.
* `Papers.arxiv_2106_16078.abs_inner_toEuclideanLin_le`,
  `Papers.arxiv_2106_16078.abs_inner_mulVec_self_le`,
  `Papers.arxiv_2106_16078.abs_inner_mulVec_self_sub_le`,
  `Papers.arxiv_2106_16078.exists_mem_unitSphere_abs_inner_eq_l2_opNorm`,
  `Papers.arxiv_2106_16078.l2_opNorm_le_of_unitSphere_net`,
  `Papers.arxiv_2106_16078.exists_mem_unitSphere_net_ge_of_le_l2_opNorm`,
  `Papers.arxiv_2106_16078.lambdaMin_ge_of_unitSphere_net`.
* `Papers.arxiv_2106_16078.leastSquares_error_decomp_inv`,
  `Papers.arxiv_2106_16078.leastSquares_error_three_term_decomp`,
  `Papers.arxiv_2106_16078.leastSquares_error_norm_le_of_gram_bound`,
  `Papers.arxiv_2106_16078.l2_opNorm_mul_transpose_sub_le`,
  `Papers.arxiv_2106_16078.l2_opNorm_self_mul_transpose_sub_le`,
  `Papers.arxiv_2106_16078.leastSquares_error_norm_le_of_factor_bound`.
* `Papers.arxiv_2106_16078.measureReal_sum_ge_le`,
  `Papers.arxiv_2106_16078.measureReal_sum_gt_le`,
  `Papers.arxiv_2106_16078.measureReal_sum_ge_le_div_card`,
  `Papers.arxiv_2106_16078.measureReal_mul_ge_le`,
  `Papers.arxiv_2106_16078.measureReal_mul_ge_le_sqrt`.
* `Papers.arxiv_2106_16078.coveringNumber_unitSphere_le`,
  `Papers.arxiv_2106_16078.exists_finset_unitSphere_net`,
  `Papers.arxiv_2106_16078.unitSphere_coveringNumber_lower_bound_counterexample_fin_one`,
  `Papers.arxiv_2106_16078.closedBall_finset_cover_card_ge`.

## Source correspondence

* Appendix E (`arxiv.tex`, lines 1845–1905):
  - Submultiplicativity (line 1850), Kronecker product spectral norm (line 1856), inverse spectral
    norm `\label{eq:inverse_of_spectral_norm}` (line 1862), inverse difference
    `\label{eq:difference_of_matrix_inverses}` (line 1868), and inverse perturbation bound
    `\label{eq:matrix_inverse_perturbation_bound}` (line 1877).
  - Sum union bound `\label{eq:prob_addition_bound}` (line 1886) and product union bound
    `\label{eq:prob_times_bound}` (line 1892).
  - Covering numbers of the Euclidean unit sphere `\label{eq:covering_number_sphere}` (Lemma 2,
    lines 1897–1905).
* Appendices D, F, and G (`arxiv.tex`, lines 1760–2793):
  - Frobenius domination and zero-row padding invariance (lines 2008–2023, 2785–2810).
  - Cross-Gram perturbation (Lemma 5 `\label{lem:deltaYZ}`, lines 2060–2089), auto-Gram
    perturbation and $\gamma$-net spectral bounds `\label{eq:ZZhat_bound_net}`,
    `\label{eq:sigma_min_Zhat_quadform_bound}` (Lemma 6 `\label{lem:deltaZZ}`, lines 2137–2516),
    and least-squares error decompositions (lines 1958–1966, 2578–2643, 2728–2775).

## Formalization Notes

* In Lemma 2 (`\label{eq:covering_number_sphere}`, line 1900 of `arXiv:2106.16078v1`), the upper
  bound $M_\gamma \le (2/\gamma + 1)^n$ on the covering number of the unit sphere
  $\mathcal{S}_{n-1} \subset \mathbb{R}^n$ holds for all $n \ge 1$ and $\gamma > 0$ (and is the
  only direction used in the paper's proofs of Lemma 6 and Lemma 9), whereas the stated lower
  bound $(1/\gamma)^n \le M_\gamma$ does not hold on $\mathcal{S}_{n-1}$ at $n = 1$: since
  $\mathcal{S}_0 = \{-1, 1\}$ consists of $2$ points, $M_\gamma(\mathcal{S}_0) \le 2 < 1/\gamma$
  for every $\gamma \in (0, 1/2)$
  (`unitSphere_coveringNumber_lower_bound_counterexample_fin_one`). The volumetric lower bound
  $(1/\gamma)^n \le |N|$ holds for any finite $\gamma$-covering $N$ of the unit closed ball in
  $\mathbb{R}^n$ (`closedBall_finset_cover_card_ge`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2106_16078

/-! ### 1. Euclidean Operator Norm, Kronecker Products, and Inverse Perturbation Bounds -/

section OperatorNormIdentities

/-- Submultiplicativity of the Euclidean (`ℓ²`) operator norm on real rectangular matrices. -/
theorem l2_opNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.l2_opNorm_mul A B

/-- The Euclidean operator norm of a real rectangular matrix is invariant under transposition. -/
theorem l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ :=
  Matrix.l2_opNorm_conjTranspose A

/-- The Euclidean operator norm of `A * Aᵀ` equals `‖A‖ ^ 2`. -/
theorem l2_opNorm_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
  calc ‖A * Aᵀ‖ = ‖(Aᵀ)ᴴ * Aᵀ‖ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = ‖Aᵀ‖ * ‖Aᵀ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Aᵀ
    _ = ‖A‖ ^ 2 := by rw [l2_opNorm_transpose, sq]

/-- The Euclidean operator norm of `Aᵀ * A` equals `‖A‖ ^ 2`. -/
theorem l2_opNorm_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  simpa only [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose_mul_self A

/-- **Kronecker product spectral-norm identity** (Appendix E, line 1856): for all real rectangular
matrices `A : Matrix m n ℝ` and `B : Matrix p q ℝ`, `‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq q] (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  let TA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A
  let TB : EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ p :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := q)).trans LinearMap.toContinuousLinearMap B
  let TAB : EuclideanSpace ℝ (n × q) →L[ℝ] EuclideanSpace ℝ (m × p) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m × p) (n := n × q)).trans
      LinearMap.toContinuousLinearMap (A ⊗ₖ B)
  have hTA_apply (u : EuclideanSpace ℝ n) : (TA u).ofLp = A *ᵥ u.ofLp := rfl
  have hTB_apply (v : EuclideanSpace ℝ q) : (TB v).ofLp = B *ᵥ v.ofLp := rfl
  have hTAB_apply (x : EuclideanSpace ℝ (n × q)) : (TAB x).ofLp = (A ⊗ₖ B) *ᵥ x.ofLp := rfl
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound TAB (by positivity) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    let y : n → EuclideanSpace ℝ q := fun j ↦ toLp 2 (fun l ↦ x.ofLp (j, l))
    let z : p → EuclideanSpace ℝ n := fun k ↦ toLp 2 (fun j ↦ (B *ᵥ (y j).ofLp) k)
    have hcoord (i : m) (k : p) : (TAB x).ofLp (i, k) = (A *ᵥ (z k).ofLp) i := by
      rw [hTAB_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [Matrix.kronecker_apply, mul_assoc, ← Finset.mul_sum]
      rfl
    have hsq : ‖TAB x‖ ^ 2 ≤ (‖A‖ * ‖B‖ * ‖x‖) ^ 2 := by
      calc ‖TAB x‖ ^ 2
          = ∑ ik : m × p, ‖(TAB x).ofLp ik‖ ^ 2 := EuclideanSpace.norm_sq_eq (TAB x)
        _ = ∑ i : m, ∑ k : p, ‖(TAB x).ofLp (i, k)‖ ^ 2 := Fintype.sum_prod_type _
        _ = ∑ k : p, ∑ i : m, ‖(A *ᵥ (z k).ofLp) i‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hcoord i k]
        _ = ∑ k : p, ‖TA (z k)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq (TA (z k))]
            rfl
        _ ≤ ∑ k : p, (‖A‖ * ‖z k‖) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (z k)) 2
        _ = ‖A‖ ^ 2 * ∑ k : p, ∑ j : n, ‖(B *ᵥ (y j).ofLp) k‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq (z _)]
            rfl
        _ = ‖A‖ ^ 2 * ∑ j : n, ‖TB (y j)‖ ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq (TB (y j))]
            rfl
        _ ≤ ‖A‖ ^ 2 * ∑ j : n, (‖B‖ * ‖y j‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg _)
            exact pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec (y j)) 2
        _ = (‖A‖ * ‖B‖ * ‖x‖) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
            have hxsq : ∑ j : n, ‖y j‖ ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq (y j)]
            rw [hxsq]
            ring
    exact hsq
  · have hrank1 (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ q) :
        ‖TA u‖ * ‖TB v‖ ≤ ‖A ⊗ₖ B‖ * (‖u‖ * ‖v‖) := by
      let w : EuclideanSpace ℝ (n × q) := toLp 2 (fun jl : n × q ↦ u.ofLp jl.1 * v.ofLp jl.2)
      have hw_norm : ‖w‖ = ‖u‖ * ‖v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg w) (by positivity)).mp ?_
        rw [EuclideanSpace.norm_sq_eq w, mul_pow, EuclideanSpace.norm_sq_eq u,
          EuclideanSpace.norm_sq_eq v, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [w, norm_mul, mul_pow]
      have hTAB_w : ‖TAB w‖ = ‖TA u‖ * ‖TB v‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
        rw [EuclideanSpace.norm_sq_eq (TAB w), mul_pow, EuclideanSpace.norm_sq_eq (TA u),
          EuclideanSpace.norm_sq_eq (TB v), Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hEntry : (TAB w).ofLp (i, k) = (TA u).ofLp i * (TB v).ofLp k := by
          rw [hTAB_apply, hTA_apply, hTB_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec,
            dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.kronecker_apply, w]
          ring
        rw [hEntry, norm_mul, mul_pow]
      have hle := (A ⊗ₖ B).l2_opNorm_mulVec w
      change ‖TAB w‖ ≤ ‖A ⊗ₖ B‖ * ‖w‖ at hle
      rwa [hTAB_w, hw_norm] at hle
    have hstep1 (u : EuclideanSpace ℝ n) : ‖TA u‖ * ‖B‖ ≤ ‖A ⊗ₖ B‖ * ‖u‖ := by
      rcases (norm_nonneg (TA u)).eq_or_lt with hu0 | hu_pos
      · rw [← hu0, zero_mul]
        positivity
      · rw [Matrix.l2_opNorm_def]
        have hB : ‖TB‖ ≤ ‖A ⊗ₖ B‖ * ‖u‖ / ‖TA u‖ := by
          refine ContinuousLinearMap.opNorm_le_bound TB (by positivity) fun v ↦ ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hu_pos, mul_comm _ ‖TA u‖, mul_assoc]
          exact hrank1 u v
        exact (le_div_iff₀' hu_pos).mp hB
    rcases (norm_nonneg B).eq_or_lt with hB0 | hB_pos
    · rw [← hB0, mul_zero]
      exact norm_nonneg _
    · rw [Matrix.l2_opNorm_def]
      have hA : ‖TA‖ ≤ ‖A ⊗ₖ B‖ / ‖B‖ := by
        refine ContinuousLinearMap.opNorm_le_bound TA (by positivity) fun u ↦ ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hB_pos]
        exact hstep1 u
      exact (le_div_iff₀ hB_pos).mp hA

/-- The Euclidean operator norm of a real matrix is bounded by its Frobenius norm:
`‖A‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)`. -/
theorem l2_opNorm_le_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤
      (∑ i, ∑ j, (A i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap A) x) i = ∑ j, A i j * x j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [happ, Real.norm_eq_abs, sq_abs]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
  have hnn : 0 ≤ ∑ i, ∑ j, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ≤
      Real.sqrt ((∑ i, ∑ j, (A i j) ^ 2) * ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  simpa only [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg x)] using hle

/-- If `f : m₁ → m` is injective and `B : Matrix m n ℝ` vanishes on every row outside
`Set.range f`, then restricting `B` to the rows indexed by `f` preserves the Euclidean operator
norm: `‖B.submatrix f id‖ = ‖B‖`. -/
theorem l2_opNorm_submatrix_zero_rows {m₁ m n : Type*} [Fintype m₁] [Fintype m] [Fintype n]
    [DecidableEq n] {f : m₁ → m} (hf : Function.Injective f) (B : Matrix m n ℝ)
    (hzero : ∀ i, i ∉ Set.range f → ∀ j, B i j = 0) :
    ‖B.submatrix f id‖ = ‖B‖ := by
  classical
  let T₁ : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m₁ :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m₁) (n := n)).trans
      LinearMap.toContinuousLinearMap (B.submatrix f id)
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap B
  have hnorm_eq (x : EuclideanSpace ℝ n) : ‖T₁ x‖ = ‖T x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq (T₁ x), EuclideanSpace.norm_sq_eq (T x)]
    have hcoord (i₁ : m₁) : (T₁ x).ofLp i₁ = (T x).ofLp (f i₁) := rfl
    calc ∑ i₁ : m₁, ‖(T₁ x).ofLp i₁‖ ^ 2
        = ∑ i₁ : m₁, ‖(T x).ofLp (f i₁)‖ ^ 2 := by simp_rw [hcoord]
      _ = ∑ i ∈ Finset.univ.image f, ‖(T x).ofLp i‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
      _ = ∑ i : m, ‖(T x).ofLp i‖ ^ 2 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hnot : i ∉ Set.range f := by
            rintro ⟨i₁, rfl⟩
            exact hi (Finset.mem_image_of_mem f (Finset.mem_univ i₁))
          have hval : (T x).ofLp i = 0 := by
            change (B *ᵥ x.ofLp) i = 0
            simp [Matrix.mulVec, dotProduct, hzero i hnot]
          simp [hval]
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T) fun x ↦ ?_
    rw [hnorm_eq x]
    exact T.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg T₁) fun x ↦ ?_
    rw [← hnorm_eq x]
    exact T₁.le_opNorm x

/-- Padding a real matrix below with zero rows preserves its Euclidean operator norm:
`‖Matrix.fromRows A (0 : Matrix m₂ n ℝ)‖ = ‖A‖`. -/
theorem l2_opNorm_fromRows_zero {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq n] (A : Matrix m₁ n ℝ) :
    ‖Matrix.fromRows A (0 : Matrix m₂ n ℝ)‖ = ‖A‖ := by
  have h := l2_opNorm_submatrix_zero_rows (f := Sum.inl) Sum.inl_injective
    (Matrix.fromRows A (0 : Matrix m₂ n ℝ)) fun i hi j ↦ by
      cases i with
      | inl i₁ => exact (hi ⟨i₁, rfl⟩).elim
      | inr i₂ => simp
  have hsub : (Matrix.fromRows A (0 : Matrix m₂ n ℝ)).submatrix Sum.inl id = A := by
    ext i j
    rfl
  rw [hsub] at h
  exact h.symm

/-- For any real rectangular matrix `Z`, the Gram matrix `Z * Zᵀ` is symmetric. -/
theorem isSymm_mul_transpose_self {d n : Type*} [Fintype n] (Z : Matrix d n ℝ) :
    (Z * Zᵀ).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_transpose]

/-- For any real rectangular matrix `Z`, the Gram matrix `Z * Zᵀ` is positive semidefinite. -/
theorem posSemidef_mul_transpose_self {d n : Type*} [Finite d] [Fintype n] (Z : Matrix d n ℝ) :
    (Z * Zᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose Z

end OperatorNormIdentities

section InverseAndWeyl

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Resolvent identity for the difference of two invertible square matrices:
`A⁻¹ - E⁻¹ = E⁻¹ * (E - A) * A⁻¹`. -/
theorem inv_sub_inv_of_isUnit {A E : Matrix d d ℝ} (hA : IsUnit A) (hE : IsUnit E) :
    A⁻¹ - E⁻¹ = E⁻¹ * (E - A) * A⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetE : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE
  calc A⁻¹ - E⁻¹
      = (E⁻¹ * E) * A⁻¹ - E⁻¹ * (A * A⁻¹) := by
          rw [E.nonsing_inv_mul hdetE, A.mul_nonsing_inv hdetA, Matrix.one_mul, Matrix.mul_one]
    _ = E⁻¹ * (E - A) * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Perturbation bound for the Euclidean operator norm of the difference of two matrix inverses:
`‖A⁻¹ - E⁻¹‖ ≤ ‖A⁻¹‖ * ‖E - A‖ * ‖E⁻¹‖`. -/
theorem l2_opNorm_inv_sub_inv_le {A E : Matrix d d ℝ} (hA : IsUnit A) (hE : IsUnit E) :
    ‖A⁻¹ - E⁻¹‖ ≤ ‖A⁻¹‖ * ‖E - A‖ * ‖E⁻¹‖ := by
  rw [inv_sub_inv_of_isUnit hA hE]
  calc ‖E⁻¹ * (E - A) * A⁻¹‖
      ≤ ‖E⁻¹ * (E - A)‖ * ‖A⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖E⁻¹‖ * ‖E - A‖ * ‖A⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖A⁻¹‖ * ‖E - A‖ * ‖E⁻¹‖ := by ring

/-- Additive perturbation bound for matrix inverses:
`‖A⁻¹ - (A + F)⁻¹‖ ≤ ‖A⁻¹‖ * ‖F‖ * ‖(A + F)⁻¹‖`. -/
theorem l2_opNorm_inv_sub_add_inv_le {A F : Matrix d d ℝ}
    (hA : IsUnit A) (hAF : IsUnit (A + F)) :
    ‖A⁻¹ - (A + F)⁻¹‖ ≤ ‖A⁻¹‖ * ‖F‖ * ‖(A + F)⁻¹‖ := by
  simpa only [add_sub_cancel_left] using l2_opNorm_inv_sub_inv_le hA hAF

/-- On a nonempty index type, every positive-definite real matrix has strictly positive
`Matrix.lambdaMin`. -/
theorem posDef_lambdaMin_pos [Nonempty d] {A : Matrix d d ℝ} (hA : A.PosDef) :
    0 < A.lambdaMin := by
  obtain ⟨i, hi⟩ := hA.isHermitian.exists_eigenvalues_eq_lambdaMin
  rw [← hi]
  exact hA.eigenvalues_pos i

/-- A real symmetric matrix with `0 < A.lambdaMin` is positive definite. -/
theorem isSymm_posDef_of_lambdaMin_pos {A : Matrix d d ℝ} (hA : A.IsSymm)
    (hlam : 0 < A.lambdaMin) : A.PosDef := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  exact hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ hlam.trans_le (hH.lambdaMin_le_eigenvalues i)

/-- On a nonempty index type, the Euclidean operator norm of the inverse of a positive-definite
real matrix equals `(A.lambdaMin)⁻¹`. -/
theorem l2_opNorm_inv_eq_inv_lambdaMin [Nonempty d] {A : Matrix d d ℝ} (hA : A.PosDef) :
    ‖A⁻¹‖ = (A.lambdaMin)⁻¹ := by
  have hinv : A⁻¹.PosDef := hA.inv
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hlam_pos : 0 < A.lambdaMin := posDef_lambdaMin_pos hA
  have hmax_pos : 0 < A⁻¹.lambdaMax :=
    (posDef_lambdaMin_pos hinv).trans_le hinv.isHermitian.isSymm.lambdaMin_le_lambdaMax
  rw [← hinv.posSemidef.lambdaMax_eq_norm]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ := hinv.isHermitian.exists_eigenvalues_eq_lambdaMax
    set w := (hinv.isHermitian.eigenvectorBasis j).ofLp
    have hw_norm : star w ⬝ᵥ w = 1 := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hinv.isHermitian.eigenvectorBasis j)
      rw [EuclideanSpace.inner_eq_star_dotProduct,
        hinv.isHermitian.eigenvectorBasis.norm_eq_one j] at hi
      simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, dotProduct_comm] using hi
    have hw_eig : A⁻¹ *ᵥ w = A⁻¹.lambdaMax • w := by
      simpa only [RCLike.real_smul_eq_coe_smul, hj] using
        hinv.isHermitian.mulVec_eigenvectorBasis j
    have hAw : w = A⁻¹.lambdaMax • (A *ᵥ w) := by
      calc w = (A * A⁻¹) *ᵥ w := by rw [A.mul_nonsing_inv hdetA, one_mulVec]
        _ = A *ᵥ (A⁻¹ *ᵥ w) := (mulVec_mulVec w A A⁻¹).symm
        _ = A⁻¹.lambdaMax • (A *ᵥ w) := by rw [hw_eig, mulVec_smul]
    have hlo : A.lambdaMin ≤ star w ⬝ᵥ A *ᵥ w := by
      have hle : A.lambdaMin • (1 : Matrix d d ℝ) ≤ A :=
        (hA.isHermitian.le_lambdaMin_iff_smul_one_le _).mp le_rfl
      have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg w
      simp only [RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hw_norm, mul_one, sub_nonneg] at hq
      exact hq
    have h1 : A⁻¹.lambdaMax * A.lambdaMin ≤ 1 := by
      calc A⁻¹.lambdaMax * A.lambdaMin
          ≤ A⁻¹.lambdaMax * (star w ⬝ᵥ A *ᵥ w) :=
            mul_le_mul_of_nonneg_left hlo hmax_pos.le
        _ = star w ⬝ᵥ (A⁻¹.lambdaMax • (A *ᵥ w)) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star w ⬝ᵥ w := by rw [← hAw]
        _ = 1 := hw_norm
    rw [← one_div A.lambdaMin, le_div_iff₀ hlam_pos]
    exact h1
  · obtain ⟨i, hi⟩ := hA.isHermitian.exists_eigenvalues_eq_lambdaMin
    set u := (hA.isHermitian.eigenvectorBasis i).ofLp
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have h0 := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hA.isHermitian.eigenvectorBasis i)
      rw [EuclideanSpace.inner_eq_star_dotProduct,
        hA.isHermitian.eigenvectorBasis.norm_eq_one i] at h0
      simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, dotProduct_comm] using h0
    have hu_eig : A *ᵥ u = A.lambdaMin • u := by
      simpa only [RCLike.real_smul_eq_coe_smul, hi] using
        hA.isHermitian.mulVec_eigenvectorBasis i
    have hAinv_u : u = A.lambdaMin • (A⁻¹ *ᵥ u) := by
      calc u = (A⁻¹ * A) *ᵥ u := by rw [A.nonsing_inv_mul hdetA, one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ u) := (mulVec_mulVec u A⁻¹ A).symm
        _ = A.lambdaMin • (A⁻¹ *ᵥ u) := by rw [hu_eig, mulVec_smul]
    have hhi : star u ⬝ᵥ A⁻¹ *ᵥ u ≤ A⁻¹.lambdaMax := by
      have hle : A⁻¹ ≤ A⁻¹.lambdaMax • (1 : Matrix d d ℝ) :=
        (hinv.isHermitian.lambdaMax_le_iff_le_smul_one _).mp le_rfl
      have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg u
      simp only [RCLike.re_to_real, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hu_norm, mul_one, sub_nonneg] at hq
      exact hq
    have h1 : 1 ≤ A.lambdaMin * A⁻¹.lambdaMax := by
      calc (1 : ℝ) = star u ⬝ᵥ u := hu_norm.symm
        _ = star u ⬝ᵥ (A.lambdaMin • (A⁻¹ *ᵥ u)) := by rw [← hAinv_u]
        _ = A.lambdaMin * (star u ⬝ᵥ A⁻¹ *ᵥ u) := by rw [dotProduct_smul, smul_eq_mul]
        _ ≤ A.lambdaMin * A⁻¹.lambdaMax := mul_le_mul_of_nonneg_left hhi hlam_pos.le
    exact (inv_le_iff_one_le_mul₀' hlam_pos).mpr h1

/-- Division form of `l2_opNorm_inv_eq_inv_lambdaMin`: `‖A⁻¹‖ = 1 / A.lambdaMin`. -/
theorem l2_opNorm_inv_eq_one_div_lambdaMin [Nonempty d] {A : Matrix d d ℝ} (hA : A.PosDef) :
    ‖A⁻¹‖ = 1 / A.lambdaMin := by
  rw [l2_opNorm_inv_eq_inv_lambdaMin hA, one_div]

/-- **Inverse spectral-norm identity for arbitrary invertible square matrices**
(Appendix E): on a nonempty index type, for any invertible
`A : Matrix d d ℝ`, `‖A⁻¹‖ = 1 / Real.sqrt (A * Aᵀ).lambdaMin`. -/
theorem l2_opNorm_inv_eq_one_div_sqrt_lambdaMin [Nonempty d] {A : Matrix d d ℝ} (hA : IsUnit A) :
    ‖A⁻¹‖ = 1 / Real.sqrt (A * Aᵀ).lambdaMin := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetAt : IsUnit Aᵀ.det := by simpa [det_transpose] using hdetA
  have hpd : (A * Aᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (isSymm_mul_transpose_self A), fun x hx ↦ ?_⟩
    have hAx_ne : Aᵀ *ᵥ x ≠ 0 := by
      intro h0
      have h1 := congrArg (Aᵀ⁻¹ *ᵥ ·) h0
      rw [mulVec_mulVec, nonsing_inv_mul _ hdetAt, one_mulVec, mulVec_zero] at h1
      exact hx h1
    have hdot : star x ⬝ᵥ (A * Aᵀ) *ᵥ x = ∑ i, ((Aᵀ *ᵥ x) i) ^ 2 := by
      rw [← mulVec_mulVec, star_trivial, dotProduct_mulVec, ← mulVec_transpose]
      simp [dotProduct, sq]
    rw [hdot]
    obtain ⟨i₀, hi₀⟩ : ∃ i, (Aᵀ *ᵥ x) i ≠ 0 := Function.ne_iff.mp hAx_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hinv_gram : (A * Aᵀ)⁻¹ = A⁻¹ᵀ * A⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hsq : ‖A⁻¹‖ ^ 2 = (1 / Real.sqrt (A * Aᵀ).lambdaMin) ^ 2 := by
    rw [← l2_opNorm_transpose_mul_self A⁻¹, ← hinv_gram,
      l2_opNorm_inv_eq_one_div_lambdaMin hpd, div_pow, one_pow,
      Real.sq_sqrt (posDef_lambdaMin_pos hpd).le]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Weyl perturbation lower bound for the smallest eigenvalue of real symmetric matrices:
`M.lambdaMin - ‖Mhat - M‖ ≤ Mhat.lambdaMin`. -/
theorem lambdaMin_sub_norm_sub_le [Nonempty d] {M Mhat : Matrix d d ℝ}
    (hM : M.IsSymm) (hMhat : Mhat.IsSymm) :
    M.lambdaMin - ‖Mhat - M‖ ≤ Mhat.lambdaMin := by
  have h1 : (M - M.lambdaMin • (1 : Matrix d d ℝ)).PosSemidef :=
    Matrix.le_iff.mp ((hM.le_lambdaMin_iff_smul_one_le _).mp le_rfl)
  have h2 : (‖Mhat - M‖ • (1 : Matrix d d ℝ) - (M - Mhat)).PosSemidef :=
    Matrix.le_iff.mp (((hM.sub hMhat).lambdaMax_le_iff_le_smul_one _).mp
      ((hM.sub hMhat).lambdaMax_le_norm.trans_eq (norm_sub_rev M Mhat)))
  rw [hMhat.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
  have heq : Mhat - (M.lambdaMin - ‖Mhat - M‖) • (1 : Matrix d d ℝ) =
      (M - M.lambdaMin • 1) + (‖Mhat - M‖ • 1 - (M - Mhat)) := by
    rw [sub_smul]; abel
  rw [heq]
  exact h1.add h2

/-- If `M` is symmetric (or positive definite), `Mhat` is symmetric, and
`‖Mhat - M‖ < M.lambdaMin`, then `0 < Mhat.lambdaMin`. -/
theorem lambdaMin_pos_of_norm_sub_lt_lambdaMin [Nonempty d] {M Mhat : Matrix d d ℝ}
    (hM : M.IsSymm) (hMhat : Mhat.IsSymm) (hδ : ‖Mhat - M‖ < M.lambdaMin) :
    0 < Mhat.lambdaMin :=
  lt_of_lt_of_le (sub_pos.mpr hδ) (lambdaMin_sub_norm_sub_le hM hMhat)

/-- If `M` is positive definite, `Mhat` is symmetric, and `‖Mhat - M‖ < M.lambdaMin`, then `Mhat`
is positive definite. -/
theorem posDef_of_norm_sub_lt_lambdaMin [Nonempty d] {M Mhat : Matrix d d ℝ}
    (hM : M.PosDef) (hMhat : Mhat.IsSymm) (hδ : ‖Mhat - M‖ < M.lambdaMin) :
    Mhat.PosDef :=
  isSymm_posDef_of_lambdaMin_pos hMhat
    (lambdaMin_pos_of_norm_sub_lt_lambdaMin hM.isHermitian.isSymm hMhat hδ)

/-- If `M` is positive definite, `Mhat` is symmetric, and `‖Mhat - M‖ < M.lambdaMin`, then `Mhat`
is invertible (`IsUnit Mhat`). -/
theorem isUnit_of_norm_sub_lt_lambdaMin [Nonempty d] {M Mhat : Matrix d d ℝ}
    (hM : M.PosDef) (hMhat : Mhat.IsSymm) (hδ : ‖Mhat - M‖ < M.lambdaMin) :
    IsUnit Mhat :=
  (posDef_of_norm_sub_lt_lambdaMin hM hMhat hδ).isUnit

/-- Perturbation upper bound on `‖Mhat⁻¹‖` when `M` is positive definite, `Mhat` is symmetric, and
`‖Mhat - M‖ < M.lambdaMin`:
`‖Mhat⁻¹‖ ≤ (M.lambdaMin - ‖Mhat - M‖)⁻¹` and
`(M.lambdaMin - ‖Mhat - M‖)⁻¹ = ‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖Mhat - M‖)`. -/
theorem l2_opNorm_inv_le_of_norm_sub_lt_lambdaMin [Nonempty d] {M Mhat : Matrix d d ℝ}
    (hM : M.PosDef) (hMhat : Mhat.IsSymm) (hδ : ‖Mhat - M‖ < M.lambdaMin) :
    ‖Mhat⁻¹‖ ≤ (M.lambdaMin - ‖Mhat - M‖)⁻¹ ∧
      (M.lambdaMin - ‖Mhat - M‖)⁻¹ = ‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖Mhat - M‖) := by
  have hMhat_pd : Mhat.PosDef := posDef_of_norm_sub_lt_lambdaMin hM hMhat hδ
  have hlam_pos : 0 < M.lambdaMin := posDef_lambdaMin_pos hM
  refine ⟨?_, ?_⟩
  · rw [l2_opNorm_inv_eq_inv_lambdaMin hMhat_pd]
    exact inv_anti₀ (sub_pos.mpr hδ) (lambdaMin_sub_norm_sub_le hM.isHermitian.isSymm hMhat)
  · rw [l2_opNorm_inv_eq_inv_lambdaMin hM]
    have hne : M.lambdaMin - ‖Mhat - M‖ ≠ 0 := (sub_pos.mpr hδ).ne'
    have h1 : 1 - (M.lambdaMin)⁻¹ * ‖Mhat - M‖ ≠ 0 := by
      intro h0
      have : M.lambdaMin - ‖Mhat - M‖ = M.lambdaMin * (1 - (M.lambdaMin)⁻¹ * ‖Mhat - M‖) := by
        field_simp [hlam_pos.ne']
      exact hne (by rw [this, h0, mul_zero])
    field_simp [hlam_pos.ne', hne, h1]

end InverseAndWeyl

/-! ### 2. Variational Quadratic-Form $\gamma$-Net Bounds on the Euclidean Unit Sphere -/

section QuadraticFormNet

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Cauchy–Schwarz / operator-norm bound for a real matrix bilinear form on `EuclideanSpace ℝ d`:
`|⟪u, A v⟫| ≤ ‖A‖ * ‖u‖ * ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le (A : Matrix d d ℝ) (u v : EuclideanSpace ℝ d) :
    |inner ℝ u (toLp 2 (A *ᵥ v.ofLp))| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  calc |inner ℝ u (toLp 2 (A *ᵥ v.ofLp))|
      ≤ ‖u‖ * ‖toLp 2 (A *ᵥ v.ofLp)‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec v) (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by ring

/-- Quadratic-form operator-norm bound: `|⟪u, A u⟫| ≤ ‖A‖ * ‖u‖ ^ 2`. -/
theorem abs_inner_mulVec_self_le (A : Matrix d d ℝ) (u : EuclideanSpace ℝ d) :
    |inner ℝ u (toLp 2 (A *ᵥ u.ofLp))| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  simpa only [sq, mul_assoc] using abs_inner_toEuclideanLin_le A u u

/-- Telescoping Lipschitz bound for the quadratic form of any square matrix `A`:
`|⟪u, A u⟫ - ⟪v, A v⟫| ≤ ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖`. -/
theorem abs_inner_mulVec_self_sub_le (A : Matrix d d ℝ) (u v : EuclideanSpace ℝ d) :
    |inner ℝ u (toLp 2 (A *ᵥ u.ofLp)) - inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| ≤
      ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have htel : inner ℝ u (toLp 2 (A *ᵥ u.ofLp)) - inner ℝ v (toLp 2 (A *ᵥ v.ofLp)) =
      inner ℝ (u - v) (toLp 2 (A *ᵥ u.ofLp)) + inner ℝ v (toLp 2 (A *ᵥ (u - v).ofLp)) := by
    have hlin : toLp 2 (A *ᵥ (u - v).ofLp) =
        toLp 2 (A *ᵥ u.ofLp) - toLp 2 (A *ᵥ v.ofLp) := by
      apply WithLp.ofLp_injective 2
      simp [mulVec_sub]
    rw [hlin, inner_sub_left, inner_sub_right]
    ring
  rw [htel]
  calc |inner ℝ (u - v) (toLp 2 (A *ᵥ u.ofLp)) + inner ℝ v (toLp 2 (A *ᵥ (u - v).ofLp))|
      ≤ |inner ℝ (u - v) (toLp 2 (A *ᵥ u.ofLp))| + |inner ℝ v (toLp 2 (A *ᵥ (u - v).ofLp))| :=
        abs_add_le _ _
    _ ≤ ‖A‖ * ‖u - v‖ * ‖u‖ + ‖A‖ * ‖v‖ * ‖u - v‖ :=
        add_le_add (abs_inner_toEuclideanLin_le A (u - v) u)
          (abs_inner_toEuclideanLin_le A v (u - v))
    _ = ‖A‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- On a nonempty index type, the Euclidean operator norm of a real symmetric matrix `A` is
attained by `|⟪u, A u⟫|` at a unit eigenvector `u ∈ Metric.sphere 0 1`. -/
theorem exists_mem_unitSphere_abs_inner_eq_l2_opNorm [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ d) 1,
      |inner ℝ u (toLp 2 (A *ᵥ u.ofLp))| = ‖A‖ := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hmax : ∃ i : d, |hH.eigenvalues i| = ‖A‖ := by
    rcases le_total (-A).lambdaMax A.lambdaMax with hle | hle
    · obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMax
      refine ⟨i, ?_⟩
      have hEq : ‖A‖ = A.lambdaMax := by
        rw [hA.l2_opNorm_eq_max_lambdaMax, max_eq_left hle]
      rw [hi, ← hEq, abs_of_nonneg (norm_nonneg A)]
    · obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMin
      refine ⟨i, ?_⟩
      have hEq : ‖A‖ = (-A).lambdaMax := by
        rw [hA.l2_opNorm_eq_max_lambdaMax, max_eq_right hle]
      rw [hi, Matrix.lambdaMin_def, abs_neg, ← hEq, abs_of_nonneg (norm_nonneg A)]
  obtain ⟨i, hi⟩ := hmax
  let u : EuclideanSpace ℝ d := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hu_eig : toLp 2 (A *ᵥ u.ofLp) = hH.eigenvalues i • u := by
    apply WithLp.ofLp_injective 2
    simpa only [RCLike.real_smul_eq_coe_smul, WithLp.ofLp_smul, u] using
      hH.mulVec_eigenvectorBasis i
  refine ⟨u, by simp [hu_norm], ?_⟩
  rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, hi]

/-- **Quadratic-form $\gamma$-net operator-norm bound**: if `A` is symmetric, `γ < 1 / 2`,
`N` is a finite $\gamma$-net on the Euclidean unit sphere, and `|⟪v, A v⟫| ≤ (1 - 2 * γ) * t` for
all `v ∈ N` (with `0 ≤ t`), then `‖A‖ ≤ t`. -/
theorem l2_opNorm_le_of_unitSphere_net {A : Matrix d d ℝ} (hA : A.IsSymm)
    {γ : ℝ} (hγ : γ < 1 / 2) {N : Finset (EuclideanSpace ℝ d)}
    (hN_sphere : ∀ v ∈ N, ‖v‖ = 1)
    (hN_cover : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ d) 1, ∃ v ∈ N, ‖u - v‖ ≤ γ)
    {t : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ v ∈ N, |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| ≤ (1 - 2 * γ) * t) :
    ‖A‖ ≤ t := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    obtain ⟨u, hu_sphere, hu_eq⟩ := exists_mem_unitSphere_abs_inner_eq_l2_opNorm hA
    have hu_norm : ‖u‖ = 1 := by simpa using hu_sphere
    obtain ⟨v, hvN, huv⟩ := hN_cover u hu_sphere
    have hv_norm : ‖v‖ = 1 := hN_sphere v hvN
    have hdiff := abs_inner_mulVec_self_sub_le A u v
    rw [hu_norm, hv_norm] at hdiff
    have h1 : ‖A‖ - |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| ≤ 2 * γ * ‖A‖ := by
      calc ‖A‖ - |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))|
          = |inner ℝ u (toLp 2 (A *ᵥ u.ofLp))| - |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| := by
            rw [hu_eq]
        _ ≤ |inner ℝ u (toLp 2 (A *ᵥ u.ofLp)) - inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| :=
            abs_sub_abs_le_abs_sub _ _
        _ ≤ ‖A‖ * (1 + 1) * ‖u - v‖ := hdiff
        _ ≤ ‖A‖ * (1 + 1) * γ :=
            mul_le_mul_of_nonneg_left huv (by positivity)
        _ = 2 * γ * ‖A‖ := by ring
    have h2 : (1 - 2 * γ) * ‖A‖ ≤ (1 - 2 * γ) * t := by
      linarith [hbound v hvN]
    exact le_of_mul_le_mul_left h2 (by linarith)
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have h0 : A = 0 := Subsingleton.elim _ _
    simp [h0, ht]

/-- Contrapositive witness form of `l2_opNorm_le_of_unitSphere_net`: on a nonempty index type, if
`A` is symmetric and `t ≤ ‖A‖`, then some net point `v ∈ N` satisfies
`(1 - 2 * γ) * t ≤ |⟪v, A v⟫|`. -/
theorem exists_mem_unitSphere_net_ge_of_le_l2_opNorm [Nonempty d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) {γ : ℝ} (hγ : γ < 1 / 2)
    {N : Finset (EuclideanSpace ℝ d)} (hN_sphere : ∀ v ∈ N, ‖v‖ = 1)
    (hN_cover : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ d) 1, ∃ v ∈ N, ‖u - v‖ ≤ γ)
    {t : ℝ} (ht : t ≤ ‖A‖) :
    ∃ v ∈ N, (1 - 2 * γ) * t ≤ |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| := by
  obtain ⟨u, hu_sphere, hu_eq⟩ := exists_mem_unitSphere_abs_inner_eq_l2_opNorm hA
  have hu_norm : ‖u‖ = 1 := by simpa using hu_sphere
  obtain ⟨v, hvN, huv⟩ := hN_cover u hu_sphere
  have hv_norm : ‖v‖ = 1 := hN_sphere v hvN
  refine ⟨v, hvN, ?_⟩
  have hdiff := abs_inner_mulVec_self_sub_le A u v
  rw [hu_norm, hv_norm] at hdiff
  have h1 : ‖A‖ - |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| ≤ 2 * γ * ‖A‖ := by
    calc ‖A‖ - |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))|
        = |inner ℝ u (toLp 2 (A *ᵥ u.ofLp))| - |inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| := by
          rw [hu_eq]
      _ ≤ |inner ℝ u (toLp 2 (A *ᵥ u.ofLp)) - inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| :=
          abs_sub_abs_le_abs_sub _ _
      _ ≤ ‖A‖ * (1 + 1) * ‖u - v‖ := hdiff
      _ ≤ ‖A‖ * (1 + 1) * γ := mul_le_mul_of_nonneg_left huv (by positivity)
      _ = 2 * γ * ‖A‖ := by ring
  have hpos : 0 < 1 - 2 * γ := by linarith
  have hle : (1 - 2 * γ) * t ≤ (1 - 2 * γ) * ‖A‖ :=
    mul_le_mul_of_nonneg_left ht hpos.le
  linarith

/-- **Quadratic-form $\gamma$-net lower bound for `Matrix.lambdaMin`**: on a nonempty index type,
if `A` is symmetric, `N` is a $\gamma$-net on the Euclidean unit sphere, and `s ≤ ⟪v, A v⟫` for
every `v ∈ N`, then `s - 2 * γ * ‖A‖ ≤ A.lambdaMin`. -/
theorem lambdaMin_ge_of_unitSphere_net [Nonempty d] {A : Matrix d d ℝ} (hA : A.IsSymm)
    {γ : ℝ} {N : Finset (EuclideanSpace ℝ d)}
    (hN_sphere : ∀ v ∈ N, ‖v‖ = 1)
    (hN_cover : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ d) 1, ∃ v ∈ N, ‖u - v‖ ≤ γ)
    {s : ℝ} (hbound : ∀ v ∈ N, s ≤ inner ℝ v (toLp 2 (A *ᵥ v.ofLp))) :
    s - 2 * γ * ‖A‖ ≤ A.lambdaMin := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMin
  let u : EuclideanSpace ℝ d := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hu_eig : toLp 2 (A *ᵥ u.ofLp) = A.lambdaMin • u := by
    apply WithLp.ofLp_injective 2
    simpa only [RCLike.real_smul_eq_coe_smul, WithLp.ofLp_smul, hi, u] using
      hH.mulVec_eigenvectorBasis i
  have hu_inner : inner ℝ u (toLp 2 (A *ᵥ u.ofLp)) = A.lambdaMin := by
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  obtain ⟨v, hvN, huv⟩ := hN_cover u (by simp [hu_norm])
  have hv_norm : ‖v‖ = 1 := hN_sphere v hvN
  have hdiff := abs_inner_mulVec_self_sub_le A u v
  rw [hu_norm, hv_norm, hu_inner] at hdiff
  have h1 : inner ℝ v (toLp 2 (A *ᵥ v.ofLp)) - A.lambdaMin ≤ 2 * γ * ‖A‖ := by
    calc inner ℝ v (toLp 2 (A *ᵥ v.ofLp)) - A.lambdaMin
        ≤ |A.lambdaMin - inner ℝ v (toLp 2 (A *ᵥ v.ofLp))| := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ ‖A‖ * (1 + 1) * ‖u - v‖ := hdiff
      _ ≤ ‖A‖ * (1 + 1) * γ := mul_le_mul_of_nonneg_left huv (by positivity)
      _ = 2 * γ * ‖A‖ := by ring
  linarith [hbound v hvN]

end QuadraticFormNet

/-! ### 3. Least-Squares Perturbation Decompositions and Estimation Error Bounds -/

section LeastSquaresPerturbation

/-- **Fundamental least-squares error decomposition** (with inverse `(Zhat * Zhatᵀ)⁻¹`):
when `Y = Θ * Z` and `IsUnit (Zhat * Zhatᵀ)`,
`Yhat * Zhatᵀ * (Zhat * Zhatᵀ)⁻¹ - Θ =
  ((Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)) * (Zhat * Zhatᵀ)⁻¹`. -/
theorem leastSquares_error_decomp_inv {m d T : Type*} [Fintype d] [Fintype T] [DecidableEq d]
    {Θ : Matrix m d ℝ} {Y Yhat : Matrix m T ℝ}
    {Z Zhat : Matrix d T ℝ} (hY : Y = Θ * Z) (hZhat : IsUnit (Zhat * Zhatᵀ)) :
    Yhat * Zhatᵀ * (Zhat * Zhatᵀ)⁻¹ - Θ =
      ((Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)) * (Zhat * Zhatᵀ)⁻¹ := by
  have hdet : IsUnit (Zhat * Zhatᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hZhat
  have hinv : (Zhat * Zhatᵀ) * (Zhat * Zhatᵀ)⁻¹ = 1 := (Zhat * Zhatᵀ).mul_nonsing_inv hdet
  have hYZ : Y * Zᵀ = Θ * (Z * Zᵀ) := by rw [hY, Matrix.mul_assoc]
  calc Yhat * Zhatᵀ * (Zhat * Zhatᵀ)⁻¹ - Θ
      = Yhat * Zhatᵀ * (Zhat * Zhatᵀ)⁻¹ - Θ * ((Zhat * Zhatᵀ) * (Zhat * Zhatᵀ)⁻¹) := by
          rw [hinv, Matrix.mul_one]
    _ = (Yhat * Zhatᵀ - Θ * (Zhat * Zhatᵀ)) * (Zhat * Zhatᵀ)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.mul_assoc Θ (Zhat * Zhatᵀ)]
    _ = ((Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)) * (Zhat * Zhatᵀ)⁻¹ := by
          rw [hYZ, Matrix.mul_sub, sub_add_sub_cancel]

/-- **Three-term least-squares error decomposition**: when `Y = Θ * Z` and `IsUnit (Z * Zᵀ)`,
for any generalized inverse candidate `G : Matrix d d ℝ` (such as `(Zhat * Zhatᵀ).pinv`),
`Yhat * Zhatᵀ * G - Θ = (Yhat * Zhatᵀ - Y * Zᵀ) * (Z * Zᵀ)⁻¹ +
  Y * Zᵀ * (G - (Z * Zᵀ)⁻¹) + (Yhat * Zhatᵀ - Y * Zᵀ) * (G - (Z * Zᵀ)⁻¹)`. -/
theorem leastSquares_error_three_term_decomp {m d T : Type*} [Fintype d] [Fintype T] [DecidableEq d]
    {Θ : Matrix m d ℝ} {Y Yhat : Matrix m T ℝ}
    {Z Zhat : Matrix d T ℝ} (hY : Y = Θ * Z) (hZZ : IsUnit (Z * Zᵀ)) (G : Matrix d d ℝ) :
    Yhat * Zhatᵀ * G - Θ =
      (Yhat * Zhatᵀ - Y * Zᵀ) * (Z * Zᵀ)⁻¹ +
        Y * Zᵀ * (G - (Z * Zᵀ)⁻¹) +
        (Yhat * Zhatᵀ - Y * Zᵀ) * (G - (Z * Zᵀ)⁻¹) := by
  have hdet : IsUnit (Z * Zᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hZZ
  have hΘ : Y * Zᵀ * (Z * Zᵀ)⁻¹ = Θ := by
    calc Y * Zᵀ * (Z * Zᵀ)⁻¹ = Θ * (Z * Zᵀ * (Z * Zᵀ)⁻¹) := by
            rw [hY]; simp only [Matrix.mul_assoc]
      _ = Θ := by rw [(Z * Zᵀ).mul_nonsing_inv hdet, Matrix.mul_one]
  rw [← hΘ]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- **Master least-squares estimation error bound**: on nonempty `d`, if `Y = Θ * Z`,
`(Z * Zᵀ).PosDef`, and `‖Zhat * Zhatᵀ - Z * Zᵀ‖ < (Z * Zᵀ).lambdaMin`, then `IsUnit (Zhat * Zhatᵀ)`
and `Θhat = Yhat * Zhatᵀ * (Zhat * Zhatᵀ).pinv` satisfies
`‖Θhat - Θ‖ ≤ (‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖) /
  ((Z * Zᵀ).lambdaMin - ‖Zhat * Zhatᵀ - Z * Zᵀ‖)`. -/
theorem leastSquares_error_norm_le_of_gram_bound {m d T : Type*} [Fintype m] [Fintype d]
    [Fintype T] [DecidableEq d] [Nonempty d] {Θ : Matrix m d ℝ}
    {Y Yhat : Matrix m T ℝ} {Z Zhat : Matrix d T ℝ} (hY : Y = Θ * Z)
    (hZZ : (Z * Zᵀ).PosDef) (hδ : ‖Zhat * Zhatᵀ - Z * Zᵀ‖ < (Z * Zᵀ).lambdaMin) :
    IsUnit (Zhat * Zhatᵀ) ∧
      ‖Yhat * Zhatᵀ * (Zhat * Zhatᵀ).pinv - Θ‖ ≤
        (‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖) /
          ((Z * Zᵀ).lambdaMin - ‖Zhat * Zhatᵀ - Z * Zᵀ‖) := by
  have hSymm : (Zhat * Zhatᵀ).IsSymm := isSymm_mul_transpose_self Zhat
  have hUnit : IsUnit (Zhat * Zhatᵀ) := isUnit_of_norm_sub_lt_lambdaMin hZZ hSymm hδ
  refine ⟨hUnit, ?_⟩
  rw [Matrix.IsUnit.pinv_eq_inv hUnit, leastSquares_error_decomp_inv hY hUnit]
  have hinv_le := (l2_opNorm_inv_le_of_norm_sub_lt_lambdaMin hZZ hSymm hδ).1
  have hnum_le : ‖(Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)‖ ≤
      ‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖ := by
    calc ‖(Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)‖
        ≤ ‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ * (Z * Zᵀ - Zhat * Zhatᵀ)‖ := norm_add_le _ _
      _ ≤ ‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Z * Zᵀ - Zhat * Zhatᵀ‖ :=
          add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
      _ = ‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖ := by
          rw [norm_sub_rev (Z * Zᵀ) (Zhat * Zhatᵀ)]
  calc ‖((Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)) * (Zhat * Zhatᵀ)⁻¹‖
      ≤ ‖(Yhat * Zhatᵀ - Y * Zᵀ) + Θ * (Z * Zᵀ - Zhat * Zhatᵀ)‖ * ‖(Zhat * Zhatᵀ)⁻¹‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖) *
          ((Z * Zᵀ).lambdaMin - ‖Zhat * Zhatᵀ - Z * Zᵀ‖)⁻¹ :=
        mul_le_mul hnum_le hinv_le (norm_nonneg _) (by positivity)
    _ = (‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖) /
          ((Z * Zᵀ).lambdaMin - ‖Zhat * Zhatᵀ - Z * Zᵀ‖) :=
        (div_eq_mul_inv _ _).symm

/-- Cross-product perturbation bound:
`‖Yhat * Zhatᵀ - Y * Zᵀ‖ ≤ ‖Yhat - Y‖ * ‖Zhat - Z‖ + ‖Yhat - Y‖ * ‖Z‖ + ‖Y‖ * ‖Zhat - Z‖`. -/
theorem l2_opNorm_mul_transpose_sub_le {m d T : Type*} [Fintype m] [Fintype d] [Fintype T]
    [DecidableEq d] [DecidableEq T]
    (Y Yhat : Matrix m T ℝ) (Z Zhat : Matrix d T ℝ) :
    ‖Yhat * Zhatᵀ - Y * Zᵀ‖ ≤
      ‖Yhat - Y‖ * ‖Zhat - Z‖ + ‖Yhat - Y‖ * ‖Z‖ + ‖Y‖ * ‖Zhat - Z‖ := by
  have hdecomp : Yhat * Zhatᵀ - Y * Zᵀ =
      (Yhat - Y) * (Zhat - Z)ᵀ + (Yhat - Y) * Zᵀ + Y * (Zhat - Z)ᵀ := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hdecomp]
  calc ‖(Yhat - Y) * (Zhat - Z)ᵀ + (Yhat - Y) * Zᵀ + Y * (Zhat - Z)ᵀ‖
      ≤ ‖(Yhat - Y) * (Zhat - Z)ᵀ + (Yhat - Y) * Zᵀ‖ + ‖Y * (Zhat - Z)ᵀ‖ := norm_add_le _ _
    _ ≤ ‖(Yhat - Y) * (Zhat - Z)ᵀ‖ + ‖(Yhat - Y) * Zᵀ‖ + ‖Y * (Zhat - Z)ᵀ‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖Yhat - Y‖ * ‖(Zhat - Z)ᵀ‖ + ‖Yhat - Y‖ * ‖Zᵀ‖ + ‖Y‖ * ‖(Zhat - Z)ᵀ‖ :=
        add_le_add (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
          (Matrix.l2_opNorm_mul _ _)
    _ = ‖Yhat - Y‖ * ‖Zhat - Z‖ + ‖Yhat - Y‖ * ‖Z‖ + ‖Y‖ * ‖Zhat - Z‖ := by
        simp only [l2_opNorm_transpose]

/-- Auto-Gram perturbation bound:
`‖Zhat * Zhatᵀ - Z * Zᵀ‖ ≤ ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖)`. -/
theorem l2_opNorm_self_mul_transpose_sub_le {d T : Type*} [Fintype d] [Fintype T]
    [DecidableEq d] [DecidableEq T] (Z Zhat : Matrix d T ℝ) :
    ‖Zhat * Zhatᵀ - Z * Zᵀ‖ ≤ ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖) := by
  refine (l2_opNorm_mul_transpose_sub_le Z Zhat Z Zhat).trans_eq ?_
  ring

/-- **Factor-level least-squares perturbation proposition**: when `Y = Θ * Z`, `(Z * Zᵀ).PosDef`,
and `‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖) < (Z * Zᵀ).lambdaMin`, `Zhat * Zhatᵀ` is invertible and
`‖Yhat * Zhatᵀ * (Zhat * Zhatᵀ).pinv - Θ‖` is bounded in terms of `‖Yhat - Y‖` and `‖Zhat - Z‖`. -/
theorem leastSquares_error_norm_le_of_factor_bound {m d T : Type*} [Fintype m] [Fintype d]
    [Fintype T] [DecidableEq d] [DecidableEq T] [Nonempty d] {Θ : Matrix m d ℝ}
    {Y Yhat : Matrix m T ℝ} {Z Zhat : Matrix d T ℝ} (hY : Y = Θ * Z)
    (hZZ : (Z * Zᵀ).PosDef)
    (hδ : ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖) < (Z * Zᵀ).lambdaMin) :
    IsUnit (Zhat * Zhatᵀ) ∧
      ‖Yhat * Zhatᵀ * (Zhat * Zhatᵀ).pinv - Θ‖ ≤
        (‖Yhat - Y‖ * ‖Zhat - Z‖ + ‖Yhat - Y‖ * ‖Z‖ + ‖Y‖ * ‖Zhat - Z‖ +
            ‖Θ‖ * (‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖))) /
          ((Z * Zᵀ).lambdaMin - ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖)) := by
  have hgram_le : ‖Zhat * Zhatᵀ - Z * Zᵀ‖ ≤ ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖) :=
    l2_opNorm_self_mul_transpose_sub_le Z Zhat
  have hgram_lt : ‖Zhat * Zhatᵀ - Z * Zᵀ‖ < (Z * Zᵀ).lambdaMin := hgram_le.trans_lt hδ
  obtain ⟨hUnit, hbound⟩ := leastSquares_error_norm_le_of_gram_bound hY hZZ hgram_lt
  refine ⟨hUnit, hbound.trans ?_⟩
  have hcross_le := l2_opNorm_mul_transpose_sub_le Y Yhat Z Zhat
  have hnum_le : ‖Yhat * Zhatᵀ - Y * Zᵀ‖ + ‖Θ‖ * ‖Zhat * Zhatᵀ - Z * Zᵀ‖ ≤
      ‖Yhat - Y‖ * ‖Zhat - Z‖ + ‖Yhat - Y‖ * ‖Z‖ + ‖Y‖ * ‖Zhat - Z‖ +
        ‖Θ‖ * (‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖)) :=
    add_le_add hcross_le (mul_le_mul_of_nonneg_left hgram_le (norm_nonneg Θ))
  have hden_pos : 0 < (Z * Zᵀ).lambdaMin - ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖) :=
    sub_pos.mpr hδ
  have hden_le : (Z * Zᵀ).lambdaMin - ‖Zhat - Z‖ * (‖Zhat - Z‖ + 2 * ‖Z‖) ≤
      (Z * Zᵀ).lambdaMin - ‖Zhat * Zhatᵀ - Z * Zᵀ‖ :=
    sub_le_sub_left hgram_le _
  exact div_le_div₀ (by positivity) hnum_le hden_pos hden_le

end LeastSquaresPerturbation

/-! ### 4. Sum and Product Probability Union Bounds -/

section ProbabilityUnionBounds

variable {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- **Weighted sum probability union bound** (`≥` threshold): if `∑ i ∈ s, p i = 1`, then
`μ.real {ω | ε ≤ ∑ i ∈ s, Y i ω} ≤ ∑ i ∈ s, μ.real {ω | p i * ε ≤ Y i ω}`. -/
theorem measureReal_sum_ge_le {s : Finset ι} (Y : ι → Ω → ℝ) {p : ι → ℝ}
    (hp : ∑ i ∈ s, p i = 1) (ε : ℝ) :
    μ.real {ω | ε ≤ ∑ i ∈ s, Y i ω} ≤ ∑ i ∈ s, μ.real {ω | p i * ε ≤ Y i ω} := by
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    norm_num at hp
  have hsub : {ω | ε ≤ ∑ i ∈ s, Y i ω} ⊆ ⋃ i ∈ s, {ω | p i * ε ≤ Y i ω} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hlt : ∑ i ∈ s, Y i ω < ∑ i ∈ s, p i * ε :=
      Finset.sum_lt_sum_of_nonempty hs hnot
    rw [← Finset.sum_mul, hp, one_mul] at hlt
    exact not_lt_of_ge hω hlt
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le s _)

/-- **Weighted sum probability union bound** (`>` threshold): if `∑ i ∈ s, p i = 1`, then
`μ.real {ω | ε < ∑ i ∈ s, Y i ω} ≤ ∑ i ∈ s, μ.real {ω | p i * ε < Y i ω}`. -/
theorem measureReal_sum_gt_le {s : Finset ι} (Y : ι → Ω → ℝ) {p : ι → ℝ}
    (hp : ∑ i ∈ s, p i = 1) (ε : ℝ) :
    μ.real {ω | ε < ∑ i ∈ s, Y i ω} ≤ ∑ i ∈ s, μ.real {ω | p i * ε < Y i ω} := by
  have hsub : {ω | ε < ∑ i ∈ s, Y i ω} ⊆ ⋃ i ∈ s, {ω | p i * ε < Y i ω} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hle : ∑ i ∈ s, Y i ω ≤ ∑ i ∈ s, p i * ε :=
      Finset.sum_le_sum hnot
    rw [← Finset.sum_mul, hp, one_mul] at hle
    exact not_lt_of_ge hle hω
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le s _)

/-- **Uniform sum probability union bound**: for a nonempty finite index set `s`,
`μ.real {ω | ε ≤ ∑ i ∈ s, Y i ω} ≤ ∑ i ∈ s, μ.real {ω | ε / (s.card : ℝ) ≤ Y i ω}`. -/
theorem measureReal_sum_ge_le_div_card {s : Finset ι} (hs : s.Nonempty) (Y : ι → Ω → ℝ)
    (ε : ℝ) :
    μ.real {ω | ε ≤ ∑ i ∈ s, Y i ω} ≤ ∑ i ∈ s, μ.real {ω | ε / (s.card : ℝ) ≤ Y i ω} := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hp : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  simpa only [inv_mul_eq_div] using measureReal_sum_ge_le μ Y hp ε

/-- **Two-term product probability union bound** for nonnegative random variables:
`μ.real {ω | ε₁ * ε₂ ≤ Y₁ ω * Y₂ ω} ≤ μ.real {ω | ε₁ ≤ Y₁ ω} + μ.real {ω | ε₂ ≤ Y₂ ω}`. -/
theorem measureReal_mul_ge_le {Y₁ Y₂ : Ω → ℝ} (hY₁ : ∀ ω, 0 ≤ Y₁ ω) (hY₂ : ∀ ω, 0 ≤ Y₂ ω)
    (ε₁ ε₂ : ℝ) :
    μ.real {ω | ε₁ * ε₂ ≤ Y₁ ω * Y₂ ω} ≤
      μ.real {ω | ε₁ ≤ Y₁ ω} + μ.real {ω | ε₂ ≤ Y₂ ω} := by
  have hsub : {ω | ε₁ * ε₂ ≤ Y₁ ω * Y₂ ω} ⊆ {ω | ε₁ ≤ Y₁ ω} ∪ {ω | ε₂ ≤ Y₂ ω} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hlt : Y₁ ω * Y₂ ω < ε₁ * ε₂ :=
      mul_lt_mul'' hnot.1 hnot.2 (hY₁ ω) (hY₂ ω)
    exact not_lt_of_ge hω hlt
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)

/-- Square-root specialization of `measureReal_mul_ge_le`: for nonnegative `Y₁, Y₂` and `0 ≤ ε`,
`μ.real {ω | ε ≤ Y₁ ω * Y₂ ω} ≤
  μ.real {ω | Real.sqrt ε ≤ Y₁ ω} + μ.real {ω | Real.sqrt ε ≤ Y₂ ω}`. -/
theorem measureReal_mul_ge_le_sqrt {Y₁ Y₂ : Ω → ℝ} (hY₁ : ∀ ω, 0 ≤ Y₁ ω) (hY₂ : ∀ ω, 0 ≤ Y₂ ω)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ Y₁ ω * Y₂ ω} ≤
      μ.real {ω | Real.sqrt ε ≤ Y₁ ω} + μ.real {ω | Real.sqrt ε ≤ Y₂ ω} := by
  simpa only [Real.mul_self_sqrt hε] using
    measureReal_mul_ge_le μ hY₁ hY₂ (Real.sqrt ε) (Real.sqrt ε)

end ProbabilityUnionBounds

/-! ### 5. Covering Number of the Euclidean Unit Sphere and Closed-Ball Lower Bound -/

section SphereCoveringNumber

variable {d : Type*} [Fintype d]

/-- **Volumetric upper bound on the internal covering number of the Euclidean unit sphere**:
for `0 < γ`,
`Metric.coveringNumber γ (Metric.sphere (0 : EuclideanSpace ℝ d) 1) ≤
  (Nat.floor ((2 / (γ : ℝ) + 1) ^ Fintype.card d) : ℕ∞)`. -/
theorem coveringNumber_unitSphere_le {γ : ℝ≥0} (hγ : 0 < γ) :
    Metric.coveringNumber γ (Metric.sphere (0 : EuclideanSpace ℝ d) 1) ≤
      (Nat.floor ((2 / (γ : ℝ) + 1) ^ Fintype.card d) : ℕ∞) := by
  have h := SoftplusNetwork.coveringNumber_le_of_subset_closedBall
    (E := EuclideanSpace ℝ d) (A := Metric.sphere (0 : EuclideanSpace ℝ d) 1)
    (R := 1) zero_le_one Metric.sphere_subset_closedBall hγ
  simpa only [mul_one, finrank_euclideanSpace] using h

/-- **Existence of an explicit finite $\gamma$-net on the Euclidean unit sphere**:
for any `γ > 0`, there exists a finite subset `N : Finset (EuclideanSpace ℝ d)` of the unit sphere
that $\gamma$-covers `Metric.sphere (0 : EuclideanSpace ℝ d) 1` and satisfies
`(N.card : ℝ) ≤ (2 / γ + 1) ^ Fintype.card d`. -/
theorem exists_finset_unitSphere_net {γ : ℝ} (hγ : 0 < γ) :
    ∃ N : Finset (EuclideanSpace ℝ d),
      (∀ v ∈ N, ‖v‖ = 1) ∧
      (∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ d) 1, ∃ v ∈ N, ‖u - v‖ ≤ γ) ∧
      (N.card : ℝ) ≤ (2 / γ + 1) ^ Fintype.card d := by
  classical
  let γnn : ℝ≥0 := ⟨γ, hγ.le⟩
  have hγnn : 0 < γnn := hγ
  have hcov_le := coveringNumber_unitSphere_le (d := d) hγnn
  have hne_top : Metric.coveringNumber γnn (Metric.sphere (0 : EuclideanSpace ℝ d) 1) ≠ ⊤ :=
    ne_of_lt (hcov_le.trans_lt (WithTop.coe_lt_top _))
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hne_top
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_⟩
  · intro v hv
    have hvC : v ∈ C := hC_fin.mem_toFinset.mp hv
    simpa using hC_sub hvC
  · intro u hu
    obtain ⟨v, hvC, huv⟩ := hC_cov hu
    refine ⟨v, hC_fin.mem_toFinset.mpr hvC, ?_⟩
    change edist u v ≤ (γnn : ℝ≥0∞) at huv
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal] at huv
    exact (ENNReal.ofReal_le_ofReal_iff hγ.le).mp huv
  · have hcard_nat : hC_fin.toFinset.card ≤ Nat.floor ((2 / γ + 1) ^ Fintype.card d) := by
      rw [← Nat.cast_le (α := ℕ∞), ← hC_fin.encard_eq_coe_toFinset_card, hC_card]
      exact hcov_le
    exact (Nat.cast_le.mpr hcard_nat).trans (Nat.floor_le (by positivity))

/-- **Erratum counterexample at `d = Fin 1`**: the 1D unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` consists of the two points `±e₀`, so for every
`γ : ℝ≥0` with `0 < (γ : ℝ)` and `(γ : ℝ) < 1 / 2`, its covering number is at most `2` while
`2 < (1 / (γ : ℝ)) ^ Fintype.card (Fin 1)`, refuting the lower bound `(1 / γ) ^ d` on the unit
sphere at `d = Fin 1`. -/
theorem unitSphere_coveringNumber_lower_bound_counterexample_fin_one
    {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) :
    Metric.coveringNumber γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ≤ 2 ∧
      (2 : ℝ) < (1 / (γ : ℝ)) ^ Fintype.card (Fin 1) := by
  let ePos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let eNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  let N₀ : Finset (EuclideanSpace ℝ (Fin 1)) := {ePos, eNeg}
  have hePos : ePos ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [ePos, EuclideanSpace.single, PiLp.norm_single]
  have heNeg : eNeg ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [eNeg, EuclideanSpace.single, PiLp.norm_single]
  have hsub : (N₀ : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx
    simp only [N₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hePos
    · exact heNeg
  have hcov : Metric.IsCover γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (N₀ : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro u hu
    have hu1 : |u 0| = 1 := by
      have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      have hnorm : ‖u‖ = 1 := by simpa using hu
      rw [hnorm, one_pow] at hsq
      have habs := congrArg Real.sqrt hsq
      rw [Real.sqrt_one, Real.sqrt_sq_eq_abs] at habs
      exact habs.symm
    rcases abs_eq (zero_le_one' ℝ) |>.mp hu1 with hu0 | hu0
    · have hueq : u = ePos := by
        ext i; fin_cases i; simp [ePos, hu0]
      refine ⟨ePos, by simp [N₀], ?_⟩
      simp [hueq]
    · have hueq : u = eNeg := by
        ext i; fin_cases i; simp [eNeg, hu0]
      refine ⟨eNeg, by simp [N₀], ?_⟩
      simp [hueq]
  refine ⟨?_, ?_⟩
  · calc Metric.coveringNumber γ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        ≤ (N₀ : Set (EuclideanSpace ℝ (Fin 1))).encard :=
          hcov.coveringNumber_le_encard hsub
      _ = (N₀.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard N₀
      _ ≤ 2 := by
          have : N₀.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          exact_mod_cast this
  · rw [Fintype.card_fin, pow_one, lt_div_iff₀ hγ0]
    linarith

/-- **Repaired volumetric lower bound on the unit closed ball**: any finite $\gamma$-covering `N`
(`0 < γ`) of the Euclidean unit closed ball `Metric.closedBall (0 : EuclideanSpace ℝ d) 1` satisfies
`(1 / γ) ^ Fintype.card d ≤ (N.card : ℝ)`. -/
theorem closedBall_finset_cover_card_ge {γ : ℝ} (hγ : 0 < γ)
    {N : Finset (EuclideanSpace ℝ d)}
    (hcov : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) 1, ∃ v ∈ N, ‖u - v‖ ≤ γ) :
    (1 / γ) ^ Fintype.card d ≤ (N.card : ℝ) := by
  let μ : Measure (EuclideanSpace ℝ d) := Measure.addHaar
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ d) 1 ⊆
      ⋃ v ∈ N, Metric.closedBall v γ := by
    intro u hu
    obtain ⟨v, hvN, huv⟩ := hcov u hu
    exact Set.mem_iUnion₂.mpr ⟨v, hvN, by simpa [dist_eq_norm] using huv⟩
  have hmeas : μ (Metric.closedBall (0 : EuclideanSpace ℝ d) 1) ≤
      ∑ v ∈ N, μ (Metric.closedBall v γ) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le N _)
  rw [Measure.addHaar_closedBall μ 0 zero_le_one] at hmeas
  simp_rw [Measure.addHaar_closedBall μ _ hγ.le, finrank_euclideanSpace, one_pow,
    ENNReal.ofReal_one, one_mul, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas
  have hball_ne0 : μ (Metric.ball (0 : EuclideanSpace ℝ d) 1) ≠ 0 :=
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne'
  have hball_ne_top : μ (Metric.ball (0 : EuclideanSpace ℝ d) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hcancel : (1 : ℝ≥0∞) ≤ (N.card : ℝ≥0∞) * ENNReal.ofReal (γ ^ Fintype.card d) := by
    have hmeas' : (1 : ℝ≥0∞) * μ (Metric.ball (0 : EuclideanSpace ℝ d) 1) ≤
        ((N.card : ℝ≥0∞) * ENNReal.ofReal (γ ^ Fintype.card d)) *
          μ (Metric.ball (0 : EuclideanSpace ℝ d) 1) := by
      simpa only [one_mul] using hmeas
    exact (ENNReal.mul_le_mul_iff_left hball_ne0 hball_ne_top).mp hmeas'
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
  have hpow_pos : 0 < γ ^ Fintype.card d := pow_pos hγ _
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hpow_pos]
  linarith

end SphereCoveringNumber

end Papers.arxiv_2106_16078
