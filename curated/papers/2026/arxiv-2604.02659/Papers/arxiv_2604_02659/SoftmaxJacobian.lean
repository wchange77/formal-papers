module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Pourkamali-Anaraki, "Low-Rank
   Compression of Pretrained Models via Randomized Subspace Iteration", arXiv:2604.02659 (v1),
   https://arxiv.org/abs/2604.02659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Jacobian Matrix and $\ell^\infty$-Lipschitz Bound of the Softmax Map

This module formalizes the differential and Lipschitz properties of the softmax map
$\sigma : \mathbb{R}^\iota \to \mathbb{R}^\iota$,
$\sigma_i(u) = \exp(u_i) / \sum_{j \in \iota} \exp(u_j)$ (`Finset.univ.softmax`):

1. **Jacobian matrix formula (`softmaxJacobianMatrix`)**:
   $$J_\sigma(u) = \mathrm{diag}(\sigma(u)) - \sigma(u)\sigma(u)^T,$$
   with diagonal entries $\sigma_i(u)(1 - \sigma_i(u))$ and off-diagonal entries
   $-\sigma_i(u)\sigma_j(u)$, matching the coordinate partial derivatives
   $\partial \sigma_i(u) / \partial u_j = \sigma_i(u)(\delta_{ij} - \sigma_j(u))$ and the full
   Fréchet derivative `Convexity.softmaxDerivCLM u`.
2. **Row $\ell^1$-norm bound**: for every $u \in \mathbb{R}^\iota$ and every index $i$,
   $$\sum_{j \in \iota} |(J_\sigma(u))_{ij}| = 2 \sigma_i(u)(1 - \sigma_i(u)) \le \frac{1}{2}.$$
3. **Global $\ell^\infty$-Lipschitz continuity**: for all $u, v \in \mathbb{R}^\iota$,
   $$\|\sigma(v) - \sigma(u)\|_\infty \le \frac{1}{2} \|v - u\|_\infty.$$

## Main declarations

* `Papers.arxiv_2604_02659.softmaxJacobianMatrix`, `softmaxJacobianMatrix_def`,
  `softmaxJacobianMatrix_apply`, `softmaxJacobianMatrix_apply_diag`,
  `softmaxJacobianMatrix_apply_ne`: the Jacobian matrix
  $\mathrm{diag}(\sigma(u)) - \sigma(u)\sigma(u)^T$ and its entry formulas.
* `Papers.arxiv_2604_02659.mulVec_softmaxJacobianMatrix`,
  `hasFDerivAt_softmax_matrix`, `fderiv_softmax_coord_single`: identification of
  `softmaxJacobianMatrix u` with the Fréchet derivative of `Finset.univ.softmax` at `u` and
  its coordinate partial derivatives.
* `Papers.arxiv_2604_02659.sum_abs_softmaxJacobianMatrix_row`,
  `sum_abs_softmaxJacobianMatrix_row_le_half`: exact row $\ell^1$-norm formula
  $2\sigma_i(u)(1 - \sigma_i(u))$ and its uniform upper bound $1/2$.
* `Papers.arxiv_2604_02659.abs_softmax_sub_le_half_norm_sub`,
  `norm_softmax_sub_le_half_norm_sub`: coordinatewise and $\ell^\infty$-norm $1/2$-Lipschitz
  bounds for `Finset.univ.softmax`.

## Source correspondence

Formalizes the softmax differential analysis from `arXiv:2604.02659v1`
(`example_doublecolumn.tex`):

* Lemma (Jacobian of the softmax map, lines 268–317) ->
  `softmaxJacobianMatrix`, `fderiv_softmax_coord_single`, `mulVec_softmaxJacobianMatrix`,
  `hasFDerivAt_softmax_matrix`.
* Proof of Theorem 3.1 (Eq. (3.11), lines 381–412) ->
  `sum_abs_softmaxJacobianMatrix_row`, `sum_abs_softmaxJacobianMatrix_row_le_half`.
* Proof of Theorem 3.1 (Eq. (3.12), lines 413–438) ->
  `abs_softmax_sub_le_half_norm_sub`, `norm_softmax_sub_le_half_norm_sub`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_02659

open scoped Matrix

public section

section SoftmaxJacobian

variable {ι : Type*} [Fintype ι]

/-- The Jacobian matrix $J_\sigma(u) = \mathrm{diag}(\sigma(u)) - \sigma(u)\sigma(u)^T$
of the softmax map $\sigma(u) = \text{Finset.univ.softmax } u$ on `ι → ℝ`. -/
@[expose] noncomputable def softmaxJacobianMatrix [DecidableEq ι] (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (Finset.univ.softmax u) -
    Matrix.vecMulVec (Finset.univ.softmax u) (Finset.univ.softmax u)

/-- Definitional expansion of `softmaxJacobianMatrix`. -/
theorem softmaxJacobianMatrix_def [DecidableEq ι] (u : ι → ℝ) :
    softmaxJacobianMatrix u =
      Matrix.diagonal (Finset.univ.softmax u) -
        Matrix.vecMulVec (Finset.univ.softmax u) (Finset.univ.softmax u) :=
  rfl

/-- Entry `(i, j)` of `softmaxJacobianMatrix u` equals
$\sigma_i(u)(\delta_{ij} - \sigma_j(u))$. -/
theorem softmaxJacobianMatrix_apply [DecidableEq ι] (u : ι → ℝ) (i j : ι) :
    softmaxJacobianMatrix u i j =
      Finset.univ.softmax u i * ((if i = j then (1 : ℝ) else 0) - Finset.univ.softmax u j) := by
  by_cases hij : i = j
  · subst hij
    simp [softmaxJacobianMatrix_def, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply]
    ring
  · simp [softmaxJacobianMatrix_def, Matrix.vecMulVec_apply, hij]

/-- Diagonal entry `(i, i)` of `softmaxJacobianMatrix u` equals
$\sigma_i(u)(1 - \sigma_i(u))$. -/
@[simp, grind =]
theorem softmaxJacobianMatrix_apply_diag [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    softmaxJacobianMatrix u i i = Finset.univ.softmax u i * (1 - Finset.univ.softmax u i) := by
  simp [softmaxJacobianMatrix_apply]

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `softmaxJacobianMatrix u` equals
$-\sigma_i(u)\sigma_j(u)$. -/
@[simp, grind =]
theorem softmaxJacobianMatrix_apply_ne [DecidableEq ι] (u : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    softmaxJacobianMatrix u i j = -(Finset.univ.softmax u i * Finset.univ.softmax u j) := by
  simp [softmaxJacobianMatrix_apply, hij]

/-- Matrix-vector multiplication by `softmaxJacobianMatrix u` coincides with the Fréchet
differential `Convexity.softmaxDerivCLM u`. -/
theorem mulVec_softmaxJacobianMatrix [DecidableEq ι] (u w : ι → ℝ) :
    softmaxJacobianMatrix u *ᵥ w = Convexity.softmaxDerivCLM u w := by
  ext i
  simp only [Matrix.mulVec, dotProduct, softmaxJacobianMatrix_apply,
    Convexity.softmaxDerivCLM_apply]
  have hsum :
      (∑ j : ι,
          Finset.univ.softmax u i *
            ((if i = j then (1 : ℝ) else 0) - Finset.univ.softmax u j) * w j) =
        Finset.univ.softmax u i *
          ((∑ j : ι, (if i = j then (1 : ℝ) else 0) * w j) -
            ∑ j : ι, Finset.univ.softmax u j * w j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  simp

/-- `Finset.univ.softmax` has Fréchet derivative given by left multiplication with
`softmaxJacobianMatrix u` at every `u : ι → ℝ` (`[Nonempty ι]`). -/
theorem hasFDerivAt_softmax_matrix [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) :
    HasFDerivAt (Finset.univ.softmax : (ι → ℝ) → (ι → ℝ))
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (softmaxJacobianMatrix u))) u := by
  refine (Convexity.hasFDerivAt_softmax u).congr_fderiv ?_
  ext w i
  exact congrFun (mulVec_softmaxJacobianMatrix u w).symm i

/-- The `j`-th partial derivative of the `i`-th softmax coordinate at `u` equals
$\sigma_i(u)(\delta_{ij} - \sigma_j(u))$. -/
theorem fderiv_softmax_coord_single [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (i j : ι) :
    fderiv ℝ (fun x : ι → ℝ ↦ Finset.univ.softmax x i) u (Pi.single j 1) =
      Finset.univ.softmax u i * ((if i = j then (1 : ℝ) else 0) - Finset.univ.softmax u j) := by
  have hcoord : HasFDerivAt (fun x : ι → ℝ ↦ Finset.univ.softmax x i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (Convexity.softmaxDerivCLM u)) u :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt).comp u
      (Convexity.hasFDerivAt_softmax u)
  rw [hcoord.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ← mulVec_softmaxJacobianMatrix, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  exact softmaxJacobianMatrix_apply u i j

/-- Exact row $\ell^1$-norm of `softmaxJacobianMatrix u`: for every `[Nonempty ι]` and row `i`,
$$\sum_{j \in \iota} |(J_\sigma(u))_{ij}| = 2 \sigma_i(u)(1 - \sigma_i(u)).$$ -/
theorem sum_abs_softmaxJacobianMatrix_row [DecidableEq ι] [Nonempty ι] (u : ι → ℝ) (i : ι) :
    ∑ j : ι, |softmaxJacobianMatrix u i j| =
      2 * Finset.univ.softmax u i * (1 - Finset.univ.softmax u i) := by
  have hpi_nonneg : 0 ≤ Finset.univ.softmax u i := Finset.softmax_nonneg Finset.univ u i
  have hpi_le_one : Finset.univ.softmax u i ≤ 1 :=
    Finset.softmax_le_one u (Finset.mem_univ i)
  have hsum_all : ∑ j : ι, Finset.univ.softmax u j = 1 :=
    Finset.sum_softmax Finset.univ_nonempty u
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [softmaxJacobianMatrix_apply_diag,
    abs_of_nonneg (mul_nonneg hpi_nonneg (sub_nonneg.mpr hpi_le_one))]
  have herase :
      ∑ j ∈ Finset.univ.erase i, |softmaxJacobianMatrix u i j| =
        Finset.univ.softmax u i * ∑ j ∈ Finset.univ.erase i, Finset.univ.softmax u j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hpj_nonneg : 0 ≤ Finset.univ.softmax u j := Finset.softmax_nonneg Finset.univ u j
    rw [softmaxJacobianMatrix_apply_ne u hij, abs_neg,
      abs_of_nonneg (mul_nonneg hpi_nonneg hpj_nonneg)]
  have hsum_erase :
      ∑ j ∈ Finset.univ.erase i, Finset.univ.softmax u j = 1 - Finset.univ.softmax u i := by
    have h := Finset.add_sum_erase Finset.univ (Finset.univ.softmax u) (Finset.mem_univ i)
    linarith
  rw [herase, hsum_erase]
  ring

/-- Uniform upper bound on the row $\ell^1$-norm of `softmaxJacobianMatrix u`: for every
`[Nonempty ι]`, `u : ι → ℝ`, and `i : ι`,
$$\sum_{j \in \iota} |(J_\sigma(u))_{ij}| \le \frac{1}{2}.$$ -/
theorem sum_abs_softmaxJacobianMatrix_row_le_half [DecidableEq ι] [Nonempty ι]
    (u : ι → ℝ) (i : ι) :
    ∑ j : ι, |softmaxJacobianMatrix u i j| ≤ 1 / 2 := by
  rw [sum_abs_softmaxJacobianMatrix_row]
  have hsq : 0 ≤ (Finset.univ.softmax u i - 1 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Coordinatewise $1/2$-Lipschitz bound for `Finset.univ.softmax`: for all `u v : ι → ℝ` and
every `i : ι`, $|\sigma_i(v) - \sigma_i(u)| \le \frac{1}{2} \|v - u\|_\infty$. -/
theorem abs_softmax_sub_le_half_norm_sub [Nonempty ι] (u v : ι → ℝ) (i : ι) :
    |Finset.univ.softmax v i - Finset.univ.softmax u i| ≤ 1 / 2 * ‖v - u‖ := by
  classical
  let seg : ℝ → (ι → ℝ) := fun t ↦ u + t • (v - u)
  let g : ℝ → ℝ := fun t ↦ Finset.univ.softmax (seg t) i
  let g' : ℝ → ℝ := fun t ↦ Convexity.softmaxDerivCLM (seg t) (v - u) i
  have hseg : ∀ t : ℝ, HasDerivAt seg (v - u) t := fun t ↦ by
    simpa [seg] using ((hasDerivAt_id t).smul_const (v - u)).const_add u
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have hcoord : HasFDerivAt (fun x : ι → ℝ ↦ Finset.univ.softmax x i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
          (Convexity.softmaxDerivCLM (seg t))) (seg t) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt).comp (seg t)
        (Convexity.hasFDerivAt_softmax (seg t))
    exact (hcoord.comp_hasDerivAt t (hseg t)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ 1 / 2 * ‖v - u‖ := by
    intro t _
    rw [Real.norm_eq_abs]
    have hmul : g' t = ∑ j : ι, softmaxJacobianMatrix (seg t) i j * (v - u) j := by
      have hvec := congrFun (mulVec_softmaxJacobianMatrix (seg t) (v - u)) i
      simpa [g', Matrix.mulVec, dotProduct] using hvec.symm
    calc |g' t|
        = |∑ j : ι, softmaxJacobianMatrix (seg t) i j * (v - u) j| := by rw [hmul]
      _ ≤ ∑ j : ι, |softmaxJacobianMatrix (seg t) i j * (v - u) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |softmaxJacobianMatrix (seg t) i j| * |(v - u) j| := by
          simp only [abs_mul]
      _ ≤ ∑ j : ι, |softmaxJacobianMatrix (seg t) i j| * ‖v - u‖ := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v - u) j
      _ = (∑ j : ι, |softmaxJacobianMatrix (seg t) i j|) * ‖v - u‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 / 2 * ‖v - u‖ :=
          mul_le_mul_of_nonneg_right (sum_abs_softmaxJacobianMatrix_row_le_half (seg t) i)
            (norm_nonneg _)
  have h1 : g 1 = Finset.univ.softmax v i := by simp [g, seg]
  have h0 : g 0 = Finset.univ.softmax u i := by simp [g, seg]
  simpa only [Real.norm_eq_abs, h1, h0] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hg hbound

/-- Global $\ell^\infty$-Lipschitz bound for `Finset.univ.softmax`: for all `u v : ι → ℝ`,
$$\|\sigma(v) - \sigma(u)\|_\infty \le \frac{1}{2} \|v - u\|_\infty.$$ -/
theorem norm_softmax_sub_le_half_norm_sub [Nonempty ι] (u v : ι → ℝ) :
    ‖Finset.univ.softmax v - Finset.univ.softmax u‖ ≤ 1 / 2 * ‖v - u‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using abs_softmax_sub_le_half_norm_sub u v i

end SoftmaxJacobian

end

end Papers.arxiv_2604_02659
