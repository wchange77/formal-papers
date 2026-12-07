module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Virtual Parameter
   Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning Enhancement",
   arXiv:2602.19169 (v1), https://arxiv.org/abs/2602.19169v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19169.PolicyVerification

/-!
# Virtual Parameter Sharpening: Theoretical Analysis of Spectral Bounds, Rank, and Projections

This module formalizes Section 4 of
*Virtual Parameter Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning
Enhancement* (`arXiv:2602.19169v1`), including:

1. **Perturbation Spectral and Frobenius Bounds (Section 4.1, Proposition 4.1 & Corollary 4.2,
   Equations 18–23)**:
   - Dominance of the Frobenius norm over the spectral ($L^2$ operator) norm:
     $\|M\|_2 \leq \|M\|_F$.
   - Rank-1 sum decomposition
     $\tilde{A}\tilde{B}^\top = \sum_{c=1}^r \tilde{A}_{:,c}\tilde{B}_{:,c}^\top$
     (Equation 19) and the unconditional triangle-inequality bound
     $\|\tilde{A}\tilde{B}^\top\|_2 \leq \|\tilde{A}\tilde{B}^\top\|_F \leq
     \sum_{c=1}^r \|\tilde{A}_{:,c}\|_2 \|\tilde{B}_{:,c}\|_2 \leq r \cdot \tau$ (Equation 20).
   - Exact Frobenius Gram expansion
     $\|\tilde{A}\tilde{B}^\top\|_F^2 =
     \sum_{c,c'} (\tilde{A}_{:,c}^\top \tilde{A}_{:,c'})(\tilde{B}_{:,c}^\top \tilde{B}_{:,c'})$
     (Equation 21).
   - **Proposition 4.1 (`\label{prop:bound}`, Equations 18 & 22)**: Under the vanishing /
     nonpositive cross-term condition stated in the paper's proof (in particular whenever the
     columns of $A$ or the columns of $B$ are pairwise orthogonal),
     $\|\tilde{A}\tilde{B}^\top\|_2 \leq \|\tilde{A}\tilde{B}^\top\|_F \leq \sqrt{r} \cdot \tau$.
   - **Corollary 4.2 (Equation 23)**: Output perturbation bounds
     $\|\tilde{y} - y\|_2 \leq \gamma \sqrt{r} \tau \|x\|_2$ (under orthogonal columns /
     nonpositive cross-terms) and $\|\tilde{y} - y\|_2 \leq \gamma r \tau \|x\|_2$
     (unconditionally).
   - Compiling counterexamples on genuine SK-constructed selectors and orthogonal factors showing
     why the column-orthogonality condition in the proof of Proposition 4.1 and the direct
     operator bound $\|\tilde{A}\tilde{B}^\top\|_2$ in Corollary 4.2 are mathematically necessary
     (`README.md#formalization-notes`).
2. **Effective Rank and Expressiveness (Section 4.2, Proposition 4.3)**:
   - **Proposition 4.3**: For $(U, V)$ constructed by the SK builder with $r$ distinct selected
     indices, $U^\top U = I_r$, $V^\top V = I_r$, the columns of $U$ and $V$ are linearly
     independent, and $\mathrm{rank}(U) = \mathrm{rank}(V) = r$.
   - The effective perturbation $\Delta W$ has rank at most $r$.
3. **Connection to Projection Operators (Section 4.3, Equations 24–25)**:
   - Orthogonal projection properties and diagonal structure of $\Pi_U = U U^\top$ and
     $\Pi_V = V V^\top$ (Equation 24).
   - General projection sandwich identity $V U^\top = \Pi_V (V U^\top) \Pi_U$ and the coincident
     selection specialization $\Delta W = \gamma W^\top \Pi_V \Pi_U W = \gamma (P_V W)^\top (P_U W)$
     (Equation 25), together with a counterexample when $\mathcal{I}_{\mathrm{in}} \neq
     \mathcal{I}_{\mathrm{out}}$.
4. **Joint Intended-Domain Non-Vacuity Verification**:
   - Concrete $N = 2, d_{\mathrm{in}} = 3, d_{\mathrm{out}} = 3, r = 2$ non-degenerate layer
     witness jointly satisfying all builder, spectral clipping, policy, and rank hypotheses.

## Main declarations

* `Papers.arxiv_2602_19169.spectralNorm_le_frobeniusNorm`: $\|M\|_2 \leq \|M\|_F$.
* `Papers.arxiv_2602_19169.mul_transpose_eq_sum_vecMulVec`: Rank-1 decomposition (Equation 19).
* `Papers.arxiv_2602_19169.spectralNorm_spectralClip_le_rank_mul_tau`: Unconditional spectral
  bound $\|\tilde{A}\tilde{B}^\top\|_2 \leq r \cdot \tau$ (Equation 20).
* `Papers.arxiv_2602_19169.frobeniusNorm_sq_mul_transpose_eq_sum_dotProduct`: Frobenius Gram
  identity (Equation 21).
* `Papers.arxiv_2602_19169.spectralNorm_spectralClip_le_sqrt_rank_mul_tau`,
  `Papers.arxiv_2602_19169.spectralNorm_spectralClip_le_sqrt_rank_of_orthogonalCols`:
  Proposition 4.1 (`\label{prop:bound}`, Equations 18 & 22).
* `Papers.arxiv_2602_19169.vecL2Norm_vpsForwardVec_sub_base_le_sqrt_rank`,
  `Papers.arxiv_2602_19169.vecL2Norm_vpsForwardVec_sub_base_le_rank`: Corollary 4.2
  (Equation 23).
* `Papers.arxiv_2602_19169.rank_oneHotSelector`,
  `Papers.arxiv_2602_19169.rank_skBuilder_selectors`,
  `Papers.arxiv_2602_19169.rank_effectivePerturbationWeight_le`: Proposition 4.3 and effective
  perturbation rank bound (Section 4.2).
* `Papers.arxiv_2602_19169.selectorProj`,
  `Papers.arxiv_2602_19169.selectorProj_oneHotSelector_eq_diagonal`,
  `Papers.arxiv_2602_19169.effectivePerturbationSquare_eq_proj_of_same_selector`: Projection
  operator identities (Section 4.3, Equations 24–25).

## Source correspondence

* `sec:theory`, `prop:bound` (`vps_arxiv_paper.tex:429-497`)

## Formalization Notes

See `README.md#formalization-notes` and Section 4 below for compiling counterexamples to:
1. Proposition 4.1 when the column-orthogonality hypothesis used on line 458 of its proof is
   omitted (`counterexample_prop_bound_without_orthogonality`).
2. The intermediate step $\|A\|_2 \|B\|_2 \leq \sqrt{r}\tau$ in Corollary 4.2 Equation (23) when
   column norms are unbalanced across factors (`counterexample_corollary_factor_norm_product`).
3. Equation (25) when $\mathcal{I}_{\mathrm{in}} \neq \mathcal{I}_{\mathrm{out}}$
   (`counterexample_proj_product_distinct_selectors`).
-/

@[expose] public section

open Matrix WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_2602_19169

noncomputable section

/-! ### 1. Perturbation Spectral and Frobenius Bounds (Section 4.1) -/

section PerturbationBound

variable {m n : Type*} [Fintype m] [Fintype n]
variable {d_in d_out r : ℕ}

/-- Matrix-vector Euclidean norm bound in terms of the Frobenius norm:
$\|M x\|_2 \leq \|M\|_F \|x\|_2$. -/
theorem vecL2Norm_mulVec_le_frobeniusNorm_mul (M : Matrix m n ℝ) (x : n → ℝ) :
    vecL2Norm (M *ᵥ x) ≤ frobeniusNorm M * vecL2Norm x := by
  have hsq : (vecL2Norm (M *ᵥ x)) ^ 2 ≤ (frobeniusNorm M * vecL2Norm x) ^ 2 := by
    rw [vecL2Norm_sq, mul_pow, frobeniusNorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := abs_dotProduct_le_vecL2Norm_mul (M i) x
    have hcs_sq : ((M *ᵥ x) i) ^ 2 ≤ (vecL2Norm (M i) * vecL2Norm x) ^ 2 := by
      rw [Matrix.mulVec, ← sq_abs ((M i) ⬝ᵥ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc
      ((M *ᵥ x) i) ^ 2 ≤ (vecL2Norm (M i) * vecL2Norm x) ^ 2 := hcs_sq
      _ = (∑ j : n, (M i j) ^ 2) * (vecL2Norm x) ^ 2 := by
        rw [mul_pow, vecL2Norm_sq]
  have hnonneg : 0 ≤ frobeniusNorm M * vecL2Norm x :=
    mul_nonneg (frobeniusNorm_nonneg M) (vecL2Norm_nonneg x)
  nlinarith [vecL2Norm_nonneg (M *ᵥ x)]

/-- **Equation (21), First Inequality**: The spectral ($L^2$ operator) norm of any real matrix is
bounded above by its Frobenius norm: $\|M\|_2 \leq \|M\|_F$. -/
theorem spectralNorm_le_frobeniusNorm [DecidableEq n] (M : Matrix m n ℝ) :
    spectralNorm M ≤ frobeniusNorm M :=
  spectralNorm_le_of_mulVec_le M (frobeniusNorm_nonneg M)
    (vecL2Norm_mulVec_le_frobeniusNorm_mul M)

/-- The Frobenius norm of a rank-1 outer product $u v^\top$ (`Matrix.vecMulVec u v`) equals the
product of the Euclidean vector norms $\|u\|_2 \|v\|_2$. -/
theorem frobeniusNorm_vecMulVec (u : m → ℝ) (v : n → ℝ) :
    frobeniusNorm (Matrix.vecMulVec u v) = vecL2Norm u * vecL2Norm v := by
  have hsq : (frobeniusNorm (Matrix.vecMulVec u v)) ^ 2 = (vecL2Norm u * vecL2Norm v) ^ 2 := by
    rw [frobeniusNorm_sq, mul_pow, vecL2Norm_sq, vecL2Norm_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.vecMulVec_apply]
    ring
  have hnonneg : 0 ≤ vecL2Norm u * vecL2Norm v :=
    mul_nonneg (vecL2Norm_nonneg u) (vecL2Norm_nonneg v)
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), hsq, Real.sqrt_sq hnonneg]

/-- The spectral norm of a rank-1 outer product $u v^\top$ is at most $\|u\|_2 \|v\|_2$. -/
theorem spectralNorm_vecMulVec_le [DecidableEq n] (u : m → ℝ) (v : n → ℝ) :
    spectralNorm (Matrix.vecMulVec u v) ≤ vecL2Norm u * vecL2Norm v :=
  (spectralNorm_le_frobeniusNorm _).trans_eq (frobeniusNorm_vecMulVec u v)

/-- **Equation (19) — Rank-1 Sum Decomposition**: Any factor product $A B^\top$ decomposes as a sum
of $r$ rank-1 outer products of the columns of $A$ and $B$:
$A B^\top = \sum_{c=1}^r A_{:, c} B_{:, c}^\top$. -/
theorem mul_transpose_eq_sum_vecMulVec (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) :
    A * Bᵀ = ∑ c : Fin r, Matrix.vecMulVec (fun i ↦ A i c) (fun j ↦ B j c) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- **Equation (20), First Inequality**: By the triangle inequality and rank-1 norm identity,
$\|A B^\top\|_2 \leq \sum_{c=1}^r \|A_{:, c}\|_2 \|B_{:, c}\|_2$. -/
theorem spectralNorm_mul_transpose_le_sum_colSigma (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) :
    spectralNorm (A * Bᵀ) ≤ ∑ c : Fin r, colSigma A B c := by
  rw [mul_transpose_eq_sum_vecMulVec]
  refine (spectralNorm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun c _ ↦ ?_
  exact spectralNorm_vecMulVec_le (fun i ↦ A i c) (fun j ↦ B j c)

/-- **Equation (20) — Unconditional Spectral Norm Bound after Per-Component Clipping**:
For any $A \in \mathbb{R}^{d_{\mathrm{in}} \times r}$,
$B \in \mathbb{R}^{d_{\mathrm{out}} \times r}$, and threshold $\tau > 0$, the clipped factors
$(\tilde{A}, \tilde{B}) = \mathrm{Clip}_\tau(A, B)$ satisfy
$\|\tilde{A}\tilde{B}^\top\|_2 \leq \sum_{c=1}^r \|\tilde{A}_{:,c}\|_2 \|\tilde{B}_{:,c}\|_2 \leq
r \cdot \tau$. -/
theorem spectralNorm_spectralClip_le_rank_mul_tau (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) ≤ (r : ℝ) * τ := by
  calc
    spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ)
      ≤ ∑ c : Fin r, colSigma (clipFactorA A B τ) (clipFactorB A B τ) c :=
        spectralNorm_mul_transpose_le_sum_colSigma _ _
    _ ≤ ∑ _c : Fin r, τ :=
        Finset.sum_le_sum fun c _ ↦ colSigma_spectralClip_le A B hτ c
    _ = (r : ℝ) * τ := by simp

/-- **Equation (21) — Frobenius Norm Gram Identity**:
$\|A B^\top\|_F^2 = \sum_{c=1}^r \sum_{c'=1}^r (A_{:,c}^\top A_{:,c'})(B_{:,c}^\top B_{:,c'})$. -/
theorem frobeniusNorm_sq_mul_transpose_eq_sum_dotProduct (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) :
    (frobeniusNorm (A * Bᵀ)) ^ 2 =
      ∑ c : Fin r, ∑ c' : Fin r,
        ((fun i ↦ A i c) ⬝ᵥ (fun i ↦ A i c')) * ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c')) := by
  rw [frobeniusNorm_sq]
  trans ∑ i : Fin d_in, ∑ c : Fin r, ∑ c' : Fin r,
    (A i c * A i c') * ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c'))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, sq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp only [dotProduct, ← Finset.sum_mul]

/-- Splitting $\|A B^\top\|_F^2$ into diagonal terms $\sum_{c=1}^r (\|A_{:,c}\|_2 \|B_{:,c}\|_2)^2$
and off-diagonal cross-terms ($c \neq c'$). -/
theorem frobeniusNorm_sq_mul_transpose_eq_diag_add_offDiag (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) :
    (frobeniusNorm (A * Bᵀ)) ^ 2 =
      (∑ c : Fin r, (colSigma A B c) ^ 2) +
        ∑ c : Fin r, ∑ c' : Fin r,
          if c = c' then 0
          else ((fun i ↦ A i c) ⬝ᵥ (fun i ↦ A i c')) * ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c')) := by
  rw [frobeniusNorm_sq_mul_transpose_eq_sum_dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hdiag : (colSigma A B c) ^ 2 =
      ∑ c' : Fin r, if c = c' then
        ((fun i ↦ A i c) ⬝ᵥ (fun i ↦ A i c')) * ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c'))
      else 0 := by
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, colSigma, mul_pow, vecL2Norm_sq_eq_dotProduct]
    · intro c' _ hc'
      exact ite_eq_right_iff.mpr fun h ↦ (hc' h.symm).elim
    · intro h
      exact (h (Finset.mem_univ c)).elim
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  split_ifs <;> ring

/-- Predicate asserting that the off-diagonal cross-terms in the Frobenius expansion of $A B^\top$
(Equation 21, line 458) are nonpositive. -/
def NonposCrossTerms (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) : Prop :=
  (∑ c : Fin r, ∑ c' : Fin r,
    if c = c' then 0
    else ((fun i ↦ A i c) ⬝ᵥ (fun i ↦ A i c')) * ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c'))) ≤ 0

lemma nonposCrossTerms_def (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) :
    NonposCrossTerms A B ↔
      (∑ c : Fin r, ∑ c' : Fin r,
        if c = c' then 0
        else ((fun i ↦ A i c) ⬝ᵥ (fun i ↦ A i c')) *
          ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c'))) ≤ 0 := Iff.rfl

/-- Predicate asserting that the columns of a matrix $M \in \mathbb{R}^{d \times r}$ are pairwise
orthogonal: for all $c \neq c'$, $M_{:, c}^\top M_{:, c'} = 0$. -/
def PairwiseOrthogonalCols {d : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  ∀ c c' : Fin r, c ≠ c' → (fun i ↦ M i c) ⬝ᵥ (fun i ↦ M i c') = 0

lemma pairwiseOrthogonalCols_def {d : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) :
    PairwiseOrthogonalCols M ↔
      ∀ c c' : Fin r, c ≠ c' → (fun i ↦ M i c) ⬝ᵥ (fun i ↦ M i c') = 0 := Iff.rfl

/-- If the columns of $A$ are pairwise orthogonal, the off-diagonal cross-terms vanish and
`NonposCrossTerms A B` holds. -/
theorem PairwiseOrthogonalCols.nonposCrossTerms_left {A : Matrix (Fin d_in) (Fin r) ℝ}
    (hA : PairwiseOrthogonalCols A) (B : Matrix (Fin d_out) (Fin r) ℝ) :
    NonposCrossTerms A B := by
  rw [NonposCrossTerms]
  refine le_of_eq ?_
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [hA c c' h, zero_mul]

/-- If the columns of $B$ are pairwise orthogonal, the off-diagonal cross-terms vanish and
`NonposCrossTerms A B` holds. -/
theorem PairwiseOrthogonalCols.nonposCrossTerms_right (A : Matrix (Fin d_in) (Fin r) ℝ)
    {B : Matrix (Fin d_out) (Fin r) ℝ} (hB : PairwiseOrthogonalCols B) :
    NonposCrossTerms A B := by
  rw [NonposCrossTerms]
  refine le_of_eq ?_
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [hB c c' h, mul_zero]

/-- Per-component spectral clipping preserves pairwise orthogonality of the columns of $A$. -/
theorem PairwiseOrthogonalCols.clipFactorA {A : Matrix (Fin d_in) (Fin r) ℝ}
    (hA : PairwiseOrthogonalCols A) (B : Matrix (Fin d_out) (Fin r) ℝ) (τ : ℝ) :
    PairwiseOrthogonalCols (Papers.arxiv_2602_19169.clipFactorA A B τ) := by
  intro c c' hne
  have hdot : (fun i ↦ Papers.arxiv_2602_19169.clipFactorA A B τ i c) ⬝ᵥ
      (fun i ↦ Papers.arxiv_2602_19169.clipFactorA A B τ i c') =
      ((fun i ↦ A i c) ⬝ᵥ (fun i ↦ A i c')) /
        (√(clipScale A B τ c) * √(clipScale A B τ c')) := by
    simp only [clipFactorA_apply, dotProduct, div_mul_div_comm, Finset.sum_div]
  rw [hdot, hA c c' hne, zero_div]

/-- Per-component spectral clipping preserves pairwise orthogonality of the columns of $B$. -/
theorem PairwiseOrthogonalCols.clipFactorB (A : Matrix (Fin d_in) (Fin r) ℝ)
    {B : Matrix (Fin d_out) (Fin r) ℝ} (hB : PairwiseOrthogonalCols B) (τ : ℝ) :
    PairwiseOrthogonalCols (Papers.arxiv_2602_19169.clipFactorB A B τ) := by
  intro c c' hne
  have hdot : (fun j ↦ Papers.arxiv_2602_19169.clipFactorB A B τ j c) ⬝ᵥ
      (fun j ↦ Papers.arxiv_2602_19169.clipFactorB A B τ j c') =
      ((fun j ↦ B j c) ⬝ᵥ (fun j ↦ B j c')) /
        (√(clipScale A B τ c) * √(clipScale A B τ c')) := by
    simp only [clipFactorB_apply, dotProduct, div_mul_div_comm, Finset.sum_div]
  rw [hdot, hB c c' hne, zero_div]

/-- **Equation (22) — Frobenius Norm Bound under Nonpositive Cross-Terms**:
When `NonposCrossTerms Ã B̃` holds for $(\tilde{A}, \tilde{B}) = \mathrm{Clip}_\tau(A, B)$ and
$\tau > 0$,
$\|\tilde{A}\tilde{B}^\top\|_F \leq
\sqrt{\sum_{c=1}^r (\|\tilde{A}_{:,c}\|_2 \|\tilde{B}_{:,c}\|_2)^2} \leq \sqrt{r} \cdot \tau$. -/
theorem frobeniusNorm_spectralClip_le_sqrt_rank_mul_tau (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hcross : NonposCrossTerms (clipFactorA A B τ) (clipFactorB A B τ)) :
    frobeniusNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) ≤ √(r : ℝ) * τ := by
  set A' := clipFactorA A B τ
  set B' := clipFactorB A B τ
  rw [NonposCrossTerms] at hcross
  have hsq : (frobeniusNorm (A' * B'ᵀ)) ^ 2 ≤ (√(r : ℝ) * τ) ^ 2 := by
    rw [frobeniusNorm_sq_mul_transpose_eq_diag_add_offDiag]
    have hdiag : (∑ c : Fin r, (colSigma A' B' c) ^ 2) ≤ (r : ℝ) * τ ^ 2 := by
      calc
        (∑ c : Fin r, (colSigma A' B' c) ^ 2) ≤ ∑ _c : Fin r, τ ^ 2 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          exact pow_le_pow_left₀ (colSigma_nonneg A' B' c) (colSigma_spectralClip_le A B hτ c) 2
        _ = (r : ℝ) * τ ^ 2 := by simp
    have hrhs : (√(r : ℝ) * τ) ^ 2 = (r : ℝ) * τ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    rw [hrhs]
    linarith [hcross]
  have hnonneg : 0 ≤ √(r : ℝ) * τ := mul_nonneg (Real.sqrt_nonneg _) hτ.le
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

/-- **Proposition 4.1 (`\label{prop:bound}`, Equations 18 & 22 — Spectral Norm Bound)**:
For factors $A \in \mathbb{R}^{d_{\mathrm{in}} \times r}$,
$B \in \mathbb{R}^{d_{\mathrm{out}} \times r}$, threshold $\tau > 0$, and
$(\tilde{A}, \tilde{B}) = \mathrm{Clip}_\tau(A, B)$, if the clipped factors have nonpositive
cross-terms (as holds whenever $A$ or $B$ has pairwise orthogonal columns), then
$\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{r} \cdot \tau$. -/
theorem spectralNorm_spectralClip_le_sqrt_rank_mul_tau (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hcross : NonposCrossTerms (clipFactorA A B τ) (clipFactorB A B τ)) :
    spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) ≤ √(r : ℝ) * τ :=
  (spectralNorm_le_frobeniusNorm _).trans
    (frobeniusNorm_spectralClip_le_sqrt_rank_mul_tau A B hτ hcross)

/-- **Proposition 4.1 Specialized to Pairwise Orthogonal Columns**:
If either $A$ or $B$ has pairwise orthogonal columns, then for $\tau > 0$ and
$(\tilde{A}, \tilde{B}) = \mathrm{Clip}_\tau(A, B)$,
$\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{r} \cdot \tau$. -/
theorem spectralNorm_spectralClip_le_sqrt_rank_of_orthogonalCols
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (horth : PairwiseOrthogonalCols A ∨ PairwiseOrthogonalCols B) :
    spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) ≤ √(r : ℝ) * τ := by
  refine spectralNorm_spectralClip_le_sqrt_rank_mul_tau A B hτ ?_
  rcases horth with hA | hB
  · exact (hA.clipFactorA B τ).nonposCrossTerms_left _
  · exact (hB.clipFactorB A τ).nonposCrossTerms_right _

/-- **Corollary 4.2 (Equation 23, Operator Form)**: For any input vector
$x \in \mathbb{R}^{d_{\mathrm{in}}}$, weight matrix $W$, factors $A, B$, and scaling coefficient
$\gamma \geq 0$, the output perturbation satisfies
$\|\tilde{y} - y\|_2 = \gamma \|(x A) B^\top\|_2 \leq \gamma \|x\|_2 \|A B^\top\|_2$. -/
theorem vecL2Norm_vpsForwardVec_sub_base_le_spectralNorm_mul_transpose
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin d_in → ℝ) :
    vecL2Norm (vpsForwardVec W A B γ x - baseForwardVec W x) ≤
      γ * vecL2Norm x * spectralNorm (A * Bᵀ) := by
  rw [vpsForwardVec_sub_baseForwardVec, vecL2Norm_smul, abs_of_nonneg hγ,
    vpsPerturbationVec_eq_vecMul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (vecL2Norm_vecMul_le_spectralNorm x (A * Bᵀ)) hγ

/-- **Corollary 4.2 (Equation 23, Factor Submultiplicative Form)**: For $\gamma \geq 0$,
$\|\tilde{y} - y\|_2 = \gamma \|(x A) B^\top\|_2 \leq \gamma \|x\|_2 \|A\|_2 \|B\|_2$. -/
theorem vecL2Norm_vpsForwardVec_sub_base_le_mul_spectralNorm
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin d_in → ℝ) :
    vecL2Norm (vpsForwardVec W A B γ x - baseForwardVec W x) ≤
      γ * vecL2Norm x * spectralNorm A * spectralNorm B := by
  calc
    vecL2Norm (vpsForwardVec W A B γ x - baseForwardVec W x)
      ≤ γ * vecL2Norm x * spectralNorm (A * Bᵀ) :=
        vecL2Norm_vpsForwardVec_sub_base_le_spectralNorm_mul_transpose W A B hγ x
    _ ≤ γ * vecL2Norm x * (spectralNorm A * spectralNorm Bᵀ) :=
        mul_le_mul_of_nonneg_left (spectralNorm_mul_le A Bᵀ)
          (mul_nonneg hγ (vecL2Norm_nonneg x))
    _ = γ * vecL2Norm x * spectralNorm A * spectralNorm B := by
        rw [spectralNorm_transpose]
        ring

/-- **Corollary 4.2 (Equation 23 — Perturbed Output Bound under Proposition 4.1)**:
For clipped factors $(\tilde{A}, \tilde{B}) = \mathrm{Clip}_\tau(A, B)$ with $\tau > 0$,
$\gamma \geq 0$, and nonpositive cross-terms (or pairwise orthogonal columns of $A$ or $B$),
$\|\tilde{y} - y\|_2 \leq \gamma \sqrt{r} \tau \|x\|_2$. -/
theorem vecL2Norm_vpsForwardVec_sub_base_le_sqrt_rank
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ)
    (hcross : NonposCrossTerms (clipFactorA A B τ) (clipFactorB A B τ))
    (x : Fin d_in → ℝ) :
    vecL2Norm
        (vpsForwardVec W (clipFactorA A B τ) (clipFactorB A B τ) γ x - baseForwardVec W x) ≤
      γ * √(r : ℝ) * τ * vecL2Norm x := by
  calc
    vecL2Norm
        (vpsForwardVec W (clipFactorA A B τ) (clipFactorB A B τ) γ x - baseForwardVec W x)
      ≤ γ * vecL2Norm x * spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) :=
        vecL2Norm_vpsForwardVec_sub_base_le_spectralNorm_mul_transpose W _ _ hγ x
    _ ≤ γ * vecL2Norm x * (√(r : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left (spectralNorm_spectralClip_le_sqrt_rank_mul_tau A B hτ hcross)
          (mul_nonneg hγ (vecL2Norm_nonneg x))
    _ = γ * √(r : ℝ) * τ * vecL2Norm x := by ring

/-- **Corollary 4.2 (Unconditional Perturbed Output Bound)**:
For any factors $A, B$, threshold $\tau > 0$, and $\gamma \geq 0$, the clipped factors
$(\tilde{A}, \tilde{B}) = \mathrm{Clip}_\tau(A, B)$ satisfy
$\|\tilde{y} - y\|_2 \leq \gamma r \tau \|x\|_2$. -/
theorem vecL2Norm_vpsForwardVec_sub_base_le_rank
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) (x : Fin d_in → ℝ) :
    vecL2Norm
        (vpsForwardVec W (clipFactorA A B τ) (clipFactorB A B τ) γ x - baseForwardVec W x) ≤
      γ * (r : ℝ) * τ * vecL2Norm x := by
  calc
    vecL2Norm
        (vpsForwardVec W (clipFactorA A B τ) (clipFactorB A B τ) γ x - baseForwardVec W x)
      ≤ γ * vecL2Norm x * spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) :=
        vecL2Norm_vpsForwardVec_sub_base_le_spectralNorm_mul_transpose W _ _ hγ x
    _ ≤ γ * vecL2Norm x * ((r : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left (spectralNorm_spectralClip_le_rank_mul_tau A B hτ)
          (mul_nonneg hγ (vecL2Norm_nonneg x))
    _ = γ * (r : ℝ) * τ * vecL2Norm x := by ring

end PerturbationBound

/-! ### 2. Effective Rank and Expressiveness (Section 4.2, Proposition 4.3) -/

section SelectorRank

variable {d d_in d_out r : ℕ}

/-- When the selected index map $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ is injective
(distinct selected indices), the one-hot selector matrix $U = \mathrm{oneHotSelector}(\mathcal{I})$
has orthonormal columns: $U^\top U = I_r$. -/
theorem oneHotSelector_transpose_mul_self {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    (oneHotSelector idx)ᵀ * oneHotSelector idx = (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext c c'
  rw [Matrix.mul_apply, Finset.sum_eq_single (idx c)]
  · simp only [transpose_apply, oneHotSelector_apply, ↓reduceIte, one_mul, Matrix.one_apply]
    by_cases h : c = c'
    · simp [h]
    · have hne : idx c ≠ idx c' := fun heq ↦ h (hidx heq)
      simp [hne, h]
  · intro j _ hj
    simp [hj]
  · intro h
    exact (h (Finset.mem_univ (idx c))).elim

/-- When $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ is injective, the columns of
`oneHotSelector idx` are pairwise orthogonal. -/
theorem pairwiseOrthogonalCols_oneHotSelector {idx : Fin r → Fin d}
    (hidx : Function.Injective idx) :
    PairwiseOrthogonalCols (oneHotSelector idx) := by
  intro c c' hne
  have hmul := congrArg (fun M ↦ M c c') (oneHotSelector_transpose_mul_self hidx)
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, hne] using hmul

/-- When $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ is injective, left-multiplication by
`oneHotSelector idx` is injective on $\mathbb{R}^r$. -/
theorem mulVec_oneHotSelector_injective {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    Function.Injective (oneHotSelector idx).mulVec := by
  intro x y hxy
  have h1 := congrArg (oneHotSelector idx)ᵀ.mulVec hxy
  rwa [mulVec_mulVec, mulVec_mulVec, oneHotSelector_transpose_mul_self hidx,
    one_mulVec, one_mulVec] at h1

/-- When $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ is injective, the columns of
`oneHotSelector idx` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_cols_oneHotSelector {idx : Fin r → Fin d}
    (hidx : Function.Injective idx) :
    LinearIndependent ℝ (oneHotSelector idx).col := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : (oneHotSelector idx) *ᵥ g = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hg i
  have hzero : (oneHotSelector idx) *ᵥ g = (oneHotSelector idx) *ᵥ 0 := by
    rw [hmul, mulVec_zero]
  exact congrFun (mulVec_oneHotSelector_injective hidx hzero)

/-- **Proposition 4.3 (Single Selector Rank)**: If
$\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ selects $r$ distinct feature indices, then
$\mathrm{rank}(\mathrm{oneHotSelector}(\mathcal{I})) = r$. -/
theorem rank_oneHotSelector {idx : Fin r → Fin d} (hidx : Function.Injective idx) :
    (oneHotSelector idx).rank = r := by
  refine le_antisymm (Matrix.rank_le_width _) ?_
  calc
    r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
    _ = (1 : Matrix (Fin r) (Fin r) ℝ).rank := Matrix.rank_one.symm
    _ = ((oneHotSelector idx)ᵀ * oneHotSelector idx).rank := by
        rw [oneHotSelector_transpose_mul_self hidx]
    _ ≤ (oneHotSelector idx).rank := Matrix.rank_mul_le_right _ _

/-- **Proposition 4.3 (Selector Rank for SK Builder)**: Let
$(U, V) = \mathrm{skBuilder}(\mathcal{I}_{\mathrm{in}}, \mathcal{I}_{\mathrm{out}})$. If the
selected input and output indices are distinct ($\mathcal{I}_{\mathrm{in}}$ and
$\mathcal{I}_{\mathrm{out}}$ are injective), then $\mathrm{rank}(U) = r$ and
$\mathrm{rank}(V) = r$. -/
theorem rank_skBuilder_selectors {idxIn : Fin r → Fin d_in} {idxOut : Fin r → Fin d_out}
    (hIn : Function.Injective idxIn) (hOut : Function.Injective idxOut) :
    (skBuilder idxIn idxOut).1.rank = r ∧ (skBuilder idxIn idxOut).2.rank = r :=
  ⟨rank_oneHotSelector hIn, rank_oneHotSelector hOut⟩

/-- **Proposition 4.3 for Canonical Top-$k$ SK Builder**: For any batch activations $X$ and weight
matrix $W$ with $r \leq d_{\mathrm{in}}$ and $r \leq d_{\mathrm{out}}$, the selectors
$(U, V) = \mathrm{skBuilderTopK}(X, W)$ satisfy $\mathrm{rank}(U) = r$ and
$\mathrm{rank}(V) = r$. -/
theorem rank_skBuilderTopK_selectors {N : ℕ} (X : Matrix (Fin N) (Fin d_in) ℝ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (hrIn : r ≤ d_in) (hrOut : r ≤ d_out) :
    (skBuilderTopK X W hrIn hrOut).1.rank = r ∧
      (skBuilderTopK X W hrIn hrOut).2.rank = r :=
  rank_skBuilder_selectors
    (topKIndices_injective (inputActivationScore X) hrIn)
    (topKIndices_injective (outputActivationScore W X) hrOut)

/-- Helper lemma: scaling a matrix by a scalar $\gamma \in \mathbb{R}$ does not increase its
rank. -/
private lemma rank_smul_le {m n : Type*} [Fintype n]
    (γ : ℝ) (M : Matrix m n ℝ) : (γ • M).rank ≤ M.rank := by
  by_cases hγ : γ = 0
  · subst hγ
    simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hγ)]

/-- **Section 4.2 Effective Perturbation Rank Bound (Weight Form)**:
For any frozen weights $W \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$, selectors
$U \in \mathbb{R}^{d_{\mathrm{in}} \times r}$, $V \in \mathbb{R}^{d_{\mathrm{out}} \times r}$, and
scaling $\gamma \in \mathbb{R}$, the effective perturbation $\Delta W = \gamma W U V^\top W$ has
rank at most $r$. -/
theorem rank_effectivePerturbationWeight_le (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    (effectivePerturbationWeight W U V γ).rank ≤ r := by
  rw [effectivePerturbationWeight]
  refine (rank_smul_le γ _).trans ?_
  rw [Matrix.mul_assoc (W * U) Vᵀ W]
  refine (Matrix.rank_mul_le_left (W * U) (Vᵀ * W)).trans ?_
  exact Matrix.rank_le_width (W * U)

/-- **Section 4.2 Effective Perturbation Rank Bound (Batch Form)**:
The batch effective perturbation $\gamma W^\top V U^\top W^\top$ has rank at most $r$. -/
theorem rank_effectivePerturbationBatch_le (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    (effectivePerturbationBatch W U V γ).rank ≤ r := by
  rw [effectivePerturbationBatch]
  refine (rank_smul_le γ _).trans ?_
  rw [Matrix.mul_assoc (Wᵀ * V) Uᵀ Wᵀ]
  refine (Matrix.rank_mul_le_left (Wᵀ * V) (Uᵀ * Wᵀ)).trans ?_
  exact Matrix.rank_le_width (Wᵀ * V)

/-- **Section 4.2 Effective Perturbation Rank Bound (Square Form)**:
When $d_{\mathrm{in}} = d_{\mathrm{out}} = d$, the square perturbation
$\Delta W_{\mathrm{sq}} = \gamma W^\top V U^\top W$ has rank at most $r$. -/
theorem rank_effectivePerturbationSquare_le (W : Matrix (Fin d) (Fin d) ℝ)
    (U V : Matrix (Fin d) (Fin r) ℝ) (γ : ℝ) :
    (effectivePerturbationSquare W U V γ).rank ≤ r := by
  rw [effectivePerturbationSquare]
  refine (rank_smul_le γ _).trans ?_
  rw [Matrix.mul_assoc (Wᵀ * V) Uᵀ W]
  refine (Matrix.rank_mul_le_left (Wᵀ * V) (Uᵀ * W)).trans ?_
  exact Matrix.rank_le_width (Wᵀ * V)

end SelectorRank

/-! ### 3. Connection to Projection Operators (Section 4.3, Equations 24–25) -/

section ProjectionOperators

variable {d d_in d_out r : ℕ}

/-- Projection matrix $\Pi_U = U U^\top \in \mathbb{R}^{d \times d}$ associated with a selector
matrix $U \in \mathbb{R}^{d \times r}$ (Section 4.3, Equation 24). -/
def selectorProj (U : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U * Uᵀ

lemma selectorProj_def (U : Matrix (Fin d) (Fin r) ℝ) :
    selectorProj U = U * Uᵀ := rfl

/-- $\Pi_U = U U^\top$ is always symmetric and positive semidefinite. -/
@[simp]
theorem isSymm_selectorProj (U : Matrix (Fin d) (Fin r) ℝ) :
    (selectorProj U).IsSymm := by
  simp [selectorProj, Matrix.IsSymm]

theorem posSemidef_selectorProj (U : Matrix (Fin d) (Fin r) ℝ) :
    (selectorProj U).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose U

/-- **Section 4.3 Diagonal Structure of $\Pi_U$ (Equation 24)**:
When $U = \mathrm{oneHotSelector}(\mathcal{I})$ with distinct selected indices ($\mathcal{I}$
injective), $\Pi_U = U U^\top$ is the diagonal matrix with $1$s at the selected indices
$i \in \mathrm{range}(\mathcal{I})$ and $0$s elsewhere. -/
theorem selectorProj_oneHotSelector_eq_diagonal {idx : Fin r → Fin d}
    (hidx : Function.Injective idx) :
    selectorProj (oneHotSelector idx) =
      Matrix.diagonal (fun i : Fin d ↦ if ∃ c : Fin r, idx c = i then 1 else 0) := by
  ext i j
  rw [selectorProj, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    by_cases hex : ∃ c : Fin r, idx c = i
    · have hex' := hex
      rcases hex with ⟨c, rfl⟩
      simp only [hex', ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        have hne : idx c ≠ idx c' := fun heq ↦ hc' (hidx heq).symm
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ c)).elim
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : i ≠ idx c := fun heq ↦ hex ⟨c, heq.symm⟩
      simp [hne]
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hi : i = idx c
    · have hj : j ≠ idx c := fun heq ↦ hij (hi.trans heq.symm)
      simp [hi, hj]
    · simp [hi]

/-- When $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ is injective and
$U = \mathrm{oneHotSelector}(\mathcal{I})$, $\Pi_U$ absorbs $U$ on the left: $\Pi_U U = U$. -/
@[simp]
theorem selectorProj_oneHotSelector_mul_self_right {idx : Fin r → Fin d}
    (hidx : Function.Injective idx) :
    selectorProj (oneHotSelector idx) * oneHotSelector idx = oneHotSelector idx := by
  rw [selectorProj, Matrix.mul_assoc, oneHotSelector_transpose_mul_self hidx, Matrix.mul_one]

/-- When $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ is injective and
$U = \mathrm{oneHotSelector}(\mathcal{I})$, $\Pi_U$ absorbs $U^\top$ on the right:
$U^\top \Pi_U = U^\top$. -/
@[simp]
theorem transpose_mul_selectorProj_oneHotSelector {idx : Fin r → Fin d}
    (hidx : Function.Injective idx) :
    (oneHotSelector idx)ᵀ * selectorProj (oneHotSelector idx) = (oneHotSelector idx)ᵀ := by
  rw [selectorProj, ← Matrix.mul_assoc, oneHotSelector_transpose_mul_self hidx, Matrix.one_mul]

/-- **Section 4.3 Orthogonal Projection Idempotence**: When $\mathcal{I}$ is injective and
$U = \mathrm{oneHotSelector}(\mathcal{I})$, $\Pi_U^2 = \Pi_U$. -/
@[simp]
theorem selectorProj_oneHotSelector_idempotent {idx : Fin r → Fin d}
    (hidx : Function.Injective idx) :
    selectorProj (oneHotSelector idx) * selectorProj (oneHotSelector idx) =
      selectorProj (oneHotSelector idx) := by
  rw [selectorProj, Matrix.mul_assoc, ← Matrix.mul_assoc (oneHotSelector idx)ᵀ,
    oneHotSelector_transpose_mul_self hidx, Matrix.one_mul]

/-- **General Projection Sandwich Identity for Effective Perturbations (Section 4.3)**:
For any one-hot selectors $U = \mathrm{oneHotSelector}(\mathcal{I}_{\mathrm{in}})$ and
$V = \mathrm{oneHotSelector}(\mathcal{I}_{\mathrm{out}})$ with distinct selected indices,
$V U^\top = \Pi_V (V U^\top) \Pi_U$, so the effective weight perturbation factors through the
projected weight matrices $\Pi_V W$ and $W \Pi_U$. -/
theorem effectivePerturbationWeight_eq_projected_sandwich
    (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    {idxIn : Fin r → Fin d_in} {idxOut : Fin r → Fin d_out}
    (hIn : Function.Injective idxIn) (hOut : Function.Injective idxOut) (γ : ℝ) :
    let U := oneHotSelector idxIn
    let V := oneHotSelector idxOut
    effectivePerturbationWeight W U V γ =
      γ • ((W * selectorProj U) * (U * Vᵀ) * (selectorProj V * W)) := by
  dsimp
  rw [effectivePerturbationWeight]
  congr 1
  calc
    W * oneHotSelector idxIn * (oneHotSelector idxOut)ᵀ * W
      = W * (selectorProj (oneHotSelector idxIn) * oneHotSelector idxIn) *
          ((oneHotSelector idxOut)ᵀ * selectorProj (oneHotSelector idxOut)) * W := by
        rw [selectorProj_oneHotSelector_mul_self_right hIn,
          transpose_mul_selectorProj_oneHotSelector hOut]
    _ = (W * selectorProj (oneHotSelector idxIn)) *
          (oneHotSelector idxIn * (oneHotSelector idxOut)ᵀ) *
          (selectorProj (oneHotSelector idxOut) * W) := by
        simp only [Matrix.mul_assoc]

/-- **Section 4.3, Equation (25) — Coincident Selection Specialization**:
When $d_{\mathrm{in}} = d_{\mathrm{out}} = d$ and $U = V = \mathrm{oneHotSelector}(\mathcal{I})$
select the same distinct indices in input and output space, $\Pi_V \Pi_U = V U^\top = \Pi_U$, and
$\Delta W_{\mathrm{sq}} = \gamma W^\top \Pi_V \Pi_U W = \gamma (P_V W)^\top (P_U W)$ where
$P_V = V^\top$ and $P_U = U^\top$. -/
theorem effectivePerturbationSquare_eq_proj_of_same_selector
    (W : Matrix (Fin d) (Fin d) ℝ) {idx : Fin r → Fin d} (hidx : Function.Injective idx)
    (γ : ℝ) :
    let U := oneHotSelector idx
    effectivePerturbationSquare W U U γ =
      γ • (Wᵀ * selectorProj U * selectorProj U * W) ∧
    effectivePerturbationSquare W U U γ =
      γ • ((Uᵀ * W)ᵀ * (Uᵀ * W)) := by
  dsimp
  have hproj : oneHotSelector idx * (oneHotSelector idx)ᵀ =
      selectorProj (oneHotSelector idx) * selectorProj (oneHotSelector idx) := by
    rw [selectorProj_oneHotSelector_idempotent hidx, selectorProj]
  refine ⟨?_, ?_⟩
  · rw [effectivePerturbationSquare, Matrix.mul_assoc Wᵀ (oneHotSelector idx), hproj]
    simp only [Matrix.mul_assoc]
  · simp [effectivePerturbationSquare, Matrix.mul_assoc]

end ProjectionOperators

/-! ### 4. Counterexamples for Unstated Hypotheses in Section 4 (`README.md#formalization-notes`) -/

section Counterexamples

/-- Concrete $2 \times 2$ all-ones weight matrix $W = \mathbf{1}_{2 \times 2}$ used in the
counterexample to the unguarded statement of Proposition 4.1. -/
def allOnesMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Concrete identity selector index map $\mathcal{I} = \mathrm{id} : \mathrm{Fin}\ 2 \to
\mathrm{Fin}\ 2$ choosing distinct indices $0$ and $1$. -/
def idSelector2 : Matrix (Fin 2) (Fin 2) ℝ :=
  oneHotSelector id

/-- **Counterexample 1 (`README.md#formalization-notes` Item 1 — Proposition 4.1 Without Column
Orthogonality)**:
Take $d_{\mathrm{in}} = d_{\mathrm{out}} = 2$, $r = 2$, $\tau = 1$, distinct SK one-hot selectors
$U = V = I_2 = \mathrm{oneHotSelector}(\mathrm{id})$, and weight matrix
$W = \mathbf{1}_{2 \times 2}$. Then $A = W^\top V = \mathbf{1}_{2 \times 2}$ and
$B = W U = \mathbf{1}_{2 \times 2}$ have parallel columns with $\sigma_c = 2$ and $s_c = 2$, so
$(\tilde{A}, \tilde{B}) = \mathrm{Clip}_1(A, B)$ satisfies
$\tilde{A}\tilde{B}^\top = \mathbf{1}_{2 \times 2}$ and
$\|\tilde{A}\tilde{B}^\top\|_2 \geq 2 > \sqrt{2} \cdot 1 = \sqrt{r} \cdot \tau$.
Thus the column-orthogonality / vanishing-cross-term condition stated on line 458 of the proof of
Proposition 4.1 is essential for the $\sqrt{r} \cdot \tau$ bound. -/
theorem counterexample_prop_bound_without_orthogonality :
    let W := allOnesMat2
    let U := idSelector2
    let V := idSelector2
    let A := factorA W V
    let B := factorB W U
    let τ : ℝ := 1
    spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) > √(2 : ℝ) * τ := by
  dsimp
  set A := factorA allOnesMat2 idSelector2
  set B := factorB allOnesMat2 idSelector2
  have hA : A = allOnesMat2 := by
    ext i c
    simp [A, factorA, allOnesMat2, idSelector2, Matrix.mul_apply]
  have hB : B = allOnesMat2 := by
    ext j c
    simp [B, factorB, allOnesMat2, idSelector2, Matrix.mul_apply]
  have hnorm : ∀ c : Fin 2, vecL2Norm (fun i : Fin 2 ↦ allOnesMat2 i c) = √(2 : ℝ) := by
    intro c
    rw [vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
    simp [allOnesMat2]
    norm_num
  have hσ : ∀ c : Fin 2, colSigma A B c = 2 := by
    intro c
    rw [hA, hB, colSigma, hnorm c, Real.mul_self_sqrt (by norm_num)]
  have hs : ∀ c : Fin 2, clipScale A B 1 c = 2 := by
    intro c
    rw [clipScale, hσ c, div_one]
    exact max_eq_right (by norm_num)
  have hprod : clipFactorA A B 1 * (clipFactorB A B 1)ᵀ = allOnesMat2 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [clipFactorA_apply, clipFactorB_apply, transpose_apply, hs]
    simp only [hA, hB, allOnesMat2, of_apply]
    have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_mul_div_comm, hsq2]
    norm_num
  have hspec_ge : (2 : ℝ) ≤ spectralNorm allOnesMat2 := by
    let x : Fin 2 → ℝ := fun _ ↦ 1
    have hx : vecL2Norm x = √(2 : ℝ) := by
      rw [vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
      simp [x]
      norm_num
    have hMx : allOnesMat2 *ᵥ x = fun _ ↦ 2 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [allOnesMat2, x]
      norm_num
    have hMx_norm : vecL2Norm (allOnesMat2 *ᵥ x) = 2 * √(2 : ℝ) := by
      rw [hMx, vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
      have : ((2 : ℝ) ^ 2 + 2 ^ 2) = (2 * √(2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    have hbound := vecL2Norm_mulVec_le_spectralNorm allOnesMat2 x
    rw [hMx_norm, hx] at hbound
    have hsqrt2 : (0 : ℝ) < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    exact le_of_mul_le_mul_right hbound hsqrt2
  have hlt : √(2 : ℝ) * 1 < 2 := by
    rw [mul_one]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hprod]
  exact lt_of_lt_of_le hlt hspec_ge

/-- Unbalanced orthogonal factor $A = \mathrm{diag}(4, 1/4)$ for Counterexample 2. -/
def unbalancedFactorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun c : Fin 2 ↦ if c = 0 then 4 else 1 / 4)

/-- Unbalanced orthogonal factor $B = \mathrm{diag}(1/4, 4)$ for Counterexample 2. -/
def unbalancedFactorB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun c : Fin 2 ↦ if c = 0 then 1 / 4 else 4)

/-- **Counterexample 2 (`README.md#formalization-notes` Item 2 — Intermediate Factor Product in
Corollary 4.2)**:
Take $d_{\mathrm{in}} = d_{\mathrm{out}} = 2$, $r = 2$, $\tau = 1$,
$A = \mathrm{diag}(4, 1/4)$, and $B = \mathrm{diag}(1/4, 4)$. Both $A$ and $B$ have pairwise
orthogonal columns and satisfy $\sigma_c = \|A_{:,c}\|_2 \|B_{:,c}\|_2 = 1 = \tau$ for each $c$, so
$\mathrm{Clip}_1(A, B) = (A, B)$ and $\tilde{A}\tilde{B}^\top = I_2$ has spectral norm
$\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{2} = \sqrt{r}\tau$, yet the separated product of operator
norms satisfies $\|\tilde{A}\|_2 \|\tilde{B}\|_2 \geq 16 > \sqrt{2} \cdot 1 = \sqrt{r}\tau$. -/
theorem counterexample_corollary_factor_norm_product :
    let A := unbalancedFactorA
    let B := unbalancedFactorB
    let τ : ℝ := 1
    PairwiseOrthogonalCols A ∧
      PairwiseOrthogonalCols B ∧
      (∀ c : Fin 2, colSigma A B c = τ) ∧
      clipFactorA A B τ = A ∧
      clipFactorB A B τ = B ∧
      spectralNorm (clipFactorA A B τ) * spectralNorm (clipFactorB A B τ) > √(2 : ℝ) * τ := by
  dsimp
  have horthA : PairwiseOrthogonalCols unbalancedFactorA := by
    intro c c' hne
    rw [dotProduct, Fin.sum_univ_two]
    fin_cases c <;> fin_cases c' <;> simp_all [unbalancedFactorA, Matrix.diagonal]
  have horthB : PairwiseOrthogonalCols unbalancedFactorB := by
    intro c c' hne
    rw [dotProduct, Fin.sum_univ_two]
    fin_cases c <;> fin_cases c' <;> simp_all [unbalancedFactorB, Matrix.diagonal]
  have hσ : ∀ c : Fin 2, colSigma unbalancedFactorA unbalancedFactorB c = 1 := by
    intro c
    rw [colSigma, vecL2Norm_eq_sqrt_sum_sq, vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases c <;> simp [unbalancedFactorA, unbalancedFactorB, Matrix.diagonal]
  have hclipA : clipFactorA unbalancedFactorA unbalancedFactorB 1 = unbalancedFactorA := by
    ext i c
    rw [(spectralClip_col_eq_of_le unbalancedFactorA unbalancedFactorB zero_lt_one
      (by rw [hσ c])).1 i]
  have hclipB : clipFactorB unbalancedFactorA unbalancedFactorB 1 = unbalancedFactorB := by
    ext j c
    rw [(spectralClip_col_eq_of_le unbalancedFactorA unbalancedFactorB zero_lt_one
      (by rw [hσ c])).2 j]
  have hnormA : (4 : ℝ) ≤ spectralNorm unbalancedFactorA := by
    let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have he0 : vecL2Norm e0 = 1 := by
      rw [vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
      simp [e0]
    have hAe0 : unbalancedFactorA *ᵥ e0 = fun i ↦ if i = 0 then 4 else 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [unbalancedFactorA, e0, Matrix.diagonal]
    have hAe0_norm : vecL2Norm (unbalancedFactorA *ᵥ e0) = 4 := by
      rw [hAe0, vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
      simp
    have hb := vecL2Norm_mulVec_le_spectralNorm unbalancedFactorA e0
    rwa [hAe0_norm, he0, mul_one] at hb
  have hnormB : (4 : ℝ) ≤ spectralNorm unbalancedFactorB := by
    let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have he1 : vecL2Norm e1 = 1 := by
      rw [vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
      simp [e1]
    have hBe1 : unbalancedFactorB *ᵥ e1 = fun i ↦ if i = 1 then 4 else 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [unbalancedFactorB, e1, Matrix.diagonal]
    have hBe1_norm : vecL2Norm (unbalancedFactorB *ᵥ e1) = 4 := by
      rw [hBe1, vecL2Norm_eq_sqrt_sum_sq, Fin.sum_univ_two]
      simp
    have hb := vecL2Norm_mulVec_le_spectralNorm unbalancedFactorB e1
    rwa [hBe1_norm, he1, mul_one] at hb
  refine ⟨horthA, horthB, hσ, hclipA, hclipB, ?_⟩
  rw [hclipA, hclipB]
  have h16 : (16 : ℝ) ≤ spectralNorm unbalancedFactorA * spectralNorm unbalancedFactorB := by
    nlinarith
  have hlt : √(2 : ℝ) * 1 < 16 := by
    rw [mul_one, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact lt_of_lt_of_le hlt h16

/-- **Counterexample 3 (`README.md#formalization-notes` Item 3 — Equation 25 When
$\mathcal{I}_{\mathrm{in}} \neq
\mathcal{I}_{\mathrm{out}}$)**:
For $d = 2$, $r = 1$, $\mathcal{I}_{\mathrm{in}}(0) = 0$, and $\mathcal{I}_{\mathrm{out}}(0) = 1$,
the one-hot selectors $U = e_0$ and $V = e_1$ satisfy $\Pi_V \Pi_U = 0$ whereas
$V U^\top = e_1 e_0^\top \neq 0$; hence for $W = I_2$ and $\gamma = 1$,
$\gamma W^\top V U^\top W \neq \gamma W^\top \Pi_V \Pi_U W$. -/
theorem counterexample_proj_product_distinct_selectors :
    let U : Matrix (Fin 2) (Fin 1) ℝ := oneHotSelector (fun _ ↦ 0)
    let V : Matrix (Fin 2) (Fin 1) ℝ := oneHotSelector (fun _ ↦ 1)
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    selectorProj V * selectorProj U = 0 ∧
      effectivePerturbationSquare W U V 1 ≠ 1 • (Wᵀ * selectorProj V * selectorProj U * W) := by
  dsimp
  set U : Matrix (Fin 2) (Fin 1) ℝ := oneHotSelector (fun _ ↦ 0)
  set V : Matrix (Fin 2) (Fin 1) ℝ := oneHotSelector (fun _ ↦ 1)
  have hzero : selectorProj V * selectorProj U = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [selectorProj, U, V, Matrix.mul_apply]
  refine ⟨hzero, ?_⟩
  intro heq
  have h10 := congrArg (fun M ↦ M 1 0) heq
  simp [hzero, effectivePerturbationSquare, U, V, Matrix.mul_apply] at h10

end Counterexamples

/-! ### 5. Joint Intended-Domain Non-Vacuity Verification -/

section NonVacuity

/-- Concrete non-degenerate batch activation matrix $X \in \mathbb{R}^{2 \times 3}$ for joint
non-vacuity verification. -/
def benchmarkActivations : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ)

/-- Concrete non-degenerate diagonal weight matrix $W \in \mathbb{R}^{3 \times 3}$ with distinct
positive singular values. -/
def benchmarkWeights : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ ((i.val + 1 : ℕ) : ℝ))

/-- Concrete rank-$2$ index selection $\mathcal{I} : \mathrm{Fin}\ 2 \to \mathrm{Fin}\ 3$ picking
the top-$2$ feature dimensions $(2, 1)$. -/
def benchmarkIdx (c : Fin 2) : Fin 3 :=
  if c = 0 then 2 else 1

theorem benchmarkIdx_injective : Function.Injective benchmarkIdx := by
  intro c₁ c₂ h
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [benchmarkIdx]

/-- **Joint Intended-Domain Non-Vacuity Theorem**: On the non-degenerate 3-dimensional layer
`benchmarkWeights` with batch activations `benchmarkActivations` ($N = 2, d_{\mathrm{in}} =
d_{\mathrm{out}} = 3, r = 2$), the SK selectors $(U, V)$ and factors $A = W^\top V$, $B = W U$
simultaneously satisfy:
1. $U$ and $V$ have full rank $r = 2$ (Proposition 4.3).
2. Both $A$ and $B$ are nonzero and have pairwise orthogonal columns.
3. For $\tau = 4 / 5 > 0$ and $\gamma = 1 / 2 \geq 0$, the clipped perturbation satisfies
   Proposition 4.1 ($\|\tilde{A}\tilde{B}^\top\|_2 \leq \sqrt{2} \cdot \tau$) and Corollary 4.2
   ($\|\tilde{y} - y\|_2 \leq \gamma \sqrt{2} \tau \|x\|_2$).
4. For $\alpha = 1 / 100 > 0$, the SC ridge system matrix $G + \alpha I_2$ is invertible and
   `ridgeSolution` is its unique global ridge regression minimizer (Equation 4).
5. The effective perturbation $\Delta W$ is nonzero and has rank at most $2$. -/
theorem benchmark_joint_nonvacuity :
    let W := benchmarkWeights
    let X := benchmarkActivations
    let H := baseForwardBatch W X
    let (U, V) := skBuilder benchmarkIdx benchmarkIdx
    let A := factorA W V
    let B := factorB W U
    let τ : ℝ := 4 / 5
    let γ : ℝ := 1 / 2
    let α : ℝ := 1 / 100
    let X_A := extractSelected X benchmarkIdx
    let Y := extractSelected H benchmarkIdx
    U.rank = 2 ∧
      V.rank = 2 ∧
      PairwiseOrthogonalCols A ∧
      PairwiseOrthogonalCols B ∧
      spectralNorm (clipFactorA A B τ * (clipFactorB A B τ)ᵀ) ≤ √(2 : ℝ) * τ ∧
      (∀ x : Fin 3 → ℝ,
        vecL2Norm
            (vpsForwardVec W (clipFactorA A B τ) (clipFactorB A B τ) γ x - baseForwardVec W x) ≤
          γ * √(2 : ℝ) * τ * vecL2Norm x) ∧
      IsUnit (ridgeSystemMatrix X_A α) ∧
      (∀ T : Matrix (Fin 2) (Fin 2) ℝ,
        ridgeObjective X_A Y α (ridgeSolution X_A Y α) ≤ ridgeObjective X_A Y α T) ∧
      (effectivePerturbationWeight W U V γ).rank ≤ 2 ∧
      effectivePerturbationWeight W U V γ ≠ 0 := by
  dsimp
  have hrank := rank_skBuilder_selectors benchmarkIdx_injective benchmarkIdx_injective
  have horthA :
      PairwiseOrthogonalCols (factorA benchmarkWeights (oneHotSelector benchmarkIdx)) := by
    intro c c' hne
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases c <;> fin_cases c' <;>
      simp_all [factorA, benchmarkWeights, benchmarkIdx, Matrix.mul_apply, Matrix.diagonal]
  have horthB :
      PairwiseOrthogonalCols (factorB benchmarkWeights (oneHotSelector benchmarkIdx)) := by
    intro c c' hne
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases c <;> fin_cases c' <;>
      simp_all [factorB, benchmarkWeights, benchmarkIdx, Matrix.mul_apply, Matrix.diagonal]
  have hτ : (0 : ℝ) < 4 / 5 := by norm_num
  have hγ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hα : (0 : ℝ) < 1 / 100 := by norm_num
  have hcross :
      NonposCrossTerms
        (clipFactorA (factorA benchmarkWeights (oneHotSelector benchmarkIdx))
          (factorB benchmarkWeights (oneHotSelector benchmarkIdx)) (4 / 5))
        (clipFactorB (factorA benchmarkWeights (oneHotSelector benchmarkIdx))
          (factorB benchmarkWeights (oneHotSelector benchmarkIdx)) (4 / 5)) :=
    (horthA.clipFactorA _ _).nonposCrossTerms_left _
  have hne :
      effectivePerturbationWeight benchmarkWeights
        (oneHotSelector benchmarkIdx) (oneHotSelector benchmarkIdx) (1 / 2) ≠ 0 := by
    intro hzero
    have h22 := congrArg (fun M ↦ M 2 2) hzero
    simp [effectivePerturbationWeight, benchmarkWeights, benchmarkIdx, Matrix.mul_apply,
      Matrix.diagonal] at h22
    linarith
  refine ⟨hrank.1, hrank.2, horthA, horthB,
    spectralNorm_spectralClip_le_sqrt_rank_mul_tau _ _ hτ hcross,
    fun x ↦ vecL2Norm_vpsForwardVec_sub_base_le_sqrt_rank _ _ _ hγ hτ hcross x,
    isUnit_ridgeSystemMatrix _ hα,
    fun T ↦ (ridgeSolution_isUniqueMin _ _ hα T).1,
    rank_effectivePerturbationWeight_le _ _ _ _,
    hne⟩

end NonVacuity

end

end Papers.arxiv_2602_19169
