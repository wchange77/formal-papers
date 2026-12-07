module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiyuan Yu, Jia He, Maggie Cheng, "Fast
   Orthogonal Matching Pursuit through Successive Regression", arXiv:2404.00146 (v1),
   https://arxiv.org/abs/2404.00146. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00146.Algorithms

/-!
# Blocked Successive Regression (BSR), Sparse Approximation, and Literal Pseudocode

Formalization of Blocked Successive Regression (`BSR`), its equivalences to `gOMP` and `OMP-SR`,
noisy sparse-approximation guarantees, and the literal intercept-initialized (`z_0 = 1`)
pseudocode of `alg:omp-sr` and `alg:bsr` in `arXiv:2404.00146v1` under standard Lean axioms:

- Repaired Blocked Successive Regression (`BSR`, omitting $\boldsymbol{z}_0 = \mathbf{1}$),
  proving unconditional pairwise block-orthogonality $Z_l^\top Z_m = 0$, the block telescoping
  identity, residual orthogonality, exact residual agreement with `gOMP`, exact coefficient
  agreement under full column rank, multi-step closed-loop equivalence (`bsrRun = gompRun`)
  including the residual halting rule $\|\boldsymbol{r}^t\|_2 \le \delta$, and exact reduction of
  `BSR` at $c = 1$ to `OMP-SR`.
- Subspace least-squares optimality and noisy sparse-approximation comparisons connecting
  `bsrRun`, `gompRun`, `ompSrRun`, and `ompRun` to `(Sparse Approximation)` for measurements
  $\boldsymbol{y} = \Phi \boldsymbol{x}_0 + \boldsymbol{\varepsilon}$.
- Literal intercept-initialized (`z_0 = 1`) pseudocode definitions for `alg:omp-sr`
  (`literalOmpSrDir`, `literalOmpSrResidual`, `literalOmpSrRun`) and `alg:bsr`
  (`literalBsrInterceptProj`, `literalBsrBlockDir`, `literalBsrResidual`, `literalBsrRun`).

## Source correspondence

- Section 1 (`introduction.tex`) and `abstract.tex`: `(Sparse Approximation)` and noisy
  approximation comparison for `OMP-SR` / `BSR` vs. `OMP` / `gOMP`.
- Section 2 (`model.tex`, `alg:omp-sr`, `alg:bsr`): literal and repaired `OMP-SR` and `BSR`
  orthogonalization, backtracking, and residual halting rules.
- Section 3 (`shorttheory.tex:22`): reduction of `BSR` at block size $c = 1$ to `OMP-SR`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00146

private lemma sum_range_sum_range_swap {M : Type*} [AddCommMonoid M] (t : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range t, ∑ l ∈ Finset.range k, f l k) =
      ∑ l ∈ Finset.range t, ∑ k ∈ Finset.Ico (l + 1) t, f l k := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hlast : Finset.Ico (m + 1) (m + 1) = ∅ := by simp
    rw [hlast, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦
      (Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hl)) (f l)).symm

/-! ### Section 1: Repaired BSR, Equivalence to gOMP, and $c = 1$ Reduction to OMP-SR -/

/-- Orthogonalized block matrix $Z_m = A_m - \sum_{l < m} Z_l (Z_l^+ A_m)$ in repaired `BSR`. -/
noncomputable def bsrBlockDir {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) : (m : ℕ) → Matrix (Fin N) (blocks m) ℝ
  | m => submatrixCols Φ (blocks m) - ∑ l : Fin m,
      bsrBlockDir Φ blocks l.1 * ((bsrBlockDir Φ blocks l.1).pinv * submatrixCols Φ (blocks m))
termination_by m => m
decreasing_by exact l.2

/-- Block regression coefficient matrix $\gamma_{l, m} = Z_l^+ A_m$ in repaired `BSR`. -/
noncomputable def bsrBlockGamma {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (l m : ℕ) : Matrix (blocks l) (blocks m) ℝ :=
  (bsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m)

/-- Definitional formula for `bsrBlockGamma`. -/
theorem bsrBlockGamma_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (l m : ℕ) :
    bsrBlockGamma Φ blocks l m = (bsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m) := by
  rfl

/-- Recursive range-sum formula for `bsrBlockDir`. -/
theorem bsrBlockDir_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (blocks : ℕ → Finset (Fin d))
    (m : ℕ) : bsrBlockDir Φ blocks m = submatrixCols Φ (blocks m) -
      ∑ l ∈ Finset.range m, bsrBlockDir Φ blocks l * bsrBlockGamma Φ blocks l m := by
  conv_lhs => rw [bsrBlockDir]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦
    bsrBlockDir Φ blocks l * ((bsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m)))]
  rfl

/-- At $m = 0$, $Z_0 = \Phi_{\Gamma_0}$. -/
@[simp]
theorem bsrBlockDir_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (blocks : ℕ → Finset (Fin d)) :
    bsrBlockDir Φ blocks 0 = submatrixCols Φ (blocks 0) := by rw [bsrBlockDir_eq]; simp

/-- Unconditional decomposition $A_m = Z_m + \sum_{l < m} Z_l \gamma_{l, m}$. -/
theorem submatrixCols_eq_bsrBlockDir_add_sum {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (m : ℕ) :
    submatrixCols Φ (blocks m) = bsrBlockDir Φ blocks m +
      ∑ l ∈ Finset.range m, bsrBlockDir Φ blocks l * bsrBlockGamma Φ blocks l m := by
  rw [bsrBlockDir_eq]; abel

/-- Unconditional pairwise block-orthogonality $Z_l^\top Z_m = 0$ for all $l < m$ in repaired
`BSR`. -/
theorem transpose_bsrBlockDir_mul_eq_zero_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) :
    ∀ {l m : ℕ}, l < m → (bsrBlockDir Φ blocks l)ᵀ * bsrBlockDir Φ blocks m = 0 := by
  intro l m hlm
  induction m using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    rw [bsrBlockDir_eq Φ blocks m, Matrix.mul_sub, Matrix.mul_sum]
    have hsingle : ∑ q ∈ Finset.range m,
        (bsrBlockDir Φ blocks l)ᵀ * (bsrBlockDir Φ blocks q * bsrBlockGamma Φ blocks q m) =
        ((bsrBlockDir Φ blocks l)ᵀ * bsrBlockDir Φ blocks l) * bsrBlockGamma Φ blocks l m := by
      rw [Finset.sum_eq_single l]
      · rw [Matrix.mul_assoc]
      · intro q hqm hql; rw [← Matrix.mul_assoc]
        rcases lt_trichotomy l q with hlq | rfl | hql'
        · rw [ih q (Finset.mem_range.mp hqm) hlq, Matrix.zero_mul]
        · exact absurd rfl hql
        · have htr : (bsrBlockDir Φ blocks l)ᵀ * bsrBlockDir Φ blocks q =
              ((bsrBlockDir Φ blocks q)ᵀ * bsrBlockDir Φ blocks l)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          rw [htr, ih l hlm hql', Matrix.transpose_zero, Matrix.zero_mul]
      · intro hl_not; exact absurd (Finset.mem_range.mpr hlm) hl_not
    rw [hsingle, bsrBlockGamma_def, ← Matrix.mul_assoc]
    have hpinv := Matrix.conjTranspose_mul_self_mul_pinv (bsrBlockDir Φ blocks l)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpinv
    rw [hpinv, sub_self]

/-- Symmetric pairwise block-orthogonality $Z_l^\top Z_m = 0$ for all $l \ne m$. -/
theorem transpose_bsrBlockDir_mul_eq_zero_of_ne {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) {l m : ℕ} (hne : l ≠ m) :
    (bsrBlockDir Φ blocks l)ᵀ * bsrBlockDir Φ blocks m = 0 := by
  rcases lt_trichotomy l m with hlt | rfl | hgt
  · exact transpose_bsrBlockDir_mul_eq_zero_of_lt Φ blocks hlt
  · exact absurd rfl hne
  · have htr : (bsrBlockDir Φ blocks l)ᵀ * bsrBlockDir Φ blocks m =
        ((bsrBlockDir Φ blocks m)ᵀ * bsrBlockDir Φ blocks l)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, transpose_bsrBlockDir_mul_eq_zero_of_lt Φ blocks hgt, Matrix.transpose_zero]

/-- Direct block regression vector $\boldsymbol{\beta}_l = Z_l^+ \boldsymbol{y}$ in repaired
`BSR`. -/
noncomputable def bsrBlockBeta {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (l : ℕ) :
    EuclideanSpace ℝ (blocks l) := (bsrBlockDir Φ blocks l).pinv.toEuclideanLin y

/-- Definitional formula for `bsrBlockBeta`. -/
theorem bsrBlockBeta_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (l : ℕ) :
    bsrBlockBeta Φ blocks y l = (bsrBlockDir Φ blocks l).pinv.toEuclideanLin y := by rfl

/-- Backtracking block coefficient vector $\boldsymbol{b}_l^{(t)}$ in repaired `BSR`. -/
noncomputable def bsrBlockCoeff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (l : ℕ) → EuclideanSpace ℝ (blocks l)
  | l => if _ : l < t then bsrBlockBeta Φ blocks y l -
      ∑ k : Fin (t - (l + 1)), (bsrBlockGamma Φ blocks l (l + 1 + k.1)).toEuclideanLin
        (bsrBlockCoeff Φ blocks y t (l + 1 + k.1)) else 0
termination_by l => t - l
decreasing_by omega

/-- Explicit backtracking formula for `bsrBlockCoeff` when $l < t$. -/
theorem bsrBlockCoeff_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : l < t) :
    bsrBlockCoeff Φ blocks y t l = bsrBlockBeta Φ blocks y l -
      ∑ k ∈ Finset.Ico (l + 1) t,
        (bsrBlockGamma Φ blocks l k).toEuclideanLin (bsrBlockCoeff Φ blocks y t k) := by
  conv_lhs => rw [bsrBlockCoeff]
  rw [dite_eq_left hl, Fin.sum_univ_eq_sum_range (fun k ↦
    (bsrBlockGamma Φ blocks l (l + 1 + k)).toEuclideanLin
      (bsrBlockCoeff Φ blocks y t (l + 1 + k)))]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ l + 1 + k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ fun _ _ ↦ rfl
  · intro k hk; rw [Finset.mem_Ico]; have hk' := Finset.mem_range.mp hk; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k - (l + 1), Finset.mem_range.mpr (by omega), by omega⟩

/-- Outside $\{0, \dots, t - 1\}$, `bsrBlockCoeff` vanishes. -/
@[simp]
theorem bsrBlockCoeff_of_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : t ≤ l) :
    bsrBlockCoeff Φ blocks y t l = 0 := by rw [bsrBlockCoeff, dite_eq_right (not_lt_of_ge hl)]

/-- At the newest block $l = t$ after $t + 1$ steps, $\boldsymbol{b}_t^{(t + 1)} =
\boldsymbol{\beta}_t$. -/
@[simp]
theorem bsrBlockCoeff_last {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrBlockCoeff Φ blocks y (t + 1) t = bsrBlockBeta Φ blocks y t := by
  rw [bsrBlockCoeff_of_lt Φ blocks y (Nat.lt_succ_self t)]; simp

private lemma toEuclideanLin_mul_apply {N : ℕ} {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix (Fin N) β ℝ) (B : Matrix β γ ℝ)
    (v : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_add_apply {N : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (A B : Matrix (Fin N) β ℝ) (v : EuclideanSpace ℝ β) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_sum_apply {N : ℕ} {ι β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → Matrix (Fin N) β ℝ) (v : EuclideanSpace ℝ β) :
    (∑ i ∈ s, f i).toEuclideanLin v = ∑ i ∈ s, (f i).toEuclideanLin v := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, toEuclideanLin_add_apply, ih, Finset.sum_insert ha]

/-- Unconditional block algebraic telescoping identity for repaired `BSR`:
$\sum_{k < t} A_k \boldsymbol{b}_k^{(t)} = \sum_{l < t} Z_l \boldsymbol{\beta}_l$. -/
theorem sum_toEuclideanLin_bsrBlockCoeff_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    ∑ k ∈ Finset.range t,
        (submatrixCols Φ (blocks k)).toEuclideanLin (bsrBlockCoeff Φ blocks y t k) =
      ∑ l ∈ Finset.range t,
        (bsrBlockDir Φ blocks l).toEuclideanLin (bsrBlockBeta Φ blocks y l) := by
  calc
    ∑ k ∈ Finset.range t,
        (submatrixCols Φ (blocks k)).toEuclideanLin (bsrBlockCoeff Φ blocks y t k)
      = ∑ k ∈ Finset.range t, ((bsrBlockDir Φ blocks k).toEuclideanLin
          (bsrBlockCoeff Φ blocks y t k) + ∑ l ∈ Finset.range k,
            (bsrBlockDir Φ blocks l).toEuclideanLin ((bsrBlockGamma Φ blocks l k).toEuclideanLin
              (bsrBlockCoeff Φ blocks y t k))) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [submatrixCols_eq_bsrBlockDir_add_sum, toEuclideanLin_add_apply,
            toEuclideanLin_sum_apply]
          exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ toEuclideanLin_mul_apply _ _ _)
    _ = ∑ l ∈ Finset.range t, (bsrBlockDir Φ blocks l).toEuclideanLin
          (bsrBlockCoeff Φ blocks y t l + ∑ k ∈ Finset.Ico (l + 1) t,
            (bsrBlockGamma Φ blocks l k).toEuclideanLin (bsrBlockCoeff Φ blocks y t k)) := by
          rw [Finset.sum_add_distrib, sum_range_sum_range_swap, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [map_add, map_sum]
    _ = ∑ l ∈ Finset.range t,
          (bsrBlockDir Φ blocks l).toEuclideanLin (bsrBlockBeta Φ blocks y l) :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [bsrBlockCoeff_of_lt Φ blocks y (Finset.mem_range.mp hl), sub_add_cancel]

/-- Residual $\boldsymbol{r}^t$ of repaired `BSR` after $t$ block steps. -/
noncomputable def bsrAlgResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  y - ∑ m ∈ Finset.range t,
    (submatrixCols Φ (blocks m)).toEuclideanLin (bsrBlockCoeff Φ blocks y t m)

/-- Definitional formula for `bsrAlgResidual`. -/
theorem bsrAlgResidual_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrAlgResidual Φ blocks y t = y - ∑ m ∈ Finset.range t,
      (submatrixCols Φ (blocks m)).toEuclideanLin (bsrBlockCoeff Φ blocks y t m) := by rfl

/-- At $t = 0$, `bsrAlgResidual` equals $\boldsymbol{y}$. -/
@[simp]
theorem bsrAlgResidual_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    bsrAlgResidual Φ blocks y 0 = y := by simp [bsrAlgResidual_def]

/-- Orthogonal-block expansion $\boldsymbol{r}^t = \boldsymbol{y} -
\sum_{l < t} Z_l \boldsymbol{\beta}_l$ for `bsrAlgResidual`. -/
theorem bsrAlgResidual_eq_sub_sum_bsrBlockBeta {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrAlgResidual Φ blocks y t = y - ∑ l ∈ Finset.range t,
      (bsrBlockDir Φ blocks l).toEuclideanLin (bsrBlockBeta Φ blocks y l) := by
  rw [bsrAlgResidual_def, sum_toEuclideanLin_bsrBlockCoeff_eq]

/-- Reconstructed sparse vector $\hat{\boldsymbol{x}}^t \in \mathbb{R}^d$ of repaired `BSR`. -/
noncomputable def bsrAlgEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ m ∈ Finset.range t,
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ blocks m))
      (bsrBlockCoeff Φ blocks y t m)

/-- Definitional formula for `bsrAlgEstimate`. -/
theorem bsrAlgEstimate_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrAlgEstimate Φ blocks y t =
      ∑ m ∈ Finset.range t,
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ blocks m))
          (bsrBlockCoeff Φ blocks y t m) := by rfl

/-- Coordinate evaluation of `bsrAlgEstimate` on pairwise disjoint blocks. -/
theorem bsrAlgEstimate_apply_of_pairwiseDisjoint {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t m : ℕ} (hm : m < t)
    (hdisj : Set.PairwiseDisjoint (Finset.range t : Set ℕ) blocks)
    {j : Fin d} (hj : j ∈ blocks m) :
    bsrAlgEstimate Φ blocks y t j = bsrBlockCoeff Φ blocks y t m ⟨j, hj⟩ := by
  rw [bsrAlgEstimate_def]; simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · exact LinearIsometry.piLpExtendByZero_apply_apply
      (Function.Embedding.subtype (· ∈ blocks m)) _ ⟨j, hj⟩
  · intro k hk hkm
    have hd := hdisj (Finset.mem_coe.mpr hk) (Finset.mem_coe.mpr (Finset.mem_range.mpr hm)) hkm
    exact LinearIsometry.piLpExtendByZero_apply_eq_zero
      (by simpa using Finset.disjoint_right.mp hd hj) _
  · intro hm_not; exact absurd (Finset.mem_range.mpr hm) hm_not

/-- Outside $\bigcup_{m < t} \Gamma_m$, `bsrAlgEstimate` vanishes. -/
theorem bsrAlgEstimate_apply_of_notMem {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) {j : Fin d}
    (hj : j ∉ (Finset.range t).biUnion blocks) : bsrAlgEstimate Φ blocks y t j = 0 := by
  rw [bsrAlgEstimate_def]; simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ _
  simpa using fun hjm ↦ hj (Finset.mem_biUnion.mpr ⟨m, hm, hjm⟩)

/-- Support inclusion `signalSupport (bsrAlgEstimate Φ blocks y t) ⊆
(Finset.range t).biUnion blocks`. -/
theorem signalSupport_bsrAlgEstimate_subset {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    signalSupport (bsrAlgEstimate Φ blocks y t) ⊆ (Finset.range t).biUnion blocks := by
  intro j hj; by_contra hnot
  exact (mem_signalSupport_iff.mp hj) (bsrAlgEstimate_apply_of_notMem Φ blocks y t hnot)

/-- Applying $\Phi$ to `bsrAlgEstimate` reproduces $\sum_{m < t} \Phi_{\Gamma_m}
\boldsymbol{b}_m^{(t)}$. -/
theorem toEuclideanLin_bsrAlgEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    Φ.toEuclideanLin (bsrAlgEstimate Φ blocks y t) = ∑ m ∈ Finset.range t,
      (submatrixCols Φ (blocks m)).toEuclideanLin (bsrBlockCoeff Φ blocks y t m) := by
  rw [bsrAlgEstimate_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ toEuclideanLin_piLpExtendByZero Φ (blocks m) _

/-- `bsrAlgResidual` equals $\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}^t$ unconditionally. -/
theorem bsrAlgResidual_eq_sub_toEuclideanLin {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrAlgResidual Φ blocks y t = y - Φ.toEuclideanLin (bsrAlgEstimate Φ blocks y t) := by
  rw [bsrAlgResidual_def, toEuclideanLin_bsrAlgEstimate]

/-- Unconditional orthogonality $Z_l^\top \boldsymbol{r}^t = 0$ for all $l < t$ in repaired
`BSR`. -/
theorem transpose_bsrBlockDir_mulVec_bsrAlgResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : l < t) :
    (bsrBlockDir Φ blocks l)ᵀ *ᵥ (bsrAlgResidual Φ blocks y t).ofLp = 0 := by
  have hofLp : (bsrAlgResidual Φ blocks y t).ofLp = y.ofLp - ∑ q ∈ Finset.range t,
      bsrBlockDir Φ blocks q *ᵥ ((bsrBlockDir Φ blocks q).pinv *ᵥ y.ofLp) := by
    rw [bsrAlgResidual_eq_sub_sum_bsrBlockBeta]
    ext i; simp [bsrBlockBeta_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hofLp, Matrix.mulVec_sub, Matrix.mulVec_sum]
  have hsingle : (∑ q ∈ Finset.range t, (bsrBlockDir Φ blocks l)ᵀ *ᵥ
      (bsrBlockDir Φ blocks q *ᵥ ((bsrBlockDir Φ blocks q).pinv *ᵥ y.ofLp))) =
      ((bsrBlockDir Φ blocks l)ᵀ * bsrBlockDir Φ blocks l) *ᵥ
        ((bsrBlockDir Φ blocks l).pinv *ᵥ y.ofLp) := by
    rw [Finset.sum_eq_single l]
    · rw [Matrix.mulVec_mulVec]
    · intro q _ hql
      rw [Matrix.mulVec_mulVec, transpose_bsrBlockDir_mul_eq_zero_of_ne Φ blocks hql.symm,
        Matrix.zero_mulVec]
    · intro hl_not; exact absurd (Finset.mem_range.mpr hl) hl_not
  rw [hsingle]
  have hnorm := Matrix.conjTranspose_mul_self_mulVec_pinv (bsrBlockDir Φ blocks l) y.ofLp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hnorm
  rw [hnorm, sub_self]

/-- Unconditional orthogonality $A_m^\top \boldsymbol{r}^t = 0$ for all $m < t$ in repaired
`BSR`. -/
theorem transpose_submatrixCols_mulVec_bsrAlgResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t m : ℕ} (hm : m < t) :
    (submatrixCols Φ (blocks m))ᵀ *ᵥ (bsrAlgResidual Φ blocks y t).ofLp = 0 := by
  rw [submatrixCols_eq_bsrBlockDir_add_sum, Matrix.transpose_add, Matrix.add_mulVec,
    transpose_bsrBlockDir_mulVec_bsrAlgResidual Φ blocks y hm, zero_add,
    Matrix.transpose_sum, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    transpose_bsrBlockDir_mulVec_bsrAlgResidual Φ blocks y ((Finset.mem_range.mp hl).trans hm),
    Matrix.mulVec_zero]

/-- Unconditional columnwise orthogonality $\langle \boldsymbol{\varphi}_j, \boldsymbol{r}^t
\rangle = 0$ for every $j \in \bigcup_{m < t} \Gamma_m$ in repaired `BSR`. -/
theorem inner_colEuclidean_bsrAlgResidual_eq_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t : ℕ} {j : Fin d}
    (hj : j ∈ (Finset.range t).biUnion blocks) :
    ⟪Φ.colEuclidean j, bsrAlgResidual Φ blocks y t⟫_ℝ = 0 := by
  rcases Finset.mem_biUnion.mp hj with ⟨m, hm, hjm⟩
  have hzero := congr_fun
    (transpose_submatrixCols_mulVec_bsrAlgResidual Φ blocks y (Finset.mem_range.mp hm)) ⟨j, hjm⟩
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hzero
  rw [PiLp.inner_apply]
  exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]) hzero

/-- Exact unconditional residual equivalence between repaired `BSR` and `gOMP`. -/
theorem bsrAlgResidual_eq_bsrResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrAlgResidual Φ blocks y t = bsrResidual Φ ((Finset.range t).biUnion blocks) y := by
  refine eq_bsrResidual_of_sub_and_orth ⟨restrictTo _ (bsrAlgEstimate Φ blocks y t), ?_⟩
    fun j hj ↦ inner_colEuclidean_bsrAlgResidual_eq_zero Φ blocks y hj
  rw [← toEuclideanLin_piLpExtendByZero,
    piLpExtendByZero_restrictTo_of_subset (signalSupport_bsrAlgEstimate_subset Φ blocks y t),
    ← bsrAlgResidual_eq_sub_toEuclideanLin]

/-- Exact coefficient equivalence between repaired `BSR` and `gOMP` under full column rank. -/
theorem bsrAlgEstimate_eq_bsrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ)
    (hinj : Function.Injective (submatrixCols Φ ((Finset.range t).biUnion blocks)).mulVec) :
    bsrAlgEstimate Φ blocks y t = bsrEstimate Φ ((Finset.range t).biUnion blocks) y :=
  eq_bsrEstimate_of_mulVec_injective hinj (signalSupport_bsrAlgEstimate_subset Φ blocks y t)
    ((bsrAlgResidual_eq_sub_toEuclideanLin Φ blocks y t).symm.trans
      (bsrAlgResidual_eq_bsrResidual Φ blocks y t))

private noncomputable def bsrStepBlocks {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℕ → ℕ → Finset (Fin d)
  | 0 => fun _ ↦ ∅
  | t + 1 =>
    let prev := bsrStepBlocks Φ c δ y t
    let Γ := (Finset.range t).biUnion prev
    let r := bsrAlgResidual Φ prev y t
    Function.update prev t
      (if ‖r‖ ≤ δ then ∅ else if h : Γ.card + c ≤ d then chooseBsrBlock Φ c Γ r h else ∅)

private lemma bsrStepBlocks_eq_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∀ {t m : ℕ}, m < t → bsrStepBlocks Φ c δ y t m = bsrStepBlocks Φ c δ y (m + 1) m := by
  intro t; induction t with
  | zero => intro _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · change Function.update (bsrStepBlocks Φ c δ y k) k _ m = _
      rw [Function.update_of_ne (ne_of_lt hlt)]; exact ih hlt
    · rfl

/-- Closed-loop block sequence selected by repaired `BSR` with stopping threshold $\delta$. -/
noncomputable def bsrBlocksWithTol {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (m : ℕ) : Finset (Fin d) :=
  bsrStepBlocks Φ c δ y (m + 1) m

/-- Closed-loop step equation for `bsrBlocksWithTol` using `bsrAlgResidual` and threshold
$\|\boldsymbol{r}^t\|_2 \le \delta$. -/
theorem bsrBlocksWithTol_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrBlocksWithTol Φ c δ y t =
      let Γ := (Finset.range t).biUnion (bsrBlocksWithTol Φ c δ y)
      let r := bsrAlgResidual Φ (bsrBlocksWithTol Φ c δ y) y t
      if ‖r‖ ≤ δ then ∅ else if h : Γ.card + c ≤ d then chooseBsrBlock Φ c Γ r h else ∅ := by
  have hbi : (Finset.range t).biUnion (bsrStepBlocks Φ c δ y t) =
      (Finset.range t).biUnion (bsrBlocksWithTol Φ c δ y) :=
    Finset.biUnion_congr rfl fun m hm ↦ bsrStepBlocks_eq_of_lt Φ c δ y (Finset.mem_range.mp hm)
  have hres : bsrAlgResidual Φ (bsrStepBlocks Φ c δ y t) y t =
      bsrAlgResidual Φ (bsrBlocksWithTol Φ c δ y) y t := by
    rw [bsrAlgResidual_eq_bsrResidual, bsrAlgResidual_eq_bsrResidual, hbi]
  change Function.update (bsrStepBlocks Φ c δ y t) t _ t = _
  rw [Function.update_self]; simp only [hbi, hres]

/-- Closed-loop repaired `BSR` runner after $\kappa$ iterations with stopping threshold
$\delta$. -/
noncomputable def bsrRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  bsrAlgEstimate Φ (bsrBlocksWithTol Φ c δ y) y κ

/-- Definitional formula for `bsrRun`. -/
theorem bsrRun_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) :
    bsrRun Φ c δ κ y = bsrAlgEstimate Φ (bsrBlocksWithTol Φ c δ y) y κ := by rfl

/-- Multi-step closed-loop support, halting, and residual equivalence between repaired `BSR` and
`gOMP`. -/
theorem bsrBlocksWithTol_support_and_residual_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (c : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (Finset.range t).biUnion (bsrBlocksWithTol Φ c δ y) = gompSupportWithTol Φ c δ y t ∧
      bsrAlgResidual Φ (bsrBlocksWithTol Φ c δ y) y t =
        bsrResidual Φ (gompSupportWithTol Φ c δ y t) y := by
  have hsup : (Finset.range t).biUnion (bsrBlocksWithTol Φ c δ y) =
      gompSupportWithTol Φ c δ y t := by
    induction t with
    | zero => simp
    | succ m ih =>
      have hrng : Finset.range (m + 1) = insert m (Finset.range m) := by ext k; simp; omega
      rw [hrng, Finset.biUnion_insert, Finset.union_comm, gompSupportWithTol_succ,
        bsrBlocksWithTol_eq]
      dsimp only
      have hres : bsrAlgResidual Φ (bsrBlocksWithTol Φ c δ y) y m =
          bsrResidual Φ (gompSupportWithTol Φ c δ y m) y := by
        rw [bsrAlgResidual_eq_bsrResidual, ih]
      simp only [ih, hres]; split_ifs <;> simp
  exact ⟨hsup, (bsrAlgResidual_eq_bsrResidual Φ _ y t).trans (by rw [hsup])⟩

/-- Multi-step closed-loop output equivalence between repaired `BSR` and `gOMP`. -/
theorem bsrRun_eq_gompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N))
    (hinj : Function.Injective (submatrixCols Φ (gompSupportWithTol Φ c δ y κ)).mulVec) :
    bsrRun Φ c δ κ y = gompRun Φ c δ κ y := by
  obtain ⟨hsup, _⟩ := bsrBlocksWithTol_support_and_residual_eq Φ c δ y κ
  rw [bsrRun_def, gompRun_def, bsrAlgEstimate_eq_bsrEstimate Φ _ y κ (hsup ▸ hinj), hsup]

private lemma pinv_single_col_matrix {N d : ℕ} {idx : Fin d}
    (M : Matrix (Fin N) ({idx} : Finset (Fin d)) ℝ) (u : ({idx} : Finset (Fin d))) :
    M.pinv = Matrix.of fun _ i ↦
      M.colEuclidean u i / ⟪M.colEuclidean u, M.colEuclidean u⟫_ℝ := by
  let v := M.colEuclidean u
  let G : Matrix ({idx} : Finset (Fin d)) (Fin N) ℝ := Matrix.of fun _ i ↦ v i / ⟪v, v⟫_ℝ
  have hsub : ∀ x : ({idx} : Finset (Fin d)), x = u := fun x ↦
    Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp u.2).symm)
  suffices hMP : Matrix.IsMoorePenroseInverse M G from hMP.eq_pinv.symm
  by_cases hv : v = 0
  · have hM0 : M = 0 := by
      ext i x; rw [hsub x]
      have hvi : v i = 0 := by simp [hv]
      simpa [v, Matrix.colEuclidean_apply] using hvi
    have hG0 : G = 0 := by ext x i; simp [G, hv]
    rw [hM0, hG0]; exact Matrix.isMoorePenroseInverse_zero
  · have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_eq_zero.not.mpr hv
    have hGM : G * M = 1 := by
      ext x y; rw [hsub x, hsub y, Matrix.one_apply_eq, Matrix.mul_apply]
      have hinner : ⟪v, v⟫_ℝ = ∑ i : Fin N, v i * M i u := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [v, sq]
      calc
        ∑ i : Fin N, G u i * M i u = ∑ i : Fin N, (v i * M i u) / ⟪v, v⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div (v i) _ (M i u)
        _ = (∑ i : Fin N, v i * M i u) / ⟪v, v⟫_ℝ := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [← hinner, div_self hvv]
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨by rw [Matrix.mul_assoc, hGM, Matrix.mul_one], by rw [hGM, Matrix.one_mul], ?_,
      by rw [hGM]; exact Matrix.isHermitian_one⟩
    ext i₁ i₂
    rw [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.mul_apply,
      Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton, hsub default]
    have hm1 : M i₁ u = v i₁ := rfl
    have hm2 : M i₂ u = v i₂ := rfl
    simp only [G, Matrix.of_apply, hm1, hm2]; ring

/-- At $c = 1$ (singleton blocks `fun m ↦ {j m}`), every orthogonalized block column in `BSR`
equals `ompSrDir Φ j m`. -/
theorem bsrBlockDir_singleton_eq_ompSrDir {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) :
    ∀ m : ℕ, (bsrBlockDir Φ (fun k ↦ {j k}) m).colEuclidean ⟨j m, Finset.mem_singleton_self _⟩ =
      ompSrDir Φ j m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let blocks : ℕ → Finset (Fin d) := fun k ↦ {j k}
    let um : blocks m := ⟨j m, Finset.mem_singleton_self (j m)⟩
    ext i
    rw [Matrix.colEuclidean_apply, bsrBlockDir_eq, ompSrDir_eq]
    simp only [Matrix.sub_apply, Matrix.sum_apply, submatrixCols_apply, PiLp.sub_apply,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Matrix.colEuclidean_apply]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    let ul : blocks l := ⟨j l, Finset.mem_singleton_self (j l)⟩
    have hzl : (bsrBlockDir Φ blocks l).colEuclidean ul = ompSrDir Φ j l :=
      ih l (Finset.mem_range.mp hl)
    have hgam : bsrBlockGamma Φ blocks l m ul um = ompSrGamma Φ j l m := by
      rw [bsrBlockGamma_def, Matrix.mul_apply, pinv_single_col_matrix (bsrBlockDir Φ blocks l) ul,
        ompSrGamma_def, ← hzl]
      simp only [Matrix.of_apply, submatrixCols_apply]
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      refine congrArg₂ (· / ·) ?_ rfl
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [um, Matrix.colEuclidean_apply, mul_comm]
    have huniq : (Finset.univ : Finset (blocks l)) = {ul} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp ul.2).symm)
    rw [Matrix.mul_apply, huniq, Finset.sum_singleton, hgam]
    have hzi : bsrBlockDir Φ blocks l i ul = ompSrDir Φ j l i := by
      rw [← hzl, Matrix.colEuclidean_apply]
    rw [hzi, mul_comm]

/-- At $c = 1$ (singleton blocks `fun m ↦ {j m}`), `BSR` reduces identically to `OMP-SR` in both
residual and reconstructed vector at every step $t$. -/
theorem bsrSingleton_residual_and_estimate_eq_ompSr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (j : ℕ → Fin d) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    bsrAlgResidual Φ (fun m ↦ {j m}) y t = ompSrResidual Φ j y t ∧
      bsrAlgEstimate Φ (fun m ↦ {j m}) y t = ompSrEstimate Φ j y t := by
  let blocks : ℕ → Finset (Fin d) := fun m ↦ {j m}
  have hbi : (Finset.range t).biUnion blocks = (Finset.range t).image j := by
    ext i; simp [blocks, eq_comm]
  refine ⟨by rw [bsrAlgResidual_eq_bsrResidual, ompSrResidual_eq_bsrResidual, hbi], ?_⟩
  have hbeta : ∀ l : ℕ,
      bsrBlockBeta Φ blocks y l ⟨j l, Finset.mem_singleton_self _⟩ = ompSrBeta Φ j y l := by
    intro l
    let ul : blocks l := ⟨j l, Finset.mem_singleton_self (j l)⟩
    rw [bsrBlockBeta_def, ompSrBeta_def, ← bsrBlockDir_singleton_eq_ompSrDir Φ j l]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      pinv_single_col_matrix (bsrBlockDir Φ blocks l) ul, Matrix.of_apply]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    refine congrArg₂ (· / ·) ?_ rfl
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [blocks, ul, mul_comm]
  have hgam : ∀ l k : ℕ, bsrBlockGamma Φ blocks l k ⟨j l, Finset.mem_singleton_self _⟩
      ⟨j k, Finset.mem_singleton_self _⟩ = ompSrGamma Φ j l k := by
    intro l k
    let ul : blocks l := ⟨j l, Finset.mem_singleton_self (j l)⟩
    rw [bsrBlockGamma_def, Matrix.mul_apply, pinv_single_col_matrix (bsrBlockDir Φ blocks l) ul,
      ompSrGamma_def, ← bsrBlockDir_singleton_eq_ompSrDir Φ j l]
    simp only [Matrix.of_apply, submatrixCols_apply]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    refine congrArg₂ (· / ·) ?_ rfl
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [blocks, ul, Matrix.colEuclidean_apply, mul_comm]
  have hcoeff : ∀ n l : ℕ, t - l ≤ n →
      bsrBlockCoeff Φ blocks y t l ⟨j l, Finset.mem_singleton_self _⟩ = ompSrCoeff Φ j y t l := by
    intro n; induction n with
    | zero =>
      intro l h0; have hge : t ≤ l := by omega
      rw [bsrBlockCoeff_of_le Φ blocks y hge, ompSrCoeff_of_le Φ j y hge]; rfl
    | succ n ih =>
      intro l hle
      by_cases hlt : l < t
      · rw [bsrBlockCoeff_of_lt Φ blocks y hlt, ompSrCoeff_of_lt Φ j y hlt, PiLp.sub_apply]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, hbeta l]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_Ico.mp hk with ⟨hlk, hkt⟩
        let uk : blocks k := ⟨j k, Finset.mem_singleton_self (j k)⟩
        have huniq : (Finset.univ : Finset (blocks k)) = {uk} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subtype.ext
            ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp uk.2).symm)
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        rw [huniq, Finset.sum_singleton, hgam l k, ih k (by omega), mul_comm]
      · have hge : t ≤ l := not_lt.mp hlt
        rw [bsrBlockCoeff_of_le Φ blocks y hge, ompSrCoeff_of_le Φ j y hge]; rfl
  ext i
  rw [bsrAlgEstimate_def, ompSrEstimate_def]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hji : j l = i
  · subst hji
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (LinearIsometry.piLpExtendByZero_apply_apply
      (Function.Embedding.subtype (· ∈ blocks l)) _
      ⟨j l, Finset.mem_singleton_self _⟩).trans (hcoeff (t - l) l le_rfl)
  · have hnot : i ∉ Set.range (Function.Embedding.subtype (· ∈ blocks l)) := by
      rintro ⟨⟨u, hu⟩, rfl⟩
      exact hji (Finset.mem_singleton.mp hu).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    exact LinearIsometry.piLpExtendByZero_apply_eq_zero hnot _

/-! ### Section 2: Noisy Sparse Approximation Bounds and Comparisons -/

/-- `bsrRun Φ c δ κ y` is always $(\kappa \cdot c)$-sparse. -/
theorem isSparse_bsrRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : IsSparse (κ * c) (bsrRun Φ c δ κ y) := by
  rw [bsrRun_def, isSparse_iff, ← card_signalSupport_eq_l0Norm]
  calc
    (signalSupport (bsrAlgEstimate Φ (bsrBlocksWithTol Φ c δ y) y κ)).card
      ≤ ((Finset.range κ).biUnion (bsrBlocksWithTol Φ c δ y)).card :=
        Finset.card_le_card (signalSupport_bsrAlgEstimate_subset Φ _ y κ)
    _ = (gompSupportWithTol Φ c δ y κ).card := by
        rw [(bsrBlocksWithTol_support_and_residual_eq Φ c δ y κ).1]
    _ ≤ κ * c := card_gompSupportWithTol_le Φ c δ y κ

/-- `gompRun Φ c δ κ y` is always $(\kappa \cdot c)$-sparse. -/
theorem isSparse_gompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : IsSparse (κ * c) (gompRun Φ c δ κ y) := by
  rw [gompRun_def, bsrEstimate_def]
  exact (isSparse_piLpExtendByZero _ _).trans (card_gompSupportWithTol_le Φ c δ y κ)

/-- `ompSrRun Φ κ y` is always $\kappa$-sparse. -/
theorem isSparse_ompSrRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : IsSparse κ (ompSrRun Φ κ y) := by
  rw [ompSrRun_def]; split_ifs with hd
  · rw [isSparse_iff, ← card_signalSupport_eq_l0Norm]
    obtain ⟨hsup, _⟩ := ompSrAtomSeq_support_and_residual_eq Φ y hd κ
    calc
      (signalSupport (ompSrEstimate Φ (ompSrAtomSeq Φ y hd) y κ)).card
        ≤ ((Finset.range κ).image (ompSrAtomSeq Φ y hd)).card :=
          Finset.card_le_card (signalSupport_ompSrEstimate_subset Φ _ y κ)
      _ = (ompFixedSupport Φ y κ).card := by rw [hsup]
      _ ≤ κ := card_ompFixedSupport_le Φ y κ
  · simp [isSparse_iff]

/-- Unconditional approximation-error equality between `bsrRun` and `gompRun`. -/
theorem norm_sub_toEuclideanLin_bsrRun_eq_gompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (c : ℕ) (δ : ℝ) (κ : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ =
      ‖y - Φ.toEuclideanLin (gompRun Φ c δ κ y)‖ := by
  rw [bsrRun_def, ← bsrAlgResidual_eq_sub_toEuclideanLin,
    (bsrBlocksWithTol_support_and_residual_eq Φ c δ y κ).2, gompRun_def,
    ← bsrResidual_eq_sub_toEuclideanLin_bsrEstimate]

/-- Unconditional approximation-error equality between `ompSrRun` and `ompRun`. -/
theorem norm_sub_toEuclideanLin_ompSrRun_eq_ompRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (κ : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    ‖y - Φ.toEuclideanLin (ompSrRun Φ κ y)‖ =
      ‖y - Φ.toEuclideanLin (ompRun Φ κ y)‖ := by
  rw [ompSrRun_def, ompRun_def, ← bsrResidual_eq_sub_toEuclideanLin_bsrEstimate]
  split_ifs with hd
  · obtain ⟨_, hres⟩ := ompSrAtomSeq_support_and_residual_eq Φ y hd κ
    rw [← ompSrResidual_eq_sub_toEuclideanLin, hres]
    have hrel : ∀ t : ℕ, (ompSupport Φ y t = ompFixedSupport Φ y t) ∨
        (ompSupport Φ y t ⊆ ompFixedSupport Φ y t ∧ bsrResidual Φ (ompSupport Φ y t) y = 0) := by
      intro t; induction t with
      | zero => exact Or.inl (by simp [ompSupport_def, gompSupport_def])
      | succ m ih =>
        have hstep : ompSupport Φ y (m + 1) =
            let S := ompSupport Φ y m
            let r := bsrResidual Φ S y
            if ‖r‖ ≤ 0 then S
            else if h : S.card + 1 ≤ d then S ∪ chooseBsrBlock Φ 1 S r h else S := by
          rw [ompSupport_def, gompSupport_def, gompSupportWithTol_succ, ← gompSupport_def,
            ← ompSupport_def]
        rcases ih with heq | ⟨hsub, hzero⟩
        · by_cases hr0 : bsrResidual Φ (ompFixedSupport Φ y m) y = 0
          · refine Or.inr ⟨?_, by rw [hstep]; simp [heq, hr0]⟩
            rw [hstep, ompFixedSupport_succ]; simp only [heq, hr0, norm_zero, le_rfl, ↓reduceIte]
            split_ifs <;> simp [Finset.subset_insert]
          · refine Or.inl ?_
            have hnr : ¬ ‖bsrResidual Φ (ompFixedSupport Φ y m) y‖ ≤ 0 := by
              rw [norm_le_zero_iff]; exact hr0
            rw [hstep, ompFixedSupport_succ]; simp only [heq, hnr, ↓reduceIte]
            by_cases hlt : (ompFixedSupport Φ y m).card < d
            · have hle : (ompFixedSupport Φ y m).card + 1 ≤ d := hlt
              rw [dite_eq_left hle, dite_eq_left hlt, chooseBsrBlock_one_eq_singleton,
                Finset.union_comm, Finset.singleton_union]
            · have hnotle : ¬ (ompFixedSupport Φ y m).card + 1 ≤ d := hlt
              rw [dite_eq_right hnotle, dite_eq_right hlt]
        · have hstay : ompSupport Φ y (m + 1) = ompSupport Φ y m := by rw [hstep]; simp [hzero]
          refine Or.inr ⟨hstay ▸ hsub.trans ?_, hstay ▸ hzero⟩
          rw [ompFixedSupport_succ]; dsimp only; split_ifs <;> simp [Finset.subset_insert]
    rcases hrel κ with heq | ⟨hsub, hzero⟩
    · rw [heq]
    · have hnorm := norm_bsrResidual_antitone Φ hsub y
      rw [hzero, norm_zero] at hnorm
      rw [norm_le_zero_iff.mp hnorm, hzero]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hemp : ompSupport Φ y κ = ∅ := by ext i; exact Fin.elim0 i
    rw [hemp, bsrResidual_empty, map_zero, sub_zero]

/-- `bsrAlgEstimate` minimizes $\|\boldsymbol{y} - \Phi \boldsymbol{w}\|_2$ unconditionally over
every vector $\boldsymbol{w}$ supported on $\bigcup_{m < t} \Gamma_m$. -/
theorem norm_sub_toEuclideanLin_bsrAlgEstimate_le_of_subset {N d : ℕ}
    (Φ : Matrix (Fin N) (Fin d) ℝ) (blocks : ℕ → Finset (Fin d))
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) {w : EuclideanSpace ℝ (Fin d)}
    (hw : signalSupport w ⊆ (Finset.range t).biUnion blocks) :
    ‖y - Φ.toEuclideanLin (bsrAlgEstimate Φ blocks y t)‖ ≤ ‖y - Φ.toEuclideanLin w‖ := by
  let S := (Finset.range t).biUnion blocks
  have hres : y - Φ.toEuclideanLin (bsrAlgEstimate Φ blocks y t) = bsrResidual Φ S y := by
    rw [← bsrAlgResidual_eq_sub_toEuclideanLin, bsrAlgResidual_eq_bsrResidual]
  have hw_eq : Φ.toEuclideanLin w = (submatrixCols Φ S).toEuclideanLin (restrictTo S w) := by
    rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hw]
  rw [hres, bsrResidual_def, hw_eq]
  exact pinvLeastSquares_isSubspaceLeastSquares Φ S y (restrictTo S w)

/-- Under full column rank of $\Phi_S$ ($S = \bigcup_{m < t} \Gamma_m$), `bsrAlgEstimate` is the
unique minimizer of $\|\boldsymbol{y} - \Phi \boldsymbol{w}\|_2$ over vectors supported on $S$. -/
theorem bsrAlgEstimate_unique_minimizer_of_mulVec_injective {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {blocks : ℕ → Finset (Fin d)}
    {y : EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hinj : Function.Injective (submatrixCols Φ ((Finset.range t).biUnion blocks)).mulVec)
    {w : EuclideanSpace ℝ (Fin d)} (hw : signalSupport w ⊆ (Finset.range t).biUnion blocks)
    (hmin : ‖y - Φ.toEuclideanLin w‖ ≤ ‖y - Φ.toEuclideanLin (bsrAlgEstimate Φ blocks y t)‖) :
    w = bsrAlgEstimate Φ blocks y t := by
  let S := (Finset.range t).biUnion blocks
  rw [bsrAlgEstimate_eq_bsrEstimate Φ blocks y t hinj, bsrEstimate_def]
  have hsub : IsSubspaceLeastSquares Φ S y (restrictTo S w) := by
    intro u
    have hw_eq : (submatrixCols Φ S).toEuclideanLin (restrictTo S w) = Φ.toEuclideanLin w := by
      rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hw]
    have hu_eq : (submatrixCols Φ S).toEuclideanLin u =
        Φ.toEuclideanLin
          (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ S)) u) :=
      (toEuclideanLin_piLpExtendByZero Φ S u).symm
    rw [hw_eq, hu_eq]
    exact hmin.trans (norm_sub_toEuclideanLin_bsrAlgEstimate_le_of_subset Φ blocks y t
      (signalSupport_piLpExtendByZero_subset S u))
  have heq := pinvLeastSquares_unique_of_mulVec_injective hinj hsub
  rw [← heq, piLpExtendByZero_restrictTo_of_subset hw]

/-- `bsrRun Φ c δ κ y` minimizes $\|\boldsymbol{y} - \Phi \boldsymbol{w}\|_2$ over all vectors
supported on the support `gompSupportWithTol Φ c δ y κ`. -/
theorem norm_sub_toEuclideanLin_bsrRun_le_of_subset {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (c : ℕ) (δ : ℝ) (κ : ℕ) (y : EuclideanSpace ℝ (Fin N)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : signalSupport w ⊆ gompSupportWithTol Φ c δ y κ) :
    ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ ≤ ‖y - Φ.toEuclideanLin w‖ := by
  rw [bsrRun_def]
  refine norm_sub_toEuclideanLin_bsrAlgEstimate_le_of_subset Φ _ y κ ?_
  rwa [(bsrBlocksWithTol_support_and_residual_eq Φ c δ y κ).1]

/-- `ompSrRun Φ κ y` minimizes $\|\boldsymbol{y} - \Phi \boldsymbol{w}\|_2$ over all vectors
supported on `ompFixedSupport Φ y κ`. -/
theorem norm_sub_toEuclideanLin_ompSrRun_le_of_subset {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (κ : ℕ) (y : EuclideanSpace ℝ (Fin N)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : signalSupport w ⊆ ompFixedSupport Φ y κ) :
    ‖y - Φ.toEuclideanLin (ompSrRun Φ κ y)‖ ≤ ‖y - Φ.toEuclideanLin w‖ := by
  rw [ompSrRun_def]; split_ifs with hd
  · obtain ⟨hsup, hres⟩ := ompSrAtomSeq_support_and_residual_eq Φ y hd κ
    have hw_eq : Φ.toEuclideanLin w =
        (submatrixCols Φ (ompFixedSupport Φ y κ)).toEuclideanLin
          (restrictTo (ompFixedSupport Φ y κ) w) := by
      rw [← toEuclideanLin_piLpExtendByZero, piLpExtendByZero_restrictTo_of_subset hw]
    rw [← ompSrResidual_eq_sub_toEuclideanLin, hres, bsrResidual_def, hw_eq]
    exact pinvLeastSquares_isSubspaceLeastSquares Φ (ompFixedSupport Φ y κ) y _
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hw0 : w = 0 := by ext i; exact Fin.elim0 i
    simp [hw0]

/-- For a noisy measurement $\boldsymbol{y} = \Phi \boldsymbol{x}_0 + \boldsymbol{\varepsilon}$,
if `gompSupportWithTol Φ c δ y κ` captures `signalSupport x₀`, then both `bsrRun` and `gompRun`
achieve approximation error $\|\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}\|_2 \le
\|\boldsymbol{\varepsilon}\|_2$. -/
theorem norm_sub_toEuclideanLin_bsrRun_le_noise {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {c : ℕ} {δ : ℝ} {κ : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {eps y : EuclideanSpace ℝ (Fin N)}
    (hy : y = Φ.toEuclideanLin x₀ + eps)
    (hx₀ : signalSupport x₀ ⊆ gompSupportWithTol Φ c δ y κ) :
    ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ ≤ ‖eps‖ := by
  calc
    ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖
      ≤ ‖y - Φ.toEuclideanLin x₀‖ :=
        norm_sub_toEuclideanLin_bsrRun_le_of_subset Φ c δ κ y hx₀
    _ = ‖eps‖ := by rw [hy, add_sub_cancel_left]

/-- Noisy measurement error bound $\|\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}\|_2 \le
\|\boldsymbol{\varepsilon}\|_2$ for `ompSrRun` whenever `ompFixedSupport Φ y κ` captures
`signalSupport x₀`. -/
theorem norm_sub_toEuclideanLin_ompSrRun_le_noise {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {κ : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)} {eps y : EuclideanSpace ℝ (Fin N)}
    (hy : y = Φ.toEuclideanLin x₀ + eps) (hx₀ : signalSupport x₀ ⊆ ompFixedSupport Φ y κ) :
    ‖y - Φ.toEuclideanLin (ompSrRun Φ κ y)‖ ≤ ‖eps‖ := by
  calc
    ‖y - Φ.toEuclideanLin (ompSrRun Φ κ y)‖
      ≤ ‖y - Φ.toEuclideanLin x₀‖ := norm_sub_toEuclideanLin_ompSrRun_le_of_subset Φ κ y hx₀
    _ = ‖eps‖ := by rw [hy, add_sub_cancel_left]

/-- Whenever `bsrRun` terminates at or below the halting threshold $\delta$, its sparse
approximation error satisfies $\|\boldsymbol{y} - \Phi \hat{\boldsymbol{x}}\|_2 \le \delta$. -/
theorem norm_sub_toEuclideanLin_bsrRun_le_tol {N d : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    {c : ℕ} {δ : ℝ} {κ : ℕ} {y : EuclideanSpace ℝ (Fin N)}
    (htol : ‖bsrAlgResidual Φ (bsrBlocksWithTol Φ c δ y) y κ‖ ≤ δ) :
    ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ ≤ δ := by
  rwa [bsrRun_def, ← bsrAlgResidual_eq_sub_toEuclideanLin]

/-- Comparison with `(Sparse Approximation)`: when $\kappa \cdot c \le k$, any $k$-sparse
`(Sparse Approximation)` solution bounds the approximation error of `bsrRun` from below, and if
`gompSupportWithTol` captures that solution's support, `bsrRun` achieves the exact minimal
$k$-sparse approximation error (bounded by $\|\boldsymbol{\varepsilon}\|_2$ for noisy $k$-sparse
signals). -/
theorem norm_sub_toEuclideanLin_bsrRun_eq_isSparseApproxSolution {N d : ℕ}
    {Φ : Matrix (Fin N) (Fin d) ℝ} {c k κ : ℕ} {δ : ℝ} {y : EuclideanSpace ℝ (Fin N)}
    {xopt : EuclideanSpace ℝ (Fin d)} (hkc : κ * c ≤ k)
    (hxopt : IsSparseApproxSolution Φ k y xopt) :
    ‖y - Φ.toEuclideanLin xopt‖ ≤ ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ ∧
      (signalSupport xopt ⊆ gompSupportWithTol Φ c δ y κ →
        ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ = ‖y - Φ.toEuclideanLin xopt‖) := by
  have hsp : IsSparse k (bsrRun Φ c δ κ y) := (isSparse_bsrRun Φ c δ κ y).trans hkc
  have hle : ‖y - Φ.toEuclideanLin xopt‖ ≤ ‖y - Φ.toEuclideanLin (bsrRun Φ c δ κ y)‖ :=
    hxopt.2 _ hsp
  exact ⟨hle, fun hsub ↦ le_antisymm
    (norm_sub_toEuclideanLin_bsrRun_le_of_subset Φ c δ κ y hsub) hle⟩

/-! ### Section 3: Literal Intercept-Initialized Pseudocode (`z_0 = 1`) for Counterexamples -/

/-- The all-ones intercept vector $\mathbf{1} \in \mathbb{R}^N$ initialized as $\boldsymbol{z}_0$
in the literal pseudocode of Algorithms 1 and 2. -/
def allOnesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ 1

/-- Definitional formula for `allOnesVec`. -/
theorem allOnesVec_def (N : ℕ) : allOnesVec N = WithLp.toLp 2 fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `allOnesVec`. -/
@[simp, grind =]
theorem allOnesVec_apply (N : ℕ) (i : Fin N) : allOnesVec N i = 1 := by rfl

/-- Squared norm $\|\mathbf{1}\|_2^2 = N$. -/
@[simp]
theorem norm_sq_allOnesVec (N : ℕ) : ‖allOnesVec N‖ ^ 2 = (N : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp

/-- Inner product $\langle \mathbf{1}, \mathbf{1} \rangle = N$. -/
theorem inner_allOnesVec_self (N : ℕ) : ⟪allOnesVec N, allOnesVec N⟫_ℝ = (N : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_sq_allOnesVec]

/-- Literal `alg:omp-sr` direction sequence (`model.tex:13-20`) initialized at $\boldsymbol{z}_0 =
\mathbf{1}$, with selected atoms $j_0, j_1, \dots$ indexed at steps $1, 2, \dots$. -/
noncomputable def literalOmpSrDir {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) :
    ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => allOnesVec N
  | m + 1 => Φ.colEuclidean (j m) - ∑ l : Fin (m + 1),
      (⟪literalOmpSrDir Φ j l.1, Φ.colEuclidean (j m)⟫_ℝ /
        ⟪literalOmpSrDir Φ j l.1, literalOmpSrDir Φ j l.1⟫_ℝ) • literalOmpSrDir Φ j l.1
termination_by t => t
decreasing_by exact l.2

/-- Literal `alg:omp-sr` regression coefficient $\gamma_{l, t}$ (`model.tex:19`) for $t \ge 1$. -/
noncomputable def literalOmpSrGamma {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => ⟪literalOmpSrDir Φ j l, Φ.colEuclidean (j m)⟫_ℝ /
      ⟪literalOmpSrDir Φ j l, literalOmpSrDir Φ j l⟫_ℝ

/-- Definitional formula for `literalOmpSrGamma` at step $m + 1$. -/
@[simp]
theorem literalOmpSrGamma_succ {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (l m : ℕ) : literalOmpSrGamma Φ j l (m + 1) =
      ⟪literalOmpSrDir Φ j l, Φ.colEuclidean (j m)⟫_ℝ /
        ⟪literalOmpSrDir Φ j l, literalOmpSrDir Φ j l⟫_ℝ := by rfl

/-- Initial direction $\boldsymbol{z}_0 = \mathbf{1}$ of literal `alg:omp-sr`. -/
@[simp]
theorem literalOmpSrDir_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) :
    literalOmpSrDir Φ j 0 = allOnesVec N := by rw [literalOmpSrDir]

/-- Step-$(m + 1)$ formula for `literalOmpSrDir`. -/
theorem literalOmpSrDir_succ {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) (m : ℕ) :
    literalOmpSrDir Φ j (m + 1) = Φ.colEuclidean (j m) -
      ∑ l ∈ Finset.range (m + 1), literalOmpSrGamma Φ j l (m + 1) • literalOmpSrDir Φ j l := by
  conv_lhs => rw [literalOmpSrDir]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (⟪literalOmpSrDir Φ j l, Φ.colEuclidean (j m)⟫_ℝ /
    ⟪literalOmpSrDir Φ j l, literalOmpSrDir Φ j l⟫_ℝ) • literalOmpSrDir Φ j l)]
  rfl

/-- Explicit first-step direction $\boldsymbol{z}_1$ of literal `alg:omp-sr`. -/
@[simp]
theorem literalOmpSrDir_one {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d) :
    literalOmpSrDir Φ j 1 = Φ.colEuclidean (j 0) -
      (⟪allOnesVec N, Φ.colEuclidean (j 0)⟫_ℝ / (N : ℝ)) • allOnesVec N := by
  rw [literalOmpSrDir_succ]; simp

/-- Literal `alg:omp-sr` univariate regression scalar $\beta_t$ (`model.tex:22`). -/
noncomputable def literalOmpSrBeta {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : ℝ :=
  ⟪literalOmpSrDir Φ j t, y⟫_ℝ / ⟪literalOmpSrDir Φ j t, literalOmpSrDir Φ j t⟫_ℝ

/-- Definitional formula for `literalOmpSrBeta`. -/
theorem literalOmpSrBeta_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) : literalOmpSrBeta Φ j y t =
      ⟪literalOmpSrDir Φ j t, y⟫_ℝ / ⟪literalOmpSrDir Φ j t, literalOmpSrDir Φ j t⟫_ℝ := by rfl

/-- Literal `alg:omp-sr` backtracking coefficients $b_l$ for $1 \le l \le \kappa$
(`model.tex:23-28`, omitting $l = 0$). -/
noncomputable def literalOmpSrCoeff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) : ℕ → ℝ
  | l => if _ : 1 ≤ l ∧ l ≤ κ then literalOmpSrBeta Φ j y l -
      ∑ k : Fin (κ - l),
        literalOmpSrCoeff Φ j y κ (l + 1 + k.1) * literalOmpSrGamma Φ j l (l + 1 + k.1) else 0
termination_by l => κ + 1 - l
decreasing_by omega

/-- Explicit backtracking formula for `literalOmpSrCoeff` when $1 \le l \le \kappa$. -/
theorem literalOmpSrCoeff_of_mem {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) {κ l : ℕ} (hl₁ : 1 ≤ l) (hlκ : l ≤ κ) :
    literalOmpSrCoeff Φ j y κ l = literalOmpSrBeta Φ j y l -
      ∑ k ∈ Finset.Icc (l + 1) κ, literalOmpSrCoeff Φ j y κ k * literalOmpSrGamma Φ j l k := by
  conv_lhs => rw [literalOmpSrCoeff]
  rw [dite_eq_left ⟨hl₁, hlκ⟩, Fin.sum_univ_eq_sum_range (fun k ↦
    literalOmpSrCoeff Φ j y κ (l + 1 + k) * literalOmpSrGamma Φ j l (l + 1 + k))]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ l + 1 + k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ fun _ _ ↦ rfl
  · intro k hk; rw [Finset.mem_Icc]; have hk' := Finset.mem_range.mp hk; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - (l + 1), Finset.mem_range.mpr (by omega), by omega⟩

/-- Literal `alg:omp-sr` residual $\boldsymbol{r}^\kappa = \boldsymbol{y} -
\sum_{l = 1}^\kappa b_l \boldsymbol{\varphi}_{j^l}$ (`model.tex:30`, omitting $b_0
\boldsymbol{z}_0$). -/
noncomputable def literalOmpSrResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) : EuclideanSpace ℝ (Fin N) :=
  y - ∑ l ∈ Finset.Icc 1 κ, literalOmpSrCoeff Φ j y κ l • Φ.colEuclidean (j (l - 1))

/-- Definitional formula for `literalOmpSrResidual`. -/
theorem literalOmpSrResidual_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) : literalOmpSrResidual Φ j y κ =
      y - ∑ l ∈ Finset.Icc 1 κ, literalOmpSrCoeff Φ j y κ l • Φ.colEuclidean (j (l - 1)) := by rfl

/-- Explicit 1-step residual formula for literal `alg:omp-sr`. -/
@[simp]
theorem literalOmpSrResidual_one {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) :
    literalOmpSrResidual Φ j y 1 = y - literalOmpSrBeta Φ j y 1 • Φ.colEuclidean (j 0) := by
  rw [literalOmpSrResidual_def, Finset.Icc_self, Finset.sum_singleton,
    literalOmpSrCoeff_of_mem Φ j y le_rfl le_rfl]; simp

/-- Literal `alg:omp-sr` reconstructed estimate $\boldsymbol{x} \in \mathbb{R}^d$
(`model.tex:32`). -/
noncomputable def literalOmpSrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    ∑ l ∈ (Finset.Icc 1 κ).filter (fun l ↦ j (l - 1) = i), literalOmpSrCoeff Φ j y κ l

/-- Definitional formula for `literalOmpSrEstimate`. -/
theorem literalOmpSrEstimate_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (j : ℕ → Fin d)
    (y : EuclideanSpace ℝ (Fin N)) (κ : ℕ) : literalOmpSrEstimate Φ j y κ =
      WithLp.toLp 2 fun i ↦
        ∑ l ∈ (Finset.Icc 1 κ).filter (fun l ↦ j (l - 1) = i),
          literalOmpSrCoeff Φ j y κ l := by rfl

private noncomputable def literalOmpSrStepAtoms {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) : ℕ → ℕ → Fin d
  | 0 => fun _ ↦ ⟨0, hd⟩
  | t + 1 =>
    let prev := literalOmpSrStepAtoms Φ y hd t
    let Γ := (Finset.range t).image prev
    let r := literalOmpSrResidual Φ prev y t
    Function.update prev t (if h : Γ.card < d then chooseOmpAtom Φ Γ r h else ⟨0, hd⟩)

/-- Closed-loop atom sequence selected by literal `alg:omp-sr`. -/
noncomputable def literalOmpSrAtomSeq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) (m : ℕ) : Fin d :=
  literalOmpSrStepAtoms Φ y hd (m + 1) m

private lemma literalOmpSrStepAtoms_eq_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) :
    ∀ {t m : ℕ}, m < t →
      literalOmpSrStepAtoms Φ y hd t m = literalOmpSrStepAtoms Φ y hd (m + 1) m := by
  intro t; induction t with
  | zero => intro _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · change Function.update (literalOmpSrStepAtoms Φ y hd k) k _ m = _
      rw [Function.update_of_ne (ne_of_lt hlt)]; exact ih hlt
    · rfl

private lemma literalOmpSrDir_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {j₁ j₂ : ℕ → Fin d} :
    ∀ l : ℕ, (∀ m < l, j₁ m = j₂ m) → literalOmpSrDir Φ j₁ l = literalOmpSrDir Φ j₂ l := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    cases l with
    | zero => simp
    | succ m =>
      rw [literalOmpSrDir_succ, literalOmpSrDir_succ, hl m (Nat.lt_succ_self m)]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqm : q < m + 1 := Finset.mem_range.mp hq
      have hdirq : literalOmpSrDir Φ j₁ q = literalOmpSrDir Φ j₂ q :=
        ih q hqm fun r hr ↦ hl r (hr.trans hqm)
      rw [literalOmpSrGamma_succ, literalOmpSrGamma_succ, hdirq, hl m (Nat.lt_succ_self m)]

private lemma literalOmpSrCoeff_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {j₁ j₂ : ℕ → Fin d} (y : EuclideanSpace ℝ (Fin N)) {t : ℕ}
    (hj : ∀ m < t, j₁ m = j₂ m) :
    ∀ n l : ℕ, t + 1 - l ≤ n → 1 ≤ l → l ≤ t →
      literalOmpSrCoeff Φ j₁ y t l = literalOmpSrCoeff Φ j₂ y t l := by
  intro n; induction n with
  | zero => intro l h0 _ hlt; omega
  | succ n ih =>
    intro l hle hl₁ hlt
    rw [literalOmpSrCoeff_of_mem Φ j₁ y hl₁ hlt, literalOmpSrCoeff_of_mem Φ j₂ y hl₁ hlt]
    have hdir : literalOmpSrDir Φ j₁ l = literalOmpSrDir Φ j₂ l :=
      literalOmpSrDir_congr Φ l fun m hm ↦ hj m (lt_of_lt_of_le hm hlt)
    have hbeta : literalOmpSrBeta Φ j₁ y l = literalOmpSrBeta Φ j₂ y l := by
      rw [literalOmpSrBeta_def, literalOmpSrBeta_def, hdir]
    rw [hbeta]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hlk, hkt⟩
    have hc := ih k (by omega) (by omega) hkt
    have hgam : literalOmpSrGamma Φ j₁ l k = literalOmpSrGamma Φ j₂ l k := by
      cases k with
      | zero => omega
      | succ k' => rw [literalOmpSrGamma_succ, literalOmpSrGamma_succ, hdir, hj k' hkt]
    rw [hc, hgam]

private lemma literalOmpSrResidual_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {j₁ j₂ : ℕ → Fin d} (y : EuclideanSpace ℝ (Fin N)) {t : ℕ}
    (hj : ∀ m < t, j₁ m = j₂ m) :
    literalOmpSrResidual Φ j₁ y t = literalOmpSrResidual Φ j₂ y t := by
  rw [literalOmpSrResidual_def, literalOmpSrResidual_def]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl₁, hlt⟩
  rw [literalOmpSrCoeff_congr Φ y hj (t + 1 - l) l le_rfl hl₁ hlt, hj (l - 1) (by omega)]

/-- Step equation for `literalOmpSrAtomSeq` in terms of literal `alg:omp-sr`'s residual. -/
theorem literalOmpSrAtomSeq_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (hd : 0 < d) (t : ℕ) :
    literalOmpSrAtomSeq Φ y hd t =
      let Γ := (Finset.range t).image (literalOmpSrAtomSeq Φ y hd)
      let r := literalOmpSrResidual Φ (literalOmpSrAtomSeq Φ y hd) y t
      if h : Γ.card < d then chooseOmpAtom Φ Γ r h else ⟨0, hd⟩ := by
  have hlt : ∀ m < t, literalOmpSrStepAtoms Φ y hd t m = literalOmpSrAtomSeq Φ y hd m :=
    fun _ hm ↦ literalOmpSrStepAtoms_eq_of_lt Φ y hd hm
  have himg : (Finset.range t).image (literalOmpSrStepAtoms Φ y hd t) =
      (Finset.range t).image (literalOmpSrAtomSeq Φ y hd) :=
    Finset.image_congr fun m hm ↦ hlt m (Finset.mem_range.mp hm)
  have hres : literalOmpSrResidual Φ (literalOmpSrStepAtoms Φ y hd t) y t =
      literalOmpSrResidual Φ (literalOmpSrAtomSeq Φ y hd) y t :=
    literalOmpSrResidual_congr Φ y hlt
  change Function.update (literalOmpSrStepAtoms Φ y hd t) t _ t = _
  rw [Function.update_self]; simp only [himg, hres]

/-- Closed-loop literal `alg:omp-sr` runner (`model.tex:13-33`). -/
noncomputable def literalOmpSrRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  if hd : 0 < d then literalOmpSrEstimate Φ (literalOmpSrAtomSeq Φ y hd) y κ else 0

/-- Definitional formula for `literalOmpSrRun`. -/
theorem literalOmpSrRun_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) : literalOmpSrRun Φ κ y =
      if hd : 0 < d then literalOmpSrEstimate Φ (literalOmpSrAtomSeq Φ y hd) y κ else 0 := by rfl

/-- Literal `alg:bsr` intercept projection $\boldsymbol{a}_j - \gamma_{0, j} \mathbf{1}$
(`model.tex:96-97`). -/
noncomputable def literalBsrInterceptProj {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) : Matrix (Fin N) Ω ℝ :=
  Matrix.of fun i j ↦
    Φ i j.1 - ⟪allOnesVec N, Φ.colEuclidean j.1⟫_ℝ / ⟪allOnesVec N, allOnesVec N⟫_ℝ

/-- Entrywise evaluation of `literalBsrInterceptProj`. -/
@[simp, grind =]
theorem literalBsrInterceptProj_apply {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) (i : Fin N) (j : Ω) :
    literalBsrInterceptProj Φ Ω i j =
      Φ i j.1 - ⟪allOnesVec N, Φ.colEuclidean j.1⟫_ℝ / (N : ℝ) := by
  simp [literalBsrInterceptProj]

/-- Columnwise formula for `literalBsrInterceptProj`:
$\boldsymbol{z}_j = \boldsymbol{a}_j - \gamma_{0, j} \mathbf{1}$ (`model.tex:96-97`). -/
theorem literalBsrInterceptProj_colEuclidean {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (Ω : Finset (Fin d)) (u : Ω) :
    (literalBsrInterceptProj Φ Ω).colEuclidean u =
      Φ.colEuclidean u.1 -
        (⟪allOnesVec N, Φ.colEuclidean u.1⟫_ℝ / ⟪allOnesVec N, allOnesVec N⟫_ℝ) •
          allOnesVec N := by
  ext i
  simp [Matrix.colEuclidean_apply]

/-- Literal `alg:bsr` direction matrix $Z_{\Gamma_m}$ (`model.tex:95-102`), subtracting
$\sum_{l < m} Z_{\Gamma_l} (Z_{\Gamma_l}^+ A_m)$ from `literalBsrInterceptProj`. -/
noncomputable def literalBsrBlockDir {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) : (m : ℕ) → Matrix (Fin N) (blocks m) ℝ
  | m => literalBsrInterceptProj Φ (blocks m) - ∑ l : Fin m,
      literalBsrBlockDir Φ blocks l.1 *
        ((literalBsrBlockDir Φ blocks l.1).pinv * submatrixCols Φ (blocks m))
termination_by m => m
decreasing_by exact l.2

/-- Literal `alg:bsr` block regression matrix $\boldsymbol{\gamma}_{\Gamma_l, \Gamma_m} =
Z_{\Gamma_l}^+ \Phi_{\Gamma_m}$ (`model.tex:100`). -/
noncomputable def literalBsrBlockGamma {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (l m : ℕ) : Matrix (blocks l) (blocks m) ℝ :=
  (literalBsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m)

/-- Definitional formula for `literalBsrBlockGamma`. -/
theorem literalBsrBlockGamma_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (l m : ℕ) : literalBsrBlockGamma Φ blocks l m =
      (literalBsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m) := by rfl

/-- Recursive range-sum formula for `literalBsrBlockDir`. -/
theorem literalBsrBlockDir_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (m : ℕ) :
    literalBsrBlockDir Φ blocks m = literalBsrInterceptProj Φ (blocks m) -
      ∑ l ∈ Finset.range m,
        literalBsrBlockDir Φ blocks l * literalBsrBlockGamma Φ blocks l m := by
  conv_lhs => rw [literalBsrBlockDir]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ literalBsrBlockDir Φ blocks l *
    ((literalBsrBlockDir Φ blocks l).pinv * submatrixCols Φ (blocks m)))]
  rfl

/-- Columnwise formula for `literalBsrBlockDir` matching lines 97–101 of `alg:bsr`:
$\boldsymbol{z}_j = (\boldsymbol{a}_j - \gamma_{0, j} \mathbf{1}) -
\sum_{l < m} \sum_{i \in \Gamma_l} \gamma_{i, j} \boldsymbol{z}_i$. -/
theorem literalBsrBlockDir_colEuclidean {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (m : ℕ) (u : blocks m) :
    (literalBsrBlockDir Φ blocks m).colEuclidean u =
      (literalBsrInterceptProj Φ (blocks m)).colEuclidean u -
        ∑ l ∈ Finset.range m, ∑ i : blocks l,
          literalBsrBlockGamma Φ blocks l m i u •
            (literalBsrBlockDir Φ blocks l).colEuclidean i := by
  ext r
  rw [Matrix.colEuclidean_apply, literalBsrBlockDir_eq]
  simp only [Matrix.sub_apply, Matrix.sum_apply, PiLp.sub_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Matrix.colEuclidean_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- At block step $0$, $Z_{\Gamma_1}$ equals `literalBsrInterceptProj Φ (blocks 0)`. -/
@[simp]
theorem literalBsrBlockDir_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) :
    literalBsrBlockDir Φ blocks 0 = literalBsrInterceptProj Φ (blocks 0) := by
  rw [literalBsrBlockDir_eq]; simp

/-- Literal `alg:bsr` direct regression vector $\boldsymbol{\beta}_{\Gamma_m} = Z_{\Gamma_m}^+
\boldsymbol{y}$ (`model.tex:105`). -/
noncomputable def literalBsrBlockBeta {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (m : ℕ) :
    EuclideanSpace ℝ (blocks m) := (literalBsrBlockDir Φ blocks m).pinv.toEuclideanLin y

/-- Definitional formula for `literalBsrBlockBeta`. -/
theorem literalBsrBlockBeta_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (m : ℕ) :
    literalBsrBlockBeta Φ blocks y m =
      (literalBsrBlockDir Φ blocks m).pinv.toEuclideanLin y := by rfl

/-- Literal `alg:bsr` backtracking block coefficients (`model.tex:106-114`). -/
noncomputable def literalBsrBlockCoeff {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    (l : ℕ) → EuclideanSpace ℝ (blocks l)
  | l => if _ : l < t then literalBsrBlockBeta Φ blocks y l -
      ∑ k : Fin (t - (l + 1)), (literalBsrBlockGamma Φ blocks l (l + 1 + k.1)).toEuclideanLin
        (literalBsrBlockCoeff Φ blocks y t (l + 1 + k.1)) else 0
termination_by l => t - l
decreasing_by omega

/-- Explicit backtracking formula for `literalBsrBlockCoeff` when $l < t$. -/
theorem literalBsrBlockCoeff_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : l < t) :
    literalBsrBlockCoeff Φ blocks y t l = literalBsrBlockBeta Φ blocks y l -
      ∑ k ∈ Finset.Ico (l + 1) t,
        (literalBsrBlockGamma Φ blocks l k).toEuclideanLin
          (literalBsrBlockCoeff Φ blocks y t k) := by
  conv_lhs => rw [literalBsrBlockCoeff]
  rw [dite_eq_left hl, Fin.sum_univ_eq_sum_range (fun k ↦
    (literalBsrBlockGamma Φ blocks l (l + 1 + k)).toEuclideanLin
      (literalBsrBlockCoeff Φ blocks y t (l + 1 + k)))]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ l + 1 + k) ?_ (fun _ _ _ _ h ↦ by omega) ?_ fun _ _ ↦ rfl
  · intro k hk; rw [Finset.mem_Ico]; have hk' := Finset.mem_range.mp hk; omega
  · intro k hk; rw [Finset.mem_Ico] at hk
    exact ⟨k - (l + 1), Finset.mem_range.mpr (by omega), by omega⟩

/-- Outside $\{0, \dots, t - 1\}$, `literalBsrBlockCoeff` vanishes. -/
@[simp]
theorem literalBsrBlockCoeff_of_le {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) {t l : ℕ} (hl : t ≤ l) :
    literalBsrBlockCoeff Φ blocks y t l = 0 := by
  rw [literalBsrBlockCoeff, dite_eq_right (not_lt_of_ge hl)]

/-- At the newest block $l = t$ after $t + 1$ steps of literal `alg:bsr`,
$\boldsymbol{b}_{\Gamma_t} = \boldsymbol{\beta}_{\Gamma_t}$. -/
@[simp]
theorem literalBsrBlockCoeff_last {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    literalBsrBlockCoeff Φ blocks y (t + 1) t = literalBsrBlockBeta Φ blocks y t := by
  rw [literalBsrBlockCoeff_of_lt Φ blocks y (Nat.lt_succ_self t)]; simp

/-- Literal `alg:bsr` residual $\boldsymbol{r}^t = \boldsymbol{y} - \Phi_\Gamma
\boldsymbol{b}_\Gamma$ (`model.tex:116`). -/
noncomputable def literalBsrResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  y - ∑ m ∈ Finset.range t,
    (submatrixCols Φ (blocks m)).toEuclideanLin (literalBsrBlockCoeff Φ blocks y t m)

/-- Definitional formula for `literalBsrResidual`. -/
theorem literalBsrResidual_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    literalBsrResidual Φ blocks y t = y - ∑ m ∈ Finset.range t,
      (submatrixCols Φ (blocks m)).toEuclideanLin (literalBsrBlockCoeff Φ blocks y t m) := by rfl

/-- At $t = 0$, `literalBsrResidual` equals $\boldsymbol{y}$. -/
@[simp]
theorem literalBsrResidual_zero {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    literalBsrResidual Φ blocks y 0 = y := by simp [literalBsrResidual_def]

/-- Explicit 1-step residual formula for literal `alg:bsr`. -/
@[simp]
theorem literalBsrResidual_one {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    literalBsrResidual Φ blocks y 1 = y - (submatrixCols Φ (blocks 0)).toEuclideanLin
      ((literalBsrInterceptProj Φ (blocks 0)).pinv.toEuclideanLin y) := by
  rw [literalBsrResidual_def, Finset.range_one, Finset.sum_singleton,
    literalBsrBlockCoeff_of_lt Φ blocks y Nat.zero_lt_one]
  simp [literalBsrBlockBeta_def]

/-- Literal `alg:bsr` reconstructed estimate $\boldsymbol{x} \in \mathbb{R}^d$
(`model.tex:119`). -/
noncomputable def literalBsrEstimate {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ m ∈ Finset.range t,
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ blocks m))
      (literalBsrBlockCoeff Φ blocks y t m)

/-- Definitional formula for `literalBsrEstimate`. -/
theorem literalBsrEstimate_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (blocks : ℕ → Finset (Fin d)) (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    literalBsrEstimate Φ blocks y t =
      ∑ m ∈ Finset.range t,
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ blocks m))
          (literalBsrBlockCoeff Φ blocks y t m) := by rfl

private lemma mul_pinv_mul_submatrix_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S₁ S₂ T₁ T₂ : Finset (Fin d)} (hS : S₁ = S₂) (hT : T₁ = T₂)
    (Z₁ : Matrix (Fin N) S₁ ℝ) (Z₂ : Matrix (Fin N) S₂ ℝ)
    (hZ : ∀ i j (h₁ : j ∈ S₁) (h₂ : j ∈ S₂), Z₁ i ⟨j, h₁⟩ = Z₂ i ⟨j, h₂⟩) :
    ∀ i j (h₁ : j ∈ T₁) (h₂ : j ∈ T₂),
      (Z₁ * (Z₁.pinv * submatrixCols Φ T₁)) i ⟨j, h₁⟩ =
        (Z₂ * (Z₂.pinv * submatrixCols Φ T₂)) i ⟨j, h₂⟩ := by
  subst hS; subst hT
  have heq : Z₁ = Z₂ := by ext i ⟨j, hj⟩; exact hZ i j hj hj
  subst heq; intro _ _ _ _; rfl

private lemma pinv_mul_submatrix_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S₁ S₂ T₁ T₂ : Finset (Fin d)} (hS : S₁ = S₂) (hT : T₁ = T₂)
    (Z₁ : Matrix (Fin N) S₁ ℝ) (Z₂ : Matrix (Fin N) S₂ ℝ)
    (hZ : ∀ i j (h₁ : j ∈ S₁) (h₂ : j ∈ S₂), Z₁ i ⟨j, h₁⟩ = Z₂ i ⟨j, h₂⟩) :
    ∀ i (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂) j (hj₁ : j ∈ T₁) (hj₂ : j ∈ T₂),
      (Z₁.pinv * submatrixCols Φ T₁) ⟨i, hi₁⟩ ⟨j, hj₁⟩ =
        (Z₂.pinv * submatrixCols Φ T₂) ⟨i, hi₂⟩ ⟨j, hj₂⟩ := by
  subst hS; subst hT
  have heq : Z₁ = Z₂ := by ext i ⟨j, hj⟩; exact hZ i j hj hj
  subst heq; intro _ _ _ _ _ _; rfl

private lemma pinv_toEuclideanLin_congr {N d : ℕ} {S₁ S₂ : Finset (Fin d)} (hS : S₁ = S₂)
    (Z₁ : Matrix (Fin N) S₁ ℝ) (Z₂ : Matrix (Fin N) S₂ ℝ)
    (hZ : ∀ i j (h₁ : j ∈ S₁) (h₂ : j ∈ S₂), Z₁ i ⟨j, h₁⟩ = Z₂ i ⟨j, h₂⟩)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∀ i (h₁ : i ∈ S₁) (h₂ : i ∈ S₂),
      Z₁.pinv.toEuclideanLin y ⟨i, h₁⟩ = Z₂.pinv.toEuclideanLin y ⟨i, h₂⟩ := by
  subst hS
  have heq : Z₁ = Z₂ := by ext i ⟨j, hj⟩; exact hZ i j hj hj
  subst heq; intro _ _ _; rfl

private lemma toEuclideanLin_gamma_congr {d : ℕ} {S₁ S₂ T₁ T₂ : Finset (Fin d)}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (G₁ : Matrix S₁ T₁ ℝ) (G₂ : Matrix S₂ T₂ ℝ)
    (hG : ∀ i (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂) j (hj₁ : j ∈ T₁) (hj₂ : j ∈ T₂),
      G₁ ⟨i, hi₁⟩ ⟨j, hj₁⟩ = G₂ ⟨i, hi₂⟩ ⟨j, hj₂⟩)
    (v₁ : EuclideanSpace ℝ T₁) (v₂ : EuclideanSpace ℝ T₂)
    (hv : ∀ j (hj₁ : j ∈ T₁) (hj₂ : j ∈ T₂), v₁ ⟨j, hj₁⟩ = v₂ ⟨j, hj₂⟩) :
    ∀ i (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂),
      G₁.toEuclideanLin v₁ ⟨i, hi₁⟩ = G₂.toEuclideanLin v₂ ⟨i, hi₂⟩ := by
  subst hS; subst hT
  have hGeq : G₁ = G₂ := by ext ⟨i, hi⟩ ⟨j, hj⟩; exact hG i hi hi j hj hj
  have hveq : v₁ = v₂ := by ext ⟨j, hj⟩; exact hv j hj hj
  subst hGeq; subst hveq; intro _ _ _; rfl

private lemma submatrixCols_toEuclideanLin_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {S₁ S₂ : Finset (Fin d)} (hS : S₁ = S₂)
    (v₁ : EuclideanSpace ℝ S₁) (v₂ : EuclideanSpace ℝ S₂)
    (hv : ∀ j (h₁ : j ∈ S₁) (h₂ : j ∈ S₂), v₁ ⟨j, h₁⟩ = v₂ ⟨j, h₂⟩) :
    (submatrixCols Φ S₁).toEuclideanLin v₁ = (submatrixCols Φ S₂).toEuclideanLin v₂ := by
  subst hS
  have hveq : v₁ = v₂ := by ext ⟨j, hj⟩; exact hv j hj hj
  subst hveq; rfl

private lemma literalBsrBlockDir_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {b₁ b₂ : ℕ → Finset (Fin d)} :
    ∀ m : ℕ, (∀ q ≤ m, b₁ q = b₂ q) →
      ∀ i j (h₁ : j ∈ b₁ m) (h₂ : j ∈ b₂ m),
        literalBsrBlockDir Φ b₁ m i ⟨j, h₁⟩ = literalBsrBlockDir Φ b₂ m i ⟨j, h₂⟩ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hb i j h₁ h₂
    rw [literalBsrBlockDir_eq, literalBsrBlockDir_eq]
    simp only [Matrix.sub_apply, Matrix.sum_apply, literalBsrInterceptProj_apply]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt := Finset.mem_range.mp hl
    exact mul_pinv_mul_submatrix_congr Φ (hb l hlt.le) (hb m le_rfl)
      (literalBsrBlockDir Φ b₁ l) (literalBsrBlockDir Φ b₂ l)
      (ih l hlt fun q hq ↦ hb q (hq.trans hlt.le)) i j h₁ h₂

private lemma literalBsrBlockCoeff_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {b₁ b₂ : ℕ → Finset (Fin d)} (y : EuclideanSpace ℝ (Fin N)) {t : ℕ}
    (hb : ∀ m < t, b₁ m = b₂ m) :
    ∀ n l : ℕ, t - l ≤ n →
      ∀ j (h₁ : j ∈ b₁ l) (h₂ : j ∈ b₂ l),
        literalBsrBlockCoeff Φ b₁ y t l ⟨j, h₁⟩ =
          literalBsrBlockCoeff Φ b₂ y t l ⟨j, h₂⟩ := by
  intro n; induction n with
  | zero =>
    intro l h0 j h₁ h₂; have hge : t ≤ l := by omega
    rw [literalBsrBlockCoeff_of_le Φ b₁ y hge, literalBsrBlockCoeff_of_le Φ b₂ y hge]; rfl
  | succ n ih =>
    intro l hle j h₁ h₂
    by_cases hlt : l < t
    · rw [literalBsrBlockCoeff_of_lt Φ b₁ y hlt, literalBsrBlockCoeff_of_lt Φ b₂ y hlt,
        PiLp.sub_apply, PiLp.sub_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      congr 1
      · rw [literalBsrBlockBeta_def, literalBsrBlockBeta_def]
        exact pinv_toEuclideanLin_congr (hb l hlt) _ _
          (literalBsrBlockDir_congr Φ l fun q hq ↦ hb q (hq.trans_lt hlt)) y j h₁ h₂
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_Ico.mp hk with ⟨hlk, hkt⟩
        refine toEuclideanLin_gamma_congr (hb l hlt) (hb k hkt) _ _ ?_ _ _
          (ih k (by omega)) j h₁ h₂
        intro i hi₁ hi₂ r hr₁ hr₂
        rw [literalBsrBlockGamma_def, literalBsrBlockGamma_def]
        exact pinv_mul_submatrix_congr Φ (hb l hlt) (hb k hkt) _ _
          (literalBsrBlockDir_congr Φ l fun q hq ↦ hb q (hq.trans_lt hlt))
          i hi₁ hi₂ r hr₁ hr₂
    · have hge : t ≤ l := not_lt.mp hlt
      rw [literalBsrBlockCoeff_of_le Φ b₁ y hge, literalBsrBlockCoeff_of_le Φ b₂ y hge]; rfl

private lemma literalBsrResidual_congr {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {b₁ b₂ : ℕ → Finset (Fin d)} (y : EuclideanSpace ℝ (Fin N)) {t : ℕ}
    (hb : ∀ m < t, b₁ m = b₂ m) :
    literalBsrResidual Φ b₁ y t = literalBsrResidual Φ b₂ y t := by
  rw [literalBsrResidual_def, literalBsrResidual_def]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmt := Finset.mem_range.mp hm
  exact submatrixCols_toEuclideanLin_congr Φ (hb m hmt) _ _
    (literalBsrBlockCoeff_congr Φ y hb (t - m) m le_rfl)

private noncomputable def literalBsrStepBlocks {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (c : ℕ) (δ : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℕ → ℕ → Finset (Fin d)
  | 0 => fun _ ↦ ∅
  | t + 1 =>
    let prev := literalBsrStepBlocks Φ c δ y t
    let Γ := (Finset.range t).biUnion prev
    let r := literalBsrResidual Φ prev y t
    Function.update prev t
      (if ‖r‖ ≤ δ then ∅ else if h : Γ.card + c ≤ d then chooseBsrBlock Φ c Γ r h else ∅)

private lemma literalBsrStepBlocks_eq_of_lt {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (δ : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ∀ {t m : ℕ}, m < t →
      literalBsrStepBlocks Φ c δ y t m = literalBsrStepBlocks Φ c δ y (m + 1) m := by
  intro t; induction t with
  | zero => intro _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ k ih =>
    intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · change Function.update (literalBsrStepBlocks Φ c δ y k) k _ m = _
      rw [Function.update_of_ne (ne_of_lt hlt)]; exact ih hlt
    · rfl

/-- Closed-loop block sequence selected by literal `alg:bsr` (`model.tex:89-118`). -/
noncomputable def literalBsrBlocksWithTol {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ)
    (δ : ℝ) (y : EuclideanSpace ℝ (Fin N)) (m : ℕ) : Finset (Fin d) :=
  literalBsrStepBlocks Φ c δ y (m + 1) m

/-- Closed-loop step equation for `literalBsrBlocksWithTol`. -/
theorem literalBsrBlocksWithTol_eq {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    literalBsrBlocksWithTol Φ c δ y t =
      let Γ := (Finset.range t).biUnion (literalBsrBlocksWithTol Φ c δ y)
      let r := literalBsrResidual Φ (literalBsrBlocksWithTol Φ c δ y) y t
      if ‖r‖ ≤ δ then ∅ else if h : Γ.card + c ≤ d then chooseBsrBlock Φ c Γ r h else ∅ := by
  have hlt : ∀ m < t,
      literalBsrStepBlocks Φ c δ y t m = literalBsrBlocksWithTol Φ c δ y m :=
    fun _ hm ↦ literalBsrStepBlocks_eq_of_lt Φ c δ y hm
  have hbi : (Finset.range t).biUnion (literalBsrStepBlocks Φ c δ y t) =
      (Finset.range t).biUnion (literalBsrBlocksWithTol Φ c δ y) :=
    Finset.biUnion_congr rfl fun m hm ↦ hlt m (Finset.mem_range.mp hm)
  have hres : literalBsrResidual Φ (literalBsrStepBlocks Φ c δ y t) y t =
      literalBsrResidual Φ (literalBsrBlocksWithTol Φ c δ y) y t :=
    literalBsrResidual_congr Φ y hlt
  change Function.update (literalBsrStepBlocks Φ c δ y t) t _ t = _
  rw [Function.update_self]; simp only [hbi, hres]

/-- Closed-loop literal `alg:bsr` runner after $\kappa$ iterations with stopping threshold
$\delta$ (`model.tex:89-120`). -/
noncomputable def literalBsrRun {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ)
    (κ : ℕ) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  literalBsrEstimate Φ (literalBsrBlocksWithTol Φ c δ y) y κ

/-- Definitional formula for `literalBsrRun`. -/
theorem literalBsrRun_def {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (c : ℕ) (δ : ℝ) (κ : ℕ)
    (y : EuclideanSpace ℝ (Fin N)) :
    literalBsrRun Φ c δ κ y = literalBsrEstimate Φ (literalBsrBlocksWithTol Φ c δ y) y κ := by rfl

end Papers.arxiv_2404_00146
