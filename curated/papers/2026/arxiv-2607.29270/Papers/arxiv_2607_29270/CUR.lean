module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2607_29270.MoorePenrose

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Represented Spaces, Optimal Middle Matrix, and Exact CUR Representation

This module formalizes Sections 5.1 and 5.2 of Ahmadi-Asl, Leplat, and Alkousa,
*"Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices with
Applications"* (`arXiv:2607.29270`):

1. **Represented column and row spaces (`Section 5.1`)**: `sigmaColSpace`
   (`C_σ(A) = range(A^σ)`) and `sigmaRowSpace` (`R_σ(A) = range((A^σ)ᵀ)`), submatrix subspace
   inclusions, and rank-equality characterizations for sampled column and row submatrices.
2. **Optimal middle matrix for fixed `C` and `R` (`Section 5.2`)**: `curOptimalMiddle A C R`
   (`U_* = C† A R†`), the Frobenius Pythagorean identity `cur_pythagorean`, Frobenius-norm
   optimality `cur_optimal_middle_min`, uniqueness `cur_optimal_middle_unique` under full
   `σ`-column rank of `C` and full `σ`-row rank of `R`, and a concrete non-uniqueness witness
   `exists_cur_optimal_middle_nonunique` when rank deficiency occurs.
3. **Exact CUR representation (`Section 5.2`)**: exact reconstruction `A = C U_* R` under
   column- and row-space inclusions (`cur_exact_of_sigmaSpace_le`) and under submatrix `σ`-rank
   equality (`cur_exact_of_sigmaRank_submatrix`).

## Main declarations

* `Papers.arxiv_2607_29270.sigmaColSpace`, `Papers.arxiv_2607_29270.sigmaRowSpace`,
  `Papers.arxiv_2607_29270.sigmaColSpace_submatrix_le`,
  `Papers.arxiv_2607_29270.sigmaRowSpace_submatrix_le`,
  `Papers.arxiv_2607_29270.sigmaColSpace_le_submatrix_iff_sigmaRank_eq`,
  `Papers.arxiv_2607_29270.sigmaRowSpace_le_submatrix_iff_sigmaRank_eq`.
* `Papers.arxiv_2607_29270.curOptimalMiddle`,
  `Papers.arxiv_2607_29270.curOptimalMiddle_submatrix_eq_splitQuatCurCore`,
  `Papers.arxiv_2607_29270.mul_curOptimalMiddle_mul`,
  `Papers.arxiv_2607_29270.cur_pythagorean`,
  `Papers.arxiv_2607_29270.cur_optimal_middle_min`,
  `Papers.arxiv_2607_29270.cur_optimal_middle_unique`,
  `Papers.arxiv_2607_29270.exists_cur_optimal_middle_nonunique`.
* `Papers.arxiv_2607_29270.mul_splitQuatPinv_mul_eq_self_of_sigmaColSpace_le`,
  `Papers.arxiv_2607_29270.mul_splitQuatPinv_mul_eq_self_of_sigmaRowSpace_le`,
  `Papers.arxiv_2607_29270.cur_exact_of_sigmaSpace_le`,
  `Papers.arxiv_2607_29270.cur_exact_of_sigmaRank_submatrix`.

## Source correspondence

* `main_split_Q_for_proofreading.tex`:
  - Represented spaces and rank-equivalence remark: `sigmaColSpace`, `sigmaRowSpace`,
    `sigmaColSpace_submatrix_le`, `sigmaRowSpace_submatrix_le`,
    `sigmaColSpace_le_submatrix_iff_sigmaRank_eq`,
    `sigmaRowSpace_le_submatrix_iff_sigmaRank_eq`.
  - `\label{thm:cur-optimal-middle}`, `\label{eq:cur-pythagorean}`:
    `curOptimalMiddle`, `curOptimalMiddle_submatrix_eq_splitQuatCurCore`,
    `mul_curOptimalMiddle_mul`, `cur_pythagorean`, `cur_optimal_middle_min`,
    `cur_optimal_middle_unique`, `exists_cur_optimal_middle_nonunique`.
  - `\label{cor:cur-exact-ranges}`: `mul_splitQuatPinv_mul_eq_self_of_sigmaColSpace_le`,
    `mul_splitQuatPinv_mul_eq_self_of_sigmaRowSpace_le`, `cur_exact_of_sigmaSpace_le`,
    `cur_exact_of_sigmaRank_submatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_29270

/-! ### 1. Represented Column and Row Spaces -/

section RepresentedSpaces

private lemma sum_map_id_id {α : Type*} : Sum.map (id : α → α) (id : α → α) = id := by
  ext (x | x) <;> rfl

private lemma submatrix_id_eq_mul_one_submatrix {a b c : Type*} [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (f : c → b) :
    M.submatrix id f = M * (1 : Matrix b b ℝ).submatrix id f := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The represented column space `C_σ(A) = range(A^σ)` of a split-quaternion matrix `A`. -/
def sigmaColSpace {m n : Type*} [Fintype n] (A : Matrix m n (SplitQuaternion ℝ)) :
    Submodule ℝ (m ⊕ m → ℝ) :=
  LinearMap.range (realRep A).mulVecLin

/-- The represented row space `R_σ(A) = range((A^σ)ᵀ)` of a split-quaternion matrix `A`. -/
def sigmaRowSpace {m n : Type*} [Fintype m] (A : Matrix m n (SplitQuaternion ℝ)) :
    Submodule ℝ (n ⊕ n → ℝ) :=
  LinearMap.range (realRep A)ᵀ.mulVecLin

/-- Definitional expansion of `sigmaColSpace`. -/
theorem sigmaColSpace_def {m n : Type*} [Fintype n] (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaColSpace A = LinearMap.range (realRep A).mulVecLin := by rfl

/-- Definitional expansion of `sigmaRowSpace`. -/
theorem sigmaRowSpace_def {m n : Type*} [Fintype m] (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaRowSpace A = LinearMap.range (realRep A)ᵀ.mulVecLin := by rfl

/-- Membership characterization for `sigmaColSpace A`. -/
theorem mem_sigmaColSpace_iff {m n : Type*} [Fintype n]
    {A : Matrix m n (SplitQuaternion ℝ)} {y : m ⊕ m → ℝ} :
    y ∈ sigmaColSpace A ↔ ∃ x : n ⊕ n → ℝ, (realRep A) *ᵥ x = y := by
  rw [sigmaColSpace_def, LinearMap.mem_range]
  rfl

/-- Membership characterization for `sigmaRowSpace A`. -/
theorem mem_sigmaRowSpace_iff {m n : Type*} [Fintype m]
    {A : Matrix m n (SplitQuaternion ℝ)} {x : n ⊕ n → ℝ} :
    x ∈ sigmaRowSpace A ↔ ∃ y : m ⊕ m → ℝ, (realRep A)ᵀ *ᵥ y = x := by
  rw [sigmaRowSpace_def, LinearMap.mem_range]
  rfl

/-- `Matrix.conjITranspose` commutes with submatrix extraction by swapping row and column
selectors. -/
theorem conjITranspose_submatrix {m n p q : Type*}
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    Matrix.conjITranspose (A.submatrix I J) = (Matrix.conjITranspose A).submatrix J I :=
  Matrix.conjITranspose_submatrix A I J

/-- The represented row space of `A` equals the represented column space of `A^H`. -/
theorem sigmaRowSpace_eq_sigmaColSpace_conjITranspose {m n : Type*} [Fintype m]
    (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaRowSpace A = sigmaColSpace (Matrix.conjITranspose A) := by
  rw [sigmaRowSpace_def, sigmaColSpace_def, realRep_conjITranspose]

/-- The `ℝ`-dimension of `sigmaColSpace A` equals `sigmaRank A`. -/
theorem finrank_sigmaColSpace {m n : Type*} [Fintype n]
    (A : Matrix m n (SplitQuaternion ℝ)) :
    Module.finrank ℝ (sigmaColSpace A) = sigmaRank A := by
  rw [sigmaColSpace_def, sigmaRank_def, ← Matrix.rank]

/-- The `ℝ`-dimension of `sigmaRowSpace A` equals `sigmaRank A`. -/
theorem finrank_sigmaRowSpace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n (SplitQuaternion ℝ)) :
    Module.finrank ℝ (sigmaRowSpace A) = sigmaRank A := by
  rw [sigmaRowSpace_eq_sigmaColSpace_conjITranspose, finrank_sigmaColSpace,
    sigmaRank_conjITranspose]

/-- Sampling columns from `A` gives a represented column space contained in `sigmaColSpace A`. -/
theorem sigmaColSpace_submatrix_le {m n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix m n (SplitQuaternion ℝ)) (J : k → n) :
    sigmaColSpace (A.submatrix id J) ≤ sigmaColSpace A := by
  classical
  rw [sigmaColSpace_def, sigmaColSpace_def, realRep_submatrix, sum_map_id_id,
    submatrix_id_eq_mul_one_submatrix, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- Sampling rows from `A` gives a represented row space contained in `sigmaRowSpace A`. -/
theorem sigmaRowSpace_submatrix_le {m n k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k → m) :
    sigmaRowSpace (A.submatrix I id) ≤ sigmaRowSpace A := by
  rw [sigmaRowSpace_eq_sigmaColSpace_conjITranspose,
    sigmaRowSpace_eq_sigmaColSpace_conjITranspose, conjITranspose_submatrix]
  exact sigmaColSpace_submatrix_le (Matrix.conjITranspose A) I

/-- Extracting a submatrix does not increase `sigmaRank`. -/
theorem sigmaRank_submatrix_le {m n p q : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    sigmaRank (A.submatrix I J) ≤ sigmaRank A := by
  rw [sigmaRank_def, sigmaRank_def, realRep_submatrix]
  exact Matrix.rank_submatrix_le (realRep A) (Sum.map I I) (Sum.map J J)

/-- For sampled columns `C = A.submatrix id J`, `sigmaColSpace A ≤ sigmaColSpace C` holds if and
only if `sigmaRank C = sigmaRank A`. -/
theorem sigmaColSpace_le_submatrix_iff_sigmaRank_eq {m n k : Type*}
    [Fintype n] [Fintype k]
    (A : Matrix m n (SplitQuaternion ℝ)) (J : k → n) :
    sigmaColSpace A ≤ sigmaColSpace (A.submatrix id J) ↔
      sigmaRank (A.submatrix id J) = sigmaRank A := by
  constructor
  · intro hle
    have heq : sigmaColSpace (A.submatrix id J) = sigmaColSpace A :=
      le_antisymm (sigmaColSpace_submatrix_le A J) hle
    have hfin := congrArg (fun S : Submodule ℝ (m ⊕ m → ℝ) ↦ Module.finrank ℝ S) heq
    rwa [finrank_sigmaColSpace, finrank_sigmaColSpace] at hfin
  · intro hrank
    have : Module.Finite ℝ (sigmaColSpace A) := by
      rw [sigmaColSpace_def]
      infer_instance
    have heq : sigmaColSpace (A.submatrix id J) = sigmaColSpace A :=
      Submodule.eq_of_le_of_finrank_eq (sigmaColSpace_submatrix_le A J)
        (by rw [finrank_sigmaColSpace, finrank_sigmaColSpace, hrank])
    exact heq.symm.le

/-- For sampled rows `R = A.submatrix I id`, `sigmaRowSpace A ≤ sigmaRowSpace R` holds if and only
if `sigmaRank R = sigmaRank A`. -/
theorem sigmaRowSpace_le_submatrix_iff_sigmaRank_eq {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k → m) :
    sigmaRowSpace A ≤ sigmaRowSpace (A.submatrix I id) ↔
      sigmaRank (A.submatrix I id) = sigmaRank A := by
  constructor
  · intro hle
    have heq : sigmaRowSpace (A.submatrix I id) = sigmaRowSpace A :=
      le_antisymm (sigmaRowSpace_submatrix_le A I) hle
    have hfin := congrArg (fun S : Submodule ℝ (n ⊕ n → ℝ) ↦ Module.finrank ℝ S) heq
    rwa [finrank_sigmaRowSpace, finrank_sigmaRowSpace] at hfin
  · intro hrank
    have heq : sigmaRowSpace (A.submatrix I id) = sigmaRowSpace A :=
      Submodule.eq_of_le_of_finrank_eq (sigmaRowSpace_submatrix_le A I)
        (by rw [finrank_sigmaRowSpace, finrank_sigmaRowSpace, hrank])
    exact heq.symm.le

end RepresentedSpaces

/-! ### 2. The Optimal Middle Matrix for Fixed `C` and `R` -/

section OptimalMiddle

private lemma mul_right_cancel_of_vecMul_injective {R l m n : Type*} [Semiring R]
    [Fintype m] {R₀ : Matrix m n R} (hR : Function.Injective R₀.vecMul)
    {X Y : Matrix l m R} (h : X * R₀ = Y * R₀) : X = Y := by
  ext i j
  have hrow : X.row i = Y.row i := hR <| funext fun b ↦ by
    have hb := congr_fun (congr_fun h i) b
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.row_apply] using hb
  exact congr_fun hrow j

open scoped Matrix.Norms.Frobenius InnerProductSpace in
private lemma frobenius_inner_sub_proj_eq_zero {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [Fintype k₂]
    (M : Matrix (m ⊕ m) (n ⊕ n) ℝ) (F : Matrix (m ⊕ m) (k₁ ⊕ k₁) ℝ)
    (G : Matrix (k₂ ⊕ k₂) (n ⊕ n) ℝ) (Z : Matrix (k₁ ⊕ k₁) (k₂ ⊕ k₂) ℝ) :
    ⟪M - (F * F.pinv) * M * (G.pinv * G), F * Z * G⟫_ℝ = 0 := by
  let P : Matrix (m ⊕ m) (m ⊕ m) ℝ := F * F.pinv
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℝ := G.pinv * G
  let Y : Matrix (m ⊕ m) (n ⊕ n) ℝ := F * Z * G
  have hP_symm : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv F).eq
  have hQ_symm : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul G).eq
  have hPYQ : P * Y * Q = Y := by
    calc P * Y * Q
        = (F * F.pinv * F) * Z * (G * G.pinv * G) := by simp only [P, Y, Q, Matrix.mul_assoc]
      _ = F * Z * G := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_pinv_mul_self]
      _ = Y := rfl
  change ⟪M - P * M * Q, Y⟫_ℝ = 0
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
    Matrix.transpose_mul (P * M) Q, Matrix.transpose_mul P M, hP_symm, hQ_symm, Matrix.sub_mul,
    Matrix.trace_sub]
  have htr : (Q * (Mᵀ * P) * Y).trace = (Mᵀ * Y).trace := by
    calc (Q * (Mᵀ * P) * Y).trace
        = (Q * (Mᵀ * P * Y)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Mᵀ * P * Y) * Q).trace := Matrix.trace_mul_comm Q (Mᵀ * P * Y)
      _ = (Mᵀ * (P * Y * Q)).trace := by simp only [Matrix.mul_assoc]
      _ = (Mᵀ * Y).trace := by rw [hPYQ]
  rw [htr, sub_self]

/-- The Frobenius-optimal middle matrix `U_* = C† A R†` for fixed
`C : Matrix m k₁ (SplitQuaternion ℝ)` and `R : Matrix k₂ n (SplitQuaternion ℝ)`. -/
noncomputable def curOptimalMiddle {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ)) :
    Matrix k₁ k₂ (SplitQuaternion ℝ) :=
  Matrix.splitQuatPinv C * A * Matrix.splitQuatPinv R

/-- Definitional expansion of `curOptimalMiddle`. -/
theorem curOptimalMiddle_def {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ)) :
    curOptimalMiddle A C R = Matrix.splitQuatPinv C * A * Matrix.splitQuatPinv R := by rfl

/-- Compatibility with `Matrix.splitQuatCurCore`: for sampled columns `C = A.submatrix id J` and
sampled rows `R = A.submatrix I id`, `curOptimalMiddle A C R = Matrix.splitQuatCurCore A I J`. -/
theorem curOptimalMiddle_submatrix_eq_splitQuatCurCore {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k₁ → m) (J : k₂ → n) :
    curOptimalMiddle A (A.submatrix id J) (A.submatrix I id) =
      Matrix.splitQuatCurCore A I J := by
  rw [curOptimalMiddle_def, Matrix.splitQuatCurCore_def]

/-- The real block representation of `curOptimalMiddle A C R` is `(C^σ)† A^σ (R^σ)†`. -/
@[simp] theorem realRep_curOptimalMiddle {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ)) :
    realRep (curOptimalMiddle A C R) = (realRep C).pinv * realRep A * (realRep R).pinv := by
  rw [curOptimalMiddle_def, realRep_mul, realRep_mul, realRep_splitQuatPinv,
    realRep_splitQuatPinv]

/-- `C * curOptimalMiddle A C R * R` equals `(C * C†) * A * (R† * R)`. -/
theorem mul_curOptimalMiddle_mul {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ)) :
    C * curOptimalMiddle A C R * R =
      (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) := by
  rw [curOptimalMiddle_def]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- **Pythagorean identity for fixed-`C, R` CUR approximation**: for every middle matrix
`U : Matrix k₁ k₂ (SplitQuaternion ℝ)`,
`‖A - C U R‖_F^2 = ‖A - (C C†) A (R† R)‖_F^2 + ‖(C C†) A (R† R) - C U R‖_F^2`. -/
theorem cur_pythagorean {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ))
    (U : Matrix k₁ k₂ (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNormSq (A - C * U * R) =
      Matrix.splitQuatFrobNormSq
          (A - (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R)) +
        Matrix.splitQuatFrobNormSq
          ((C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) - C * U * R) := by
  let M := realRep A
  let F := realRep C
  let G := realRep R
  let P := F * F.pinv
  let Q := G.pinv * G
  let X₁ : Matrix (m ⊕ m) (n ⊕ n) ℝ := M - P * M * Q
  let X₂ : Matrix (m ⊕ m) (n ⊕ n) ℝ := P * M * Q - F * realRep U * G
  have hX₂_form : X₂ = F * (F.pinv * M * G.pinv - realRep U) * G := by
    simp only [X₂, P, Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hinner : ⟪X₁, X₂⟫_ℝ = 0 := by
    rw [hX₂_form]
    exact frobenius_inner_sub_proj_eq_zero M F G (F.pinv * M * G.pinv - realRep U)
  have hpyth_real : ‖X₁ + X₂‖ ^ 2 = ‖X₁‖ ^ 2 + ‖X₂‖ ^ 2 := by
    rw [norm_add_sq_real, hinner, mul_zero, add_zero]
  have hsum : X₁ + X₂ = M - F * realRep U * G := by
    simp only [X₁, X₂]
    abel
  have h1 : realRep (A - C * U * R) = M - F * realRep U * G := by
    simp only [M, F, G, realRep_sub, realRep_mul]
  have h2 :
      realRep (A - (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R)) = X₁ := by
    simp only [X₁, P, Q, M, F, G, realRep_sub, realRep_mul, realRep_splitQuatPinv,
      Matrix.mul_assoc]
  have h3 :
      realRep ((C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) - C * U * R) =
        X₂ := by
    simp only [X₂, P, Q, M, F, G, realRep_sub, realRep_mul, realRep_splitQuatPinv,
      Matrix.mul_assoc]
  have hn1 : ‖realRep (A - C * U * R)‖ ^ 2 =
      2 * Matrix.splitQuatFrobNormSq (A - C * U * R) := by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_sq_realRep]
  have hn2 :
      ‖realRep (A - (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R))‖ ^ 2 =
        2 * Matrix.splitQuatFrobNormSq
          (A - (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R)) := by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_sq_realRep]
  have hn3 :
      ‖realRep ((C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) - C * U * R)‖ ^
          2 =
        2 * Matrix.splitQuatFrobNormSq
          ((C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) - C * U * R) := by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_sq_realRep]
  rw [hsum] at hpyth_real
  rw [h1] at hn1
  rw [h2] at hn2
  rw [h3] at hn3
  linarith

/-- The realized error `Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R)` equals
`Matrix.splitQuatFrobNorm (A - (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R))`. -/
theorem frobNorm_sub_mul_curOptimalMiddle_mul {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R) =
      Matrix.splitQuatFrobNorm
        (A - (C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R)) := by
  rw [mul_curOptimalMiddle_mul]

/-- **Optimality of `curOptimalMiddle`**: `U_* = C† A R†` minimizes
`Matrix.splitQuatFrobNorm (A - C U R)` over all `U : Matrix k₁ k₂ (SplitQuaternion ℝ)`. -/
theorem cur_optimal_middle_min {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ))
    (U : Matrix k₁ k₂ (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R) ≤
      Matrix.splitQuatFrobNorm (A - C * U * R) := by
  rw [frobNorm_sub_mul_curOptimalMiddle_mul, Matrix.splitQuatFrobNorm_def,
    Matrix.splitQuatFrobNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hpyth := cur_pythagorean A C R U
  linarith [Matrix.splitQuatFrobNormSq_nonneg
    ((C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) - C * U * R)]

/-- Characterization of all Frobenius-optimal middle matrices `U` for fixed `C` and `R`:
`Matrix.splitQuatFrobNorm (A - C U R) = Matrix.splitQuatFrobNorm (A - C U_* R)` if and only if
`C U R = C U_* R`. -/
theorem cur_optimal_middle_min_eq_iff {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ))
    (U : Matrix k₁ k₂ (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNorm (A - C * U * R) =
        Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R) ↔
      C * U * R = C * curOptimalMiddle A C R * R := by
  have hsq :
      Matrix.splitQuatFrobNorm (A - C * U * R) =
          Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R) ↔
        Matrix.splitQuatFrobNormSq (A - C * U * R) =
          Matrix.splitQuatFrobNormSq (A - C * curOptimalMiddle A C R * R) := by
    rw [Matrix.splitQuatFrobNorm_def, Matrix.splitQuatFrobNorm_def,
      Real.sqrt_inj (Matrix.splitQuatFrobNormSq_nonneg _)
        (Matrix.splitQuatFrobNormSq_nonneg _)]
  rw [hsq, cur_pythagorean A C R U, mul_curOptimalMiddle_mul]
  constructor
  · intro h
    have hzero : Matrix.splitQuatFrobNormSq
        ((C * Matrix.splitQuatPinv C) * A * (Matrix.splitQuatPinv R * R) - C * U * R) = 0 := by
      linarith
    rw [Matrix.splitQuatFrobNormSq_eq_zero_iff, sub_eq_zero] at hzero
    exact hzero.symm
  · intro h
    rw [← mul_curOptimalMiddle_mul, h, mul_curOptimalMiddle_mul, sub_self]
    simp

/-- **Uniqueness of the optimal middle matrix**: if `C^σ` has full column rank and `R^σ` has full
row rank, then `curOptimalMiddle A C R` is the unique minimizer of
`U ↦ Matrix.splitQuatFrobNorm (A - C U R)`. -/
theorem cur_optimal_middle_unique {m n k₁ k₂ : Type*} [Fintype m] [Fintype n]
    [Fintype k₁] [Fintype k₂] (A : Matrix m n (SplitQuaternion ℝ))
    (C : Matrix m k₁ (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ))
    (hC : (realRep C).rank = Fintype.card (k₁ ⊕ k₁))
    (hR : (realRep R).rank = Fintype.card (k₂ ⊕ k₂))
    {U : Matrix k₁ k₂ (SplitQuaternion ℝ)}
    (hmin : Matrix.splitQuatFrobNorm (A - C * U * R) =
      Matrix.splitQuatFrobNorm (A - C * curOptimalMiddle A C R * R)) :
    U = curOptimalMiddle A C R := by
  have hcur : C * U * R = C * curOptimalMiddle A C R * R :=
    (cur_optimal_middle_min_eq_iff A C R U).mp hmin
  have hrep : realRep C * (realRep U * realRep R) =
      realRep C * (realRep (curOptimalMiddle A C R) * realRep R) := by
    simpa only [realRep_mul, Matrix.mul_assoc] using congrArg realRep hcur
  have hC_inj : Function.Injective (realRep C).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (realRep C)).mp hC
  have hR_inj : Function.Injective (realRep R).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (realRep R)).mp hR
  have hUR := Matrix.mul_left_cancel_of_mulVec_injective hC_inj hrep
  have hU := mul_right_cancel_of_vecMul_injective hR_inj hUR
  exact realRep_injective hU

/-- **Non-uniqueness witness**: there exist nonzero `2 × 2` split-quaternion matrices `A, C, R` and
two distinct middle matrices `U₁ ≠ U₂` both achieving the minimum Frobenius approximation error
`Matrix.splitQuatFrobNorm (A - C * U * R)`. -/
theorem exists_cur_optimal_middle_nonunique :
    ∃ (A C R U₁ U₂ : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ)),
      A ≠ 0 ∧ C ≠ 0 ∧ R ≠ 0 ∧ U₁ ≠ U₂ ∧
      (∀ U, Matrix.splitQuatFrobNorm (A - C * U₁ * R) ≤
        Matrix.splitQuatFrobNorm (A - C * U * R)) ∧
      (∀ U, Matrix.splitQuatFrobNorm (A - C * U₂ * R) ≤
        Matrix.splitQuatFrobNorm (A - C * U * R)) := by
  let A : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) :=
    Matrix.of ![![1 + SplitQuaternion.i, SplitQuaternion.j], ![SplitQuaternion.k, 1]]
  let C : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) := Matrix.of ![![1, 0], ![0, 0]]
  let R : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) := Matrix.of ![![1, 0], ![0, 0]]
  let E : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) := Matrix.of ![![0, 0], ![0, 1]]
  let U₁ := curOptimalMiddle A C R
  let U₂ := U₁ + E
  have hA0 : A ≠ 0 := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) ↦ M 1 1) h
    simp [A] at h11
  have hC0 : C ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) ↦ M 0 0) h
    simp [C] at h00
  have hR0 : R ≠ 0 := hC0
  have hU12 : U₁ ≠ U₂ := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (SplitQuaternion ℝ) ↦ M 1 1) h
    simp only [U₂, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      E] at h11
    have h11_re := congrArg QuaternionAlgebra.re h11
    simp at h11_re
  have hCE : C * E = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [C, E, Matrix.mul_apply, Fin.sum_univ_two]
  have hCU : C * U₂ * R = C * U₁ * R := by
    simp only [U₂, Matrix.mul_add, hCE, add_zero]
  refine ⟨A, C, R, U₁, U₂, hA0, hC0, hR0, hU12, ?_, ?_⟩
  · intro U
    exact cur_optimal_middle_min A C R U
  · intro U
    rw [hCU]
    exact cur_optimal_middle_min A C R U

end OptimalMiddle

/-! ### 3. Exact CUR Representation -/

section ExactCUR

/-- If `sigmaColSpace A ≤ sigmaColSpace C`, then the left orthogonal projector `C * C†` fixes `A`:
`C * Matrix.splitQuatPinv C * A = A`. -/
theorem mul_splitQuatPinv_mul_eq_self_of_sigmaColSpace_le {m n k₁ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁]
    (A : Matrix m n (SplitQuaternion ℝ)) (C : Matrix m k₁ (SplitQuaternion ℝ))
    (hC : sigmaColSpace A ≤ sigmaColSpace C) :
    C * Matrix.splitQuatPinv C * A = A := by
  have hcol : ∀ j : n ⊕ n, (realRep A).col j ∈ LinearMap.range (realRep C).mulVecLin := fun j ↦
    hC (Matrix.col_mem_range_mulVecLin (realRep A) j)
  obtain ⟨G, hG⟩ := Matrix.exists_mul_eq_of_range_le hcol
  apply realRep_injective
  rw [realRep_mul, realRep_mul, realRep_splitQuatPinv, ← hG, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self]

/-- If `sigmaRowSpace A ≤ sigmaRowSpace R`, then the right orthogonal projector `R† * R` fixes `A`:
`A * Matrix.splitQuatPinv R * R = A`. -/
theorem mul_splitQuatPinv_mul_eq_self_of_sigmaRowSpace_le {m n k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (R : Matrix k₂ n (SplitQuaternion ℝ))
    (hR : sigmaRowSpace A ≤ sigmaRowSpace R) :
    A * Matrix.splitQuatPinv R * R = A := by
  rw [sigmaRowSpace_eq_sigmaColSpace_conjITranspose,
    sigmaRowSpace_eq_sigmaColSpace_conjITranspose] at hR
  have h := mul_splitQuatPinv_mul_eq_self_of_sigmaColSpace_le
    (Matrix.conjITranspose A) (Matrix.conjITranspose R) hR
  have hconj := congrArg Matrix.conjITranspose h
  simpa only [Matrix.conjITranspose_mul, Matrix.splitQuatPinv_conjITranspose,
    Matrix.conjITranspose_conjITranspose, Matrix.mul_assoc] using hconj

/-- **Exact CUR representation**: if `sigmaColSpace A ≤ sigmaColSpace C` and
`sigmaRowSpace A ≤ sigmaRowSpace R`, then `A = C * curOptimalMiddle A C R * R`. -/
theorem cur_exact_of_sigmaSpace_le {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (C : Matrix m k₁ (SplitQuaternion ℝ))
    (R : Matrix k₂ n (SplitQuaternion ℝ))
    (hC : sigmaColSpace A ≤ sigmaColSpace C)
    (hR : sigmaRowSpace A ≤ sigmaRowSpace R) :
    A = C * curOptimalMiddle A C R * R := by
  rw [mul_curOptimalMiddle_mul, mul_splitQuatPinv_mul_eq_self_of_sigmaColSpace_le A C hC,
    ← Matrix.mul_assoc, mul_splitQuatPinv_mul_eq_self_of_sigmaRowSpace_le A R hR]

/-- **Exact CUR representation from sampled submatrix `σ`-ranks**: when `C = A.submatrix id J` and
`R = A.submatrix I id` satisfy `sigmaRank C = sigmaRank A` and `sigmaRank R = sigmaRank A`, their
represented column and row spaces contain those of `A`, and `A = C * curOptimalMiddle A C R * R`. -/
theorem cur_exact_of_sigmaRank_submatrix {m n k₁ k₂ : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [Fintype k₂]
    (A : Matrix m n (SplitQuaternion ℝ)) (I : k₁ → m) (J : k₂ → n)
    (hC : sigmaRank (A.submatrix id J) = sigmaRank A)
    (hR : sigmaRank (A.submatrix I id) = sigmaRank A) :
    sigmaColSpace A ≤ sigmaColSpace (A.submatrix id J) ∧
      sigmaRowSpace A ≤ sigmaRowSpace (A.submatrix I id) ∧
      A = A.submatrix id J *
        curOptimalMiddle A (A.submatrix id J) (A.submatrix I id) *
        A.submatrix I id := by
  have hcol := (sigmaColSpace_le_submatrix_iff_sigmaRank_eq A J).mpr hC
  have hrow := (sigmaRowSpace_le_submatrix_iff_sigmaRank_eq A I).mpr hR
  exact ⟨hcol, hrow, cur_exact_of_sigmaSpace_le A (A.submatrix id J) (A.submatrix I id) hcol hrow⟩

end ExactCUR

end Papers.arxiv_2607_29270
