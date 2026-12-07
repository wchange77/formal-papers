module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeinab Sedaghatjoo, Hossein Hosseinzadeh,
   Bahram Sadeghi Bigham, "Local Binary Pattern(LBP) Optimization for Feature Extraction",
   arXiv:2407.18665 (v1), https://arxiv.org/abs/2407.18665. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_2407_18665.MatrixRepresentation
public import TauCeti.Analysis.InnerProductSpace.KyFan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SVD Optimization of LBP Transformation Matrices

This module formalizes Section 5 of Zeinab Sedaghatjoo, Hossein Hosseinzadeh, and Bahram Sadeghi
Bigham, *Local Binary Pattern(LBP) Optimization for Feature Extraction* (`arXiv:2407.18665v1`),
characterizing optimal left and right LBP transformation matrices $T$ and $H$ via the Singular
Value Decomposition (SVD) $\bar{E}_{1,2} = U \Sigma V^T$:

* **Theorem 5.1**: variational bound
  $|\mathbf{u}^T \bar{E}_{1,2} \mathbf{v}| \le |\mathbf{u}_1^T \bar{E}_{1,2} \mathbf{v}_1| =
  \sigma_1$ for unit vectors $\mathbf{u} \in \mathbb{R}^{n^2}$ and $\mathbf{v} \in
  \mathbb{R}^{256}$.
* **Corollary 5.1**: rank-one optimality
  $T = \mathbf{u}_1^T$, $H = \mathbf{v}_1$ maximizing $|\bar{F}_{1,2}|$ when $l = m = 1$.
* **Theorem 5.2**: Ky Fan / nuclear-norm optimality
  $\|T \bar{E}_{1,2} H\|_* \le \|\tilde{U}^T \bar{E}_{1,2} \tilde{V}\|_* =
  \sum_{i=1}^{\min(l,m)} \sigma_i$ over matrices $T$ with orthonormal rows and $H$ with
  orthonormal columns.
* **Corollary 5.2**: diagonalization
  $\tilde{U}^T \bar{E}_{1,2} \tilde{V} = \mathrm{diag}(\sigma_1, \dots, \sigma_m)$ when $l = m$.

## Main declarations

* `Papers.arxiv_2407_18665.svdLeftCol`, `Papers.arxiv_2407_18665.svdRightCol`: left and right
  singular vectors $\mathbf{u}_i, \mathbf{v}_j$ extracted from `Matrix.FullSVD P 256`.
* `Papers.arxiv_2407_18665.abs_dotProduct_mulVec_le_topSingularValue`,
  `Papers.arxiv_2407_18665.abs_dotProduct_mulVec_topSingularVectors`: bilinear singular-value
  upper bound and attainment at $(\mathbf{u}_1, \mathbf{v}_1)$.
* `Papers.arxiv_2407_18665.optimalRowTransform1`,
  `Papers.arxiv_2407_18665.optimalColTransform1`,
  `Papers.arxiv_2407_18665.abs_lbpFeatures_rankOne_le`: rank-one optimal transforms
  $T = \mathbf{u}_1^T$ and $H = \mathbf{v}_1$ for $l = m = 1$.
* `Papers.arxiv_2407_18665.truncatedLeftMatrix`,
  `Papers.arxiv_2407_18665.truncatedRightMatrix`,
  `Papers.arxiv_2407_18665.truncatedSVDFeatures_eq_diagonal`,
  `Papers.arxiv_2407_18665.nuclearNorm_optimalTruncated_eq_sum_singularValues`,
  `Papers.arxiv_2407_18665.nuclearNorm_lbpFeatures_le_sum_singularValues`: truncated
  singular-vector matrices $\tilde{U}, \tilde{V}$, diagonalization for $l = m$, and nuclear-norm
  optimality on `Matrix.nuclearNorm` over all matrices with orthonormal rows and columns.

## Source correspondence

Corresponds to `latex3.tex` (`arXiv:2407.18665v1`, Section 5
`\section{Optimal transformation matrices }\label{Sec5}`, lines 323–410):
- Equation `\eqref{svd}`: `Matrix.FullSVD.IsFullSVD` from `PaperLib.Analysis.Matrix.CompactSVD`.
- `Theorem \ref{th1}` (lines 346–374): `dotProduct_mulVec_eq_sum_singularValues`,
  `abs_dotProduct_mulVec_le_topSingularValue`, `abs_dotProduct_mulVec_topSingularVectors`.
- `Corollary \ref{o1}` (lines 376–382): `optimalRowTransform1`, `optimalColTransform1`,
  `abs_lbpFeatures_rankOne_le`.
- `Theorem` (lines 391–403): `truncatedLeftMatrix`, `truncatedRightMatrix`,
  `nuclearNorm_optimalTruncated_eq_sum_singularValues`,
  `nuclearNorm_lbpFeatures_le_sum_singularValues` (using `Matrix.nuclearNorm` from
  `PaperLib.Analysis.Matrix.NuclearNorm`).
- `Corollary` (lines 407–409): `truncatedSVDFeatures_apply`, `truncatedSVDFeatures_eq_diagonal`.

## Formalization Notes

None. (In Theorem 5.2, the unspecified norm $\|\cdot\|$ in
$\|T \bar{E}_{1,2} H\| \le \|\tilde{U}^T \bar{E}_{1,2} \tilde{V}\| =
\sum_{i=1}^{\min(l,m)} \sigma_i$ is formalized as the canonical matrix nuclear / trace norm
`Matrix.nuclearNorm`, and the row count $l$ of $T \in \mathbb{R}^{l \times P}$ satisfies the
standard dimension bound $l \le P$.)
-/

@[expose] public section

namespace Papers.arxiv_2407_18665

open scoped Matrix InnerProductSpace

/-! ### 1. Singular Vectors and Orthogonality Helpers -/

section SingularVectors

/-- The `i`-th left singular vector (column `i` of `D.U`) of `D : Matrix.FullSVD P 256`. -/
def svdLeftCol {P : ℕ} (D : Matrix.FullSVD P 256) (i : Fin P) : Fin P → ℝ :=
  fun r ↦ D.U r i

@[simp]
theorem svdLeftCol_apply {P : ℕ} (D : Matrix.FullSVD P 256) (i : Fin P) (r : Fin P) :
    svdLeftCol D i r = D.U r i := rfl

/-- The `j`-th right singular vector (column `j` of `D.V`) of `D : Matrix.FullSVD P 256`. -/
def svdRightCol {P : ℕ} (D : Matrix.FullSVD P 256) (j : Fin 256) : Fin 256 → ℝ :=
  fun c ↦ D.V c j

@[simp]
theorem svdRightCol_apply {P : ℕ} (D : Matrix.FullSVD P 256) (j : Fin 256) (c : Fin 256) :
    svdRightCol D j c = D.V c j := rfl

/-- Columns of a matrix satisfying `Q.IsOrthonormalCols` form an orthonormal family in
`EuclideanSpace ℝ`. -/
theorem orthonormal_cols_of_isOrthonormalCols {p q : ℕ} {Q : Matrix (Fin p) (Fin q) ℝ}
    (hQ : Q.IsOrthonormalCols) :
    Orthonormal ℝ (fun j : Fin q ↦ WithLp.toLp 2 (fun i : Fin p ↦ Q i j)) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  have hgram := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) j₁) j₂
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hgram

/-- Multiplication on the left by a matrix `Q` with orthonormal columns preserves Euclidean inner
products. -/
theorem inner_toEuclideanLin_of_isOrthonormalCols {p q : ℕ} {Q : Matrix (Fin p) (Fin q) ℝ}
    (hQ : Q.IsOrthonormalCols) (x y : EuclideanSpace ℝ (Fin q)) :
    ⟪Matrix.toEuclideanLin Q x, Matrix.toEuclideanLin Q y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hgram : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin p, (∑ j₂ : Fin q, Q i j₂ * y.ofLp j₂) * (∑ j₁ : Fin q, Q i j₁ * x.ofLp j₁)
        = ∑ i : Fin p, ∑ j₁ : Fin q, ∑ j₂ : Fin q,
            (Qᵀ j₁ i * Q i j₂) * (y.ofLp j₂ * x.ofLp j₁) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          simp only [Matrix.transpose_apply]
          ring
    _ = ∑ j₁ : Fin q, ∑ j₂ : Fin q,
          (∑ i : Fin p, Qᵀ j₁ i * Q i j₂) * (y.ofLp j₂ * x.ofLp j₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ j₁ : Fin q, ∑ j₂ : Fin q,
          (1 : Matrix (Fin q) (Fin q) ℝ) j₁ j₂ * (y.ofLp j₂ * x.ofLp j₁) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          have hentry := congrFun (congrFun hgram j₁) j₂
          rw [Matrix.mul_apply] at hentry
          rw [hentry]
    _ = ∑ i : Fin q, y.ofLp i * x.ofLp i := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          simp [Matrix.one_apply]

/-- Multiplication on the left by a matrix `Q` with orthonormal columns maps any orthonormal
family to an orthonormal family. -/
theorem orthonormal_comp_toEuclideanLin_of_isOrthonormalCols {ι p q : ℕ}
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Q.IsOrthonormalCols)
    {v : Fin ι → EuclideanSpace ℝ (Fin q)} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (fun i : Fin ι ↦ Matrix.toEuclideanLin Q (v i)) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i₁ i₂
  rw [inner_toEuclideanLin_of_isOrthonormalCols hQ, hv i₁ i₂]

end SingularVectors

/-! ### 2. Variational Bound on Bilinear Forms (Theorem 5.1 and Corollary 5.1) -/

section BilinearBound

/-- Expansion of `uᵀ M v` in the singular vector bases of `D : Matrix.FullSVD P 256` with
expansion coefficients `α = D.Uᵀ *ᵥ u` and `β = D.Vᵀ *ᵥ v`. -/
theorem dotProduct_mulVec_eq_sum_singularValues {P : ℕ} {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M)
    (u : Fin P → ℝ) (v : Fin 256 → ℝ) :
    dotProduct u (M *ᵥ v) =
      ∑ k : Fin (min P 256),
        D.s k * ((D.Uᵀ *ᵥ u) (Fin.castLE (min_le_left P 256) k)) *
          ((D.Vᵀ *ᵥ v) (Fin.castLE (min_le_right P 256) k)) := by
  have hM : M = D.U * D.sigmaMatrix * D.Vᵀ := hD.2.2.2.2
  rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]
  rw [dotProduct]
  have hterm : ∀ i : Fin P,
      (D.Uᵀ *ᵥ u) i * (D.sigmaMatrix *ᵥ (D.Vᵀ *ᵥ v)) i =
        if hi : i.1 < 256 then
          D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ * (D.Uᵀ *ᵥ u) i *
            (D.Vᵀ *ᵥ v) ⟨i.1, hi⟩
        else 0 := by
    intro i
    have hsig : (D.sigmaMatrix *ᵥ (D.Vᵀ *ᵥ v)) i =
        if hi : i.1 < 256 then
          D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ * (D.Vᵀ *ᵥ v) ⟨i.1, hi⟩
        else 0 := by
      rw [Matrix.mulVec, dotProduct]
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp only [Matrix.FullSVD.sigmaMatrix_apply, ↓reduceDIte]
        · intro b _ hb
          have hne : i.1 ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
          simp only [Matrix.FullSVD.sigmaMatrix_apply, hne, ↓reduceDIte, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : i.1 ≠ j.1 := fun h ↦ hi (h ▸ j.2)
        simp only [Matrix.FullSVD.sigmaMatrix_apply, hne, ↓reduceDIte, zero_mul]
    rw [hsig]
    split_ifs <;> ring
  simp only [Matrix.mulVec_transpose] at hterm
  refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin P ↦ i.1 < 256)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij
      (fun i hi ↦ ⟨i.1, Nat.lt_min.2 ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min P 256) → ℕ) h))
      (fun k _ ↦ ⟨Fin.castLE (min_le_left P 256) k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.2 (min_le_right P 256)⟩,
        Fin.ext rfl⟩)
      (fun i hi ↦ ?_)
    have hi256 : i.1 < 256 := (Finset.mem_filter.mp hi).2
    simp only [hi256, ↓reduceDIte, Matrix.mulVec_transpose, Fin.castLE_mk]
  · intro i _ hi
    have hnot : ¬ i.1 < 256 := by simpa using hi
    simp [hnot]

/-- Multiplication by an orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin p) ℝ` preserves the
Euclidean self-dot-product `dotProduct x x`. -/
theorem dotProduct_orthogonal_transpose_mulVec {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) (x : Fin p → ℝ) :
    dotProduct (Qᵀ *ᵥ x) (Qᵀ *ᵥ x) = dotProduct x x := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hQ
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc
    ∑ i : Fin p, (∑ j₁ : Fin p, Q j₁ i * x j₁) * (∑ j₂ : Fin p, Q j₂ i * x j₂)
        = ∑ i : Fin p, ∑ j₁ : Fin p, ∑ j₂ : Fin p, (Q j₁ i * Q j₂ i) * (x j₁ * x j₂) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          ring
    _ = ∑ j₁ : Fin p, ∑ j₂ : Fin p, (∑ i : Fin p, Q j₁ i * Qᵀ i j₂) * (x j₁ * x j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.transpose_apply]
    _ = ∑ j₁ : Fin p, ∑ j₂ : Fin p,
          (1 : Matrix (Fin p) (Fin p) ℝ) j₁ j₂ * (x j₁ * x j₂) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
          have hentry := congrFun (congrFun hQQ j₁) j₂
          rw [Matrix.mul_apply] at hentry
          rw [hentry]
    _ = ∑ j₁ : Fin p, x j₁ * x j₁ := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          simp [Matrix.one_apply]

/-- **Theorem 5.1 (`\label{th1}`, upper bound)**: for any two unit vectors `u ∈ ℝ^P` and
`v ∈ ℝ^256`, `|uᵀ M v| ≤ σ₁`, where `σ₁ = D.s 0` is the leading singular value of `M`. -/
theorem abs_dotProduct_mulVec_le_topSingularValue {P : ℕ} [NeZero P]
    {D : Matrix.FullSVD P 256} {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M)
    {u : Fin P → ℝ} {v : Fin 256 → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    |dotProduct u (M *ᵥ v)| ≤ D.s ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩ := by
  let k₀ : Fin (min P 256) := ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩
  set α : Fin P → ℝ := D.Uᵀ *ᵥ u
  set β : Fin 256 → ℝ := D.Vᵀ *ᵥ v
  have hα_norm : ∑ i : Fin P, α i ^ 2 = 1 := by
    have h := dotProduct_orthogonal_transpose_mulVec hD.1 u
    simp only [α, dotProduct, ← sq] at h ⊢
    rw [h]
    simpa only [dotProduct, ← sq] using hu
  have hβ_norm : ∑ j : Fin 256, β j ^ 2 = 1 := by
    have h := dotProduct_orthogonal_transpose_mulVec hD.2.1 v
    simp only [β, dotProduct, ← sq] at h ⊢
    rw [h]
    simpa only [dotProduct, ← sq] using hv
  have hα_sub : ∑ k : Fin (min P 256), α (Fin.castLE (min_le_left P 256) k) ^ 2 ≤ 1 := by
    have hmap : ∑ k : Fin (min P 256), α (Fin.castLE (min_le_left P 256) k) ^ 2 =
        ∑ i ∈ Finset.univ.map (Fin.castLEEmb (min_le_left P 256)), α i ^ 2 :=
      (Finset.sum_map Finset.univ (Fin.castLEEmb (min_le_left P 256)) (fun i ↦ α i ^ 2)).symm
    rw [hmap, ← hα_norm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hβ_sub : ∑ k : Fin (min P 256), β (Fin.castLE (min_le_right P 256) k) ^ 2 ≤ 1 := by
    have hmap : ∑ k : Fin (min P 256), β (Fin.castLE (min_le_right P 256) k) ^ 2 =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb (min_le_right P 256)), β j ^ 2 :=
      (Finset.sum_map Finset.univ (Fin.castLEEmb (min_le_right P 256)) (fun j ↦ β j ^ 2)).symm
    rw [hmap, ← hβ_norm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [dotProduct_mulVec_eq_sum_singularValues hD u v]
  calc
    |∑ k : Fin (min P 256),
        D.s k * α (Fin.castLE (min_le_left P 256) k) * β (Fin.castLE (min_le_right P 256) k)|
        ≤ ∑ k : Fin (min P 256),
            |D.s k * α (Fin.castLE (min_le_left P 256) k) *
              β (Fin.castLE (min_le_right P 256) k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (min P 256),
          D.s k * |α (Fin.castLE (min_le_left P 256) k) *
            β (Fin.castLE (min_le_right P 256) k)| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, abs_mul, abs_of_nonneg (hD.2.2.1 k)]
    _ ≤ ∑ k : Fin (min P 256),
          D.s k₀ * ((α (Fin.castLE (min_le_left P 256) k) ^ 2 +
            β (Fin.castLE (min_le_right P 256) k) ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hσ_le : D.s k ≤ D.s k₀ := hD.2.2.2.1 (Nat.zero_le k.1)
        have hamgm : |α (Fin.castLE (min_le_left P 256) k) *
            β (Fin.castLE (min_le_right P 256) k)| ≤
            (α (Fin.castLE (min_le_left P 256) k) ^ 2 +
              β (Fin.castLE (min_le_right P 256) k) ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|α (Fin.castLE (min_le_left P 256) k)| -
            |β (Fin.castLE (min_le_right P 256) k)|),
            sq_abs (α (Fin.castLE (min_le_left P 256) k)),
            sq_abs (β (Fin.castLE (min_le_right P 256) k))]
        exact mul_le_mul hσ_le hamgm (abs_nonneg _) (hD.2.2.1 k₀)
    _ = D.s k₀ * ((∑ k : Fin (min P 256), α (Fin.castLE (min_le_left P 256) k) ^ 2 +
          ∑ k : Fin (min P 256), β (Fin.castLE (min_le_right P 256) k) ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ D.s k₀ * ((1 + 1) / 2) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (hD.2.2.1 k₀)
    _ = D.s k₀ := by ring

/-- **Theorem 5.1 (`\label{th1}`, attainment)**: the leading left and right singular vectors
`u₁ = svdLeftCol D 0` and `v₁ = svdRightCol D 0` are unit vectors satisfying
`u₁ᵀ M v₁ = σ₁` and `|u₁ᵀ M v₁| = σ₁`. -/
theorem abs_dotProduct_mulVec_topSingularVectors {P : ℕ} [NeZero P]
    {D : Matrix.FullSVD P 256} {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) :
    let i₀ : Fin P := ⟨0, NeZero.pos P⟩
    let j₀ : Fin 256 := ⟨0, by decide⟩
    let k₀ : Fin (min P 256) := ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩
    dotProduct (svdLeftCol D i₀) (svdLeftCol D i₀) = 1 ∧
      dotProduct (svdRightCol D j₀) (svdRightCol D j₀) = 1 ∧
      dotProduct (svdLeftCol D i₀) (M *ᵥ svdRightCol D j₀) = D.s k₀ ∧
      |dotProduct (svdLeftCol D i₀) (M *ᵥ svdRightCol D j₀)| = D.s k₀ := by
  dsimp only
  have h0_min : 0 < min P 256 := Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩
  let _ : NeZero (min P 256) := ⟨h0_min.ne'⟩
  let k₀ : Fin (min P 256) := 0
  have hi0 : (⟨0, NeZero.pos P⟩ : Fin P) = 0 := Fin.ext rfl
  have hj0 : (⟨0, by decide⟩ : Fin 256) = 0 := Fin.ext rfl
  have hk0 : (⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩ : Fin (min P 256)) = k₀ := Fin.ext rfl
  rw [hi0, hj0, hk0]
  have hcastL : Fin.castLE (min_le_left P 256) k₀ = (0 : Fin P) := Fin.ext rfl
  have hcastR : Fin.castLE (min_le_right P 256) k₀ = (0 : Fin 256) := Fin.ext rfl
  have hthin := hD.toOrderedThinSVD.1
  have hu_norm : dotProduct (svdLeftCol D 0) (svdLeftCol D 0) = 1 := by
    have h := hthin.dotProduct_col_U k₀ k₀
    simp only [Matrix.FullSVD.toThin_U, Matrix.submatrix_apply, id_eq, hcastL, ↓reduceIte] at h
    exact h
  have hv_norm : dotProduct (svdRightCol D 0) (svdRightCol D 0) = 1 := by
    have h := hthin.dotProduct_col_V k₀ k₀
    simp only [Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq, hcastR, ↓reduceIte] at h
    exact h
  have hmul : M *ᵥ svdRightCol D 0 = D.s k₀ • svdLeftCol D 0 := by
    have h := hthin.mulVec_col_V k₀
    simp only [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s,
      Matrix.submatrix_apply, id_eq, hcastL, hcastR] at h
    exact h
  have hval : dotProduct (svdLeftCol D 0) (M *ᵥ svdRightCol D 0) = D.s k₀ := by
    rw [hmul, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  exact ⟨hu_norm, hv_norm, hval, by rw [hval, abs_of_nonneg (hD.2.2.1 k₀)]⟩

/-- Optimal $1 \times P$ row transformation matrix $T = \mathbf{u}_1^T$ for $l = 1$. -/
def optimalRowTransform1 {P : ℕ} [NeZero P] (D : Matrix.FullSVD P 256) :
    Matrix (Fin 1) (Fin P) ℝ :=
  Matrix.of fun _ p ↦ svdLeftCol D ⟨0, NeZero.pos P⟩ p

/-- Optimal $256 \times 1$ column transformation matrix $H = \mathbf{v}_1$ for $m = 1$. -/
def optimalColTransform1 {P : ℕ} (D : Matrix.FullSVD P 256) :
    Matrix (Fin 256) (Fin 1) ℝ :=
  Matrix.of fun b _ ↦ svdRightCol D ⟨0, by decide⟩ b

/-- `optimalRowTransform1 D` has orthonormal rows
(`(optimalRowTransform1 D)ᵀ.IsOrthonormalCols`). -/
theorem isOrthonormalCols_transpose_optimalRowTransform1 {P : ℕ} [NeZero P]
    {D : Matrix.FullSVD P 256} {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) :
    (optimalRowTransform1 D)ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  ext i j
  fin_cases i
  fin_cases j
  have hu := (abs_dotProduct_mulVec_topSingularVectors hD).1
  simpa only [Matrix.mul_apply, optimalRowTransform1, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.one_apply, ↓reduceIte, dotProduct] using hu

/-- `optimalColTransform1 D` has orthonormal columns
(`(optimalColTransform1 D).IsOrthonormalCols`). -/
theorem isOrthonormalCols_optimalColTransform1 {P : ℕ}
    {D : Matrix.FullSVD P 256} {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) :
    (optimalColTransform1 D).IsOrthonormalCols := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 256) ℝ).mp hD.2.1
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i
  fin_cases j
  have h00 := congrFun (congrFun hV ⟨0, by decide⟩) ⟨0, by decide⟩
  simpa only [Matrix.mul_apply, optimalColTransform1, svdRightCol, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] using h00

/-- **Corollary 5.1**: for $l = m = 1$, over all $T \in \mathbb{R}^{1 \times P}$
with orthonormal row and $H \in \mathbb{R}^{256 \times 1}$ with orthonormal column,
`|(T M H) 0 0|` is maximized at $T = \mathbf{u}_1^T$ and $H = \mathbf{v}_1$ with value
$\sigma_1$. -/
theorem abs_lbpFeatures_rankOne_le {P : ℕ} [NeZero P] {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M)
    {T : Matrix (Fin 1) (Fin P) ℝ} (hT : Tᵀ.IsOrthonormalCols)
    {H : Matrix (Fin 256) (Fin 1) ℝ} (hH : H.IsOrthonormalCols) :
    |(lbpFeatures T M H) 0 0| ≤
      |(lbpFeatures (optimalRowTransform1 D) M (optimalColTransform1 D)) 0 0| ∧
      |(lbpFeatures (optimalRowTransform1 D) M (optimalColTransform1 D)) 0 0| =
        D.s ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩ := by
  have hu : dotProduct (T 0) (T 0) = 1 := by
    have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hT) 0) 0
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      dotProduct] using h
  have hv : dotProduct (fun b ↦ H b 0) (fun b ↦ H b 0) = 1 := by
    have h := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hH) 0) 0
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
      dotProduct] using h
  have hTH_entry : (lbpFeatures T M H) 0 0 = dotProduct (T 0) (M *ᵥ fun b ↦ H b 0) := by
    rw [lbpFeatures_def, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hopt_entry :
      (lbpFeatures (optimalRowTransform1 D) M (optimalColTransform1 D)) 0 0 =
        dotProduct (svdLeftCol D ⟨0, NeZero.pos P⟩) (M *ᵥ svdRightCol D ⟨0, by decide⟩) := by
    rw [lbpFeatures_def, Matrix.mul_apply]
    simp only [optimalRowTransform1, optimalColTransform1, Matrix.of_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hopt_abs :
      |(lbpFeatures (optimalRowTransform1 D) M (optimalColTransform1 D)) 0 0| =
        D.s ⟨0, Nat.lt_min.2 ⟨NeZero.pos P, by decide⟩⟩ := by
    rw [hopt_entry]
    exact (abs_dotProduct_mulVec_topSingularVectors hD).2.2.2
  refine ⟨?_, hopt_abs⟩
  rw [hTH_entry, hopt_abs]
  exact abs_dotProduct_mulVec_le_topSingularValue hD hu hv

end BilinearBound

/-! ### 3. Nuclear-Norm Optimality and Diagonalization (Theorem 5.2 and Corollary 5.2) -/

section NuclearNormOptimality

/-- For an `l × m` real matrix `X`, `Matrix.nuclearNorm X` equals the `min l m`-th Ky Fan sum
`(Matrix.toEuclideanLin X).kyFanSum (min l m)`. -/
private lemma matrix_nuclearNorm_eq_kyFanSum_min {l m : ℕ} (X : Matrix (Fin l) (Fin m) ℝ) :
    Matrix.nuclearNorm X = (Matrix.toEuclideanLin X).kyFanSum (min l m) := by
  set A := Matrix.toEuclideanLin X
  have hrank_le_l : Module.finrank ℝ (LinearMap.range A) ≤ l := by
    calc
      Module.finrank ℝ (LinearMap.range A)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin l)) := Submodule.finrank_le _
      _ = l := by simp
  have hrank_le_m : Module.finrank ℝ (LinearMap.range A) ≤ m := by
    calc
      Module.finrank ℝ (LinearMap.range A)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.finrank_range_le A
      _ = m := by simp
  have hrank_le_min : Module.finrank ℝ (LinearMap.range A) ≤ min l m :=
    le_min hrank_le_l hrank_le_m
  have hsum : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))), A.singularValues i =
      A.singularValues.sum fun _ s ↦ s :=
    A.sum_fin_singularValues id rfl
  rw [Matrix.nuclearNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← hsum,
    finrank_euclideanSpace, Fintype.card_fin, Fin.sum_univ_eq_sum_range, ← A.kyFanSum_def,
    ← A.kyFanSum_min_finrank_range m, ← A.kyFanSum_min_finrank_range (min l m),
    Nat.min_eq_right (hrank_le_min.trans (min_le_right l m)),
    Nat.min_eq_right hrank_le_min]

/-- Truncated left singular matrix $\tilde{U} = [\mathbf{u}_1, \dots, \mathbf{u}_l] \in
\mathbb{R}^{P \times l}$ formed by the first `l ≤ P` columns of `D.U`. -/
def truncatedLeftMatrix {P : ℕ} (D : Matrix.FullSVD P 256) {l : ℕ} (hl : l ≤ P) :
    Matrix (Fin P) (Fin l) ℝ :=
  D.U.submatrix id (Fin.castLE hl)

/-- Truncated right singular matrix $\tilde{V} = [\mathbf{v}_1, \dots, \mathbf{v}_m] \in
\mathbb{R}^{256 \times m}$ formed by the first `m ≤ 256` columns of `D.V`. -/
def truncatedRightMatrix {P : ℕ} (D : Matrix.FullSVD P 256) {m : ℕ} (hm : m ≤ 256) :
    Matrix (Fin 256) (Fin m) ℝ :=
  D.V.submatrix id (Fin.castLE hm)

/-- `truncatedLeftMatrix D hl` has orthonormal columns (`\tilde{U}ᵀ * \tilde{U} = 1`). -/
theorem isOrthonormalCols_truncatedLeftMatrix {P : ℕ} {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) {l : ℕ} (hl : l ≤ P) :
    (truncatedLeftMatrix D hl).IsOrthonormalCols := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin P) ℝ).mp hD.1
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hl a)) (Fin.castLE hl b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, truncatedLeftMatrix,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hl).eq_iff] using hab

/-- `truncatedRightMatrix D hm` has orthonormal columns (`\tilde{V}ᵀ * \tilde{V} = 1`). -/
theorem isOrthonormalCols_truncatedRightMatrix {P : ℕ} {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) {m : ℕ} (hm : m ≤ 256) :
    (truncatedRightMatrix D hm).IsOrthonormalCols := by
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 256) ℝ).mp hD.2.1
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab := congrFun (congrFun hV (Fin.castLE hm a)) (Fin.castLE hm b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, truncatedRightMatrix,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hm).eq_iff] using hab

/-- **Corollary 5.2 (rectangular diagonal entries)**: for any `l ≤ P` and `m ≤ 256`,
`(\tilde{U}ᵀ M \tilde{V})_{a, b}` equals `D.s a` when `a.1 = b.1` and `0` otherwise. -/
theorem truncatedSVDFeatures_apply {P l m : ℕ} {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) (hl : l ≤ P) (hm : m ≤ 256)
    (a : Fin l) (b : Fin m) :
    lbpFeatures (truncatedLeftMatrix D hl)ᵀ M (truncatedRightMatrix D hm) a b =
      if h : a.1 = b.1 then
        D.s ⟨a.1, Nat.lt_min.2 ⟨lt_of_lt_of_le a.2 hl, lt_of_lt_of_le (h ▸ b.2) hm⟩⟩
      else 0 := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin P) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 256) ℝ).mp hD.2.1
  have hM : M = D.U * D.sigmaMatrix * D.Vᵀ := hD.2.2.2.2
  have hleft : (truncatedLeftMatrix D hl)ᵀ * D.U =
      Matrix.of fun (i : Fin l) (j : Fin P) ↦ if Fin.castLE hl i = j then 1 else 0 := by
    ext i j
    have hij := congrFun (congrFun hU (Fin.castLE hl i)) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, truncatedLeftMatrix,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.of_apply] using hij
  have hright : D.Vᵀ * truncatedRightMatrix D hm =
      Matrix.of fun (i : Fin 256) (j : Fin m) ↦ if i = Fin.castLE hm j then 1 else 0 := by
    ext i j
    have hij := congrFun (congrFun hV i) (Fin.castLE hm j)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, truncatedRightMatrix,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.of_apply] using hij
  rw [lbpFeatures_def, hM]
  have hassoc :
      (truncatedLeftMatrix D hl)ᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * truncatedRightMatrix D hm =
        ((truncatedLeftMatrix D hl)ᵀ * D.U) * D.sigmaMatrix *
          (D.Vᵀ * truncatedRightMatrix D hm) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hleft, hright, Matrix.mul_apply]
  have h1 : ∀ j : Fin 256,
      ((Matrix.of fun (i : Fin l) (p : Fin P) ↦ if Fin.castLE hl i = p then (1 : ℝ) else 0) *
        D.sigmaMatrix) a j = D.sigmaMatrix (Fin.castLE hl a) j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hl a)]
    · simp only [Matrix.of_apply, ↓reduceIte, one_mul]
    · intro p _ hp
      have hne : Fin.castLE hl a ≠ p := hp.symm
      simp only [Matrix.of_apply, hne, ↓reduceIte, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [h1]
  rw [Finset.sum_eq_single (Fin.castLE hm b)]
  · simp only [Matrix.of_apply, ↓reduceIte, mul_one, Matrix.FullSVD.sigmaMatrix_apply,
      Fin.val_castLE]
  · intro j _ hj
    simp only [Matrix.of_apply, hj, ↓reduceIte, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Corollary 5.2 (square diagonalization)**: when `l = m ≤ min P 256`,
`\tilde{U}ᵀ M \tilde{V}` is the diagonal matrix `Matrix.diagonal (σ₁, ..., σ_m)`. -/
theorem truncatedSVDFeatures_eq_diagonal {P m : ℕ} {D : Matrix.FullSVD P 256}
    {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M) (hm : m ≤ min P 256) :
    lbpFeatures (truncatedLeftMatrix D (hm.trans (min_le_left P 256)))ᵀ M
      (truncatedRightMatrix D (hm.trans (min_le_right P 256))) =
      Matrix.diagonal fun i : Fin m ↦ D.s (Fin.castLE hm i) := by
  ext a b
  rw [truncatedSVDFeatures_apply hD, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceDIte, ↓reduceIte]
    rfl
  · have hval : a.1 ≠ b.1 := fun hv ↦ h (Fin.ext hv)
    simp [h, hval]

private theorem sum_four_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d =
      ∑ d : δ, ∑ c : γ, ∑ a : α, ∑ b : β, f a b c d := by
  calc
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d
        = ∑ b : β, ∑ a : α, ∑ c : γ, ∑ d : δ, f a b c d := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, ∑ d : δ, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ a : α, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ d : δ, ∑ a : α, f a b c d := Finset.sum_comm
    _ = ∑ c : γ, ∑ d : δ, ∑ b : β, ∑ a : α, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d : δ, ∑ c : γ, ∑ b : β, ∑ a : α, f a b c d := Finset.sum_comm
    _ = ∑ d : δ, ∑ c : γ, ∑ a : α, ∑ b : β, f a b c d :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **Theorem 5.2 (upper bound)**: for any `T : Matrix (Fin l) (Fin P) ℝ` with orthonormal rows
(`Tᵀ.IsOrthonormalCols`) and `H : Matrix (Fin 256) (Fin m) ℝ` with orthonormal columns
(`H.IsOrthonormalCols`), the nuclear norm `Matrix.nuclearNorm (T M H)` is bounded above by the sum
of the leading `min l m` singular values of `M`. -/
theorem nuclearNorm_lbpFeatures_le_sum_singularValues {P l m : ℕ}
    {D : Matrix.FullSVD P 256} {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M)
    (hl : l ≤ P) (hm : m ≤ 256)
    {T : Matrix (Fin l) (Fin P) ℝ} (hT : Tᵀ.IsOrthonormalCols)
    {H : Matrix (Fin 256) (Fin m) ℝ} (hH : H.IsOrthonormalCols) :
    Matrix.nuclearNorm (lbpFeatures T M H) ≤
      ∑ i : Fin (min l m),
        D.s ⟨i.1, Nat.lt_min.2
          ⟨lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_left l m)) hl,
           lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_right l m)) hm⟩⟩ := by
  set X := lbpFeatures T M H
  set k := min l m
  have hkE : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact min_le_right l m
  have hkF : k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin l)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact min_le_left l m
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (Matrix.toEuclideanLin X).exists_orthonormal_sum_inner_eq_kyFanSum hkE hkF
  have hinner_eq : ∀ i : Fin k,
      ⟪u i, Matrix.toEuclideanLin X (v i)⟫_ℝ =
        ⟪Matrix.toEuclideanLin Tᵀ (u i),
          Matrix.toEuclideanLin M (Matrix.toEuclideanLin H (v i))⟫_ℝ := by
    intro i
    simp only [X, lbpFeatures_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply]
    have hL1 :
        ∑ a : Fin l,
            (∑ b : Fin m, (∑ c : Fin 256, (∑ p : Fin P, T a p * M p c) * H c b) *
              (v i).ofLp b) * (u i).ofLp a =
          ∑ a : Fin l, ∑ b : Fin m, ∑ c : Fin 256, ∑ p : Fin P,
            T a p * M p c * H c b * (v i).ofLp b * (u i).ofLp a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    have hL :
        ∑ a : Fin l,
            (∑ b : Fin m, (∑ c : Fin 256, (∑ p : Fin P, T a p * M p c) * H c b) *
              (v i).ofLp b) * (u i).ofLp a =
          ∑ p : Fin P, ∑ c : Fin 256, ∑ a : Fin l, ∑ b : Fin m,
            T a p * M p c * H c b * (v i).ofLp b * (u i).ofLp a :=
      hL1.trans (sum_four_swap fun a b c p ↦
        T a p * M p c * H c b * (v i).ofLp b * (u i).ofLp a)
    have hR :
        ∑ p : Fin P,
            (∑ c : Fin 256, M p c * ∑ b : Fin m, H c b * (v i).ofLp b) *
              ∑ a : Fin l, T a p * (u i).ofLp a =
          ∑ p : Fin P, ∑ c : Fin 256, ∑ a : Fin l, ∑ b : Fin m,
            T a p * M p c * H c b * (v i).ofLp b * (u i).ofLp a := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    exact hL.trans hR.symm
  have hu' : Orthonormal ℝ (fun i : Fin k ↦ Matrix.toEuclideanLin Tᵀ (u i)) :=
    orthonormal_comp_toEuclideanLin_of_isOrthonormalCols hT hu
  have hv' : Orthonormal ℝ (fun i : Fin k ↦ Matrix.toEuclideanLin H (v i)) :=
    orthonormal_comp_toEuclideanLin_of_isOrthonormalCols hH hv
  have hky := (Matrix.toEuclideanLin M).norm_sum_inner_le_kyFanSum hu' hv'
  rw [Fintype.card_fin] at hky
  have hsum_val : (Matrix.toEuclideanLin X).kyFanSum k =
      ∑ i : Fin k, ⟪Matrix.toEuclideanLin Tᵀ (u i),
        Matrix.toEuclideanLin M (Matrix.toEuclideanLin H (v i))⟫_ℝ := by
    simp_rw [← hinner_eq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using huv.symm
  have hM_kyFan : (Matrix.toEuclideanLin M).kyFanSum k =
      ∑ i : Fin k,
        D.s ⟨i.1, Nat.lt_min.2
          ⟨lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_left l m)) hl,
           lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_right l m)) hm⟩⟩ := by
    rw [LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hD.singularValues_eq ⟨i.1, Nat.lt_min.2
      ⟨lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_left l m)) hl,
       lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_right l m)) hm⟩⟩).symm
  rw [matrix_nuclearNorm_eq_kyFanSum_min, hsum_val, ← hM_kyFan]
  exact (Real.le_norm_self _).trans hky

/-- **Theorem 5.2 (equality at `\tilde{U}, \tilde{V}`)**: for `l ≤ P` and `m ≤ 256`,
`Matrix.nuclearNorm (\tilde{U}ᵀ M \tilde{V}) = \sum_{i=1}^{\min(l,m)} \sigma_i`, and every pair
`(T, H)` with orthonormal rows and columns satisfies
`Matrix.nuclearNorm (T M H) ≤ Matrix.nuclearNorm (\tilde{U}ᵀ M \tilde{V})`. -/
theorem nuclearNorm_optimalTruncated_eq_sum_singularValues {P l m : ℕ}
    {D : Matrix.FullSVD P 256} {M : Matrix (Fin P) (Fin 256) ℝ} (hD : D.IsFullSVD M)
    (hl : l ≤ P) (hm : m ≤ 256) :
    Matrix.nuclearNorm
        (lbpFeatures (truncatedLeftMatrix D hl)ᵀ M (truncatedRightMatrix D hm)) =
      ∑ i : Fin (min l m),
        D.s ⟨i.1, Nat.lt_min.2
          ⟨lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_left l m)) hl,
           lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_right l m)) hm⟩⟩ := by
  set X := lbpFeatures (truncatedLeftMatrix D hl)ᵀ M (truncatedRightMatrix D hm)
  set k := min l m
  have hU_orth : ((truncatedLeftMatrix D hl)ᵀ)ᵀ.IsOrthonormalCols := by
    rw [Matrix.transpose_transpose]
    exact isOrthonormalCols_truncatedLeftMatrix hD hl
  have hV_orth : (truncatedRightMatrix D hm).IsOrthonormalCols :=
    isOrthonormalCols_truncatedRightMatrix hD hm
  refine le_antisymm (nuclearNorm_lbpFeatures_le_sum_singularValues hD hl hm hU_orth hV_orth) ?_
  let u : Fin k → EuclideanSpace ℝ (Fin l) :=
    fun i ↦ WithLp.toLp 2 (Pi.single (Fin.castLE (min_le_left l m) i) (1 : ℝ))
  let v : Fin k → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ WithLp.toLp 2 (Pi.single (Fin.castLE (min_le_right l m) i) (1 : ℝ))
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.single_apply]
    by_cases h : i₁ = i₂
    · subst h
      simp
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : a = Fin.castLE (min_le_left l m) i₁
      · subst ha
        have hne : Fin.castLE (min_le_left l m) i₁ ≠ Fin.castLE (min_le_left l m) i₂ :=
          fun heq ↦ h (Fin.castLE_injective _ heq)
        simp [hne]
      · simp [ha]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.single_apply]
    by_cases h : i₁ = i₂
    · subst h
      simp
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb : b = Fin.castLE (min_le_right l m) i₁
      · subst hb
        have hne : Fin.castLE (min_le_right l m) i₁ ≠ Fin.castLE (min_le_right l m) i₂ :=
          fun heq ↦ h (Fin.castLE_injective _ heq)
        simp [hne]
      · simp [hb]
  have hpair : ∀ i : Fin k,
      ⟪u i, Matrix.toEuclideanLin X (v i)⟫_ℝ =
        D.s ⟨i.1, Nat.lt_min.2
          ⟨lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_left l m)) hl,
           lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_right l m)) hm⟩⟩ := by
    intro i
    simp only [u, v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single (Fin.castLE (min_le_left l m) i)]
    · simp only [Pi.single_eq_same, mul_one, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (Fin.castLE (min_le_right l m) i)]
      · simp only [Pi.single_eq_same, mul_one, X]
        simpa only [Fin.val_castLE, ↓reduceDIte] using
          truncatedSVDFeatures_apply hD hl hm
            (Fin.castLE (min_le_left l m) i) (Fin.castLE (min_le_right l m) i)
      · intro b _ hb
        simp only [Pi.single_eq_of_ne hb, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      simp only [Pi.single_eq_of_ne ha, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hky := (Matrix.toEuclideanLin X).norm_sum_inner_le_kyFanSum hu hv
  rw [Fintype.card_fin] at hky
  simp_rw [hpair] at hky
  have hnonneg : 0 ≤ ∑ i : Fin k,
      D.s ⟨i.1, Nat.lt_min.2
        ⟨lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_left l m)) hl,
         lt_of_lt_of_le (lt_of_lt_of_le i.2 (min_le_right l m)) hm⟩⟩ :=
    Finset.sum_nonneg fun i _ ↦ hD.2.2.1 _
  rw [Real.norm_of_nonneg hnonneg] at hky
  rw [matrix_nuclearNorm_eq_kyFanSum_min]
  exact hky

end NuclearNormOptimality

end Papers.arxiv_2407_18665
