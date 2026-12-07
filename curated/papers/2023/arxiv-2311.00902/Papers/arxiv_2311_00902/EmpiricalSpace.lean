module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-Driven Model Selections of Second-Order Particle Dynamics via Integrating Gaussian
   Processes with Low-Dimensional Interacting Structures", arXiv:2311.00902 (v1),
   https://arxiv.org/abs/2311.00902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2311_00902.Defs

/-!
# Empirical Trajectory Space, Block-Diagonal Difference Matrices, and Gram Factorization

This module defines the vectorized trajectory maps, block-diagonal pairwise difference matrices
$\mathbf{r}_{\mathbb{X}_M}$ and $\mathbf{r}_{\mathbb{V}_M}$, interaction-force covariance and
cross-covariance matrices, the Gram factorization identity `\label{id}`, and the weighted empirical
trajectory Hilbert space `EmpiricalTrajSpace` for `arXiv:2311.00902v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00902.vecSnap`, `Papers.arxiv_2311_00902.vecTraj`,
  `Papers.arxiv_2311_00902.pairDistVec`: vectorization maps into `EuclideanSpace`.
* `Papers.arxiv_2311_00902.rMatX`, `Papers.arxiv_2311_00902.rMatV`,
  `Papers.arxiv_2311_00902.pairGramMatrix`, `Papers.arxiv_2311_00902.forceCovMatrix`,
  `Papers.arxiv_2311_00902.forceCrossCovE`, `Papers.arxiv_2311_00902.forceCrossCovA`:
  block-diagonal difference matrices, Gram matrices, and force covariance/cross-covariance matrices.
* `Papers.arxiv_2311_00902.rMat_pairGram_mul_transpose_eq_sq_smul_forceCovMatrix`:
  $\mathbf{r}_{\mathbb{X}_M} G^E \mathbf{r}_{\mathbb{X}_M}^\top +
  \mathbf{r}_{\mathbb{V}_M} G^A \mathbf{r}_{\mathbb{V}_M}^\top =
  N^2 K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M)$.
* `Papers.arxiv_2311_00902.EmpiricalTrajSpace`: empirical trajectory Hilbert space equipped with
  the normalized inner product `\label{winnerp}`.

## Source correspondence

* Equations `\label{winnerp}` (`ms.tex:596–598`), `\label{eq:pairdistances}` (`ms.tex:931–934`),
  `ms.tex:960–961`, `ms.tex:1829–1830`, `ms.tex:1979–1980`, `ms.tex:2338–2349`, and `\label{id}`
  (`ms.tex:2369–2371`).
-/

public section

namespace Papers.arxiv_2311_00902

open scoped RealInnerProductSpace Matrix

/-! ### Vectorization, block-diagonal difference matrices, and Gram factorization -/

/-- Vectorization of a single snapshot `PosConfig d N` into `EuclideanSpace ℝ (SnapIdx N d)`. -/
def vecSnap {d N : ℕ} (Z : PosConfig d N) : EuclideanSpace ℝ (SnapIdx N d) :=
  WithLp.toLp 2 fun idx : SnapIdx N d ↦ Z idx.1 idx.2

theorem vecSnap_def {d N : ℕ} (Z : PosConfig d N) :
    vecSnap Z = WithLp.toLp 2 fun idx : SnapIdx N d ↦ Z idx.1 idx.2 := by rfl

@[simp]
theorem vecSnap_apply {d N : ℕ} (Z : PosConfig d N) (i : Fin N) (a : Fin d) :
    vecSnap Z (i, a) = Z i a := by rfl

/-- Vectorization $\mathrm{Vec}(\{\mathbf{Z}^{(m,l)}\}_{m,l=1}^{M,L}) \in \mathbb{R}^{dNML}$ into
`EuclideanSpace ℝ (TrajIdx M L N d)`. -/
def vecTraj {M L N d : ℕ} (Z : Fin M → Fin L → PosConfig d N) :
    EuclideanSpace ℝ (TrajIdx M L N d) :=
  WithLp.toLp 2 fun idx : TrajIdx M L N d ↦ Z idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

theorem vecTraj_def {M L N d : ℕ} (Z : Fin M → Fin L → PosConfig d N) :
    vecTraj Z =
      WithLp.toLp 2 fun idx : TrajIdx M L N d ↦ Z idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 := by rfl

@[simp]
theorem vecTraj_apply {M L N d : ℕ} (Z : Fin M → Fin L → PosConfig d N)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    vecTraj Z (m, l, i, a) = Z m l i a := by rfl

/-- Pairwise position-distance vector $r_{\mathbb{X}_M} \in [0, R]^{MLN^2}$ across all $(m, l)$
snapshots. -/
noncomputable def pairDistVec {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (Y : Fin M → Fin L → StateConfig d N) (p : TrajPairIdx M L N) : Set.Icc (0 : ℝ) R :=
  pairDistIcc R hR (Y p.1 p.2.1).1 p.2.2.1 p.2.2.2

theorem pairDistVec_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (Y : Fin M → Fin L → StateConfig d N) :
    pairDistVec R hR Y = fun p ↦ pairDistIcc R hR (Y p.1 p.2.1).1 p.2.2.1 p.2.2.2 := by rfl

@[simp]
theorem pairDistVec_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (Y : Fin M → Fin L → StateConfig d N) (m : Fin M) (l : Fin L) (i j : Fin N) :
    pairDistVec R hR Y (m, l, i, j) = pairDistIcc R hR (Y m l).1 i j := by rfl

/-- Block-diagonal position difference matrix $\mathbf{r}_{\mathbb{X}_M} \in
\mathbb{R}^{MLdN \times MLN^2}$ (`ms.tex:960`, `ms.tex:2338–2348`). -/
def rMatX {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N) :
    Matrix (TrajIdx M L N d) (TrajPairIdx M L N) ℝ :=
  Matrix.of fun row col ↦
    if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
      (Y row.1 row.2.1).1 col.2.2.2 row.2.2.2 - (Y row.1 row.2.1).1 row.2.2.1 row.2.2.2
    else 0

theorem rMatX_def {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N) :
    rMatX Y = Matrix.of fun row col ↦
      if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
        (Y row.1 row.2.1).1 col.2.2.2 row.2.2.2 - (Y row.1 row.2.1).1 row.2.2.1 row.2.2.2
      else 0 := by rfl

@[simp]
theorem rMatX_apply {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N)
    (row : TrajIdx M L N d) (col : TrajPairIdx M L N) :
    rMatX Y row col =
      if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
        (Y row.1 row.2.1).1 col.2.2.2 row.2.2.2 - (Y row.1 row.2.1).1 row.2.2.1 row.2.2.2
      else 0 := by rfl

/-- Block-diagonal velocity difference matrix $\mathbf{r}_{\mathbb{V}_M} \in
\mathbb{R}^{MLdN \times MLN^2}$ (`ms.tex:961`, `ms.tex:2349`). -/
def rMatV {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N) :
    Matrix (TrajIdx M L N d) (TrajPairIdx M L N) ℝ :=
  Matrix.of fun row col ↦
    if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
      (Y row.1 row.2.1).2 col.2.2.2 row.2.2.2 - (Y row.1 row.2.1).2 row.2.2.1 row.2.2.2
    else 0

theorem rMatV_def {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N) :
    rMatV Y = Matrix.of fun row col ↦
      if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
        (Y row.1 row.2.1).2 col.2.2.2 row.2.2.2 - (Y row.1 row.2.1).2 row.2.2.1 row.2.2.2
      else 0 := by rfl

@[simp]
theorem rMatV_apply {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N)
    (row : TrajIdx M L N d) (col : TrajPairIdx M L N) :
    rMatV Y row col =
      if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
        (Y row.1 row.2.1).2 col.2.2.2 row.2.2.2 - (Y row.1 row.2.1).2 row.2.2.1 row.2.2.2
      else 0 := by rfl

private theorem sum_quad_ite_eq {M L N β : ℕ} (m : Fin M) (l : Fin L) (i : Fin N)
    (f : Fin M → Fin L → Fin N → Fin β → ℝ) :
    (∑ q : Fin M × Fin L × Fin N × Fin β,
      if m = q.1 ∧ l = q.2.1 ∧ i = q.2.2.1 then f q.1 q.2.1 q.2.2.1 q.2.2.2 else 0) =
      ∑ b : Fin β, f m l i b := by
  simp only [ite_and]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp

private theorem sum_quad_ite_eq' {M L N β : ℕ} (m : Fin M) (l : Fin L) (i : Fin N)
    (f : Fin M → Fin L → Fin N → Fin β → ℝ) :
    (∑ q : Fin M × Fin L × Fin N × Fin β,
      if q.1 = m ∧ q.2.1 = l ∧ q.2.2.1 = i then f q.1 q.2.1 q.2.2.1 q.2.2.2 else 0) =
      ∑ b : Fin β, f m l i b := by
  simp only [ite_and]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp

theorem rMatX_transpose_mulVec_apply {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N)
    (W : TrajIdx M L N d → ℝ) (m : Fin M) (l : Fin L) (i j : Fin N) :
    ((rMatX Y)ᵀ *ᵥ W) (m, l, i, j) =
      ∑ a : Fin d, ((Y m l).1 j a - (Y m l).1 i a) * W (m, l, i, a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rMatX_apply, zero_mul, ite_mul]
  exact sum_quad_ite_eq' m l i fun m' l' i' a ↦
    ((Y m' l').1 j a - (Y m' l').1 i' a) * W (m', l', i', a)

theorem rMatV_transpose_mulVec_apply {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N)
    (W : TrajIdx M L N d → ℝ) (m : Fin M) (l : Fin L) (i j : Fin N) :
    ((rMatV Y)ᵀ *ᵥ W) (m, l, i, j) =
      ∑ a : Fin d, ((Y m l).2 j a - (Y m l).2 i a) * W (m, l, i, a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rMatV_apply, zero_mul, ite_mul]
  exact sum_quad_ite_eq' m l i fun m' l' i' a ↦
    ((Y m' l').2 j a - (Y m' l').2 i' a) * W (m', l', i', a)

theorem rMatX_mulVec_apply {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N)
    (c : TrajPairIdx M L N → ℝ) (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    (rMatX Y *ᵥ c) (m, l, i, a) =
      ∑ j : Fin N, ((Y m l).1 j a - (Y m l).1 i a) * c (m, l, i, j) := by
  simp only [Matrix.mulVec, dotProduct, rMatX_apply, zero_mul, ite_mul]
  exact sum_quad_ite_eq m l i fun m' l' i' j ↦ ((Y m l).1 j a - (Y m l).1 i a) * c (m', l', i', j)

theorem rMatV_mulVec_apply {M L N d : ℕ} (Y : Fin M → Fin L → StateConfig d N)
    (c : TrajPairIdx M L N → ℝ) (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    (rMatV Y *ᵥ c) (m, l, i, a) =
      ∑ j : Fin N, ((Y m l).2 j a - (Y m l).2 i a) * c (m, l, i, j) := by
  simp only [Matrix.mulVec, dotProduct, rMatV_apply, zero_mul, ite_mul]
  exact sum_quad_ite_eq m l i fun m' l' i' j ↦ ((Y m l).2 j a - (Y m l).2 i a) * c (m', l', i', j)

/-- Pairwise distance kernel Gram matrix $K(r_{\mathbb{X}_M}, r_{\mathbb{X}_M}) \in
\mathbb{R}^{MLN^2 \times MLN^2}$ (`ms.tex:2367`). -/
noncomputable def pairGramMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) :
    Matrix (TrajPairIdx M L N) (TrajPairIdx M L N) ℝ :=
  Matrix.of fun p q ↦ K (pairDistVec R hR Y p) (pairDistVec R hR Y q)

theorem pairGramMatrix_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) :
    pairGramMatrix R hR K Y =
      Matrix.of fun p q ↦ K (pairDistVec R hR Y p) (pairDistVec R hR Y q) := by rfl

@[simp]
theorem pairGramMatrix_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (p q : TrajPairIdx M L N) :
    pairGramMatrix R hR K Y p q = K (pairDistVec R hR Y p) (pairDistVec R hR Y q) := by rfl

/-- Single-snapshot $(i, j)$ covariance block
$\mathrm{Cov}([\mathbf{f}_{\boldsymbol{\phi}}(\mathbf{Y})]_i,
[\mathbf{f}_{\boldsymbol{\phi}}(\mathbf{Y}')]_j) \in \mathbb{R}^{d \times d}$ from
`\label{lemma:prior}` (`ms.tex:1829–1830`). -/
noncomputable def snapForceCovBlock {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (i j : Fin N) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ((N : ℝ) ^ 2)⁻¹ *
    ∑ k : Fin N, ∑ k' : Fin N,
      (KE (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
          (Y.1 k a - Y.1 i a) * (Y'.1 k' b - Y'.1 j b) +
        KA (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
          (Y.2 k a - Y.2 i a) * (Y'.2 k' b - Y'.2 j b))

theorem snapForceCovBlock_def {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (i j : Fin N) :
    snapForceCovBlock R hR KE KA Y Y' i j =
      Matrix.of fun a b ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∑ k : Fin N, ∑ k' : Fin N,
          (KE (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
              (Y.1 k a - Y.1 i a) * (Y'.1 k' b - Y'.1 j b) +
            KA (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
              (Y.2 k a - Y.2 i a) * (Y'.2 k' b - Y'.2 j b)) := by rfl

@[simp]
theorem snapForceCovBlock_apply {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (i j : Fin N) (a b : Fin d) :
    snapForceCovBlock R hR KE KA Y Y' i j a b = ((N : ℝ) ^ 2)⁻¹ *
      ∑ k : Fin N, ∑ k' : Fin N,
        (KE (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
            (Y.1 k a - Y.1 i a) * (Y'.1 k' b - Y'.1 j b) +
          KA (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
            (Y.2 k a - Y.2 i a) * (Y'.2 k' b - Y'.2 j b)) := by rfl

theorem snapForceCovBlock_apply_erase {d N : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y Y' : StateConfig d N) (i j : Fin N) (a b : Fin d) :
    snapForceCovBlock R hR KE KA Y Y' i j a b = ((N : ℝ) ^ 2)⁻¹ *
      ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ Finset.univ.erase j,
        (KE (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
            (Y.1 k a - Y.1 i a) * (Y'.1 k' b - Y'.1 j b) +
          KA (pairDistIcc R hR Y.1 i k) (pairDistIcc R hR Y'.1 j k') *
            (Y.2 k a - Y.2 i a) * (Y'.2 k' b - Y'.2 j b)) := by
  rw [snapForceCovBlock_apply]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp

/-- Full trajectory interaction-force covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M) \in \mathbb{R}^{dNML \times
dNML}$. -/
noncomputable def forceCovMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) :
    Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ :=
  Matrix.of fun row col ↦
    snapForceCovBlock R hR KE KA (Y row.1 row.2.1) (Y col.1 col.2.1)
      row.2.2.1 col.2.2.1 row.2.2.2 col.2.2.2

theorem forceCovMatrix_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) :
    forceCovMatrix R hR KE KA Y = Matrix.of fun row col ↦
      snapForceCovBlock R hR KE KA (Y row.1 row.2.1) (Y col.1 col.2.1)
        row.2.2.1 col.2.2.1 row.2.2.2 col.2.2.2 := by rfl

@[simp]
theorem forceCovMatrix_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (row col : TrajIdx M L N d) :
    forceCovMatrix R hR KE KA Y row col =
      snapForceCovBlock R hR KE KA (Y row.1 row.2.1) (Y col.1 col.2.1)
        row.2.2.1 col.2.2.1 row.2.2.2 col.2.2.2 := by rfl

/-- Cross-covariance column vector
$K_{\mathbf{f}_{\boldsymbol{\phi}}, \phi^E}(\mathbb{Y}_M, r^*) \in \mathbb{R}^{dNML}$
(`ms.tex:700`, `ms.tex:1979`). -/
noncomputable def forceCrossCovE {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    TrajIdx M L N d → ℝ :=
  fun idx ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
    KE (pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 k) rStar *
      ((Y idx.1 idx.2.1).1 k idx.2.2.2 - (Y idx.1 idx.2.1).1 idx.2.2.1 idx.2.2.2)

theorem forceCrossCovE_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    forceCrossCovE R hR KE Y rStar = fun idx ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
      KE (pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 k) rStar *
        ((Y idx.1 idx.2.1).1 k idx.2.2.2 - (Y idx.1 idx.2.1).1 idx.2.2.1 idx.2.2.2) := by rfl

@[simp]
theorem forceCrossCovE_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    forceCrossCovE R hR KE Y rStar (m, l, i, a) = (N : ℝ)⁻¹ * ∑ k : Fin N,
      KE (pairDistIcc R hR (Y m l).1 i k) rStar * ((Y m l).1 k a - (Y m l).1 i a) := by rfl

/-- Cross-covariance column vector
$K_{\mathbf{f}_{\boldsymbol{\phi}}, \phi^A}(\mathbb{Y}_M, r^*) \in \mathbb{R}^{dNML}$
(`ms.tex:702`, `ms.tex:1980`). -/
noncomputable def forceCrossCovA {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    TrajIdx M L N d → ℝ :=
  fun idx ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
    KA (pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 k) rStar *
      ((Y idx.1 idx.2.1).2 k idx.2.2.2 - (Y idx.1 idx.2.1).2 idx.2.2.1 idx.2.2.2)

theorem forceCrossCovA_def {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    forceCrossCovA R hR KA Y rStar = fun idx ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
      KA (pairDistIcc R hR (Y idx.1 idx.2.1).1 idx.2.2.1 k) rStar *
        ((Y idx.1 idx.2.1).2 k idx.2.2.2 - (Y idx.1 idx.2.1).2 idx.2.2.1 idx.2.2.2) := by rfl

@[simp]
theorem forceCrossCovA_apply {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R)
    (m : Fin M) (l : Fin L) (i : Fin N) (a : Fin d) :
    forceCrossCovA R hR KA Y rStar (m, l, i, a) = (N : ℝ)⁻¹ * ∑ k : Fin N,
      KA (pairDistIcc R hR (Y m l).1 i k) rStar * ((Y m l).2 k a - (Y m l).2 i a) := by rfl

/-- Fundamental Gram-matrix factorization `\label{id}` (`ms.tex:2369–2371`):
$\mathbf{r}_{\mathbb{X}_M} K^E(r_{\mathbb{X}_M}, r_{\mathbb{X}_M}) \mathbf{r}_{\mathbb{X}_M}^\top +
\mathbf{r}_{\mathbb{V}_M} K^A(r_{\mathbb{X}_M}, r_{\mathbb{X}_M}) \mathbf{r}_{\mathbb{V}_M}^\top =
N^2 K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M)$. -/
theorem rMat_pairGram_mul_transpose_eq_sq_smul_forceCovMatrix {M L N d : ℕ} [NeZero N]
    (R : ℝ) (hR : 0 ≤ R) (KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) :
    rMatX Y * pairGramMatrix R hR KE Y * (rMatX Y)ᵀ +
        rMatV Y * pairGramMatrix R hR KA Y * (rMatV Y)ᵀ =
      ((N : ℝ) ^ 2) • forceCovMatrix R hR KE KA Y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext ⟨m, l, i, a⟩ ⟨m', l', j, b⟩
  have hQuad : ∀ (U : Fin M → Fin L → PosConfig d N)
      (Rmat : Matrix (TrajIdx M L N d) (TrajPairIdx M L N) ℝ)
      (K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ),
      (∀ row col, Rmat row col =
        if row.1 = col.1 ∧ row.2.1 = col.2.1 ∧ row.2.2.1 = col.2.2.1 then
          U row.1 row.2.1 col.2.2.2 row.2.2.2 - U row.1 row.2.1 row.2.2.1 row.2.2.2
        else 0) →
      (Rmat * pairGramMatrix R hR K Y * Rmatᵀ) (m, l, i, a) (m', l', j, b) =
        ∑ k : Fin N, ∑ k' : Fin N,
          K (pairDistIcc R hR (Y m l).1 i k) (pairDistIcc R hR (Y m' l').1 j k') *
            (U m l k a - U m l i a) * (U m' l' k' b - U m' l' j b) := by
    intro U Rmat K hRmat
    have hOuter : (Rmat * pairGramMatrix R hR K Y * Rmatᵀ) (m, l, i, a) (m', l', j, b) =
        ∑ k' : Fin N, (Rmat * pairGramMatrix R hR K Y) (m, l, i, a) (m', l', j, k') *
          (U m' l' k' b - U m' l' j b) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hRmat, mul_zero, mul_ite]
      exact sum_quad_ite_eq m' l' j fun m₂ l₂ j₂ k' ↦
        (Rmat * pairGramMatrix R hR K Y) (m, l, i, a) (m₂, l₂, j₂, k') *
          (U m' l' k' b - U m' l' j b)
    have hInner : ∀ k' : Fin N,
        (Rmat * pairGramMatrix R hR K Y) (m, l, i, a) (m', l', j, k') =
          ∑ k : Fin N, (U m l k a - U m l i a) *
            K (pairDistIcc R hR (Y m l).1 i k) (pairDistIcc R hR (Y m' l').1 j k') := by
      intro k'
      simp only [Matrix.mul_apply, hRmat, pairGramMatrix_apply, pairDistVec_apply, zero_mul,
        ite_mul]
      exact sum_quad_ite_eq m l i fun m₁ l₁ i₁ k ↦
        (U m l k a - U m l i a) *
          K (pairDistIcc R hR (Y m₁ l₁).1 i₁ k) (pairDistIcc R hR (Y m' l').1 j k')
    rw [hOuter]
    simp_rw [hInner, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
  have hX := hQuad (fun m l ↦ (Y m l).1) (rMatX Y) KE (rMatX_apply Y)
  have hV := hQuad (fun m l ↦ (Y m l).2) (rMatV Y) KA (rMatV_apply Y)
  rw [Matrix.add_apply, hX, hV, Matrix.smul_apply, forceCovMatrix_apply, snapForceCovBlock_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN), one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_add_distrib).symm

/-- Cross-covariance matrix factorization
$K_{\mathbf{f}_{\boldsymbol{\phi}}, \phi^E}(\mathbb{Y}_M, r^*) =
\frac{1}{N}\mathbf{r}_{\mathbb{X}_M} K^E(r_{\mathbb{X}_M}, r^*)$ (`ms.tex:2397`). -/
theorem forceCrossCovE_eq_rMatX_mulVec {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KE : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    forceCrossCovE R hR KE Y rStar =
      (N : ℝ)⁻¹ • (rMatX Y *ᵥ fun p ↦ KE (pairDistVec R hR Y p) rStar) := by
  ext ⟨m, l, i, a⟩
  simp only [forceCrossCovE_apply, Pi.smul_apply, smul_eq_mul, rMatX_mulVec_apply,
    pairDistVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Cross-covariance matrix factorization
$K_{\mathbf{f}_{\boldsymbol{\phi}}, \phi^A}(\mathbb{Y}_M, r^*) =
\frac{1}{N}\mathbf{r}_{\mathbb{V}_M} K^A(r_{\mathbb{X}_M}, r^*)$ (`ms.tex:2397`). -/
theorem forceCrossCovA_eq_rMatV_mulVec {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ)
    (Y : Fin M → Fin L → StateConfig d N) (rStar : Set.Icc (0 : ℝ) R) :
    forceCrossCovA R hR KA Y rStar =
      (N : ℝ)⁻¹ • (rMatV Y *ᵥ fun p ↦ KA (pairDistVec R hR Y p) rStar) := by
  ext ⟨m, l, i, a⟩
  simp only [forceCrossCovA_apply, Pi.smul_apply, smul_eq_mul, rMatV_mulVec_apply,
    pairDistVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Positive semidefiniteness of the pulled-back Gram matrix $K(r_{\mathbb{X}_M}, r_{\mathbb{X}_M})$
when $K$ is positive semidefinite. -/
theorem posSemidef_pairGramMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {K : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ} (hK : Matrix.PosSemidef K)
    (Y : Fin M → Fin L → StateConfig d N) :
    (pairGramMatrix R hR K Y).PosSemidef := by
  have hEq : pairGramMatrix R hR K Y =
      Matrix.submatrix K (pairDistVec R hR Y) (pairDistVec R hR Y) := by
    ext p q; rfl
  rw [hEq]
  exact hK.submatrix (pairDistVec R hR Y)

private theorem posSemidef_smul_real {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
    rw [show A j i = A i j from by simpa using hA.isHermitian.apply i j]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hA.dotProduct_mulVec_nonneg x)

/-- Positive semidefiniteness of the interaction-force covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M)$ when $K^E, K^A$ are positive
semidefinite. -/
theorem posSemidef_forceCovMatrix {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) :
    (forceCovMatrix R hR KE KA Y).PosSemidef := by
  by_cases hN0 : N = 0
  · subst hN0
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext idx; exact Fin.elim0 idx.2.2.1
    · have hx : x = 0 := funext fun idx ↦ Fin.elim0 idx.2.2.1
      simp [hx]
  · have : NeZero N := ⟨hN0⟩
    have hE := (posSemidef_pairGramMatrix R hR hKE Y).mul_mul_conjTranspose_same (rMatX Y)
    have hA := (posSemidef_pairGramMatrix R hR hKA Y).mul_mul_conjTranspose_same (rMatV Y)
    have hSum : (rMatX Y * pairGramMatrix R hR KE Y * (rMatX Y)ᵀ +
        rMatV Y * pairGramMatrix R hR KA Y * (rMatV Y)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.add hA
    rw [rMat_pairGram_mul_transpose_eq_sq_smul_forceCovMatrix] at hSum
    have hinv : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
    have hSmul := posSemidef_smul_real hSum hinv
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hN), one_smul] at hSmul

/-- Strict positive definiteness of the regularized / noisy covariance matrix
$K_{\mathbf{f}_{\boldsymbol{\phi}}}(\mathbb{Y}_M, \mathbb{Y}_M) + \gamma I_{dNML}$ for
$\gamma > 0$. -/
theorem posDef_forceCovMatrix_add_smul_one {M L N d : ℕ} (R : ℝ) (hR : 0 ≤ R)
    {KE KA : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) R → ℝ}
    (hKE : Matrix.PosSemidef KE) (hKA : Matrix.PosSemidef KA)
    (Y : Fin M → Fin L → StateConfig d N) {γ : ℝ} (hγ : 0 < γ) :
    (forceCovMatrix R hR KE KA Y +
      γ • (1 : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ)).PosDef := by
  have hPSD := posSemidef_forceCovMatrix R hR hKE hKA Y
  have hPD : (γ • (1 : Matrix (TrajIdx M L N d) (TrajIdx M L N d) ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
    · have h1 := Matrix.PosDef.one.dotProduct_mulVec_pos hx
      rw [Matrix.one_mulVec] at h1
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hγ h1
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hPSD.isHermitian.add hPD.isHermitian, ?_⟩
  intro x hx
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hPSD.dotProduct_mulVec_nonneg x)
    (hPD.dotProduct_mulVec_pos hx)

/-! ### Weighted empirical trajectory Hilbert space -/

/-- Empirical trajectory vector space $\mathbb{R}^{dNML}$ equipped with the normalized inner product
`\label{winnerp}` (`ms.tex:596–598`):
$\langle \mathbf{w}, \mathbf{z}\rangle = \frac{1}{MLN}\sum_{m,l,i}\langle \mathbf{w}_{m,l,i},
\mathbf{z}_{m,l,i}\rangle_{\mathbb{R}^d}$. -/
@[ext]
structure EmpiricalTrajSpace (M L N d : ℕ) where
  /-- Underlying trajectory family indexed by trial $m$, snapshot $l$, and agent $i$. -/
  val : Fin M → Fin L → PosConfig d N

namespace EmpiricalTrajSpace

/-- Positive normalization factor $(MLN)^{-1/2}$ (with totalized fallback `1` when degenerate). -/
@[expose]
noncomputable def empScale (M L N : ℕ) : ℝ :=
  if M = 0 ∨ L = 0 ∨ N = 0 then 1 else (Real.sqrt ((M : ℝ) * (L : ℝ) * (N : ℝ)))⁻¹

theorem empScale_pos (M L N : ℕ) : 0 < empScale M L N := by
  unfold empScale
  split_ifs with h
  · exact one_pos
  · push Not at h
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.1)
    have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.2)
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (mul_pos hM hL) hN))

/-- Scaled Euclidean representation `(MLN)^{-1/2} • vecTraj w.val`. -/
@[expose]
noncomputable def toScaledEuclid {M L N d : ℕ} (w : EmpiricalTrajSpace M L N d) :
    EuclideanSpace ℝ (TrajIdx M L N d) :=
  empScale M L N • vecTraj w.val

private theorem toScaledEuclid_injective {M L N d : ℕ} :
    Function.Injective (toScaledEuclid (M := M) (L := L) (N := N) (d := d)) := by
  intro w z h
  ext m l i a
  have h1 := congr_arg (fun u : EuclideanSpace ℝ (TrajIdx M L N d) ↦ u (m, l, i, a)) h
  simp only [toScaledEuclid, PiLp.smul_apply, vecTraj_apply, smul_eq_mul] at h1
  exact mul_left_cancel₀ (empScale_pos M L N).ne' h1

private theorem toScaledEuclid_add {M L N d : ℕ} (w z : EmpiricalTrajSpace M L N d) :
    toScaledEuclid ⟨w.val + z.val⟩ = toScaledEuclid w + toScaledEuclid z := by
  ext ⟨m, l, i, a⟩; simp [toScaledEuclid, vecTraj_apply, mul_add]

private theorem toScaledEuclid_smul {M L N d : ℕ} (c : ℝ) (w : EmpiricalTrajSpace M L N d) :
    toScaledEuclid ⟨c • w.val⟩ = c • toScaledEuclid w := by
  ext ⟨m, l, i, a⟩; simp [toScaledEuclid, vecTraj_apply]; ring

/-- Normed additive group structure on `EmpiricalTrajSpace M L N d` induced by `\label{winnerp}`. -/
noncomputable instance instNormedAddCommGroup {M L N d : ℕ} :
    NormedAddCommGroup (EmpiricalTrajSpace M L N d) where
  zero := ⟨0⟩
  add w z := ⟨w.val + z.val⟩
  neg w := ⟨-w.val⟩
  sub w z := ⟨w.val - z.val⟩
  nsmul n w := ⟨n • w.val⟩
  zsmul n w := ⟨n • w.val⟩
  add_assoc w x y := by exact EmpiricalTrajSpace.ext (add_assoc _ _ _)
  zero_add w := by exact EmpiricalTrajSpace.ext (zero_add _)
  add_zero w := by exact EmpiricalTrajSpace.ext (add_zero _)
  nsmul_zero w := by exact EmpiricalTrajSpace.ext (zero_nsmul _)
  nsmul_succ n w := by exact EmpiricalTrajSpace.ext (succ_nsmul _ _)
  zsmul_zero' w := by exact EmpiricalTrajSpace.ext (zero_zsmul _)
  zsmul_succ' n w := by
    refine EmpiricalTrajSpace.ext ?_
    change ((n + 1 : ℕ) : ℤ) • w.val = (n : ℤ) • w.val + w.val
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n w := by
    refine EmpiricalTrajSpace.ext ?_
    change Int.negSucc n • w.val = -(((n + 1 : ℕ) : ℤ) • w.val)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm w z := by exact EmpiricalTrajSpace.ext (add_comm _ _)
  sub_eq_add_neg w z := by exact EmpiricalTrajSpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel w := by exact EmpiricalTrajSpace.ext (neg_add_cancel _)
  norm w := ‖toScaledEuclid w‖
  dist w z := dist (toScaledEuclid w) (toScaledEuclid z)
  edist w z := edist (toScaledEuclid w) (toScaledEuclid z)
  dist_self w := by exact dist_self _
  dist_comm w z := by exact dist_comm _ _
  dist_triangle w x y := by exact dist_triangle _ _ _
  edist_dist w z := by exact edist_dist _ _
  dist_eq w z := by
    change dist (toScaledEuclid w) (toScaledEuclid z) = ‖toScaledEuclid ⟨-w.val + z.val⟩‖
    rw [dist_comm, dist_eq_norm]
    congr 1
    ext ⟨m, l, i, a⟩
    simp only [toScaledEuclid, PiLp.sub_apply, PiLp.smul_apply, vecTraj_apply, Pi.add_apply,
      Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  eq_of_dist_eq_zero h := by exact toScaledEuclid_injective (eq_of_dist_eq_zero h)

/-- Scalar multiplication on `EmpiricalTrajSpace M L N d`. -/
instance instSMulReal {M L N d : ℕ} : SMul ℝ (EmpiricalTrajSpace M L N d) where
  smul c w := ⟨c • w.val⟩

/-- Inner product on `EmpiricalTrajSpace M L N d` realizing `\label{winnerp}`. -/
noncomputable instance instInner {M L N d : ℕ} : Inner ℝ (EmpiricalTrajSpace M L N d) where
  inner w z := @inner ℝ (EuclideanSpace ℝ (TrajIdx M L N d)) _ (toScaledEuclid w) (toScaledEuclid z)

/-- Real inner-product space structure on `EmpiricalTrajSpace M L N d`. -/
noncomputable instance instInnerProductSpace {M L N d : ℕ} :
    InnerProductSpace ℝ (EmpiricalTrajSpace M L N d) where
  one_smul w := by exact EmpiricalTrajSpace.ext (one_smul ℝ _)
  mul_smul a b w := by exact EmpiricalTrajSpace.ext (mul_smul a b _)
  smul_zero a := by exact EmpiricalTrajSpace.ext (smul_zero a)
  smul_add a w z := by exact EmpiricalTrajSpace.ext (smul_add a _ _)
  add_smul a b w := by exact EmpiricalTrajSpace.ext (add_smul a b _)
  zero_smul w := by exact EmpiricalTrajSpace.ext (zero_smul ℝ _)
  norm_smul_le a w := by
    change ‖toScaledEuclid ⟨a • w.val⟩‖ ≤ ‖a‖ * ‖toScaledEuclid w‖
    rw [toScaledEuclid_smul, norm_smul]
  norm_sq_eq_re_inner w := by exact norm_sq_eq_re_inner (𝕜 := ℝ) (toScaledEuclid w)
  conj_inner_symm w z := by exact inner_conj_symm (𝕜 := ℝ) (toScaledEuclid w) (toScaledEuclid z)
  add_left w x y := by
    change ⟪toScaledEuclid ⟨w.val + x.val⟩, toScaledEuclid y⟫ =
      ⟪toScaledEuclid w, toScaledEuclid y⟫ + ⟪toScaledEuclid x, toScaledEuclid y⟫
    rw [toScaledEuclid_add, inner_add_left]
  smul_left w x r := by
    change ⟪toScaledEuclid ⟨r • w.val⟩, toScaledEuclid x⟫ =
      starRingEnd ℝ r * ⟪toScaledEuclid w, toScaledEuclid x⟫
    rw [toScaledEuclid_smul, inner_smul_left]

@[simp]
theorem zero_val {M L N d : ℕ} : (0 : EmpiricalTrajSpace M L N d).val = 0 := by rfl

@[simp]
theorem add_val {M L N d : ℕ} (w z : EmpiricalTrajSpace M L N d) :
    (w + z).val = w.val + z.val := by rfl

@[simp]
theorem neg_val {M L N d : ℕ} (w : EmpiricalTrajSpace M L N d) : (-w).val = -w.val := by rfl

@[simp]
theorem sub_val {M L N d : ℕ} (w z : EmpiricalTrajSpace M L N d) :
    (w - z).val = w.val - z.val := by rfl

@[simp]
theorem smul_val {M L N d : ℕ} (c : ℝ) (w : EmpiricalTrajSpace M L N d) :
    (c • w).val = c • w.val := by rfl

@[simp]
theorem inner_eq {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (w z : EmpiricalTrajSpace M L N d) :
    ⟪w, z⟫ = ((M : ℝ) * (L : ℝ) * (N : ℝ))⁻¹ *
      ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ⟪w.val m l i, z.val m l i⟫ := by
  have hScale : empScale M L N = (Real.sqrt ((M : ℝ) * (L : ℝ) * (N : ℝ)))⁻¹ := by
    simp [empScale, NeZero.ne M, NeZero.ne L, NeZero.ne N]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hMLN : 0 < (M : ℝ) * (L : ℝ) * (N : ℝ) := mul_pos (mul_pos hM hL) hN
  change ⟪toScaledEuclid w, toScaledEuclid z⟫ = _
  simp only [toScaledEuclid, hScale, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, PiLp.inner_apply, vecTraj_def]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hMLN.le]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]

theorem norm_sq_eq {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (w : EmpiricalTrajSpace M L N d) :
    ‖w‖ ^ 2 = ((M : ℝ) * (L : ℝ) * (N : ℝ))⁻¹ *
      ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ‖w.val m l i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Canonical linear isometry equivalence between `EmpiricalTrajSpace M L N d` and
`EuclideanSpace ℝ (TrajIdx M L N d)`. -/
@[expose]
noncomputable def toEuclideanEquiv {M L N d : ℕ} :
    EmpiricalTrajSpace M L N d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (TrajIdx M L N d) where
  toFun := toScaledEuclid
  map_add' := by intro w z; exact toScaledEuclid_add w z
  map_smul' := by intro c w; exact toScaledEuclid_smul c w
  invFun v := ⟨fun m l i ↦ WithLp.toLp 2 fun a ↦ (empScale M L N)⁻¹ * v (m, l, i, a)⟩
  left_inv w := by
    ext m l i a
    simp only [toScaledEuclid, PiLp.smul_apply, vecTraj_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (empScale_pos M L N).ne', one_mul]
  right_inv v := by
    ext ⟨m, l, i, a⟩
    simp only [toScaledEuclid, PiLp.smul_apply, vecTraj_apply, smul_eq_mul]
    change empScale M L N * ((empScale M L N)⁻¹ * v (m, l, i, a)) = v (m, l, i, a)
    rw [← mul_assoc, mul_inv_cancel₀ (empScale_pos M L N).ne', one_mul]
  norm_map' := by intro w; rfl

@[simp]
theorem toEuclideanEquiv_apply {M L N d : ℕ} [NeZero M] [NeZero L] [NeZero N]
    (w : EmpiricalTrajSpace M L N d) :
    toEuclideanEquiv w =
      (Real.sqrt ((M : ℝ) * (L : ℝ) * (N : ℝ)))⁻¹ • vecTraj w.val := by
  change empScale M L N • vecTraj w.val = _
  simp [empScale, NeZero.ne M, NeZero.ne L, NeZero.ne N]

instance instFiniteDimensional {M L N d : ℕ} :
    FiniteDimensional ℝ (EmpiricalTrajSpace M L N d) :=
  LinearEquiv.finiteDimensional toEuclideanEquiv.symm.toLinearEquiv

instance instCompleteSpace {M L N d : ℕ} :
    CompleteSpace (EmpiricalTrajSpace M L N d) := by
  let e : EmpiricalTrajSpace M L N d ≃ᵤ EuclideanSpace ℝ (TrajIdx M L N d) :=
    { toEquiv := toEuclideanEquiv.toEquiv
      uniformContinuous_toFun := toEuclideanEquiv.isometry.uniformContinuous
      uniformContinuous_invFun := toEuclideanEquiv.symm.isometry.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

end EmpiricalTrajSpace

end Papers.arxiv_2311_00902
