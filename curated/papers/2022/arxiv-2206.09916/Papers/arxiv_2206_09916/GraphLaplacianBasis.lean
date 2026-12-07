module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.LaplacianZero

/-!
# Connected Undirected Weighted Graphs and Consensus Laplacian Eigenbasis

Formalization of the graph-theoretic and spectral Laplacian preliminaries from Sections II and IV of
Esteki, Moradian, and Kia, *The fastest linearly converging discrete-time average consensus using
buffered information* (`arXiv:2206.09916v1`), reusing
`PaperLib.Combinatorics.Digraph.WeightedLaplacian`,
`PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh`, and
`PaperLib.Combinatorics.SpectralGraph.LaplacianZero`:

1. **Undirected connected weighted graphs**: `Papers.arxiv_2206_09916.IsUndirectedConnectedGraph`
   modeling $\mathcal{G}(\mathcal{V}, \mathcal{E}, \mathsf{A})$ directly on `A : Matrix V V ℝ`.
2. **Ascending out-Laplacian eigenvalues**: `Papers.arxiv_2206_09916.ascOutLapEigenvalues`,
   `Papers.arxiv_2206_09916.lapLambdaTwo`, `Papers.arxiv_2206_09916.lapLambdaMax`,
   monotonicity, simple zero eigenvalue $\lambda_1 = 0$, and spectral gap
   $0 < \lambda_2 \le \lambda_i \le \lambda_N$.
3. **Consensus orthonormal eigenbasis**: `Papers.arxiv_2206_09916.consensusEigenbasis` with first
   basis vector $v_1 = N^{-1/2}\mathbf{1}_N$, orthogonality of higher modes to $\mathbf{1}_N$,
   consensus average projection, modal expansion, and displacement consensus identity.
4. **Simple-graph bridge and witnesses**:
   `Papers.arxiv_2206_09916.isUndirectedConnectedGraph_adjMatrix`,
   `Papers.arxiv_2206_09916.ascOutLapEigenvalues_adjMatrix_eq`,
   `Papers.arxiv_2206_09916.lapLambdaTwo_adjMatrix_eq`,
   `Papers.arxiv_2206_09916.lapLambdaMax_adjMatrix_eq`, and concrete witnesses on $K_2$ and the
   edgeless graph on `Fin 2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_09916`:

- **Graph predicate**: `IsUndirectedConnectedGraph`, `isUndirectedConnectedGraph_def`,
  `isUndirectedConnectedGraph_iff`, `IsUndirectedConnectedGraph.nonneg`,
  `IsUndirectedConnectedGraph.symm`, `IsUndirectedConnectedGraph.diag_zero`,
  `IsUndirectedConnectedGraph.stronglyConnected`, `IsUndirectedConnectedGraph.isWeightBalanced`.
- **Ascending eigenvalues**: `ascOutLapEigenvalues`, `ascOutLapEigenvalues_def`,
  `ascOutLapEigenvalues_apply`, `lapLambdaTwo`, `lapLambdaTwo_def`, `lapLambdaMax`,
  `lapLambdaMax_def`, `ascOutLapEigenvalues_mono`, `ascOutLapEigenvalues_zero`,
  `ascOutLapEigenvalues_pos_of_ne_zero`, `lapLambdaTwo_pos`, `lapLambdaTwo_le_lapLambdaMax`,
  `ascOutLapEigenvalues_mem_Icc`.
- **Consensus eigenbasis**: `consensusEigenbasis`, `consensusEigenbasis_zero_apply`,
  `outLaplacian_mulVec_consensusEigenbasis`, `consensusEigenbasis_orth_one`,
  `dotProduct_consensusEigenbasis_zero`, `consensusEigenbasis_expansion`,
  `sum_mul_sub_eq_neg_outLaplacian`.
- **Simple-graph bridge & witnesses**: `isUndirectedConnectedGraph_adjMatrix`,
  `ascOutLapEigenvalues_adjMatrix_eq`, `lapLambdaTwo_adjMatrix_eq`, `lapLambdaMax_adjMatrix_eq`,
  `completeGraph_two_adjMatrix_isUndirectedConnectedGraph`,
  `completeGraph_two_adjMatrix_lapLambdaTwo`, `completeGraph_two_adjMatrix_lapLambdaMax`,
  `bot_fin_two_adjMatrix_not_isUndirectedConnectedGraph_and_lapLambdaTwo`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`):
  - Section II: `IsUndirectedConnectedGraph`, `ascOutLapEigenvalues`,
    `lapLambdaTwo`, `lapLambdaMax`, `ascOutLapEigenvalues_mono`, `ascOutLapEigenvalues_zero`,
    `ascOutLapEigenvalues_pos_of_ne_zero`, `lapLambdaTwo_pos`, `lapLambdaTwo_le_lapLambdaMax`,
    `ascOutLapEigenvalues_mem_Icc`, `sum_mul_sub_eq_neg_outLaplacian`.
  - Section IV: `consensusEigenbasis`, `consensusEigenbasis_zero_apply`,
    `outLaplacian_mulVec_consensusEigenbasis`, `consensusEigenbasis_orth_one`,
    `dotProduct_consensusEigenbasis_zero`, `consensusEigenbasis_expansion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09916

open scoped Matrix InnerProductSpace Polynomial
open Matrix

/-! ### 1. Undirected Connected Weighted Graphs -/

section UndirectedConnectedGraph

variable {V : Type*}

/-- An undirected connected weighted graph represented directly by its nonnegative, symmetric,
zero-diagonal, strongly connected adjacency weight matrix `A : Matrix V V ℝ`. -/
def IsUndirectedConnectedGraph (A : Matrix V V ℝ) : Prop :=
  A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected

/-- Definitional unfolding of `IsUndirectedConnectedGraph`. -/
lemma isUndirectedConnectedGraph_def (A : Matrix V V ℝ) :
    IsUndirectedConnectedGraph A ↔
      A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected :=
  Iff.rfl

/-- Characterization of `IsUndirectedConnectedGraph` in terms of entry nonnegativity, symmetry,
zero diagonal, and strong connectivity. -/
@[grind =]
theorem isUndirectedConnectedGraph_iff {A : Matrix V V ℝ} :
    IsUndirectedConnectedGraph A ↔
      A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected :=
  Iff.rfl

/-- Every adjacency weight matrix of an undirected connected weighted graph is nonnegative. -/
theorem IsUndirectedConnectedGraph.nonneg {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) : A.IsNonnegWeightMatrix := hA.1

/-- Every adjacency weight matrix of an undirected connected weighted graph is symmetric. -/
theorem IsUndirectedConnectedGraph.symm {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) : A.IsSymm := hA.2.1

/-- Every diagonal entry of an undirected connected weighted graph's adjacency matrix is zero. -/
theorem IsUndirectedConnectedGraph.diag_zero {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (i : V) : A i i = 0 := hA.2.2.1 i

/-- Every undirected connected weighted graph is strongly connected along positive weights. -/
theorem IsUndirectedConnectedGraph.stronglyConnected {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) : A.IsStronglyConnected := hA.2.2.2

/-- Every undirected connected weighted graph on a finite vertex set is weight-balanced. -/
theorem IsUndirectedConnectedGraph.isWeightBalanced [Fintype V] {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) : A.IsWeightBalanced :=
  hA.symm.isWeightBalanced

end UndirectedConnectedGraph

/-! ### 2. Ascending Out-Laplacian Eigenvalues -/

section AscendingEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_N$ of
`A.symOutLaplacian`, indexed by `Fin (Fintype.card V)`. -/
noncomputable def ascOutLapEigenvalues (A : Matrix V V ℝ) : Fin (Fintype.card V) → ℝ :=
  fun i ↦ (isHermitian_symOutLaplacian A).eigenvalues₀ i.rev

/-- Definitional unfolding of `ascOutLapEigenvalues`. -/
lemma ascOutLapEigenvalues_def (A : Matrix V V ℝ) :
    ascOutLapEigenvalues A = fun i ↦ (isHermitian_symOutLaplacian A).eigenvalues₀ i.rev := by
  funext i
  rw [ascOutLapEigenvalues]

/-- Pointwise evaluation of `ascOutLapEigenvalues`. -/
@[simp, grind =]
lemma ascOutLapEigenvalues_apply (A : Matrix V V ℝ) (i : Fin (Fintype.card V)) :
    ascOutLapEigenvalues A i = (isHermitian_symOutLaplacian A).eigenvalues₀ i.rev := by
  rw [ascOutLapEigenvalues]

/-- The ascending eigenvalues `ascOutLapEigenvalues A` are monotone. -/
theorem ascOutLapEigenvalues_mono (A : Matrix V V ℝ) : Monotone (ascOutLapEigenvalues A) := by
  intro i j hij
  rw [ascOutLapEigenvalues_apply, ascOutLapEigenvalues_apply]
  exact (isHermitian_symOutLaplacian A).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- The second smallest eigenvalue $\lambda_2$ of `A.symOutLaplacian` on a nontrivial finite
vertex set. -/
noncomputable def lapLambdaTwo [Nontrivial V] (A : Matrix V V ℝ) : ℝ :=
  ascOutLapEigenvalues A ⟨1, Fintype.one_lt_card⟩

/-- Definitional unfolding of `lapLambdaTwo`. -/
lemma lapLambdaTwo_def [Nontrivial V] (A : Matrix V V ℝ) :
    lapLambdaTwo A = ascOutLapEigenvalues A ⟨1, Fintype.one_lt_card⟩ := by
  rw [lapLambdaTwo]

/-- The largest eigenvalue $\lambda_N$ of `A.symOutLaplacian` on a nonempty finite vertex set. -/
noncomputable def lapLambdaMax [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  ascOutLapEigenvalues A ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional unfolding of `lapLambdaMax`. -/
lemma lapLambdaMax_def [Nonempty V] (A : Matrix V V ℝ) :
    lapLambdaMax A =
      ascOutLapEigenvalues A ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [lapLambdaMax]

end AscendingEigenvalues

/-! ### 3. Consensus Orthonormal Eigenbasis and Spectral Gap -/

section ConsensusEigenbasis

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, M *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hM.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin M
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = M := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : M.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : M.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : M.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (M.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hM.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

section NonemptyBasis

variable [Nonempty V]

/-- Orthonormal eigenbasis of `A.outLaplacian` ordered in ascending order of eigenvalues
`ascOutLapEigenvalues A`, whose zeroth vector is the normalized constant vector
$N^{-1/2}\mathbf{1}_N$. -/
noncomputable def consensusEigenbasis (A : Matrix V V ℝ) (hA : IsUndirectedConnectedGraph A) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  let n : ℕ := Fintype.card V
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A.outLaplacian
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr hA.symm))
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones] using congr_fun (outLaplacian_mulVec_const A 1) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀
    simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val = 0 then c • ones
    else (bW ⟨n - 1 - k.val, by have := k.isLt; omega⟩ : EuclideanSpace ℝ V)
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      have hj_lt : n - 1 - j.val < n - 1 := by have := j.isLt; omega
      have horth : ⟪ones, (bW ⟨n - 1 - j.val, hj_lt⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨n - 1 - j.val, hj_lt⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have hi_lt : n - 1 - i.val < n - 1 := by have := i.isLt; omega
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨n - 1 - i.val, hi_lt⟩).2,
        mul_zero]
    · have hi_lt : n - 1 - i.val < n - 1 := by have := i.isLt; omega
      have hj_lt : n - 1 - j.val < n - 1 := by have := j.isLt; omega
      simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨n - 1 - i.val, hi_lt⟩ : Fin (n - 1)) = ⟨n - 1 - j.val, hj_lt⟩ ↔ i = j := by
        have hi' := i.isLt; have hj' := j.isLt
        simp only [Fin.ext_iff]; omega
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨n - 1 - i.val, hi_lt⟩
        ⟨n - 1 - j.val, hj_lt⟩
  OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge

private lemma consensusEigenbasis_spec (A : Matrix V V ℝ) (hA : IsUndirectedConnectedGraph A) :
    (∀ v, (consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) v = (Real.sqrt (Fintype.card V))⁻¹) ∧
    (∀ i, A.outLaplacian *ᵥ ⇑(consensusEigenbasis A hA i) =
      ascOutLapEigenvalues A i • ⇑(consensusEigenbasis A hA i)) ∧
    ascOutLapEigenvalues A ⟨0, Fintype.card_pos⟩ = 0 ∧
    (∀ i : Fin (Fintype.card V), 0 < i.val →
      0 < ascOutLapEigenvalues A i ∧ ∑ v, consensusEigenbasis A hA i v = 0) := by
  set n : ℕ := Fintype.card V
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A.outLaplacian
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr hA.symm))
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones] using congr_fun (outLaplacian_mulVec_const A 1) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀
    simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd
    omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val = 0 then c • ones
    else (bW ⟨n - 1 - k.val, by have := k.isLt; omega⟩ : EuclideanSpace ℝ V)
  let lam : Fin n → ℝ := fun k ↦
    if hk : k.val = 0 then 0 else lamW ⟨n - 1 - k.val, by have := k.isLt; omega⟩
  have hBk : ∀ k : Fin n, consensusEigenbasis A hA k = Bvec k := fun k ↦ by
    dsimp [consensusEigenbasis]
    rw [OrthonormalBasis.coe_mk]
  have hW_sum : ∀ w ∈ W, ∑ v : V, w v = 0 := fun w hw ↦ by
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ones] using horth
  have hlamW_pos : ∀ j : Fin (n - 1), 0 < lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1
        rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    have hu_sum : ∑ v : V, u v = 0 := hW_sum (bW j : EuclideanSpace ℝ V) (bW j).2
    have heig : A.outLaplacian *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hpos := dotProduct_outLaplacian_mulVec_pos_of_sum_eq_zero hA.nonneg
      hA.isWeightBalanced hA.stronglyConnected hu_ne hu_sum
    simpa only [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpos
  have hBeig : ∀ k : Fin n, A.outLaplacian *ᵥ ⇑(consensusEigenbasis A hA k) =
      lam k • ⇑(consensusEigenbasis A hA k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val = 0
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨n - 1 - k.val, by have := k.isLt; omega⟩))
  have hlam_mono : Monotone lam := fun i j hij ↦ by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
    · simp only [lam, hi, hj, ↓reduceDIte]
      exact (hlamW_pos _).le
    · exfalso
      change i.val ≤ j.val at hij
      omega
    · simp only [lam, hi, hj, ↓reduceDIte]
      apply hLW_symm.eigenvalues_antitone hm
      change n - 1 - j.val ≤ n - 1 - i.val
      change i.val ≤ j.val at hij
      omega
  let revPerm : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let B_rev := (consensusEigenbasis A hA).reindex revPerm
  have hlam_anti : Antitone (lam ∘ Fin.rev) := fun i j hij ↦
    hlam_mono (Fin.rev_le_rev.mpr hij)
  have hsym_herm : A.outLaplacian.IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff A).mpr hA.symm)
  have heig_out : hsym_herm.eigenvalues₀ = lam ∘ Fin.rev :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone hsym_herm B_rev (lam ∘ Fin.rev) hlam_anti
      fun k ↦ by
        simp only [B_rev, OrthonormalBasis.reindex_apply]
        exact hBeig (revPerm.symm k)
  have heig_sym : (isHermitian_symOutLaplacian A).eigenvalues₀ = hsym_herm.eigenvalues₀ := by
    apply List.ofFn_inj.mp
    rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      symOutLaplacian_eq_of_isSymm hA.symm]
  have hasc : ∀ i : Fin n, ascOutLapEigenvalues A i = lam i := fun i ↦ by
    rw [ascOutLapEigenvalues_apply, heig_sym, heig_out, Function.comp_apply, Fin.rev_rev]
  refine ⟨fun v ↦ ?_, fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [hBk]
    simp [Bvec, c, ones, n]
  · rw [hasc i]
    exact hBeig i
  · rw [hasc ⟨0, Fintype.card_pos⟩]
    simp [lam]
  · have hi0 : i.val ≠ 0 := hi.ne'
    refine ⟨?_, ?_⟩
    · rw [hasc i]
      simp only [lam, hi0, ↓reduceDIte]
      exact hlamW_pos _
    · rw [hBk i]
      simp only [Bvec, hi0, ↓reduceDIte]
      exact hW_sum (bW ⟨n - 1 - i.val, by have := i.isLt; omega⟩ : EuclideanSpace ℝ V) (bW _).2

/-- The zeroth basis vector of `consensusEigenbasis` is constant with entry
`(Real.sqrt (Fintype.card V))⁻¹`. -/
theorem consensusEigenbasis_zero_apply (A : Matrix V V ℝ) (hA : IsUndirectedConnectedGraph A)
    (v : V) :
    (consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) v = (Real.sqrt (Fintype.card V))⁻¹ :=
  (consensusEigenbasis_spec A hA).1 v

/-- Every basis vector of `consensusEigenbasis` is an eigenvector of `A.outLaplacian` with
eigenvalue `ascOutLapEigenvalues A i`. -/
theorem outLaplacian_mulVec_consensusEigenbasis (A : Matrix V V ℝ)
    (hA : IsUndirectedConnectedGraph A) (i : Fin (Fintype.card V)) :
    A.outLaplacian *ᵥ ⇑(consensusEigenbasis A hA i) =
      ascOutLapEigenvalues A i • ⇑(consensusEigenbasis A hA i) :=
  (consensusEigenbasis_spec A hA).2.1 i

/-- For a connected undirected weighted graph on a nonempty finite vertex set, the smallest
ascending Laplacian eigenvalue equals `0`. -/
theorem ascOutLapEigenvalues_zero {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) :
    ascOutLapEigenvalues A ⟨0, Fintype.card_pos⟩ = 0 :=
  (consensusEigenbasis_spec A hA).2.2.1

/-- Every higher basis vector (`0 < i.val`) of `consensusEigenbasis` is orthogonal to the
all-ones vector. -/
theorem consensusEigenbasis_orth_one (A : Matrix V V ℝ) (hA : IsUndirectedConnectedGraph A)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    ∑ v, consensusEigenbasis A hA i v = 0 :=
  ((consensusEigenbasis_spec A hA).2.2.2 i hi).2

/-- Inner product of any state vector `x : V → ℝ` with the zeroth consensus basis vector recovers
the vertex average upon dividing by $\sqrt{N}$. -/
theorem dotProduct_consensusEigenbasis_zero (A : Matrix V V ℝ) (hA : IsUndirectedConnectedGraph A)
    (x : V → ℝ) :
    (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩)) / Real.sqrt (Fintype.card V) =
      (∑ v, x v) / Fintype.card V := by
  have hdot : x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) =
      (∑ v, x v) / Real.sqrt (Fintype.card V) := by
    simp only [dotProduct, consensusEigenbasis_zero_apply, ← Finset.sum_mul, div_eq_mul_inv]
  have hpos : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  rw [hdot, div_div, Real.mul_self_sqrt hpos]

/-- Orthogonal consensus-mode expansion of any vector `x : V → ℝ` in `consensusEigenbasis`,
separating the average consensus mode `i = 0` from the `Fintype.card V - 1` disagreement modes. -/
theorem consensusEigenbasis_expansion (A : Matrix V V ℝ) (hA : IsUndirectedConnectedGraph A)
    (x : V → ℝ) :
    x = (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩)) •
        ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩) +
      ∑ i : Fin (Fintype.card V - 1),
        (x ⬝ᵥ ⇑(consensusEigenbasis A hA ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) •
          ⇑(consensusEigenbasis A hA ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  let b := consensusEigenbasis A hA
  let xLp : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hsum : xLp = ∑ k : Fin (Fintype.card V), (x ⬝ᵥ ⇑(b k)) • b k := by
    have hrepr := (b.sum_repr' xLp).symm
    refine hrepr.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hx : x = ∑ k : Fin (Fintype.card V), (x ⬝ᵥ ⇑(b k)) • ⇑(b k) := by
    ext v
    have hv := congr_fun (congrArg WithLp.ofLp hsum) v
    simpa [xLp, WithLp.ofLp_sum, WithLp.ofLp_smul] using hv
  have hcard : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel Fintype.card_pos
  let e : Fin (Fintype.card V - 1 + 1) ≃ Fin (Fintype.card V) := finCongr hcard
  have h0 : e 0 = ⟨0, Fintype.card_pos⟩ := Fin.ext (by simp [e])
  have hsucc : ∀ i : Fin (Fintype.card V - 1),
      e i.succ = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ := fun i ↦ Fin.ext (by simp [e])
  conv_lhs =>
    rw [hx, ← Equiv.sum_comp e (fun k ↦ (x ⬝ᵥ ⇑(b k)) • ⇑(b k)), Fin.sum_univ_succ]
  simp only [h0, hsucc, b]

end NonemptyBasis

/-- For a connected undirected weighted graph, every non-zeroth ascending Laplacian eigenvalue
(`0 < i.val`) is strictly positive. -/
theorem ascOutLapEigenvalues_pos_of_ne_zero {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    0 < ascOutLapEigenvalues A i := by
  have hpos : 0 < Fintype.card V := lt_trans hi i.isLt
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  exact ((consensusEigenbasis_spec A hA).2.2.2 i hi).1

/-- For a connected undirected weighted graph on a nontrivial finite vertex set, the algebraic
connectivity $\lambda_2$ is strictly positive. -/
theorem lapLambdaTwo_pos [Nontrivial V] {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) :
    0 < lapLambdaTwo A := by
  rw [lapLambdaTwo_def]
  exact ascOutLapEigenvalues_pos_of_ne_zero hA (by simp)

/-- On any nontrivial finite vertex set, $\lambda_2 \le \lambda_N$. -/
theorem lapLambdaTwo_le_lapLambdaMax [Nontrivial V] (A : Matrix V V ℝ) :
    lapLambdaTwo A ≤ lapLambdaMax A := by
  rw [lapLambdaTwo_def, lapLambdaMax_def]
  apply ascOutLapEigenvalues_mono
  change 1 ≤ Fintype.card V - 1
  have h2 := Fintype.one_lt_card (α := V)
  omega

/-- Every non-zeroth ascending eigenvalue (`0 < i.val`) lies in the interval
$[\lambda_2, \lambda_N]$. -/
theorem ascOutLapEigenvalues_mem_Icc [Nontrivial V] (A : Matrix V V ℝ)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    lapLambdaTwo A ≤ ascOutLapEigenvalues A i ∧ ascOutLapEigenvalues A i ≤ lapLambdaMax A := by
  rw [lapLambdaTwo_def, lapLambdaMax_def]
  refine ⟨ascOutLapEigenvalues_mono A ?_, ascOutLapEigenvalues_mono A ?_⟩
  · change 1 ≤ i.val
    omega
  · change i.val ≤ Fintype.card V - 1
    have hlt := i.isLt
    omega

/-- Displacement consensus form of the negated out-Laplacian action:
`∑ j, A i j * (x j - x i) = -(A.outLaplacian *ᵥ x) i`. -/
theorem sum_mul_sub_eq_neg_outLaplacian (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    ∑ j, A i j * (x j - x i) = -(A.outLaplacian *ᵥ x) i :=
  (neg_outLaplacian_mulVec_apply A x i).symm

end ConsensusEigenbasis

/-! ### 4. Simple-Graph Bridge and Concrete Witnesses -/

section GraphBridge

/-- The real adjacency matrix of a connected simple graph satisfies
`IsUndirectedConnectedGraph`. -/
theorem isUndirectedConnectedGraph_adjMatrix {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    IsUndirectedConnectedGraph (G.adjMatrix ℝ) :=
  ⟨G.isNonnegWeightMatrix_adjMatrix, G.isSymm_adjMatrix, fun i ↦ by simp,
    (G.isStronglyConnected_adjMatrix_iff (R := ℝ)).mpr hG.preconnected⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending out-Laplacian eigenvalues of `G.adjMatrix ℝ` coincide with
`SimpleGraph.ascLapEigenvalue`. -/
theorem ascOutLapEigenvalues_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ascOutLapEigenvalues (G.adjMatrix ℝ) = G.ascLapEigenvalue := by
  have heq : (G.adjMatrix ℝ).symOutLaplacian = G.lapMatrix ℝ := by
    rw [Matrix.symOutLaplacian_eq_of_isSymm G.isSymm_adjMatrix, G.outLaplacian_adjMatrix]
  have h0 : (Matrix.isHermitian_symOutLaplacian (G.adjMatrix ℝ)).eigenvalues₀ =
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ := by
    apply List.ofFn_inj.mp
    rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, heq]
  ext i
  rw [ascOutLapEigenvalues_apply, SimpleGraph.ascLapEigenvalue_apply, h0]

/-- `lapLambdaTwo` of `G.adjMatrix ℝ` equals `SimpleGraph.algebraicConnectivity`. -/
theorem lapLambdaTwo_adjMatrix_eq [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapLambdaTwo (G.adjMatrix ℝ) = G.algebraicConnectivity := by
  rw [lapLambdaTwo_def, ascOutLapEigenvalues_adjMatrix_eq,
    G.ascLapEigenvalue_one_eq_algebraicConnectivity]

/-- `lapLambdaMax` of `G.adjMatrix ℝ` equals `SimpleGraph.maxLapEigenvalue`. -/
theorem lapLambdaMax_adjMatrix_eq [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapLambdaMax (G.adjMatrix ℝ) = G.maxLapEigenvalue := by
  rw [lapLambdaMax_def, ascOutLapEigenvalues_adjMatrix_eq,
    G.ascLapEigenvalue_last_eq_maxLapEigenvalue]

end GraphBridge

section Witnesses

/-- Concrete positive witness on $K_2$: `(completeGraph (Fin 2)).adjMatrix ℝ` represents an
undirected connected weighted graph. -/
theorem completeGraph_two_adjMatrix_isUndirectedConnectedGraph :
    IsUndirectedConnectedGraph ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) :=
  isUndirectedConnectedGraph_adjMatrix SimpleGraph.connected_top

/-- Concrete spectral witness on $K_2$: `(completeGraph (Fin 2)).adjMatrix ℝ` has
`lapLambdaTwo = 2`. -/
theorem completeGraph_two_adjMatrix_lapLambdaTwo :
    lapLambdaTwo ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) = 2 := by
  rw [lapLambdaTwo_adjMatrix_eq]
  exact SimpleGraph.algebraicConnectivity_top_fin_two

/-- Concrete spectral witness on $K_2$: `(completeGraph (Fin 2)).adjMatrix ℝ` has
`lapLambdaMax = 2`. -/
theorem completeGraph_two_adjMatrix_lapLambdaMax :
    lapLambdaMax ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) = 2 := by
  rw [lapLambdaMax_adjMatrix_eq]
  exact SimpleGraph.maxLapEigenvalue_top_fin_two

/-- Disconnected negative witness on `Fin 2`: the edgeless adjacency matrix fails
`IsUndirectedConnectedGraph` and has `lapLambdaTwo = 0` and `lapLambdaMax = 0`. -/
theorem bot_fin_two_adjMatrix_not_isUndirectedConnectedGraph_and_lapLambdaTwo :
    ¬ IsUndirectedConnectedGraph ((⊥ : SimpleGraph (Fin 2)).adjMatrix ℝ) ∧
      lapLambdaTwo ((⊥ : SimpleGraph (Fin 2)).adjMatrix ℝ) = 0 ∧
      lapLambdaMax ((⊥ : SimpleGraph (Fin 2)).adjMatrix ℝ) = 0 := by
  refine ⟨fun hconn ↦ ?_, ?_, ?_⟩
  · have hsc := hconn.stronglyConnected
    rw [SimpleGraph.isStronglyConnected_adjMatrix_iff (R := ℝ)] at hsc
    have hr := hsc 0 1
    rw [SimpleGraph.reachable_bot] at hr
    exact absurd hr (by decide)
  · rw [lapLambdaTwo_adjMatrix_eq]
    exact SimpleGraph.algebraicConnectivity_bot_fin_two
  · rw [lapLambdaMax_adjMatrix_eq]
    exact SimpleGraph.maxLapEigenvalue_bot_fin_two

end Witnesses

end Papers.arxiv_2206_09916
