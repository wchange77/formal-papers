module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus
public import Papers.arxiv_2401_02300.StokesFormulation
public import Papers.arxiv_2401_02300.StokesBlocks
public import Papers.arxiv_2401_02300.StokesKernelStability
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Generalized Eigenvalue Inf–Sup Characterization and `U` vs `V_G` Analysis for Discrete Stokes

This module formalizes the second half of Section 3.6.2 (`main.tex:1440–1476`) of
*Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
(`arXiv:2401.02300v1`) under standard Lean axioms:

1. **Graph-orthogonal complement `V_G`** (`stokesGraphOrthKer`): splitting
   `v = stokesVGProj N v + c • k₀`, invariance `stokesInnerSup N (stokesVGProj N v) = ...`, and
   exact identification with `Matrix.weightedOrthKer (stokesBilinMatrix N) (stokesGraphGram N)`.
2. **Printed discrepancies (`main.tex:1453, 1463`)**:
   - `finrank_stokesTilde_gt_succ`: `dim(Ũ) > N + 1` (e.g., `29 ≠ 3` at `N = 2`, vs `λ_0,...,λ_N`).
   - `stokesUSubmodule_ne_stokesGraphOrthKer`: for all `2 ≤ N`, `U ≠ V_G`, witnessed by the
     basis vector `s11 (0, 1)` which lies in `U` yet has `(s11 (0, 1), k₀)_graph = -1 ≠ 0`.
3. **Reduced bases and `Malkus` saddle-point reduction**: explicit bases on `U` and `V_G` indexed
   by `StokesUIdx N hN`, positive definiteness of `M_U`, `G_U`, `G_{VG}`, full row rank of
   `B_U`, `B_{U,VG}`, and `(B_{U,VG})ᵀ`, and exact equality between the reduced Schur form and
   `stokesSchurMatrix N`.
4. **Malkus spectral characterization and inf–sup constants**:
   - `stokesZeroEig_iff`: `λ₀ = 0` has 1-dimensional eigenspace `span {k₀}`;
   - `mem_stokesGraphOrthKer_of_genEig`: positive eigenvectors `R v = ν G v` (`ν > 0`) lie in `V_G`;
   - `sInf_stokesGenEigSet_eq_sq`, `stokesInfSupVG_sq_mem_stokesGenEigSet`, and
     `sInf_stokesVGRayleighSet_eq_sq`: `(stokesInfSupVG N hN)^2 = λ_1 > 0` via `Malkus`;
   - `exists_vg_mul_le_stokesBilin_of_mem_U`: Babuška–Brezzi inf–sup on `U × V_G` with constant
     `stokesInfSupVG N hN > 0`;
   - `stokesInfSupU_pos`, `stokesInfSupU_eq_sInf`, and `stokesInfSupU_le_stokesInfSupVG`: exact
     comparison `α_U ≤ α_{V_G} = √λ₁`.
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators InnerProductSpace Matrix

public section

private lemma stokesGraphInner_add_left (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesGraphInner N (u₁ + u₂) v = stokesGraphInner N u₁ v + stokesGraphInner N u₂ v := by
  have h1 := stokesGraphInner_eq_dotProduct N u₁ v
  have h2 := stokesGraphInner_eq_dotProduct N u₂ v
  have h12 := stokesGraphInner_eq_dotProduct N (u₁ + u₂) v
  rw [← h1, ← h2, ← h12, map_add, Matrix.mulVec_add, dotProduct_add]

private lemma stokesGraphInner_add_right (N : ℕ) (u v₁ v₂ : StokesTilde N) :
    stokesGraphInner N u (v₁ + v₂) = stokesGraphInner N u v₁ + stokesGraphInner N u v₂ := by
  rw [stokesGraphInner_comm, stokesGraphInner_add_left, stokesGraphInner_comm N v₁ u,
    stokesGraphInner_comm N v₂ u]

private lemma stokesGraphInner_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesGraphInner N (c • u) v = c * stokesGraphInner N u v := by
  have h1 := stokesGraphInner_eq_dotProduct N u v
  have h2 := stokesGraphInner_eq_dotProduct N (c • u) v
  rw [← h1, ← h2, map_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma stokesGraphInner_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesGraphInner N u (c • v) = c * stokesGraphInner N u v := by
  rw [stokesGraphInner_comm, stokesGraphInner_smul_left, stokesGraphInner_comm]

private lemma stokesGraphInner_zero_left (N : ℕ) (v : StokesTilde N) :
    stokesGraphInner N 0 v = 0 := by
  simpa using stokesGraphInner_smul_left N 0 0 v

private lemma stokesGraphInner_zero_right (N : ℕ) (u : StokesTilde N) :
    stokesGraphInner N u 0 = 0 := by
  rw [stokesGraphInner_comm, stokesGraphInner_zero_left]

private lemma stokesL2Inner_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesL2Inner N (c • u) v = c * stokesL2Inner N u v := by
  rw [stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_left, stokesL2Inner_def]

private lemma stokesL2Inner_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesL2Inner N u (c • v) = c * stokesL2Inner N u v := by
  rw [stokesL2Inner_def, map_smul, stokesRawL2Inner_smul_right, stokesL2Inner_def]

private lemma stokesL2Inner_zero_left (N : ℕ) (v : StokesTilde N) : stokesL2Inner N 0 v = 0 := by
  rw [stokesL2Inner_def, map_zero, stokesRawL2Inner_zero_left]

private lemma stokesBilin_add_left (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesBilin N (u₁ + u₂) v = stokesBilin N u₁ v + stokesBilin N u₂ v := by
  rw [stokesBilin_def, map_add, map_add, stokesRawL2Inner_add_left, stokesBilin_def,
    stokesBilin_def]

private lemma stokesBilin_add_right (N : ℕ) (u v₁ v₂ : StokesTilde N) :
    stokesBilin N u (v₁ + v₂) = stokesBilin N u v₁ + stokesBilin N u v₂ := by
  rw [stokesBilin_def, map_add, stokesRawL2Inner_add_right, stokesBilin_def, stokesBilin_def]

private lemma stokesBilin_smul_left (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesBilin N (c • u) v = c * stokesBilin N u v := by
  rw [stokesBilin_def, map_smul, map_smul, stokesRawL2Inner_smul_left, stokesBilin_def]

private lemma stokesBilin_smul_right (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesBilin N u (c • v) = c * stokesBilin N u v := by
  rw [stokesBilin_def, map_smul, stokesRawL2Inner_smul_right, stokesBilin_def]

private lemma stokesBilin_zero_left (N : ℕ) (v : StokesTilde N) : stokesBilin N 0 v = 0 := by
  simpa using stokesBilin_smul_left N 0 0 v

private lemma stokesBilin_zero_right (N : ℕ) (u : StokesTilde N) : stokesBilin N u 0 = 0 := by
  simpa using stokesBilin_smul_right N 0 u 0

private lemma stokesBilin_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → StokesTilde N)
    (v : StokesTilde N) :
    stokesBilin N (∑ i ∈ s, f i) v = ∑ i ∈ s, stokesBilin N (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [stokesBilin_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, stokesBilin_add_left, Finset.sum_insert ha, ih]

private lemma stokesBilin_sum_right {ι : Type*} (N : ℕ) (u : StokesTilde N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesBilin N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesBilin N u (g j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stokesBilin_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, stokesBilin_add_right, Finset.sum_insert ha, ih]

private lemma stokesL2Inner_self_pos_of_ne_zero (N : ℕ) (hN : 1 ≤ N) {u : StokesTilde N}
    (hu : u ≠ 0) : 0 < stokesL2Inner N u u := by
  have hx : stokesCoords N u ≠ 0 := fun h0 ↦
    hu ((stokesCoords N).injective (h0.trans (map_zero _).symm))
  have hquad : 0 < stokesCoords N u ⬝ᵥ (stokesL2Gram N *ᵥ stokesCoords N u) := by
    simpa only [star_trivial] using (stokesL2Gram_posDef N hN).dotProduct_mulVec_pos hx
  rwa [stokesL2Inner_eq_dotProduct] at hquad

private lemma stokesGraphInner_self_pos_of_ne_zero (N : ℕ) (hN : 1 ≤ N) {v : StokesTilde N}
    (hv : v ≠ 0) : 0 < stokesGraphInner N v v :=
  lt_of_lt_of_le (stokesL2Inner_self_pos_of_ne_zero N hN hv) (stokesL2Inner_le_stokesGraphInner N v)

private lemma stokesL2Norm_pos_of_ne_zero' (N : ℕ) (hN : 1 ≤ N) {u : StokesTilde N} (hu : u ≠ 0) :
    0 < stokesL2Norm N u := by
  rw [stokesL2Norm_def]
  exact Real.sqrt_pos.mpr (stokesL2Inner_self_pos_of_ne_zero N hN hu)

private lemma stokesGraphNorm_pos_of_ne_zero' (N : ℕ) (hN : 1 ≤ N) {v : StokesTilde N}
    (hv : v ≠ 0) :
    0 < stokesGraphNorm N v := by
  rw [stokesGraphNorm_def]
  exact Real.sqrt_pos.mpr (stokesGraphInner_self_pos_of_ne_zero N hN hv)

private lemma stokesGraphInner_self_nonneg (N : ℕ) (v : StokesTilde N) :
    0 ≤ stokesGraphInner N v v := by
  rw [stokesGraphInner_def]
  exact add_nonneg (by rw [stokesL2Inner_def]; exact stokesRawL2Inner_self_nonneg N _)
    (stokesRawL2Inner_self_nonneg N _)

private lemma stokesGraphNorm_nonneg (N : ℕ) (v : StokesTilde N) : 0 ≤ stokesGraphNorm N v := by
  rw [stokesGraphNorm_def]; exact Real.sqrt_nonneg _

private lemma abs_stokesGraphInner_le (N : ℕ) (u v : StokesTilde N) :
    |stokesGraphInner N u v| ≤ stokesGraphNorm N u * stokesGraphNorm N v := by
  rw [← inner_graphToEuclidean, stokesGraphNorm_def, stokesGraphNorm_def,
    ← inner_graphToEuclidean, ← inner_graphToEuclidean]
  have hnorm : ∀ w : StokesTilde N,
      ‖graphToEuclidean N w‖ = Real.sqrt ⟪graphToEuclidean N w, graphToEuclidean N w⟫_ℝ :=
    fun w ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm u, ← hnorm v]
  exact abs_real_inner_le_norm (graphToEuclidean N u) (graphToEuclidean N v)

/-! ### 1. Graph-Orthogonal Subspace `V_G`, Projection, and `weightedOrthKer` -/

/-- `G`-orthogonal complement `V_G = (ker R)^⊥_G = {v ∈ Ũ : (v, k₀)_graph = 0}`
(`main.tex:1462`). -/
def stokesGraphOrthKer (N : ℕ) : Submodule ℝ (StokesTilde N) where
  carrier := {v : StokesTilde N | stokesGraphInner N v (stokesKernelVec N) = 0}
  zero_mem' := stokesGraphInner_zero_left N _
  add_mem' ha hb := by
    change stokesGraphInner N (_ + _) _ = 0
    rw [stokesGraphInner_add_left, ha, hb, add_zero]
  smul_mem' c a ha := by
    change stokesGraphInner N (c • a) _ = 0
    rw [stokesGraphInner_smul_left, ha, mul_zero]

theorem stokesGraphOrthKer_def (N : ℕ) :
    (stokesGraphOrthKer N : Set (StokesTilde N)) =
      {v : StokesTilde N | stokesGraphInner N v (stokesKernelVec N) = 0} := by
  rfl

@[simp]
theorem mem_stokesGraphOrthKer_iff (N : ℕ) {v : StokesTilde N} :
    v ∈ stokesGraphOrthKer N ↔ stokesGraphInner N v (stokesKernelVec N) = 0 := by
  rfl

theorem stokesGraphInner_stokesKernelVec_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N) :=
  lt_of_lt_of_le (stokesL2Inner_stokesKernelVec_pos N hN)
    (stokesL2Inner_le_stokesGraphInner N (stokesKernelVec N))

/-- Graph-orthogonal projection of `StokesTilde N` onto `stokesGraphOrthKer N`. -/
noncomputable def stokesVGProj (N : ℕ) : StokesTilde N →ₗ[ℝ] StokesTilde N where
  toFun v :=
    let k := stokesKernelVec N
    v - (stokesGraphInner N v k / stokesGraphInner N k k) • k
  map_add' u v := by
    simp only [stokesGraphInner_add_left, add_div, add_smul]
    abel
  map_smul' c u := by
    simp only [stokesGraphInner_smul_left, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub]

theorem stokesVGProj_def (N : ℕ) (v : StokesTilde N) :
    stokesVGProj N v =
      v - (stokesGraphInner N v (stokesKernelVec N) /
        stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N)) • stokesKernelVec N := by rfl

theorem stokesVGProj_mem_stokesGraphOrthKer (N : ℕ) (hN : 2 ≤ N) (v : StokesTilde N) :
    stokesVGProj N v ∈ stokesGraphOrthKer N := by
  rw [mem_stokesGraphOrthKer_iff, stokesVGProj_def]
  have hkpos := stokesGraphInner_stokesKernelVec_pos N hN
  rw [sub_eq_add_neg, ← neg_smul, stokesGraphInner_add_left, stokesGraphInner_smul_left, neg_mul,
    div_mul_cancel₀ _ hkpos.ne', add_neg_cancel]

theorem stokesVGProj_eq_self {N : ℕ} {v : StokesTilde N} (hv : v ∈ stokesGraphOrthKer N) :
    stokesVGProj N v = v := by
  rw [stokesVGProj_def, (mem_stokesGraphOrthKer_iff N).mp hv, zero_div, zero_smul, sub_zero]

theorem stokes_eq_stokesVGProj_add_smul_kernel (N : ℕ) (v : StokesTilde N) :
    v = stokesVGProj N v +
      (stokesGraphInner N v (stokesKernelVec N) /
        stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N)) • stokesKernelVec N := by
  rw [stokesVGProj_def N v, sub_add_cancel]

theorem stokesGraphInner_stokesVGProj_add_smul_kernel (N : ℕ) (hN : 2 ≤ N) (v : StokesTilde N) :
    let c := stokesGraphInner N v (stokesKernelVec N) /
      stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N)
    stokesGraphInner N v v =
      stokesGraphInner N (stokesVGProj N v) (stokesVGProj N v) +
        c ^ 2 * stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N) := by
  dsimp only
  set c := stokesGraphInner N v (stokesKernelVec N) /
    stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N)
  have hv0 := (mem_stokesGraphOrthKer_iff N).mp (stokesVGProj_mem_stokesGraphOrthKer N hN v)
  conv_lhs => rw [stokes_eq_stokesVGProj_add_smul_kernel N v]
  change stokesGraphInner N (stokesVGProj N v + c • stokesKernelVec N)
      (stokesVGProj N v + c • stokesKernelVec N) = _
  rw [stokesGraphInner_add_left, stokesGraphInner_add_right, stokesGraphInner_add_right,
    stokesGraphInner_smul_right, stokesGraphInner_smul_left, stokesGraphInner_smul_left,
    stokesGraphInner_smul_right, hv0, stokesGraphInner_comm N (stokesKernelVec N), hv0]
  ring

theorem stokesInnerSup_add_smul_kernel (N : ℕ) (hN : 2 ≤ N) (v : StokesTilde N) (c : ℝ) :
    stokesInnerSup N (v + c • stokesKernelVec N) = stokesInnerSup N v := by
  classical
  rw [(stokesInnerSup_eq_sqrt_schur N hN (v + c • stokesKernelVec N)).1,
    (stokesInnerSup_eq_sqrt_schur N hN v).1]
  have hkR : stokesSchurMatrix N *ᵥ stokesCoords N (stokesKernelVec N) = 0 := by
    rw [stokesSchurMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      stokesBilinMatrix_transpose_mulVec_kernel, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hk_v : stokesCoords N (stokesKernelVec N) ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v) =
      0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (stokesSchurMatrix_isSymm N (by omega)).eq, hkR, zero_dotProduct]
  congr 1
  calc stokesCoords N (v + c • stokesKernelVec N) ⬝ᵥ
        (stokesSchurMatrix N *ᵥ stokesCoords N (v + c • stokesKernelVec N))
      = (stokesCoords N v + c • stokesCoords N (stokesKernelVec N)) ⬝ᵥ
          (stokesSchurMatrix N *ᵥ stokesCoords N v +
            c • (stokesSchurMatrix N *ᵥ stokesCoords N (stokesKernelVec N))) := by
        simp only [map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    _ = stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v) := by
        rw [hkR, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul, hk_v,
          mul_zero, add_zero]

theorem stokesInnerSup_stokesVGProj (N : ℕ) (hN : 2 ≤ N) (v : StokesTilde N) :
    stokesInnerSup N (stokesVGProj N v) = stokesInnerSup N v := by
  rw [stokesVGProj_def, sub_eq_add_neg, ← neg_smul, stokesInnerSup_add_smul_kernel N hN]

/-- Exact identification of `stokesGraphOrthKer N` in coordinates with `Matrix.weightedOrthKer`
for `(stokesBilinMatrix N, stokesGraphGram N)`. -/
theorem stokesCoords_mem_weightedOrthKer_iff (N : ℕ) (hN : 2 ≤ N) {v : StokesTilde N} :
    stokesCoords N v ∈ Matrix.weightedOrthKer (stokesBilinMatrix N) (stokesGraphGram N) ↔
      v ∈ stokesGraphOrthKer N := by
  rw [Matrix.mem_weightedOrthKer_iff, mem_stokesGraphOrthKer_iff]
  refine ⟨fun h ↦ ?_, fun hv u hu ↦ ?_⟩
  · have hdot := h (stokesCoords N (stokesKernelVec N)) (stokesBilinMatrix_mulVec_kernel N)
    rwa [stokesGraphInner_eq_dotProduct] at hdot
  · obtain ⟨c, hc⟩ := (stokesBilinMatrix_mulVec_eq_zero_iff N hN).mp hu
    rw [hc, smul_dotProduct, smul_eq_mul, stokesGraphInner_eq_dotProduct, hv, mul_zero]

/-! ### 2. Printed Discrepancies (`main.tex:1453, 1463`) -/

/-- **Index-count discrepancy (`main.tex:1453`)**: the generalized eigenvalue indexing
`0 ≤ λ₀ ≤ ... ≤ λ_N` prints `N + 1` indices rather than
`dim(Ũ) = 4N(N+1) + 2(N-1)^2 + (N^2 - 1)` (e.g. `29 > 3` at `N = 2`). -/
theorem finrank_stokesTilde_gt_succ (N : ℕ) (hN : 1 ≤ N) :
    N + 1 < Module.finrank ℝ (StokesTilde N) := by
  rw [finrank_stokesTilde N]
  have h1 : 4 * (N + 1) ≤ 4 * N * (N + 1) := by nlinarith
  omega

/-- Exact graph inner product `(e_{s11,(0,1)}, k₀)_graph = -1` for all `2 ≤ N`. -/
theorem stokesGraphInner_s11_01_kernel (N : ℕ) (hN : 2 ≤ N) :
    stokesGraphInner N
      (stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩))))))
      (stokesKernelVec N) = -1 := by
  have : NeZero N := ⟨by omega⟩
  let qS1 : Sigma1Idx N := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let e : StokesTilde N := stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inl (Sum.inl qS1))))
  change stokesGraphInner N e (stokesKernelVec N) = -1
  have he_p : e.p = 0 := by rw [← StokesTilde.toRaw_p]; simp [e]
  have he_s12 : e.s12 = 0 := by rw [← StokesTilde.toRaw_s12]; simp [e]
  have he_s21 : e.s21 = 0 := by rw [← StokesTilde.toRaw_s21]; simp [e]
  have he_s22 : e.s22 = 0 := by rw [← StokesTilde.toRaw_s22]; simp [e]
  have he_u1 : e.u1.toDh = 0 := by rw [← StokesTilde.toRaw_u1]; simp [e]
  have he_u2 : e.u2.toDh = 0 := by rw [← StokesTilde.toRaw_u2]; simp [e]
  have he_s11 : e.s11 = delta N (⟨1, by omega⟩, ⟨1, by omega⟩) := by
    rw [← StokesTilde.toRaw_s11]
    simp only [e, stokesTildeBasis_s11, sigma1Delta_def, qS1]
    congr 1
    ext <;> simp [sigma1ToGrid_def]
  rw [stokesGraphInner_def, stokesL2Inner_stokesKernelVec_left, he_p, l2Inner_zero_left, zero_add]
  simp only [stokesRawL2Inner_def, stokesAdjointOp_s11, stokesAdjointOp_s12, stokesAdjointOp_s21,
    stokesAdjointOp_s22, stokesAdjointOp_u1, stokesAdjointOp_u2, stokesAdjointOp_p,
    StokesTilde.toRaw_s11, StokesTilde.toRaw_s12, StokesTilde.toRaw_s21, StokesTilde.toRaw_s22,
    StokesTilde.toRaw_u1, StokesTilde.toRaw_u2, StokesTilde.toRaw_p, he_s12, he_s21, he_s22,
    he_u1, he_u2, he_p, stokesKernelVec_s11, stokesKernelVec_s12, stokesKernelVec_s21,
    stokesKernelVec_s22, stokesKernelVec_u1, stokesKernelVec_u2, stokesKernelVec_p,
    D0h.toDh_zero, map_zero, add_zero, sub_zero, zero_sub, neg_zero, l2Inner_zero_left,
    l2Inner_zero_right, zero_add]
  rw [he_s11, l2Inner_def]
  let p11 : GridPt N := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let p01 : GridPt N := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hne : p01 ≠ p11 := fun h ↦ by
    have := congrArg (fun r : GridPt N ↦ r.1.1) h
    dsimp [p01, p11] at this; omega
  have hsum : ∑ r : GridPt N,
      nablaXPos N (delta N p11) r * -(nablaXPos N (dpTildeConst N) r) =
      (-(1 / stepSize N)) * nablaXPos N (dpTildeConst N) p01 +
        (1 / stepSize N) * nablaXPos N (dpTildeConst N) p11 := by
    have hrew : ∀ r : GridPt N,
        nablaXPos N (delta N p11) r * -(nablaXPos N (dpTildeConst N) r) =
          (if r = p01 then (-(1 / stepSize N)) * nablaXPos N (dpTildeConst N) r else 0) +
            (if r = p11 then (1 / stepSize N) * nablaXPos N (dpTildeConst N) r else 0) := by
      intro r
      rw [nablaXPos_delta_interior N p11 r (by dsimp [p11]; omega) (by dsimp [p11]; omega)]
      have hp01 : (⟨p11.1.1 - 1, by dsimp [p11]; omega⟩, p11.2) = p01 := by
        ext <;> dsimp [p11, p01]
      rw [hp01]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hne
      · ring
      · ring
      · ring
    simp only [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnx_01 : nablaXPos N (dpTildeConst N) p01 = 1 / stepSize N := by
    have hlt : p01.1.1 < N := by dsimp [p01]; omega
    rw [nablaXPos_apply]
    simp only [hlt, ↓reduceDIte]
    have hbd : isPressureBdry N p01 := by rw [isPressureBdry_iff]; exact Or.inl rfl
    have h11 : (⟨p01.1.1 + 1, by omega⟩, p01.2) = p11 := by ext <;> dsimp [p01, p11]
    have hnot : ¬ isPressureBdry N p11 := by rw [isPressureBdry_iff]; dsimp [p11]; omega
    rw [h11, dpTildeConst_apply, dpTildeConst_apply]
    simp only [hnot, hbd, ↓reduceIte, sub_zero]
  have hnx_11 : nablaXPos N (dpTildeConst N) p11 = 0 := by
    have hlt : p11.1.1 < N := by dsimp [p11]; omega
    rw [nablaXPos_apply]
    simp only [hlt, ↓reduceDIte]
    have hnot1 : ¬ isPressureBdry N p11 := by rw [isPressureBdry_iff]; dsimp [p11]; omega
    have hnot2 : ¬ isPressureBdry N (⟨p11.1.1 + 1, by omega⟩, p11.2) := by
      rw [isPressureBdry_iff]; dsimp [p11]; omega
    rw [dpTildeConst_apply, dpTildeConst_apply]
    simp only [hnot2, hnot1, ↓reduceIte, sub_self, zero_div]
  change stepSize N ^ 2 * ∑ r : GridPt N,
      nablaXPos N (delta N p11) r * -(nablaXPos N (dpTildeConst N) r) = -1
  rw [hsum, hnx_01, hnx_11]
  have hh := stepSize_ne_zero N
  field_simp [hh]
  ring

/-- **Subspace discrepancy (`main.tex:1463`)**: for every `N ≥ 2`, the zero-mean pressure
trial space `U = stokesUSubmodule N` does not equal the `G`-orthogonal complement
`V_G = stokesGraphOrthKer N` (even though both are complements of `span {k₀}` of the same
codimension `1`). -/
theorem stokesUSubmodule_ne_stokesGraphOrthKer (N : ℕ) (hN : 2 ≤ N) :
    stokesUSubmodule N ≠ stokesGraphOrthKer N := by
  intro heq
  let e : StokesTilde N :=
    stokesTildeBasis N (Sum.inl (Sum.inl (Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩)))))
  have he_U : e ∈ stokesUSubmodule N := by
    rw [mem_stokesUSubmodule_iff]
    have hp : e.p = 0 := by rw [← StokesTilde.toRaw_p]; simp [e]
    rw [hp, l2Inner_zero_left]
  rw [heq, mem_stokesGraphOrthKer_iff, stokesGraphInner_s11_01_kernel N hN] at he_U
  norm_num at he_U

/-! ### 3. Reduced Bases and Block Matrices on `U` and `V_G` -/

/-- Index set for `(dim Ũ - 1)`-dimensional subspaces `U` and `V_G`, omitting
`Sum.inr (dpIdx11 N hN)`. -/
@[ext]
structure StokesUIdx (N : ℕ) (hN : 2 ≤ N) : Type where
  /-- Underlying `StokesTildeIdx N` coordinate index. -/
  val : StokesTildeIdx N
  /-- Exclusion of the pressure anchor `(1, 1)`. -/
  ne_dpIdx11 : val ≠ Sum.inr (dpIdx11 N hN)

noncomputable instance instDecidableEqStokesUIdx (N : ℕ) (hN : 2 ≤ N) :
    DecidableEq (StokesUIdx N hN) :=
  fun a b ↦
    let _ : DecidableEq (StokesTildeIdx N) := Classical.decEq (StokesTildeIdx N)
    decidable_of_iff (a.val = b.val) ⟨fun h ↦ StokesUIdx.ext h, congrArg StokesUIdx.val⟩

noncomputable instance instFintypeStokesUIdx (N : ℕ) (hN : 2 ≤ N) :
    Fintype (StokesUIdx N hN) :=
  let _ : DecidableEq (StokesTildeIdx N) := Classical.decEq (StokesTildeIdx N)
  let equiv : StokesUIdx N hN ≃ {i : StokesTildeIdx N // i ≠ Sum.inr (dpIdx11 N hN)} :=
    ⟨fun i ↦ ⟨i.val, i.ne_dpIdx11⟩, fun i ↦ ⟨i.1, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  Fintype.ofEquiv {i : StokesTildeIdx N // i ≠ Sum.inr (dpIdx11 N hN)} equiv.symm

instance instNonemptyStokesUIdx (N : ℕ) (hN : 2 ≤ N) : Nonempty (StokesUIdx N hN) :=
  ⟨⟨Sum.inl (Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))), by simp⟩⟩

theorem card_stokesUIdx (N : ℕ) (hN : 2 ≤ N) :
    Fintype.card (StokesUIdx N hN) = Module.finrank ℝ (StokesTilde N) - 1 := by
  classical
  let equiv : StokesUIdx N hN ≃ {i : StokesTildeIdx N // i ≠ Sum.inr (dpIdx11 N hN)} :=
    ⟨fun i ↦ ⟨i.val, i.ne_dpIdx11⟩, fun i ↦ ⟨i.1, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr equiv]
  have hsub := Fintype.card_subtype_compl (fun i : StokesTildeIdx N ↦ i = Sum.inr (dpIdx11 N hN))
  have hsingle : Fintype.card {i : StokesTildeIdx N // i = Sum.inr (dpIdx11 N hN)} = 1 :=
    Fintype.card_unique
  have hcard : Fintype.card {i : StokesTildeIdx N // i ≠ Sum.inr (dpIdx11 N hN)} =
      Fintype.card {i : StokesTildeIdx N // ¬ i = Sum.inr (dpIdx11 N hN)} := rfl
  rw [hcard, hsub, hsingle, (stokesTildeToFunEquiv N).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

theorem finrank_stokesGraphOrthKer (N : ℕ) (hN : 2 ≤ N) :
    Module.finrank ℝ (stokesGraphOrthKer N) = Fintype.card (StokesUIdx N hN) := by
  let φ : StokesTilde N →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ stokesGraphInner N v (stokesKernelVec N)
      map_add' := fun u v ↦ stokesGraphInner_add_left N u v (stokesKernelVec N)
      map_smul' := fun r u ↦ stokesGraphInner_smul_left N r u (stokesKernelVec N) }
  have hker : stokesGraphOrthKer N = LinearMap.ker φ := by ext v; rfl
  have hkpos := (stokesGraphInner_stokesKernelVec_pos N hN).ne'
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N)) •
        stokesKernelVec N, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hkpos
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, ← hker] at hrk
  rw [card_stokesUIdx N hN]
  omega

private theorem proj_basis_coeff_eq_zero (N : ℕ) (hN : 2 ≤ N) (α c : StokesUIdx N hN → ℝ)
    (hval : ∑ i : StokesUIdx N hN, c i • (stokesTildeBasis N i.val - α i • stokesKernelVec N) = 0)
    (i₀ : StokesUIdx N hN) : c i₀ = 0 := by
  have hsplit : ∑ i : StokesUIdx N hN, c i • stokesTildeBasis N i.val -
      (∑ i : StokesUIdx N hN, c i * α i) • stokesKernelVec N = 0 := by
    rw [Finset.sum_smul]
    simp_rw [mul_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    exact hval
  have hc11 : stokesCoords N (stokesKernelVec N) (Sum.inr (dpIdx11 N hN)) = 1 := by
    rw [stokesCoords_p, stokesKernelVec_p, dpTildeConst_apply]
    simp only [(dpIdx11 N hN).2, ↓reduceIte]
  have hcoord11 := congrArg (fun x : StokesTilde N ↦ stokesCoords N x (Sum.inr (dpIdx11 N hN)))
    hsplit
  simp only [map_sub, map_sum, map_smul, map_zero, Finset.sum_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hc11, mul_one] at hcoord11
  have hzero11 : ∀ i : StokesUIdx N hN,
      c i * stokesCoords N (stokesTildeBasis N i.val) (Sum.inr (dpIdx11 N hN)) = 0 := fun i ↦ by
    rw [stokesCoords_basis_ne N i.ne_dpIdx11, mul_zero]
  simp_rw [hzero11, Finset.sum_const_zero, zero_sub, neg_eq_zero] at hcoord11
  rw [hcoord11, zero_smul, sub_zero] at hsplit
  have hcoord := congrArg (fun x : StokesTilde N ↦ stokesCoords N x i₀.val) hsplit
  simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hcoord
  have hsingle : ∑ i : StokesUIdx N hN, c i * stokesCoords N (stokesTildeBasis N i.val) i₀.val =
      c i₀ := by
    have hterm : ∀ i : StokesUIdx N hN,
        c i * stokesCoords N (stokesTildeBasis N i.val) i₀.val =
          if i = i₀ then c i₀ else 0 := fun i ↦ by
      by_cases hii : i = i₀
      · subst hii; simp only [stokesCoords_basis_self, mul_one, ↓reduceIte]
      · have hne : i.val ≠ i₀.val := fun h ↦ hii (StokesUIdx.ext h)
        simp only [stokesCoords_basis_ne N hne, mul_zero, hii, ↓reduceIte]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rwa [hsingle] at hcoord

private theorem stokesUBasisVec_linearIndependent (N : ℕ) (hN : 2 ≤ N) :
    LinearIndependent ℝ (fun i : StokesUIdx N hN ↦
      (⟨stokesUProj N (stokesTildeBasis N i.val),
        stokesUProj_mem_stokesUSubmodule N hN (stokesTildeBasis N i.val)⟩ :
          stokesUSubmodule N)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hval : ∑ i : StokesUIdx N hN, c i • stokesUProj N (stokesTildeBasis N i.val) = 0 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
      congrArg Subtype.val hc
  simp_rw [stokesUProj_def] at hval
  exact proj_basis_coeff_eq_zero N hN _ c hval

/-- Basis of `stokesUSubmodule N` obtained by `L^2_h`-projecting the `StokesUIdx N hN` delta
vectors. -/
noncomputable def stokesUBasis (N : ℕ) (hN : 2 ≤ N) :
    Module.Basis (StokesUIdx N hN) ℝ (stokesUSubmodule N) :=
  basisOfLinearIndependentOfCardEqFinrank (stokesUBasisVec_linearIndependent N hN) (by
    rw [card_stokesUIdx N hN, finrank_stokesTilde N, finrank_stokesUSubmodule N hN])

theorem stokesUBasis_apply (N : ℕ) (hN : 2 ≤ N) (i : StokesUIdx N hN) :
    (stokesUBasis N hN i).1 = stokesUProj N (stokesTildeBasis N i.val) := by
  dsimp only [stokesUBasis]
  rw [congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i]

private theorem stokesVGBasisVec_linearIndependent (N : ℕ) (hN : 2 ≤ N) :
    LinearIndependent ℝ (fun i : StokesUIdx N hN ↦
      (⟨stokesVGProj N (stokesTildeBasis N i.val),
        stokesVGProj_mem_stokesGraphOrthKer N hN (stokesTildeBasis N i.val)⟩ :
          stokesGraphOrthKer N)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hval : ∑ i : StokesUIdx N hN, c i • stokesVGProj N (stokesTildeBasis N i.val) = 0 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
      congrArg Subtype.val hc
  simp_rw [stokesVGProj_def] at hval
  exact proj_basis_coeff_eq_zero N hN _ c hval

/-- Basis of `stokesGraphOrthKer N` obtained by `G`-projecting the `StokesUIdx N hN` delta
vectors. -/
noncomputable def stokesVGBasis (N : ℕ) (hN : 2 ≤ N) :
    Module.Basis (StokesUIdx N hN) ℝ (stokesGraphOrthKer N) :=
  basisOfLinearIndependentOfCardEqFinrank (stokesVGBasisVec_linearIndependent N hN)
    (finrank_stokesGraphOrthKer N hN).symm

theorem stokesVGBasis_apply (N : ℕ) (hN : 2 ≤ N) (i : StokesUIdx N hN) :
    (stokesVGBasis N hN i).1 = stokesVGProj N (stokesTildeBasis N i.val) := by
  dsimp only [stokesVGBasis]
  rw [congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i]

/-- Reduced `L^2_h` Gram matrix `M_U` on `stokesUSubmodule N`. -/
noncomputable def stokesL2GramU (N : ℕ) (hN : 2 ≤ N) :
    Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ :=
  Matrix.of fun i j ↦ stokesL2Inner N (stokesUBasis N hN j).1 (stokesUBasis N hN i).1

/-- Reduced graph Gram matrix `G_U` on `stokesUSubmodule N`. -/
noncomputable def stokesGraphGramU (N : ℕ) (hN : 2 ≤ N) :
    Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ :=
  Matrix.of fun i j ↦ stokesGraphInner N (stokesUBasis N hN j).1 (stokesUBasis N hN i).1

/-- Reduced bilinear form matrix `B_U` on `stokesUSubmodule N × stokesUSubmodule N`. -/
noncomputable def stokesBilinU (N : ℕ) (hN : 2 ≤ N) :
    Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ :=
  Matrix.of fun i j ↦ stokesBilin N (stokesUBasis N hN j).1 (stokesUBasis N hN i).1

/-- Reduced graph Gram matrix `G_{VG}` on `stokesGraphOrthKer N`. -/
noncomputable def stokesGraphGramVG (N : ℕ) (hN : 2 ≤ N) :
    Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ :=
  Matrix.of fun i j ↦ stokesGraphInner N (stokesVGBasis N hN j).1 (stokesVGBasis N hN i).1

/-- Reduced bilinear form matrix `B_{U,VG}` on `stokesUSubmodule N × stokesGraphOrthKer N`
(`(B_{U,VG})_{i, j} = stokesBilin N (uBasis j) (vgBasis i)`). -/
noncomputable def stokesBilinUVG (N : ℕ) (hN : 2 ≤ N) :
    Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ :=
  Matrix.of fun i j ↦ stokesBilin N (stokesUBasis N hN j).1 (stokesVGBasis N hN i).1

private lemma basis_equivFun_self_dotProduct {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    [Module ℝ E] (b : Module.Basis ι ℝ E) (i : ι) (y : ι → ℝ) :
    b.equivFun (b i) ⬝ᵥ y = y i := by
  classical
  have hsingle : b.equivFun (b i) = Pi.single i 1 := by
    ext j
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, Ne.symm hji]
  rw [hsingle, dotProduct_comm, dotProduct_single, mul_one]

private lemma basis_dotProduct_equivFun_self {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    [Module ℝ E] (b : Module.Basis ι ℝ E) (y : ι → ℝ) (i : ι) :
    y ⬝ᵥ b.equivFun (b i) = y i := by
  rw [dotProduct_comm, basis_equivFun_self_dotProduct]

private lemma dotProduct_stokesCoords_basis' (N : ℕ) (y : StokesTildeIdx N → ℝ)
    (i : StokesTildeIdx N) :
    y ⬝ᵥ stokesCoords N (stokesTildeBasis N i) = y i := by
  rw [stokesCoords_def]
  exact basis_dotProduct_equivFun_self (stokesTildeBasis N) y i

private lemma stokesCoords_basis_dotProduct' (N : ℕ) (i : StokesTildeIdx N)
    (y : StokesTildeIdx N → ℝ) :
    stokesCoords N (stokesTildeBasis N i) ⬝ᵥ y = y i := by
  rw [dotProduct_comm, dotProduct_stokesCoords_basis']

private lemma dotProduct_mulVec_reduced {ι κ : Type*} [Fintype ι] [Fintype κ] (N : ℕ)
    (form : StokesTilde N → StokesTilde N → ℝ)
    (hsumL : ∀ (s : Finset κ) (f : κ → StokesTilde N) (y : StokesTilde N),
      form (∑ j ∈ s, f j) y = ∑ j ∈ s, form (f j) y)
    (hsmulL : ∀ (c : ℝ) (x y : StokesTilde N), form (c • x) y = c * form x y)
    (hsumR : ∀ (x : StokesTilde N) (s : Finset ι) (g : ι → StokesTilde N),
      form x (∑ i ∈ s, g i) = ∑ i ∈ s, form x (g i))
    (hsmulR : ∀ (c : ℝ) (x y : StokesTilde N), form x (c • y) = c * form x y)
    (φ : ι → StokesTilde N) (ψ : κ → StokesTilde N) (x : κ → ℝ) (y : ι → ℝ) :
    y ⬝ᵥ (Matrix.of (fun i j ↦ form (ψ j) (φ i)) *ᵥ x) =
      form (∑ j : κ, x j • ψ j) (∑ i : ι, y i • φ i) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [hsumR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsmulR, hsumL, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmulL]
  ring

private lemma basis_sum_equivFun_coe {N : ℕ} {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (StokesTilde N)) (b : Module.Basis ι ℝ V) (v : V) :
    (∑ i : ι, b.equivFun v i • (b i).1) = v.1 := by
  have h := congrArg Subtype.val (b.sum_equivFun v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h

theorem stokesL2GramU_dotProduct (N : ℕ) (hN : 2 ≤ N) (u₁ u₂ : stokesUSubmodule N) :
    (stokesUBasis N hN).equivFun u₂ ⬝ᵥ
        (stokesL2GramU N hN *ᵥ (stokesUBasis N hN).equivFun u₁) =
      stokesL2Inner N u₁.1 u₂.1 := by
  rw [stokesL2GramU, dotProduct_mulVec_reduced N (stokesL2Inner N) (stokesL2Inner_sum_left N)
    (stokesL2Inner_smul_left N) (stokesL2Inner_sum_right N) (stokesL2Inner_smul_right N),
    basis_sum_equivFun_coe, basis_sum_equivFun_coe]

theorem stokesGraphGramU_dotProduct (N : ℕ) (hN : 2 ≤ N) (u₁ u₂ : stokesUSubmodule N) :
    (stokesUBasis N hN).equivFun u₂ ⬝ᵥ
        (stokesGraphGramU N hN *ᵥ (stokesUBasis N hN).equivFun u₁) =
      stokesGraphInner N u₁.1 u₂.1 := by
  rw [stokesGraphGramU, dotProduct_mulVec_reduced N (stokesGraphInner N)
    (stokesGraphInner_sum_left N) (stokesGraphInner_smul_left N)
    (stokesGraphInner_sum_right N) (stokesGraphInner_smul_right N),
    basis_sum_equivFun_coe, basis_sum_equivFun_coe]

theorem stokesBilinU_dotProduct (N : ℕ) (hN : 2 ≤ N) (u₁ u₂ : stokesUSubmodule N) :
    (stokesUBasis N hN).equivFun u₂ ⬝ᵥ
        (stokesBilinU N hN *ᵥ (stokesUBasis N hN).equivFun u₁) =
      stokesBilin N u₁.1 u₂.1 := by
  rw [stokesBilinU, dotProduct_mulVec_reduced N (stokesBilin N) (stokesBilin_sum_left N)
    (stokesBilin_smul_left N) (stokesBilin_sum_right N) (stokesBilin_smul_right N),
    basis_sum_equivFun_coe, basis_sum_equivFun_coe]

theorem stokesGraphGramVG_dotProduct (N : ℕ) (hN : 2 ≤ N) (v₁ v₂ : stokesGraphOrthKer N) :
    (stokesVGBasis N hN).equivFun v₂ ⬝ᵥ
        (stokesGraphGramVG N hN *ᵥ (stokesVGBasis N hN).equivFun v₁) =
      stokesGraphInner N v₁.1 v₂.1 := by
  rw [stokesGraphGramVG, dotProduct_mulVec_reduced N (stokesGraphInner N)
    (stokesGraphInner_sum_left N) (stokesGraphInner_smul_left N)
    (stokesGraphInner_sum_right N) (stokesGraphInner_smul_right N),
    basis_sum_equivFun_coe, basis_sum_equivFun_coe]

theorem stokesBilinUVG_dotProduct (N : ℕ) (hN : 2 ≤ N) (u : stokesUSubmodule N)
    (v : stokesGraphOrthKer N) :
    (stokesVGBasis N hN).equivFun v ⬝ᵥ
        (stokesBilinUVG N hN *ᵥ (stokesUBasis N hN).equivFun u) =
      stokesBilin N u.1 v.1 := by
  rw [stokesBilinUVG, dotProduct_mulVec_reduced N (stokesBilin N) (stokesBilin_sum_left N)
    (stokesBilin_smul_left N) (stokesBilin_sum_right N) (stokesBilin_smul_right N),
    basis_sum_equivFun_coe, basis_sum_equivFun_coe]

theorem stokesL2GramU_isSymm (N : ℕ) (hN : 2 ≤ N) : (stokesL2GramU N hN).IsSymm := by
  ext i j; simp [stokesL2GramU, stokesL2Inner_comm]

theorem stokesGraphGramU_isSymm (N : ℕ) (hN : 2 ≤ N) : (stokesGraphGramU N hN).IsSymm := by
  ext i j; simp [stokesGraphGramU, stokesGraphInner_comm]

theorem stokesGraphGramVG_isSymm (N : ℕ) (hN : 2 ≤ N) : (stokesGraphGramVG N hN).IsSymm := by
  ext i j; simp [stokesGraphGramVG, stokesGraphInner_comm]

theorem stokesL2GramU_posDef (N : ℕ) (hN : 2 ≤ N) : (stokesL2GramU N hN).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (stokesL2GramU_isSymm N hN)) fun x hx ↦ ?_
  let u : stokesUSubmodule N := (stokesUBasis N hN).equivFun.symm x
  have hux : (stokesUBasis N hN).equivFun u = x :=
    (stokesUBasis N hN).equivFun.apply_symm_apply x
  have hu0 : u.1 ≠ 0 := fun h0 ↦ hx (by
    have hu : u = 0 := Subtype.ext h0
    rw [← hux, hu, map_zero])
  rw [star_trivial, ← hux, stokesL2GramU_dotProduct]
  exact stokesL2Inner_self_pos_of_ne_zero N (by omega) hu0

theorem stokesGraphGramU_posDef (N : ℕ) (hN : 2 ≤ N) : (stokesGraphGramU N hN).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (stokesGraphGramU_isSymm N hN)) fun x hx ↦ ?_
  let u : stokesUSubmodule N := (stokesUBasis N hN).equivFun.symm x
  have hux : (stokesUBasis N hN).equivFun u = x :=
    (stokesUBasis N hN).equivFun.apply_symm_apply x
  have hu0 : u.1 ≠ 0 := fun h0 ↦ hx (by
    have hu : u = 0 := Subtype.ext h0
    rw [← hux, hu, map_zero])
  rw [star_trivial, ← hux, stokesGraphGramU_dotProduct]
  exact stokesGraphInner_self_pos_of_ne_zero N (by omega) hu0

theorem stokesGraphGramVG_posDef (N : ℕ) (hN : 2 ≤ N) : (stokesGraphGramVG N hN).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (stokesGraphGramVG_isSymm N hN)) fun x hx ↦ ?_
  let v : stokesGraphOrthKer N := (stokesVGBasis N hN).equivFun.symm x
  have hvx : (stokesVGBasis N hN).equivFun v = x :=
    (stokesVGBasis N hN).equivFun.apply_symm_apply x
  have hv0 : v.1 ≠ 0 := fun h0 ↦ hx (by
    have hv : v = 0 := Subtype.ext h0
    rw [← hvx, hv, map_zero])
  rw [star_trivial, ← hvx, stokesGraphGramVG_dotProduct]
  exact stokesGraphInner_self_pos_of_ne_zero N (by omega) hv0

theorem stokesBilinU_hasFullRowRank (N : ℕ) (hN : 2 ≤ N) :
    (stokesBilinU N hN).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro y₁ y₂ hy
  rw [← sub_eq_zero]
  set y : StokesUIdx N hN → ℝ := y₁ - y₂
  have hy0 : (stokesBilinU N hN)ᵀ *ᵥ y = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
  let v : stokesUSubmodule N := (stokesUBasis N hN).equivFun.symm y
  have hvy : (stokesUBasis N hN).equivFun v = y :=
    (stokesUBasis N hN).equivFun.apply_symm_apply y
  have hv_all : ∀ w : StokesTilde N, stokesBilin N w v.1 = 0 := fun w ↦ by
    let wU : stokesUSubmodule N :=
      ⟨stokesUProj N w, stokesUProj_mem_stokesUSubmodule N hN w⟩
    have hwU : stokesBilin N wU.1 v.1 = 0 := by
      rw [← stokesBilinU_dotProduct N hN wU v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hvy, hy0, zero_dotProduct]
    conv_lhs => rw [stokes_eq_stokesUProj_add_smul_kernel N w]
    rw [stokesBilin_add_left, stokesBilin_smul_left, stokesBilin_stokesKernelVec_left,
      mul_zero, add_zero]
    exact hwU
  obtain ⟨c, hc⟩ := eq_smul_stokesKernelVec_of_forall_stokesBilin_right N hN hv_all
  have hv_ker : stokesL2Inner N v.1 (stokesKernelVec N) = 0 :=
    (mem_stokesUSubmodule_iff_stokesL2Inner_kernel N).mp v.2
  rw [hc, stokesL2Inner_smul_left, mul_eq_zero] at hv_ker
  have hc0 : c = 0 := hv_ker.resolve_right (stokesL2Inner_stokesKernelVec_pos N hN).ne'
  have hv0 : v = 0 := Subtype.ext (by rw [hc, hc0, zero_smul, ZeroMemClass.coe_zero])
  rw [← hvy, hv0, map_zero]

theorem stokesBilinUVG_hasFullRowRank (N : ℕ) (hN : 2 ≤ N) :
    (stokesBilinUVG N hN).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro y₁ y₂ hy
  rw [← sub_eq_zero]
  set y : StokesUIdx N hN → ℝ := y₁ - y₂
  have hy0 : (stokesBilinUVG N hN)ᵀ *ᵥ y = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
  let v : stokesGraphOrthKer N := (stokesVGBasis N hN).equivFun.symm y
  have hvy : (stokesVGBasis N hN).equivFun v = y :=
    (stokesVGBasis N hN).equivFun.apply_symm_apply y
  have hv_all : ∀ w : StokesTilde N, stokesBilin N w v.1 = 0 := fun w ↦ by
    let wU : stokesUSubmodule N :=
      ⟨stokesUProj N w, stokesUProj_mem_stokesUSubmodule N hN w⟩
    have hwU : stokesBilin N wU.1 v.1 = 0 := by
      rw [← stokesBilinUVG_dotProduct N hN wU v, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hvy, hy0, zero_dotProduct]
    conv_lhs => rw [stokes_eq_stokesUProj_add_smul_kernel N w]
    rw [stokesBilin_add_left, stokesBilin_smul_left, stokesBilin_stokesKernelVec_left,
      mul_zero, add_zero]
    exact hwU
  obtain ⟨c, hc⟩ := eq_smul_stokesKernelVec_of_forall_stokesBilin_right N hN hv_all
  have hv_ker : stokesGraphInner N v.1 (stokesKernelVec N) = 0 :=
    (mem_stokesGraphOrthKer_iff N).mp v.2
  rw [hc, stokesGraphInner_smul_left, mul_eq_zero] at hv_ker
  have hc0 : c = 0 := hv_ker.resolve_right (stokesGraphInner_stokesKernelVec_pos N hN).ne'
  have hv0 : v = 0 := Subtype.ext (by rw [hc, hc0, zero_smul, ZeroMemClass.coe_zero])
  rw [← hvy, hv0, map_zero]

private lemma hasFullRowRank_transpose_of_square {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} (hA : A.HasFullRowRank) : Aᵀ.HasFullRowRank := by
  classical
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec] at hA
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, Matrix.transpose_transpose]
  change Function.Surjective A.mulVecLin at hA
  change Function.Injective A.mulVecLin
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl] at hA
  exact hA

theorem stokesBilinU_transpose_hasFullRowRank (N : ℕ) (hN : 2 ≤ N) :
    (stokesBilinU N hN)ᵀ.HasFullRowRank :=
  hasFullRowRank_transpose_of_square (stokesBilinU_hasFullRowRank N hN)

theorem stokesBilinUVG_transpose_hasFullRowRank (N : ℕ) (hN : 2 ≤ N) :
    (stokesBilinUVG N hN)ᵀ.HasFullRowRank :=
  hasFullRowRank_transpose_of_square (stokesBilinUVG_hasFullRowRank N hN)

private lemma stokesBilin_reduced_schur_dotProduct (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)]
    (V : Submodule ℝ (StokesTilde N)) (bV : Module.Basis (StokesUIdx N hN) ℝ V)
    (Bred : Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ)
    (hBred : ∀ (u : stokesUSubmodule N) (v : V),
      bV.equivFun v ⬝ᵥ (Bred *ᵥ (stokesUBasis N hN).equivFun u) = stokesBilin N u.1 v.1)
    (v₁ v₂ : V) :
    bV.equivFun v₁ ⬝ᵥ ((Bred * (stokesL2GramU N hN)⁻¹ * Bredᵀ) *ᵥ bV.equivFun v₂) =
      stokesCoords N v₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v₂.1) := by
  have h1 : 1 ≤ N := by omega
  let wCoords : StokesTildeIdx N → ℝ :=
    (stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v₂.1)
  let w : StokesTilde N := (stokesCoords N).symm wCoords
  have hwc : stokesCoords N w = wCoords := (stokesCoords N).apply_symm_apply wCoords
  have hMw : stokesL2Gram N *ᵥ wCoords = (stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v₂.1 := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (stokesL2Gram_posDef N h1).isUnit
    dsimp only [wCoords]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hbil_w : ∀ u : StokesTilde N, stokesBilin N u v₂.1 = stokesL2Inner N w u := fun u ↦ by
    rw [← stokesBilin_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← hMw, ← hwc, dotProduct_comm, stokesL2Inner_eq_dotProduct]
  have hw_mem : w ∈ stokesUSubmodule N := by
    rw [mem_stokesUSubmodule_iff_stokesL2Inner_kernel, ← hbil_w, stokesBilin_stokesKernelVec_left]
  let wU : stokesUSubmodule N := ⟨w, hw_mem⟩
  let y : StokesUIdx N hN → ℝ := (stokesUBasis N hN).equivFun wU
  have hMy : stokesL2GramU N hN *ᵥ y = Bredᵀ *ᵥ bV.equivFun v₂ := by
    ext j
    have hL : (stokesL2GramU N hN *ᵥ y) j = stokesL2Inner N w (stokesUBasis N hN j).1 := by
      have hj := stokesL2GramU_dotProduct N hN wU (stokesUBasis N hN j)
      simpa only [y, basis_equivFun_self_dotProduct] using hj
    have hR : (Bredᵀ *ᵥ bV.equivFun v₂) j = stokesBilin N (stokesUBasis N hN j).1 v₂.1 := by
      have hj := hBred (stokesUBasis N hN j) v₂
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hj
      simpa only [basis_dotProduct_equivFun_self] using hj
    rw [hL, hR, hbil_w]
  have hy_inv : y = (stokesL2GramU N hN)⁻¹ *ᵥ (Bredᵀ *ᵥ bV.equivFun v₂) := by
    have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (stokesL2GramU_posDef N hN).isUnit
    rw [← hMy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hlhs : bV.equivFun v₁ ⬝ᵥ ((Bred * (stokesL2GramU N hN)⁻¹ * Bredᵀ) *ᵥ bV.equivFun v₂) =
      stokesBilin N w v₁.1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hy_inv]
    exact hBred wU v₁
  have hrhs : stokesCoords N v₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v₂.1) =
      stokesBilin N w v₁.1 := by
    have hw_def : (stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ stokesCoords N v₂.1) =
        wCoords := rfl
    rw [stokesSchurMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw_def, ← hwc,
      stokesBilin_eq_dotProduct]
  rw [hlhs, hrhs]

/-- Exact identification of the reduced Schur form `B_{U,VG} M_U⁻¹ B_{U,VG}ᵀ` with
`stokesSchurMatrix N` on `stokesGraphOrthKer N`. -/
theorem stokesBilinUVG_mul_inv_mul_transpose_dotProduct (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (v₁ v₂ : stokesGraphOrthKer N) :
    (stokesVGBasis N hN).equivFun v₁ ⬝ᵥ
        (((stokesBilinUVG N hN) * (stokesL2GramU N hN)⁻¹ * (stokesBilinUVG N hN)ᵀ) *ᵥ
          (stokesVGBasis N hN).equivFun v₂) =
      stokesCoords N v₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v₂.1) :=
  stokesBilin_reduced_schur_dotProduct N hN (stokesGraphOrthKer N) (stokesVGBasis N hN)
    (stokesBilinUVG N hN) (stokesBilinUVG_dotProduct N hN) v₁ v₂

/-- Exact identification of the reduced Schur form `B_U M_U⁻¹ B_Uᵀ` with
`stokesSchurMatrix N` on `stokesUSubmodule N`. -/
theorem stokesBilinU_mul_inv_mul_transpose_dotProduct (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] (u₁ u₂ : stokesUSubmodule N) :
    (stokesUBasis N hN).equivFun u₁ ⬝ᵥ
        (((stokesBilinU N hN) * (stokesL2GramU N hN)⁻¹ * (stokesBilinU N hN)ᵀ) *ᵥ
          (stokesUBasis N hN).equivFun u₂) =
      stokesCoords N u₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N u₂.1) :=
  stokesBilin_reduced_schur_dotProduct N hN (stokesUSubmodule N) (stokesUBasis N hN)
    (stokesBilinU N hN) (stokesBilinU_dotProduct N hN) u₁ u₂

/-! ### 4. Generalized Eigenproblem, Malkus Characterization, and `U` vs `V_G` Inf–Sup Constants -/

/-- Exact 1-dimensional zero eigenspace of the generalized eigenproblem `R v = 0 • G v`
(`λ₀ = 0` spans `ker B = span {k₀}`, `main.tex:1460–1461`). -/
theorem stokesZeroEig_iff (N : ℕ) (hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)]
    (x : StokesTildeIdx N → ℝ) :
    stokesSchurMatrix N *ᵥ x = (0 : ℝ) • (stokesGraphGram N *ᵥ x) ↔
      ∃ c : ℝ, x = c • stokesCoords N (stokesKernelVec N) := by
  have h1 : 1 ≤ N := by omega
  rw [zero_smul, ← stokesBilinMatrix_transpose_mulVec_eq_zero_iff N hN]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hquad : ((stokesBilinMatrix N)ᵀ *ᵥ x) ⬝ᵥ
        ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ x)) = 0 := by
      have hq : x ⬝ᵥ (stokesSchurMatrix N *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      rw [stokesSchurMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hq
      exact hq
    by_contra hne
    have hpos : 0 < ((stokesBilinMatrix N)ᵀ *ᵥ x) ⬝ᵥ
        ((stokesL2Gram N)⁻¹ *ᵥ ((stokesBilinMatrix N)ᵀ *ᵥ x)) := by
      simpa only [star_trivial] using (stokesL2Gram_posDef N h1).inv.dotProduct_mulVec_pos hne
    linarith
  · rw [stokesSchurMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Every generalized eigenvector `v` of `R v = ν G v` with strictly positive eigenvalue `ν > 0`
automatically lies in `V_G = stokesGraphOrthKer N` (`main.tex:1462`). -/
theorem mem_stokesGraphOrthKer_of_genEig (N : ℕ) (_hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)]
    {ν : ℝ} (hν : 0 < ν) {v : StokesTilde N}
    (heig : stokesSchurMatrix N *ᵥ stokesCoords N v =
      ν • (stokesGraphGram N *ᵥ stokesCoords N v)) :
    v ∈ stokesGraphOrthKer N := by
  rw [mem_stokesGraphOrthKer_iff, ← stokesGraphInner_eq_dotProduct]
  have hL : stokesCoords N (stokesKernelVec N) ⬝ᵥ
      (stokesSchurMatrix N *ᵥ stokesCoords N v) = 0 := by
    rw [stokesSchurMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      stokesBilinMatrix_transpose_mulVec_kernel, zero_dotProduct]
  have hdot := congrArg (stokesCoords N (stokesKernelVec N) ⬝ᵥ ·) heig
  rw [hL, dotProduct_smul, smul_eq_mul, eq_comm, mul_eq_zero] at hdot
  exact hdot.resolve_left hν.ne'

/-- Set of strictly positive generalized eigenvalues `ν > 0` of `R v = ν G v` on `StokesTilde N`
(`main.tex:1446–1453`). -/
def stokesGenEigSet (N : ℕ) [DecidableEq (StokesTildeIdx N)] : Set ℝ :=
  {ν : ℝ | 0 < ν ∧ ∃ v : StokesTilde N, v ≠ 0 ∧
    stokesSchurMatrix N *ᵥ stokesCoords N v = ν • (stokesGraphGram N *ᵥ stokesCoords N v)}

/-- Set of generalized Rayleigh quotients `(vᵀ R v) / (vᵀ G v)` over `V_G \ {0}`
(`main.tex:1438, 1468`). -/
def stokesVGRayleighSet (N : ℕ) [DecidableEq (StokesTildeIdx N)] : Set ℝ :=
  {r : ℝ | ∃ v ∈ stokesGraphOrthKer N, v ≠ 0 ∧
    r = (stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v)) /
      (stokesCoords N v ⬝ᵥ (stokesGraphGram N *ᵥ stokesCoords N v))}

private lemma stokesGenEigSet_eq_malkus (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] :
    stokesGenEigSet N =
      Matrix.genInfSupEigSet (stokesBilinUVG N hN)ᵀ (stokesGraphGramVG N hN)
        (stokesL2GramU N hN) := by
  ext ν
  simp only [stokesGenEigSet, Set.mem_ofPred_eq, Matrix.mem_genInfSupEigSet_iff,
    Matrix.transpose_transpose]
  refine and_congr_right fun hν ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv_ne, heig⟩
    have hv_VG := mem_stokesGraphOrthKer_of_genEig N hN hν heig
    let vsub : stokesGraphOrthKer N := ⟨v, hv_VG⟩
    let x := (stokesVGBasis N hN).equivFun vsub
    have hx_ne : x ≠ 0 := fun h0 ↦
      hv_ne (congrArg Subtype.val
        ((stokesVGBasis N hN).equivFun.injective (h0.trans (map_zero _).symm)))
    refine ⟨x, hx_ne, ?_⟩
    ext i
    have hlhs : ((stokesBilinUVG N hN * (stokesL2GramU N hN)⁻¹ *
        (stokesBilinUVG N hN)ᵀ) *ᵥ x) i =
        stokesCoords N (stokesVGBasis N hN i).1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v) := by
      have hd := stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN (stokesVGBasis N hN i) vsub
      simpa only [x, basis_equivFun_self_dotProduct] using hd
    have hrhs : (ν • (stokesGraphGramVG N hN *ᵥ x)) i =
        stokesCoords N (stokesVGBasis N hN i).1 ⬝ᵥ
          (ν • (stokesGraphGram N *ᵥ stokesCoords N v)) := by
      have hd := stokesGraphGramVG_dotProduct N hN vsub (stokesVGBasis N hN i)
      simp only [basis_equivFun_self_dotProduct] at hd
      rw [Pi.smul_apply, smul_eq_mul, hd, dotProduct_smul, smul_eq_mul,
        stokesGraphInner_eq_dotProduct]
    rw [hlhs, hrhs, heig]
  · rintro ⟨x, hx_ne, heig⟩
    let vsub : stokesGraphOrthKer N := (stokesVGBasis N hN).equivFun.symm x
    have hvx : (stokesVGBasis N hN).equivFun vsub = x :=
      (stokesVGBasis N hN).equivFun.apply_symm_apply x
    have hv_ne : vsub.1 ≠ 0 := fun h0 ↦ hx_ne (by
      have hv0 : vsub = 0 := Subtype.ext h0
      rw [← hvx, hv0, map_zero])
    refine ⟨vsub.1, hv_ne, ?_⟩
    have hdiff : stokesSchurMatrix N *ᵥ stokesCoords N vsub.1 -
        ν • (stokesGraphGram N *ᵥ stokesCoords N vsub.1) = 0 := by
      let d := stokesSchurMatrix N *ᵥ stokesCoords N vsub.1 -
        ν • (stokesGraphGram N *ᵥ stokesCoords N vsub.1)
      change d = 0
      have hd_k : stokesCoords N (stokesKernelVec N) ⬝ᵥ d = 0 := by
        have hkR : stokesCoords N (stokesKernelVec N) ⬝ᵥ
            (stokesSchurMatrix N *ᵥ stokesCoords N vsub.1) = 0 := by
          rw [stokesSchurMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            stokesBilinMatrix_transpose_mulVec_kernel, zero_dotProduct]
        have hkG : stokesCoords N (stokesKernelVec N) ⬝ᵥ
            (stokesGraphGram N *ᵥ stokesCoords N vsub.1) = 0 := by
          rw [stokesGraphInner_eq_dotProduct]
          exact (mem_stokesGraphOrthKer_iff N).mp vsub.2
        rw [dotProduct_sub, hkR, dotProduct_smul, smul_eq_mul, hkG, mul_zero, sub_zero]
      have hd_vg : ∀ i : StokesUIdx N hN,
          stokesCoords N (stokesVGBasis N hN i).1 ⬝ᵥ d = 0 := fun i ↦ by
        have hd1 := stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN
          (stokesVGBasis N hN i) vsub
        have hd2 := stokesGraphGramVG_dotProduct N hN vsub (stokesVGBasis N hN i)
        simp only [basis_equivFun_self_dotProduct, hvx] at hd1 hd2
        have hei := congrFun heig i
        rw [Pi.smul_apply, smul_eq_mul] at hei
        rw [dotProduct_sub, ← hd1, hei, hd2, dotProduct_smul, smul_eq_mul,
          stokesGraphInner_eq_dotProduct, sub_self]
      have hd_ne : ∀ i : StokesTildeIdx N, i ≠ Sum.inr (dpIdx11 N hN) → d i = 0 := fun i hi ↦ by
        have hvg := hd_vg ⟨i, hi⟩
        rw [stokesVGBasis_apply, stokesVGProj_def, map_sub, map_smul, sub_dotProduct,
          smul_dotProduct, smul_eq_mul, hd_k, mul_zero, sub_zero,
          stokesCoords_basis_dotProduct'] at hvg
        exact hvg
      ext j
      by_cases hj : j = Sum.inr (dpIdx11 N hN)
      · subst hj
        let k : StokesTildeIdx N := Sum.inr (dpIdx11 N hN)
        have hk1 : stokesCoords N (stokesKernelVec N) k = 1 := by
          rw [stokesCoords_p, stokesKernelVec_p, dpTildeConst_apply]
          simp only [(dpIdx11 N hN).2, ↓reduceIte]
        have hsum : stokesCoords N (stokesKernelVec N) ⬝ᵥ d =
            stokesCoords N (stokesKernelVec N) k * d k +
              ∑ i ∈ Finset.univ.erase k, stokesCoords N (stokesKernelVec N) i * d i := by
          rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have herase : ∑ i ∈ Finset.univ.erase k,
            stokesCoords N (stokesKernelVec N) i * d i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hd_ne i (Finset.ne_of_mem_erase hi), mul_zero]
        rw [hd_k, herase, add_zero, hk1, one_mul] at hsum
        exact hsum.symm
      · exact hd_ne j hj
    exact sub_eq_zero.mp hdiff

private lemma stokesVGRayleighSet_eq_malkus (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] :
    stokesVGRayleighSet N =
      Matrix.genInfSupRayleighSet (stokesBilinUVG N hN)ᵀ (stokesGraphGramVG N hN)
        (stokesL2GramU N hN) := by
  have hBfullT := stokesBilinUVG_transpose_hasFullRowRank N hN
  have hBker : ∀ u : StokesUIdx N hN → ℝ, (stokesBilinUVG N hN)ᵀ *ᵥ u = 0 → u = 0 := fun u hu ↦
    (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp
      (stokesBilinUVG_hasFullRowRank N hN)) (hu.trans (Matrix.mulVec_zero _).symm)
  ext r
  simp only [stokesVGRayleighSet, Set.mem_ofPred_eq, Matrix.mem_genInfSupRayleighSet_iff,
    Matrix.transpose_transpose]
  constructor
  · rintro ⟨v, hv_VG, hv_ne, rfl⟩
    let vsub : stokesGraphOrthKer N := ⟨v, hv_VG⟩
    let x := (stokesVGBasis N hN).equivFun vsub
    have hx_ne : x ≠ 0 := fun h0 ↦
      hv_ne (congrArg Subtype.val
        ((stokesVGBasis N hN).equivFun.injective (h0.trans (map_zero _).symm)))
    refine ⟨x, ?_, hx_ne, ?_⟩
    · rw [Matrix.mem_weightedOrthKer_iff]
      intro u hu
      rw [hBker u hu, zero_dotProduct]
    · rw [stokesGraphInner_eq_dotProduct, ← stokesGraphGramVG_dotProduct N hN vsub vsub,
        ← stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN vsub vsub]
  · rintro ⟨x, _, hx_ne, rfl⟩
    let vsub : stokesGraphOrthKer N := (stokesVGBasis N hN).equivFun.symm x
    have hvx : (stokesVGBasis N hN).equivFun vsub = x :=
      (stokesVGBasis N hN).equivFun.apply_symm_apply x
    have hv_ne : vsub.1 ≠ 0 := fun h0 ↦ hx_ne (by
      have hv0 : vsub = 0 := Subtype.ext h0
      rw [← hvx, hv0, map_zero])
    refine ⟨vsub.1, vsub.2, hv_ne, ?_⟩
    rw [← hvx, stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN vsub vsub,
      stokesGraphGramVG_dotProduct N hN vsub vsub, stokesGraphInner_eq_dotProduct]

private lemma reduced_infSup_mul_graphNorm_le (N : ℕ) (hN : 2 ≤ N)
    (V : Submodule ℝ (StokesTilde N)) (bV : Module.Basis (StokesUIdx N hN) ℝ V)
    (Gred Bred : Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ)
    (hGpos : Gred.PosDef)
    (hGdot : ∀ v₁ v₂ : V, bV.equivFun v₂ ⬝ᵥ (Gred *ᵥ bV.equivFun v₁) = stokesGraphInner N v₁.1 v₂.1)
    (hBfull : Bred.HasFullRowRank)
    (hSchur : ∀ [DecidableEq (StokesTildeIdx N)] (v₁ v₂ : V),
      bV.equivFun v₁ ⬝ᵥ ((Bred * (stokesL2GramU N hN)⁻¹ * Bredᵀ) *ᵥ bV.equivFun v₂) =
        stokesCoords N v₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v₂.1))
    {v : StokesTilde N} (hv : v ∈ V) :
    Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) * stokesGraphNorm N v ≤
      stokesInnerSup N v := by
  classical
  have hBfullT := hasFullRowRank_transpose_of_square hBfull
  have hker : ∀ u : StokesUIdx N hN → ℝ, Bredᵀ *ᵥ u = 0 → u = 0 := fun u hu ↦
    (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp hBfull)
      (hu.trans (Matrix.mulVec_zero _).symm)
  let vsub : V := ⟨v, hv⟩
  let x := bV.equivFun vsub
  have hx_orth : x ∈ Matrix.weightedOrthKer Bredᵀ Gred := by
    rw [Matrix.mem_weightedOrthKer_iff]
    intro u hu
    rw [hker u hu, zero_dotProduct]
  have hcoerc := Matrix.algInfSup_sq_mul_le_of_mem_weightedOrthKer hBfullT hGpos
    (stokesL2GramU_posDef N hN) hx_orth
  rw [Matrix.transpose_transpose, hGdot vsub vsub, hSchur vsub vsub] at hcoerc
  have hschur_sq : stokesCoords N v ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v) =
      stokesInnerSup N v ^ 2 := by
    rw [(stokesInnerSup_eq_sqrt_schur N hN v).1, Real.sq_sqrt]
    simpa only [star_trivial] using
      (stokesSchurMatrix_posSemidef N (by omega)).dotProduct_mulVec_nonneg (stokesCoords N v)
  have halpha_nn : 0 ≤ Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) :=
    (Matrix.algInfSup_pos hBfullT hGpos (stokesL2GramU_posDef N hN)).le
  have hsup_nn : 0 ≤ stokesInnerSup N v := by
    rw [(stokesInnerSup_eq_sqrt_schur N hN v).1]; exact Real.sqrt_nonneg _
  rw [hschur_sq, show stokesGraphInner N v v = stokesGraphNorm N v ^ 2 by
    rw [stokesGraphNorm_def, Real.sq_sqrt (stokesGraphInner_self_nonneg N v)]] at hcoerc
  nlinarith

private lemma reduced_exists_attains_infSup (N : ℕ) (hN : 2 ≤ N)
    (V : Submodule ℝ (StokesTilde N)) (bV : Module.Basis (StokesUIdx N hN) ℝ V)
    (Gred Bred : Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ)
    (hGpos : Gred.PosDef)
    (hGdot : ∀ v₁ v₂ : V, bV.equivFun v₂ ⬝ᵥ (Gred *ᵥ bV.equivFun v₁) = stokesGraphInner N v₁.1 v₂.1)
    (hBfull : Bred.HasFullRowRank)
    (hSchur : ∀ [DecidableEq (StokesTildeIdx N)] (v₁ v₂ : V),
      bV.equivFun v₁ ⬝ᵥ ((Bred * (stokesL2GramU N hN)⁻¹ * Bredᵀ) *ᵥ bV.equivFun v₂) =
        stokesCoords N v₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v₂.1)) :
    ∃ v ∈ V, v ≠ 0 ∧
      stokesInnerSup N v / stokesGraphNorm N v =
        Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) := by
  classical
  have hBfullT := hasFullRowRank_transpose_of_square hBfull
  have hpos := Matrix.algInfSup_pos hBfullT hGpos (stokesL2GramU_posDef N hN)
  have hmem := Matrix.algInfSup_sq_mem_genInfSupRayleighSet hBfullT hGpos
    (stokesL2GramU_posDef N hN)
  rw [Matrix.mem_genInfSupRayleighSet_iff] at hmem
  obtain ⟨x, _, hx_ne, hray⟩ := hmem
  rw [Matrix.transpose_transpose] at hray
  let vsub : V := bV.equivFun.symm x
  have hvx : bV.equivFun vsub = x := bV.equivFun.apply_symm_apply x
  have hv_ne : vsub.1 ≠ 0 := fun h0 ↦ hx_ne (by
    have hv0 : vsub = 0 := Subtype.ext h0
    rw [← hvx, hv0, map_zero])
  have hv_gn : 0 < stokesGraphNorm N vsub.1 := stokesGraphNorm_pos_of_ne_zero' N (by omega) hv_ne
  have hv_sup_nn : 0 ≤ stokesInnerSup N vsub.1 := by
    rw [(stokesInnerSup_eq_sqrt_schur N hN vsub.1).1]; exact Real.sqrt_nonneg _
  rw [← hvx, hGdot vsub vsub, hSchur vsub vsub] at hray
  have hschur_sq : stokesCoords N vsub.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N vsub.1) =
      stokesInnerSup N vsub.1 ^ 2 := by
    rw [(stokesInnerSup_eq_sqrt_schur N hN vsub.1).1, Real.sq_sqrt]
    simpa only [star_trivial] using
      (stokesSchurMatrix_posSemidef N (by omega)).dotProduct_mulVec_nonneg (stokesCoords N vsub.1)
  have hsq : stokesInnerSup N vsub.1 ^ 2 / stokesGraphNorm N vsub.1 ^ 2 =
      Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) ^ 2 := by
    rw [hschur_sq, show stokesGraphInner N vsub.1 vsub.1 = stokesGraphNorm N vsub.1 ^ 2 by
      rw [stokesGraphNorm_def, Real.sq_sqrt (stokesGraphInner_self_nonneg N vsub.1)]] at hray
    exact hray.symm
  have heq : stokesInnerSup N vsub.1 / stokesGraphNorm N vsub.1 =
      Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) := by
    have hq_nn : 0 ≤ stokesInnerSup N vsub.1 / stokesGraphNorm N vsub.1 :=
      div_nonneg hv_sup_nn hv_gn.le
    rw [← div_pow] at hsq
    nlinarith
  exact ⟨vsub.1, vsub.2, hv_ne, heq⟩

private lemma reduced_infSup_eq_sInf (N : ℕ) (hN : 2 ≤ N)
    (V : Submodule ℝ (StokesTilde N)) (bV : Module.Basis (StokesUIdx N hN) ℝ V)
    (Gred Bred : Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ)
    (hGpos : Gred.PosDef)
    (hGdot : ∀ v₁ v₂ : V, bV.equivFun v₂ ⬝ᵥ (Gred *ᵥ bV.equivFun v₁) = stokesGraphInner N v₁.1 v₂.1)
    (hBfull : Bred.HasFullRowRank)
    (hSchur : ∀ [DecidableEq (StokesTildeIdx N)] (v₁ v₂ : V),
      bV.equivFun v₁ ⬝ᵥ ((Bred * (stokesL2GramU N hN)⁻¹ * Bredᵀ) *ᵥ bV.equivFun v₂) =
        stokesCoords N v₁.1 ⬝ᵥ (stokesSchurMatrix N *ᵥ stokesCoords N v₂.1)) :
    Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) =
      sInf {r : ℝ | ∃ v ∈ V, v ≠ 0 ∧ r = stokesInnerSup N v / stokesGraphNorm N v} := by
  let α := Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN)
  have hlb : ∀ r ∈ {r : ℝ | ∃ v ∈ V, v ≠ 0 ∧
      r = stokesInnerSup N v / stokesGraphNorm N v}, α ≤ r := by
    rintro _ ⟨v, hv, hv_ne, rfl⟩
    exact (le_div_iff₀ (stokesGraphNorm_pos_of_ne_zero' N (by omega) hv_ne)).mpr
      (reduced_infSup_mul_graphNorm_le N hN V bV Gred Bred hGpos hGdot hBfull hSchur hv)
  obtain ⟨v₀, hv₀, hv₀_ne, hv₀_eq⟩ :=
    reduced_exists_attains_infSup N hN V bV Gred Bred hGpos hGdot hBfull hSchur
  exact le_antisymm
    (le_csInf ⟨_, v₀, hv₀, hv₀_ne, rfl⟩ hlb)
    (csInf_le ⟨α, hlb⟩ ⟨v₀, hv₀, hv₀_ne, hv₀_eq.symm⟩)

private lemma reduced_exists_mul_le_stokesBilin_of_mem_U (N : ℕ) (hN : 2 ≤ N)
    (V : Submodule ℝ (StokesTilde N)) (bV : Module.Basis (StokesUIdx N hN) ℝ V)
    (Gred Bred : Matrix (StokesUIdx N hN) (StokesUIdx N hN) ℝ)
    (hGpos : Gred.PosDef)
    (hGdot : ∀ v₁ v₂ : V, bV.equivFun v₂ ⬝ᵥ (Gred *ᵥ bV.equivFun v₁) = stokesGraphInner N v₁.1 v₂.1)
    (hBfull : Bred.HasFullRowRank)
    (hBdot : ∀ (u : stokesUSubmodule N) (v : V),
      bV.equivFun v ⬝ᵥ (Bred *ᵥ (stokesUBasis N hN).equivFun u) = stokesBilin N u.1 v.1)
    {u : StokesTilde N} (hu : u ∈ stokesUSubmodule N) :
    ∃ v ∈ V, v ≠ 0 ∧
      Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) *
          stokesL2Norm N u * stokesGraphNorm N v ≤
        stokesBilin N u v := by
  have hBfullT := hasFullRowRank_transpose_of_square hBfull
  let idx0 : StokesUIdx N hN := Classical.arbitrary (StokesUIdx N hN)
  have hinner_val : ∀ μ : {μ : StokesUIdx N hN → ℝ // μ ≠ 0},
      let v := bV.equivFun.symm (Gred⁻¹ *ᵥ (Bred *ᵥ μ.1))
      v.1 ≠ 0 ∧
        sSup (Set.range fun w : {w : StokesUIdx N hN → ℝ // w ≠ 0} ↦
            (w.1 ⬝ᵥ ((Bredᵀ)ᵀ *ᵥ μ.1)) /
              (Real.sqrt (w.1 ⬝ᵥ (Gred *ᵥ w.1)) *
                Real.sqrt (μ.1 ⬝ᵥ (stokesL2GramU N hN *ᵥ μ.1)))) =
          stokesGraphNorm N v.1 /
            stokesL2Norm N ((stokesUBasis N hN).equivFun.symm μ.1).1 := by
    intro ⟨μ, hμ_ne⟩
    dsimp only
    let uSub := (stokesUBasis N hN).equivFun.symm μ
    have hu_eq : (stokesUBasis N hN).equivFun uSub = μ :=
      (stokesUBasis N hN).equivFun.apply_symm_apply μ
    have hu_ne : uSub.1 ≠ 0 := fun h0 ↦ hμ_ne (by
      have hz : uSub = 0 := Subtype.ext h0
      rw [← hu_eq, hz, map_zero])
    have hu_norm_pos : 0 < stokesL2Norm N uSub.1 := stokesL2Norm_pos_of_ne_zero' N (by omega) hu_ne
    have hBμ_ne : Bred *ᵥ μ ≠ 0 := fun h0 ↦ hμ_ne (by
      have h0' : (Bredᵀ)ᵀ *ᵥ μ = 0 := by rwa [Matrix.transpose_transpose]
      exact hBfullT.transpose_mulVec_eq_zero_iff.mp h0')
    let vc := Gred⁻¹ *ᵥ (Bred *ᵥ μ)
    have hGvc : Gred *ᵥ vc = Bred *ᵥ μ := by
      have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hGpos.isUnit
      dsimp only [vc]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hvc_ne : vc ≠ 0 := fun h0 ↦ hBμ_ne (by rw [← hGvc, h0, Matrix.mulVec_zero])
    let vSub : V := bV.equivFun.symm vc
    have hv_eq : bV.equivFun vSub = vc := bV.equivFun.apply_symm_apply vc
    have hv_ne : vSub.1 ≠ 0 := fun h0 ↦ hvc_ne (by
      have hz : vSub = 0 := Subtype.ext h0
      rw [← hv_eq, hz, map_zero])
    have hv_norm_pos : 0 < stokesGraphNorm N vSub.1 :=
      stokesGraphNorm_pos_of_ne_zero' N (by omega) hv_ne
    have hub : ∀ w : {w : StokesUIdx N hN → ℝ // w ≠ 0},
        (w.1 ⬝ᵥ ((Bredᵀ)ᵀ *ᵥ μ)) /
          (Real.sqrt (w.1 ⬝ᵥ (Gred *ᵥ w.1)) * Real.sqrt (μ ⬝ᵥ (stokesL2GramU N hN *ᵥ μ))) ≤
        stokesGraphNorm N vSub.1 / stokesL2Norm N uSub.1 := fun ⟨w, hw_ne⟩ ↦ by
      let wSub : V := bV.equivFun.symm w
      have hw_eq : bV.equivFun wSub = w := bV.equivFun.apply_symm_apply w
      have hw_ne' : wSub.1 ≠ 0 := fun h0 ↦ hw_ne (by
        have hz : wSub = 0 := Subtype.ext h0
        rw [← hw_eq, hz, map_zero])
      have hw_norm_pos : 0 < stokesGraphNorm N wSub.1 :=
        stokesGraphNorm_pos_of_ne_zero' N (by omega) hw_ne'
      have hden_w : Real.sqrt (w ⬝ᵥ (Gred *ᵥ w)) = stokesGraphNorm N wSub.1 := by
        rw [← hw_eq, hGdot wSub wSub, stokesGraphNorm_def]
      have hden_u : Real.sqrt (μ ⬝ᵥ (stokesL2GramU N hN *ᵥ μ)) = stokesL2Norm N uSub.1 := by
        rw [← hu_eq, stokesL2GramU_dotProduct, stokesL2Norm_def]
      have hnum : w ⬝ᵥ ((Bredᵀ)ᵀ *ᵥ μ) = stokesGraphInner N vSub.1 wSub.1 := by
        rw [Matrix.transpose_transpose, ← hGvc, ← hv_eq, ← hw_eq, hGdot vSub wSub]
      rw [hden_w, hden_u, hnum, div_le_div_iff₀ (mul_pos hw_norm_pos hu_norm_pos) hu_norm_pos]
      have hcs := (le_abs_self _).trans (abs_stokesGraphInner_le N vSub.1 wSub.1)
      nlinarith
    have hval : (vc ⬝ᵥ ((Bredᵀ)ᵀ *ᵥ μ)) /
        (Real.sqrt (vc ⬝ᵥ (Gred *ᵥ vc)) * Real.sqrt (μ ⬝ᵥ (stokesL2GramU N hN *ᵥ μ))) =
        stokesGraphNorm N vSub.1 / stokesL2Norm N uSub.1 := by
      have hden_v : Real.sqrt (vc ⬝ᵥ (Gred *ᵥ vc)) = stokesGraphNorm N vSub.1 := by
        rw [← hv_eq, hGdot vSub vSub, stokesGraphNorm_def]
      have hden_u : Real.sqrt (μ ⬝ᵥ (stokesL2GramU N hN *ᵥ μ)) = stokesL2Norm N uSub.1 := by
        rw [← hu_eq, stokesL2GramU_dotProduct, stokesL2Norm_def]
      have hnum : vc ⬝ᵥ ((Bredᵀ)ᵀ *ᵥ μ) = stokesGraphNorm N vSub.1 ^ 2 := by
        rw [Matrix.transpose_transpose, ← hGvc, ← hv_eq, hGdot vSub vSub, stokesGraphNorm_def,
          Real.sq_sqrt (stokesGraphInner_self_nonneg N vSub.1)]
      rw [hden_v, hden_u, hnum]
      field_simp [hv_norm_pos.ne', hu_norm_pos.ne']
    refine ⟨hv_ne, le_antisymm
      (csSup_le ⟨_, ⟨⟨vc, hvc_ne⟩, rfl⟩⟩ ?_)
      (le_csSup ⟨stokesGraphNorm N vSub.1 / stokesL2Norm N uSub.1, ?_⟩ ⟨⟨vc, hvc_ne⟩, hval⟩)⟩
    · rintro _ ⟨w, rfl⟩; exact hub w
    · rintro _ ⟨w, rfl⟩; exact hub w
  by_cases hu0 : u = 0
  · refine ⟨(bV idx0).1, (bV idx0).2, fun h ↦ bV.ne_zero idx0 (Subtype.ext h), ?_⟩
    rw [hu0, stokesL2Norm_def, stokesL2Inner_zero_left, Real.sqrt_zero, mul_zero, zero_mul,
      stokesBilin_zero_left]
  · let uSub : stokesUSubmodule N := ⟨u, hu⟩
    let μ := (stokesUBasis N hN).equivFun uSub
    have hμ_ne : μ ≠ 0 := fun h0 ↦
      hu0 (congrArg Subtype.val
        ((stokesUBasis N hN).equivFun.injective (h0.trans (map_zero _).symm)))
    let vc := Gred⁻¹ *ᵥ (Bred *ᵥ μ)
    let vSub : V := bV.equivFun.symm vc
    obtain ⟨hv_ne, hsSup_eq⟩ := hinner_val ⟨μ, hμ_ne⟩
    dsimp only at hsSup_eq
    have hbdd_outer : BddBelow (Set.range fun μ' : {μ' : StokesUIdx N hN → ℝ // μ' ≠ 0} ↦
        sSup (Set.range fun w : {w : StokesUIdx N hN → ℝ // w ≠ 0} ↦
          (w.1 ⬝ᵥ ((Bredᵀ)ᵀ *ᵥ μ'.1)) /
            (Real.sqrt (w.1 ⬝ᵥ (Gred *ᵥ w.1)) *
              Real.sqrt (μ'.1 ⬝ᵥ (stokesL2GramU N hN *ᵥ μ'.1))))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ', rfl⟩
      dsimp only
      obtain ⟨_, hv'eq⟩ := hinner_val μ'
      rw [hv'eq]
      exact div_nonneg (stokesGraphNorm_nonneg N _)
        (by rw [stokesL2Norm_def]; exact Real.sqrt_nonneg _)
    have hle : Matrix.algInfSup Bredᵀ Gred (stokesL2GramU N hN) ≤
        stokesGraphNorm N vSub.1 / stokesL2Norm N u := by
      have hcs := csInf_le hbdd_outer ⟨⟨μ, hμ_ne⟩, rfl⟩
      rw [Matrix.algInfSup_def]
      dsimp only at hsSup_eq hcs
      rw [hsSup_eq] at hcs
      have heq_u : ((stokesUBasis N hN).equivFun.symm μ).1 = u := by
        change ((stokesUBasis N hN).equivFun.symm ((stokesUBasis N hN).equivFun uSub)).1 = u
        rw [(stokesUBasis N hN).equivFun.symm_apply_apply]
      rwa [heq_u] at hcs
    have hbil_eq : stokesBilin N u vSub.1 = stokesGraphNorm N vSub.1 ^ 2 := by
      have hGvc : Gred *ᵥ vc = Bred *ᵥ μ := by
        have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hGpos.isUnit
        dsimp only [vc]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      have hvc_eq : vc = bV.equivFun vSub := (bV.equivFun.apply_symm_apply vc).symm
      calc stokesBilin N u vSub.1
          = bV.equivFun vSub ⬝ᵥ (Bred *ᵥ μ) := (hBdot uSub vSub).symm
        _ = bV.equivFun vSub ⬝ᵥ (Gred *ᵥ vc) := by rw [hGvc]
        _ = bV.equivFun vSub ⬝ᵥ (Gred *ᵥ bV.equivFun vSub) := by rw [hvc_eq]
        _ = stokesGraphInner N vSub.1 vSub.1 := hGdot vSub vSub
        _ = stokesGraphNorm N vSub.1 ^ 2 := by
          rw [stokesGraphNorm_def, Real.sq_sqrt (stokesGraphInner_self_nonneg N vSub.1)]
    have hu_pos : 0 < stokesL2Norm N u := stokesL2Norm_pos_of_ne_zero' N (by omega) hu0
    have hv_pos : 0 < stokesGraphNorm N vSub.1 := stokesGraphNorm_pos_of_ne_zero' N (by omega) hv_ne
    refine ⟨vSub.1, vSub.2, hv_ne, ?_⟩
    rw [hbil_eq]
    have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hu_pos).mp hle) hv_pos.le
    linarith

/-- Discrete Stokes Babuška–Brezzi inf–sup constant `α_{VG}` on `U × V_G` (`main.tex:1473`). -/
noncomputable def stokesInfSupVG (N : ℕ) (hN : 2 ≤ N) : ℝ :=
  Matrix.algInfSup (stokesBilinUVG N hN)ᵀ (stokesGraphGramVG N hN) (stokesL2GramU N hN)

theorem stokesInfSupVG_def (N : ℕ) (hN : 2 ≤ N) :
    stokesInfSupVG N hN =
      Matrix.algInfSup (stokesBilinUVG N hN)ᵀ (stokesGraphGramVG N hN) (stokesL2GramU N hN) := by
  rfl

theorem stokesInfSupVG_pos (N : ℕ) (hN : 2 ≤ N) : 0 < stokesInfSupVG N hN :=
  Matrix.algInfSup_pos (stokesBilinUVG_transpose_hasFullRowRank N hN)
    (stokesGraphGramVG_posDef N hN) (stokesL2GramU_posDef N hN)

theorem stokesInfSupVG_sq_mem_stokesGenEigSet (N : ℕ) (hN : 2 ≤ N)
    [DecidableEq (StokesTildeIdx N)] :
    stokesInfSupVG N hN ^ 2 ∈ stokesGenEigSet N := by
  rw [stokesGenEigSet_eq_malkus N hN, stokesInfSupVG_def]
  exact Matrix.algInfSup_sq_mem_genInfSupEigSet (stokesBilinUVG_transpose_hasFullRowRank N hN)
    (stokesGraphGramVG_posDef N hN) (stokesL2GramU_posDef N hN)

/-- Malkus spectral characterization (`main.tex:1468–1473`): `(α_{VG})^2` equals the smallest
strictly positive generalized eigenvalue `λ₁` of `R v = λ G v`. -/
theorem sInf_stokesGenEigSet_eq_sq (N : ℕ) (hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)] :
    sInf (stokesGenEigSet N) = stokesInfSupVG N hN ^ 2 := by
  rw [stokesGenEigSet_eq_malkus N hN, stokesInfSupVG_def]
  exact Matrix.sInf_genInfSupEigSet_eq_algInfSup_sq (stokesBilinUVG_transpose_hasFullRowRank N hN)
    (stokesGraphGramVG_posDef N hN) (stokesL2GramU_posDef N hN)

/-- Generalized Rayleigh quotient infimum over `V_G \ {0}` equals `(α_{VG})^2`
(`main.tex:1438, 1468`). -/
theorem sInf_stokesVGRayleighSet_eq_sq (N : ℕ) (hN : 2 ≤ N) [DecidableEq (StokesTildeIdx N)] :
    sInf (stokesVGRayleighSet N) = stokesInfSupVG N hN ^ 2 := by
  rw [stokesVGRayleighSet_eq_malkus N hN, stokesInfSupVG_def]
  exact Matrix.sInf_genInfSupRayleighSet_eq_algInfSup_sq
    (stokesBilinUVG_transpose_hasFullRowRank N hN)
    (stokesGraphGramVG_posDef N hN) (stokesL2GramU_posDef N hN)

theorem stokesInfSupVG_mul_graphNorm_le (N : ℕ) (hN : 2 ≤ N) {v : StokesTilde N}
    (hv : v ∈ stokesGraphOrthKer N) :
    stokesInfSupVG N hN * stokesGraphNorm N v ≤ stokesInnerSup N v :=
  reduced_infSup_mul_graphNorm_le N hN (stokesGraphOrthKer N) (stokesVGBasis N hN)
    (stokesGraphGramVG N hN) (stokesBilinUVG N hN) (stokesGraphGramVG_posDef N hN)
    (stokesGraphGramVG_dotProduct N hN) (stokesBilinUVG_hasFullRowRank N hN)
    (fun [DecidableEq (StokesTildeIdx N)] v₁ v₂ ↦
      stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN v₁ v₂)
    hv

theorem stokesInfSupVG_eq_sInf (N : ℕ) (hN : 2 ≤ N) :
    stokesInfSupVG N hN =
      sInf {r : ℝ | ∃ v ∈ stokesGraphOrthKer N, v ≠ 0 ∧
        r = stokesInnerSup N v / stokesGraphNorm N v} :=
  reduced_infSup_eq_sInf N hN (stokesGraphOrthKer N) (stokesVGBasis N hN)
    (stokesGraphGramVG N hN) (stokesBilinUVG N hN) (stokesGraphGramVG_posDef N hN)
    (stokesGraphGramVG_dotProduct N hN) (stokesBilinUVG_hasFullRowRank N hN)
    (fun [DecidableEq (StokesTildeIdx N)] v₁ v₂ ↦
      stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN v₁ v₂)

/-- Discrete Stokes Babuška–Brezzi inf–sup inequality on `U × V_G` with constant
`stokesInfSupVG N hN > 0`. -/
theorem exists_vg_mul_le_stokesBilin_of_mem_U (N : ℕ) (hN : 2 ≤ N) {u : StokesTilde N}
    (hu : u ∈ stokesUSubmodule N) :
    ∃ v ∈ stokesGraphOrthKer N, v ≠ 0 ∧
      stokesInfSupVG N hN * stokesL2Norm N u * stokesGraphNorm N v ≤ stokesBilin N u v :=
  reduced_exists_mul_le_stokesBilin_of_mem_U N hN (stokesGraphOrthKer N) (stokesVGBasis N hN)
    (stokesGraphGramVG N hN) (stokesBilinUVG N hN) (stokesGraphGramVG_posDef N hN)
    (stokesGraphGramVG_dotProduct N hN) (stokesBilinUVG_hasFullRowRank N hN)
    (stokesBilinUVG_dotProduct N hN) hu

/-- Discrete Stokes inf–sup constant `α_U` restricted to `U × U`. -/
noncomputable def stokesInfSupU (N : ℕ) (hN : 2 ≤ N) : ℝ :=
  Matrix.algInfSup (stokesBilinU N hN)ᵀ (stokesGraphGramU N hN) (stokesL2GramU N hN)

theorem stokesInfSupU_def (N : ℕ) (hN : 2 ≤ N) :
    stokesInfSupU N hN =
      Matrix.algInfSup (stokesBilinU N hN)ᵀ (stokesGraphGramU N hN) (stokesL2GramU N hN) := by
  rfl

theorem stokesInfSupU_pos (N : ℕ) (hN : 2 ≤ N) : 0 < stokesInfSupU N hN :=
  Matrix.algInfSup_pos (stokesBilinU_transpose_hasFullRowRank N hN)
    (stokesGraphGramU_posDef N hN) (stokesL2GramU_posDef N hN)

theorem stokesInfSupU_mul_graphNorm_le (N : ℕ) (hN : 2 ≤ N) {v : StokesTilde N}
    (hv : v ∈ stokesUSubmodule N) :
    stokesInfSupU N hN * stokesGraphNorm N v ≤ stokesInnerSup N v :=
  reduced_infSup_mul_graphNorm_le N hN (stokesUSubmodule N) (stokesUBasis N hN)
    (stokesGraphGramU N hN) (stokesBilinU N hN) (stokesGraphGramU_posDef N hN)
    (stokesGraphGramU_dotProduct N hN) (stokesBilinU_hasFullRowRank N hN)
    (fun [DecidableEq (StokesTildeIdx N)] u₁ u₂ ↦
      stokesBilinU_mul_inv_mul_transpose_dotProduct N hN u₁ u₂)
    hv

theorem stokesInfSupU_eq_sInf (N : ℕ) (hN : 2 ≤ N) :
    stokesInfSupU N hN =
      sInf {r : ℝ | ∃ v ∈ stokesUSubmodule N, v ≠ 0 ∧
        r = stokesInnerSup N v / stokesGraphNorm N v} :=
  reduced_infSup_eq_sInf N hN (stokesUSubmodule N) (stokesUBasis N hN)
    (stokesGraphGramU N hN) (stokesBilinU N hN) (stokesGraphGramU_posDef N hN)
    (stokesGraphGramU_dotProduct N hN) (stokesBilinU_hasFullRowRank N hN)
    (fun [DecidableEq (StokesTildeIdx N)] u₁ u₂ ↦
      stokesBilinU_mul_inv_mul_transpose_dotProduct N hN u₁ u₂)

/-- Discrete Stokes Babuška–Brezzi inf–sup inequality on `U × U` with constant
`stokesInfSupU N hN > 0`. -/
theorem exists_u_mul_le_stokesBilin_of_mem_U (N : ℕ) (hN : 2 ≤ N) {u : StokesTilde N}
    (hu : u ∈ stokesUSubmodule N) :
    ∃ v ∈ stokesUSubmodule N, v ≠ 0 ∧
      stokesInfSupU N hN * stokesL2Norm N u * stokesGraphNorm N v ≤ stokesBilin N u v :=
  reduced_exists_mul_le_stokesBilin_of_mem_U N hN (stokesUSubmodule N) (stokesUBasis N hN)
    (stokesGraphGramU N hN) (stokesBilinU N hN) (stokesGraphGramU_posDef N hN)
    (stokesGraphGramU_dotProduct N hN) (stokesBilinU_hasFullRowRank N hN)
    (stokesBilinU_dotProduct N hN) hu

/-- Comparison `α_U ≤ α_{V_G}` (`main.tex:1463`): projecting any `V_G`-minimizer `v₀` into
`U` via `stokesUProj` preserves `stokesInnerSup` and increases `stokesGraphNorm`. -/
theorem stokesInfSupU_le_stokesInfSupVG (N : ℕ) (hN : 2 ≤ N) :
    stokesInfSupU N hN ≤ stokesInfSupVG N hN := by
  obtain ⟨v₀, hv₀_VG, hv₀_ne, hv₀_eq⟩ :=
    reduced_exists_attains_infSup N hN (stokesGraphOrthKer N) (stokesVGBasis N hN)
      (stokesGraphGramVG N hN) (stokesBilinUVG N hN) (stokesGraphGramVG_posDef N hN)
      (stokesGraphGramVG_dotProduct N hN) (stokesBilinUVG_hasFullRowRank N hN)
      (fun [DecidableEq (StokesTildeIdx N)] v₁ v₂ ↦
        stokesBilinUVG_mul_inv_mul_transpose_dotProduct N hN v₁ v₂)
  let w₀ := stokesUProj N v₀
  have hw₀_U : w₀ ∈ stokesUSubmodule N := stokesUProj_mem_stokesUSubmodule N hN v₀
  let c : ℝ := stokesL2Inner N v₀ (stokesKernelVec N) /
    stokesL2Inner N (stokesKernelVec N) (stokesKernelVec N)
  have hv₀_split : v₀ = w₀ + c • stokesKernelVec N := stokes_eq_stokesUProj_add_smul_kernel N v₀
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    rw [hw0, zero_add] at hv₀_split
    have hgv : stokesGraphInner N v₀ (stokesKernelVec N) = 0 :=
      (mem_stokesGraphOrthKer_iff N).mp hv₀_VG
    rw [hv₀_split, stokesGraphInner_smul_left, mul_eq_zero] at hgv
    have hc0 : c = 0 := hgv.resolve_right (stokesGraphInner_stokesKernelVec_pos N hN).ne'
    rw [hc0, zero_smul] at hv₀_split
    exact hv₀_ne hv₀_split
  have hsup_eq : stokesInnerSup N w₀ = stokesInnerSup N v₀ := by
    have hw_split : w₀ = v₀ + (-c) • stokesKernelVec N := by
      rw [hv₀_split, neg_smul, add_neg_cancel_right]
    rw [hw_split, stokesInnerSup_add_smul_kernel N hN]
  have hvg_proj : stokesVGProj N w₀ = v₀ := by
    have hw_split : w₀ = v₀ + (-c) • stokesKernelVec N := by
      rw [hv₀_split, neg_smul, add_neg_cancel_right]
    have hvg_k : stokesVGProj N (stokesKernelVec N) = 0 := by
      rw [stokesVGProj_def, div_self (stokesGraphInner_stokesKernelVec_pos N hN).ne', one_smul,
        sub_self]
    rw [hw_split, map_add, map_smul, stokesVGProj_eq_self hv₀_VG, hvg_k, smul_zero, add_zero]
  have hgn_le : stokesGraphNorm N v₀ ≤ stokesGraphNorm N w₀ := by
    rw [stokesGraphNorm_def, stokesGraphNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have hsplit := stokesGraphInner_stokesVGProj_add_smul_kernel N hN w₀
    dsimp only at hsplit
    rw [hvg_proj] at hsplit
    have hnn : 0 ≤ (stokesGraphInner N w₀ (stokesKernelVec N) /
        stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N)) ^ 2 *
        stokesGraphInner N (stokesKernelVec N) (stokesKernelVec N) :=
      mul_nonneg (sq_nonneg _) (stokesGraphInner_stokesKernelVec_pos N hN).le
    linarith
  have hv₀_gn_pos : 0 < stokesGraphNorm N v₀ := stokesGraphNorm_pos_of_ne_zero' N (by omega) hv₀_ne
  have hw₀_gn_pos : 0 < stokesGraphNorm N w₀ := stokesGraphNorm_pos_of_ne_zero' N (by omega) hw₀_ne
  have hsup_nn : 0 ≤ stokesInnerSup N v₀ := by
    classical
    rw [(stokesInnerSup_eq_sqrt_schur N hN v₀).1]
    exact Real.sqrt_nonneg _
  have hu_le : stokesInfSupU N hN ≤ stokesInnerSup N w₀ / stokesGraphNorm N w₀ :=
    (le_div_iff₀ hw₀_gn_pos).mpr (stokesInfSupU_mul_graphNorm_le N hN hw₀_U)
  have hdiv_le : stokesInnerSup N w₀ / stokesGraphNorm N w₀ ≤
      stokesInnerSup N v₀ / stokesGraphNorm N v₀ := by
    rw [hsup_eq]
    exact div_le_div_of_nonneg_left hsup_nn hv₀_gn_pos hgn_le
  exact hu_le.trans (hdiv_le.trans_eq hv₀_eq)

end

end Papers.arxiv_2401_02300
