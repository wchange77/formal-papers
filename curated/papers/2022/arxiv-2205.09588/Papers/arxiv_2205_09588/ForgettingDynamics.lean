module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Evron, Edward Moroshko, Rachel Ward,
   Nati Srebro, Daniel Soudry, "How catastrophic can catastrophic forgetting be in linear
   regression?", arXiv:2205.09588 (v1), https://arxiv.org/abs/2205.09588. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09588.Defs
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Projective Forgetting Dynamics and General Matrix/Projection Tools

This module formalizes Section 3 (`03_forgetting.tex`), Appendix A.2 (`lem:square_ineq` and the SVD
projection corollary of `90_supplement.tex`), and Appendix A.3.1 (`90c_forgetting.tex`) of
`arXiv:2205.09588v1`, together with the rank-one SGD form of the update rule and the exact
vector-supremum repair for Eq. (`eq:forgetting-projection`).

## Main declarations

* `Papers.arxiv_2205_09588.prefixProd`, `Papers.arxiv_2205_09588.iterNullProj`: cumulative
  left-composition of operators `F(k - 1) ∘L ⋯ ∘L F(0)` and null-space projection products
  `P_{τ(k-1)} ∘L ⋯ ∘L P_{τ(0)}`.
* `Papers.arxiv_2205_09588.fitStep_sub_eq_nullProj`,
  `Papers.arxiv_2205_09588.iterate_sub_eq_neg_iterNullProj`,
  `Papers.arxiv_2205_09588.forgetting_eq_sum_opMap_iterNullProj`,
  `Papers.arxiv_2205_09588.forgetting_le_sum_id_sub_nullProj`: projective error recurrence,
  total contraction, and residual forgetting formulas.
* `Papers.arxiv_2205_09588.regressionTask_of_submodule`: canonical construction of a task from
  any null subspace `K ≤ ℝ^d` and target solution `w⋆` with all nonzero singular values equal to
  `1`.
* `Papers.arxiv_2205_09588.worstCaseForgetting_le_opNorm_sum`,
  `Papers.arxiv_2205_09588.worstCaseForgetting_eq_vector_sup`: operator-norm upper bound and
  exact vector-supremum formulation for Eq. (`eq:forgetting-projection`).
* `Papers.arxiv_2205_09588.norm_sum_sq_le_card_mul_sum_norm_sq`,
  `Papers.arxiv_2205_09588.nullProj_eq_svd_perp_proj`: vector-sum square inequality and SVD
  characterization `P_m = V_m^\perp (V_m^\perp)^T`.
* `Papers.arxiv_2205_09588.forgetting_ge_of_rank_eq_dim_sub_one`: lower bound on forgetting
  for rank `(d - 1)` tasks.
* `Papers.arxiv_2205_09588.fitStep_singleSample_eq`: rank-one SGD step equivalence.

## Source correspondence

* `02_setting.tex`: rank-one SGD form (lines 346–353).
* `03_forgetting.tex`: `eq:affine-rule`, `total_contraction`,
  `eq:geometric`, `eq:linear_forgetting`, `eq:forgetting-projection`.
* `90_supplement.tex`: `lem:square_ineq`, projection onto solution
  spaces corollary (lines 195–213).
* `90c_forgetting.tex`: `lem:forgetting_lower_bound`.

## Formalization Notes

* Eq. (`eq:forgetting-projection`) (`03_forgetting.tex:195–217`): claims equality between
  `worstCaseForgetting d τ k` and the supremum of `(1/k) ∑ ‖(I - P_{τ(t)}) P_{τ(k)}⋯P_{τ(1)}‖²`.
  Here we prove the true `≤` inequality (`worstCaseForgetting_le_opNorm_sum`) and exact vector
  supremum (`worstCaseForgetting_eq_vector_sup`); the `d = 4, T = 3, k = 3` counterexample to the
  printed equality is proved in `ProjectionProperties.lean`.
-/

public section

namespace Papers.arxiv_2205_09588

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Cumulative operator products and projective forgetting dynamics -/

section PrefixProducts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward left-composition product `F(k - 1) ∘L ⋯ ∘L F(0)` (`id` at `k = 0`). -/
noncomputable def prefixProd (F : ℕ → (E →L[ℝ] E)) : ℕ → (E →L[ℝ] E)
  | 0 => ContinuousLinearMap.id ℝ E
  | k + 1 => F k ∘L prefixProd F k

@[simp]
theorem prefixProd_zero (F : ℕ → (E →L[ℝ] E)) :
    prefixProd F 0 = ContinuousLinearMap.id ℝ E := by rfl

@[simp]
theorem prefixProd_succ (F : ℕ → (E →L[ℝ] E)) (k : ℕ) :
    prefixProd F (k + 1) = F k ∘L prefixProd F k := by rfl

theorem prefixProd_apply_succ (F : ℕ → (E →L[ℝ] E)) (k : ℕ) (v : E) :
    prefixProd F (k + 1) v = F k (prefixProd F k v) := by rfl

/-- Splitting a prefix product at `a ≤ a + b` into a tail product composed with the prefix. -/
theorem prefixProd_add (F : ℕ → (E →L[ℝ] E)) (a b : ℕ) :
    prefixProd F (a + b) = prefixProd (fun j ↦ F (a + j)) b ∘L prefixProd F a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, prefixProd_succ, ih, ← ContinuousLinearMap.comp_assoc, prefixProd_succ]

theorem norm_prefixProd_apply_le (F : ℕ → (E →L[ℝ] E)) (hF : ∀ t v, ‖F t v‖ ≤ ‖v‖)
    (k : ℕ) (v : E) :
    ‖prefixProd F k v‖ ≤ ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih => exact (hF k _).trans ih

theorem norm_prefixProd_le_one (F : ℕ → (E →L[ℝ] E)) (hF : ∀ t, ‖F t‖ ≤ 1) (k : ℕ) :
    ‖prefixProd F k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa using norm_prefixProd_apply_le F (fun t u ↦ by simpa using (F t).le_of_opNorm_le (hF t) u)
    k v

/-- Cyclic prefix product of length `n * m` equals the `n`-th power of one cycle of length `m`. -/
theorem prefixProd_cyclic_mul (F : ℕ → (E →L[ℝ] E)) {m : ℕ}
    (hper : ∀ t, F (t + m) = F t) (n : ℕ) :
    prefixProd F (n * m) = (prefixProd F m) ^ n := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Nat.succ_mul, prefixProd_add, ih, pow_succ']
    have hshift : prefixProd (fun j ↦ F (n * m + j)) m = prefixProd F m := by
      congr 1
      ext j v
      clear ih
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.succ_mul, add_right_comm, hper]
        exact ihn
    rw [hshift, ContinuousLinearMap.mul_def]

end PrefixProducts

section ProjectiveDynamics

/-- Cumulative null-space projection operator `P_{τ(k-1)} ∘L ⋯ ∘L P_{τ(0)}` for task ordering
`τ` and collection `S`. -/
noncomputable def iterNullProj {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d)
    (k : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  prefixProd (fun t ↦ (S (τ t)).nullProj) k

theorem iterNullProj_def {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) (k : ℕ) :
    iterNullProj τ S k = prefixProd (fun t ↦ (S (τ t)).nullProj) k := by rfl

@[simp]
theorem iterNullProj_zero {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) :
    iterNullProj τ S 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by rfl

@[simp]
theorem iterNullProj_succ {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) (k : ℕ) :
    iterNullProj τ S (k + 1) = (S (τ k)).nullProj ∘L iterNullProj τ S k := by rfl

theorem norm_iterNullProj_apply_le {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d)
    (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖iterNullProj τ S k v‖ ≤ ‖v‖ :=
  norm_prefixProd_apply_le _ (fun t ↦ (S (τ t)).norm_nullProj_apply_le) k v

theorem norm_iterNullProj_le_one {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d)
    (k : ℕ) :
    ‖iterNullProj τ S k‖ ≤ 1 :=
  norm_prefixProd_le_one _ (fun t ↦ (S (τ t)).norm_nullProj_le_one) k

/-- Affine update rule `w' - w⋆ = P_m (w - w⋆)` whenever `w⋆ ∈ task.solutionSet`
(`eq:affine-rule`). -/
theorem fitStep_sub_eq_nullProj {d : ℕ} {task : RegressionTask d}
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : task.opMap w_star = task.labels)
    (w : EuclideanSpace ℝ (Fin d)) :
    fitStep task w - w_star = task.nullProj (w - w_star) := by
  rw [fitStep_def, ← hw, ← map_sub, RegressionTask.nullProj_def]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- Total contraction formula `w_k - w⋆ = -(P_{τ(k-1)} ⋯ P_{τ(0)} w⋆)` (`total_contraction`). -/
theorem iterate_sub_eq_neg_iterNullProj {T d : ℕ} (τ : ℕ → Fin T) {S : Fin T → RegressionTask d}
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels)
    (k : ℕ) :
    iterate τ S k - w_star = -(iterNullProj τ S k w_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ, fitStep_sub_eq_nullProj (hw (τ k)), ih, map_neg, iterNullProj_succ,
      ContinuousLinearMap.comp_apply]

/-- Monotone contraction of the distance to any joint offline solution along the trajectory. -/
theorem norm_iterate_sub_antitone {T d : ℕ} (τ : ℕ → Fin T) {S : Fin T → RegressionTask d}
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels) :
    Antitone fun k ↦ ‖iterate τ S k - w_star‖ := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [iterate_succ, fitStep_sub_eq_nullProj (hw (τ k))]
  exact (S (τ k)).norm_nullProj_apply_le _

theorem norm_iterate_sub_le_norm {T d : ℕ} (τ : ℕ → Fin T) {S : Fin T → RegressionTask d}
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels)
    (k : ℕ) :
    ‖iterate τ S k - w_star‖ ≤ ‖w_star‖ := by
  simpa using norm_iterate_sub_antitone τ hw (Nat.zero_le k)

/-- Task loss rewritten relative to any fitting predictor `w_star`. -/
theorem loss_eq_norm_opMap_sub {d : ℕ} {task : RegressionTask d}
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : task.opMap w_star = task.labels)
    (w : EuclideanSpace ℝ (Fin d)) :
    task.loss w = ‖task.opMap (w - w_star)‖ ^ 2 := by
  rw [RegressionTask.loss_def, ← hw, ← map_sub]

/-- Residual norm bound `‖X_m u‖² ≤ ‖X_m‖² ‖(I - P_m) u‖²` (`03_forgetting.tex:41–45`). -/
theorem norm_opMap_apply_sq_le {d : ℕ} (task : RegressionTask d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖task.opMap u‖ ^ 2 ≤ ‖task.designMatrix‖ ^ 2 *
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u‖ ^ 2 := by
  have htriple : task.opMap u =
      task.opMap ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u) := by
    rw [← ContinuousLinearMap.comp_apply, task.opMap_comp_id_sub_nullProj]
  rw [htriple, ← task.norm_opMap_eq_norm_designMatrix]
  have hle := task.opMap.le_opNorm
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Under `‖X_m‖ ≤ 1`, `‖X_m u‖² ≤ ‖(I - P_m) u‖²`. -/
theorem norm_opMap_apply_sq_le_id_sub_nullProj {d : ℕ} {task : RegressionTask d}
    (hX : ‖task.designMatrix‖ ≤ 1) (u : EuclideanSpace ℝ (Fin d)) :
    ‖task.opMap u‖ ^ 2 ≤
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u‖ ^ 2 := by
  have h1 := norm_opMap_apply_sq_le task u
  have hsq : ‖task.designMatrix‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hX
  nlinarith [sq_nonneg
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u‖]

private theorem inner_id_sub_nullProj_rightSingularBasis {d : ℕ} (task : RegressionTask d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        (if task.opMap.toLinearMap.singularValues i = 0 then (0 : ℝ)
          else ⟪task.opMap.toLinearMap.rightSingularBasis i, u⟫_ℝ) •
            task.opMap.toLinearMap.rightSingularBasis i := by
  let A := task.opMap.toLinearMap
  let idx := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  set v : OrthonormalBasis idx ℝ (EuclideanSpace ℝ (Fin d)) := A.rightSingularBasis
  rw [task.id_sub_nullProj_eq_rowSpace_starProjection, task.rowSpace_eq_nullSpace_orthogonal]
  have hsplit : u =
      (∑ i : idx, (if A.singularValues i = 0 then (0 : ℝ) else ⟪v i, u⟫_ℝ) • v i) +
      (∑ i : idx, (if A.singularValues i = 0 then ⟪v i, u⟫_ℝ else (0 : ℝ)) • v i) := by
    conv_lhs => rw [← v.sum_repr' u]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : A.singularValues i = 0 <;> simp [hi]
  have hmemRow :
      (∑ i : idx, (if A.singularValues i = 0 then (0 : ℝ) else ⟪v i, u⟫_ℝ) • v i) ∈
        task.nullSpaceᗮ := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : A.singularValues i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      refine Submodule.smul_mem _ _ ?_
      rw [← task.rowSpace_eq_nullSpace_orthogonal, task.rowSpace_def]
      have hadj := LinearMap.adjoint_leftSingularVector A i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hadj
      have hv_eq : v i = (A.singularValues i)⁻¹ • A.adjoint (A.leftSingularVector i) := by
        rw [hadj, inv_smul_smul₀ hi]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ ⟨A.leftSingularVector i, rfl⟩
  have hmemKer :
      (∑ i : idx, (if A.singularValues i = 0 then ⟪v i, u⟫_ℝ else (0 : ℝ)) • v i) ∈
        task.nullSpace := by
    rw [task.mem_nullSpace_iff]
    change A _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : A.singularValues i = 0
    · simp only [hi, ↓reduceIte, map_smul]
      rw [(A.apply_rightSingularBasis_eq_zero_iff).mpr hi, smul_zero]
    · simp [hi]
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmemRow,
    (Submodule.starProjection_apply_eq_zero_iff task.nullSpaceᗮ).mpr
      (by simpa [Submodule.orthogonal_orthogonal] using hmemKer),
    add_zero]

private theorem norm_opMap_apply_sq_eq_singularValues_sum {d : ℕ} (task : RegressionTask d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖task.opMap u‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        task.opMap.toLinearMap.singularValues i ^ 2 *
          ⟪task.opMap.toLinearMap.rightSingularBasis i, u⟫_ℝ ^ 2 := by
  let A := task.opMap.toLinearMap
  let idx := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  set v : OrthonormalBasis idx ℝ (EuclideanSpace ℝ (Fin d)) := A.rightSingularBasis
  have hexp : A u = ∑ i : idx, ⟪v i, u⟫_ℝ • A (v i) := by
    conv_lhs => rw [← v.sum_repr' u]
    simp [map_sum, map_smul]
  change ‖A u‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq]
  calc ⟪A u, A u⟫_ℝ = ⟪∑ i : idx, ⟪v i, u⟫_ℝ • A (v i), A u⟫_ℝ := by rw [← hexp]
    _ = ∑ i : idx, ⟪⟪v i, u⟫_ℝ • A (v i), A u⟫_ℝ := sum_inner _ _ _
    _ = ∑ i : idx, A.singularValues i ^ 2 * ⟪v i, u⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
        have hi := LinearMap.inner_apply_rightSingularBasis (A := A) i u
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hi
        change ⟪v i, u⟫_ℝ * ⟪A (v i), A u⟫_ℝ = _
        rw [hi]
        ring

private theorem norm_id_sub_nullProj_apply_sq_eq_singularValues_sum {d : ℕ}
    (task : RegressionTask d) (u : EuclideanSpace ℝ (Fin d)) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        (if task.opMap.toLinearMap.singularValues i = 0 then (0 : ℝ) else 1) *
          ⟪task.opMap.toLinearMap.rightSingularBasis i, u⟫_ℝ ^ 2 := by
  let A := task.opMap.toLinearMap
  let idx := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  set v : OrthonormalBasis idx ℝ (EuclideanSpace ℝ (Fin d)) := A.rightSingularBasis
  rw [inner_id_sub_nullProj_rightSingularBasis task u, ← real_inner_self_eq_norm_sq,
    v.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [A, v]
  change (starRingEnd ℝ (if task.opMap.toLinearMap.singularValues i = 0 then (0 : ℝ)
      else ⟪task.opMap.toLinearMap.rightSingularBasis i, u⟫_ℝ)) *
      (if task.opMap.toLinearMap.singularValues i = 0 then (0 : ℝ)
        else ⟪task.opMap.toLinearMap.rightSingularBasis i, u⟫_ℝ) = _
  by_cases hi : task.opMap.toLinearMap.singularValues i = 0
  · simp [hi]
  · simp [hi, sq]

/-- Saturation: when every singular value of `X_m` is `0` or `1`, `‖X_m u‖² = ‖(I - P_m) u‖²`. -/
theorem norm_opMap_apply_sq_eq_of_singularValues {d : ℕ} {task : RegressionTask d}
    (hsv : ∀ i : ℕ, task.opMap.toLinearMap.singularValues i = 1 ∨
      task.opMap.toLinearMap.singularValues i = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖task.opMap u‖ ^ 2 =
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u‖ ^ 2 := by
  rw [norm_opMap_apply_sq_eq_singularValues_sum,
    norm_id_sub_nullProj_apply_sq_eq_singularValues_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hsv (i : ℕ) with h1 | h0
  · rw [h1]; norm_num
  · rw [h0]; norm_num

/-- SVD projection corollary (`90_supplement.tex:195–213`): `P_m` equals the orthogonal
projection onto the span of the right singular vectors with zero singular value. -/
theorem nullProj_eq_svd_perp_proj {d : ℕ} (task : RegressionTask d) :
    task.nullProj = (task.opMap.toLinearMap.rightSingularBasis.spanIndices
      {i | task.opMap.toLinearMap.singularValues i = 0}).starProjection := by
  let A := task.opMap.toLinearMap
  let idx := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
  set v : OrthonormalBasis idx ℝ (EuclideanSpace ℝ (Fin d)) := A.rightSingularBasis
  set s : Set idx := {i | A.singularValues i = 0}
  have heq : task.nullSpace = v.spanIndices s := by
    apply le_antisymm
    · intro x hx
      rw [task.mem_nullSpace_iff] at hx
      rw [v.mem_spanIndices_iff]
      intro i hi
      rw [Set.mem_ofPred_eq] at hi
      have hAx : A x = 0 := hx
      have h0 : A.singularValues i ^ 2 * ⟪v i, x⟫_ℝ = 0 := by
        have h1 := LinearMap.inner_apply_rightSingularBasis (A := A) i x
        simp only [RCLike.ofReal_real_eq_id, id_eq, hAx, inner_zero_right] at h1
        exact h1.symm
      rw [OrthonormalBasis.repr_apply_apply]
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hi)
    · rw [v.spanIndices_eq_span, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, task.mem_nullSpace_iff]
      exact (A.apply_rightSingularBasis_eq_zero_iff).mpr hi
  rw [task.nullProj_eq_starProjection, heq]

/-- Eq. (`eq:linear_forgetting`) exact equality in terms of `iterNullProj`. -/
theorem forgetting_eq_sum_opMap_iterNullProj {T d : ℕ} (τ : ℕ → Fin T)
    {S : Fin T → RegressionTask d} {w_star : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels) (k : ℕ) :
    forgetting τ S k =
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, ‖(S (τ t)).opMap (iterNullProj τ S k w_star)‖ ^ 2 := by
  rw [forgetting_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [loss_eq_norm_opMap_sub (hw (τ t)), iterate_sub_eq_neg_iterNullProj τ hw k, map_neg, norm_neg]

/-- Eq. (`eq:geometric`) and Eq. (`eq:linear_forgetting`) residual upper bound. -/
theorem forgetting_le_sum_id_sub_nullProj {T d : ℕ} (τ : ℕ → Fin T)
    {S : Fin T → RegressionTask d} (hB : HasBoundedData S) {w_star : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels) (k : ℕ) :
    forgetting τ S k ≤
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ t)).nullProj)
          (iterNullProj τ S k w_star)‖ ^ 2 := by
  rw [hasBoundedData_iff] at hB
  rw [forgetting_eq_sum_opMap_iterNullProj τ hw k]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  exact norm_opMap_apply_sq_le_id_sub_nullProj (hB (τ t)) _

/-- Under `S ∈ 𝒮_T`, `forgetting τ S k ≤ 1` for every `τ` and `k`. -/
theorem forgetting_le_one_of_isAdmissible {T d : ℕ} (τ : ℕ → Fin T)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) (k : ℕ) :
    forgetting τ S k ≤ 1 := by
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
  rcases hS with ⟨hB, hR⟩
  rw [isJointlyRealizable_iff] at hR
  rcases hR with ⟨w_star, hw1, hw⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h1 := forgetting_le_sum_id_sub_nullProj τ hB hw k
    have hsum : ∑ t ∈ Finset.range k,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ t)).nullProj)
          (iterNullProj τ S k w_star)‖ ^ 2 ≤ k := by
      calc ∑ t ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ t)).nullProj)
            (iterNullProj τ S k w_star)‖ ^ 2
          ≤ ∑ _ ∈ Finset.range k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hle1 : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
                (S (τ t)).nullProj) (iterNullProj τ S k w_star)‖ ≤
                ‖iterNullProj τ S k w_star‖ := by
              rw [(S (τ t)).nullProj_eq_starProjection, ← Submodule.starProjection_orthogonal]
              exact (S (τ t)).nullSpaceᗮ.norm_starProjection_apply_le _
            have hle2 := hle1.trans ((norm_iterNullProj_apply_le τ S k w_star).trans hw1)
            exact pow_le_one₀ (norm_nonneg _) hle2
        _ = k := by simp
    have hinv : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
    calc forgetting τ S k
        ≤ (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, _ := h1
      _ ≤ (k : ℝ)⁻¹ * k := mul_le_mul_of_nonneg_left hsum hinv
      _ = 1 := inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hk.ne')

theorem bddAbove_forgetting_image {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) (k : ℕ) :
    BddAbove ((fun S ↦ forgetting τ S k) '' taskCollectionSet T d) :=
  ⟨1, by rintro r ⟨S, hS, rfl⟩; exact forgetting_le_one_of_isAdmissible τ hS k⟩

theorem worstCaseForgetting_nonneg {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) (k : ℕ) :
    0 ≤ worstCaseForgetting d τ k := by
  rw [worstCaseForgetting_def]
  obtain ⟨S, hS⟩ := nonempty_taskCollectionSet T d
  exact le_trans (forgetting_nonneg τ S k)
    (le_csSup (bddAbove_forgetting_image d τ k) ⟨S, hS, rfl⟩)

theorem worstCaseForgetting_le_one {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) (k : ℕ) :
    worstCaseForgetting d τ k ≤ 1 := by
  rw [worstCaseForgetting_def]
  obtain ⟨S, hS⟩ := nonempty_taskCollectionSet T d
  refine csSup_le ⟨forgetting τ S k, ⟨S, hS, rfl⟩⟩ ?_
  rintro r ⟨S', hS', rfl⟩
  exact forgetting_le_one_of_isAdmissible τ hS' k

private noncomputable def submoduleMatrix {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin (Module.finrank ℝ Kᗮ)) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)) j

/-- Construct a canonical task whose null space equals `K`, whose labels are realized by `w_star`,
and whose nonzero singular values all equal `1`. -/
noncomputable def regressionTask_of_submodule {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    RegressionTask d :=
  ⟨Module.finrank ℝ Kᗮ, submoduleMatrix K, (submoduleMatrix K).toEuclideanLin w_star⟩

@[simp]
theorem regressionTask_of_submodule_numSamples {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    (regressionTask_of_submodule K w_star).numSamples = Module.finrank ℝ Kᗮ := by rfl

theorem regressionTask_of_submodule_opMap_self {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    (regressionTask_of_submodule K w_star).opMap w_star =
      (regressionTask_of_submodule K w_star).labels := by
  rw [RegressionTask.opMap_apply]
  rfl

private theorem submoduleMatrix_toEuclideanLin_apply {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d))
    (i : Fin (Module.finrank ℝ Kᗮ)) :
    ((submoduleMatrix K).toEuclideanLin u) i =
      ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)), u⟫_ℝ := by
  change ((Matrix.toLpLin 2 2 (submoduleMatrix K)) u) i = _
  rw [Matrix.toLpLin_apply, PiLp.inner_apply]
  change ((submoduleMatrix K).mulVec u.ofLp) i = _
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [submoduleMatrix, mul_comm]

theorem regressionTask_of_submodule_nullSpace {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    (regressionTask_of_submodule K w_star).nullSpace = K := by
  ext u
  rw [RegressionTask.mem_nullSpace_iff, RegressionTask.opMap_apply]
  change (submoduleMatrix K).toEuclideanLin u = 0 ↔ u ∈ K
  constructor
  · intro hu
    have horth : ∀ i : Fin (Module.finrank ℝ Kᗮ),
        ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)), u⟫_ℝ = 0 := fun i ↦ by
      rw [← submoduleMatrix_toEuclideanLin_apply K u i, hu]; rfl
    have hu_mem : u ∈ (Kᗮ)ᗮ := by
      intro y hy
      let y' : Kᗮ := ⟨y, hy⟩
      have hy_repr : y = ∑ i, ⟪(stdOrthonormalBasis ℝ Kᗮ) i, y'⟫_ℝ •
          ((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)) := by
        simpa using congr_arg Subtype.val ((stdOrthonormalBasis ℝ Kᗮ).sum_repr' y').symm
      rw [hy_repr, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, horth i, mul_zero]
    rwa [Submodule.orthogonal_orthogonal] at hu_mem
  · intro hu
    ext i
    rw [submoduleMatrix_toEuclideanLin_apply K u i]
    have hi : ((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)) ∈ Kᗮ :=
      ((stdOrthonormalBasis ℝ Kᗮ) i).2
    simpa [real_inner_comm] using (Submodule.mem_orthogonal K _).mp hi u hu

@[simp]
theorem regressionTask_of_submodule_nullProj {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    (regressionTask_of_submodule K w_star).nullProj = K.starProjection := by
  rw [RegressionTask.nullProj_eq_starProjection, regressionTask_of_submodule_nullSpace]

theorem regressionTask_of_submodule_norm_opMap_apply_sq {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star u : EuclideanSpace ℝ (Fin d)) :
    ‖(regressionTask_of_submodule K w_star).opMap u‖ ^ 2 =
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - K.starProjection) u‖ ^ 2 := by
  have h1 : ‖(regressionTask_of_submodule K w_star).opMap u‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ Kᗮ),
        ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)), u⟫_ℝ ^ 2 := by
    rw [RegressionTask.opMap_apply]
    change ‖(submoduleMatrix K).toEuclideanLin u‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [submoduleMatrix_toEuclideanLin_apply K u i, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - K.starProjection) u‖ ^ 2 =
      ‖Kᗮ.starProjection u‖ ^ 2 := by
    rw [← Submodule.starProjection_orthogonal (U := K)]
  have h3 : ‖Kᗮ.starProjection u‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ Kᗮ),
        ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)), u⟫_ℝ ^ 2 := by
    set p : Kᗮ := Kᗮ.orthogonalProjectionOnto u
    have hp : Kᗮ.starProjection u = (p : EuclideanSpace ℝ (Fin d)) := rfl
    have hnorm : ‖Kᗮ.starProjection u‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [hp]
      rfl
    rw [hnorm, ← real_inner_self_eq_norm_sq]
    have hparseval := (stdOrthonormalBasis ℝ Kᗮ).sum_inner_mul_inner p p
    rw [← hparseval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ⟪p, (stdOrthonormalBasis ℝ Kᗮ) i⟫_ℝ =
        ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)), u⟫_ℝ := by
      rw [real_inner_comm]
      change ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)),
        Kᗮ.starProjection u⟫_ℝ = _
      rw [real_inner_comm, Kᗮ.inner_starProjection_left_eq_right, real_inner_comm,
        Kᗮ.starProjection_eq_self_iff.mpr ((stdOrthonormalBasis ℝ Kᗮ) i).2]
    have hi' : ⟪(stdOrthonormalBasis ℝ Kᗮ) i, p⟫_ℝ =
        ⟪((stdOrthonormalBasis ℝ Kᗮ) i : EuclideanSpace ℝ (Fin d)), u⟫_ℝ :=
      (real_inner_comm _ _).trans hi
    rw [hi, hi', sq]
  rw [h1, h2, h3]

theorem regressionTask_of_submodule_norm_designMatrix_le_one {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    ‖(regressionTask_of_submodule K w_star).designMatrix‖ ≤ 1 := by
  rw [← (regressionTask_of_submodule K w_star).norm_opMap_eq_norm_designMatrix]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  have hsq : ‖(regressionTask_of_submodule K w_star).opMap u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [regressionTask_of_submodule_norm_opMap_apply_sq,
      ← Submodule.starProjection_orthogonal (U := K)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Kᗮ.norm_starProjection_apply_le u) 2
  nlinarith [norm_nonneg ((regressionTask_of_submodule K w_star).opMap u), norm_nonneg u]

theorem regressionTask_of_submodule_rank {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) :
    (regressionTask_of_submodule K w_star).rank = d - Module.finrank ℝ K := by
  have h1 := (regressionTask_of_submodule K w_star).rank_add_finrank_nullSpace
  rw [regressionTask_of_submodule_nullSpace] at h1
  omega

private theorem singularValues_of_comp_adjoint_eq_id {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F)
    (hcomp : A ∘ₗ LinearMap.adjoint A = LinearMap.id) (i : ℕ) :
    A.singularValues i = 1 ∨ A.singularValues i = 0 := by
  by_cases hi : i < Module.finrank ℝ F
  · left
    have hnorm_adj : ∀ y, ‖LinearMap.adjoint A y‖ = ‖y‖ := fun y ↦ by
      have hsq : ‖LinearMap.adjoint A y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← LinearMap.adjoint_inner_right, LinearMap.adjoint_adjoint,
          ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
      nlinarith [norm_nonneg (LinearMap.adjoint A y), norm_nonneg y]
    rw [← LinearMap.singularValues_adjoint A]
    have h1 := LinearMap.norm_apply_rightSingularBasis (LinearMap.adjoint A) ⟨i, hi⟩
    rw [Fin.val_mk, hnorm_adj, (LinearMap.adjoint A).rightSingularBasis.norm_eq_one] at h1
    exact h1.symm
  · right
    exact A.singularValues_of_finrank_le_right (not_lt.mp hi)

theorem regressionTask_of_submodule_singularValues {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w_star : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    (regressionTask_of_submodule K w_star).opMap.toLinearMap.singularValues i = 1 ∨
      (regressionTask_of_submodule K w_star).opMap.toLinearMap.singularValues i = 0 := by
  let task := regressionTask_of_submodule K w_star
  refine singularValues_of_comp_adjoint_eq_id task.opMap.toLinearMap ?_ i
  have hadj : ∀ y : EuclideanSpace ℝ (Fin task.numSamples),
      LinearMap.adjoint task.opMap.toLinearMap y =
        ∑ j : Fin (Module.finrank ℝ Kᗮ),
          y j • ((stdOrthonormalBasis ℝ Kᗮ) j : EuclideanSpace ℝ (Fin d)) := by
    intro y
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [LinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hz : (task.opMap.toLinearMap z) j =
        ⟪((stdOrthonormalBasis ℝ Kᗮ) j : EuclideanSpace ℝ (Fin d)), z⟫_ℝ := by
      change (task.opMap z) j = _
      rw [RegressionTask.opMap_apply]
      exact submoduleMatrix_toEuclideanLin_apply K z j
    rw [real_inner_smul_left, ← hz, RCLike.inner_apply, conj_trivial, mul_comm]
  ext y j
  rw [LinearMap.comp_apply, LinearMap.id_apply, hadj, map_sum]
  have hsum : ∀ (f : Fin (Module.finrank ℝ Kᗮ) → EuclideanSpace ℝ (Fin task.numSamples)),
      (∑ l ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ Kᗮ))), f l) j =
        ∑ l : Fin (Module.finrank ℝ Kᗮ), (f l) j := fun f ↦ by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ Kᗮ))) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a) j + ·) ih
  rw [hsum]
  let j' : Fin (Module.finrank ℝ Kᗮ) := ⟨j.1, j.2⟩
  have hterm : ∀ l : Fin (Module.finrank ℝ Kᗮ),
      (task.opMap.toLinearMap
        (y ⟨l.1, l.2⟩ • ((stdOrthonormalBasis ℝ Kᗮ) l : EuclideanSpace ℝ (Fin d)))) j =
        if j' = l then y ⟨l.1, l.2⟩ else 0 := fun l ↦ by
    change ((task.opMap (y ⟨l.1, l.2⟩ •
      ((stdOrthonormalBasis ℝ Kᗮ) l : EuclideanSpace ℝ (Fin d))))) j = _
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, RegressionTask.opMap_apply]
    change _ * ((submoduleMatrix K).toEuclideanLin
      ((stdOrthonormalBasis ℝ Kᗮ) l : EuclideanSpace ℝ (Fin d))) j' = _
    rw [submoduleMatrix_toEuclideanLin_apply]
    have horth : ⟪((stdOrthonormalBasis ℝ Kᗮ) j' : EuclideanSpace ℝ (Fin d)),
          ((stdOrthonormalBasis ℝ Kᗮ) l : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        if j' = l then 1 else 0 :=
      orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ Kᗮ).orthonormal j' l
    rw [horth]
    split_ifs with hjl <;> ring
  have hterm' : ∀ l : Fin (Module.finrank ℝ Kᗮ),
      (task.opMap.toLinearMap
        (y l • ((stdOrthonormalBasis ℝ Kᗮ) l : EuclideanSpace ℝ (Fin d)))) j =
        if j' = l then y ⟨l.1, l.2⟩ else 0 := fun l ↦ hterm l
  simp_rw [hterm']
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

theorem regressionTask_of_submodule_mem_taskCollectionSet {T d : ℕ}
    (K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : ‖w_star‖ ≤ 1) :
    (fun m ↦ regressionTask_of_submodule (K m) w_star) ∈ taskCollectionSet T d := by
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_iff,
    isJointlyRealizable_iff]
  exact ⟨fun m ↦ regressionTask_of_submodule_norm_designMatrix_le_one (K m) w_star,
    ⟨w_star, hw, fun m ↦ regressionTask_of_submodule_opMap_self (K m) w_star⟩⟩

theorem forgetting_regressionTask_of_submodule {T d : ℕ} (τ : ℕ → Fin T)
    (K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (w_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    forgetting τ (fun m ↦ regressionTask_of_submodule (K m) w_star) k =
      (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (K (τ t)).starProjection)
          (prefixProd (fun s ↦ (K (τ s)).starProjection) k w_star)‖ ^ 2 := by
  have hw : ∀ m : Fin T, (regressionTask_of_submodule (K m) w_star).opMap w_star =
      (regressionTask_of_submodule (K m) w_star).labels :=
    fun m ↦ regressionTask_of_submodule_opMap_self (K m) w_star
  rw [forgetting_eq_sum_opMap_iterNullProj τ hw k]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfun : (fun s ↦ (regressionTask_of_submodule (K (τ s)) w_star).nullProj) =
      fun s ↦ (K (τ s)).starProjection :=
    funext fun s ↦ regressionTask_of_submodule_nullProj (K (τ s)) w_star
  have hiter : iterNullProj τ (fun m ↦ regressionTask_of_submodule (K m) w_star) k =
      prefixProd (fun s ↦ (K (τ s)).starProjection) k := by
    rw [iterNullProj_def, hfun]
  rw [hiter, regressionTask_of_submodule_norm_opMap_apply_sq]

/-- One-sided operator-norm bound of Eq. (`eq:forgetting-projection`). -/
theorem worstCaseForgetting_le_opNorm_sum {T d : ℕ} (τ : ℕ → Fin T) (k : ℕ) :
    worstCaseForgetting d τ k ≤
      sSup {r : ℝ | ∃ P : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        r = (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection) ∘L
            prefixProd (fun s ↦ (P (τ s)).starProjection) k‖ ^ 2} := by
  rw [worstCaseForgetting_def]
  obtain ⟨S₀, hS₀⟩ := nonempty_taskCollectionSet T d
  refine csSup_le ⟨forgetting τ S₀ k, ⟨S₀, hS₀, rfl⟩⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
  rcases hS with ⟨hB, hR⟩
  rw [isJointlyRealizable_iff] at hR
  rcases hR with ⟨w_star, hw1, hw⟩
  let P : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun m ↦ (S m).nullSpace
  have hbdd : BddAbove {r : ℝ | ∃ P : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      r = (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection) ∘L
          prefixProd (fun s ↦ (P (τ s)).starProjection) k‖ ^ 2} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (Q (τ t)).starProjection) ∘L
            prefixProd (fun s ↦ (Q (τ s)).starProjection) k‖ ^ 2
          ≤ (k : ℝ)⁻¹ * ∑ _ ∈ Finset.range k, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg k))
            refine pow_le_one₀ (norm_nonneg _) ?_
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
            rw [ContinuousLinearMap.comp_apply, ← Submodule.starProjection_orthogonal]
            have h1 := (Q (τ t))ᗮ.norm_starProjection_apply_le
              (prefixProd (fun s ↦ (Q (τ s)).starProjection) k u)
            have h2 := norm_prefixProd_apply_le (fun s ↦ (Q (τ s)).starProjection)
              (fun s v ↦ (Q (τ s)).norm_starProjection_apply_le v) k u
            simpa using h1.trans h2
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hk.ne')]
  refine le_trans ?_ (le_csSup hbdd ⟨P, rfl⟩)
  refine (forgetting_le_sum_id_sub_nullProj τ hB hw k).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  have hfun : (fun s ↦ (S (τ s)).nullProj) = fun s ↦ (P (τ s)).starProjection :=
    funext fun s ↦ (S (τ s)).nullProj_eq_starProjection
  have hprod : iterNullProj τ S k = prefixProd (fun s ↦ (P (τ s)).starProjection) k := by
    rw [iterNullProj_def, hfun]
  have hp : (S (τ t)).nullProj = (P (τ t)).starProjection :=
    (S (τ t)).nullProj_eq_starProjection
  rw [hprod, hp]
  have hle := ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection) ∘L
    prefixProd (fun s ↦ (P (τ s)).starProjection) k).le_opNorm w_star
  have hmul : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection) ∘L
      prefixProd (fun s ↦ (P (τ s)).starProjection) k‖ * ‖w_star‖ ≤
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection) ∘L
        prefixProd (fun s ↦ (P (τ s)).starProjection) k‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hw1
  exact pow_le_pow_left₀ (norm_nonneg _) (hle.trans hmul) 2

/-- Repaired exact supremum formulation of Eq. (`eq:forgetting-projection`): the supremum over
unit vectors `w` sits outside the average over seen tasks. -/
theorem worstCaseForgetting_eq_vector_sup {T d : ℕ} (τ : ℕ → Fin T) (k : ℕ) :
    worstCaseForgetting d τ k =
      sSup {r : ℝ | ∃ (P : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (w : EuclideanSpace ℝ (Fin d)), ‖w‖ ≤ 1 ∧
          r = (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection)
              (prefixProd (fun s ↦ (P (τ s)).starProjection) k w)‖ ^ 2} := by
  let R := {r : ℝ | ∃ (P : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (w : EuclideanSpace ℝ (Fin d)), ‖w‖ ≤ 1 ∧
        r = (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection)
            (prefixProd (fun s ↦ (P (τ s)).starProjection) k w)‖ ^ 2}
  have hR_ne : R.Nonempty := ⟨0, fun _ ↦ ⊥, 0, by simp, by simp⟩
  have hR_bdd : BddAbove R := by
    refine ⟨1, ?_⟩
    rintro _ ⟨P, w, hw, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · calc (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (P (τ t)).starProjection)
            (prefixProd (fun s ↦ (P (τ s)).starProjection) k w)‖ ^ 2
          ≤ (k : ℝ)⁻¹ * ∑ _ ∈ Finset.range k, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg k))
            rw [← Submodule.starProjection_orthogonal]
            have h1 := ((P (τ t))ᗮ.norm_starProjection_apply_le _).trans
              (norm_prefixProd_apply_le _ (fun s v ↦ (P (τ s)).norm_starProjection_apply_le v) k w)
            exact pow_le_one₀ (norm_nonneg _) (h1.trans hw)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hk.ne')]
  apply le_antisymm
  · rw [worstCaseForgetting_def]
    obtain ⟨S₀, hS₀⟩ := nonempty_taskCollectionSet T d
    refine csSup_le ⟨forgetting τ S₀ k, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
    rcases hS with ⟨hB, hR⟩
    rw [isJointlyRealizable_iff] at hR
    rcases hR with ⟨w_star, hw1, hw⟩
    refine le_trans (forgetting_le_sum_id_sub_nullProj τ hB hw k) (le_csSup hR_bdd ?_)
    refine ⟨fun m ↦ (S m).nullSpace, w_star, hw1, ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfun : (fun s ↦ (S (τ s)).nullProj) = fun s ↦ (S (τ s)).nullSpace.starProjection :=
      funext fun s ↦ (S (τ s)).nullProj_eq_starProjection
    have hprod : iterNullProj τ S k =
        prefixProd (fun s ↦ (S (τ s)).nullSpace.starProjection) k := by
      rw [iterNullProj_def, hfun]
    rw [hprod, (S (τ t)).nullProj_eq_starProjection]
  · refine csSup_le hR_ne ?_
    rintro _ ⟨P, w, hw, rfl⟩
    rw [← forgetting_regressionTask_of_submodule τ P w k, worstCaseForgetting_def]
    exact le_csSup (bddAbove_forgetting_image d τ k)
      ⟨_, regressionTask_of_submodule_mem_taskCollectionSet P hw, rfl⟩

/-! ### Appendix A.2 and Appendix A.3.1 auxiliary inequalities -/

/-- Lemma `lem:square_ineq` (`90_supplement.tex:69–94`): squared norm of a finite sum is at most
`card * ∑ ‖x_i‖²`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have hdiff : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_sum : ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, RCLike.re ⟪x i, x j⟫_𝕜 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), sum_inner]
    simp_rw [inner_sum, map_sum]
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 - ‖∑ i ∈ s, x i‖ ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, (‖x i‖ ^ 2 - 2 * RCLike.re ⟪x i, x j⟫_𝕜 + ‖x j‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact norm_sub_sq (𝕜 := 𝕜) (x i) (x j)
      _ = (∑ i ∈ s, ∑ _ ∈ s, ‖x i‖ ^ 2) -
            (∑ i ∈ s, ∑ j ∈ s, 2 * RCLike.re ⟪x i, x j⟫_𝕜) +
            (∑ _ ∈ s, ∑ j ∈ s, ‖x j‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 - 2 * ‖∑ i ∈ s, x i‖ ^ 2 +
            (s.card : ℝ) * ∑ j ∈ s, ‖x j‖ ^ 2 := by
          congr 1
          · congr 1
            · simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            · rw [hnorm_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
          · rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 - ‖∑ i ∈ s, x i‖ ^ 2) := by ring
  linarith

/-- Lemma `lem:forgetting_lower_bound` (`90c_forgetting.tex:5–45`): lower bound on forgetting
for rank `(d - 1)` tasks. -/
theorem forgetting_ge_of_rank_eq_dim_sub_one {T d : ℕ} (hd : 2 ≤ d) (hT : 0 < T)
    (τ : ℕ → Fin T) {S : Fin T → RegressionTask d} (hrank : ∀ m : Fin T, (S m).rank = d - 1)
    {v : Fin T → EuclideanSpace ℝ (Fin d)} (hv_norm : ∀ m : Fin T, ‖v m‖ = 1)
    (hv_mem : ∀ m : Fin T, v m ∈ (S m).nullSpace)
    {w_star : EuclideanSpace ℝ (Fin d)} (hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels)
    {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      fun m : Fin T ↦ (S m).opMap.toLinearMap.singularValues (d - 2) ^ 2) *
        ⟪v (τ 0), w_star⟫_ℝ ^ 2 * (k : ℝ)⁻¹ *
        (∏ i ∈ Finset.range (k - 1), ⟪v (τ i), v (τ (i + 1))⟫_ℝ ^ 2) *
        ∑ j ∈ Finset.range (k - 1), (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2) ≤
      forgetting τ S k := by
  have hneT : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  set smin : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun m : Fin T ↦ (S m).opMap.toLinearMap.singularValues (d - 2) ^ 2
  have hsmin_nn : 0 ≤ smin :=
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun m _ ↦ sq_nonneg _
  have hnull_eq : ∀ m : Fin T, (S m).nullSpace = ℝ ∙ v m := fun m ↦ by
    have hfin : Module.finrank ℝ (S m).nullSpace = 1 := by
      have h1 := (S m).rank_add_finrank_nullSpace
      rw [hrank m] at h1
      omega
    have hspan_le : ℝ ∙ v m ≤ (S m).nullSpace :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_mem m))
    have hne : v m ≠ 0 := by intro h0; simpa [h0] using hv_norm m
    have hfin_span : Module.finrank ℝ (ℝ ∙ v m) = 1 := finrank_span_singleton hne
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin, hfin_span])).symm
  have hproj_eq : ∀ (m : Fin T) (x : EuclideanSpace ℝ (Fin d)),
      (S m).nullProj x = ⟪v m, x⟫_ℝ • v m := fun m x ↦ by
    rw [(S m).nullProj_eq_starProjection, hnull_eq m]
    have hmem : ⟪v m, x⟫_ℝ • v m ∈ ℝ ∙ v m := Submodule.mem_span_singleton.mpr ⟨⟪v m, x⟫_ℝ, rfl⟩
    have horth : x - ⟪v m, x⟫_ℝ • v m ∈ (ℝ ∙ v m)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm m, one_pow,
        mul_one, real_inner_comm x (v m), sub_self]
    have hadd := congr_arg (ℝ ∙ v m).starProjection (sub_add_cancel x (⟪v m, x⟫_ℝ • v m))
    rw [map_add, (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ v m)).mpr horth, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hmem] at hadd
    exact hadd.symm
  have hsv_lb : ∀ (m : Fin T) (u : EuclideanSpace ℝ (Fin d)),
      smin * ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) u‖ ^ 2 ≤
        ‖(S m).opMap u‖ ^ 2 := fun m u ↦ by
    rw [norm_opMap_apply_sq_eq_singularValues_sum,
      norm_id_sub_nullProj_apply_sq_eq_singularValues_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (S m).opMap.toLinearMap.singularValues i = 0
    · simp only [hi, ↓reduceIte]
      norm_num
    · simp only [hi, ↓reduceIte]
      have hlt : (i : ℕ) < d - 1 := by
        have hlt_range :
            (i : ℕ) < Module.finrank ℝ (LinearMap.range (S m).opMap.toLinearMap) := by
          by_contra hnot
          exact hi (((S m).opMap.toLinearMap.singularValues_eq_zero_iff_le_finrank_range).mpr
            (not_lt.mp hnot))
        have hrank_eq : Module.finrank ℝ (LinearMap.range (S m).opMap.toLinearMap) = d - 1 := by
          rw [← hrank m, (S m).rank_eq_finrank_range_opMap]
        omega
      have hsmin_le : smin ≤ (S m).opMap.toLinearMap.singularValues (d - 2) ^ 2 :=
        Finset.inf'_le (f := fun m' : Fin T ↦ (S m').opMap.toLinearMap.singularValues (d - 2) ^ 2)
          (Finset.mem_univ m)
      have hmono : (S m).opMap.toLinearMap.singularValues (d - 2) ^ 2 ≤
          (S m).opMap.toLinearMap.singularValues i ^ 2 :=
        LinearMap.sq_singularValues_antitone (S m).opMap.toLinearMap (by omega : (i : ℕ) ≤ d - 2)
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hsmin_le.trans hmono) (sq_nonneg _)
  have hiter : ∀ n : ℕ, iterNullProj τ S (n + 1) w_star =
      (⟪v (τ 0), w_star⟫_ℝ * ∏ i ∈ Finset.range n, ⟪v (τ i), v (τ (i + 1))⟫_ℝ) • v (τ n) := by
    intro n
    induction n with
    | zero =>
      rw [iterNullProj_succ, ContinuousLinearMap.comp_apply, iterNullProj_zero,
        ContinuousLinearMap.id_apply, hproj_eq, Finset.range_zero, Finset.prod_empty, mul_one]
    | succ n ih =>
      rw [iterNullProj_succ, ContinuousLinearMap.comp_apply, ih, hproj_eq,
        real_inner_smul_right, Finset.prod_range_succ, real_inner_comm (v (τ (n + 1)))]
      congr 1
      ring
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel hk
  set α : ℝ := ⟪v (τ 0), w_star⟫_ℝ * ∏ i ∈ Finset.range (k - 1), ⟪v (τ i), v (τ (i + 1))⟫_ℝ
  have hiter_k : iterNullProj τ S k w_star = α • v (τ (k - 1)) := by
    simpa [hk_succ] using hiter (k - 1)
  have hunit_res : ∀ j : ℕ,
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ j)).nullProj)
        (v (τ (k - 1)))‖ ^ 2 = 1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2 := fun j ↦ by
    rw [sub_apply, ContinuousLinearMap.id_apply, hproj_eq,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, hv_norm (τ (k - 1)), hv_norm (τ j),
      Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm (v (τ (k - 1)))]
    ring
  have hres_sq : ∀ j : ℕ,
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ j)).nullProj)
        (iterNullProj τ S k w_star)‖ ^ 2 =
        α ^ 2 * (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2) := fun j ↦ by
    rw [hiter_k, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hunit_res j]
  have hα_sq : α ^ 2 = ⟪v (τ 0), w_star⟫_ℝ ^ 2 *
      ∏ i ∈ Finset.range (k - 1), ⟪v (τ i), v (τ (i + 1))⟫_ℝ ^ 2 := by
    dsimp [α]
    rw [mul_pow, Finset.prod_pow]
  have hsum_ge : smin * α ^ 2 *
      ∑ j ∈ Finset.range (k - 1), (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2) ≤
      ∑ t ∈ Finset.range k, ‖(S (τ t)).opMap (iterNullProj τ S k w_star)‖ ^ 2 := by
    calc smin * α ^ 2 * ∑ j ∈ Finset.range (k - 1), (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2)
        = ∑ j ∈ Finset.range (k - 1), smin * (α ^ 2 * (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ Finset.range (k - 1),
            smin * ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ j)).nullProj)
              (iterNullProj τ S k w_star)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hres_sq j]
      _ ≤ ∑ t ∈ Finset.range k,
            smin * ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ t)).nullProj)
              (iterNullProj τ S k w_star)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le k 1))
            (fun _ _ _ ↦ mul_nonneg hsmin_nn (sq_nonneg _))
      _ ≤ ∑ t ∈ Finset.range k, ‖(S (τ t)).opMap (iterNullProj τ S k w_star)‖ ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ hsv_lb (τ t) (iterNullProj τ S k w_star)
  rw [forgetting_eq_sum_opMap_iterNullProj τ hw k]
  calc smin * ⟪v (τ 0), w_star⟫_ℝ ^ 2 * (k : ℝ)⁻¹ *
        (∏ i ∈ Finset.range (k - 1), ⟪v (τ i), v (τ (i + 1))⟫_ℝ ^ 2) *
        ∑ j ∈ Finset.range (k - 1), (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2)
      = (k : ℝ)⁻¹ * (smin * α ^ 2 *
          ∑ j ∈ Finset.range (k - 1), (1 - ⟪v (τ j), v (τ (k - 1))⟫_ℝ ^ 2)) := by
        rw [hα_sq]; ring
    _ ≤ (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, ‖(S (τ t)).opMap (iterNullProj τ S k w_star)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg k))

/-- Rank-one SGD step equivalence (`02_setting.tex:346–353`, `05b_other_orderings.tex:133–138`):
for a single-sample task with feature vector `x ≠ 0`, `fitStep` equals the SGD step with step
size `‖x‖⁻²`. -/
theorem fitStep_singleSample_eq {d : ℕ} (task : RegressionTask d) (hn : task.numSamples = 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ u : EuclideanSpace ℝ (Fin d), task.opMap u ⟨0, hn ▸ Nat.zero_lt_one⟩ = ⟪x, u⟫_ℝ)
    (hx0 : x ≠ 0) (w : EuclideanSpace ℝ (Fin d)) :
    fitStep task w =
      w + ((task.labels ⟨0, hn ▸ Nat.zero_lt_one⟩ - ⟪x, w⟫_ℝ) / ‖x‖ ^ 2) • x := by
  let i0 : Fin task.numSamples := ⟨0, hn ▸ Nat.zero_lt_one⟩
  let w_cand : EuclideanSpace ℝ (Fin d) :=
    w + ((task.labels i0 - ⟪x, w⟫_ℝ) / ‖x‖ ^ 2) • x
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
  have hcand_sol : task.opMap w_cand = task.labels := by
    ext i
    have hi : i = i0 := Fin.ext (by omega)
    subst hi
    change (task.opMap w_cand) i0 = task.labels i0
    dsimp [w_cand]
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx w, hx x,
      real_inner_self_eq_norm_sq]
    field_simp [hnorm]
    ring
  have hmin := fitStep_isUniqueMinDist task ⟨w_cand, hcand_sol⟩ w
  have hfit_sol : task.opMap (fitStep task w) = task.labels := by
    simpa [RegressionTask.mem_solutionSet_iff] using hmin.1
  have huniq := hmin.2 w_cand (by simpa [RegressionTask.mem_solutionSet_iff] using hcand_sol)
  have horth_x : ⟪x, fitStep task w - w_cand⟫_ℝ = 0 := by
    rw [inner_sub_right, ← hx (fitStep task w), ← hx w_cand, hfit_sol, hcand_sol, sub_self]
  have horth_diff : ⟪w_cand - w, fitStep task w - w_cand⟫_ℝ = 0 := by
    have hsub : w_cand - w = ((task.labels i0 - ⟪x, w⟫_ℝ) / ‖x‖ ^ 2) • x := by
      dsimp [w_cand]; abel
    rw [hsub, real_inner_smul_left, horth_x, mul_zero]
  have hpyth : ‖fitStep task w - w‖ ^ 2 =
      ‖w_cand - w‖ ^ 2 + ‖fitStep task w - w_cand‖ ^ 2 := by
    have hsplit : fitStep task w - w = (w_cand - w) + (fitStep task w - w_cand) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth_diff]
    ring
  have hle_sq : ‖w_cand - w‖ ^ 2 ≤ ‖fitStep task w - w‖ ^ 2 := by
    nlinarith [sq_nonneg ‖fitStep task w - w_cand‖]
  have hle : ‖w_cand - w‖ ≤ ‖fitStep task w - w‖ := by
    nlinarith [norm_nonneg (w_cand - w), norm_nonneg (fitStep task w - w)]
  exact (huniq.2 hle).symm

end ProjectiveDynamics

end Papers.arxiv_2205_09588
