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

public import Papers.arxiv_2205_09588.CyclicUpperBounds

/-!
# Average Rank, Trace Bounds, and Finite-Product Measure Bridge

This module provides the foundational lemmas for Section 6 / Section 5.2
(`05b_other_orderings.tex`) and Appendix D (`94_sec6.tex`) of `arXiv:2205.09588v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): average task rank,
Frobenius/trace projection inequalities, the finite-prefix pushforward bridge for
`uniformTaskOrderingMeasure`, and the random-projection operator trace bound
`expected_avg_norm_sq_le`.

## Main declarations

* `Papers.arxiv_2205_09588.avgRank`: average task rank `(1 / T) ∑_m rank(X_m)` and bounds
  `avgRank_nonneg`, `avgRank_le_dim`.
* `Papers.arxiv_2205_09588.norm_sq_le_trace_adjoint_comp_self`,
  `Papers.arxiv_2205_09588.trace_starProjection_comp_le_of_isPositive`,
  `Papers.arxiv_2205_09588.trace_id_sub_nullProj`,
  `Papers.arxiv_2205_09588.trace_nullProj`: Frobenius/trace bounds and projection traces.
* `Papers.arxiv_2205_09588.finPrefix`,
  `Papers.arxiv_2205_09588.map_finPrefix_uniformTaskOrderingMeasure`,
  `Papers.arxiv_2205_09588.integral_uniformTaskOrderingMeasure_fin_eq_sum`,
  `Papers.arxiv_2205_09588.integral_uniformTaskOrderingMeasure_finPrefix_eq_sum`: finite-prefix
  bridge from `uniformTaskOrderingMeasure T` on `ℕ → Fin T` to uniform product sums.
* `Papers.arxiv_2205_09588.randProdOp`, `Papers.arxiv_2205_09588.resOp`,
  `Papers.arxiv_2205_09588.randProdOp_split_at`, `Papers.arxiv_2205_09588.randProdOp_removeNth`,
  `Papers.arxiv_2205_09588.expected_avg_norm_sq_le`: random-projection product operator,
  average squared residual norm bound `(d - r̄) / ℓ` (`eq:expected-average`–`eq:trace_bound`).

## Source correspondence

* `05b_other_orderings.tex`: `thm:expected_forgetting` setup.
* `94_sec6.tex`: trace and projection bounds (lines 137–285).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### Average rank of a task collection -/

section AverageRank

/-- Average rank `r̄ = (1 / T) ∑_{m=0}^{T-1} rank(X_m)` of a `T`-task collection `S`. -/
noncomputable def avgRank {T d : ℕ} (S : Fin T → RegressionTask d) : ℝ :=
  (T : ℝ)⁻¹ * ∑ m : Fin T, ((S m).rank : ℝ)

theorem avgRank_def {T d : ℕ} (S : Fin T → RegressionTask d) :
    avgRank S = (T : ℝ)⁻¹ * ∑ m : Fin T, ((S m).rank : ℝ) := by rfl

theorem avgRank_nonneg {T d : ℕ} (S : Fin T → RegressionTask d) : 0 ≤ avgRank S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

theorem avgRank_le_dim {T d : ℕ} (hT : 0 < T) (S : Fin T → RegressionTask d) :
    avgRank S ≤ d := by
  have hsum : ∑ m : Fin T, ((S m).rank : ℝ) ≤ (T : ℝ) * (d : ℝ) :=
    (Finset.sum_le_sum fun m _ ↦ Nat.cast_le.mpr (S m).rank_le_dim).trans_eq (by simp)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc avgRank S = (T : ℝ)⁻¹ * ∑ m : Fin T, ((S m).rank : ℝ) := avgRank_def S
    _ ≤ (T : ℝ)⁻¹ * ((T : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = d := by field_simp [hT_pos.ne']

end AverageRank

/-! ### Trace and orthogonal-projection inequalities (`94_sec6.tex:137–256`) -/

section TraceAndProjections

private theorem trace_eq_sum_inner_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ E) (A : E →L[ℝ] E) :
    LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = ∑ i : Fin m, ⟪b i, A (b i)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl

private theorem trace_adjoint_comp_self_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    0 ≤ LinearMap.trace ℝ E ((A.adjoint ∘L A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  rw [trace_eq_sum_inner_orthonormalBasis (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_self_nonneg

private theorem symm_eigenvector_clm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hsymm : (M : E →ₗ[ℝ] E).IsSymmetric) (i : Fin (Module.finrank ℝ E)) :
    M (hsymm.eigenvectorBasis rfl i) =
      hsymm.eigenvalues rfl i • hsymm.eigenvectorBasis rfl i := by
  change (M : E →ₗ[ℝ] E) (hsymm.eigenvectorBasis rfl i) = _
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsymm.apply_eigenvectorBasis rfl i

private theorem symm_eigenvector_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hsymm : (M : E →ₗ[ℝ] E).IsSymmetric) (i : Fin (Module.finrank ℝ E)) :
    ⟪hsymm.eigenvectorBasis rfl i, M (hsymm.eigenvectorBasis rfl i)⟫_ℝ =
      hsymm.eigenvalues rfl i := by
  rw [symm_eigenvector_clm_apply hsymm i, real_inner_smul_right,
    real_inner_self_eq_norm_sq, (hsymm.eigenvectorBasis rfl).norm_eq_one, one_pow, mul_one]

/-- Frobenius/spectral inequality `‖A‖² ≤ tr(A^* A)` for finite-dimensional operators
(`94_sec6.tex:137`). -/
theorem norm_sq_le_trace_adjoint_comp_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    ‖A‖ ^ 2 ≤ LinearMap.trace ℝ E ((A.adjoint ∘L A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  let M : E →L[ℝ] E := A.adjoint ∘L A
  let tr : ℝ := LinearMap.trace ℝ E (M : E →ₗ[ℝ] E)
  have htr_nn : 0 ≤ tr := trace_adjoint_comp_self_nonneg A
  have hsymm : (M : E →ₗ[ℝ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp <| by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
  let b := hsymm.eigenvectorBasis rfl
  let μ := hsymm.eigenvalues rfl
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
    dsimp [μ]; rw [← symm_eigenvector_inner hsymm i]
    change 0 ≤ ⟪b i, A.adjoint (A (b i))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]; exact real_inner_self_nonneg
  have htr_sum : tr = ∑ i, μ i := by
    dsimp [tr]; rw [trace_eq_sum_inner_orthonormalBasis b]
    exact Finset.sum_congr rfl fun i _ ↦ symm_eigenvector_inner hsymm i
  have hop : ‖A‖ ≤ Real.sqrt tr := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg tr) fun v ↦ ?_
    have hv_repr : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    have hMv : M v = ∑ i, (μ i * ⟪b i, v⟫_ℝ) • b i := by
      conv_lhs => rw [hv_repr, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, symm_eigenvector_clm_apply hsymm i, smul_smul, mul_comm]
    have hAv_sq : ‖A v‖ ^ 2 = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := by
      have h1 : ‖A v‖ ^ 2 = ⟪v, M v⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        change _ = ⟪v, A.adjoint (A v)⟫_ℝ
        rw [ContinuousLinearMap.adjoint_inner_right]
      calc ‖A v‖ ^ 2
          = ⟪∑ i, ⟪b i, v⟫_ℝ • b i, ∑ i, (μ i * ⟪b i, v⟫_ℝ) • b i⟫_ℝ := by
            rw [h1]; exact congrArg₂ (fun x y ↦ ⟪x, y⟫_ℝ) hv_repr hMv
        _ = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := by
            rw [b.orthonormal.inner_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [conj_trivial]; ring
    have hparseval : ∑ i, ⟪b i, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
      have hp := b.sum_inner_mul_inner v v
      simp only [real_inner_self_eq_norm_sq] at hp
      rw [← hp]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v (b i), sq]
    have hsq : ‖A v‖ ^ 2 ≤ (Real.sqrt tr * ‖v‖) ^ 2 := by
      calc ‖A v‖ ^ 2 = ∑ i, μ i * ⟪b i, v⟫_ℝ ^ 2 := hAv_sq
        _ ≤ ∑ i, tr * ⟪b i, v⟫_ℝ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (htr_sum ▸ Finset.single_le_sum (fun j _ ↦ hμ_nn j) (Finset.mem_univ i))
              (sq_nonneg _)
        _ = (Real.sqrt tr * ‖v‖) ^ 2 := by
            rw [← Finset.mul_sum, hparseval, mul_pow, Real.sq_sqrt htr_nn]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg tr) (norm_nonneg v))).2
  exact (pow_le_pow_left₀ (norm_nonneg A) hop 2).trans_eq (Real.sq_sqrt htr_nn)

/-- Trace monotonicity under orthogonal projection sandwiching (`94_sec6.tex:190–208`):
if `M` is positive (`∀ v, 0 ≤ ⟪v, M v⟫_ℝ`), then `tr(P_K M P_K) ≤ tr(M)`. -/
theorem trace_starProjection_comp_le_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : E →L[ℝ] E}
    (hM_psd : ∀ v : E, 0 ≤ ⟪v, M v⟫_ℝ) (K : Submodule ℝ E) :
    LinearMap.trace ℝ E ((K.starProjection ∘L M ∘L K.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤
      LinearMap.trace ℝ E (M : E →ₗ[ℝ] E) := by
  let P : E →L[ℝ] E := K.starProjection
  have hP_symm : (P : E →ₗ[ℝ] E).IsSymmetric := K.starProjection_isSymmetric
  let b := hP_symm.eigenvectorBasis rfl
  let μ := hP_symm.eigenvalues rfl
  have hPb : ∀ i, P (b i) = μ i • b i := fun i ↦ symm_eigenvector_clm_apply hP_symm i
  have hP_idem : P ∘L P = P := by
    rw [← ContinuousLinearMap.mul_def]; exact IsIdempotentElem.eq K.isIdempotentElem_starProjection
  have heig : ∀ i, μ i = 0 ∨ μ i = 1 := fun i ↦ by
    have hid : P (P (b i)) = P (b i) := congrArg (fun f : E →L[ℝ] E ↦ f (b i)) hP_idem
    have hPP : P (P (b i)) = (μ i * μ i) • b i := by rw [hPb i, map_smul, hPb i, smul_smul]
    have heq : (μ i * μ i) • b i = μ i • b i := by rw [← hPP, hid, hPb i]
    have hscal : μ i * μ i = μ i := smul_left_injective ℝ (b.toBasis.ne_zero i) heq
    exact (mul_eq_zero.mp (by linarith : μ i * (μ i - 1) = 0)).imp id sub_eq_zero.mp
  rw [trace_eq_sum_inner_orthonormalBasis b, trace_eq_sum_inner_orthonormalBasis b]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlhs : ⟪b i, (P ∘L M ∘L P) (b i)⟫_ℝ = μ i ^ 2 * ⟪b i, M (b i)⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← hP_symm.apply_clm (b i), hPb i, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hlhs]
  rcases heig i with h0 | h1
  · rw [h0, zero_pow (by decide : 2 ≠ 0), zero_mul]; exact hM_psd (b i)
  · rw [h1, one_pow, one_mul]

/-- `tr(I - P_m) = rank(X_m)` (`94_sec6.tex:251–252`). -/
theorem trace_id_sub_nullProj {d : ℕ} (task : RegressionTask d) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      (task.rank : ℝ) := by
  have hproj : LinearMap.IsProj task.rowSpace (task.rowSpace.starProjection :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ task.rowSpace.starProjection_apply_mem x,
      fun x hx ↦ task.rowSpace.starProjection_eq_self_iff.mpr hx⟩
  rw [task.id_sub_nullProj_eq_rowSpace_starProjection, hproj.trace, task.rank_eq_finrank_rowSpace]

/-- `tr(P_m) = d - rank(X_m)` (`94_sec6.tex:246–252`). -/
theorem trace_nullProj {d : ℕ} (task : RegressionTask d) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((task.nullProj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (d : ℝ) - (task.rank : ℝ) := by
  have hproj : LinearMap.IsProj task.nullSpace (task.nullSpace.starProjection :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    ⟨fun x ↦ task.nullSpace.starProjection_apply_mem x,
      fun x hx ↦ task.nullSpace.starProjection_eq_self_iff.mpr hx⟩
  rw [task.nullProj_eq_starProjection, hproj.trace]
  have hcast : (Module.finrank ℝ task.nullSpace : ℝ) + (task.rank : ℝ) = (d : ℝ) := by
    exact_mod_cast (Nat.add_comm (Module.finrank ℝ task.nullSpace) task.rank ▸
      task.rank_add_finrank_nullSpace)
  linarith

end TraceAndProjections

/-! ### Finite-prefix product-measure bridge -/

section ProductMeasureBridge

/-- Restrict an infinite task ordering `τ : ℕ → Fin T` to its first `N` tasks `Fin N → Fin T`. -/
def finPrefix {T : ℕ} (N : ℕ) (τ : ℕ → Fin T) : Fin N → Fin T := fun i ↦ τ i

@[simp]
theorem finPrefix_apply {T : ℕ} (N : ℕ) (τ : ℕ → Fin T) (i : Fin N) :
    finPrefix N τ i = τ i := by rfl

theorem measurable_finPrefix (T N : ℕ) : Measurable (finPrefix (T := T) N) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)

/-- Pushing forward `uniformTaskOrderingMeasure T` along `finPrefix N` yields the finite `N`-fold
product measure of `uniformTaskMeasure T`. -/
theorem map_finPrefix_uniformTaskOrderingMeasure (T N : ℕ) [NeZero T] :
    (uniformTaskOrderingMeasure T).map (finPrefix N) =
      Measure.pi (fun _ : Fin N ↦ uniformTaskMeasure T) := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_finPrefix T N) (MeasurableSet.univ_pi hs)]
  have hpre : finPrefix N ⁻¹' (Set.univ.pi s) =
      ⋂ i : Fin N, (fun τ : ℕ → Fin T ↦ τ (i : ℕ)) ⁻¹' s i := by ext τ; simp [finPrefix]
  have hind : iIndepFun (fun (i : Fin N) (τ : ℕ → Fin T) ↦ τ (i : ℕ))
      (uniformTaskOrderingMeasure T) :=
    (iIndepFun_uniformTaskOrderingMeasure T).precomp Fin.val_injective
  have hmeas_comap : ∀ i : Fin N,
      MeasurableSet[(inferInstance : MeasurableSpace (Fin T)).comap
        (fun τ : ℕ → Fin T ↦ τ (i : ℕ))]
        ((fun τ : ℕ → Fin T ↦ τ (i : ℕ)) ⁻¹' s i) := fun i ↦ ⟨s i, hs i, rfl⟩
  rw [hpre, hind.meas_iInter hmeas_comap]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap_i : (uniformTaskOrderingMeasure T).map (fun τ : ℕ → Fin T ↦ τ (i : ℕ)) =
      uniformTaskMeasure T := by
    refine Measure.ext_iff_singleton.mpr fun m ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply (i : ℕ)) (MeasurableSet.singleton m)]
    exact (uniformTaskOrderingMeasure_eval_eq T (i : ℕ) m).trans
      (uniformTaskMeasure_singleton T m).symm
  rw [← hmap_i, Measure.map_apply (measurable_pi_apply (i : ℕ)) (hs i)]

theorem integrable_finPrefix {T : ℕ} (hT : 0 < T) (N : ℕ) (g : (Fin N → Fin T) → ℝ) :
    Integrable (fun τ : ℕ → Fin T ↦ g (finPrefix N τ)) (uniformTaskOrderingMeasure T) := by
  have : NeZero T := ⟨hT.ne'⟩
  have hcomp : Measurable (fun τ : ℕ → Fin T ↦ g (finPrefix N τ)) :=
    (measurable_of_finite g).comp (measurable_finPrefix T N)
  refine Integrable.of_bound hcomp.aestronglyMeasurable (∑ p : Fin N → Fin T, ‖g p‖) ?_
  exact Filter.Eventually.of_forall fun τ ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (finPrefix N τ))

/-- Exact expectation formula for functions of the first `N` tasks under
`uniformTaskOrderingMeasure T`. -/
theorem integral_uniformTaskOrderingMeasure_fin_eq_sum {T : ℕ} (hT : 0 < T) (N : ℕ)
    (g : (Fin N → Fin T) → ℝ) :
    ∫ τ : ℕ → Fin T, g (fun i : Fin N ↦ τ i) ∂(uniformTaskOrderingMeasure T) =
      ((T ^ N : ℕ) : ℝ)⁻¹ * ∑ p : Fin N → Fin T, g p := by
  have : NeZero T := ⟨hT.ne'⟩
  have hmeas_g : Measurable g := measurable_of_finite g
  have hmap : ∫ τ : ℕ → Fin T, g (finPrefix N τ) ∂(uniformTaskOrderingMeasure T) =
      ∫ p : Fin N → Fin T, g p ∂((uniformTaskOrderingMeasure T).map (finPrefix N)) :=
    (integral_map (measurable_finPrefix T N).aemeasurable hmeas_g.aestronglyMeasurable).symm
  rw [show (fun τ : ℕ → Fin T ↦ g (fun i : Fin N ↦ τ i)) =
      (fun τ : ℕ → Fin T ↦ g (finPrefix N τ)) by rfl, hmap,
    map_finPrefix_uniformTaskOrderingMeasure T N]
  have hint : Integrable g (Measure.pi (fun _ : Fin N ↦ uniformTaskMeasure T)) :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable (∑ p : Fin N → Fin T, ‖g p‖)
      (Filter.Eventually.of_forall fun p ↦
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p))
  rw [integral_fintype hint]
  have hmass : ∀ p : Fin N → Fin T,
      (Measure.pi (fun _ : Fin N ↦ uniformTaskMeasure T)).real {p} = ((T ^ N : ℕ) : ℝ)⁻¹ :=
    fun p ↦ by
      have hsing : ({p} : Set (Fin N → Fin T)) = Set.univ.pi (fun i ↦ {p i}) := by
        ext q; simp [funext_iff]
      rw [Measure.real, hsing, Measure.pi_pi]
      simp only [uniformTaskMeasure_singleton, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.inv_pow, ← Nat.cast_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  calc ∑ p : Fin N → Fin T,
        (Measure.pi (fun _ : Fin N ↦ uniformTaskMeasure T)).real {p} • g p
      = ∑ p : Fin N → Fin T, ((T ^ N : ℕ) : ℝ)⁻¹ * g p :=
        Finset.sum_congr rfl fun p _ ↦ by rw [smul_eq_mul, hmass p]
    _ = ((T ^ N : ℕ) : ℝ)⁻¹ * ∑ p : Fin N → Fin T, g p := (Finset.mul_sum _ _ _).symm

theorem integral_uniformTaskOrderingMeasure_finPrefix_eq_sum {T : ℕ} (hT : 0 < T) (N : ℕ)
    (g : (Fin N → Fin T) → ℝ) :
    ∫ τ : ℕ → Fin T, g (finPrefix N τ) ∂(uniformTaskOrderingMeasure T) =
      ((T ^ N : ℕ) : ℝ)⁻¹ * ∑ p : Fin N → Fin T, g p := by
  have hfn : (fun τ : ℕ → Fin T ↦ g (finPrefix N τ)) =
      fun τ : ℕ → Fin T ↦ g (fun i : Fin N ↦ τ i) :=
    funext fun τ ↦ congrArg g (funext (finPrefix_apply N τ))
  rw [hfn]
  exact integral_uniformTaskOrderingMeasure_fin_eq_sum hT N g

end ProductMeasureBridge

/-! ### Random projection products and average operator-norm trace bound -/

section RandomTraceProductBound

/-- Product `P_{p(N-1)} ∘L ⋯ ∘L P_{p(0)}` of null-space projections along a finite tuple
`p : Fin N → Fin T`. -/
noncomputable def randProdOp {T d : ℕ} (S : Fin T → RegressionTask d) {N : ℕ}
    (p : Fin N → Fin T) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  prefixProd (fun i ↦ if h : i < N then (S (p ⟨i, h⟩)).nullProj else 0) N

theorem randProdOp_def {T d : ℕ} (S : Fin T → RegressionTask d) {N : ℕ}
    (p : Fin N → Fin T) :
    randProdOp S p =
      prefixProd (fun i ↦ if h : i < N then (S (p ⟨i, h⟩)).nullProj else 0) N := by rfl

theorem prefixProd_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : ℕ → (E →L[ℝ] E)) (N : ℕ) (hFG : ∀ i < N, F i = G i) :
    prefixProd F N = prefixProd G N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prefixProd_succ, prefixProd_succ, hFG N (Nat.lt_succ_self N),
      ih (fun i hi ↦ hFG i (Nat.lt_succ_of_lt hi))]

private theorem prefixProd_succ_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℕ → (E →L[ℝ] E)) (N : ℕ) :
    prefixProd F (N + 1) = prefixProd (fun j ↦ F (j + 1)) N ∘L F 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [prefixProd_succ, ih, ← ContinuousLinearMap.comp_assoc, prefixProd_succ]

theorem randProdOp_zero {T d : ℕ} (S : Fin T → RegressionTask d) (p : Fin 0 → Fin T) :
    randProdOp S p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  simp [randProdOp_def]

theorem randProdOp_eq_id {T d N : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin N → Fin T) (hN : N = 0) :
    randProdOp S p = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  subst hN; exact randProdOp_zero S p

theorem randProdOp_snoc {T d N : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin N → Fin T) (m : Fin T) :
    randProdOp S (Fin.snoc (α := fun _ ↦ Fin T) p m) = (S m).nullProj ∘L randProdOp S p := by
  rw [randProdOp_def, prefixProd_succ]
  congr 1
  · simp only [Nat.lt_succ_self, ↓reduceDIte]
    change (S (Fin.snoc (α := fun _ ↦ Fin T) p m (Fin.last N))).nullProj = _
    rw [Fin.snoc_last]
  · rw [randProdOp_def]
    refine prefixProd_congr _ _ N fun i hi ↦ ?_
    simp only [hi, Nat.lt_succ_of_lt hi, ↓reduceDIte]
    change (S (Fin.snoc (α := fun _ ↦ Fin T) p m (⟨i, hi⟩ : Fin N).castSucc)).nullProj = _
    rw [Fin.snoc_castSucc]

private theorem randProdOp_cons {T d N : ℕ} (S : Fin T → RegressionTask d)
    (m : Fin T) (p : Fin N → Fin T) :
    randProdOp S (Fin.cons (α := fun _ ↦ Fin T) m p) = randProdOp S p ∘L (S m).nullProj := by
  rw [randProdOp_def, prefixProd_succ_left]
  congr 1
  rw [randProdOp_def]
  refine prefixProd_congr _ _ N fun j hj ↦ ?_
  simp only [hj, Nat.succ_lt_succ hj, ↓reduceDIte]
  change (S (Fin.cons (α := fun _ ↦ Fin T) m p (⟨j, hj⟩ : Fin N).succ)).nullProj = _
  rw [Fin.cons_succ]

theorem norm_randProdOp_le_one {T d N : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin N → Fin T) : ‖randProdOp S p‖ ≤ 1 := by
  rw [randProdOp_def]
  refine norm_prefixProd_le_one _ (fun i ↦ ?_) N
  split_ifs
  · exact (S _).norm_nullProj_le_one
  · simp

theorem iterNullProj_eq_randProdOp {T d : ℕ} (τ : ℕ → Fin T)
    (S : Fin T → RegressionTask d) (N : ℕ) :
    iterNullProj τ S N = randProdOp S (finPrefix N τ) := by
  rw [iterNullProj_def, randProdOp_def]
  exact prefixProd_congr _ _ N fun i hi ↦ by simp [hi, finPrefix_apply]

/-- Residual-projection product operator `(I - P_m) P_{p(N-1)} ⋯ P_{p(0)}`. -/
noncomputable def resOp {T d : ℕ} (S : Fin T → RegressionTask d) (m : Fin T) {N : ℕ}
    (p : Fin N → Fin T) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) ∘L randProdOp S p

theorem resOp_def {T d : ℕ} (S : Fin T → RegressionTask d) (m : Fin T) {N : ℕ}
    (p : Fin N → Fin T) :
    resOp S m p =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) ∘L randProdOp S p := by
  rfl

private noncomputable def projGramTrace {T d N : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin N → Fin T) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    ((randProdOp S p).adjoint ∘L randProdOp S p :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

private noncomputable def resGramTrace {T d N : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin N → Fin T) (m : Fin T) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    ((resOp S m p).adjoint ∘L resOp S m p :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

private theorem resOp_adjoint_comp_self {T d N : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin N → Fin T) (m : Fin T) :
    (resOp S m p).adjoint ∘L resOp S m p =
      (randProdOp S p).adjoint ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) ∘L
        randProdOp S p := by
  let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj
  have hQ_eq : Q = (S m).rowSpace.starProjection :=
    (S m).id_sub_nullProj_eq_rowSpace_starProjection
  have hQ_adj : Q.adjoint = Q := by
    rw [hQ_eq]; exact isSelfAdjoint_iff.mp (isSelfAdjoint_starProjection (S m).rowSpace)
  have hQ_idem : Q ∘L Q = Q := by
    rw [hQ_eq, ← ContinuousLinearMap.mul_def]
    exact IsIdempotentElem.eq (S m).rowSpace.isIdempotentElem_starProjection
  dsimp [resOp]
  rw [ContinuousLinearMap.adjoint_comp, hQ_adj, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc Q Q (randProdOp S p), hQ_idem]

private def finConsEquiv (T N : ℕ) : Fin T × (Fin N → Fin T) ≃ (Fin (N + 1) → Fin T) where
  toFun x := Fin.cons (α := fun _ ↦ Fin T) x.1 x.2
  invFun p := (p 0, Fin.tail p)
  left_inv x := by
    rcases x with ⟨m, q⟩
    refine Prod.ext ?_ (funext fun i ↦ ?_) <;> dsimp only
    · exact Fin.cons_zero (α := fun _ ↦ Fin T) m q
    · exact Fin.cons_succ (α := fun _ ↦ Fin T) m q i
  right_inv p := Fin.cons_self_tail p

private def finSnocEquiv (T N : ℕ) : (Fin N → Fin T) × Fin T ≃ (Fin (N + 1) → Fin T) where
  toFun x := Fin.snoc (α := fun _ ↦ Fin T) x.1 x.2
  invFun p := (Fin.init p, p (Fin.last N))
  left_inv x := by
    rcases x with ⟨q, m⟩
    refine Prod.ext (funext fun i ↦ ?_) ?_ <;> dsimp only
    · exact Fin.snoc_castSucc (α := fun _ ↦ Fin T) m q i
    · exact Fin.snoc_last (α := fun _ ↦ Fin T) m q
  right_inv p := Fin.snoc_init_self p

private theorem sum_finConsEquiv {T N : ℕ} (f : (Fin (N + 1) → Fin T) → ℝ) :
    ∑ p : Fin (N + 1) → Fin T, f p =
      ∑ m : Fin T, ∑ q : Fin N → Fin T, f (Fin.cons (α := fun _ ↦ Fin T) m q) := by
  rw [← Fintype.sum_equiv (finConsEquiv T N)
    (fun x ↦ f (Fin.cons (α := fun _ ↦ Fin T) x.1 x.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]

theorem sum_finSnocEquiv {T N : ℕ} (f : (Fin (N + 1) → Fin T) → ℝ) :
    ∑ p : Fin (N + 1) → Fin T, f p =
      ∑ q : Fin N → Fin T, ∑ m : Fin T, f (Fin.snoc (α := fun _ ↦ Fin T) q m) := by
  rw [← Fintype.sum_equiv (finSnocEquiv T N)
    (fun x ↦ f (Fin.snoc (α := fun _ ↦ Fin T) x.1 x.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]

private noncomputable def traceSurrogate {T d : ℕ} (S : Fin T → RegressionTask d) (ℓ : ℕ) : ℝ :=
  ((T ^ (ℓ + 1) : ℕ) : ℝ)⁻¹ * ∑ p : Fin ℓ → Fin T, ∑ m : Fin T, resGramTrace S p m

private noncomputable def gramTraceMean {T d : ℕ} (S : Fin T → RegressionTask d) (N : ℕ) : ℝ :=
  ((T ^ N : ℕ) : ℝ)⁻¹ * ∑ p : Fin N → Fin T, projGramTrace S p

private theorem traceSurrogate_antitone {T d : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) : Antitone (traceSurrogate S) := by
  refine antitone_nat_of_succ_le fun ℓ ↦ ?_
  have hstep : ∀ (m0 : Fin T) (p : Fin ℓ → Fin T) (m : Fin T),
      resGramTrace S (Fin.cons (α := fun _ ↦ Fin T) m0 p) m ≤ resGramTrace S p m :=
    fun m0 p m ↦ by
      let M := (resOp S m p).adjoint ∘L resOp S m p
      have hM_psd : ∀ v, 0 ≤ ⟪v, M v⟫_ℝ := fun v ↦ by
        change 0 ≤ ⟪v, (resOp S m p).adjoint ((resOp S m p) v)⟫_ℝ
        rw [ContinuousLinearMap.adjoint_inner_right]; exact real_inner_self_nonneg
      have hres : resOp S m (Fin.cons (α := fun _ ↦ Fin T) m0 p) =
          resOp S m p ∘L (S m0).nullProj := by
        dsimp [resOp]; rw [randProdOp_cons, ContinuousLinearMap.comp_assoc]
      have hconj : (resOp S m (Fin.cons (α := fun _ ↦ Fin T) m0 p)).adjoint ∘L
            resOp S m (Fin.cons (α := fun _ ↦ Fin T) m0 p) =
          (S m0).nullSpace.starProjection ∘L M ∘L (S m0).nullSpace.starProjection := by
        rw [hres, ContinuousLinearMap.adjoint_comp, (S m0).adjoint_nullProj,
          (S m0).nullProj_eq_starProjection]
        simp only [M, ContinuousLinearMap.comp_assoc]
      have htr := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          LinearMap.trace ℝ _ f.toLinearMap) hconj
      exact htr.trans_le (trace_starProjection_comp_le_of_isPositive hM_psd (S m0).nullSpace)
  have hsum_le :
      ∑ p' : Fin (ℓ + 1) → Fin T, ∑ m : Fin T, resGramTrace S p' m ≤
        (T : ℝ) * ∑ p : Fin ℓ → Fin T, ∑ m : Fin T, resGramTrace S p m := by
    rw [sum_finConsEquiv (fun p' ↦ ∑ m : Fin T, resGramTrace S p' m)]
    exact (Finset.sum_le_sum fun m0 _ ↦ Finset.sum_le_sum fun p _ ↦
      Finset.sum_le_sum fun m _ ↦ hstep m0 p m).trans_eq (by simp)
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  dsimp [traceSurrogate]
  calc ((T ^ (ℓ + 1 + 1) : ℕ) : ℝ)⁻¹ * _
      ≤ ((T ^ (ℓ + 1 + 1) : ℕ) : ℝ)⁻¹ *
          ((T : ℝ) * ∑ p : Fin ℓ → Fin T, ∑ m : Fin T, resGramTrace S p m) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((T ^ (ℓ + 1) : ℕ) : ℝ)⁻¹ * ∑ p : Fin ℓ → Fin T, ∑ m : Fin T, resGramTrace S p m := by
        rw [pow_succ, Nat.cast_mul]; field_simp [hT_ne]

private theorem traceSurrogate_eq_gramTraceMean_sub {T d : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) (j : ℕ) :
    traceSurrogate S j = gramTraceMean S j - gramTraceMean S (j + 1) := by
  have hterm : ∀ (p : Fin j → Fin T) (m : Fin T),
      resGramTrace S p m =
        projGramTrace S p - projGramTrace S (Fin.snoc (α := fun _ ↦ Fin T) p m) :=
    fun p m ↦ by
      have hsplit : (resOp S m p).adjoint ∘L resOp S m p =
          (randProdOp S p).adjoint ∘L randProdOp S p -
            (randProdOp S (Fin.snoc (α := fun _ ↦ Fin T) p m)).adjoint ∘L
              randProdOp S (Fin.snoc (α := fun _ ↦ Fin T) p m) := by
        rw [resOp_adjoint_comp_self, randProdOp_snoc, ContinuousLinearMap.adjoint_comp,
          (S m).adjoint_nullProj, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (S m).nullProj (S m).nullProj, (S m).nullProj_idem]
      have htr := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          LinearMap.trace ℝ _ f.toLinearMap) hsplit
      rw [ContinuousLinearMap.toLinearMap_sub, map_sub] at htr; exact htr
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  dsimp [traceSurrogate, gramTraceMean]
  have hsum_eq : ∑ p : Fin j → Fin T, ∑ m : Fin T, resGramTrace S p m =
      (T : ℝ) * ∑ p : Fin j → Fin T, projGramTrace S p -
        ∑ q : Fin (j + 1) → Fin T, projGramTrace S q := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_finSnocEquiv (projGramTrace S)]
  rw [hsum_eq, mul_sub]; congr 1
  rw [pow_succ, Nat.cast_mul]; field_simp [hT_ne]

private theorem gramTraceMean_one {T d : ℕ} (hT : 0 < T) (S : Fin T → RegressionTask d) :
    gramTraceMean S 1 = (d : ℝ) - avgRank S := by
  have hsum : ∑ p : Fin 1 → Fin T, projGramTrace S p =
      ∑ m : Fin T, ((d : ℝ) - ((S m).rank : ℝ)) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin T)) _ _ fun p ↦ ?_
    have hrand : randProdOp S p = (S (p 0)).nullProj := by
      have hp : p = fun _ ↦ p 0 := funext fun i ↦ congrArg p (Subsingleton.elim i 0)
      conv_lhs => rw [hp, randProdOp_def]; simp
    have hprod : (randProdOp S p).adjoint ∘L randProdOp S p = (S (p 0)).nullProj := by
      rw [hrand, (S (p 0)).adjoint_nullProj, (S (p 0)).nullProj_idem]
    have htr := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        LinearMap.trace ℝ _ f.toLinearMap) hprod
    exact htr.trans (trace_nullProj (S (p 0)))
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  dsimp [gramTraceMean, avgRank]
  rw [pow_one, hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub]
  field_simp [hT_ne]

/-- Average squared operator norm bound (`94_sec6.tex`, Eq. `eq:expected-average`–`eq:trace_bound`):
for `0 < T` and `1 ≤ ℓ`,
`(T ^ (ℓ + 1))⁻¹ ∑_{p, m} ‖(I - P_m) P_{p(ℓ-1)} ⋯ P_{p(0)}‖² ≤ (d - r̄) / ℓ`. -/
theorem expected_avg_norm_sq_le {T d ℓ : ℕ} (hT : 0 < T) (hℓ : 1 ≤ ℓ)
    (S : Fin T → RegressionTask d) :
    ((T ^ (ℓ + 1) : ℕ) : ℝ)⁻¹ *
        ∑ p : Fin ℓ → Fin T, ∑ m : Fin T,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) ∘L
              randProdOp S p‖ ^ 2 ≤
      ((d : ℝ) - avgRank S) / (ℓ : ℝ) := by
  have h1 :
      ((T ^ (ℓ + 1) : ℕ) : ℝ)⁻¹ *
          ∑ p : Fin ℓ → Fin T, ∑ m : Fin T, ‖resOp S m p‖ ^ 2 ≤ traceSurrogate S ℓ :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun m _ ↦
        norm_sq_le_trace_adjoint_comp_self (resOp S m p)) (by positivity)
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hanti := traceSurrogate_antitone hT S
  have hmin_sum : (ℓ : ℝ) * traceSurrogate S ℓ ≤
      ∑ j ∈ Finset.range ℓ, traceSurrogate S (j + 1) := by
    calc (ℓ : ℝ) * traceSurrogate S ℓ = ∑ _ ∈ Finset.range ℓ, traceSurrogate S ℓ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range ℓ, traceSurrogate S (j + 1) :=
          Finset.sum_le_sum fun j hj ↦ hanti (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  have htele : ∑ j ∈ Finset.range ℓ, traceSurrogate S (j + 1) =
      gramTraceMean S 1 - gramTraceMean S (ℓ + 1) := by
    simp_rw [traceSurrogate_eq_gramTraceMean_sub hT S]
    rw [Finset.sum_range_sub' (fun j ↦ gramTraceMean S (j + 1)) ℓ, zero_add]
  have htail_nn : 0 ≤ gramTraceMean S (ℓ + 1) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun q _ ↦ trace_adjoint_comp_self_nonneg (randProdOp S q))
  have hsurr_le : traceSurrogate S ℓ ≤ ((d : ℝ) - avgRank S) / (ℓ : ℝ) := by
    rw [le_div_iff₀ hℓ_pos, mul_comm]; linarith [gramTraceMean_one hT S]
  exact h1.trans hsurr_le

theorem expected_avg_resOp_norm_sq_le {T d ℓ : ℕ} (hT : 0 < T) (hℓ : 1 ≤ ℓ)
    (S : Fin T → RegressionTask d) :
    ((T ^ (ℓ + 1) : ℕ) : ℝ)⁻¹ *
        ∑ p : Fin ℓ → Fin T, ∑ m : Fin T, ‖resOp S m p‖ ^ 2 ≤
      ((d : ℝ) - avgRank S) / (ℓ : ℝ) := by
  simpa only [resOp_def] using expected_avg_norm_sq_le hT hℓ S

end RandomTraceProductBound

/-! ### Prefix/suffix splitting and finite-tuple sum equivalences -/

section TupleSplitting

/-- Prefix of `p : Fin k → Fin T` strictly before index `t : Fin k`. -/
def leftPrefix {T k : ℕ} (p : Fin k → Fin T) (t : Fin k) : Fin t.1 → Fin T :=
  fun i ↦ p ⟨i.1, lt_trans i.isLt t.isLt⟩

@[simp]
theorem leftPrefix_apply {T k : ℕ} (p : Fin k → Fin T) (t : Fin k) (i : Fin t.1) :
    leftPrefix p t i = p ⟨i.1, lt_trans i.isLt t.isLt⟩ := by rfl

/-- Suffix of `p : Fin k → Fin T` strictly after index `t : Fin k`. -/
def rightSuffix {T k : ℕ} (p : Fin k → Fin T) (t : Fin k) : Fin (k - 1 - t.1) → Fin T :=
  fun j ↦ p ⟨t.1 + 1 + j.1, by omega⟩

@[simp]
theorem rightSuffix_apply {T k : ℕ} (p : Fin k → Fin T) (t : Fin k) (j : Fin (k - 1 - t.1)) :
    rightSuffix p t j = p ⟨t.1 + 1 + j.1, by omega⟩ := by rfl

theorem randProdOp_split_at {T d k : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin k → Fin T) (t : Fin k) :
    randProdOp S p =
      randProdOp S (rightSuffix p t) ∘L (S (p t)).nullProj ∘L
        randProdOp S (leftPrefix p t) := by
  let F : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ if h : i < k then (S (p ⟨i, h⟩)).nullProj else 0
  have h1 : prefixProd F k =
      prefixProd (fun j ↦ F (t.1 + 1 + j)) (k - 1 - t.1) ∘L prefixProd F (t.1 + 1) := by
    conv_lhs => rw [show k = (t.1 + 1) + (k - 1 - t.1) by omega]
    exact prefixProd_add F (t.1 + 1) (k - 1 - t.1)
  have hL : prefixProd F t.1 = randProdOp S (leftPrefix p t) := by
    rw [randProdOp_def]
    exact prefixProd_congr _ _ t.1 fun i hi ↦ by simp [F, hi, lt_trans hi t.isLt, leftPrefix]
  have hR : prefixProd (fun j ↦ F (t.1 + 1 + j)) (k - 1 - t.1) =
      randProdOp S (rightSuffix p t) := by
    rw [randProdOp_def]
    exact prefixProd_congr _ _ (k - 1 - t.1) fun j hj ↦ by
      simp [F, hj, (by omega : t.1 + 1 + j < k), rightSuffix]
  have hFt : F t.1 = (S (p t)).nullProj := by simp [F, t.isLt]
  rw [randProdOp_def, h1, prefixProd_succ, hL, hR, hFt]

theorem randProdOp_removeNth {T d k' : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin (k' + 1) → Fin T) (t : Fin (k' + 1)) :
    randProdOp S (Fin.removeNth t p) =
      randProdOp S (rightSuffix p t) ∘L randProdOp S (leftPrefix p t) := by
  let q := Fin.removeNth t p
  let G : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ if h : i < k' then (S (q ⟨i, h⟩)).nullProj else 0
  have h1 : prefixProd G k' =
      prefixProd (fun j ↦ G (t.1 + j)) (k' - t.1) ∘L prefixProd G t.1 := by
    conv_lhs => rw [show k' = t.1 + (k' - t.1) by omega]
    exact prefixProd_add G t.1 (k' - t.1)
  have hL : prefixProd G t.1 = randProdOp S (leftPrefix p t) := by
    rw [randProdOp_def]; refine prefixProd_congr _ _ t.1 fun i hi ↦ ?_
    have hi_k : i < k' := by omega
    have hsucc : t.succAbove ⟨i, hi_k⟩ = ⟨i, lt_trans hi t.isLt⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hi]; rfl
    simp only [G, hi, hi_k, ↓reduceDIte, q, Fin.removeNth, hsucc, leftPrefix]
  have hR : prefixProd (fun j ↦ G (t.1 + j)) (k' - t.1) =
      randProdOp S (rightSuffix p t) := by
    rw [randProdOp_def]; refine prefixProd_congr _ _ (k' - t.1) fun j hj ↦ ?_
    have hj_k : t.1 + j < k' := by omega
    have hle : t ≤ (⟨t.1 + j, hj_k⟩ : Fin k').castSucc := by change t.1 ≤ t.1 + j; omega
    have hsucc : t.succAbove ⟨t.1 + j, hj_k⟩ = ⟨t.1 + 1 + j, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; change t.1 + j + 1 = t.1 + 1 + j; omega
    simp only [G, hj_k, (by omega : j < k' + 1 - 1 - t.1), ↓reduceDIte, q, Fin.removeNth, hsucc,
      rightSuffix]
  rw [randProdOp_def, h1, hL, hR]

private def finSplitTwoEquiv {T N a b : ℕ} (hN : N = a + b) :
    (Fin N → Fin T) ≃ (Fin a → Fin T) × (Fin b → Fin T) where
  toFun p := (fun i ↦ p ⟨i.1, by omega⟩, fun j ↦ p ⟨a + j.1, by omega⟩)
  invFun x i := if h1 : i.1 < a then x.1 ⟨i.1, h1⟩ else x.2 ⟨i.1 - a, by omega⟩
  left_inv p := by
    funext i; dsimp only; split_ifs with h1
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv x := by
    rcases x with ⟨l, r⟩
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ ?_)
    dsimp only; rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ a + j.1 < a))]
    congr 1; ext; dsimp; omega

theorem sum_finSplitTwo_fst {T k a b : ℕ} (hk : k = a + b) (g : (Fin a → Fin T) → ℝ) :
    ∑ p : Fin k → Fin T, g (fun i ↦ p ⟨i.1, by omega⟩) =
      ((T ^ b : ℕ) : ℝ) * ∑ q : Fin a → Fin T, g q := by
  have he := Fintype.sum_equiv (finSplitTwoEquiv (T := T) hk)
    (fun p ↦ g (fun i ↦ p ⟨i.1, by omega⟩)) (fun x ↦ g x.1) (fun _ ↦ rfl)
  rw [he, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]

private def finSplitThreeEquiv {T N a b : ℕ} (hN : N = a + 1 + b) :
    (Fin N → Fin T) ≃ (Fin a → Fin T) × Fin T × (Fin b → Fin T) where
  toFun p :=
    (fun i ↦ p ⟨i.1, by omega⟩, p ⟨a, by omega⟩, fun j ↦ p ⟨a + 1 + j.1, by omega⟩)
  invFun x i :=
    if h1 : i.1 < a then x.1 ⟨i.1, h1⟩
    else if h2 : i.1 = a then x.2.1
    else x.2.2 ⟨i.1 - (a + 1), by omega⟩
  left_inv p := by
    funext i; dsimp only; split_ifs with h1 h2
    · rfl
    · congr 1; ext; exact h2.symm
    · congr 1; ext; dsimp; omega
  right_inv x := by
    rcases x with ⟨l, m, r⟩
    refine Prod.ext (funext fun i ↦ by simp [i.isLt]) (Prod.ext (by simp) (funext fun j ↦ ?_))
    dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ a + 1 + j.1 < a)),
      dite_eq_right_of_eq_false (eq_false (by omega : ¬ a + 1 + j.1 = a))]
    congr 1; ext; dsimp; omega

theorem sum_finSplitThree_right {T k a b : ℕ} (hN : k = a + 1 + b)
    (f : Fin T → (Fin b → Fin T) → ℝ) :
    ∑ p : Fin k → Fin T, f (p ⟨a, by omega⟩) (fun j ↦ p ⟨a + 1 + j.1, by omega⟩) =
      ((T ^ a : ℕ) : ℝ) * ∑ r : Fin b → Fin T, ∑ m : Fin T, f m r := by
  have he3 := Fintype.sum_equiv (finSplitThreeEquiv (T := T) hN)
    (fun p ↦ f (p ⟨a, by omega⟩) (fun j ↦ p ⟨a + 1 + j.1, by omega⟩))
    (fun x : (Fin a → Fin T) × Fin T × (Fin b → Fin T) ↦ f x.2.1 x.2.2) (fun _ ↦ rfl)
  rw [he3, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [Finset.sum_comm]

theorem sum_finSplitThree_left {T k a b : ℕ} (hN : k = a + 1 + b)
    (f : Fin T → (Fin a → Fin T) → ℝ) :
    ∑ p : Fin k → Fin T, f (p ⟨a, by omega⟩) (fun i ↦ p ⟨i.1, by omega⟩) =
      ((T ^ b : ℕ) : ℝ) * ∑ l : Fin a → Fin T, ∑ m : Fin T, f m l := by
  have he3 := Fintype.sum_equiv (finSplitThreeEquiv (T := T) hN)
    (fun p ↦ f (p ⟨a, by omega⟩) (fun i ↦ p ⟨i.1, by omega⟩))
    (fun x : (Fin a → Fin T) × Fin T × (Fin b → Fin T) ↦ f x.2.1 x.1) (fun _ ↦ rfl)
  rw [he3, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

end TupleSplitting

end Papers.arxiv_2205_09588
