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

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Problem Setting for Continual Linear Regression and Catastrophic Forgetting

This module formalizes the problem setting of sequential continual learning in linear regression
from `arXiv:2205.09588v1`. A learner sequentially fits linear predictors in
`EuclideanSpace ℝ (Fin d)` across a collection of `T` regression tasks presented according to a
task ordering `τ : ℕ → Fin T`, starting from `w₀ = 0` and updating at each step to the unique
predictor fitting the active task with minimal Euclidean distance to the previous iterate.

## Main declarations

* `Papers.arxiv_2205_09588.RegressionTask`: a linear regression task `(X_m, y_m)` with sample
  count `n_m`, design matrix `X_m ∈ ℝ^{n_m × d}`, and label vector `y_m ∈ ℝ^{n_m}`.
* `Papers.arxiv_2205_09588.HasBoundedData`, `Papers.arxiv_2205_09588.IsJointlyRealizable`,
  `Papers.arxiv_2205_09588.IsAdmissibleCollection`,
  `Papers.arxiv_2205_09588.taskCollectionSet`: bounded-data and joint-realizability assumptions
  defining the admissible task-collection family `𝒮_T`.
* `Papers.arxiv_2205_09588.fitStep`, `Papers.arxiv_2205_09588.iterate`: single-step
  Moore–Penrose update `w + X⁺ (y - X w)` and sequential iterate trajectory from `w₀ = 0`, together
  with the variational characterization `fitStep_isUniqueMinDist`.
* `Papers.arxiv_2205_09588.forgetting`, `Papers.arxiv_2205_09588.worstCaseForgetting`,
  `Papers.arxiv_2205_09588.IsNotCatastrophicForgetting`,
  `Papers.arxiv_2205_09588.IsCatastrophicForgetting`: empirical, worst-case, and catastrophic
  forgetting of a task ordering.
* `Papers.arxiv_2205_09588.minNormSolution`, `Papers.arxiv_2205_09588.offlineSolutionSet`,
  `Papers.arxiv_2205_09588.taskSolutionSet_eq_vadd_nullSpace`: offline solution set, unique
  minimum-norm offline solution `w⋆`, and affine solution spaces `w⋆ + ker(X_m)`.
* `Papers.arxiv_2205_09588.identityOrdering`, `Papers.arxiv_2205_09588.cyclicOrdering`,
  `Papers.arxiv_2205_09588.uniformTaskOrderingMeasure`,
  `Papers.arxiv_2205_09588.expectedForgetting`,
  `Papers.arxiv_2205_09588.averageIterate`,
  `Papers.arxiv_2205_09588.cycleAverageIterate`: task orderings, uniform i.i.d. expected
  forgetting, and averaged iterates.

## Source correspondence

* `02_setting.tex`: `assume:bounded_data`, `assume:realizability`,
  `def:forgetting`, `def:worst-case`, catastrophic forgetting definition (lines 259–267),
  `min_l2`, `eq:update_rule`, `eq:minimum-norm-solution`, `eq:solution_spaces`.
* `05b_other_orderings.tex`: `def:expected-forgetting`,
  `rmrk:average_iterate`.
* `90_supplement.tex`: projection onto solution spaces
  (lines 195–213).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### Regression tasks, linear operators, Moore–Penrose pseudoinverses, and null projections -/

/-- A linear regression task `(X, y)` in ambient parameter dimension `d`, consisting of a sample
count `numSamples`, a data matrix `designMatrix : Matrix (Fin numSamples) (Fin d) ℝ`, and a
Euclidean label vector `labels : EuclideanSpace ℝ (Fin numSamples)`. -/
structure RegressionTask (d : ℕ) where
  /-- Number of training examples `n_m` in the task. -/
  numSamples : ℕ
  /-- Design matrix `X_m ∈ ℝ^{n_m × d}`. -/
  designMatrix : Matrix (Fin numSamples) (Fin d) ℝ
  /-- Target label vector `y_m ∈ ℝ^{n_m}`. -/
  labels : EuclideanSpace ℝ (Fin numSamples)

namespace RegressionTask

variable {d : ℕ}

/-- The zero regression task in dimension `d` with zero samples. -/
def zero (d : ℕ) : RegressionTask d := ⟨0, 0, 0⟩

@[simp] theorem zero_numSamples : (zero d).numSamples = 0 := by rfl
@[simp] theorem zero_designMatrix : (zero d).designMatrix = 0 := by rfl
@[simp] theorem zero_labels : (zero d).labels = 0 := by rfl

/-- Continuous linear map `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin task.numSamples)`
induced by `task.designMatrix`. -/
noncomputable def opMap (task : RegressionTask d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin task.numSamples) :=
  task.designMatrix.toEuclideanLin.toContinuousLinearMap

theorem opMap_def (task : RegressionTask d) :
    task.opMap = task.designMatrix.toEuclideanLin.toContinuousLinearMap := by rfl

theorem opMap_toLinearMap (task : RegressionTask d) :
    task.opMap.toLinearMap = task.designMatrix.toEuclideanLin := by rfl

theorem opMap_apply (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    task.opMap w = task.designMatrix.toEuclideanLin w := by rfl

@[simp]
theorem opMap_zero_task : (zero d).opMap = 0 := by
  ext w i
  exact Fin.elim0 i

private theorem isClosed_range_opMap (task : RegressionTask d) :
    IsClosed (task.opMap.range : Set (EuclideanSpace ℝ (Fin task.numSamples))) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Moore–Penrose pseudoinverse `X_m⁺` of the task operator as a continuous linear map
`EuclideanSpace ℝ (Fin task.numSamples) →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def pseudoinverse (task : RegressionTask d) :
    EuclideanSpace ℝ (Fin task.numSamples) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  task.opMap.moorePenrose (isClosed_range_opMap task)

theorem pseudoinverse_toLinearMap (task : RegressionTask d) :
    task.pseudoinverse.toLinearMap = task.designMatrix.toEuclideanLin.moorePenroseInverse := by
  rw [pseudoinverse]
  exact ContinuousLinearMap.moorePenrose_eq_linearMap_moorePenroseInverse
    task.opMap (isClosed_range_opMap task)

/-- Null space `ker(X_m)` of a regression task in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def nullSpace (task : RegressionTask d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  task.opMap.ker

theorem nullSpace_def (task : RegressionTask d) : task.nullSpace = task.opMap.ker := by rfl

@[simp]
theorem mem_nullSpace_iff (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ task.nullSpace ↔ task.opMap w = 0 := by rfl

/-- Row space `range(X_mᵀ) = (ker X_m)ᗮ` of a regression task in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rowSpace (task : RegressionTask d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  task.opMap.adjoint.range

theorem rowSpace_def (task : RegressionTask d) :
    task.rowSpace = task.opMap.adjoint.range := by rfl

/-- In finite dimension, the row space `range(X_mᵀ)` equals `(ker X_m)ᗮ`. -/
theorem rowSpace_eq_nullSpace_orthogonal (task : RegressionTask d) :
    task.rowSpace = task.nullSpaceᗮ := by
  have horth : task.rowSpaceᗮ = task.nullSpace := by
    ext w
    simp only [Submodule.mem_orthogonal, rowSpace, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff,
      ContinuousLinearMap.adjoint_inner_left, mem_nullSpace_iff]
    exact ⟨fun h ↦ inner_self_eq_zero.mp (h (task.opMap w)), fun hw y ↦ by simp [hw]⟩
  rw [← horth, Submodule.orthogonal_orthogonal]

@[simp]
theorem rowSpace_orthogonal (task : RegressionTask d) : task.rowSpaceᗮ = task.nullSpace := by
  rw [rowSpace_eq_nullSpace_orthogonal, Submodule.orthogonal_orthogonal]

@[simp]
theorem nullSpace_orthogonal (task : RegressionTask d) : task.nullSpaceᗮ = task.rowSpace :=
  (rowSpace_eq_nullSpace_orthogonal task).symm

/-- Null-space projection operator `P_m = I - X_m⁺ X_m` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def nullProj (task : RegressionTask d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.pseudoinverse ∘L task.opMap

theorem nullProj_def (task : RegressionTask d) :
    task.nullProj =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.pseudoinverse ∘L task.opMap := by
  rfl

/-- The composition `X_m⁺ X_m` equals the orthogonal projection onto `(ker X_m)ᗮ = rowSpace`. -/
theorem pseudoinverse_comp_opMap (task : RegressionTask d) :
    task.pseudoinverse ∘L task.opMap = task.nullSpaceᗮ.starProjection := by
  rw [pseudoinverse, nullSpace]
  exact ContinuousLinearMap.moorePenrose_comp_eq_starProjection_ker_orthogonal
    task.opMap (isClosed_range_opMap task)

/-- The operator `P_m = I - X_m⁺ X_m` is the orthogonal projection onto `ker(X_m)`. -/
theorem nullProj_eq_starProjection (task : RegressionTask d) :
    task.nullProj = task.nullSpace.starProjection := by
  rw [nullProj, pseudoinverse_comp_opMap, Submodule.starProjection_orthogonal, sub_sub_cancel]

/-- Complement identity `I - P_m = X_m⁺ X_m = rowSpace.starProjection`. -/
theorem id_sub_nullProj_eq_rowSpace_starProjection (task : RegressionTask d) :
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj =
      task.rowSpace.starProjection := by
  rw [nullProj_eq_starProjection, rowSpace_eq_nullSpace_orthogonal,
    Submodule.starProjection_orthogonal]

/-- Triple Moore–Penrose identity `X_m X_m⁺ X_m = X_m`, equivalently `X_m (I - P_m) = X_m`. -/
theorem opMap_comp_id_sub_nullProj (task : RegressionTask d) :
    task.opMap ∘L (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) =
      task.opMap := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [nullProj, sub_sub_cancel, ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.isMoorePenroseInverse_moorePenrose
    task.opMap (isClosed_range_opMap task)).apply_apply_apply w

@[simp]
theorem opMap_comp_nullProj (task : RegressionTask d) :
    task.opMap ∘L task.nullProj = 0 := by
  have h := opMap_comp_id_sub_nullProj task
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, sub_eq_self] at h
  exact h

@[simp]
theorem opMap_nullProj_apply (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    task.opMap (task.nullProj w) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, opMap_comp_nullProj, zero_apply]

@[simp]
theorem nullProj_idem (task : RegressionTask d) :
    task.nullProj ∘L task.nullProj = task.nullProj := by
  rw [nullProj_eq_starProjection, ← ContinuousLinearMap.mul_def,
    IsIdempotentElem.eq task.nullSpace.isIdempotentElem_starProjection]

@[simp]
theorem nullProj_apply_idem (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    task.nullProj (task.nullProj w) = task.nullProj w :=
  DFunLike.congr_fun (nullProj_idem task) w

theorem isSelfAdjoint_nullProj (task : RegressionTask d) :
    IsSelfAdjoint task.nullProj := by
  rw [nullProj_eq_starProjection]
  exact isSelfAdjoint_starProjection task.nullSpace

@[simp]
theorem adjoint_nullProj (task : RegressionTask d) :
    task.nullProj.adjoint = task.nullProj :=
  isSelfAdjoint_iff.mp (isSelfAdjoint_nullProj task)

theorem norm_nullProj_apply_le (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    ‖task.nullProj w‖ ≤ ‖w‖ := by
  rw [nullProj_eq_starProjection]
  exact Submodule.norm_starProjection_apply_le task.nullSpace w

theorem norm_nullProj_le_one (task : RegressionTask d) :
    ‖task.nullProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa using norm_nullProj_apply_le task w

/-- Rank `r_m = rank(X_m)` of a regression task's design matrix. -/
noncomputable def rank (task : RegressionTask d) : ℕ := task.designMatrix.rank

theorem rank_def (task : RegressionTask d) : task.rank = task.designMatrix.rank := by rfl

theorem rank_eq_finrank_range_opMap (task : RegressionTask d) :
    task.rank = Module.finrank ℝ task.opMap.range := by
  rw [rank, Matrix.rank_eq_finrank_range_toEuclideanLin]
  rfl

theorem rank_add_finrank_nullSpace (task : RegressionTask d) :
    task.rank + Module.finrank ℝ task.nullSpace = d := by
  rw [rank_eq_finrank_range_opMap, nullSpace]
  have h := LinearMap.finrank_range_add_finrank_ker task.opMap.toLinearMap
  simpa [finrank_euclideanSpace] using h

theorem rank_eq_finrank_rowSpace (task : RegressionTask d) :
    task.rank = Module.finrank ℝ task.rowSpace := by
  have h1 := rank_add_finrank_nullSpace task
  have h2 := Submodule.finrank_add_finrank_orthogonal task.nullSpace
  rw [finrank_euclideanSpace, Fintype.card_fin] at h2
  rw [rowSpace_eq_nullSpace_orthogonal]
  omega

theorem rank_le_dim (task : RegressionTask d) : task.rank ≤ d := by
  have h := rank_add_finrank_nullSpace task
  omega

@[simp]
theorem rank_zero_task : (zero d).rank = 0 := by simp [rank, zero_designMatrix]

/-- Matrix `ℓ²` operator norm of `task.designMatrix` agrees with `‖task.opMap‖`. -/
theorem norm_opMap_eq_norm_designMatrix (task : RegressionTask d) :
    ‖task.opMap‖ = ‖task.designMatrix‖ :=
  (Matrix.l2_opNorm_def task.designMatrix).symm

/-- Solution set `{w ∈ ℝ^d | X_m w = y_m}` of a single regression task. -/
def solutionSet (task : RegressionTask d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | task.opMap w = task.labels}

theorem solutionSet_def (task : RegressionTask d) :
    task.solutionSet = {w | task.opMap w = task.labels} := by rfl

@[simp]
theorem mem_solutionSet_iff (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ task.solutionSet ↔ task.opMap w = task.labels := by rfl

/-- Squared Euclidean prediction loss `‖X_m w - y_m‖²` of predictor `w` on `task`. -/
noncomputable def loss (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖task.opMap w - task.labels‖ ^ 2

theorem loss_def (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    task.loss w = ‖task.opMap w - task.labels‖ ^ 2 := by rfl

@[simp]
theorem loss_nonneg (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ task.loss w := sq_nonneg _

@[simp]
theorem loss_eq_zero_iff (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    task.loss w = 0 ↔ task.opMap w = task.labels := by
  rw [loss, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end RegressionTask

/-! ### Standing assumptions and task collections `𝒮_T` -/

/-- Bounded-data assumption: the spectral norm of every task design matrix in `S` is at most `1`. -/
def HasBoundedData {T d : ℕ} (S : Fin T → RegressionTask d) : Prop :=
  ∀ m : Fin T, ‖(S m).designMatrix‖ ≤ 1

@[simp]
theorem hasBoundedData_iff {T d : ℕ} (S : Fin T → RegressionTask d) :
    HasBoundedData S ↔ ∀ m : Fin T, ‖(S m).designMatrix‖ ≤ 1 := by rfl

/-- Bounded-data equivalence with singular values: `‖X‖ ≤ 1` holds if and only if all singular
values of `X` are bounded by `1`. -/
theorem norm_designMatrix_le_one_iff_singularValues_le_one {d : ℕ} (task : RegressionTask d) :
    ‖task.designMatrix‖ ≤ 1 ↔ ∀ i : ℕ, task.designMatrix.toEuclideanLin.singularValues i ≤ 1 := by
  rw [← task.norm_opMap_eq_norm_designMatrix]
  constructor
  · intro h i
    exact LinearMap.singularValues_le_of_norm_apply_le zero_le_one
      (fun w ↦ by simpa [RegressionTask.opMap_apply] using task.opMap.le_of_opNorm_le h w) i
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    let A := task.designMatrix.toEuclideanLin
    let idx := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))
    set v : OrthonormalBasis idx ℝ (EuclideanSpace ℝ (Fin d)) := A.rightSingularBasis
    have hsq : ‖A w‖ ^ 2 ≤ (A.singularValues 0 * ‖w‖) ^ 2 := by
      have hexp : A w = ∑ i : idx, ⟪v i, w⟫_ℝ • A (v i) := by
        conv_lhs => rw [← v.sum_repr' w]
        simp [map_sum, map_smul]
      have hinner : ⟪A w, A w⟫_ℝ = ∑ i : idx, A.singularValues i ^ 2 * ⟪v i, w⟫_ℝ ^ 2 := by
        calc ⟪A w, A w⟫_ℝ = ⟪∑ i : idx, ⟪v i, w⟫_ℝ • A (v i), A w⟫_ℝ := by rw [← hexp]
          _ = ∑ i : idx, ⟪⟪v i, w⟫_ℝ • A (v i), A w⟫_ℝ := sum_inner _ _ _
          _ = ∑ i : idx, A.singularValues i ^ 2 * ⟪v i, w⟫_ℝ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]
              have hi := LinearMap.inner_apply_rightSingularBasis (A := A) i w
              simp only [RCLike.ofReal_real_eq_id, id_eq] at hi
              change ⟪v i, w⟫_ℝ * ⟪A (v i), A w⟫_ℝ = _
              rw [hi]
              ring
      have hle : ∑ i : idx, A.singularValues i ^ 2 * ⟪v i, w⟫_ℝ ^ 2 ≤
          ∑ i : idx, A.singularValues 0 ^ 2 * ⟪v i, w⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (LinearMap.sq_singularValues_antitone A (Nat.zero_le (i : ℕ))) (sq_nonneg _)
      rw [← real_inner_self_eq_norm_sq, hinner]
      calc ∑ i : idx, A.singularValues i ^ 2 * ⟪v i, w⟫_ℝ ^ 2
          ≤ ∑ i : idx, A.singularValues 0 ^ 2 * ⟪v i, w⟫_ℝ ^ 2 := hle
        _ = A.singularValues 0 ^ 2 * ∑ i : idx, ⟪v i, w⟫_ℝ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = A.singularValues 0 ^ 2 * ‖w‖ ^ 2 := by
            congr 1
            have hparseval := v.sum_inner_mul_inner w w
            simp only [real_inner_comm w, ← sq, real_inner_self_eq_norm_sq] at hparseval
            rw [← hparseval]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
        _ = (A.singularValues 0 * ‖w‖) ^ 2 := by ring
    have hnn : 0 ≤ A.singularValues 0 * ‖w‖ :=
      mul_nonneg (LinearMap.singularValues_nonneg A 0) (norm_nonneg w)
    have haw : ‖A w‖ ≤ A.singularValues 0 * ‖w‖ := by nlinarith [norm_nonneg (A w)]
    calc ‖task.opMap w‖ = ‖A w‖ := rfl
      _ ≤ A.singularValues 0 * ‖w‖ := haw
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (h 0) (norm_nonneg w)

/-- Unbounded joint realizability: there exists an offline linear predictor fitting all `T`
tasks. -/
def IsRealizable {T d : ℕ} (S : Fin T → RegressionTask d) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin d), ∀ m : Fin T, (S m).opMap w = (S m).labels

theorem isRealizable_iff {T d : ℕ} (S : Fin T → RegressionTask d) :
    IsRealizable S ↔ ∃ w : EuclideanSpace ℝ (Fin d), ∀ m : Fin T, (S m).opMap w = (S m).labels := by
  rfl

/-- Joint realizability assumption with unit Euclidean norm bound: all `T` tasks are realized by a
common predictor `w` in the closed unit ball `‖w‖ ≤ 1`. -/
def IsJointlyRealizable {T d : ℕ} (S : Fin T → RegressionTask d) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ m : Fin T, (S m).opMap w = (S m).labels

@[simp]
theorem isJointlyRealizable_iff {T d : ℕ} (S : Fin T → RegressionTask d) :
    IsJointlyRealizable S ↔
      ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ m : Fin T, (S m).opMap w = (S m).labels := by
  rfl

theorem IsJointlyRealizable.isRealizable {T d : ℕ} {S : Fin T → RegressionTask d}
    (h : IsJointlyRealizable S) : IsRealizable S :=
  let ⟨w, _, hw⟩ := h; ⟨w, hw⟩

/-- Admissibility of a `T`-task collection (`S ∈ 𝒮_T`), combining bounded data and unit-ball joint
realizability. -/
def IsAdmissibleCollection {T d : ℕ} (S : Fin T → RegressionTask d) : Prop :=
  HasBoundedData S ∧ IsJointlyRealizable S

@[simp]
theorem isAdmissibleCollection_iff {T d : ℕ} (S : Fin T → RegressionTask d) :
    IsAdmissibleCollection S ↔ HasBoundedData S ∧ IsJointlyRealizable S := by rfl

/-- The canonical set `𝒮_T` of admissible `T`-task collections in ambient dimension `d`. -/
def taskCollectionSet (T d : ℕ) : Set (Fin T → RegressionTask d) :=
  {S | IsAdmissibleCollection S}

theorem taskCollectionSet_def (T d : ℕ) :
    taskCollectionSet T d = {S | IsAdmissibleCollection S} := by rfl

@[simp]
theorem mem_taskCollectionSet_iff {T d : ℕ} (S : Fin T → RegressionTask d) :
    S ∈ taskCollectionSet T d ↔ IsAdmissibleCollection S := by rfl

/-- Overparameterized predicate requiring every task in `S` to be rank deficient (`r_m < d`). -/
def IsOverparameterizedCollection {T d : ℕ} (S : Fin T → RegressionTask d) : Prop :=
  ∀ m : Fin T, (S m).rank < d

@[simp]
theorem isOverparameterizedCollection_iff {T d : ℕ} (S : Fin T → RegressionTask d) :
    IsOverparameterizedCollection S ↔ ∀ m : Fin T, (S m).rank < d := by rfl

/-- The zero `T`-task collection in dimension `d` belongs to `taskCollectionSet T d`. -/
theorem zero_mem_taskCollectionSet (T d : ℕ) :
    (fun _ : Fin T ↦ RegressionTask.zero d) ∈ taskCollectionSet T d :=
  ⟨fun _ ↦ by simp, ⟨0, by simp, fun _ ↦ by simp⟩⟩

/-- `taskCollectionSet T d` is always nonempty. -/
theorem nonempty_taskCollectionSet (T d : ℕ) : (taskCollectionSet T d).Nonempty :=
  ⟨fun _ ↦ RegressionTask.zero d, zero_mem_taskCollectionSet T d⟩

/-! ### Minimum-norm offline solution and affine task solution spaces -/

/-- Set of offline linear predictors fitting all tasks in `S`. -/
def offlineSolutionSet {T d : ℕ} (S : Fin T → RegressionTask d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ m : Fin T, (S m).opMap w = (S m).labels}

theorem offlineSolutionSet_def {T d : ℕ} (S : Fin T → RegressionTask d) :
    offlineSolutionSet S = {w | ∀ m : Fin T, (S m).opMap w = (S m).labels} := by rfl

@[simp]
theorem mem_offlineSolutionSet_iff {T d : ℕ} (S : Fin T → RegressionTask d)
    (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ offlineSolutionSet S ↔ ∀ m : Fin T, (S m).opMap w = (S m).labels := by rfl

/-- Intersection `⋂_{m=1}^T ker(X_m)` of all task null spaces. -/
noncomputable def jointNullSpace {T d : ℕ} (S : Fin T → RegressionTask d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⨅ m : Fin T, (S m).nullSpace

theorem jointNullSpace_def {T d : ℕ} (S : Fin T → RegressionTask d) :
    jointNullSpace S = ⨅ m : Fin T, (S m).nullSpace := by rfl

@[simp]
theorem mem_jointNullSpace_iff {T d : ℕ} (S : Fin T → RegressionTask d)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ jointNullSpace S ↔ ∀ m : Fin T, (S m).opMap z = 0 := by
  simp [jointNullSpace, Submodule.mem_iInf]

/-- Sum `∑_{m=1}^T range(X_mᵀ) = (jointNullSpace S)ᗮ` of all task row spaces. -/
noncomputable def jointRowSpace {T d : ℕ} (S : Fin T → RegressionTask d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (jointNullSpace S)ᗮ

theorem jointRowSpace_def {T d : ℕ} (S : Fin T → RegressionTask d) :
    jointRowSpace S = (jointNullSpace S)ᗮ := by rfl

theorem jointRowSpace_eq_iSup_rowSpace {T d : ℕ} (S : Fin T → RegressionTask d) :
    jointRowSpace S = ⨆ m : Fin T, (S m).rowSpace := by
  have horth : (⨆ m : Fin T, (S m).rowSpace)ᗮ = jointNullSpace S := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [mem_jointNullSpace_iff]
      intro m
      have hm : x ∈ ((S m).rowSpace)ᗮ := fun u hu ↦ hx u (Submodule.mem_iSup_of_mem m hu)
      rwa [RegressionTask.rowSpace_orthogonal, RegressionTask.mem_nullSpace_iff] at hm
    · have hle : ⨆ m : Fin T, (S m).rowSpace ≤ (jointNullSpace S)ᗮ := by
        refine iSup_le fun m ↦ ?_
        rw [RegressionTask.rowSpace_eq_nullSpace_orthogonal]
        exact Submodule.orthogonal_le (iInf_le _ m)
      exact (Submodule.orthogonal_orthogonal (jointNullSpace S)) ▸ Submodule.orthogonal_le hle
  rw [jointRowSpace, ← horth, Submodule.orthogonal_orthogonal]

/-- Minimum-$\ell^2$-norm offline solution `w⋆` of a task collection `S`, constructed by
projecting any offline solution onto `(jointNullSpace S)ᗮ = jointRowSpace S` (and `0` when `S` is
not realizable). -/
noncomputable def minNormSolution {T d : ℕ} (S : Fin T → RegressionTask d) :
    EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  if h : (offlineSolutionSet S).Nonempty then
    (jointRowSpace S).starProjection h.some
  else 0

/-- Projection onto `jointRowSpace S` is invariant across all offline solutions
`w ∈ offlineSolutionSet S`. -/
theorem starProjection_jointRowSpace_eq_of_mem_offlineSolutionSet {T d : ℕ}
    {S : Fin T → RegressionTask d} {w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (hw₁ : w₁ ∈ offlineSolutionSet S) (hw₂ : w₂ ∈ offlineSolutionSet S) :
    (jointRowSpace S).starProjection w₁ = (jointRowSpace S).starProjection w₂ := by
  have hmem : w₁ - w₂ ∈ jointNullSpace S := by
    rw [mem_jointNullSpace_iff]
    intro m
    rw [map_sub, hw₁ m, hw₂ m, sub_self]
  have horth : w₁ - w₂ ∈ (jointRowSpace S)ᗮ := by
    simpa [jointRowSpace] using hmem
  have hzero : (jointRowSpace S).starProjection (w₁ - w₂) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (jointRowSpace S)).mpr horth
  rwa [map_sub, sub_eq_zero] at hzero

/-- For any offline solution `w` of `S`, `minNormSolution S` equals the orthogonal projection of
`w` onto `jointRowSpace S = (⋂_m ker X_m)ᗮ`. -/
theorem minNormSolution_eq_starProjection {T d : ℕ} {S : Fin T → RegressionTask d}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ offlineSolutionSet S) :
    minNormSolution S = (jointRowSpace S).starProjection w := by
  classical
  have hne : (offlineSolutionSet S).Nonempty := ⟨w, hw⟩
  have hdef : minNormSolution S = (jointRowSpace S).starProjection hne.some := by
    simp [minNormSolution, hne]
  rw [hdef]
  exact starProjection_jointRowSpace_eq_of_mem_offlineSolutionSet hne.some_mem hw

/-- `minNormSolution S` always lies in `jointRowSpace S = ∑_m range(X_mᵀ)`. -/
theorem minNormSolution_mem_jointRowSpace {T d : ℕ} (S : Fin T → RegressionTask d) :
    minNormSolution S ∈ jointRowSpace S := by
  classical
  by_cases h : (offlineSolutionSet S).Nonempty
  · simp [minNormSolution, h, Submodule.starProjection_apply_mem]
  · simp [minNormSolution, h]

/-- Orthogonal projection onto `jointNullSpace S = ⋂_m ker(X_m)` annihilates `minNormSolution S`. -/
@[simp]
theorem starProjection_jointNullSpace_minNormSolution {T d : ℕ} (S : Fin T → RegressionTask d) :
    (jointNullSpace S).starProjection (minNormSolution S) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff (jointNullSpace S)).mpr
    (minNormSolution_mem_jointRowSpace S)

/-- When `S` is realizable, `minNormSolution S` is itself an offline solution fitting all tasks. -/
theorem minNormSolution_mem_offlineSolutionSet {T d : ℕ} {S : Fin T → RegressionTask d}
    (hS : IsRealizable S) :
    minNormSolution S ∈ offlineSolutionSet S := by
  rcases hS with ⟨w, hw⟩
  rw [minNormSolution_eq_starProjection hw, mem_offlineSolutionSet_iff]
  intro m
  rw [jointRowSpace, Submodule.starProjection_orthogonal]
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
  have hz : (jointNullSpace S).starProjection w ∈ jointNullSpace S :=
    Submodule.starProjection_apply_mem _ _
  rw [(mem_jointNullSpace_iff S _).mp hz m, sub_zero, hw m]

@[simp]
theorem opMap_minNormSolution {T d : ℕ} {S : Fin T → RegressionTask d}
    (hS : IsRealizable S) (m : Fin T) :
    (S m).opMap (minNormSolution S) = (S m).labels :=
  minNormSolution_mem_offlineSolutionSet hS m

/-- `minNormSolution S` has minimal Euclidean norm among all offline solutions of `S`. -/
theorem norm_minNormSolution_le_of_mem {T d : ℕ} {S : Fin T → RegressionTask d}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ offlineSolutionSet S) :
    ‖minNormSolution S‖ ≤ ‖w‖ := by
  rw [minNormSolution_eq_starProjection hw]
  exact Submodule.norm_starProjection_apply_le _ w

/-- Unique variational characterization of `minNormSolution S` as the unique minimum-norm offline
solution. -/
theorem isUniqueMinNorm_minNormSolution {T d : ℕ} {S : Fin T → RegressionTask d}
    (hS : IsRealizable S) :
    minNormSolution S ∈ offlineSolutionSet S ∧
      ∀ w ∈ offlineSolutionSet S,
        ‖minNormSolution S‖ ^ 2 ≤ ‖w‖ ^ 2 ∧
          (‖w‖ ^ 2 ≤ ‖minNormSolution S‖ ^ 2 → w = minNormSolution S) := by
  refine ⟨minNormSolution_mem_offlineSolutionSet hS, fun w hw ↦ ?_⟩
  have horth : ⟪minNormSolution S, w - minNormSolution S⟫_ℝ = 0 := by
    have hdiff : w - minNormSolution S ∈ jointNullSpace S := by
      rw [mem_jointNullSpace_iff]
      intro m
      rw [map_sub, hw m, opMap_minNormSolution hS m, sub_self]
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (jointNullSpace S) (minNormSolution S)).mp
      (minNormSolution_mem_jointRowSpace S) _ hdiff
  have hpyth : ‖w‖ ^ 2 = ‖minNormSolution S‖ ^ 2 + ‖w - minNormSolution S‖ ^ 2 := by
    have hadd : w = minNormSolution S + (w - minNormSolution S) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hadd]
    rw [norm_add_sq_real, horth]
    ring
  refine ⟨by nlinarith [sq_nonneg ‖w - minNormSolution S‖], fun hle ↦ ?_⟩
  have hzero : ‖w - minNormSolution S‖ ^ 2 = 0 := by linarith [sq_nonneg ‖w - minNormSolution S‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Under `IsJointlyRealizable S` (in particular for `S ∈ 𝒮_T`), `‖minNormSolution S‖ ≤ 1`. -/
theorem norm_minNormSolution_le_one {T d : ℕ} {S : Fin T → RegressionTask d}
    (hS : IsJointlyRealizable S) :
    ‖minNormSolution S‖ ≤ 1 := by
  rcases hS with ⟨w, hw1, hw⟩
  exact (norm_minNormSolution_le_of_mem hw).trans hw1

/-- Affine decomposition of each task's solution space as `w⋆ + ker(X_m)`. -/
theorem taskSolutionSet_eq_vadd_nullSpace {T d : ℕ} {S : Fin T → RegressionTask d}
    (hS : IsRealizable S) (m : Fin T) :
    (S m).solutionSet = (fun z ↦ minNormSolution S + z) '' ((S m).nullSpace : Set _) := by
  ext w
  simp only [RegressionTask.mem_solutionSet_iff, Set.mem_image, SetLike.mem_coe,
    RegressionTask.mem_nullSpace_iff]
  constructor
  · intro hw
    refine ⟨w - minNormSolution S, ?_, add_sub_cancel _ _⟩
    rw [map_sub, hw, opMap_minNormSolution hS m, sub_self]
  · rintro ⟨z, hz, rfl⟩
    rw [map_add, opMap_minNormSolution hS m, hz, add_zero]

/-! ### Fitting update rule, sequential iterates, and forgetting metrics -/

/-- Single-step continual-learning update `w' = w + X⁺ (y - X w)`. -/
noncomputable def fitStep {d : ℕ} (task : RegressionTask d)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w + task.pseudoinverse (task.labels - task.opMap w)

theorem fitStep_def {d : ℕ} (task : RegressionTask d) (w : EuclideanSpace ℝ (Fin d)) :
    fitStep task w = w + task.pseudoinverse (task.labels - task.opMap w) := by rfl

/-- When `task` is realizable (`y ∈ range X`), `fitStep task w_prev` perfectly fits `task` and is
the unique predictor minimizing `‖w - w_prev‖` over `task.solutionSet`. -/
theorem fitStep_isUniqueMinDist {d : ℕ} (task : RegressionTask d)
    (hreal : ∃ u : EuclideanSpace ℝ (Fin d), task.opMap u = task.labels)
    (w_prev : EuclideanSpace ℝ (Fin d)) :
    fitStep task w_prev ∈ task.solutionSet ∧
      ∀ w ∈ task.solutionSet,
        ‖fitStep task w_prev - w_prev‖ ≤ ‖w - w_prev‖ ∧
          (‖w - w_prev‖ ≤ ‖fitStep task w_prev - w_prev‖ → w = fitStep task w_prev) := by
  rcases hreal with ⟨u, hu⟩
  have hfit : task.opMap (fitStep task w_prev) = task.labels := by
    rw [fitStep, map_add, ← hu, ← map_sub]
    have hsub_mem : task.opMap (u - w_prev) ∈ task.opMap.range := ⟨u - w_prev, rfl⟩
    have hmp := ContinuousLinearMap.apply_moorePenrose_of_mem_range task.opMap
      (RegressionTask.isClosed_range_opMap task) hsub_mem
    change task.opMap w_prev + task.opMap (task.opMap.moorePenrose _ (task.opMap (u - w_prev))) =
      task.opMap u
    rw [hmp, map_sub, add_sub_cancel]
  refine ⟨hfit, fun w hw ↦ ?_⟩
  rw [RegressionTask.mem_solutionSet_iff] at hw
  have hstep_sub : fitStep task w_prev - w_prev =
      task.pseudoinverse (task.opMap (w - w_prev)) := by
    rw [fitStep, add_sub_cancel_left, ← hw, ← map_sub]
  have hmem_row : fitStep task w_prev - w_prev ∈ task.nullSpaceᗮ := by
    rw [hstep_sub, RegressionTask.pseudoinverse, RegressionTask.nullSpace]
    exact ContinuousLinearMap.moorePenrose_apply_mem_ker_orthogonal task.opMap _ _
  have hmem_ker : w - fitStep task w_prev ∈ task.nullSpace := by
    rw [RegressionTask.mem_nullSpace_iff, map_sub, hw, hfit, sub_self]
  have horth : ⟪fitStep task w_prev - w_prev, w - fitStep task w_prev⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal task.nullSpace _).mp hmem_row _ hmem_ker
  have hpyth : ‖w - w_prev‖ ^ 2 =
      ‖fitStep task w_prev - w_prev‖ ^ 2 + ‖w - fitStep task w_prev‖ ^ 2 := by
    have hsplit : w - w_prev = (fitStep task w_prev - w_prev) + (w - fitStep task w_prev) := by
      abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]
    ring
  refine ⟨?_, fun hle ↦ ?_⟩
  · have hsq : ‖fitStep task w_prev - w_prev‖ ^ 2 ≤ ‖w - w_prev‖ ^ 2 := by
      nlinarith [sq_nonneg ‖w - fitStep task w_prev‖]
    nlinarith [norm_nonneg (fitStep task w_prev - w_prev), norm_nonneg (w - w_prev)]
  · have hsq : ‖w - w_prev‖ ^ 2 ≤ ‖fitStep task w_prev - w_prev‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hzero : ‖w - fitStep task w_prev‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖w - fitStep task w_prev‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Sequential predictor trajectory `w_0, w_1, ..., w_k` starting at `w_0 = 0` under task ordering
`τ : ℕ → Fin T` (where step `t + 1` fits task `τ t`). -/
noncomputable def iterate {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => fitStep (S (τ t)) (iterate τ S t)

@[simp]
theorem iterate_zero {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) :
    iterate τ S 0 = 0 := by rfl

@[simp]
theorem iterate_succ {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) (t : ℕ) :
    iterate τ S (t + 1) = fitStep (S (τ t)) (iterate τ S t) := by rfl

/-- At the end of iteration `t + 1`, `iterate τ S (t + 1)` achieves zero loss on the just-fitted
task `τ t` whenever `S` is realizable. -/
theorem loss_iterate_succ_last {T d : ℕ} (τ : ℕ → Fin T) {S : Fin T → RegressionTask d}
    (hS : IsRealizable S) (t : ℕ) :
    (S (τ t)).loss (iterate τ S (t + 1)) = 0 := by
  rw [RegressionTask.loss_eq_zero_iff, iterate_succ]
  rcases hS with ⟨u, hu⟩
  exact (fitStep_isUniqueMinDist (S (τ t)) ⟨u, hu (τ t)⟩ (iterate τ S t)).1

/-- Empirical forgetting `F_{τ, S}(k) = (1/k) ∑_{t=0}^{k-1} ‖X_{τ(t)} w_k - y_{τ(t)}‖²` at
iteration `k`. -/
noncomputable def forgetting {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d)
    (k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, (S (τ t)).loss (iterate τ S k)

theorem forgetting_def {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) (k : ℕ) :
    forgetting τ S k = (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, (S (τ t)).loss (iterate τ S k) := by rfl

@[simp]
theorem forgetting_zero {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) :
    forgetting τ S 0 = 0 := by simp [forgetting]

theorem forgetting_nonneg {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) (k : ℕ) :
    0 ≤ forgetting τ S k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun _ _ ↦ RegressionTask.loss_nonneg _ _)

/-- At `k = 1`, forgetting vanishes for every realizable task collection because the single seen
task was just fitted. -/
@[simp]
theorem forgetting_one_of_isRealizable {T d : ℕ} (τ : ℕ → Fin T) {S : Fin T → RegressionTask d}
    (hS : IsRealizable S) :
    forgetting τ S 1 = 0 := by
  have h0 := loss_iterate_succ_last τ hS 0
  simp only [forgetting, Finset.range_one, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
  exact h0

/-- Worst-case forgetting `sup_{S ∈ 𝒮_T} F_{τ, S}(k)` of a task ordering `τ` after `k` iterations
in ambient dimension `d`. -/
noncomputable def worstCaseForgetting {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) (k : ℕ) : ℝ :=
  sSup ((fun S ↦ forgetting τ S k) '' taskCollectionSet T d)

theorem worstCaseForgetting_def {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) (k : ℕ) :
    worstCaseForgetting d τ k = sSup ((fun S ↦ forgetting τ S k) '' taskCollectionSet T d) := by
  rfl

/-- Forgetting of a task ordering `τ` is *not* catastrophic if
`lim_{k → ∞} sup_{S ∈ 𝒮_T} F_{τ, S}(k) = 0`. -/
def IsNotCatastrophicForgetting {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) : Prop :=
  Tendsto (worstCaseForgetting d τ) atTop (𝓝 0)

@[simp]
theorem isNotCatastrophicForgetting_iff {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) :
    IsNotCatastrophicForgetting d τ ↔ Tendsto (worstCaseForgetting d τ) atTop (𝓝 0) := by rfl

/-- Forgetting of a task ordering `τ` is *catastrophic* when its worst-case forgetting does not
converge to `0` as `k → ∞`. -/
def IsCatastrophicForgetting {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) : Prop :=
  ¬ IsNotCatastrophicForgetting d τ

@[simp]
theorem isCatastrophicForgetting_iff {T : ℕ} (d : ℕ) (τ : ℕ → Fin T) :
    IsCatastrophicForgetting d τ ↔ ¬ IsNotCatastrophicForgetting d τ := by rfl

/-! ### Canonical task orderings, random orderings, and averaged iterates -/

/-- Identity ordering `τ(t) = t` (clamped to `0` outside `t < T`) for seeing `T > 0` tasks
once in order `0, 1, ..., T - 1`. -/
def identityOrdering (T : ℕ) (hT : 0 < T) (t : ℕ) : Fin T :=
  if ht : t < T then ⟨t, ht⟩ else ⟨0, hT⟩

@[simp]
theorem identityOrdering_of_lt {T : ℕ} (hT : 0 < T) {t : ℕ} (ht : t < T) :
    identityOrdering T hT t = ⟨t, ht⟩ := by simp [identityOrdering, ht]

/-- Cyclic task ordering `τ(t) = t mod T` visiting tasks `0, 1, ..., T - 1` periodically. -/
def cyclicOrdering (T : ℕ) (hT : 0 < T) (t : ℕ) : Fin T :=
  ⟨t % T, Nat.mod_lt t hT⟩

@[simp]
theorem cyclicOrdering_val {T : ℕ} (hT : 0 < T) (t : ℕ) :
    (cyclicOrdering T hT t).val = t % T := by rfl

@[simp]
theorem cyclicOrdering_add_mul_right {T : ℕ} (hT : 0 < T) (t c : ℕ) :
    cyclicOrdering T hT (t + c * T) = cyclicOrdering T hT t := by
  ext; simp [Nat.add_mul_mod_self_right]

@[simp]
theorem cyclicOrdering_of_lt {T : ℕ} (hT : 0 < T) {t : ℕ} (ht : t < T) :
    cyclicOrdering T hT t = ⟨t, ht⟩ := by
  ext; simp [Nat.mod_eq_of_lt ht]

/-- Uniform probability measure on `Fin T` assigning mass `1 / T` to each task index. -/
noncomputable def uniformTaskMeasure (T : ℕ) : Measure (Fin T) :=
  (T : ℝ≥0∞)⁻¹ • ∑ m : Fin T, Measure.dirac m

@[simp]
theorem uniformTaskMeasure_singleton (T : ℕ) (m : Fin T) :
    uniformTaskMeasure T {m} = (T : ℝ≥0∞)⁻¹ := by
  simp [uniformTaskMeasure]

/-- `uniformTaskMeasure T` is a probability measure on `Fin T`. -/
instance instIsProbabilityMeasureUniformTaskMeasure (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (uniformTaskMeasure T) where
  measure_univ := by
    have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
    have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
    simp [uniformTaskMeasure, ENNReal.inv_mul_cancel hT0 hTtop]

/-- Canonical i.i.d. uniform task-ordering probability measure on `ℕ → Fin T`. -/
noncomputable def uniformTaskOrderingMeasure (T : ℕ) : Measure (ℕ → Fin T) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformTaskMeasure T

/-- `uniformTaskOrderingMeasure T` is a probability measure on `ℕ → Fin T`. -/
instance instIsProbabilityMeasureUniformTaskOrderingMeasure (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (uniformTaskOrderingMeasure T) := by
  unfold uniformTaskOrderingMeasure
  infer_instance

/-- Under `uniformTaskOrderingMeasure T`, the coordinate projections `τ ↦ τ t` are mutually
independent. -/
theorem iIndepFun_uniformTaskOrderingMeasure (T : ℕ) [NeZero T] :
    iIndepFun (fun (t : ℕ) (τ : ℕ → Fin T) ↦ τ t) (uniformTaskOrderingMeasure T) := by
  simpa [uniformTaskOrderingMeasure] using
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformTaskMeasure T)
      (X := fun (_ : ℕ) (m : Fin T) ↦ m) (fun _ ↦ measurable_id))

/-- Under `uniformTaskOrderingMeasure T`, at every iteration `t : ℕ` and for every task `m : Fin T`,
`ℙ[τ(t) = m] = 1 / T`. -/
theorem uniformTaskOrderingMeasure_eval_eq (T : ℕ) [NeZero T] (t : ℕ) (m : Fin T) :
    uniformTaskOrderingMeasure T {τ : ℕ → Fin T | τ t = m} = (T : ℝ≥0∞)⁻¹ := by
  have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformTaskMeasure T) t
  have hmeas : MeasurableSet ({m} : Set (Fin T)) := MeasurableSet.singleton m
  have hm := Measure.map_apply (measurable_pi_apply t) hmeas
    (μ := uniformTaskOrderingMeasure T)
  change (uniformTaskOrderingMeasure T) ((fun τ : ℕ → Fin T ↦ τ t) ⁻¹' {m}) = (T : ℝ≥0∞)⁻¹
  rw [← hm, uniformTaskOrderingMeasure, hmap, uniformTaskMeasure_singleton]

/-- Expected forgetting `F̄_S(k) = 𝔼_τ[F_{τ, S}(k)]` under the uniform i.i.d. task ordering on
`Fin T`. -/
noncomputable def expectedForgetting {T d : ℕ} (S : Fin T → RegressionTask d)
    (k : ℕ) : ℝ :=
  ∫ τ : ℕ → Fin T, forgetting τ S k ∂(uniformTaskOrderingMeasure T)

theorem expectedForgetting_def {T d : ℕ} (S : Fin T → RegressionTask d) (k : ℕ) :
    expectedForgetting S k =
      ∫ τ : ℕ → Fin T, forgetting τ S k ∂(uniformTaskOrderingMeasure T) := by rfl

/-- Average iterate `w̄_k = (1/k) ∑_{t=1}^k w_t` over the first `k` fitted iterates. -/
noncomputable def averageIterate {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d)
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (k : ℝ)⁻¹ • ∑ t ∈ Finset.range k, iterate τ S (t + 1)

theorem averageIterate_def {T d : ℕ} (τ : ℕ → Fin T) (S : Fin T → RegressionTask d) (k : ℕ) :
    averageIterate τ S k = (k : ℝ)⁻¹ • ∑ t ∈ Finset.range k, iterate τ S (t + 1) := by rfl

/-- Cycle-end average iterate `w̄_n = (1/n) ∑_{n'=1}^n w_{T n'}` under cyclic task ordering. -/
noncomputable def cycleAverageIterate {T d : ℕ} (hT : 0 < T) (S : Fin T → RegressionTask d)
    (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, iterate (cyclicOrdering T hT) S ((j + 1) * T)

theorem cycleAverageIterate_def {T d : ℕ} (hT : 0 < T) (S : Fin T → RegressionTask d) (n : ℕ) :
    cycleAverageIterate hT S n =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, iterate (cyclicOrdering T hT) S ((j + 1) * T) := by rfl

/-- Average squared prediction loss `(1/T) ∑_{m=1}^T ‖X_m w - y_m‖²` of an arbitrary predictor `w`
across all `T` tasks in `S`. -/
noncomputable def collectionLoss {T d : ℕ} (S : Fin T → RegressionTask d)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ m : Fin T, (S m).loss w

theorem collectionLoss_def {T d : ℕ} (S : Fin T → RegressionTask d)
    (w : EuclideanSpace ℝ (Fin d)) :
    collectionLoss S w = (T : ℝ)⁻¹ * ∑ m : Fin T, (S m).loss w := by rfl

end Papers.arxiv_2205_09588
