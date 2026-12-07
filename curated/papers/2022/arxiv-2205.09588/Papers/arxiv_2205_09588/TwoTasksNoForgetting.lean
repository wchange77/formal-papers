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

public import Papers.arxiv_2205_09588.PrincipalAngles

/-!
# Two-Task Non-Forgetting Characterization and Cyclic Parameter Convergence

This module formalizes Section 4.1 (`04_non_alternating.tex`), Appendix B.1 (`92_sec4.tex`), and
the two-task cyclic convergence warm-up (`thm:2_tasks_distance` in `05_alternating.tex`) of
`arXiv:2205.09588v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- two-task pairing (`taskPair`) and the exact identity-ordering forgetting formula;
- the necessary and sufficient principal-angle characterization for zero forgetting
  (`thm:noforgetting`), together with four subspace-inclusion sufficient conditions;
- comparison against the looser Doan et al. overlap upper bound (`92_sec4.tex`) with an explicit
  four-dimensional witness;
- the Friedrichs-angle convergence rate and unit-norm tightness (`thm:2_tasks_distance`) for
  cyclic two-task iterates.

## Main declarations

* `Papers.arxiv_2205_09588.taskPair`,
  `Papers.arxiv_2205_09588.forgetting_identity_two_eq`: two-task pairing and exact two-task
  identity-ordering forgetting formula.
* `Papers.arxiv_2205_09588.noForgetting_two_tasks_tfae`,
  `Papers.arxiv_2205_09588.noForgetting_two_tasks_fin_iff`: `TFAE` characterization of zero
  forgetting (`thm:noforgetting`) and sufficient conditions.
* `Papers.arxiv_2205_09588.forgetting_identity_two_le_doan`,
  `Papers.arxiv_2205_09588.exists_doan_loose_witness`: comparison and looseness witness for the
  Doan et al. bound.
* `Papers.arxiv_2205_09588.norm_iterate_cyclic_two_sub_le`,
  `Papers.arxiv_2205_09588.exists_labels_norm_iterate_cyclic_two_sub_eq`: Friedrichs-angle
  parameter-convergence bound (`thm:2_tasks_distance`).

## Source correspondence

* `04_non_alternating.tex`: Section `sec:no_forgetting` and
  `thm:noforgetting`.
* `92_sec4.tex`: Appendix `app:no_forgetting`,
  `sec:example_conditions`, and `app:compare_to_doan`.
* `05_alternating.tex`: Section `sec:two_tasks` warm-up
  (`thm:2_tasks_distance`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Two-task pairing and identity-ordering forgetting -/

section TwoTaskHelpers

/-- Pair two regression tasks with modified target label vectors `y₀` and `y₁`. -/
@[expose] def taskPair {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) : Fin 2 → RegressionTask d
  | 0 => ⟨task₀.numSamples, task₀.designMatrix, y₀⟩
  | 1 => ⟨task₁.numSamples, task₁.designMatrix, y₁⟩

theorem taskPair_def {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    taskPair task₀ task₁ y₀ y₁ =
      ![⟨task₀.numSamples, task₀.designMatrix, y₀⟩,
        ⟨task₁.numSamples, task₁.designMatrix, y₁⟩] := by
  funext i
  fin_cases i <;> rfl

theorem taskPair_zero {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    taskPair task₀ task₁ y₀ y₁ 0 = ⟨task₀.numSamples, task₀.designMatrix, y₀⟩ := by
  rfl

theorem taskPair_one {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    taskPair task₀ task₁ y₀ y₁ 1 = ⟨task₁.numSamples, task₁.designMatrix, y₁⟩ := by
  rfl

@[simp]
theorem taskPair_opMap_zero {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 0).opMap = task₀.opMap := by
  dsimp only [taskPair]
  rw [RegressionTask.opMap_def, RegressionTask.opMap_def]

@[simp]
theorem taskPair_opMap_one {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 1).opMap = task₁.opMap := by
  dsimp only [taskPair]
  rw [RegressionTask.opMap_def, RegressionTask.opMap_def]

@[simp]
theorem taskPair_nullSpace_zero {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 0).nullSpace = task₀.nullSpace := by
  rw [RegressionTask.nullSpace_def, RegressionTask.nullSpace_def, taskPair_opMap_zero]; rfl

@[simp]
theorem taskPair_nullSpace_one {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 1).nullSpace = task₁.nullSpace := by
  rw [RegressionTask.nullSpace_def, RegressionTask.nullSpace_def, taskPair_opMap_one]; rfl

@[simp]
theorem taskPair_rowSpace_zero {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 0).rowSpace = task₀.rowSpace := by
  rw [RegressionTask.rowSpace_def, RegressionTask.rowSpace_def, taskPair_opMap_zero]; rfl

@[simp]
theorem taskPair_rowSpace_one {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 1).rowSpace = task₁.rowSpace := by
  rw [RegressionTask.rowSpace_def, RegressionTask.rowSpace_def, taskPair_opMap_one]; rfl

@[simp]
theorem taskPair_nullProj_zero {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 0).nullProj = task₀.nullProj := by
  rw [RegressionTask.nullProj_eq_starProjection, RegressionTask.nullProj_eq_starProjection,
    taskPair_nullSpace_zero]

@[simp]
theorem taskPair_nullProj_one {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    (taskPair task₀ task₁ y₀ y₁ 1).nullProj = task₁.nullProj := by
  rw [RegressionTask.nullProj_eq_starProjection, RegressionTask.nullProj_eq_starProjection,
    taskPair_nullSpace_one]

private theorem jointNullSpace_fin_two {d : ℕ} (S : Fin 2 → RegressionTask d) :
    jointNullSpace S = (S 0).nullSpace ⊓ (S 1).nullSpace := by
  rw [jointNullSpace_def]
  exact le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
    (le_iInf (Fin.forall_fin_two.mpr ⟨inf_le_left, inf_le_right⟩))

/-- Joint row space of a two-task collection equals `((S 0).nullSpace ⊓ (S 1).nullSpace)ᗮ`. -/
theorem jointRowSpace_fin_two {d : ℕ} (S : Fin 2 → RegressionTask d) :
    jointRowSpace S = ((S 0).nullSpace ⊓ (S 1).nullSpace)ᗮ := by
  rw [jointRowSpace_def, jointNullSpace_fin_two]

/-- Joint row space of `taskPair task₀ task₁ y₀ y₁` equals `(task₀.nullSpace ⊓ task₁.nullSpace)ᗮ`.
-/
theorem jointRowSpace_taskPair {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    jointRowSpace (taskPair task₀ task₁ y₀ y₁) = (task₀.nullSpace ⊓ task₁.nullSpace)ᗮ := by
  rw [jointRowSpace_fin_two]
  simp

/-- Bounded-data characterization for `taskPair`. -/
theorem hasBoundedData_taskPair_iff {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)) :
    HasBoundedData (taskPair task₀ task₁ y₀ y₁) ↔
      ‖task₀.designMatrix‖ ≤ 1 ∧ ‖task₁.designMatrix‖ ≤ 1 := by
  rw [hasBoundedData_iff, Fin.forall_fin_two]
  rfl

/-- Exact forgetting after fitting two realizable tasks sequentially under the identity ordering. -/
theorem forgetting_identity_two_eq {d : ℕ} {S : Fin 2 → RegressionTask d} (hS : IsRealizable S) :
    forgetting (identityOrdering 2 (by decide)) S 2 =
      (1 / 2 : ℝ) * ‖(S 0).opMap ((S 1).nullProj ((S 0).nullProj (minNormSolution S)))‖ ^ 2 := by
  rw [forgetting_eq_sum_opMap_iterNullProj _ (opMap_minNormSolution hS) 2]
  have hiter : iterNullProj (identityOrdering 2 (by decide)) S 2 =
      (S 1).nullProj ∘L (S 0).nullProj := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [iterNullProj_succ, iterNullProj_succ, iterNullProj_zero,
      identityOrdering_of_lt _ (by decide), identityOrdering_of_lt _ (by decide)]
    simp [ContinuousLinearMap.comp_apply]
  have h0 : identityOrdering 2 (by decide) 0 = 0 := identityOrdering_of_lt _ (by decide)
  have h1 : identityOrdering 2 (by decide) 1 = 1 := identityOrdering_of_lt _ (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, hiter,
    ContinuousLinearMap.comp_apply, RegressionTask.opMap_nullProj_apply, norm_zero,
    zero_pow two_ne_zero, add_zero]
  norm_num

private theorem forgetting_identity_two_taskPair {d : ℕ} (task₀ task₁ : RegressionTask d)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples))
    (hR : IsRealizable (taskPair task₀ task₁ y₀ y₁)) :
    forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 =
      (1 / 2 : ℝ) * ‖task₀.opMap (task₁.nullProj (task₀.nullProj
        (minNormSolution (taskPair task₀ task₁ y₀ y₁))))‖ ^ 2 := by
  rw [forgetting_identity_two_eq hR, taskPair_opMap_zero, taskPair_nullProj_zero,
    taskPair_nullProj_one]; rfl

end TwoTaskHelpers

/-! ### Non-forgetting characterization for two tasks (`thm:noforgetting`) -/

section NoForgettingTwoTasks

private theorem opMap_comp_nullProj_eq_zero_iff_id_sub {d : ℕ} (task₀ task₁ : RegressionTask d) :
    task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0 ↔
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₀.nullProj) ∘L
        (task₁.nullProj ∘L task₀.nullProj) = 0 := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : task₀.opMap (task₁.nullProj (task₀.nullProj v)) = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
      task₀.id_sub_nullProj_eq_rowSpace_starProjection, Submodule.starProjection_apply_eq_zero_iff,
      task₀.rowSpace_orthogonal]
    exact (task₀.mem_nullSpace_iff _).mpr hv
  · intro h
    calc task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj
        = (task₀.opMap ∘L
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₀.nullProj)) ∘L
            (task₁.nullProj ∘L task₀.nullProj) := by rw [task₀.opMap_comp_id_sub_nullProj]
      _ = task₀.opMap ∘L
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₀.nullProj) ∘L
              (task₁.nullProj ∘L task₀.nullProj)) := ContinuousLinearMap.comp_assoc _ _ _
      _ = 0 := by rw [h, ContinuousLinearMap.comp_zero]

/-- Operator-vanishing characterization in terms of `taskPrincipalCosines`. -/
theorem opMap_comp_nullProj_eq_zero_iff_principalCosines {d : ℕ}
    (task₀ task₁ : RegressionTask d) :
    task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0 ↔
      ∀ i : ℕ, taskPrincipalCosines task₀ task₁ i = 0 ∨ taskPrincipalCosines task₀ task₁ i = 1 := by
  rw [opMap_comp_nullProj_eq_zero_iff_id_sub]
  let T := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₀.nullProj) ∘L
    (task₁.nullProj ∘L task₀.nullProj)
  let g : ℕ → ℝ := fun i ↦
    (taskPrincipalCosines task₀ task₁ i ^ 2) ^ (2 * 1 - 1) *
      (1 - taskPrincipalCosines task₀ task₁ i ^ 2)
  have hT_sq : ‖T‖ ^ 2 = sSup (Set.range g) := by
    simpa [T, g, pow_one] using norm_id_sub_nullProj_comp_pow_sq task₀ task₁ (n := 1) (by decide)
  have hg_nn : ∀ i : ℕ, 0 ≤ g i := fun i ↦
    mul_nonneg (pow_nonneg (sq_nonneg _) _)
      (sub_nonneg.mpr (pow_le_one₀ (taskPrincipalCosines_nonneg task₀ task₁ i)
        (taskPrincipalCosines_le_one task₀ task₁ i)))
  have hg_bdd : BddAbove (Set.range g) := ⟨1, by
    rintro _ ⟨i, rfl⟩
    have hsq1 : taskPrincipalCosines task₀ task₁ i ^ 2 ≤ 1 :=
      pow_le_one₀ (taskPrincipalCosines_nonneg task₀ task₁ i)
        (taskPrincipalCosines_le_one task₀ task₁ i)
    simp only [g, show 2 * 1 - 1 = 1 by decide, pow_one]
    nlinarith [sq_nonneg (taskPrincipalCosines task₀ task₁ i)]⟩
  have hzero : T = 0 ↔ ∀ i : ℕ, g i = 0 := by
    constructor
    · intro h i
      have hsup : sSup (Set.range g) = 0 := by
        rw [← hT_sq, h, norm_zero, zero_pow two_ne_zero]
      exact le_antisymm (hsup ▸ le_csSup hg_bdd ⟨i, rfl⟩) (hg_nn i)
    · intro h
      have hsup : sSup (Set.range g) = 0 :=
        le_antisymm (csSup_le ⟨g 0, 0, rfl⟩ (by rintro _ ⟨i, rfl⟩; exact (h i).le))
          (le_trans (hg_nn 0) (le_csSup hg_bdd ⟨0, rfl⟩))
      have hsq : ‖T‖ ^ 2 = 0 := hT_sq.trans hsup
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [hzero]
  refine forall_congr' fun i ↦ ?_
  have hc0 : 0 ≤ taskPrincipalCosines task₀ task₁ i := taskPrincipalCosines_nonneg task₀ task₁ i
  simp only [g, show 2 * 1 - 1 = 1 by decide, pow_one, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      nlinarith
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [h, one_pow])

private theorem principalCosines_zero_or_one_iff_angle {d : ℕ}
    (task₀ task₁ : RegressionTask d) (i : ℕ) :
    taskPrincipalCosines task₀ task₁ i = 0 ∨ taskPrincipalCosines task₀ task₁ i = 1 ↔
      taskPrincipalAngle task₀ task₁ i = 0 ∨ taskPrincipalAngle task₀ task₁ i = Real.pi / 2 := by
  constructor
  · rintro (h | h)
    · exact Or.inr (by rw [taskPrincipalAngle_def, h, Real.arccos_zero])
    · exact Or.inl (by rw [taskPrincipalAngle_def, h, Real.arccos_one])
  · rintro (h | h)
    · right
      rw [← cos_taskPrincipalAngle, h, Real.cos_zero]
    · left
      rw [← cos_taskPrincipalAngle, h, Real.cos_pi_div_two]

/-- Theorem `thm:noforgetting` (`04_non_alternating.tex:49–76`, `92_sec4.tex:34–310`): four-way
equivalence for zero forgetting after learning two tasks under the identity ordering. -/
theorem noForgetting_two_tasks_tfae {d : ℕ} {task₀ task₁ : RegressionTask d}
    (h₀ : ‖task₀.designMatrix‖ ≤ 1) (h₁ : ‖task₁.designMatrix‖ ≤ 1) :
    List.TFAE [
      ∀ (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
        (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)),
        taskPair task₀ task₁ y₀ y₁ ∈ taskCollectionSet 2 d →
          forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0,
      ∀ (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
        (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)),
        IsRealizable (taskPair task₀ task₁ y₀ y₁) →
          forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0,
      task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0,
      ∀ i : ℕ, taskPrincipalAngle task₀ task₁ i = 0 ∨
        taskPrincipalAngle task₀ task₁ i = Real.pi / 2
    ] := by
  have h13 : (∀ y₀ y₁, taskPair task₀ task₁ y₀ y₁ ∈ taskCollectionSet 2 d →
      forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0) →
      task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0 := by
    intro hfor
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply]
    let J := task₀.nullSpace ⊓ task₁.nullSpace
    let u := Jᗮ.starProjection v
    have hsplit : v = u + J.starProjection v := by
      dsimp [u]
      rw [J.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply, sub_add_cancel]
    have hJ : J.starProjection v ∈ J := J.starProjection_apply_mem v
    have hkillJ : task₀.opMap (task₁.nullProj (task₀.nullProj (J.starProjection v))) = 0 := by
      rw [task₀.nullProj_eq_starProjection, task₀.nullSpace.starProjection_eq_self_iff.mpr hJ.1,
        task₁.nullProj_eq_starProjection, task₁.nullSpace.starProjection_eq_self_iff.mpr hJ.2]
      exact (task₀.mem_nullSpace_iff _).mp hJ.1
    rw [hsplit, map_add, map_add, map_add, hkillJ, add_zero]
    by_cases hu : u = 0
    · simp [hu]
    · let w_star := ‖u‖⁻¹ • u
      have hw_norm : ‖w_star‖ = 1 := by
        simp [w_star, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hw_mem : w_star ∈ Jᗮ := Jᗮ.smul_mem _ (Jᗮ.starProjection_apply_mem v)
      let S := taskPair task₀ task₁ (task₀.opMap w_star) (task₁.opMap w_star)
      have hS_sol : w_star ∈ offlineSolutionSet S := by
        rw [mem_offlineSolutionSet_iff, Fin.forall_fin_two]
        constructor
        · dsimp only [S, taskPair]
          change (⟨task₀.numSamples, task₀.designMatrix, task₀.opMap w_star⟩ :
            RegressionTask d).opMap w_star = task₀.opMap w_star
          rw [RegressionTask.opMap_def, RegressionTask.opMap_def]
        · dsimp only [S, taskPair]
          change (⟨task₁.numSamples, task₁.designMatrix, task₁.opMap w_star⟩ :
            RegressionTask d).opMap w_star = task₁.opMap w_star
          rw [RegressionTask.opMap_def, RegressionTask.opMap_def]
      have hS_real : IsRealizable S :=
        (isRealizable_iff S).mpr ⟨w_star, (mem_offlineSolutionSet_iff S w_star).mp hS_sol⟩
      have hS_mem : S ∈ taskCollectionSet 2 d := by
        rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_taskPair_iff,
          isJointlyRealizable_iff]
        exact ⟨⟨h₀, h₁⟩, ⟨w_star, hw_norm.le, (mem_offlineSolutionSet_iff S w_star).mp hS_sol⟩⟩
      have hmin : minNormSolution S = w_star := by
        rw [minNormSolution_eq_starProjection hS_sol, jointRowSpace_taskPair]
        exact Jᗮ.starProjection_eq_self_iff.mpr hw_mem
      have hfor0 := hfor (task₀.opMap w_star) (task₁.opMap w_star) hS_mem
      rw [forgetting_identity_two_taskPair _ _ _ _ hS_real, hmin] at hfor0
      have hnorm0 : ‖task₀.opMap (task₁.nullProj (task₀.nullProj w_star))‖ = 0 := by
        have hsq0 : ‖task₀.opMap (task₁.nullProj (task₀.nullProj w_star))‖ ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq0
      have hw_kill : task₀.opMap (task₁.nullProj (task₀.nullProj w_star)) = 0 :=
        norm_eq_zero.mp hnorm0
      have hu_eq : u = ‖u‖ • w_star := by
        dsimp [w_star]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
      rw [hu_eq, map_smul, map_smul, map_smul, hw_kill, smul_zero]
  have h32 : task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0 →
      ∀ y₀ y₁, IsRealizable (taskPair task₀ task₁ y₀ y₁) →
        forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0 := by
    intro h0 y₀ y₁ hR
    rw [forgetting_identity_two_taskPair _ _ _ _ hR]
    have hv := DFunLike.congr_fun h0
      (minNormSolution (taskPair task₀ task₁ y₀ y₁))
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hv
    rw [hv, norm_zero, zero_pow two_ne_zero, mul_zero]
  have h21 : (∀ y₀ y₁, IsRealizable (taskPair task₀ task₁ y₀ y₁) →
      forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0) →
      ∀ y₀ y₁, taskPair task₀ task₁ y₀ y₁ ∈ taskCollectionSet 2 d →
        forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0 := by
    intro h y₀ y₁ hmem
    rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hmem
    exact h y₀ y₁ hmem.2.isRealizable
  have h34 : task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0 ↔
      ∀ i : ℕ, taskPrincipalAngle task₀ task₁ i = 0 ∨
        taskPrincipalAngle task₀ task₁ i = Real.pi / 2 := by
    rw [opMap_comp_nullProj_eq_zero_iff_principalCosines]
    exact forall_congr' fun i ↦ principalCosines_zero_or_one_iff_angle task₀ task₁ i
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Finite-index principal-angle characterization over `Fin (min task₀.rank task₁.rank)`. -/
theorem noForgetting_two_tasks_fin_iff {d : ℕ} {task₀ task₁ : RegressionTask d}
    (h₀ : ‖task₀.designMatrix‖ ≤ 1) (h₁ : ‖task₁.designMatrix‖ ≤ 1) :
    (∀ (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
      (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples)),
      taskPair task₀ task₁ y₀ y₁ ∈ taskCollectionSet 2 d →
        forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0) ↔
      ∀ i : Fin (min task₀.rank task₁.rank),
        taskPrincipalAngle task₀ task₁ i = 0 ∨ taskPrincipalAngle task₀ task₁ i = Real.pi / 2 := by
  have htfae := (noForgetting_two_tasks_tfae h₀ h₁).out 1 4
  rw [htfae]
  constructor
  · intro h i
    exact h i.1
  · intro h i
    by_cases hi : i < min task₀.rank task₁.rank
    · exact h ⟨i, hi⟩
    · right
      rw [taskPrincipalAngle_def, taskPrincipalCosines_of_min_rank_le task₀ task₁ (not_lt.mp hi),
        Real.arccos_zero]

private theorem opMap_comp_nullProj_eq_zero_of_nullSpace_le {d : ℕ}
    {task₀ task₁ : RegressionTask d} (h : task₀.nullSpace ≤ task₁.nullSpace) :
    task₀.opMap ∘L task₁.nullProj ∘L task₀.nullProj = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : task₀.nullProj v ∈ task₁.nullSpace := h (by simp [task₀.nullProj_eq_starProjection])
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zero_apply,
    task₁.nullProj_eq_starProjection, task₁.nullSpace.starProjection_eq_self_iff.mpr hv,
    task₀.opMap_nullProj_apply]

/-- Sufficient condition (a1) (`92_sec4.tex:74`): `task₁.rowSpace ≤ task₀.rowSpace` implies zero
identity-ordering forgetting. -/
theorem noForgetting_of_rowSpace_le {d : ℕ} {task₀ task₁ : RegressionTask d}
    (h : task₁.rowSpace ≤ task₀.rowSpace)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples))
    (hR : IsRealizable (taskPair task₀ task₁ y₀ y₁)) :
    forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0 := by
  have hnull : task₀.nullSpace ≤ task₁.nullSpace := by
    rw [← task₀.rowSpace_orthogonal, ← task₁.rowSpace_orthogonal]
    exact Submodule.orthogonal_le h
  have h0 := opMap_comp_nullProj_eq_zero_of_nullSpace_le hnull
  rw [forgetting_identity_two_taskPair _ _ _ _ hR]
  have hv := DFunLike.congr_fun h0 (minNormSolution (taskPair task₀ task₁ y₀ y₁))
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hv
  rw [hv, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Sufficient condition (a2) (`92_sec4.tex:76`): `task₀.rowSpace ≤ task₁.rowSpace` implies zero
identity-ordering forgetting. -/
theorem noForgetting_of_rowSpace_ge {d : ℕ} {task₀ task₁ : RegressionTask d}
    (h : task₀.rowSpace ≤ task₁.rowSpace)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples))
    (hR : IsRealizable (taskPair task₀ task₁ y₀ y₁)) :
    forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0 := by
  have hnull : task₁.nullSpace ≤ task₀.nullSpace := by
    rw [← task₀.rowSpace_orthogonal, ← task₁.rowSpace_orthogonal]
    exact Submodule.orthogonal_le h
  rw [forgetting_identity_two_taskPair _ _ _ _ hR]
  have hv : task₁.nullProj (task₀.nullProj (minNormSolution (taskPair task₀ task₁ y₀ y₁))) ∈
      task₀.nullSpace := by
    rw [task₁.nullProj_eq_starProjection]
    exact hnull (task₁.nullSpace.starProjection_apply_mem _)
  rw [(task₀.mem_nullSpace_iff _).mp hv, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Sufficient condition (b1) (`92_sec4.tex:79`): `task₁.rowSpace ≤ task₀.nullSpace` implies zero
identity-ordering forgetting. -/
theorem noForgetting_of_rowSpace_le_nullSpace {d : ℕ} {task₀ task₁ : RegressionTask d}
    (h : task₁.rowSpace ≤ task₀.nullSpace)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples))
    (hR : IsRealizable (taskPair task₀ task₁ y₀ y₁)) :
    forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0 := by
  rw [forgetting_identity_two_taskPair _ _ _ _ hR]
  let w := minNormSolution (taskPair task₀ task₁ y₀ y₁)
  have hmem0 : task₀.nullProj w ∈ task₀.nullSpace := by simp [task₀.nullProj_eq_starProjection]
  have hmem_sub : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₁.nullProj)
      (task₀.nullProj w) ∈ task₀.nullSpace := by
    rw [task₁.id_sub_nullProj_eq_rowSpace_starProjection]
    exact h (task₁.rowSpace.starProjection_apply_mem _)
  have hmem1 : task₁.nullProj (task₀.nullProj w) ∈ task₀.nullSpace := by
    have heq : task₁.nullProj (task₀.nullProj w) =
        task₀.nullProj w -
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task₁.nullProj)
            (task₀.nullProj w) := by
      simp
    rw [heq]
    exact task₀.nullSpace.sub_mem hmem0 hmem_sub
  rw [(task₀.mem_nullSpace_iff _).mp hmem1, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Sufficient condition (b2) (`92_sec4.tex:81`): `task₀.nullSpace ≤ task₁.rowSpace` implies zero
identity-ordering forgetting. -/
theorem noForgetting_of_nullSpace_le_rowSpace {d : ℕ} {task₀ task₁ : RegressionTask d}
    (h : task₀.nullSpace ≤ task₁.rowSpace)
    (y₀ : EuclideanSpace ℝ (Fin task₀.numSamples))
    (y₁ : EuclideanSpace ℝ (Fin task₁.numSamples))
    (hR : IsRealizable (taskPair task₀ task₁ y₀ y₁)) :
    forgetting (identityOrdering 2 (by decide)) (taskPair task₀ task₁ y₀ y₁) 2 = 0 := by
  rw [forgetting_identity_two_taskPair _ _ _ _ hR]
  have hmem : task₀.nullProj (minNormSolution (taskPair task₀ task₁ y₀ y₁)) ∈ task₁.nullSpaceᗮ := by
    rw [task₀.nullProj_eq_starProjection, task₁.nullSpace_orthogonal]
    exact h (task₀.nullSpace.starProjection_apply_mem _)
  have hkill : task₁.nullProj (task₀.nullProj (minNormSolution (taskPair task₀ task₁ y₀ y₁))) =
      0 := by
    rw [task₁.nullProj_eq_starProjection]
    exact (task₁.nullSpace.starProjection_apply_eq_zero_iff).mpr hmem
  rw [hkill, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero]

end NoForgettingTwoTasks

/-! ### Comparison to the Doan et al. overlap upper bound (`92_sec4.tex:321–426`) -/

section DoanComparison

/-- Doan et al. overlap upper bound (`eq:doan_our`, `92_sec4.tex:332–389`). -/
theorem forgetting_identity_two_le_doan {d : ℕ} {S : Fin 2 → RegressionTask d}
    (hS : IsRealizable S) :
    forgetting (identityOrdering 2 (by decide)) S 2 ≤
      (1 / 2 : ℝ) * ‖(S 0).opMap‖ ^ 2 *
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S 0).nullProj) ∘L
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S 1).nullProj)‖ ^ 2 *
        ‖(S 0).nullProj (-(minNormSolution S))‖ ^ 2 := by
  rw [forgetting_identity_two_eq hS]
  let P₀ := (S 0).nullProj
  let P₁ := (S 1).nullProj
  let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  let w_star := minNormSolution S
  have hid : (S 0).opMap (P₁ (P₀ w_star)) =
      (S 0).opMap (((I - P₀) ∘L (I - P₁)) (P₀ (-w_star))) := by
    have hsub : (I - P₀) (P₁ (P₀ w_star)) = ((I - P₀) ∘L (I - P₁)) (P₀ (-w_star)) := by
      have h0 : P₀ (P₀ w_star) = P₀ w_star := (S 0).nullProj_apply_idem w_star
      simp only [ContinuousLinearMap.comp_apply, sub_apply]
      dsimp only [I]
      simp only [ContinuousLinearMap.id_apply, map_neg, map_sub, h0]
      abel
    calc (S 0).opMap (P₁ (P₀ w_star))
        = (S 0).opMap ((I - P₀) (P₁ (P₀ w_star))) := by
          simp [I, P₀]
      _ = (S 0).opMap (((I - P₀) ∘L (I - P₁)) (P₀ (-w_star))) := by rw [hsub]
  have hnorm : ‖(S 0).opMap (P₁ (P₀ w_star))‖ ≤
      ‖(S 0).opMap‖ * ‖(I - P₀) ∘L (I - P₁)‖ * ‖P₀ (-w_star)‖ := by
    rw [hid]
    calc ‖(S 0).opMap (((I - P₀) ∘L (I - P₁)) (P₀ (-w_star)))‖
        ≤ ‖(S 0).opMap‖ * ‖((I - P₀) ∘L (I - P₁)) (P₀ (-w_star))‖ := (S 0).opMap.le_opNorm _
      _ ≤ ‖(S 0).opMap‖ * (‖(I - P₀) ∘L (I - P₁)‖ * ‖P₀ (-w_star)‖) :=
          mul_le_mul_of_nonneg_left (((I - P₀) ∘L (I - P₁)).le_opNorm _) (norm_nonneg _)
      _ = ‖(S 0).opMap‖ * ‖(I - P₀) ∘L (I - P₁)‖ * ‖P₀ (-w_star)‖ := by ring
  have hsq : ‖(S 0).opMap (P₁ (P₀ w_star))‖ ^ 2 ≤
      ‖(S 0).opMap‖ ^ 2 * ‖(I - P₀) ∘L (I - P₁)‖ ^ 2 * ‖P₀ (-w_star)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa [mul_pow] using hpow
  nlinarith

private noncomputable def doanMatrix0 : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of (fun _ j ↦ if (j : ℕ) = 0 then (1 : ℝ) else 0)

private noncomputable def doanLabels0 : EuclideanSpace ℝ (Fin 1) :=
  (1 / Real.sqrt 2) • (EuclideanSpace.single 0 (1 : ℝ))

private noncomputable def doanMatrix1 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of (fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)

private noncomputable def doanLabels1 : EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt 2) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))

/-- Explicit two-task witness from `92_sec4.tex:404–407` with `X₁ = [1, 0, 0, 0]` and
`X₂ = [[1, 0, 0, 0], [0, 1, 0, 0]]`, demonstrating looseness of the Doan et al. bound. -/
noncomputable def doanWitnessCollection : Fin 2 → RegressionTask 4
  | 0 => ⟨1, doanMatrix0, doanLabels0⟩
  | 1 => ⟨2, doanMatrix1, doanLabels1⟩

private theorem doanWitness_zero :
    doanWitnessCollection 0 = ⟨1, doanMatrix0, doanLabels0⟩ := by rfl

private theorem doanWitness_one :
    doanWitnessCollection 1 = ⟨2, doanMatrix1, doanLabels1⟩ := by rfl

private theorem doanWitness_opMap_zero (u : EuclideanSpace ℝ (Fin 4)) :
    (⟨1, doanMatrix0, doanLabels0⟩ : RegressionTask 4).opMap u =
      u 0 • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
  rw [RegressionTask.opMap_apply]
  ext i
  fin_cases i
  change ((Matrix.toLpLin 2 2 doanMatrix0) u) 0 = _
  rw [Matrix.toLpLin_apply]
  change (doanMatrix0.mulVec u.ofLp) 0 = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp [doanMatrix0]

private theorem doanWitness_opMap_one (u : EuclideanSpace ℝ (Fin 4)) :
    (⟨2, doanMatrix1, doanLabels1⟩ : RegressionTask 4).opMap u =
      u 0 • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        u 1 • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  rw [RegressionTask.opMap_apply]
  ext i
  fin_cases i <;>
  · change ((Matrix.toLpLin 2 2 doanMatrix1) u) _ = _
    rw [Matrix.toLpLin_apply]
    change (doanMatrix1.mulVec u.ofLp) _ = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp [doanMatrix1]

/-- Looseness witness (`92_sec4.tex:400–407`): `doanWitnessCollection ∈ taskCollectionSet 2 4`
has zero forgetting and `rowSpace 0 ≤ rowSpace 1`, yet the Doan et al. upper bound equals `1 / 4`.
-/
theorem exists_doan_loose_witness :
    doanWitnessCollection ∈ taskCollectionSet 2 4 ∧
      forgetting (identityOrdering 2 (by decide)) doanWitnessCollection 2 = 0 ∧
      (doanWitnessCollection 0).rowSpace ≤ (doanWitnessCollection 1).rowSpace ∧
      (1 / 2 : ℝ) * ‖(doanWitnessCollection 0).opMap‖ ^ 2 *
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
            (doanWitnessCollection 0).nullProj) ∘L
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
            (doanWitnessCollection 1).nullProj)‖ ^ 2 *
        ‖(doanWitnessCollection 0).nullProj (-(minNormSolution doanWitnessCollection))‖ ^ 2 =
        1 / 4 := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 (1 : ℝ)
  let w_star : EuclideanSpace ℝ (Fin 4) := (1 / Real.sqrt 2) • (e₀ + e₁)
  have horth4 : Orthonormal ℝ (fun i : Fin 4 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth4.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth4.1 1
  have hw_sq : ‖w_star‖ ^ 2 = 1 := by
    have h01 : ⟪e₀, e₁⟫_ℝ = 0 := horth4.2 (by decide)
    have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, he₀_norm, he₁_norm, h01]
      norm_num
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num), hsum_sq]
    norm_num
  have hw_norm : ‖w_star‖ = 1 := by nlinarith [norm_nonneg w_star]
  have hw_sol0 : (doanWitnessCollection 0).opMap w_star = (doanWitnessCollection 0).labels := by
    rw [doanWitness_zero, doanWitness_opMap_zero]
    dsimp only
    simp [doanLabels0, w_star, e₀, e₁]
  have hw_sol1 : (doanWitnessCollection 1).opMap w_star = (doanWitnessCollection 1).labels := by
    rw [doanWitness_one, doanWitness_opMap_one]
    dsimp only
    simp [doanLabels1, w_star, e₀, e₁, smul_add]
  have hw_sol : w_star ∈ offlineSolutionSet doanWitnessCollection :=
    (mem_offlineSolutionSet_iff _ _).mpr (Fin.forall_fin_two.mpr ⟨hw_sol0, hw_sol1⟩)
  have hop0_norm : ‖(doanWitnessCollection 0).opMap‖ = 1 := by
    rw [doanWitness_zero]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [doanWitness_opMap_zero, norm_smul,
        (EuclideanSpace.orthonormal_single : Orthonormal ℝ
          (fun i : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ))).1 0, mul_one, Real.norm_eq_abs,
        one_mul]
      exact PiLp.norm_apply_le u 0
    · have h1 := (⟨1, doanMatrix0, doanLabels0⟩ : RegressionTask 4).opMap.le_opNorm e₀
      have he00 : e₀ 0 = 1 := by simp [e₀]
      have hsingle1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
        (EuclideanSpace.orthonormal_single :
          Orthonormal ℝ (fun i : Fin 1 ↦ EuclideanSpace.single i (1 : ℝ))).1 0
      rw [doanWitness_opMap_zero, he00, one_smul, hsingle1, he₀_norm, mul_one] at h1
      exact h1
  have hop1_le : ‖(doanWitnessCollection 1).opMap‖ ≤ 1 := by
    rw [doanWitness_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    have hsq : ‖(⟨2, doanMatrix1, doanLabels1⟩ : RegressionTask 4).opMap u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [doanWitness_opMap_one]
      have horth2 : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
        EuclideanSpace.orthonormal_single
      have h01 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
          EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = 0 := horth2.2 (by decide)
      rw [norm_add_sq_real, norm_smul, norm_smul, horth2.1 0, horth2.1 1, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, h01, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, sq_abs, mul_zero, mul_zero, mul_zero, add_zero,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      have h2 := sq_nonneg (u 2)
      have h3 := sq_nonneg (u 3)
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg ((⟨2, doanMatrix1, doanLabels1⟩ : RegressionTask 4).opMap u),
      norm_nonneg u]
  have hmem : doanWitnessCollection ∈ taskCollectionSet 2 4 := by
    rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_iff,
      isJointlyRealizable_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, w_star, hw_norm.le,
      (mem_offlineSolutionSet_iff _ _).mp hw_sol⟩
    · rw [← (doanWitnessCollection 0).norm_opMap_eq_norm_designMatrix, hop0_norm]
    · rw [← (doanWitnessCollection 1).norm_opMap_eq_norm_designMatrix]; exact hop1_le
  have hnull_le : (doanWitnessCollection 1).nullSpace ≤ (doanWitnessCollection 0).nullSpace := by
    intro u hu
    rw [doanWitness_one, RegressionTask.mem_nullSpace_iff, doanWitness_opMap_one] at hu
    have hu0 : u 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.zero_apply] at h0
      simpa using h0
    rw [doanWitness_zero, RegressionTask.mem_nullSpace_iff, doanWitness_opMap_zero, hu0,
      zero_smul]
  have hrow_le : (doanWitnessCollection 0).rowSpace ≤ (doanWitnessCollection 1).rowSpace := by
    rw [(doanWitnessCollection 0).rowSpace_eq_nullSpace_orthogonal,
      (doanWitnessCollection 1).rowSpace_eq_nullSpace_orthogonal]
    exact Submodule.orthogonal_le hnull_le
  have he₀_row0 : e₀ ∈ (doanWitnessCollection 0).rowSpace := by
    rw [(doanWitnessCollection 0).rowSpace_eq_nullSpace_orthogonal, Submodule.mem_orthogonal]
    intro z hz
    rw [doanWitness_zero, RegressionTask.mem_nullSpace_iff, doanWitness_opMap_zero] at hz
    have hz0 : z 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz
      rw [PiLp.smul_apply, PiLp.zero_apply] at h0
      simpa using h0
    dsimp [e₀]
    simp [EuclideanSpace.inner_single_right, hz0]
  have he₁_null0 : e₁ ∈ (doanWitnessCollection 0).nullSpace := by
    rw [doanWitness_zero, RegressionTask.mem_nullSpace_iff, doanWitness_opMap_zero]
    simp [e₁]
  have he₀_row1 : e₀ ∈ (doanWitnessCollection 1).rowSpace := hrow_le he₀_row0
  have he₁_row1 : e₁ ∈ (doanWitnessCollection 1).rowSpace := by
    rw [(doanWitnessCollection 1).rowSpace_eq_nullSpace_orthogonal, Submodule.mem_orthogonal]
    intro z hz
    rw [doanWitness_one, RegressionTask.mem_nullSpace_iff, doanWitness_opMap_one] at hz
    have hz1 : z 1 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.zero_apply] at h1
      simpa using h1
    dsimp [e₁]
    simp [EuclideanSpace.inner_single_right, hz1]
  have hw_joint : w_star ∈ jointRowSpace doanWitnessCollection := by
    rw [jointRowSpace_eq_iSup_rowSpace]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 1 he₀_row1) (Submodule.mem_iSup_of_mem 1 he₁_row1))
  have hmin : minNormSolution doanWitnessCollection = w_star := by
    rw [minNormSolution_eq_starProjection hw_sol]
    exact (jointRowSpace doanWitnessCollection).starProjection_eq_self_iff.mpr hw_joint
  have hfor0 : forgetting (identityOrdering 2 (by decide)) doanWitnessCollection 2 = 0 := by
    rw [forgetting_identity_two_eq ((isRealizable_iff _).mpr
      ⟨w_star, (mem_offlineSolutionSet_iff _ _).mp hw_sol⟩), hmin]
    have hmem_null0 : (doanWitnessCollection 1).nullProj
        ((doanWitnessCollection 0).nullProj w_star) ∈ (doanWitnessCollection 0).nullSpace := by
      rw [(doanWitnessCollection 1).nullProj_eq_starProjection]
      exact hnull_le ((doanWitnessCollection 1).nullSpace.starProjection_apply_mem _)
    rw [((doanWitnessCollection 0).mem_nullSpace_iff _).mp hmem_null0, norm_zero,
      zero_pow two_ne_zero, mul_zero]
  have hoverlap_norm :
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
          (doanWitnessCollection 0).nullProj) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
          (doanWitnessCollection 1).nullProj)‖ = 1 := by
    rw [(doanWitnessCollection 0).id_sub_nullProj_eq_rowSpace_starProjection,
      (doanWitnessCollection 1).id_sub_nullProj_eq_rowSpace_starProjection]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [ContinuousLinearMap.comp_apply, one_mul]
      exact ((doanWitnessCollection 0).rowSpace.norm_starProjection_apply_le _).trans
        ((doanWitnessCollection 1).rowSpace.norm_starProjection_apply_le u)
    · have h1 := ((doanWitnessCollection 0).rowSpace.starProjection ∘L
        (doanWitnessCollection 1).rowSpace.starProjection).le_opNorm e₀
      rw [ContinuousLinearMap.comp_apply,
        (doanWitnessCollection 1).rowSpace.starProjection_eq_self_iff.mpr he₀_row1,
        (doanWitnessCollection 0).rowSpace.starProjection_eq_self_iff.mpr he₀_row0,
        he₀_norm, mul_one] at h1
      exact h1
  have hproj_w : (doanWitnessCollection 0).nullProj (-w_star) =
      -((1 / Real.sqrt 2) • e₁) := by
    rw [map_neg, (doanWitnessCollection 0).nullProj_eq_starProjection]
    have hw_eq : w_star = (1 / Real.sqrt 2) • e₀ + (1 / Real.sqrt 2) • e₁ := by
      simp [w_star, smul_add]
    have he₀_orth : e₀ ∈ (doanWitnessCollection 0).nullSpaceᗮ := by
      rwa [(doanWitnessCollection 0).nullSpace_orthogonal]
    rw [hw_eq, map_add, map_smul, map_smul,
      ((doanWitnessCollection 0).nullSpace.starProjection_apply_eq_zero_iff).mpr he₀_orth,
      (doanWitnessCollection 0).nullSpace.starProjection_eq_self_iff.mpr he₁_null0,
      smul_zero, zero_add]
  have hproj_sq :
      ‖(doanWitnessCollection 0).nullProj (-(minNormSolution doanWitnessCollection))‖ ^ 2 =
        1 / 2 := by
    rw [hmin, hproj_w, norm_neg, norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨hmem, hfor0, hrow_le, ?_⟩
  rw [hop0_norm, hoverlap_norm, hproj_sq]
  norm_num

end DoanComparison

/-! ### Cyclic two-task convergence to the offline solution (`thm:2_tasks_distance`) -/

section CyclicTwoTasksDistance

/-- Any `w_star` lies in `offlineSolutionSet` of `taskPair task₀ task₁` with induced labels. -/
theorem mem_offlineSolutionSet_taskPair {d : ℕ} (task₀ task₁ : RegressionTask d)
    (w_star : EuclideanSpace ℝ (Fin d)) :
    w_star ∈ offlineSolutionSet
      (taskPair task₀ task₁ (task₀.opMap w_star) (task₁.opMap w_star)) := by
  rw [mem_offlineSolutionSet_iff, Fin.forall_fin_two]
  constructor
  · dsimp only [taskPair]
    change (⟨task₀.numSamples, task₀.designMatrix, task₀.opMap w_star⟩ :
      RegressionTask d).opMap w_star = task₀.opMap w_star
    rw [RegressionTask.opMap_def, RegressionTask.opMap_def]
  · dsimp only [taskPair]
    change (⟨task₁.numSamples, task₁.designMatrix, task₁.opMap w_star⟩ :
      RegressionTask d).opMap w_star = task₁.opMap w_star
    rw [RegressionTask.opMap_def, RegressionTask.opMap_def]

/-- Cumulative cyclic two-task projection operator after `n` cycles. -/
theorem iterNullProj_cyclic_two {d : ℕ} (S : Fin 2 → RegressionTask d) (n : ℕ) :
    iterNullProj (cyclicOrdering 2 (by decide)) S (2 * n) =
      ((S 1).nullProj ∘L (S 0).nullProj) ^ n := by
  rw [iterNullProj_def, Nat.mul_comm 2 n,
    prefixProd_cyclic_mul (fun t ↦ (S (cyclicOrdering 2 (by decide) t)).nullProj)
      (fun t ↦ congrArg (fun m ↦ (S m).nullProj)
        (by simpa [one_mul] using cyclicOrdering_add_mul_right (by decide : 0 < 2) t 1)) n]
  congr 1
  rw [prefixProd_succ, prefixProd_succ, prefixProd_zero, ContinuousLinearMap.comp_id,
    cyclicOrdering_of_lt (by decide : 0 < 2) (by decide : 0 < 2),
    cyclicOrdering_of_lt (by decide : 0 < 2) (by decide : 1 < 2)]
  rfl

/-- Theorem `thm:2_tasks_distance` (`05_alternating.tex:70–157`): quadratic convergence of the
cyclic two-task iterates to `minNormSolution S` governed by the Friedrichs dual cosine. -/
theorem norm_iterate_cyclic_two_sub_le {d : ℕ} {S : Fin 2 → RegressionTask d}
    (hS : IsRealizable S) {n : ℕ} (hn : 1 ≤ n) :
    ‖iterate (cyclicOrdering 2 (by decide)) S (2 * n) - minNormSolution S‖ ^ 2 ≤
      ((S 0).rowSpace.friedrichsDualCosine (S 1).rowSpace ^ 2) ^ (2 * n - 1) *
        ‖minNormSolution S‖ ^ 2 := by
  let τ := cyclicOrdering 2 (by decide)
  let K₀ := (S 0).nullSpace
  let K₁ := (S 1).nullSpace
  have hsub : iterate τ S (2 * n) - minNormSolution S =
      -(((K₁.starProjection ∘L K₀.starProjection) ^ n - (K₀ ⊓ K₁).starProjection)
        (minNormSolution S)) := by
    rw [iterate_sub_eq_neg_iterNullProj τ (opMap_minNormSolution hS) (2 * n),
      iterNullProj_cyclic_two S n, (S 0).nullProj_eq_starProjection,
      (S 1).nullProj_eq_starProjection]
    have hinf : (K₀ ⊓ K₁).starProjection (minNormSolution S) = 0 := by
      rw [(K₀ ⊓ K₁).starProjection_apply_eq_zero_iff]
      simpa [K₀, K₁, jointRowSpace_fin_two] using minNormSolution_mem_jointRowSpace S
    rw [sub_apply, hinf, sub_zero]
  rw [hsub, norm_neg]
  have hsq : ‖((K₁.starProjection ∘L K₀.starProjection) ^ n - (K₀ ⊓ K₁).starProjection)
      (minNormSolution S)‖ ^ 2 ≤
      ‖(K₁.starProjection ∘L K₀.starProjection) ^ n - (K₀ ⊓ K₁).starProjection‖ ^ 2 *
        ‖minNormSolution S‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (((K₁.starProjection ∘L K₀.starProjection) ^ n -
        (K₀ ⊓ K₁).starProjection).le_opNorm (minNormSolution S)) 2
  have hkw := norm_comp_starProjection_pow_sub_inf_sq K₀ K₁ hn
  rw [(S 0).nullSpace_orthogonal, (S 1).nullSpace_orthogonal] at hkw
  exact hsq.trans (by rw [hkw])

/-- Tightness of `thm:2_tasks_distance`: whenever `jointRowSpace ![task₀, task₁] ≠ ⊥`, there
exist labels induced by a unit `w_star` attaining the Friedrichs-cosine equality. -/
theorem exists_labels_norm_iterate_cyclic_two_sub_eq {d : ℕ} (task₀ task₁ : RegressionTask d)
    (hne : jointRowSpace ![task₀, task₁] ≠ ⊥) {n : ℕ} (hn : 1 ≤ n) :
    ∃ w_star : EuclideanSpace ℝ (Fin d),
      ‖w_star‖ = 1 ∧
      let S := taskPair task₀ task₁ (task₀.opMap w_star) (task₁.opMap w_star)
      minNormSolution S = w_star ∧
      (‖task₀.designMatrix‖ ≤ 1 → ‖task₁.designMatrix‖ ≤ 1 → S ∈ taskCollectionSet 2 d) ∧
      ‖iterate (cyclicOrdering 2 (by decide)) S (2 * n) - minNormSolution S‖ ^ 2 =
        (task₀.rowSpace.friedrichsDualCosine task₁.rowSpace ^ 2) ^ (2 * n - 1) := by
  have hne' : (task₀.nullSpace ⊓ task₁.nullSpace)ᗮ ≠ ⊥ := by
    rwa [show jointRowSpace ![task₀, task₁] = (task₀.nullSpace ⊓ task₁.nullSpace)ᗮ by
      rw [jointRowSpace_fin_two]; rfl] at hne
  obtain ⟨w_star, hw_mem, hw_norm, hw_pow⟩ :=
    exists_unit_norm_comp_starProjection_pow_sub_inf_eq task₀.nullSpace task₁.nullSpace hne' hn
  refine ⟨w_star, hw_norm, ?_⟩
  let S := taskPair task₀ task₁ (task₀.opMap w_star) (task₁.opMap w_star)
  have hS_sol : w_star ∈ offlineSolutionSet S := mem_offlineSolutionSet_taskPair task₀ task₁ w_star
  have hmin : minNormSolution S = w_star := by
    rw [minNormSolution_eq_starProjection hS_sol, jointRowSpace_taskPair]
    exact (task₀.nullSpace ⊓ task₁.nullSpace)ᗮ.starProjection_eq_self_iff.mpr hw_mem
  have hmem_fn : ‖task₀.designMatrix‖ ≤ 1 → ‖task₁.designMatrix‖ ≤ 1 → S ∈ taskCollectionSet 2 d :=
    fun h0 h1 ↦ by
      rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_taskPair_iff,
        isJointlyRealizable_iff]
      exact ⟨⟨h0, h1⟩, ⟨w_star, hw_norm.le, (mem_offlineSolutionSet_iff S w_star).mp hS_sol⟩⟩
  refine ⟨hmin, hmem_fn, ?_⟩
  rw [hmin, iterate_sub_eq_neg_iterNullProj (cyclicOrdering 2 (by decide))
      (fun m ↦ (mem_offlineSolutionSet_iff S w_star).mp hS_sol m) (2 * n),
    norm_neg, iterNullProj_cyclic_two S n, taskPair_nullProj_zero, taskPair_nullProj_one,
    task₀.nullProj_eq_starProjection, task₁.nullProj_eq_starProjection, hw_pow,
    task₀.nullSpace_orthogonal, task₁.nullSpace_orthogonal]

end CyclicTwoTasksDistance

end Papers.arxiv_2205_09588
