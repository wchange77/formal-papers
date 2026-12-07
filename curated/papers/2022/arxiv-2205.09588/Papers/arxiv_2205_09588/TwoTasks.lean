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

public import Papers.arxiv_2205_09588.MaximalForgetting
public import Papers.arxiv_2205_09588.TwoTasksNoForgetting
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cyclic Two-Task Forgetting Bounds, Exact Worst Case, and Asymptotic Rate

This module formalizes Section 5.1 (`05_alternating.tex`) and Appendix C.1 (`93_sec5.tex`) of
`arXiv:2205.09588v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on `Papers.arxiv_2205_09588.TwoTasksNoForgetting`:
- exact residual cyclic two-task forgetting identity, principal-angle upper bound, and
  singular-value saturation (`lem:2_tasks_forgetting`);
- closed-form worst-case cyclic two-task forgetting for `d ≥ 2` and `O(k⁻³)` asymptotic expansion
  (`thm:2_tasks_worst_forgetting`);
- `d ≤ 1` sharpness and `IsNotCatastrophicForgetting` for cyclic two-task learning in all
  dimensions.

## Main declarations

* `Papers.arxiv_2205_09588.forgetting_cyclic_two_eq`,
  `Papers.arxiv_2205_09588.forgetting_cyclic_two_le`,
  `Papers.arxiv_2205_09588.forgetting_cyclic_two_eq_of_singularValues`,
  `Papers.arxiv_2205_09588.exists_labels_forgetting_cyclic_two_eq`: cyclic two-task
  principal-angle bound and saturation (`lem:2_tasks_forgetting`).
* `Papers.arxiv_2205_09588.sup_cos_pow_one_sub_eq`,
  `Papers.arxiv_2205_09588.worstCaseForgetting_cyclic_two_eq`,
  `Papers.arxiv_2205_09588.worstCaseForgetting_cyclic_two_asymptotics`: exact worst-case formula
  and asymptotic expansion (`thm:2_tasks_worst_forgetting`).
* `Papers.arxiv_2205_09588.worstCaseForgetting_cyclic_two_eq_zero_of_dim_le_one`,
  `Papers.arxiv_2205_09588.isNotCatastrophicForgetting_cyclic_two`: `d ≤ 1` sharpness and
  non-catastrophic convergence.

## Source correspondence

* `05_alternating.tex`: Section `sec:two_tasks`,
  `lem:2_tasks_forgetting`, and `thm:2_tasks_worst_forgetting`.
* `93_sec5.tex`: Appendix `app:two_tasks`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open Asymptotics Filter Module Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Cyclic two-task forgetting bound and saturation (`lem:2_tasks_forgetting`) -/

section CyclicTwoTasksForgetting

private theorem cyclicOrdering_two_of_mod_zero {t : ℕ} (ht : t % 2 = 0) :
    cyclicOrdering 2 (by decide) t = 0 :=
  Fin.ext (by simpa [cyclicOrdering_val] using ht)

private theorem cyclicOrdering_two_of_mod_one {t : ℕ} (ht : t % 2 ≠ 0) :
    cyclicOrdering 2 (by decide) t = 1 :=
  Fin.ext (by rw [cyclicOrdering_val]; change t % 2 = 1; omega)

private theorem sum_range_two_mul_alt (c₀ c₁ : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n), (if t % 2 = 0 then c₀ else c₁) = (n : ℝ) * (c₀ + c₁) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hm0 : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
    have hm1 : (2 * n + 1) % 2 = 1 := by omega
    simp only [hm0, ↓reduceIte, hm1, one_ne_zero, Nat.cast_add, Nat.cast_one]
    ring

private theorem sum_range_two_mul_cyclic (f : Fin 2 → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (2 * n), f (cyclicOrdering 2 (by decide) t) = (n : ℝ) * (f 0 + f 1) := by
  rw [← sum_range_two_mul_alt (f 0) (f 1) n]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t % 2 = 0
  · simp [ht, cyclicOrdering_two_of_mod_zero ht]
  · simp [ht, cyclicOrdering_two_of_mod_one ht]

/-- Exact residual forgetting identity after `n ≥ 1` full cycles of two realizable tasks. -/
theorem forgetting_cyclic_two_eq {d : ℕ} {S : Fin 2 → RegressionTask d}
    (hS : IsRealizable S) {n : ℕ} (hn : 1 ≤ n) :
    forgetting (cyclicOrdering 2 (by decide)) S (2 * n) =
      (1 / 2 : ℝ) *
        ‖(S 0).opMap ((((S 1).nullProj ∘L (S 0).nullProj) ^ n) (minNormSolution S))‖ ^ 2 := by
  let τ := cyclicOrdering 2 (by decide)
  let u := (((S 1).nullProj ∘L (S 0).nullProj) ^ n) (minNormSolution S)
  rw [forgetting_eq_sum_opMap_iterNullProj τ (opMap_minNormSolution hS) (2 * n),
    iterNullProj_cyclic_two S n]
  have hu1 : (S 1).opMap u = 0 := by
    have hpow : ((S 1).nullProj ∘L (S 0).nullProj) ^ n =
        (S 1).nullProj ∘L ((S 0).nullProj ∘L ((S 1).nullProj ∘L (S 0).nullProj) ^ (n - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    change (S 1).opMap ((((S 1).nullProj ∘L (S 0).nullProj) ^ n) (minNormSolution S)) = 0
    rw [hpow, ContinuousLinearMap.comp_apply, (S 1).opMap_nullProj_apply]
  have hsum := sum_range_two_mul_cyclic (fun m ↦ ‖(S m).opMap u‖ ^ 2) n
  rw [hu1, norm_zero, zero_pow two_ne_zero, add_zero] at hsum
  change ((2 * n : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (2 * n), ‖(S (τ t)).opMap u‖ ^ 2 =
    (1 / 2 : ℝ) * ‖(S 0).opMap u‖ ^ 2
  rw [hsum, Nat.cast_mul, Nat.cast_ofNat]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Lemma `lem:2_tasks_forgetting` (`05_alternating.tex:178–204`, `93_sec5.tex:38–152`): upper bound
on cyclic two-task forgetting in terms of `taskPrincipalCosines`. -/
theorem forgetting_cyclic_two_le {d : ℕ} {S : Fin 2 → RegressionTask d}
    (hS : S ∈ taskCollectionSet 2 d) {n : ℕ} (hn : 1 ≤ n) :
    forgetting (cyclicOrdering 2 (by decide)) S (2 * n) ≤
      (1 / 2 : ℝ) * sSup (Set.range fun i : ℕ ↦
        (taskPrincipalCosines (S 0) (S 1) i ^ 2) ^ (2 * n - 1) *
          (1 - taskPrincipalCosines (S 0) (S 1) i ^ 2)) := by
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_iff] at hS
  rcases hS with ⟨hB, hJ⟩
  rw [forgetting_cyclic_two_eq hJ.isRealizable hn,
    ← norm_id_sub_nullProj_comp_pow_sq (S 0) (S 1) hn]
  have h1 := norm_opMap_apply_sq_le_id_sub_nullProj (hB 0)
    ((((S 1).nullProj ∘L (S 0).nullProj) ^ n) (minNormSolution S))
  let T := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S 0).nullProj) ∘L
    ((S 1).nullProj ∘L (S 0).nullProj) ^ n
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (minNormSolution S)) 2
  have hw1 : ‖minNormSolution S‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_minNormSolution_le_one hJ)
  rw [mul_pow] at h2
  have h3 : ‖T (minNormSolution S)‖ ^ 2 ≤ ‖T‖ ^ 2 := by nlinarith [sq_nonneg ‖T‖]
  linarith [h1.trans h3]

/-- Exact projection formula for cyclic two-task forgetting when all nonzero singular values of
`S 0` equal `1`. -/
theorem forgetting_cyclic_two_eq_of_singularValues {d : ℕ} {S : Fin 2 → RegressionTask d}
    (hS : IsRealizable S)
    (hsv : ∀ i : ℕ, (S 0).opMap.toLinearMap.singularValues i = 1 ∨
      (S 0).opMap.toLinearMap.singularValues i = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    forgetting (cyclicOrdering 2 (by decide)) S (2 * n) =
      (1 / 2 : ℝ) *
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S 0).nullProj)
          ((((S 1).nullProj ∘L (S 0).nullProj) ^ n) (minNormSolution S))‖ ^ 2 := by
  rw [forgetting_cyclic_two_eq hS hn, norm_opMap_apply_sq_eq_of_singularValues hsv]

private theorem norm_designMatrix_le_one_of_singularValues {d : ℕ} {task : RegressionTask d}
    (hsv : ∀ i : ℕ, task.opMap.toLinearMap.singularValues i = 1 ∨
      task.opMap.toLinearMap.singularValues i = 0) :
    ‖task.designMatrix‖ ≤ 1 := by
  rw [← task.norm_opMap_eq_norm_designMatrix]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  have hsq : ‖task.opMap u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_opMap_apply_sq_eq_of_singularValues hsv u,
      task.id_sub_nullProj_eq_rowSpace_starProjection]
    exact pow_le_pow_left₀ (norm_nonneg _) (task.rowSpace.norm_starProjection_apply_le u) 2
  nlinarith [norm_nonneg (task.opMap u), norm_nonneg u]

private theorem starProjection_comp_pow_adjoint_comp_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K₁ K₂ : Submodule ℝ E)
    {n : ℕ} (hn : 1 ≤ n) :
    let T := (ContinuousLinearMap.id ℝ E - K₁.starProjection) ∘L
      (K₂.starProjection ∘L K₁.starProjection) ^ n
    let A := K₁.cosThetaMap K₂
    T.adjoint ∘L T = (A.adjoint ∘L A) ^ (2 * n - 1) - (A.adjoint ∘L A) ^ (2 * n) := by
  intro T A
  let P₁ := K₁.starProjection
  let P₂ := K₂.starProjection
  let H := P₁ * P₂ * P₁
  have hP₁ : P₁ * P₁ = P₁ := K₁.isIdempotentElem_starProjection.eq
  have hP₂ : P₂ * P₂ = P₂ := K₂.isIdempotentElem_starProjection.eq
  have hP₁_adj : P₁.adjoint = P₁ := isSelfAdjoint_iff.mp (isSelfAdjoint_starProjection K₁)
  have hP₂_adj : P₂.adjoint = P₂ := isSelfAdjoint_iff.mp (isSelfAdjoint_starProjection K₂)
  have hadj_mul : ∀ f g : E →L[ℝ] E, (f * g).adjoint = g.adjoint * f.adjoint := fun f g ↦ by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
  have hAA : A.adjoint ∘L A = H := by
    dsimp only [A]
    rw [Submodule.cosThetaMap_def, ContinuousLinearMap.adjoint_comp, hP₁_adj, hP₂_adj,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc P₂ P₂ P₁,
      ← ContinuousLinearMap.mul_def P₂ P₂, hP₂]
    simp only [H, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hH_adj : H.adjoint = H := by simp only [H, hadj_mul, hP₁_adj, hP₂_adj, mul_assoc]
  have hP₁_pow : ∀ {k : ℕ}, 1 ≤ k → P₁ * (P₂ * P₁) ^ k = H ^ k := fun {k} hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp [H, mul_assoc]
    | succ k hk ih =>
      rw [pow_succ', pow_succ', ← ih]
      calc P₁ * ((P₂ * P₁) * (P₂ * P₁) ^ k) = P₁ * P₂ * P₁ * (P₂ * P₁) ^ k := by
            simp only [mul_assoc]
        _ = (P₁ * P₂ * (P₁ * P₁)) * (P₂ * P₁) ^ k := by rw [hP₁]
        _ = H * (P₁ * (P₂ * P₁) ^ k) := by simp only [H, mul_assoc]
  have hadj : (P₂ * P₁).adjoint = P₁ * P₂ := by rw [hadj_mul, hP₁_adj, hP₂_adj]
  have hX_gram : ∀ {k : ℕ}, 1 ≤ k →
      ((P₂ * P₁) ^ k).adjoint * (P₂ * P₁) ^ k = H ^ (2 * k - 1) := fun {k} hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show 2 * 1 - 1 = 1 by decide, pow_one, pow_one, hadj, mul_assoc,
        ← mul_assoc P₂ P₂ P₁, hP₂]
      simp only [H, mul_assoc]
    | succ k hk ih =>
      have hk2 : 1 ≤ 2 * k - 1 := by omega
      rw [pow_succ, hadj_mul, hadj]
      calc (P₁ * P₂) * ((P₂ * P₁) ^ k).adjoint * ((P₂ * P₁) ^ k * (P₂ * P₁))
          = (P₁ * P₂) * (((P₂ * P₁) ^ k).adjoint * (P₂ * P₁) ^ k) * (P₂ * P₁) := by
            simp only [mul_assoc]
        _ = (P₁ * P₂) * (P₁ * (P₂ * P₁) ^ (2 * k - 1)) * (P₂ * P₁) := by rw [ih, hP₁_pow hk2]
        _ = P₁ * ((P₂ * P₁) * (P₂ * P₁) ^ (2 * k - 1) * (P₂ * P₁)) := by simp only [mul_assoc]
        _ = P₁ * (P₂ * P₁) ^ (2 * (k + 1) - 1) := by
            rw [← pow_succ', ← pow_succ, show 2 * k - 1 + 1 + 1 = 2 * (k + 1) - 1 by omega]
        _ = H ^ (2 * (k + 1) - 1) := hP₁_pow (by omega)
  have hI_sub : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
    calc (1 - P₁) * (1 - P₁) = 1 - P₁ - (P₁ - P₁ * P₁) := by simp [mul_sub, sub_mul]
      _ = 1 - P₁ := by rw [hP₁, sub_self, sub_zero]
  have h1_adj : (1 - P₁).adjoint = 1 - P₁ := by
    change (ContinuousLinearMap.id ℝ E - P₁).adjoint = ContinuousLinearMap.id ℝ E - P₁
    rw [map_sub, ContinuousLinearMap.adjoint_id, hP₁_adj]
  have hH_pow_adj : (H ^ n).adjoint = H ^ n := by
    have hpow := (isSelfAdjoint_iff.mpr hH_adj).pow n
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint] at hpow
    exact hpow
  let X := (P₂ * P₁) ^ n
  have hPX : (P₁ * X).adjoint * (P₁ * X) = X.adjoint * P₁ * X := by
    rw [hadj_mul, hP₁_adj, mul_assoc, ← mul_assoc P₁ P₁ X, hP₁, ← mul_assoc]
  have hTT : T.adjoint * T = H ^ (2 * n - 1) - H ^ (2 * n) := by
    calc T.adjoint * T
        = (X.adjoint * (1 - P₁)) * ((1 - P₁) * X) := by
          change ((1 - P₁) * X).adjoint * ((1 - P₁) * X) = _
          rw [hadj_mul, h1_adj]
      _ = X.adjoint * ((1 - P₁) * (1 - P₁)) * X := by simp only [mul_assoc]
      _ = X.adjoint * X - X.adjoint * P₁ * X := by rw [hI_sub]; simp [mul_sub, sub_mul]
      _ = X.adjoint * X - (P₁ * X).adjoint * (P₁ * X) := by rw [hPX]
      _ = H ^ (2 * n - 1) - H ^ n * H ^ n := by rw [hX_gram hn, hP₁_pow hn, hH_pow_adj]
      _ = H ^ (2 * n - 1) - H ^ (2 * n) := by rw [← pow_add, show n + n = 2 * n by omega]
  rw [hAA, ← ContinuousLinearMap.mul_def, hTT]

/-- Saturation of `lem:2_tasks_forgetting` (`93_sec5.tex:81–150`): when all nonzero singular values
of `task₀` equal `1`, there exist labels induced by a unit-ball vector `w_star ∈ jointRowSpace`
(unit norm whenever `jointRowSpace ≠ ⊥`) attaining the `sSup` principal-cosine bound. -/
theorem exists_labels_forgetting_cyclic_two_eq {d : ℕ} (task₀ task₁ : RegressionTask d)
    (hsv : ∀ i : ℕ, task₀.opMap.toLinearMap.singularValues i = 1 ∨
      task₀.opMap.toLinearMap.singularValues i = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ w_star : EuclideanSpace ℝ (Fin d),
      ‖w_star‖ ≤ 1 ∧
      (jointRowSpace ![task₀, task₁] ≠ ⊥ → ‖w_star‖ = 1) ∧
      let S := taskPair task₀ task₁ (task₀.opMap w_star) (task₁.opMap w_star)
      minNormSolution S = w_star ∧
      (‖task₁.designMatrix‖ ≤ 1 → S ∈ taskCollectionSet 2 d) ∧
      forgetting (cyclicOrdering 2 (by decide)) S (2 * n) =
        (1 / 2 : ℝ) * sSup (Set.range fun i : ℕ ↦
          (taskPrincipalCosines task₀ task₁ i ^ 2) ^ (2 * n - 1) *
            (1 - taskPrincipalCosines task₀ task₁ i ^ 2)) := by
  let K₀ := task₀.nullSpace
  let K₁ := task₁.nullSpace
  let T := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - K₀.starProjection) ∘L
    (K₁.starProjection ∘L K₀.starProjection) ^ n
  let g : ℕ → ℝ := fun i ↦
    (K₀.principalCosines K₁ i ^ 2) ^ (2 * n - 1) * (1 - K₀.principalCosines K₁ i ^ 2)
  have hT_sq_g : ‖T‖ ^ 2 = sSup (Set.range g) :=
    norm_id_sub_starProjection_comp_pow_sq K₀ K₁ hn
  have hT_sq_task : ‖T‖ ^ 2 = sSup (Set.range fun i : ℕ ↦
      (taskPrincipalCosines task₀ task₁ i ^ 2) ^ (2 * n - 1) *
        (1 - taskPrincipalCosines task₀ task₁ i ^ 2)) := by
    simpa [T, K₀, K₁, task₀.nullProj_eq_starProjection, task₁.nullProj_eq_starProjection] using
      norm_id_sub_nullProj_comp_pow_sq task₀ task₁ hn
  have h0_le : ‖task₀.designMatrix‖ ≤ 1 := norm_designMatrix_le_one_of_singularValues hsv
  have hjr : jointRowSpace ![task₀, task₁] = (K₀ ⊓ K₁)ᗮ := by
    rw [jointRowSpace_fin_two]; rfl
  have finish : ∀ w_star ∈ (K₀ ⊓ K₁)ᗮ, ‖w_star‖ ≤ 1 →
      (jointRowSpace ![task₀, task₁] ≠ ⊥ → ‖w_star‖ = 1) → ‖T w_star‖ ^ 2 = ‖T‖ ^ 2 →
      ∃ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ≤ 1 ∧ (jointRowSpace ![task₀, task₁] ≠ ⊥ → ‖w‖ = 1) ∧
        let S := taskPair task₀ task₁ (task₀.opMap w) (task₁.opMap w)
        minNormSolution S = w ∧
        (‖task₁.designMatrix‖ ≤ 1 → S ∈ taskCollectionSet 2 d) ∧
        forgetting (cyclicOrdering 2 (by decide)) S (2 * n) =
          (1 / 2 : ℝ) * sSup (Set.range fun i : ℕ ↦
            (taskPrincipalCosines task₀ task₁ i ^ 2) ^ (2 * n - 1) *
              (1 - taskPrincipalCosines task₀ task₁ i ^ 2)) := by
    intro w_star hw_mem hw_le hw_unit hTw
    let S := taskPair task₀ task₁ (task₀.opMap w_star) (task₁.opMap w_star)
    have hS_sol : w_star ∈ offlineSolutionSet S :=
      mem_offlineSolutionSet_taskPair task₀ task₁ w_star
    have hS_real : IsRealizable S :=
      (isRealizable_iff S).mpr ⟨w_star, (mem_offlineSolutionSet_iff S w_star).mp hS_sol⟩
    have hmin : minNormSolution S = w_star := by
      rw [minNormSolution_eq_starProjection hS_sol, jointRowSpace_taskPair]
      exact (K₀ ⊓ K₁)ᗮ.starProjection_eq_self_iff.mpr hw_mem
    have hmem_fn : ‖task₁.designMatrix‖ ≤ 1 → S ∈ taskCollectionSet 2 d := fun h1_le ↦ by
      rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_taskPair_iff,
        isJointlyRealizable_iff]
      exact ⟨⟨h0_le, h1_le⟩, ⟨w_star, hw_le, (mem_offlineSolutionSet_iff S w_star).mp hS_sol⟩⟩
    have hsv0 : ∀ i : ℕ, (S 0).opMap.toLinearMap.singularValues i = 1 ∨
        (S 0).opMap.toLinearMap.singularValues i = 0 := fun i ↦ by
      rw [show (S 0).opMap = task₀.opMap from taskPair_opMap_zero _ _ _ _]; exact hsv i
    have hfor : forgetting (cyclicOrdering 2 (by decide)) S (2 * n) =
        (1 / 2 : ℝ) * ‖T w_star‖ ^ 2 := by
      rw [forgetting_cyclic_two_eq_of_singularValues hS_real hsv0 hn, hmin,
        taskPair_nullProj_zero, taskPair_nullProj_one, task₀.nullProj_eq_starProjection,
        task₁.nullProj_eq_starProjection]
      rfl
    exact ⟨w_star, hw_le, hw_unit, hmin, hmem_fn, by rw [hfor, hTw, hT_sq_task]⟩
  rcases eq_or_lt_of_le (sq_nonneg ‖T‖) with hT0 | hTpos
  · have hT_zero : T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hT0.symm)
    by_cases hne : jointRowSpace ![task₀, task₁] ≠ ⊥
    · obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hjr ▸ hne)
      let w_star := ‖x‖⁻¹ • x
      have hw_norm : ‖w_star‖ = 1 := by
        simp [w_star, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      exact finish w_star ((K₀ ⊓ K₁)ᗮ.smul_mem _ hxM) hw_norm.le (fun _ ↦ hw_norm)
        (by rw [← hT0, show T w_star = 0 from by rw [hT_zero, zero_apply],
          norm_zero, zero_pow two_ne_zero])
    · exact finish 0 (zero_mem _) (by simp) (fun h ↦ absurd h hne)
        (by rw [← hT0, map_zero, norm_zero, zero_pow two_ne_zero])
  · have hg_nn : ∀ i : ℕ, 0 ≤ g i := fun i ↦
      mul_nonneg (pow_nonneg (sq_nonneg _) _)
        (sub_nonneg.mpr (pow_le_one₀ (K₀.principalCosines_nonneg K₁ i)
          (K₀.principalCosines_le_one K₁ i)))
    have hd_pos : 0 < d := by
      by_contra h0
      have hzero : ∀ i : ℕ, g i = 0 := fun i ↦ by
        have hc : K₀.principalCosines K₁ i = 0 := Submodule.principalCosines_of_finrank_le K₀ K₁
          ((Submodule.finrank_le K₀).trans (by simp [show d = 0 by omega]))
        simp [g, hc, zero_pow (by omega : 2 * n - 1 ≠ 0)]
      have hsup0 : sSup (Set.range g) = 0 := by
        rw [show g = fun _ ↦ 0 from funext hzero, Set.range_const, csSup_singleton]
      linarith [hT_sq_g]
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
      (fun i : Fin d ↦ g i) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    have hg_le : ∀ i : ℕ, g i ≤ g i₀ := fun i ↦ by
      by_cases hi : i < d
      · exact hi₀_max ⟨i, hi⟩ (Finset.mem_univ _)
      · have hc : K₀.principalCosines K₁ i = 0 := Submodule.principalCosines_of_finrank_le K₀ K₁
          ((Submodule.finrank_le K₀).trans (by simp [not_lt.mp hi]))
        have hg0 : g i = 0 := by simp [g, hc, zero_pow (by omega : 2 * n - 1 ≠ 0)]
        rw [hg0]
        exact hg_nn i₀
    have hsup_eq : sSup (Set.range g) = g i₀ :=
      le_antisymm (csSup_le ⟨g 0, 0, rfl⟩ (by rintro _ ⟨i, rfl⟩; exact hg_le i))
        (le_csSup ⟨g i₀, by rintro _ ⟨i, rfl⟩; exact hg_le i⟩ ⟨i₀, rfl⟩)
    have hgi₀_pos : 0 < g i₀ := by linarith [hT_sq_g, hsup_eq]
    let A := K₀.cosThetaMap K₁
    let b := (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).rightSingularBasis
    let j₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := finCongr (by simp) i₀
    let w_star := b j₀
    have hA_pow : ∀ m : ℕ,
        ((A.adjoint ∘L A) ^ m) w_star = ((K₀.principalCosines K₁ i₀ ^ 2) ^ m) • w_star := by
      intro m
      have h1 : (A.adjoint ∘L A) w_star = (K₀.principalCosines K₁ i₀ ^ 2) • w_star := by
        have hlin := LinearMap.adjoint_comp_self_rightSingularBasis
          (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) j₀
        simp only [RCLike.ofReal_real_eq_id, id_eq, ContinuousLinearMap.adjoint_toLinearMap] at hlin
        rw [Submodule.principalCosines_def, show (i₀ : ℕ) = (j₀ : ℕ) from rfl]
        exact hlin
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ _ m, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1,
          map_smul, ih, smul_smul, pow_succ _ m]
        congr 1; ring
    have hTT_w : (T.adjoint ∘L T) w_star = g i₀ • w_star := by
      rw [starProjection_comp_pow_adjoint_comp_self K₀ K₁ hn, sub_apply,
        hA_pow (2 * n - 1), hA_pow (2 * n), ← sub_smul]
      congr 1
      have h2n : (K₀.principalCosines K₁ i₀ ^ 2) ^ (2 * n) =
          (K₀.principalCosines K₁ i₀ ^ 2) ^ (2 * n - 1) * (K₀.principalCosines K₁ i₀ ^ 2) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ 2 * n)
        rw [hk, Nat.add_sub_cancel, pow_succ]
      dsimp only [g]
      rw [h2n]; ring
    have hw_norm : ‖w_star‖ = 1 := b.norm_eq_one j₀
    have hTw_sq : ‖T w_star‖ ^ 2 = g i₀ := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply, hTT_w, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
    have hw_mem : w_star ∈ (K₀ ⊓ K₁)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      have hx_pow : ∀ m : ℕ, ((K₁.starProjection ∘L K₀.starProjection) ^ m) x = x := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
            ContinuousLinearMap.comp_apply, K₀.starProjection_eq_self_iff.mpr hx.1,
            K₁.starProjection_eq_self_iff.mpr hx.2]
      have hTx : T x = 0 := by
        simp [T, hx_pow n, K₀.starProjection_eq_self_iff.mpr hx.1]
      have hmul0 : g i₀ * ⟪x, w_star⟫_ℝ = 0 := by
        calc g i₀ * ⟪x, w_star⟫_ℝ = ⟪g i₀ • w_star, x⟫_ℝ := by
              rw [real_inner_comm w_star x, ← real_inner_smul_left]
          _ = ⟪(T.adjoint ∘L T) w_star, x⟫_ℝ := by rw [hTT_w]
          _ = ⟪T w_star, T x⟫_ℝ := by
              rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
          _ = 0 := by rw [hTx, inner_zero_right]
      exact (mul_eq_zero.mp hmul0).resolve_left hgi₀_pos.ne'
    exact finish w_star hw_mem hw_norm.le (fun _ ↦ hw_norm) (by rw [hTw_sq, hT_sq_g, hsup_eq])

end CyclicTwoTasksForgetting

/-! ### Worst-case cyclic two-task forgetting and `O(k⁻³)` rate (`thm:2_tasks_worst_forgetting`)
-/

section CyclicTwoTasksWorstCase

/-- Maximum of `t ^ m * (1 - t)` over `t ∈ [0, 1]` for `1 ≤ m` via weighted AM-GM. -/
theorem sup_cos_pow_one_sub_eq {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ^ m * (1 - t) ≤ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ^ m * ((m + 1 : ℕ) : ℝ)⁻¹ := by
  let M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  let w : ℕ → ℝ := fun _ ↦ M⁻¹
  let z : ℕ → ℝ := fun i ↦ if i < m then t else (m : ℝ) * (1 - t)
  have hw_nn : ∀ i ∈ Finset.range (m + 1), 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hM_pos.le
  have hw_sum : ∑ i ∈ Finset.range (m + 1), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ hM_pos.ne'
  have hz_nn : ∀ i ∈ Finset.range (m + 1), 0 ≤ z i := fun i _ ↦ by
    dsimp only [z]; split_ifs
    · exact ht.1
    · exact mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr ht.2)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range (m + 1)) w z hw_nn hw_sum hz_nn
  have hprod : ∏ i ∈ Finset.range (m + 1), z i ^ w i =
      (t ^ M⁻¹) ^ m * ((m : ℝ) * (1 - t)) ^ M⁻¹ := by
    rw [Finset.prod_range_succ]
    have hpref : ∏ i ∈ Finset.range m, z i ^ w i = (t ^ M⁻¹) ^ m := by
      calc ∏ i ∈ Finset.range m, z i ^ w i
          = ∏ _ ∈ Finset.range m, t ^ M⁻¹ :=
            Finset.prod_congr rfl fun i hi ↦ by simp [z, w, Finset.mem_range.mp hi]
        _ = (t ^ M⁻¹) ^ m := by rw [Finset.prod_const, Finset.card_range]
    rw [hpref]; simp [z, w]
  have hsum : ∑ i ∈ Finset.range (m + 1), w i * z i = 1 - M⁻¹ := by
    rw [Finset.sum_range_succ]
    have hpref : ∑ i ∈ Finset.range m, w i * z i = (m : ℝ) * (M⁻¹ * t) := by
      calc ∑ i ∈ Finset.range m, w i * z i
          = ∑ _ ∈ Finset.range m, M⁻¹ * t :=
            Finset.sum_congr rfl fun i hi ↦ by simp [z, w, Finset.mem_range.mp hi]
        _ = (m : ℝ) * (M⁻¹ * t) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hpref]; simp only [z, w, lt_self_iff_false, ↓reduceIte]
    have hM_eq : M = (m : ℝ) + 1 := by simp [M]
    field_simp [hM_pos.ne']; rw [hM_eq]; ring
  rw [hprod, hsum] at hamgm
  have hL_nn : 0 ≤ (t ^ M⁻¹) ^ m * ((m : ℝ) * (1 - t)) ^ M⁻¹ :=
    mul_nonneg (pow_nonneg (Real.rpow_nonneg ht.1 _) _)
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr ht.2)) _)
  have hpow := pow_le_pow_left₀ hL_nn hamgm (m + 1)
  have hL_pow : ((t ^ M⁻¹) ^ m * ((m : ℝ) * (1 - t)) ^ M⁻¹) ^ (m + 1) =
      (m : ℝ) * (t ^ m * (1 - t)) := by
    rw [mul_pow, ← pow_mul, mul_comm m (m + 1), pow_mul,
      Real.rpow_inv_natCast_pow ht.1 (by omega : m + 1 ≠ 0),
      Real.rpow_inv_natCast_pow (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr ht.2))
        (by omega : m + 1 ≠ 0)]
    ring
  have hR_pow : (1 - M⁻¹) ^ (m + 1) = (m : ℝ) * ((1 - M⁻¹) ^ m * M⁻¹) := by
    have h1M : 1 - M⁻¹ = (m : ℝ) * M⁻¹ := by
      have hM_eq : M = (m : ℝ) + 1 := by simp [M]
      field_simp [hM_pos.ne']; rw [hM_eq]; ring
    rw [pow_succ, h1M]; ring
  rw [hL_pow, hR_pow] at hpow
  exact le_of_mul_le_mul_left hpow (Nat.cast_pos.mpr (by omega))

private theorem sSup_principalCosines_pow_mul_one_sub_le {d : ℕ}
    (task₀ task₁ : RegressionTask d) {n : ℕ} (hn : 1 ≤ n) :
    sSup (Set.range fun i : ℕ ↦
      (taskPrincipalCosines task₀ task₁ i ^ 2) ^ (2 * n - 1) *
        (1 - taskPrincipalCosines task₀ task₁ i ^ 2)) ≤
      (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) * (2 * n : ℝ)⁻¹ := by
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩
  have hsq : taskPrincipalCosines task₀ task₁ i ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ (taskPrincipalCosines_nonneg _ _ _)
      (taskPrincipalCosines_le_one _ _ _)⟩
  have hbound := sup_cos_pow_one_sub_eq (by omega : 1 ≤ 2 * n - 1) hsq
  have hcast : ((2 * n - 1 + 1 : ℕ) : ℝ) = (2 * n : ℝ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
  rwa [hcast] at hbound

private theorem starProjection_span_singleton_unit {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    (ℝ ∙ v).starProjection x = ⟪v, x⟫_ℝ • v := by
  simp [Submodule.starProjection_singleton, hv]

private theorem cyclic_span_singleton_pow_apply {d : ℕ} {v₀ v₁ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    (((ℝ ∙ v₁).starProjection ∘L (ℝ ∙ v₀).starProjection) ^ n) v₀ =
      (⟪v₁, v₀⟫_ℝ ^ (2 * n - 1)) • v₁ := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 2 * 1 - 1 = 1 by decide, pow_one, pow_one, ContinuousLinearMap.comp_apply,
      starProjection_span_singleton_unit hv₀, real_inner_self_eq_norm_sq, hv₀, one_pow, one_smul,
      starProjection_span_singleton_unit hv₁]
  | succ k hk ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      ContinuousLinearMap.comp_apply, starProjection_span_singleton_unit hv₀, map_smul,
      real_inner_smul_right, starProjection_span_singleton_unit hv₁, smul_smul]
    congr 1
    rw [show 2 * (k + 1) - 1 = 2 * k - 1 + 2 by omega, pow_add, pow_two, real_inner_comm v₀ v₁]
    ring

/-- Exact closed-form worst-case cyclic forgetting for two tasks in dimension `d ≥ 2` after
`2 * n` (`n ≥ 1`) iterations. -/
theorem worstCaseForgetting_cyclic_two_eq {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseForgetting d (cyclicOrdering 2 (by decide)) (2 * n) =
      (1 / 2 : ℝ) * (1 - ((2 * n : ℝ))⁻¹) ^ (2 * n - 1) * ((2 * n : ℝ))⁻¹ := by
  let τ := cyclicOrdering 2 (by decide)
  refine le_antisymm ?_ ?_
  · rw [worstCaseForgetting_def]
    obtain ⟨S₀, hS₀⟩ := nonempty_taskCollectionSet 2 d
    refine csSup_le ⟨forgetting τ S₀ (2 * n), ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    have hle := (forgetting_cyclic_two_le hS hn).trans
      (mul_le_mul_of_nonneg_left (sSup_principalCosines_pow_mul_one_sub_le (S 0) (S 1) hn)
        (by norm_num))
    linarith
  · have hn2 : (2 : ℝ) ≤ (2 * n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1c_nn : 0 ≤ 1 - (2 * n : ℝ)⁻¹ := by
      linarith [show (2 * n : ℝ)⁻¹ ≤ 1 / 2 by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith]
    let c : ℝ := Real.sqrt (1 - (2 * n : ℝ)⁻¹)
    have hc_le1 : c ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < 2 * n)])
    have hc_neg1 : -1 ≤ c := by linarith [Real.sqrt_nonneg (1 - (2 * n : ℝ)⁻¹)]
    have hc_sq : c ^ 2 = 1 - (2 * n : ℝ)⁻¹ := Real.sq_sqrt h1c_nn
    let θ : ℝ := Real.arccos c
    let v₀ := planeUnitVec d hd 0
    let v₁ := planeUnitVec d hd θ
    have hv₀ : ‖v₀‖ = 1 := norm_planeUnitVec_eq_one d hd 0
    have hv₁ : ‖v₁‖ = 1 := norm_planeUnitVec_eq_one d hd θ
    have hinner : ⟪v₁, v₀⟫_ℝ = c := by
      rw [inner_planeUnitVec_eq_cos, sub_zero, Real.cos_arccos hc_neg1 hc_le1]
    let K : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ![ℝ ∙ v₀, ℝ ∙ v₁]
    let S : Fin 2 → RegressionTask d := fun m ↦ regressionTask_of_submodule (K m) v₀
    have hS_mem : S ∈ taskCollectionSet 2 d :=
      regressionTask_of_submodule_mem_taskCollectionSet K (by rw [hv₀])
    have hprefix : prefixProd (fun s ↦ (K (τ s)).starProjection) (2 * n) v₀ =
        (c ^ (2 * n - 1)) • v₁ := by
      conv_lhs =>
        rw [Nat.mul_comm 2 n, prefixProd_cyclic_mul (fun s ↦ (K (τ s)).starProjection)
          (fun t ↦ congrArg (fun m ↦ (K m).starProjection)
            (by simpa [τ, one_mul] using cyclicOrdering_add_mul_right (by decide : 0 < 2) t 1)) n]
      have hK0 : (K (τ 0)).starProjection = (ℝ ∙ v₀).starProjection := by
        have hτ0 : τ 0 = 0 := cyclicOrdering_of_lt (by decide : 0 < 2) (by decide : 0 < 2)
        simp only [hτ0]; rfl
      have hK1 : (K (τ 1)).starProjection = (ℝ ∙ v₁).starProjection := by
        have hτ1 : τ 1 = 1 := cyclicOrdering_of_lt (by decide : 0 < 2) (by decide : 1 < 2)
        simp only [hτ1]; rfl
      have hcycle : prefixProd (fun s ↦ (K (τ s)).starProjection) 2 =
          (ℝ ∙ v₁).starProjection ∘L (ℝ ∙ v₀).starProjection := by
        rw [prefixProd_succ, prefixProd_succ, prefixProd_zero, ContinuousLinearMap.comp_id,
          hK1, hK0]
      rw [hcycle, cyclic_span_singleton_pow_apply hv₀ hv₁ hn, hinner]
    have hres1 : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (K 1).starProjection)
        ((c ^ (2 * n - 1)) • v₁)‖ ^ 2 = 0 := by
      have hK1 : (K 1).starProjection ((c ^ (2 * n - 1)) • v₁) = (c ^ (2 * n - 1)) • v₁ :=
        (K 1).starProjection_eq_self_iff.mpr
          ((K 1).smul_mem _ (Submodule.mem_span_singleton_self v₁))
      rw [sub_apply, ContinuousLinearMap.id_apply, hK1, sub_self, norm_zero, zero_pow two_ne_zero]
    have hres0 : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (K 0).starProjection)
        ((c ^ (2 * n - 1)) • v₁)‖ ^ 2 =
        (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) * (2 * n : ℝ)⁻¹ := by
      have hunit : ‖v₁ - c • v₀‖ ^ 2 = (2 * n : ℝ)⁻¹ := by
        rw [norm_sub_sq_real, norm_smul, hv₀, hv₁, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, hinner, show c * c = c ^ 2 from (sq c).symm, hc_sq]
        ring
      have hsub_eq : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (K 0).starProjection)
          ((c ^ (2 * n - 1)) • v₁) = (c ^ (2 * n - 1)) • (v₁ - c • v₀) := by
        rw [sub_apply, ContinuousLinearMap.id_apply, map_smul, show K 0 = ℝ ∙ v₀ by rfl,
          starProjection_span_singleton_unit hv₀, real_inner_comm v₁ v₀, hinner, smul_sub]
      rw [hsub_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hunit, ← pow_mul,
        mul_comm (2 * n - 1) 2, pow_mul, hc_sq]
    have hfor_eq : forgetting τ S (2 * n) =
        (1 / 2 : ℝ) * (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) * (2 * n : ℝ)⁻¹ := by
      dsimp only [S]
      rw [forgetting_regressionTask_of_submodule τ K v₀ (2 * n), hprefix]
      have hsum := sum_range_two_mul_cyclic
        (fun m ↦ ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (K m).starProjection)
          ((c ^ (2 * n - 1)) • v₁)‖ ^ 2) n
      rw [hres0, hres1, add_zero] at hsum
      rw [hsum, Nat.cast_mul, Nat.cast_ofNat]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    rw [← hfor_eq, worstCaseForgetting_def]
    exact le_csSup (bddAbove_forgetting_image d τ (2 * n)) ⟨S, hS_mem, rfl⟩

private theorem log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hcont_log : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) :=
    ContinuousOn.log (by fun_prop) (fun t ht ↦ by dsimp; linarith [Set.mem_Ici.mp ht])
  have hderiv_log : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := fun t ht ↦ by
    rw [interior_Ici, Set.mem_Ioi] at ht
    simpa only [zero_add] using ((hasDerivAt_id' t).const_add 1).log (by linarith)
  have hpoly1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := fun t ↦ by
    simpa using (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
  have hpoly2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t :=
    fun t ↦ by simpa using (hpoly1 t).fun_add ((hasDerivAt_pow 3 t).div_const 3)
  have h1 : MonotoneOn (fun t : ℝ ↦ Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t ↦ 1 / (1 + t) - (1 - t))
      (hcont_log.sub (by fun_prop))
      (fun t ht ↦ ((hderiv_log t ht).fun_sub (hpoly1 t)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        have hid : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
          field_simp [show (1 + t) ≠ 0 by linarith]; ring
        rw [hid]; positivity)
  have h2 : MonotoneOn (fun t : ℝ ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t))
      (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t ↦ (1 - t + t ^ 2) - 1 / (1 + t))
      (ContinuousOn.sub (by fun_prop) hcont_log)
      (fun t ht ↦ ((hpoly2 t).fun_sub (hderiv_log t ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        have hid : (1 - t + t ^ 2) - 1 / (1 + t) = t ^ 3 / (1 + t) := by
          field_simp [show (1 + t) ≠ 0 by linarith]; ring
        rw [hid]; positivity)
  have h1u := h1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have h2u := h2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [add_zero, Real.log_one, sub_zero] at h1u h2u
  norm_num at h1u h2u
  exact ⟨by linarith, by linarith⟩

private theorem exp_bounds_half {y : ℝ} (hy1 : y ≤ 1 / 2) :
    1 + y ≤ Real.exp y ∧ Real.exp y ≤ 1 + y + 2 * y ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp y], ?_⟩
  have hneg := Real.add_one_le_exp (-y)
  have hpos : 0 < 1 - y := by linarith
  have hexp_le : Real.exp y ≤ (1 - y)⁻¹ := by
    rw [Real.exp_neg] at hneg
    calc Real.exp y = ((Real.exp y)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (1 - y)⁻¹ := inv_anti₀ hpos (by linarith)
  have hquad : (1 - y)⁻¹ ≤ 1 + y + 2 * y ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    have hy2 : 0 ≤ y ^ 2 * (1 - 2 * y) := mul_nonneg (sq_nonneg y) (by linarith)
    linarith
  exact hexp_le.trans hquad

/-- Theorem `thm:2_tasks_worst_forgetting` (`05_alternating.tex:212–234`, `93_sec5.tex:157–212`):
asymptotic expansion `1/(2e(k-1)) - 1/(4e(k-1)²) + O(k⁻³)` for `k = 2n`. -/
theorem worstCaseForgetting_cyclic_two_asymptotics {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦
      worstCaseForgetting d (cyclicOrdering 2 (by decide)) (2 * n) -
        (1 / (2 * Real.exp 1 * ((2 * n : ℝ) - 1)) -
          1 / (4 * Real.exp 1 * ((2 * n : ℝ) - 1) ^ 2))) =O[atTop]
      (fun n : ℕ ↦ ((2 * n : ℝ) ^ 3)⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (10 / Real.exp 1) ?_
  refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  rw [worstCaseForgetting_cyclic_two_eq hd (by omega : 1 ≤ n)]
  let x : ℝ := (2 * n : ℝ) - 1
  let u : ℝ := x⁻¹
  have hx_ge : (3 : ℝ) ≤ x := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hu_pos : 0 < u := inv_pos.mpr hx_pos
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]; rw [inv_eq_one_div, div_le_div_iff₀ hx_pos (by norm_num)]; linarith
  have h1u : 0 < 1 + u := by linarith
  have hx1 : (2 * n : ℝ) = x + 1 := by dsimp [x]; ring
  have h1x : 1 - (2 * n : ℝ)⁻¹ = (1 + u)⁻¹ := by
    rw [hx1, show u = x⁻¹ from rfl]; field_simp [hx_pos.ne', show x + 1 ≠ 0 by linarith]; ring
  have hinv_2n : (2 * n : ℝ)⁻¹ = u * (1 + u)⁻¹ := by
    rw [hx1, show u = x⁻¹ from rfl]; field_simp [hx_pos.ne', show x + 1 ≠ 0 by linarith]
  let δ : ℝ := 1 - x * Real.log (1 + u)
  have hlog := log_one_add_bounds hu_pos.le
  have hx_u : x * u = 1 := mul_inv_cancel₀ hx_pos.ne'
  have hδ_lb : u / 2 - u ^ 2 / 3 ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left hlog.2 hx_pos.le
    have hcalc : x * (u - u ^ 2 / 2 + u ^ 3 / 3) = 1 - u / 2 + u ^ 2 / 3 := by
      calc x * (u - u ^ 2 / 2 + u ^ 3 / 3)
          = (x * u) - (x * u) * u / 2 + (x * u) * u ^ 2 / 3 := by ring
        _ = 1 - u / 2 + u ^ 2 / 3 := by rw [hx_u]; ring
    linarith
  have hδ_ub : δ ≤ u / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog.1 hx_pos.le
    have hcalc : x * (u - u ^ 2 / 2) = 1 - u / 2 := by
      calc x * (u - u ^ 2 / 2) = (x * u) - (x * u) * u / 2 := by ring
        _ = 1 - u / 2 := by rw [hx_u]; ring
    linarith
  have hδ_nn : 0 ≤ δ := by nlinarith [hu_pos.le, hu_le]
  have hδ_sq : δ ^ 2 ≤ (u / 2) ^ 2 := by nlinarith
  have hexp_δ := exp_bounds_half (show δ ≤ 1 / 2 by linarith)
  have hA_err : |Real.exp δ - (1 + u / 2)| ≤ u ^ 2 / 2 :=
    abs_le.mpr ⟨by nlinarith [hu_pos.le, hu_le], by nlinarith [sq_nonneg u]⟩
  have hB_err : |(1 + u)⁻¹ - (1 - u)| ≤ u ^ 2 := by
    have hid : (1 + u)⁻¹ - (1 - u) = u ^ 2 / (1 + u) := by field_simp [h1u.ne']; ring
    rw [hid, abs_of_nonneg (div_nonneg (sq_nonneg u) h1u.le)]
    exact div_le_self (sq_nonneg u) (by linarith)
  have hB_abs : |(1 + u)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr h1u.le), inv_eq_one_div, div_le_one h1u]; linarith
  have hAB_err : |Real.exp δ * (1 + u)⁻¹ - (1 - u / 2)| ≤ 5 / 2 * u ^ 2 := by
    have hid : Real.exp δ * (1 + u)⁻¹ - (1 - u / 2) =
        (Real.exp δ - (1 + u / 2)) * (1 + u)⁻¹ + (1 + u / 2) * ((1 + u)⁻¹ - (1 - u)) -
          u ^ 2 / 2 := by ring
    rw [hid]
    have h1 : |(Real.exp δ - (1 + u / 2)) * (1 + u)⁻¹| ≤ u ^ 2 / 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul hA_err hB_abs (abs_nonneg _) (by positivity)]
    have h2 : |(1 + u / 2) * ((1 + u)⁻¹ - (1 - u))| ≤ 3 / 2 * u ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) hB_err (abs_nonneg _) (by linarith)
    have h3 : |u ^ 2 / 2| = u ^ 2 / 2 := abs_of_nonneg (by positivity)
    linarith [abs_sub ((Real.exp δ - (1 + u / 2)) * (1 + u)⁻¹ +
      (1 + u / 2) * ((1 + u)⁻¹ - (1 - u))) (u ^ 2 / 2),
      abs_add_le ((Real.exp δ - (1 + u / 2)) * (1 + u)⁻¹)
        ((1 + u / 2) * ((1 + u)⁻¹ - (1 - u)))]
  have hpow_exp : (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) = (Real.exp 1)⁻¹ * Real.exp δ := by
    have hlog_eq : (1 + u)⁻¹ = Real.exp (-Real.log (1 + u)) := by
      rw [Real.exp_neg, Real.exp_log h1u]
    have hnat_x : ((2 * n - 1 : ℕ) : ℝ) = x := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [h1x, hlog_eq, ← Real.exp_nat_mul, hnat_x, mul_neg,
      show -(x * Real.log (1 + u)) = -1 + δ by dsimp [δ]; ring, Real.exp_add, Real.exp_neg]
  have hmain_id :
      (1 / 2 : ℝ) * (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) * (2 * n : ℝ)⁻¹ -
        (1 / (2 * Real.exp 1 * ((2 * n : ℝ) - 1)) -
          1 / (4 * Real.exp 1 * ((2 * n : ℝ) - 1) ^ 2)) =
        (2 * Real.exp 1)⁻¹ * u * (Real.exp δ * (1 + u)⁻¹ - (1 - u / 2)) := by
    rw [hpow_exp, hinv_2n, show (2 * n : ℝ) - 1 = x from rfl]
    field_simp [(Real.exp_pos 1).ne', hx_pos.ne']
    rw [show u = x⁻¹ from rfl]; field_simp [hx_pos.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hmain_id, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.exp_pos 1).le)),
    abs_of_nonneg hu_pos.le,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * n) 3))]
  have hu3 : u ^ 3 ≤ 8 * ((2 * n : ℝ) ^ 3)⁻¹ := by
    have h2n : (0 : ℝ) < 2 * n := by positivity
    have hcmp : (2 * n : ℝ) ≤ 2 * x := by dsimp [x]; linarith
    have hule : u ≤ 2 * (2 * n : ℝ)⁻¹ := by
      rw [show u = x⁻¹ from rfl, inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ hx_pos h2n]
      linarith
    calc u ^ 3 ≤ (2 * (2 * n : ℝ)⁻¹) ^ 3 := pow_le_pow_left₀ hu_pos.le hule 3
      _ = 8 * ((2 * n : ℝ) ^ 3)⁻¹ := by rw [mul_pow, inv_pow]; ring
  have hbound : (2 * Real.exp 1)⁻¹ * u * |Real.exp δ * (1 + u)⁻¹ - (1 - u / 2)| ≤
      (2 * Real.exp 1)⁻¹ * (5 / 2 * u ^ 3) := by
    have hcoeff : 0 ≤ (2 * Real.exp 1)⁻¹ * u := by positivity
    have h1 := mul_le_mul_of_nonneg_left hAB_err hcoeff
    linarith
  calc (2 * Real.exp 1)⁻¹ * u * |Real.exp δ * (1 + u)⁻¹ - (1 - u / 2)|
      ≤ (2 * Real.exp 1)⁻¹ * (5 / 2 * u ^ 3) := hbound
    _ ≤ (2 * Real.exp 1)⁻¹ * (5 / 2 * (8 * ((2 * n : ℝ) ^ 3)⁻¹)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ (2 * Real.exp 1)⁻¹)
    _ = 10 / Real.exp 1 * ((2 * n : ℝ) ^ 3)⁻¹ := by ring

/-- Sharpness of `2 ≤ d` for cyclic two-task forgetting. -/
theorem worstCaseForgetting_cyclic_two_eq_zero_of_dim_le_one {d : ℕ} (hd : d ≤ 1) (k : ℕ) :
    worstCaseForgetting d (cyclicOrdering 2 (by decide)) k = 0 :=
  worstCaseForgetting_eq_zero_of_dim_le_one hd (cyclicOrdering 2 (by decide)) k

private theorem nullProj_comp_cyclic_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P₀ P₁ : E →L[ℝ] E) (n : ℕ) :
    P₀ ∘L ((P₁ ∘L P₀) ^ n) = ((P₀ ∘L P₁) ^ n) ∘L P₀ := by
  induction n with
  | zero => simp only [pow_zero, ← ContinuousLinearMap.mul_def, mul_one, one_mul]
  | succ n ih =>
    calc P₀ ∘L ((P₁ ∘L P₀) ^ (n + 1))
        = (P₀ ∘L P₁) ∘L (P₀ ∘L ((P₁ ∘L P₀) ^ n)) := by
          rw [pow_succ', ContinuousLinearMap.mul_def]; simp only [ContinuousLinearMap.comp_assoc]
      _ = (P₀ ∘L P₁) ∘L (((P₀ ∘L P₁) ^ n) ∘L P₀) := by rw [ih]
      _ = ((P₀ ∘L P₁) ^ (n + 1)) ∘L P₀ := by
          rw [pow_succ', ContinuousLinearMap.mul_def]; simp only [ContinuousLinearMap.comp_assoc]

private theorem forgetting_cyclic_two_odd_le {d : ℕ} {S : Fin 2 → RegressionTask d}
    (hS : S ∈ taskCollectionSet 2 d) {n : ℕ} (hn : 1 ≤ n) :
    forgetting (cyclicOrdering 2 (by decide)) S (2 * n + 1) ≤ ((2 * n + 1 : ℕ) : ℝ)⁻¹ := by
  let τ := cyclicOrdering 2 (by decide)
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff, hasBoundedData_iff] at hS
  rcases hS with ⟨hB, hJ⟩
  let u := iterNullProj τ S (2 * n + 1) (minNormSolution S)
  rw [forgetting_eq_sum_opMap_iterNullProj τ (opMap_minNormSolution hJ.isRealizable) (2 * n + 1)]
  have hτlast : τ (2 * n) = 0 := cyclicOrdering_two_of_mod_zero (Nat.mul_mod_right 2 n)
  have hu0 : (S 0).opMap u = 0 := by
    have hu_eq : u = (S 0).nullProj (iterNullProj τ S (2 * n) (minNormSolution S)) := by
      dsimp only [u]; rw [iterNullProj_succ, hτlast, ContinuousLinearMap.comp_apply]
    rw [hu_eq, (S 0).opMap_nullProj_apply]
  have hsum : ∑ t ∈ Finset.range (2 * n + 1), ‖(S (τ t)).opMap u‖ ^ 2 =
      (n : ℝ) * ‖(S 1).opMap u‖ ^ 2 := by
    rw [Finset.sum_range_succ, hτlast, hu0, norm_zero, zero_pow two_ne_zero, add_zero,
      sum_range_two_mul_cyclic (fun m ↦ ‖(S m).opMap u‖ ^ 2) n, hu0, norm_zero,
      zero_pow two_ne_zero, zero_add]
  have hu_split : u = (((S 0).nullProj ∘L (S 1).nullProj) ^ n)
      ((S 0).nullProj (minNormSolution S)) := by
    dsimp only [u]
    rw [iterNullProj_succ, hτlast, iterNullProj_cyclic_two, ← ContinuousLinearMap.comp_apply,
      nullProj_comp_cyclic_odd, ContinuousLinearMap.comp_apply]
  let T := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S 1).nullProj) ∘L
    ((S 0).nullProj ∘L (S 1).nullProj) ^ n
  have h1 := norm_opMap_apply_sq_le_id_sub_nullProj (hB 1)
    ((((S 0).nullProj ∘L (S 1).nullProj) ^ n) ((S 0).nullProj (minNormSolution S)))
  have h2 : ‖T ((S 0).nullProj (minNormSolution S))‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (T.le_opNorm ((S 0).nullProj (minNormSolution S))) 2
    rw [mul_pow] at hpow
    have hw1 : ‖(S 0).nullProj (minNormSolution S)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (((S 0).norm_nullProj_apply_le _).trans
        (norm_minNormSolution_le_one hJ))
    nlinarith [sq_nonneg ‖T‖]
  have hT_sq : ‖T‖ ^ 2 ≤ (2 * n : ℝ)⁻¹ := by
    rw [norm_id_sub_nullProj_comp_pow_sq (S 1) (S 0) hn]
    have hp1 : (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) ≤ 1 := by
      have : (1 : ℝ) ≤ (2 * n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact pow_le_one₀ (by linarith [inv_le_one_of_one_le₀ this])
        (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * n)])
    exact (sSup_principalCosines_pow_mul_one_sub_le (S 1) (S 0) hn).trans
      (mul_le_of_le_one_left (inv_nonneg.mpr (by positivity)) hp1)
  have hu_op : ‖(S 1).opMap u‖ ^ 2 ≤ (2 * n : ℝ)⁻¹ := by
    rw [hu_split]
    exact h1.trans (h2.trans hT_sq)
  have hmul : (n : ℝ) * ‖(S 1).opMap u‖ ^ 2 ≤ 1 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (n : ℝ) * ‖(S 1).opMap u‖ ^ 2 ≤ (n : ℝ) * (2 * n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hu_op hn0.le
      _ = 1 / 2 := by field_simp [hn0.ne']
      _ ≤ 1 := by norm_num
  rw [hsum]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hmul

/-- Two-task cyclic learning is not catastrophic (`IsNotCatastrophicForgetting`) in every
ambient dimension `d`. -/
theorem isNotCatastrophicForgetting_cyclic_two (d : ℕ) :
    IsNotCatastrophicForgetting d (cyclicOrdering 2 (by decide)) := by
  rw [isNotCatastrophicForgetting_iff]
  refine squeeze_zero' (Eventually.of_forall fun k ↦ worstCaseForgetting_nonneg d _ k)
    (eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩)
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  dsimp only [Function.comp_def]
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hn : 1 ≤ n := by omega
    rw [← two_mul n, Nat.cast_mul, Nat.cast_ofNat]
    by_cases hd : 2 ≤ d
    · rw [worstCaseForgetting_cyclic_two_eq hd hn]
      have h2n1 : (1 : ℝ) ≤ 2 * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hp1 : (1 - (2 * n : ℝ)⁻¹) ^ (2 * n - 1) ≤ 1 :=
        pow_le_one₀ (by linarith [inv_le_one_of_one_le₀ h2n1])
          (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * n)])
      have hinv_nn : (0 : ℝ) ≤ (2 * n : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
      nlinarith
    · rw [worstCaseForgetting_cyclic_two_eq_zero_of_dim_le_one (by omega) _]
      positivity
  · have hn : 1 ≤ n := by omega
    rw [worstCaseForgetting_def]
    obtain ⟨S₀, hS₀⟩ := nonempty_taskCollectionSet 2 d
    refine csSup_le ⟨forgetting _ S₀ (2 * n + 1), ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact forgetting_cyclic_two_odd_le hS hn

end CyclicTwoTasksWorstCase

end Papers.arxiv_2205_09588
