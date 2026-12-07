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
public import Papers.arxiv_2205_09588.MaximalForgetting
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cyclic Forgetting with Many Tasks (`T ≥ 3`)

This module formalizes Section 5.2 (`sec:forgetting_many_tasks`, `05_alternating.tex:327–510`),
Appendix C.2.1 (`93a_general_UB.tex:109–237`), and Appendix C.2.2 (`93_sec5.tex:217–538`) of
`arXiv:2205.09588v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2205_09588.maxRank`: maximal rank across a `T`-task collection.
* `Papers.arxiv_2205_09588.forgetting_cyclic_cycle_sum_le`,
  `Papers.arxiv_2205_09588.forgetting_cyclic_le_dim_indep`,
  `Papers.arxiv_2205_09588.forgetting_cyclic_le_rank_dep`,
  `Papers.arxiv_2205_09588.forgetting_cyclic_le`,
  `Papers.arxiv_2205_09588.isNotCatastrophicForgetting_cyclic`: cycle-end dimension-independent
  and rank-dependent cyclic upper bounds and non-catastrophic cyclic convergence for all `T > 0`.
* `Papers.arxiv_2205_09588.forgetting_cyclic_le_of_isSelfAdjoint`,
  `Papers.arxiv_2205_09588.forgetting_cyclic_le_div_of_isSelfAdjoint`: repaired `O(T² / k)`
  cyclic upper bounds when the cyclic projection product is self-adjoint (Source Erratum 2
  repair).
* `Papers.arxiv_2205_09588.backAndForthAngle`,
  `Papers.arxiv_2205_09588.sharedNullSubmodule`,
  `Papers.arxiv_2205_09588.backAndForthTask`,
  `Papers.arxiv_2205_09588.backAndForthSteps`,
  `Papers.arxiv_2205_09588.forgetting_backAndForthTask_ge`: symmetric back-and-forth task
  collection of arbitrary rank `1 ≤ r_max < d` and explicit `T² / (24 e k)` lower bound.
* `Papers.arxiv_2205_09588.exists_counterexample_worst_case_T3_rank_eq_dim`,
  `Papers.arxiv_2205_09588.sSup_forgetting_cyclic_rank_zero_eq_zero`,
  `Papers.arxiv_2205_09588.exists_counterexample_worst_case_T3_rank_zero`,
  `Papers.arxiv_2205_09588.thm_worst_case_T3_repaired`,
  `Papers.arxiv_2205_09588.worstCaseForgetting_cyclic_bounds`: Source Erratum 3 disproof at
  `r_max = d` and `r_max = 0`, repaired rank-constrained `thm:worst_case_T3`, and unconstrained
  bounds.
* `Papers.arxiv_2205_09588.symmetricCyclicSup`,
  `Papers.arxiv_2205_09588.backAndForthSup`,
  `Papers.arxiv_2205_09588.symmetricCyclicWorstCase_isTheta`,
  `Papers.arxiv_2205_09588.backAndForthWorstCase_isTheta`: exact `Θ(1 / k)` worst-case rates
  for self-adjoint cyclic and back-and-forth task collections.

## Source correspondence

* `05_alternating.tex`: `thm:worst_case_T3` and proof sketch.
* `93a_general_UB.tex`: cycle-end upper bounds (lines 109–237).
* `93_sec5.tex`: `thm:worst_case_T3` and lower bound proof.

## Formalization Notes

* Source Erratum 2 (`93a_general_UB.tex:76–80, 160–169`): `forgetting_cyclic_le_of_isSelfAdjoint`
  proves the `T² / (e k)` cyclic bound directly from
  `norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint` for all `n ≥ 1`, avoiding the false
  `‖M^{n-1} - M^n‖ ≤ 1 / (e (n - 1))` intermediate lemma.
* Source Erratum 3 (`05_alternating.tex:337–365`, `93_sec5.tex:220–248`): the printed inequality
  for `thm:worst_case_T3` uses the constraint `∀ m, rank(X_m) ≤ r_max` without `1 ≤ r_max < d`,
  which fails at `r_max = d` (RHS vanishes while LHS `T² / (24 e k) > 0`, proved in
  `exists_counterexample_worst_case_T3_rank_eq_dim`) and at `r_max = 0` (`sSup = 0 < LHS`, proved
  in `sSup_forgetting_cyclic_rank_zero_eq_zero` and
  `exists_counterexample_worst_case_T3_rank_zero`). `thm_worst_case_T3_repaired` proves the valid
  inequality under `1 ≤ r_max < d` and `maxRank S = r_max`.
-/

public section

namespace Papers.arxiv_2205_09588

open Asymptotics Filter Topology
open scoped Real InnerProductSpace

/-! ### Maximal task rank and cycle-end cyclic upper bounds -/

section CycleEndBounds

/-- Maximum design-matrix rank across a `T`-task collection. -/
noncomputable def maxRank {T d : ℕ} (S : Fin T → RegressionTask d) : ℕ :=
  Finset.univ.sup fun m : Fin T ↦ (S m).rank

theorem maxRank_def {T d : ℕ} (S : Fin T → RegressionTask d) :
    maxRank S = Finset.univ.sup fun m : Fin T ↦ (S m).rank := by rfl

theorem rank_le_maxRank {T d : ℕ} (S : Fin T → RegressionTask d) (m : Fin T) :
    (S m).rank ≤ maxRank S :=
  Finset.le_sup (f := fun m : Fin T ↦ (S m).rank) (Finset.mem_univ m)

theorem maxRank_le_dim {T d : ℕ} (S : Fin T → RegressionTask d) : maxRank S ≤ d :=
  Finset.sup_le fun m _ ↦ (S m).rank_le_dim

theorem exists_rank_eq_maxRank {T d : ℕ} (hT : 0 < T) (S : Fin T → RegressionTask d) :
    ∃ m : Fin T, (S m).rank = maxRank S := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m : Fin T ↦ (S m).rank
  exact ⟨m, hm.symm⟩

private theorem prefixProd_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : ℕ → (E →L[ℝ] E)} {k : ℕ} (h : ∀ t < k, F t = G t) :
    prefixProd F k = prefixProd G k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixProd_succ, prefixProd_succ, h k (Nat.lt_succ_self k),
      ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)]

private theorem iterNullProj_cyclic_mul {T d : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) (n : ℕ) :
    iterNullProj (cyclicOrdering T hT) S (n * T) =
      iterNullProj (cyclicOrdering T hT) S T ^ n := by
  rw [iterNullProj_def, iterNullProj_def]
  exact prefixProd_cyclic_mul (fun t ↦ (S (cyclicOrdering T hT t)).nullProj)
    (fun t ↦ by have hc := cyclicOrdering_add_mul_right hT t 1; rw [one_mul] at hc; rw [hc]) n

private theorem iterNullProj_eq_starProjection {T d : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) :
    iterNullProj (cyclicOrdering T hT) S T =
      prefixProd (fun t ↦ (S (cyclicOrdering T hT t)).nullSpace.starProjection) T := by
  rw [iterNullProj_def]
  exact prefixProd_congr fun t _ ↦ (S _).nullProj_eq_starProjection

private theorem sum_range_mul_cyclicOrdering {T : ℕ} (hT : 0 < T) (f : Fin T → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (n * T), f (cyclicOrdering T hT t) =
      (n : ℝ) * ∑ m ∈ Finset.range T, f (cyclicOrdering T hT m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ m ∈ Finset.range T, f (cyclicOrdering T hT (n * T + m)) =
        ∑ m ∈ Finset.range T, f (cyclicOrdering T hT m) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [add_comm (n * T) m, cyclicOrdering_add_mul_right hT m n]
    rw [hshift, Nat.cast_add, Nat.cast_one]; ring

private theorem sum_range_succ_nat (k : ℕ) :
    2 * ∑ m ∈ Finset.range k, (m + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private theorem sum_range_add_one_eq_real {T : ℕ} (hT : 0 < T) :
    ∑ m ∈ Finset.range (T - 1), ((m : ℝ) + 1) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  have hnat := sum_range_succ_nat (T - 1)
  rw [Nat.sub_add_cancel hT] at hnat
  have hreal : (2 : ℝ) * ∑ m ∈ Finset.range (T - 1), ((m : ℝ) + 1) =
      ((T - 1 : ℕ) : ℝ) * (T : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub hT, Nat.cast_one] at hreal; linarith

/-- Cycle-end residual sum bound (`93a_general_UB.tex:112–127`): after `n ≥ 1` cycles of `T`
tasks, forgetting is bounded by the average over `m < T - 1` of
`‖(I - P_m) M^n w⋆‖²`, since `M^n w⋆` lies in `ker(X_{T - 1})`. -/
theorem forgetting_cyclic_cycle_sum_le {T d : ℕ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤
      (T : ℝ)⁻¹ * ∑ m ∈ Finset.range (T - 1),
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
            (S (cyclicOrdering T hT m)).nullProj)
          ((iterNullProj (cyclicOrdering T hT) S T ^ n) (minNormSolution S))‖ ^ 2 := by
  let τ := cyclicOrdering T hT
  let M := iterNullProj τ S T
  let w_star := minNormSolution S
  have hS' := hS
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS'
  have h1 := forgetting_le_sum_id_sub_nullProj τ hS'.1
    (opMap_minNormSolution hS'.2.isRealizable) (n * T)
  let g : Fin T → ℝ := fun m ↦
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
      ((M ^ n) w_star)‖ ^ 2
  have hlast_zero : g (τ (T - 1)) = 0 := by
    have hτ_last : τ (T - 1) = ⟨T - 1, by omega⟩ := cyclicOrdering_of_lt hT (by omega)
    have hM_last : M = (S ⟨T - 1, by omega⟩).nullProj ∘L
        prefixProd (fun t ↦ (S (τ t)).nullProj) (T - 1) := by
      have hm_eq :=
        congrArg (prefixProd (fun t ↦ (S (τ t)).nullProj)) (Nat.sub_add_cancel hT).symm
      rw [show M = prefixProd (fun t ↦ (S (τ t)).nullProj) T from iterNullProj_def τ S T,
        hm_eq, prefixProd_succ, hτ_last]
    have hM_apply : (M ^ n) w_star = (S ⟨T - 1, by omega⟩).nullProj
        (prefixProd (fun t ↦ (S (τ t)).nullProj) (T - 1) ((M ^ (n - 1)) w_star)) := by
      conv_lhs => rw [(Nat.sub_add_cancel hn).symm, pow_succ', mul_apply_eq_comp]
      rw [hM_last, ContinuousLinearMap.comp_apply]
    have hidem : (S ⟨T - 1, by omega⟩).nullProj ((M ^ n) w_star) = (M ^ n) w_star := by
      rw [hM_apply, RegressionTask.nullProj_apply_idem]
    dsimp only [g]
    rw [hτ_last, sub_apply, ContinuousLinearMap.id_apply, hidem, sub_self, norm_zero, sq, mul_zero]
  have hrangeT : ∑ m ∈ Finset.range T, g (τ m) = ∑ m ∈ Finset.range (T - 1), g (τ m) := by
    conv_lhs => rw [(Nat.sub_add_cancel hT).symm, Finset.sum_range_succ]
    rw [hlast_zero, add_zero]
  have hmul : (((n * T : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (n * T), g (τ t)) =
      (T : ℝ)⁻¹ * ∑ m ∈ Finset.range (T - 1), g (τ m) := by
    rw [sum_range_mul_cyclicOrdering hT g n, hrangeT, Nat.cast_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    field_simp [hn_ne, hT_ne]
  rw [iterNullProj_cyclic_mul hT S n] at h1
  exact h1.trans_eq hmul

private theorem forgetting_cyclic_cycle_sum_le_of_step {T d : ℕ} (hT : 0 < T) {n : ℕ}
    (hn : 1 ≤ n) {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d)
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ m : Fin T, (m : ℕ) < T - 1 →
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
        ((iterNullProj (cyclicOrdering T hT) S T ^ n) (minNormSolution S))‖ ^ 2 ≤
          ((m : ℝ) + 1) * C) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤ (T : ℝ) * C / 2 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hsum :
      (T : ℝ)⁻¹ * ∑ m ∈ Finset.range (T - 1),
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
              (S (cyclicOrdering T hT m)).nullProj)
            ((iterNullProj (cyclicOrdering T hT) S T ^ n) (minNormSolution S))‖ ^ 2 ≤
        (T : ℝ) * C / 2 := by
    calc (T : ℝ)⁻¹ * ∑ m ∈ Finset.range (T - 1),
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
              (S (cyclicOrdering T hT m)).nullProj)
            ((iterNullProj (cyclicOrdering T hT) S T ^ n) (minNormSolution S))‖ ^ 2
        ≤ (T : ℝ)⁻¹ * ∑ m ∈ Finset.range (T - 1), (((m : ℝ) + 1) * C) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_) (by positivity)
          rw [Finset.mem_range] at hm
          rw [cyclicOrdering_of_lt hT (by omega)]
          exact hstep ⟨m, by omega⟩ hm
      _ = (T : ℝ)⁻¹ * (C * ∑ m ∈ Finset.range (T - 1), ((m : ℝ) + 1)) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((T : ℝ) - 1) * C / 2 := by rw [sum_range_add_one_eq_real hT]; field_simp [hT_ne]
      _ ≤ (T : ℝ) * C / 2 := by gcongr; linarith
  exact (forgetting_cyclic_cycle_sum_le hT hn hS).trans hsum

/-- Dimension-independent cyclic upper bound (`93a_general_UB.tex:129–149`): for `T > 0`,
`n ≥ 1`, and `S ∈ 𝒮_T`, `F_{τ, S}(n T) ≤ T² / √(n T)`. -/
theorem forgetting_cyclic_le_dim_indep {T d : ℕ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤
      (T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ) := by
  let τ := cyclicOrdering T hT
  let M := iterNullProj τ S T
  let K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun m ↦ (S m).nullSpace
  let w_star := minNormSolution S
  have hS' := hS
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS'
  have hw1 : ‖w_star‖ ≤ 1 := norm_minNormSolution_le_one hS'.2
  have hM_eq := iterNullProj_eq_starProjection hT S
  have hdiff_le : ‖M ^ n - M ^ (n + 1)‖ ≤ Real.sqrt ((T : ℝ) / n) := by
    have hsqrt := norm_cyclic_pow_sub_succ_le_sqrt hT K (by omega : 1 ≤ n + 1)
    rw [show (n + 1) - 1 = n by omega, ← hM_eq] at hsqrt
    exact hsqrt.trans (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by positivity)
        (by exact_mod_cast Nat.le_succ n)))
  have hstep := forgetting_cyclic_cycle_sum_le_of_step hT hn hS
    (C := 2 * Real.sqrt ((T : ℝ) / n)) (by positivity) fun m _ ↦ by
      have hnorm := norm_id_sub_proj_comp_cyclic_pow_sq_le K m n
      rw [← hM_eq, ← (S m).nullProj_eq_starProjection] at hnorm
      have hop : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
            ((M ^ n) w_star)‖ ≤
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) ∘L (M ^ n)‖ :=
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj) ∘L
          (M ^ n)).le_opNorm w_star).trans (mul_le_of_le_one_right (norm_nonneg _) hw1)
      have hsq : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
            ((M ^ n) w_star)‖ ^ 2 ≤ 2 * ((m : ℝ) + 1) * ‖M ^ n - M ^ (n + 1)‖ :=
        (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans hnorm
      linarith [hsq.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))]
  have hrhs : (T : ℝ) * (2 * Real.sqrt ((T : ℝ) / n)) / 2 =
      (T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ) := by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, Real.sqrt_mul hn_pos.le, Real.sqrt_div (Nat.cast_nonneg T)]
    have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    field_simp [(Real.sqrt_pos.mpr hT_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    nlinarith [hsq]
  exact hstep.trans_eq hrhs

private theorem finrank_range_iterNullProj_cyclic_le {T d : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) :
    Module.finrank ℝ (LinearMap.range (iterNullProj (cyclicOrdering T hT) S T :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) ≤ d - maxRank S := by
  obtain ⟨m₀, hm₀⟩ := exists_rank_eq_maxRank hT S
  let E := EuclideanSpace ℝ (Fin d)
  let P : ℕ → (E →L[ℝ] E) := fun t ↦ (S (cyclicOrdering T hT t)).nullProj
  let A : E →L[ℝ] E := prefixProd (fun j ↦ P ((m₀ : ℕ) + 1 + j)) (T - ((m₀ : ℕ) + 1))
  let B : E →L[ℝ] E := (S m₀).nullProj
  let C : E →L[ℝ] E := prefixProd P (m₀ : ℕ)
  have hfact : iterNullProj (cyclicOrdering T hT) S T = A ∘L (B ∘L C) := by
    rw [iterNullProj_def]
    change prefixProd P T = A ∘L (B ∘L C)
    rw [congrArg (prefixProd P) (show T = ((m₀ : ℕ) + 1) + (T - ((m₀ : ℕ) + 1)) by omega),
      prefixProd_add, prefixProd_succ,
      show P (m₀ : ℕ) = B by dsimp [P, B]; rw [cyclicOrdering_of_lt hT m₀.isLt]]
  have hlin : (iterNullProj (cyclicOrdering T hT) S T : E →ₗ[ℝ] E) =
      (A : E →ₗ[ℝ] E) ∘ₗ ((B : E →ₗ[ℝ] E) ∘ₗ (C : E →ₗ[ℝ] E)) := by rw [hfact]; rfl
  have h1 : Module.finrank ℝ (LinearMap.range ((A : E →ₗ[ℝ] E) ∘ₗ
        ((B : E →ₗ[ℝ] E) ∘ₗ (C : E →ₗ[ℝ] E)))) ≤
      Module.finrank ℝ (LinearMap.range ((B : E →ₗ[ℝ] E) ∘ₗ (C : E →ₗ[ℝ] E))) := by
    rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
  have h2 : Module.finrank ℝ (LinearMap.range ((B : E →ₗ[ℝ] E) ∘ₗ (C : E →ₗ[ℝ] E))) ≤
      Module.finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] E)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h3 : LinearMap.range (B : E →ₗ[ℝ] E) ≤ (S m₀).nullSpace := by
    rintro _ ⟨x, rfl⟩
    change (S m₀).nullProj x ∈ (S m₀).nullSpace
    rw [RegressionTask.nullProj_eq_starProjection]
    exact Submodule.starProjection_apply_mem _ _
  have h4 : Module.finrank ℝ (LinearMap.range (B : E →ₗ[ℝ] E)) ≤ d - maxRank S := by
    have hrank := (S m₀).rank_add_finrank_nullSpace
    rw [hm₀, add_comm] at hrank
    exact (Submodule.finrank_mono h3).trans_eq (Nat.eq_sub_of_add_eq hrank)
  rw [hlin]; exact h1.trans (h2.trans h4)

/-- Rank-dependent cyclic upper bound (`93a_general_UB.tex:184–237`): for `T > 0`, `n ≥ 1`, and
`S ∈ 𝒮_T`, `F_{τ, S}(n T) ≤ T² (d - maxRank S) / (2 n T)`. -/
theorem forgetting_cyclic_le_rank_dep {T d : ℕ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤
      (T : ℝ) ^ 2 * ((d : ℝ) - (maxRank S : ℝ)) / (2 * ((n * T : ℕ) : ℝ)) := by
  let τ := cyclicOrdering T hT
  let M := iterNullProj τ S T
  let K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun m ↦ (S m).nullSpace
  let w_star := minNormSolution S
  have hM_norm : ‖M‖ ≤ 1 := norm_iterNullProj_le_one τ S T
  have hS' := hS
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS'
  have hw1 : ‖w_star‖ ≤ 1 := norm_minNormSolution_le_one hS'.2
  have hrank_le : (Module.finrank ℝ (LinearMap.range (M :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) : ℝ) ≤
      (d : ℝ) - (maxRank S : ℝ) := by
    rw [← Nat.cast_sub (maxRank_le_dim S)]
    exact Nat.cast_le.mpr (finrank_range_iterNullProj_cyclic_le hT S)
  have hdec_le : ‖(M ^ n) w_star‖ ^ 2 - ‖(M ^ (n + 1)) w_star‖ ^ 2 ≤
      ((d : ℝ) - (maxRank S : ℝ)) / (n : ℝ) :=
    (norm_pow_sub_succ_le_rank_div hM_norm hn hw1).trans
      (div_le_div_of_nonneg_right hrank_le (Nat.cast_nonneg n))
  have hdiff_nn : 0 ≤ ((d : ℝ) - (maxRank S : ℝ)) / (n : ℝ) := by
    have : (maxRank S : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (maxRank_le_dim S)
    exact div_nonneg (by linarith) (Nat.cast_nonneg n)
  have hM_eq := iterNullProj_eq_starProjection hT S
  have hstep := forgetting_cyclic_cycle_sum_le_of_step hT hn hS hdiff_nn fun m _ ↦ by
    have h10a := norm_id_sub_proj_apply_sq_le K m ((M ^ n) w_star)
    rw [← hM_eq, ← (S m).nullProj_eq_starProjection,
      show M ((M ^ n) w_star) = (M ^ (n + 1)) w_star by rw [pow_succ', mul_apply_eq_comp]] at h10a
    exact h10a.trans (mul_le_mul_of_nonneg_left hdec_le (by positivity))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrhs : (T : ℝ) * (((d : ℝ) - (maxRank S : ℝ)) / (n : ℝ)) / 2 =
      (T : ℝ) ^ 2 * ((d : ℝ) - (maxRank S : ℝ)) / (2 * ((n * T : ℕ) : ℝ)) := by
    rw [Nat.cast_mul]; field_simp [hT_pos.ne', hn_pos.ne']
  exact hstep.trans_eq hrhs

/-- Combined cyclic upper bound (`thm:worst_case_T3`, upper bound):
`F_{τ, S}(n T) ≤ min (T² / √(n T)) (T² (d - maxRank S) / (2 n T))`. -/
theorem forgetting_cyclic_le {T d : ℕ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤
      min ((T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ))
        ((T : ℝ) ^ 2 * ((d : ℝ) - (maxRank S : ℝ)) / (2 * ((n * T : ℕ) : ℝ))) :=
  le_min (forgetting_cyclic_le_dim_indep hT hn hS) (forgetting_cyclic_le_rank_dep hT hn hS)

private theorem norm_iterNullProj_antitone {T d : ℕ} (τ : ℕ → Fin T)
    (S : Fin T → RegressionTask d) (v : EuclideanSpace ℝ (Fin d)) :
    Antitone fun k ↦ ‖iterNullProj τ S k v‖ :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [iterNullProj_succ, ContinuousLinearMap.comp_apply]
    exact (S (τ k)).norm_nullProj_apply_le _

private theorem forgetting_cyclic_general_le {T d : ℕ} (hT : 0 < T) {k : ℕ} (hk : T ≤ k)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    forgetting (cyclicOrdering T hT) S k ≤
      4 * (T : ℝ) * Real.sqrt ((T : ℝ) / ((k / T : ℕ) : ℝ)) := by
  let τ := cyclicOrdering T hT
  let M := iterNullProj τ S T
  let w_star := minNormSolution S
  let q := k / T
  have hq : 1 ≤ q := Nat.div_pos hk hT
  have hS_adm := hS
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS_adm
  have hw1 : ‖w_star‖ ≤ 1 := norm_minNormSolution_le_one hS_adm.2
  have hM_norm : ‖M‖ ≤ 1 := norm_iterNullProj_le_one τ S T
  have h1 := forgetting_le_sum_id_sub_nullProj τ hS_adm.1
    (opMap_minNormSolution hS_adm.2.isRealizable) k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hT hk)
  let K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun m ↦ (S m).nullSpace
  have hM' := iterNullProj_eq_starProjection hT S
  have hwindow_diff :
      ‖iterNullProj τ S (k - T) w_star‖ ^ 2 - ‖iterNullProj τ S k w_star‖ ^ 2 ≤
        4 * Real.sqrt ((T : ℝ) / (q : ℝ)) := by
    have hq_le : (q - 1) * T ≤ k - T := by
      rw [Nat.sub_mul, one_mul]; exact Nat.sub_le_sub_right (Nat.div_mul_le_self k T) T
    have hk_le : k ≤ (q + 1) * T := by
      have hdiv : k = T * q + k % T := (Nat.div_add_mod k T).symm
      have hmod : k % T < T := Nat.mod_lt k hT
      rw [mul_comm T q] at hdiv
      rw [Nat.add_mul, one_mul]; omega
    have hanti := norm_iterNullProj_antitone τ S w_star
    have hupper : ‖iterNullProj τ S (k - T) w_star‖ ^ 2 ≤ ‖(M ^ (q - 1)) w_star‖ ^ 2 := by
      rw [← iterNullProj_cyclic_mul hT S (q - 1)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hanti hq_le) 2
    have hlower : ‖(M ^ (q + 1)) w_star‖ ^ 2 ≤ ‖iterNullProj τ S k w_star‖ ^ 2 := by
      rw [← iterNullProj_cyclic_mul hT S (q + 1)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hanti hk_le) 2
    have hstep1 : ‖(M ^ (q - 1)) w_star‖ ^ 2 - ‖(M ^ q) w_star‖ ^ 2 ≤
        2 * Real.sqrt ((T : ℝ) / (q : ℝ)) := by
      have hc := norm_cyclic_pow_sub_succ_le hM_norm (q - 1) hw1
      have hs := norm_cyclic_pow_sub_succ_le_sqrt hT K hq
      rw [← hM'] at hs; rw [Nat.sub_add_cancel hq] at hc; linarith
    have hstep2 : ‖(M ^ q) w_star‖ ^ 2 - ‖(M ^ (q + 1)) w_star‖ ^ 2 ≤
        2 * Real.sqrt ((T : ℝ) / (q : ℝ)) := by
      have hc := norm_cyclic_pow_sub_succ_le hM_norm q hw1
      have hs := norm_cyclic_pow_sub_succ_le_sqrt hT K (by omega : 1 ≤ q + 1)
      rw [Nat.add_sub_cancel, ← hM'] at hs
      have hdiv : (T : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ (T : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg T) (Nat.cast_pos.mpr hq)
          (by exact_mod_cast Nat.le_succ q)
      linarith [hs.trans (Real.sqrt_le_sqrt hdiv)]
    linarith
  have hterm : ∀ m : Fin T,
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
          (iterNullProj τ S k w_star)‖ ^ 2 ≤ 4 * (T : ℝ) * Real.sqrt ((T : ℝ) / (q : ℝ)) := by
    intro m
    let K' : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun j ↦ (S (τ (k - T + (j : ℕ)))).nullSpace
    let a : ℕ := ((m : ℕ) + T - (k - T) % T) % T
    let a' : Fin T := ⟨a, Nat.mod_lt _ hT⟩
    have ha_mod : ((k - T) + a) % T = (m : ℕ) := by
      have hmod_lt : (k - T) % T < T := Nat.mod_lt _ hT
      have h1 : (k - T) + a ≡ (k - T) % T + ((m : ℕ) + T - (k - T) % T) [MOD T] :=
        (Nat.mod_modEq (k - T) T).symm.add (Nat.mod_modEq _ T)
      rw [show (k - T) % T + ((m : ℕ) + T - (k - T) % T) = (m : ℕ) + T by omega] at h1
      change ((k - T) + a) % T = ((m : ℕ) + T) % T at h1
      rwa [Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt] at h1
    have hKa' : K' a' = (S m).nullSpace := by
      dsimp [K', a']
      have hτ_eq : τ (k - T + a) = m := by
        apply Fin.ext
        dsimp only [τ]
        rw [cyclicOrdering_val]
        exact ha_mod
      rw [hτ_eq]
    have hsplit : iterNullProj τ S k w_star =
        prefixProd (fun t ↦ (K' (cyclicOrdering T a'.pos t)).starProjection) T
          (iterNullProj τ S (k - T) w_star) := by
      have hprod_eq := congrArg (prefixProd (fun t ↦ (S (τ t)).nullProj))
        (Nat.sub_add_cancel hk).symm
      rw [iterNullProj_def, iterNullProj_def, hprod_eq, prefixProd_add,
        ContinuousLinearMap.comp_apply]
      congr 1
      refine prefixProd_congr fun t ht ↦ ?_
      dsimp [K']
      rw [cyclicOrdering_of_lt a'.pos ht, RegressionTask.nullProj_eq_starProjection]
    have h10a := norm_id_sub_proj_comp_cyclic_apply_sq_le K' a' (iterNullProj τ S (k - T) w_star)
    rw [← hsplit, hKa', ← (S m).nullProj_eq_starProjection] at h10a
    have hcoeff : (T : ℝ) - (a' : ℕ) - 1 ≤ (T : ℝ) := by
      have : (0 : ℝ) ≤ (a' : ℕ) := Nat.cast_nonneg _; linarith
    have hdiff_nn :
        0 ≤ ‖iterNullProj τ S (k - T) w_star‖ ^ 2 - ‖iterNullProj τ S k w_star‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _)
        (norm_iterNullProj_antitone τ S w_star (Nat.sub_le k T)) 2]
    exact (h10a.trans (mul_le_mul_of_nonneg_right hcoeff hdiff_nn)).trans
      ((mul_le_mul_of_nonneg_left hwindow_diff (Nat.cast_nonneg T)).trans_eq (by ring))
  calc forgetting τ S k
      ≤ (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ t)).nullProj)
            (iterNullProj τ S k w_star)‖ ^ 2 := h1
    _ ≤ (k : ℝ)⁻¹ * ∑ _ ∈ Finset.range k, (4 * (T : ℝ) * Real.sqrt ((T : ℝ) / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm (τ t))
          (inv_nonneg.mpr (Nat.cast_nonneg k))
    _ = 4 * (T : ℝ) * Real.sqrt ((T : ℝ) / (q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hk_pos.ne', one_mul]

/-- Cyclic ordering is never catastrophic for any `T > 0` and any ambient dimension `d`
(`05_alternating.tex:337–381`). -/
theorem isNotCatastrophicForgetting_cyclic (T d : ℕ) (hT : 0 < T) :
    IsNotCatastrophicForgetting d (cyclicOrdering T hT) := by
  rw [isNotCatastrophicForgetting_iff]
  let B : ℕ → ℝ := fun k ↦ 4 * (T : ℝ) * Real.sqrt ((T : ℝ) / ((k / T : ℕ) : ℝ))
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have hdiv_tendsto : Tendsto (fun k : ℕ ↦ ((k / T : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact eventually_atTop.mpr
        ⟨N * T, fun k hk ↦ hN.trans (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hT).mpr hk))⟩
    have hinv_tendsto : Tendsto (fun k : ℕ ↦ (T : ℝ) / ((k / T : ℕ) : ℝ)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      simpa only [mul_zero, Pi.inv_apply] using
        tendsto_const_nhds.mul hdiv_tendsto.inv_tendsto_atTop
    have hsqrt_tendsto :
        Tendsto (fun k : ℕ ↦ Real.sqrt ((T : ℝ) / ((k / T : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hinv_tendsto
    simpa [B] using (tendsto_const_nhds (x := 4 * (T : ℝ))).mul hsqrt_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
    (Eventually.of_forall fun k ↦ worstCaseForgetting_nonneg d (cyclicOrdering T hT) k) ?_
  refine eventually_atTop.mpr ⟨T, fun k hk ↦ ?_⟩
  rw [worstCaseForgetting_def]
  obtain ⟨S₀, hS₀⟩ := nonempty_taskCollectionSet T d
  refine csSup_le ⟨forgetting (cyclicOrdering T hT) S₀ k, ⟨S₀, hS₀, rfl⟩⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact forgetting_cyclic_general_le hT hk hS

end CycleEndBounds

/-! ### Self-adjoint cyclic upper bounds (Source Erratum 2 repair) -/

section SelfAdjointCyclicBounds

/-- Repaired Source Erratum 2 cyclic upper bound (`93a_general_UB.tex:160–169`): when the cyclic
projection product `M = P_{T-1} ⋯ P_0` is self-adjoint,
`F_{τ, S}(n T) ≤ T² / (e n T)` for every `n ≥ 1`. -/
theorem forgetting_cyclic_le_of_isSelfAdjoint {T d : ℕ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d)
    (hsa : IsSelfAdjoint (iterNullProj (cyclicOrdering T hT) S T)) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤
      (T : ℝ) ^ 2 / (Real.exp 1 * ((n * T : ℕ) : ℝ)) := by
  let τ := cyclicOrdering T hT
  let M := iterNullProj τ S T
  let K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun m ↦ (S m).nullSpace
  let w_star := minNormSolution S
  have hM_norm : ‖M‖ ≤ 1 := norm_iterNullProj_le_one τ S T
  have hS' := hS
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS'
  have hw1 : ‖w_star‖ ≤ 1 := norm_minNormSolution_le_one hS'.2
  have hdec := norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint hsa hM_norm hn hw1
  have hM_eq := iterNullProj_eq_starProjection hT S
  have hstep := forgetting_cyclic_cycle_sum_le_of_step hT hn hS
    (C := (Real.exp 1 * (n : ℝ))⁻¹) (by positivity) fun m _ ↦ by
      have h10a := norm_id_sub_proj_apply_sq_le K m ((M ^ n) w_star)
      rw [← hM_eq, ← (S m).nullProj_eq_starProjection,
        show M ((M ^ n) w_star) = (M ^ (n + 1)) w_star by rw [pow_succ', mul_apply_eq_comp]] at h10a
      exact h10a.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrhs : (T : ℝ) * (Real.exp 1 * (n : ℝ))⁻¹ / 2 ≤
      (T : ℝ) ^ 2 / (Real.exp 1 * ((n * T : ℕ) : ℝ)) := by
    rw [show (T : ℝ) * (Real.exp 1 * (n : ℝ))⁻¹ / 2 =
        (T : ℝ) / (2 * Real.exp 1 * (n : ℝ)) by field_simp [hexp_pos.ne', hn_pos.ne'],
      show (T : ℝ) ^ 2 / (Real.exp 1 * ((n * T : ℕ) : ℝ)) =
        (T : ℝ) / (Real.exp 1 * (n : ℝ)) by
        rw [Nat.cast_mul]; field_simp [hT_pos.ne', hexp_pos.ne', hn_pos.ne']]
    exact div_le_div_of_nonneg_left hT_pos.le (by positivity) (by nlinarith)
  exact hstep.trans hrhs

/-- Self-adjoint cyclic bound without the `e` factor: `F_{τ, S}(n T) ≤ T² / (n T)` for `n ≥ 1`. -/
theorem forgetting_cyclic_le_div_of_isSelfAdjoint {T d : ℕ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d)
    (hsa : IsSelfAdjoint (iterNullProj (cyclicOrdering T hT) S T)) :
    forgetting (cyclicOrdering T hT) S (n * T) ≤ (T : ℝ) ^ 2 / ((n * T : ℕ) : ℝ) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hnT_pos : (0 : ℝ) < ((n * T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hT)
  refine (forgetting_cyclic_le_of_isSelfAdjoint hT hn hS hsa).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hnT_pos ?_)
  nlinarith

end SelfAdjointCyclicBounds

/-! ### Symmetric back-and-forth construction and `T² / (24 e k)` lower bound -/

section BackAndForthConstruction

/-- Back-and-forth angle schedule `min(m, T - 1 - m) * θ` on `Fin T` (`05_alternating.tex:368`,
`93_sec5.tex:339–386`). -/
noncomputable def backAndForthAngle (T : ℕ) (θ : ℝ) (m : Fin T) : ℝ :=
  ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) * θ

theorem backAndForthAngle_def (T : ℕ) (θ : ℝ) :
    backAndForthAngle T θ = fun m : Fin T ↦
      ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) * θ := by rfl

@[simp]
theorem backAndForthAngle_apply (T : ℕ) (θ : ℝ) (m : Fin T) :
    backAndForthAngle T θ m = ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) * θ := by rfl

theorem backAndForthAngle_rev (T : ℕ) (θ : ℝ) (m : Fin T) :
    backAndForthAngle T θ (Fin.rev m) = backAndForthAngle T θ m := by
  simp only [backAndForthAngle_apply]
  have hrev : (Fin.rev m : ℕ) = T - 1 - (m : ℕ) := by rw [Fin.val_rev]; omega
  rw [hrev, show T - 1 - (T - 1 - (m : ℕ)) = (m : ℕ) by omega, min_comm]

theorem backAndForthAngle_zero {T : ℕ} (hT : 0 < T) (θ : ℝ) :
    backAndForthAngle T θ ⟨0, hT⟩ = 0 := by simp [backAndForthAngle]

theorem backAndForthAngle_last {T : ℕ} (hT : 0 < T) (θ : ℝ) :
    backAndForthAngle T θ ⟨T - 1, by omega⟩ = 0 := by simp [backAndForthAngle]

/-- Shared orthogonal null directions spanning standard basis vectors `e_j` for `r_max + 1 ≤ j`. -/
noncomputable def sharedNullSubmodule (d r_max : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) |
    ∃ j : Fin d, r_max + 1 ≤ (j : ℕ) ∧ x = EuclideanSpace.single j (1 : ℝ)}

theorem sharedNullSubmodule_def (d r_max : ℕ) :
    sharedNullSubmodule d r_max = Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) |
      ∃ j : Fin d, r_max + 1 ≤ (j : ℕ) ∧ x = EuclideanSpace.single j (1 : ℝ)} := by rfl

/-- Symmetric back-and-forth task collection of rank `r_max` (`1 ≤ r_max < d`) obtained by taking
null spaces `(ℝ ∙ planeUnitVec d hd (backAndForthAngle T θ m)) ⊔ sharedNullSubmodule d r_max`
and target solution `e₀` (`93_sec5.tex:339–351, 517–536`). -/
noncomputable def backAndForthTask (d T r_max : ℕ) (hd : 2 ≤ d) (θ : ℝ) :
    Fin T → RegressionTask d :=
  fun m ↦ regressionTask_of_submodule
    ((ℝ ∙ planeUnitVec d hd (backAndForthAngle T θ m)) ⊔ sharedNullSubmodule d r_max)
    (planeUnitVec d hd 0)

theorem backAndForthTask_def (d T r_max : ℕ) (hd : 2 ≤ d) (θ : ℝ) :
    backAndForthTask d T r_max hd θ = fun m ↦ regressionTask_of_submodule
      ((ℝ ∙ planeUnitVec d hd (backAndForthAngle T θ m)) ⊔ sharedNullSubmodule d r_max)
      (planeUnitVec d hd 0) := by rfl

@[simp]
theorem backAndForthTask_apply (d T r_max : ℕ) (hd : 2 ≤ d) (θ : ℝ) (m : Fin T) :
    backAndForthTask d T r_max hd θ m = regressionTask_of_submodule
      ((ℝ ∙ planeUnitVec d hd (backAndForthAngle T θ m)) ⊔ sharedNullSubmodule d r_max)
      (planeUnitVec d hd 0) := by rfl

theorem backAndForthTask_mem_taskCollectionSet (d T r_max : ℕ) (hd : 2 ≤ d) (θ : ℝ) :
    backAndForthTask d T r_max hd θ ∈ taskCollectionSet T d :=
  regressionTask_of_submodule_mem_taskCollectionSet _ (by rw [norm_planeUnitVec_eq_one])

theorem backAndForthTask_rev (d T r_max : ℕ) (hd : 2 ≤ d) (θ : ℝ) (m : Fin T) :
    backAndForthTask d T r_max hd θ (Fin.rev m) =
      backAndForthTask d T r_max hd θ m := by
  simp only [backAndForthTask_apply, backAndForthAngle_rev]

private theorem planeUnitVec_mem_sharedNullSubmodule_orthogonal {d r_max : ℕ} (hd : 2 ≤ d)
    (hr1 : 1 ≤ r_max) (α : ℝ) :
    planeUnitVec d hd α ∈ (sharedNullSubmodule d r_max)ᗮ := by
  rw [sharedNullSubmodule_def]
  have hle : Submodule.span ℝ {x : EuclideanSpace ℝ (Fin d) |
      ∃ j : Fin d, r_max + 1 ≤ (j : ℕ) ∧ x = EuclideanSpace.single j (1 : ℝ)} ≤
      (ℝ ∙ planeUnitVec d hd α)ᗮ := by
    rw [Submodule.span_le]
    rintro z ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj
    have hj1 : j ≠ ⟨1, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj; omega
    have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
    rw [planeUnitVec_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      horth.2 hj0, horth.2 hj1, mul_zero, mul_zero, add_zero]
  exact fun y hy ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy)

private theorem finrank_sharedNullSubmodule {d r_max : ℕ} (hrd : r_max < d) :
    Module.finrank ℝ (sharedNullSubmodule d r_max) = d - (r_max + 1) := by
  let idx := {j : Fin d // r_max + 1 ≤ (j : ℕ)}
  let b : idx → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j.1 (1 : ℝ)
  have hrange : Set.range b = {x : EuclideanSpace ℝ (Fin d) |
      ∃ j : Fin d, r_max + 1 ≤ (j : ℕ) ∧ x = EuclideanSpace.single j (1 : ℝ)} := by
    ext x
    exact ⟨by rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩,
      by rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩⟩
  have hb_orth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)) i.1 j.1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]
  rw [sharedNullSubmodule_def, ← hrange, finrank_span_eq_card hb_orth.linearIndependent,
    ← Fintype.card_fin (d - (r_max + 1))]
  exact Fintype.card_congr
    { toFun := fun j ↦ ⟨j.1.1 - (r_max + 1), by have := j.1.isLt; omega⟩
      invFun := fun i ↦ ⟨⟨r_max + 1 + i.1, by omega⟩, by simp⟩
      left_inv := fun j ↦ by ext; dsimp; have := j.2; omega
      right_inv := fun i ↦ by ext; dsimp; omega }

theorem backAndForthTask_rank {d T r_max : ℕ} (hd : 2 ≤ d) (hr1 : 1 ≤ r_max) (hrd : r_max < d)
    (θ : ℝ) (m : Fin T) :
    (backAndForthTask d T r_max hd θ m).rank = r_max := by
  rw [backAndForthTask_apply, regressionTask_of_submodule_rank]
  let v := planeUnitVec d hd (backAndForthAngle T θ m)
  let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ℝ ∙ v
  let U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := sharedNullSubmodule d r_max
  have hv_orth : v ∈ U₂ᗮ := planeUnitVec_mem_sharedNullSubmodule_orthogonal hd hr1 _
  have hinf : U₁ ⊓ U₂ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
    have horth : ⟪c • v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal U₂ v).mp hv_orth (c • v) hx2
    exact inner_self_eq_zero.mp (by rw [real_inner_smul_right, horth, mul_zero])
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hn : ‖v‖ = 1 := norm_planeUnitVec_eq_one d hd (backAndForthAngle T θ m)
    rw [h0, norm_zero] at hn; norm_num at hn
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv_ne,
    finrank_sharedNullSubmodule hrd] at hsum
  change d - Module.finrank ℝ ↥(U₁ ⊔ U₂) = r_max; omega

theorem maxRank_backAndForthTask {d T r_max : ℕ} (hd : 2 ≤ d) (hT : 0 < T) (hr1 : 1 ≤ r_max)
    (hrd : r_max < d) (θ : ℝ) :
    maxRank (backAndForthTask d T r_max hd θ) = r_max := by
  refine le_antisymm ?_ ?_
  · rw [maxRank_def]; exact Finset.sup_le fun m _ ↦ (backAndForthTask_rank hd hr1 hrd θ m).le
  · have hle := rank_le_maxRank (backAndForthTask d T r_max hd θ) ⟨0, hT⟩
    rwa [backAndForthTask_rank hd hr1 hrd θ ⟨0, hT⟩] at hle

private theorem isSelfAdjoint_prefixProd_palindrome {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : ℕ → (E →L[ℝ] E)) :
    ∀ m a : ℕ, (∀ j < m, IsSelfAdjoint (F (a + j))) →
      (∀ j < m, F (a + (m - 1 - j)) = F (a + j)) →
      IsSelfAdjoint (prefixProd (fun j ↦ F (a + j)) m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a hsa hpal
    rcases m with _ | _ | m
    · rw [prefixProd_zero]; exact isSelfAdjoint_iff.mpr ContinuousLinearMap.adjoint_id
    · simp only [prefixProd_succ, prefixProd_zero, ContinuousLinearMap.comp_id, add_zero]
      exact hsa 0 Nat.zero_lt_one
    · have hsplit : prefixProd (fun j ↦ F (a + j)) (m + 2) =
          F a ∘L prefixProd (fun j ↦ F ((a + 1) + j)) m ∘L F a := by
        have hm1 : prefixProd (fun j ↦ F (a + j)) (m + 2) =
            F (a + (m + 1)) ∘L prefixProd (fun j ↦ F (a + j)) (1 + m) := by
          rw [prefixProd_succ, Nat.add_comm 1 m]
        have hfirst : prefixProd (fun j ↦ F (a + j)) 1 = F a := by
          rw [prefixProd_succ, prefixProd_zero, ContinuousLinearMap.comp_id, add_zero]
        have hlast : F (a + (m + 1)) = F a := by simpa using hpal 0 (by omega)
        have hmid : prefixProd (fun j ↦ F (a + (1 + j))) m =
            prefixProd (fun j ↦ F ((a + 1) + j)) m :=
          prefixProd_congr fun j _ ↦ by rw [add_assoc]
        rw [hm1, prefixProd_add, hfirst, hlast, hmid]
      have hsa_mid : IsSelfAdjoint (prefixProd (fun j ↦ F ((a + 1) + j)) m) := by
        refine ih m (by omega) (a + 1) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rw [add_assoc]; exact hsa (1 + j) (by omega)
        · have hp := hpal (j + 1) (by omega)
          rwa [show a + (m + 2 - 1 - (j + 1)) = a + 1 + (m - 1 - j) by omega,
            show a + (j + 1) = a + 1 + j by omega] at hp
      have hsa0 : IsSelfAdjoint (F a) := hsa 0 (by omega)
      rw [hsplit, ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa0,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa_mid, ContinuousLinearMap.comp_assoc]

theorem isSelfAdjoint_iterNullProj_backAndForthTask {d T r_max : ℕ} (hT : 0 < T) (hd : 2 ≤ d)
    (θ : ℝ) :
    IsSelfAdjoint (iterNullProj (cyclicOrdering T hT) (backAndForthTask d T r_max hd θ) T) := by
  let S := backAndForthTask d T r_max hd θ
  let F : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ (S (cyclicOrdering T hT t)).nullProj
  have hEq : iterNullProj (cyclicOrdering T hT) S T = prefixProd (fun j ↦ F (0 + j)) T := by
    rw [iterNullProj_def]; exact prefixProd_congr fun j _ ↦ by rw [zero_add]
  rw [hEq]
  refine isSelfAdjoint_prefixProd_palindrome F T 0 (fun j _ ↦ (S _).isSelfAdjoint_nullProj) ?_
  intro j hj
  simp only [zero_add, F]
  rw [cyclicOrdering_of_lt hT (by omega), cyclicOrdering_of_lt hT hj]
  have hrev : (⟨T - 1 - j, by omega⟩ : Fin T) = Fin.rev ⟨j, hj⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev]; dsimp only [S]; rw [backAndForthTask_rev]

/-- Effective contraction steps per cycle for `backAndForthTask`: `T - 2` when `T` is even and
`T - 1` when `T` is odd. -/
def backAndForthSteps (T : ℕ) : ℕ :=
  if Even T then T - 2 else T - 1

theorem backAndForthSteps_def (T : ℕ) :
    backAndForthSteps T = if Even T then T - 2 else T - 1 := by rfl

private theorem starProjection_sup_eq_add_of_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U₁ U₂ : Submodule ℝ E)
    (horth : ∀ a ∈ U₁, ∀ b ∈ U₂, ⟪a, b⟫_ℝ = 0) (x : E) :
    (U₁ ⊔ U₂).starProjection x = U₁.starProjection x + U₂.starProjection x := by
  let p := U₁.starProjection x + U₂.starProjection x
  have hp_mem : p ∈ U₁ ⊔ U₂ := Submodule.add_mem _
    (Submodule.mem_sup_left (U₁.starProjection_apply_mem x))
    (Submodule.mem_sup_right (U₂.starProjection_apply_mem x))
  have hx₁ : x - U₁.starProjection x ∈ U₁ᗮ := by
    have h := Submodule.starProjection_apply_mem U₁ᗮ x
    rwa [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply] at h
  have hx₂ : x - U₂.starProjection x ∈ U₂ᗮ := by
    have h := Submodule.starProjection_apply_mem U₂ᗮ x
    rwa [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply] at h
  have hx_orth : x - p ∈ (U₁ ⊔ U₂)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have h1 : ⟪u₁, x - p⟫_ℝ = 0 := by
      rw [show x - p = (x - U₁.starProjection x) - U₂.starProjection x by dsimp [p]; abel,
        inner_sub_right, (Submodule.mem_orthogonal U₁ _).mp hx₁ u₁ hu₁,
        horth u₁ hu₁ _ (U₂.starProjection_apply_mem x), sub_zero]
    have h2 : ⟪u₂, x - p⟫_ℝ = 0 := by
      rw [show x - p = (x - U₂.starProjection x) - U₁.starProjection x by dsimp [p]; abel,
        inner_sub_right, (Submodule.mem_orthogonal U₂ _).mp hx₂ u₂ hu₂,
        real_inner_comm, horth _ (U₁.starProjection_apply_mem x) u₂ hu₂, sub_zero]
    rw [inner_add_left, h1, h2, add_zero]
  have hadd := congrArg (U₁ ⊔ U₂).starProjection (show p + (x - p) = x by abel)
  rw [map_add, (U₁ ⊔ U₂).starProjection_eq_self_iff.mpr hp_mem,
    (Submodule.starProjection_apply_eq_zero_iff (U₁ ⊔ U₂)).mpr hx_orth, add_zero] at hadd
  exact hadd.symm

private theorem backAndForthTask_nullProj_planeUnitVec {d T r_max : ℕ} (hd : 2 ≤ d)
    (hr1 : 1 ≤ r_max) (θ α : ℝ) (m : Fin T) :
    (backAndForthTask d T r_max hd θ m).nullProj (planeUnitVec d hd α) =
      Real.cos (backAndForthAngle T θ m - α) •
        planeUnitVec d hd (backAndForthAngle T θ m) := by
  let v := planeUnitVec d hd (backAndForthAngle T θ m)
  let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ℝ ∙ v
  let U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := sharedNullSubmodule d r_max
  rw [backAndForthTask_apply, regressionTask_of_submodule_nullProj]
  have horth : ∀ a ∈ U₁, ∀ b ∈ U₂, ⟪a, b⟫_ℝ = 0 := by
    intro a ha b hb
    rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
    have hv_orth := (Submodule.mem_orthogonal U₂ v).mp
      (planeUnitVec_mem_sharedNullSubmodule_orthogonal hd hr1 (backAndForthAngle T θ m)) b hb
    rw [real_inner_smul_left, real_inner_comm, hv_orth, mul_zero]
  rw [starProjection_sup_eq_add_of_orthogonal U₁ U₂ horth]
  have hU₂_zero : U₂.starProjection (planeUnitVec d hd α) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff U₂).mpr
      (planeUnitVec_mem_sharedNullSubmodule_orthogonal hd hr1 α)
  have hU₁_proj : U₁.starProjection (planeUnitVec d hd α) = ⟪v, planeUnitVec d hd α⟫_ℝ • v := by
    let p : EuclideanSpace ℝ (Fin d) := ⟪v, planeUnitVec d hd α⟫_ℝ • v
    have hmem : p ∈ U₁ := Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have horth1 : planeUnitVec d hd α - p ∈ U₁ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left]
      dsimp only [p]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        show ‖v‖ = 1 from norm_planeUnitVec_eq_one d hd _, one_pow, mul_one,
        real_inner_comm (planeUnitVec d hd α) v, sub_self]
    have hadd := congrArg U₁.starProjection
      (show p + (planeUnitVec d hd α - p) = planeUnitVec d hd α by abel)
    rw [map_add, U₁.starProjection_eq_self_iff.mpr hmem,
      (Submodule.starProjection_apply_eq_zero_iff U₁).mpr horth1, add_zero] at hadd
    exact hadd.symm
  rw [hU₁_proj, hU₂_zero, add_zero, inner_planeUnitVec_eq_cos]

private def stepExp (T t : ℕ) : ℕ :=
  if t ≤ (T + 1) / 2 then t - 1 else t - 1 - (if Even T then 1 else 0)

private theorem cos_backAndForthAngle_sub {T t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) (θ : ℝ) :
    Real.cos (backAndForthAngle T θ ⟨t, htT⟩ - backAndForthAngle T θ ⟨t - 1, by omega⟩) =
      if Even T ∧ t = T / 2 then 1 else Real.cos θ := by
  simp only [backAndForthAngle_apply]
  by_cases heven : Even T
  · obtain ⟨q, hq⟩ := heven
    have hT_eq : T = 2 * q := by omega
    by_cases hlt : t < q
    · rw [ite_eq_right_iff.mpr (by omega), show min (t - 1) (T - 1 - (t - 1)) = t - 1 by omega,
        show min t (T - 1 - t) = t by omega, Nat.cast_sub ht1, Nat.cast_one,
        show (t : ℝ) * θ - ((t : ℝ) - 1) * θ = θ by ring]
    · by_cases heq : t = q
      · have hcond : Even T ∧ t = T / 2 := ⟨⟨q, hq⟩, by omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          show min (t - 1) (T - 1 - (t - 1)) = q - 1 by omega,
          show min t (T - 1 - t) = q - 1 by omega, sub_self, Real.cos_zero]
      · rw [ite_eq_right_iff.mpr (by omega), show min (t - 1) (T - 1 - (t - 1)) = T - t by omega,
          show min t (T - 1 - t) = T - 1 - t by omega, Nat.cast_sub (by omega : t ≤ T - 1),
          Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_sub (by omega : t ≤ T), Nat.cast_one,
          show ((T : ℝ) - 1 - t) * θ - ((T : ℝ) - t) * θ = -θ by ring, Real.cos_neg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 heven]
    obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp heven
    by_cases hlt : t ≤ q
    · rw [show min (t - 1) (T - 1 - (t - 1)) = t - 1 by omega,
        show min t (T - 1 - t) = t by omega, Nat.cast_sub ht1, Nat.cast_one,
        show (t : ℝ) * θ - ((t : ℝ) - 1) * θ = θ by ring]
    · rw [show min (t - 1) (T - 1 - (t - 1)) = T - t by omega,
        show min t (T - 1 - t) = T - 1 - t by omega, Nat.cast_sub (by omega : t ≤ T - 1),
        Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_sub (by omega : t ≤ T), Nat.cast_one,
        show ((T : ℝ) - 1 - t) * θ - ((T : ℝ) - t) * θ = -θ by ring, Real.cos_neg]

private theorem stepExp_succ {T t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    stepExp T (t + 1) = stepExp T t + if Even T ∧ t = T / 2 then 0 else 1 := by
  dsimp [stepExp]
  by_cases heven : Even T
  · obtain ⟨q, rfl⟩ := heven
    have hq : Even (q + q) := ⟨q, rfl⟩
    simp only [hq, ↓reduceIte, true_and]
    split_ifs <;> omega
  · obtain ⟨q, hT_eq⟩ := Nat.not_even_iff_odd.mp heven
    simp only [heven, ↓reduceIte, false_and]
    split_ifs <;> omega

theorem iterNullProj_backAndForthTask_apply {d T r_max : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    (hr1 : 1 ≤ r_max) (θ : ℝ) :
    iterNullProj (cyclicOrdering T (by omega)) (backAndForthTask d T r_max hd θ) T
        (planeUnitVec d hd 0) =
      (Real.cos θ ^ backAndForthSteps T) • planeUnitVec d hd 0 := by
  let S := backAndForthTask d T r_max hd θ
  let τ := cyclicOrdering T (by omega)
  have hstep : ∀ (t : ℕ), 1 ≤ t → ∀ (htT : t ≤ T), iterNullProj τ S t (planeUnitVec d hd 0) =
      (Real.cos θ ^ stepExp T t) •
        planeUnitVec d hd (backAndForthAngle T θ ⟨t - 1, by omega⟩) := by
    intro t ht1 htT
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht1 with h_eq | ht_pos
      · have ht0 : t = 0 := by omega
        subst ht0
        have hstep1 : stepExp T 1 = 0 := by
          dsimp [stepExp]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ (T + 1) / 2) h]
        have hτ0 : τ 0 = ⟨0, by omega⟩ := cyclicOrdering_of_lt (by omega) (by omega)
        rw [iterNullProj_succ, ContinuousLinearMap.comp_apply, iterNullProj_zero,
          ContinuousLinearMap.id_apply, hτ0, backAndForthTask_nullProj_planeUnitVec (hr1 := hr1),
          backAndForthAngle_zero, sub_zero, Real.cos_zero, hstep1, pow_zero, one_smul]
      · have ih' := ih (by omega) (by omega)
        have hτt : τ t = ⟨t, by omega⟩ := cyclicOrdering_of_lt (by omega) (by omega)
        have hfin : (⟨t + 1 - 1, by omega⟩ : Fin T) = ⟨t, by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel t 1)
        rw [hfin, iterNullProj_succ, ContinuousLinearMap.comp_apply, ih', map_smul, hτt,
          backAndForthTask_nullProj_planeUnitVec (hr1 := hr1), smul_smul,
          cos_backAndForthAngle_sub (by omega) (by omega), stepExp_succ (by omega) (by omega)]
        split_ifs
        · simp only [mul_one, add_zero]
        · rw [pow_add, pow_one, mul_comm]
  have hfinal := hstep T hT le_rfl
  have hstepT : stepExp T T = backAndForthSteps T := by
    dsimp [stepExp, backAndForthSteps]
    by_cases heven : Even T
    · obtain ⟨q, rfl⟩ := heven
      have hq : Even (q + q) := ⟨q, rfl⟩
      simp only [hq, ↓reduceIte]; split_ifs <;> omega
    · obtain ⟨q, hT_eq⟩ := Nat.not_even_iff_odd.mp heven
      simp only [heven, ↓reduceIte]; split_ifs <;> omega
  rwa [hstepT, backAndForthAngle_last (by omega)] at hfinal

theorem forgetting_backAndForthTask_eq {d T r_max : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    (hr1 : 1 ≤ r_max) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    forgetting (cyclicOrdering T (by omega)) (backAndForthTask d T r_max hd θ) (n * T) =
      ((T : ℝ)⁻¹ * ∑ m : Fin T, (1 - Real.cos (backAndForthAngle T θ m) ^ 2)) *
        (Real.cos θ ^ 2) ^ (n * backAndForthSteps T) := by
  let S := backAndForthTask d T r_max hd θ
  let τ := cyclicOrdering T (by omega)
  let w_star := planeUnitVec d hd 0
  have hT_pos : 0 < T := by omega
  have hw : ∀ m : Fin T, (S m).opMap w_star = (S m).labels := fun m ↦
    regressionTask_of_submodule_opMap_self _ w_star
  rw [forgetting_eq_sum_opMap_iterNullProj τ hw (n * T)]
  have hM_eig : iterNullProj τ S T w_star = (Real.cos θ ^ backAndForthSteps T) • w_star :=
    iterNullProj_backAndForthTask_apply hd hT hr1 θ
  have hMn_eig : ∀ k : ℕ, iterNullProj τ S (k * T) w_star =
      (Real.cos θ ^ (k * backAndForthSteps T)) • w_star := fun k ↦ by
    rw [iterNullProj_cyclic_mul hT_pos S k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hM_eig, smul_smul, ← pow_add,
        Nat.succ_mul, add_comm]
  have hterm_op : ∀ m : Fin T,
      ‖(S m).opMap w_star‖ ^ 2 = 1 - Real.cos (backAndForthAngle T θ m) ^ 2 := fun m ↦ by
    change ‖(regressionTask_of_submodule
      ((ℝ ∙ planeUnitVec d hd (backAndForthAngle T θ m)) ⊔ sharedNullSubmodule d r_max)
      w_star).opMap w_star‖ ^ 2 = _
    rw [regressionTask_of_submodule_norm_opMap_apply_sq]
    let v := planeUnitVec d hd (backAndForthAngle T θ m)
    let U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ℝ ∙ v
    let U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := sharedNullSubmodule d r_max
    have hproj_eq : (U₁ ⊔ U₂).starProjection w_star =
        Real.cos (backAndForthAngle T θ m) • v := by
      have h1 : (U₁ ⊔ U₂).starProjection w_star = (S m).nullProj w_star := by
        dsimp only [S]; rw [backAndForthTask_apply, regressionTask_of_submodule_nullProj]
      rw [h1, backAndForthTask_nullProj_planeUnitVec (hr1 := hr1), sub_zero]
    change ‖w_star - (U₁ ⊔ U₂).starProjection w_star‖ ^ 2 = _
    rw [hproj_eq, norm_sub_sq_real, norm_planeUnitVec_eq_one, norm_smul,
      norm_planeUnitVec_eq_one, real_inner_smul_right]
    have hinner : ⟪w_star, v⟫_ℝ = Real.cos (backAndForthAngle T θ m) := by
      dsimp only [w_star, v]; rw [inner_planeUnitVec_eq_cos, zero_sub, Real.cos_neg]
    rw [hinner, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have hterm_t : ∀ t : ℕ, ‖(S (τ t)).opMap (iterNullProj τ S (n * T) w_star)‖ ^ 2 =
      (Real.cos θ ^ 2) ^ (n * backAndForthSteps T) *
        (1 - Real.cos (backAndForthAngle T θ (τ t)) ^ 2) := fun t ↦ by
    rw [hMn_eig n, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hterm_op (τ t),
      ← pow_mul, ← pow_mul, mul_comm 2 (n * backAndForthSteps T)]
  simp_rw [hterm_t, ← Finset.mul_sum]
  rw [sum_range_mul_cyclicOrdering hT_pos (fun m ↦ 1 - Real.cos (backAndForthAngle T θ m) ^ 2) n]
  have hrange_univ : ∑ m ∈ Finset.range T, (1 - Real.cos (backAndForthAngle T θ (τ m)) ^ 2) =
      ∑ m : Fin T, (1 - Real.cos (backAndForthAngle T θ m) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ 1 - Real.cos (backAndForthAngle T θ (τ t)) ^ 2) T]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [τ]; rw [cyclicOrdering_of_lt hT_pos m.isLt]
  rw [hrange_univ, Nat.cast_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
  field_simp [hn_ne, hT_ne]

private theorem sum_range_sq_real (q : ℕ) :
    6 * ∑ i ∈ Finset.range q, (i : ℝ) ^ 2 = (q : ℝ) * ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private theorem sum_backAndForth_min_sq_even (q : ℕ) :
    ∑ m : Fin (2 * q), ((min (m : ℕ) (2 * q - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 =
      ((2 * q : ℕ) : ℝ) * (((2 * q : ℕ) : ℝ) - 1) * (((2 * q : ℕ) : ℝ) - 2) / 12 := by
  let f : ℕ → ℝ := fun i ↦ ((min i (2 * q - 1 - i) : ℕ) : ℝ) ^ 2
  have h1 : ∑ m : Fin (2 * q), ((min (m : ℕ) (2 * q - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 =
      ∑ m ∈ Finset.range (2 * q), f m := by simpa [f] using Fin.sum_univ_eq_sum_range f (2 * q)
  rw [h1, show 2 * q = q + q from two_mul q, Finset.sum_range_add]
  have ha : ∑ m ∈ Finset.range q, f m = ∑ m ∈ Finset.range q, (m : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; dsimp [f]; rw [show min m (2 * q - 1 - m) = m by omega]
  have hb : ∑ m ∈ Finset.range q, f (q + m) =
      ∑ m ∈ Finset.range q, ((q - 1 - m : ℕ) : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; dsimp [f]
      rw [show min (q + m) (2 * q - 1 - (q + m)) = q - 1 - m by omega]
  rw [ha, hb, Finset.sum_range_reflect (fun m : ℕ ↦ (m : ℝ) ^ 2) q, ← two_mul]
  have hsq := sum_range_sq_real q
  have heq : 2 * ∑ i ∈ Finset.range q, (i : ℝ) ^ 2 =
      (q : ℝ) * ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) / 3 := by linarith
  rw [heq]; push_cast; ring

private theorem sum_backAndForth_min_sq_odd (q : ℕ) :
    ∑ m : Fin (2 * q + 1), ((min (m : ℕ) (2 * q + 1 - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 =
      (q : ℝ) * (2 * (q : ℝ) ^ 2 + 1) / 3 := by
  let f : ℕ → ℝ := fun i ↦ ((min i (2 * q - i) : ℕ) : ℝ) ^ 2
  have h1 : ∑ m : Fin (2 * q + 1), ((min (m : ℕ) (2 * q + 1 - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 =
      ∑ m ∈ Finset.range (2 * q + 1), f m := by
    simpa [f] using Fin.sum_univ_eq_sum_range f (2 * q + 1)
  rw [h1, show 2 * q + 1 = q + 1 + q by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have ha : ∑ m ∈ Finset.range q, f m = ∑ m ∈ Finset.range q, (m : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; dsimp [f]; rw [show min m (2 * q - m) = m by omega]
  have hmid : f q = (q : ℝ) ^ 2 := by dsimp [f]; rw [show min q (2 * q - q) = q by omega]
  have hb : ∑ m ∈ Finset.range q, f (q + 1 + m) =
      ∑ m ∈ Finset.range q, ((q - 1 - m : ℕ) : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; dsimp [f]
      rw [show min (q + 1 + m) (2 * q - (q + 1 + m)) = q - 1 - m by omega]
  rw [ha, hmid, hb, Finset.sum_range_reflect (fun m : ℕ ↦ (m : ℝ) ^ 2) q]
  linarith [sum_range_sq_real q]

private theorem cos_sq_pow_ge_five_sixths_div_exp {x : ℕ} (hx : 6 ≤ x) :
    (5 / 6 : ℝ) / Real.exp 1 ≤ (Real.cos (Real.sqrt ((x : ℝ)⁻¹)) ^ 2) ^ x := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx_ge6 : (6 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  let u : ℝ := (x : ℝ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hx_pos
  have hu_le : u ≤ 1 / 6 := by
    dsimp [u]; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hx_ge6
  have hxu : (x : ℝ) * u = 1 := mul_inv_cancel₀ hx_pos.ne'
  let θ : ℝ := Real.sqrt u
  have hcos_lb : 1 - u / 2 ≤ Real.cos θ := by
    simpa [θ, Real.sq_sqrt hu_pos.le] using (Real.one_sub_sq_div_two_le_cos (x := θ))
  have hcos_sq_lb : (1 - u / 2) ^ 2 ≤ Real.cos θ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hcos_lb 2
  let y : ℝ := u - u ^ 2 / 4
  have hy_eq : (1 - u / 2) ^ 2 = 1 - y := by dsimp [y]; ring
  have h1y_pos : 0 < 1 - y := sub_pos.mpr (by dsimp [y]; nlinarith)
  have hlog : -Real.log (1 - y) ≤ y / (1 - y) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y_pos)
    rw [Real.log_inv] at h
    have hrhs : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp [h1y_pos.ne']; ring
    linarith
  have hxy_le : (x : ℝ) * y / (1 - y) ≤ 1 + u := by
    rw [div_le_iff₀ h1y_pos]
    have hxy : (x : ℝ) * y = 1 - u / 4 := by
      dsimp [y]; calc (x : ℝ) * (u - u ^ 2 / 4) = ((x : ℝ) * u) * (1 - u / 4) := by ring
        _ = 1 - u / 4 := by rw [hxu, one_mul]
    rw [hxy]; dsimp [y]
    have h1 : 0 ≤ 1 - 3 * u + u ^ 2 := by nlinarith [sq_nonneg u]
    nlinarith [mul_nonneg hu_pos.le h1]
  have hxlog : -(1 + u) ≤ (x : ℝ) * Real.log (1 - y) := by
    have h1 : (x : ℝ) * (-Real.log (1 - y)) ≤ (x : ℝ) * (y / (1 - y)) :=
      mul_le_mul_of_nonneg_left hlog hx_pos.le
    linarith [show (x : ℝ) * (y / (1 - y)) = (x : ℝ) * y / (1 - y) by ring]
  have hexp_pow : Real.exp (-(1 + u)) ≤ (1 - y) ^ x := by
    rw [← show Real.exp ((x : ℝ) * Real.log (1 - y)) = (1 - y) ^ x by
      rw [Real.exp_nat_mul, Real.exp_log h1y_pos]]
    exact Real.exp_le_exp.mpr hxlog
  have hexp_split : (5 / 6 : ℝ) / Real.exp 1 ≤ Real.exp (-(1 + u)) := by
    rw [show Real.exp (-(1 + u)) = Real.exp (-u) / Real.exp 1 by
      rw [neg_add, Real.exp_add, Real.exp_neg, div_eq_mul_inv, mul_comm]]
    exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos 1).le
  have hpow : (1 - y) ^ x ≤ (Real.cos θ ^ 2) ^ x := by
    rw [← hy_eq]; exact pow_le_pow_left₀ (sq_nonneg (1 - u / 2)) hcos_sq_lb x
  exact hexp_split.trans (hexp_pow.trans hpow)

private theorem one_sub_cos_sq_ge_of_sq_le_one_fourth {α : ℝ} (hα0 : 0 ≤ α)
    (hα2 : α ^ 2 ≤ 1 / 4) : (23 / 24 : ℝ) ^ 2 * α ^ 2 ≤ 1 - Real.cos α ^ 2 := by
  rw [show 1 - Real.cos α ^ 2 = Real.sin α ^ 2 by linarith [Real.sin_sq_add_cos_sq α]]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp
  · have hsin_ge : (23 / 24 : ℝ) * α ≤ Real.sin α :=
      (by nlinarith : (23 / 24 : ℝ) * α ≤ α - α ^ 3 / 6).trans (Real.sin_gt_sub_cube hα_pos).le
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hsin_ge 2

/-- Lower bound for `backAndForthTask` (`93_sec5.tex:304–537`): for all `d ≥ 2`, `T ≥ 3`,
`n ≥ T`, and `r_max ≥ 1`, choosing `θ = √((n * backAndForthSteps T)⁻¹)` gives
`T² / (24 e (n T)) ≤ F_{τ, S}(n T)`. -/
theorem forgetting_backAndForthTask_ge {d T n r_max : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) (hn : T ≤ n)
    (hr1 : 1 ≤ r_max) :
    (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤
      forgetting (cyclicOrdering T (by omega))
        (backAndForthTask d T r_max hd
          (Real.sqrt (((n * backAndForthSteps T : ℕ) : ℝ)⁻¹)))
        (n * T) := by
  let s := backAndForthSteps T
  let x := n * s
  let θ := Real.sqrt ((x : ℝ)⁻¹)
  have hs_ge2 : 2 ≤ s := by
    dsimp [s, backAndForthSteps]
    by_cases heven : Even T
    · obtain ⟨q, rfl⟩ := heven; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, rfl⟩ h]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]; omega
  have hx_ge6 : 6 ≤ x := Nat.mul_le_mul (by omega : 3 ≤ n) hs_ge2
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hangle_sq_le : ∀ m : Fin T, (backAndForthAngle T θ m) ^ 2 ≤ 1 / 4 := by
    intro m
    rw [backAndForthAngle_apply, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hx_pos.le)]
    have h4km : 4 * min (m : ℕ) (T - 1 - (m : ℕ)) ^ 2 ≤ x := by
      by_cases heven : Even T
      · obtain ⟨q, hq⟩ := heven
        have hs_eq : s = T - 2 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, hq⟩ h
        have hkm : min (m : ℕ) (T - 1 - (m : ℕ)) ≤ q - 1 := by omega
        calc 4 * min (m : ℕ) (T - 1 - (m : ℕ)) ^ 2 ≤ 4 * (q - 1) ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hkm 2)
          _ = (2 * (q - 1)) * (2 * (q - 1)) := by ring
          _ ≤ (2 * q) * (2 * (q - 1)) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ x := by
              dsimp only [x]; rw [hs_eq, show 2 * q = T by omega, show 2 * (q - 1) = T - 2 by omega]
              exact Nat.mul_le_mul hn le_rfl
      · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp heven
        have hs_eq : s = T - 1 := ite_eq_right_iff.mpr fun h ↦ absurd h heven
        have hkm : min (m : ℕ) (T - 1 - (m : ℕ)) ≤ q := by omega
        calc 4 * min (m : ℕ) (T - 1 - (m : ℕ)) ^ 2 ≤ 4 * q ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hkm 2)
          _ = (2 * q) * (2 * q) := by ring
          _ ≤ (2 * q + 1) * (2 * q) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ x := by
              dsimp only [x]; rw [hs_eq, show 2 * q + 1 = T by omega, show 2 * q = T - 1 by omega]
              exact Nat.mul_le_mul hn le_rfl
    rw [← div_eq_mul_inv, div_le_iff₀ hx_pos]
    linarith [show 4 * ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) by
      exact_mod_cast h4km]
  let S₂ : ℝ := ∑ m : Fin T, ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_ge : (23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹ ≤
      ∑ m : Fin T, (1 - Real.cos (backAndForthAngle T θ m) ^ 2) := by
    calc (23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹
        = ∑ m : Fin T, ((23 / 24 : ℝ) ^ 2 *
            ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 * (x : ℝ)⁻¹) := by
          dsimp [S₂]; rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ m : Fin T, (1 - Real.cos (backAndForthAngle T θ m) ^ 2) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hlb := one_sub_cos_sq_ge_of_sq_le_one_fourth
            (show 0 ≤ backAndForthAngle T θ m by rw [backAndForthAngle_apply]; positivity)
            (hangle_sq_le m)
          have hsq : backAndForthAngle T θ m ^ 2 =
              ((min (m : ℕ) (T - 1 - (m : ℕ)) : ℕ) : ℝ) ^ 2 * (x : ℝ)⁻¹ := by
            rw [backAndForthAngle_apply, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hx_pos.le)]
          rw [hsq] at hlb
          linarith
  have hS₂_lb : (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤
      (T : ℝ)⁻¹ * ((23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹) * ((5 / 6 : ℝ) / Real.exp 1) := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hconst : (3 / 4 : ℝ) ≤ (23 / 24 : ℝ) ^ 2 * (5 / 6 : ℝ) := by norm_num
    have hx_cast : (x : ℝ) = (n : ℝ) * (s : ℝ) := by dsimp [x]; push_cast; rfl
    have hnT_cast : ((n * T : ℕ) : ℝ) = (n : ℝ) * (T : ℝ) := by push_cast; rfl
    by_cases heven : Even T
    · obtain ⟨q, hq⟩ := heven
      have hT_eq : T = 2 * q := by omega
      have hs_eq : (s : ℝ) = (T : ℝ) - 2 := by
        dsimp [s, backAndForthSteps]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, hq⟩ h, Nat.cast_sub (by omega)]; norm_num
      have hS₂_eq : S₂ = (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) / 12 := by
        dsimp [S₂]; subst hT_eq; exact sum_backAndForth_min_sq_even q
      have hTm2_pos : 0 < (T : ℝ) - 2 := by
        have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 4 ≤ T by omega)
        linarith
      have hsimp : (T : ℝ)⁻¹ * ((23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹) * ((5 / 6 : ℝ) / Real.exp 1) =
          ((23 / 24 : ℝ) ^ 2 * (5 / 6 : ℝ)) * (((T : ℝ) - 1) / (12 * Real.exp 1 * (n : ℝ))) := by
        rw [hS₂_eq, hx_cast, hs_eq]
        field_simp [hT_pos.ne', hTm2_pos.ne', hn_pos.ne', hexp_pos.ne']
      rw [hsimp, hnT_cast]
      have hT_ge4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 4 ≤ T by omega)
      have h1 : (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n : ℝ) * (T : ℝ))) ≤
          (3 / 4 : ℝ) * (((T : ℝ) - 1) / (12 * Real.exp 1 * (n : ℝ))) := by
        rw [div_le_iff₀ (by positivity)]
        rw [show (3 / 4 : ℝ) * (((T : ℝ) - 1) / (12 * Real.exp 1 * (n : ℝ))) *
            (24 * Real.exp 1 * ((n : ℝ) * (T : ℝ))) = (3 / 2 : ℝ) * (T : ℝ) * ((T : ℝ) - 1) by
          field_simp [hexp_pos.ne', hn_pos.ne']; ring]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hconst (div_nonneg (by linarith) (by positivity)))
    · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp heven
      have hT_eq : T = 2 * q + 1 := by omega
      have hs_eq : s = 2 * q := by
        dsimp [s, backAndForthSteps]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]; omega
      have hS₂_eq : S₂ = (q : ℝ) * (2 * (q : ℝ) ^ 2 + 1) / 3 := by
        dsimp [S₂]; subst hT_eq; exact sum_backAndForth_min_sq_odd q
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_r : (T : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hT_eq
      have hs_r : (s : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hs_eq
      have hsimp : (T : ℝ)⁻¹ * ((23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹) * ((5 / 6 : ℝ) / Real.exp 1) =
          ((23 / 24 : ℝ) ^ 2 * (5 / 6 : ℝ)) *
            ((2 * (q : ℝ) ^ 2 + 1) / (6 * Real.exp 1 * (n : ℝ) * (T : ℝ))) := by
        rw [hS₂_eq, hx_cast, hs_r]
        field_simp [hT_pos.ne', hq_pos.ne', hn_pos.ne', hexp_pos.ne']; ring
      rw [hsimp, hnT_cast]
      have h1 : (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n : ℝ) * (T : ℝ))) ≤
          (3 / 4 : ℝ) * ((2 * (q : ℝ) ^ 2 + 1) / (6 * Real.exp 1 * (n : ℝ) * (T : ℝ))) := by
        rw [div_le_iff₀ (by positivity)]
        rw [show (3 / 4 : ℝ) * ((2 * (q : ℝ) ^ 2 + 1) / (6 * Real.exp 1 * (n : ℝ) * (T : ℝ))) *
            (24 * Real.exp 1 * ((n : ℝ) * (T : ℝ))) = 3 * (2 * (q : ℝ) ^ 2 + 1) by
          field_simp [hexp_pos.ne', hn_pos.ne', hT_pos.ne']; ring, hT_r]
        nlinarith [sq_nonneg ((q : ℝ) - 1)]
      exact h1.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
  rw [forgetting_backAndForthTask_eq hd (by omega) hr1 θ (by omega)]
  have hfac1 : (T : ℝ)⁻¹ * ((23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹) ≤
      (T : ℝ)⁻¹ * ∑ m : Fin T, (1 - Real.cos (backAndForthAngle T θ m) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg T))
  have hfac1_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ m : Fin T, (1 - Real.cos (backAndForthAngle T θ m) ^ 2) :=
    (by positivity : 0 ≤ (T : ℝ)⁻¹ * ((23 / 24 : ℝ) ^ 2 * S₂ * (x : ℝ)⁻¹)).trans hfac1
  exact hS₂_lb.trans
    (mul_le_mul hfac1 (cos_sq_pow_ge_five_sixths_div_exp hx_ge6) (by positivity) hfac1_nn)

end BackAndForthConstruction

/-! ### Source Erratum 3 disproof, repaired `thm:worst_case_T3`, and `Θ(1 / k)` rates -/

section MainTheoremAndErratum3

/-- Source Erratum 3 counterexample at `r_max = d` (`05_alternating.tex:337–365`,
`93_sec5.tex:220–248`): for every `d ≥ 2`, `T ≥ 3`, and `n ≥ T` (`k = n T`), the printed
upper-bound formula with `r_max = d` collapses to `0`, whereas the supremum over
`{S ∈ 𝒮_T | ∀ m, rank(X_m) ≤ d}` is at least `T² / (24 e k) > 0`. -/
theorem exists_counterexample_worst_case_T3_rank_eq_dim {d T n : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T)
    (hn : T ≤ n) :
    min ((T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ))
        ((T : ℝ) ^ 2 * ((d : ℝ) - (d : ℝ)) / (2 * ((n * T : ℕ) : ℝ))) = 0 ∧
      0 < (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ∧
      (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤
        sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d, (∀ m : Fin T, (S m).rank ≤ d) ∧
          r = forgetting (cyclicOrdering T (by omega)) S (n * T)} := by
  have hrhs : min ((T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ))
      ((T : ℝ) ^ 2 * ((d : ℝ) - (d : ℝ)) / (2 * ((n * T : ℕ) : ℝ))) = 0 := by
    rw [show (T : ℝ) ^ 2 * ((d : ℝ) - (d : ℝ)) / (2 * ((n * T : ℕ) : ℝ)) = 0 by ring]
    exact min_eq_right (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  have hlhs_pos : 0 < (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) := by
    have h1 : (0 : ℝ) < ((n * T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have h2 : 0 < Real.exp 1 := Real.exp_pos 1
    have h3 : (0 : ℝ) < T := by positivity
    positivity
  let θ : ℝ := Real.sqrt (((n * backAndForthSteps T : ℕ) : ℝ)⁻¹)
  let S := backAndForthTask d T (d - 1) hd θ
  have hS_lb := forgetting_backAndForthTask_ge hd hT hn (by omega : 1 ≤ d - 1)
  have hbdd : BddAbove {r : ℝ | ∃ S ∈ taskCollectionSet T d, (∀ m : Fin T, (S m).rank ≤ d) ∧
      r = forgetting (cyclicOrdering T (by omega)) S (n * T)} :=
    ⟨1, by rintro _ ⟨S', hS', _, rfl⟩; exact forgetting_le_one_of_isAdmissible _ hS' _⟩
  exact ⟨hrhs, hlhs_pos, hS_lb.trans (le_csSup hbdd
    ⟨S, backAndForthTask_mem_taskCollectionSet d T (d - 1) hd θ,
      fun m ↦ (S m).rank_le_dim, rfl⟩)⟩

/-- Source Erratum 3 boundary case at `r_max = 0`: every collection with `∀ m, rank(X_m) ≤ 0` has
zero forgetting, so the constrained supremum equals `0`. -/
theorem sSup_forgetting_cyclic_rank_zero_eq_zero {T d k : ℕ} (hT : 0 < T) :
    sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d, (∀ m : Fin T, (S m).rank ≤ 0) ∧
      r = forgetting (cyclicOrdering T hT) S k} = 0 := by
  have hset : {r : ℝ | ∃ S ∈ taskCollectionSet T d, (∀ m : Fin T, (S m).rank ≤ 0) ∧
      r = forgetting (cyclicOrdering T hT) S k} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, hrank, rfl⟩
      have hS' := hS
      rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS'
      rw [forgetting_eq_sum_opMap_iterNullProj _ (opMap_minNormSolution hS'.2.isRealizable) k]
      have hsum : ∑ t ∈ Finset.range k, ‖(S (cyclicOrdering T hT t)).opMap
          (iterNullProj (cyclicOrdering T hT) S k (minNormSolution S))‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hfin : Module.finrank ℝ (S (cyclicOrdering T hT t)).opMap.range = 0 := by
          rw [← (S (cyclicOrdering T hT t)).rank_eq_finrank_range_opMap]
          exact Nat.le_zero.mp (hrank _)
        have hmem : (S (cyclicOrdering T hT t)).opMap
            (iterNullProj (cyclicOrdering T hT) S k (minNormSolution S)) ∈ (⊥ : Submodule ℝ _) :=
          (Submodule.finrank_eq_zero.mp hfin) ▸ ⟨_, rfl⟩
        rw [Submodule.mem_bot] at hmem; simp [hmem]
      rw [hsum, mul_zero]
    · rintro rfl
      refine ⟨fun _ ↦ RegressionTask.zero d, zero_mem_taskCollectionSet T d, fun _ ↦ by simp, ?_⟩
      have hS : IsRealizable (fun _ : Fin T ↦ RegressionTask.zero d) := by
        rw [isRealizable_iff]; exact ⟨0, fun _ ↦ by simp⟩
      rw [forgetting_eq_sum_opMap_iterNullProj _ (opMap_minNormSolution hS) k]; simp
  rw [hset, csSup_singleton]

/-- Source Erratum 3 counterexample at `r_max = 0`: `sSup = 0 < T² / (24 e k)` for `T ≥ 3`
and `k ≥ 1`. -/
theorem exists_counterexample_worst_case_T3_rank_zero {d T k : ℕ} (hT : 3 ≤ T) (hk : 1 ≤ k) :
    sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d, (∀ m : Fin T, (S m).rank ≤ 0) ∧
        r = forgetting (cyclicOrdering T (by omega)) S k} = 0 ∧
      0 < (T : ℝ) ^ 2 / (24 * Real.exp 1 * (k : ℝ)) := by
  have h1 : (0 : ℝ) < T := by positivity
  have h2 : (0 : ℝ) < k := by positivity
  have h3 : 0 < Real.exp 1 := Real.exp_pos 1
  exact ⟨sSup_forgetting_cyclic_rank_zero_eq_zero (by omega), by positivity⟩

/-- Repaired Theorem `thm:worst_case_T3` (`05_alternating.tex:337–365`, `93_sec5.tex:220–248`):
for `d ≥ 2`, `T ≥ 3`, `n ≥ T`, and `1 ≤ r_max < d`, the supremum over collections in `𝒮_T` with
`maxRank S = r_max` satisfies
`T² / (24 e (n T)) ≤ sSup ≤ min (T² / √(n T)) (T² (d - r_max) / (2 n T))`. -/
theorem thm_worst_case_T3_repaired {d T n r_max : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) (hn : T ≤ n)
    (hr1 : 1 ≤ r_max) (hrd : r_max < d) :
    (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤
        sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d, maxRank S = r_max ∧
          r = forgetting (cyclicOrdering T (by omega)) S (n * T)} ∧
      sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d, maxRank S = r_max ∧
        r = forgetting (cyclicOrdering T (by omega)) S (n * T)} ≤
        min ((T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ))
          ((T : ℝ) ^ 2 * ((d : ℝ) - (r_max : ℝ)) / (2 * ((n * T : ℕ) : ℝ))) := by
  let R : Set ℝ := {r : ℝ | ∃ S ∈ taskCollectionSet T d, maxRank S = r_max ∧
    r = forgetting (cyclicOrdering T (by omega)) S (n * T)}
  let θ : ℝ := Real.sqrt (((n * backAndForthSteps T : ℕ) : ℝ)⁻¹)
  let S₀ := backAndForthTask d T r_max hd θ
  have hS₀_mem : S₀ ∈ taskCollectionSet T d :=
    backAndForthTask_mem_taskCollectionSet d T r_max hd θ
  have hS₀_rank : maxRank S₀ = r_max := maxRank_backAndForthTask hd (by omega) hr1 hrd θ
  have hR_bdd : BddAbove R :=
    ⟨1, by rintro _ ⟨S, hS, _, rfl⟩; exact forgetting_le_one_of_isAdmissible _ hS _⟩
  refine ⟨(forgetting_backAndForthTask_ge hd hT hn hr1).trans
      (le_csSup hR_bdd ⟨S₀, hS₀_mem, hS₀_rank, rfl⟩),
    csSup_le ⟨_, S₀, hS₀_mem, hS₀_rank, rfl⟩ ?_⟩
  rintro _ ⟨S, hS, hmax, rfl⟩
  have hbound := forgetting_cyclic_le (by omega : 0 < T) (by omega : 1 ≤ n) hS
  rwa [hmax] at hbound

/-- Unconstrained worst-case cyclic forgetting bounds (`d ≥ 2`, `T ≥ 3`, `n ≥ T`):
`T² / (24 e (n T)) ≤ worstCaseForgetting d τ (n T) ≤ T² / √(n T)`. -/
theorem worstCaseForgetting_cyclic_bounds {d T n : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) (hn : T ≤ n) :
    (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤
        worstCaseForgetting d (cyclicOrdering T (by omega)) (n * T) ∧
      worstCaseForgetting d (cyclicOrdering T (by omega)) (n * T) ≤
        (T : ℝ) ^ 2 / Real.sqrt ((n * T : ℕ) : ℝ) := by
  let S₀ := backAndForthTask d T (d - 1) hd
    (Real.sqrt (((n * backAndForthSteps T : ℕ) : ℝ)⁻¹))
  rw [worstCaseForgetting_def]
  refine ⟨(forgetting_backAndForthTask_ge hd hT hn (by omega)).trans
      (le_csSup (bddAbove_forgetting_image d _ _)
        ⟨S₀, backAndForthTask_mem_taskCollectionSet d T (d - 1) hd _, rfl⟩), ?_⟩
  obtain ⟨S₁, hS₁⟩ := nonempty_taskCollectionSet T d
  refine csSup_le ⟨_, S₁, hS₁, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact forgetting_cyclic_le_dim_indep (by omega : 0 < T) (by omega : 1 ≤ n) hS

/-- Worst-case cyclic forgetting over collections with a self-adjoint one-cycle operator. -/
noncomputable def symmetricCyclicSup (d T : ℕ) (hT : 0 < T) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d,
    IsSelfAdjoint (iterNullProj (cyclicOrdering T hT) S T) ∧
      r = forgetting (cyclicOrdering T hT) S (n * T)}

theorem symmetricCyclicSup_def (d T : ℕ) (hT : 0 < T) (n : ℕ) :
    symmetricCyclicSup d T hT n = sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d,
      IsSelfAdjoint (iterNullProj (cyclicOrdering T hT) S T) ∧
        r = forgetting (cyclicOrdering T hT) S (n * T)} := by rfl

/-- Worst-case cyclic forgetting over symmetric back-and-forth collections `S m = S (Fin.rev m)`. -/
noncomputable def backAndForthSup (d T : ℕ) (hT : 0 < T) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d,
    (∀ m : Fin T, S m = S (Fin.rev m)) ∧ r = forgetting (cyclicOrdering T hT) S (n * T)}

theorem backAndForthSup_def (d T : ℕ) (hT : 0 < T) (n : ℕ) :
    backAndForthSup d T hT n = sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d,
      (∀ m : Fin T, S m = S (Fin.rev m)) ∧ r = forgetting (cyclicOrdering T hT) S (n * T)} := by rfl

private theorem isSelfAdjoint_zero_iterNullProj {T d : ℕ} (hT : 0 < T) :
    IsSelfAdjoint
      (iterNullProj (cyclicOrdering T hT) (fun _ : Fin T ↦ RegressionTask.zero d) T) := by
  let S : Fin T → RegressionTask d := fun _ ↦ RegressionTask.zero d
  have hzero : ∀ t, (S (cyclicOrdering T hT t)).nullProj =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := fun _ ↦ by
    dsimp [S]; rw [RegressionTask.nullProj_def, RegressionTask.opMap_zero_task,
      ContinuousLinearMap.comp_zero, sub_zero]
  have hprod : ∀ k : ℕ, prefixProd (fun t ↦ (S (cyclicOrdering T hT t)).nullProj) k =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := fun k ↦ by
    induction k with
    | zero => exact prefixProd_zero _
    | succ k ih => rw [prefixProd_succ, ih, hzero k, ContinuousLinearMap.comp_id]
  rw [iterNullProj_def, hprod T]; exact isSelfAdjoint_iff.mpr ContinuousLinearMap.adjoint_id

private theorem backAndForthSup_bounds {d T n : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) (hn : T ≤ n) :
    (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤ backAndForthSup d T (by omega) n ∧
      backAndForthSup d T (by omega) n ≤ symmetricCyclicSup d T (by omega) n ∧
      symmetricCyclicSup d T (by omega) n ≤ (T : ℝ) ^ 2 / ((n * T : ℕ) : ℝ) := by
  have hT_pos : 0 < T := by omega
  let S₀ := backAndForthTask d T (d - 1) hd
    (Real.sqrt (((n * backAndForthSteps T : ℕ) : ℝ)⁻¹))
  have hS₀_mem : S₀ ∈ taskCollectionSet T d :=
    backAndForthTask_mem_taskCollectionSet d T (d - 1) hd _
  have hS₀_rev : ∀ m : Fin T, S₀ m = S₀ (Fin.rev m) := fun m ↦
    (backAndForthTask_rev d T (d - 1) hd _ m).symm
  have hbdd_bf : BddAbove {r : ℝ | ∃ S ∈ taskCollectionSet T d,
      (∀ m : Fin T, S m = S (Fin.rev m)) ∧ r = forgetting (cyclicOrdering T hT_pos) S (n * T)} :=
    ⟨1, by rintro _ ⟨S, hS, _, rfl⟩; exact forgetting_le_one_of_isAdmissible _ hS _⟩
  have hbdd_sa : BddAbove {r : ℝ | ∃ S ∈ taskCollectionSet T d,
      IsSelfAdjoint (iterNullProj (cyclicOrdering T hT_pos) S T) ∧
        r = forgetting (cyclicOrdering T hT_pos) S (n * T)} :=
    ⟨1, by rintro _ ⟨S, hS, _, rfl⟩; exact forgetting_le_one_of_isAdmissible _ hS _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [backAndForthSup_def]
    exact (forgetting_backAndForthTask_ge hd hT hn (by omega)).trans
      (le_csSup hbdd_bf ⟨S₀, hS₀_mem, hS₀_rev, rfl⟩)
  · rw [backAndForthSup_def, symmetricCyclicSup_def]
    refine csSup_le ⟨_, S₀, hS₀_mem, hS₀_rev, rfl⟩ ?_
    rintro _ ⟨S, hS, hrev, rfl⟩
    refine le_csSup hbdd_sa ⟨S, hS, ?_, rfl⟩
    let F : ℕ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ↦ (S (cyclicOrdering T hT_pos t)).nullProj
    rw [iterNullProj_def, show prefixProd (fun t ↦ (S (cyclicOrdering T hT_pos t)).nullProj) T =
      prefixProd (fun j ↦ F (0 + j)) T from prefixProd_congr fun j _ ↦ by rw [zero_add]]
    refine isSelfAdjoint_prefixProd_palindrome F T 0 (fun j _ ↦ (S _).isSelfAdjoint_nullProj) ?_
    intro j hj
    simp only [zero_add, F]
    rw [cyclicOrdering_of_lt hT_pos (by omega), cyclicOrdering_of_lt hT_pos hj]
    have hrev_idx : (⟨T - 1 - j, by omega⟩ : Fin T) = Fin.rev ⟨j, hj⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hrev_idx, ← hrev ⟨j, hj⟩]
  · rw [symmetricCyclicSup_def]
    refine csSup_le ⟨_, fun _ ↦ RegressionTask.zero d, zero_mem_taskCollectionSet T d,
      isSelfAdjoint_zero_iterNullProj hT_pos, rfl⟩ ?_
    rintro _ ⟨S, hS, hsa, rfl⟩
    exact forgetting_cyclic_le_div_of_isSelfAdjoint hT_pos (by omega : 1 ≤ n) hS hsa

private theorem isTheta_inv_mul_of_bounds {T : ℕ} (hT : 3 ≤ T) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, T ≤ n →
      (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ)) ≤ f n ∧
        f n ≤ (T : ℝ) ^ 2 / ((n * T : ℕ) : ℝ)) :
    f =Θ[atTop] (fun n : ℕ ↦ ((n * T : ℕ) : ℝ)⁻¹) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨Asymptotics.IsBigO.of_bound ((T : ℝ) ^ 2) (eventually_atTop.mpr ⟨T, fun n hn ↦ ?_⟩),
    Asymptotics.IsBigO.of_bound (24 * Real.exp 1 / (T : ℝ) ^ 2)
      (eventually_atTop.mpr ⟨T, fun n hn ↦ ?_⟩)⟩
  · have hfn := hf n hn
    have hnn : 0 ≤ f n := (by positivity :
      0 ≤ (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ))).trans hfn.1
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ← div_eq_mul_inv]; exact hfn.2
  · have hfn := hf n hn
    have hnn : 0 ≤ f n := (by positivity :
      0 ≤ (T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ))).trans hfn.1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Real.norm_of_nonneg hnn]
    have hmul := mul_le_mul_of_nonneg_left hfn.1 (by positivity : 0 ≤ 24 * Real.exp 1 / (T : ℝ) ^ 2)
    rw [show 24 * Real.exp 1 / (T : ℝ) ^ 2 *
        ((T : ℝ) ^ 2 / (24 * Real.exp 1 * ((n * T : ℕ) : ℝ))) = ((n * T : ℕ) : ℝ)⁻¹ by
      field_simp [hT_pos.ne', hexp_pos.ne']] at hmul
    exact hmul

private theorem inv_mul_isTheta_inv {T : ℕ} (hT : 0 < T) :
    (fun n : ℕ ↦ ((n * T : ℕ) : ℝ)⁻¹) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨Asymptotics.IsBigO.of_bound (T : ℝ)⁻¹ (Eventually.of_forall fun n ↦ ?_),
    Asymptotics.IsBigO.of_bound (T : ℝ) (Eventually.of_forall fun n ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Nat.cast_mul,
      mul_comm (n : ℝ) (T : ℝ), mul_inv]
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), Nat.cast_mul,
      mul_comm (n : ℝ) (T : ℝ), mul_inv,
      show (T : ℝ) * ((T : ℝ)⁻¹ * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ by field_simp [hT_pos.ne']]

/-- Exact `Θ(1 / (n T))` worst-case rate when the cyclic operator is self-adjoint
(`thm:worst_case_T3`, second part). -/
theorem symmetricCyclicWorstCase_isTheta {d T : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) :
    symmetricCyclicSup d T (by omega) =Θ[atTop] (fun n : ℕ ↦ ((n * T : ℕ) : ℝ)⁻¹) :=
  isTheta_inv_mul_of_bounds hT _ fun _ hn ↦
    let hb := backAndForthSup_bounds hd hT hn; ⟨hb.1.trans hb.2.1, hb.2.2⟩

/-- Exact `Θ(1 / (n T))` worst-case rate for symmetric back-and-forth task collections. -/
theorem backAndForthWorstCase_isTheta {d T : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) :
    backAndForthSup d T (by omega) =Θ[atTop] (fun n : ℕ ↦ ((n * T : ℕ) : ℝ)⁻¹) :=
  isTheta_inv_mul_of_bounds hT _ fun _ hn ↦
    let hb := backAndForthSup_bounds hd hT hn; ⟨hb.1, hb.2.1.trans hb.2.2⟩

/-- Exact `Θ(1 / n)` form of `symmetricCyclicWorstCase_isTheta`. -/
theorem symmetricCyclicWorstCase_isTheta_inv {d T : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) :
    symmetricCyclicSup d T (by omega) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  (symmetricCyclicWorstCase_isTheta hd hT).trans (inv_mul_isTheta_inv (by omega))

/-- Exact `Θ(1 / n)` form of `backAndForthWorstCase_isTheta`. -/
theorem backAndForthWorstCase_isTheta_inv {d T : ℕ} (hd : 2 ≤ d) (hT : 3 ≤ T) :
    backAndForthSup d T (by omega) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  (backAndForthWorstCase_isTheta hd hT).trans (inv_mul_isTheta_inv (by omega))

end MainTheoremAndErratum3

end Papers.arxiv_2205_09588
