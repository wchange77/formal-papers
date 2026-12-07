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

public import Papers.arxiv_2205_09588.RandomTraceBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Expected Forgetting under Random Task Orderings and Average Iterate Analysis

This module formalizes Section 6 / Section 5.2 (`05b_other_orderings.tex`), Appendix D
(`94_sec6.tex`), and Appendix E (`95_average_iterate.tex`) of `arXiv:2205.09588v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the average-rank, trace,
finite-product measure bridge, and tuple-splitting lemmas in `RandomTraceBounds.lean`.

## Main declarations

* `Papers.arxiv_2205_09588.expectedForgetting_le`,
  `Papers.arxiv_2205_09588.sSup_expectedForgetting_le`: uniform expected forgetting upper bound
  `9 (d - r̄) / k` (`thm:expected_forgetting`).
* `Papers.arxiv_2205_09588.expectedForgetting_le_of_numSamples_eq_one`: rank-one SGD remark
  (`05b_other_orderings.tex:133–139`).
* `Papers.arxiv_2205_09588.collectionLoss_cycleAverageIterate_le`,
  `Papers.arxiv_2205_09588.expected_collectionLoss_averageIterate_le`: cyclic and random
  average-iterate loss bounds (`rmrk:average_iterate`, Appendix E).
* `Papers.arxiv_2205_09588.exists_admissibleCollection_nontrivial_average`: concrete `d = 2`,
  `T = 3` non-vacuity witness with `0 < avgRank S < 2` and positive expected forgetting.

## Source correspondence

* `05b_other_orderings.tex`: `thm:expected_forgetting`, rank-1 SGD
  remark (lines 133–139), `rmrk:average_iterate`.
* `94_sec6.tex`: complete proof of `thm:expected_forgetting`.
* `95_average_iterate.tex`: cyclic and random average-iterate proofs.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_09588

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### Expected forgetting bound (`thm:expected_forgetting`, `94_sec6.tex`) -/

section ExpectedForgettingBound

private theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    have hval : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hpow : (2 : ℝ) ^ 4 < Real.exp 3 := by
    calc (2 : ℝ) ^ 4 = 16 := by norm_num
      _ < (8 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hexp1 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog; linarith

private theorem harmonic_split_bound {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 + ∑ t ∈ Finset.range (k - 1), (max t (k - 1 - t) : ℝ)⁻¹) ≤ 9 := by
  let a : ℕ := k / 2
  have ha_pos : 1 ≤ a := by omega
  have ha_lt : a < k := by omega
  have hsplit_range : Finset.range (k - 1) = Finset.range a ∪ Finset.Ico a (k - 1) := by
    ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a (k - 1)) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
  have hsub_cast : ∀ t ≤ k - 1, (k : ℝ) - 1 - t = ((k - 1 - t : ℕ) : ℝ) := fun t ht ↦ by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hleft :
      ∑ t ∈ Finset.range a, (max t (k - 1 - t) : ℝ)⁻¹ ≤ ∑ u ∈ Finset.Ico a k, (u : ℝ)⁻¹ := by
    calc ∑ t ∈ Finset.range a, (max t (k - 1 - t) : ℝ)⁻¹
        = ∑ t ∈ Finset.range a, ((k - 1 - t : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun t ht ↦ by
            have ht' := Finset.mem_range.mp ht
            rw [hsub_cast t (by omega), max_eq_right (Nat.cast_le.mpr (by omega : t ≤ k - 1 - t))]
      _ = ∑ u ∈ Finset.Ico (k - a) k, (u : ℝ)⁻¹ :=
          Finset.sum_bij (fun t _ ↦ k - 1 - t)
            (fun t ht ↦ Finset.mem_Ico.mpr
              ⟨by have := Finset.mem_range.mp ht; omega,
               by have := Finset.mem_range.mp ht; omega⟩)
            (fun t1 ht1 t2 ht2 _ ↦ by
              have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; omega)
            (fun u hu ↦ by
              have := Finset.mem_Ico.mp hu
              exact ⟨k - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun _ _ ↦ rfl)
      _ ≤ ∑ u ∈ Finset.Ico a k, (u : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu ↦ Finset.mem_Ico.mpr
            ⟨by have := Finset.mem_Ico.mp hu; omega, (Finset.mem_Ico.mp hu).2⟩)
          (fun _ _ _ ↦ by positivity)
  have hright :
      ∑ t ∈ Finset.Ico a (k - 1), (max t (k - 1 - t) : ℝ)⁻¹ ≤
        ∑ u ∈ Finset.Ico a k, (u : ℝ)⁻¹ := by
    calc ∑ t ∈ Finset.Ico a (k - 1), (max t (k - 1 - t) : ℝ)⁻¹
        = ∑ t ∈ Finset.Ico a (k - 1), (t : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun t ht ↦ by
            have ht' := Finset.mem_Ico.mp ht
            rw [hsub_cast t (by omega), max_eq_left (Nat.cast_le.mpr (by omega : k - 1 - t ≤ t))]
      _ ≤ ∑ u ∈ Finset.Ico a k, (u : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu ↦ Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hu).1, by have := Finset.mem_Ico.mp hu; omega⟩)
          (fun _ _ _ ↦ by positivity)
  have hsplit : ∑ t ∈ Finset.range (k - 1), (max t (k - 1 - t) : ℝ)⁻¹ ≤
      2 * ∑ u ∈ Finset.Ico a k, (u : ℝ)⁻¹ := by
    rw [hsplit_range, Finset.sum_union hdisj]; linarith
  have hlog_step : ∀ u ∈ Finset.Ico (a + 1) k,
      (u : ℝ)⁻¹ ≤ Real.log (u : ℝ) - Real.log ((u - 1 : ℕ) : ℝ) := fun u hu ↦ by
    have hu' := Finset.mem_Ico.mp hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have hum1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hum1_pos hu_pos)
    rw [Real.log_div hum1_pos.ne' hu_pos.ne'] at hlog
    have hid : ((u - 1 : ℕ) : ℝ) / (u : ℝ) - 1 = -(u : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]; field_simp [hu_pos.ne']; ring
    linarith
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have htail_le : ∑ u ∈ Finset.Ico (a + 1) k, (u : ℝ)⁻¹ ≤ Real.log 2 := by
    calc ∑ u ∈ Finset.Ico (a + 1) k, (u : ℝ)⁻¹
        ≤ ∑ u ∈ Finset.Ico (a + 1) k, (Real.log (u : ℝ) - Real.log ((u - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hlog_step
      _ = ∑ j ∈ Finset.range (k - (a + 1)),
            (Real.log ((a + (j + 1) : ℕ) : ℝ) - Real.log ((a + j : ℕ) : ℝ)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show a + 1 + j - 1 = a + j by omega, show a + 1 + j = a + (j + 1) by omega]
      _ = Real.log (((k - 1 : ℕ) : ℝ) / (a : ℝ)) := by
          rw [Finset.sum_range_sub (fun j ↦ Real.log ((a + j : ℕ) : ℝ)) (k - (a + 1)),
            add_zero, show a + (k - (a + 1)) = k - 1 by omega,
            Real.log_div hkm1_pos.ne' ha_rpos.ne']
      _ ≤ Real.log 2 := by
          refine Real.log_le_log (div_pos hkm1_pos ha_rpos) ?_
          rw [div_le_iff₀ ha_rpos]; exact_mod_cast (by omega : k - 1 ≤ 2 * a)
  have hico_split : ∑ u ∈ Finset.Ico a k, (u : ℝ)⁻¹ =
      (a : ℝ)⁻¹ + ∑ u ∈ Finset.Ico (a + 1) k, (u : ℝ)⁻¹ :=
    Finset.sum_eq_sum_Ico_succ_bot ha_lt (fun u : ℕ ↦ (u : ℝ)⁻¹)
  have ha_inv_le : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha_pos)
  linarith [log_two_lt_three_fourths]

private theorem iterate_eq_finPrefix {T d k : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) (τ : ℕ → Fin T) {t : ℕ} (ht : t ≤ k) :
    iterate τ S t =
      iterate (fun j ↦ if h : j < k then (finPrefix k τ) ⟨j, h⟩ else ⟨0, hT⟩) S t := by
  induction t with
  | zero => rw [iterate_zero, iterate_zero]
  | succ t ih =>
    have htk : t < k := ht
    rw [iterate_succ, iterate_succ, ih (Nat.le_of_succ_le ht)]
    simp [htk, finPrefix_apply]

private theorem forgetting_eq_finPrefix {T d k : ℕ} (hT : 0 < T) (S : Fin T → RegressionTask d)
    (τ : ℕ → Fin T) :
    forgetting τ S k =
      forgetting (fun j ↦ if h : j < k then (finPrefix k τ) ⟨j, h⟩ else ⟨0, hT⟩) S k := by
  rw [forgetting_def, forgetting_def, iterate_eq_finPrefix hT S τ (le_refl k)]
  congr 1; exact Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht, finPrefix_apply]

private theorem expected_split_term_le {T d k : ℕ} (hT : 0 < T) (hk : 2 ≤ k)
    (S : Fin T → RegressionTask d) (t : Fin k) (ht : t.1 < k - 1) :
    ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, ‖resOp S (p t) p‖ ^ 2 ≤
      2 * (((d : ℝ) - avgRank S) / ((k - 1 : ℕ) : ℝ) +
        ((d : ℝ) - avgRank S) / (max t.1 ((k - 1) - t.1) : ℝ)) := by
  let k' : ℕ := k - 1
  have hk_eq : k' + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
  have hk'_ge : 1 ≤ k' := by omega
  let t' : Fin (k' + 1) := ⟨t.1, by omega⟩
  have hQ_norm :
      ∀ m : Fin T,
        ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj‖ ≤ 1 :=
    fun m ↦ by
      rw [(S m).id_sub_nullProj_eq_rowSpace_starProjection]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa using (S m).rowSpace.norm_starProjection_apply_le v
  have hsplit_op : ∀ p : Fin k → Fin T,
      ‖resOp S (p t) p‖ ^ 2 ≤
        2 * (‖resOp S (p t) (Fin.removeNth t' (p ∘ Fin.cast hk_eq))‖ ^ 2 +
          ‖resOp S (p t) (rightSuffix p t)‖ ^ 2 * ‖resOp S (p t) (leftPrefix p t)‖ ^ 2) :=
    fun p ↦ by
      let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (p t)).nullProj
      let L := randProdOp S (leftPrefix p t)
      let R := randProdOp S (rightSuffix p t)
      have hrem_eq : randProdOp S (Fin.removeNth t' (p ∘ Fin.cast hk_eq)) = R ∘L L := by
        have hrem := randProdOp_removeNth S (p ∘ Fin.cast hk_eq) t'
        have hL_eq : leftPrefix (p ∘ Fin.cast hk_eq) t' = leftPrefix p t :=
          funext fun i ↦ by rw [leftPrefix_apply, leftPrefix_apply]; rfl
        have hR_eq : randProdOp S (rightSuffix (p ∘ Fin.cast hk_eq) t') = R := by
          dsimp [R]; rw [randProdOp_def, randProdOp_def]
          refine prefixProd_congr _ _ (k - 1 - t.1) fun j hj ↦ ?_
          have hj'' : j < k' - t'.1 := by dsimp [k', t']; omega
          rw [dite_eq_left_of_eq_true (eq_true hj''), dite_eq_left_of_eq_true (eq_true hj),
            rightSuffix_apply, rightSuffix_apply]
          exact congrArg (fun m ↦ (S m).nullProj) <| congrArg p <| Fin.ext (by dsimp [t'])
        rw [hrem, hL_eq, hR_eq]
      have hP : (S (p t)).nullProj =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - Q := by
        dsimp [Q]; abel
      have hmid : (S (p t)).nullProj ∘L L = L - Q ∘L L := by
        rw [hP, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
      have halg : resOp S (p t) p = Q ∘L R ∘L L - (Q ∘L R) ∘L (Q ∘L L) := by
        rw [resOp_def, randProdOp_split_at S p t]
        change Q ∘L R ∘L ((S (p t)).nullProj ∘L L) = _
        rw [hmid, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub]
        simp only [ContinuousLinearMap.comp_assoc]
      have hrem_res :
          resOp S (p t) (Fin.removeNth t' (p ∘ Fin.cast hk_eq)) = Q ∘L R ∘L L := by
        rw [resOp_def, hrem_eq]
      have hR_res : resOp S (p t) (rightSuffix p t) = Q ∘L R := by rw [resOp_def]
      have hL_res : resOp S (p t) (leftPrefix p t) = Q ∘L L := by rw [resOp_def]
      have hnorm1 : ‖resOp S (p t) p‖ ≤
          ‖resOp S (p t) (Fin.removeNth t' (p ∘ Fin.cast hk_eq))‖ +
            ‖resOp S (p t) (rightSuffix p t)‖ * ‖resOp S (p t) (leftPrefix p t)‖ := by
        rw [halg, hrem_res, hR_res, hL_res]
        have hcomp : ‖(Q ∘L R) ∘L (Q ∘L L)‖ ≤ ‖Q ∘L R‖ * ‖Q ∘L L‖ :=
          ContinuousLinearMap.opNorm_comp_le (Q ∘L R) (Q ∘L L)
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hcomp)
      have h2ab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm1 2).trans ((h2ab _ _).trans_eq (by ring))
  have hterm1 :
      ((T ^ k : ℕ) : ℝ)⁻¹ *
        ∑ p : Fin k → Fin T, ‖resOp S (p t) (Fin.removeNth t' (p ∘ Fin.cast hk_eq))‖ ^ 2 ≤
        ((d : ℝ) - avgRank S) / (k' : ℝ) := by
    let e1 : (Fin k → Fin T) ≃ (Fin (k' + 1) → Fin T) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin T) (Fin.castOrderIso hk_eq.symm).toEquiv
    let e2 := (Fin.insertNthEquiv (fun _ : Fin (k' + 1) ↦ Fin T) t').symm
    have he1 := Fintype.sum_equiv e1
      (fun p ↦ ‖resOp S (p t) (Fin.removeNth t' (p ∘ Fin.cast hk_eq))‖ ^ 2)
      (fun p' ↦ ‖resOp S (p' t') (Fin.removeNth t' p')‖ ^ 2) fun _ ↦ rfl
    have he2 := Fintype.sum_equiv e2
      (fun p' ↦ ‖resOp S (p' t') (Fin.removeNth t' p')‖ ^ 2)
      (fun x : Fin T × (Fin k' → Fin T) ↦ ‖resOp S x.1 x.2‖ ^ 2) fun p' ↦ by
        rw [show e2 p' = (p' t', Fin.removeNth t' p') from Fin.insertNthEquiv_symm_apply _ _ _]
    rw [he1, he2, Fintype.sum_prod_type, Finset.sum_comm, ← hk_eq]
    exact expected_avg_resOp_norm_sq_le hT hk'_ge S
  have hterm2 :
      ((T ^ k : ℕ) : ℝ)⁻¹ *
        ∑ p : Fin k → Fin T,
          ‖resOp S (p t) (rightSuffix p t)‖ ^ 2 * ‖resOp S (p t) (leftPrefix p t)‖ ^ 2 ≤
        ((d : ℝ) - avgRank S) / (max t.1 (k' - t.1) : ℝ) := by
    let a : ℕ := t.1
    let b : ℕ := k' - t.1
    have hN : k = a + 1 + b := by omega
    have hb_eq : (b : ℝ) = (k' : ℝ) - t.1 := by dsimp [b]; rw [Nat.cast_sub (by omega)]
    have hprod_le_one : ∀ {M : ℕ} (m : Fin T) (q : Fin M → Fin T), ‖resOp S m q‖ ^ 2 ≤ 1 :=
      fun m q ↦ pow_le_one₀ (norm_nonneg _) <| by
        rw [resOp_def]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_of_le_one_left (norm_nonneg _) (hQ_norm m)).trans (norm_randProdOp_le_one S q)
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    rcases le_or_gt a b with hab | hba
    · have hb_ge : 1 ≤ b := by omega
      rw [← hb_eq, max_eq_right (Nat.cast_le.mpr hab)]
      calc ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, _
          ≤ ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, ‖resOp S (p t) (rightSuffix p t)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
              mul_le_of_le_one_right (sq_nonneg _) (hprod_le_one _ _)) (by positivity)
        _ = ((T ^ (b + 1) : ℕ) : ℝ)⁻¹ *
              ∑ r : Fin b → Fin T, ∑ m : Fin T, ‖resOp S m r‖ ^ 2 := by
            have hs := sum_finSplitThree_right hN (fun m r ↦ ‖resOp S m r‖ ^ 2)
            have hrew :
                ∑ p : Fin k → Fin T,
                    ‖resOp S (p ⟨a, by omega⟩) (fun j : Fin b ↦ p ⟨a + 1 + j.1, by omega⟩)‖ ^ 2 =
                  ∑ p : Fin k → Fin T, ‖resOp S (p t) (rightSuffix p t)‖ ^ 2 :=
              Finset.sum_congr rfl fun p _ ↦ by
                have hp_eq : p ⟨a, by omega⟩ = p t := congrArg p (Fin.ext rfl)
                have hr_eq : (fun j : Fin b ↦ p ⟨a + 1 + j.1, by omega⟩) = rightSuffix p t :=
                  funext fun j ↦ (rightSuffix_apply p t j).symm
                rw [hp_eq, hr_eq]
            rw [hrew] at hs
            rw [hs, hN]; push_cast; simp only [pow_add, pow_one]; field_simp [hT_ne]
        _ ≤ ((d : ℝ) - avgRank S) / (b : ℝ) := expected_avg_resOp_norm_sq_le hT hb_ge S
    · have ha_ge : 1 ≤ a := by omega
      rw [← hb_eq, max_eq_left (Nat.cast_le.mpr hba.le)]
      calc ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, _
          ≤ ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, ‖resOp S (p t) (leftPrefix p t)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
              mul_le_of_le_one_left (sq_nonneg _) (hprod_le_one _ _)) (by positivity)
        _ = ((T ^ (a + 1) : ℕ) : ℝ)⁻¹ *
              ∑ l : Fin a → Fin T, ∑ m : Fin T, ‖resOp S m l‖ ^ 2 := by
            have hs := sum_finSplitThree_left hN (fun m l ↦ ‖resOp S m l‖ ^ 2)
            have hrew :
                ∑ p : Fin k → Fin T,
                    ‖resOp S (p ⟨a, by omega⟩) (fun i : Fin a ↦ p ⟨i.1, by omega⟩)‖ ^ 2 =
                  ∑ p : Fin k → Fin T, ‖resOp S (p t) (leftPrefix p t)‖ ^ 2 :=
              Finset.sum_congr rfl fun p _ ↦ by
                have hp_eq : p ⟨a, by omega⟩ = p t := congrArg p (Fin.ext rfl)
                have hl_eq : (fun i : Fin a ↦ p ⟨i.1, by omega⟩) = leftPrefix p t :=
                  funext fun i ↦ (leftPrefix_apply p t i).symm
                rw [hp_eq, hl_eq]
            rw [hrew] at hs
            rw [hs, hN]; push_cast; simp only [pow_add, pow_one]; field_simp [hT_ne]
        _ ≤ ((d : ℝ) - avgRank S) / (a : ℝ) := expected_avg_resOp_norm_sq_le hT ha_ge S
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  dsimp only [k'] at hterm1 hterm2; rw [hk1] at hterm2
  calc ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, ‖resOp S (p t) p‖ ^ 2
      ≤ ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, 2 * _ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hsplit_op p) (by positivity)
    _ = 2 * (((T ^ k : ℕ) : ℝ)⁻¹ *
            ∑ p : Fin k → Fin T, ‖resOp S (p t) (Fin.removeNth t' (p ∘ Fin.cast hk_eq))‖ ^ 2 +
          ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T,
            ‖resOp S (p t) (rightSuffix p t)‖ ^ 2 * ‖resOp S (p t) (leftPrefix p t)‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ 2 * (((d : ℝ) - avgRank S) / ((k - 1 : ℕ) : ℝ) +
          ((d : ℝ) - avgRank S) / (max t.1 ((k - 1) - t.1) : ℝ)) := by gcongr

/-- Expected forgetting bound for any admissible collection (`05b_other_orderings.tex`,
`94_sec6.tex`): for `0 < T`, `1 ≤ k`, `S ∈ taskCollectionSet T d`,
`expectedForgetting S k ≤ 9 * (d - avgRank S) / k`. -/
theorem expectedForgetting_le {T d k : ℕ} (hT : 0 < T) (hk : 1 ≤ k)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    expectedForgetting S k ≤ 9 * ((d : ℝ) - avgRank S) / (k : ℝ) := by
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
  rcases hS with ⟨hB, hR⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [expectedForgetting_def]
    simp only [forgetting_one_of_isRealizable _ hR.isRealizable, integral_zero]
    have hle := avgRank_le_dim hT S; positivity
  · rw [isJointlyRealizable_iff] at hR; rcases hR with ⟨w_star, hw1, hw⟩
    let G : (Fin k → Fin T) → ℝ := fun p ↦ (k : ℝ)⁻¹ * ∑ t : Fin k, ‖resOp S (p t) p‖ ^ 2
    have hpoint : ∀ τ : ℕ → Fin T, forgetting τ S k ≤ G (finPrefix k τ) := fun τ ↦ by
      refine (forgetting_le_sum_id_sub_nullProj τ hB hw k).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_lt : t < k := Finset.mem_range.mp ht
      simp only [ht_lt, ↓reduceDIte, iterNullProj_eq_randProdOp]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hres_eq : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S (τ t)).nullProj)
          (randProdOp S (finPrefix k τ) w_star) =
          resOp S (finPrefix k τ ⟨t, ht_lt⟩) (finPrefix k τ) w_star := by
        rw [resOp_def, ContinuousLinearMap.comp_apply, finPrefix_apply]
      rw [hres_eq]
      exact ((resOp S (finPrefix k τ ⟨t, ht_lt⟩) (finPrefix k τ)).le_opNorm w_star).trans
        (mul_le_of_le_one_right (norm_nonneg _) hw1)
    have hint_for : Integrable (fun τ : ℕ → Fin T ↦ forgetting τ S k)
        (uniformTaskOrderingMeasure T) := by
      have hrew : (fun τ : ℕ → Fin T ↦ forgetting τ S k) =
          fun τ ↦ forgetting (fun j ↦ if h : j < k then (finPrefix k τ) ⟨j, h⟩ else ⟨0, hT⟩)
            S k := funext fun τ ↦ forgetting_eq_finPrefix hT S τ
      rw [hrew]; exact integrable_finPrefix hT k
        (fun p ↦ forgetting (fun j ↦ if h : j < k then p ⟨j, h⟩ else ⟨0, hT⟩) S k)
    have hmono : expectedForgetting S k ≤ ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, G p := by
      rw [expectedForgetting_def]
      exact (integral_mono hint_for (integrable_finPrefix hT k G) hpoint).trans_eq
        (integral_uniformTaskOrderingMeasure_finPrefix_eq_sum hT k G)
    have hterm_last : ∀ p : Fin k → Fin T,
        ‖resOp S (p ⟨k - 1, by omega⟩) p‖ ^ 2 = 0 := fun p ↦ by
      have hid_last : resOp S (p ⟨k - 1, by omega⟩) p = 0 := by
        have hsplit := randProdOp_split_at S p ⟨k - 1, by omega⟩
        have hr := randProdOp_eq_id S (rightSuffix p ⟨k - 1, by omega⟩) (by dsimp; omega)
        rw [resOp_def, hsplit, hr, ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
          (S _).nullProj_idem, sub_self, ContinuousLinearMap.zero_comp]
      rw [hid_last, norm_zero, sq, mul_zero]
    have hsum_G :
        ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, G p =
          (k : ℝ)⁻¹ * ∑ t : Fin k, ((T ^ k : ℕ) : ℝ)⁻¹ *
            ∑ p : Fin k → Fin T, ‖resOp S (p t) p‖ ^ 2 := by
      dsimp [G]; rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    have hsum_fin :
        ∑ t : Fin k, ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, ‖resOp S (p t) p‖ ^ 2 ≤
          ∑ s ∈ Finset.range (k - 1),
            2 * (((d : ℝ) - avgRank S) / ((k - 1 : ℕ) : ℝ) +
              ((d : ℝ) - avgRank S) / (max s (k - 1 - s) : ℝ)) := by
      rw [Finset.sum_fin_eq_sum_range]
      conv_lhs => arg 1; rw [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true (by omega : k - 1 < k)),
        Finset.sum_eq_zero (fun p _ ↦ hterm_last p), mul_zero, add_zero]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs' : s < k - 1 := Finset.mem_range.mp hs
      rw [dite_eq_left_of_eq_true (eq_true (by omega : s < k))]
      exact expected_split_term_le hT hk2 S ⟨s, by omega⟩ hs'
    have hcoeff :
        ∑ s ∈ Finset.range (k - 1),
            2 * (((d : ℝ) - avgRank S) / ((k - 1 : ℕ) : ℝ) +
              ((d : ℝ) - avgRank S) / (max s (k - 1 - s) : ℝ)) =
          ((d : ℝ) - avgRank S) *
            (2 * (1 + ∑ s ∈ Finset.range (k - 1), (max s (k - 1 - s) : ℝ)⁻¹)) := by
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp_rw [div_eq_mul_inv, ← mul_add, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_inv_cancel₀ hkm1_pos.ne']; ring
    have hharm := harmonic_split_bound hk2
    have hnn_diff : 0 ≤ (d : ℝ) - avgRank S := sub_nonneg.mpr (avgRank_le_dim hT S)
    calc expectedForgetting S k ≤ ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, G p := hmono
      _ = (k : ℝ)⁻¹ * ∑ t : Fin k, ((T ^ k : ℕ) : ℝ)⁻¹ *
            ∑ p : Fin k → Fin T, ‖resOp S (p t) p‖ ^ 2 := hsum_G
      _ ≤ (k : ℝ)⁻¹ * (((d : ℝ) - avgRank S) *
            (2 * (1 + ∑ s ∈ Finset.range (k - 1), (max s (k - 1 - s) : ℝ)⁻¹))) :=
          mul_le_mul_of_nonneg_left (hsum_fin.trans_eq hcoeff) (by positivity)
      _ ≤ (k : ℝ)⁻¹ * (((d : ℝ) - avgRank S) * 9) := by gcongr
      _ = 9 * ((d : ℝ) - avgRank S) / (k : ℝ) := by ring

/-- Theorem `thm:expected_forgetting` (`05b_other_orderings.tex:53–77`): worst-case expected
forgetting over all admissible `T`-task collections of average rank `r̄` is at most
`9 (d - r̄) / k`. -/
theorem sSup_expectedForgetting_le {T d k : ℕ} (hT : 0 < T) (hk : 1 ≤ k) {r_bar : ℝ}
    (hrd : r_bar ≤ d) :
    sSup {r : ℝ | ∃ S ∈ taskCollectionSet T d, avgRank S = r_bar ∧
        r = expectedForgetting S k} ≤
      9 * ((d : ℝ) - r_bar) / (k : ℝ) := by
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨S, hS, havg, rfl⟩
    rw [← havg]
    exact expectedForgetting_le hT hk hS
  · have h1 : 0 ≤ (d : ℝ) - r_bar := sub_nonneg.mpr hrd
    positivity

end ExpectedForgettingBound

/-! ### Rank-one SGD remark (`05b_other_orderings.tex:133–139`) -/

section RankOneSGD

private theorem singleSample_opMap_eq_inner {d : ℕ} (task : RegressionTask d)
    (hn : task.numSamples = 1) (u : EuclideanSpace ℝ (Fin d)) :
    task.opMap u ⟨0, hn ▸ Nat.zero_lt_one⟩ =
      ⟪WithLp.toLp 2 (fun j : Fin d ↦ task.designMatrix ⟨0, hn ▸ Nat.zero_lt_one⟩ j), u⟫_ℝ := by
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ task.designMatrix ⟨0, hn ▸ Nat.zero_lt_one⟩ j)
  rw [RegressionTask.opMap_apply]
  change ((Matrix.toLpLin 2 2 task.designMatrix) u) ⟨0, hn ▸ Nat.zero_lt_one⟩ = ⟪x, u⟫_ℝ
  rw [Matrix.toLpLin_apply, PiLp.inner_apply]
  change (task.designMatrix.mulVec u.ofLp) ⟨0, hn ▸ Nat.zero_lt_one⟩ = _
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [x, mul_comm]

/-- Rank-one / single-sample SGD remark (`05b_other_orderings.tex:133–139`): when every task has
a single sample (`(S m).numSamples = 1`), `fitStep` reduces to an SGD step with step size
`‖x‖⁻²`, `avgRank S ≤ 1`, and `expectedForgetting S k ≤ 9 d / k`. -/
theorem expectedForgetting_le_of_numSamples_eq_one {T d k : ℕ} (hT : 0 < T) (hk : 1 ≤ k)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d)
    (hn : ∀ m : Fin T, (S m).numSamples = 1) :
    (∀ m : Fin T,
      let x : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun j : Fin d ↦ (S m).designMatrix ⟨0, (hn m) ▸ Nat.zero_lt_one⟩ j)
      x ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin d),
        fitStep (S m) w =
          w + (((S m).labels ⟨0, (hn m) ▸ Nat.zero_lt_one⟩ - ⟪x, w⟫_ℝ) / ‖x‖ ^ 2) • x) ∧
      avgRank S ≤ 1 ∧
      expectedForgetting S k ≤ 9 * (d : ℝ) / (k : ℝ) := by
  refine ⟨fun m ↦ ?_, ?_, ?_⟩
  · dsimp only; intro hx0 w
    exact fitStep_singleSample_eq (S m) (hn m) (singleSample_opMap_eq_inner (S m) (hn m)) hx0 w
  · have hrank_le : ∀ m : Fin T, (S m).rank ≤ 1 := fun m ↦ by
      rw [RegressionTask.rank_eq_finrank_range_opMap]
      calc Module.finrank ℝ (S m).opMap.range
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (S m).numSamples)) := Submodule.finrank_le _
        _ = (S m).numSamples := finrank_euclideanSpace_fin
        _ = 1 := hn m
    have hsum : ∑ m : Fin T, ((S m).rank : ℝ) ≤ (T : ℝ) :=
      (Finset.sum_le_sum fun m _ ↦
        (by exact_mod_cast hrank_le m : ((S m).rank : ℝ) ≤ 1)).trans_eq (by simp)
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    calc avgRank S = (T : ℝ)⁻¹ * ∑ m : Fin T, ((S m).rank : ℝ) := avgRank_def S
      _ ≤ (T : ℝ)⁻¹ * (T : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hT_ne
  · have h1 := expectedForgetting_le hT hk hS
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
    have hnn := avgRank_nonneg S
    exact h1.trans (by gcongr; linarith)

end RankOneSGD

/-! ### Average iterate bounds (`rmrk:average_iterate`, Appendix E `95_average_iterate.tex`) -/

section AverageIterateBounds

private theorem avg_vec_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hn : (n : ℝ) ≠ 0) (f : ℕ → E) (w : E) :
    (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, f j - w =
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (f j - w) := by
  have hw : w = (n : ℝ)⁻¹ • ∑ _ ∈ Finset.range n, w := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  conv_lhs => rhs; rw [hw]
  rw [← smul_sub, ← Finset.sum_sub_distrib]

private theorem loss_avg_neg_le {d N : ℕ} (hN : 0 < N) {task : RegressionTask d}
    (hB : ‖task.designMatrix‖ ≤ 1) {w w_star : EuclideanSpace ℝ (Fin d)}
    (hw : task.opMap w_star = task.labels) {v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdiff : w - w_star = (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, -(v j)) :
    task.loss w ≤
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) (v j)‖ ^ 2 := by
  let Q := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [loss_eq_norm_opMap_sub hw]
  refine (norm_opMap_apply_sq_le_id_sub_nullProj hB _).trans ?_
  change ‖Q (w - w_star)‖ ^ 2 ≤ _
  rw [hdiff, map_smul, map_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  have hneg : ∑ j ∈ Finset.range N, Q (-(v j)) = -(∑ j ∈ Finset.range N, Q (v j)) := by
    simp_rw [map_neg, Finset.sum_neg_distrib]
  rw [hneg, norm_neg]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (𝕜 := ℝ) (Finset.range N) (fun j ↦ Q (v j))
  rw [Finset.card_range] at hcs
  calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range N, Q (v j)‖ ^ 2
      ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ j ∈ Finset.range N, ‖Q (v j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖Q (v j)‖ ^ 2 := by
        rw [← mul_assoc]; congr 1; field_simp [hN_pos.ne']

private theorem norm_id_sub_nullProj_apply_sq {d : ℕ} (task : RegressionTask d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - task.nullProj) u‖ ^ 2 =
      ‖u‖ ^ 2 - ‖task.nullProj u‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  change ‖(ContinuousLinearMap.id ℝ E - task.nullProj) u‖ ^ 2 = _
  rw [task.nullProj_eq_starProjection]
  have hsplit : task.nullSpace.starProjection u +
      (ContinuousLinearMap.id ℝ E - task.nullSpace.starProjection) u = u := by simp
  have horth : ⟪task.nullSpace.starProjection u,
      (ContinuousLinearMap.id ℝ E - task.nullSpace.starProjection) u⟫_ℝ = 0 := by
    rw [← Submodule.starProjection_orthogonal (U := task.nullSpace)]
    exact (Submodule.mem_orthogonal task.nullSpace _).mp
      (Submodule.starProjection_apply_mem task.nullSpaceᗮ u) _
      (Submodule.starProjection_apply_mem task.nullSpace u)
  have hnorm : ‖u‖ ^ 2 = ‖task.nullSpace.starProjection u‖ ^ 2 +
      ‖(ContinuousLinearMap.id ℝ E - task.nullSpace.starProjection) u‖ ^ 2 := by
    conv_lhs => rw [← hsplit, norm_add_sq_real, horth]
    ring
  linarith

/-- Cyclic average-iterate loss bound (`95_average_iterate.tex:12–105`): for `0 < T`, `1 ≤ n`, and
`S ∈ taskCollectionSet T d`,
`collectionLoss S (cycleAverageIterate hT S n) ≤ (T - 1) / (2 n) ≤ T² / (2 (n * T))`. -/
theorem collectionLoss_cycleAverageIterate_le {T d n : ℕ} (hT : 0 < T) (hn : 1 ≤ n)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    collectionLoss S (cycleAverageIterate hT S n) ≤ ((T : ℝ) - 1) / (2 * (n : ℝ)) ∧
      collectionLoss S (cycleAverageIterate hT S n) ≤ (T : ℝ) ^ 2 / (2 * ((n * T : ℕ) : ℝ)) := by
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
  rcases hS with ⟨hB, hR⟩
  rw [hasBoundedData_iff] at hB
  rw [isJointlyRealizable_iff] at hR
  rcases hR with ⟨w_star, hw1, hw⟩
  let τ := cyclicOrdering T hT
  let M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := iterNullProj τ S T
  have hper : ∀ t, (S (τ (t + T))).nullProj = (S (τ t)).nullProj := fun t ↦ by
    dsimp [τ]; rw [show t + T = t + 1 * T by ring, cyclicOrdering_add_mul_right]
  have hM_pow : ∀ j : ℕ, iterNullProj τ S (j * T) = M ^ j := fun j ↦ by
    simp only [iterNullProj_def, M]; exact prefixProd_cyclic_mul (fun t ↦ (S (τ t)).nullProj) hper j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hdiff :
      cycleAverageIterate hT S n - w_star =
        (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, -((M ^ (j + 1)) w_star) := by
    rw [cycleAverageIterate_def, avg_vec_sub hn_pos.ne']
    exact congrArg ((n : ℝ)⁻¹ • ·) <| Finset.sum_congr rfl fun j _ ↦ by
      rw [iterate_sub_eq_neg_iterNullProj τ hw ((j + 1) * T), hM_pow (j + 1)]
  have hlast_loss :
      (S ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩).loss (cycleAverageIterate hT S n) = 0 := by
    let m_last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
    have hm_op : ∀ v : EuclideanSpace ℝ (Fin d), (S m_last).opMap (M v) = 0 := fun v ↦ by
      have hM_split : M = (S m_last).nullProj ∘L iterNullProj τ S (T - 1) := by
        dsimp [M, τ]; conv_lhs => arg 3; rw [show T = (T - 1) + 1 by omega]
        rw [iterNullProj_succ, cyclicOrdering_of_lt hT (Nat.sub_lt hT Nat.zero_lt_one)]
      rw [hM_split, ContinuousLinearMap.comp_apply, (S m_last).opMap_nullProj_apply]
    rw [loss_eq_norm_opMap_sub (hw m_last), hdiff, map_smul, map_sum]
    have hsum0 : ∑ j ∈ Finset.range n, (S m_last).opMap (-((M ^ (j + 1)) w_star)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [map_neg, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          hm_op, neg_zero]
    rw [hsum0, smul_zero, norm_zero, sq, mul_zero]
  have hm_loss : ∀ m : Fin T,
      (S m).loss (cycleAverageIterate hT S n) ≤ ((m : ℕ) + 1 : ℝ) / (n : ℝ) := fun m ↦ by
    have hloss := loss_avg_neg_le hn (hB m) (hw m) hdiff
    let K : Fin T → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦ (S i).nullSpace
    have hM_K : M = prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T := by
      dsimp [M]; rw [iterNullProj_def]
      exact prefixProd_congr _ _ T fun t _ ↦ by rw [(S _).nullProj_eq_starProjection]
    have hterm_le : ∀ j : ℕ,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
            ((M ^ (j + 1)) w_star)‖ ^ 2 ≤
          ((m : ℕ) + 1 : ℝ) * (‖(M ^ (j + 1)) w_star‖ ^ 2 - ‖(M ^ (j + 2)) w_star‖ ^ 2) :=
      fun j ↦ by
        have h10a := norm_id_sub_proj_apply_sq_le K m ((M ^ (j + 1)) w_star)
        have hMm : prefixProd (fun t ↦ (K (cyclicOrdering T m.pos t)).starProjection) T
            ((M ^ (j + 1)) w_star) = (M ^ (j + 2)) w_star := by
          rw [← hM_K, pow_succ' M (j + 1), ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply]
        rw [hMm, ← (S m).nullProj_eq_starProjection] at h10a; exact h10a
    have hsum_tele :
        ∑ j ∈ Finset.range n,
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
              ((M ^ (j + 1)) w_star)‖ ^ 2 ≤ ((m : ℕ) + 1 : ℝ) := by
      calc ∑ j ∈ Finset.range n, _
          ≤ ∑ j ∈ Finset.range n,
              ((m : ℕ) + 1 : ℝ) * (‖(M ^ (j + 1)) w_star‖ ^ 2 - ‖(M ^ (j + 2)) w_star‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = ((m : ℕ) + 1 : ℝ) * (‖(M ^ 1) w_star‖ ^ 2 - ‖(M ^ (n + 1)) w_star‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ ‖(M ^ (j + 1)) w_star‖ ^ 2) n,
              zero_add]
        _ ≤ ((m : ℕ) + 1 : ℝ) := by
            have hM1 : ‖(M ^ 1) w_star‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) <| by
              rw [pow_one]; exact (norm_iterNullProj_apply_le τ S T w_star).trans hw1
            nlinarith [sq_nonneg ‖(M ^ (n + 1)) w_star‖,
              (show (0 : ℝ) ≤ (m : ℕ) + 1 by positivity)]
    exact hloss.trans <|
      (mul_le_mul_of_nonneg_left hsum_tele (by positivity)).trans_eq (div_eq_inv_mul _ _).symm
  have hsum_all :
      ∑ m : Fin T, (S m).loss (cycleAverageIterate hT S n) ≤
        ((T : ℝ) - 1) * (T : ℝ) / (2 * (n : ℝ)) := by
    have hsplit_sum :
        ∑ m : Fin T, (S m).loss (cycleAverageIterate hT S n) =
          ∑ j ∈ Finset.range (T - 1),
            if hj : j < T then (S ⟨j, hj⟩).loss (cycleAverageIterate hT S n) else 0 := by
      rw [Finset.sum_fin_eq_sum_range]
      conv_lhs => arg 1; rw [show T = (T - 1) + 1 by omega]
      rw [Finset.sum_range_succ,
        dite_eq_left_of_eq_true (eq_true (Nat.sub_lt hT Nat.zero_lt_one)), hlast_loss, add_zero]
    have htri : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((j : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) / 2 :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc ∑ m : Fin T, (S m).loss (cycleAverageIterate hT S n)
        = ∑ j ∈ Finset.range (T - 1),
            if hj : j < T then (S ⟨j, hj⟩).loss (cycleAverageIterate hT S n) else 0 := hsplit_sum
      _ ≤ ∑ j ∈ Finset.range (T - 1), ((j : ℝ) + 1) / (n : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj' : j < T := by have := Finset.mem_range.mp hj; omega
          rw [dite_eq_left_of_eq_true (eq_true hj')]; exact hm_loss ⟨j, hj'⟩
      _ = ((T : ℝ) - 1) * (T : ℝ) / (2 * (n : ℝ)) := by
          rw [← Finset.sum_div, htri (T - 1), Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]; ring
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hbound1 :
      collectionLoss S (cycleAverageIterate hT S n) ≤ ((T : ℝ) - 1) / (2 * (n : ℝ)) := by
    rw [collectionLoss_def]
    calc (T : ℝ)⁻¹ * ∑ m : Fin T, (S m).loss (cycleAverageIterate hT S n)
        ≤ (T : ℝ)⁻¹ * (((T : ℝ) - 1) * (T : ℝ) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
      _ = ((T : ℝ) - 1) / (2 * (n : ℝ)) := by field_simp [hT_pos.ne', hn_pos.ne']
  have hbound2 :
      collectionLoss S (cycleAverageIterate hT S n) ≤ (T : ℝ) ^ 2 / (2 * ((n * T : ℕ) : ℝ)) := by
    refine hbound1.trans ?_
    have heq : (T : ℝ) ^ 2 / (2 * ((n * T : ℕ) : ℝ)) = (T : ℝ) / (2 * (n : ℝ)) := by
      push_cast; field_simp [hT_pos.ne', hn_pos.ne']
    rw [heq]; gcongr; linarith
  exact ⟨hbound1, hbound2⟩

private noncomputable def subProdOp {T d k : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin k → Fin T) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  prefixProd (fun s ↦ if h : s < k then (S (p ⟨s, h⟩)).nullProj else 0) t

private theorem subProdOp_eq_iterNullProj {T d k : ℕ} (S : Fin T → RegressionTask d)
    (τ : ℕ → Fin T) {t : ℕ} (ht : t ≤ k) :
    subProdOp S (finPrefix k τ) t = iterNullProj τ S t := by
  rw [subProdOp, iterNullProj_def]
  exact prefixProd_congr _ _ t fun s hs ↦ by simp [lt_of_lt_of_le hs ht, finPrefix_apply]

private theorem subProdOp_eq_randProdOp {T d k t : ℕ} (S : Fin T → RegressionTask d)
    (p : Fin k → Fin T) (ht : t ≤ k) :
    subProdOp S p t = randProdOp S (fun i : Fin t ↦ p ⟨i.1, lt_of_lt_of_le i.isLt ht⟩) := by
  rw [subProdOp, randProdOp_def]
  exact prefixProd_congr _ _ t fun s hs ↦ by simp [hs, lt_of_lt_of_le hs ht]

private theorem averageIterate_eq_finPrefix {T d k : ℕ} (hT : 0 < T)
    (S : Fin T → RegressionTask d) (τ : ℕ → Fin T) :
    averageIterate τ S k =
      averageIterate (fun j ↦ if h : j < k then (finPrefix k τ) ⟨j, h⟩ else ⟨0, hT⟩) S k := by
  rw [averageIterate_def, averageIterate_def]
  exact congrArg ((k : ℝ)⁻¹ • ·) <| Finset.sum_congr rfl fun t ht ↦
    iterate_eq_finPrefix hT S τ (Finset.mem_range.mp ht)

/-- Random average-iterate expected loss bound (`95_average_iterate.tex:110–222`): for `0 < T`,
`1 ≤ k`, and `S ∈ taskCollectionSet T d`,
`∫ τ, collectionLoss S (averageIterate τ S k) ∂(uniformTaskOrderingMeasure T) ≤ k⁻¹`. -/
theorem expected_collectionLoss_averageIterate_le {T d k : ℕ} (hT : 0 < T) (hk : 1 ≤ k)
    {S : Fin T → RegressionTask d} (hS : S ∈ taskCollectionSet T d) :
    ∫ τ : ℕ → Fin T, collectionLoss S (averageIterate τ S k) ∂(uniformTaskOrderingMeasure T) ≤
      (k : ℝ)⁻¹ := by
  rw [mem_taskCollectionSet_iff, isAdmissibleCollection_iff] at hS
  rcases hS with ⟨hB, hR⟩
  rw [hasBoundedData_iff] at hB
  rw [isJointlyRealizable_iff] at hR
  rcases hR with ⟨w_star, hw1, hw⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  let G : (Fin k → Fin T) → ℝ := fun p ↦
    (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, (T : ℝ)⁻¹ * ∑ m : Fin T,
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
        (subProdOp S p (t + 1) w_star)‖ ^ 2
  have hpoint : ∀ τ : ℕ → Fin T,
      collectionLoss S (averageIterate τ S k) ≤ G (finPrefix k τ) := fun τ ↦ by
    have hdiff : averageIterate τ S k - w_star =
        (k : ℝ)⁻¹ • ∑ t ∈ Finset.range k, -(iterNullProj τ S (t + 1) w_star) := by
      rw [averageIterate_def, avg_vec_sub hk_pos.ne']
      exact congrArg ((k : ℝ)⁻¹ • ·) <| Finset.sum_congr rfl fun t _ ↦
        iterate_sub_eq_neg_iterNullProj τ hw (t + 1)
    have hm_le : ∀ m : Fin T,
        (S m).loss (averageIterate τ S k) ≤
          (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k,
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
              (subProdOp S (finPrefix k τ) (t + 1) w_star)‖ ^ 2 := fun m ↦
      (loss_avg_neg_le hk (hB m) (hw m) hdiff).trans_eq <| congrArg ((k : ℝ)⁻¹ * ·) <|
        Finset.sum_congr rfl fun t ht ↦ by
          rw [subProdOp_eq_iterNullProj S τ (Finset.mem_range.mp ht)]
    rw [collectionLoss_def]
    calc (T : ℝ)⁻¹ * ∑ m : Fin T, (S m).loss (averageIterate τ S k)
        ≤ (T : ℝ)⁻¹ * ∑ m : Fin T, (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hm_le m) (by positivity)
      _ = G (finPrefix k τ) := by
          dsimp [G]; simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  have hint_loss :
      Integrable (fun τ : ℕ → Fin T ↦ collectionLoss S (averageIterate τ S k))
        (uniformTaskOrderingMeasure T) := by
    have hrew : (fun τ : ℕ → Fin T ↦ collectionLoss S (averageIterate τ S k)) =
        fun τ ↦ collectionLoss S (averageIterate
          (fun j ↦ if h : j < k then (finPrefix k τ) ⟨j, h⟩ else ⟨0, hT⟩) S k) :=
      funext fun τ ↦ by rw [averageIterate_eq_finPrefix hT S τ]
    rw [hrew]; exact integrable_finPrefix hT k (fun p ↦ collectionLoss S
      (averageIterate (fun j ↦ if h : j < k then p ⟨j, h⟩ else ⟨0, hT⟩) S k))
  let H : ℕ → ℝ := fun N ↦
    ((T ^ N : ℕ) : ℝ)⁻¹ * ∑ q : Fin N → Fin T, ‖randProdOp S q w_star‖ ^ 2
  have hterm_eq : ∀ t ∈ Finset.range k,
      ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, (T : ℝ)⁻¹ * ∑ m : Fin T,
          ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
            (subProdOp S p (t + 1) w_star)‖ ^ 2 =
        H (t + 1) - H (t + 2) := fun t ht ↦ by
    have ht_le : t + 1 ≤ k := Finset.mem_range.mp ht
    let a : ℕ := t + 1
    let b : ℕ := k - (t + 1)
    have hk_eq : k = a + b := by omega
    have ha_le : a ≤ k := ht_le
    have hsum1 :
        ∑ p : Fin k → Fin T, ∑ _ : Fin T, ‖subProdOp S p a w_star‖ ^ 2 =
          (T : ℝ) * ((T ^ b : ℕ) : ℝ) * ∑ q : Fin a → Fin T, ‖randProdOp S q w_star‖ ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, subProdOp_eq_randProdOp S _ ha_le]
      rw [sum_finSplitTwo_fst hk_eq (fun q ↦ ‖randProdOp S q w_star‖ ^ 2)]; ring
    have hsum2 :
        ∑ p : Fin k → Fin T, ∑ m : Fin T, ‖(S m).nullProj (subProdOp S p a w_star)‖ ^ 2 =
          ((T ^ b : ℕ) : ℝ) * ∑ q' : Fin (a + 1) → Fin T, ‖randProdOp S q' w_star‖ ^ 2 := by
      rw [Finset.sum_comm]
      have h1 : ∀ m : Fin T,
          ∑ p : Fin k → Fin T, ‖(S m).nullProj (subProdOp S p a w_star)‖ ^ 2 =
            ((T ^ b : ℕ) : ℝ) * ∑ q : Fin a → Fin T,
              ‖randProdOp S (Fin.snoc (α := fun _ ↦ Fin T) q m) w_star‖ ^ 2 := fun m ↦ by
        simp_rw [subProdOp_eq_randProdOp S _ ha_le]
        rw [sum_finSplitTwo_fst hk_eq (fun q ↦ ‖(S m).nullProj (randProdOp S q w_star)‖ ^ 2)]
        congr 1; exact Finset.sum_congr rfl fun q _ ↦ by
          rw [randProdOp_snoc, ContinuousLinearMap.comp_apply]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← sum_finSnocEquiv (fun q' ↦ ‖randProdOp S q' w_star‖ ^ 2)]
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    have hsplit_sum :
        ∑ p : Fin k → Fin T, (T : ℝ)⁻¹ * ∑ m : Fin T,
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
              (subProdOp S p a w_star)‖ ^ 2 =
          (T : ℝ)⁻¹ * ((∑ p : Fin k → Fin T, ∑ _ : Fin T, ‖subProdOp S p a w_star‖ ^ 2) -
            (∑ p : Fin k → Fin T, ∑ m : Fin T,
              ‖(S m).nullProj (subProdOp S p a w_star)‖ ^ 2)) := by
      rw [← Finset.mul_sum]; refine congrArg ((T : ℝ)⁻¹ * ·) ?_
      simp_rw [norm_id_sub_nullProj_apply_sq, Finset.sum_sub_distrib]
    change ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, (T : ℝ)⁻¹ * ∑ m : Fin T,
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (S m).nullProj)
          (subProdOp S p a w_star)‖ ^ 2 = H a - H (a + 1)
    have hpow_k : ((T ^ k : ℕ) : ℝ) = (T : ℝ) ^ a * (T : ℝ) ^ b := by
      rw [hk_eq, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hpow_a1 : ((T ^ (a + 1) : ℕ) : ℝ) = (T : ℝ) ^ a * (T : ℝ) := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_pow]
    have hpow_a : ((T ^ a : ℕ) : ℝ) = (T : ℝ) ^ a := Nat.cast_pow _ _
    have hpow_b : ((T ^ b : ℕ) : ℝ) = (T : ℝ) ^ b := Nat.cast_pow _ _
    rw [hsplit_sum, hsum1, hsum2]; dsimp [H]
    rw [hpow_k, hpow_a1, hpow_a, hpow_b]; field_simp [hT_ne]
  have hH1 : H 1 ≤ 1 := by
    dsimp [H]; rw [pow_one]
    have hsum_le : ∑ q : Fin 1 → Fin T, ‖randProdOp S q w_star‖ ^ 2 ≤ (T : ℝ) :=
      (Finset.sum_le_sum fun q _ ↦ pow_le_one₀ (norm_nonneg _)
        (((randProdOp S q).le_opNorm w_star).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (norm_randProdOp_le_one S q)).trans
            hw1))).trans_eq (by simp)
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    calc (T : ℝ)⁻¹ * ∑ q : Fin 1 → Fin T, ‖randProdOp S q w_star‖ ^ 2
        ≤ (T : ℝ)⁻¹ * (T : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hT_ne
  have hHk_nn : 0 ≤ H (k + 1) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ∫ τ : ℕ → Fin T, collectionLoss S (averageIterate τ S k) ∂(uniformTaskOrderingMeasure T)
      ≤ ∫ τ : ℕ → Fin T, G (finPrefix k τ) ∂(uniformTaskOrderingMeasure T) :=
        integral_mono hint_loss (integrable_finPrefix hT k G) hpoint
    _ = ((T ^ k : ℕ) : ℝ)⁻¹ * ∑ p : Fin k → Fin T, G p :=
        integral_uniformTaskOrderingMeasure_finPrefix_eq_sum hT k G
    _ = (k : ℝ)⁻¹ * ∑ t ∈ Finset.range k, (H (t + 1) - H (t + 2)) := by
        dsimp [G]; rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
        exact congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl hterm_eq)
    _ = (k : ℝ)⁻¹ * (H 1 - H (k + 1)) := by
        rw [Finset.sum_range_sub' (fun t ↦ H (t + 1)) k, zero_add]
    _ ≤ (k : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (k : ℝ)⁻¹ := mul_one _

end AverageIterateBounds

/-! ### Non-vacuity witness (`d = 2`, `T = 3`) -/

section NonVacuity

private theorem starProjection_span_singleton_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) (x : E) :
    (ℝ ∙ u).starProjection x = (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
  have hmem : (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u ∈ ℝ ∙ u :=
    Submodule.mem_span_singleton.mpr ⟨⟪u, x⟫_ℝ / ‖u‖ ^ 2, rfl⟩
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have horth : x - (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, real_inner_comm x u, sub_self]
  have hadd := congrArg (ℝ ∙ u).starProjection (sub_add_cancel x ((⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u))
  rw [map_add, (Submodule.starProjection_apply_eq_zero_iff (ℝ ∙ u)).mpr horth, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hmem] at hadd
  exact hadd.symm

/-- Concrete non-vacuity witness for random and average-iterate bounds: an admissible collection of
`T = 3` rank-1 tasks in ambient dimension `d = 2` with `0 < avgRank S < 2`, strictly positive
`expectedForgetting S 2`, and all upper bounds active. -/
theorem exists_admissibleCollection_nontrivial_average :
    ∃ S ∈ taskCollectionSet 3 2,
      0 < avgRank S ∧ avgRank S < 2 ∧ 0 < expectedForgetting S 2 ∧
        (∀ k : ℕ, 1 ≤ k → expectedForgetting S k ≤ 9 * ((2 : ℝ) - avgRank S) / (k : ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          collectionLoss S (cycleAverageIterate (by decide : 0 < 3) S n) ≤
            ((3 : ℝ) - 1) / (2 * (n : ℝ))) ∧
        (∀ k : ℕ, 1 ≤ k →
          ∫ τ : ℕ → Fin 3, collectionLoss S (averageIterate τ S k)
              ∂(uniformTaskOrderingMeasure 3) ≤ (k : ℝ)⁻¹) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let v₂ : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := horth.2 (by decide : (1 : Fin 2) ≠ 0)
  have hv₂_sq : ‖v₂‖ ^ 2 = 2 := by
    dsimp [v₂]; rw [norm_add_sq_real, he₀_norm, he₁_norm, he₀₁]; norm_num
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁_norm
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hv₂_sq; norm_num at hv₂_sq
  let K : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))
    | 0 => ℝ ∙ e₀
    | 1 => ℝ ∙ e₁
    | 2 => ℝ ∙ v₂
  let S : Fin 3 → RegressionTask 2 := fun m ↦ regressionTask_of_submodule (K m) e₀
  have hS_mem : S ∈ taskCollectionSet 3 2 :=
    regressionTask_of_submodule_mem_taskCollectionSet K he₀_norm.le
  have hrank : ∀ m : Fin 3, (S m).rank = 1 := fun m ↦ by
    have hfin : Module.finrank ℝ (K m) = 1 := by
      fin_cases m
      · exact finrank_span_singleton he₀_ne
      · exact finrank_span_singleton he₁_ne
      · exact finrank_span_singleton hv₂_ne
    dsimp [S]; rw [regressionTask_of_submodule_rank, hfin]
  have havg : avgRank S = 1 := by
    rw [avgRank_def, Fin.sum_univ_three, hrank 0, hrank 1, hrank 2]; norm_num
  have hpos_for : 0 < expectedForgetting S 2 := by
    let g : (Fin 2 → Fin 3) → ℝ := fun p ↦
      forgetting (fun j ↦ if h : j < 2 then p ⟨j, h⟩ else 0) S 2
    have hrew : (fun τ : ℕ → Fin 3 ↦ forgetting τ S 2) = fun τ ↦ g (finPrefix 2 τ) :=
      funext fun τ ↦ forgetting_eq_finPrefix (by decide : 0 < 3) S τ
    have hint : expectedForgetting S 2 = ((3 ^ 2 : ℕ) : ℝ)⁻¹ * ∑ p : Fin 2 → Fin 3, g p := by
      rw [expectedForgetting_def, hrew]
      exact integral_uniformTaskOrderingMeasure_finPrefix_eq_sum (by decide : 0 < 3) 2 g
    let p₀ : Fin 2 → Fin 3 := ![2, 0]
    have hK0 : ∀ x, (K 0).starProjection x = ⟪e₀, x⟫_ℝ • e₀ := fun x ↦ by
      change (ℝ ∙ e₀).starProjection x = _
      rw [starProjection_span_singleton_apply he₀_ne, he₀_norm, one_pow, div_one]
    have hK2 : ∀ x, (K 2).starProjection x = (⟪v₂, x⟫_ℝ / 2) • v₂ := fun x ↦ by
      change (ℝ ∙ v₂).starProjection x = _
      rw [starProjection_span_singleton_apply hv₂_ne, hv₂_sq]
    have hterm0 : (S 2).loss (iterate (fun j ↦ if h : j < 2 then p₀ ⟨j, h⟩ else 0) S 2) =
        1 / 8 := by
      let τ₀ : ℕ → Fin 3 := fun j ↦ if h : j < 2 then p₀ ⟨j, h⟩ else 0
      have hw : ∀ m : Fin 3, (S m).opMap e₀ = (S m).labels :=
        fun m ↦ regressionTask_of_submodule_opMap_self (K m) e₀
      rw [loss_eq_norm_opMap_sub (hw 2), iterate_sub_eq_neg_iterNullProj τ₀ hw 2, map_neg, norm_neg]
      have hiter2 : iterNullProj τ₀ S 2 e₀ = (1 / 2 : ℝ) • e₀ := by
        rw [iterNullProj_succ, ContinuousLinearMap.comp_apply, iterNullProj_succ,
          ContinuousLinearMap.comp_apply, iterNullProj_zero, ContinuousLinearMap.id_apply]
        have hτ0 : τ₀ 0 = 2 := rfl
        have hτ1 : τ₀ 1 = 0 := rfl
        rw [hτ0, hτ1]; dsimp [S]
        rw [regressionTask_of_submodule_nullProj, regressionTask_of_submodule_nullProj, hK2, hK0]
        have hv2e0 : ⟪v₂, e₀⟫_ℝ = 1 := by
          dsimp [v₂]; rw [inner_add_left, real_inner_self_eq_norm_sq, he₀_norm, he₁₀]; norm_num
        have he0v2 : ⟪e₀, v₂⟫_ℝ = 1 := by
          dsimp [v₂]; rw [inner_add_right, real_inner_self_eq_norm_sq, he₀_norm, he₀₁]; norm_num
        rw [hv2e0, real_inner_smul_right, he0v2]; norm_num
      dsimp [S]
      rw [hiter2, regressionTask_of_submodule_norm_opMap_apply_sq, sub_apply,
        ContinuousLinearMap.id_apply, hK2]
      have he0_sub : (1 / 2 : ℝ) • e₀ - ((⟪v₂, (1 / 2 : ℝ) • e₀⟫_ℝ / 2) • v₂) =
          (1 / 4 : ℝ) • e₀ - (1 / 4 : ℝ) • e₁ := by
        have hv2e0 : ⟪v₂, (1 / 2 : ℝ) • e₀⟫_ℝ = 1 / 2 := by
          dsimp [v₂]
          rw [real_inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq, he₀_norm, he₁₀]
          norm_num
        rw [hv2e0]; dsimp [v₂]; ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [he0_sub, norm_sub_sq_real, norm_smul, norm_smul, he₀_norm, he₁_norm,
        real_inner_smul_left, real_inner_smul_right, he₀₁]
      norm_num
    have hp₀_pos : 0 < g p₀ := by
      dsimp [g]; rw [forgetting_def, Finset.sum_range_succ, Finset.sum_range_one]
      have h0_val : (if h : (0 : ℕ) < 2 then p₀ ⟨0, h⟩ else 0) = 2 := rfl
      have h1_nn : 0 ≤ (S (if h : (1 : ℕ) < 2 then p₀ ⟨1, h⟩ else 0)).loss
          (iterate (fun j ↦ if h : j < 2 then p₀ ⟨j, h⟩ else 0) S 2) :=
        RegressionTask.loss_nonneg _ _
      rw [h0_val, hterm0]; nlinarith
    have hsum_pos : 0 < ∑ p : Fin 2 → Fin 3, g p :=
      lt_of_lt_of_le hp₀_pos <|
        Finset.single_le_sum (fun p _ ↦ by dsimp [g]; exact forgetting_nonneg _ S 2)
          (Finset.mem_univ p₀)
    rw [hint]; positivity
  refine ⟨S, hS_mem, ?_, ?_, hpos_for, ?_, ?_, ?_⟩
  · rw [havg]; norm_num
  · rw [havg]; norm_num
  · intro k hk; exact expectedForgetting_le (by decide : 0 < 3) hk hS_mem
  · intro n hn; exact (collectionLoss_cycleAverageIterate_le (by decide : 0 < 3) hn hS_mem).1
  · intro k hk; exact expected_collectionLoss_averageIterate_le (by decide : 0 < 3) hk hS_mem

end NonVacuity

end Papers.arxiv_2205_09588
