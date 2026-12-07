module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10018.GeneralPEMI
public import Papers.arxiv_2602_10018.Extensions
public import Papers.arxiv_2602_10018.EarlierOutcomes

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Provides explicit, standard-Lean-axioms counterexamples for the four compiled-source discrepancies
documented in `README.md#formalization-notes` for `arXiv:2602.10018v1`, together with
intended-domain non-vacuity
witnesses verifying that the standing exchangeability, measurability, and positive-selection
hypotheses of the main PEMI theorems are jointly inhabited on genuine non-degenerate distributions.

## Main declarations

- `Papers.arxiv_2602_10018.rm_connection_jomi_literal_false`: counterexample to the literal
  index condition `\pi(i) = t` in Remark 1 (`rm:connection_jomi`, `method.tex:129`).
- `Papers.arxiv_2602_10018.prop_covariate_full_b_literal_p_gt_one`: counterexample showing the
  literal `e_R^*` definition in Proposition 4(b) (`appendix.tex:34–35`) yields `p > 1`.
- `Papers.arxiv_2602_10018.prop_covariate_full_b_two_point_mismatch`: counterexample showing
  that even with the repaired tie count `e_R^{\mathrm{rep}} = (|\widehat{R}_t| - |B_t|) + e_B^*`,
  finite `v_{(r^*-1)} < v_{(r^*)}`, and `p ∈ (0, 1)`, the two-point randomized threshold in
  Proposition 4(b) (`appendix.tex:24–41`) disagrees pointwise and in inclusion probability
  (`2/5 ≠ 4/5`) with `pemiRandSetMC`.
- `Papers.arxiv_2602_10018.prop_earlier_outcome_alpha_vs_beta_counterexample`,
  `Papers.arxiv_2602_10018.prop_earlier_outcome_fix_last_counterexample`,
  `Papers.arxiv_2602_10018.prop_earlier_outcome_nonstrict_ge_counterexample`: counterexamples
  to the three discrepancies in Proposition 3 (`prop: earlier outcome partition`,
  `instantiation.tex:241–268`, `appendix.tex:860–892`).
- `Papers.arxiv_2602_10018.weightedConformalPValue_invalid_general_weights`: counterexample to
  the prose claim (`instantiation.tex:84–85`) that `p_t^w` is valid for arbitrary non-negative
  weights (`P(p_t^w ≤ 1/11 ∧ Y_t ≤ c_t) = 1/2 > 1/11`).
- `Papers.arxiv_2602_10018.nonvacuity_pemi_main_theorems`: joint intended-domain non-vacuity
  witness for an asymmetric order-dependent selection rule on a non-degenerate exchangeable
  real-valued process, instantiating Theorem 1 (`thm_general_scc_full_det`).

## Source correspondence

Corresponds to `README.md#formalization-notes` and verifies exactness of the four repairs formalized
in
`GeneralPEMI.lean`, `CovariateAndConformal.lean`, and `EarlierOutcomes.lean`.

## Formalization Notes

This module formally establishes each counterexample recorded in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Remark 1 (`rm:connection_jomi`, `method.tex:129`): `\pi(i) = t` vs `\pi(t) = i` -/

section Remark1Counterexample

/-- **Counterexample to literal Remark 1 (`rm:connection_jomi`, `method.tex:129`)**:
for a training-symmetric rule `S` on `n = 2` (`t = 3`) with `S_3 = true`, the paper's literal
formula `\bigcup_{i ∈ \hat{R}_{\mathrm{JOMI}}(y) ∪ \{t\}} \{\pi : \pi(i) = t\}` contains the
3-cycle `π` (`0 ↦ 1 ↦ 2 ↦ 0`), whereas `π ∉ pemiRefFull` because `π(t) = 0` places the unselected
point `X_0 = 0` in the test slot. -/
theorem rm_connection_jomi_literal_false :
    ∃ (S : (Fin 2 → ℝ × ℝ) → ℝ → Bool) (z : Fin 3 → ℝ × ℝ) (y : ℝ)
      (π : Equiv.Perm (Fin 3)),
      IsTrainingSymmetric S ∧
      liftSelectionRule S z = true ∧
      (∃ k ∈ insert (Fin.last 2) ((jomiRefSet S z y).map Fin.castSuccEmb), π k = Fin.last 2) ∧
      π ∉ pemiRefFull (liftSelectionRule S) (Fin.last 2) z y := by
  classical
  let S : (Fin 2 → ℝ × ℝ) → ℝ → Bool := fun _ x ↦ decide (1 ≤ x)
  let z : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 0)]
  let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  refine ⟨S, z, 0, π, ?_, ?_, ?_, ?_⟩
  · rw [isTrainingSymmetric_iff]; intro d x σ; rfl
  · simp [liftSelectionRule_def, S, z]
  · refine ⟨(1 : Fin 2).castSucc, ?_, ?_⟩
    · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨(1 : Fin 2), ?_, rfl⟩)
      rw [mem_jomiRefSet_iff_update]
      simp [S, z]
    · decide
  · rw [mem_pemiRefFull_iff]
    push Not
    refine ⟨by decide, ?_⟩
    rw [liftSelectionRule_pemiPermute_eq]
    have hπ2 : π (Fin.last 2) = 0 := by decide
    rw [hπ2]
    norm_num [S, z]

end Remark1Counterexample

/-! ### 2. Proposition 4(b) (`prop: covariate_full`, `appendix.tex:24–41, 578–641`) -/

section Prop4bCounterexample

/-- Helper: compute the 0-th and 1-st order statistics of a 2-element `{0, 2}` sample. -/
private lemma orderStatistic_pair_02 {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hcard : Fintype.card ι = 2)
    (h0 : ∃ a : ι, f a = 0) (h2 : ∃ b : ι, f b = 2) (hmem : ∀ x : ι, f x = 0 ∨ f x = 2) :
    Fintype.orderStatistic ⟨0, by omega⟩ f = 0 ∧
    Fintype.orderStatistic ⟨1, by omega⟩ f = 2 := by
  classical
  have hle0 : Fintype.orderStatistic ⟨0, by omega⟩ f ≤ 0 := by
    rw [Fintype.orderStatistic_le_iff]
    rcases h0 with ⟨a, ha⟩
    exact Finset.one_le_card.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha.le⟩⟩
  have hge0 : 0 ≤ Fintype.orderStatistic ⟨0, by omega⟩ f := by
    by_contra hlt; push Not at hlt
    have hord := (Fintype.orderStatistic_lt_iff _ f 0).1 hlt
    have hemp : (Finset.univ.filter fun x : ι ↦ f x < 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rcases hmem x with hx | hx <;> linarith
    rw [hemp, Finset.card_empty] at hord
    omega
  have hle2 : Fintype.orderStatistic ⟨1, by omega⟩ f ≤ 2 := by
    rw [Fintype.orderStatistic_le_iff]
    have hall : (Finset.univ.filter fun x : ι ↦ f x ≤ 2) = Finset.univ :=
      Finset.filter_true_of_mem fun x _ ↦ by rcases hmem x with hx | hx <;> linarith
    rw [hall, Finset.card_univ]; omega
  have hge2 : 2 ≤ Fintype.orderStatistic ⟨1, by omega⟩ f := by
    by_contra hlt; push Not at hlt
    have hord := (Fintype.orderStatistic_lt_iff _ f 2).1 hlt
    rcases h2 with ⟨b, hb⟩
    have hnot : b ∉ Finset.univ.filter fun x : ι ↦ f x < 2 := by
      simp [hb]
    have hlt_card : (Finset.univ.filter fun x : ι ↦ f x < 2).card < Fintype.card ι := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.filter_subset _ _, fun heq ↦ hnot (heq.symm ▸ Finset.mem_univ b)⟩)
    dsimp only at hord; omega
  exact ⟨le_antisymm hle0 hge0, le_antisymm hle2 hge2⟩

/-- **Counterexample to literal `e_R^*` in Proposition 4(b) (`appendix.tex:34–35`)**:
using the exact paper definition
`r^* = \min\{i : v_{(i)} = v_{(\lceil (1 - \alpha)|\widehat{R}_t|\rceil)}\}` and the literal
`e_R^* = \#\{\pi \in \widehat{R}_t : v(X_{\pi(t)}, Y_{\pi(t)}) = v_{(r^*)}\}` (evaluating the
unknown true label `Y_t` on permutations fixing `t`), the resulting formula
`p = (\alpha |\widehat{R}_t| - (|B_t| - r^* + 1 - e_B^*)) / e_R^*` strictly exceeds `1`
(here `r^* = 2`, `p = 11/5 > 1`). -/
theorem prop_covariate_full_b_literal_p_gt_one :
    ∃ (z : Fin 3 → ℝ × ℝ) (πs : Fin 3 → Equiv.Perm (Fin 3)) (α : ℝ),
      0 < α ∧ α < 1 ∧
      let sel : (Fin 3 → ℝ × ℝ) → Bool := fun _ ↦ true
      let v : ℝ × ℝ → ℝ := fun p ↦ p.2
      let R := covRefSet sel z πs
      let B := covInfSet sel (Fin.last 2) z πs
      let k := Nat.ceil ((1 - α) * (R.card : ℝ))
      ∃ (hk : 1 ≤ k ∧ k ≤ B.card),
        let v_ord : Fin B.card → ℝ := fun i ↦
          Fintype.orderStatistic (Fin.cast (Fintype.card_coe B).symm i)
            (fun m : B ↦ v (z (πs m.1 (Fin.last 2))))
        let k_idx : Fin B.card := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk.1 Nat.one_pos) hk.2⟩
        let v_upper : ℝ := v_ord k_idx
        let r_star : ℕ :=
          1 + ((Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_upper).min'
            ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩).val
        let e_B_star : ℕ := (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_upper).card
        let e_R_literal : ℕ :=
          (R.filter fun o ↦ v (z (optPermAct πs o (Fin.last 2))) = v_upper).card
        1 < (α * (R.card : ℝ) -
            ((B.card : ℝ) - (r_star : ℝ) + 1 - (e_B_star : ℝ))) / (e_R_literal : ℝ) := by
  classical
  let z : Fin 3 → ℝ × ℝ := ![(0, 0), (0, 2), (0, 1)]
  let πs : Fin 3 → Equiv.Perm (Fin 3) :=
    ![Equiv.swap (0 : Fin 3) 2, Equiv.swap (1 : Fin 3) 2, 1]
  refine ⟨z, πs, (11 / 20 : ℝ), by norm_num, by norm_num, ?_⟩
  dsimp only
  let sel : (Fin 3 → ℝ × ℝ) → Bool := fun _ ↦ true
  let v : ℝ × ℝ → ℝ := fun p ↦ p.2
  have hR_univ : covRefSet sel z πs = Finset.univ := by
    ext o; simp [mem_covRefSet_iff, sel]
  have hR_card : (covRefSet sel z πs).card = 4 := by
    rw [hR_univ]; decide
  have hB_eq : covInfSet sel (Fin.last 2) z πs = {0, 1} := by
    ext m; fin_cases m <;> simp [mem_covInfSet_iff, sel, πs]
  have hB_card : (covInfSet sel (Fin.last 2) z πs).card = 2 := by
    rw [hB_eq]; decide
  have hk_eq : Nat.ceil ((1 - (11 / 20 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) = 2 := by
    rw [hR_card]
    norm_num
    exact (Nat.ceil_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hk_bounds :
      1 ≤ Nat.ceil ((1 - (11 / 20 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) ∧
      Nat.ceil ((1 - (11 / 20 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) ≤
        (covInfSet sel (Fin.last 2) z πs).card := by
    rw [hk_eq, hB_card]; omega
  refine ⟨hk_bounds, ?_⟩
  let B := covInfSet sel (Fin.last 2) z πs
  let f : B → ℝ := fun m ↦ v (z (πs m.1 (Fin.last 2)))
  have hcard : Fintype.card B = 2 := by rw [Fintype.card_coe, hB_card]
  have h0B : (0 : Fin 3) ∈ B := by simp [B, hB_eq]
  have h1B : (1 : Fin 3) ∈ B := by simp [B, hB_eq]
  have hord02 := orderStatistic_pair_02 (f := f) hcard
    ⟨⟨0, h0B⟩, by norm_num [f, v, z, πs]⟩
    ⟨⟨1, h1B⟩, by norm_num [f, v, z, πs]⟩
    (fun ⟨m, hm⟩ ↦ by
      have hm' : m ∈ ({0, 1} : Finset (Fin 3)) := hB_eq ▸ hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl <;> [left; right] <;> norm_num [f, v, z, πs])
  let k_idx : Fin B.card :=
    ⟨Nat.ceil ((1 - (11 / 20 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt hk_bounds.1 Nat.one_pos) hk_bounds.2⟩
  let v_ord : Fin B.card → ℝ := fun i ↦
    Fintype.orderStatistic (Fin.cast (Fintype.card_coe B).symm i) f
  have hv_upper : v_ord k_idx = 2 := by
    have hidx : (Fin.cast (Fintype.card_coe B).symm k_idx : Fin (Fintype.card B)) =
        ⟨1, by omega⟩ := by
      ext; simp [k_idx, hk_eq]
    simpa [v_ord, hidx] using hord02.2
  have hv_ord_0 : ∀ i : Fin B.card, i.val = 0 → v_ord i = 0 := by
    intro i hi
    have hidx : (Fin.cast (Fintype.card_coe B).symm i : Fin (Fintype.card B)) = ⟨0, by omega⟩ := by
      ext; simpa using hi
    simpa [v_ord, hidx] using hord02.1
  have hmin_eq : ((Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_ord k_idx).min'
      ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩).val = 1 := by
    have hflt : (Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_ord k_idx) = {k_idx} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        have hi0 : i.val = 0 := by
          have hk1 : k_idx.val = 1 := by simp [k_idx, hk_eq]
          have hB2 : B.card = 2 := hB_card
          have hlt := i.isLt
          have hne_val : i.val ≠ k_idx.val := fun h ↦ hne (Fin.ext h)
          omega
        rw [hv_ord_0 i hi0, hv_upper] at hi
        norm_num at hi
      · rintro rfl; rfl
    have hmin_val : (Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_ord k_idx).min'
        ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩ = k_idx := by
      apply le_antisymm
      · apply Finset.min'_le; simp
      · exact Finset.le_min' _ _ _ fun i hi ↦ by
          rw [hflt, Finset.mem_singleton] at hi; exact hi.ge
    rw [hmin_val]; simp [k_idx, hk_eq]
  have heB : (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx).card = 1 := by
    have hcongr : (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx) =
        B.filter fun m ↦ v (z (πs m (Fin.last 2))) = 2 :=
      Finset.filter_congr fun _ _ ↦ by rw [hv_upper]
    rw [hcongr]; dsimp only [B]; rw [hB_eq]
    have hset : ({0, 1} : Finset (Fin 3)).filter (fun m ↦ v (z (πs m (Fin.last 2))) = 2) = {1} := by
      ext m; fin_cases m <;> norm_num [v, z, πs]
    rw [hset, Finset.card_singleton]
  have heR : ((covRefSet sel z πs).filter
      fun o ↦ v (z (optPermAct πs o (Fin.last 2))) = v_ord k_idx).card = 1 := by
    have hcongr : ((covRefSet sel z πs).filter
        fun o ↦ v (z (optPermAct πs o (Fin.last 2))) = v_ord k_idx) =
        (covRefSet sel z πs).filter fun o ↦ v (z (optPermAct πs o (Fin.last 2))) = 2 :=
      Finset.filter_congr fun _ _ ↦ by rw [hv_upper]
    rw [hcongr, hR_univ]
    have hset : (Finset.univ : Finset (Option (Fin 3))).filter
        (fun o ↦ v (z (optPermAct πs o (Fin.last 2))) = 2) = {some 1} := by
      ext o
      rcases o with _ | m
      · norm_num [optPermAct_none, v, z]
      · fin_cases m <;> norm_num [optPermAct_some, v, z, πs]
    rw [hset, Finset.card_singleton]
  change 1 < ((11 / 20 : ℝ) * ((covRefSet sel z πs).card : ℝ) -
      ((B.card : ℝ) - ((1 + ((Finset.univ.filter fun i : Fin B.card ↦
        v_ord i = v_ord k_idx).min'
        ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩).val : ℕ) : ℝ) + 1 -
      ((B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx).card : ℝ))) /
      (((covRefSet sel z πs).filter
        fun o ↦ v (z (optPermAct πs o (Fin.last 2))) = v_ord k_idx).card : ℝ)
  rw [hmin_eq, heB, heR]
  dsimp only [B]
  rw [hB_card, hR_card]
  norm_num

/-- **Counterexample to the two-point random threshold in Proposition 4(b)
(`appendix.tex:24–41, 578–641`)**: even after repairing `e_R^*` to
`e_R^{\mathrm{rep}} = (|\widehat{R}_t| - |B_t|) + e_B^*`, computing `k`, `r^*`, and `e_B^*`
from their exact definitions in `appendix.tex:34–35` yields `r^* = 2`, finite order statistics
`v_{(1)} = 0 < v_{(2)} = 2`, and valid probability `p = 3/5 ∈ (0, 1)`, yet for the intermediate
candidate `y = 1 ∈ (v_{(1)}, v_{(2)})`:
1. At `u = 1/2`, the two-point rule picks `q = v_{(1)} = 0 < 1` (excluding `y = 1`), yet
   `1 ∈ pemiRandSetMC` (`pemiRandPValueMC = 1/2 > 2/5`);
2. Under `U ~ uniformMeasure 0 1`, the exact inclusion probability of `y = 1` in
   `pemiRandSetMC` is `4/5`, whereas the two-point random threshold includes `y = 1` with
   probability `1 - p = 2/5 ≠ 4/5`. -/
theorem prop_covariate_full_b_two_point_mismatch :
    ∃ (z : Fin 3 → ℝ × ℝ) (πs : Fin 2 → Equiv.Perm (Fin 3)) (α : ℝ),
      0 < α ∧ α < 1 ∧
      let sel : (Fin 3 → ℝ × ℝ) → Bool := fun _ ↦ true
      let v : ℝ × ℝ → ℝ := fun p ↦ p.2
      let R := covRefSet sel z πs
      let B := covInfSet sel (Fin.last 2) z πs
      let k := Nat.ceil ((1 - α) * (R.card : ℝ))
      ∃ (hk : 1 ≤ k ∧ k ≤ B.card),
        let v_ord : Fin B.card → ℝ := fun i ↦
          Fintype.orderStatistic (Fin.cast (Fintype.card_coe B).symm i)
            (fun m : B ↦ v (z (πs m.1 (Fin.last 2))))
        let k_idx : Fin B.card := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk.1 Nat.one_pos) hk.2⟩
        let v_upper : ℝ := v_ord k_idx
        let r_star : ℕ :=
          1 + ((Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_upper).min'
            ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩).val
        let e_B_star : ℕ := (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_upper).card
        let e_R_rep : ℕ := (R.card - B.card) + e_B_star
        let p : ℝ := (α * (R.card : ℝ) -
            ((B.card : ℝ) - (r_star : ℝ) + 1 - (e_B_star : ℝ))) / (e_R_rep : ℝ)
        let q_low : EReal := conformalQuantile (((r_star - 1 : ℕ) : ℝ≥0∞) / (B.card : ℝ≥0∞))
          (fun m : B ↦ v (z (πs m.1 (Fin.last 2))))
        let q_high : EReal := conformalQuantile ((r_star : ℝ≥0∞) / (B.card : ℝ≥0∞))
          (fun m : B ↦ v (z (πs m.1 (Fin.last 2))))
        r_star = 2 ∧
        (0 < p ∧ p < 1) ∧
        q_low = (0 : ℝ) ∧
        q_high = (2 : ℝ) ∧
        ((1 / 2 : ℝ) ≤ p ∧ ¬ (((1 : ℝ) : EReal) ≤ q_low) ∧
          (1 : ℝ) ∈ pemiRandSetMC sel (fun w ↦ v (w (Fin.last 2))) (Fin.last 2) z πs (1 / 2) α) ∧
        ((TauCeti.Probability.uniformMeasure 0 1).real
            {u : ℝ | (1 : ℝ) ∈ pemiRandSetMC sel (fun w ↦ v (w (Fin.last 2)))
              (Fin.last 2) z πs u α} = 4 / 5 ∧
          1 - p = 2 / 5) := by
  classical
  let z : Fin 3 → ℝ × ℝ := ![(0, 0), (0, 2), (0, 1)]
  let πs : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap (0 : Fin 3) 2, Equiv.swap (1 : Fin 3) 2]
  refine ⟨z, πs, (2 / 5 : ℝ), by norm_num, by norm_num, ?_⟩
  dsimp only
  let sel : (Fin 3 → ℝ × ℝ) → Bool := fun _ ↦ true
  let v : ℝ × ℝ → ℝ := fun p ↦ p.2
  have hsel_cov : IsCovariateDependent sel := by
    rw [isCovariateDependent_iff]; exact ⟨fun _ ↦ true, fun _ ↦ rfl⟩
  have hR_eq : covRefSet sel z πs = Finset.univ := by ext o; simp [mem_covRefSet_iff, sel]
  have hR_card : (covRefSet sel z πs).card = 3 := by rw [hR_eq]; decide
  have hB_eq : covInfSet sel (Fin.last 2) z πs = Finset.univ := by
    ext m; fin_cases m <;> simp [mem_covInfSet_iff, sel, πs]
  have hB_card : (covInfSet sel (Fin.last 2) z πs).card = 2 := by rw [hB_eq]; decide
  have hk_eq : Nat.ceil ((1 - (2 / 5 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) = 2 := by
    rw [hR_card]
    norm_num
    exact (Nat.ceil_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have hk_bounds :
      1 ≤ Nat.ceil ((1 - (2 / 5 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) ∧
      Nat.ceil ((1 - (2 / 5 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) ≤
        (covInfSet sel (Fin.last 2) z πs).card := by
    rw [hk_eq, hB_card]; omega
  refine ⟨hk_bounds, ?_⟩
  let B := covInfSet sel (Fin.last 2) z πs
  let f : B → ℝ := fun m ↦ v (z (πs m.1 (Fin.last 2)))
  have hcard : Fintype.card B = 2 := by rw [Fintype.card_coe, hB_card]
  have h0B : (0 : Fin 2) ∈ B := by simp [B, hB_eq]
  have h1B : (1 : Fin 2) ∈ B := by simp [B, hB_eq]
  have hord02 := orderStatistic_pair_02 (f := f) hcard
    ⟨⟨0, h0B⟩, by norm_num [f, v, z, πs]⟩
    ⟨⟨1, h1B⟩, by norm_num [f, v, z, πs]⟩
    (fun ⟨m, _⟩ ↦ by fin_cases m <;> [left; right] <;> norm_num [f, v, z, πs])
  let k_idx : Fin B.card :=
    ⟨Nat.ceil ((1 - (2 / 5 : ℝ)) * ((covRefSet sel z πs).card : ℝ)) - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt hk_bounds.1 Nat.one_pos) hk_bounds.2⟩
  let v_ord : Fin B.card → ℝ := fun i ↦
    Fintype.orderStatistic (Fin.cast (Fintype.card_coe B).symm i) f
  have hv_upper : v_ord k_idx = 2 := by
    have hidx : (Fin.cast (Fintype.card_coe B).symm k_idx : Fin (Fintype.card B)) =
        ⟨1, by omega⟩ := by
      ext; simp [k_idx, hk_eq]
    simpa [v_ord, hidx] using hord02.2
  have hv_ord_0 : ∀ i : Fin B.card, i.val = 0 → v_ord i = 0 := by
    intro i hi
    have hidx : (Fin.cast (Fintype.card_coe B).symm i : Fin (Fintype.card B)) = ⟨0, by omega⟩ := by
      ext; simpa using hi
    simpa [v_ord, hidx] using hord02.1
  have hr_star : 1 + ((Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_ord k_idx).min'
      ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩).val = 2 := by
    have hflt : (Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_ord k_idx) = {k_idx} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        have hi0 : i.val = 0 := by
          have hk1 : k_idx.val = 1 := by simp [k_idx, hk_eq]
          have hB2 : B.card = 2 := hB_card
          have hlt := i.isLt
          have hne_val : i.val ≠ k_idx.val := fun h ↦ hne (Fin.ext h)
          omega
        rw [hv_ord_0 i hi0, hv_upper] at hi
        norm_num at hi
      · rintro rfl; rfl
    have hmin_val : (Finset.univ.filter fun i : Fin B.card ↦ v_ord i = v_ord k_idx).min'
        ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩ = k_idx := by
      apply le_antisymm
      · apply Finset.min'_le; simp
      · exact Finset.le_min' _ _ _ fun i hi ↦ by
          rw [hflt, Finset.mem_singleton] at hi; exact hi.ge
    rw [hmin_val]; simp [k_idx, hk_eq]
  have heB : (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx).card = 1 := by
    have hcongr : (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx) =
        B.filter fun m ↦ v (z (πs m (Fin.last 2))) = 2 :=
      Finset.filter_congr fun _ _ ↦ by rw [hv_upper]
    rw [hcongr]; dsimp only [B]; rw [hB_eq]
    have hset : (Finset.univ : Finset (Fin 2)).filter
        (fun m ↦ v (z (πs m (Fin.last 2))) = 2) = {1} := by
      ext m; fin_cases m <;> norm_num [v, z, πs]
    rw [hset, Finset.card_singleton]
  have hp_eq : ((2 / 5 : ℝ) * ((covRefSet sel z πs).card : ℝ) -
      ((B.card : ℝ) - ((1 + ((Finset.univ.filter fun i : Fin B.card ↦
        v_ord i = v_ord k_idx).min'
        ⟨k_idx, Finset.mem_filter.2 ⟨Finset.mem_univ k_idx, rfl⟩⟩).val : ℕ) : ℝ) + 1 -
      ((B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx).card : ℝ))) /
      (((covRefSet sel z πs).card - B.card +
        (B.filter fun m ↦ v (z (πs m (Fin.last 2))) = v_ord k_idx).card : ℕ) : ℝ) = 3 / 5 := by
    rw [hr_star, heB]; dsimp only [B]; rw [hR_card, hB_card]; norm_num
  have hB_ne : Nonempty B := ⟨⟨0, h0B⟩⟩
  have hq_low : conformalQuantile (((1 : ℕ) : ℝ≥0∞) / (B.card : ℝ≥0∞)) f = (0 : ℝ) := by
    have hB2 : B.card = 2 := hB_card
    rw [hB2]
    have hβ0 : (((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)) ≠ 0 := by norm_num
    have hβ1 : ((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    obtain ⟨hlt, hq⟩ := conformalQuantile_eq_orderStatistic hβ0 hβ1 f
    rw [hq]; congr 1
    have hidx : (⟨Nat.ceil ((((1 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞)).toReal *
        (Fintype.card B : ℝ)) - 1, hlt⟩ : Fin (Fintype.card B)) = ⟨0, by omega⟩ := by
      ext; simp [hcard]
    rw [hidx]; exact hord02.1
  have hq_high : conformalQuantile (((2 : ℕ) : ℝ≥0∞) / (B.card : ℝ≥0∞)) f = (2 : ℝ) := by
    have hB2 : B.card = 2 := hB_card
    rw [hB2]
    have hdiv : ((2 : ℕ) : ℝ≥0∞) / ((2 : ℕ) : ℝ≥0∞) = 1 := by norm_num [ENNReal.div_self]
    rw [hdiv]
    obtain ⟨hlt, hq⟩ := conformalQuantile_eq_orderStatistic (β := 1) one_ne_zero le_rfl f
    rw [hq]; congr 1
    have hidx : (⟨Nat.ceil ((1 : ℝ≥0∞).toReal * (Fintype.card B : ℝ)) - 1, hlt⟩ :
        Fin (Fintype.card B)) = ⟨1, by omega⟩ := by
      ext; simp [hcard]
    rw [hidx]; exact hord02.2
  have hmem_iff : ∀ u : ℝ,
      (1 : ℝ) ∈ pemiRandSetMC sel (fun w ↦ v (w (Fin.last 2))) (Fin.last 2) z πs u (2 / 5) ↔
        (1 / 5 : ℝ) < u := by
    intro u
    rw [mem_pemiRandSetMC_covariate_iff hsel_cov]
    dsimp only
    have hGt : ((covInfSet sel (Fin.last 2) z πs).filter
        fun m ↦ v ((z (Fin.last 2)).1, 1) < v (z (πs m (Fin.last 2)))).card = 1 := by
      rw [hB_eq]
      have : (Finset.univ : Finset (Fin 2)).filter
          (fun m ↦ v ((z (Fin.last 2)).1, 1) < v (z (πs m (Fin.last 2)))) = {1} := by
        ext m; fin_cases m <;> norm_num [v, z, πs]
      rw [this, Finset.card_singleton]
    have hEqB : ((covInfSet sel (Fin.last 2) z πs).filter
        fun m ↦ v (z (πs m (Fin.last 2))) = v ((z (Fin.last 2)).1, 1)).card = 0 := by
      rw [hB_eq]
      have : (Finset.univ : Finset (Fin 2)).filter
          (fun m ↦ v (z (πs m (Fin.last 2))) = v ((z (Fin.last 2)).1, 1)) = ∅ := by
        ext m; fin_cases m <;> norm_num [v, z, πs]
      rw [this, Finset.card_empty]
    rw [hR_card, hB_card, hGt, hEqB]
    norm_num
    constructor <;> intro h <;> linarith
  have hprob : (TauCeti.Probability.uniformMeasure 0 1).real
      {u : ℝ | (1 : ℝ) ∈ pemiRandSetMC sel (fun w ↦ v (w (Fin.last 2)))
        (Fin.last 2) z πs u (2 / 5)} = 4 / 5 := by
    have hset : {u : ℝ | (1 : ℝ) ∈ pemiRandSetMC sel (fun w ↦ v (w (Fin.last 2)))
        (Fin.last 2) z πs u (2 / 5)} = (Set.Iic (1 / 5 : ℝ))ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le]
      exact hmem_iff u
    rw [hset]
    have hsum := measureReal_add_measureReal_compl (μ := TauCeti.Probability.uniformMeasure 0 1)
      (s := Set.Iic (1 / 5 : ℝ)) measurableSet_Iic
    have hcdf : (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic (1 / 5 : ℝ)) = 1 / 5 := by
      have h := TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 5)
      rw [ProbabilityTheory.cdf_eq_real] at h
      norm_num at h
      exact h
    have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    rw [probReal_univ, hcdf] at hsum
    linarith
  dsimp only [B, f, v_ord, k_idx, sel, v] at hr_star hp_eq hq_low hq_high
  refine ⟨hr_star, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, hprob, by linarith⟩
  · simpa only [hr_star] using hq_low
  · simpa only [hr_star] using hq_high
  · refine ⟨by linarith, ?_, (hmem_iff (1 / 2)).2 (by norm_num)⟩
    rw [hr_star, show (2 - 1 : ℕ) = 1 from rfl, hq_low]; norm_num

end Prop4bCounterexample

/-! ### 3. Proposition 3 (`prop: earlier outcome partition`, `instantiation.tex:241–268`) -/

section Prop3Counterexamples

/-- Literal paper `p_\pi^{(k)}` (`instantiation.tex:267`, `appendix.tex:865`) using non-strict
`Y_{\pi(i)} ≥ \hat{\mu}(X_{\pi(t)})`. -/
noncomputable def literalEarlierOutcomePermPVal {𝒳 : Type*} {n : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (k : Bool) : ℝ :=
  (∑ i : Fin n,
    if (if π i.castSucc = Fin.last n then k
        else decide ((z (π i.castSucc)).2 ≥ μhat (z (π (Fin.last n))).1)) = true
    then w i else 0) / (∑ i : Fin n, w i)

/-- Literal paper interval reference set (`eq: ref set of open intervals`, `instantiation.tex:264`)
using miscoverage level `α` (instead of `β`), omitting permutations fixing `t` when
`\hat{\mu}(X_t) ∈ I_j`, and using `literalEarlierOutcomePermPVal`. -/
noncomputable def literalEarlierOutcomeRefInterval {𝒳 : Type*} {n M : ℕ} (μhat : 𝒳 → ℝ)
    (w : Fin n → ℝ) (α : ℝ) (z : Fin (n + 1) → 𝒳 × ℝ)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Finset (Option (Fin M)) := by
  classical
  exact Finset.univ.filter fun o : Option (Fin M) ↦
    let π := optPermAct πs o
    o = none ∨
      (∃ h0 : 0 < j.val, μhat (z (π (Fin.last n))).1 ≤ μSorted μhat z
          ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) (Fin.is_le j)⟩ ∧
          literalEarlierOutcomePermPVal μhat w z π true ≤ α) ∨
      (∃ hn : j.val < n, μSorted μhat z ⟨j.val, hn⟩ ≤ μhat (z (π (Fin.last n))).1 ∧
          literalEarlierOutcomePermPVal μhat w z π false ≤ α)

private lemma μSorted_pair_zero {z : Fin 3 → ℝ × ℝ} (h0 : (z 0).1 = 0) (h1 : (z 1).1 = 2) :
    μSorted id z 0 = 0 := by
  rw [μSorted_def]
  have hle : Fintype.orderStatistic ((0 : Fin 2).cast (Fintype.card_fin 2).symm)
      (fun i : Fin 2 ↦ id (z i.castSucc).1) ≤ 0 := by
    rw [Fintype.orderStatistic_le_iff]
    exact Finset.one_le_card.2 ⟨0, by simp [h0]⟩
  have hge : 0 ≤ Fintype.orderStatistic ((0 : Fin 2).cast (Fintype.card_fin 2).symm)
      (fun i : Fin 2 ↦ id (z i.castSucc).1) := by
    by_contra hlt; push Not at hlt
    have hord := (Fintype.orderStatistic_lt_iff _ (fun i : Fin 2 ↦ id (z i.castSucc).1) 0).1 hlt
    have hemp : (Finset.univ.filter fun i : Fin 2 ↦ id (z i.castSucc).1 < 0) = ∅ := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hemp, Finset.card_empty] at hord; omega
  exact le_antisymm hle hge

private lemma μSorted_pair_one {z : Fin 3 → ℝ × ℝ} (h0 : (z 0).1 = 0) (h1 : (z 1).1 = 2) :
    μSorted id z 1 = 2 := by
  rw [μSorted_def]
  have hle : Fintype.orderStatistic ((1 : Fin 2).cast (Fintype.card_fin 2).symm)
      (fun i : Fin 2 ↦ id (z i.castSucc).1) ≤ 2 := by
    rw [Fintype.orderStatistic_le_iff]
    have hall : (Finset.univ.filter fun i : Fin 2 ↦ id (z i.castSucc).1 ≤ 2) = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hall]; decide
  have hge : 2 ≤ Fintype.orderStatistic ((1 : Fin 2).cast (Fintype.card_fin 2).symm)
      (fun i : Fin 2 ↦ id (z i.castSucc).1) := by
    by_contra hlt; push Not at hlt
    have hord := (Fintype.orderStatistic_lt_iff _ (fun i : Fin 2 ↦ id (z i.castSucc).1) 2).1 hlt
    have hflt : (Finset.univ.filter fun i : Fin 2 ↦ id (z i.castSucc).1 < 2) = {0} := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hflt, Finset.card_singleton] at hord
    simp only [Fin.val_cast, Fin.val_one] at hord
    omega
  exact le_antisymm hle hge

/-- **Discrepancy 3(a) of Proposition 3 (`instantiation.tex:264`)**: comparing `p_\pi^{(k)}` to
the miscoverage level `α` instead of the selection quantile parameter `β` produces a wrong
reference set even when `S_t = true`, there are no ties, and `\pi(t) ≠ t`. -/
theorem prop_earlier_outcome_alpha_vs_beta_counterexample :
    ∃ (z : Fin 3 → ℝ × ℝ) (πs : Fin 1 → Equiv.Perm (Fin 3)) (y α β : ℝ) (j : Fin 3),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
      earlierOutcomeSel id (equalWeights 2) β z = true ∧
      y ∈ earlierOutcomeInterval id z j ∧
      literalEarlierOutcomeRefInterval id (equalWeights 2) α z πs j ≠
        pemiRefOpt (earlierOutcomeSel id (equalWeights 2) β) (Fin.last 2) z y πs := by
  classical
  let z : Fin 3 → ℝ × ℝ := ![(0, -1), (2, -1), (3, -1)]
  let πs : Fin 1 → Equiv.Perm (Fin 3) := ![Equiv.swap (0 : Fin 3) 2]
  have hsort0 : μSorted id z 0 = 0 := μSorted_pair_zero rfl rfl
  have hsort1 : μSorted id z 1 = 2 := μSorted_pair_one rfl rfl
  refine ⟨z, πs, (1 : ℝ), (1 / 10 : ℝ), (1 / 2 : ℝ), ⟨1, by omega⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [earlierOutcomePValue_eq id (equalWeights_nonneg 2) (sum_equalWeights_pos (by omega))
      (by norm_num) (by norm_num)]
    simp only [Fin.sum_univ_two, equalWeights_apply]
    norm_num [z]
  · rw [mem_earlierOutcomeInterval_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change μSorted id z 0 < 1; rw [hsort0]; norm_num
    · change 1 < μSorted id z 1; rw [hsort1]; norm_num
  · intro heq
    have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have hmem_true : some (0 : Fin 1) ∈
        pemiRefOpt (earlierOutcomeSel id (equalWeights 2) (1 / 2)) (Fin.last 2) z 1 πs := by
      rw [mem_pemiRefOpt_iff]; right
      rw [earlierOutcomePValue_eq id (equalWeights_nonneg 2) (sum_equalWeights_pos (by omega))
        (by norm_num) (by norm_num)]
      simp only [Fin.sum_univ_two, equalWeights_apply, optPermAct_some, pemiPermute_apply,
        replaceAt_def]
      norm_num [πs, hsw1, z]
    rw [← heq] at hmem_true
    simp only [literalEarlierOutcomeRefInterval, Finset.mem_filter, Finset.mem_univ, true_and,
      reduceCtorEq, false_or] at hmem_true
    have hp1 : literalEarlierOutcomePermPVal id (equalWeights 2) z (πs 0) true = 1 / 2 := by
      simp only [literalEarlierOutcomePermPVal, Fin.sum_univ_two, equalWeights_apply]
      norm_num [πs, hsw1, z]
    rcases hmem_true with ⟨_, _, hle⟩ | ⟨_, hge, _⟩
    · simp only [optPermAct_some, hp1] at hle; linarith
    · rw [optPermAct_some] at hge
      have h0 : id (z (πs 0 (Fin.last 2))).1 = 0 := by norm_num [πs, z]
      have hge' : μSorted id z 1 ≤ 0 := by
        change μSorted id z 1 ≤ id (z (πs 0 (Fin.last 2))).1 at hge
        rwa [h0] at hge
      rw [hsort1] at hge'
      norm_num at hge'

/-- **Discrepancy 3(b) of Proposition 3 (`instantiation.tex:264`)**: even when using `β` and with
no boundary ties `Y_i = \hat{\mu}(X_t)`, the literal two-branch union in
`eq: ref set of open intervals` omits non-identity permutations `π ∈ \Pi_t^{(M)}` fixing `t`
whenever `\hat{\mu}(X_t) ∈ I_j`. -/
theorem prop_earlier_outcome_fix_last_counterexample :
    ∃ (z : Fin 3 → ℝ × ℝ) (πs : Fin 1 → Equiv.Perm (Fin 3)) (y β : ℝ) (j : Fin 3),
      0 < β ∧ β < 1 ∧
      πs 0 (Fin.last 2) = Fin.last 2 ∧
      (∀ i : Fin 2, (z i.castSucc).2 ≠ (z (Fin.last 2)).1) ∧
      earlierOutcomeSel id (equalWeights 2) β z = true ∧
      y ∈ earlierOutcomeInterval id z j ∧
      some (0 : Fin 1) ∈
        pemiRefOpt (earlierOutcomeSel id (equalWeights 2) β) (Fin.last 2) z y πs ∧
      some (0 : Fin 1) ∉
        literalEarlierOutcomeRefInterval id (equalWeights 2) β z πs j := by
  classical
  let z : Fin 3 → ℝ × ℝ := ![(0, -1), (2, -1), (1, -1)]
  let πs : Fin 1 → Equiv.Perm (Fin 3) := ![Equiv.swap (0 : Fin 3) 1]
  have hsort0 : μSorted id z 0 = 0 := μSorted_pair_zero rfl rfl
  have hsort1 : μSorted id z 1 = 2 := μSorted_pair_one rfl rfl
  refine ⟨z, πs, (1 : ℝ), (1 / 2 : ℝ), ⟨1, by omega⟩, by norm_num, by norm_num,
    by decide, fun i ↦ by fin_cases i <;> norm_num [z], ?_, ?_, ?_, ?_⟩
  · rw [earlierOutcomePValue_eq id (equalWeights_nonneg 2) (sum_equalWeights_pos (by omega))
      (by norm_num) (by norm_num)]
    simp only [Fin.sum_univ_two, equalWeights_apply]
    norm_num [z]
  · rw [mem_earlierOutcomeInterval_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · change μSorted id z 0 < 1; rw [hsort0]; norm_num
    · change 1 < μSorted id z 1; rw [hsort1]; norm_num
  · rw [mem_pemiRefOpt_iff]; right
    rw [earlierOutcomePValue_eq id (equalWeights_nonneg 2) (sum_equalWeights_pos (by omega))
      (by norm_num) (by norm_num)]
    have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    simp only [Fin.sum_univ_two, equalWeights_apply, optPermAct_some, pemiPermute_apply,
      replaceAt_def]
    norm_num [πs, hsw2, z]
  · intro hmem
    simp only [literalEarlierOutcomeRefInterval, Finset.mem_filter, Finset.mem_univ, true_and,
      reduceCtorEq, false_or] at hmem
    have hfix : optPermAct πs (some 0) (Fin.last 2) = Fin.last 2 := by
      rw [optPermAct_some]; decide
    rcases hmem with ⟨_, hle, _⟩ | ⟨_, hge, _⟩
    · rw [hfix] at hle
      have hle' : (1 : ℝ) ≤ μSorted id z 0 := by simpa [z] using hle
      rw [hsort0] at hle'; norm_num at hle'
    · rw [hfix] at hge
      have hge' : μSorted id z 1 ≤ 1 := by simpa [z] using hge
      rw [hsort1] at hge'; norm_num at hge'

/-- **Discrepancy 3(c) of Proposition 3 (`instantiation.tex:267`, `appendix.tex:865`)**:
under boundary ties `Y_i = \hat{\mu}(X_t)`, the selection event
`\hat{\mu}(X_t) ≥ \mathrm{wQ}(1 - β; \{Y_i\}_{i < t})` holds while the literal non-strict
tail probability `(\sum w_i 𝟙{Y_i ≥ \hat{\mu}(X_t)}) / (\sum w_i)` equals `1 > β`. -/
theorem prop_earlier_outcome_nonstrict_ge_counterexample :
    ∃ (z : Fin 3 → ℝ × ℝ) (β : ℝ),
      0 < β ∧ β < 1 ∧
      earlierOutcomeSel id (equalWeights 2) β z = true ∧
      ¬ ((∑ i : Fin 2, if (z i.castSucc).2 ≥ id (z (Fin.last 2)).1 then equalWeights 2 i else 0) /
          (∑ i : Fin 2, equalWeights 2 i) ≤ β) := by
  let z : Fin 3 → ℝ × ℝ := ![(0, 0), (0, 0), (0, 0)]
  refine ⟨z, (1 / 4 : ℝ), by norm_num, by norm_num, ?_, ?_⟩
  · rw [earlierOutcomePValue_eq id (equalWeights_nonneg 2) (sum_equalWeights_pos (by omega))
      (by norm_num) (by norm_num)]
    simp only [Fin.sum_univ_two, equalWeights_apply]
    norm_num [z]
  · simp only [Fin.sum_univ_two, equalWeights_apply]
    norm_num [z]

end Prop3Counterexamples

/-! ### 4. Weighted conformal $p$-value validity (`instantiation.tex:84–85`) -/

section WeightedPValueCounterexample

/-- Helper: uniform probability measure on `Equiv.Perm (Fin n)` with discrete measurable space. -/
private def permUniformMeasure (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (Equiv.Perm (Fin n)) :=
  uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))

private lemma isProbabilityMeasure_permUniform (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (permUniformMeasure n) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private lemma permUniform_exchangeableAt {α : Type*} [MeasurableSpace α] {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    (base : Fin n → α) (default : α) :
    TauCeti.Probability.ExchangeableAt (permUniformMeasure n)
      (fun k (σ : Equiv.Perm (Fin n)) ↦ if h : k < n then base (σ ⟨k, h⟩) else default) n := by
  let μ := permUniformMeasure n
  let Z : ℕ → Equiv.Perm (Fin n) → α :=
    fun k σ ↦ if h : k < n then base (σ ⟨k, h⟩) else default
  intro τ
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def]
  have hmap_right : μ.map (fun σ : Equiv.Perm (Fin n) ↦ σ * τ) = μ := by
    have hbij : Function.Bijective (fun σ : Equiv.Perm (Fin n) ↦ σ * τ) :=
      (Equiv.mulRight τ).bijective
    ext s hs
    rw [Measure.map_apply (measurable_of_finite _) hs]
    simp only [μ, permUniformMeasure, uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter,
      Measure.count_apply hs, Measure.count_apply ((measurable_of_finite _) hs),
      Set.encard_preimage_of_bijective hbij]
  have hcomp : (fun σ (i : Fin n) ↦ Z (τ i).val σ) =
      (fun σ (i : Fin n) ↦ Z i.val σ) ∘ (fun σ : Equiv.Perm (Fin n) ↦ σ * τ) := by
    funext σ i
    simp [Z, Equiv.Perm.mul_apply]
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hmap_right]

private lemma permUniform_singleton (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    (σ : Equiv.Perm (Fin n)) :
    permUniformMeasure n {σ} = ((Nat.factorial n : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [permUniformMeasure, uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter,
    Measure.count_apply (measurableSet_singleton _), Measure.count_apply MeasurableSet.univ,
    Set.encard_singleton, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  simp

/-- **Counterexample to general-weight conformal $p$-value validity (`instantiation.tex:84–85`)**:
for exchangeable `{(X_i, c_i, Y_i)}_{i=1}^2` on a genuine probability space, non-increasing score
`F(x, y) = x - y`, strictly positive weights `w = (10, 1)`, and `α = 1/11 ∈ [0, 1]`,
`P(p_2^w ≤ 1/11 ∧ Y_2 ≤ c_2) = 1/2 > 1/11`. -/
theorem weightedConformalPValue_invalid_general_weights :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : ℕ → Ω → (ℝ × ℝ) × ℝ) (F : ℝ → ℝ → ℝ) (w : Fin 2 → ℝ) (α : ℝ),
      TauCeti.Probability.ExchangeableAt μ Z 2 ∧
      (∀ i : Fin 2, Measurable (Z i.val)) ∧
      (∀ x : ℝ, Antitone (F x)) ∧
      (∀ i : Fin 2, 0 < w i) ∧
      0 ≤ α ∧ α ≤ 1 ∧
      α < μ.real {ω : Ω |
        weightedConformalPValue F w (Fin.last 1) (obsPrefix Z 1 ω) ≤ α ∧
        (Z 1 ω).2 ≤ (Z 1 ω).1.2} := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (permUniformMeasure 2) := isProbabilityMeasure_permUniform 2
  let base : Fin 2 → (ℝ × ℝ) × ℝ := ![((0, 0), 0), ((1, 0), 0)]
  let Z : ℕ → Equiv.Perm (Fin 2) → (ℝ × ℝ) × ℝ :=
    fun k σ ↦ if h : k < 2 then base (σ ⟨k, h⟩) else ((0, 0), 0)
  let F : ℝ → ℝ → ℝ := fun x y ↦ x - y
  let w : Fin 2 → ℝ := ![10, 1]
  refine ⟨Equiv.Perm (Fin 2), ⊤, permUniformMeasure 2, inferInstance, Z, F, w, (1 / 11 : ℝ),
    permUniform_exchangeableAt base ((0, 0), 0), fun _ ↦ measurable_of_finite _,
    fun x y₁ y₂ hy ↦ by dsimp [F]; linarith, fun i ↦ by fin_cases i <;> norm_num [w],
    by norm_num, by norm_num, ?_⟩
  have hset : {σ : Equiv.Perm (Fin 2) |
      weightedConformalPValue F w (Fin.last 1) (obsPrefix Z 1 σ) ≤ (1 / 11 : ℝ) ∧
      (Z 1 σ).2 ≤ (Z 1 σ).1.2} = {1} := by
    ext σ
    have hcases : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
      rcases Fin.eq_zero_or_eq_succ (σ 0) with h0 | ⟨j, h0⟩
      · left
        refine Equiv.ext fun i ↦ ?_
        fin_cases i
        · exact h0
        · have hne : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
          rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨k, h1⟩
          · exact absurd h1 hne
          · fin_cases k; exact h1
      · fin_cases j
        right
        refine Equiv.ext fun i ↦ ?_
        fin_cases i
        · simpa using h0
        · have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
          rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨k, h1⟩
          · simpa using h1
          · fin_cases k; exact absurd h1 hne
    rcases hcases with rfl | rfl
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      have herase : (Finset.univ : Finset (Fin 2)).erase (Fin.last 1) = {0} := by decide
      rw [weightedConformalPValue_def]
      norm_num [herase, obsPrefix_apply, Z, base, F, w, Fin.sum_univ_two]
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
      refine iff_of_false ?_ hne
      intro ⟨hle, _⟩
      have herase : (Finset.univ : Finset (Fin 2)).erase (Fin.last 1) = {0} := by decide
      rw [weightedConformalPValue_def] at hle
      norm_num [herase, obsPrefix_apply, Z, base, F, w, Fin.sum_univ_two] at hle
  rw [hset, Measure.real, permUniform_singleton]
  norm_num

end WeightedPValueCounterexample

/-! ### 5. Joint intended-domain non-vacuity witness for the main PEMI theorems -/

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness**: constructs a genuine non-degenerate
exchangeable 3-sample real-valued process `Z` on `Ω = Equiv.Perm (Fin 3)` (with distinct outcomes
and covariates `(0, 0), (1, 1), (2, 2)`), together with a genuinely order-dependent asymmetric
selection rule `S(Z_1, Z_2, X_3) = 𝟙{X_3 > X_1}` whose selection probability is strictly in
`(0, 1)`, demonstrating that the standing hypotheses of `thm_general_scc_full_det` are jointly
inhabited and yield a non-trivial coverage guarantee. -/
theorem nonvacuity_pemi_main_theorems :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : ℕ → Ω → ℝ × ℝ) (S : (Fin 2 → ℝ × ℝ) → ℝ → Bool) (V : (Fin 3 → ℝ × ℝ) → ℝ),
      TauCeti.Probability.ExchangeableAt μ Z 3 ∧
      (∀ i : Fin 3, Measurable (Z i.val)) ∧
      Measurable (fun p : (Fin 2 → ℝ × ℝ) × ℝ ↦ S p.1 p.2) ∧
      Measurable V ∧
      ¬ IsTrainingSymmetric S ∧
      0 < μ.real {ω | S (fun j : Fin 2 ↦ Z j.val ω) (Z 2 ω).1 = true} ∧
      μ.real {ω | S (fun j : Fin 2 ↦ Z j.val ω) (Z 2 ω).1 = true} < 1 ∧
      (μ[| {ω | S (fun j : Fin 2 ↦ Z j.val ω) (Z 2 ω).1 = true}]).real
        {ω | (Z 2 ω).2 ∈ pemiDetSetFull (liftSelectionRule S) V (Fin.last 2)
          (obsPrefix Z 2 ω) (1 / 4)} ≥ 3 / 4 := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (permUniformMeasure 3) := isProbabilityMeasure_permUniform 3
  let base : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 2)]
  let Z : ℕ → Equiv.Perm (Fin 3) → ℝ × ℝ :=
    fun k σ ↦ if h : k < 3 then base (σ ⟨k, h⟩) else (0, 0)
  let S : (Fin 2 → ℝ × ℝ) → ℝ → Bool := fun d x ↦ decide ((d 0).1 < x)
  let V : (Fin 3 → ℝ × ℝ) → ℝ := fun d ↦ |(d 2).2 - (d 0).1|
  have hexch : TauCeti.Probability.ExchangeableAt (permUniformMeasure 3) Z 3 :=
    permUniform_exchangeableAt base (0, 0)
  have hZ : ∀ i : Fin 3, Measurable (Z i.val) := fun _ ↦ measurable_of_finite _
  have hS : Measurable (fun p : (Fin 2 → ℝ × ℝ) × ℝ ↦ S p.1 p.2) := by
    have hlt : MeasurableSet {p : (Fin 2 → ℝ × ℝ) × ℝ | (p.1 0).1 < p.2} :=
      measurableSet_lt
        (measurable_fst.comp ((measurable_pi_apply (0 : Fin 2)).comp measurable_fst))
        measurable_snd
    intro A _
    rw [show A = (if true ∈ A then {true} else ∅) ∪ (if false ∈ A then {false} else ∅) by
      ext b; cases b <;> simp, Set.preimage_union]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · convert hlt using 1; ext p; simp [S]
      · simp
    · split_ifs
      · convert hlt.compl using 1; ext p; simp [S]
      · simp
  have hV : Measurable V :=
    continuous_abs.measurable.comp
      ((measurable_snd.comp (measurable_pi_apply (2 : Fin 3))).sub
        (measurable_fst.comp (measurable_pi_apply (0 : Fin 3))))
  have hnot_sym : ¬ IsTrainingSymmetric S := by
    rw [isTrainingSymmetric_iff]
    intro hsym
    have h := hsym ![(0, 0), (2, 0)] (1 : ℝ) (Equiv.swap (0 : Fin 2) 1)
    norm_num [S] at h
  have hid_mem : (1 : Equiv.Perm (Fin 3)) ∈
      {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} := by
    norm_num [S, Z, base]
  have hswap_not_mem : Equiv.swap (0 : Fin 3) 2 ∉
      {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} := by
    norm_num [S, Z, base]
  have hpos_meas : permUniformMeasure 3
      {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} ≠ 0 := by
    intro hzero
    have hle : permUniformMeasure 3 {1} ≤
        permUniformMeasure 3 {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} :=
      measure_mono (Set.singleton_subset_iff.2 hid_mem)
    rw [hzero, nonpos_iff_eq_zero, permUniform_singleton] at hle
    exact ENNReal.inv_ne_zero.2 (by norm_num) hle
  have hpos_real : 0 < (permUniformMeasure 3).real
      {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} :=
    ENNReal.toReal_pos hpos_meas (measure_ne_top _ _)
  have hlt_one : (permUniformMeasure 3).real
      {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} < 1 := by
    have hcompl_pos : 0 < (permUniformMeasure 3).real
        {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true}ᶜ := by
      have hne : permUniformMeasure 3
          {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true}ᶜ ≠ 0 := by
        intro hzero
        have hle : permUniformMeasure 3 {Equiv.swap (0 : Fin 3) 2} ≤
            permUniformMeasure 3 {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true}ᶜ :=
          measure_mono (Set.singleton_subset_iff.2 hswap_not_mem)
        rw [hzero, nonpos_iff_eq_zero, permUniform_singleton] at hle
        exact ENNReal.inv_ne_zero.2 (by norm_num) hle
      exact ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hsum := measureReal_add_measureReal_compl (μ := permUniformMeasure 3)
      (s := {σ | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true}) trivial
    rw [probReal_univ] at hsum
    linarith
  have hsel_eq : {σ : Equiv.Perm (Fin 3) | liftSelectionRule S (obsPrefix Z 2 σ) = true} =
      {σ : Equiv.Perm (Fin 3) | S (fun j : Fin 2 ↦ Z j.val σ) (Z 2 σ).1 = true} := by
    ext σ
    simp only [Set.mem_ofPred_eq, liftSelectionRule_def, obsPrefix_apply, Fin.val_castSucc,
      Fin.val_last]
  have hS_uncurry : Measurable (Function.uncurry S) := hS
  have hcov := thm_general_scc_full_det (μ := permUniformMeasure 3) (Z := Z) (n := 2)
    hexch hZ (measurable_liftSelectionRule hS_uncurry) hV (α := 1 / 4) (by norm_num)
    (by rwa [hsel_eq])
  rw [hsel_eq] at hcov
  refine ⟨Equiv.Perm (Fin 3), ⊤, permUniformMeasure 3, inferInstance, Z, S, V,
    hexch, hZ, hS, hV, hnot_sym, hpos_real, hlt_one, ?_⟩
  linarith

end NonVacuityWitness

end Papers.arxiv_2602_10018
