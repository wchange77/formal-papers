module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael
   Mitzenmacher, Shay Vargaftik, "Optimal and Near-Optimal Adaptive Vector Quantization",
   arXiv:2402.03158 (v1), https://arxiv.org/abs/2402.03158v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03158.QuiverDP

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Adaptive Stochastic Quantization and Weighted QUIVER

Formalizes weighted Adaptive Stochastic Quantization (ASQ) on `X W : EuclideanSpace ℝ (Fin d)`
with nonnegative weights `0 ≤ W i`, weighted subset optimality (`Q ⊆ coordSet X`), preprocessed
weighted prefix arrays (`α_j`, `β_j`, `γ_j`), the repaired constant-time formula and quadrangle
inequality for `C_w[k, j]`, exact weighted dynamic programming, Weighted QUIVER via SMAWK
(`24 * d * (s - 2)` queries), and unit-weight specialization to unweighted QUIVER, from
`neurips_2024.tex` (`arXiv:2402.03158v1`), under standard Lean
axioms.

## Main declarations

* `weightedAsqMSE`, `weightedAsqMeasure_mse_eq`, `asqMeasure_weighted_mse_eq`, `weightedOptMSE`,
  `exists_weighted_subset_covering_le_mse`, `exists_weighted_optimal_subset`: weighted ASQ MSE,
  expected squared error identities, subset optimality (`Q ⊆ coordSet X`), and attainment.
* `wAt`, `wPrefWeight`, `wPrefSum`, `wPrefSqSum`, `wIntervalCost`, `wIntervalCost_eq_Ioc`,
  `wIntervalCost_eq_prefix_formula`, `wIntervalCost_quadrangle`, `wIntervalCost_fin_isQuadrangle`,
  `exists_neg_weight_not_quadrangle`:
  cumulative moments (`α_j`, `β_j`, `γ_j`), constant-time `C_w[k, j]`, quadrangle inequality, and
  sharpness of weight nonnegativity `0 ≤ W i`.
* `wDpMSE`, `wDpMSE_eq_Icc_pred`, `wDpMSE_eq_weightedOptMSE`, `wQuiverRowMinima`, `wQuiverDP`,
  `wQuiverK`, `wQuiverTrace`, `wQuiverQueries`, `wQuiverDP_eq_weightedOptMSE`,
  `wQuiverTrace_correct`, `wQuiverQueries_le`: exact weighted DP, sharp `k ∈ [i - 1, j]` range,
  Weighted QUIVER via SMAWK, traceback correctness, and `24 * d * (s - 2)` query bound.
* `weightedAsqMSE_unit`, `weightedOptMSE_unit`, `wIntervalCost_unit`, `wDpMSE_unit`,
  `wQuiverDP_unit`, `wQuiverTrace_unit`: specialization to unweighted QUIVER on unit weights.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`), §8
(lines 1169–1172) and Appendix K (`\label{app:weighted}`, lines 1865–1898), where empirical
coordinate weights satisfy the standing nonnegativity convention `0 ≤ W i`; the uncompiled
`\ifalse ... \fi` draft at lines 1899–1943 is excluded.

## Formalization Notes

* Appendix K (`\label{app:weighted}`, lines 1889–1890) writes `x_j x_k (α_j - α_k) +
  (x_j - x_k)(β_j - β_k) - (γ_j - γ_k)` with two sign typos; `wIntervalCost_eq_prefix_formula`
  proves `-(x_j x_k (α_j - α_k)) + (x_j + x_k)(β_j - β_k) - (γ_j - γ_k)`.
* Inherited from the baseline DP recurrence (`neurips_2024.tex` line 405), `wDpMSE_eq_Icc_pred`
  establishes the sharp repaired lower-index range `k ∈ [i - 1, j]`.
-/

public section

namespace Papers.arxiv_2402_03158

open MeasureTheory ProbabilityTheory

section WeightedASQ

/-- Weighted mean squared error `∑ i, W i * (b_{x_i} - x_i) * (x_i - a_{x_i})` of quantizing `X`
with coordinate weights `W` using quantization set `Q`. -/
noncomputable def weightedAsqMSE {d : ℕ} (Q : Finset ℝ) (X W : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, W i * (upperQuant Q (X i) - X i) * (X i - lowerQuant Q (X i))

theorem weightedAsqMSE_def {d : ℕ} (Q : Finset ℝ) (X W : EuclideanSpace ℝ (Fin d)) :
    weightedAsqMSE Q X W =
      ∑ i : Fin d, W i * (upperQuant Q (X i) - X i) * (X i - lowerQuant Q (X i)) := by rfl

/-- Nonnegativity of `weightedAsqMSE Q X W` for covering `Q` and nonnegative weights `W`. -/
theorem weightedAsqMSE_nonneg {d : ℕ} {Q : Finset ℝ} {X W : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) (hW : ∀ i : Fin d, 0 ≤ W i) : 0 ≤ weightedAsqMSE Q X W := by
  rw [weightedAsqMSE_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi := isCoveringQ_iff.mp hQ i
  exact mul_nonneg (mul_nonneg (hW i) (sub_nonneg.mpr (le_upperQuant hi.2)))
    (sub_nonneg.mpr (lowerQuant_le hi.1))

/-- Monotonicity of `weightedAsqMSE` under enlargement `Q₁ ⊆ Q₂` for nonnegative weights `W`. -/
theorem weightedAsqMSE_le_of_subset {d : ℕ} {Q₁ Q₂ : Finset ℝ} {X W : EuclideanSpace ℝ (Fin d)}
    (hQ₁ : IsCoveringQ Q₁ X) (hW : ∀ i : Fin d, 0 ≤ W i) (hsub : Q₁ ⊆ Q₂) :
    weightedAsqMSE Q₂ X W ≤ weightedAsqMSE Q₁ X W := by
  have hQ₂ : IsCoveringQ Q₂ X := hQ₁.mono hsub
  rw [weightedAsqMSE_def, weightedAsqMSE_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi₁ := isCoveringQ_iff.mp hQ₁ i
  have hi₂ := isCoveringQ_iff.mp hQ₂ i
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sub_le_sub_right (upperQuant_le_upperQuant_of_subset hsub hi₁.2) _)
      (sub_le_sub_left (lowerQuant_le_lowerQuant_of_subset hsub hi₁.1) _)
      (sub_nonneg.mpr (lowerQuant_le hi₂.1)) (sub_nonneg.mpr (le_upperQuant hi₁.2))) (hW i)

/-- Coordinatewise weighted expected squared error identity `∑ i, W_i 𝔼[(X_i - X̂_i)^2]`. -/
theorem weightedAsqMeasure_mse_eq {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (W : EuclideanSpace ℝ (Fin d)) (hQ : IsCoveringQ Q X) :
    (∑ i : Fin d, W i *
      ∫ y, (X i - y) ^ 2 ∂sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i)) =
      weightedAsqMSE Q X W := by
  rw [weightedAsqMSE_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := isCoveringQ_iff.mp hQ i
  rw [sqMeasure_mse_eq (lowerQuant_le hi.1) (le_upperQuant hi.2), mul_assoc]

/-- Product-measure weighted expected squared error identity
`𝔼[∑ i, W_i (X_i - X̂_i)^2] = weightedAsqMSE Q X W` under `asqMeasure Q X`. -/
theorem asqMeasure_weighted_mse_eq {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (W : EuclideanSpace ℝ (Fin d)) (hQ : IsCoveringQ Q X) :
    (∫ ω, (∑ i : Fin d, W i * (X i - ω i) ^ 2) ∂asqMeasure Q X) = weightedAsqMSE Q X W := by
  rw [MeasureTheory.integral_finsetSum]
  · rw [← weightedAsqMeasure_mse_eq W hQ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, asqMeasure_def]
    have hmp := measurePreserving_eval
      (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i
    have hm : Measurable (fun y : ℝ ↦ (X i - y) ^ 2) :=
      (measurable_const.sub measurable_id).pow_const 2
    have h := integral_map (μ := Measure.pi
      (fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)))
      (φ := Function.eval i) (f := fun y : ℝ ↦ (X i - y) ^ 2)
      (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [← h]
  · intro i _
    rw [asqMeasure_def]
    have hmp := measurePreserving_eval
      (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i
    have hmem : MemLp (fun y : ℝ ↦ X i - y) 2
        (sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i)) :=
      (memLp_const (X i)).sub (sqMeasure_memLp _ _ _)
    have hmem_pi : MemLp (fun ω : Fin d → ℝ ↦ X i - ω i) 2
        (Measure.pi fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) :=
      hmem.comp_measurePreserving hmp
    exact ((memLp_two_iff_integrable_sq hmem_pi.aestronglyMeasurable).mp hmem_pi).const_mul (W i)

private lemma quant_prod_le {R : Finset ℝ} {x α β : ℝ}
    (hα : ∃ r ∈ R, α ≤ r ∧ r ≤ x) (hβ : ∃ r ∈ R, x ≤ r ∧ r ≤ β) :
    (upperQuant R x - x) * (x - lowerQuant R x) ≤ (β - x) * (x - α) := by
  obtain ⟨r₁, hr₁R, hαr₁, hr₁x⟩ := hα
  obtain ⟨r₂, hr₂R, hxr₂, hr₂β⟩ := hβ
  exact mul_le_mul (sub_le_sub_right ((upperQuant_le hr₂R hxr₂).trans hr₂β) x)
    (sub_le_sub_left (hαr₁.trans (le_lowerQuant hr₁R hr₁x)) x)
    (sub_nonneg.mpr (lowerQuant_le ⟨r₁, hr₁R, hr₁x⟩)) (sub_nonneg.mpr (hxr₂.trans hr₂β))

private lemma insert_sdiff_card_lt_w {Q C : Finset ℝ} {q t : ℝ} (hq : q ∈ Q) (hqC : q ∉ C)
    (ht : t ∈ Q.erase q ∪ C) : (insert t (Q.erase q) \ C).card < (Q \ C).card := by
  classical
  have hsub : insert t (Q.erase q) \ C ⊆ Q.erase q \ C := fun y hy ↦ by
    rcases Finset.mem_sdiff.mp hy with ⟨hy_ins, hyC⟩
    exact (Finset.mem_insert.mp hy_ins).elim
      (fun h ↦ (Finset.mem_union.mp (h ▸ ht)).elim (fun h1 ↦ Finset.mem_sdiff.mpr ⟨h1, hyC⟩)
        fun h2 ↦ False.elim (hyC h2)) fun h ↦ Finset.mem_sdiff.mpr ⟨h, hyC⟩
  have hlt : Q.erase q \ C ⊂ Q \ C := Finset.ssubset_iff_of_subset
    (fun y hy ↦ Finset.mem_sdiff.mpr ⟨Finset.erase_subset q Q (Finset.mem_sdiff.mp hy).1,
      (Finset.mem_sdiff.mp hy).2⟩) |>.mpr
    ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqC⟩, fun h ↦ Finset.notMem_erase q Q (Finset.mem_sdiff.mp h).1⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card hlt)

private lemma exists_weighted_subset_step {d : ℕ} (hd : 0 < d) (X W : EuclideanSpace ℝ (Fin d))
    (hW : ∀ i : Fin d, 0 ≤ W i) {Q : Finset ℝ} (hQ : IsCoveringQ Q X) {q : ℝ} (hq : q ∈ Q)
    (hqC : q ∉ coordSet X) :
    ∃ Q₁ : Finset ℝ, Q₁.card ≤ Q.card ∧ IsCoveringQ Q₁ X ∧
      weightedAsqMSE Q₁ X W ≤ weightedAsqMSE Q X W ∧
      (Q₁ \ coordSet X).card < (Q \ coordSet X).card := by
  classical
  let Q' := Q.erase q
  let S := Q' ∪ coordSet X
  have hS_ne : S.Nonempty := ⟨X ⟨0, hd⟩, Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨_, rfl⟩)⟩
  have hqS : q ∉ S := fun h ↦ (Finset.mem_union.mp h).elim (Finset.notMem_erase q Q) hqC
  have hcard_ins : ∀ t : ℝ, (insert t Q').card ≤ Q.card := fun t ↦ by
    have h1 : (insert t Q').card ≤ Q'.card + 1 := Finset.card_insert_le t Q'
    have h2 : Q'.card + 1 = Q.card := Finset.card_erase_add_one hq
    omega
  let a (i : Fin d) := lowerQuant Q (X i)
  let b (i : Fin d) := upperQuant Q (X i)
  have ha_mem : ∀ i, a i ∈ Q := fun i ↦ lowerQuant_mem (isCoveringQ_iff.mp hQ i).1
  have ha_le : ∀ i, a i ≤ X i := fun i ↦ lowerQuant_le (isCoveringQ_iff.mp hQ i).1
  have hb_mem : ∀ i, b i ∈ Q := fun i ↦ upperQuant_mem (isCoveringQ_iff.mp hQ i).2
  have hb_ge : ∀ i, X i ≤ b i := fun i ↦ le_upperQuant (isCoveringQ_iff.mp hQ i).2
  have hX_ne : ∀ i : Fin d, X i ≠ q := fun i h ↦ hqC (mem_coordSet_iff.mpr ⟨i, h⟩)
  by_cases hlo : ∃ t ∈ S, t ≤ q
  · by_cases hhi : ∃ t ∈ S, q ≤ t
    · have hSlo_ne : (S.filter (· < q)).Nonempty :=
        let ⟨t, htS, htq⟩ := hlo
        ⟨t, Finset.mem_filter.mpr ⟨htS, lt_of_le_of_ne htq fun h ↦ hqS (h ▸ htS)⟩⟩
      have hShi_ne : (S.filter (q < ·)).Nonempty :=
        let ⟨t, htS, hqt⟩ := hhi
        ⟨t, Finset.mem_filter.mpr ⟨htS, lt_of_le_of_ne hqt fun h ↦ hqS (h.symm ▸ htS)⟩⟩
      let l := (S.filter (· < q)).max' hSlo_ne
      let u := (S.filter (q < ·)).min' hShi_ne
      have hlS : l ∈ S := (Finset.mem_filter.mp (Finset.max'_mem _ hSlo_ne)).1
      have hlq : l < q := (Finset.mem_filter.mp (Finset.max'_mem _ hSlo_ne)).2
      have huS : u ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ hShi_ne)).1
      have hqu : q < u := (Finset.mem_filter.mp (Finset.min'_mem _ hShi_ne)).2
      have hnoS : ∀ i : Fin d, X i ≤ l ∨ u ≤ X i := fun i ↦ by
        have hiS : X i ∈ S := Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩)
        rcases lt_trichotomy (X i) q with hlt | heq | hgt
        · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hiS, hlt⟩))
        · exact False.elim (hX_ne i heq)
        · exact Or.inr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hiS, hgt⟩))
      have hcov_t : ∀ t : ℝ, l ≤ t → t ≤ u → IsCoveringQ (insert t Q') X :=
        fun t htl htu ↦ isCoveringQ_iff.mpr fun i ↦ (hnoS i).elim
          (fun hXi ↦ ⟨⟨a i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨by linarith [ha_le i], ha_mem i⟩), ha_le i⟩,
            ⟨t, Finset.mem_insert_self t Q', hXi.trans htl⟩⟩)
          (fun hXi ↦ ⟨⟨t, Finset.mem_insert_self t Q', htu.trans hXi⟩,
            ⟨b i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨by linarith [hb_ge i], hb_mem i⟩), hb_ge i⟩⟩)
      let linTerm (i : Fin d) (t : ℝ) : ℝ :=
        W i * if b i = q then (t - X i) * (X i - a i)
          else if a i = q then (b i - X i) * (X i - t) else (b i - X i) * (X i - a i)
      have hbound : ∀ t : ℝ, l ≤ t → t ≤ u →
          weightedAsqMSE (insert t Q') X W ≤ ∑ i : Fin d, linTerm i t := fun t htl htu ↦ by
        rw [weightedAsqMSE_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hW i)
        split_ifs with hbq haq
        · have hXlt : X i < q := lt_of_le_of_ne (hbq ▸ hb_ge i) (hX_ne i)
          have hXil : X i ≤ l := (hnoS i).resolve_right (by linarith)
          have ha_ins : a i ∈ insert t Q' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by linarith [ha_le i], ha_mem i⟩)
          exact quant_prod_le ⟨a i, ha_ins, le_rfl, ha_le i⟩
            ⟨t, Finset.mem_insert_self t Q', hXil.trans htl, le_rfl⟩
        · have hqlt : q < X i := lt_of_le_of_ne (haq ▸ ha_le i) (hX_ne i).symm
          have hXiu : u ≤ X i := (hnoS i).resolve_left (by linarith)
          have hb_ins : b i ∈ insert t Q' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbq, hb_mem i⟩)
          exact quant_prod_le ⟨t, Finset.mem_insert_self t Q', le_rfl, htu.trans hXiu⟩
            ⟨b i, hb_ins, hb_ge i, le_rfl⟩
        · have ha_ins : a i ∈ insert t Q' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haq, ha_mem i⟩)
          have hb_ins : b i ∈ insert t Q' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbq, hb_mem i⟩)
          exact quant_prod_le ⟨a i, ha_ins, le_rfl, ha_le i⟩ ⟨b i, hb_ins, hb_ge i, le_rfl⟩
      have hsum_aff : (u - q) * (∑ i : Fin d, linTerm i l) +
          (q - l) * (∑ i : Fin d, linTerm i u) = (u - l) * weightedAsqMSE Q X W := by
        rw [weightedAsqMSE_def]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [linTerm, a, b]; split_ifs with hbq haq
        · rw [hbq]; ring
        · rw [haq]; ring
        · ring
      have hle_min : weightedAsqMSE (insert l Q') X W ≤ weightedAsqMSE Q X W ∨
          weightedAsqMSE (insert u Q') X W ≤ weightedAsqMSE Q X W := by
        by_contra hnot; push Not at hnot
        linarith [mul_lt_mul_of_pos_left (hnot.1.trans_le (hbound l le_rfl (hlq.trans hqu).le))
          (sub_pos.mpr hqu),
          mul_lt_mul_of_pos_left (hnot.2.trans_le (hbound u (hlq.trans hqu).le le_rfl))
            (sub_pos.mpr hlq)]
      exact hle_min.elim
        (fun hml ↦ ⟨insert l Q', hcard_ins l, hcov_t l le_rfl (hlq.trans hqu).le, hml,
          insert_sdiff_card_lt_w hq hqC hlS⟩)
        (fun hmu ↦ ⟨insert u Q', hcard_ins u, hcov_t u (hlq.trans hqu).le le_rfl, hmu,
          insert_sdiff_card_lt_w hq hqC huS⟩)
    · let M := S.max' hS_ne
      have hMS : M ∈ S := Finset.max'_mem S hS_ne
      have hMq : M < q := lt_of_not_ge fun hge ↦ hhi ⟨M, hMS, hge⟩
      have hXleM : ∀ i : Fin d, X i ≤ M := fun i ↦
        Finset.le_max' S (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩))
      refine ⟨insert M Q', hcard_ins M, isCoveringQ_iff.mpr fun i ↦
        ⟨⟨a i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by linarith [ha_le i, hXleM i], ha_mem i⟩), ha_le i⟩,
          ⟨M, Finset.mem_insert_self M Q', hXleM i⟩⟩, ?_, insert_sdiff_card_lt_w hq hqC hMS⟩
      rw [weightedAsqMSE_def, weightedAsqMSE_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left (quant_prod_le ?_ ?_) (hW i)
      · exact ⟨a i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by linarith [ha_le i, hXleM i], ha_mem i⟩), le_rfl, ha_le i⟩
      · by_cases hbq : b i = q
        · exact ⟨M, Finset.mem_insert_self M Q', hXleM i, by linarith [hMq.le, hbq]⟩
        · exact ⟨b i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbq, hb_mem i⟩),
            hb_ge i, le_rfl⟩
  · let m := S.min' hS_ne
    have hmS : m ∈ S := Finset.min'_mem S hS_ne
    have hqm : q < m := lt_of_not_ge fun hle ↦ hlo ⟨m, hmS, hle⟩
    have hmleX : ∀ i : Fin d, m ≤ X i := fun i ↦
      Finset.min'_le S (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩))
    refine ⟨insert m Q', hcard_ins m, isCoveringQ_iff.mpr fun i ↦
      ⟨⟨m, Finset.mem_insert_self m Q', hmleX i⟩,
        ⟨b i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by linarith [hb_ge i, hmleX i], hb_mem i⟩), hb_ge i⟩⟩, ?_,
      insert_sdiff_card_lt_w hq hqC hmS⟩
    rw [weightedAsqMSE_def, weightedAsqMSE_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left (quant_prod_le ?_ ?_) (hW i)
    · by_cases haq : a i = q
      · exact ⟨m, Finset.mem_insert_self m Q', by linarith [hqm.le, haq], hmleX i⟩
      · exact ⟨a i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haq, ha_mem i⟩),
          le_rfl, ha_le i⟩
    · exact ⟨b i, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨by linarith [hb_ge i, hmleX i], hb_mem i⟩), hb_ge i, le_rfl⟩

private lemma exists_weighted_subset_covering_aux :
    ∀ (n d : ℕ), 0 < d → ∀ (X W : EuclideanSpace ℝ (Fin d)), (∀ i : Fin d, 0 ≤ W i) →
      ∀ (Q : Finset ℝ), (Q \ coordSet X).card = n → IsCoveringQ Q X →
      ∃ Q_sub ⊆ coordSet X, Q_sub.card ≤ Q.card ∧ IsCoveringQ Q_sub X ∧
        weightedAsqMSE Q_sub X W ≤ weightedAsqMSE Q X W := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd X W hW Q hn hQ
    by_cases hsub : Q ⊆ coordSet X
    · exact ⟨Q, hsub, le_rfl, hQ, le_rfl⟩
    · obtain ⟨q, hqQ, hqC⟩ := Finset.not_subset.mp hsub
      obtain ⟨Q₁, hcard, hcov, hmse, hlt⟩ := exists_weighted_subset_step hd X W hW hQ hqQ hqC
      obtain ⟨Q_sub, h1, h2, h3, h4⟩ :=
        ih (Q₁ \ coordSet X).card (hn ▸ hlt) d hd X W hW Q₁ rfl hcov
      exact ⟨Q_sub, h1, h2.trans hcard, h3, h4.trans hmse⟩

/-- **Weighted Subset Optimality**: for any covering `Q` and nonnegative `W`, there exists
`Q_sub ⊆ coordSet X` with `Q_sub.card ≤ Q.card`, covering `X`, and no larger weighted MSE. -/
theorem exists_weighted_subset_covering_le_mse {d : ℕ} (X W : EuclideanSpace ℝ (Fin d))
    (hW : ∀ i : Fin d, 0 ≤ W i) {Q : Finset ℝ} (hQ : IsCoveringQ Q X) :
    ∃ Q_sub ⊆ coordSet X, Q_sub.card ≤ Q.card ∧ IsCoveringQ Q_sub X ∧
      weightedAsqMSE Q_sub X W ≤ weightedAsqMSE Q X W := by
  by_cases hd : 0 < d
  · exact exists_weighted_subset_covering_aux _ d hd X W hW Q rfl hQ
  · obtain rfl : d = 0 := by omega
    exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, isCoveringQ_iff.mpr fun i ↦ Fin.elim0 i,
      by simp [weightedAsqMSE_def]⟩

/-- Optimal weighted ASQ MSE over covering quantization sets `Q` with `|Q| ≤ s`. -/
noncomputable def weightedOptMSE {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (s : ℕ) : ℝ := by
  classical
  exact sInf ((fun Q ↦ weightedAsqMSE Q X W) '' {Q : Finset ℝ | Q.card ≤ s ∧ IsCoveringQ Q X})

theorem weightedOptMSE_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    weightedOptMSE X W s = by
      classical
      exact sInf ((fun Q ↦ weightedAsqMSE Q X W) ''
        {Q : Finset ℝ | Q.card ≤ s ∧ IsCoveringQ Q X}) := by rfl

/-- Every covering `Q` of cardinality `≤ s` upper-bounds `weightedOptMSE X W s` when `0 ≤ W`. -/
theorem weightedOptMSE_le {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i)
    {s : ℕ} {Q : Finset ℝ} (hcard : Q.card ≤ s) (hQ : IsCoveringQ Q X) :
    weightedOptMSE X W s ≤ weightedAsqMSE Q X W := by
  classical
  rw [weightedOptMSE_def]; refine csInf_le ⟨0, ?_⟩ ⟨Q, ⟨hcard, hQ⟩, rfl⟩
  rintro _ ⟨Q', ⟨_, hQ'⟩, rfl⟩; exact weightedAsqMSE_nonneg hQ' hW

/-- Attainment of `weightedOptMSE X W s` by `Q_opt ⊆ coordSet X` for `0 < d`, `2 ≤ s`, `0 ≤ W`. -/
theorem exists_weighted_optimal_subset {d : ℕ} (hd : 0 < d) (X W : EuclideanSpace ℝ (Fin d))
    (hW : ∀ i : Fin d, 0 ≤ W i) {s : ℕ} (hs : 2 ≤ s) :
    ∃ Q_opt ⊆ coordSet X, Q_opt.card ≤ s ∧ IsCoveringQ Q_opt X ∧
      weightedAsqMSE Q_opt X W = weightedOptMSE X W s := by
  classical
  let F := (coordSet X).powerset.filter (fun Q ↦ Q.card ≤ s ∧ IsCoveringQ Q X)
  have hC_ne : (coordSet X).Nonempty := ⟨X ⟨0, hd⟩, mem_coordSet_iff.mpr ⟨_, rfl⟩⟩
  let minVal := (coordSet X).min' hC_ne
  let maxVal := (coordSet X).max' hC_ne
  have hQ0_mem : ({minVal, maxVal} : Finset ℝ) ∈ F := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.min'_mem _ hC_ne)
      (fun h ↦ Finset.mem_singleton.mp h ▸ Finset.max'_mem _ hC_ne),
      (Finset.card_insert_le _ _).trans (by simp; omega), isCoveringQ_iff.mpr fun i ↦ ?_⟩
    have hmem : X i ∈ coordSet X := mem_coordSet_iff.mpr ⟨i, rfl⟩
    exact ⟨⟨minVal, Finset.mem_insert_self _ _, Finset.min'_le _ _ hmem⟩,
      ⟨maxVal, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Finset.le_max' _ _ hmem⟩⟩
  obtain ⟨Q_opt, hQ_mem, hQ_inf⟩ :=
    Finset.exists_mem_eq_inf' ⟨_, hQ0_mem⟩ (fun Q ↦ weightedAsqMSE Q X W)
  rcases Finset.mem_filter.mp hQ_mem with ⟨hsubP, hcard, hcov⟩
  refine ⟨Q_opt, Finset.mem_powerset.mp hsubP, hcard, hcov,
    le_antisymm ?_ (weightedOptMSE_le hW hcard hcov)⟩
  rw [weightedOptMSE_def]
  refine le_csInf ⟨weightedAsqMSE Q_opt X W, Q_opt, ⟨hcard, hcov⟩, rfl⟩ ?_
  rintro _ ⟨Q, ⟨hQc, hQcov⟩, rfl⟩
  obtain ⟨Q_sub, hsub_C, hsub_card, hsub_cov, hsub_le⟩ :=
    exists_weighted_subset_covering_le_mse X W hW hQcov
  have hmemF : Q_sub ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_C, hsub_card.trans hQc, hsub_cov⟩
  exact (hQ_inf ▸ Finset.inf'_le (fun Q ↦ weightedAsqMSE Q X W) hmemF).trans hsub_le

end WeightedASQ

section WeightedPrefixAndCost

/-- Coordinate weight lookup `wAt W k` returning `W ⟨k, hk⟩` when `k < d` and `0` otherwise. -/
noncomputable def wAt {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  if hk : k < d then W ⟨k, hk⟩ else 0

theorem wAt_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    wAt W k = if hk : k < d then W ⟨k, hk⟩ else 0 := by rfl

@[simp]
theorem wAt_of_lt {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    wAt W k = W ⟨k, hk⟩ := by rw [wAt_def]; simp [hk]

/-- Nonnegativity of `wAt W k` when `W` has nonnegative coordinates. -/
theorem wAt_nonneg {d : ℕ} {W : EuclideanSpace ℝ (Fin d)} (hW : ∀ i : Fin d, 0 ≤ W i) (k : ℕ) :
    0 ≤ wAt W k := by rw [wAt_def]; split_ifs with hk; exacts [hW ⟨k, hk⟩, le_rfl]

/-- Preprocessed cumulative weight `α_j = ∑_{ℓ ≤ j} w_ℓ`. -/
noncomputable def wPrefWeight {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  ∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ else 0

theorem wPrefWeight_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wPrefWeight W j = ∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ else 0 := by rfl

/-- Preprocessed weighted cumulative sum `β_j = ∑_{ℓ ≤ j} w_ℓ x_ℓ`. -/
noncomputable def wPrefSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  ∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ * X ℓ else 0

theorem wPrefSum_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wPrefSum X W j = ∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ * X ℓ else 0 := by rfl

/-- Preprocessed weighted cumulative squared sum `γ_j = ∑_{ℓ ≤ j} w_ℓ x_ℓ^2`. -/
noncomputable def wPrefSqSum {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) : ℝ :=
  ∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ * X ℓ ^ 2 else 0

theorem wPrefSqSum_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wPrefSqSum X W j = ∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ * X ℓ ^ 2 else 0 := by rfl

private lemma sum_Ioc_eq_sum_fin {d : ℕ} (f : Fin d → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ ℓ : Fin d, f ℓ = g ℓ.1) {k j : ℕ} (hjd : j < d) :
    (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then f ℓ else 0) = ∑ ℓ ∈ Finset.Ioc k j, g ℓ := by
  have hfilt : (Finset.range d).filter (fun ℓ ↦ k < ℓ ∧ ℓ ≤ j) = Finset.Ioc k j := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hjd, h⟩⟩
  rw [← hfilt, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hfg ℓ]

private lemma wPref_succ_aux {d : ℕ} (f : Fin d → ℝ) {j : ℕ} (hj : j + 1 < d) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j + 1 then f ℓ else 0) =
      (∑ ℓ : Fin d, if ℓ.1 ≤ j then f ℓ else 0) + f ⟨j + 1, hj⟩ := by
  have hpoint : ∀ ℓ : Fin d, (if ℓ.1 ≤ j + 1 then f ℓ else 0) =
      (if ℓ.1 ≤ j then f ℓ else 0) + if ℓ = ⟨j + 1, hj⟩ then f ℓ else 0 := fun ℓ ↦ by
    simp only [Fin.ext_iff]; split_ifs <;> first | omega | ring
  simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma wPref_sub_eq_Ioc_aux {d : ℕ} (f : Fin d → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ ℓ : Fin d, f ℓ = g ℓ.1) {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then f ℓ else 0) - (∑ ℓ : Fin d, if ℓ.1 ≤ k then f ℓ else 0) =
      ∑ ℓ ∈ Finset.Ioc k j, g ℓ := by
  rw [← sum_Ioc_eq_sum_fin f g hfg hjd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> first | omega | ring

/-- Recurrence `α_{j + 1} = α_j + w_{j + 1}` for cumulative weights. -/
theorem wPrefWeight_succ {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < d) :
    wPrefWeight W (j + 1) = wPrefWeight W j + wAt W (j + 1) := by
  rw [wPrefWeight_def, wPrefWeight_def, wPref_succ_aux (fun ℓ ↦ W ℓ) hj, wAt_of_lt W hj]

/-- Recurrence `β_{j + 1} = β_j + w_{j + 1} x_{j + 1}` for weighted cumulative sums. -/
theorem wPrefSum_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < d) :
    wPrefSum X W (j + 1) = wPrefSum X W j + wAt W (j + 1) * xAt X (j + 1) := by
  rw [wPrefSum_def, wPrefSum_def, wPref_succ_aux (fun ℓ ↦ W ℓ * X ℓ) hj, wAt_of_lt W hj,
    xAt_of_lt X hj]

/-- Recurrence `γ_{j + 1} = γ_j + w_{j + 1} x_{j + 1}^2` for weighted squared prefix sums. -/
theorem wPrefSqSum_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j + 1 < d) :
    wPrefSqSum X W (j + 1) = wPrefSqSum X W j + wAt W (j + 1) * xAt X (j + 1) ^ 2 := by
  rw [wPrefSqSum_def, wPrefSqSum_def, wPref_succ_aux (fun ℓ ↦ W ℓ * X ℓ ^ 2) hj,
    wAt_of_lt W hj, xAt_of_lt X hj]

/-- Difference `α_j - α_k = ∑_{ℓ ∈ (k, j]} w_ℓ` for `k ≤ j < d`. -/
theorem wPrefWeight_sub_eq_Ioc {d : ℕ} (W : EuclideanSpace ℝ (Fin d)) {k j : ℕ}
    (hkj : k ≤ j) (hjd : j < d) :
    wPrefWeight W j - wPrefWeight W k = ∑ ℓ ∈ Finset.Ioc k j, wAt W ℓ := by
  rw [wPrefWeight_def, wPrefWeight_def]
  exact wPref_sub_eq_Ioc_aux (fun ℓ ↦ W ℓ) (wAt W) (fun ℓ ↦ (wAt_of_lt W ℓ.isLt).symm) hkj hjd

/-- Difference `β_j - β_k = ∑_{ℓ ∈ (k, j]} w_ℓ x_ℓ` for `k ≤ j < d`. -/
theorem wPrefSum_sub_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {k j : ℕ}
    (hkj : k ≤ j) (hjd : j < d) :
    wPrefSum X W j - wPrefSum X W k = ∑ ℓ ∈ Finset.Ioc k j, wAt W ℓ * xAt X ℓ := by
  rw [wPrefSum_def, wPrefSum_def]
  exact wPref_sub_eq_Ioc_aux (fun ℓ ↦ W ℓ * X ℓ) (fun ℓ ↦ wAt W ℓ * xAt X ℓ)
    (fun ℓ ↦ by rw [wAt_of_lt W ℓ.isLt, xAt_of_lt X ℓ.isLt]) hkj hjd

/-- Difference `γ_j - γ_k = ∑_{ℓ ∈ (k, j]} w_ℓ x_ℓ^2` for `k ≤ j < d`. -/
theorem wPrefSqSum_sub_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {k j : ℕ}
    (hkj : k ≤ j) (hjd : j < d) :
    wPrefSqSum X W j - wPrefSqSum X W k = ∑ ℓ ∈ Finset.Ioc k j, wAt W ℓ * xAt X ℓ ^ 2 := by
  rw [wPrefSqSum_def, wPrefSqSum_def]
  exact wPref_sub_eq_Ioc_aux (fun ℓ ↦ W ℓ * X ℓ ^ 2) (fun ℓ ↦ wAt W ℓ * xAt X ℓ ^ 2)
    (fun ℓ ↦ by rw [wAt_of_lt W ℓ.isLt, xAt_of_lt X ℓ.isLt]) hkj hjd

/-- Weighted interval variance cost `C_w[k, j] = ∑_{ℓ=k}^j w_ℓ (x_j - x_ℓ)(x_ℓ - x_k)`. -/
noncomputable def wIntervalCost {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (k j : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc k j, wAt W ℓ * (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k)

theorem wIntervalCost_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    wIntervalCost X W k j =
      ∑ ℓ ∈ Finset.Icc k j, wAt W ℓ * (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) := by rfl

@[simp]
theorem wIntervalCost_self {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wIntervalCost X W j j = 0 := by simp [wIntervalCost_def]

@[simp]
theorem wIntervalCost_step_zero {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    wIntervalCost X W k (k + 1) = 0 := by
  rw [wIntervalCost_def]
  have hIcc : Finset.Icc k (k + 1) = {k, k + 1} := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by omega)]; simp

/-- Half-open form `C_w[k, j] = ∑_{ℓ ∈ (k, j]} w_ℓ (x_j - x_ℓ)(x_ℓ - x_k)` for `k ≤ j`. -/
theorem wIntervalCost_eq_Ioc {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {k j : ℕ} (hkj : k ≤ j) :
    wIntervalCost X W k j =
      ∑ ℓ ∈ Finset.Ioc k j, wAt W ℓ * (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) := by
  rw [wIntervalCost_def]
  have hsplit : Finset.Icc k j = insert k (Finset.Ioc k j) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp

/-- **Repaired Constant-Time Prefix-Sum Formula for `C_w[k, j]`**:
`C_w[k, j] = -(x_j x_k (α_j - α_k)) + (x_j + x_k)(β_j - β_k) - (γ_j - γ_k)`. -/
theorem wIntervalCost_eq_prefix_formula {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {k j : ℕ}
    (hkj : k ≤ j) (hjd : j < d) :
    wIntervalCost X W k j =
      -(xAt X j * xAt X k * (wPrefWeight W j - wPrefWeight W k)) +
        (xAt X j + xAt X k) * (wPrefSum X W j - wPrefSum X W k) -
        (wPrefSqSum X W j - wPrefSqSum X W k) := by
  rw [wIntervalCost_eq_Ioc X W hkj, wPrefWeight_sub_eq_Ioc W hkj hjd,
    wPrefSum_sub_eq_Ioc X W hkj hjd, wPrefSqSum_sub_eq_Ioc X W hkj hjd]
  have hexp : ∀ ℓ : ℕ, wAt W ℓ * (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) =
      -(xAt X j * xAt X k) * wAt W ℓ + (xAt X j + xAt X k) * (wAt W ℓ * xAt X ℓ) -
        wAt W ℓ * xAt X ℓ ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Nonnegativity of `wIntervalCost X W k j` for sorted `X`, nonnegative `W`, and `j < d`. -/
theorem wIntervalCost_nonneg {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ i : Fin d, 0 ≤ W i) {k j : ℕ} (hjd : j < d) : 0 ≤ wIntervalCost X W k j := by
  rw [wIntervalCost_def]; refine Finset.sum_nonneg fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  exact mul_nonneg (mul_nonneg (wAt_nonneg hW ℓ) (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hjd)))
    (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)))

/-- Antitonicity of `wIntervalCost X W k j` in `k` for sorted `X` and nonnegative `W`. -/
theorem wIntervalCost_antitone_left {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ i : Fin d, 0 ≤ W i) {k₁ k₂ j : ℕ} (h12 : k₁ ≤ k₂) (h2j : k₂ ≤ j) (hjd : j < d) :
    wIntervalCost X W k₂ j ≤ wIntervalCost X W k₁ j := by
  rw [wIntervalCost_def, wIntervalCost_def]
  have hsub : Finset.Icc k₂ j ⊆ Finset.Icc k₁ j := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨h12.trans (Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2⟩
  refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦ ?_)
  · rw [Finset.mem_Icc] at hℓ
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (xAt_monotone hX h12 (lt_of_le_of_lt h2j hjd)) _)
      (mul_nonneg (wAt_nonneg hW ℓ) (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hjd)))
  · rw [Finset.mem_Icc] at hℓ
    exact mul_nonneg (mul_nonneg (wAt_nonneg hW ℓ) (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hjd)))
      (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)))

/-- Monotonicity of `wIntervalCost X W k j` in `j` for sorted `X` and nonnegative `W`. -/
theorem wIntervalCost_monotone_right {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ i : Fin d, 0 ≤ W i) {k j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ < d) :
    wIntervalCost X W k j₁ ≤ wIntervalCost X W k j₂ := by
  rw [wIntervalCost_def, wIntervalCost_def]
  have hsub : Finset.Icc k j₁ ⊆ Finset.Icc k j₂ := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans h12⟩
  refine (Finset.sum_le_sum fun ℓ hℓ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦ ?_)
  · rw [Finset.mem_Icc] at hℓ; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (xAt_monotone hX h12 hj₂) _)
      (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 (lt_of_le_of_lt h12 hj₂)))))
      (wAt_nonneg hW ℓ)
  · rw [Finset.mem_Icc] at hℓ
    exact mul_nonneg (mul_nonneg (wAt_nonneg hW ℓ) (sub_nonneg.mpr (xAt_monotone hX hℓ.2 hj₂)))
      (sub_nonneg.mpr (xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hj₂)))

private lemma wSum_Ioc_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ ℓ ∈ Finset.Ioc a c, f ℓ = (∑ ℓ ∈ Finset.Ioc a b, f ℓ) + ∑ ℓ ∈ Finset.Ioc b c, f ℓ := by
  have hU : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext ℓ; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  rw [hU, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [Finset.mem_Ioc] at h1 h2; omega)]

/-- **Quadrangle Inequality for `wIntervalCost`**: for sorted `X`, nonnegative weights `W`,
and `a ≤ b ≤ c ≤ e < d`, `C_w[a, c] + C_w[b, e] ≤ C_w[a, e] + C_w[b, c]`. -/
theorem wIntervalCost_quadrangle {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ i : Fin d, 0 ≤ W i) {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (hed : e < d) :
    wIntervalCost X W a c + wIntervalCost X W b e ≤
      wIntervalCost X W a e + wIntervalCost X W b c := by
  have hac : a ≤ c := hab.trans hbc
  have hbe : b ≤ e := hbc.trans hce
  rw [wIntervalCost_eq_Ioc X W hac, wIntervalCost_eq_Ioc X W hbe,
    wIntervalCost_eq_Ioc X W (hac.trans hce), wIntervalCost_eq_Ioc X W hbc,
    wSum_Ioc_split _ hab hbc, wSum_Ioc_split _ hbc hce,
    wSum_Ioc_split _ hac hce, wSum_Ioc_split _ hab hbc]
  have hxc_le_xe : xAt X c ≤ xAt X e := xAt_monotone hX hce hed
  have hxa_le_xb : xAt X a ≤ xAt X b := xAt_monotone hX hab (lt_of_le_of_lt hbe hed)
  have h1 : (∑ ℓ ∈ Finset.Ioc a b, wAt W ℓ * (xAt X c - xAt X ℓ) * (xAt X ℓ - xAt X a)) ≤
      ∑ ℓ ∈ Finset.Ioc a b, wAt W ℓ * (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X a) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (quad1
        (xAt_monotone hX (Finset.mem_Ioc.mp hℓ).1.le
          (lt_of_le_of_lt ((Finset.mem_Ioc.mp hℓ).2.trans hbe) hed)) hxc_le_xe) (wAt_nonneg hW ℓ)
  have h2 : (∑ ℓ ∈ Finset.Ioc c e, wAt W ℓ * (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X b)) ≤
      ∑ ℓ ∈ Finset.Ioc c e, wAt W ℓ * (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X a) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (quad2 hxa_le_xb (xAt_monotone hX (Finset.mem_Ioc.mp hℓ).2 hed)) (wAt_nonneg hW ℓ)
  have h3 : (∑ ℓ ∈ Finset.Ioc b c, (wAt W ℓ * (xAt X c - xAt X ℓ) * (xAt X ℓ - xAt X a) +
        wAt W ℓ * (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X b))) ≤
      ∑ ℓ ∈ Finset.Ioc b c, (wAt W ℓ * (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X a) +
        wAt W ℓ * (xAt X c - xAt X ℓ) * (xAt X ℓ - xAt X b)) :=
    Finset.sum_le_sum fun ℓ _ ↦ by
      have hq := mul_le_mul_of_nonneg_left (quad3 (xAt X ℓ) hxa_le_xb hxc_le_xe) (wAt_nonneg hW ℓ)
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at hq
      linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  linarith

/-- On `Fin d`, `wIntervalCost X W` satisfies `Optimization.IsQuadrangle` for `Monotone X`,
`0 ≤ W`. -/
theorem wIntervalCost_fin_isQuadrangle {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) :
    Optimization.IsQuadrangle (fun a b : Fin d ↦ wIntervalCost X W a.1 b.1) :=
  fun _ _ _ e hab hbc hce ↦ wIntervalCost_quadrangle hX hW hab hbc hce e.isLt

end WeightedPrefixAndCost

section WeightedDPAndQuiver

/-- Exact weighted dynamic programming table `wDpMSE X W i j` on `{0, ..., j}`. -/
noncomputable def wDpMSE {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → ℝ
  | 0, _ | 1, _ => 0
  | 2, j => wIntervalCost X W 0 j
  | i + 1, j => (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
      (fun k ↦ wDpMSE X W i k + wIntervalCost X W k j)

@[simp]
theorem wDpMSE_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wDpMSE X W 2 j = wIntervalCost X W 0 j := by rfl

theorem wDpMSE_succ_eq_inf' {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i)
    (j : ℕ) : wDpMSE X W (i + 1) j =
      (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
        (fun k ↦ wDpMSE X W i k + wIntervalCost X W k j) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

/-- Any transition `k ≤ j` upper-bounds `wDpMSE X W (i + 1) j`. -/
theorem wDpMSE_le_of_step {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i)
    {k j : ℕ} (hkj : k ≤ j) : wDpMSE X W (i + 1) j ≤ wDpMSE X W i k + wIntervalCost X W k j := by
  rw [wDpMSE_succ_eq_inf' X W hi j]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkj⟩)

/-- `wDpMSE` is monotonically non-increasing in the budget `i ≥ 2`. -/
theorem wDpMSE_antitone_level {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {i₁ i₂ : ℕ}
    (hi₁ : 2 ≤ i₁) (h12 : i₁ ≤ i₂) (j : ℕ) : wDpMSE X W i₂ j ≤ wDpMSE X W i₁ j := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact ((wDpMSE_le_of_step X W (hi₁.trans hm) le_rfl).trans (by simp)).trans ih

/-- Nonnegativity of `wDpMSE X W i j` for sorted `X`, nonnegative `W`, `2 ≤ i`, and `j < d`. -/
theorem wDpMSE_nonneg {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ ℓ : Fin d, 0 ≤ W ℓ) {i j : ℕ} (hi : 2 ≤ i) (hj : j < d) : 0 ≤ wDpMSE X W i j := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩; clear hi
  induction n generalizing j with
  | zero => rw [wDpMSE_two]; exact wIntervalCost_nonneg hX hW hj
  | succ n ih =>
    rw [wDpMSE_succ_eq_inf' X W (by omega : 2 ≤ n + 2) j]
    exact (Finset.le_inf'_iff _ _).mpr fun k hk ↦
      add_nonneg (ih (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hj)) (wIntervalCost_nonneg hX hW hj)

/-- On any prefix of length `k + 1 ≤ i`, `i` quantization values achieve zero weighted error. -/
theorem wDpMSE_zero_of_lt {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ ℓ : Fin d, 0 ≤ W ℓ) : ∀ {i : ℕ}, 2 ≤ i → ∀ {k : ℕ}, k < i → k < d →
      wDpMSE X W i k = 0 := by
  intro i hi; obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
  induction m with
  | zero =>
    intro k hk _; rw [wDpMSE_two]; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  | succ m ih =>
    intro k hk hkd; refine le_antisymm ?_ (wDpMSE_nonneg hX hW (by omega) hkd)
    rcases eq_or_ne k 0 with rfl | hk_pos
    · exact (wDpMSE_le_of_step X W (by omega : 2 ≤ m + 2) le_rfl).trans
        (by rw [ih (by omega) hkd, wIntervalCost_self, add_zero])
    · have hstep := wDpMSE_le_of_step X W (by omega : 2 ≤ m + 2) (Nat.sub_le k 1)
      have hcost : wIntervalCost X W (k - 1) k = 0 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact wIntervalCost_step_zero X W (k - 1)
      rwa [ih (by omega) (lt_of_le_of_lt (Nat.sub_le k 1) hkd), hcost, zero_add] at hstep

/-- **Repaired Weighted DP Recurrence**: minimizing over `k ∈ [0, j]` equals `k ∈ [i - 1, j]`. -/
theorem wDpMSE_eq_Icc_pred {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ ℓ : Fin d, 0 ≤ W ℓ) {i j : ℕ} (hi : 2 ≤ i) (hij : i - 1 ≤ j) (hjd : j < d) :
    wDpMSE X W (i + 1) j = (Finset.Icc (i - 1) j).inf' ⟨i - 1, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
      (fun k ↦ wDpMSE X W i k + wIntervalCost X W k j) := by
  rw [wDpMSE_succ_eq_inf' X W hi j]
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun k hk ↦
    Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Icc.mp hk).2⟩))
    ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk; by_cases hkm : i - 1 ≤ k
  · exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hkm, hk.2⟩)
  · linarith [wDpMSE_zero_of_lt hX hW hi (show i - 1 < i by omega) (lt_of_le_of_lt hij hjd),
      wDpMSE_zero_of_lt hX hW hi (show k < i by omega) (lt_of_le_of_lt hk.2 hjd),
      wIntervalCost_antitone_left hX hW (show k ≤ i - 1 by omega) hij hjd,
      Finset.inf'_le (s := Finset.Icc (i - 1) j)
        (f := fun r ↦ wDpMSE X W i r + wIntervalCost X W r j) (Finset.mem_Icc.mpr ⟨le_rfl, hij⟩)]

private lemma weighted_prefix_insert_eq {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (W : EuclideanSpace ℝ (Fin d)) (hX : Monotone X) {k j : ℕ} (hkj : k ≤ j) (hjd : j < d)
    {Q : Finset ℝ} (hx0 : xAt X 0 ∈ Q) (hQk : xAt X k ∈ Q) (hQ_le : ∀ q ∈ Q, q ≤ xAt X k)
    (hkj_lt : xAt X k < xAt X j) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        W ℓ * (upperQuant (insert (xAt X j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (xAt X j) Q) (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        W ℓ * (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        wIntervalCost X W k j := by
  let Q' := insert (xAt X j) Q
  rw [wIntervalCost_eq_Ioc X W hkj, ← sum_Ioc_eq_sum_fin
    (fun ℓ ↦ W ℓ * (xAt X j - X ℓ) * (X ℓ - xAt X k))
    (fun ℓ ↦ wAt W ℓ * (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k))
    (fun ℓ ↦ by rw [wAt_of_lt W ℓ.isLt, xAt_of_lt X ℓ.isLt]) hjd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓk : ℓ.1 ≤ k
  · have hnk : ¬ k < ℓ.1 := not_lt.mpr hℓk
    simp only [hℓk, hℓk.trans hkj, hnk, false_and, ↓reduceIte, add_zero]
    rw [mul_assoc, mul_assoc]; congr 1
    have hX0 : xAt X 0 ≤ X ℓ := xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt
    have hXk : X ℓ ≤ xAt X k :=
      xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hℓk (lt_of_le_of_lt hkj hjd)
    have hupp : upperQuant Q' (X ℓ) = upperQuant Q (X ℓ) := by
      refine le_antisymm (upperQuant_le_upperQuant_of_subset (Finset.subset_insert _ _)
        ⟨xAt X k, hQk, hXk⟩) ?_
      have hne : ∃ r ∈ Q', X ℓ ≤ r := ⟨xAt X k, Finset.mem_insert_of_mem hQk, hXk⟩
      rcases Finset.mem_insert.mp (upperQuant_mem hne) with heq | hmQ
      · rw [heq]; exact (upperQuant_le hQk hXk).trans hkj_lt.le
      · exact upperQuant_le hmQ (le_upperQuant hne)
    have hlow : lowerQuant Q' (X ℓ) = lowerQuant Q (X ℓ) := by
      refine le_antisymm ?_ (lowerQuant_le_lowerQuant_of_subset (Finset.subset_insert _ _)
        ⟨xAt X 0, hx0, hX0⟩)
      have hne : ∃ r ∈ Q', r ≤ X ℓ := ⟨xAt X 0, Finset.mem_insert_of_mem hx0, hX0⟩
      rcases Finset.mem_insert.mp (lowerQuant_mem hne) with heq | hmQ
      · exact False.elim ((hXk.trans_lt hkj_lt).not_ge (heq ▸ lowerQuant_le hne))
      · exact le_lowerQuant hmQ (lowerQuant_le hne)
    rw [hupp, hlow]
  · by_cases hℓj : ℓ.1 ≤ j
    · have hkℓ : k < ℓ.1 := Nat.lt_of_not_ge hℓk
      simp only [hℓk, hℓj, hkℓ, and_self, ↓reduceIte, zero_add]
      rw [mul_assoc, mul_assoc]; congr 1
      have hxk_le : xAt X k ≤ X ℓ := xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hkℓ.le ℓ.isLt
      have hle_xj : X ℓ ≤ xAt X j := xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hℓj hjd
      rcases eq_or_lt_of_le hxk_le with h_eqk | h_ltk
      · rw [lowerQuant_eq_self (h_eqk ▸ Finset.mem_insert_of_mem hQk), ← h_eqk]; ring
      · rcases eq_or_lt_of_le hle_xj with h_eqj | h_ltj
        · rw [upperQuant_eq_self (h_eqj.symm ▸ Finset.mem_insert_self (xAt X j) Q), h_eqj]; ring
        · have hlow : lowerQuant Q' (X ℓ) = xAt X k := by
            refine le_antisymm ?_ (le_lowerQuant (Finset.mem_insert_of_mem hQk) h_ltk.le)
            have hne : ∃ r ∈ Q', r ≤ X ℓ := ⟨xAt X k, Finset.mem_insert_of_mem hQk, h_ltk.le⟩
            rcases Finset.mem_insert.mp (lowerQuant_mem hne) with h_eq | hmQ
            · exact False.elim (h_ltj.not_ge (h_eq ▸ lowerQuant_le hne))
            · exact hQ_le _ hmQ
          have hupp : upperQuant Q' (X ℓ) = xAt X j := by
            refine le_antisymm (upperQuant_le (Finset.mem_insert_self _ _) h_ltj.le) ?_
            have hne : ∃ r ∈ Q', X ℓ ≤ r := ⟨xAt X j, Finset.mem_insert_self _ _, h_ltj.le⟩
            rcases Finset.mem_insert.mp (upperQuant_mem hne) with h_eq | hmQ
            · rw [h_eq]
            · exact False.elim (h_ltk.not_ge ((le_upperQuant hne).trans (hQ_le _ hmQ)))
          rw [hlow, hupp]
    · simp [hℓk, hℓj]

private lemma weighted_prefix_insert_le {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) {k j : ℕ} (hkj : k ≤ j) (hjd : j < d)
    {Q : Finset ℝ} (hx0 : xAt X 0 ∈ Q) (hxk : xAt X k ∈ Q) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        W ℓ * (upperQuant (insert (xAt X j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (xAt X j) Q) (X ℓ)) else 0) ≤
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        W ℓ * (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        wIntervalCost X W k j := by
  rw [wIntervalCost_eq_Ioc X W hkj, ← sum_Ioc_eq_sum_fin
    (fun ℓ ↦ W ℓ * (xAt X j - X ℓ) * (X ℓ - xAt X k))
    (fun ℓ ↦ wAt W ℓ * (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k))
    (fun ℓ ↦ by rw [wAt_of_lt W ℓ.isLt, xAt_of_lt X ℓ.isLt]) hjd, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  by_cases hℓk : ℓ.1 ≤ k
  · have hnk : ¬ k < ℓ.1 := not_lt.mpr hℓk
    simp only [hℓk, hℓk.trans hkj, hnk, false_and, ↓reduceIte, add_zero]
    rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left (quant_prod_le ?_ ?_) (hW ℓ)
    · have h0 : ∃ q ∈ Q, q ≤ X ℓ :=
        ⟨xAt X 0, hx0, xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt⟩
      exact ⟨lowerQuant Q (X ℓ), Finset.mem_insert_of_mem (lowerQuant_mem h0), le_rfl,
        lowerQuant_le h0⟩
    · have hk : ∃ q ∈ Q, X ℓ ≤ q :=
        ⟨xAt X k, hxk, xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hℓk (lt_of_le_of_lt hkj hjd)⟩
      exact ⟨upperQuant Q (X ℓ), Finset.mem_insert_of_mem (upperQuant_mem hk), le_upperQuant hk,
        le_rfl⟩
  · by_cases hℓj : ℓ.1 ≤ j
    · have hkℓ : k < ℓ.1 := Nat.lt_of_not_ge hℓk
      simp only [hℓk, hℓj, hkℓ, and_self, ↓reduceIte, zero_add]
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (quant_prod_le
        ⟨xAt X k, Finset.mem_insert_of_mem hxk, le_rfl,
          xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hkℓ.le ℓ.isLt⟩
        ⟨xAt X j, Finset.mem_insert_self _ _,
          xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hℓj hjd, le_rfl⟩) (hW ℓ)
    · simp [hℓk, hℓj]

private lemma wPrefix_zero_zero {d : ℕ} (hd : 0 < d) (X W : EuclideanSpace ℝ (Fin d)) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ 0 then
      W ℓ * (upperQuant {xAt X 0} (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant {xAt X 0} (X ℓ)) else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · have hℓ0 : ℓ = ⟨0, hd⟩ := Fin.ext (show ℓ.1 = 0 by omega)
    have hX0 : X ℓ = xAt X 0 := by rw [hℓ0, xAt_of_lt X hd]
    simp [hX0]
  · rfl

private lemma wDpMSE_le_prefix_mse {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ ℓ : Fin d, 0 ≤ W ℓ) :
    ∀ (n i j : ℕ) (Q : Finset ℝ), Q.card = n → 2 ≤ i → j < d →
      Q ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ j)).image X →
      Q.card ≤ i → xAt X 0 ∈ Q → xAt X j ∈ Q →
      wDpMSE X W i j ≤ ∑ ℓ : Fin d, if ℓ.1 ≤ j then
        W ℓ * (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0 := by
  classical
  intro n; induction n with
  | zero => intro _ _ Q hcard _ _ _ _ hx0 _; rw [Finset.card_eq_zero.mp hcard] at hx0; simp at hx0
  | succ n ih =>
    intro i j Q hcard hi hjd hsub hci hx0 hxj
    have h0d : 0 < d := lt_of_le_of_lt (Nat.zero_le j) hjd
    rcases eq_or_lt_of_le (xAt_monotone hX (Nat.zero_le j) hjd) with h0j_eq | h0j_lt
    · have hcost0 : wIntervalCost X W 0 j = 0 := by
        rw [wIntervalCost_def]; refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Icc] at hℓ
        have h1 := xAt_monotone hX hℓ.1 (lt_of_le_of_lt hℓ.2 hjd)
        rw [le_antisymm ((xAt_monotone hX hℓ.2 hjd).trans h0j_eq.symm.le) h1, h0j_eq]; ring
      refine ((wDpMSE_antitone_level X W le_rfl hi j).trans_eq (by rw [wDpMSE_two, hcost0])).trans
        (Finset.sum_nonneg fun ℓ _ ↦ ?_)
      split_ifs with hℓj
      · exact mul_nonneg (mul_nonneg (hW ℓ) (sub_nonneg.mpr (le_upperQuant
          ⟨xAt X j, hxj, xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX hℓj hjd⟩)))
          (sub_nonneg.mpr (lowerQuant_le
            ⟨xAt X 0, hx0, xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt⟩))
      · exact le_rfl
    · let Q_prev := Q.erase (xAt X j)
      have hQp_card : Q_prev.card = n := by rw [Finset.card_erase_of_mem hxj, hcard]; omega
      have hx0_p : xAt X 0 ∈ Q_prev := Finset.mem_erase.mpr ⟨h0j_lt.ne, hx0⟩
      have hQp_ne : Q_prev.Nonempty := ⟨xAt X 0, hx0_p⟩
      have hn_pos : 1 ≤ n := hQp_card ▸ Finset.card_pos.mpr hQp_ne
      by_cases hn1 : n = 1
      · have hQp_eq : ({xAt X 0} : Finset ℝ) = Q_prev :=
          Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx0_p)
            (by rw [hQp_card, hn1, Finset.card_singleton])
        have hcost := weighted_prefix_insert_eq W hX (Nat.zero_le j) hjd
          (Finset.mem_singleton_self (xAt X 0)) (Finset.mem_singleton_self (xAt X 0))
          (fun q hq ↦ (Finset.mem_singleton.mp hq).le) h0j_lt
        have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = Q := by
          rw [hQp_eq, Finset.insert_erase hxj]
        rw [hpair, wPrefix_zero_zero h0d X W, zero_add] at hcost
        exact (wDpMSE_antitone_level X W le_rfl hi j).trans (by rw [wDpMSE_two, hcost])
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have hi'2 : 2 ≤ i' := by omega
        let q_max := Q_prev.max' hQp_ne
        have hqmax_mem : q_max ∈ Q_prev := Finset.max'_mem Q_prev hQp_ne
        obtain ⟨k_fin, hk_filt, hXk⟩ :=
          Finset.mem_image.mp (hsub (Finset.erase_subset _ _ hqmax_mem))
        have hkj : k_fin.1 ≤ j := (Finset.mem_filter.mp hk_filt).2
        have hxat_k : xAt X k_fin.1 = q_max := by rw [xAt_of_lt X k_fin.isLt, hXk]
        have hkx_lt : xAt X k_fin.1 < xAt X j := lt_of_le_of_ne (xAt_monotone hX hkj hjd)
          (hxat_k.symm ▸ Finset.ne_of_mem_erase hqmax_mem)
        have hsub_p : Q_prev ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ k_fin.1)).image X := by
          intro q hq
          obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp (hsub (Finset.erase_subset _ _ hq))
          by_cases hle : ℓ.1 ≤ k_fin.1
          · exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
          · have heq : X ℓ = q_max := le_antisymm (Finset.le_max' Q_prev _ hq)
              (hXk ▸ hX (Fin.mk_le_mk.mpr (Nat.lt_of_not_ge hle).le))
            exact Finset.mem_image.mpr ⟨k_fin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
              hXk.trans heq.symm⟩
        have ih_p := ih i' k_fin.1 Q_prev hQp_card hi'2 k_fin.isLt hsub_p (by omega) hx0_p
          (hxat_k ▸ hqmax_mem)
        have hsplit := weighted_prefix_insert_eq W hX hkj hjd hx0_p (hxat_k ▸ hqmax_mem)
          (fun q hq ↦ hxat_k ▸ Finset.le_max' Q_prev q hq) hkx_lt
        rw [Finset.insert_erase hxj] at hsplit; linarith [wDpMSE_le_of_step X W hi'2 hkj]

/-- Single-level SMAWK row-minima computation `K_w[i, ·]` for Weighted QUIVER. -/
noncomputable def wQuiverRowMinima {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    List ℕ := by
  classical
  exact Optimization.smawkRowMinima (Optimization.dpMatrix dp (wIntervalCost X W) 0)
    (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))

theorem wQuiverRowMinima_def {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    wQuiverRowMinima X W dp = by
      classical
      exact Optimization.smawkRowMinima (Optimization.dpMatrix dp (wIntervalCost X W) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) := by rfl

/-- Weighted QUIVER dynamic programming table `DP_w[i, j]` computed via `wQuiverRowMinima`. -/
noncomputable def wQuiverDP {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → ℝ
  | 0, _ | 1, _ => 0
  | 2, j => wIntervalCost X W 0 j
  | i + 1, j =>
    let mins := wQuiverRowMinima X W (wQuiverDP X W i)
    let k := if h : j < mins.length then mins[j] else 0
    wQuiverDP X W i k + wIntervalCost X W k j

/-- Optimal predecessor index `K_w[i, j]` stored by Weighted QUIVER. -/
noncomputable def wQuiverK {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → ℕ
  | 0, _ | 1, _ | 2, _ => 0
  | i + 1, j =>
    let mins := wQuiverRowMinima X W (wQuiverDP X W i)
    if h : j < mins.length then mins[j] else 0

@[simp]
theorem wQuiverDP_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wQuiverDP X W 2 j = wIntervalCost X W 0 j := by rfl

theorem wQuiverDP_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    wQuiverDP X W (i + 1) j = wQuiverDP X W i (wQuiverK X W (i + 1) j) +
      wIntervalCost X W (wQuiverK X W (i + 1) j) j := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

theorem wQuiverK_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    wQuiverK X W (i + 1) j = let mins := wQuiverRowMinima X W (wQuiverDP X W i)
      if h : j < mins.length then mins[j] else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

/-- Weighted QUIVER traceback reconstruction of the quantization set `Q` for budget `s` at `j`. -/
noncomputable def wQuiverTrace {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → Finset ℝ
  | 0, _ => ∅
  | 1, j => {xAt X j}
  | 2, j => {xAt X 0, xAt X j}
  | s + 1, j => insert (xAt X j) (wQuiverTrace X W s (wQuiverK X W (s + 1) j))

@[simp]
theorem wQuiverTrace_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    wQuiverTrace X W 2 j = {xAt X 0, xAt X j} := by rfl

theorem wQuiverTrace_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    wQuiverTrace X W (s + 1) j =
      insert (xAt X j) (wQuiverTrace X W s (wQuiverK X W (s + 1) j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; rfl

/-- Total transition-matrix entry queries performed by Weighted QUIVER up to level `s`. -/
noncomputable def wQuiverQueries {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | i + 1 => wQuiverQueries X W i + by
      classical
      exact Optimization.smawkQueries
        (Optimization.dpMatrix (wQuiverDP X W i) (wIntervalCost X W) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))

@[simp]
theorem wQuiverQueries_two {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) :
    wQuiverQueries X W 2 = 0 := by rfl

theorem wQuiverQueries_succ {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) :
    wQuiverQueries X W (i + 1) = wQuiverQueries X W i + by
      classical
      exact Optimization.smawkQueries
        (Optimization.dpMatrix (wQuiverDP X W i) (wIntervalCost X W) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

private lemma wIntervalCost_quadrangle_pred {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) :
    ∀ ⦃a b c e : ℕ⦄, 0 ≤ a → a ≤ b → b ≤ c → c ≤ e → e ≤ d - 1 →
      wIntervalCost X W a c + wIntervalCost X W b e ≤
        wIntervalCost X W a e + wIntervalCost X W b c :=
  fun _ _ _ _ _ hab hbc hce hed ↦
    wIntervalCost_quadrangle hX hW hab hbc hce (lt_of_le_of_lt hed (Nat.sub_lt hd Nat.one_pos))

/-- Exact output length of `wQuiverRowMinima X W dp` for nonempty sorted `X` and `0 ≤ W`. -/
theorem wQuiverRowMinima_length {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) (dp : ℕ → ℝ) :
    (wQuiverRowMinima X W dp).length = d := by
  classical
  rw [wQuiverRowMinima_def, bounded_quadrangle_smawkRowMinima_length
    (wIntervalCost_quadrangle_pred hd hX hW) dp (Nat.zero_le (d - 1))]; omega

/-- Correctness of one Weighted QUIVER SMAWK step `wQuiverK X W (i + 1) j`. -/
theorem wQuiverK_spec {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ ℓ : Fin d, 0 ≤ W ℓ) {i j : ℕ} (hi : 2 ≤ i) (hj : j < d) :
    wQuiverK X W (i + 1) j ≤ j ∧
      (∀ k ∈ Finset.Icc 0 j, wQuiverDP X W i (wQuiverK X W (i + 1) j) +
          wIntervalCost X W (wQuiverK X W (i + 1) j) j ≤
        wQuiverDP X W i k + wIntervalCost X W k j) ∧
      wQuiverDP X W (i + 1) j =
        (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
          (fun k ↦ wQuiverDP X W i k + wIntervalCost X W k j) := by
  classical
  have hd : 0 < d := Nat.zero_lt_of_lt hj
  have hstep := bounded_quadrangle_dp_step_eq_smawk
    (wIntervalCost_quadrangle_pred hd hX hW) (wQuiverDP X W i) (Nat.zero_le (d - 1))
  obtain ⟨hk_range, hk_opt, hk_inf⟩ := hstep.2.2 j (Nat.zero_le j) (Nat.le_pred_of_lt hj)
  have hlen := wQuiverRowMinima_length hd hX hW (wQuiverDP X W i)
  have hjl : j < (wQuiverRowMinima X W (wQuiverDP X W i)).length := by omega
  have hk_eq : wQuiverK X W (i + 1) j =
      (Optimization.smawkRowMinima
        (Optimization.dpMatrix (wQuiverDP X W i) (wIntervalCost X W) 0)
        (Optimization.natRangeList 0 (d - 1))
        (Optimization.natRangeList 0 (d - 1)))[j - 0]'(by
          rw [bounded_quadrangle_smawkRowMinima_length
            (wIntervalCost_quadrangle_pred hd hX hW) (wQuiverDP X W i) (Nat.zero_le (d - 1))]
          omega) := by
    rw [wQuiverK_succ X W hi j]; dsimp only; split_ifs
    · simp only [wQuiverRowMinima_def, Nat.sub_zero]
  rw [← hk_eq] at hk_range hk_opt hk_inf
  exact ⟨hk_range.2, hk_opt, by rw [wQuiverDP_succ X W hi j, hk_inf]⟩

/-- Equivalence between `wQuiverDP X W i j` and `wDpMSE X W i j` for `2 ≤ i` and `j < d`. -/
theorem wQuiverDP_eq_wDpMSE {d : ℕ} {X W : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    (hW : ∀ ℓ : Fin d, 0 ≤ W ℓ) :
    ∀ {i j : ℕ}, 2 ≤ i → j < d → wQuiverDP X W i j = wDpMSE X W i j := by
  intro i j hi hj; obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
  induction m generalizing j with
  | zero => rw [wQuiverDP_two, wDpMSE_two]
  | succ m ih =>
    have hi2 : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, (wQuiverK_spec hX hW hi2 hj).2.2,
      wDpMSE_succ_eq_inf' X W hi2 j]
    exact Finset.inf'_congr _ rfl fun k hk ↦ by
      rw [ih (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hj)]

/-- Cardinality bound `(wQuiverTrace X W s j).card ≤ s` for `2 ≤ s`. -/
theorem wQuiverTrace_card_le {d : ℕ} (X W : EuclideanSpace ℝ (Fin d)) :
    ∀ (s j : ℕ), 2 ≤ s → (wQuiverTrace X W s j).card ≤ s := by
  intro s j hs; obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; clear hs
  induction m generalizing j with
  | zero => rw [wQuiverTrace_two]; exact (Finset.card_insert_le _ _).trans (by simp)
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, wQuiverTrace_succ X W (by omega : 2 ≤ m + 2)]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

private lemma wQuiverTrace_end_le {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) {s : ℕ} (hs : 2 ≤ s) :
    wQuiverTrace X W s (d - 1) ⊆ coordSet X ∧
      IsCoveringQ (wQuiverTrace X W s (d - 1)) X ∧
      weightedAsqMSE (wQuiverTrace X W s (d - 1)) X W ≤ wQuiverDP X W s (d - 1) := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  have h_inv : ∀ (i : ℕ), 2 ≤ i → ∀ (j : ℕ), j < d →
      wQuiverTrace X W i j ⊆ coordSet X ∧
        xAt X 0 ∈ wQuiverTrace X W i j ∧ xAt X j ∈ wQuiverTrace X W i j ∧
        (∑ ℓ : Fin d, if ℓ.1 ≤ j then W ℓ * (upperQuant (wQuiverTrace X W i j) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (wQuiverTrace X W i j) (X ℓ)) else 0) ≤ wQuiverDP X W i j := by
    intro i hi; obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
    induction m with
    | zero =>
      intro j hj; rw [wQuiverTrace_two, wQuiverDP_two]
      have hsub : ({xAt X 0, xAt X j} : Finset ℝ) ⊆ coordSet X := fun q hq ↦
        (Finset.mem_insert.mp hq).elim
          (fun h ↦ by rw [h, xAt_of_lt X hd]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩)
          (fun h ↦ by
            rw [Finset.mem_singleton.mp h, xAt_of_lt X hj]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩)
      have h0 := weighted_prefix_insert_le hX hW (Nat.zero_le j) hj
        (Finset.mem_singleton_self (xAt X 0)) (Finset.mem_singleton_self (xAt X 0))
      have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = {xAt X 0, xAt X j} := by
        ext x; simp [or_comm]
      rw [hpair, wPrefix_zero_zero hd X W, zero_add] at h0
      exact ⟨hsub, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h0⟩
    | succ m ih =>
      intro j hj; have hi2 : 2 ≤ m + 2 := by omega
      obtain ⟨hkj, _, _⟩ := wQuiverK_spec hX hW hi2 hj
      obtain ⟨hsub_k, hx0_k, hxk_k, hsum_k⟩ :=
        ih (wQuiverK X W (m + 3) j) (lt_of_le_of_lt hkj hj)
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, wQuiverTrace_succ X W hi2 j,
        wQuiverDP_succ X W hi2 j]
      refine ⟨fun q hq ↦ (Finset.mem_insert.mp hq).elim
        (fun h ↦ by rw [h, xAt_of_lt X hj]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩) (hsub_k ·),
        Finset.mem_insert_of_mem hx0_k, Finset.mem_insert_self _ _, ?_⟩
      linarith [weighted_prefix_insert_le hX hW hkj hj hx0_k hxk_k]
  obtain ⟨hsub, hx0, hxd, hsum⟩ := h_inv s hs (d - 1) hd1
  refine ⟨hsub, isCoveringQ_iff.mpr fun ℓ ↦
    ⟨⟨xAt X 0, hx0, xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt⟩,
      ⟨xAt X (d - 1), hxd,
        xAt_of_lt X ℓ.isLt ▸ xAt_monotone hX (Nat.le_pred_of_lt ℓ.isLt) hd1⟩⟩, ?_⟩
  have h_eq : (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
      W ℓ * (upperQuant (wQuiverTrace X W s (d - 1)) (X ℓ) - X ℓ) *
        (X ℓ - lowerQuant (wQuiverTrace X W s (d - 1)) (X ℓ)) else 0) =
      weightedAsqMSE (wQuiverTrace X W s (d - 1)) X W := by
    rw [weightedAsqMSE_def]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hle : ℓ.1 ≤ d - 1 := Nat.le_pred_of_lt ℓ.isLt; simp [hle]
  rwa [h_eq] at hsum

/-- **Optimality Equivalence of the Weighted Dynamic Program**:
`wDpMSE X W s (d - 1) = weightedOptMSE X W s`. -/
theorem wDpMSE_eq_weightedOptMSE {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) {s : ℕ} (hs : 2 ≤ s) :
    wDpMSE X W s (d - 1) = weightedOptMSE X W s := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  obtain ⟨_, hcov_tr, hmse_tr⟩ := wQuiverTrace_end_le hd hX hW hs
  have hopt_le : weightedOptMSE X W s ≤ wDpMSE X W s (d - 1) :=
    (weightedOptMSE_le hW (wQuiverTrace_card_le X W s (d - 1) hs) hcov_tr).trans
      (hmse_tr.trans_eq (wQuiverDP_eq_wDpMSE hX hW hs hd1))
  obtain ⟨Q_opt, hsub_opt, hcard_opt, hcov_opt, hmse_opt⟩ :=
    exists_weighted_optimal_subset hd X W hW hs
  have hQopt_sub : Q_opt ⊆ (Finset.univ.filter (fun ℓ : Fin d ↦ ℓ.1 ≤ d - 1)).image X :=
    fun q hq ↦ let ⟨ℓ, hℓ⟩ := mem_coordSet_iff.mp (hsub_opt hq)
      Finset.mem_image.mpr
        ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_pred_of_lt ℓ.isLt⟩, hℓ⟩
  have hx0_opt : xAt X 0 ∈ Q_opt := by
    obtain ⟨q, hq, hqx⟩ := (isCoveringQ_iff.mp hcov_opt ⟨0, hd⟩).1
    obtain ⟨ℓ, rfl⟩ := mem_coordSet_iff.mp (hsub_opt hq)
    rwa [← show X ℓ = xAt X 0 by
      rw [xAt_of_lt X hd]; exact le_antisymm hqx (hX (Fin.mk_le_mk.mpr (Nat.zero_le ℓ.1)))]
  have hxd_opt : xAt X (d - 1) ∈ Q_opt := by
    obtain ⟨q, hq, hxq⟩ := (isCoveringQ_iff.mp hcov_opt ⟨d - 1, hd1⟩).2
    obtain ⟨ℓ, rfl⟩ := mem_coordSet_iff.mp (hsub_opt hq)
    have hle_d : X ℓ ≤ X ⟨d - 1, hd1⟩ := hX (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ℓ.isLt))
    rwa [← show X ℓ = xAt X (d - 1) by rw [xAt_of_lt X hd1]; exact le_antisymm hle_d hxq]
  refine le_antisymm ?_ hopt_le
  have h_eq : (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
      W ℓ * (upperQuant Q_opt (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q_opt (X ℓ)) else 0) =
      weightedAsqMSE Q_opt X W := by
    rw [weightedAsqMSE_def]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hle : ℓ.1 ≤ d - 1 := Nat.le_pred_of_lt ℓ.isLt; simp [hle]
  rw [← hmse_opt, ← h_eq]
  exact wDpMSE_le_prefix_mse hX hW Q_opt.card s (d - 1) Q_opt rfl hs hd1 hQopt_sub
    hcard_opt hx0_opt hxd_opt

/-- Optimality equivalence of Weighted QUIVER:
`wQuiverDP X W s (d - 1) = weightedOptMSE X W s`. -/
theorem wQuiverDP_eq_weightedOptMSE {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) {s : ℕ} (hs : 2 ≤ s) :
    wQuiverDP X W s (d - 1) = weightedOptMSE X W s := by
  rw [wQuiverDP_eq_wDpMSE hX hW hs (Nat.sub_lt hd Nat.one_pos),
    wDpMSE_eq_weightedOptMSE hd hX hW hs]

/-- **Correctness of Weighted QUIVER Traceback**: `wQuiverTrace X W s (d - 1)` is optimal. -/
theorem wQuiverTrace_correct {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) {s : ℕ} (hs : 2 ≤ s) :
    wQuiverTrace X W s (d - 1) ⊆ coordSet X ∧
      (wQuiverTrace X W s (d - 1)).card ≤ s ∧
      IsCoveringQ (wQuiverTrace X W s (d - 1)) X ∧
      weightedAsqMSE (wQuiverTrace X W s (d - 1)) X W = weightedOptMSE X W s := by
  obtain ⟨hsub, hcov, hmse⟩ := wQuiverTrace_end_le hd hX hW hs
  have hcard := wQuiverTrace_card_le X W s (d - 1) hs
  exact ⟨hsub, hcard, hcov, le_antisymm
    (hmse.trans_eq (wQuiverDP_eq_weightedOptMSE hd hX hW hs)) (weightedOptMSE_le hW hcard hcov)⟩

/-- **Linear Query Complexity of Weighted QUIVER**: at most `24 * d * (s - 2)` queries. -/
theorem wQuiverQueries_le {d : ℕ} (hd : 0 < d) {X W : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (hW : ∀ i : Fin d, 0 ≤ W i) {s : ℕ} (hs : 2 ≤ s) :
    wQuiverQueries X W s ≤ 24 * d * (s - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; clear hs
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, wQuiverQueries_succ X W hi]
    have hstep : by
          classical
          exact Optimization.smawkQueries
            (Optimization.dpMatrix (wQuiverDP X W (m + 2)) (wIntervalCost X W) 0)
            (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) ≤
          24 * (d - 1 + 1 - 0) := by
      classical
      exact (bounded_quadrangle_dp_step_eq_smawk
        (wIntervalCost_quadrangle_pred hd hX hW) (wQuiverDP X W (m + 2))
        (Nat.zero_le (d - 1))).2.1
    rw [show d - 1 + 1 - 0 = d by omega] at hstep
    rw [show m + 2 - 2 = m by omega] at ih
    rw [show m + 1 + 2 - 2 = m + 1 by omega]
    exact (Nat.add_le_add ih hstep).trans_eq (by ring)

end WeightedDPAndQuiver

section UnitWeightSpecialization

/-- Unit-weight specialization of `weightedAsqMSE` to unweighted `asqMSE`. -/
theorem weightedAsqMSE_unit {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    weightedAsqMSE Q X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) = asqMSE Q X := by
  simp [weightedAsqMSE_def, asqMSE_def]

/-- Unit-weight specialization of `weightedOptMSE` to unweighted `optMSE`. -/
theorem weightedOptMSE_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    weightedOptMSE X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) s = optMSE X s := by
  classical simp_rw [weightedOptMSE_def, optMSE_def, weightedAsqMSE_unit]

/-- Unit-weight specialization of `wIntervalCost` to unweighted `intervalCost`. -/
theorem wIntervalCost_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    wIntervalCost X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) k j = intervalCost X k j := by
  rw [wIntervalCost_def, intervalCost_def]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  by_cases hℓd : ℓ < d
  · rw [wAt_of_lt _ hℓd]; simp
  · rw [xAt_def X j, xAt_def X ℓ]
    simp [show ¬ j < d from fun hj ↦ hℓd (lt_of_le_of_lt (Finset.mem_Icc.mp hℓ).2 hj), hℓd]

/-- Unit-weight specialization of `wQuiverRowMinima` to `quiverRowMinima`. -/
theorem wQuiverRowMinima_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    wQuiverRowMinima X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) dp = quiverRowMinima X dp := by
  rw [wQuiverRowMinima_def, quiverRowMinima_def,
    show wIntervalCost X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) = intervalCost X from
      funext fun k ↦ funext (wIntervalCost_unit X k)]

private lemma wQuiverK_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ)
    (hdp : wQuiverDP X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) i = quiverDP X i) :
    wQuiverK X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) (i + 1) j = quiverK X (i + 1) j := by
  rw [wQuiverK_succ _ _ hi, quiverK_succ _ hi, hdp, wQuiverRowMinima_unit]

/-- Unit-weight specialization of `wDpMSE` to `dpMSE` for budgets `2 ≤ i`. -/
theorem wDpMSE_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    wDpMSE X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) i j = dpMSE X i j := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
  induction m generalizing j with
  | zero => rw [wDpMSE_two, dpMSE_two, wIntervalCost_unit]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, wDpMSE_succ_eq_inf' _ _ (by omega),
      dpMSE_succ_eq_inf' _ (by omega)]
    exact Finset.inf'_congr _ rfl fun k _ ↦ by rw [ih, wIntervalCost_unit]

/-- Unit-weight specialization of `wQuiverDP` to `quiverDP` for budgets `2 ≤ i`. -/
theorem wQuiverDP_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    wQuiverDP X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) i j = quiverDP X i j := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
  induction m generalizing j with
  | zero => rw [wQuiverDP_two, quiverDP_two, wIntervalCost_unit]
  | succ m ih =>
    have hi2 : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, wQuiverDP_succ _ _ hi2, quiverDP_succ _ hi2,
      wQuiverK_unit X hi2 j (funext ih), ih, wIntervalCost_unit]

/-- Unit-weight specialization of `wQuiverTrace` to `quiverTrace` for budgets `2 ≤ s`. -/
theorem wQuiverTrace_unit {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    wQuiverTrace X (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) s j = quiverTrace X s j := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; clear hs
  induction m generalizing j with
  | zero => rw [wQuiverTrace_two, quiverTrace_two]
  | succ m ih =>
    have hs2 : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, wQuiverTrace_succ _ _ hs2, quiverTrace_succ _ hs2,
      wQuiverK_unit X hs2 j (funext (wQuiverDP_unit X hs2)), ih]

/-- **Sharpness of Weight Nonnegativity**: if a coordinate weight is negative, `wIntervalCost X W`
need not satisfy the quadrangle inequality even for strictly increasing `X`. -/
theorem exists_neg_weight_not_quadrangle :
    ∃ (X W : EuclideanSpace ℝ (Fin 3)), StrictMono X ∧
      wIntervalCost X W 0 2 + wIntervalCost X W 1 1 <
        wIntervalCost X W 0 1 + wIntervalCost X W 1 2 := by
  refine ⟨WithLp.toLp 2 (fun i : Fin 3 ↦ (i.1 : ℝ)),
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i.1 = 1 then (-1 : ℝ) else 0), ?_, ?_⟩
  · intro i j hij
    exact Nat.cast_lt.mpr hij
  · have hI02 : Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
    have hI01 : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    have hI12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hI11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    simp only [wIntervalCost_def, hI02, hI01, hI12, hI11]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
      Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton, wAt_def, xAt_def]
    norm_num

end UnitWeightSpecialization

end Papers.arxiv_2402_03158

end
