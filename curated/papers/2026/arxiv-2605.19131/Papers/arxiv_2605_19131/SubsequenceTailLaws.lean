module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2605_19131.RuntimeLimit

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Subsequence Runtime Limit Laws and Asymmetric Tail Bounds

This module proves **Corollary 1.5**, **Lemma 1.6**, constructive subsequence existence for
every `(x, y) ∈ [0, 1)²`, and
full-`ℤ` support of the subsequence limit law from Section 1 of Julian Becker and Konstantinos
Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`),
together with unconditional non-degenerate joint-hypothesis witnesses for `3`-majority (`m = 2`)
and `5`-majority (`m = 3`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.exists_strictMono_fract_convergent`: constructive strictly increasing
  subsequence `(n_i)` realizing any fractional-part target `(x, y) ∈ [0, 1) × [0, 1)`.
* `Papers.arxiv_2605_19131.tendsto_measureReal_runtime_sub_floor_ge_along`,
  `tendstoInDistribution_runtime_sub_floor_int_along`, and
  `tendstoInDistribution_runtime_sub_floor_along`: **Corollary 1.5**.
* `Papers.arxiv_2605_19131.measureReal_limit_runtime_eq_pos`: full support on `ℤ` of the
  limiting runtime fluctuation law (`main.tex:121`).
* `Papers.arxiv_2605_19131.exists_limit_runtime_tail_bounds_auxH`: **Lemma 1.6**.
* `Papers.arxiv_2605_19131.subsequenceTailLaws_kMajUpdate_three_witness` and
  `subsequenceTailLaws_kMajUpdate_five_witness`: unconditional joint-hypothesis witnesses for
  `3`-majority (`m = 2`) and `5`-majority (`m = 3`).

## Source correspondence

* Section 1 (`main.tex:121, 304–325`).
* Section 2.4–2.5 (`main.tex:658–706`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### Constructive Subsequence Witness for Every `(x, y) ∈ [0, 1) × [0, 1)` -/

private lemma exists_strictMono_subseq_of_tendsto_atTop {v : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (v ∘ φ) := by
  classical
  have hex : ∀ k n : ℕ, ∃ j : ℕ, k < j ∧ n < v j := fun k n ↦
    ((eventually_gt_atTop k).and (hv.eventually (eventually_gt_atTop n))).exists
  let step : ℕ → ℕ := fun k ↦ Nat.find (hex k (v k))
  have hstep_gt : ∀ k, k < step k ∧ v k < v (step k) := fun k ↦ Nat.find_spec (hex k (v k))
  let φ : ℕ → ℕ := fun i ↦ step^[i] 0
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦ by
    dsimp only [φ]
    rw [Function.iterate_succ_apply']
    exact (hstep_gt _).1
  have hvφ_strict : StrictMono (v ∘ φ) := strictMono_nat_of_lt_succ fun i ↦ by
    dsimp only [φ, Function.comp_apply]
    rw [Function.iterate_succ_apply']
    exact (hstep_gt _).2
  exact ⟨φ, hφ_strict, hvφ_strict⟩

private lemma tendsto_fract_of_sandwich_int {a : ℕ → ℝ} {z : ℕ → ℤ} {c : ℝ}
    (hc : c ∈ Ico (0 : ℝ) 1) {δ : ℕ → ℝ} (hδ_nn : ∀ᶠ k in atTop, 0 ≤ δ k)
    (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hlo : ∀ᶠ k in atTop, (z k : ℝ) + c ≤ a k)
    (hhi : ∀ᶠ k in atTop, a k ≤ (z k : ℝ) + c + δ k) :
    Tendsto (fun k : ℕ ↦ Int.fract (a k)) atTop (𝓝 c) := by
  have hlt1 : ∀ᶠ k in atTop, c + δ k < 1 :=
    (Tendsto.add (tendsto_const_nhds (x := c)) hδ_tend).eventually
      (Iio_mem_nhds (by rw [add_zero]; exact hc.2 : c + 0 < 1))
  have heq : (fun k : ℕ ↦ Int.fract (a k)) =ᶠ[atTop] fun k ↦ a k - (z k : ℝ) := by
    filter_upwards [hlo, hhi, hlt1] with k hk_lo hk_hi hk_lt
    have hfl : ⌊a k⌋ = z k := Int.floor_eq_iff.mpr
      ⟨by linarith [hc.1], by linarith [hk_lt]⟩
    dsimp only [Int.fract]
    rw [hfl]
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (Tendsto.add (tendsto_const_nhds (x := c)) hδ_tend)) ?_ ?_).congr' heq.symm
  · filter_upwards [hlo] with k hk; linarith
  · filter_upwards [hhi, hδ_nn] with k hk _; linarith

/-- Constructive non-vacuity witness for **Corollary 1.5** (`\label{cor: main 1}`,
`main.tex:304–315`): for every integer `m ≥ 2`, slope `γ > 1`, and pair `(x, y) ∈ [0, 1) × [0, 1)`,
there exists a strictly increasing sequence `nseq : ℕ → ℕ` along which `{(1/2) log_γ n_i} → x`
and `{log_m ln n_i} → y`. -/
theorem exists_strictMono_fract_convergent {m : ℕ} (hm : 2 ≤ m) {γ : ℝ} (hγ : 1 < γ)
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃ nseq : ℕ → ℕ, StrictMono nseq ∧
      Tendsto (fun i : ℕ ↦ Int.fract ((1 / 2) * Real.logb γ (nseq i : ℝ))) atTop (𝓝 x) ∧
      Tendsto (fun i : ℕ ↦ Int.fract (Real.logb (m : ℝ) (Real.log (nseq i : ℝ)))) atTop (𝓝 y) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  let T : ℕ → ℝ := fun k ↦ (m : ℝ) ^ ((k : ℝ) + y)
  let j : ℕ → ℕ := fun k ↦ ⌈T k / (2 * Real.log γ)⌉₊ + 1
  let E : ℕ → ℝ := fun k ↦ γ ^ (2 * ((j k : ℝ) + x))
  let v : ℕ → ℕ := fun k ↦ ⌈E k⌉₊
  have hT_pos : ∀ k, 0 < T k := fun k ↦ Real.rpow_pos_of_pos hm_pos _
  have hT_atTop : Tendsto T atTop atTop := by
    have hpow : Tendsto (fun k : ℕ ↦ (m : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hm1
    refine tendsto_atTop_mono (fun k ↦ ?_) hpow
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith [hy.1])
  have hE_ge1 : ∀ k, 1 ≤ E k := fun k ↦ by
    dsimp only [E]
    have hexp_nn : 0 ≤ 2 * ((j k : ℝ) + x) := by positivity [hx.1]
    exact Real.one_le_rpow hγ.le hexp_nn
  have hj_sandwich : ∀ k, T k ≤ 2 * Real.log γ * ((j k : ℝ) + x) ∧
      2 * Real.log γ * ((j k : ℝ) + x) ≤ T k + 2 * Real.log γ * (2 + x) := fun k ↦ by
    have hc_lo : T k / (2 * Real.log γ) ≤ (⌈T k / (2 * Real.log γ)⌉₊ : ℝ) := Nat.le_ceil _
    have hc_hi : (⌈T k / (2 * Real.log γ)⌉₊ : ℝ) < T k / (2 * Real.log γ) + 1 :=
      Nat.ceil_lt_add_one (by positivity [hT_pos k])
    have hj_cast : (j k : ℝ) = (⌈T k / (2 * Real.log γ)⌉₊ : ℝ) + 1 := by
      dsimp only [j]; push_cast; rfl
    have hmul_lo := mul_le_mul_of_nonneg_left hc_lo (by positivity : 0 ≤ 2 * Real.log γ)
    have hmul_hi := mul_lt_mul_of_pos_left hc_hi (by positivity : 0 < 2 * Real.log γ)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul_lo
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at hmul_hi
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ 2 * Real.log γ * (1 + x) := by positivity [hx.1]
      linarith [show 2 * Real.log γ * ((j k : ℝ) + x) =
        2 * Real.log γ * (⌈T k / (2 * Real.log γ)⌉₊ : ℝ) + 2 * Real.log γ * (1 + x) by
          rw [hj_cast]; ring]
    · linarith [show 2 * Real.log γ * ((j k : ℝ) + x) =
        2 * Real.log γ * (⌈T k / (2 * Real.log γ)⌉₊ : ℝ) + 2 * Real.log γ * (1 + x) by
          rw [hj_cast]; ring, hlogγ_pos]
  have hE_atTop : Tendsto E atTop atTop := by
    have hexp_T : Tendsto (fun k ↦ Real.exp (T k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hT_atTop
    refine tendsto_atTop_mono (fun k ↦ ?_) hexp_T
    dsimp only [E]
    rw [Real.rpow_def_of_pos hγ_pos]
    exact Real.exp_le_exp.mpr (by linarith [(hj_sandwich k).1])
  have hv_atTop : Tendsto v atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hE_atTop.eventually (eventually_ge_atTop (b : ℝ)))
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle : (b : ℝ) ≤ (v k : ℝ) := (hK k hk).trans (Nat.le_ceil _)
    exact_mod_cast hle
  -- Fractional-part convergence for `(1 / 2) * log_γ (v k)`:
  let δ_x : ℕ → ℝ := fun k ↦ (1 / 2) * Real.logb γ (1 + (E k)⁻¹)
  have hδx_tend : Tendsto δ_x atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun k ↦ (E k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hE_atTop
    have hc : ContinuousAt (fun u : ℝ ↦ (1 / 2) * Real.logb γ u) 1 :=
      continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).div_const _)
    dsimp only [δ_x]
    simpa [Function.comp_def, Real.logb_one] using hc.tendsto.comp
      (by simpa using (Tendsto.add (tendsto_const_nhds (x := (1 : ℝ))) hinv0))
  have hfract_v_x : Tendsto (fun k : ℕ ↦ Int.fract ((1 / 2) * Real.logb γ (v k : ℝ)))
      atTop (𝓝 x) := by
    refine tendsto_fract_of_sandwich_int (z := fun k ↦ (j k : ℤ)) hx ?_ hδx_tend ?_ ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have hpos : 0 < E k := lt_of_lt_of_le zero_lt_one (hE_ge1 k)
      exact mul_nonneg (by norm_num) (Real.logb_nonneg hγ (by linarith [inv_nonneg.mpr hpos.le]))
    · refine Eventually.of_forall fun k ↦ ?_
      have hEk_pos : 0 < E k := lt_of_lt_of_le zero_lt_one (hE_ge1 k)
      have hle_v : E k ≤ (v k : ℝ) := Nat.le_ceil _
      have hlog_E : (1 / 2) * Real.logb γ (E k) = (j k : ℝ) + x := by
        dsimp only [E]
        rw [Real.logb_rpow hγ_pos hγ.ne']
        ring
      rw [Int.cast_natCast, ← hlog_E]
      exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hγ hEk_pos hle_v) (by norm_num)
    · refine Eventually.of_forall fun k ↦ ?_
      have hEk_pos : 0 < E k := lt_of_lt_of_le zero_lt_one (hE_ge1 k)
      have hv_pos : 0 < (v k : ℝ) := hEk_pos.trans_le (Nat.le_ceil _)
      have hv_le : (v k : ℝ) ≤ E k * (1 + (E k)⁻¹) := by
        have hlt : (v k : ℝ) < E k + 1 := Nat.ceil_lt_add_one hEk_pos.le
        rw [mul_add, mul_one, mul_inv_cancel₀ hEk_pos.ne']
        exact hlt.le
      have hlog_prod : (1 / 2) * Real.logb γ (E k * (1 + (E k)⁻¹)) =
          (j k : ℝ) + x + δ_x k := by
        rw [Real.logb_mul hEk_pos.ne' (by positivity)]
        dsimp only [E, δ_x]
        rw [Real.logb_rpow hγ_pos hγ.ne']
        ring
      rw [Int.cast_natCast, ← hlog_prod]
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le hγ hv_pos hv_le) (by norm_num)
  -- Fractional-part convergence for `log_m (ln (v k))`:
  let C_add : ℝ := 2 * Real.log γ * (2 + x) + Real.log 2
  have hC_add_pos : 0 < C_add := by
    dsimp only [C_add]
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 ≤ x := hx.1
    positivity
  let δ_y : ℕ → ℝ := fun k ↦ Real.logb (m : ℝ) (1 + C_add / T k)
  have hδy_tend : Tendsto δ_y atTop (𝓝 0) := by
    have hdiv0 : Tendsto (fun k ↦ C_add / T k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hT_atTop
    have hc : ContinuousAt (fun u : ℝ ↦ Real.logb (m : ℝ) u) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const _
    dsimp only [δ_y]
    simpa [Function.comp_def, Real.logb_one] using hc.tendsto.comp
      (by simpa using (Tendsto.add (tendsto_const_nhds (x := (1 : ℝ))) hdiv0))
  have hfract_v_y : Tendsto (fun k : ℕ ↦ Int.fract (Real.logb (m : ℝ) (Real.log (v k : ℝ))))
      atTop (𝓝 y) := by
    refine tendsto_fract_of_sandwich_int (z := fun k ↦ (k : ℤ)) hy ?_ hδy_tend ?_ ?_
    · refine Eventually.of_forall fun k ↦ ?_
      have hpos : 0 < T k := hT_pos k
      exact Real.logb_nonneg hm1 (by linarith [div_nonneg hC_add_pos.le hpos.le])
    · refine Eventually.of_forall fun k ↦ ?_
      have hEk_pos : 0 < E k := lt_of_lt_of_le zero_lt_one (hE_ge1 k)
      have hlog_v_ge : T k ≤ Real.log (v k : ℝ) := by
        have h1 : Real.log (E k) ≤ Real.log (v k : ℝ) :=
          Real.log_le_log hEk_pos (Nat.le_ceil _)
        have h2 : Real.log (E k) = 2 * Real.log γ * ((j k : ℝ) + x) := by
          dsimp only [E]
          rw [Real.log_rpow hγ_pos]; ring
        linarith [(hj_sandwich k).1]
      have hlogb_T : Real.logb (m : ℝ) (T k) = (k : ℝ) + y := by
        dsimp only [T]; exact Real.logb_rpow hm_pos hm1.ne'
      rw [Int.cast_natCast, ← hlogb_T]
      exact Real.logb_le_logb_of_le hm1 (hT_pos k) hlog_v_ge
    · refine Eventually.of_forall fun k ↦ ?_
      have hEk_ge1 : 1 ≤ E k := hE_ge1 k
      have hEk_pos : 0 < E k := zero_lt_one.trans_le hEk_ge1
      have hv_pos : 0 < (v k : ℝ) := hEk_pos.trans_le (Nat.le_ceil _)
      have hv_le_2E : (v k : ℝ) ≤ 2 * E k := by
        have hlt : (v k : ℝ) < E k + 1 := Nat.ceil_lt_add_one hEk_pos.le
        linarith
      have hlog_v_le : Real.log (v k : ℝ) ≤ T k * (1 + C_add / T k) := by
        have h1 : Real.log (v k : ℝ) ≤ Real.log (2 * E k) := Real.log_le_log hv_pos hv_le_2E
        have h2 : Real.log (2 * E k) = Real.log 2 + 2 * Real.log γ * ((j k : ℝ) + x) := by
          rw [Real.log_mul two_ne_zero hEk_pos.ne']
          dsimp only [E]
          rw [Real.log_rpow hγ_pos]; ring
        have hTk_ne : (T k) ≠ 0 := (hT_pos k).ne'
        have hexpand : T k * (1 + C_add / T k) = T k + C_add := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hTk_ne]
        rw [hexpand]; dsimp only [C_add]
        linarith [(hj_sandwich k).2]
      have hlog_v_pos : 0 < Real.log (v k : ℝ) := by
        have h1 : Real.log (E k) ≤ Real.log (v k : ℝ) := Real.log_le_log hEk_pos (Nat.le_ceil _)
        have h2 : Real.log (E k) = 2 * Real.log γ * ((j k : ℝ) + x) := by
          dsimp only [E]; rw [Real.log_rpow hγ_pos]; ring
        linarith [(hj_sandwich k).1, hT_pos k]
      have hlogb_prod : Real.logb (m : ℝ) (T k * (1 + C_add / T k)) =
          (k : ℝ) + y + δ_y k := by
        rw [Real.logb_mul (hT_pos k).ne' (by positivity)]
        dsimp only [T, δ_y]
        rw [Real.logb_rpow hm_pos hm1.ne']
      rw [Int.cast_natCast, ← hlogb_prod]
      exact Real.logb_le_logb_of_le hm1 hlog_v_pos hlog_v_le
  obtain ⟨φ, hφ_strict, hvφ_strict⟩ := exists_strictMono_subseq_of_tendsto_atTop hv_atTop
  exact ⟨v ∘ φ, hvφ_strict, hfract_v_x.comp hφ_strict.tendsto_atTop,
    hfract_v_y.comp hφ_strict.tendsto_atTop⟩

/-! ### Convergence in Distribution on `ℤ` from Pointwise Upper Tails -/

private lemma int_measureReal_eq_sub_tails {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (W : α → ℤ) (hW : AEMeasurable W ν) (s : ℤ) :
    ν.real {a | W a = s} = ν.real {a | s ≤ W a} - ν.real {a | s + 1 ≤ W a} := by
  have hdisj : Disjoint {a : α | W a = s} {a : α | s + 1 ≤ W a} :=
    Set.disjoint_left.2 fun a h1 h2 ↦ by
      rw [mem_ofPred_eq] at h1 h2; omega
  have hunion : {a : α | W a = s} ∪ {a : α | s + 1 ≤ W a} = {a : α | s ≤ W a} := by
    ext a; simp only [mem_union, mem_ofPred_eq]; omega
  have hsum := measureReal_union₀ (μ := ν) (s := {a : α | W a = s})
    (t := {a : α | s + 1 ≤ W a})
    (hW.nullMeasurable (measurableSet_Ici (a := s + 1))) hdisj.aedisjoint
  rw [hunion] at hsum; linarith

private lemma int_measureReal_notMem_Icc_eq_tails {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (W : α → ℤ) (hW : AEMeasurable W ν) (K : ℕ) :
    ν.real {a | W a ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} =
      ν.real {a | (K : ℤ) + 1 ≤ W a} + (1 - ν.real {a | -(K : ℤ) ≤ W a}) := by
  have hpart : {a : α | W a ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} =
      {a | (K : ℤ) + 1 ≤ W a} ∪ ({a | -(K : ℤ) ≤ W a})ᶜ := by
    ext a; simp only [Finset.coe_Icc, mem_Icc, mem_ofPred_eq, mem_union, mem_compl_iff]; omega
  have hdisj : Disjoint {a : α | (K : ℤ) + 1 ≤ W a} ({a : α | -(K : ℤ) ≤ W a})ᶜ :=
    Set.disjoint_left.2 fun a h1 h2 ↦ h2 (by
      rw [mem_ofPred_eq] at h1 ⊢; omega)
  have hnull_lo : NullMeasurableSet {a : α | -(K : ℤ) ≤ W a} ν :=
    hW.nullMeasurable (measurableSet_Ici (a := -(K : ℤ)))
  rw [hpart, measureReal_union₀ hnull_lo.compl hdisj.aedisjoint,
    probReal_compl_eq_one_sub₀ hnull_lo]

private lemma int_trunc_integral_bound {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (W : α → ℤ) (hW : AEMeasurable W ν) (F : ℤ →ᵇ ℝ) (K : ℕ) :
    |(∫ a, F (W a) ∂ν) -
        ∑ s ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ν.real {a | W a = s} * F s| ≤
      ‖F‖ * ν.real {a | W a ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} := by
  set S_K : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let f_in : α → ℝ := fun a ↦ ∑ s ∈ S_K, ({b : α | W b = s} : Set α).indicator (fun _ ↦ F s) a
  have hf_in_pair : ∀ T : Finset ℤ,
      Integrable (fun a ↦ ∑ s ∈ T, ({b : α | W b = s} : Set α).indicator (fun _ ↦ F s) a) ν ∧
      (∫ a, (∑ s ∈ T, ({b : α | W b = s} : Set α).indicator (fun _ ↦ F s) a) ∂ν) =
        ∑ s ∈ T, ν.real {a | W a = s} * F s := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert s T hnot ih =>
      have hs_null : NullMeasurableSet {b : α | W b = s} ν :=
        hW.nullMeasurable (measurableSet_singleton s)
      have hs_int : Integrable (({b : α | W b = s} : Set α).indicator (fun _ ↦ F s)) ν :=
        (integrable_const (F s)).indicator₀ hs_null
      have hfn_eq : (fun a ↦ ∑ t ∈ insert s T,
            ({b : α | W b = t} : Set α).indicator (fun _ ↦ F t) a) =
          (fun a ↦ ({b : α | W b = s} : Set α).indicator (fun _ ↦ F s) a +
            ∑ t ∈ T, ({b : α | W b = t} : Set α).indicator (fun _ ↦ F t) a) := by
        ext a; exact Finset.sum_insert hnot
      rw [hfn_eq]
      refine ⟨hs_int.add ih.1, ?_⟩
      rw [integral_add hs_int ih.1, Finset.sum_insert hnot, ih.2,
        integral_indicator₀ hs_null, setIntegral_const, smul_eq_mul]
  obtain ⟨hf_in_int, hf_in_eq_sum⟩ := hf_in_pair S_K
  have hF_int : Integrable (fun a ↦ F (W a)) ν :=
    Integrable.of_bound (F.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun a ↦ F.norm_coe_le_norm (W a))
  rw [← hf_in_eq_sum, ← integral_sub hF_int hf_in_int, ← Real.norm_eq_abs]
  let out_set : Set α := {a | W a ∉ (S_K : Set ℤ)}
  have hout_null : NullMeasurableSet out_set ν :=
    (hW.nullMeasurable (MeasurableSet.of_discrete (s := (S_K : Set ℤ)))).compl
  have hpt_le : ∀ a : α, ‖F (W a) - f_in a‖ ≤ out_set.indicator (fun _ ↦ ‖F‖) a := fun a ↦ by
    by_cases hmem : W a ∈ S_K
    · have hfin_eq : f_in a = F (W a) := by
        dsimp only [f_in]
        rw [Finset.sum_eq_single (W a)]
        · simp [Set.indicator_of_mem]
        · intro s _ hs; simp [Set.indicator_of_notMem, hs.symm]
        · intro hn; exact absurd hmem hn
      have hnot_out : a ∉ out_set := by simp [out_set, hmem]
      rw [hfin_eq, sub_self, norm_zero, Set.indicator_of_notMem hnot_out]
    · have hfin_zero : f_in a = 0 := by
        dsimp only [f_in]
        refine Finset.sum_eq_zero fun s hs ↦ Set.indicator_of_notMem ?_ _
        intro hEq; exact hmem (hEq ▸ hs)
      have hin_out : a ∈ out_set := by simp [out_set, hmem]
      rw [hfin_zero, sub_zero, Set.indicator_of_mem hin_out]
      exact F.norm_coe_le_norm (W a)
  calc ‖∫ a, F (W a) - f_in a ∂ν‖
      ≤ ∫ a, ‖F (W a) - f_in a‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ a, out_set.indicator (fun _ ↦ ‖F‖) a ∂ν :=
        integral_mono (hF_int.sub hf_in_int).norm
          ((integrable_const ‖F‖).indicator₀ hout_null) hpt_le
    _ = ‖F‖ * ν.real out_set := by
        rw [integral_indicator₀ hout_null, setIntegral_const, smul_eq_mul, mul_comm]

private lemma tendstoInDistribution_int_of_tendsto_tail {Ω : ℕ → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {U : ∀ i, Ω i → ℤ} {V : Ω' → ℤ}
    (hU : ∀ i, AEMeasurable (U i) (μ i)) (hV : AEMeasurable V μ')
    (htail : ∀ s : ℤ,
      Tendsto (fun i : ℕ ↦ (μ i).real {ω | s ≤ U i ω}) atTop (𝓝 (μ'.real {ω' | s ≤ V ω'}))) :
    TendstoInDistribution U atTop V μ μ' := by
  have hpmf : ∀ s : ℤ,
      Tendsto (fun i : ℕ ↦ (μ i).real {ω | U i ω = s}) atTop (𝓝 (μ'.real {ω' | V ω' = s})) :=
    fun s ↦ by
      have hcongr : (fun i : ℕ ↦ (μ i).real {ω | U i ω = s}) =
          fun i ↦ (μ i).real {ω | s ≤ U i ω} - (μ i).real {ω | s + 1 ≤ U i ω} :=
        funext fun i ↦ int_measureReal_eq_sub_tails (μ i) (U i) (hU i) s
      rw [hcongr, int_measureReal_eq_sub_tails μ' V hV s]
      exact (htail s).sub (htail (s + 1))
  have hV_tail_zero : Tendsto (fun K : ℕ ↦
      μ'.real {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)}) atTop (𝓝 0) := by
    let A : ℕ → Set Ω' := fun K ↦ {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)}
    have hA_anti : Antitone A := fun K₁ K₂ hle ω' hω' hmem₁ ↦ hω' (by
      simp only [Finset.coe_Icc, mem_Icc] at hmem₁ ⊢
      exact ⟨by omega, by omega⟩)
    have hA_null : ∀ K, NullMeasurableSet (A K) μ' := fun K ↦
      (hV.nullMeasurable
        (MeasurableSet.of_discrete (s := (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)))).compl
    have hiInter : (⋂ K : ℕ, A K) = ∅ := by
      ext ω'; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨(V ω').natAbs, fun hnot ↦ hnot ?_⟩
      simp only [Finset.coe_Icc, mem_Icc]
      omega
    have ht_enn : Tendsto (fun K : ℕ ↦ μ' (A K)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop hA_null hA_anti ⟨0, measure_ne_top μ' _⟩
      rwa [hiInter, measure_empty] at h
    have ht_real : Tendsto (fun K : ℕ ↦ (μ' (A K)).toReal) atTop (𝓝 (0 : ENNReal).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_enn
    simpa only [ENNReal.toReal_zero, measureReal_def, A] using ht_real
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hU hV]
  intro F
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖F‖ + 1
  have hM_pos : 0 < M := by positivity [norm_nonneg F]
  obtain ⟨K, hK_V⟩ := (hV_tail_zero.eventually
    (Iio_mem_nhds (div_pos (by positivity : 0 < ε / 6) hM_pos))).exists
  have htend_out : Tendsto (fun i : ℕ ↦
      (μ i).real {ω | U i ω ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)}) atTop
      (𝓝 (μ'.real {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)})) := by
    have hcongr : (fun i : ℕ ↦
          (μ i).real {ω | U i ω ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)}) =
        fun i ↦ (μ i).real {ω | (K : ℤ) + 1 ≤ U i ω} +
          (1 - (μ i).real {ω | -(K : ℤ) ≤ U i ω}) :=
      funext fun i ↦ int_measureReal_notMem_Icc_eq_tails (μ i) (U i) (hU i) K
    rw [hcongr, int_measureReal_notMem_Icc_eq_tails μ' V hV K]
    exact (htail ((K : ℤ) + 1)).add (tendsto_const_nhds.sub (htail (-(K : ℤ))))
  have htend_sum : ∀ T : Finset ℤ, Tendsto (fun i : ℕ ↦
      ∑ s ∈ T, (μ i).real {ω | U i ω = s} * F s) atTop
      (𝓝 (∑ s ∈ T, μ'.real {ω' | V ω' = s} * F s)) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert s T hnot ih =>
      simp_rw [Finset.sum_insert hnot]
      exact ((hpmf s).mul_const (F s)).add ih
  have hKV_lt : μ'.real {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} < ε / 3 / M :=
    hK_V.trans (div_lt_div_of_pos_right (by linarith) hM_pos)
  filter_upwards [htend_out.eventually (Iio_mem_nhds hKV_lt),
    (Metric.tendsto_nhds.mp (htend_sum (Finset.Icc (-(K : ℤ)) (K : ℤ)))) (ε / 3)
      (by positivity)] with i hi_out hi_sum
  rw [Real.dist_eq] at hi_sum ⊢
  have hb_i := int_trunc_integral_bound (μ i) (U i) (hU i) F K
  have hb_V := int_trunc_integral_bound μ' V hV F K
  have hm_i : ‖F‖ * (μ i).real {ω | U i ω ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} < ε / 3 := by
    calc ‖F‖ * (μ i).real {ω | U i ω ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)}
        ≤ M * (μ i).real {ω | U i ω ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) measureReal_nonneg
      _ < M * (ε / 3 / M) := mul_lt_mul_of_pos_left hi_out hM_pos
      _ = ε / 3 := mul_div_cancel₀ _ hM_pos.ne'
  have hm_V : ‖F‖ * μ'.real {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} < ε / 6 := by
    calc ‖F‖ * μ'.real {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)}
        ≤ M * μ'.real {ω' | V ω' ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ)} :=
          mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) measureReal_nonneg
      _ < M * (ε / 6 / M) := mul_lt_mul_of_pos_left hK_V hM_pos
      _ = ε / 6 := mul_div_cancel₀ _ hM_pos.ne'
  rw [abs_lt]
  exact ⟨by linarith [(abs_le.mp hb_i).1, (abs_le.mp hb_i).2, (abs_le.mp hb_V).1,
      (abs_le.mp hb_V).2, (abs_lt.mp hi_sum).1, (abs_lt.mp hi_sum).2],
    by linarith [(abs_le.mp hb_i).1, (abs_le.mp hb_i).2, (abs_le.mp hb_V).1,
      (abs_le.mp hb_V).2, (abs_lt.mp hi_sum).1, (abs_lt.mp hi_sum).2]⟩

/-! ### Proof of Corollary 1.5 and Full Support on `ℤ` -/

/-- Pointwise tail convergence along a fractional-part convergent subsequence in **Corollary 1.5**
(`\label{cor: main 1}`, `main.tex:304–315, 658–688`): for every `s ∈ ℤ`,
`P(R_{n_i}(X_0) - (⌊(1/2) log_γ n_i⌋ + ⌊log_m ln n_i⌋) ≥ s)` converges to
`P(⌊auxH(x - log_γ |Z|) + y⌋ ≥ s)`. -/
theorem tendsto_measureReal_runtime_sub_floor_ge_along {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n))
    {x y : ℝ} (_hx : x ∈ Ico (0 : ℝ) 1) (_hy : y ∈ Ico (0 : ℝ) 1)
    {nseq : ℕ → ℕ} (hnseq : StrictMono nseq)
    (hfract_x : Tendsto (fun i : ℕ ↦ Int.fract ((1 / 2) * Real.logb γ (nseq i : ℝ)))
      atTop (𝓝 x))
    (hfract_y : Tendsto (fun i : ℕ ↦
      Int.fract (Real.logb (m : ℝ) (Real.log (nseq i : ℝ)))) atTop (𝓝 y)) (s : ℤ) :
    Tendsto (fun i : ℕ ↦ (P (nseq i)).real {ω |
      s ≤ (consensusTime (nseq i) (X (nseq i)) ω : ℤ) -
        (⌊(1 / 2) * Real.logb γ (nseq i : ℝ)⌋ +
          ⌊Real.logb (m : ℝ) (Real.log (nseq i : ℝ))⌋)})
      atTop
      (𝓝 ((gaussianReal d (asympVar γ)).real {z : ℝ |
        s ≤ ⌊auxH f m γ (x - Real.logb γ |z|) + y⌋})) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let _ := nullSingletonClass_gaussianReal (μ := d) hv
  have hae0 : ∀ᵐ z ∂ν, z ≠ 0 := by
    rw [ae_iff]; simp only [Decidable.not_not]; exact measure_singleton 0
  let K_pdf : ℝ := (√(2 * Real.pi * (asympVar γ : ℝ)))⁻¹
  have hK_pos : 0 < K_pdf := by
    dsimp only [K_pdf]
    have hv_pos : (0 : ℝ) < (asympVar γ : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast hv.symm)
    positivity
  obtain ⟨u_s, hu_s⟩ := hf.surjective_auxH ((s : ℝ) - y)
  -- Identify the limiting probability with `ν.real (Icc (-γ^{x - u_s}) (γ^{x - u_s}))`:
  have hlim_eq : ν.real {z : ℝ | s ≤ ⌊auxH f m γ (x - Real.logb γ |z|) + y⌋} =
      ν.real (Icc (-γ ^ (x - u_s)) (γ ^ (x - u_s))) := by
    refine measureReal_congr ?_
    filter_upwards [hae0] with z hz
    have hz_pos : 0 < |z| := abs_pos.mpr hz
    simp only [Int.le_floor, mem_Icc]
    have hiff1 : (s : ℝ) ≤ auxH f m γ (x - Real.logb γ |z|) + y ↔
        auxH f m γ u_s ≤ auxH f m γ (x - Real.logb γ |z|) := by
      rw [hu_s]; constructor <;> (intro h; linarith)
    rw [hiff1, hf.strictMono_auxH.le_iff_le,
      show (u_s ≤ x - Real.logb γ |z|) ↔ Real.logb γ |z| ≤ x - u_s by
        constructor <;> (intro h; linarith),
      Real.logb_le_iff_le_rpow hγ1 hz_pos, ← abs_le]
  rw [hlim_eq, Metric.tendsto_nhds]
  intro ε hε
  -- Continuity of `η ↦ 2 * K_pdf * (γ^{x - u_s + η} - γ^{x - u_s - η})` at `0`:
  have hcont_η : Continuous (fun t : ℝ ↦
      2 * K_pdf * (γ ^ (x - u_s + t) - γ ^ (x - u_s - t))) := by
    have heq : (fun t : ℝ ↦ 2 * K_pdf * (γ ^ (x - u_s + t) - γ ^ (x - u_s - t))) =
        fun t ↦ 2 * K_pdf *
          (Real.exp (Real.log γ * (x - u_s + t)) - Real.exp (Real.log γ * (x - u_s - t))) := by
      ext t; rw [Real.rpow_def_of_pos hγ_pos, Real.rpow_def_of_pos hγ_pos]
    rw [heq]; fun_prop
  obtain ⟨r_η, hr_η_pos, hr_η⟩ := Metric.continuousAt_iff.mp hcont_η.continuousAt
    (ε / 2) (half_pos hε)
  let η : ℝ := r_η / 2
  have hη_pos : 0 < η := half_pos hr_η_pos
  have hη_band : 2 * K_pdf * (γ ^ (x - u_s + η) - γ ^ (x - u_s - η)) ≤ ε / 2 := by
    have hd : dist η 0 < r_η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact half_lt_self hr_η_pos
    have hlt := hr_η hd
    rw [add_zero, sub_zero, sub_self, mul_zero, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  set δ_lo : ℝ := (s : ℝ) - y - auxH f m γ (u_s - η / 2)
  set δ_hi : ℝ := auxH f m γ (u_s + η / 2) - ((s : ℝ) - y)
  have hδ_lo_pos : 0 < δ_lo := by
    dsimp only [δ_lo]; rw [← hu_s]
    exact sub_pos.mpr (hf.strictMono_auxH (by linarith))
  have hδ_hi_pos : 0 < δ_hi := by
    dsimp only [δ_hi]; rw [← hu_s]
    exact sub_pos.mpr (hf.strictMono_auxH (by linarith))
  have hmain := (tendsto_sSup_runtime_tail_sub_auxG hf d hx₀ hX).comp hnseq.tendsto_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (Metric.tendsto_nhds.mp hmain) (ε / 3) (by positivity),
    (Metric.tendsto_nhds.mp hfract_x) (η / 2) (half_pos hη_pos),
    (Metric.tendsto_nhds.mp hfract_y) (min δ_lo δ_hi) (lt_min hδ_lo_pos hδ_hi_pos)]
    with i hi1 hsup_i hx_i hy_i
  set n : ℕ := nseq i
  have hn1 : 1 ≤ n := hi1.trans (hnseq.id_le i)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  set a_i : ℝ := (1 / 2) * Real.logb γ (n : ℝ)
  set b_i : ℝ := Real.logb (m : ℝ) (Real.log (n : ℝ))
  set k_i : ℤ := ⌊a_i⌋ + ⌊b_i⌋
  set t_i : ℤ := s + k_i
  -- Rewrite the discrete event at `n = nseq i`:
  have hP_eq : (P n).real {ω | s ≤ (consensusTime n (X n) ω : ℤ) - k_i} =
      (P n).real {ω | (t_i : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} := by
    congr 1; ext ω; simp only [mem_ofPred_eq]
    have h1 : (s ≤ (consensusTime n (X n) ω : ℤ) - k_i) ↔
        t_i ≤ (consensusTime n (X n) ω : ℤ) := by dsimp only [t_i]; omega
    rw [h1]; exact_mod_cast Iff.rfl
  rw [hP_eq]
  -- Extract pointwise `t_i` bound from `hsup_i`:
  rw [Real.dist_eq, sub_zero] at hsup_i
  dsimp only [Function.comp_apply] at hsup_i
  have hbdd : BddAbove (Set.range fun t : ℤ ↦
      |(P n).real {ω | (t : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        ν.real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (t : ℝ) ≤ z_n + b_i + auxG f m γ z_n}|) :=
    ⟨2, by rintro _ ⟨t, rfl⟩; exact (abs_sub _ _).trans (by
      have h1 : (P n).real {ω | (t : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h2 : ν.real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (t : ℝ) ≤ z_n + b_i + auxG f m γ z_n} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]; linarith)⟩
  have hpt_i := ((le_csSup hbdd ⟨t_i, rfl⟩).trans_lt ((le_abs_self _).trans_lt hsup_i)).le
  dsimp only at hpt_i
  -- Rewrite the Gaussian target at index `i` using fractional parts `Int.fract a_i, Int.fract b_i`:
  have hae_ν_i : ({z : ℝ |
        let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
        (t_i : ℝ) ≤ z_n + b_i + auxG f m γ z_n} : Set ℝ) =ᵐ[ν]
      {z : ℝ | z ≠ 0 ∧
        (s : ℝ) ≤ auxH f m γ (Int.fract a_i - Real.logb γ |z|) + Int.fract b_i} := by
    filter_upwards [hae0] with z hz
    have hz_pos : 0 < |z| := abs_pos.mpr hz
    have hrw := runtimeApprox_eq_log_add_auxH f m γ hn1 hz
    dsimp only at hrw
    have hsqrt_log : Real.logb γ √(n : ℝ) = a_i := by
      dsimp only [a_i]
      rw [Real.sqrt_eq_rpow, Real.logb, Real.logb, Real.log_rpow hnpos]; ring
    have hdiv_log : Real.logb γ (√(n : ℝ) / |z|) =
        (Int.fract a_i - Real.logb γ |z|) + (⌊a_i⌋ : ℝ) := by
      rw [Real.logb_div hsq_pos.ne' hz_pos.ne', hsqrt_log]
      dsimp only [Int.fract]; ring
    have hb_split : b_i = Int.fract b_i + (⌊b_i⌋ : ℝ) := by dsimp only [Int.fract]; ring
    have hti_cast : (t_i : ℝ) = (s : ℝ) + (⌊a_i⌋ : ℝ) + (⌊b_i⌋ : ℝ) := by
      dsimp only [t_i, k_i]; push_cast; ring
    have hRHS_eq : ((1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2) + b_i +
        auxG f m γ ((1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2))) =
        b_i + auxH f m γ (Int.fract a_i - Real.logb γ |z|) + (⌊a_i⌋ : ℝ) := by
      dsimp only [b_i]
      rw [hrw, hdiv_log, hf.auxH_add_int]; ring
    exact ⟨fun h ↦ ⟨hz, by linarith [h, hRHS_eq, hti_cast, hb_split]⟩,
      fun ⟨_, h⟩ ↦ by linarith [h, hRHS_eq, hti_cast, hb_split]⟩
  rw [measureReal_congr hae_ν_i] at hpt_i
  -- Sandwich `{z ≠ 0 ∧ s ≤ ...}` between `{0 < |z| ≤ r_lo}` and `{|z| ≤ r_hi}`:
  set r_lo : ℝ := γ ^ (x - u_s - η)
  set r_mid : ℝ := γ ^ (x - u_s)
  set r_hi : ℝ := γ ^ (x - u_s + η)
  have hr_lo_pos : 0 < r_lo := Real.rpow_pos_of_pos hγ_pos _
  have hr_lo_le_mid : r_lo ≤ r_mid := Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith)
  have hr_mid_le_hi : r_mid ≤ r_hi := Real.rpow_le_rpow_of_exponent_le hγ1.le (by linarith)
  rw [Real.dist_eq] at hx_i hy_i
  have hsub_lo : {z : ℝ | z ≠ 0 ∧ |z| ≤ r_lo} ⊆
      {z : ℝ | z ≠ 0 ∧
        (s : ℝ) ≤ auxH f m γ (Int.fract a_i - Real.logb γ |z|) + Int.fract b_i} :=
    fun z ⟨hz, hle⟩ ↦ by
      refine ⟨hz, ?_⟩
      have hlog_le : Real.logb γ |z| ≤ x - u_s - η :=
        (Real.logb_le_iff_le_rpow hγ1 (abs_pos.mpr hz)).mpr hle
      have harg_ge : u_s + η / 2 ≤ Int.fract a_i - Real.logb γ |z| := by
        linarith [(abs_lt.mp hx_i).1]
      have hH_ge := hf.strictMono_auxH.monotone harg_ge
      have hy_lo : y - δ_hi < Int.fract b_i := by
        linarith [(abs_lt.mp hy_i).1, min_le_right δ_lo δ_hi]
      dsimp only [δ_hi] at hy_lo
      linarith
  have hsub_hi : {z : ℝ | z ≠ 0 ∧
        (s : ℝ) ≤ auxH f m γ (Int.fract a_i - Real.logb γ |z|) + Int.fract b_i} ⊆
      Icc (-r_hi) r_hi := fun z ⟨hz, hge⟩ ↦ by
    have hy_hi : Int.fract b_i < y + δ_lo := by
      linarith [(abs_lt.mp hy_i).2, min_le_left δ_lo δ_hi]
    have hH_gt : auxH f m γ (u_s - η / 2) <
        auxH f m γ (Int.fract a_i - Real.logb γ |z|) := by
      dsimp only [δ_lo] at hy_hi; linarith
    have harg_gt : u_s - η / 2 < Int.fract a_i - Real.logb γ |z| := by
      by_contra! hle
      exact not_le_of_gt hH_gt (hf.strictMono_auxH.monotone hle)
    have hlog_lt : Real.logb γ |z| ≤ x - u_s + η := by linarith [(abs_lt.mp hx_i).2]
    exact abs_le.mp ((Real.logb_le_iff_le_rpow hγ1 (abs_pos.mpr hz)).mp hlog_lt)
  have hae_rlo : ({z : ℝ | z ≠ 0 ∧ |z| ≤ r_lo} : Set ℝ) =ᵐ[ν] Icc (-r_lo) r_lo := by
    filter_upwards [hae0] with z hz
    exact ⟨fun ⟨_, h⟩ ↦ abs_le.mp h, fun h ↦ ⟨hz, abs_le.mpr h⟩⟩
  have hgap_r : ν.real (Icc (-r_hi) r_hi) - ν.real (Icc (-r_lo) r_lo) ≤ ε / 2 := by
    have hcov : Icc (-r_hi) r_hi ⊆
        (Icc (-r_lo) r_lo ∪ Icc r_lo r_hi) ∪ Icc (-r_hi) (-r_lo) := fun z hz ↦ by
      rcases lt_or_ge z (-r_lo) with h1 | h1
      · exact Or.inr ⟨hz.1, h1.le⟩
      · rcases le_or_gt z r_lo with h2 | h2
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
        · exact Or.inl (Or.inr ⟨h2.le, hz.2⟩)
    have hle1 : ν.real (Icc (-r_hi) r_hi) ≤
        ν.real (Icc (-r_lo) r_lo) + ν.real (Icc r_lo r_hi) + ν.real (Icc (-r_hi) (-r_lo)) := by
      linarith [measureReal_mono (μ := ν) hcov,
        measureReal_union_le (μ := ν) (Icc (-r_lo) r_lo ∪ Icc r_lo r_hi) (Icc (-r_hi) (-r_lo)),
        measureReal_union_le (μ := ν) (Icc (-r_lo) r_lo) (Icc r_lo r_hi)]
    have hb1 := measureReal_Icc_gaussianReal_le d hv (hr_lo_le_mid.trans hr_mid_le_hi)
    have hb2 := measureReal_Icc_gaussianReal_le d hv
      (neg_le_neg (hr_lo_le_mid.trans hr_mid_le_hi))
    linarith [hη_band]
  have hlo_ν : ν.real (Icc (-r_lo) r_lo) ≤
      ν.real {z : ℝ | z ≠ 0 ∧
        (s : ℝ) ≤ auxH f m γ (Int.fract a_i - Real.logb γ |z|) + Int.fract b_i} := by
    rw [← measureReal_congr hae_rlo]; exact measureReal_mono hsub_lo
  have hhi_ν : ν.real {z : ℝ | z ≠ 0 ∧
        (s : ℝ) ≤ auxH f m γ (Int.fract a_i - Real.logb γ |z|) + Int.fract b_i} ≤
      ν.real (Icc (-r_hi) r_hi) := measureReal_mono hsub_hi
  have hmid_lo : ν.real (Icc (-r_lo) r_lo) ≤ ν.real (Icc (-r_mid) r_mid) :=
    measureReal_mono (Icc_subset_Icc (neg_le_neg hr_lo_le_mid) hr_lo_le_mid)
  have hmid_hi : ν.real (Icc (-r_mid) r_mid) ≤ ν.real (Icc (-r_hi) r_hi) :=
    measureReal_mono (Icc_subset_Icc (neg_le_neg hr_mid_le_hi) hr_mid_le_hi)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hpt_i).1], by linarith [(abs_le.mp hpt_i).2]⟩

/-- **Corollary 1.5 (`\label{cor: main 1}`, `main.tex:304–315, 658–688`)** (`ℤ`-valued convergence
in distribution): along any strictly increasing sequence `(n_i)` with
`{(1/2) log_γ n_i} → x ∈ [0, 1)` and `{log_m ln n_i} → y ∈ [0, 1)`,
`R_{n_i}(X_0) - (⌊(1/2) log_γ n_i⌋ + ⌊log_m ln n_i⌋)` converges in distribution to
`⌊auxH(x - log_γ |Z|) + y⌋`. -/
theorem tendstoInDistribution_runtime_sub_floor_int_along {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n))
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    {nseq : ℕ → ℕ} (hnseq : StrictMono nseq)
    (hfract_x : Tendsto (fun i : ℕ ↦ Int.fract ((1 / 2) * Real.logb γ (nseq i : ℝ)))
      atTop (𝓝 x))
    (hfract_y : Tendsto (fun i : ℕ ↦
      Int.fract (Real.logb (m : ℝ) (Real.log (nseq i : ℝ)))) atTop (𝓝 y)) :
    TendstoInDistribution
      (fun i (ω : Ω (nseq i)) ↦
        (consensusTime (nseq i) (X (nseq i)) ω : ℤ) -
          (⌊(1 / 2) * Real.logb γ (nseq i : ℝ)⌋ +
            ⌊Real.logb (m : ℝ) (Real.log (nseq i : ℝ))⌋))
      atTop
      (fun z : ℝ ↦ ⌊auxH f m γ (x - Real.logb γ |z|) + y⌋)
      (fun i ↦ P (nseq i))
      (gaussianReal d (asympVar γ)) := by
  have hU_meas : ∀ i : ℕ, AEMeasurable
      (fun ω : Ω (nseq i) ↦
        (consensusTime (nseq i) (X (nseq i)) ω : ℤ) -
          (⌊(1 / 2) * Real.logb γ (nseq i : ℝ)⌋ +
            ⌊Real.logb (m : ℝ) (Real.log (nseq i : ℝ))⌋)) (P (nseq i)) := fun i ↦
    ((Measurable.of_discrete : Measurable (fun r : ℕ ↦
      (r : ℤ) - (⌊(1 / 2) * Real.logb γ (nseq i : ℝ)⌋ +
        ⌊Real.logb (m : ℝ) (Real.log (nseq i : ℝ))⌋)))).comp_aemeasurable
      ((hX (nseq i)).aemeasurable_consensusTime)
  have hV_meas : Measurable (fun z : ℝ ↦ ⌊auxH f m γ (x - Real.logb γ |z|) + y⌋) := by
    have hm_arg : Measurable (fun z : ℝ ↦ x - Real.logb γ |z|) := by
      unfold Real.logb
      exact measurable_const.sub ((Real.measurable_log.comp measurable_norm).div_const _)
    exact Int.measurable_floor.comp
      ((hf.continuous_auxH.measurable.comp hm_arg).add measurable_const)
  exact tendstoInDistribution_int_of_tendsto_tail hU_meas hV_meas.aemeasurable
    (tendsto_measureReal_runtime_sub_floor_ge_along hf d hx₀ hX hx hy hnseq hfract_x hfract_y)

/-- **Corollary 1.5 (`\label{cor: main 1}`, `main.tex:304–315, 658–688`)** (`ℝ`-valued convergence
in distribution): along any strictly increasing sequence `(n_i)` with
`{(1/2) log_γ n_i} → x ∈ [0, 1)` and `{log_m ln n_i} → y ∈ [0, 1)`, the real-cast centered
runtime converges in distribution to `(⌊auxH(x - log_γ |Z|) + y⌋ : ℝ)`. -/
theorem tendstoInDistribution_runtime_sub_floor_along {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n))
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    {nseq : ℕ → ℕ} (hnseq : StrictMono nseq)
    (hfract_x : Tendsto (fun i : ℕ ↦ Int.fract ((1 / 2) * Real.logb γ (nseq i : ℝ)))
      atTop (𝓝 x))
    (hfract_y : Tendsto (fun i : ℕ ↦
      Int.fract (Real.logb (m : ℝ) (Real.log (nseq i : ℝ)))) atTop (𝓝 y)) :
    TendstoInDistribution
      (fun i (ω : Ω (nseq i)) ↦
        (consensusTime (nseq i) (X (nseq i)) ω : ℝ) -
          ((⌊(1 / 2) * Real.logb γ (nseq i : ℝ)⌋ : ℝ) +
            (⌊Real.logb (m : ℝ) (Real.log (nseq i : ℝ))⌋ : ℝ)))
      atTop
      (fun z : ℝ ↦ (⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ : ℝ))
      (fun i ↦ P (nseq i))
      (gaussianReal d (asympVar γ)) := by
  have hcomp := (tendstoInDistribution_runtime_sub_floor_int_along
    hf d hx₀ hX hx hy hnseq hfract_x hfract_y).continuous_comp
    (continuous_of_discreteTopology : Continuous (Int.cast : ℤ → ℝ))
  exact hcomp.congr (fun i ↦ Eventually.of_forall fun ω ↦ by
    dsimp only [Function.comp_apply]; push_cast; rfl) EventuallyEq.rfl

/-- Full support on all `ℤ` of the subsequence limit law (Section 1, `main.tex:121`): for every
`s ∈ ℤ` and `x, y ∈ ℝ`, `P(⌊auxH(x - log_γ |Z|) + y⌋ = s) > 0`. -/
theorem measureReal_limit_runtime_eq_pos {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d x y : ℝ) (s : ℤ) :
    0 < (gaussianReal d (asympVar γ)).real
      {z : ℝ | ⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ = s} := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  obtain ⟨u₁, hu₁⟩ := hf.surjective_auxH ((s : ℝ) - y + 1 / 4)
  obtain ⟨u₂, hu₂⟩ := hf.surjective_auxH ((s : ℝ) - y + 3 / 4)
  have hu_lt : u₁ < u₂ := by
    by_contra! hge
    have := hf.strictMono_auxH.monotone hge
    linarith
  set a := γ ^ (x - u₂)
  set b := γ ^ (x - u₁)
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt hγ1 (by linarith)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hγ_pos _
  have hsub : Ioo a b ⊆ {z : ℝ | ⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ = s} :=
    fun z ⟨hza, hzb⟩ ↦ by
      have hz_pos : 0 < z := ha_pos.trans hza
      have hl1 : x - u₂ < Real.logb γ z := (Real.lt_logb_iff_rpow_lt hγ1 hz_pos).mpr hza
      have hl2 : Real.logb γ z < x - u₁ := (Real.logb_lt_iff_lt_rpow hγ1 hz_pos).mpr hzb
      rw [mem_ofPred_eq, abs_of_pos hz_pos, Int.floor_eq_iff]
      have hH_lo : (s : ℝ) - y + 1 / 4 < auxH f m γ (x - Real.logb γ z) :=
        hu₁ ▸ hf.strictMono_auxH (by linarith)
      have hH_hi : auxH f m γ (x - Real.logb γ z) < (s : ℝ) - y + 3 / 4 :=
        hu₂ ▸ hf.strictMono_auxH (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hIoo_pos : 0 < ν.real (Ioo a b) := by
    have hac := gaussianReal_absolutelyContinuous' d hv
    have hvol : volume (Ioo a b) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    exact ENNReal.toReal_pos (fun h0 ↦ hvol (hac h0)) (measure_ne_top ν _)
  exact hIoo_pos.trans_le (measureReal_mono hsub)

/-! ### Proof of Lemma 1.6: Asymmetric Gaussian-Driven Tail Bounds -/

private lemma gaussianReal_tail_bounds {γ : ℝ} (hγ1 : 1 < γ) (d : ℝ) :
    ∃ a₁ > 0, ∃ a₂ > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀,
      Real.exp (-a₂ * R ^ 2) ≤ (gaussianReal d (asympVar γ)).real {z : ℝ | R ≤ |z|} ∧
      (gaussianReal d (asympVar γ)).real {z : ℝ | R ≤ |z|} ≤ Real.exp (-a₁ * R ^ 2) := by
  set v : ℝ≥0 := asympVar γ
  have hv : v ≠ 0 := asympVar_ne_zero hγ1
  set σ2 : ℝ := (v : ℝ)
  have hσ2_pos : 0 < σ2 :=
    lt_of_le_of_ne (NNReal.coe_nonneg v) (by intro h0; apply hv; ext; exact h0.symm)
  let c_norm : ℝ := (√(2 * Real.pi * σ2))⁻¹
  have hc_norm_pos : 0 < c_norm := by dsimp only [c_norm]; positivity
  -- Upper bound on `(gaussianReal μ v).real (Ici R)` for `R ≥ 2 * |μ|`:
  have hupper_ray : ∀ (μ : ℝ) {R : ℝ}, 0 < R → 2 * |μ| ≤ R →
      (gaussianReal μ v).real (Ici R) ≤ √2 * Real.exp (-R ^ 2 / (16 * σ2)) := by
    intro μ R hR_pos hR_ge
    have hv2 : (2 : ℝ≥0) * v ≠ 0 := mul_ne_zero two_ne_zero hv
    rw [measureReal_def, gaussianReal_apply_eq_integral μ hv (Ici R),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici
        fun z _ ↦ gaussianPDFReal_nonneg μ v z)]
    have hpt_le : ∀ z ∈ Ici R, gaussianPDFReal μ v z ≤
        √2 * Real.exp (-R ^ 2 / (16 * σ2)) * gaussianPDFReal μ (2 * v) z := by
      intro z hz
      rw [mem_Ici] at hz
      have hzm_ge : R / 2 ≤ z - μ := by linarith [le_abs_self μ]
      have hsq_ge : R ^ 2 / 8 + (z - μ) ^ 2 / 2 ≤ (z - μ) ^ 2 := by
        have hsq1 : (R / 2) ^ 2 ≤ (z - μ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hzm_ge 2
        linarith
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      rw [NNReal.coe_mul, NNReal.coe_ofNat]
      have hconst_eq : (√(2 * Real.pi * σ2))⁻¹ =
          √2 * (√(2 * Real.pi * (2 * σ2)))⁻¹ := by
        have hmul : 2 * Real.pi * (2 * σ2) = 2 * (2 * Real.pi * σ2) := by ring
        rw [hmul, Real.sqrt_mul zero_le_two, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
      change (√(2 * Real.pi * σ2))⁻¹ * Real.exp (-(z - μ) ^ 2 / (2 * σ2)) ≤ _
      rw [hconst_eq]
      have hexp_prod : √2 * Real.exp (-R ^ 2 / (16 * σ2)) *
            ((√(2 * Real.pi * (2 * σ2)))⁻¹ * Real.exp (-(z - μ) ^ 2 / (2 * (2 * σ2)))) =
          √2 * (√(2 * Real.pi * (2 * σ2)))⁻¹ *
            Real.exp (-R ^ 2 / (16 * σ2) + -(z - μ) ^ 2 / (4 * σ2)) := by
        rw [show (2 : ℝ) * (2 * σ2) = 4 * σ2 by ring, Real.exp_add]; ring
      rw [hexp_prod]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hdiv_le : -((z - μ) ^ 2) / (2 * σ2) ≤
          -(R ^ 2 / 8 + (z - μ) ^ 2 / 2) / (2 * σ2) :=
        div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (by positivity)
      have hrw_rhs : -(R ^ 2 / 8 + (z - μ) ^ 2 / 2) / (2 * σ2) =
          -R ^ 2 / (16 * σ2) + -(z - μ) ^ 2 / (4 * σ2) := by
        field_simp [hσ2_pos.ne']; ring
      linarith
    calc ∫ z in Ici R, gaussianPDFReal μ v z
        ≤ ∫ z in Ici R, √2 * Real.exp (-R ^ 2 / (16 * σ2)) * gaussianPDFReal μ (2 * v) z :=
          setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn
            ((integrable_gaussianPDFReal μ (2 * v)).const_mul _).integrableOn
            measurableSet_Ici hpt_le
      _ = √2 * Real.exp (-R ^ 2 / (16 * σ2)) * ∫ z in Ici R, gaussianPDFReal μ (2 * v) z :=
          integral_const_mul _ _
      _ ≤ √2 * Real.exp (-R ^ 2 / (16 * σ2)) * ∫ z, gaussianPDFReal μ (2 * v) z := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral (integrable_gaussianPDFReal μ (2 * v))
            (Eventually.of_forall fun z ↦ gaussianPDFReal_nonneg μ (2 * v) z)
      _ = √2 * Real.exp (-R ^ 2 / (16 * σ2)) := by
          rw [integral_gaussianPDFReal_eq_one μ hv2, mul_one]
  let a₁ : ℝ := 1 / (32 * σ2)
  let a₂ : ℝ := 9 / (2 * σ2) + |Real.log c_norm| + 1
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; positivity
  have ha₂_pos : 0 < a₂ := by dsimp only [a₂]; positivity
  let R₀ : ℝ := max (max 1 (2 * |d|)) (√(32 * σ2 * Real.log (2 * √2) + 1))
  have hR₀_ge1 : 1 ≤ R₀ := (le_max_left 1 (2 * |d|)).trans (le_max_left _ _)
  refine ⟨a₁, ha₁_pos, a₂, ha₂_pos, R₀, hR₀_ge1, fun R hR ↦ ?_⟩
  have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hR_2d : 2 * |d| ≤ R := ((le_max_right 1 (2 * |d|)).trans (le_max_left _ _)).trans hR
  refine ⟨?_, ?_⟩
  · -- Lower bound via `Ioo R (R + 1) ⊆ {z | R ≤ |z|}`:
    have hsub : Ioo R (R + 1) ⊆ {z : ℝ | R ≤ |z|} := fun z hz ↦
      hz.1.le.trans (le_abs_self z)
    refine le_trans ?_ (measureReal_mono hsub)
    rw [measureReal_def, gaussianReal_apply_eq_integral d hv (Ioo R (R + 1)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
        fun z _ ↦ gaussianPDFReal_nonneg d v z)]
    have hpt_ge : ∀ z ∈ Ioo R (R + 1),
        Real.exp (-a₂ * R ^ 2) ≤ gaussianPDFReal d v z := fun z hz ↦ by
      have habs_zd : |z - d| ≤ 3 * R :=
        abs_le.mpr ⟨by linarith [hz.1, le_abs_self d], by linarith [hz.2, neg_abs_le d]⟩
      have hsq_le : (z - d) ^ 2 ≤ 9 * R ^ 2 := by
        have h1 : |z - d| ^ 2 ≤ (3 * R) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_zd 2
        rwa [sq_abs, show (3 * R) ^ 2 = 9 * R ^ 2 by ring] at h1
      rw [gaussianPDFReal_def]
      dsimp only
      change Real.exp (-a₂ * R ^ 2) ≤ c_norm * Real.exp (-(z - d) ^ 2 / (2 * σ2))
      rw [← Real.exp_log hc_norm_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_ge : -(9 * R ^ 2) / (2 * σ2) ≤ -(z - d) ^ 2 / (2 * σ2) :=
        div_le_div_of_nonneg_right (neg_le_neg hsq_le) (by positivity)
      have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
      have hlog_ge : -(|Real.log c_norm| * R ^ 2) ≤ Real.log c_norm := by
        calc -(|Real.log c_norm| * R ^ 2) ≤ -(|Real.log c_norm| * 1) :=
              neg_le_neg (mul_le_mul_of_nonneg_left hR2_ge1 (abs_nonneg _))
          _ = -|Real.log c_norm| := by rw [mul_one]
          _ ≤ Real.log c_norm := neg_abs_le _
      dsimp only [a₂]
      have hexp_lhs : -(9 / (2 * σ2) + |Real.log c_norm| + 1) * R ^ 2 =
          -(9 * R ^ 2) / (2 * σ2) - |Real.log c_norm| * R ^ 2 - R ^ 2 := by ring
      linarith
    have hconst_int : ∫ _ in Ioo R (R + 1), Real.exp (-a₂ * R ^ 2) = Real.exp (-a₂ * R ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, add_sub_cancel_left,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    rw [← hconst_int]
    exact setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ioo]; simp))
      (integrable_gaussianPDFReal d v).integrableOn measurableSet_Ioo hpt_ge
  · -- Upper bound via `{z | R ≤ |z|} = Ici R ∪ Iic (-R)`:
    have hcov : {z : ℝ | R ≤ |z|} ⊆ Ici R ∪ Iic (-R) := fun z hz ↦ by
      rw [mem_ofPred_eq] at hz
      rcases le_abs.mp hz with h1 | h2
      exacts [Or.inl h1, Or.inr (by rw [mem_Iic]; linarith)]
    have hneg_eq : (gaussianReal d v).real (Iic (-R)) = (gaussianReal (-d) v).real (Ici R) := by
      rw [← gaussianReal_map_neg (μ := d) (v := v),
        map_measureReal_apply measurable_neg measurableSet_Ici]
      congr 1; ext z; simp
    have hsum_le : (gaussianReal d v).real {z : ℝ | R ≤ |z|} ≤
        2 * √2 * Real.exp (-R ^ 2 / (16 * σ2)) := by
      have h1 := hupper_ray d hR_pos hR_2d
      have h2 := hupper_ray (-d) hR_pos (by rwa [abs_neg])
      calc (gaussianReal d v).real {z : ℝ | R ≤ |z|}
          ≤ (gaussianReal d v).real (Ici R) + (gaussianReal d v).real (Iic (-R)) :=
            (measureReal_mono hcov).trans (measureReal_union_le _ _)
        _ = (gaussianReal d v).real (Ici R) + (gaussianReal (-d) v).real (Ici R) := by rw [hneg_eq]
        _ ≤ 2 * √2 * Real.exp (-R ^ 2 / (16 * σ2)) := by linarith
    have hR_sq_ge : 32 * σ2 * Real.log (2 * √2) ≤ R ^ 2 := by
      have hge_sqrt : √(32 * σ2 * Real.log (2 * √2) + 1) ≤ R :=
        (le_max_right _ _).trans hR
      rcases le_or_gt 0 (32 * σ2 * Real.log (2 * √2) + 1) with hnn | hneg
      · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge_sqrt 2
        rw [Real.sq_sqrt hnn] at hsq
        linarith
      · linarith [sq_nonneg R]
    have h2sqrt2_pos : 0 < 2 * √2 := by positivity
    calc (gaussianReal d v).real {z : ℝ | R ≤ |z|}
        ≤ Real.exp (Real.log (2 * √2) + -R ^ 2 / (16 * σ2)) := by
          rw [Real.exp_add, Real.exp_log h2sqrt2_pos]; exact hsum_le
      _ ≤ Real.exp (-a₁ * R ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [a₁]
          have hdiv : Real.log (2 * √2) ≤ R ^ 2 / (32 * σ2) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          have hsplit : -R ^ 2 / (16 * σ2) = -R ^ 2 / (32 * σ2) - R ^ 2 / (32 * σ2) := by ring
          have hrhs : -(1 / (32 * σ2)) * R ^ 2 = -R ^ 2 / (32 * σ2) := by ring
          linarith

private lemma exists_limit_tail_bounds_of_linear_sandwich {γ : ℝ} (hγ1 : 1 < γ) (d x y : ℝ)
    {h : ℝ → ℝ} {g_min g_max : ℝ}
    (hh_bounds : ∀ u : ℝ, u + g_min ≤ h u ∧ h u ≤ u + g_max) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀,
      c₁ * γ ^ (-t) ≤
        (gaussianReal d (asympVar γ)).real {z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)} ∧
      (gaussianReal d (asympVar γ)).real {z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)} ≤
        c₂ * γ ^ (-t) ∧
      Real.exp (-c₂ * γ ^ (2 * t)) ≤
        (gaussianReal d (asympVar γ)).real {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} ∧
      (gaussianReal d (asympVar γ)).real {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} ≤
        Real.exp (-c₁ * γ ^ (2 * t)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  set ν := gaussianReal d (asympVar γ)
  have hv : asympVar γ ≠ 0 := asympVar_ne_zero hγ1
  let _ := nullSingletonClass_gaussianReal (μ := d) hv
  have hae0 : ∀ᵐ z ∂ν, z ≠ 0 := by
    rw [ae_iff]; simp only [Decidable.not_not]; exact measure_singleton 0
  -- Constants for upper tail (`t ≤ ⌊...⌋`):
  let K_lo : ℝ := γ ^ (x + y + g_min - 1)
  let K_hi : ℝ := γ ^ (x + y + g_max)
  have hK_lo_pos : 0 < K_lo := Real.rpow_pos_of_pos hγ_pos _
  have hK_hi_pos : 0 < K_hi := Real.rpow_pos_of_pos hγ_pos _
  let K_pdf : ℝ := (√(2 * Real.pi * (asympVar γ : ℝ)))⁻¹
  have hK_pdf_pos : 0 < K_pdf := by
    dsimp only [K_pdf]
    have hv_pos : (0 : ℝ) < (asympVar γ : ℝ) :=
      lt_of_le_of_ne (NNReal.coe_nonneg _) (by exact_mod_cast hv.symm)
    positivity
  have hpdf_cont : Continuous (gaussianPDFReal d (asympVar γ)) := by
    unfold gaussianPDFReal; fun_prop
  obtain ⟨z_min0, _, hz_min0⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hpdf_cont.continuousOn
  set p_min0 : ℝ := gaussianPDFReal d (asympVar γ) z_min0
  have hp_min0_pos : 0 < p_min0 := gaussianPDFReal_pos d (asympVar γ) z_min0 hv
  -- Constants for lower tail (`⌊...⌋ ≤ -t`) from `gaussianReal_tail_bounds`:
  obtain ⟨a₁, ha₁_pos, a₂, ha₂_pos, R₀, hR₀_ge1, hgauss_tail⟩ := gaussianReal_tail_bounds hγ1 d
  let c₁ : ℝ := min (p_min0 * K_lo) (a₁ * K_lo ^ 2)
  let c₂ : ℝ := max (2 * K_pdf * K_hi) (a₂ * K_hi ^ 2)
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let t₀ : ℝ := max 0 (max (Real.logb γ K_lo)
    (max (Real.logb γ (R₀ / K_lo)) (Real.logb γ (R₀ / K_hi))))
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, t₀, fun t ht ↦ ?_⟩
  have ht_ge_Klo : Real.logb γ K_lo ≤ t :=
    ((le_max_left _ _).trans (le_max_right 0 _)).trans ht
  have ht_ge_Rlo : Real.logb γ (R₀ / K_lo) ≤ t :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 0 _))).trans ht
  have ht_ge_Rhi : Real.logb γ (R₀ / K_hi) ≤ t :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 0 _))).trans ht
  have hγ_nt_pos : 0 < γ ^ (-t) := Real.rpow_pos_of_pos hγ_pos _
  have hγ_t_pos : 0 < γ ^ t := Real.rpow_pos_of_pos hγ_pos _
  -- 1. Upper-tail lower bound `c₁ * γ^{-t} ≤ ν.real {t ≤ ⌊...⌋}`:
  have h_up_lo : c₁ * γ ^ (-t) ≤ ν.real {z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)} := by
    set r_t : ℝ := K_lo * γ ^ (-t)
    have hrt_pos : 0 < r_t := mul_pos hK_lo_pos hγ_nt_pos
    have hrt_le1 : r_t ≤ 1 := by
      dsimp only [r_t, K_lo]
      rw [← Real.rpow_add hγ_pos]
      have : x + y + g_min - 1 + -t ≤ 0 := by
        have h1 : Real.logb γ K_lo = x + y + g_min - 1 := Real.logb_rpow hγ_pos hγ1.ne'
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hγ1.le this).trans_eq (Real.rpow_zero γ)
    have hsub : Ioo 0 r_t ⊆ {z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)} :=
      fun z ⟨hz0, hzr⟩ ↦ by
        rw [mem_ofPred_eq, abs_of_pos hz0]
        have hlog_le : Real.logb γ z ≤ x + y + g_min - 1 - t := by
          have hrw : r_t = γ ^ (x + y + g_min - 1 - t) := by
            dsimp only [r_t, K_lo]
            rw [← Real.rpow_add hγ_pos, ← sub_eq_add_neg]
          rw [hrw] at hzr
          exact (Real.logb_lt_iff_lt_rpow hγ1 hz0).mpr hzr |>.le
        have hh_ge : t + 1 ≤ h (x - Real.logb γ z) + y := by
          linarith [(hh_bounds (x - Real.logb γ z)).1]
        linarith [Int.sub_one_lt_floor (h (x - Real.logb γ z) + y)]
    refine le_trans ?_ (measureReal_mono hsub)
    rw [measureReal_def, gaussianReal_apply_eq_integral d hv (Ioo 0 r_t),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
        fun z _ ↦ gaussianPDFReal_nonneg d (asympVar γ) z)]
    have hconst_int : ∫ _ in Ioo 0 r_t, p_min0 = p_min0 * r_t := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hrt_pos.le, smul_eq_mul, mul_comm]
    calc c₁ * γ ^ (-t)
        ≤ (p_min0 * K_lo) * γ ^ (-t) := mul_le_mul_of_nonneg_right (min_le_left _ _) hγ_nt_pos.le
      _ = ∫ _ in Ioo 0 r_t, p_min0 := by rw [hconst_int]; dsimp only [r_t]; ring
      _ ≤ ∫ z in Ioo 0 r_t, gaussianPDFReal d (asympVar γ) z :=
          setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Ioo]; simp))
            (integrable_gaussianPDFReal d (asympVar γ)).integrableOn measurableSet_Ioo
            fun z hz ↦ isMinOn_iff.mp hz_min0 z ⟨hz.1.le, hz.2.le.trans hrt_le1⟩
  -- 2. Upper-tail upper bound `ν.real {t ≤ ⌊...⌋} ≤ c₂ * γ^{-t}`:
  have h_up_hi : ν.real {z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)} ≤ c₂ * γ ^ (-t) := by
    set R_t : ℝ := K_hi * γ ^ (-t)
    have hRt_pos : 0 < R_t := mul_pos hK_hi_pos hγ_nt_pos
    have hae_sub : ({z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)} : Set ℝ) ≤ᵐ[ν]
        Icc (-R_t) R_t := by
      filter_upwards [hae0] with z hz hge
      have hh_ge : t ≤ h (x - Real.logb γ |z|) + y :=
        hge.trans (Int.floor_le _)
      have hlog_le : Real.logb γ |z| ≤ x + y + g_max - t := by
        linarith [(hh_bounds (x - Real.logb γ |z|)).2]
      have hrw : γ ^ (x + y + g_max - t) = R_t := by
        dsimp only [R_t, K_hi]; rw [sub_eq_add_neg, Real.rpow_add hγ_pos]
      have habs_le : |z| ≤ R_t :=
        hrw ▸ (Real.logb_le_iff_le_rpow hγ1 (abs_pos.mpr hz)).mp hlog_le
      exact abs_le.mp habs_le
    calc ν.real {z : ℝ | t ≤ (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ)}
        ≤ ν.real (Icc (-R_t) R_t) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
      _ ≤ K_pdf * (R_t - -R_t) := measureReal_Icc_gaussianReal_le d hv (by linarith)
      _ = (2 * K_pdf * K_hi) * γ ^ (-t) := by dsimp only [R_t]; ring
      _ ≤ c₂ * γ ^ (-t) := mul_le_mul_of_nonneg_right (le_max_left _ _) hγ_nt_pos.le
  -- 3. Lower-tail lower bound `exp(-c₂ * γ^{2t}) ≤ ν.real {⌊...⌋ ≤ -t}`:
  have h_lo_lo : Real.exp (-c₂ * γ ^ (2 * t)) ≤
      ν.real {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} := by
    set A_hi : ℝ := K_hi * γ ^ t
    have hA_hi_ge_R₀ : R₀ ≤ A_hi := by
      have h1 := (Real.logb_le_iff_le_rpow hγ1
        (div_pos (zero_lt_one.trans_le hR₀_ge1) hK_hi_pos)).mp ht_ge_Rhi
      calc R₀ = (R₀ / K_hi) * K_hi := by rw [div_mul_cancel₀ _ hK_hi_pos.ne']
        _ ≤ γ ^ t * K_hi := mul_le_mul_of_nonneg_right h1 hK_hi_pos.le
        _ = A_hi := mul_comm _ _
    have hA_hi_pos : 0 < A_hi := (zero_lt_one.trans_le hR₀_ge1).trans_le hA_hi_ge_R₀
    have hsub : {z : ℝ | A_hi ≤ |z|} ⊆
        {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} := fun z hz ↦ by
      rw [mem_ofPred_eq] at hz ⊢
      have hz_pos : 0 < |z| := hA_hi_pos.trans_le hz
      have hlog_ge : x + y + g_max + t ≤ Real.logb γ |z| := by
        have hrw : A_hi = γ ^ (x + y + g_max + t) := by
          dsimp only [A_hi, K_hi]; rw [← Real.rpow_add hγ_pos]
        rw [hrw] at hz
        exact (Real.le_logb_iff_rpow_le hγ1 hz_pos).mpr hz
      have hh_le : h (x - Real.logb γ |z|) + y ≤ -t := by
        linarith [(hh_bounds (x - Real.logb γ |z|)).2]
      exact (Int.floor_le _).trans hh_le
    have hsq_eq : A_hi ^ 2 = K_hi ^ 2 * γ ^ (2 * t) := by
      dsimp only [A_hi]
      rw [mul_pow, ← Real.rpow_natCast (γ ^ t) 2, ← Real.rpow_mul hγ_pos.le,
        Nat.cast_ofNat, mul_comm t 2]
    calc Real.exp (-c₂ * γ ^ (2 * t))
        ≤ Real.exp (-a₂ * A_hi ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hsq_eq]
          have hle_c2 : a₂ * K_hi ^ 2 ≤ c₂ := le_max_right _ _
          have hγ2t_nn : 0 ≤ γ ^ (2 * t) := (Real.rpow_pos_of_pos hγ_pos _).le
          have := mul_le_mul_of_nonneg_right hle_c2 hγ2t_nn
          linarith
      _ ≤ ν.real {z : ℝ | A_hi ≤ |z|} := (hgauss_tail A_hi hA_hi_ge_R₀).1
      _ ≤ ν.real {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} := measureReal_mono hsub
  -- 4. Lower-tail upper bound `ν.real {⌊...⌋ ≤ -t} ≤ exp(-c₁ * γ^{2t})`:
  have h_lo_hi : ν.real {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} ≤
      Real.exp (-c₁ * γ ^ (2 * t)) := by
    set A_lo : ℝ := K_lo * γ ^ t
    have hA_lo_ge_R₀ : R₀ ≤ A_lo := by
      have h1 := (Real.logb_le_iff_le_rpow hγ1
        (div_pos (zero_lt_one.trans_le hR₀_ge1) hK_lo_pos)).mp ht_ge_Rlo
      calc R₀ = (R₀ / K_lo) * K_lo := by rw [div_mul_cancel₀ _ hK_lo_pos.ne']
        _ ≤ γ ^ t * K_lo := mul_le_mul_of_nonneg_right h1 hK_lo_pos.le
        _ = A_lo := mul_comm _ _
    have hae_sub : ({z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} : Set ℝ) ≤ᵐ[ν]
        {z : ℝ | A_lo ≤ |z|} := by
      filter_upwards [hae0] with z hz hle
      have hh_lt : h (x - Real.logb γ |z|) + y - 1 < -t :=
        (Int.sub_one_lt_floor _).trans_le hle
      have hlog_ge : x + y + g_min - 1 + t ≤ Real.logb γ |z| := by
        linarith [(hh_bounds (x - Real.logb γ |z|)).1]
      have hrw : γ ^ (x + y + g_min - 1 + t) = A_lo := by
        dsimp only [A_lo, K_lo]; rw [Real.rpow_add hγ_pos]
      exact hrw ▸ (Real.le_logb_iff_rpow_le hγ1 (abs_pos.mpr hz)).mp hlog_ge
    have hsq_eq : A_lo ^ 2 = K_lo ^ 2 * γ ^ (2 * t) := by
      dsimp only [A_lo]
      rw [mul_pow, ← Real.rpow_natCast (γ ^ t) 2, ← Real.rpow_mul hγ_pos.le,
        Nat.cast_ofNat, mul_comm t 2]
    calc ν.real {z : ℝ | (⌊h (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t}
        ≤ ν.real {z : ℝ | A_lo ≤ |z|} := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
      _ ≤ Real.exp (-a₁ * A_lo ^ 2) := (hgauss_tail A_lo hA_lo_ge_R₀).2
      _ ≤ Real.exp (-c₁ * γ ^ (2 * t)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hsq_eq]
          have hle_c1 : c₁ ≤ a₁ * K_lo ^ 2 := min_le_right _ _
          have hγ2t_nn : 0 ≤ γ ^ (2 * t) := (Real.rpow_pos_of_pos hγ_pos _).le
          have := mul_le_mul_of_nonneg_right hle_c1 hγ2t_nn
          linarith
  exact ⟨h_up_lo, h_up_hi, h_lo_lo, h_lo_hi⟩

/-- **Lemma 1.6 (`\label{lem: tails Z}`, `main.tex:317–325, 690–706`)**: for any majority-type
update function `f` with `(m, β, γ)` and any `d, x, y ∈ ℝ`, `H = ⌊auxH(x - log_γ |Z|) + y⌋`
satisfies `P(H ≥ t) = Θ(γ^{-t})` and `P(H ≤ -t) = exp(-Θ(γ^{2t}))` as `t → ∞`. -/
theorem exists_limit_runtime_tail_bounds_auxH {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (d x y : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀,
      c₁ * γ ^ (-t) ≤
        (gaussianReal d (asympVar γ)).real
          {z : ℝ | t ≤ (⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ : ℝ)} ∧
      (gaussianReal d (asympVar γ)).real
          {z : ℝ | t ≤ (⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ : ℝ)} ≤ c₂ * γ ^ (-t) ∧
      Real.exp (-c₂ * γ ^ (2 * t)) ≤
        (gaussianReal d (asympVar γ)).real
          {z : ℝ | (⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} ∧
      (gaussianReal d (asympVar γ)).real
          {z : ℝ | (⌊auxH f m γ (x - Real.logb γ |z|) + y⌋ : ℝ) ≤ -t} ≤
        Real.exp (-c₁ * γ ^ (2 * t)) := by
  obtain ⟨g_min, g_max, hg, _⟩ := hf.auxG_bounded
  refine exists_limit_tail_bounds_of_linear_sandwich (g_min := g_min) (g_max := g_max)
    hf.gamma_gt_one d x y fun u ↦ ?_
  rw [auxH_def]
  exact ⟨by linarith [(hg u).1], by linarith [(hg u).2]⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`kMajUpdate 3` and `5`) -/

/-- Unconditional joint-hypothesis witness for `3`-majority (`kMajUpdate 3`, `m = 2`, `β = 3`,
`γ = 3 / 2`) starting at `x₀ n = n / 2` (`d = 0`) with fractional-part targets `x = 0, y = 0`,
instantiating all hypotheses and conclusions of Corollary 1.5
(`tendstoInDistribution_runtime_sub_floor_along`), full `ℤ` support
(`measureReal_limit_runtime_eq_pos`), and Lemma 1.6 (`exists_limit_runtime_tail_bounds_auxH`). -/
theorem subsequenceTailLaws_kMajUpdate_three_witness :
    let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
    let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 3) n (x₀ n)
    let x : ℝ := 0
    let y : ℝ := 0
    IsMajorityTypeWith (kMajUpdate 3) 2 3 (3 / 2) ∧
    IsInitialConfig 0 x₀ ∧
    (∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n)) ∧
    x ∈ Ico (0 : ℝ) 1 ∧
    y ∈ Ico (0 : ℝ) 1 ∧
    (∃ nseq : ℕ → ℕ,
      StrictMono nseq ∧
      Tendsto (fun i : ℕ ↦ Int.fract ((1 / 2) * Real.logb (3 / 2) (nseq i : ℝ)))
        atTop (𝓝 x) ∧
      Tendsto (fun i : ℕ ↦ Int.fract (Real.logb 2 (Real.log (nseq i : ℝ)))) atTop (𝓝 y) ∧
      TendstoInDistribution
        (fun i (w : ℕ → ℝ) ↦
          (canonicalRuntime (nseq i) w : ℝ) -
            ((⌊(1 / 2) * Real.logb (3 / 2) (nseq i : ℝ)⌋ : ℝ) +
              (⌊Real.logb 2 (Real.log (nseq i : ℝ))⌋ : ℝ)))
        atTop
        (fun z : ℝ ↦ (⌊auxH (kMajUpdate 3) 2 (3 / 2) (x - Real.logb (3 / 2) |z|) + y⌋ : ℝ))
        (fun i ↦ P (nseq i))
        (gaussianReal 0 (asympVar (3 / 2)))) ∧
    (∀ s : ℤ, 0 < (gaussianReal 0 (asympVar (3 / 2))).real
      {z : ℝ | ⌊auxH (kMajUpdate 3) 2 (3 / 2) (x - Real.logb (3 / 2) |z|) + y⌋ = s}) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀,
      c₁ * (3 / 2 : ℝ) ^ (-t) ≤
        (gaussianReal 0 (asympVar (3 / 2))).real
          {z : ℝ |
            t ≤ (⌊auxH (kMajUpdate 3) 2 (3 / 2) (x - Real.logb (3 / 2) |z|) + y⌋ : ℝ)} ∧
      (gaussianReal 0 (asympVar (3 / 2))).real
          {z : ℝ |
            t ≤ (⌊auxH (kMajUpdate 3) 2 (3 / 2) (x - Real.logb (3 / 2) |z|) + y⌋ : ℝ)} ≤
        c₂ * (3 / 2 : ℝ) ^ (-t) ∧
      Real.exp (-c₂ * (3 / 2 : ℝ) ^ (2 * t)) ≤
        (gaussianReal 0 (asympVar (3 / 2))).real
          {z : ℝ |
            (⌊auxH (kMajUpdate 3) 2 (3 / 2) (x - Real.logb (3 / 2) |z|) + y⌋ : ℝ) ≤ -t} ∧
      (gaussianReal 0 (asympVar (3 / 2))).real
          {z : ℝ |
            (⌊auxH (kMajUpdate 3) 2 (3 / 2) (x - Real.logb (3 / 2) |z|) + y⌋ : ℝ) ≤ -t} ≤
        Real.exp (-c₁ * (3 / 2 : ℝ) ^ (2 * t))) := by
  intro x₀ P x y
  have hf3 : IsMajorityTypeWith (kMajUpdate 3) 2 3 (3 / 2) := isMajorityTypeWith_kMajUpdate_three
  have hx₀ : IsInitialConfig 0 x₀ := by
    rw [isInitialConfig_iff]
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + 0 * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  have hX : ∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n) :=
    fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 3) n (x₀ n)
  have hx : x ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hy : y ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨nseq, hnseq, hfract_x, hfract_y⟩ :=
    exists_strictMono_fract_convergent (m := 2) le_rfl hf3.gamma_gt_one hx hy
  exact ⟨hf3, hx₀, hX, hx, hy,
    ⟨nseq, hnseq, hfract_x, hfract_y,
      tendstoInDistribution_runtime_sub_floor_along hf3 0 hx₀ hX hx hy hnseq hfract_x hfract_y⟩,
    fun s ↦ measureReal_limit_runtime_eq_pos hf3 0 x y s,
    exists_limit_runtime_tail_bounds_auxH hf3 0 x y⟩

/-- Unconditional joint-hypothesis witness for `5`-majority (`kMajUpdate 5`, `m = 3`, `β = 10`,
`γ = 15 / 8`) starting at `x₀ n = n / 2` (`d = 0`) with fractional-part targets `x = 0, y = 0`,
instantiating all hypotheses and conclusions of Corollary 1.5
(`tendstoInDistribution_runtime_sub_floor_along`), full `ℤ` support
(`measureReal_limit_runtime_eq_pos`), and Lemma 1.6 (`exists_limit_runtime_tail_bounds_auxH`). -/
theorem subsequenceTailLaws_kMajUpdate_five_witness :
    let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
    let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 5) n (x₀ n)
    let x : ℝ := 0
    let y : ℝ := 0
    IsMajorityTypeWith (kMajUpdate 5) 3 10 (15 / 8) ∧
    IsInitialConfig 0 x₀ ∧
    (∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n)) ∧
    x ∈ Ico (0 : ℝ) 1 ∧
    y ∈ Ico (0 : ℝ) 1 ∧
    (∃ nseq : ℕ → ℕ,
      StrictMono nseq ∧
      Tendsto (fun i : ℕ ↦ Int.fract ((1 / 2) * Real.logb (15 / 8) (nseq i : ℝ)))
        atTop (𝓝 x) ∧
      Tendsto (fun i : ℕ ↦ Int.fract (Real.logb 3 (Real.log (nseq i : ℝ)))) atTop (𝓝 y) ∧
      TendstoInDistribution
        (fun i (w : ℕ → ℝ) ↦
          (canonicalRuntime (nseq i) w : ℝ) -
            ((⌊(1 / 2) * Real.logb (15 / 8) (nseq i : ℝ)⌋ : ℝ) +
              (⌊Real.logb 3 (Real.log (nseq i : ℝ))⌋ : ℝ)))
        atTop
        (fun z : ℝ ↦
          (⌊auxH (kMajUpdate 5) 3 (15 / 8) (x - Real.logb (15 / 8) |z|) + y⌋ : ℝ))
        (fun i ↦ P (nseq i))
        (gaussianReal 0 (asympVar (15 / 8)))) ∧
    (∀ s : ℤ, 0 < (gaussianReal 0 (asympVar (15 / 8))).real
      {z : ℝ | ⌊auxH (kMajUpdate 5) 3 (15 / 8) (x - Real.logb (15 / 8) |z|) + y⌋ = s}) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ t₀ : ℝ, ∀ t ≥ t₀,
      c₁ * (15 / 8 : ℝ) ^ (-t) ≤
        (gaussianReal 0 (asympVar (15 / 8))).real
          {z : ℝ |
            t ≤ (⌊auxH (kMajUpdate 5) 3 (15 / 8) (x - Real.logb (15 / 8) |z|) + y⌋ : ℝ)} ∧
      (gaussianReal 0 (asympVar (15 / 8))).real
          {z : ℝ |
            t ≤ (⌊auxH (kMajUpdate 5) 3 (15 / 8) (x - Real.logb (15 / 8) |z|) + y⌋ : ℝ)} ≤
        c₂ * (15 / 8 : ℝ) ^ (-t) ∧
      Real.exp (-c₂ * (15 / 8 : ℝ) ^ (2 * t)) ≤
        (gaussianReal 0 (asympVar (15 / 8))).real
          {z : ℝ |
            (⌊auxH (kMajUpdate 5) 3 (15 / 8) (x - Real.logb (15 / 8) |z|) + y⌋ : ℝ) ≤ -t} ∧
      (gaussianReal 0 (asympVar (15 / 8))).real
          {z : ℝ |
            (⌊auxH (kMajUpdate 5) 3 (15 / 8) (x - Real.logb (15 / 8) |z|) + y⌋ : ℝ) ≤ -t} ≤
        Real.exp (-c₁ * (15 / 8 : ℝ) ^ (2 * t))) := by
  intro x₀ P x y
  have hk5 : kMajOrder 5 = 3 := by rw [kMajOrder_def]
  have hlead5 : kMajLeadCoeff 5 = 10 := by
    rw [kMajLeadCoeff_of_odd (k := 5) ⟨2, rfl⟩, show (5 : ℕ) / 2 = 2 by decide,
      show Nat.choose 5 2 = 10 by decide]
    norm_num
  have hslope5 : kMajSlope 5 = 15 / 8 := by
    rw [kMajSlope_def, show (5 : ℕ) - 1 = 4 by decide, show (5 : ℕ) / 2 = 2 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hf5 : IsMajorityTypeWith (kMajUpdate 5) 3 10 (15 / 8) := by
    simpa [hk5, hlead5, hslope5] using isMajorityTypeWith_kMajUpdate (k := 5) (by decide)
  have hx₀ : IsInitialConfig 0 x₀ := by
    rw [isInitialConfig_iff]
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + 0 * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  have hX : ∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n) :=
    fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 5) n (x₀ n)
  have hx : x ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hy : y ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨nseq, hnseq, hfract_x, hfract_y⟩ :=
    exists_strictMono_fract_convergent (m := 3) (by decide) hf5.gamma_gt_one hx hy
  exact ⟨hf5, hx₀, hX, hx, hy,
    ⟨nseq, hnseq, hfract_x, hfract_y,
      tendstoInDistribution_runtime_sub_floor_along hf5 0 hx₀ hX hx hy hnseq hfract_x hfract_y⟩,
    fun s ↦ measureReal_limit_runtime_eq_pos hf5 0 x y s,
    exists_limit_runtime_tail_bounds_auxH hf5 0 x y⟩

end Papers.arxiv_2605_19131
