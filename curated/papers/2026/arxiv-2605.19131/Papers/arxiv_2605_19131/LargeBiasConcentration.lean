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

public import Papers.arxiv_2605_19131.Protocols
public import Papers.arxiv_2605_19131.RuntimeLimit

/-!
# Large-Bias Runtime Concentration and Explicit `k`-Majority Limit Laws

This module proves **Corollary 1.7** together with its
2-point non-integer refinement, linear-`√n` counterexamples, explicit Section 1 `k`-majority
(`k ≥ 3`) limit corollaries, and unconditional joint-hypothesis witnesses from Julian Becker and
Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph*
(`arXiv:2605.19131v2`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19131.largeBiasCenter` and `largeBiasCeil`: real center and integer ceiling
  `s_{n, d}` for initial bias `d √n`.
* `Papers.arxiv_2605_19131.tendsto_largeBias_dominatingOpinion_and_runtime_sandwich`,
  `tendsto_largeBias_dominatingOpinion_and_threePoint_runtime`, and
  `tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime`: **Corollary 1.7**.
* `Papers.arxiv_2605_19131.stochasticallyBounded_consensusTime_sub_largeBias`: large-bias
  `O_P(1)` stochastic boundedness (`main.tex:105–117`).
* `Papers.arxiv_2605_19131.not_largeBias_threePoint_of_linear_sqrt`,
  `not_largeBias_threePoint_of_linear_sqrt_kMajUpdate_three`,
  `not_largeBias_twoPoint_of_linear_sqrt`, and
  `not_largeBias_twoPoint_of_linear_sqrt_kMajUpdate_three`: formal refutations of concentration
  around `s_{n, d}` at `d = (1 / 2 - ε) √n` when `d = o(√n)` is omitted.
* `Papers.arxiv_2605_19131.tendsto_measureReal_dominatingOpinion_X_kMajUpdate`,
  `tendsto_sSup_runtime_tail_kMajUpdate`, `tendsto_sSup_runtime_tail_kMajUpdate_three`, and
  `stochasticallyBounded_consensusTime_kMajUpdate`: Section 1 `k`-majority (`k ≥ 3`) corollaries.
* `Papers.arxiv_2605_19131.largeBiasConcentration_kMajUpdate_three_witness`,
  `largeBiasConcentration_kMajUpdate_five_witness`, `kMajUpdate_three_limitLaws_witness`, and
  `kMajUpdate_five_limitLaws_witness`: unconditional joint-hypothesis witnesses for `3`-majority
  (`m = 2`) and `5`-majority (`m = 3`).

## Source correspondence

* Section 1 (`main.tex:93–125, 326–336`).
* Section 2.6 (`main.tex:707–746`).

## Formalization notes

* In Corollary 1.7 (`\label{cor: concentration for large d}`, `main.tex:326–336`), the upper
  range `0 < d ≤ (1 / 2 - ε) √n` fails when `d_n = (1 / 2 - ε) √n` for sufficiently small
  `ε > 0`, as refuted by `not_largeBias_threePoint_of_linear_sqrt`,
  `not_largeBias_threePoint_of_linear_sqrt_kMajUpdate_three`,
  `not_largeBias_twoPoint_of_linear_sqrt`, and
  `not_largeBias_twoPoint_of_linear_sqrt_kMajUpdate_three`. Under `d_n → ∞` and `d_n = o(√n)`,
  `tendsto_largeBias_dominatingOpinion_and_runtime_sandwich` (`δ = 1/4`) gives concentration on
  `[⌈W_n - 5/4⌉, ⌈W_n - 3/4⌉]` of at most two values (matching `main.tex:120, 325, 742–746`),
  covered unconditionally by the uniform 3-point envelope `{s_{n, d} - 2, s_{n, d} - 1, s_{n, d}}`
  (`tendsto_largeBias_dominatingOpinion_and_threePoint_runtime`) and refining to the literal
  2-point set `{s_{n, d} - 1, s_{n, d}}` whenever `largeBiasCenter` stays uniformly bounded
  away from integers from above (`tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime`). See
  `Papers/arxiv_2605_19131/README.md`.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### Large-Bias Centering Definitions -/

/-- Real runtime center `(1/2) log_γ (n / d^2) + log_m ln n + auxG((1/2) log_γ (n / d^2))` for
large initial bias `d √n` in **Corollary 1.7** (`main.tex:328`). -/
noncomputable def largeBiasCenter (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / d ^ 2)
  z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ z_n

/-- Definitional unfolding of `largeBiasCenter`. -/
theorem largeBiasCenter_def (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (n : ℕ) (d : ℝ) :
    largeBiasCenter f m γ n d =
      (1 / 2) * Real.logb γ ((n : ℝ) / d ^ 2) + Real.logb (m : ℝ) (Real.log (n : ℝ)) +
        auxG f m γ ((1 / 2) * Real.logb γ ((n : ℝ) / d ^ 2)) := by rfl

/-- Integer ceiling `s_{n, d} = ⌈largeBiasCenter f m γ n d⌉` in **Corollary 1.7**
(`main.tex:328`). -/
noncomputable def largeBiasCeil (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (n : ℕ) (d : ℝ) : ℤ :=
  ⌈largeBiasCenter f m γ n d⌉

/-- Definitional unfolding of `largeBiasCeil`. -/
theorem largeBiasCeil_def (f : ℝ → ℝ) (m : ℕ) (γ : ℝ) (n : ℕ) (d : ℝ) :
    largeBiasCeil f m γ n d = ⌈largeBiasCenter f m γ n d⌉ := by rfl

/-! ### Proof of Corollary 1.7 -/

private lemma uniformContinuous_auxH {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    UniformContinuous (auxH f m γ) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ_g, hδ_g_pos, huc_g⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuous_auxG.continuousOn
      (s := Icc (-1 : ℝ) 2)) (ε / 2) (half_pos hε)
  let δ : ℝ := min 1 (min δ_g (ε / 2))
  refine ⟨δ, lt_min zero_lt_one (lt_min hδ_g_pos (half_pos hε)), fun u v huv ↦ ?_⟩
  have huv_1 : |u - v| < 1 := by
    rw [← Real.dist_eq]; exact huv.trans_le (min_le_left _ _)
  have huv_δg : dist (u - (⌊u⌋ : ℝ)) (v - (⌊u⌋ : ℝ)) < δ_g := by
    rw [Real.dist_eq, show (u - (⌊u⌋ : ℝ)) - (v - (⌊u⌋ : ℝ)) = u - v by ring, ← Real.dist_eq]
    exact huv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu_mem : u - (⌊u⌋ : ℝ) ∈ Icc (-1 : ℝ) 2 :=
    ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
  have hv_mem : v - (⌊u⌋ : ℝ) ∈ Icc (-1 : ℝ) 2 :=
    ⟨by linarith [Int.floor_le u, (abs_lt.mp huv_1).2],
      by linarith [Int.lt_floor_add_one u, (abs_lt.mp huv_1).1]⟩
  have hg_u : auxG f m γ (u - (⌊u⌋ : ℝ)) = auxG f m γ u := by
    have h := hf.auxG_add_int (u - (⌊u⌋ : ℝ)) ⌊u⌋
    rw [sub_add_cancel] at h
    exact h.symm
  have hg_v : auxG f m γ (v - (⌊u⌋ : ℝ)) = auxG f m γ v := by
    have h := hf.auxG_add_int (v - (⌊u⌋ : ℝ)) ⌊u⌋
    rw [sub_add_cancel] at h
    exact h.symm
  have hg_dist := huc_g (u - (⌊u⌋ : ℝ)) hu_mem (v - (⌊u⌋ : ℝ)) hv_mem huv_δg
  rw [hg_u, hg_v, Real.dist_eq] at hg_dist
  have hid_lt : |u - v| < ε / 2 := by
    rw [← Real.dist_eq]; exact huv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.dist_eq, auxH_def, auxH_def,
    show (auxG f m γ u + u) - (auxG f m γ v + v) =
      (auxG f m γ u - auxG f m γ v) + (u - v) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Master large-bias runtime sandwich (`\label{cor: concentration for large d}`,
`main.tex:742–746`): for any `d : ℕ → ℝ` with `d n → ∞` and `d n = o(√n)`, any `x₀ : ℕ → ℝ` with
`x₀ n - (n / 2 + d n * √n) = o(d n * √n)`, and any `δ > 0`, with probability tending to `1` opinion
`X` dominates and `⌈largeBiasCenter - 1 - δ⌉ ≤ R_n(X_0) ≤ ⌈largeBiasCenter - 1 + δ⌉`. -/
theorem tendsto_largeBias_dominatingOpinion_and_runtime_sandwich {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {d x₀ : ℕ → ℝ}
    (hd_atTop : Tendsto d atTop atTop)
    (hd_littleO : d =o[atTop] fun n : ℕ ↦ √(n : ℝ))
    (hx₀ : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
      fun n : ℕ ↦ d n * √(n : ℝ))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      let W := largeBiasCenter f m γ n (d n)
      dominatingOpinion n (X n) ω = some Opinion.X ∧
      ⌈W - 1 - δ⌉ ≤ (consensusTime n (X n) ω : ℤ) ∧
      (consensusTime n (X n) ω : ℤ) ≤ ⌈W - 1 + δ⌉}) atTop (𝓝 1) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  obtain ⟨c, hc_pos, q_end, hq_end, a₀, ha₀⟩ :=
    exists_consensusLaw_dominatingOpinion_and_runtime_sandwich hf (half_pos hδ)
  obtain ⟨b₀, hb₀⟩ := ha₀ a₀ le_rfl
  obtain ⟨C₀, hC₀_ge1, hsand_C⟩ := hb₀ b₀ le_rfl
  obtain ⟨η_H, hη_H_pos, huc_H⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_auxH hf) (δ / 2) (half_pos hδ)
  let r_rel : ℝ := min (1 / 2) ((1 - γ ^ (-η_H)) / 2)
  have hr_rel_pos : 0 < r_rel := by
    have hlt1 : γ ^ (-η_H) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hγ1 (by linarith)
    exact lt_min (by norm_num) (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e4 : ℝ := min (1 / 2) (ε / 4)
  let C : ℝ := max C₀ (-Real.log e4 + 1)
  have hC_ge_C₀ : C₀ ≤ C := le_max_left _ _
  have hexp_C_lt : Real.exp (-C) < ε / 4 := by
    have he4_pos : 0 < e4 := lt_min (by norm_num) (by positivity)
    have hle : Real.exp (-C) ≤ Real.exp (Real.log e4 - 1) :=
      Real.exp_le_exp.mpr (by dsimp only [C]; linarith [le_max_right C₀ (-Real.log e4 + 1)])
    have hlt : Real.exp (Real.log e4 - 1) < e4 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log he4_pos]
      exact mul_lt_of_lt_one_right he4_pos (Real.exp_lt_one_iff.mpr (by norm_num))
    exact (hle.trans_lt hlt).trans_le (min_le_right _ _)
  obtain ⟨N₀, hN₀_ge3, hsand⟩ := hsand_C C hC_ge_C₀
  let K_lo : ℝ := 2 * (C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a₀ : ℝ) + (b₀ : ℝ)) * C)
  let K_hi : ℝ := (4 * max 2 (γ ^ (a₀ + 1)))⁻¹
  have hK_hi_pos : 0 < K_hi := by dsimp only [K_hi]; positivity
  filter_upwards [eventually_ge_atTop N₀,
    hd_atTop.eventually (eventually_ge_atTop (max 1 K_lo)),
    hd_littleO.bound hK_hi_pos,
    hx₀.bound hr_rel_pos,
    (Metric.tendsto_nhds.mp hq_end) (ε / 4) (by positivity)]
    with n hnN₀ hd_ge hd_hi hx₀_rel hq_n
  have hn1 : 1 ≤ n := by have := hN₀_ge3; omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hd_ge1 : 1 ≤ d n := (le_max_left 1 K_lo).trans hd_ge
  have hd_pos : 0 < d n := zero_lt_one.trans_le hd_ge1
  have hd_Klo : K_lo ≤ d n := (le_max_right 1 K_lo).trans hd_ge
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd_pos, abs_of_pos hsq_pos] at hd_hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hd_pos hsq_pos)] at hx₀_rel
  set b_val : ℝ := x₀ n - (n : ℝ) / 2
  have hb_rel_abs : |b_val - d n * √(n : ℝ)| ≤ r_rel * (d n * √(n : ℝ)) := by
    have heq : x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ)) = b_val - d n * √(n : ℝ) := by
      dsimp only [b_val]; ring
    rwa [heq] at hx₀_rel
  have hr_le_half : r_rel ≤ 1 / 2 := min_le_left _ _
  have hb_lo_half : (1 / 2) * (d n * √(n : ℝ)) ≤ b_val := by
    have := mul_le_mul_of_nonneg_right hr_le_half (mul_pos hd_pos hsq_pos).le
    linarith [(abs_le.mp hb_rel_abs).1]
  have hb_hi_32 : b_val ≤ (3 / 2) * (d n * √(n : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hr_le_half (mul_pos hd_pos hsq_pos).le
    linarith [(abs_le.mp hb_rel_abs).2]
  have hb_pos : 0 < b_val := lt_of_lt_of_le (by positivity) hb_lo_half
  have hb_sand_lo :
      C ^ (-(1 / 4 : ℝ)) * c * γ ^ (-(a₀ : ℝ) + (b₀ : ℝ)) * C * √(n : ℝ) ≤ b_val := by
    have hmul := mul_le_mul_of_nonneg_right hd_Klo hsq_pos.le
    dsimp only [K_lo] at hmul; linarith
  have hb_sand_hi : max 2 (γ ^ (a₀ + 1)) * b_val ≤ (n : ℝ) := by
    have hmul_sq := mul_le_mul_of_nonneg_right hd_hi hsq_pos.le
    rw [mul_assoc, Real.mul_self_sqrt hnpos.le] at hmul_sq
    dsimp only [K_hi] at hmul_sq
    have hM_pos : 0 < max (2 : ℝ) (γ ^ (a₀ + 1)) := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have hprod_d : max 2 (γ ^ (a₀ + 1)) * (d n * √(n : ℝ)) ≤ (1 / 4) * (n : ℝ) := by
      calc max 2 (γ ^ (a₀ + 1)) * (d n * √(n : ℝ))
          ≤ max 2 (γ ^ (a₀ + 1)) * ((4 * max 2 (γ ^ (a₀ + 1)))⁻¹ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_sq hM_pos.le
        _ = (1 / 4) * (n : ℝ) := by field_simp [hM_pos.ne']
    calc max 2 (γ ^ (a₀ + 1)) * b_val
        ≤ max 2 (γ ^ (a₀ + 1)) * ((3 / 2) * (d n * √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left hb_hi_32 hM_pos.le
      _ = (3 / 2) * (max 2 (γ ^ (a₀ + 1)) * (d n * √(n : ℝ))) := by ring
      _ ≤ (3 / 2) * ((1 / 4) * (n : ℝ)) := mul_le_mul_of_nonneg_left hprod_d (by norm_num)
      _ ≤ (n : ℝ) := by linarith
  have hx₀_le_n : x₀ n ≤ (n : ℝ) := by
    have h2 : 2 * b_val ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left 2 (γ ^ (a₀ + 1))) hb_pos.le).trans hb_sand_hi
    dsimp only [b_val] at h2; linarith
  set W : ℝ := largeBiasCenter f m γ n (d n)
  set μ_val : ℝ := Real.logb (m : ℝ) (Real.log (n : ℝ)) +
    auxH f m γ (Real.logb γ ((n : ℝ) / b_val))
  have hμ_W_close : |μ_val - W| ≤ δ / 2 := by
    have hW_eq : W = Real.logb (m : ℝ) (Real.log (n : ℝ)) +
        auxH f m γ (Real.logb γ (√(n : ℝ) / d n)) := by
      have hrw := runtimeApprox_eq_log_add_auxH f m γ hn1 hd_pos.ne'
      dsimp only [W] at hrw ⊢
      rw [largeBiasCenter_def, hrw, abs_of_pos hd_pos]
    have hratio_eq : (n : ℝ) / b_val = (√(n : ℝ) / d n) * ((d n * √(n : ℝ)) / b_val) := by
      calc (n : ℝ) / b_val = (√(n : ℝ) * √(n : ℝ)) / b_val := by
            rw [Real.mul_self_sqrt hnpos.le]
        _ = (√(n : ℝ) / d n) * ((d n * √(n : ℝ)) / b_val) := by
            field_simp [hd_pos.ne', hb_pos.ne']
    have hquot_bounds : γ ^ (-η_H) < b_val / (d n * √(n : ℝ)) ∧
        b_val / (d n * √(n : ℝ)) < γ ^ η_H := by
      have h1 : 1 - r_rel ≤ b_val / (d n * √(n : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hd_pos hsq_pos)]
        linarith [(abs_le.mp hb_rel_abs).1]
      have h2 : b_val / (d n * √(n : ℝ)) ≤ 1 + r_rel := by
        rw [div_le_iff₀ (mul_pos hd_pos hsq_pos)]
        linarith [(abs_le.mp hb_rel_abs).2]
      have hr_lt : r_rel ≤ (1 - γ ^ (-η_H)) / 2 := min_le_right _ _
      have hγ_neg_lt1 : γ ^ (-η_H) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hγ1 (by linarith)
      have hlo_q : γ ^ (-η_H) < 1 - r_rel := by linarith
      have hhi_q : 1 + r_rel < γ ^ η_H := by
        have hγ_neg_pos : 0 < γ ^ (-η_H) := Real.rpow_pos_of_pos hγ_pos _
        refine lt_of_mul_lt_mul_left ?_ hγ_neg_pos.le
        calc γ ^ (-η_H) * (1 + r_rel)
            < (1 - r_rel) * (1 + r_rel) := mul_lt_mul_of_pos_right hlo_q (by positivity)
          _ < 1 := by nlinarith [hr_rel_pos]
          _ = γ ^ (-η_H) * γ ^ η_H := by
              rw [← Real.rpow_add hγ_pos, neg_add_cancel, Real.rpow_zero]
      exact ⟨hlo_q.trans_le h1, h2.trans_lt hhi_q⟩
    have hlog_diff :
        dist (Real.logb γ ((n : ℝ) / b_val)) (Real.logb γ (√(n : ℝ) / d n)) < η_H := by
      rw [hratio_eq, Real.logb_mul (div_pos hsq_pos hd_pos).ne'
        (div_pos (mul_pos hd_pos hsq_pos) hb_pos).ne', Real.dist_eq, add_sub_cancel_left,
        show (d n * √(n : ℝ)) / b_val = (b_val / (d n * √(n : ℝ)))⁻¹ by rw [inv_div],
        Real.logb_inv, abs_neg, abs_lt]
      exact ⟨(Real.lt_logb_iff_rpow_lt hγ1 (div_pos hb_pos (mul_pos hd_pos hsq_pos))).mpr
          hquot_bounds.1,
        (Real.logb_lt_iff_lt_rpow hγ1 (div_pos hb_pos (mul_pos hd_pos hsq_pos))).mpr
          hquot_bounds.2⟩
    have hH_close := huc_H hlog_diff
    rw [Real.dist_eq] at hH_close
    rw [hW_eq, show μ_val - (Real.logb (m : ℝ) (Real.log (n : ℝ)) +
        auxH f m γ (Real.logb γ (√(n : ℝ) / d n))) =
      auxH f m γ (Real.logb γ ((n : ℝ) / b_val)) -
        auxH f m γ (Real.logb γ (√(n : ℝ) / d n)) by dsimp only [μ_val]; ring]
    exact hH_close.le
  let B_target : Set (ℕ → ℝ) := {w |
    dominatingOpinion n coordProcess w = some Opinion.X ∧
    ⌈W - 1 - δ⌉ ≤ (canonicalRuntime n w : ℤ) ∧
    (canonicalRuntime n w : ℤ) ≤ ⌈W - 1 + δ⌉}
  have hB_meas : MeasurableSet B_target :=
    ((measurableSet_singleton _).preimage (measurable_dominatingOpinion_coordProcess n)).inter
      ((measurableSet_Ici.preimage
        ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
          (measurable_canonicalRuntime n))).inter
        (measurableSet_Iic.preimage
          ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
            (measurable_canonicalRuntime n))))
  have hP_eq_Q : (P n).real {ω |
      dominatingOpinion n (X n) ω = some Opinion.X ∧
      ⌈W - 1 - δ⌉ ≤ (consensusTime n (X n) ω : ℤ) ∧
      (consensusTime n (X n) ω : ℤ) ≤ ⌈W - 1 + δ⌉} =
      (consensusLaw f n (x₀ n)).real B_target := by
    have hpre : ({ω : Ω n |
        dominatingOpinion n (X n) ω = some Opinion.X ∧
        ⌈W - 1 - δ⌉ ≤ (consensusTime n (X n) ω : ℤ) ∧
        (consensusTime n (X n) ω : ℤ) ≤ ⌈W - 1 + δ⌉} : Set (Ω n)) =
        (fun ω t ↦ X n t ω) ⁻¹' B_target := by
      ext ω
      simp only [B_target, mem_ofPred_eq, mem_preimage, dominatingOpinion_eq_some_X_iff,
        consensusTime_def, consensusTimeENat_def, coordProcess_apply, minorityCount_apply]
    rw [hpre, (hX n).measureReal_path_preimage hB_meas]
  have hQ_ge : 1 - q_end n - Real.exp (-C) ≤ (consensusLaw f n (x₀ n)).real B_target := by
    refine (hsand hnN₀ hx₀_le_n hb_sand_lo hb_sand_hi).trans (measureReal_mono fun w hw ↦ ?_)
    refine ⟨hw.1, ?_, ?_⟩
    · exact (Int.ceil_mono (by linarith [(abs_le.mp hμ_W_close).1])).trans hw.2.1
    · exact hw.2.2.trans (Int.ceil_mono (by linarith [(abs_le.mp hμ_W_close).2]))
  have hP_le1 : (P n).real {ω |
      dominatingOpinion n (X n) ω = some Opinion.X ∧
      ⌈W - 1 - δ⌉ ≤ (consensusTime n (X n) ω : ℤ) ∧
      (consensusTime n (X n) ω : ℤ) ≤ ⌈W - 1 + δ⌉} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [Real.dist_eq, sub_zero] at hq_n
  have hq_lt : q_end n < ε / 4 := (le_abs_self _).trans_lt hq_n
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  rw [hP_eq_Q]
  linarith

/-- **Corollary 1.7** (unconditional 3-point
concentration matching `main.tex:120, 326–336, 742–746`): when `d n → ∞` and `d n = o(√n)` with
`x₀ n = n / 2 + d n √n + o(d n √n)`, whp `D_n(X_0) = X` and `R_n(X_0)` lies in the 3-point set
`{s_{n, d} - 2, s_{n, d} - 1, s_{n, d}}` where `s_{n, d} = largeBiasCeil f m γ n (d n)`. -/
theorem tendsto_largeBias_dominatingOpinion_and_threePoint_runtime {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {d x₀ : ℕ → ℝ}
    (hd_atTop : Tendsto d atTop atTop)
    (hd_littleO : d =o[atTop] fun n : ℕ ↦ √(n : ℝ))
    (hx₀ : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
      fun n : ℕ ↦ d n * √(n : ℝ))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      let s := largeBiasCeil f m γ n (d n)
      dominatingOpinion n (X n) ω = some Opinion.X ∧
      (consensusTime n (X n) ω : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)}) atTop (𝓝 1) := by
  have hsand := tendsto_largeBias_dominatingOpinion_and_runtime_sandwich hf hd_atTop hd_littleO
    hx₀ hX (by norm_num : (0 : ℝ) < 1 / 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsand tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n ↦ measureReal_mono fun ω ⟨hdom, hlo, hhi⟩ ↦ ?_
    set W := largeBiasCenter f m γ n (d n)
    set s := largeBiasCeil f m γ n (d n)
    have hs_gt : (s : ℝ) - 1 < W := by
      dsimp only [s, largeBiasCeil]
      linarith [Int.ceil_lt_add_one W]
    have hs_ge : W ≤ (s : ℝ) := Int.le_ceil W
    have hceil_hi : ⌈W - 1 + 1 / 4⌉ ≤ s := Int.ceil_le.mpr (by linarith)
    have hceil_lo : s - 2 ≤ ⌈W - 1 - 1 / 4⌉ := by
      have hgt : ((s - 3 : ℤ) : ℝ) < W - 1 - 1 / 4 := by push_cast; linarith
      have hlt_c : s - 3 < ⌈W - 1 - 1 / 4⌉ := Int.lt_ceil.mpr hgt
      omega
    have hr_lo : s - 2 ≤ (consensusTime n (X n) ω : ℤ) := hceil_lo.trans hlo
    have hr_hi : (consensusTime n (X n) ω : ℤ) ≤ s := hhi.trans hceil_hi
    refine ⟨hdom, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  · exact Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Refinement of **Corollary 1.7** (`main.tex:326–336, 742–746`) to the literal 2-point set
`S_{n, d} = {s_{n, d} - 1, s_{n, d}}` whenever `largeBiasCenter` stays uniformly bounded away from
integers from above (`s_{n, d} - 1 + η ≤ W_n`). -/
theorem tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {d x₀ : ℕ → ℝ}
    (hd_atTop : Tendsto d atTop atTop)
    (hd_littleO : d =o[atTop] fun n : ℕ ↦ √(n : ℝ))
    (hx₀ : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
      fun n : ℕ ↦ d n * √(n : ℝ))
    {η : ℝ} (hη : 0 < η)
    (hmargin : ∀ᶠ n : ℕ in atTop,
      (largeBiasCeil f m γ n (d n) : ℝ) - 1 + η ≤ largeBiasCenter f m γ n (d n))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω |
      let s := largeBiasCeil f m γ n (d n)
      dominatingOpinion n (X n) ω = some Opinion.X ∧
      (consensusTime n (X n) ω : ℤ) ∈ ({s - 1, s} : Set ℤ)}) atTop (𝓝 1) := by
  let δ : ℝ := min (1 / 4) (η / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hη)
  have hsand := tendsto_largeBias_dominatingOpinion_and_runtime_sandwich hf hd_atTop hd_littleO
    hx₀ hX hδ_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsand tendsto_const_nhds ?_ ?_
  · filter_upwards [hmargin] with n hm_n
    refine measureReal_mono fun ω ⟨hdom, hlo, hhi⟩ ↦ ?_
    set W := largeBiasCenter f m γ n (d n)
    set s := largeBiasCeil f m γ n (d n)
    have hs_ge : W ≤ (s : ℝ) := Int.le_ceil W
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_lt_η : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
    have hceil_hi : ⌈W - 1 + δ⌉ ≤ s := Int.ceil_le.mpr (by linarith)
    have hceil_lo : s - 1 ≤ ⌈W - 1 - δ⌉ := by
      have hgt : ((s - 2 : ℤ) : ℝ) < W - 1 - δ := by push_cast; linarith
      have hlt_c : s - 2 < ⌈W - 1 - δ⌉ := Int.lt_ceil.mpr hgt
      omega
    have hr_lo : s - 1 ≤ (consensusTime n (X n) ω : ℤ) := hceil_lo.trans hlo
    have hr_hi : (consensusTime n (X n) ω : ℤ) ≤ s := hhi.trans hceil_hi
    refine ⟨hdom, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  · exact Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Large-bias `O_P(1)` stochastic boundedness (`main.tex:105–117`, `d = ω(1)` case): when
`d n → ∞` and `d n = o(√n)`, `R_n(X_0) = (1/2) log_γ (n / d_n^2) + log_m ln n + O_P(1)`. -/
theorem stochasticallyBounded_consensusTime_sub_largeBias {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {d x₀ : ℕ → ℝ}
    (hd_atTop : Tendsto d atTop atTop)
    (hd_littleO : d =o[atTop] fun n : ℕ ↦ √(n : ℝ))
    (hx₀ : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
      fun n : ℕ ↦ d n * √(n : ℝ))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    StochasticallyBounded P
      (fun n ω ↦ (consensusTime n (X n) ω : ℝ) -
        ((1 / 2) * Real.logb γ ((n : ℝ) / (d n) ^ 2) +
          Real.logb (m : ℝ) (Real.log (n : ℝ))))
      (fun _ ↦ 1) := by
  rw [stochasticallyBounded_iff]
  intro ε hε
  obtain ⟨g_min, g_max, hg_bd, _⟩ := hf.auxG_bounded
  let G : ℝ := max |g_min| |g_max| + 4
  have h3pt := tendsto_largeBias_dominatingOpinion_and_threePoint_runtime hf hd_atTop hd_littleO
    hx₀ hX
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h3pt) ε hε)
  refine ⟨G, N₀, fun n hn ↦ ?_⟩
  have hdist := hN₀ n hn
  rw [Real.dist_eq] at hdist
  set μ_n : ℝ := (1 / 2) * Real.logb γ ((n : ℝ) / (d n) ^ 2) +
    Real.logb (m : ℝ) (Real.log (n : ℝ))
  set W : ℝ := largeBiasCenter f m γ n (d n)
  set s : ℤ := largeBiasCeil f m γ n (d n)
  let E_good : Set (Ω n) := {ω |
    dominatingOpinion n (X n) ω = some Opinion.X ∧
    (consensusTime n (X n) ω : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)}
  have hE_null : NullMeasurableSet E_good (P n) :=
    (((hX n).aemeasurable_dominatingOpinion).nullMeasurable
      (measurableSet_singleton (some Opinion.X))).inter
      (((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp_aemeasurable
        ((hX n).aemeasurable_consensusTime)).nullMeasurable
          (MeasurableSet.of_discrete (s := ({s - 2, s - 1, s} : Set ℤ))))
  have hsub : {ω : Ω n | G * 1 ≤ |(consensusTime n (X n) ω : ℝ) - μ_n|} ⊆ E_goodᶜ := by
    intro ω hω ⟨_, hmem⟩
    rw [mem_ofPred_eq, mul_one] at hω
    have hW_diff : |W - μ_n| ≤ max |g_min| |g_max| := by
      have heq : W - μ_n = auxG f m γ ((1 / 2) * Real.logb γ ((n : ℝ) / (d n) ^ 2)) := by
        dsimp only [W, μ_n, largeBiasCenter]; ring
      rw [heq]
      have hb := hg_bd ((1 / 2) * Real.logb γ ((n : ℝ) / (d n) ^ 2))
      exact abs_le.mpr ⟨by linarith [hb.1, neg_abs_le g_min, le_max_left |g_min| |g_max|],
        by linarith [hb.2, le_abs_self g_max, le_max_right |g_min| |g_max|]⟩
    have hs_lo : W ≤ (s : ℝ) := Int.le_ceil W
    have hs_hi : (s : ℝ) < W + 1 := Int.ceil_lt_add_one W
    have hr_bounds : (s : ℝ) - 2 ≤ (consensusTime n (X n) ω : ℝ) ∧
        (consensusTime n (X n) ω : ℝ) ≤ (s : ℝ) := by
      rcases hmem with rfl_eq | rfl_eq | rfl_eq
      · have hcast : (consensusTime n (X n) ω : ℝ) = ((s - 2 : ℤ) : ℝ) := by
          exact_mod_cast rfl_eq
        push_cast at hcast; exact ⟨by linarith, by linarith⟩
      · have hcast : (consensusTime n (X n) ω : ℝ) = ((s - 1 : ℤ) : ℝ) := by
          exact_mod_cast rfl_eq
        push_cast at hcast; exact ⟨by linarith, by linarith⟩
      · have hcast : (consensusTime n (X n) ω : ℝ) = (s : ℝ) := by exact_mod_cast rfl_eq
        exact ⟨by linarith, by linarith⟩
    have habs_lt : |(consensusTime n (X n) ω : ℝ) - μ_n| < G := by
      dsimp only [G]
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hW_diff).1, hr_bounds.1],
        by linarith [(abs_le.mp hW_diff).2, hr_bounds.2]⟩
    linarith
  calc (P n).real {ω | G * 1 ≤ |(consensusTime n (X n) ω : ℝ) - μ_n|}
      ≤ (P n).real E_goodᶜ := measureReal_mono hsub
    _ = 1 - (P n).real E_good := probReal_compl_eq_one_sub₀ hE_null
    _ ≤ ε := by linarith [(abs_lt.mp hdist).1]

/-! ### Formal Counterexamples to Linear-`√n` Bias in Corollary 1.7 -/

/-- Counterexample refuting the linear-`√n` upper range `0 < d ≤ (1/2 - ε) √n` in
**Corollary 1.7** (`\label{cor: concentration for large d}`, `main.tex:326–336`): for every
majority-type update function `f` (including `m = 2`, e.g., `3`-majority `kMajUpdate 3`), there
exist `ε ∈ (0, 1 / 2)` and `d : ℕ → ℝ` with `d n → ∞` and `0 < d n ≤ (1 / 2 - ε) √n` for all
`n ≥ 1` such that starting from `x₀ n = n / 2 + d n √n`,
`P(R_n(x₀ n) ∈ {s_{n, d} - 2, s_{n, d} - 1, s_{n, d}}) → 0`. -/
theorem not_largeBias_threePoint_of_linear_sqrt {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ d : ℕ → ℝ,
      Tendsto d atTop atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < d n ∧ d n ≤ (1 / 2 - ε) * √(n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        let x₀ := (n : ℝ) / 2 + d n * √(n : ℝ)
        let s := largeBiasCeil f m γ n (d n)
        (consensusLaw f n x₀).real
          {w | (canonicalRuntime n w : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)})
        atTop (𝓝 0) := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hf.two_le_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm1
  have hγ1 : 1 < γ := hf.gamma_gt_one
  obtain ⟨g_min, _, hg_bd, _⟩ := hf.auxG_bounded
  obtain ⟨δ₁, hδ₁_mem, epsPlus, _, eta, q, ht_epsP, _, ht_eta, hq_tend, _, hend⟩ :=
    exists_endingPhase_runtime_bounds_uniform hf
  obtain ⟨r_p, hr_p_pos, hr_p⟩ := Metric.tendsto_nhds_nhds.mp ht_epsP 1 zero_lt_one
  let K_exp : ℕ := ⌈|g_min| + 6⌉₊
  let ε : ℝ := min (min (δ₁ / 2) (r_p / 2)) (min (1 / 8) (Real.exp (-((m : ℝ) ^ K_exp))))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ₁_mem.1) (half_pos hr_p_pos))
    (lt_min (by norm_num) (Real.exp_pos _))
  have hε_lt_eighth : ε ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_lt_half : ε < 1 / 2 := hε_lt_eighth.trans_lt (by norm_num)
  have hε_le_δ₁ : ε ≤ δ₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith [hδ₁_mem.1])
  have hepsP_le1 : epsPlus (1 - ε) ≤ 1 := by
    have hd : dist (1 - ε) 1 < r_p := by
      have hle : ε ≤ r_p / 2 := (min_le_left _ _).trans (min_le_right _ _)
      rw [Real.dist_eq, show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]
      linarith
    have hlt := hr_p hd
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  have hlog_ε_ge : |g_min| + 6 ≤ Real.logb (m : ℝ) |Real.log ε| := by
    have hε_le_exp : ε ≤ Real.exp (-((m : ℝ) ^ K_exp)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlog_le : Real.log ε ≤ -((m : ℝ) ^ K_exp) :=
      (Real.log_le_log hε_pos hε_le_exp).trans_eq (Real.log_exp _)
    have hmpow_pos : 0 < (m : ℝ) ^ K_exp := pow_pos hm_pos K_exp
    have habs_ge : (m : ℝ) ^ K_exp ≤ |Real.log ε| := by
      rw [abs_of_neg (by linarith)]; linarith
    calc |g_min| + 6 ≤ (K_exp : ℝ) := Nat.le_ceil _
      _ = Real.logb (m : ℝ) ((m : ℝ) ^ K_exp) := by
          rw [← Real.rpow_natCast, Real.logb_rpow hm_pos hm1.ne']
      _ ≤ Real.logb (m : ℝ) |Real.log ε| :=
          Real.logb_le_logb_of_le hm1 hmpow_pos habs_ge
  let d : ℕ → ℝ := fun n ↦ (1 / 2 - ε) * √(n : ℝ)
  have hd_atTop : Tendsto d atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by linarith : 0 < 1 / 2 - ε)).congr fun _ ↦ rfl
  refine ⟨ε, ⟨hε_pos, hε_lt_half⟩, d, hd_atTop, fun n hn1 ↦ ?_, ?_⟩
  · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    exact ⟨mul_pos (by linarith) (Real.sqrt_pos.mpr hnpos), le_rfl⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ),
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hε_pos),
      (Metric.tendsto_nhds.mp ht_eta) 1 zero_lt_one] with n hn3 hn_inv4 heta_n
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp only [Function.comp_apply] at hn_inv4
    rw [Real.dist_eq, sub_zero] at heta_n
    have heta_le1 : eta n ≤ 1 := (le_abs_self _).trans (mem_Iio.mp heta_n).le
    set x₀_n : ℝ := (n : ℝ) / 2 + d n * √(n : ℝ)
    have hx₀_eq : x₀_n = (1 - ε) * (n : ℝ) := by
      dsimp only [x₀_n, d]
      rw [mul_assoc, Real.mul_self_sqrt hnpos.le]; ring
    have h1sub_x : 1 - (1 - ε) = ε := by ring
    have hgood := hend hn3 (x := 1 - ε)
      (by rw [h1sub_x]; exact (mem_Iio.mp hn_inv4).le)
      (by rw [h1sub_x]; exact hε_le_δ₁)
      (hx₀_eq ▸ isConsensusProcess_coordProcess f n x₀_n)
    set s : ℤ := largeBiasCeil f m γ n (d n)
    have hW_ge : Real.logb (m : ℝ) (Real.log (n : ℝ)) + g_min ≤
        largeBiasCenter f m γ n (d n) := by
      rw [largeBiasCenter_def]
      have hd2_pos : 0 < (d n) ^ 2 := by
        dsimp only [d]; positivity
      have hd2_le_n : (d n) ^ 2 ≤ (n : ℝ) := by
        dsimp only [d]
        rw [mul_pow, Real.sq_sqrt hnpos.le]
        have hsq_le : (1 / 2 - ε) ^ 2 ≤ 1 := by nlinarith
        exact le_trans (mul_le_mul_of_nonneg_right hsq_le hnpos.le) (one_mul _).le
      have hquot_ge1 : 1 ≤ (n : ℝ) / (d n) ^ 2 := (one_le_div hd2_pos).mpr hd2_le_n
      have hzn_nn : 0 ≤ (1 / 2) * Real.logb γ ((n : ℝ) / (d n) ^ 2) :=
        mul_nonneg (by norm_num) (Real.logb_nonneg hγ1 hquot_ge1)
      have hg_ge := (hg_bd ((1 / 2) * Real.logb γ ((n : ℝ) / (d n) ^ 2))).1
      linarith
    have hs_ge : Real.logb (m : ℝ) (Real.log (n : ℝ)) + g_min ≤ (s : ℝ) :=
      hW_ge.trans (Int.le_ceil _)
    set B_hi : ℤ := ⌈Real.logb (m : ℝ) (Real.log (n : ℝ)) -
      Real.logb (m : ℝ) |Real.log (1 - (1 - ε))| + epsPlus (1 - ε) + eta n⌉
    have hB_hi_le : B_hi ≤ s - 4 := by
      dsimp only [B_hi]
      rw [h1sub_x]
      refine Int.ceil_le.mpr ?_
      push_cast
      linarith [neg_abs_le g_min]
    let U_set : Set (ℕ → ℝ) := {w | (canonicalRuntime n w : ℤ) ≤ B_hi}
    have hU_meas : MeasurableSet U_set :=
      measurableSet_Iic.preimage
        ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℤ)).comp
          (measurable_canonicalRuntime n))
    let _ := (isConsensusProcess_coordProcess f n x₀_n).isProbabilityMeasure
    let _ := (isConsensusProcess_coordProcess f n ((1 - ε) * (n : ℝ))).isProbabilityMeasure
    have hU_prob : 1 - q n ≤ (consensusLaw f n x₀_n).real U_set := by
      rw [hx₀_eq]
      exact hgood.trans (measureReal_mono (s₂ := U_set) fun w hw ↦ hw.2.2)
    have hsub_compl : ({w : ℕ → ℝ |
        (canonicalRuntime n w : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)} : Set (ℕ → ℝ)) ⊆ U_setᶜ := by
      intro w hw hU
      change (canonicalRuntime n w : ℤ) ≤ B_hi at hU
      have hle_s4 : (canonicalRuntime n w : ℤ) ≤ s - 4 := hU.trans hB_hi_le
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hw
      omega
    calc (consensusLaw f n x₀_n).real
          {w | (canonicalRuntime n w : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)}
        ≤ (consensusLaw f n x₀_n).real U_setᶜ := measureReal_mono hsub_compl
      _ = 1 - (consensusLaw f n x₀_n).real U_set := probReal_compl_eq_one_sub hU_meas
      _ ≤ q n := by linarith

/-- Explicit `3`-majority (`kMajUpdate 3`, `m = 2`, `γ = 3 / 2`) specialization of
`not_largeBias_threePoint_of_linear_sqrt` refuting the literal ceiling formula in **Corollary 1.7**
(`main.tex:326–336`) when `d = (1 / 2 - ε) √n`. -/
theorem not_largeBias_threePoint_of_linear_sqrt_kMajUpdate_three :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ d : ℕ → ℝ,
      Tendsto d atTop atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < d n ∧ d n ≤ (1 / 2 - ε) * √(n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        let x₀ := (n : ℝ) / 2 + d n * √(n : ℝ)
        let s := ⌈(1 / 2) * Real.logb (3 / 2) ((n : ℝ) / (d n) ^ 2) +
          Real.logb 2 (Real.log (n : ℝ)) +
          auxG (kMajUpdate 3) 2 (3 / 2)
            ((1 / 2) * Real.logb (3 / 2) ((n : ℝ) / (d n) ^ 2))⌉
        (consensusLaw (kMajUpdate 3) n x₀).real
          {w | (canonicalRuntime n w : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)})
        atTop (𝓝 0) := by
  obtain ⟨ε, hε, d, hd_top, hd_bd, htend⟩ :=
    not_largeBias_threePoint_of_linear_sqrt isMajorityTypeWith_kMajUpdate_three
  refine ⟨ε, hε, d, hd_top, hd_bd, ?_⟩
  simpa only [largeBiasCeil_def, largeBiasCenter_def, Nat.cast_ofNat] using htend

/-- Counterexample refuting the literal 2-point claim `R_n(x₀ n) ∈ {s_{n, d} - 1, s_{n, d}}`
of **Corollary 1.7** (`main.tex:326–336`) under `0 < d ≤ (1 / 2 - ε) √n` for every
majority-type update function `f`. -/
theorem not_largeBias_twoPoint_of_linear_sqrt {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ d : ℕ → ℝ,
      Tendsto d atTop atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < d n ∧ d n ≤ (1 / 2 - ε) * √(n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        let x₀ := (n : ℝ) / 2 + d n * √(n : ℝ)
        let s := largeBiasCeil f m γ n (d n)
        (consensusLaw f n x₀).real
          {w | (canonicalRuntime n w : ℤ) ∈ ({s - 1, s} : Set ℤ)})
        atTop (𝓝 0) := by
  obtain ⟨ε, hε, d, hd_top, hd_bd, htend⟩ := not_largeBias_threePoint_of_linear_sqrt hf
  refine ⟨ε, hε, d, hd_top, hd_bd, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun _ hw ↦ mem_insert_of_mem _ hw)

/-- Explicit `3`-majority (`kMajUpdate 3`, `m = 2`, `γ = 3 / 2`) specialization of
`not_largeBias_twoPoint_of_linear_sqrt` refuting the literal 2-point claim in **Corollary 1.7**
(`main.tex:326–336`) when `d = (1 / 2 - ε) √n`. -/
theorem not_largeBias_twoPoint_of_linear_sqrt_kMajUpdate_three :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ d : ℕ → ℝ,
      Tendsto d atTop atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < d n ∧ d n ≤ (1 / 2 - ε) * √(n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦
        let x₀ := (n : ℝ) / 2 + d n * √(n : ℝ)
        let s := ⌈(1 / 2) * Real.logb (3 / 2) ((n : ℝ) / (d n) ^ 2) +
          Real.logb 2 (Real.log (n : ℝ)) +
          auxG (kMajUpdate 3) 2 (3 / 2)
            ((1 / 2) * Real.logb (3 / 2) ((n : ℝ) / (d n) ^ 2))⌉
        (consensusLaw (kMajUpdate 3) n x₀).real
          {w | (canonicalRuntime n w : ℤ) ∈ ({s - 1, s} : Set ℤ)})
        atTop (𝓝 0) := by
  obtain ⟨ε, hε, d, hd_top, hd_bd, htend⟩ :=
    not_largeBias_twoPoint_of_linear_sqrt isMajorityTypeWith_kMajUpdate_three
  refine ⟨ε, hε, d, hd_top, hd_bd, ?_⟩
  simpa only [largeBiasCeil_def, largeBiasCenter_def, Nat.cast_ofNat] using htend

/-! ### Explicit Section 1 Limit Laws for `k`-Majority (`k ≥ 3`) and `3`-Majority -/

/-- Explicit dominating-opinion limit law for `k`-majority (`k ≥ 3`, `main.tex:122–123`): for
`X_0 = n / 2 + d √n + o(√n)`, `P(D_n^{k-maj}(X_0) = X)` converges to
`√(2(γ^2 - 1) / π) ∫_0^∞ e^{-2(γ^2 - 1)(t - d)^2} dt ∈ (0, 1)` where `γ = kMajSlope k`. -/
theorem tendsto_measureReal_dominatingOpinion_X_kMajUpdate {k : ℕ} (hk : 3 ≤ k)
    (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess (kMajUpdate k) n (x₀ n) (X n) (P n)) :
    let γ := kMajSlope k
    (√(2 * (γ ^ 2 - 1) / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (γ ^ 2 - 1) * (t - d) ^ 2)) ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n : ℕ ↦ (P n).real {ω | dominatingOpinion n (X n) ω = some Opinion.X})
        atTop
        (𝓝 (√(2 * (γ ^ 2 - 1) / Real.pi) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-2 * (γ ^ 2 - 1) * (t - d) ^ 2))) := by
  have hf := isMajorityTypeWith_kMajUpdate hk
  have hγ1 : 1 < kMajSlope k := hf.gamma_gt_one
  have hint := measureReal_Ici_zero_asympGaussian_eq_integral hγ1 d
  refine ⟨hint ▸ measureReal_Ici_zero_asympGaussian_mem_Ioo hγ1 d, ?_⟩
  rw [← hint]
  exact tendsto_measureReal_dominatingOpinion_X hf d hx₀ hX

/-- Uniform runtime tail law (**Theorem 1.3**) specialized to `k`-majority (`k ≥ 3`,
`main.tex:93–125`). -/
theorem tendsto_sSup_runtime_tail_kMajUpdate {k : ℕ} (hk : 3 ≤ k)
    (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess (kMajUpdate k) n (x₀ n) (X n) (P n)) :
    let m := kMajOrder k
    let γ := kMajSlope k
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        (gaussianReal d (asympVar γ)).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb γ ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (m : ℝ) (Real.log (n : ℝ)) +
            auxG (kMajUpdate k) m γ z_n}|))
      atTop (𝓝 0) :=
  tendsto_sSup_runtime_tail_sub_auxG (isMajorityTypeWith_kMajUpdate hk) d hx₀ hX

/-- Uniform runtime tail law (**Theorem 1.3**) specialized to `3`-majority (`kMajUpdate 3`, `m = 2`,
`γ = 3 / 2`). -/
theorem tendsto_sSup_runtime_tail_kMajUpdate_three (d : ℝ) {x₀ : ℕ → ℝ}
    (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {ω | (s : ℝ) ≤ (consensusTime n (X n) ω : ℝ)} -
        (gaussianReal d (asympVar (3 / 2))).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb (3 / 2) ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb 2 (Real.log (n : ℝ)) +
            auxG (kMajUpdate 3) 2 (3 / 2) z_n}|))
      atTop (𝓝 0) :=
  tendsto_sSup_runtime_tail_sub_auxG isMajorityTypeWith_kMajUpdate_three d hx₀ hX

/-- Stochastic boundedness `R_n^{k-maj}(X_0) = (1/2) log_γ n + log_m ln n + O_P(1)` for `k`-majority
(`k ≥ 3`, `main.tex:105–117`, `d = O(1)` case). -/
theorem stochasticallyBounded_consensusTime_kMajUpdate {k : ℕ} (hk : 3 ≤ k)
    (d : ℝ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess (kMajUpdate k) n (x₀ n) (X n) (P n)) :
    StochasticallyBounded P
      (fun n ω ↦ (consensusTime n (X n) ω : ℝ) -
        ((1 / 2) * Real.logb (kMajSlope k) (n : ℝ) +
          Real.logb (kMajOrder k : ℝ) (Real.log (n : ℝ))))
      (fun _ ↦ 1) :=
  stochasticallyBounded_consensusTime_sub (isMajorityTypeWith_kMajUpdate hk) d hx₀ hX

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

private lemma isMajorityTypeWith_kMajUpdate_five :
    IsMajorityTypeWith (kMajUpdate 5) 3 10 (15 / 8) := by
  have hk5 : kMajOrder 5 = 3 := by rw [kMajOrder_def]
  have hlead5 : kMajLeadCoeff 5 = 10 := by
    rw [kMajLeadCoeff_of_odd (k := 5) ⟨2, rfl⟩, show (5 : ℕ) / 2 = 2 by decide,
      show Nat.choose 5 2 = 10 by decide]
    norm_num
  have hslope5 : kMajSlope 5 = 15 / 8 := by
    rw [kMajSlope_def, show (5 : ℕ) - 1 = 4 by decide, show (5 : ℕ) / 2 = 2 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  simpa [hk5, hlead5, hslope5] using isMajorityTypeWith_kMajUpdate (k := 5) (by decide)

private lemma exists_largeBias_margin_seq {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) :
    ∃ d x₀ : ℕ → ℝ,
      Tendsto d atTop atTop ∧
      (d =o[atTop] fun n : ℕ ↦ √(n : ℝ)) ∧
      ((fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
        fun n : ℕ ↦ d n * √(n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop,
        (largeBiasCeil f m γ n (d n) : ℝ) - 1 + (1 / 2 : ℝ) ≤
          largeBiasCenter f m γ n (d n)) := by
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hγ_pos : 0 < γ := hf.gamma_pos
  obtain ⟨u_lo, hu_lo⟩ := hf.surjective_auxH (-1 / 2 : ℝ)
  obtain ⟨u_hi, hu_hi⟩ := hf.surjective_auxH (1 / 2 : ℝ)
  let k : ℕ → ℤ := fun n ↦ ⌊(1 / 4 : ℝ) * Real.logb γ (n : ℝ)⌋
  let y : ℕ → ℝ := fun n ↦
    (⌊Real.logb (m : ℝ) (Real.log (n : ℝ))⌋ : ℝ) + 1 / 2 - Real.logb (m : ℝ) (Real.log (n : ℝ))
  let u : ℕ → ℝ := fun n ↦ Function.invFun (auxH f m γ) (y n)
  have hu_eq : ∀ n : ℕ, auxH f m γ (u n) = y n :=
    fun n ↦ Function.invFun_eq (hf.surjective_auxH (y n))
  have hy_bd : ∀ n : ℕ, -1 / 2 ≤ y n ∧ y n ≤ 1 / 2 := fun n ↦ by
    dsimp only [y]
    have hfl := Int.floor_le (Real.logb (m : ℝ) (Real.log (n : ℝ)))
    have hlt := Int.lt_floor_add_one (Real.logb (m : ℝ) (Real.log (n : ℝ)))
    exact ⟨by linarith, by linarith⟩
  have hu_bd : ∀ n : ℕ, u_lo ≤ u n ∧ u n ≤ u_hi := fun n ↦ by
    have h1 : auxH f m γ u_lo ≤ auxH f m γ (u n) := by
      rw [hu_lo, hu_eq]; exact (hy_bd n).1
    have h2 : auxH f m γ (u n) ≤ auxH f m γ u_hi := by
      rw [hu_eq, hu_hi]; exact (hy_bd n).2
    exact ⟨hf.strictMono_auxH.le_iff_le.mp h1, hf.strictMono_auxH.le_iff_le.mp h2⟩
  let z : ℕ → ℝ := fun n ↦ (k n : ℝ) + u n
  let d : ℕ → ℝ := fun n ↦ √(n : ℝ) * γ ^ (-z n)
  have hz_bd : ∀ n : ℕ,
      (1 / 4 : ℝ) * Real.logb γ (n : ℝ) - 1 + u_lo ≤ z n ∧
        z n ≤ (1 / 4 : ℝ) * Real.logb γ (n : ℝ) + u_hi := fun n ↦ by
    have hfl := Int.floor_le ((1 / 4 : ℝ) * Real.logb γ (n : ℝ))
    have hlt := Int.lt_floor_add_one ((1 / 4 : ℝ) * Real.logb γ (n : ℝ))
    have hub := hu_bd n
    dsimp only [z, k]
    exact ⟨by linarith, by linarith⟩
  have hrpow_logb_neg : ∀ {n : ℕ}, 1 ≤ n →
      γ ^ (-(1 / 4 : ℝ) * Real.logb γ (n : ℝ)) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := fun {n} hn1 ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [mul_comm, Real.rpow_mul hγ_pos.le, Real.rpow_logb hγ_pos hγ1.ne' hnpos]
  have hd_bounds : ∀ {n : ℕ}, 1 ≤ n →
      γ ^ (-u_hi) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ d n ∧
        γ ^ (-z n) ≤ γ ^ (1 - u_lo) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := fun {n} hn1 ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlo_exp : -(1 / 4 : ℝ) * Real.logb γ (n : ℝ) - u_hi ≤ -z n := by
      linarith [(hz_bd n).2]
    have hhi_exp : -z n ≤ -(1 / 4 : ℝ) * Real.logb γ (n : ℝ) + (1 - u_lo) := by
      linarith [(hz_bd n).1]
    have hpow_lo : γ ^ (-u_hi) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ γ ^ (-z n) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hγ1.le hlo_exp
      rw [sub_eq_add_neg, Real.rpow_add hγ_pos, hrpow_logb_neg hn1] at h1
      linarith
    have hpow_hi : γ ^ (-z n) ≤ γ ^ (1 - u_lo) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hγ1.le hhi_exp
      rw [Real.rpow_add hγ_pos, hrpow_logb_neg hn1] at h1
      linarith
    have hsq_rpow : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    have hcomb : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hnpos]; norm_num
    refine ⟨?_, hpow_hi⟩
    dsimp only [d]
    calc γ ^ (-u_hi) * (n : ℝ) ^ (1 / 4 : ℝ)
        = (n : ℝ) ^ (1 / 2 : ℝ) * (γ ^ (-u_hi) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [← hcomb]; ring
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * γ ^ (-z n) :=
          mul_le_mul_of_nonneg_left hpow_lo (Real.rpow_nonneg hnpos.le _)
      _ = √(n : ℝ) * γ ^ (-z n) := by rw [← hsq_rpow]
  have hd_atTop : Tendsto d atTop atTop := by
    have h14 : Tendsto (fun n : ℕ ↦ γ ^ (-u_hi) * (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (Real.rpow_pos_of_pos hγ_pos _)
    refine tendsto_atTop_mono' atTop ?_ h14
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    exact (hd_bounds hn1).1
  have hγ_neg_z_tend : Tendsto (fun n : ℕ ↦ γ ^ (-z n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ γ ^ (1 - u_lo) * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul (γ ^ (1 - u_lo))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦ (Real.rpow_pos_of_pos hγ_pos _).le) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    exact (hd_bounds hn1).2
  have hd_littleO : d =o[atTop] fun n : ℕ ↦ √(n : ℝ) := by
    have h1 : (fun n : ℕ ↦ γ ^ (-z n)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr hγ_neg_z_tend
    exact (h1.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ ↦ √(n : ℝ)) atTop)).congr
      (fun n ↦ by dsimp only [d]; ring) (fun _ ↦ one_mul _)
  have hmargin : ∀ᶠ n : ℕ in atTop,
      (largeBiasCeil f m γ n (d n) : ℝ) - 1 + (1 / 2 : ℝ) ≤
        largeBiasCenter f m γ n (d n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hzn_eq : (1 / 2 : ℝ) * Real.logb γ ((n : ℝ) / (d n) ^ 2) = z n := by
      have hdn_sq : (d n) ^ 2 = (n : ℝ) * γ ^ (-(2 * z n)) := by
        dsimp only [d]
        rw [mul_pow, Real.sq_sqrt hnpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]
        push_cast; ring_nf
      rw [hdn_sq, Real.rpow_neg hγ_pos.le, div_mul_eq_div_mul_one_div, div_self hnpos.ne',
        one_mul, div_inv_eq_mul, one_mul, Real.logb_rpow hγ_pos hγ1.ne']
      ring
    have hW_eq : largeBiasCenter f m γ n (d n) =
        ((k n + ⌊Real.logb (m : ℝ) (Real.log (n : ℝ))⌋ : ℤ) : ℝ) + 1 / 2 := by
      rw [largeBiasCenter_def, hzn_eq]
      have hg_shift : auxG f m γ (z n) = auxG f m γ (u n) := by
        dsimp only [z]
        rw [add_comm, hf.auxG_add_int (u n) (k n)]
      rw [hg_shift, show z n + Real.logb (m : ℝ) (Real.log (n : ℝ)) + auxG f m γ (u n) =
          (k n : ℝ) + Real.logb (m : ℝ) (Real.log (n : ℝ)) + (auxG f m γ (u n) + u n) by
        dsimp only [z]; ring, ← auxH_def, hu_eq]
      dsimp only [y]
      push_cast; ring
    have hceil_eq : largeBiasCeil f m γ n (d n) =
        k n + ⌊Real.logb (m : ℝ) (Real.log (n : ℝ))⌋ + 1 := by
      rw [largeBiasCeil_def, hW_eq, Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil_eq, hW_eq]
    push_cast; linarith
  let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2 + d n * √(n : ℝ)
  have hx₀ : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
      fun n : ℕ ↦ d n * √(n : ℝ) := by
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  exact ⟨d, x₀, hd_atTop, hd_littleO, hx₀, hmargin⟩

/-- Unconditional joint-hypothesis witness for `3`-majority (`kMajUpdate 3`, `m = 2`, `β = 3`,
`γ = 3 / 2`) instantiating all hypotheses and conclusions of **Corollary 1.7**
(`tendsto_largeBias_dominatingOpinion_and_threePoint_runtime`,
`tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime` with margin `η = 1 / 2`) and large-bias
stochastic boundedness (`stochasticallyBounded_consensusTime_sub_largeBias`). -/
theorem largeBiasConcentration_kMajUpdate_three_witness :
    ∃ d x₀ : ℕ → ℝ,
      let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 3) n (x₀ n)
      IsMajorityTypeWith (kMajUpdate 3) 2 3 (3 / 2) ∧
      Tendsto d atTop atTop ∧
      (d =o[atTop] fun n : ℕ ↦ √(n : ℝ)) ∧
      ((fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
        fun n : ℕ ↦ d n * √(n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop,
        (largeBiasCeil (kMajUpdate 3) 2 (3 / 2) n (d n) : ℝ) - 1 + (1 / 2 : ℝ) ≤
          largeBiasCenter (kMajUpdate 3) 2 (3 / 2) n (d n)) ∧
      (∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n)) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {w |
        let s := largeBiasCeil (kMajUpdate 3) 2 (3 / 2) n (d n)
        dominatingOpinion n coordProcess w = some Opinion.X ∧
        (canonicalRuntime n w : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {w |
        let s := largeBiasCeil (kMajUpdate 3) 2 (3 / 2) n (d n)
        dominatingOpinion n coordProcess w = some Opinion.X ∧
        (canonicalRuntime n w : ℤ) ∈ ({s - 1, s} : Set ℤ)}) atTop (𝓝 1) ∧
      StochasticallyBounded P
        (fun n w ↦ (canonicalRuntime n w : ℝ) -
          ((1 / 2) * Real.logb (3 / 2) ((n : ℝ) / (d n) ^ 2) +
            Real.logb 2 (Real.log (n : ℝ))))
        (fun _ ↦ 1) := by
  obtain ⟨d, x₀, hd_top, hd_o, hx₀, hmargin⟩ :=
    exists_largeBias_margin_seq isMajorityTypeWith_kMajUpdate_three
  have hX := fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 3) n (x₀ n)
  exact ⟨d, x₀, isMajorityTypeWith_kMajUpdate_three, hd_top, hd_o, hx₀, hmargin, hX,
    tendsto_largeBias_dominatingOpinion_and_threePoint_runtime
      isMajorityTypeWith_kMajUpdate_three hd_top hd_o hx₀ hX,
    tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime
      isMajorityTypeWith_kMajUpdate_three hd_top hd_o hx₀ (by norm_num) hmargin hX,
    stochasticallyBounded_consensusTime_sub_largeBias
      isMajorityTypeWith_kMajUpdate_three hd_top hd_o hx₀ hX⟩

/-- Unconditional joint-hypothesis witness for `5`-majority (`kMajUpdate 5`, `m = 3`, `β = 10`,
`γ = 15 / 8`) instantiating all hypotheses and conclusions of **Corollary 1.7**
(`tendsto_largeBias_dominatingOpinion_and_threePoint_runtime`,
`tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime` with margin `η = 1 / 2`) and large-bias
stochastic boundedness (`stochasticallyBounded_consensusTime_sub_largeBias`). -/
theorem largeBiasConcentration_kMajUpdate_five_witness :
    ∃ d x₀ : ℕ → ℝ,
      let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 5) n (x₀ n)
      IsMajorityTypeWith (kMajUpdate 5) 3 10 (15 / 8) ∧
      Tendsto d atTop atTop ∧
      (d =o[atTop] fun n : ℕ ↦ √(n : ℝ)) ∧
      ((fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + d n * √(n : ℝ))) =o[atTop]
        fun n : ℕ ↦ d n * √(n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop,
        (largeBiasCeil (kMajUpdate 5) 3 (15 / 8) n (d n) : ℝ) - 1 + (1 / 2 : ℝ) ≤
          largeBiasCenter (kMajUpdate 5) 3 (15 / 8) n (d n)) ∧
      (∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n)) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {w |
        let s := largeBiasCeil (kMajUpdate 5) 3 (15 / 8) n (d n)
        dominatingOpinion n coordProcess w = some Opinion.X ∧
        (canonicalRuntime n w : ℤ) ∈ ({s - 2, s - 1, s} : Set ℤ)}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {w |
        let s := largeBiasCeil (kMajUpdate 5) 3 (15 / 8) n (d n)
        dominatingOpinion n coordProcess w = some Opinion.X ∧
        (canonicalRuntime n w : ℤ) ∈ ({s - 1, s} : Set ℤ)}) atTop (𝓝 1) ∧
      StochasticallyBounded P
        (fun n w ↦ (canonicalRuntime n w : ℝ) -
          ((1 / 2) * Real.logb (15 / 8) ((n : ℝ) / (d n) ^ 2) +
            Real.logb 3 (Real.log (n : ℝ))))
        (fun _ ↦ 1) := by
  obtain ⟨d, x₀, hd_top, hd_o, hx₀, hmargin⟩ :=
    exists_largeBias_margin_seq isMajorityTypeWith_kMajUpdate_five
  have hX := fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 5) n (x₀ n)
  exact ⟨d, x₀, isMajorityTypeWith_kMajUpdate_five, hd_top, hd_o, hx₀, hmargin, hX,
    tendsto_largeBias_dominatingOpinion_and_threePoint_runtime
      isMajorityTypeWith_kMajUpdate_five hd_top hd_o hx₀ hX,
    tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime
      isMajorityTypeWith_kMajUpdate_five hd_top hd_o hx₀ (by norm_num) hmargin hX,
    stochasticallyBounded_consensusTime_sub_largeBias
      isMajorityTypeWith_kMajUpdate_five hd_top hd_o hx₀ hX⟩

/-- Unconditional joint-hypothesis witness for `3`-majority (`kMajUpdate 3`, `m = 2`, `γ = 3 / 2`)
with `d = 1` (`x₀ n = n / 2 + √n`), instantiating all hypotheses and conclusions of
`tendsto_measureReal_dominatingOpinion_X_kMajUpdate`, `tendsto_sSup_runtime_tail_kMajUpdate`,
`tendsto_sSup_runtime_tail_kMajUpdate_three`, and
`stochasticallyBounded_consensusTime_kMajUpdate`. -/
theorem kMajUpdate_three_limitLaws_witness :
    let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2 + √(n : ℝ)
    let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 3) n (x₀ n)
    IsInitialConfig 1 x₀ ∧
    (∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n)) ∧
    ((√(2 * ((kMajSlope 3) ^ 2 - 1) / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-2 * ((kMajSlope 3) ^ 2 - 1) * (t - 1) ^ 2)) ∈
        Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n : ℕ ↦ (P n).real {w | dominatingOpinion n coordProcess w = some Opinion.X})
        atTop
        (𝓝 (√(2 * ((kMajSlope 3) ^ 2 - 1) / Real.pi) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-2 * ((kMajSlope 3) ^ 2 - 1) * (t - 1) ^ 2)))) ∧
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} -
        (gaussianReal 1 (asympVar (kMajSlope 3))).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb (kMajSlope 3) ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (kMajOrder 3 : ℝ) (Real.log (n : ℝ)) +
            auxG (kMajUpdate 3) (kMajOrder 3) (kMajSlope 3) z_n}|))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} -
        (gaussianReal 1 (asympVar (3 / 2))).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb (3 / 2) ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb 2 (Real.log (n : ℝ)) +
            auxG (kMajUpdate 3) 2 (3 / 2) z_n}|))
      atTop (𝓝 0) ∧
    StochasticallyBounded P
      (fun n w ↦ (canonicalRuntime n w : ℝ) -
        ((1 / 2) * Real.logb (kMajSlope 3) (n : ℝ) +
          Real.logb (kMajOrder 3 : ℝ) (Real.log (n : ℝ))))
      (fun _ ↦ 1) := by
  intro x₀ P
  have hx₀ : IsInitialConfig 1 x₀ := by
    rw [isInitialConfig_iff]
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + 1 * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  have hX : ∀ n, IsConsensusProcess (kMajUpdate 3) n (x₀ n) coordProcess (P n) :=
    fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 3) n (x₀ n)
  exact ⟨hx₀, hX,
    tendsto_measureReal_dominatingOpinion_X_kMajUpdate (k := 3) le_rfl 1 hx₀ hX,
    tendsto_sSup_runtime_tail_kMajUpdate (k := 3) le_rfl 1 hx₀ hX,
    tendsto_sSup_runtime_tail_kMajUpdate_three 1 hx₀ hX,
    stochasticallyBounded_consensusTime_kMajUpdate (k := 3) le_rfl 1 hx₀ hX⟩

/-- Unconditional joint-hypothesis witness for `5`-majority (`kMajUpdate 5`, `m = 3`, `γ = 15 / 8`)
with `d = 1` (`x₀ n = n / 2 + √n`), instantiating all hypotheses and conclusions of
`tendsto_measureReal_dominatingOpinion_X_kMajUpdate`, `tendsto_sSup_runtime_tail_kMajUpdate`, and
`stochasticallyBounded_consensusTime_kMajUpdate`. -/
theorem kMajUpdate_five_limitLaws_witness :
    let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / 2 + √(n : ℝ)
    let P : ℕ → Measure (ℕ → ℝ) := fun n ↦ consensusLaw (kMajUpdate 5) n (x₀ n)
    IsInitialConfig 1 x₀ ∧
    (∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n)) ∧
    ((√(2 * ((kMajSlope 5) ^ 2 - 1) / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-2 * ((kMajSlope 5) ^ 2 - 1) * (t - 1) ^ 2)) ∈
        Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n : ℕ ↦ (P n).real {w | dominatingOpinion n coordProcess w = some Opinion.X})
        atTop
        (𝓝 (√(2 * ((kMajSlope 5) ^ 2 - 1) / Real.pi) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-2 * ((kMajSlope 5) ^ 2 - 1) * (t - 1) ^ 2)))) ∧
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun s : ℤ ↦
      |(P n).real {w | (s : ℝ) ≤ (canonicalRuntime n w : ℝ)} -
        (gaussianReal 1 (asympVar (kMajSlope 5))).real {z : ℝ |
          let z_n := (1 / 2) * Real.logb (kMajSlope 5) ((n : ℝ) / z ^ 2)
          (s : ℝ) ≤ z_n + Real.logb (kMajOrder 5 : ℝ) (Real.log (n : ℝ)) +
            auxG (kMajUpdate 5) (kMajOrder 5) (kMajSlope 5) z_n}|))
      atTop (𝓝 0) ∧
    StochasticallyBounded P
      (fun n w ↦ (canonicalRuntime n w : ℝ) -
        ((1 / 2) * Real.logb (kMajSlope 5) (n : ℝ) +
          Real.logb (kMajOrder 5 : ℝ) (Real.log (n : ℝ))))
      (fun _ ↦ 1) := by
  intro x₀ P
  have hx₀ : IsInitialConfig 1 x₀ := by
    rw [isInitialConfig_iff]
    have h0 : (fun n : ℕ ↦ x₀ n - ((n : ℝ) / 2 + 1 * √(n : ℝ))) = fun _ ↦ 0 := by
      ext n; dsimp only [x₀]; ring
    rw [h0]
    exact Asymptotics.isLittleO_zero _ _
  have hX : ∀ n, IsConsensusProcess (kMajUpdate 5) n (x₀ n) coordProcess (P n) :=
    fun n ↦ isConsensusProcess_coordProcess (kMajUpdate 5) n (x₀ n)
  exact ⟨hx₀, hX,
    tendsto_measureReal_dominatingOpinion_X_kMajUpdate (k := 5) (by decide) 1 hx₀ hX,
    tendsto_sSup_runtime_tail_kMajUpdate (k := 5) (by decide) 1 hx₀ hX,
    stochasticallyBounded_consensusTime_kMajUpdate (k := 5) (by decide) 1 hx₀ hX⟩

end Papers.arxiv_2605_19131
