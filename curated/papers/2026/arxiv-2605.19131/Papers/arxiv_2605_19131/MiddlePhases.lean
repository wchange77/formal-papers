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

public import Papers.arxiv_2605_19131.MarkovCoupling
public import Papers.arxiv_2605_19131.UpdateFunction

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Middle-Phase Trajectory Concentration

This module formalizes Lemma 1.9 from Julian Becker and
Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph*
(`arXiv:2605.19131v2`), establishing trajectory concentration around deterministic `f`-iterates
after an early-phase cutoff round `t₁`.

## Main declarations

* `Papers.arxiv_2605_19131.middlePhasePathEvent` and `measurableSet_middlePhasePathEvent`:
  measurable path-space middle-phase concentration event `E_C`.
* `Papers.arxiv_2605_19131.measureReal_middlePhasePathEvent_ge`,
  `IsConsensusProcess.measureReal_middlePhases_ge`,
  `IsConsensusProcess.measureReal_leadProcess_mem_middlePhasePathEvent_ge`, and
  `IsConsensusProcess.measureReal_leadProcess_middlePhases_ge`: path-law, general-process, and
  symmetry-reduced `leadProcess` forms of Lemma 1.9.

## Source correspondence

* Section 1.2 (`\label{lem: MiddlePhases}`, `main.tex:413–419`) and Section 2
  (`\label{subsec: Proof of Middle Phases}`, `main.tex:828–891`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### Lemma 1.9: Middle-Phase Trajectory Concentration -/

/-- Recursive middle-phase error radius `r_0 = √C`, `r_{t+1} = γ r_t + √C (t + 1)`
(`\label{subsec: Proof of Middle Phases}`, lines 840–842, 864, 885). -/
noncomputable def middleRadius (γ C : ℝ) : ℕ → ℝ
  | 0 => √C
  | t + 1 => γ * middleRadius γ C t + √C * ((t : ℝ) + 1)

@[simp]
private lemma middleRadius_zero (γ C : ℝ) : middleRadius γ C 0 = √C := rfl

@[simp]
private lemma middleRadius_succ (γ C : ℝ) (t : ℕ) :
    middleRadius γ C (t + 1) = γ * middleRadius γ C t + √C * ((t : ℝ) + 1) := rfl

private lemma sum_arith_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, ((j : ℝ) + 1) * q ^ (j + 1) ≤ q / (1 - q) ^ 2 := by
  have hident : (1 - q) ^ 2 * ∑ j ∈ Finset.range t, ((j : ℝ) + 1) * q ^ (j + 1) =
      q - ((t : ℝ) + 1) * q ^ (t + 1) + (t : ℝ) * q ^ (t + 2) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hq1)), mul_comm, hident]
  have hrem : 0 ≤ q ^ (t + 1) * ((t : ℝ) * (1 - q) + 1) :=
    mul_nonneg (pow_nonneg hq0 _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hq1.le)) zero_le_one)
  linarith [show ((t : ℝ) + 1) * q ^ (t + 1) - (t : ℝ) * q ^ (t + 2) =
    q ^ (t + 1) * ((t : ℝ) * (1 - q) + 1) by ring]

private lemma middleRadius_le_middleConst {γ C : ℝ} (hγ : 1 < γ) (t : ℕ) :
    middleRadius γ C t ≤ middleConst γ * γ ^ t * √C := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hclosed : middleRadius γ C t =
      √C * γ ^ t * (1 + ∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (γ⁻¹) ^ (j + 1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [middleRadius_succ, ih, Finset.sum_range_succ]
      have hcancel : γ ^ (t + 1) * (γ⁻¹) ^ (t + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
      calc γ * (√C * γ ^ t * (1 + ∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (γ⁻¹) ^ (j + 1))) +
            √C * ((t : ℝ) + 1)
          = √C * γ ^ (t + 1) * (1 + ∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (γ⁻¹) ^ (j + 1)) +
              √C * ((t : ℝ) + 1) * (γ ^ (t + 1) * (γ⁻¹) ^ (t + 1)) := by
            rw [hcancel, mul_one, pow_succ']; ring
        _ = √C * γ ^ (t + 1) *
              (1 + (∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (γ⁻¹) ^ (j + 1) +
                ((t : ℝ) + 1) * (γ⁻¹) ^ (t + 1))) := by ring
  rw [hclosed, middleConst_apply]
  have hq0 : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ_pos.le
  have hq1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hsum := sum_arith_geom_le hq0 hq1 t
  have hfrac : γ⁻¹ / (1 - γ⁻¹) ^ 2 = γ / (γ - 1) ^ 2 := by
    have hne1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
    field_simp [hγ_pos.ne', hne1]
  rw [hfrac] at hsum
  calc √C * γ ^ t * (1 + ∑ j ∈ Finset.range t, ((j : ℝ) + 1) * (γ⁻¹) ^ (j + 1))
      ≤ √C * γ ^ t * (1 + γ / (γ - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Real.sqrt_nonneg C) (pow_nonneg hγ_pos.le t))
    _ = (1 + γ / (γ - 1) ^ 2) * γ ^ t * √C := by ring

private lemma sum_two_mul_exp_neg_two_sq_le {C : ℝ} (hC : 1 ≤ C) (T : ℕ) :
    ∑ s ∈ Finset.range T, 2 * Real.exp (-2 * C * ((s : ℝ) + 1) ^ 2) ≤ Real.exp (-C) := by
  have hexp_le : ∀ s : ℕ,
      Real.exp (-2 * C * ((s : ℝ) + 1) ^ 2) ≤ Real.exp (-2 * C) * (Real.exp (-6)) ^ s := by
    intro s
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 1 + 3 * (s : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
      rcases eq_or_ne s 0 with rfl | hs0
      · norm_num
      · have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hs0)
        nlinarith
    nlinarith
  have hq0 : 0 ≤ Real.exp (-6) := (Real.exp_pos _).le
  have hq1 : Real.exp (-6) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : ∑ s ∈ Finset.range T, (Real.exp (-6)) ^ s ≤ (1 - Real.exp (-6))⁻¹ := by
    rw [geom_sum_eq hq1.ne, show (Real.exp (-6) ^ T - 1) / (Real.exp (-6) - 1) =
        (1 - Real.exp (-6) ^ T) / (1 - Real.exp (-6)) by
          field_simp [sub_ne_zero.mpr hq1.ne, sub_ne_zero.mpr hq1.ne']; ring, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
      (sub_le_self 1 (pow_nonneg hq0 T))
  have he1 : Real.exp (-1) < 0.37 := Real.exp_neg_one_lt_d9.trans (by norm_num)
  have he6 : Real.exp (-6) < 0.01 := by
    have hpow : Real.exp (-6) = Real.exp (-1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by decide)).trans (by norm_num)
  have hfac : 2 * Real.exp (-1) * (1 - Real.exp (-6))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have he2C : Real.exp (-2 * C) ≤ Real.exp (-C) * Real.exp (-1) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc ∑ s ∈ Finset.range T, 2 * Real.exp (-2 * C * ((s : ℝ) + 1) ^ 2)
      ≤ ∑ s ∈ Finset.range T, 2 * (Real.exp (-2 * C) * (Real.exp (-6)) ^ s) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hexp_le s) zero_le_two
    _ = 2 * Real.exp (-2 * C) * ∑ s ∈ Finset.range T, (Real.exp (-6)) ^ s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ 2 * (Real.exp (-C) * Real.exp (-1)) * (1 - Real.exp (-6))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left he2C zero_le_two) hgeom
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) (by positivity)
    _ = Real.exp (-C) * (2 * Real.exp (-1) * (1 - Real.exp (-6))⁻¹) := by ring
    _ ≤ Real.exp (-C) * 1 := mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    _ = Real.exp (-C) := mul_one _

/-- Measurable path-space middle-phase concentration event `E_C` (using `projIcc 0 1` on `w 0 / n`
so measurability never depends on `f` outside `[0, 1]`). -/
noncomputable def middlePhasePathEvent (f : ℝ → ℝ) (γ C : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  ⋂ t : ℕ, {w : ℕ → ℝ |
    |w t - f^[t] (projIcc (0 : ℝ) 1 zero_le_one (w 0 / (n : ℝ)) : ℝ) * (n : ℝ)| ≤
      middleConst γ * γ ^ t * √(C * (n : ℝ))}

/-- Definitional unfolding of `middlePhasePathEvent`. -/
theorem middlePhasePathEvent_def (f : ℝ → ℝ) (γ C : ℝ) (n : ℕ) :
    middlePhasePathEvent f γ C n =
      ⋂ t : ℕ, {w : ℕ → ℝ |
        |w t - f^[t] (projIcc (0 : ℝ) 1 zero_le_one (w 0 / (n : ℝ)) : ℝ) * (n : ℝ)| ≤
          middleConst γ * γ ^ t * √(C * (n : ℝ))} := by rfl

/-- Measurability of `middlePhasePathEvent f γ C n` for majority-type `f`. -/
theorem measurableSet_middlePhasePathEvent {f : ℝ → ℝ}
    (hf_maps : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1))
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1)) (γ C : ℝ) (n : ℕ) :
    MeasurableSet (middlePhasePathEvent f γ C n) := by
  have hiter_cont : ∀ t : ℕ, ContinuousOn (f^[t]) (Icc (0 : ℝ) 1) := fun t ↦ by
    induction t with
    | zero => exact continuousOn_id
    | succ t ih =>
      rw [Function.iterate_succ']
      exact hf_cont.comp ih (hf_maps.iterate t)
  refine MeasurableSet.iInter fun t ↦ ?_
  have h0 : Continuous (fun w : ℕ → ℝ ↦
      (projIcc (0 : ℝ) 1 zero_le_one (w 0 / (n : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp ((continuous_apply 0).div_const _))
  have hft : Continuous (fun w : ℕ → ℝ ↦
      f^[t] (projIcc (0 : ℝ) 1 zero_le_one (w 0 / (n : ℝ)) : ℝ)) :=
    (hiter_cont t).comp_continuous h0 fun w ↦ (projIcc (0 : ℝ) 1 zero_le_one (w 0 / (n : ℝ))).2
  exact measurableSet_Iic.preimage
    (((measurable_pi_apply t).sub (hft.measurable.mul_const _)).norm)

/-- Path-law form of **Lemma 1.9**: under `consensusLaw f n y₀` with
`1 ≤ n`, `y₀ ∈ [0, n]`, and `1 ≤ C`, the trajectory event `middlePhasePathEvent f γ C n` holds with
probability at least `1 - exp(-C)`. -/
theorem measureReal_middlePhasePathEvent_ge {f : ℝ → ℝ} {m : ℕ} {β γ C : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (0 : ℝ) (n : ℝ)) (hC : 1 ≤ C) :
    1 - Real.exp (-C) ≤ (consensusLaw f n y₀).real (middlePhasePathEvent f γ C n) := by
  set Q : Measure (ℕ → ℝ) := consensusLaw f n y₀
  have hcoord := isConsensusProcess_coordProcess f n y₀
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hy₀_div : y₀ / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy₀.1 hnpos.le, (div_le_one hnpos).mpr hy₀.2⟩
  let G (T : ℕ) : Set (ℕ → ℝ) :=
    {w | w 0 = y₀} ∩
      ⋂ s ∈ Finset.Iic T, {w | |w s - f^[s] (y₀ / (n : ℝ)) * (n : ℝ)| ≤
        middleRadius γ C s * √(n : ℝ)}
  have hG_meas : ∀ T : ℕ, MeasurableSet (G T) := fun T ↦
    ((measurableSet_singleton y₀).preimage (measurable_pi_apply 0)).inter
      (Finset.measurableSet_biInter _ fun s _ ↦
        measurableSet_Iic.preimage (((measurable_pi_apply s).sub measurable_const).norm))
  have hG_anti : Antitone G := fun T₁ T₂ hle w hw ↦
    ⟨hw.1, mem_iInter₂.mpr fun s hs ↦
      (mem_iInter₂.mp hw.2) s (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hs).trans hle))⟩
  have hG_bound : ∀ T : ℕ,
      1 - ∑ s ∈ Finset.range T, 2 * Real.exp (-2 * C * ((s : ℝ) + 1) ^ 2) ≤ Q.real (G T) := by
    intro T
    induction T with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      have hae : G 0 =ᵐ[Q] Set.univ := by
        filter_upwards [hcoord.eval_zero_ae] with w hw
        rw [coordProcess_apply] at hw
        simp only [mem_univ, iff_true]
        refine ⟨hw, mem_iInter₂.mpr fun s hs ↦ ?_⟩
        obtain rfl : s = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hs)
        simp only [mem_ofPred_eq, Function.iterate_zero, id_eq, div_mul_cancel₀ _ hnpos.ne',
          middleRadius_zero, hw, sub_self, abs_zero]
        positivity
      rw [measureReal_congr hae, probReal_univ]
    | succ T ih =>
      let B_step : Set (ℕ → ℝ) :=
        {w | √(C * (n : ℝ)) * ((T : ℝ) + 1) ≤ |w (T + 1) - (n : ℝ) * f (w T / (n : ℝ))|}
      have hdiff_sub : ∀ᵐ w ∂Q, w ∈ G T \ G (T + 1) → w ∈ B_step := by
        filter_upwards [hcoord.eval_mem_Icc_ae hy₀ T] with w hwIcc ⟨hwGT, hnot⟩
        rw [coordProcess_apply] at hwIcc
        have hw_fail : middleRadius γ C (T + 1) * √(n : ℝ) <
            |w (T + 1) - f^[T + 1] (y₀ / (n : ℝ)) * (n : ℝ)| := by
          by_contra! hle
          exact hnot ⟨hwGT.1, mem_iInter₂.mpr fun s hs ↦ by
            rcases eq_or_lt_of_le (Finset.mem_Iic.mp hs) with rfl | hlt
            · exact hle
            · exact (mem_iInter₂.mp hwGT.2) s (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hlt))⟩
        have hwT_le : |w T - f^[T] (y₀ / (n : ℝ)) * (n : ℝ)| ≤
            middleRadius γ C T * √(n : ℝ) :=
          (mem_iInter₂.mp hwGT.2) T (Finset.mem_Iic.mpr le_rfl)
        have hwT_div_Icc : w T / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hwIcc.1 hnpos.le, (div_le_one hnpos).mpr hwIcc.2⟩
        have hfT_Icc : f^[T] (y₀ / (n : ℝ)) ∈ Icc (0 : ℝ) 1 :=
          (hf.mapsTo.iterate T) hy₀_div
        have hlip := hf.abs_sub_le hwT_div_Icc hfT_Icc
        rw [← Function.iterate_succ_apply' f T] at hlip
        have hlip_n : |(n : ℝ) * f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ)) * (n : ℝ)| ≤
            γ * middleRadius γ C T * √(n : ℝ) := by
          have hsq_div : (n : ℝ) / √(n : ℝ) = √(n : ℝ) := by
            rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hnpos.le]
          have hdiv_le : |w T / (n : ℝ) - f^[T] (y₀ / (n : ℝ))| ≤
              middleRadius γ C T / √(n : ℝ) := by
            have h1 : w T / (n : ℝ) - f^[T] (y₀ / (n : ℝ)) =
                (w T - f^[T] (y₀ / (n : ℝ)) * (n : ℝ)) / (n : ℝ) := by
              field_simp [hnpos.ne']
            rw [h1, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
            refine hwT_le.trans_eq ?_
            rw [div_mul_eq_mul_div, mul_div_assoc, hsq_div]
          have h2 := mul_le_mul_of_nonneg_right
            (hlip.trans (mul_le_mul_of_nonneg_left hdiv_le hf.gamma_pos.le)) hnpos.le
          have hrhs : γ * (middleRadius γ C T / √(n : ℝ)) * (n : ℝ) =
              γ * middleRadius γ C T * √(n : ℝ) := by
            rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc, hsq_div, mul_assoc]
          have hlhs_eq : |f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ))| * (n : ℝ) =
              |(n : ℝ) * f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ)) * (n : ℝ)| := by
            calc |f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ))| * (n : ℝ)
                = |f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ))| * |(n : ℝ)| := by
                    rw [abs_of_pos hnpos]
              _ = |(n : ℝ) * f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ)) * (n : ℝ)| := by
                    rw [← abs_mul]; congr 1; ring
          rwa [hlhs_eq, hrhs] at h2
        have htri : |w (T + 1) - f^[T + 1] (y₀ / (n : ℝ)) * (n : ℝ)| ≤
            |w (T + 1) - (n : ℝ) * f (w T / (n : ℝ))| +
              |(n : ℝ) * f (w T / (n : ℝ)) - f^[T + 1] (y₀ / (n : ℝ)) * (n : ℝ)| :=
          _root_.abs_sub_le _ _ _
        have hrad : (middleRadius γ C (T + 1) - γ * middleRadius γ C T) * √(n : ℝ) =
            √(C * (n : ℝ)) * ((T : ℝ) + 1) := by
          rw [middleRadius_succ, add_sub_cancel_left,
            Real.sqrt_mul (zero_le_one.trans hC) (n : ℝ)]
          ring
        change √(C * (n : ℝ)) * ((T : ℝ) + 1) ≤ |w (T + 1) - (n : ℝ) * f (w T / (n : ℝ))|
        linarith
      have hdiff_prob : Q.real (G T \ G (T + 1)) ≤ 2 * Real.exp (-2 * C * ((T : ℝ) + 1) ^ 2) := by
        have hmono : Q (G T \ G (T + 1)) ≤ Q B_step := measure_mono_ae hdiff_sub
        have hreal : Q.real (G T \ G (T + 1)) ≤ Q.real B_step := by
          simp only [measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) hmono
        have hhoeff := hcoord.measureReal_abs_sub_ge_le hf.mapsTo hn hy₀ T
          (x := √(C * (n : ℝ)) * ((T : ℝ) + 1)) (by positivity)
        have hexp_eq : -2 * (√(C * (n : ℝ)) * ((T : ℝ) + 1)) ^ 2 / (n : ℝ) =
            -2 * C * ((T : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (zero_le_one.trans hC) hnpos.le)]
          field_simp [hnpos.ne']
        have hB_eq : ({w : ℕ → ℝ | √(C * (n : ℝ)) * ((T : ℝ) + 1) ≤
            |coordProcess (T + 1) w - (n : ℝ) * f (coordProcess T w / (n : ℝ))|} : Set (ℕ → ℝ)) =
            B_step := by ext w; simp [B_step, coordProcess_apply]
        rw [hexp_eq, hB_eq] at hhoeff
        exact hreal.trans hhoeff
      have hunion : G T = G (T + 1) ∪ (G T \ G (T + 1)) :=
        (union_sdiff_cancel (hG_anti (Nat.le_succ T))).symm
      have hsum_prob : Q.real (G T) = Q.real (G (T + 1)) + Q.real (G T \ G (T + 1)) := by
        conv_lhs => rw [hunion]
        exact measureReal_union disjoint_sdiff_right ((hG_meas T).diff (hG_meas (T + 1)))
      rw [Finset.sum_range_succ]
      linarith
  have hG_ge : ∀ T : ℕ, 1 - Real.exp (-C) ≤ Q.real (G T) := fun T ↦
    (sub_le_sub_left (sum_two_mul_exp_neg_two_sq_le hC T) 1).trans (hG_bound T)
  have htend_Q : Tendsto (fun T : ℕ ↦ Q (G T)) atTop (𝓝 (Q (⋂ T : ℕ, G T))) :=
    tendsto_measure_iInter_atTop (fun T ↦ (hG_meas T).nullMeasurableSet) hG_anti
      ⟨0, measure_ne_top Q _⟩
  have htend_real : Tendsto (fun T : ℕ ↦ Q.real (G T)) atTop (𝓝 (Q.real (⋂ T : ℕ, G T))) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp htend_Q
  have hiInter_ge : 1 - Real.exp (-C) ≤ Q.real (⋂ T : ℕ, G T) :=
    ge_of_tendsto htend_real (Eventually.of_forall hG_ge)
  refine hiInter_ge.trans (measureReal_mono fun w hw ↦ ?_)
  rw [middlePhasePathEvent_def, mem_iInter]
  intro t
  have hw_t := mem_iInter.mp hw t
  have hw0 : w 0 = y₀ := hw_t.1
  have hwt : |w t - f^[t] (y₀ / (n : ℝ)) * (n : ℝ)| ≤ middleRadius γ C t * √(n : ℝ) :=
    (mem_iInter₂.mp hw_t.2) t (Finset.mem_Iic.mpr le_rfl)
  simp only [mem_ofPred_eq, hw0, projIcc_of_mem zero_le_one hy₀_div]
  refine hwt.trans ?_
  rw [Real.sqrt_mul (zero_le_one.trans hC) (n : ℝ)]
  exact (mul_le_mul_of_nonneg_right (middleRadius_le_middleConst hf.gamma_gt_one t)
    hsq_pos.le).trans_eq (by ring)

/-- **Lemma 1.9** (middle-phase trajectory concentration): for
`c_γ = 1 + γ / (γ - 1)^2` (`middleConst γ`), `1 ≤ n`, `x₀ ∈ [0, n]`, any starting round `t₁ : ℕ`,
and any `C ≥ 1`, the event
`⋂_{t ≥ 0} { |X_{t₁ + t} - f^{(t)}(X_{t₁} / n) n| ≤ c_γ γ^t √(C n) }`
occurs with probability at least `1 - exp(-C)`. -/
theorem IsConsensusProcess.measureReal_middlePhases_ge {f : ℝ → ℝ} {m : ℕ} {β γ C : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) (n : ℝ)) {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsConsensusProcess f n x₀ X P) (t₁ : ℕ) (hC : 1 ≤ C) :
    1 - Real.exp (-C) ≤ P.real
      (⋂ t : ℕ, {ω : Ω |
        |X (t₁ + t) ω - f^[t] (X t₁ ω / (n : ℝ)) * (n : ℝ)| ≤
          middleConst γ * γ ^ t * √(C * (n : ℝ))}) := by
  let _ := hX.isProbabilityMeasure
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_meas := measurableSet_middlePhasePathEvent hf.mapsTo hf.continuousOn γ C n
  let E_pull : Set Ω := (fun ω t ↦ X (t₁ + t) ω) ⁻¹' middlePhasePathEvent f γ C n
  have hae_pull : E_pull =ᵐ[P]
      ⋂ t : ℕ, {ω : Ω |
        |X (t₁ + t) ω - f^[t] (X t₁ ω / (n : ℝ)) * (n : ℝ)| ≤
          middleConst γ * γ ^ t * √(C * (n : ℝ))} := by
    filter_upwards [hX.eval_mem_Icc_ae hx₀ t₁] with ω hω
    have hdiv : X t₁ ω / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hω.1 hnpos.le, (div_le_one hnpos).mpr hω.2⟩
    simp only [E_pull, middlePhasePathEvent_def, Nat.add_zero, mem_preimage,
      mem_iInter, mem_ofPred_eq, projIcc_of_mem zero_le_one hdiv]
  rw [← measureReal_congr hae_pull]
  cases t₁ with
  | zero =>
    have hpre : E_pull = (fun ω t ↦ X t ω) ⁻¹' middlePhasePathEvent f γ C n := by
      ext ω; simp [E_pull]
    rw [hpre, hX.measureReal_path_preimage hB_meas]
    exact measureReal_middlePhasePathEvent_ge hf hn hx₀ hC
  | succ r =>
    set t₁' : ℕ := r + 1
    have ht₁' : 1 ≤ t₁' := by omega
    have hae_part : E_pull =ᵐ[P]
        ⋃ k ∈ Finset.Iic n, ({ω | X t₁' ω = (k : ℝ)} ∩ E_pull) := by
      filter_upwards [hX.exists_nat_eq_ae ht₁'] with ω ⟨k, hk, hEq⟩
      simp only [mem_iUnion, Finset.mem_Iic, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun hE ↦ ⟨k, hk, hEq, hE⟩, fun ⟨_, _, _, hE⟩ ↦ hE⟩
    have hae_univ : (⋃ k ∈ Finset.Iic n, {ω : Ω | X t₁' ω = (k : ℝ)}) =ᵐ[P] Set.univ := by
      filter_upwards [hX.exists_nat_eq_ae ht₁'] with ω ⟨k, hk, hEq⟩
      simp only [mem_iUnion, Finset.mem_Iic, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨k, hk, hEq⟩
    have hdisj : Pairwise fun i j : ℕ ↦
        Disjoint ({ω : Ω | X t₁' ω = (i : ℝ)}) ({ω : Ω | X t₁' ω = (j : ℝ)}) :=
      fun i j hij ↦ Set.disjoint_left.2 fun ω h1 h2 ↦
        hij (Nat.cast_injective (h1.symm.trans h2))
    have hnull_k : ∀ k : ℕ, NullMeasurableSet {ω : Ω | X t₁' ω = (k : ℝ)} P := fun k ↦
      (hX.aemeasurable_eval t₁').nullMeasurable (measurableSet_singleton _)
    have hnull_inter : ∀ k : ℕ, NullMeasurableSet ({ω : Ω | X t₁' ω = (k : ℝ)} ∩ E_pull) P :=
      fun k ↦ (hnull_k k).inter (by
        have hpre : E_pull = (fun ω t ↦ X t ω) ⁻¹'
            (shiftPath t₁' ⁻¹' middlePhasePathEvent f γ C n) := by
          ext ω; simp only [E_pull, mem_preimage]
          rw [show (shiftPath t₁' fun t ↦ X t ω) = fun t ↦ X (t₁' + t) ω from
            funext fun t ↦ shiftPath_apply t₁' (fun s ↦ X s ω) t]
        rw [hpre]
        exact hX.aemeasurable_path.nullMeasurable (hB_meas.preimage (measurable_shiftPath t₁')))
    have hsum1 : ∑ k ∈ Finset.Iic n, P.real {ω | X t₁' ω = (k : ℝ)} = 1 := by
      rw [← measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ (hdisj hij).aedisjoint)
        (fun k _ ↦ hnull_k k), measureReal_congr hae_univ, probReal_univ]
    rw [measureReal_congr hae_part,
      measureReal_biUnion_finset₀
        (fun i _ j _ hij ↦ ((hdisj hij).mono inter_subset_left inter_subset_left).aedisjoint)
        (fun k _ ↦ hnull_inter k)]
    calc 1 - Real.exp (-C)
        = ∑ k ∈ Finset.Iic n, P.real {ω | X t₁' ω = (k : ℝ)} * (1 - Real.exp (-C)) := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ k ∈ Finset.Iic n, P.real ({ω | X t₁' ω = (k : ℝ)} ∩ E_pull) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_Icc : (k : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
            ⟨Nat.cast_nonneg k, Nat.cast_le.mpr (Finset.mem_Iic.mp hk)⟩
          have hreal := hX.measureReal_eval_eq_inter_shift ht₁' k hB_meas
          have hset : ({ω : Ω | X t₁' ω = (k : ℝ)} ∩ E_pull) =
              {ω | X t₁' ω = (k : ℝ)} ∩
                {ω | (fun s ↦ X (t₁' + s) ω) ∈ middlePhasePathEvent f γ C n} :=
            rfl
          rw [hset, hreal]
          exact mul_le_mul_of_nonneg_left
            (measureReal_middlePhasePathEvent_ge hf hn hk_Icc hC) measureReal_nonneg

/-- Null-measurability of `{ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B}` for measurable `B`. -/
theorem IsConsensusProcess.nullMeasurableSet_leadProcess_mem {f : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) (t₁ : ℕ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    NullMeasurableSet {ω : Ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B} P := by
  have hm_lead_map : Measurable (fun w : ℕ → ℝ ↦ fun s : ℕ ↦
      if (n : ℝ) / 2 ≤ w t₁ then w (t₁ + s) else (n : ℝ) - w (t₁ + s)) := by
    rw [measurable_pi_iff]
    intro s
    exact Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply t₁))
      (measurable_pi_apply (t₁ + s)) (measurable_const.sub (measurable_pi_apply (t₁ + s)))
  have hpre : ({ω : Ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ B} : Set Ω) =
      (fun ω t ↦ X t ω) ⁻¹'
        ((fun (w : ℕ → ℝ) s ↦
          if (n : ℝ) / 2 ≤ w t₁ then w (t₁ + s) else (n : ℝ) - w (t₁ + s)) ⁻¹' B) := by
    ext ω; simp [leadProcess_def, minorityCount_apply]
  rw [hpre]
  exact hX.aemeasurable_path.nullMeasurable (hB.preimage hm_lead_map)

/-- Path-event form of `measureReal_leadProcess_middlePhases_ge`: for `t₁ ≥ 1`, `1 ≤ n`, and
`1 ≤ C`, `(fun s ↦ leadProcess n t₁ X s ω) ∈ middlePhasePathEvent f γ C n` holds with probability at
least `1 - exp(-C)`. -/
theorem IsConsensusProcess.measureReal_leadProcess_mem_middlePhasePathEvent_ge {f : ℝ → ℝ} {m : ℕ}
    {β γ C : ℝ} (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (hC : 1 ≤ C) :
    1 - Real.exp (-C) ≤ P.real
      {ω : Ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ middlePhasePathEvent f γ C n} := by
  let _ := hX.isProbabilityMeasure
  have hB_meas := measurableSet_middlePhasePathEvent hf.mapsTo hf.continuousOn γ C n
  let S_maj : Finset ℕ := (Finset.Iic n).filter fun m₀ ↦ (n : ℝ) / 2 ≤ (m₀ : ℝ)
  have hae_maj : ∀ᵐ ω ∂P, ∃ m₀ ∈ S_maj, majorityCount n X t₁ ω = (m₀ : ℝ) := by
    filter_upwards [hX.exists_nat_eq_ae ht₁] with ω ⟨k, hk_le, hEq⟩
    rcases le_total ((n : ℝ) / 2) (k : ℝ) with hge | hle
    · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hk_le, hge⟩, ?_⟩
      rw [majorityCount_apply, hEq, max_eq_left (by linarith)]
    · refine ⟨n - k, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.sub_le n k), ?_⟩, ?_⟩
      · rw [Nat.cast_sub hk_le]; linarith
      · rw [majorityCount_apply, hEq, Nat.cast_sub hk_le, max_eq_right (by linarith)]
  let E_lead : Set Ω := {ω | (fun s ↦ leadProcess n t₁ X s ω) ∈ middlePhasePathEvent f γ C n}
  have hae_part : E_lead =ᵐ[P]
      ⋃ m₀ ∈ S_maj, ({ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩ E_lead) := by
    filter_upwards [hae_maj] with ω ⟨m₀, hm₀, hEq⟩
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hE ↦ ⟨m₀, hm₀, hEq, hE⟩, fun ⟨_, _, _, hE⟩ ↦ hE⟩
  have hae_univ : (⋃ m₀ ∈ S_maj, {ω : Ω | majorityCount n X t₁ ω = (m₀ : ℝ)}) =ᵐ[P] Set.univ := by
    filter_upwards [hae_maj] with ω ⟨m₀, hm₀, hEq⟩
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨m₀, hm₀, hEq⟩
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint ({ω : Ω | majorityCount n X t₁ ω = (i : ℝ)})
        ({ω : Ω | majorityCount n X t₁ ω = (j : ℝ)}) :=
    fun i j hij ↦ Set.disjoint_left.2 fun ω h1 h2 ↦
      hij (Nat.cast_injective (h1.symm.trans h2))
  have hae_maj_meas : AEMeasurable (majorityCount n X t₁) P := by
    have hcomp : majorityCount n X t₁ =
        (fun x : ℝ ↦ max x ((n : ℝ) - x)) ∘ X t₁ := by ext ω; simp [majorityCount_apply]
    rw [hcomp]
    exact (continuous_id.max (continuous_const.sub continuous_id)).measurable.comp_aemeasurable
      (hX.aemeasurable_eval t₁)
  have hnull_m : ∀ m₀ : ℕ, NullMeasurableSet {ω : Ω | majorityCount n X t₁ ω = (m₀ : ℝ)} P :=
    fun m₀ ↦ hae_maj_meas.nullMeasurable (measurableSet_singleton _)
  have hnull_inter : ∀ m₀ : ℕ,
      NullMeasurableSet ({ω : Ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩ E_lead) P := fun m₀ ↦
    (hnull_m m₀).inter (hX.nullMeasurableSet_leadProcess_mem t₁ hB_meas)
  have hsum1 : ∑ m₀ ∈ S_maj, P.real {ω | majorityCount n X t₁ ω = (m₀ : ℝ)} = 1 := by
    rw [← measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ (hdisj hij).aedisjoint)
      (fun m₀ _ ↦ hnull_m m₀), measureReal_congr hae_univ, probReal_univ]
  rw [measureReal_congr hae_part,
    measureReal_biUnion_finset₀
      (fun i _ j _ hij ↦ ((hdisj hij).mono inter_subset_left inter_subset_left).aedisjoint)
      (fun m₀ _ ↦ hnull_inter m₀)]
  calc 1 - Real.exp (-C)
      = ∑ m₀ ∈ S_maj, P.real {ω | majorityCount n X t₁ ω = (m₀ : ℝ)} * (1 - Real.exp (-C)) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
    _ ≤ ∑ m₀ ∈ S_maj, P.real ({ω | majorityCount n X t₁ ω = (m₀ : ℝ)} ∩ E_lead) := by
        refine Finset.sum_le_sum fun m₀ hm₀ ↦ ?_
        obtain ⟨hm₀_iic, hm₀_ge⟩ := Finset.mem_filter.mp hm₀
        have hm₀_le : m₀ ≤ n := Finset.mem_Iic.mp hm₀_iic
        have hm₀_Icc : (m₀ : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) :=
          ⟨Nat.cast_nonneg m₀, Nat.cast_le.mpr hm₀_le⟩
        rw [hX.measureReal_majorityCount_eq_inter_leadProcess hf.mapsTo hf.symm hn ht₁ hm₀_le
          hm₀_ge hB_meas]
        exact mul_le_mul_of_nonneg_left
          (measureReal_middlePhasePathEvent_ge hf hn hm₀_Icc hC) measureReal_nonneg

/-- Symmetry-reduced `leadProcess` specialization of **Lemma 1.9 (`\label{lem: MiddlePhases}`,
lines 406–419)**: for `t₁ ≥ 1`, `1 ≤ n`, and `1 ≤ C`, the leading-opinion trajectory
`leadProcess n t₁ X` satisfies
`⋂_{t ≥ 0} { |leadProcess_t - f^{(t)}(M_{t₁} / n) n| ≤ c_γ γ^t √(C n) }`
with probability at least `1 - exp(-C)`. -/
theorem IsConsensusProcess.measureReal_leadProcess_middlePhases_ge {f : ℝ → ℝ} {m : ℕ} {β γ C : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsConsensusProcess f n x₀ X P) {t₁ : ℕ} (ht₁ : 1 ≤ t₁) (hC : 1 ≤ C) :
    1 - Real.exp (-C) ≤ P.real
      (⋂ t : ℕ, {ω : Ω |
        |leadProcess n t₁ X t ω - f^[t] (majorityCount n X t₁ ω / (n : ℝ)) * (n : ℝ)| ≤
          middleConst γ * γ ^ t * √(C * (n : ℝ))}) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hae_pull : ({ω : Ω |
      (fun s ↦ leadProcess n t₁ X s ω) ∈ middlePhasePathEvent f γ C n} : Set Ω) =ᵐ[P]
      ⋂ t : ℕ, {ω : Ω |
        |leadProcess n t₁ X t ω - f^[t] (majorityCount n X t₁ ω / (n : ℝ)) * (n : ℝ)| ≤
          middleConst γ * γ ^ t * √(C * (n : ℝ))} := by
    filter_upwards [hX.exists_nat_eq_ae ht₁] with ω ⟨k, hk_le, hEq⟩
    have hm_le : majorityCount n X t₁ ω ≤ (n : ℝ) := by
      rw [majorityCount_apply, hEq]
      exact max_le (Nat.cast_le.mpr hk_le) (sub_le_self _ (Nat.cast_nonneg k))
    have hdiv : majorityCount n X t₁ ω / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [half_le_majorityCount n X t₁ ω]) hnpos.le,
        (div_le_one hnpos).mpr hm_le⟩
    simp only [middlePhasePathEvent_def, leadProcess_zero, mem_ofPred_eq,
      mem_iInter, projIcc_of_mem zero_le_one hdiv]
  rw [← measureReal_congr hae_pull]
  exact hX.measureReal_leadProcess_mem_middlePhasePathEvent_ge hf hn ht₁ hC

end Papers.arxiv_2605_19131
