module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs
public import Papers.arxiv_2302_07869.SFOGD
public import Papers.arxiv_2302_07869.SAOCPRegret
public import Papers.arxiv_2302_07869.SelfCalibration
public import Papers.arxiv_2302_07869.DistributionAware
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Errata Counterexamples 2–7 and Joint Non-Vacuity (`arXiv:2302.07869v1`)

Constructive counterexamples on genuine canonical carriers satisfying every standing and local
assumption of Bhatnagar, Wang, Xiong, and Bai, *Improved Online Conformal Prediction via Strongly
Adaptive Online Learning* (`arXiv:2302.07869v1`), for Errata 2–7 (Counterexample 1 on `alg:cbce`
coin scaling and KT denominators lives in `AlgorithmCounterexamples.lean`), paired with both
deterministic and continuous-probability joint intended-domain non-vacuity witnesses:

1. **Counterexample 2 (`basics.tex:75-78`, `eq:trivial_alg` at `S_t = 0`)**:
   - `errata_trivialPred_zero_radius_coverage`: for `α = 1 / 2`, `D = 1`, `T = 4`, `S ≡ 0`,
     `empiricalCoverageError = 1 / 2` and `¬ (empiricalCoverageError ≤ 1 / 4)`.
2. **Counterexample 3 (`basics.tex:97`, `appendix:trivial_alg` floor rounding for `α > 1 / 2`)**:
   - `errata_trivialPred_const_half_regret_alpha_gt_half`: for `α = 3 / 4`, `D = 1`, `T = 2`,
     `S ≡ 1 / 2`, `regret = 1 / 4 < 3 / 8 = α (1 - α) D T`, while for `α ≤ 1 / 2` the inequality
     `α (1 - α) D T ≤ regret` holds (`trivialPred_const_half_regret_le_half`).
3. **Counterexample 4 (`proofs.tex:81, 218`, `|err_t - α| ≥ α` for `α > 1 / 2`)**:
   - `errata_miscoverage_abs_sub_lt_alpha`: for `α = 3 / 4`, `S = 1`, `s = 0`,
     `|miscoverage 1 0 - 3 / 4| = 1 / 4 < 3 / 4`.
4. **Counterexample 5 (`proofs.tex:13-15`, `prop:saregret` constant `√(1 + √3)` vs `1 + √3`)**:
   - `errata_sqrt_one_add_sqrt_three_lt` & `errata_saregret_constant_15_at_two`:
     `√(1 + √3) < 1 + √3`, and at `T = 2` the literal constant `15` is strictly exceeded once
     `√(1 + √3)` is corrected to `1 + √3`.
5. **Counterexample 6 (`distribution-aware.tex:60-65`, `lem:regret_distance` outside `[0, D]`)**:
   - `errata_regret_distance_uniform_unbounded`: on `Uniform[0, 1]` (`D = 1, α = 1/2, b = 1/2,
     q = 2, Δ = 1/2, s* = 1/2`), `ŝ_1 = 5` violates the unclipped bound (`81 / 4 > 17`).
   - `errata_regret_distance_saocp_range_q80`: even inside the SAOCP iterate range
     `[-1/√3, 1 + 1/√3]` (`ŝ_1 = 1 + 1/√3`), the continuous probability density
     `f(z) = 79 * |2 z - 1|^78` on `[0, 1]` (`q = 80, b = 79/2, Δ = 1/2, s* = 1/2`) violates the
     unclipped bound.
6. **Counterexample 7 (`distribution-aware.tex:74`, deterministic `⨅ s` outside expectation)**:
   - `errata_inf_pinball_two_point_pos`: on a symmetric two-point distribution (`1/2` at `0`,
     `1/2` at `1`, `α = 1/2`), `⨅ s, ((1/2) * ℓ(0, s) + (1/2) * ℓ(1, s)) = 1 / 4 > 0`.
7. **Joint Intended-Domain Non-Vacuity**:
   - `intended_domain_joint_nonvacuity`: deterministic trajectory and continuous density witness.
   - `intended_domain_probabilistic_nonvacuity`: genuine continuous i.i.d. `Uniform[0, 1]`
     probability space `(Fin 4 → ℝ, iidUniformMeasure)` with natural sequential filtration
     `iidUniformFiltration` simultaneously inhabiting `hS_past`, `HasCondDensityUB`, and
     `HasCondDensityLB`, and instantiating `thm_cbce_coverage_saocpNorm` directly.
   - `intended_domain_randomized_nonvacuity`: non-adapted randomized `OnlineConformalProcess`
     witness (`¬ Measurable[proc.ℱ 1] (proc.sHat 1)`) using external randomness while satisfying
     `CondIndepFun` and instantiating `lem_regret_distance_clipped` and
     `thm_cbce_coverage_of_regret`.

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

private lemma sqrt_three_bounds : (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-! ### 1. Counterexample 2: Trivial Algorithm at Boundary `S_t = 0` (`basics.tex:75-78`) -/

section Counterexample2

/-- **Counterexample 2 (`basics.tex:75-78`, `eq:trivial_alg` at `S_t = 0`)**:
Under the standing assumption `S_t ∈ [0, D]` (`prelim.tex:26`), for `α = 1 / 2`, `D = 1`, `T = 4`,
and `S ≡ 0` (`S t ∈ [0, 1]` for all `t ∈ [1..4]`), every round is covered (`sHat t ≥ 0 = S t`), so
`empiricalCoverageError (1 / 2) (fun _ ↦ 0) (trivialPred (1 / 2) 1 4) 4 = 1 / 2`, refuting the
claimed `Err(T) ≤ 1 / T = 1 / 4`. -/
theorem errata_trivialPred_zero_radius_coverage :
    (∀ t ∈ Finset.Icc 1 4, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      empiricalCoverageError (1 / 2) (fun _ ↦ 0) (trivialPred (1 / 2) 1 4) 4 = 1 / 2 ∧
      ¬ (empiricalCoverageError (1 / 2) (fun _ ↦ 0) (trivialPred (1 / 2) 1 4) 4 ≤ 1 / (4 : ℝ)) := by
  have hmem : ∀ t ∈ Finset.Icc 1 4, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ by norm_num
  have hsum : ∑ t ∈ Finset.Icc 1 4, miscoverage 0 (trivialPred (1 / 2) 1 4 t) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [trivialPred_def]
    split_ifs <;> exact miscoverage_of_le (by norm_num)
  have herr : empiricalCoverageError (1 / 2) (fun _ ↦ 0) (trivialPred (1 / 2) 1 4) 4 = 1 / 2 := by
    rw [empiricalCoverageError_def, hsum]
    norm_num
  refine ⟨hmem, herr, ?_⟩
  rw [herr]
  norm_num

end Counterexample2

/-! ### 2. Counterexample 3: Trivial Algorithm Regret Floor Rounding (`basics.tex:97`) -/

section Counterexample3

/-- **Counterexample 3 (`basics.tex:97`, `appendix:trivial_alg` for `α > 1 / 2`)**:
At `α = 3 / 4 ∈ (0, 1)`, `D = 1`, `T = 2`, and `S ≡ 1 / 2`, floor rounding gives
`⌊(1 - 3 / 4) * 2⌋ = 0`, so `trivialPred (3 / 4) 1 2` predicts `0` on both rounds and incurs exact
regret `1 / 4`, strictly below the claimed `α (1 - α) D T = 3 / 8` at `basics.tex:97`. -/
theorem errata_trivialPred_const_half_regret_alpha_gt_half :
    regret (3 / 4) (fun _ ↦ 1 / 2) (trivialPred (3 / 4) 1 2) 2 = 1 / 4 ∧
      ¬ ((3 / 4 : ℝ) * (1 - 3 / 4) * 1 * 2 ≤
          regret (3 / 4) (fun _ ↦ 1 / 2) (trivialPred (3 / 4) 1 2) 2) := by
  have hfl : Nat.floor ((1 - (3 / 4 : ℝ)) * (2 : ℕ)) = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have hloss : ∀ t ∈ Finset.Icc 1 2,
      pinballLoss (3 / 4) (1 / 2) (trivialPred (3 / 4) 1 2 t) = 1 / 8 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [trivialPred_def, hfl, ite_eq_right (by omega), pinballLoss_of_lt (by norm_num)]
    norm_num
  have hsum_loss : ∑ t ∈ Finset.Icc 1 2,
      pinballLoss (3 / 4) (1 / 2) (trivialPred (3 / 4) 1 2 t) = 1 / 4 := by
    rw [Finset.sum_congr rfl hloss]
    norm_num
  have hreg : regret (3 / 4) (fun _ ↦ 1 / 2) (trivialPred (3 / 4) 1 2) 2 = 1 / 4 := by
    rw [regret_def]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun sStar ↦ ?_
      rw [intervalRegret_def, show 1 + 2 - 1 = 2 by decide, Finset.sum_sub_distrib, hsum_loss]
      have hnn : 0 ≤ ∑ _t ∈ Finset.Icc 1 2, pinballLoss (3 / 4) (1 / 2) sStar :=
        Finset.sum_nonneg fun _ _ ↦ pinballLoss_nonneg (by norm_num) (by norm_num) _ _
      linarith
    · have hbdd : BddAbove (Set.range (intervalRegret (3 / 4) (fun _ ↦ 1 / 2)
          (trivialPred (3 / 4) 1 2) 1 2)) := by
        refine ⟨1 / 4, ?_⟩
        rintro _ ⟨sStar, rfl⟩
        rw [intervalRegret_def, show 1 + 2 - 1 = 2 by decide, Finset.sum_sub_distrib, hsum_loss]
        have hnn : 0 ≤ ∑ _t ∈ Finset.Icc 1 2, pinballLoss (3 / 4) (1 / 2) sStar :=
          Finset.sum_nonneg fun _ _ ↦ pinballLoss_nonneg (by norm_num) (by norm_num) _ _
        linarith
      have hval : intervalRegret (3 / 4) (fun _ ↦ 1 / 2) (trivialPred (3 / 4) 1 2) 1 2 (1 / 2) =
          1 / 4 := by
        rw [intervalRegret_def, show 1 + 2 - 1 = 2 by decide]
        simp_rw [pinballLoss_self, sub_zero]
        exact hsum_loss
      exact hval ▸ le_ciSup hbdd (1 / 2)
  refine ⟨hreg, ?_⟩
  rw [hreg]
  norm_num

/-- Sharp regime clarification for `basics.tex:97`: when `α ∈ [0, 1 / 2]`, floor rounding works in
favor of the lower bound, so `α (1 - α) D T ≤ regret` genuinely holds for all `D ≥ 0` and `T : ℕ`.
-/
theorem trivialPred_const_half_regret_le_half {α D : ℝ} (hα0 : 0 ≤ α) (hαh : α ≤ 1 / 2)
    (hD : 0 ≤ D) (T : ℕ) :
    α * (1 - α) * D * (T : ℝ) ≤ regret α (fun _ ↦ D / 2) (trivialPred α D T) T := by
  have hα1 : α ≤ 1 := by linarith
  set k := Nat.floor ((1 - α) * (T : ℝ))
  have hk_le_real : (k : ℝ) ≤ (1 - α) * (T : ℝ) :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr hα1) (by positivity))
  have hk_le_T : k ≤ T := by
    have h1T : (1 - α) * (T : ℝ) ≤ (T : ℝ) := by nlinarith [show (0 : ℝ) ≤ T by positivity]
    exact_mod_cast hk_le_real.trans h1T
  have hsum_eq : intervalRegret α (fun _ ↦ D / 2) (trivialPred α D T) 1 T (D / 2) =
      α * (D / 2) * (k : ℝ) + (1 - α) * (D / 2) * ((T : ℝ) - (k : ℝ)) := by
    rw [intervalRegret_def, Nat.add_sub_cancel_left]
    simp_rw [pinballLoss_self, sub_zero]
    have hsplit : Finset.Icc 1 T = Finset.Icc 1 k ∪ Finset.Icc (k + 1) T := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) T) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ by simp only [Finset.mem_Icc] at hx hy; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ t ∈ Finset.Icc 1 k, pinballLoss α (D / 2) (trivialPred α D T t) =
        α * (D / 2) * (k : ℝ) := by
      have hcongr : ∑ t ∈ Finset.Icc 1 k, pinballLoss α (D / 2) (trivialPred α D T t) =
          ∑ _t ∈ Finset.Icc 1 k, α * (D / 2) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [trivialPred_def, ite_eq_left (Finset.mem_Icc.mp ht).2, pinballLoss_of_le (by linarith)]
        ring
      rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    have h2 : ∑ t ∈ Finset.Icc (k + 1) T, pinballLoss α (D / 2) (trivialPred α D T t) =
        (1 - α) * (D / 2) * ((T : ℝ) - (k : ℝ)) := by
      have hcongr : ∑ t ∈ Finset.Icc (k + 1) T, pinballLoss α (D / 2) (trivialPred α D T t) =
          ∑ _t ∈ Finset.Icc (k + 1) T, (1 - α) * (D / 2) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hgt : ¬ (t ≤ k) := by have := (Finset.mem_Icc.mp ht).1; omega
        rw [trivialPred_def, ite_eq_right hgt]
        rcases eq_or_lt_of_le hD with rfl | hDpos
        · simp [pinballLoss_self]
        · rw [pinballLoss_of_lt (by positivity : (0 : ℝ) < D / 2)]; ring
      rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm,
        show T + 1 - (k + 1) = T - k by omega, Nat.cast_sub hk_le_T]
    rw [h1, h2]
  have hge : α * (1 - α) * D * (T : ℝ) ≤
      intervalRegret α (fun _ ↦ D / 2) (trivialPred α D T) 1 T (D / 2) := by
    rw [hsum_eq]
    have hdiff_nn : 0 ≤ (1 - 2 * α) * (D / 2) * ((1 - α) * (T : ℝ) - (k : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hk_le_real)
    linarith
  have hbdd : BddAbove (Set.range (intervalRegret α (fun _ ↦ D / 2) (trivialPred α D T) 1 T)) := by
    refine ⟨∑ t ∈ Finset.Icc 1 T, pinballLoss α (D / 2) (trivialPred α D T t), ?_⟩
    rintro _ ⟨sStar, rfl⟩
    rw [intervalRegret_def, Nat.add_sub_cancel_left]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    linarith [pinballLoss_nonneg hα0 hα1 (D / 2) sStar]
  exact hge.trans (le_ciSup hbdd (D / 2))

end Counterexample3

/-! ### 3. Counterexample 4: `|err_t - α| ≥ α` Fails for `α > 1 / 2` (`proofs.tex:81, 218`) -/

section Counterexample4

/-- **Counterexample 4 (`proofs.tex:81` and `proofs.tex:218`)**:
For `α = 3 / 4 ∈ (0, 1)`, `S = 1`, `s = 0`, we have `miscoverage 1 0 = 1`, hence
`|miscoverage 1 0 - 3 / 4| = 1 / 4 < 3 / 4`, refuting the claimed lower bound `|err_t - α| ≥ α`
whenever `α > 1 / 2` (repaired sharply by `min α (1 - α) ≤ |pinballGrad α S s|`). -/
theorem errata_miscoverage_abs_sub_lt_alpha :
    |miscoverage 1 0 - (3 / 4 : ℝ)| = 1 / 4 ∧
      ¬ ((3 / 4 : ℝ) ≤ |miscoverage 1 0 - (3 / 4 : ℝ)|) := by
  have hm : miscoverage 1 0 = 1 := miscoverage_of_lt (by norm_num)
  rw [hm]
  norm_num

end Counterexample4

/-! ### 4. Counterexample 5: `prop:saregret` Intermediate Constant (`proofs.tex:13-15`) -/

section Counterexample5

/-- **Counterexample 5a (`proofs.tex:13-15`)**:
`prop:ogd_regret` gives `(1 + √3) * D * √|J|`, whereas `proofs.tex:13-15` accidentally places
`1 + √3` inside the square root (`√(1 + √3) < 1 + √3`). -/
theorem errata_sqrt_one_add_sqrt_three_lt :
    Real.sqrt (1 + Real.sqrt 3) < 1 + Real.sqrt 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : (1 : ℝ) < 1 + Real.sqrt 3 := by linarith
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

/-- **Counterexample 5b (`proofs.tex:15`)**:
Once `√(1 + √3)` is replaced by `1 + √3` in `proofs.tex:15`, the literal constant `15` fails at
`T = 2`: `15 * √(log 2 + 1) < (√2 / (√2 - 1)) * (√(7 * log 2 + 5) + (1 + √3))`. -/
theorem errata_saregret_constant_15_at_two :
    15 * Real.sqrt (Real.log 2 + 1) <
      (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
        (Real.sqrt (7 * Real.log 2 + 5) + (1 + Real.sqrt 3)) := by
  have hlog_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_hi : Real.log 2 < 70 / 100 := by linarith [Real.log_two_lt_d9]
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := sqrt_three_bounds.1
  have hratio : (34 / 10 : ℝ) < Real.sqrt 2 / (Real.sqrt 2 - 1) := by
    have hden : 0 < Real.sqrt 2 - 1 := by linarith
    rw [lt_div_iff₀ hden]
    nlinarith
  have hlhs_sqrt : Real.sqrt (Real.log 2 + 1) < 131 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hrhs_sqrt : (313 / 100 : ℝ) < Real.sqrt (7 * Real.log 2 + 5) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  nlinarith

end Counterexample5

/-! ### 5. Counterexample 6: `lem:regret_distance` Outside `[0, D]` (`distribution-aware.tex:60`) -/

section Counterexample6

/-- **Counterexample 6a (`distribution-aware.tex:60-65`, `Uniform[0, 1]` at `ŝ_1 = 5`)**:
On `Uniform[0, 1]` (`D = 1`, `α = 1 / 2`, density `f(z) = 1` on `[0, 1]`, true median `s* = 1 / 2`,
satisfying `ass:pdf_lb` with `b = 1 / 2, q = 2, Δ = 1 / 2`), an unclipped prediction `ŝ_1 = 5`
violates `lem:regret_distance` (`|(5 - 1/2) / 1|^2 = 81 / 4 > 17 = 8 * E[ℓ(S, 5) - ℓ(S, 1/2)]`),
because excess pinball loss grows linearly outside `[0, D]` while `|(s - s*) / D|^q` grows as a
power `q ≥ 2`. -/
theorem errata_regret_distance_uniform_unbounded :
    let f : ℝ → ℝ := fun _ ↦ 1
    (∀ s ∈ Set.Icc ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) + 1 / 2),
        (2 * (1 / 2 : ℝ) / 1) * |2 * (s - 1 / 2) / 1| ^ ((2 : ℕ) - 2) ≤ f s) ∧
      (∫ z in Set.Icc (0 : ℝ) 1, f z) = 1 ∧
      (∫ z in Set.Icc (0 : ℝ) (1 / 2), f z) = 1 - 1 / 2 ∧
      (2 * (2 : ℝ) * (2 - 1) / ((1 / 2 : ℝ) * 1)) * (1 / (2 * (1 / 2 : ℝ))) ^ (2 : ℕ) *
        (∫ z in Set.Icc (0 : ℝ) 1,
          (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * f z) <
        |((5 : ℝ) - 1 / 2) / 1| ^ (2 : ℕ) := by
  dsimp only
  have hpdf : ∀ s ∈ Set.Icc ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) + 1 / 2),
      (2 * (1 / 2 : ℝ) / 1) * |2 * (s - 1 / 2) / 1| ^ ((2 : ℕ) - 2) ≤ (1 : ℝ) := fun _ _ ↦ by
    norm_num
  have htot : (∫ _z in Set.Icc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
  have hmed : (∫ _z in Set.Icc (0 : ℝ) (1 / 2), (1 : ℝ)) = 1 - 1 / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num
  have hint_excess :
      (∫ z in Set.Icc (0 : ℝ) 1,
        (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ)) = 17 / 8 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hsplit :
        (∫ z in (0 : ℝ)..1, (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ)) =
          (∫ z in (0 : ℝ)..(1 / 2),
            (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * 1) +
          (∫ z in (1 / 2 : ℝ)..1,
            (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * 1) := by
      have hcont : Continuous fun z : ℝ ↦
          (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ) := by
        simp_rw [pinballLoss_eq_max]
        fun_prop
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hleft :
        (∫ z in (0 : ℝ)..(1 / 2),
          (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ)) = 9 / 8 := by
      have hcongr : Set.EqOn
          (fun z : ℝ ↦ (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ))
          (fun _ ↦ (9 / 4 : ℝ)) (Set.uIcc 0 (1 / 2)) := by
        intro z hz
        rw [Set.uIcc_of_le (by norm_num)] at hz
        dsimp only
        rw [pinballLoss_of_le (by linarith [hz.2] : z ≤ 5),
          pinballLoss_of_le (by linarith [hz.2] : z ≤ 1 / 2)]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      norm_num
    have hright :
        (∫ z in (1 / 2 : ℝ)..1,
          (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ)) = 1 := by
      have hcongr : Set.EqOn
          (fun z : ℝ ↦ (pinballLoss (1 / 2) z 5 - pinballLoss (1 / 2) z (1 / 2)) * (1 : ℝ))
          (fun z ↦ 11 / 4 - z) (Set.uIcc (1 / 2) 1) := by
        intro z hz
        rw [Set.uIcc_of_le (by norm_num)] at hz
        dsimp only
        rw [pinballLoss_of_le (by linarith [hz.2] : z ≤ 5), pinballLoss_eq_max,
          max_eq_left (by linarith [hz.1] :
            (1 / 2 : ℝ) * (1 / 2 - z) ≤ (1 - 1 / 2) * (z - 1 / 2))]
        ring
      have hderiv : ∀ z ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ (11 / 4 : ℝ) * x - x ^ (2 : ℕ) / 2) (11 / 4 - z) z :=
        fun z _ ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ (11 / 4 : ℝ) * x) (11 / 4) z := by
            simpa using (hasDerivAt_id z).const_mul (11 / 4 : ℝ)
          have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (2 : ℕ) / 2) z z := by
            convert ((hasDerivAt_id' z).pow 2).div_const 2 using 1
            norm_num
          exact h1.sub h2
      have hint : IntervalIntegrable (fun z : ℝ ↦ (11 / 4 : ℝ) - z)
          MeasureTheory.volume (1 / 2) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num
    rw [hsplit, hleft, hright]
    norm_num
  refine ⟨hpdf, htot, hmed, ?_⟩
  rw [hint_excess]
  norm_num

/-- Symmetric continuous probability density `f(z) = 79 * |2 * z - 1| ^ 78` on `[0, 1]`, satisfying
`ass:pdf_lb` with `D = 1, α = 1 / 2, s* = 1 / 2, q = 80, b = 79 / 2, Δ = 1 / 2`. -/
def errataPowerDensity80 (z : ℝ) : ℝ :=
  79 * |2 * z - 1| ^ (78 : ℕ)

/-- Unfolding lemma for `errataPowerDensity80`. -/
theorem errataPowerDensity80_def (z : ℝ) :
    errataPowerDensity80 z = 79 * |2 * z - 1| ^ (78 : ℕ) := by rfl

/-- **Counterexample 6b (`distribution-aware.tex:60-65`, SAOCP range `ŝ_1 = 1 + 1 / √3`)**:
Even within the SAOCP iterate range `[-(1 / √3), 1 + 1 / √3]`, for `D = 1`, `α = 1 / 2`,
`s* = 1 / 2`, `q = 80`, `b = 79 / 2`, `Δ = 1 / 2`, and the continuous probability density
`f(z) = 79 * |2 * z - 1|^78` on `[0, 1]`, the prediction `ŝ_1 = 1 + 1 / √3` satisfies
`ŝ_1 ∈ [-1 / √3, 1 + 1 / √3]` yet violates `lem:regret_distance` without clipping to `[0, D]`. -/
theorem errata_regret_distance_saocp_range_q80 :
    (1 + 1 / Real.sqrt 3 ∈ Set.Icc (-(1 / Real.sqrt 3)) (1 + 1 / Real.sqrt 3)) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ errataPowerDensity80 z) ∧
      (∀ s ∈ Set.Icc ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) + 1 / 2),
        (2 * (79 / 2 : ℝ) / 1) * |2 * (s - 1 / 2) / 1| ^ ((80 : ℕ) - 2) ≤
          errataPowerDensity80 s) ∧
      (∫ z in Set.Icc (0 : ℝ) 1, errataPowerDensity80 z) = 1 ∧
      (∫ z in Set.Icc (0 : ℝ) (1 / 2), errataPowerDensity80 z) = 1 - 1 / 2 ∧
      (2 * (80 : ℝ) * (80 - 1) / ((79 / 2 : ℝ) * 1)) * (1 / (2 * (1 / 2 : ℝ))) ^ (80 : ℕ) *
        (∫ z in Set.Icc (0 : ℝ) 1,
          (pinballLoss (1 / 2) z (1 + 1 / Real.sqrt 3) - pinballLoss (1 / 2) z (1 / 2)) *
            errataPowerDensity80 z) <
        |((1 + 1 / Real.sqrt 3) - 1 / 2) / 1| ^ (80 : ℕ) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_bnd := sqrt_three_bounds
  have hmem : 1 + 1 / Real.sqrt 3 ∈ Set.Icc (-(1 / Real.sqrt 3)) (1 + 1 / Real.sqrt 3) :=
    ⟨by linarith [div_pos one_pos hs3_pos], le_rfl⟩
  have hnn : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ errataPowerDensity80 z := fun z _ ↦ by
    rw [errataPowerDensity80_def]; positivity
  have hlb : ∀ s ∈ Set.Icc ((1 / 2 : ℝ) - 1 / 2) ((1 / 2 : ℝ) + 1 / 2),
      (2 * (79 / 2 : ℝ) / 1) * |2 * (s - 1 / 2) / 1| ^ ((80 : ℕ) - 2) ≤
        errataPowerDensity80 s := fun s _ ↦ by
    rw [errataPowerDensity80_def]
    have h1 : (2 * (79 / 2 : ℝ) / 1) = 79 := by norm_num
    have h2 : 2 * (s - 1 / 2) / 1 = 2 * s - 1 := by ring
    rw [h1, h2]
  have hF_left :
      (∫ z in (0 : ℝ)..(1 / 2), errataPowerDensity80 z) = 1 / 2 := by
    have hcongr : Set.EqOn errataPowerDensity80
        (fun z : ℝ ↦ 79 * (1 - 2 * z) ^ (78 : ℕ)) (Set.uIcc 0 (1 / 2)) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [errataPowerDensity80_def, abs_of_nonpos (by linarith [hz.2]),
        show -(2 * z - 1) = 1 - 2 * z by ring]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * (1 - 2 * x) ^ (79 : ℕ))
          (79 * (1 - 2 * z) ^ (78 : ℕ)) z := fun z _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - 2 * x) (-2) z := by
        simpa using ((hasDerivAt_id z).const_mul 2).const_sub 1
      convert (hlin.pow 79).const_mul (-(1 / 2 : ℝ)) using 1
      norm_num; ring
    have hint : IntervalIntegrable (fun z : ℝ ↦ 79 * (1 - 2 * z) ^ (78 : ℕ))
        MeasureTheory.volume 0 (1 / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hF_right :
      (∫ z in (1 / 2 : ℝ)..1, errataPowerDensity80 z) = 1 / 2 := by
    have hcongr : Set.EqOn errataPowerDensity80
        (fun z : ℝ ↦ 79 * (2 * z - 1) ^ (78 : ℕ)) (Set.uIcc (1 / 2) 1) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [errataPowerDensity80_def, abs_of_nonneg (by linarith [hz.1])]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ z ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (2 * x - 1) ^ (79 : ℕ))
          (79 * (2 * z - 1) ^ (78 : ℕ)) z := fun z _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - (1 : ℝ)) 2 z := by
        simpa using ((hasDerivAt_id z).const_mul 2).sub_const 1
      convert (hlin.pow 79).const_mul (1 / 2 : ℝ) using 1
      norm_num; ring
    have hint : IntervalIntegrable (fun z : ℝ ↦ 79 * (2 * z - 1) ^ (78 : ℕ))
        MeasureTheory.volume (1 / 2) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hcont_f : Continuous errataPowerDensity80 := by
    have heq : errataPowerDensity80 = fun z : ℝ ↦ 79 * |2 * z - 1| ^ (78 : ℕ) :=
      funext errataPowerDensity80_def
    rw [heq]; fun_prop
  have htot : (∫ z in Set.Icc (0 : ℝ) 1, errataPowerDensity80 z) = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (0 : ℝ) (1 / 2))
        (hcont_f.intervalIntegrable (1 / 2 : ℝ) 1), hF_left, hF_right]
    norm_num
  have hmed : (∫ z in Set.Icc (0 : ℝ) (1 / 2), errataPowerDensity80 z) = 1 - 1 / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      hF_left]
    norm_num
  have hexcess_le :
      (∫ z in Set.Icc (0 : ℝ) 1,
        (pinballLoss (1 / 2) z (1 + 1 / Real.sqrt 3) - pinballLoss (1 / 2) z (1 / 2)) *
          errataPowerDensity80 z) ≤ (1 / 2 : ℝ) * (1 / 2 + 1 / Real.sqrt 3) := by
    set s1 : ℝ := 1 + 1 / Real.sqrt 3
    have hs1_ge1 : (1 : ℝ) ≤ s1 := by dsimp only [s1]; linarith [div_pos one_pos hs3_pos]
    have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        (pinballLoss (1 / 2) z s1 - pinballLoss (1 / 2) z (1 / 2)) * errataPowerDensity80 z ≤
          ((1 / 2 : ℝ) * (1 / 2 + 1 / Real.sqrt 3)) * errataPowerDensity80 z := by
      intro z hz
      refine mul_le_mul_of_nonneg_right ?_ (hnn z hz)
      have hdiff_le : pinballLoss (1 / 2) z s1 - pinballLoss (1 / 2) z (1 / 2) ≤
          (1 / 2 : ℝ) * (s1 - 1 / 2) := by
        rw [pinballLoss_of_le (hz.2.trans hs1_ge1), pinballLoss_eq_max]
        have hle := le_max_right ((1 - 1 / 2 : ℝ) * (z - 1 / 2)) ((1 / 2 : ℝ) * (1 / 2 - z))
        linarith
      dsimp only [s1] at hdiff_le
      linarith
    have hcont_g : Continuous fun z : ℝ ↦
        (pinballLoss (1 / 2) z s1 - pinballLoss (1 / 2) z (1 / 2)) * errataPowerDensity80 z := by
      simp_rw [pinballLoss_eq_max]
      exact (((continuous_const.mul (continuous_id.sub continuous_const)).max
        (continuous_const.mul (continuous_const.sub continuous_id))).sub
        ((continuous_const.mul (continuous_id.sub continuous_const)).max
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul hcont_f
    have hmono := MeasureTheory.setIntegral_mono_on (μ := MeasureTheory.volume)
      hcont_g.continuousOn.integrableOn_Icc
      (hcont_f.const_mul ((1 / 2 : ℝ) * (1 / 2 + 1 / Real.sqrt 3))).continuousOn.integrableOn_Icc
      measurableSet_Icc hpt
    rw [MeasureTheory.integral_const_mul, htot, mul_one] at hmono
    exact hmono
  have h14_13 : (14 / 13 : ℝ) < 1 / 2 + 1 / Real.sqrt 3 := by
    have hinv : (15 / 26 : ℝ) < 1 / Real.sqrt 3 := by
      rw [lt_div_iff₀ hs3_pos]
      have hsq : (15 / 26 * Real.sqrt 3) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [hs3_pos]
    linarith
  have hpow10 : (2 : ℝ) < (14 / 13 : ℝ) ^ (10 : ℕ) := by norm_num
  have hpow80 : (256 : ℝ) < (14 / 13 : ℝ) ^ (80 : ℕ) := by
    calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      _ < ((14 / 13 : ℝ) ^ (10 : ℕ)) ^ (8 : ℕ) := pow_lt_pow_left₀ hpow10 (by norm_num) (by decide)
      _ = (14 / 13 : ℝ) ^ (80 : ℕ) := by rw [← pow_mul]
  have hlhs_gt : (256 : ℝ) < |((1 + 1 / Real.sqrt 3) - 1 / 2) / 1| ^ (80 : ℕ) := by
    have hpos_arg : 0 < (1 + 1 / Real.sqrt 3) - 1 / 2 := by linarith [div_pos one_pos hs3_pos]
    have hsimp : |((1 + 1 / Real.sqrt 3) - 1 / 2) / 1| = 1 / 2 + 1 / Real.sqrt 3 := by
      rw [div_one, abs_of_pos hpos_arg]; ring
    rw [hsimp]
    exact hpow80.trans (pow_lt_pow_left₀ h14_13 (by norm_num) (by decide))
  have hrhs_lt :
      (2 * (80 : ℝ) * (80 - 1) / ((79 / 2 : ℝ) * 1)) * (1 / (2 * (1 / 2 : ℝ))) ^ (80 : ℕ) *
        (∫ z in Set.Icc (0 : ℝ) 1,
          (pinballLoss (1 / 2) z (1 + 1 / Real.sqrt 3) - pinballLoss (1 / 2) z (1 / 2)) *
            errataPowerDensity80 z) < 256 := by
    have hcoef : (2 * (80 : ℝ) * (80 - 1) / ((79 / 2 : ℝ) * 1)) *
        (1 / (2 * (1 / 2 : ℝ))) ^ (80 : ℕ) = 320 := by norm_num
    rw [hcoef]
    have hinv_hi : 1 / Real.sqrt 3 < 58 / 100 := by
      rw [div_lt_iff₀ hs3_pos]; linarith [hs3_bnd.1]
    nlinarith [hexcess_le]
  exact ⟨hmem, hnn, hlb, htot, hmed, hrhs_lt.trans hlhs_gt⟩

end Counterexample6

/-! ### 6. Counterexample 7: Deterministic `⨅ s` Outside Expectation (`distribution-aware.tex`) -/

section Counterexample7

/-- **Counterexample 7 (`distribution-aware.tex:74`)**:
On a symmetric two-point distribution (`1/2` weight at `S = 0`, `1/2` weight at `S = 1`) with
`α = 1 / 2`, swapping `E[⨅ s, ℓ(S, s)] = 0` with `⨅ s, E[ℓ(S, s)]` strictly increases the value to
`1 / 4 > 0`. -/
theorem errata_inf_pinball_two_point_pos :
    (⨅ s : ℝ, ((1 / 2 : ℝ) * pinballLoss (1 / 2) 0 s + (1 / 2 : ℝ) * pinballLoss (1 / 2) 1 s)) =
        1 / 4 ∧
      (0 : ℝ) <
        ⨅ s : ℝ, ((1 / 2 : ℝ) * pinballLoss (1 / 2) 0 s +
          (1 / 2 : ℝ) * pinballLoss (1 / 2) 1 s) := by
  let f : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * pinballLoss (1 / 2) 0 s + (1 / 2 : ℝ) * pinballLoss (1 / 2) 1 s
  have hge : ∀ s : ℝ, (1 / 4 : ℝ) ≤ f s := fun s ↦ by
    dsimp only [f]
    rw [pinballLoss_eq_max, pinballLoss_eq_max]
    have h1 := le_max_right ((1 - 1 / 2 : ℝ) * (0 - s)) ((1 / 2 : ℝ) * (s - 0))
    have h2 := le_max_left ((1 - 1 / 2 : ℝ) * (1 - s)) ((1 / 2 : ℝ) * (s - 1))
    linarith
  have hat : f (1 / 2) = 1 / 4 := by
    dsimp only [f]
    rw [pinballLoss_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      pinballLoss_of_lt (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  have hbdd : BddBelow (Set.range f) := ⟨1 / 4, by rintro _ ⟨s, rfl⟩; exact hge s⟩
  have heq : (⨅ s : ℝ, f s) = 1 / 4 :=
    le_antisymm (hat ▸ ciInf_le hbdd (1 / 2)) (le_ciInf hge)
  exact ⟨heq, by linarith⟩

end Counterexample7

/-! ### 7. Joint Intended-Domain Non-Vacuity (Deterministic & Continuous Probability Space) -/

section NonVacuity

/-- Non-degenerate true-radius trajectory `S t ∈ [0, 1]` on `t ∈ {1, 2, 3, 4}` taking four
distinct interior values `{1/5, 4/5, 2/5, 3/5}`. -/
noncomputable def nonVacuityRadius (t : ℕ) : ℝ :=
  match t with
  | 1 => 1 / 5
  | 2 => 4 / 5
  | 3 => 2 / 5
  | _ => 3 / 5

/-- Unfolding lemma for `nonVacuityRadius`. -/
theorem nonVacuityRadius_def (t : ℕ) :
    nonVacuityRadius t =
      match t with
      | 1 => 1 / 5
      | 2 => 4 / 5
      | 3 => 2 / 5
      | _ => 3 / 5 := by rfl

/-- Every `nonVacuityRadius t` lies in `[0, 1]`. -/
theorem nonVacuityRadius_mem_Icc (t : ℕ) : nonVacuityRadius t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [nonVacuityRadius_def]
  rcases t with _ | _ | _ | _ | n <;> norm_num

/-- **Deterministic joint intended-domain non-vacuity witness**:
Verifies all standing parameter, SAOCP iterate-range (`saocpNormPred`), and continuous density
hypotheses on `nonVacuityRadius` (`α = 1 / 5`, `D = 1`, `g = 4`, `T = 4`, `k = 2`). -/
theorem intended_domain_joint_nonvacuity :
    let α : ℝ := 1 / 5
    let D : ℝ := 1
    let g : ℕ := 4
    let T : ℕ := 4
    let k : ℕ := 2
    let S : ℕ → ℝ := nonVacuityRadius
    let f : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ := 1
    let b : ℝ := 1 / 2
    let q : ℕ := 2
    let Δ : ℝ := 1 / 5
    let sStar : ℝ := 4 / 5
    (0 < α ∧ α < 1 ∧ 0 < D ∧ 1 ≤ g ∧ 1 ≤ k ∧ k ≤ T) ∧
      (∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) ∧
      (∀ t ∈ Finset.Icc 1 T,
        saocpNormPred α D g S t ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3)) ∧
      (∀ s ∈ Set.Icc 0 D, 0 ≤ f s ∧ f s ≤ L / D) ∧
      (∀ s ∈ Set.Icc (sStar - Δ) (sStar + Δ),
        (2 * b / D) * |2 * (s - sStar) / D| ^ (q - 2) ≤ f s) ∧
      (∫ z in Set.Icc 0 D, f z) = 1 ∧
      (∫ z in Set.Icc 0 sStar, f z) = 1 - α := by
  dsimp only
  refine ⟨by norm_num, fun t _ ↦ nonVacuityRadius_mem_Icc t, fun t ht ↦ ?_,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · exact saocpPred_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by decide)
      (fun j _ ↦ nonVacuityRadius_mem_Icc j) ht
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num

/-! #### Continuous i.i.d. `Uniform[0, 1]` Probability Space Witness for Appendix C -/

/-- Continuous `Uniform[0, 1]` Lebesgue density `(Set.Icc (0 : ℝ) 1).indicator 1`. -/
noncomputable def uniformUnitDensity : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))

/-- Unfolding lemma for `uniformUnitDensity`. -/
theorem uniformUnitDensity_def :
    uniformUnitDensity = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- `Uniform[0, 1]` probability measure on `ℝ` built via `volume.withDensity`. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.withDensity (fun s ↦ ENNReal.ofReal (uniformUnitDensity s))

/-- Unfolding lemma for `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def :
    uniformUnitMeasure = volume.withDensity (fun s ↦ ENNReal.ofReal (uniformUnitDensity s)) := by
  rfl

private lemma measurable_uniformUnitDensity : Measurable uniformUnitDensity := by
  rw [uniformUnitDensity_def]
  exact measurable_const.indicator measurableSet_Icc

/-- `uniformUnitMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfn : (fun s : ℝ ↦ ENNReal.ofReal (uniformUnitDensity s)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext s
    rw [uniformUnitDensity_def]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs]
  rw [hfn, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  norm_num

/-- Product `Uniform[0, 1]^4` probability measure on `Fin 4 → ℝ`. -/
noncomputable def iidUniformMeasure : Measure (Fin 4 → ℝ) :=
  Measure.pi (fun _ : Fin 4 ↦ uniformUnitMeasure)

/-- Unfolding lemma for `iidUniformMeasure`. -/
theorem iidUniformMeasure_def :
    iidUniformMeasure = Measure.pi (fun _ : Fin 4 ↦ uniformUnitMeasure) := by rfl

/-- `iidUniformMeasure` is a probability measure on `Fin 4 → ℝ`. -/
instance isProbabilityMeasure_iidUniformMeasure : IsProbabilityMeasure iidUniformMeasure := by
  rw [iidUniformMeasure_def]
  infer_instance

/-- Natural past-observation filtration on `Fin 4 → ℝ`: at step `t`, `ℱ_t` is generated by
coordinates `i : Fin 4` with `i.1 + 1 < t` (i.e. `S_1, ..., S_{t - 1}`). -/
def iidUniformFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4 → ℝ)) where
  seq t := ⨆ (i : Fin 4) (_ : i.1 + 1 < t),
    MeasurableSpace.comap (fun ω : Fin 4 → ℝ ↦ ω i) inferInstance
  mono' _ _ hst := iSup₂_mono' fun i hi ↦ ⟨i, Nat.lt_of_lt_of_le hi hst, le_rfl⟩
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private lemma measurable_indicator_Icc_id :
    Measurable ((Set.Icc (0 : ℝ) 1).indicator (id : ℝ → ℝ)) :=
  measurable_id.indicator measurableSet_Icc

private lemma indicator_Icc_id_mem (x : ℝ) :
    (Set.Icc (0 : ℝ) 1).indicator (id : ℝ → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]

/-- Sequential radius process `S_t(ω)` on `Fin 4 → ℝ` taking i.i.d. `Uniform[0, 1]` values on
rounds `t ∈ {1, 2, 3, 4}`. -/
noncomputable def iidUniformRadius (t : ℕ) (ω : Fin 4 → ℝ) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ 4 then (Set.Icc (0 : ℝ) 1).indicator id (ω ⟨t - 1, by omega⟩) else 0

/-- Unfolding lemma for `iidUniformRadius`. -/
theorem iidUniformRadius_def (t : ℕ) (ω : Fin 4 → ℝ) :
    iidUniformRadius t ω =
      if h : 1 ≤ t ∧ t ≤ 4 then
        (Set.Icc (0 : ℝ) 1).indicator id (ω ⟨t - 1, by omega⟩)
      else 0 := by
  rfl

private lemma cdf_uniformUnitMeasure_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdf uniformUnitMeasure x = x := by
  rw [cdf_eq_real, measureReal_def, uniformUnitMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hfn : (fun s : ℝ ↦ ENNReal.ofReal (uniformUnitDensity s)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext s
    rw [uniformUnitDensity_def]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic x = Set.Icc 0 x := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩
  rw [hfn, lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    hinter, setLIntegral_const, one_mul, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith [hx.1]), sub_zero]

private lemma quantile_uniformUnitMeasure_four_fifths :
    uniformUnitMeasure.quantile (1 - 1 / 5) = 4 / 5 := by
  have hsupp : ∀ᵐ s ∂uniformUnitMeasure, s ∈ Set.Icc 0 1 := by
    refine ae_mem_Icc_of_density_supp uniformUnitMeasure_def fun s hs ↦ ?_
    rw [uniformUnitDensity_def, Set.indicator_of_notMem hs]
  have hq_mem : uniformUnitMeasure.quantile (1 - 1 / 5) ∈ Set.Icc 0 1 :=
    Set.ordConnected_Icc.quantile_mem hsupp (by norm_num) (by norm_num)
  have hcdf_q : cdf uniformUnitMeasure (uniformUnitMeasure.quantile (1 - 1 / 5)) = 1 - 1 / 5 :=
    (condCDF_lipschitz_of_ub (D := 1) (L := 1) (α := 1 / 5) uniformUnitMeasure_def
      (fun s ↦ by rw [uniformUnitDensity_def]; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs])
      (fun s hs ↦ by rw [uniformUnitDensity_def, Set.indicator_of_notMem hs])
      (fun s hs ↦ by rw [uniformUnitDensity_def, Set.indicator_of_mem hs]; norm_num)
      (by norm_num) (by norm_num)).2
  rw [cdf_uniformUnitMeasure_of_mem_Icc hq_mem] at hcdf_q
  linarith

/-- Whenever `Z : Ω → ℝ` is measurable and independent of `ℱ t` under `P`, the regular
conditional law `(condExpKernel P (ℱ t) ω).map Z` equals `P.map Z` for `P`-a.e. `ω`. -/
private lemma condExpKernel_map_ae_eq_of_indep {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (t : ℕ) {Z : Ω → ℝ} (hZ : Measurable Z)
    (hindep : Indep (ℱ t) (MeasurableSpace.comap Z inferInstance) P) :
    ∀ᵐ ω ∂P, (condExpKernel P (ℱ t) ω).map Z = P.map Z := by
  have hprobZ : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_prob hZ
  let κ₁ : @Kernel Ω ℝ (ℱ t) inferInstance := (condExpKernel P (ℱ t)).map Z
  let κ₂ : @Kernel Ω ℝ (ℱ t) inferInstance := @Kernel.const Ω ℝ (ℱ t) inferInstance (P.map Z)
  have : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map (condExpKernel P (ℱ t)) hZ
  have : IsMarkovKernel κ₂ := ⟨fun _ ↦ by dsimp [κ₂]; exact hprobZ⟩
  have : IsProbabilityMeasure (P.trim (ℱ.le t)) :=
    ⟨by rw [trim_measurableSet_eq (ℱ.le t) MeasurableSet.univ, measure_univ]⟩
  have hpair_meas : @Measurable Ω (Ω × ℝ) m₀ ((ℱ t).prod inferInstance) (fun ω ↦ (ω, Z ω)) :=
    (measurable_id'' (ℱ.le t)).prodMk hZ
  have hprod_map_meas : @Measurable (Ω × Ω) (Ω × ℝ) ((ℱ t).prod m₀) ((ℱ t).prod inferInstance)
      (Prod.map id Z) :=
    (@measurable_fst Ω Ω (ℱ t) m₀).prodMk (hZ.comp (@measurable_snd Ω Ω (ℱ t) m₀))
  have hdiag_meas : @Measurable Ω (Ω × Ω) m₀ ((ℱ t).prod m₀) Function.diag :=
    (measurable_id'' (ℱ.le t)).prodMk (@measurable_id Ω m₀)
  have hcp₁ : (P.trim (ℱ.le t)) ⊗ₘ κ₁ =
      @Measure.map Ω (Ω × ℝ) m₀ ((ℱ t).prod inferInstance) (fun ω ↦ (ω, Z ω)) P := by
    calc (P.trim (ℱ.le t)) ⊗ₘ κ₁
        = @Measure.map (Ω × Ω) (Ω × ℝ) ((ℱ t).prod m₀) ((ℱ t).prod inferInstance) (Prod.map id Z)
            ((P.trim (ℱ.le t)) ⊗ₘ condExpKernel P (ℱ t)) :=
          Measure.compProd_map (mα := ℱ t) (mβ := m₀) hZ
      _ = @Measure.map (Ω × Ω) (Ω × ℝ) ((ℱ t).prod m₀) ((ℱ t).prod inferInstance) (Prod.map id Z)
            (@Measure.map Ω (Ω × Ω) m₀ ((ℱ t).prod m₀) Function.diag P) := by
          rw [compProd_trim_condExpKernel (mΩ := m₀) (μ := P) (ℱ.le t)]
      _ = @Measure.map Ω (Ω × ℝ) m₀ ((ℱ t).prod inferInstance) (fun ω ↦ (ω, Z ω)) P := by
          rw [@Measure.map_map Ω (Ω × Ω) (Ω × ℝ) m₀ ((ℱ t).prod m₀) ((ℱ t).prod inferInstance) P
            (Prod.map id Z) Function.diag hprod_map_meas hdiag_meas]
          rfl
  have hcp₂ : (P.trim (ℱ.le t)) ⊗ₘ κ₂ =
      @Measure.prod Ω ℝ (ℱ t) inferInstance (P.trim (ℱ.le t)) (P.map Z) :=
    Measure.compProd_const (mα := ℱ t)
  have hcp_eq : (P.trim (ℱ.le t)) ⊗ₘ κ₁ = (P.trim (ℱ.le t)) ⊗ₘ κ₂ := by
    rw [hcp₁, hcp₂]
    symm
    refine @Measure.prod_eq Ω ℝ (ℱ t) inferInstance (P.trim (ℱ.le t)) _ (P.map Z) _
      (@Measure.map Ω (Ω × ℝ) m₀ ((ℱ t).prod inferInstance) (fun ω ↦ (ω, Z ω)) P)
      fun s u hs hu ↦ ?_
    have hrect : @MeasurableSet (Ω × ℝ) ((ℱ t).prod inferInstance) (s ×ˢ u) := hs.prod hu
    rw [@Measure.map_apply Ω (Ω × ℝ) m₀ ((ℱ t).prod inferInstance) P (fun ω ↦ (ω, Z ω))
      hpair_meas (s ×ˢ u) hrect]
    have hpre : (fun ω ↦ (ω, Z ω)) ⁻¹' (s ×ˢ u) = s ∩ Z ⁻¹' u := by
      ext ω; simp
    have hZu_comap : MeasurableSet[MeasurableSpace.comap Z inferInstance] (Z ⁻¹' u) :=
      ⟨u, hu, rfl⟩
    rw [hpre, (Indep_iff (ℱ t) (MeasurableSpace.comap Z inferInstance) P).mp hindep s (Z ⁻¹' u)
      hs hZu_comap, trim_measurableSet_eq (ℱ.le t) hs, Measure.map_apply hZ hu]
  have hae_trim : κ₁ =ᵐ[P.trim (ℱ.le t)] κ₂ :=
    ProbabilityTheory.Kernel.ae_eq_of_compProd_eq (mα := ℱ t) hcp_eq
  filter_upwards [ae_of_ae_trim (ℱ.le t) hae_trim] with ω hω
  dsimp only [κ₁, κ₂] at hω
  rwa [Kernel.map_apply _ hZ ω, Kernel.const_apply] at hω

private lemma measurable_iidUniformRadius (t : ℕ) : Measurable (iidUniformRadius t) := by
  let clip : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator id
  have heq : iidUniformRadius t =
      fun ω ↦ if h : 1 ≤ t ∧ t ≤ 4 then clip (ω ⟨t - 1, by omega⟩) else 0 :=
    funext (iidUniformRadius_def t)
  rw [heq]
  by_cases ht : 1 ≤ t ∧ t ≤ 4
  · simp only [ht]
    exact measurable_indicator_Icc_id.comp (measurable_pi_apply _)
  · simp only [ht]
    exact measurable_const

private lemma iidUniformRadius_mem_Icc (t : ℕ) :
    ∀ᵐ ω ∂iidUniformMeasure, iidUniformRadius t ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine ae_of_all _ fun ω ↦ ?_
  rw [iidUniformRadius_def]
  split_ifs
  · exact indicator_Icc_id_mem _
  · exact ⟨le_rfl, zero_le_one⟩

private lemma iidUniform_cond_densities :
    HasCondDensityUB iidUniformMeasure iidUniformFiltration iidUniformRadius 1 1 4 ∧
      HasCondDensityLB iidUniformMeasure iidUniformFiltration iidUniformRadius (1 / 5) 1 (1 / 2)
        2 (fun _ ↦ 1 / 5) 4 := by
  set P := iidUniformMeasure
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidUniformMeasure
  set ℱ := iidUniformFiltration
  set S := iidUniformRadius
  let clip : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator id
  have hclip_law : uniformUnitMeasure.map clip = uniformUnitMeasure := by
    have hsupp : ∀ᵐ x ∂uniformUnitMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_mem_Icc_of_density_supp uniformUnitMeasure_def fun s hs ↦ ?_
      rw [uniformUnitDensity_def, Set.indicator_of_notMem hs]
    have hae_id : clip =ᵐ[uniformUnitMeasure] (id : ℝ → ℝ) := by
      filter_upwards [hsupp] with x hx
      simp [clip, hx]
    rw [Measure.map_congr hae_id, Measure.map_id]
  have hcond_law : ∀ t ∈ Finset.Icc 1 4,
      ∀ᵐ ω ∂P, (condExpKernel P (ℱ t) ω).map (S t) = uniformUnitMeasure := by
    intro t ht
    have ht_bds := Finset.mem_Icc.mp ht
    let k : Fin 4 := ⟨t - 1, by omega⟩
    have hSt_eq : S t = fun ω : Fin 4 → ℝ ↦ clip (ω k) := by
      ext ω
      change iidUniformRadius t ω = _
      rw [iidUniformRadius_def, dite_eq_left ht_bds]
    let mCoord : Fin 4 → MeasurableSpace (Fin 4 → ℝ) :=
      fun i ↦ MeasurableSpace.comap (fun ω : Fin 4 → ℝ ↦ ω i) inferInstance
    have hiid_coord : iIndep mCoord P := by
      have hid : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → ℝ) ↦ ω i) P := by
        rw [show P = Measure.pi (fun _ : Fin 4 ↦ uniformUnitMeasure) from iidUniformMeasure_def]
        exact iIndepFun_pi fun _ ↦ aemeasurable_id
      exact hid.iIndep
    have hdisj : Disjoint {i : Fin 4 | i.1 + 1 < t} ({k} : Set (Fin 4)) := by
      rw [Set.disjoint_singleton_right]
      change ¬ (k.1 + 1 < t)
      dsimp [k]
      omega
    have hindep_raw := indep_iSup_of_disjoint
      (fun i ↦ (measurable_pi_apply i).comap_le) hiid_coord hdisj
    have hsingleton : (⨆ i ∈ ({k} : Set (Fin 4)), mCoord i) = mCoord k :=
      le_antisymm (iSup₂_le fun i hi ↦ by cases hi; rfl)
        (le_iSup₂ (f := fun i (_ : i ∈ ({k} : Set (Fin 4))) ↦ mCoord i) k rfl)
    rw [hsingleton] at hindep_raw
    have hcomap_le : MeasurableSpace.comap (S t) inferInstance ≤ mCoord k := by
      rw [hSt_eq]
      exact MeasurableSpace.comap_comp.symm.trans_le
        (MeasurableSpace.comap_mono measurable_indicator_Icc_id.comap_le)
    have hindep_St : Indep (ℱ t) (MeasurableSpace.comap (S t) inferInstance) P := by
      rw [Indep_iff] at hindep_raw ⊢
      intro A B hA hB
      exact hindep_raw A B hA (hcomap_le B hB)
    have hmap_P : P.map (S t) = uniformUnitMeasure := by
      rw [hSt_eq, show (fun ω : Fin 4 → ℝ ↦ clip (ω k)) = clip ∘ (fun ω ↦ ω k) from rfl,
        ← Measure.map_map measurable_indicator_Icc_id (measurable_pi_apply k),
        show P = Measure.pi (fun _ : Fin 4 ↦ uniformUnitMeasure) from iidUniformMeasure_def,
        (measurePreserving_eval (fun _ : Fin 4 ↦ uniformUnitMeasure) k).map_eq, hclip_law]
    filter_upwards [condExpKernel_map_ae_eq_of_indep P ℱ t (measurable_iidUniformRadius t)
      hindep_St] with ω hω
    exact hω.trans hmap_P
  have hf_joint : ∀ t : ℕ,
      @Measurable ((Fin 4 → ℝ) × ℝ) ℝ ((ℱ t).prod inferInstance) inferInstance
        (Function.uncurry fun _ : Fin 4 → ℝ ↦ uniformUnitDensity) := fun t ↦ by
    have heq : (Function.uncurry fun _ : Fin 4 → ℝ ↦ uniformUnitDensity) =
        uniformUnitDensity ∘ Prod.snd := rfl
    rw [heq]
    exact measurable_uniformUnitDensity.comp
      (@measurable_snd (Fin 4 → ℝ) ℝ (ℱ t) inferInstance)
  have hub : HasCondDensityUB P ℱ S 1 1 4 := by
    rw [HasCondDensityUB_def]
    refine ⟨by norm_num, by norm_num, fun t ht ↦ ⟨fun _ ↦ uniformUnitDensity, hf_joint t, ?_⟩⟩
    filter_upwards [hcond_law t ht] with ω hω
    refine ⟨hω.trans uniformUnitMeasure_def,
      fun s ↦ by rw [uniformUnitDensity_def]; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs],
      fun s hs ↦ by rw [uniformUnitDensity_def, Set.indicator_of_notMem hs],
      fun s hs ↦ by rw [uniformUnitDensity_def, Set.indicator_of_mem hs]; norm_num⟩
  have hlb : HasCondDensityLB P ℱ S (1 / 5) 1 (1 / 2) 2 (fun _ ↦ 1 / 5) 4 := by
    rw [HasCondDensityLB_def]
    refine ⟨by norm_num, by norm_num, by norm_num,
      fun t ht ↦ ⟨by norm_num, fun _ ↦ uniformUnitDensity, hf_joint t, ?_⟩⟩
    filter_upwards [hcond_law t ht] with ω hω
    have hq_ω : condQuantile P ℱ S (1 / 5) t ω = 4 / 5 := by
      rw [condQuantile_def, hω, quantile_uniformUnitMeasure_four_fifths]
    refine ⟨hω.trans uniformUnitMeasure_def,
      fun s ↦ by rw [uniformUnitDensity_def]; by_cases hs : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs],
      fun s hs ↦ by rw [uniformUnitDensity_def, Set.indicator_of_notMem hs], ?_, ?_⟩
    · rw [hq_ω]
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [hq_ω]
      intro s hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [uniformUnitDensity_def, Set.indicator_of_mem hs_mem]
      norm_num
  exact ⟨hub, hlb⟩

/-- **Probabilistic intended-domain non-vacuity witness**:
On the continuous product probability space `(Fin 4 → ℝ, iidUniformMeasure)` with filtration
`iidUniformFiltration` and true radii `iidUniformRadius`:
1. `iidUniformMeasure` is a probability measure and `iidUniformRadius` is measurable, `P`-a.e. in
   `[0, 1]`, and `iidUniformFiltration (j + 1)`-measurable for all `j ≥ 1` (`hS_past`);
2. Both `HasCondDensityUB` (`D = 1, L = 1, T = 4`) and `HasCondDensityLB`
   (`α = 1 / 5, D = 1, b = 1 / 2, q = 2, Δ ≡ 1 / 5, T = 4`) hold simultaneously;
3. `thm_cbce_coverage_saocpNorm` instantiates unconditionally on `I = [1..2] ⊆ [1..4]` (`g = 4`)
   to yield explicit finite bounds on both the quantile estimation error and interval miscoverage
   error. -/
theorem intended_domain_probabilistic_nonvacuity :
    let P := iidUniformMeasure
    let ℱ := iidUniformFiltration
    let S := iidUniformRadius
    let α : ℝ := 1 / 5
    let D : ℝ := 1
    let L : ℝ := 1
    let b : ℝ := 1 / 2
    let q : ℝ := 2
    let Δ : ℕ → ℝ := fun _ ↦ 1 / 5
    let sHat : ℕ → (Fin 4 → ℝ) → ℝ := fun t ω ↦ saocpNormPred α D 4 (S · ω) t
    let ΔI := intervalMinDelta Δ 1 2
    let Cq := ((1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
    let VarI := intervalQuantileVariation P ℱ S α D 1 2
    let qBound := Cq * (15 : ℝ) ^ (1 / q) * (1 / b ^ (1 / q)) * (D / ΔI) *
        ((Real.log (4 : ℝ) + 1) / (2 : ℝ)) ^ (1 / (2 * q)) +
      Cq * (L ^ (1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (2 : ℝ)) ^ (1 / q)
    (∀ t, Measurable (S t)) ∧
      (∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (S j)) ∧
      (∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D) ∧
      HasCondDensityUB P ℱ S D L 4 ∧
      HasCondDensityLB P ℱ S α D b q Δ 4 ∧
      (1 / (2 : ℝ)) * ∑ t ∈ Finset.Icc 1 2,
          ∫ ω, |(sHat t ω - condQuantile P ℱ S α t ω) / D| ∂P ≤ qBound ∧
      (1 / (2 : ℝ)) * ∑ t ∈ Finset.Icc 1 2,
          |P.real {ω | S t ω ≤ sHat t ω} - (1 - α)| ≤
        Cq * (15 : ℝ) ^ (1 / q) * (L / b ^ (1 / q)) * (D / ΔI) *
            ((Real.log (4 : ℝ) + 1) / (2 : ℝ)) ^ (1 / (2 * q)) +
          Cq * (L ^ (1 + 1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (2 : ℝ)) ^ (1 / q) := by
  dsimp only
  set P := iidUniformMeasure
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidUniformMeasure
  set ℱ := iidUniformFiltration
  set S := iidUniformRadius
  let clip : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator id
  have hS_meas : ∀ t, Measurable (S t) := measurable_iidUniformRadius
  have hS_past : ∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (S j) := fun j hj1 ↦ by
    have heq : S j = fun ω ↦ if h : 1 ≤ j ∧ j ≤ 4 then clip (ω ⟨j - 1, by omega⟩) else 0 :=
      funext (iidUniformRadius_def j)
    rw [heq]
    by_cases hj4 : j ≤ 4
    · have hj : 1 ≤ j ∧ j ≤ 4 := ⟨hj1, hj4⟩
      simp only [hj]
      let k : Fin 4 := ⟨j - 1, by omega⟩
      have hk_lt : k.1 + 1 < j + 1 := by dsimp [k]; omega
      have hcoord : Measurable[MeasurableSpace.comap (fun ω : Fin 4 → ℝ ↦ ω k) inferInstance]
          (fun ω : Fin 4 → ℝ ↦ ω k) := Measurable.of_comap_le le_rfl
      have hle_F : MeasurableSpace.comap (fun ω : Fin 4 → ℝ ↦ ω k) inferInstance ≤ ℱ (j + 1) :=
        le_iSup₂ (f := fun (i : Fin 4) (_ : i.1 + 1 < j + 1) ↦
          MeasurableSpace.comap (fun ω : Fin 4 → ℝ ↦ ω i) inferInstance) k hk_lt
      exact measurable_indicator_Icc_id.comp (hcoord.mono hle_F le_rfl)
    · have hnj : ¬ (1 ≤ j ∧ j ≤ 4) := fun h ↦ hj4 h.2
      simp only [hnj]
      exact measurable_const
  have hS_Icc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc (0 : ℝ) 1 := iidUniformRadius_mem_Icc
  obtain ⟨hub, hlb⟩ := iidUniform_cond_densities
  have hthm := thm_cbce_coverage_saocpNorm (P := P) (ℱ := ℱ) (S := S)
    (α := 1 / 5) (D := 1) (L := 1) (b := 1 / 2) (q := 2) (Δ := fun _ ↦ 1 / 5)
    (g := 4) (τ := 1) (k := 2) (T := 4)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    hS_meas hS_past hS_Icc hub hlb
  dsimp only at hthm
  exact ⟨hS_meas, hS_past, hS_Icc, hub, hlb, hthm.1, hthm.2⟩

/-- Non-adapted randomized prediction sequence on `(Fin 4 → ℝ, iidUniformMeasure)`:
at round `t = 1`, `randUniformPred 1 ω` draws an independent external random value from coordinate
`3` (`¬ Measurable[iidUniformFiltration 1] (randUniformPred 1)`), while taking `1 / 2` on `t ≠ 1`.
-/
noncomputable def randUniformPred (t : ℕ) (ω : Fin 4 → ℝ) : ℝ :=
  if t = 1 then (Set.Icc (0 : ℝ) 1).indicator id (ω (3 : Fin 4)) else 1 / 2

/-- Unfolding lemma for `randUniformPred`. -/
theorem randUniformPred_def (t : ℕ) (ω : Fin 4 → ℝ) :
    randUniformPred t ω =
      if t = 1 then (Set.Icc (0 : ℝ) 1).indicator id (ω (3 : Fin 4)) else 1 / 2 := by
  rfl

/-- **Randomized non-adapted intended-domain witness (`distribution-aware.tex:7`)**:
Exhibits an `OnlineConformalProcess` on `(Fin 4 → ℝ, iidUniformMeasure)` with
`sHat = randUniformPred` that is strictly non-adapted (`¬ Measurable[proc.ℱ 1] (proc.sHat 1)`),
satisfies conditional independence `S_t ⟂ᵢ[ℱ_t] ŝ_t` using external randomness, and directly
instantiates both `lem_regret_distance_clipped` and `thm_cbce_coverage_of_regret` on `I = [1..2]`.
-/
theorem intended_domain_randomized_nonvacuity :
    let P := iidUniformMeasure
    let ℱ := iidUniformFiltration
    let S := iidUniformRadius
    let sHat := randUniformPred
    let α : ℝ := 1 / 5
    let D : ℝ := 1
    let L : ℝ := 1
    let b : ℝ := 1 / 2
    let q : ℝ := 2
    let Δ : ℕ → ℝ := fun _ ↦ 1 / 5
    let ΔI := intervalMinDelta Δ 1 2
    let Cq := ((1 : ℝ) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
    let VarI := intervalQuantileVariation P ℱ S α D 1 2
    let qBound := Cq * (D / (b ^ (1 / q) * ΔI)) *
      (((2 : ℝ) / (D * (2 : ℝ))) ^ (1 / q) + (L * VarI / (2 * (2 : ℝ))) ^ (1 / q))
    ∃ proc : OnlineConformalProcess P D,
      proc.ℱ = ℱ ∧ proc.S = S ∧ proc.sHat = sHat ∧
        ¬ Measurable[proc.ℱ 1] (proc.sHat 1) ∧
        HasCondDensityUB P proc.ℱ proc.S D L 4 ∧
        HasCondDensityLB P proc.ℱ proc.S α D b q Δ 4 ∧
        ∑ t ∈ Finset.Icc 1 2,
            (∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P) ^ q ≤
          (2 * q * (q - 1) / (b * D)) * (D / (2 * ΔI)) ^ q *
            ∑ t ∈ Finset.Icc 1 2,
              ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
                pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P ∧
        (1 / (2 : ℝ)) * ∑ t ∈ Finset.Icc 1 2,
            ∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P ≤ qBound ∧
        (1 / (2 : ℝ)) * ∑ t ∈ Finset.Icc 1 2,
            |P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α)| ≤ L * qBound := by
  dsimp only
  set P := iidUniformMeasure
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidUniformMeasure
  set ℱ := iidUniformFiltration
  set S := iidUniformRadius
  set sHat := randUniformPred
  have hS_meas : ∀ t, Measurable (S t) := measurable_iidUniformRadius
  have hS_Icc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc (0 : ℝ) 1 := iidUniformRadius_mem_Icc
  have hsHat_meas : ∀ t, Measurable (sHat t) := fun t ↦ by
    have heq : sHat t = fun ω ↦ if t = 1 then
        (Set.Icc (0 : ℝ) 1).indicator id (ω (3 : Fin 4)) else 1 / 2 :=
      funext (randUniformPred_def t)
    rw [heq]
    by_cases ht : t = 1
    · simp only [ht, ite_true]
      exact measurable_indicator_Icc_id.comp (measurable_pi_apply _)
    · simp only [ht, ite_false]
      exact measurable_const
  have hF1 : ℱ 1 = ⊥ := by
    change (⨆ (i : Fin 4) (_ : i.1 + 1 < 1),
      MeasurableSpace.comap (fun ω : Fin 4 → ℝ ↦ ω i) inferInstance) = ⊥
    refine eq_bot_iff.mpr (iSup₂_le fun i hi ↦ ?_)
    omega
  have hcond : ∀ t, CondIndepFun (ℱ t) (ℱ.le t) (S t) (sHat t) P := fun t ↦ by
    rcases eq_or_ne t 1 with rfl | ht1
    · have hiid : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → ℝ) ↦ ω i) P := by
        rw [show P = Measure.pi (fun _ : Fin 4 ↦ uniformUnitMeasure) from iidUniformMeasure_def]
        exact iIndepFun_pi fun _ ↦ aemeasurable_id
      have hindep03 : IndepFun (fun ω : Fin 4 → ℝ ↦ ω (0 : Fin 4))
          (fun ω : Fin 4 → ℝ ↦ ω (3 : Fin 4)) P :=
        hiid.indepFun (by decide)
      have hS1_eq : S 1 = (Set.Icc (0 : ℝ) 1).indicator (id : ℝ → ℝ) ∘
          (fun ω : Fin 4 → ℝ ↦ ω (0 : Fin 4)) := by
        ext ω; change iidUniformRadius 1 ω = _; simp [iidUniformRadius_def]
      have hsH1_eq : sHat 1 = (Set.Icc (0 : ℝ) 1).indicator (id : ℝ → ℝ) ∘
          (fun ω : Fin 4 → ℝ ↦ ω (3 : Fin 4)) := by
        ext ω; change randUniformPred 1 ω = _; simp [randUniformPred_def]
      have hindep_1 : IndepFun (S 1) (sHat 1) P := by
        rw [hS1_eq, hsH1_eq]
        exact hindep03.comp measurable_indicator_Icc_id measurable_indicator_Icc_id
      refine (condIndepFun_iff_condExp_inter_preimage_eq_mul (hS_meas 1) (hsHat_meas 1)).mpr
        fun s u hs hu ↦ ?_
      have hpre1 : MeasurableSet (S 1 ⁻¹' s) := (hS_meas 1) hs
      have hpre2 : MeasurableSet (sHat 1 ⁻¹' u) := (hsHat_meas 1) hu
      simp only [hF1, condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      simp only [integral_indicator_const (1 : ℝ) (hpre1.inter hpre2),
        integral_indicator_const (1 : ℝ) hpre1, integral_indicator_const (1 : ℝ) hpre2,
        smul_eq_mul, mul_one]
      rw [measureReal_def, measureReal_def, measureReal_def,
        hindep_1.measure_inter_preimage_eq_mul s u hs hu, ENNReal.toReal_mul]
    · have hsH_const : sHat t = fun _ ↦ (1 / 2 : ℝ) :=
        funext fun ω ↦ by simp [sHat, randUniformPred_def, ht1]
      rw [hsH_const]
      exact condIndepFun_const_right (S t) (1 / 2)
  let proc : OnlineConformalProcess P 1 := ⟨ℱ, S, sHat, hS_meas, hsHat_meas, hcond, hS_Icc⟩
  have hnot_adapt : ¬ Measurable[proc.ℱ 1] (proc.sHat 1) := by
    intro hm
    change Measurable[ℱ 1] (sHat 1) at hm
    rw [hF1] at hm
    rcases MeasurableSpace.measurableSet_bot_iff.mp (hm measurableSet_Iic) with h0 | h1
    · have hmem : (fun _ : Fin 4 ↦ (0 : ℝ)) ∈ (sHat 1) ⁻¹' Set.Iic (1 / 2 : ℝ) := by
        simp [sHat, randUniformPred_def]
      rw [h0] at hmem
      exact hmem
    · have hmem : (fun _ : Fin 4 ↦ (1 : ℝ)) ∈ (sHat 1) ⁻¹' Set.Iic (1 / 2 : ℝ) := by
        rw [h1]; trivial
      simp only [Set.mem_preimage, Set.mem_Iic, sHat, randUniformPred_def, ite_true,
        Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num), id_eq] at hmem
      linarith
  obtain ⟨hub, hlb⟩ := iidUniform_cond_densities
  have hsHat_Icc : ∀ t ∈ Finset.Icc 1 2, ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro t _
    refine ae_of_all _ fun ω ↦ ?_
    change randUniformPred t ω ∈ Set.Icc (0 : ℝ) 1
    rw [randUniformPred_def]
    split_ifs
    · exact indicator_Icc_id_mem _
    · norm_num
  have hsHat_margin : ∀ t ∈ Finset.Icc 1 2,
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(0 : ℝ) * 1) ((1 + 0) * 1) := by
    intro t ht
    filter_upwards [hsHat_Icc t ht] with ω hω
    simpa using hω
  have hreg_ae : ∀ᵐ ω ∂P, ∀ sStar : ℝ,
      intervalRegret (1 / 5) (proc.S · ω) (proc.sHat · ω) 1 2 sStar ≤ 2 := by
    refine ae_of_all _ fun ω sStar ↦ ?_
    rw [intervalRegret_def, show 1 + 2 - 1 = 2 by decide]
    have hpt : ∀ t ∈ Finset.Icc 1 2,
        pinballLoss (1 / 5) (proc.S t ω) (proc.sHat t ω) -
          pinballLoss (1 / 5) (proc.S t ω) sStar ≤ 1 := fun t _ ↦ by
      have hS_bnd : proc.S t ω ∈ Set.Icc (0 : ℝ) 1 := by
        change iidUniformRadius t ω ∈ Set.Icc 0 1
        rw [iidUniformRadius_def]
        split_ifs
        · exact indicator_Icc_id_mem _
        · exact ⟨le_rfl, zero_le_one⟩
      have hsh_bnd : proc.sHat t ω ∈ Set.Icc (0 : ℝ) 1 := by
        change randUniformPred t ω ∈ Set.Icc 0 1
        rw [randUniformPred_def]
        split_ifs
        · exact indicator_Icc_id_mem _
        · norm_num
      have h1 : pinballLoss (1 / 5) (proc.S t ω) (proc.sHat t ω) ≤ 1 := by
        rw [pinballLoss_eq_max]
        exact max_le (by linarith [hS_bnd.1, hS_bnd.2, hsh_bnd.1, hsh_bnd.2])
          (by linarith [hS_bnd.1, hS_bnd.2, hsh_bnd.1, hsh_bnd.2])
      have h2 : 0 ≤ pinballLoss (1 / 5) (proc.S t ω) sStar :=
        pinballLoss_nonneg (by norm_num) (by norm_num) _ _
      linarith
    exact (Finset.sum_le_sum hpt).trans (by norm_num)
  have hdist := lem_regret_distance_clipped proc (α := 1 / 5) (b := 1 / 2) (q := 2)
    (Δ := fun _ ↦ 1 / 5) (τ := 1) (k := 2) (T := 4)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) hlb hsHat_Icc
  have hthm := thm_cbce_coverage_of_regret proc (α := 1 / 5) (L := 1) (b := 1 / 2) (q := 2)
    (M := 0) (R_I := 2) (Δ := fun _ ↦ 1 / 5) (τ := 1) (k := 2) (T := 4)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by decide) (by decide) (by decide)
    hub hlb hsHat_margin hreg_ae
  have hvar : intervalQuantileVariation P proc.ℱ proc.S (1 / 5) 1 1 2 =
      intervalQuantileVariation P ℱ S (1 / 5) 1 1 2 := rfl
  simp only [hvar, add_zero, Nat.cast_ofNat, show 1 + 2 - 1 = 2 by decide] at hdist hthm
  exact ⟨proc, rfl, rfl, rfl, hnot_adapt, hub, hlb, hdist, hthm.1, hthm.2⟩

end NonVacuity

end

end Papers.arxiv_2302_07869
