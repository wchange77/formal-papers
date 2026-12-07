module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Nguyen, Hassan Tavakoli, An Vuong,
   Thinh Nguyen, Bella Bose, "Cross-Domain Lossy Compression via Constrained Minimum Entropy
   Coupling", arXiv:2605.09833 (v1), https://arxiv.org/abs/2605.09833. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09833.ClassificationClosedForm
public import Papers.arxiv_2605_09833.ClassificationUncondClosedForm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Definition 2 and Eq. `\eqref{eq:MEC_B_R_C}` Discrepancies

Formal Lean counterexamples on genuine canonical `PMF` and four-mapping Bernoulli carriers
documenting all mathematical discrepancies in Section III.B, Eq. `\eqref{eq:MEC_B_R_C}`, and
Appendix C of `arXiv:2605.09833v1`, proving strict separation `iMECBRC < iMECBRCCondU` both in a
zero-vs-positive regime and in a strictly positive active regime, and refuting the printed
branches of Eq. `\eqref{eq:MEC_B_R_C}` against both `iMECBRCBernoulli4` and `iMECBRC`.

## Main declarations

- `Papers.arxiv_2605_09833.condEntropy_S_given_Y_strictly_gt_given_YU_counterexample`: strict
  separation $H(S \mid Y, U) < H(S \mid Y)$ on a 4-mapping Bernoulli coupling showing that
  Appendix C's constraint `MECBRCCondUFeasible` does not imply Definition 2's `MECBRCFeasible`.
- `Papers.arxiv_2605_09833.iMECBRC_strictly_lt_iMECBRCCondU_pos_counterexample`: strict
  optimal-value separation $0 < \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}} <
  \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}}^{(U)}$ in the active regime
  $H_b(q_{S_1}) < C < H_b(m)$ with $0 < q_X, q_Y, q_{S_1} \le 1/2$.
- `Papers.arxiv_2605_09833.eq_MEC_B_R_C_branch1_suboptimal_counterexample`: overlapping Branch 1
  and Branch 2 guards in Eq. `\eqref{eq:MEC_B_R_C}` at $(1/5, 3/10, 1/100)$ where Branch 1
  strictly underestimates both `iMECBRCBernoulli4` and `iMECBRC`.
- `Papers.arxiv_2605_09833.eq_MEC_B_R_C_branch3_printed_guard_infeasible`: sign-reversal error in
  the printed Branch 3 and Branch 4 guard $C \le \frac{R(H_b(q_{S_1}) - H_b(m))}{H_b(q_X)} + H_b(m)$
  of Eq. `\eqref{eq:MEC_B_R_C}` at $(1/2, 1/4, 1/4)$, where every printed strict guard holds yet
  both problems are infeasible (`iMECBRCBernoulli4 = 0`, `iMECBRC = 0 < branch3Val = branch4Val`).
- `Papers.arxiv_2605_09833.eq_MEC_B_R_C_branch3_suboptimal_counterexample`: strict suboptimality
  of Branches 3 and 4 of Eq. `\eqref{eq:MEC_B_R_C}` even after correcting the sign flip to
  $H_b(q_X) a_{\min}(C) < R$ at $(1/2, 1/4, 1/4)$, where evaluating at $d = \pm a_{\min}(C)$
  strictly underestimates both `iMECBRCBernoulli4` and `iMECBRC` (attained at $d = \pm 1/2$).
- `Papers.arxiv_2605_09833.eq_MEC_B_R_C_branch5_guard_empty`: unsatisfiability of Branch 5's
  guard $H_b(q_S) < C < H_b(m)$ in Eq. `\eqref{eq:MEC_B_R_C}` since $q_S = 1 - m$.
- `Papers.arxiv_2605_09833.appendix_c_part2_case4_missing_Hb_qY_counterexample`: missing
  $H_b(q_Y)$ term and inverted signs in Appendix C Part II Case 4 at $(1/2, 1/2, 1/4)$, where the
  printed expression evaluates to $H(Y \mid X) = 0 < \log 2$ (strictly below both
  `iMECBRCBernoulli4` and `iMECBRC`).
- `Papers.arxiv_2605_09833.eq_MEC_B_R_C_both_active_positive_counterexample`: missing
  intermediate regime $a_{\min}(C) > \max(\alpha_{\mathrm{pos},\max}, \alpha_{\mathrm{neg},\max})$
  at $(3/10, 1/2, 1/10)$ where both Appendix C restrictions $p_U(2) = 0$ and $p_U(1) = 0$ are
  infeasible (`0 < p 0 ∧ 0 < p 1` for every feasible `p`) yet `0 < iMECBRCBernoulli4`, while
  Definition 2's true `iMECBRC` vanishes (`iMECBRC = 0 < iMECBRCCondU`).

## Source correspondence

In `main.tex` (`arXiv:2605.09833v1`):
- Section III.B, Definition 2 (`\eqref{prob:oneshot_random_def_classification}`) vs Appendix C
  (`H(S \mid Y)` vs `H(S \mid Y, U)`):
  `condEntropy_S_given_Y_strictly_gt_given_YU_counterexample`,
  `iMECBRC_strictly_lt_iMECBRCCondU_pos_counterexample`.
- Section III.B.1, Eq. `\eqref{eq:MEC_B_R_C}` and Appendix C:
  `eq_MEC_B_R_C_branch1_suboptimal_counterexample`,
  `eq_MEC_B_R_C_branch3_printed_guard_infeasible`,
  `eq_MEC_B_R_C_branch3_suboptimal_counterexample`,
  `eq_MEC_B_R_C_branch5_guard_empty`,
  `appendix_c_part2_case4_missing_Hb_qY_counterexample`,
  `eq_MEC_B_R_C_both_active_positive_counterexample`.

## Formalization Notes

See the module docstring and `README.md#formalization-notes` for full details on each
compiled discrepancy.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2605_09833

section ClassificationCounterexamples

private lemma pmf_map_apply_fintype' {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    p.map f b = ∑ a : α, if b = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> rfl

private lemma ofReal_two_prod_add {a b c d e f r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (heq : a * b * c + d * e * f = r) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c +
      ENNReal.ofReal d * ENNReal.ofReal e * ENNReal.ofReal f = ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hb),
    ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (mul_nonneg hd he),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg ha hb) hc) (mul_nonneg (mul_nonneg hd he) hf),
    heq]

private lemma binEntropy_div_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.binEntropy (a / (a + b)) =
      Real.log (a + b) - (a / (a + b)) * Real.log a - (b / (a + b)) * Real.log b := by
  have hab : 0 < a + b := add_pos ha hb
  have hone : 1 - a / (a + b) = b / (a + b) := by
    field_simp [hab.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hone, Real.negMulLog_def]
  dsimp only
  rw [Real.log_div ha.ne' hab.ne', Real.log_div hb.ne' hab.ne']
  field_simp [hab.ne']
  ring

private lemma log_taylor_bounds {x lo hi : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hlo : lo ≤ -((x + x ^ 2 / 2) + x ^ 3 / (1 - x)))
    (hhi : -(x + x ^ 2 / 2) + x ^ 3 / (1 - x) ≤ hi) :
    lo ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ hi := by
  have habs : |x| < 1 := abs_lt.2 ⟨by linarith, hx1⟩
  have h := Real.abs_log_sub_add_sum_range_le habs 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, zero_add, pow_one, Nat.cast_one, one_add_one_eq_two, div_one,
    abs_of_pos hx0] at h
  have hle := abs_le.1 h
  constructor <;> linarith

private lemma log_seven_bounds :
    1.94590 < Real.log 7 ∧ Real.log 7 < 1.94592 := by
  have hdiv : Real.log (1 - 1 / 50 : ℝ) =
      2 * Real.log 7 - Real.log 2 - 2 * Real.log 5 := by
    rw [show (1 - 1 / 50 : ℝ) = (7 * 7) / (2 * (5 * 5)) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have ht := log_taylor_bounds (x := 1 / 50) (lo := -0.02021) (hi := -0.02019)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_thirteen_bounds :
    2.56493 < Real.log 13 ∧ Real.log 13 < 2.56499 := by
  have hdiv : Real.log (1 - 1 / 40 : ℝ) =
      Real.log 3 + Real.log 13 - 3 * Real.log 2 - Real.log 5 := by
    rw [show (1 - 1 / 40 : ℝ) = (3 * 13) / (2 * (2 * 2) * 5) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have ht := log_taylor_bounds (x := 1 / 40) (lo := -0.02533) (hi := -0.02529)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_seventeen_bounds :
    2.83320 < Real.log 17 ∧ Real.log 17 < 2.83325 := by
  have hdiv : Real.log (1 - 1 / 51 : ℝ) =
      Real.log 2 + 2 * Real.log 5 - Real.log 3 - Real.log 17 := by
    rw [show (1 - 1 / 51 : ℝ) = (2 * (5 * 5)) / (3 * 17) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  have ht := log_taylor_bounds (x := 1 / 51) (lo := -0.01982) (hi := -0.01979)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- Counterexample showing $H(S \mid Y, U) < H(S \mid Y)$ on a genuine 4-mapping Bernoulli
coupling ($q_X = 1/2$, $q_Y = 1/2$, $q_{S_1} = 1/4$, $p = (1/2, 1/2, 0, 0)$): with $R = 1$ and
$C = H_b(1/4)$, the coupling is feasible for `MECBRCCondUFeasible` (Appendix C) while violating
Definition 2's constraint `MECBRCFeasible` because $H(S \mid Y) = \log 2 > H_b(1/4)$. -/
theorem condEntropy_S_given_Y_strictly_gt_given_YU_counterexample :
    let qX : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let C : ℝ := Real.binEntropy (1 / 4)
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    ∃ (U Z : Type) (_ : Fintype U) (_ : Fintype Z) (pUXZY : PMF (U × Bool × Z × Bool)),
      MECBRCCondUFeasible (bernPMF qX) (bernPMF qY) Kchan 1 C pUXZY ∧
      ¬MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan 1 C pUXZY ∧
      pmfCondEntropy ((extendWithLabel pUXZY Kchan).map
        (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) <
      pmfCondEntropy ((extendWithLabel pUXZY Kchan).map
        (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) := by
  intro qX qY qS1 C Kchan
  let p : Fin 4 → ℝ := ![2⁻¹, 2⁻¹, 0, 0]
  have hp0 : p 0 = 2⁻¹ := rfl
  have hp1 : p 1 = 2⁻¹ := rfl
  have hp2 : p 2 = 0 := rfl
  have hp3 : p 3 = 0 := rfl
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hfeas4 : BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) 1 C p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hp0, hp1]; simp only [qX, Real.binEntropy_two_inv]; linarith
    · rw [hp0, hp1, hp3]; simp only [qX, qY]; norm_num
    · rw [hp0, hp1, hp2, hp3]; simp only [C, qS1]; ring_nf; exact le_rfl
    · rw [hp0, hp1, hp2, hp3]; norm_num
    · intro i; fin_cases i <;> norm_num [p]
  let pUXZY := bern4DetCoupling qX p hfeas4.2.2.2.1 hfeas4.2.2.2.2
  have hcondU : MECBRCCondUFeasible (bernPMF qX) (bernPMF qY) Kchan 1 C pUXZY :=
    (bern4DetCoupling_condUFeasible qX qY qS1 hfeas4).1
  have hSY_eq : pmfCondEntropy
      ((extendWithLabel pUXZY Kchan).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) =
      Real.log 2 := by
    let pSY := (extendWithLabel pUXZY Kchan).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))
    change pmfCondEntropy pSY = Real.log 2
    have hunif : ∀ s y : Bool, pSY (s, y) = ENNReal.ofReal (1 / 4 : ℝ) := by
      intro s y
      rw [pmf_map_apply_fintype', Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, extendWithLabel_apply]
      dsimp only [pUXZY, Kchan]
      simp_rw [bern4DetCoupling_apply]
      rw [Fin.sum_univ_four]
      simp only [hp0, hp1, hp2, hp3, ENNReal.ofReal_zero, zero_mul, Fintype.sum_bool,
        bernDetMap_zero, bernDetMap_one, bernDetMap_two, bernDetMap_three,
        Bool.not_true, Bool.not_false, bernPMF_true, bernPMF_false, binarySymmetricChannel_apply]
      cases s <;> cases y <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add] <;>
        dsimp only [qX, qS1] <;>
        norm_num <;>
        (apply ofReal_two_prod_add <;> norm_num)
    have hsnd : ∀ y : Bool, (pSY.map Prod.snd y).toReal = 2⁻¹ := by
      intro y
      rw [pmf_map_apply_fintype', Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp only [hunif]
      cases y <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add]
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num
    rw [pmfCondEntropy_def]
    simp_rw [Fintype.sum_bool]
    simp only [hunif, hsnd, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hdiv : (2⁻¹ : ℝ) / (1 / 4 : ℝ) = 2 := by norm_num
    rw [hdiv]; ring
  have hstrict : pmfCondEntropy
      ((extendWithLabel pUXZY Kchan).map (fun t ↦ (t.2.2.2.2, (t.2.2.2.1, t.1)))) <
      pmfCondEntropy
      ((extendWithLabel pUXZY Kchan).map (fun t ↦ (t.2.2.2.2, t.2.2.2.1))) := by
    rw [hSY_eq]
    exact hcondU.2.trans_lt (Real.binEntropy_lt_log_two.2 (by norm_num))
  have hnot : ¬MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan 1 C pUXZY := by
    intro h
    have hlt := Real.binEntropy_lt_log_two.2 (by norm_num : (1 / 4 : ℝ) ≠ 2⁻¹)
    have hle := h.2
    rw [hSY_eq] at hle
    exact hlt.not_ge hle
  exact ⟨Fin 4, Bool, inferInstance, inferInstance, pUXZY, hcondU, hnot, hstrict⟩

/-- Strict optimal-value separation $0 < \mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}} <
\mathcal{I}_{\mathrm{MEC\text{-}B\text{-}R\text{-}C}}^{(U)}$ in the active classification regime
$H_b(q_{S_1}) < C < H_b(m)$ under all standing assumptions ($0 < q_X, q_Y, q_{S_1} \le 1/2$,
$R > 0$): at $(q_X, q_Y, q_{S_1}) = (1/5, 1/5, 1/5)$, $R = \frac{1}{3} H_b(1/5)$, and
$C = 123/200$, the positive branch ($d = 1/3$) satisfies $H(S \mid Y) \le C$ while the negative
branch ($d = -1/4$) fails $H(S \mid Y) \le C$ yet satisfies $H(S \mid Y, U) \le C$ with strictly
larger mutual information ($H_b(1/5) - F(1/3) < H_b(1/5) - F(-1/4)$). -/
theorem iMECBRC_strictly_lt_iMECBRCCondU_pos_counterexample :
    let qX : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let R := (1 / 3 : ℝ) * Real.binEntropy (qX : ℝ)
    let C : ℝ := 123 / 200
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    Real.binEntropy (qS1 : ℝ) < C ∧
    C < Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ∧
    0 < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C ∧
    iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C <
      iMECBRCCondU (bernPMF qX) (bernPMF qY) Kchan R C := by
  intro qX qY qS1 R C Kchan
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog3_gt := Real.log_three_gt_d9
  have hlog3_lt := Real.log_three_lt_d9
  have hlog5_gt := Real.log_five_gt_d9
  have hlog5_lt := Real.log_five_lt_d9
  have hlog7 := log_seven_bounds
  have hlog13 := log_thirteen_bounds
  have hlog17 := log_seventeen_bounds
  have hH15 : Real.binEntropy (1 / 5 : ℝ) = Real.log 5 - (8 / 5) * Real.log 2 := by
    rw [show (1 / 5 : ℝ) = 1 / (1 + 4) by norm_num, binEntropy_div_eq (by norm_num) (by norm_num),
      show (1 + 4 : ℝ) = 5 by norm_num, Real.log_one, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH14 : Real.binEntropy (1 / 4 : ℝ) = 2 * Real.log 2 - (3 / 4) * Real.log 3 := by
    rw [show (1 / 4 : ℝ) = 1 / (1 + 3) by norm_num, binEntropy_div_eq (by norm_num) (by norm_num),
      show (1 + 3 : ℝ) = 4 by norm_num, Real.log_one, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH215 : Real.binEntropy (2 / 15 : ℝ) =
      Real.log 3 + Real.log 5 - (2 / 15) * Real.log 2 - (13 / 15) * Real.log 13 := by
    rw [show (2 / 15 : ℝ) = 2 / (2 + 13) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (2 + 13 : ℝ) = 15 by norm_num,
      show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hH715 : Real.binEntropy (7 / 15 : ℝ) =
      Real.log 3 + Real.log 5 - (7 / 15) * Real.log 7 - (8 / 5) * Real.log 2 := by
    rw [show (7 / 15 : ℝ) = 7 / (7 + 8) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (7 + 8 : ℝ) = 15 by norm_num,
      show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 * (2 * 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH1225 : Real.binEntropy (12 / 25 : ℝ) =
      2 * Real.log 5 - (24 / 25) * Real.log 2 - (12 / 25) * Real.log 3 -
        (13 / 25) * Real.log 13 := by
    rw [show (12 / 25 : ℝ) = 12 / (12 + 13) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (12 + 13 : ℝ) = 25 by norm_num,
      show (25 : ℝ) = 5 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (12 : ℝ) = 3 * (2 * 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH725 : Real.binEntropy (7 / 25 : ℝ) =
      2 * Real.log 5 - (7 / 25) * Real.log 7 - (18 / 25) * Real.log 2 -
        (36 / 25) * Real.log 3 := by
    rw [show (7 / 25 : ℝ) = 7 / (7 + 18) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (7 + 18 : ℝ) = 25 by norm_num,
      show (25 : ℝ) = 5 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (18 : ℝ) = 2 * (3 * 3) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH720 : Real.binEntropy (7 / 20 : ℝ) =
      2 * Real.log 2 + Real.log 5 - (7 / 20) * Real.log 7 - (13 / 20) * Real.log 13 := by
    rw [show (7 / 20 : ℝ) = 7 / (7 + 13) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (7 + 13 : ℝ) = 20 by norm_num,
      show (20 : ℝ) = 2 * (2 * 5) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH1725 : Real.binEntropy (17 / 25 : ℝ) =
      2 * Real.log 5 - (24 / 25) * Real.log 2 - (17 / 25) * Real.log 17 := by
    rw [← Real.binEntropy_one_sub, show (1 - 17 / 25 : ℝ) = 8 / (8 + 17) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (8 + 17 : ℝ) = 25 by norm_num,
      show (25 : ℝ) = 5 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 * (2 * 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hm_val : bernClassificationM (qX : ℝ) (qS1 : ℝ) = 17 / 25 := by
    simp only [bernClassificationM_def, qX, qS1]; norm_num
  have hS1_lt_C : Real.binEntropy (qS1 : ℝ) < C := by
    change Real.binEntropy (1 / 5 : ℝ) < 123 / 200
    rw [hH15]; linarith
  have hC_lt_m : C < Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) := by
    rw [hm_val, hH1725]; dsimp only [C]; linarith
  have hHb_pos : 0 < Real.binEntropy (qX : ℝ) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hR_nonneg : 0 ≤ R := mul_nonneg (by norm_num) hHb_pos.le
  have hRdiv : R / Real.binEntropy (qX : ℝ) = 1 / 3 := by
    simp only [R]; field_simp [hHb_pos.ne']
  have hap : bernAlphaPos (qX : ℝ) (qY : ℝ) R = 1 / 3 := by
    rw [bernAlphaPos_def, hRdiv]; norm_num [qX, qY]
  have han : bernAlphaNeg (qX : ℝ) (qY : ℝ) R = 1 / 4 := by
    rw [bernAlphaNeg_def, hRdiv]; norm_num [qX, qY]
  have haPos : bernClassAlphaPosMax (qX : ℝ) (qY : ℝ) R = 1 / 3 := by
    rw [bernClassAlphaPosMax_def, hRdiv]; norm_num [qX, qY]
  have haNeg : bernClassAlphaNegMax (qX : ℝ) (qY : ℝ) R = 1 / 4 := by
    rw [bernClassAlphaNegMax_def, hRdiv]; norm_num [qX, qY]
  have hHSY_pos : bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (1 / 3) ≤ C := by
    rw [bernCondEntropySY_def]; dsimp only
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte, hm_val]
    have ha1 : (17 / 25 : ℝ) +
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (1 / 3) / (qY : ℝ) =
        1 - 12 / 25 := by norm_num [qX, qY, qS1]
    have ha2 : (17 / 25 : ℝ) -
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (1 / 3) / (1 - (qY : ℝ)) =
        1 - 7 / 25 := by norm_num [qX, qY, qS1]
    rw [ha1, ha2, Real.binEntropy_one_sub, Real.binEntropy_one_sub, hH1225, hH725]
    dsimp only [qY, C]; linarith
  have hHSY_neg : C < bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (-(1 / 4)) := by
    rw [bernCondEntropySY_def]; dsimp only
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte, hm_val]
    have ha1 : (17 / 25 : ℝ) +
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 4) / (qY : ℝ) =
        1 - 1 / 5 := by norm_num [qX, qY, qS1]
    have ha2 : (17 / 25 : ℝ) -
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 4) / (1 - (qY : ℝ)) =
        1 - 7 / 20 := by norm_num [qX, qY, qS1]
    rw [ha1, ha2, Real.binEntropy_one_sub, Real.binEntropy_one_sub, hH15, hH720]
    dsimp only [qY, C]; linarith
  have hpos_uncond : bernMECBRCUncondPosFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C :=
    ⟨hR_nonneg, hap ▸ hHSY_pos⟩
  have hneg_uncond : ¬bernMECBRCUncondNegFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
    rintro ⟨_, h⟩
    rw [han] at h
    exact hHSY_neg.not_ge h
  have hi_eq : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C =
      bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R := by
    rw [iMECBRC_bernPMF_eq_exactClosedForm qX qY qS1 (by norm_num) (by norm_num),
      bernMECBRCUncondClosedForm_of_pos_only hpos_uncond hneg_uncond]
  have hi_pos : 0 < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C := by
    rw [hi_eq, bernMECBRPosClosedForm_def, hap, bernF_def]
    dsimp only [qX, qY]
    have h1 : (1 / 5 : ℝ) - 1 / 5 * (1 / 3) = 2 / 15 := by norm_num
    have h2 : (1 / 5 : ℝ) + (1 - 1 / 5) * (1 / 3) = 7 / 15 := by norm_num
    rw [h1, h2]
    have hjen := Real.strictConcave_binEntropy.2
      (by norm_num : (2 / 15 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (7 / 15 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 - 1 / 5) (by norm_num : (0 : ℝ) < 1 / 5)
      (by norm_num)
    have hc : (1 - 1 / 5 : ℝ) • (2 / 15 : ℝ) + (1 / 5 : ℝ) • (7 / 15 : ℝ) = 1 / 5 := by
      simp only [smul_eq_mul]; norm_num
    rw [hc] at hjen
    simp only [smul_eq_mul] at hjen
    linarith
  have hm_lt : Real.binEntropy (qS1 : ℝ) < Real.binEntropy (17 / 25 : ℝ) := by
    have : (1 / 5 : ℝ) < 1 - 17 / 25 := by norm_num
    rw [← Real.binEntropy_one_sub (17 / 25 : ℝ)]
    exact Real.binEntropy_strictMonoOn (by norm_num : (qS1 : ℝ) ∈ Set.Icc 0 2⁻¹)
      (by norm_num : (1 - 17 / 25 : ℝ) ∈ Set.Icc 0 2⁻¹) (by norm_num [qS1])
  have haMin_le_quarter : bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C ≤ 1 / 4 := by
    rw [bernClassAlphaMin_def]; dsimp only
    rw [hm_val]
    simp only [hm_lt.ne', ↓reduceIte]
    refine max_le (by norm_num) ?_
    have hsub : 0 < Real.binEntropy (17 / 25 : ℝ) - Real.binEntropy (qS1 : ℝ) := sub_pos.2 hm_lt
    rw [div_le_iff₀ hsub]
    change (Real.binEntropy (17 / 25 : ℝ) - C) ≤
      (1 / 4 : ℝ) * (Real.binEntropy (17 / 25 : ℝ) - Real.binEntropy (1 / 5 : ℝ))
    rw [hH1725, hH15]
    dsimp only [C]
    linarith
  obtain ⟨hd_eq, hpos_cond⟩ := bernClassPosOptD_eq_alphaPosMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hS1_lt_C.le
    (haMin_le_quarter.trans (by rw [haPos]; norm_num))
  obtain ⟨he_eq, hneg_cond⟩ := bernClassNegOptE_eq_alphaNegMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hS1_lt_C.le
    (haMin_le_quarter.trans (by rw [haNeg]))
  have hicond_eq : iMECBRCCondU (bernPMF qX) (bernPMF qY) Kchan R C =
      max (Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 3))
        (Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (-(1 / 4))) := by
    rw [iMECBRCCondU_bernPMF_eq_exactClosedForm qX qY qS1 (by norm_num) (by norm_num),
      bernMECBRCExactClosedForm_of_pos_neg hpos_cond hneg_cond, hd_eq, he_eq, haPos, haNeg]
  have hval_lt : bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R <
      Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (-(1 / 4)) := by
    rw [bernMECBRPosClosedForm_def, hap]
    simp only [bernF_def, qX, qY]
    have h1 : (1 / 5 : ℝ) - 1 / 5 * (1 / 3) = 2 / 15 := by norm_num
    have h2 : (1 / 5 : ℝ) + (1 - 1 / 5) * (1 / 3) = 7 / 15 := by norm_num
    have h3 : (1 / 5 : ℝ) - 1 / 5 * -(1 / 4) = 1 / 4 := by norm_num
    have h4 : (1 / 5 : ℝ) + (1 - 1 / 5) * -(1 / 4) = 0 := by norm_num
    rw [h1, h2, h3, h4, Real.binEntropy_zero, hH215, hH715, hH14]
    linarith
  have hsep : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C <
      iMECBRCCondU (bernPMF qX) (bernPMF qY) Kchan R C := by
    rw [hi_eq, hicond_eq]
    exact hval_lt.trans_le (le_max_right _ _)
  exact ⟨hS1_lt_C, hC_lt_m, hi_pos, hsep⟩

/-- Overlapping Branch 1 / Branch 2 guards in Eq. `\eqref{eq:MEC_B_R_C}`: at
$(q_X, q_Y, q_{S_1}) = (1/5, 3/10, 1/100)$ ($0 < q_X, q_Y, q_{S_1} \le 1/2$),
$R = \frac{1}{20} H_b(1/5)$, and $C = \frac{1}{2}(H(S \mid Y)_{d=-1/20} + H_b(m))$, the
parameter tuple satisfies BOTH Branch 1 and Branch 2 guards strictly and stays strictly feasible
for `iMECBRC`, yet Branch 1's formula strictly underestimates BOTH `iMECBRCBernoulli4` and
`iMECBRC`. -/
theorem eq_MEC_B_R_C_branch1_suboptimal_counterexample :
    let qX : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
    let m := bernClassificationM (qX : ℝ) (qS1 : ℝ)
    let R := (1 / 20 : ℝ) * Real.binEntropy (qX : ℝ)
    let C := (bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (-(1 / 20)) + Real.binEntropy m) / 2
    let branch1Val := Real.binEntropy (qY : ℝ) -
      (1 - (qX : ℝ)) * Real.binEntropy ((qY : ℝ) - (qX : ℝ) * (R / Real.binEntropy (qX : ℝ))) -
      (qX : ℝ) * Real.binEntropy ((qY : ℝ) + (1 - (qX : ℝ)) * (R / Real.binEntropy (qX : ℝ)))
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    (R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) +
        Real.binEntropy m < C ∧
      C < Real.binEntropy m ∧
      R ≤ Real.binEntropy (qX : ℝ) *
        min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) ∧
      R ≤ Real.binEntropy (qX : ℝ) *
        min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ))) ∧
    branch1Val < iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C ∧
    branch1Val < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C := by
  intro qX qY qS1 m R C branch1Val Kchan
  have hm_val : m = 397 / 500 := by
    simp only [m, bernClassificationM_def, qX, qS1]; norm_num
  have hHSY_lt_m : bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (-(1 / 20)) <
      Real.binEntropy m := by
    rw [bernCondEntropySY_def]
    dsimp only
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte]
    have ha1 : m + (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 20) / (qY : ℝ) =
        6151 / 7500 := by rw [hm_val]; norm_num [qX, qY, qS1]
    have ha2 : m - (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 20) /
        (1 - (qY : ℝ)) = 1957 / 2500 := by rw [hm_val]; norm_num [qX, qY, qS1]
    rw [ha1, ha2]
    have hjen := Real.strictConcave_binEntropy.2
      (by norm_num : (6151 / 7500 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (1957 / 2500 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num) (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (0 : ℝ) < 1 - 3 / 10)
      (by norm_num)
    have hcomb : (3 / 10 : ℝ) • (6151 / 7500 : ℝ) + (1 - 3 / 10 : ℝ) • (1957 / 2500 : ℝ) = m := by
      rw [hm_val]; simp only [smul_eq_mul]; norm_num
    rw [hcomb] at hjen
    simpa [smul_eq_mul, qY] using hjen
  have hm_ge : Real.binEntropy (qS1 : ℝ) ≤ Real.binEntropy m :=
    bernEntropy_m_ge_binEntropy_qS1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm_ne : Real.binEntropy m ≠ Real.binEntropy (qS1 : ℝ) := by
    dsimp only [m]
    intro h
    rw [bernEntropy_m_eq_binEntropy_qS1_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      at h
    norm_num [qX, qS1] at h
  have hHb_pos : 0 < Real.binEntropy (qX : ℝ) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hR_nonneg : 0 ≤ R := mul_nonneg (by norm_num) hHb_pos.le
  have hdiv : R / Real.binEntropy (qX : ℝ) = 1 / 20 := by
    simp only [R]; field_simp [hHb_pos.ne']
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog3_gt := Real.log_three_gt_d9
  have hlog5_gt := Real.log_five_gt_d9
  have hlog5_lt := Real.log_five_lt_d9
  have hH15 : Real.binEntropy (1 / 5 : ℝ) = Real.log 5 - (8 / 5) * Real.log 2 := by
    rw [show (1 / 5 : ℝ) = 1 / (1 + 4) by norm_num, binEntropy_div_eq (by norm_num) (by norm_num),
      show (1 + 4 : ℝ) = 5 by norm_num, Real.log_one, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hH16 : Real.binEntropy (1 / 6 : ℝ) = Real.log 2 + Real.log 3 - (5 / 6) * Real.log 5 := by
    rw [show (1 / 6 : ℝ) = 1 / (1 + 5) by norm_num, binEntropy_div_eq (by norm_num) (by norm_num),
      show (1 + 5 : ℝ) = 6 by norm_num, Real.log_one, show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hHSY_lower :
      (3 / 10 : ℝ) * Real.binEntropy (1 / 6) + (7 / 10 : ℝ) * Real.binEntropy (1 / 5) <
      bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (-(1 / 20)) := by
    rw [bernCondEntropySY_def]
    dsimp only
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte]
    have ha1 : m + (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 20) / (qY : ℝ) =
        1 - 1349 / 7500 := by rw [hm_val]; norm_num [qX, qY, qS1]
    have ha2 : m - (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 20) /
        (1 - (qY : ℝ)) = 1 - 543 / 2500 := by rw [hm_val]; norm_num [qX, qY, qS1]
    rw [ha1, ha2, Real.binEntropy_one_sub, Real.binEntropy_one_sub]
    have hlt1 : Real.binEntropy (1 / 6 : ℝ) < Real.binEntropy (1349 / 7500) :=
      Real.binEntropy_strictMonoOn (by norm_num : (1 / 6 : ℝ) ∈ Set.Icc 0 2⁻¹)
        (by norm_num : (1349 / 7500 : ℝ) ∈ Set.Icc 0 2⁻¹) (by norm_num)
    have hlt2 : Real.binEntropy (1 / 5 : ℝ) < Real.binEntropy (543 / 2500) :=
      Real.binEntropy_strictMonoOn (by norm_num : (1 / 5 : ℝ) ∈ Set.Icc 0 2⁻¹)
        (by norm_num : (543 / 2500 : ℝ) ∈ Set.Icc 0 2⁻¹) (by norm_num)
    dsimp only [qY]; linarith
  have hm_upper : Real.binEntropy m ≤ (59 / 50 : ℝ) * Real.binEntropy (1 / 5) -
      (9 / 50 : ℝ) * Real.binEntropy (1 / 6) := by
    have hc := Real.strictConcave_binEntropy.concaveOn.2
      (by norm_num : (1 / 6 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (103 / 500 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 9 / 59) (by norm_num : (0 : ℝ) ≤ 50 / 59) (by norm_num)
    have hcomb : (9 / 59 : ℝ) • (1 / 6 : ℝ) + (50 / 59 : ℝ) • (103 / 500 : ℝ) = 1 / 5 := by
      simp only [smul_eq_mul]; norm_num
    rw [hcomb] at hc
    simp only [smul_eq_mul] at hc
    have heq : Real.binEntropy m = Real.binEntropy (103 / 500) := by
      rw [← Real.binEntropy_one_sub (103 / 500 : ℝ), hm_val]; norm_num
    rw [heq]; linarith
  have hS1_upper : Real.binEntropy (qS1 : ℝ) ≤ 3 / 50 := by
    change Real.binEntropy (1 / 100 : ℝ) ≤ 3 / 50
    rw [show (1 / 100 : ℝ) = 1 / (1 + 99) by norm_num,
      binEntropy_div_eq (by norm_num) (by norm_num), show (1 + 99 : ℝ) = 100 by norm_num,
      Real.log_one]
    have hlog99 : Real.log 100 - (1 / 99 : ℝ) ≤ Real.log 99 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      linarith
    have hlog100 : Real.log 100 < 231 / 50 := by
      rw [show (100 : ℝ) = (2 * 2) * (5 * 5) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith
  have hthresh : (19 / 20 : ℝ) * Real.binEntropy m + (1 / 20 : ℝ) * Real.binEntropy (qS1 : ℝ) <
      C := by
    dsimp only [C]
    have hstep : 9 * Real.binEntropy m + Real.binEntropy (qS1 : ℝ) <
        10 * bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (-(1 / 20)) := by
      have hnum : 181 * Real.binEntropy (1 / 5 : ℝ) + 3 < 231 * Real.binEntropy (1 / 6 : ℝ) := by
        rw [hH15, hH16]; linarith
      linarith
    linarith
  have hguard : R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) +
        Real.binEntropy m < C ∧
      C < Real.binEntropy m ∧
      R ≤ Real.binEntropy (qX : ℝ) *
        min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) ∧
      R ≤ Real.binEntropy (qX : ℝ) *
        min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) := by
    have hterm : R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) =
        (1 / 20 : ℝ) * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) := by
      simp only [R]; field_simp [hHb_pos.ne']
    have hmin1 : min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) = 7 / 8 := by
      norm_num [qX, qY]
    have hmin2 : min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) = 3 / 8 := by
      norm_num [qX, qY]
    rw [hterm, hmin1, hmin2]
    refine ⟨by linarith, by dsimp only [C]; linarith, ?_, ?_⟩
    · simp only [R]; nlinarith [hHb_pos.le]
    · simp only [R]; nlinarith [hHb_pos.le]
  have haMin_le : bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C ≤ 1 / 20 := by
    rw [bernClassAlphaMin_def]; dsimp only
    change (if Real.binEntropy m = Real.binEntropy (qS1 : ℝ) then 0 else _) ≤ _
    simp only [hm_ne, ↓reduceIte]
    refine max_le (by norm_num) ?_
    have hsub : 0 < Real.binEntropy m - Real.binEntropy (qS1 : ℝ) :=
      sub_pos.2 (lt_of_le_of_ne hm_ge (Ne.symm hm_ne))
    rw [div_le_iff₀ hsub]
    linarith
  have haPos_val : bernClassAlphaPosMax (qX : ℝ) (qY : ℝ) R = 1 / 20 := by
    rw [bernClassAlphaPosMax_def, hdiv]; norm_num [qX, qY]
  have haNeg_val : bernClassAlphaNegMax (qX : ℝ) (qY : ℝ) R = 1 / 20 := by
    rw [bernClassAlphaNegMax_def, hdiv]; norm_num [qX, qY]
  have hC_ge : Real.binEntropy (qS1 : ℝ) ≤ C := by linarith [hguard.1, hm_ge]
  obtain ⟨hd_eq, hpos_ok⟩ := bernClassPosOptD_eq_alphaPosMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hC_ge (haMin_le.trans (by rw [haPos_val]))
  obtain ⟨he_eq, hneg_ok⟩ := bernClassNegOptE_eq_alphaNegMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hC_ge (haMin_le.trans (by rw [haNeg_val]))
  have hap : bernAlphaPos (qX : ℝ) (qY : ℝ) R = 1 / 20 := by
    rw [bernAlphaPos_def, hdiv]; norm_num [qX, qY]
  have han : bernAlphaNeg (qX : ℝ) (qY : ℝ) R = 1 / 20 := by
    rw [bernAlphaNeg_def, hdiv]; norm_num [qX, qY]
  have hi4_eq : iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C =
      iMECBRBernoulli4 (qX : ℝ) (qY : ℝ) R := by
    rw [iMECBRCBernoulli4_eq_exactClosedForm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      iMECBRBernoulli4_eq_max (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR_nonneg,
      bernMECBRCExactClosedForm_of_pos_neg hpos_ok hneg_ok,
      bernMECBRPosClosedForm_def, bernMECBRNegClosedForm_def,
      hd_eq, he_eq, haPos_val, haNeg_val, hap, han]
  have hbranch1_eq : branch1Val = bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R := by
    simp only [branch1Val, bernMECBRPosClosedForm_def, bernF_def, hap, hdiv]
    ring
  have hsubopt := bernoulli_pos_branch_suboptimal_counterexample
  change bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R <
      iMECBRBernoulli4 (qX : ℝ) (qY : ℝ) R at hsubopt
  have hneg_uncond : bernMECBRCUncondNegFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
    refine ⟨hR_nonneg, ?_⟩
    rw [han]
    dsimp only [C]
    linarith [hHSY_lt_m]
  have hi_ge_neg : bernMECBRNegClosedForm (qX : ℝ) (qY : ℝ) R ≤
      iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C := by
    rw [iMECBRC_bernPMF_eq_exactClosedForm qX qY qS1 (by norm_num) (by norm_num)]
    by_cases hpos_u : bernMECBRCUncondPosFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C
    · rw [bernMECBRCUncondClosedForm_of_pos_neg hpos_u hneg_uncond]
      exact le_max_right _ _
    · rw [bernMECBRCUncondClosedForm_of_neg_only hpos_u hneg_uncond]
  have hpos_lt_neg : bernMECBRPosClosedForm (qX : ℝ) (qY : ℝ) R <
      bernMECBRNegClosedForm (qX : ℝ) (qY : ℝ) R := by
    rw [iMECBRBernoulli4_eq_max (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hR_nonneg] at hsubopt
    exact lt_of_not_ge fun hge ↦ lt_irrefl _ (max_eq_left hge ▸ hsubopt)
  refine ⟨hguard, ?_, ?_⟩
  · rw [hi4_eq, hbranch1_eq]; exact hsubopt
  · rw [hbranch1_eq]; exact hpos_lt_neg.trans_le hi_ge_neg

/-- Unsatisfiability of the branch-5 guard $H_b(q_S) < C < H_b(m)$ in Eq. `\eqref{eq:MEC_B_R_C}`:
since $q_S = 1 - m$, symmetry of binary entropy gives $H_b(q_S) = H_b(m)$ identically. -/
theorem eq_MEC_B_R_C_branch5_guard_empty (qX qS1 C : ℝ) :
    ¬(Real.binEntropy (bscMarginalProb qX qS1) < C ∧
      C < Real.binEntropy (bernClassificationM qX qS1)) := by
  rw [bscMarginalProb_eq_one_sub_m, Real.binEntropy_one_sub]
  rintro ⟨h1, h2⟩
  linarith

/-- Sign-reversal error in the printed Branch 3 and Branch 4 guards of Eq. `\eqref{eq:MEC_B_R_C}`
and Appendix C (`C ≤ R * (H_b(q_{S_1}) - H_b(m)) / H_b(q_X) + H_b(m)`): dividing
$H_b(q_X) a_{\min}(C) < R$ by $H_b(q_{S_1}) - H_b(m) < 0$ reverses the inequality direction. At
$(q_X, q_Y, q_{S_1}) = (1/2, 1/4, 1/4)$, $R = \frac{1}{8} H_b(1/2)$, and
$C = \frac{3}{4} H_b(1/2) + \frac{1}{4} H_b(1/4)$, every printed strict guard of Branches 3 and 4
holds, yet both `BernMECBRC4Feasible` and `MECBRCFeasible` are empty (`iMECBRCBernoulli4 = 0`,
`iMECBRC = 0`), while `0 < branch3Val` and `branch4Val = branch3Val`. -/
theorem eq_MEC_B_R_C_branch3_printed_guard_infeasible :
    let qX : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let m := bernClassificationM (qX : ℝ) (qS1 : ℝ)
    let R := (1 / 8 : ℝ) * Real.binEntropy (qX : ℝ)
    let C := (3 / 4 : ℝ) * Real.binEntropy m + (1 / 4 : ℝ) * Real.binEntropy (qS1 : ℝ)
    let d3 := (C - Real.binEntropy m) / (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m)
    let branch3Val := Real.binEntropy (qY : ℝ) -
      (1 - (qX : ℝ)) * Real.binEntropy ((qY : ℝ) - (qX : ℝ) * d3) -
      (qX : ℝ) * Real.binEntropy ((qY : ℝ) + (1 - (qX : ℝ)) * d3)
    let branch4Val := Real.binEntropy (qY : ℝ) -
      (1 - (qX : ℝ)) * Real.binEntropy ((qY : ℝ) + (qX : ℝ) * d3) -
      (qX : ℝ) * Real.binEntropy ((qY : ℝ) - (1 - (qX : ℝ)) * d3)
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    (Real.binEntropy (qS1 : ℝ) < C ∧
      C < R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) +
        Real.binEntropy m ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) < C ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) < C) ∧
    (¬∃ p : Fin 4 → ℝ, BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p) ∧
    (¬∃ (U Z : Type) (_ : Fintype U) (_ : Fintype Z) (pUXZY : PMF (U × Bool × Z × Bool)),
      MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan R C pUXZY) ∧
    iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C = 0 ∧
    iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C = 0 ∧
    0 < branch3Val ∧
    branch4Val = branch3Val := by
  intro qX qY qS1 m R C d3 branch3Val branch4Val Kchan
  have hm_val : m = 1 / 2 := by simp only [m, bernClassificationM_def, qX, qS1]; norm_num
  have hH_lt : Real.binEntropy (qS1 : ℝ) < Real.binEntropy m := by
    rw [hm_val, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact Real.binEntropy_lt_log_two.2 (by norm_num [qS1])
  have hH_pos : 0 < Real.binEntropy (qX : ℝ) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hd3_val : d3 = 1 / 4 := by
    simp only [d3, C]
    have hsub : Real.binEntropy (qS1 : ℝ) - Real.binEntropy m ≠ 0 := sub_ne_zero.2 hH_lt.ne
    field_simp [hsub]; ring
  have hguard : Real.binEntropy (qS1 : ℝ) < C ∧
      C < R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) +
        Real.binEntropy m ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) < C ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) < C := by
    have hmin1 : min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) = 1 / 2 := by
      norm_num [qX, qY]
    have hmin2 : min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) = 1 / 2 := by
      norm_num [qX, qY]
    have hR_term : R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) /
        Real.binEntropy (qX : ℝ) =
        (1 / 8 : ℝ) * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) := by
      simp only [R]; field_simp [hH_pos.ne']
    rw [hmin1, hmin2, hR_term]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [C] <;> linarith
  have hinfeas : ¬∃ p : Fin 4 → ℝ, BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p := by
    rintro ⟨p, hR, _, hclass, hsum, _⟩
    have ha_le : p 0 + p 1 ≤ 1 / 8 := by
      have h1 : Real.binEntropy (qX : ℝ) * (p 0 + p 1) ≤ Real.binEntropy (qX : ℝ) * (1 / 8) := by
        simpa [R, mul_comm] using hR
      exact le_of_mul_le_mul_left h1 hH_pos
    have hp23 : p 2 + p 3 = 1 - (p 0 + p 1) := by linarith
    have ha_ge : (1 / 4 : ℝ) ≤ p 0 + p 1 := by
      have hcl : (p 0 + p 1) * Real.binEntropy (qS1 : ℝ) +
          (1 - (p 0 + p 1)) * Real.binEntropy m ≤
          (1 / 4 : ℝ) * Real.binEntropy (qS1 : ℝ) + (3 / 4 : ℝ) * Real.binEntropy m := by
        simpa [C, hp23, add_comm] using hclass
      have hsub : 0 < Real.binEntropy m - Real.binEntropy (qS1 : ℝ) := sub_pos.2 hH_lt
      nlinarith
    linarith
  have hinfeas_uncond : ¬∃ (U Z : Type) (_ : Fintype U) (_ : Fintype Z)
      (pUXZY : PMF (U × Bool × Z × Bool)),
      MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan R C pUXZY := by
    rintro ⟨U, Z, hU, hZ, pUXZY, hfeas⟩
    obtain ⟨p, hp4, hclass, _, _⟩ :=
      @bern_mecbr_reduce_to_four U Z hU hZ qX qY qS1 R pUXZY hfeas.1
    have hcondU := (mecbrcFeasible_imp_condU hfeas).2
    exact hinfeas ⟨p, hp4.1, hp4.2.1, hclass.trans hcondU, hp4.2.2.1, hp4.2.2.2⟩
  have hi_zero : iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C = 0 := by
    rw [iMECBRCBernoulli4_def]
    have hemp : {v : ℝ | ∃ p : Fin 4 → ℝ,
        BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p ∧
        v = bernMECBR4Obj (qX : ℝ) (qY : ℝ) p} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hp _
      exact hinfeas ⟨p, hp⟩
    rw [hemp, Real.sSup_empty]
  have hi_uncond_zero : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C = 0 := by
    rw [iMECBRC_def]
    have hemp : {v : ℝ | ∃ (U : Type) (_ : Fintype U) (Z : Type) (_ : Fintype Z)
        (pUXZY : PMF (U × Bool × Z × Bool)),
        MECBRCFeasible (bernPMF qX) (bernPMF qY) Kchan R C pUXZY ∧
        v = pmfMutualInfo (pUXZY.map (fun t ↦ (t.2.1, t.2.2.2)))} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U _ Z _ pUXZY hfeas _
      exact hinfeas_uncond ⟨U, Z, inferInstance, inferInstance, pUXZY, hfeas⟩
    rw [hemp, Real.sSup_empty]
  have hbranch3_pos : 0 < branch3Val := by
    simp only [branch3Val, hd3_val, qX, qY]
    have h1 : (1 / 4 : ℝ) - 1 / 2 * (1 / 4) = 1 / 8 := by norm_num
    have h2 : (1 / 4 : ℝ) + (1 - 1 / 2) * (1 / 4) = 3 / 8 := by norm_num
    rw [h1, h2]
    have hsc := Real.strictConcave_binEntropy
    have hjen := hsc.2
      (by norm_num : (1 / 8 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (3 / 8 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hc : (1 / 2 : ℝ) • (1 / 8 : ℝ) + (1 / 2 : ℝ) • (3 / 8 : ℝ) = 1 / 4 := by
      simp only [smul_eq_mul]; norm_num
    rw [hc] at hjen
    simp only [smul_eq_mul] at hjen
    linarith
  have hbranch4_eq : branch4Val = branch3Val := by
    simp only [branch4Val, branch3Val, qX, qY]; ring_nf
  exact ⟨hguard, hinfeas, hinfeas_uncond, hi_zero, hi_uncond_zero, hbranch3_pos, hbranch4_eq⟩

/-- Suboptimality of Branches 3 and 4 of Eq. `\eqref{eq:MEC_B_R_C}` even after repairing the sign
error in the rate-inactivity inequality ($H_b(q_X) a_{\min}(C) < R$): for
$(q_X, q_Y, q_{S_1}) = (1/2, 1/4, 1/4)$, $R = \frac{1}{2} H_b(1/2)$, and
$C = \frac{3}{4} H_b(1/2) + \frac{1}{4} H_b(1/4)$, the parameter tuple lies strictly inside the
sign-corrected Case 2 inequalities, yet evaluating $H_b(q_Y) - F(\pm a_{\min}(C))$ at
$a_{\min}(C) = 1/4$ strictly underestimates both `iMECBRCBernoulli4` and `iMECBRC` (attained at
$d = \pm 1/2$). -/
theorem eq_MEC_B_R_C_branch3_suboptimal_counterexample :
    let qX : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let m := bernClassificationM (qX : ℝ) (qS1 : ℝ)
    let R := 2⁻¹ * Real.binEntropy (qX : ℝ)
    let C := (3 / 4 : ℝ) * Real.binEntropy m + (1 / 4 : ℝ) * Real.binEntropy (qS1 : ℝ)
    let d3 := (C - Real.binEntropy m) / (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m)
    let branch3Val := Real.binEntropy (qY : ℝ) -
      (1 - (qX : ℝ)) * Real.binEntropy ((qY : ℝ) - (qX : ℝ) * d3) -
      (qX : ℝ) * Real.binEntropy ((qY : ℝ) + (1 - (qX : ℝ)) * d3)
    let branch4Val := Real.binEntropy (qY : ℝ) -
      (1 - (qX : ℝ)) * Real.binEntropy ((qY : ℝ) + (qX : ℝ) * d3) -
      (qX : ℝ) * Real.binEntropy ((qY : ℝ) - (1 - (qX : ℝ)) * d3)
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    (Real.binEntropy (qS1 : ℝ) < C ∧
      R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) +
        Real.binEntropy m < C ∧
      C < Real.binEntropy m ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) < C ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) < C) ∧
    branch3Val < iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C ∧
    branch4Val < iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C ∧
    branch3Val < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C ∧
    branch4Val < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C := by
  intro qX qY qS1 m R C d3 branch3Val branch4Val Kchan
  have hm_val : m = 1 / 2 := by simp only [m, bernClassificationM_def, qX, qS1]; norm_num
  have hH_lt : Real.binEntropy (qS1 : ℝ) < Real.binEntropy m := by
    rw [hm_val, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact Real.binEntropy_lt_log_two.2 (by norm_num [qS1])
  have hH_pos : 0 < Real.binEntropy (qX : ℝ) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hd3_val : d3 = 1 / 4 := by
    simp only [d3, C]
    have hsub : Real.binEntropy (qS1 : ℝ) - Real.binEntropy m ≠ 0 := sub_ne_zero.2 hH_lt.ne
    field_simp [hsub]; ring
  have hguard : Real.binEntropy (qS1 : ℝ) < C ∧
      R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) / Real.binEntropy (qX : ℝ) +
        Real.binEntropy m < C ∧
      C < Real.binEntropy m ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) < C ∧
      Real.binEntropy m - (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) *
        min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) < C := by
    have hmin1 : min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ))) = 1 / 2 := by
      norm_num [qX, qY]
    have hmin2 : min ((qY : ℝ) / (1 - (qX : ℝ))) ((1 - (qY : ℝ)) / (qX : ℝ)) = 1 / 2 := by
      norm_num [qX, qY]
    have hR_term : R * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) /
        Real.binEntropy (qX : ℝ) =
        2⁻¹ * (Real.binEntropy (qS1 : ℝ) - Real.binEntropy m) := by
      simp only [R]; field_simp [hH_pos.ne']
    rw [hmin1, hmin2, hR_term]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [C] <;> linarith
  have haMin_val : bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C = 1 / 4 := by
    rw [bernClassAlphaMin_def]; dsimp only
    change (if Real.binEntropy m = Real.binEntropy (qS1 : ℝ) then 0 else _) = _
    have hne : Real.binEntropy m ≠ Real.binEntropy (qS1 : ℝ) := hH_lt.ne'
    simp only [hne, ↓reduceIte]
    have heq : (Real.binEntropy m - C) /
        (Real.binEntropy m - Real.binEntropy (qS1 : ℝ)) = 1 / 4 := by
      simp only [C]
      have hsub : Real.binEntropy m - Real.binEntropy (qS1 : ℝ) ≠ 0 := sub_ne_zero.2 hH_lt.ne'
      field_simp [hsub]; ring
    rw [heq]; norm_num
  have hRdiv : R / Real.binEntropy (qX : ℝ) = 1 / 2 := by
    simp only [R]; field_simp [hH_pos.ne']
  have haPos_val : bernClassAlphaPosMax (qX : ℝ) (qY : ℝ) R = 1 / 2 := by
    rw [bernClassAlphaPosMax_def, hRdiv]; norm_num [qX, qY]
  have haNeg_val : bernClassAlphaNegMax (qX : ℝ) (qY : ℝ) R = 1 / 2 := by
    rw [bernClassAlphaNegMax_def, hRdiv]; norm_num [qX, qY]
  obtain ⟨hd_eq, hpos_ok⟩ := bernClassPosOptD_eq_alphaPosMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hguard.1.le (by rw [haMin_val, haPos_val]; norm_num)
  obtain ⟨he_eq, hneg_ok⟩ := bernClassNegOptE_eq_alphaNegMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hguard.1.le (by rw [haMin_val, haNeg_val]; norm_num)
  have hi_eq : iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C =
      Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
    rw [iMECBRCBernoulli4_eq_exactClosedForm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      bernMECBRCExactClosedForm_of_pos_neg hpos_ok hneg_ok,
      hd_eq, he_eq, haPos_val, haNeg_val]
    have hF_symm : bernF (qX : ℝ) (qY : ℝ) (-(1 / 2)) = bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
      simp only [bernF_def, qX, qY]; ring_nf
    rw [hF_symm, max_self]
  have hstrict_val : branch3Val <
      Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
    simp only [branch3Val, bernF_def, hd3_val, qX, qY]
    have h1 : (1 / 4 : ℝ) - 1 / 2 * (1 / 4) = 1 / 8 := by norm_num
    have h2 : (1 / 4 : ℝ) + (1 - 1 / 2) * (1 / 4) = 3 / 8 := by norm_num
    have h3 : (1 / 4 : ℝ) - 1 / 2 * (1 / 2) = 0 := by norm_num
    have h4 : (1 / 4 : ℝ) + (1 - 1 / 2) * (1 / 2) = 1 / 2 := by norm_num
    rw [h1, h2, h3, h4, Real.binEntropy_zero]
    have hsc := Real.strictConcave_binEntropy
    have hjenA := hsc.2
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hcA : (3 / 4 : ℝ) • (0 : ℝ) + (1 / 4 : ℝ) • (1 / 2 : ℝ) = 1 / 8 := by
      simp only [smul_eq_mul]; norm_num
    rw [hcA, Real.binEntropy_zero] at hjenA
    have hjenB := hsc.2
      (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    have hcB : (1 / 4 : ℝ) • (0 : ℝ) + (3 / 4 : ℝ) • (1 / 2 : ℝ) = 3 / 8 := by
      simp only [smul_eq_mul]; norm_num
    rw [hcB, Real.binEntropy_zero] at hjenB
    simp only [smul_eq_mul] at hjenA hjenB
    linarith
  have hap : bernAlphaPos (qX : ℝ) (qY : ℝ) R = 1 / 2 := by
    rw [bernAlphaPos_def, hRdiv]; norm_num [qX, qY]
  have han : bernAlphaNeg (qX : ℝ) (qY : ℝ) R = 1 / 2 := by
    rw [bernAlphaNeg_def, hRdiv]; norm_num [qX, qY]
  have hHSY_half : bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (1 / 2) ≤ C := by
    rw [bernCondEntropySY_def]; dsimp only
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte]
    have ha1 : m + (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (1 / 2) / (qY : ℝ) =
        1 / 4 := by rw [hm_val]; norm_num [qX, qY, qS1]
    have ha2 : m - (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (1 / 2) / (1 - (qY : ℝ)) =
        7 / 12 := by rw [hm_val]; norm_num [qX, qY, qS1]
    rw [ha1, ha2]
    have h712 : Real.binEntropy (7 / 12 : ℝ) < Real.binEntropy m := by
      rw [hm_val, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
      exact Real.binEntropy_lt_log_two.2 (by norm_num)
    dsimp only [qY, C, qS1]
    linarith
  have hpos_uncond : bernMECBRCUncondPosFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C :=
    ⟨mul_nonneg (by norm_num) hH_pos.le, hap ▸ hHSY_half⟩
  have hneg_uncond : bernMECBRCUncondNegFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
    refine ⟨mul_nonneg (by norm_num) hH_pos.le, ?_⟩
    rw [han]
    have hsy_symm : bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (-(1 / 2)) =
        bernCondEntropySY (qX : ℝ) (qY : ℝ) (qS1 : ℝ) (1 / 2) := by
      rw [bernCondEntropySY_def, bernCondEntropySY_def]; dsimp only
      have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
      have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
      simp only [hq0, hq1, ↓reduceIte]
      have ha1 : m + (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 2) / (qY : ℝ) =
          1 - 1 / 4 := by rw [hm_val]; norm_num [qX, qY, qS1]
      have ha2 : m - (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(1 / 2) /
          (1 - (qY : ℝ)) = 1 - 7 / 12 := by rw [hm_val]; norm_num [qX, qY, qS1]
      have hb1 : m + (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (1 / 2) / (qY : ℝ) =
          1 / 4 := by rw [hm_val]; norm_num [qX, qY, qS1]
      have hb2 : m - (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (1 / 2) /
          (1 - (qY : ℝ)) = 7 / 12 := by rw [hm_val]; norm_num [qX, qY, qS1]
      rw [ha1, ha2, hb1, hb2, Real.binEntropy_one_sub, Real.binEntropy_one_sub]
    rw [hsy_symm]
    exact hHSY_half
  have hi_uncond_eq : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C =
      Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
    rw [iMECBRC_bernPMF_eq_exactClosedForm qX qY qS1 (by norm_num) (by norm_num),
      bernMECBRCUncondClosedForm_of_pos_neg hpos_uncond hneg_uncond,
      bernMECBRPosClosedForm_def, bernMECBRNegClosedForm_def, hap, han]
    have hF_symm : bernF (qX : ℝ) (qY : ℝ) (-(1 / 2)) = bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
      simp only [bernF_def, qX, qY]; ring_nf
    rw [hF_symm, max_self]
  have hbranch4_eq : branch4Val = branch3Val := by
    simp only [branch4Val, branch3Val, qX, qY]; ring_nf
  have hstrict3 : branch3Val < iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C :=
    hi_eq ▸ hstrict_val
  have hstrict3_uncond : branch3Val < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C :=
    hi_uncond_eq ▸ hstrict_val
  exact ⟨hguard, hstrict3, hbranch4_eq ▸ hstrict3, hstrict3_uncond, hbranch4_eq ▸ hstrict3_uncond⟩

/-- Missing leading $H_b(q_Y)$ term and inverted signs in Appendix C Part II Case 4: at
$(q_X, q_Y, q_{S_1}) = (1/2, 1/2, 1/4)$, $R = 1 > H_b(1/2)$, and $C = 1 > H_b(m)$, the printed
Part II Case 4 expression evaluates to $H(Y \mid X) = 0$, whereas both `iMECBRCBernoulli4` and
`iMECBRC` equal $\log 2$. -/
theorem appendix_c_part2_case4_missing_Hb_qY_counterexample :
    let qX : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let m := bernClassificationM (qX : ℝ) (qS1 : ℝ)
    let R : ℝ := 1
    let C : ℝ := 1
    let part2Case4Printed :=
      (1 - (qX : ℝ)) * Real.binEntropy (((qY : ℝ) - min (qX : ℝ) (qY : ℝ)) / (1 - (qX : ℝ))) +
      (qX : ℝ) * Real.binEntropy (min (qX : ℝ) (qY : ℝ) / (qX : ℝ))
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    Real.binEntropy m < C ∧ Real.binEntropy (qX : ℝ) < R ∧
    part2Case4Printed = 0 ∧
    iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C = Real.log 2 ∧
    iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C = Real.log 2 ∧
    part2Case4Printed < iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C ∧
    part2Case4Printed < iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C := by
  intro qX qY qS1 m R C part2Case4Printed Kchan
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have hm_val : m = 1 / 2 := by simp only [m, bernClassificationM_def, qX, qS1]; norm_num
  have hC : Real.binEntropy m < C := by
    rw [hm_val, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]; exact hlog2
  have hR : Real.binEntropy (qX : ℝ) < R := by
    change Real.binEntropy (1 / 2) < 1
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact hlog2
  have hprinted : part2Case4Printed = 0 := by
    simp only [part2Case4Printed, qX, qY]
    norm_num [Real.binEntropy_zero, Real.binEntropy_one]
  have haMin_val : bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C = 0 := by
    rw [bernClassAlphaMin_def]; dsimp only
    have hm_lt : Real.binEntropy (qS1 : ℝ) < Real.binEntropy m := by
      rw [hm_val, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
      exact Real.binEntropy_lt_log_two.2 (by norm_num [qS1])
    have hH_ne : Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) ≠
        Real.binEntropy (qS1 : ℝ) := hm_lt.ne'
    simp only [hH_ne, ↓reduceIte]
    have hnum : Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) - C < 0 := sub_neg.2 hC
    have hden : 0 < Real.binEntropy (bernClassificationM (qX : ℝ) (qS1 : ℝ)) -
        Real.binEntropy (qS1 : ℝ) := sub_pos.2 hm_lt
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum.le hden.le)
  have haPos_val : bernClassAlphaPosMax (qX : ℝ) (qY : ℝ) R = 1 := by
    rw [bernClassAlphaPosMax_def]
    have hdiv1 : 1 ≤ R / Real.binEntropy (qX : ℝ) := (one_le_div (Real.binEntropy_pos
      (by norm_num) (by norm_num))).2 hR.le
    have hq : (qY : ℝ) / (qX : ℝ) = 1 := by norm_num [qX, qY]
    have hq1 : (1 - (qY : ℝ)) / (1 - (qX : ℝ)) = 1 := by norm_num [qX, qY]
    rw [hq, hq1, min_self, min_eq_right hdiv1, min_self]
  have haNeg_val : bernClassAlphaNegMax (qX : ℝ) (qY : ℝ) R = 1 := by
    rw [bernClassAlphaNegMax_def]
    have hdiv1 : 1 ≤ R / Real.binEntropy (qX : ℝ) := (one_le_div (Real.binEntropy_pos
      (by norm_num) (by norm_num))).2 hR.le
    have hq : (qY : ℝ) / (1 - (qX : ℝ)) = 1 := by norm_num [qX, qY]
    have hq1 : (1 - (qY : ℝ)) / (qX : ℝ) = 1 := by norm_num [qX, qY]
    rw [hq, hq1, min_self, min_eq_right hdiv1, min_self]
  have hC_ge : Real.binEntropy (qS1 : ℝ) ≤ C :=
    (Real.binEntropy_le_log_two).trans hlog2.le
  obtain ⟨hd_eq, hpos_ok⟩ := bernClassPosOptD_eq_alphaPosMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hC_ge (by rw [haMin_val, haPos_val]; norm_num)
  obtain ⟨he_eq, hneg_ok⟩ := bernClassNegOptE_eq_alphaNegMax_of_le
    (qX := (qX : ℝ)) (qY := (qY : ℝ)) (qS1 := (qS1 : ℝ)) (R := R) (C := C)
    (by norm_num) (by norm_num) hC_ge (by rw [haMin_val, haNeg_val]; norm_num)
  have hi_eq : iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C = Real.log 2 := by
    rw [iMECBRCBernoulli4_eq_exactClosedForm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      bernMECBRCExactClosedForm_of_pos_neg hpos_ok hneg_ok,
      hd_eq, he_eq, haPos_val, haNeg_val]
    have hF1 : bernF (qX : ℝ) (qY : ℝ) 1 = 0 := by
      simp only [bernF_def, qX, qY]
      norm_num [Real.binEntropy_zero, Real.binEntropy_one]
    have hF2 : bernF (qX : ℝ) (qY : ℝ) (-1) = 0 := by
      simp only [bernF_def, qX, qY]
      norm_num [Real.binEntropy_zero, Real.binEntropy_one]
    rw [hF1, hF2, sub_zero, max_self, show (qY : ℝ) = 2⁻¹ by norm_num [qY],
      Real.binEntropy_two_inv]
  have hi_uncond_eq : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C = Real.log 2 := by
    rw [iMECBRC_bernPMF_eq_iMECBR_of_entropy_le qX qY qS1 hC.le,
      iMECBR_bernPMF_eq_posClosedForm_of_large_rate qX qY (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [qX, qY]; exact hR.le),
      bernMECBRPosClosedForm_def, bernAlphaPos_def]
    have hdiv1 : 1 ≤ R / Real.binEntropy (qX : ℝ) := (one_le_div (Real.binEntropy_pos
      (by norm_num) (by norm_num))).2 hR.le
    have hmin : min (R / Real.binEntropy (qX : ℝ))
        (min ((qY : ℝ) / (qX : ℝ)) ((1 - (qY : ℝ)) / (1 - (qX : ℝ)))) = 1 := by
      have hq : (qY : ℝ) / (qX : ℝ) = 1 := by norm_num [qX, qY]
      have hq1 : (1 - (qY : ℝ)) / (1 - (qX : ℝ)) = 1 := by norm_num [qX, qY]
      rw [hq, hq1, min_self, min_eq_right hdiv1]
    rw [hmin]
    have hF1 : bernF (qX : ℝ) (qY : ℝ) 1 = 0 := by
      simp only [bernF_def, qX, qY]
      norm_num [Real.binEntropy_zero, Real.binEntropy_one]
    rw [hF1, sub_zero, show (qY : ℝ) = 2⁻¹ by norm_num [qY], Real.binEntropy_two_inv]
  have hpos_log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hC, hR, hprinted, hi_eq, hi_uncond_eq,
    by rw [hprinted, hi_eq]; exact hpos_log2,
    by rw [hprinted, hi_uncond_eq]; exact hpos_log2⟩

/-- Missing intermediate regime in Eq. `\eqref{eq:MEC_B_R_C}` / Appendix C and boundary optimal
separation: at $(q_X, q_Y, q_{S_1}) = (3/10, 1/2, 1/10)$ ($0 < q_X, q_Y, q_{S_1} \le 1/2$),
$R = H_b(3/10)$, and $C = \frac{4}{5} H_b(1/10) + \frac{1}{5} H_b(33/50)$, we have
$a_{\min}(C) = 4/5 > 5/7 = \alpha_{\mathrm{pos},\max} = \alpha_{\mathrm{neg},\max}$. Every
feasible four-mapping vector for `BernMECBRC4Feasible` satisfies BOTH $p_0 > 0$ and $p_1 > 0$
(so neither $p_U(2) = 0$ nor $p_U(1) = 0$ is feasible) with `0 < iMECBRCBernoulli4 = iMECBRCCondU`,
whereas Definition 2's `MECBRCFeasible` ($H(S \mid Y) \le C$) is completely infeasible, giving
`iMECBRC = 0 < iMECBRCCondU`. -/
theorem eq_MEC_B_R_C_both_active_positive_counterexample :
    let qX : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let qY : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qS1 : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let R : ℝ := Real.binEntropy (qX : ℝ)
    let C : ℝ := (4 / 5 : ℝ) * Real.binEntropy (qS1 : ℝ) +
      (1 / 5 : ℝ) * Real.binEntropy (33 / 50)
    let Kchan := binarySymmetricChannel (qS1 : ℝ) qS1.2.1 qS1.2.2
    bernClassAlphaPosMax (qX : ℝ) (qY : ℝ) R < bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C ∧
    bernClassAlphaNegMax (qX : ℝ) (qY : ℝ) R < bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C ∧
    (∀ p : Fin 4 → ℝ, BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p →
      0 < p 0 ∧ 0 < p 1) ∧
    0 < iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C ∧
    iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C =
      Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 2) ∧
    iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C = 0 ∧
    iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C <
      iMECBRCCondU (bernPMF qX) (bernPMF qY) Kchan R C := by
  intro qX qY qS1 R C Kchan
  have hm_val : bernClassificationM (qX : ℝ) (qS1 : ℝ) = 33 / 50 := by
    simp only [bernClassificationM_def, qX, qS1]; norm_num
  have hm_gt : Real.binEntropy (qS1 : ℝ) < Real.binEntropy (33 / 50) := by
    rw [← Real.binEntropy_one_sub (33 / 50 : ℝ)]
    have h1 : (1 - 33 / 50 : ℝ) = 17 / 50 := by norm_num
    rw [h1]
    exact Real.binEntropy_strictMonoOn
      (by norm_num : (qS1 : ℝ) ∈ Set.Icc 0 2⁻¹)
      (by norm_num : (17 / 50 : ℝ) ∈ Set.Icc 0 2⁻¹)
      (by norm_num [qS1])
  have hHb_pos : 0 < Real.binEntropy (qX : ℝ) := Real.binEntropy_pos (by norm_num) (by norm_num)
  have hRdiv : R / Real.binEntropy (qX : ℝ) = 1 := div_self hHb_pos.ne'
  have haMin_val : bernClassAlphaMin (qX : ℝ) (qS1 : ℝ) C = 4 / 5 := by
    rw [bernClassAlphaMin_def]; dsimp only
    have hne : Real.binEntropy (33 / 50) ≠ Real.binEntropy (qS1 : ℝ) := hm_gt.ne'
    rw [hm_val]
    simp only [hne, ↓reduceIte]
    have heq : (Real.binEntropy (33 / 50) - C) /
        (Real.binEntropy (33 / 50) - Real.binEntropy (qS1 : ℝ)) = 4 / 5 := by
      simp only [C]
      have hsub : Real.binEntropy (33 / 50) - Real.binEntropy (qS1 : ℝ) ≠ 0 :=
        sub_ne_zero.2 hm_gt.ne'
      field_simp [hsub]; ring
    rw [heq]; norm_num
  have haPos_val : bernClassAlphaPosMax (qX : ℝ) (qY : ℝ) R = 5 / 7 := by
    rw [bernClassAlphaPosMax_def, hRdiv]; norm_num [qX, qY]
  have haNeg_val : bernClassAlphaNegMax (qX : ℝ) (qY : ℝ) R = 5 / 7 := by
    rw [bernClassAlphaNegMax_def, hRdiv]; norm_num [qX, qY]
  have hboth_pos : ∀ p : Fin 4 → ℝ, BernMECBRC4Feasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C p →
      0 < p 0 ∧ 0 < p 1 := by
    rintro p ⟨_, hmarg, hclass, hsum, hnonneg⟩
    have hp0 := hnonneg 0; have hp1 := hnonneg 1; have hp2 := hnonneg 2; have hp3 := hnonneg 3
    rw [hm_val] at hclass
    dsimp only [qX, qY] at hmarg
    have ha_ge : (4 / 5 : ℝ) ≤ p 0 + p 1 := by
      have h1 : (p 0 + p 1) * Real.binEntropy (qS1 : ℝ) +
          (1 - (p 0 + p 1)) * Real.binEntropy (33 / 50) ≤
          (4 / 5 : ℝ) * Real.binEntropy (qS1 : ℝ) + (1 / 5 : ℝ) * Real.binEntropy (33 / 50) := by
        have h23 : p 2 + p 3 = 1 - (p 0 + p 1) := by linarith
        simpa [C, h23] using hclass
      have hsub : 0 < Real.binEntropy (33 / 50) - Real.binEntropy (qS1 : ℝ) := sub_pos.2 hm_gt
      nlinarith
    have hlt0 : 0 < p 0 := by linarith
    have hlt1 : 0 < p 1 := by linarith
    exact ⟨hlt0, hlt1⟩
  have hi_eq : iMECBRCBernoulli4 (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C =
      Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
    rw [iMECBRCBernoulli4_eq_exactClosedForm (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]
    have hdPos_val : bernClassPosOptD (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C = 1 / 2 := by
      rw [bernClassPosOptD_def]; dsimp only
      have hlt : (qX : ℝ) < 2⁻¹ := by norm_num [qX]
      simp only [hlt, ↓reduceIte, haMin_val, haPos_val]
      norm_num [qX, qY]
    have heNeg_val : bernClassNegOptE (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C = 1 / 2 := by
      rw [bernClassNegOptE_def]; dsimp only
      have hlt : (qX : ℝ) < 2⁻¹ := by norm_num [qX]
      simp only [hlt, ↓reduceIte, haMin_val, haNeg_val]
      norm_num [qX, qY]
    have hC_ge : Real.binEntropy (qS1 : ℝ) ≤ C := by simp only [C]; linarith
    have hpos_ok : bernClassPosFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
      rw [bernClassPosFeasible_def]; dsimp only
      rw [haMin_val, hdPos_val, hRdiv]
      refine ⟨hC_ge, ?_, by norm_num, by norm_num [qX, qY], by norm_num [qX, qY]⟩
      norm_num
    have hneg_ok : bernClassNegFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
      rw [bernClassNegFeasible_def]; dsimp only
      rw [haMin_val, heNeg_val, hRdiv]
      refine ⟨hC_ge, ?_, by norm_num, by norm_num [qX, qY], by norm_num [qX, qY]⟩
      norm_num
    rw [bernMECBRCExactClosedForm_of_pos_neg hpos_ok hneg_ok, hdPos_val, heNeg_val]
    have hF_symm : bernF (qX : ℝ) (qY : ℝ) (-(1 / 2)) = bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
      simp only [bernF_def, qX, qY]
      have ha1 : (1 / 2 : ℝ) - 3 / 10 * -(1 / 2) = 1 - ((1 / 2 : ℝ) - 3 / 10 * (1 / 2)) := by
        norm_num
      have ha2 : (1 / 2 : ℝ) + (1 - 3 / 10) * -(1 / 2) =
          1 - ((1 / 2 : ℝ) + (1 - 3 / 10) * (1 / 2)) := by
        norm_num
      rw [ha1, ha2, Real.binEntropy_one_sub, Real.binEntropy_one_sub]
    rw [hF_symm, max_self]
  have hpos_obj : 0 < Real.binEntropy (qY : ℝ) - bernF (qX : ℝ) (qY : ℝ) (1 / 2) := by
    simp only [bernF_def, qX, qY]
    have h1 : (1 / 2 : ℝ) - 3 / 10 * (1 / 2) = 7 / 20 := by norm_num
    have h2 : (1 / 2 : ℝ) + (1 - 3 / 10) * (1 / 2) = 17 / 20 := by norm_num
    rw [h1, h2]
    have hsc := Real.strictConcave_binEntropy
    have hjen := hsc.2
      (by norm_num : (7 / 20 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (17 / 20 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 - 3 / 10) (by norm_num : (0 : ℝ) < 3 / 10)
      (by norm_num)
    have hc : (1 - 3 / 10 : ℝ) • (7 / 20 : ℝ) + (3 / 10 : ℝ) • (17 / 20 : ℝ) = 1 / 2 := by
      simp only [smul_eq_mul]; norm_num
    rw [hc] at hjen
    simp only [smul_eq_mul] at hjen
    linarith
  have hap : bernAlphaPos (qX : ℝ) (qY : ℝ) R = 5 / 7 := by
    rw [bernAlphaPos_def, hRdiv]; norm_num [qX, qY]
  have han : bernAlphaNeg (qX : ℝ) (qY : ℝ) R = 5 / 7 := by
    rw [bernAlphaNeg_def, hRdiv]; norm_num [qX, qY]
  have hHSY_gt_C : C < (1 / 2 : ℝ) * Real.binEntropy (1 / 10) +
      (1 / 2 : ℝ) * Real.binEntropy (21 / 50) := by
    have h1 : Real.binEntropy (1 / 10 : ℝ) < Real.binEntropy (21 / 50) :=
      Real.binEntropy_strictMonoOn (by norm_num : (1 / 10 : ℝ) ∈ Set.Icc 0 2⁻¹)
        (by norm_num : (21 / 50 : ℝ) ∈ Set.Icc 0 2⁻¹) (by norm_num)
    have h2 : Real.binEntropy (33 / 50 : ℝ) < Real.binEntropy (21 / 50) := by
      rw [← Real.binEntropy_one_sub (33 / 50 : ℝ), show (1 - 33 / 50 : ℝ) = 17 / 50 by norm_num]
      exact Real.binEntropy_strictMonoOn (by norm_num : (17 / 50 : ℝ) ∈ Set.Icc 0 2⁻¹)
        (by norm_num : (21 / 50 : ℝ) ∈ Set.Icc 0 2⁻¹) (by norm_num)
    dsimp only [C, qS1]; linarith
  have hpos_not : ¬bernMECBRCUncondPosFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
    rintro ⟨_, h⟩
    rw [hap, bernCondEntropySY_def] at h
    dsimp only at h
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte] at h
    have ha1 : bernClassificationM (qX : ℝ) (qS1 : ℝ) +
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (5 / 7) / (qY : ℝ) = 21 / 50 := by
      rw [hm_val]; norm_num [qX, qY, qS1]
    have ha2 : bernClassificationM (qX : ℝ) (qS1 : ℝ) -
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * (5 / 7) / (1 - (qY : ℝ)) =
        1 - 1 / 10 := by
      rw [hm_val]; norm_num [qX, qY, qS1]
    rw [ha1, ha2, Real.binEntropy_one_sub] at h
    dsimp only [qY] at h
    linarith
  have hneg_not : ¬bernMECBRCUncondNegFeasible (qX : ℝ) (qY : ℝ) (qS1 : ℝ) R C := by
    rintro ⟨_, h⟩
    rw [han, bernCondEntropySY_def] at h
    dsimp only at h
    have hq0 : (qY : ℝ) ≠ 0 := by norm_num [qY]
    have hq1 : 1 - (qY : ℝ) ≠ 0 := by norm_num [qY]
    simp only [hq0, hq1, ↓reduceIte] at h
    have ha1 : bernClassificationM (qX : ℝ) (qS1 : ℝ) +
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(5 / 7) / (qY : ℝ) =
        1 - 1 / 10 := by
      rw [hm_val]; norm_num [qX, qY, qS1]
    have ha2 : bernClassificationM (qX : ℝ) (qS1 : ℝ) -
        (qX : ℝ) * (1 - (qX : ℝ)) * (2 * (qS1 : ℝ) - 1) * -(5 / 7) / (1 - (qY : ℝ)) =
        21 / 50 := by
      rw [hm_val]; norm_num [qX, qY, qS1]
    rw [ha1, ha2, Real.binEntropy_one_sub] at h
    dsimp only [qY] at h
    linarith
  have hi_uncond_zero : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C = 0 := by
    rw [iMECBRC_bernPMF_eq_exactClosedForm qX qY qS1 (by norm_num) (by norm_num),
      bernMECBRCUncondClosedForm_of_not_feas hpos_not hneg_not]
  have hi_sep : iMECBRC (bernPMF qX) (bernPMF qY) Kchan R C <
      iMECBRCCondU (bernPMF qX) (bernPMF qY) Kchan R C := by
    rw [hi_uncond_zero,
      iMECBRCCondU_bernPMF_eq_iMECBRCBernoulli4 qX qY qS1 (by norm_num) (by norm_num)]
    exact hi_eq.symm ▸ hpos_obj
  refine ⟨?_, ?_, hboth_pos, hi_eq.symm ▸ hpos_obj, hi_eq, hi_uncond_zero, hi_sep⟩
  · rw [haMin_val, haPos_val]; norm_num
  · rw [haMin_val, haNeg_val]; norm_num

end ClassificationCounterexamples

end Papers.arxiv_2605_09833
