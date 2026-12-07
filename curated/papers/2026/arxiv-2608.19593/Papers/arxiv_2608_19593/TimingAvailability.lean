module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Saruwatari, "The Verification Gap
   in Networked Physical AI: A Post-Semantic Communication Framework", arXiv:2608.19593 (v1),
   https://arxiv.org/abs/2608.19593. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Statistics.Dependence.Correlation

/-!
# Communication Timing, Freshness, and Correlated Bernoulli Availability

This module formalizes the timing, freshness, and correlated endpoint-availability model:

1. **Action-Ready Times and Timeliness Constraints**: The One-way ready time
   `T_1(B_f) = δ + 8 B_f / R + T_p` and Feedback ready time
   `T_F(B_r, B_f) = 2 δ + 8 (B_r + B_f) / R + T_p`, their exact separation `δ + 8 B_r / R`,
   monotonicity, and the decision-time freshness and deadline predicate
   `A_e + T_x ≤ L_e ∧ T_x ≤ D`.
2. **Correlated Bernoulli Endpoint Availability**: The joint distribution of holding
   indicators `(H_S, H_R)` parameterized by marginals `(q_S, q_R)` and Pearson correlation `ρ`,
   its exact equivalence between cell nonnegativity and the Fréchet–Hoeffding bounds
   `max 0 (q_S + q_R - 1) ≤ p_{11} ≤ min q_S q_R`, construction as a `PMF (Bool × Bool)`, and
   proof that `ProbabilityTheory.pearsonCorr` recovers `ρ` exactly for non-degenerate marginals.
3. **Baseline Parameter Verification**: Exact rational cell probabilities and baseline timing
   freshness checks at `(q_S, q_R, ρ) = (0.90, 0.90, 0.25)`.

## Main declarations

* `Papers.«arxiv-2608.19593».readyTimeOneWay`, `Papers.«arxiv-2608.19593».readyTimeFeedback`:
  action-ready times for One-way and Feedback interactions.
* `Papers.«arxiv-2608.19593».readyTimeFeedback_sub_oneWay`,
  `Papers.«arxiv-2608.19593».readyTimeOneWay_le_feedback`: timing overhead of Feedback.
* `Papers.«arxiv-2608.19593».IsTimely`, `Papers.«arxiv-2608.19593».IsTimely.anti_time`,
  `Papers.«arxiv-2608.19593».exists_timely_oneWay_not_feedback`: decision-time freshness and
  deadline constraints.
* `Papers.«arxiv-2608.19593».bernoulliJointP11`, `Papers.«arxiv-2608.19593».bernoulliCellProb`,
  `Papers.«arxiv-2608.19593».InFrechetBounds`,
  `Papers.«arxiv-2608.19593».bernoulliCellProb_nonneg_iff_frechet`: correlated Bernoulli cell
  probabilities and Fréchet–Hoeffding bounds.
* `Papers.«arxiv-2608.19593».bernoulliJointPMF`,
  `Papers.«arxiv-2608.19593».pearsonCorr_bernoulliJointPMF`: `PMF (Bool × Bool)` construction and
  exact Pearson correlation recovery.

## Source correspondence

* Appendix B, Eqs. (6)–(7) (`main/arxiv26.tex:606-612`): `readyTimeOneWay`,
  `readyTimeFeedback`, `readyTimeFeedback_sub_oneWay`, `readyTimeOneWay_le_feedback`.
* Appendix B, Eq. (8) (`main/arxiv26.tex:613-617`): `IsTimely`, `IsTimely.anti_time`,
  `exists_timely_oneWay_not_feedback`.
* Appendix B, Eq. (9) (`main/arxiv26.tex:619-628`): `bernoulliJointP11`, `bernoulliCellProb`,
  `InFrechetBounds`, `bernoulliCellProb_nonneg_iff_frechet`, `bernoulliJointPMF`,
  `pearsonCorr_bernoulliJointPMF`.
* Table 2 (`main/arxiv26.tex:680-706`): `baseline_bernoulliJointP11`,
  `baseline_inFrechetBounds`, `baseline_visual_timely_feedback`,
  `baseline_radio_timely_feedback`.
-/

namespace Papers.arxiv_2608_19593

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

/-! ### 1. Action-Ready Times and Timeliness Constraints -/

/-- Action-ready time `T_1(B_f) = δ + 8 B_f / R + T_p` for a One-way interaction with
per-message latency `δ`, forward evidence payload `B_f` (bytes), link rate `R` (bits/unit
time), and pre-action processing time `T_p`. -/
noncomputable def readyTimeOneWay (δ B_f R T_p : ℝ) : ℝ :=
  δ + 8 * B_f / R + T_p

/-- Definitional unfolding of `readyTimeOneWay`. -/
theorem readyTimeOneWay_def (δ B_f R T_p : ℝ) :
    readyTimeOneWay δ B_f R T_p = δ + 8 * B_f / R + T_p := by
  unfold readyTimeOneWay; rfl

/-- Action-ready time `T_F(B_r, B_f) = 2 δ + 8 (B_r + B_f) / R + T_p` for a Feedback
interaction with reverse payload `B_r` and forward payload `B_f`. -/
noncomputable def readyTimeFeedback (δ B_r B_f R T_p : ℝ) : ℝ :=
  2 * δ + 8 * (B_r + B_f) / R + T_p

/-- Definitional unfolding of `readyTimeFeedback`. -/
theorem readyTimeFeedback_def (δ B_r B_f R T_p : ℝ) :
    readyTimeFeedback δ B_r B_f R T_p = 2 * δ + 8 * (B_r + B_f) / R + T_p := by
  unfold readyTimeFeedback; rfl

/-- Exact ready-time difference `T_F(B_r, B_f) - T_1(B_f) = δ + 8 B_r / R`. -/
theorem readyTimeFeedback_sub_oneWay (δ B_r B_f R T_p : ℝ) :
    readyTimeFeedback δ B_r B_f R T_p - readyTimeOneWay δ B_f R T_p = δ + 8 * B_r / R := by
  simp only [readyTimeFeedback, readyTimeOneWay]
  ring

/-- With nonnegative latency `δ`, nonnegative reverse payload `B_r`, and positive link rate
`R`, Feedback ready time is at least One-way ready time. -/
theorem readyTimeOneWay_le_feedback {δ B_r B_f R T_p : ℝ}
    (hδ : 0 ≤ δ) (hBr : 0 ≤ B_r) (hR : 0 < R) :
    readyTimeOneWay δ B_f R T_p ≤ readyTimeFeedback δ B_r B_f R T_p := by
  have hdiff : 0 ≤ δ + 8 * B_r / R := by positivity
  linarith [readyTimeFeedback_sub_oneWay δ B_r B_f R T_p]

/-- Strictly positive per-message latency `δ > 0` makes Feedback ready time strictly larger
than One-way ready time when `B_r ≥ 0` and `R > 0`. -/
theorem readyTimeOneWay_lt_feedback_of_pos_latency {δ B_r B_f R T_p : ℝ}
    (hδ : 0 < δ) (hBr : 0 ≤ B_r) (hR : 0 < R) :
    readyTimeOneWay δ B_f R T_p < readyTimeFeedback δ B_r B_f R T_p := by
  have hdiff : 0 < δ + 8 * B_r / R := by positivity
  linarith [readyTimeFeedback_sub_oneWay δ B_r B_f R T_p]

/-- Strictly positive reverse payload `B_r > 0` makes Feedback ready time strictly larger
than One-way ready time when `δ ≥ 0` and `R > 0`. -/
theorem readyTimeOneWay_lt_feedback_of_pos_reverse {δ B_r B_f R T_p : ℝ}
    (hδ : 0 ≤ δ) (hBr : 0 < B_r) (hR : 0 < R) :
    readyTimeOneWay δ B_f R T_p < readyTimeFeedback δ B_r B_f R T_p := by
  have hdiff : 0 < δ + 8 * B_r / R := by positivity
  linarith [readyTimeFeedback_sub_oneWay δ B_r B_f R T_p]

/-- Decision-time freshness and deadline predicate `A_e + T_x ≤ L_e ∧ T_x ≤ D` for initial
record age `A_e`, lifetime `L_e`, decision deadline `D`, and ready time `T_x`. -/
def IsTimely (A_e L_e D T_x : ℝ) : Prop :=
  A_e + T_x ≤ L_e ∧ T_x ≤ D

/-- Unfolding lemma for `IsTimely`. -/
@[simp]
theorem isTimely_iff {A_e L_e D T_x : ℝ} :
    IsTimely A_e L_e D T_x ↔ A_e + T_x ≤ L_e ∧ T_x ≤ D :=
  Iff.rfl

/-- Earlier ready times preserve timeliness (`IsTimely` is antitone in `T_x`). -/
theorem IsTimely.anti_time {A_e L_e D T_x T_y : ℝ}
    (hxy : T_x ≤ T_y) (hy : IsTimely A_e L_e D T_y) :
    IsTimely A_e L_e D T_x :=
  ⟨by linarith [hy.1], le_trans hxy hy.2⟩

/-- Whenever `T_1 < T_F`, there exist initial age, lifetime, and deadline parameters under
which a record is timely for One-way (`T_1`) but expires before Feedback (`T_F`). -/
theorem exists_timely_oneWay_not_feedback {T_1 T_F : ℝ} (hlt : T_1 < T_F) :
    ∃ A_e L_e D : ℝ, IsTimely A_e L_e D T_1 ∧ ¬ IsTimely A_e L_e D T_F := by
  refine ⟨0, T_1, T_1, ⟨by linarith, le_rfl⟩, ?_⟩
  rintro ⟨_, hD⟩
  linarith

/-! ### 2. Correlated Bernoulli Endpoint Availability Model -/

/-- Joint availability probability `Pr(H_S = 1, H_R = 1) = q_S q_R + ρ √(q_S(1-q_S) q_R(1-q_R))`
for endpoint marginal availabilities `q_S, q_R` and Pearson correlation `ρ`. -/
noncomputable def bernoulliJointP11 (q_S q_R ρ : ℝ) : ℝ :=
  q_S * q_R + ρ * Real.sqrt (q_S * (1 - q_S) * (q_R * (1 - q_R)))

/-- Definitional unfolding of `bernoulliJointP11`. -/
theorem bernoulliJointP11_def (q_S q_R ρ : ℝ) :
    bernoulliJointP11 q_S q_R ρ =
      q_S * q_R + ρ * Real.sqrt (q_S * (1 - q_S) * (q_R * (1 - q_R))) := by
  unfold bernoulliJointP11; rfl

/-- Probability mass assigned to each of the four joint availability states
`(H_S, H_R) ∈ Bool × Bool`. -/
noncomputable def bernoulliCellProb (q_S q_R ρ : ℝ) : Bool × Bool → ℝ
  | (true, true) => bernoulliJointP11 q_S q_R ρ
  | (true, false) => q_S - bernoulliJointP11 q_S q_R ρ
  | (false, true) => q_R - bernoulliJointP11 q_S q_R ρ
  | (false, false) => 1 - q_S - q_R + bernoulliJointP11 q_S q_R ρ

/-- Marginal probability of `H_S = true` under `bernoulliCellProb` equals `q_S`. -/
@[simp]
theorem bernoulliCellProb_marginal_fst_true (q_S q_R ρ : ℝ) :
    bernoulliCellProb q_S q_R ρ (true, true) + bernoulliCellProb q_S q_R ρ (true, false) = q_S := by
  simp only [bernoulliCellProb]
  ring

/-- Marginal probability of `H_R = true` under `bernoulliCellProb` equals `q_R`. -/
@[simp]
theorem bernoulliCellProb_marginal_snd_true (q_S q_R ρ : ℝ) :
    bernoulliCellProb q_S q_R ρ (true, true) + bernoulliCellProb q_S q_R ρ (false, true) = q_R := by
  simp only [bernoulliCellProb]
  ring

/-- Total probability mass of the four Bernoulli cells equals `1`. -/
@[simp]
theorem bernoulliCellProb_sum_one (q_S q_R ρ : ℝ) :
    (∑ x : Bool × Bool, bernoulliCellProb q_S q_R ρ x) = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bernoulliCellProb]
  ring

/-- The Fréchet–Hoeffding admissibility bounds `max 0 (q_S + q_R - 1) ≤ p11 ≤ min q_S q_R`
for a joint Bernoulli probability `p11` with marginals `q_S, q_R`. -/
def InFrechetBounds (q_S q_R p11 : ℝ) : Prop :=
  max 0 (q_S + q_R - 1) ≤ p11 ∧ p11 ≤ min q_S q_R

/-- Unfolding lemma for `InFrechetBounds`. -/
@[simp]
theorem inFrechetBounds_iff {q_S q_R p11 : ℝ} :
    InFrechetBounds q_S q_R p11 ↔ max 0 (q_S + q_R - 1) ≤ p11 ∧ p11 ≤ min q_S q_R :=
  Iff.rfl

/-- All four Bernoulli cell probabilities are nonnegative if and only if `bernoulliJointP11`
lies within the Fréchet–Hoeffding bounds. -/
theorem bernoulliCellProb_nonneg_iff_frechet (q_S q_R ρ : ℝ) :
    (∀ x : Bool × Bool, 0 ≤ bernoulliCellProb q_S q_R ρ x) ↔
      InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ) := by
  simp only [Prod.forall, Bool.forall_bool, bernoulliCellProb, InFrechetBounds,
    max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
    exact ⟨⟨h11, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h11, h00⟩, ⟨h10, h01⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h11⟩⟩

/-- Genuine probability mass function on `Bool × Bool` realizing the correlated Bernoulli
availability distribution whenever `bernoulliJointP11` satisfies the Fréchet bounds. -/
noncomputable def bernoulliJointPMF (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (bernoulliCellProb q_S q_R ρ x)) (by
    have hnonneg : ∀ x : Bool × Bool, 0 ≤ bernoulliCellProb q_S q_R ρ x :=
      (bernoulliCellProb_nonneg_iff_frechet q_S q_R ρ).mpr hF
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x), bernoulliCellProb_sum_one,
      ENNReal.ofReal_one])

/-- Evaluation of `bernoulliJointPMF` at any cell `x : Bool × Bool`. -/
@[simp]
theorem bernoulliJointPMF_apply (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) (x : Bool × Bool) :
    bernoulliJointPMF q_S q_R ρ hF x = ENNReal.ofReal (bernoulliCellProb q_S q_R ρ x) := by
  simp [bernoulliJointPMF]

private noncomputable def indFst : Bool × Bool → ℝ :=
  fun x ↦ if x.1 then 1 else 0

private noncomputable def indSnd : Bool × Bool → ℝ :=
  fun x ↦ if x.2 then 1 else 0

private lemma integral_bernoulliJointPMF (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) (f : Bool × Bool → ℝ) :
    ∫ x, f x ∂(bernoulliJointPMF q_S q_R ρ hF).toMeasure =
      ∑ x : Bool × Bool, bernoulliCellProb q_S q_R ρ x * f x := by
  have hnonneg := (bernoulliCellProb_nonneg_iff_frechet q_S q_R ρ).mpr hF
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real, (bernoulliJointPMF q_S q_R ρ hF).toMeasure_apply_singleton x
      (measurableSet_singleton x), bernoulliJointPMF_apply,
      ENNReal.toReal_ofReal (hnonneg x), smul_eq_mul]
  · exact Integrable.of_finite

private lemma integral_indFst (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) :
    ∫ x, indFst x ∂(bernoulliJointPMF q_S q_R ρ hF).toMeasure = q_S := by
  rw [integral_bernoulliJointPMF, Fintype.sum_prod_type]
  simp [indFst, bernoulliCellProb]

private lemma integral_indSnd (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) :
    ∫ x, indSnd x ∂(bernoulliJointPMF q_S q_R ρ hF).toMeasure = q_R := by
  rw [integral_bernoulliJointPMF, Fintype.sum_prod_type]
  simp [indSnd, bernoulliCellProb]

private lemma variance_indFst (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) :
    Var[indFst; (bernoulliJointPMF q_S q_R ρ hF).toMeasure] = q_S * (1 - q_S) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_indFst,
    integral_bernoulliJointPMF, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, indFst, bernoulliCellProb, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma variance_indSnd (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) :
    Var[indSnd; (bernoulliJointPMF q_S q_R ρ hF).toMeasure] = q_R * (1 - q_R) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_indSnd,
    integral_bernoulliJointPMF, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, indSnd, bernoulliCellProb, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma covariance_indFst_indSnd (q_S q_R ρ : ℝ)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) :
    cov[indFst, indSnd; (bernoulliJointPMF q_S q_R ρ hF).toMeasure] =
      ρ * Real.sqrt (q_S * (1 - q_S) * (q_R * (1 - q_R))) := by
  rw [covariance, integral_indFst, integral_indSnd, integral_bernoulliJointPMF,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, indFst, indSnd, bernoulliCellProb, bernoulliJointP11,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- For any non-degenerate marginal availabilities `q_S, q_R ∈ (0, 1)` and correlation `ρ`
satisfying the Fréchet–Hoeffding bounds, the Pearson correlation coefficient
`ProbabilityTheory.pearsonCorr` of the Bernoulli holding indicators under `bernoulliJointPMF`
equals `ρ` exactly. -/
theorem pearsonCorr_bernoulliJointPMF {q_S q_R ρ : ℝ}
    (hqS0 : 0 < q_S) (hqS1 : q_S < 1) (hqR0 : 0 < q_R) (hqR1 : q_R < 1)
    (hF : InFrechetBounds q_S q_R (bernoulliJointP11 q_S q_R ρ)) :
    pearsonCorr (fun x : Bool × Bool ↦ if x.1 then (1 : ℝ) else 0)
      (fun x : Bool × Bool ↦ if x.2 then (1 : ℝ) else 0)
      (bernoulliJointPMF q_S q_R ρ hF).toMeasure = ρ := by
  change pearsonCorr indFst indSnd (bernoulliJointPMF q_S q_R ρ hF).toMeasure = ρ
  have h1S : 0 < 1 - q_S := sub_pos.mpr hqS1
  have h1R : 0 < 1 - q_R := sub_pos.mpr hqR1
  have hprod : 0 < q_S * (1 - q_S) * (q_R * (1 - q_R)) := by positivity
  rw [pearsonCorr_def, covariance_indFst_indSnd, variance_indFst, variance_indSnd,
    ← Real.sqrt_mul (by positivity)]
  have hden : Real.sqrt (q_S * (1 - q_S) * (q_R * (1 - q_R))) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hprod)
  exact mul_div_cancel_right₀ ρ hden

/-! ### 3. Baseline Parameter Verification (Table 2) -/

/-- Exact joint availability probability at the Table 2 baseline
`(q_S, q_R, ρ) = (0.90, 0.90, 0.25)`. -/
theorem baseline_bernoulliJointP11 :
    bernoulliJointP11 (9 / 10) (9 / 10) (1 / 4) = 333 / 400 := by
  rw [bernoulliJointP11_def]
  have hsq : Real.sqrt ((9 / 10 : ℝ) * (1 - 9 / 10) * ((9 / 10) * (1 - 9 / 10))) = 9 / 100 := by
    have h1 : (9 / 10 : ℝ) * (1 - 9 / 10) * ((9 / 10) * (1 - 9 / 10)) = (9 / 100) ^ 2 := by
      norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- The Table 2 baseline `(q_S, q_R, ρ) = (0.90, 0.90, 0.25)` lies strictly inside the
Fréchet–Hoeffding bounds. -/
theorem baseline_inFrechetBounds :
    InFrechetBounds (9 / 10) (9 / 10) (bernoulliJointP11 (9 / 10) (9 / 10) (1 / 4)) := by
  rw [baseline_bernoulliJointP11, inFrechetBounds_iff]
  norm_num

/-- At the Table 2 baseline (`δ = 0.5 ms`, `B_V = 10 KiB`, `B_R = 1 KiB`, `R = 100 Mbit/s`,
`T_p = 10 ms`, `D = 33 ms`, `A_V = 20 ms`, `TTL = 35 ms`), Visual records remain timely under
Feedback. -/
theorem baseline_visual_timely_feedback :
    IsTimely 20 35 33 (readyTimeFeedback (1 / 2) (1 * 1024) (10 * 1024) 100000 10) := by
  rw [isTimely_iff, readyTimeFeedback_def]
  norm_num

/-- At the Table 2 baseline (`A_R = 15 ms`, `TTL = 35 ms`, `D = 33 ms`), Radio records remain
timely under Feedback. -/
theorem baseline_radio_timely_feedback :
    IsTimely 15 35 33 (readyTimeFeedback (1 / 2) (1 * 1024) (10 * 1024) 100000 10) := by
  rw [isTimely_iff, readyTimeFeedback_def]
  norm_num

end

end Papers.arxiv_2608_19593
