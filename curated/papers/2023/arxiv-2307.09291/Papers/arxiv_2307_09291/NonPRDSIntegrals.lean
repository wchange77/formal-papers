module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.NonPRDSBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Bivariate Probabilities for the Non-PRDS Counterexample (Appendix B.3)

Formalization of the three exact 4-dimensional Lebesgue integrals in Appendix B.3
(`\eqref{eq:prob12}`, `\eqref{eq:prob2}`, `\eqref{eq:prob3}`) of Jin and Candès
(`arXiv:2307.09291v1`) under standard Lean axioms:

- `nonPRDS_prob_one_tenth_nine_tenths`: `ℙ(p_{j₁} ≤ 1/10, p_{j₂} ≥ 9/10) = 547 / 72000`.
- `nonPRDS_prob_one_tenth_three_fifths_lt_cal`:
  `ℙ(T_{j₂} < W₁ < W₂, p_{j₁} ≤ 1/10, p_{j₂} ≥ 3/5) = 47 / 4800`.
- `nonPRDS_prob_one_tenth_three_fifths_between_cal`:
  `ℙ(W₁ < T_{j₂} < W₂, p_{j₁} ≤ 1/10, p_{j₂} ≥ 3/5) = 361 / 72000`.

## Main declarations

- `Papers.arxiv_2307_09291.nonPRDS_prob_one_tenth_nine_tenths`
- `Papers.arxiv_2307_09291.nonPRDS_prob_one_tenth_three_fifths_lt_cal`
- `Papers.arxiv_2307_09291.nonPRDS_prob_one_tenth_three_fifths_between_cal`

## Source correspondence

- Appendix B.3 (`\label{app:subsec_prds}`, `appendix.tex:406-512`).

## Formalization Notes

Minor intermediate display typos in Appendix B.3 (`appendix.tex` in `arXiv:2307.09291v1`) whose
final numerical values (`547/72000`, `47/4800`, `361/72000`) are exact:
- `appendix.tex:423,460,485`: the complementary conditions on `1 - U₂` print `\ge` instead of `\le`.
- `appendix.tex:438`: `Unif([\tilde{W}_1, \tilde{W}_2])` has swapped endpoints.
- `appendix.tex:442`: `(\tilde{W}_1 - \tilde{W}_1)^2` is a typo for `(\tilde{W}_1 - \tilde{W}_2)^2`.
- `appendix.tex:498`: the leading term in the intermediate conditional polynomial prints
  `5 \tilde{W}_1^2` instead of `(5/3) \tilde{W}_1^2`; the true 4D integral is `361 / 72000`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2307_09291

/-! ### Interval-integral polynomial and Fubini evaluation helpers -/

section IntegralHelpers

private lemma intervalIntegral_poly5 (c₀ c₁ c₂ c₃ c₄ c₅ a b : ℝ) :
    ∫ x in a..b, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3 + c₃ / 4 * b ^ 4 + c₄ / 5 * b ^ 5 +
        c₅ / 6 * b ^ 6) -
      (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3 + c₃ / 4 * a ^ 4 + c₄ / 5 * a ^ 5 +
        c₅ / 6 * a ^ 6) := by
  let F : ℝ → ℝ := fun x ↦
    c₀ * x + c₁ / 2 * x ^ 2 + c₂ / 3 * x ^ 3 + c₃ / 4 * x ^ 4 + c₄ / 5 * x ^ 5 + c₅ / 6 * x ^ 6
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F
      (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4 + c₅ * x ^ 5) x := by
    intro x _
    have h0 : HasDerivAt (fun y : ℝ ↦ c₀ * y) c₀ x := by
      simpa using (hasDerivAt_id x).const_mul c₀
    have h1 : HasDerivAt (fun y : ℝ ↦ c₁ / 2 * y ^ 2) (c₁ * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (c₁ / 2) using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ c₂ / 3 * y ^ 3) (c₂ * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (c₂ / 3) using 1; ring
    have h3 : HasDerivAt (fun y : ℝ ↦ c₃ / 4 * y ^ 4) (c₃ * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (c₃ / 4) using 1; ring
    have h4 : HasDerivAt (fun y : ℝ ↦ c₄ / 5 * y ^ 5) (c₄ * x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).const_mul (c₄ / 5) using 1; ring
    have h5 : HasDerivAt (fun y : ℝ ↦ c₅ / 6 * y ^ 6) (c₅ * x ^ 5) x := by
      convert (hasDerivAt_pow 6 x).const_mul (c₅ / 6) using 1; ring
    exact ((((h0.add h1).add h2).add h3).add h4).add h5
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) a b)

private lemma lintegral_Ioc_ofReal_eq_Ioo {a b c d : ℝ} (hab : a ≤ b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {P : ℝ → ℝ} (hP : Continuous P)
    (hP_nonneg : ∀ x ∈ Set.Icc c d, 0 ≤ P x) {val : ℝ}
    (h_eq : (∫ x in c..d, P x) = val) :
    (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (if c < x ∧ x < d then P x else 0)) =
      ENNReal.ofReal val := by
  let f : ℝ → ℝ := fun x ↦ if c < x ∧ x < d then P x else 0
  have h_ind : f = (Set.Ioo c d).indicator P := by
    ext x; simp [f, Set.indicator]
  have hf_int : IntegrableOn f (Set.Ioc a b) := by
    rw [h_ind]
    exact ((hP.continuousOn.integrableOn_Icc).mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl le_rfl))).indicator
      measurableSet_Ioo
  have hf_nonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), 0 ≤ f x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_
    by_cases hx : c < x ∧ x < d
    · simp only [f, hx, and_self, ↓reduceIte]; exact hP_nonneg x ⟨hx.1.le, hx.2.le⟩
    · simp [f, hx]
  have h_int_eq : (∫ x in a..b, f x) = val := by
    rw [intervalIntegral.integral_of_le hab, h_ind,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioc a b ∩ Set.Ioo c d = Set.Ioo c d := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hac.trans_lt h.1, h.2.le.trans hdb⟩, h⟩⟩
    rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd]
    exact h_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg,
    ← intervalIntegral.integral_of_le hab, h_int_eq]

private lemma lintegral_Ioc_ofReal_eq_Ioc {a b : ℝ} (hab : a ≤ b)
    {P : ℝ → ℝ} (hP : Continuous P) (hP_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ P x)
    {val : ℝ} (h_eq : (∫ x in a..b, P x) = val) :
    (∫⁻ x in Set.Ioc a b, ENNReal.ofReal (P x)) = ENNReal.ofReal val := by
  have hP_int : IntegrableOn P (Set.Ioc a b) :=
    (hP.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hP_nonneg' : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), 0 ≤ P x :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hP_nonneg x ⟨hx.1.le, hx.2⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hP_int hP_nonneg',
    ← intervalIntegral.integral_of_le hab, h_eq]

private lemma lintegral4_nonPRDS_eval
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (P2 : ℝ → ℝ → ℝ → ℝ) (P3 : ℝ → ℝ → ℝ) (P4 : ℝ → ℝ) (val : ℝ)
    (hg_zero : ∀ t₁ t₂ w₂ w₁, ¬ (t₂ < t₁ ∧ t₂ < w₂ ∧ w₂ < t₁) → g t₁ t₂ w₂ w₁ = 0)
    (hP2_eq : ∀ t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2), ∀ t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
      t₂ < t₁ → ∀ w₂ ∈ Set.Ioo t₂ t₁,
        (∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
          ENNReal.ofReal (P2 t₁ t₂ w₂))
    (hP2_cont : ∀ t₁ t₂, Continuous (P2 t₁ t₂))
    (hP2_nn : ∀ t₁ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ t₂ ∈ Set.Icc (1 / 2 : ℝ) t₁,
      ∀ w₂ ∈ Set.Icc t₂ t₁, 0 ≤ P2 t₁ t₂ w₂)
    (hP3_eq : ∀ t₁ t₂, (∫ w₂ in t₂..t₁, P2 t₁ t₂ w₂) = P3 t₁ t₂)
    (hP3_cont : ∀ t₁, Continuous (P3 t₁))
    (hP4_eq : ∀ t₁, (∫ t₂ in (1 / 2 : ℝ)..t₁, P3 t₁ t₂) = P4 t₁)
    (hP4_cont : Continuous P4)
    (hval : (∫ t₁ in (1 / 2 : ℝ)..(3 / 2), P4 t₁) = val) :
    (∫⁻ t₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
      ∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
      ENNReal.ofReal val := by
  have hP3_nn (t₁ : ℝ) (ht1 : t₁ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
      (t₂ : ℝ) (ht2 : t₂ ∈ Set.Icc (1 / 2 : ℝ) t₁) : 0 ≤ P3 t₁ t₂ := by
    rw [← hP3_eq t₁ t₂]
    exact intervalIntegral.integral_nonneg ht2.2 fun w₂ hw₂ ↦ hP2_nn t₁ ht1 t₂ ht2 w₂ hw₂
  have hP4_nn (t₁ : ℝ) (ht1 : t₁ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) : 0 ≤ P4 t₁ := by
    rw [← hP4_eq t₁]
    exact intervalIntegral.integral_nonneg ht1.1 fun t₂ ht2 ↦ hP3_nn t₁ ht1 t₂ ht2
  have hstep3 (t₁ : ℝ) (ht1 : t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2))
      (t₂ : ℝ) (ht2 : t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) :
      (∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
        ENNReal.ofReal (if t₂ < t₁ then P3 t₁ t₂ else 0) := by
    by_cases ht21 : t₂ < t₁
    · have hin : (∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
          ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
            ENNReal.ofReal (if t₂ < w₂ ∧ w₂ < t₁ then P2 t₁ t₂ w₂ else 0) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun w₂ _ ↦ ?_
        by_cases hw2 : t₂ < w₂ ∧ w₂ < t₁
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw2 h]
          exact hP2_eq t₁ ht1 t₂ ht2 ht21 w₂ hw2
        · have hg0 : ∀ w₁, g t₁ t₂ w₂ w₁ = 0 := fun w₁ ↦ hg_zero t₁ t₂ w₂ w₁ fun h ↦ hw2 h.2
          simp [hg0, hw2]
      rw [hin, ite_eq_left_iff.mpr fun h ↦ absurd ht21 h]
      exact lintegral_Ioc_ofReal_eq_Ioo (by norm_num) ht2.1.le ht21.le ht1.2 (hP2_cont t₁ t₂)
        (fun w₂ hw₂ ↦ hP2_nn t₁ ⟨ht1.1.le, ht1.2⟩ t₂ ⟨ht2.1.le, ht21.le⟩ w₂ hw₂) (hP3_eq t₁ t₂)
    · have hg0 : ∀ w₂ w₁, g t₁ t₂ w₂ w₁ = 0 := fun w₂ w₁ ↦ hg_zero t₁ t₂ w₂ w₁ fun h ↦ ht21 h.1
      simp [hg0, ht21]
  have hstep2 (t₁ : ℝ) (ht1 : t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) :
      (∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
        ENNReal.ofReal (P4 t₁) := by
    have hin : (∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
        ∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ENNReal.ofReal (if (1 / 2 : ℝ) < t₂ ∧ t₂ < t₁ then P3 t₁ t₂ else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t₂ ht2 ↦ ?_
      rw [hstep3 t₁ ht1 t₂ ht2]
      by_cases hlt : t₂ < t₁
      · have hc : (1 / 2 : ℝ) < t₂ ∧ t₂ < t₁ := ⟨ht2.1, hlt⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      · have hnc : ¬ ((1 / 2 : ℝ) < t₂ ∧ t₂ < t₁) := fun h ↦ hlt h.2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
    rw [hin]
    exact lintegral_Ioc_ofReal_eq_Ioo (by norm_num) le_rfl ht1.1.le ht1.2 (hP3_cont t₁)
      (hP3_nn t₁ ⟨ht1.1.le, ht1.2⟩) (hP4_eq t₁)
  rw [setLIntegral_congr_fun measurableSet_Ioc hstep2]
  exact lintegral_Ioc_ofReal_eq_Ioc (by norm_num) hP4_cont hP4_nn hval

private lemma nonPRDSCoordPVal_eq_formula {w₁ w₂ t u : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (hw₂ : w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2))
    (ht : t ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (ht1 : t ≠ w₁) (ht2 : t ≠ w₂) :
    nonPRDSCoordPVal w₁ w₂ t u =
      ((if t < w₁ then w₁ else 0) + (if t < w₂ then w₂ else 0) + t * u) / (w₁ + w₂ + t) := by
  have hw_w1 : nonPRDSWeight w₁ = w₁ := by
    rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw₁.1.le, hw₁.2⟩ h]
  have hw_w2 : nonPRDSWeight w₂ = w₂ := by
    rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw₂.1.le, hw₂.2⟩ h]
  have hw_t : nonPRDSWeight t = t := by
    rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1.le, ht.2⟩ h]
  simp only [nonPRDSCoordPVal_def, hw_w1, hw_w2, hw_t, ht1, ht2, ↓reduceIte, add_zero]

private lemma unif01_p1_le_one_tenth {w₁ w₂ t₁ : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (hw₂ : w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2))
    (ht₁ : t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (ht1_1 : t₁ ≠ w₁) (ht1_2 : t₁ ≠ w₂) :
    nonPRDSUnif01.real {u₁ | nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10} =
      if w₁ < t₁ ∧ w₂ < t₁ then (w₁ + w₂ + t₁) / (10 * t₁) else 0 := by
  have hden : 0 < w₁ + w₂ + t₁ := by linarith [hw₁.1, hw₂.1, ht₁.1]
  have ht1_pos : 0 < t₁ := by linarith [ht₁.1]
  by_cases hlt : w₁ < t₁ ∧ w₂ < t₁
  · have h_not1 : ¬ t₁ < w₁ := not_lt.mpr hlt.1.le
    have h_not2 : ¬ t₁ < w₂ := not_lt.mpr hlt.2.le
    have hset : {u₁ | nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10} =
        Set.Iic ((w₁ + w₂ + t₁) / (10 * t₁)) := by
      ext u₁
      rw [Set.mem_ofPred_eq, nonPRDSCoordPVal_eq_formula hw₁ hw₂ ht₁ ht1_1 ht1_2]
      simp only [h_not1, h_not2, ↓reduceIte, zero_add, Set.mem_Iic]
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 10),
        le_div_iff₀ (by positivity : (0 : ℝ) < 10 * t₁)]
      constructor <;> intro h <;> linarith
    have hle1 : (w₁ + w₂ + t₁) / (10 * t₁) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hw₁.2, hw₂.2, ht₁.1]
    have hnn : 0 ≤ (w₁ + w₂ + t₁) / (10 * t₁) := by positivity
    rw [hset, nonPRDSUnif01_real_Iic, min_eq_right hle1, max_eq_right hnn,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · have hA : (1 / 10 : ℝ) * (w₁ + w₂ + t₁) <
        (if t₁ < w₁ then w₁ else 0) + (if t₁ < w₂ then w₂ else 0) := by
      rw [not_and_or] at hlt
      rcases hlt with h1 | h2
      · have hlt1 : t₁ < w₁ := lt_of_le_of_ne (not_lt.mp h1) ht1_1
        have h2nn : 0 ≤ (if t₁ < w₂ then w₂ else 0) := by split_ifs <;> linarith [hw₂.1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
        linarith [hw₁.1, hw₁.2, hw₂.2, ht₁.2]
      · have hlt2 : t₁ < w₂ := lt_of_le_of_ne (not_lt.mp h2) ht1_2
        have h1nn : 0 ≤ (if t₁ < w₁ then w₁ else 0) := by split_ifs <;> linarith [hw₁.1]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h]
        linarith [hw₂.1, hw₁.2, hw₂.2, ht₁.2]
    have hsub : {u₁ | nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10} ⊆ Set.Iic 0 := by
      intro u₁ hu
      rw [Set.mem_ofPred_eq, nonPRDSCoordPVal_eq_formula hw₁ hw₂ ht₁ ht1_1 ht1_2,
        div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 10)] at hu
      have hprod : t₁ * u₁ < 0 := by linarith
      rw [Set.mem_Iic]
      nlinarith
    have hzero : nonPRDSUnif01.real {u₁ | nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine (measureReal_mono hsub).trans ?_
      rw [nonPRDSUnif01_real_Iic]; norm_num
    rw [hzero, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

private lemma unif01_p2_ge_nine_tenths {w₁ w₂ t₂ : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (hw₂ : w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2))
    (ht₂ : t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (ht2_1 : t₂ ≠ w₁) (ht2_2 : t₂ ≠ w₂) :
    nonPRDSUnif01.real {u₂ | 9 / 10 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} =
      if t₂ < w₁ ∧ t₂ < w₂ then (w₁ + w₂ + t₂) / (10 * t₂) else 0 := by
  have hden : 0 < w₁ + w₂ + t₂ := by linarith [hw₁.1, hw₂.1, ht₂.1]
  have ht2_pos : 0 < t₂ := by linarith [ht₂.1]
  by_cases hlt : t₂ < w₁ ∧ t₂ < w₂
  · have hset : {u₂ | 9 / 10 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} =
        Set.Ici ((9 * t₂ - w₁ - w₂) / (10 * t₂)) := by
      ext u₂
      rw [Set.mem_ofPred_eq, nonPRDSCoordPVal_eq_formula hw₁ hw₂ ht₂ ht2_1 ht2_2]
      simp only [hlt.1, hlt.2, ↓reduceIte, Set.mem_Ici]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) hden,
        div_le_iff₀ (by positivity : (0 : ℝ) < 10 * t₂)]
      constructor <;> intro h <;> linarith
    have hdiff_eq : 1 - (9 * t₂ - w₁ - w₂) / (10 * t₂) = (w₁ + w₂ + t₂) / (10 * t₂) := by
      field_simp [ht2_pos.ne']; ring
    have hle1 : (w₁ + w₂ + t₂) / (10 * t₂) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hw₁.2, hw₂.2, ht₂.1]
    have hnn : 0 ≤ (w₁ + w₂ + t₂) / (10 * t₂) := by positivity
    rw [hset, nonPRDSUnif01_real_Ici, hdiff_eq, min_eq_right hle1, max_eq_right hnn,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · have hA : (if t₂ < w₁ then w₁ else 0) + (if t₂ < w₂ then w₂ else 0) + t₂ <
        (9 / 10 : ℝ) * (w₁ + w₂ + t₂) := by
      rw [not_and_or] at hlt
      rcases hlt with h1 | h2
      · have hle2 : (if t₂ < w₂ then w₂ else 0) ≤ w₂ := by split_ifs <;> linarith [hw₂.1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_add]
        linarith [hw₁.1, hw₁.2, hw₂.2, ht₂.2]
      · have hle1 : (if t₂ < w₁ then w₁ else 0) ≤ w₁ := by split_ifs <;> linarith [hw₁.1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
        linarith [hw₂.1, hw₁.2, hw₂.2, ht₂.2]
    have hsub : {u₂ | 9 / 10 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} ⊆ Set.Ici 1 := by
      intro u₂ hu
      rw [Set.mem_ofPred_eq, nonPRDSCoordPVal_eq_formula hw₁ hw₂ ht₂ ht2_1 ht2_2,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) hden] at hu
      have hprod : t₂ * 1 < t₂ * u₂ := by linarith
      rw [Set.mem_Ici]
      nlinarith
    have hzero : nonPRDSUnif01.real {u₂ | 9 / 10 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine (measureReal_mono hsub).trans ?_
      rw [nonPRDSUnif01_real_Ici]; norm_num
    rw [hzero, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

private lemma unif01_p2_ge_three_fifths_lt_cal {w₁ w₂ t₂ : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (hw₂ : w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2))
    (ht₂ : t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (ht2_1 : t₂ ≠ w₁) (ht2_2 : t₂ ≠ w₂)
    (h_ord : t₂ < w₁ ∧ w₁ < w₂) :
    nonPRDSUnif01.real {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} = 1 := by
  have hden : 0 < w₁ + w₂ + t₂ := by linarith [hw₁.1, hw₂.1, ht₂.1]
  have ht2_lt_w2 : t₂ < w₂ := h_ord.1.trans h_ord.2
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} := by
    intro u₂ hu₂
    rw [Set.mem_ofPred_eq, nonPRDSCoordPVal_eq_formula hw₁ hw₂ ht₂ ht2_1 ht2_2,
      ite_eq_left_iff.mpr (fun h ↦ absurd h_ord.1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht2_lt_w2 h),
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden]
    have ht2u : 0 < t₂ * u₂ := mul_pos (by linarith [ht₂.1]) hu₂.1
    linarith [h_ord.1, ht2_lt_w2]
  refine le_antisymm measureReal_le_one ?_
  calc (1 : ℝ) = nonPRDSUnif01.real (Set.Ioc (0 : ℝ) 1) := by
        rw [Measure.real, nonPRDSUnif01_eq_volume_restrict,
          Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Real.volume_Ioc]
        norm_num
    _ ≤ nonPRDSUnif01.real {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} := measureReal_mono hsub

private lemma unif01_p2_ge_three_fifths_between_cal {w₁ w₂ t₂ : ℝ}
    (hw₁ : w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (hw₂ : w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2))
    (ht₂ : t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)) (ht2_1 : t₂ ≠ w₁) (ht2_2 : t₂ ≠ w₂)
    (h_ord : w₁ < t₂ ∧ t₂ < w₂) :
    nonPRDSUnif01.real {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} =
      (-3 * w₁ + 2 * w₂ + 2 * t₂) / (5 * t₂) := by
  have hden : 0 < w₁ + w₂ + t₂ := by linarith [hw₁.1, hw₂.1, ht₂.1]
  have ht2_pos : 0 < t₂ := by linarith [ht₂.1]
  have hnot1 : ¬ t₂ < w₁ := not_lt.mpr h_ord.1.le
  have hset : {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} =
      Set.Ici ((3 * w₁ - 2 * w₂ + 3 * t₂) / (5 * t₂)) := by
    ext u₂
    rw [Set.mem_ofPred_eq, nonPRDSCoordPVal_eq_formula hw₁ hw₂ ht₂ ht2_1 ht2_2]
    simp only [hnot1, h_ord.2, ↓reduceIte, zero_add, Set.mem_Ici]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden,
      div_le_iff₀ (by positivity : (0 : ℝ) < 5 * t₂)]
    constructor <;> intro h <;> linarith
  have hdiff_eq : 1 - (3 * w₁ - 2 * w₂ + 3 * t₂) / (5 * t₂) =
      (-3 * w₁ + 2 * w₂ + 2 * t₂) / (5 * t₂) := by
    field_simp [ht2_pos.ne']; ring
  have hle1 : (-3 * w₁ + 2 * w₂ + 2 * t₂) / (5 * t₂) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [hw₁.1, ht₂.1, hw₂.2]
  have hnn : 0 ≤ (-3 * w₁ + 2 * w₂ + 2 * t₂) / (5 * t₂) := by
    refine div_nonneg ?_ (by positivity)
    linarith [hw₁.1, h_ord.1, h_ord.2]
  rw [hset, nonPRDSUnif01_real_Ici, hdiff_eq, min_eq_right hle1, max_eq_right hnn]

end IntegralHelpers

/-! ### Exact 4-dimensional integrals (`547/72000`, `47/4800`, `361/72000`) -/

section ExactIntegrals

private lemma measurableSet_pairQ
    {Q₁ Q₂ : ℝ → ℝ → ℝ → ℝ → Prop}
    (hQ₁ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2})
    (hQ₂ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    MeasurableSet
      {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
        Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2} := by
  let proj₁ : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) :=
    fun p ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1)
  let proj₂ : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ) :=
    fun p ↦ (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.2)
  exact (hQ₁.preimage (by fun_prop : Measurable proj₁)).inter
    (hQ₂.preimage (by fun_prop : Measurable proj₂))

private lemma nonPRDS_measureReal_pairQ_eq_lintegral4 (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂)
    {E : Set ((Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ))}
    {Q₁ Q₂ : ℝ → ℝ → ℝ → ℝ → Prop}
    (hQ₁ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2})
    (hQ₂ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2})
    (hpre : E = nonPRDSPairProj m j₁ j₂ ⁻¹'
      {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
        Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2})
    {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hg_eq : ∀ w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2), ∀ w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
      ∀ t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2), ∀ t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
      w₁ ≠ w₂ → t₁ ≠ w₁ → t₁ ≠ w₂ → t₂ ≠ w₁ → t₂ ≠ w₂ → t₁ ≠ t₂ →
      t₁ * t₂ *
        (nonPRDSUnif01.real {u₁ | Q₁ w₁ w₂ t₁ u₁} * nonPRDSUnif01.real {u₂ | Q₂ w₁ w₂ t₂ u₂}) =
        g t₁ t₂ w₂ w₁) :
    (nonPRDSMeasure m).real E =
      (∫⁻ t₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
            ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
              ENNReal.ofReal (g t₁ t₂ w₂ w₁)).toReal := by
  rw [hpre, (measurePreserving_nonPRDSPairProj m hjne).measureReal_preimage
    (measurableSet_pairQ hQ₁ hQ₂).nullMeasurableSet]
  exact nonPRDSProd6_real_inter_eq_lintegral4 hQ₁ hQ₂ hg_eq

private lemma toReal_lintegral4_nonPRDS_eval
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (P2 : ℝ → ℝ → ℝ → ℝ) (P3 : ℝ → ℝ → ℝ) (P4 : ℝ → ℝ) (val : ℝ)
    (hval_nn : 0 ≤ val)
    (hg_zero : ∀ t₁ t₂ w₂ w₁, ¬ (t₂ < t₁ ∧ t₂ < w₂ ∧ w₂ < t₁) → g t₁ t₂ w₂ w₁ = 0)
    (hP2_eq : ∀ t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2), ∀ t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
      t₂ < t₁ → ∀ w₂ ∈ Set.Ioo t₂ t₁,
        (∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
          ENNReal.ofReal (P2 t₁ t₂ w₂))
    (hP2_cont : ∀ t₁ t₂, Continuous (P2 t₁ t₂))
    (hP2_nn : ∀ t₁ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ t₂ ∈ Set.Icc (1 / 2 : ℝ) t₁,
      ∀ w₂ ∈ Set.Icc t₂ t₁, 0 ≤ P2 t₁ t₂ w₂)
    (hP3_eq : ∀ t₁ t₂, (∫ w₂ in t₂..t₁, P2 t₁ t₂ w₂) = P3 t₁ t₂)
    (hP3_cont : ∀ t₁, Continuous (P3 t₁))
    (hP4_eq : ∀ t₁, (∫ t₂ in (1 / 2 : ℝ)..t₁, P3 t₁ t₂) = P4 t₁)
    (hP4_cont : Continuous P4)
    (hval : (∫ t₁ in (1 / 2 : ℝ)..(3 / 2), P4 t₁) = val) :
    (∫⁻ t₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
      ∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (g t₁ t₂ w₂ w₁)).toReal =
      val := by
  rw [lintegral4_nonPRDS_eval g P2 P3 P4 val hg_zero hP2_eq hP2_cont hP2_nn hP3_eq hP3_cont
    hP4_eq hP4_cont hval, ENNReal.toReal_ofReal hval_nn]

/-- Appendix B.3 `\eqref{eq:prob12}`: `ℙ(p_{j₁} ≤ 1/10, p_{j₂} ≥ 9/10) = 547 / 72000`. -/
theorem nonPRDS_prob_one_tenth_nine_tenths (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    (nonPRDSMeasure m).real
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 9 / 10 ≤ nonPRDSPVal m ω j₂} = 547 / 72000 := by
  let Q₁ : ℝ → ℝ → ℝ → ℝ → Prop := fun w₁ w₂ t₁ u₁ ↦ nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10
  let Q₂ : ℝ → ℝ → ℝ → ℝ → Prop := fun w₁ w₂ t₂ u₂ ↦ 9 / 10 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂
  let g : ℝ → ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ w₂ w₁ ↦
    if t₂ < w₁ ∧ w₁ < t₁ ∧ t₂ < w₂ ∧ w₂ < t₁ then
      (1 / 100 : ℝ) * (w₁ + w₂ + t₁) * (w₁ + w₂ + t₂)
    else 0
  have hQ₁ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    measurableSet_le measurable_nonPRDSCoordPVal measurable_const
  have hQ₂ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    measurableSet_le measurable_const measurable_nonPRDSCoordPVal
  have hpre :
      {ω | nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 9 / 10 ≤ nonPRDSPVal m ω j₂} =
      nonPRDSPairProj m j₁ j₂ ⁻¹'
        {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
          Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, nonPRDSPairProj_def,
      nonPRDSPVal_eq_coordPVal, Q₁, Q₂]
  rw [nonPRDS_measureReal_pairQ_eq_lintegral4 m hjne hQ₁ hQ₂ hpre (g := g)]
  · let P2 : ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ w₂ ↦
      (-1 / 100) * t₂ * w₂ ^ 2 + (-1 / 50) * t₂ ^ 2 * w₂ + (-1 / 120) * t₂ ^ 3 +
        (1 / 100) * t₁ * w₂ ^ 2 + (-3 / 200) * t₁ * t₂ ^ 2 + (1 / 50) * t₁ ^ 2 * w₂ +
        (3 / 200) * t₁ ^ 2 * t₂ + (1 / 120) * t₁ ^ 3
    let P3 : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      (13 / 600) * t₂ ^ 4 + (1 / 300) * t₁ * t₂ ^ 3 + (-1 / 20) * t₁ ^ 2 * t₂ ^ 2 +
        (1 / 300) * t₁ ^ 3 * t₂ + (13 / 600) * t₁ ^ 4
    let P4 : ℝ → ℝ := fun t₁ ↦
      (-13 / 96000) + (-1 / 19200) * t₁ + (1 / 480) * t₁ ^ 2 + (-1 / 2400) * t₁ ^ 3 +
        (-13 / 1200) * t₁ ^ 4 + (71 / 6000) * t₁ ^ 5
    refine toReal_lintegral4_nonPRDS_eval g P2 P3 P4 (547 / 72000) (by norm_num) ?_ ?_
      (by fun_prop) ?_ ?_ (by fun_prop) ?_ (by fun_prop) ?_
    · intro t₁ t₂ w₂ w₁ hnot; simp only [g]; split_ifs with h
      · exact absurd ⟨h.1.trans h.2.1, h.2.2.1, h.2.2.2⟩ hnot
      · rfl
    · intro t₁ ht₁ t₂ ht₂ ht21 w₂ hw₂
      have h_eq : (fun w₁ ↦ ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
          fun w₁ ↦ ENNReal.ofReal (if t₂ < w₁ ∧ w₁ < t₁ then
            (1 / 100 : ℝ) * (w₁ + w₂ + t₁) * (w₁ + w₂ + t₂) else 0) := by
        ext w₁; simp [g, hw₂.1, hw₂.2]
      rw [setLIntegral_congr_fun measurableSet_Ioc fun w₁ _ ↦ congrFun h_eq w₁]
      refine lintegral_Ioc_ofReal_eq_Ioo (by norm_num) ht₂.1.le ht21.le ht₁.2
        (by continuity) ?_ ?_
      · intro w₁ hw₁
        have : 0 < t₂ := by linarith [ht₂.1]
        have : 0 < t₁ := by linarith [ht₁.1]
        have : 0 < w₂ := by linarith [hw₂.1]
        have : 0 ≤ w₁ := by linarith [hw₁.1]
        positivity
      · have h_p : (fun w₁ ↦ (1 / 100 : ℝ) * (w₁ + w₂ + t₁) * (w₁ + w₂ + t₂)) =
            fun w₁ ↦ ((1 / 100) * (w₂ + t₁) * (w₂ + t₂)) +
              ((1 / 100) * (2 * w₂ + t₁ + t₂)) * w₁ + (1 / 100) * w₁ ^ 2 +
              0 * w₁ ^ 3 + 0 * w₁ ^ 4 + 0 * w₁ ^ 5 := by ext w₁; ring
        rw [h_p, intervalIntegral_poly5]; simp only [P2]; ring
    · intro t₁ ht₁ t₂ ht₂ w₂ hw₂
      have h_p : (fun w₁ ↦ (1 / 100 : ℝ) * (w₁ + w₂ + t₁) * (w₁ + w₂ + t₂)) =
          fun w₁ ↦ ((1 / 100) * (w₂ + t₁) * (w₂ + t₂)) +
            ((1 / 100) * (2 * w₂ + t₁ + t₂)) * w₁ + (1 / 100) * w₁ ^ 2 +
            0 * w₁ ^ 3 + 0 * w₁ ^ 4 + 0 * w₁ ^ 5 := by ext w₁; ring
      have h_int : ∫ w₁ in t₂..t₁, (1 / 100 : ℝ) * (w₁ + w₂ + t₁) * (w₁ + w₂ + t₂) =
          P2 t₁ t₂ w₂ := by rw [h_p, intervalIntegral_poly5]; simp only [P2]; ring
      rw [← h_int]
      refine intervalIntegral.integral_nonneg (ht₂.2) fun w₁ hw₁ ↦ ?_
      have : 0 < t₂ := by linarith [ht₂.1]
      have : 0 < t₁ := by linarith [ht₁.1]
      have : 0 < w₂ := by linarith [hw₂.1]
      have : 0 ≤ w₁ := by linarith [hw₁.1]
      positivity
    · intro t₁ t₂
      have h_p : (fun w₂ ↦ P2 t₁ t₂ w₂) =
          fun w₂ ↦ ((-1 / 120) * t₂ ^ 3 - (3 / 200) * t₁ * t₂ ^ 2 + (3 / 200) * t₁ ^ 2 * t₂ +
              (1 / 120) * t₁ ^ 3) +
            ((-1 / 50) * t₂ ^ 2 + (1 / 50) * t₁ ^ 2) * w₂ +
            ((-1 / 100) * t₂ + (1 / 100) * t₁) * w₂ ^ 2 + 0 * w₂ ^ 3 +
            0 * w₂ ^ 4 + 0 * w₂ ^ 5 := by ext w₂; simp only [P2]; ring
      rw [h_p, intervalIntegral_poly5]; simp only [P3]; ring
    · intro t₁
      have h_p : (fun t₂ ↦ P3 t₁ t₂) =
          fun t₂ ↦ ((13 / 600) * t₁ ^ 4) + ((1 / 300) * t₁ ^ 3) * t₂ +
            ((-1 / 20) * t₁ ^ 2) * t₂ ^ 2 + ((1 / 300) * t₁) * t₂ ^ 3 +
            (13 / 600) * t₂ ^ 4 + 0 * t₂ ^ 5 := by ext t₂; simp only [P3]; ring
      rw [h_p, intervalIntegral_poly5]; simp only [P4]; ring
    · rw [show P4 = fun t₁ ↦ (-13 / 96000) + (-1 / 19200) * t₁ + (1 / 480) * t₁ ^ 2 +
        (-1 / 2400) * t₁ ^ 3 + (-13 / 1200) * t₁ ^ 4 + (71 / 6000) * t₁ ^ 5 from rfl,
        intervalIntegral_poly5]
      norm_num
  · intro w₁ hw₁ w₂ hw₂ t₁ ht₁ t₂ ht₂ hw12 ht11 ht12 ht21 ht22 _
    rw [unif01_p1_le_one_tenth hw₁ hw₂ ht₁ ht11 ht12,
      unif01_p2_ge_nine_tenths hw₁ hw₂ ht₂ ht21 ht22]
    by_cases h1 : w₁ < t₁ ∧ w₂ < t₁
    · by_cases h2 : t₂ < w₁ ∧ t₂ < w₂
      · simp only [h1, h2, ↓reduceIte, g, and_self]
        have ht1_ne : t₁ ≠ 0 := by linarith [ht₁.1]
        have ht2_ne : t₂ ≠ 0 := by linarith [ht₂.1]
        field_simp [ht1_ne, ht2_ne]
        ring
      · have hg0 : g t₁ t₂ w₂ w₁ = 0 := by
          dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.2.1⟩ h2
        rw [hg0, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        ring
    · have hg0 : g t₁ t₂ w₂ w₁ = 0 := by
        dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2.2⟩ h1
      rw [hg0, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      ring

/-- Appendix B.3 `\eqref{eq:prob2}` (`T_{j₂} < W₁ < W₂` component): equals `47 / 4800`. -/
theorem nonPRDS_prob_one_tenth_three_fifths_lt_cal (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    (nonPRDSMeasure m).real
      {ω | (ω.2.1 j₂).1 < (ω.1 0).1 ∧ (ω.1 0).1 < (ω.1 1).1 ∧
        nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} = 47 / 4800 := by
  let Q₁ : ℝ → ℝ → ℝ → ℝ → Prop := fun w₁ w₂ t₁ u₁ ↦ nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10
  let Q₂ : ℝ → ℝ → ℝ → ℝ → Prop := fun w₁ w₂ t₂ u₂ ↦
    t₂ < w₁ ∧ w₁ < w₂ ∧ 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂
  let g : ℝ → ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ w₂ w₁ ↦
    if t₂ < w₁ ∧ w₁ < w₂ ∧ w₂ < t₁ then (1 / 10 : ℝ) * (w₁ + w₂ + t₁) * t₂ else 0
  have hQ₁ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    measurableSet_le measurable_nonPRDSCoordPVal measurable_const
  have hQ₂ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    have hs : {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2} =
        {p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 < p.1} ∩
          ({p : ℝ × ℝ × ℝ × ℝ | p.1 < p.2.1} ∩
            {p : ℝ × ℝ × ℝ × ℝ | 3 / 5 ≤ nonPRDSCoordPVal p.1 p.2.1 p.2.2.1 p.2.2.2}) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Q₂]
    rw [hs]
    exact (measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_snd))
      measurable_fst).inter ((measurableSet_lt measurable_fst
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le measurable_const measurable_nonPRDSCoordPVal))
  have hpre :
      {ω | (ω.2.1 j₂).1 < (ω.1 0).1 ∧ (ω.1 0).1 < (ω.1 1).1 ∧
        nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} =
      nonPRDSPairProj m j₁ j₂ ⁻¹'
        {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
          Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Q₁, Q₂, nonPRDSPairProj_def,
      nonPRDSPVal_eq_coordPVal]
    tauto
  rw [nonPRDS_measureReal_pairQ_eq_lintegral4 m hjne hQ₁ hQ₂ hpre (g := g)]
  · let P2 : ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ w₂ ↦
      (3 / 20) * t₂ * w₂ ^ 2 + (-1 / 10) * t₂ ^ 2 * w₂ + (-1 / 20) * t₂ ^ 3 +
        (1 / 10) * t₁ * t₂ * w₂ + (-1 / 10) * t₁ * t₂ ^ 2
    let P3 : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      (1 / 20) * t₂ ^ 4 + (-3 / 20) * t₁ ^ 2 * t₂ ^ 2 + (1 / 10) * t₁ ^ 3 * t₂
    let P4 : ℝ → ℝ := fun t₁ ↦
      (-1 / 3200) + (1 / 160) * t₁ ^ 2 + (-1 / 80) * t₁ ^ 3 + (1 / 100) * t₁ ^ 5
    refine toReal_lintegral4_nonPRDS_eval g P2 P3 P4 (47 / 4800) (by norm_num) ?_ ?_
      (by fun_prop) ?_ ?_ (by fun_prop) ?_ (by fun_prop) ?_
    · intro t₁ t₂ w₂ w₁ hnot; simp only [g]; split_ifs with h
      · exact absurd ⟨h.1.trans (h.2.1.trans h.2.2), h.1.trans h.2.1, h.2.2⟩ hnot
      · rfl
    · intro t₁ ht₁ t₂ ht₂ _ w₂ hw₂
      have h_eq : (fun w₁ ↦ ENNReal.ofReal (g t₁ t₂ w₂ w₁)) =
          fun w₁ ↦ ENNReal.ofReal (if t₂ < w₁ ∧ w₁ < w₂ then
            (1 / 10 : ℝ) * (w₁ + w₂ + t₁) * t₂ else 0) := by
        ext w₁; simp [g, hw₂.2]
      rw [setLIntegral_congr_fun measurableSet_Ioc fun w₁ _ ↦ congrFun h_eq w₁]
      refine lintegral_Ioc_ofReal_eq_Ioo (by norm_num) ht₂.1.le hw₂.1.le (hw₂.2.le.trans ht₁.2)
        (by continuity) ?_ ?_
      · intro w₁ hw₁
        have : 0 < t₂ := by linarith [ht₂.1]
        have : 0 < w₂ := by linarith [hw₂.1]
        have : 0 ≤ w₁ := by linarith [hw₁.1]
        have : 0 < t₁ := by linarith [ht₁.1]
        positivity
      · have h_p : (fun w₁ ↦ (1 / 10 : ℝ) * (w₁ + w₂ + t₁) * t₂) =
            fun w₁ ↦ ((1 / 10) * (w₂ + t₁) * t₂) + ((1 / 10) * t₂) * w₁ +
              0 * w₁ ^ 2 + 0 * w₁ ^ 3 + 0 * w₁ ^ 4 + 0 * w₁ ^ 5 := by ext w₁; ring
        rw [h_p, intervalIntegral_poly5]; simp only [P2]; ring
    · intro t₁ ht₁ t₂ ht₂ w₂ hw₂
      have h_p : (fun w₁ ↦ (1 / 10 : ℝ) * (w₁ + w₂ + t₁) * t₂) =
          fun w₁ ↦ ((1 / 10) * (w₂ + t₁) * t₂) + ((1 / 10) * t₂) * w₁ +
            0 * w₁ ^ 2 + 0 * w₁ ^ 3 + 0 * w₁ ^ 4 + 0 * w₁ ^ 5 := by ext w₁; ring
      have h_int : ∫ w₁ in t₂..w₂, (1 / 10 : ℝ) * (w₁ + w₂ + t₁) * t₂ = P2 t₁ t₂ w₂ := by
        rw [h_p, intervalIntegral_poly5]; simp only [P2]; ring
      rw [← h_int]
      refine intervalIntegral.integral_nonneg hw₂.1 fun w₁ hw₁ ↦ ?_
      have : 0 < t₂ := by linarith [ht₂.1]
      have : 0 < w₂ := by linarith [hw₂.1]
      have : 0 ≤ w₁ := by linarith [hw₁.1]
      have : 0 < t₁ := by linarith [ht₁.1]
      positivity
    · intro t₁ t₂
      have h_p : (fun w₂ ↦ P2 t₁ t₂ w₂) =
          fun w₂ ↦ ((-1 / 20) * t₂ ^ 3 - (1 / 10) * t₁ * t₂ ^ 2) +
            ((-1 / 10) * t₂ ^ 2 + (1 / 10) * t₁ * t₂) * w₂ + ((3 / 20) * t₂) * w₂ ^ 2 +
            0 * w₂ ^ 3 + 0 * w₂ ^ 4 + 0 * w₂ ^ 5 := by ext w₂; simp only [P2]; ring
      rw [h_p, intervalIntegral_poly5]; simp only [P3]; ring
    · intro t₁
      have h_p : (fun t₂ ↦ P3 t₁ t₂) =
          fun t₂ ↦ 0 + ((1 / 10) * t₁ ^ 3) * t₂ + ((-3 / 20) * t₁ ^ 2) * t₂ ^ 2 +
            0 * t₂ ^ 3 + (1 / 20) * t₂ ^ 4 + 0 * t₂ ^ 5 := by ext t₂; simp only [P3]; ring
      rw [h_p, intervalIntegral_poly5]; simp only [P4]; ring
    · rw [show P4 = fun t₁ ↦ (-1 / 3200) + 0 * t₁ + (1 / 160) * t₁ ^ 2 + (-1 / 80) * t₁ ^ 3 +
        0 * t₁ ^ 4 + (1 / 100) * t₁ ^ 5 from by ext t₁; simp only [P4]; ring,
        intervalIntegral_poly5]
      norm_num
  · intro w₁ hw₁ w₂ hw₂ t₁ ht₁ t₂ ht₂ hw12 ht11 ht12 ht21 ht22 _
    rw [unif01_p1_le_one_tenth hw₁ hw₂ ht₁ ht11 ht12]
    by_cases h_ord : t₂ < w₁ ∧ w₁ < w₂
    · have hQ₂_eq : {u₂ | Q₂ w₁ w₂ t₂ u₂} = {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} := by
        ext u₂; simp only [Set.mem_ofPred_eq, Q₂, h_ord, true_and]
      rw [hQ₂_eq, unif01_p2_ge_three_fifths_lt_cal hw₁ hw₂ ht₂ ht21 ht22 h_ord, mul_one]
      by_cases h1 : w₁ < t₁ ∧ w₂ < t₁
      · simp only [h1, h_ord.1, h_ord.2, ↓reduceIte, g, and_self]
        have ht1_ne : t₁ ≠ 0 := by linarith [ht₁.1]
        field_simp [ht1_ne]
      · have hg0 : g t₁ t₂ w₂ w₁ = 0 := by
          dsimp only [g]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1.trans h.2.2, h.2.2⟩ h1
        rw [hg0, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        ring
    · have hQ₂_empty : {u₂ | Q₂ w₁ w₂ t₂ u₂} = ∅ := by
        ext u₂
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Q₂]
        intro ⟨h1, h2, _⟩
        exact h_ord ⟨h1, h2⟩
      have hg0 : g t₁ t₂ w₂ w₁ = 0 := by
        dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ h_ord
      rw [hQ₂_empty, measureReal_empty, mul_zero, hg0, mul_zero]

/-- Appendix B.3 `\eqref{eq:prob3}` (`W₁ < T_{j₂} < W₂` component): equals `361 / 72000`. -/
theorem nonPRDS_prob_one_tenth_three_fifths_between_cal (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    (nonPRDSMeasure m).real
      {ω | (ω.1 0).1 < (ω.2.1 j₂).1 ∧ (ω.2.1 j₂).1 < (ω.1 1).1 ∧
        nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} = 361 / 72000 := by
  let Q₁ : ℝ → ℝ → ℝ → ℝ → Prop := fun w₁ w₂ t₁ u₁ ↦ nonPRDSCoordPVal w₁ w₂ t₁ u₁ ≤ 1 / 10
  let Q₂ : ℝ → ℝ → ℝ → ℝ → Prop := fun w₁ w₂ t₂ u₂ ↦
    w₁ < t₂ ∧ t₂ < w₂ ∧ 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂
  let g : ℝ → ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ w₂ w₁ ↦
    if w₁ < t₂ ∧ t₂ < w₂ ∧ w₂ < t₁ then
      (1 / 50 : ℝ) * (w₁ + w₂ + t₁) * (-3 * w₁ + 2 * w₂ + 2 * t₂)
    else 0
  have hQ₁ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    measurableSet_le measurable_nonPRDSCoordPVal measurable_const
  have hQ₂ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2} := by
    have hs : {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2} =
        {p : ℝ × ℝ × ℝ × ℝ | p.1 < p.2.2.1} ∩
          ({p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 < p.2.1} ∩
            {p : ℝ × ℝ × ℝ × ℝ | 3 / 5 ≤ nonPRDSCoordPVal p.1 p.2.1 p.2.2.1 p.2.2.2}) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Q₂]
    rw [hs]
    exact (measurableSet_lt measurable_fst
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).inter
      ((measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le measurable_const measurable_nonPRDSCoordPVal))
  have hpre :
      {ω | (ω.1 0).1 < (ω.2.1 j₂).1 ∧ (ω.2.1 j₂).1 < (ω.1 1).1 ∧
        nonPRDSPVal m ω j₁ ≤ 1 / 10 ∧ 3 / 5 ≤ nonPRDSPVal m ω j₂} =
      nonPRDSPairProj m j₁ j₂ ⁻¹'
        {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
          Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Q₁, Q₂, nonPRDSPairProj_def,
      nonPRDSPVal_eq_coordPVal]
    tauto
  rw [nonPRDS_measureReal_pairQ_eq_lintegral4 m hjne hQ₁ hQ₂ hpre (g := g)]
  · let P2 : ℝ → ℝ → ℝ → ℝ := fun t₁ t₂ w₂ ↦
      (1 / 400) + (1 / 400) * w₂ + (-1 / 50) * w₂ ^ 2 + (-1 / 200) * t₂ +
        (-1 / 50) * t₂ * w₂ + (1 / 25) * t₂ * w₂ ^ 2 + (3 / 100) * t₂ ^ 2 * w₂ +
        (3 / 400) * t₁ + (-1 / 50) * t₁ * w₂ + (-1 / 50) * t₁ * t₂ +
        (1 / 25) * t₁ * t₂ * w₂ + (1 / 100) * t₁ * t₂ ^ 2
    let P3 : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      (-1 / 400) * t₂ + (3 / 800) * t₂ ^ 2 + (1 / 60) * t₂ ^ 3 + (-17 / 600) * t₂ ^ 4 +
        (1 / 400) * t₁ + (-1 / 80) * t₁ * t₂ + (3 / 100) * t₁ * t₂ ^ 2 +
        (-3 / 100) * t₁ * t₂ ^ 3 + (7 / 800) * t₁ ^ 2 + (-3 / 100) * t₁ ^ 2 * t₂ +
        (1 / 40) * t₁ ^ 2 * t₂ ^ 2 + (-1 / 60) * t₁ ^ 3 + (1 / 30) * t₁ ^ 3 * t₂
    let P4 : ℝ → ℝ := fun t₁ ↦
      (7 / 96000) + (-3 / 6400) * t₁ + (-1 / 2400) * t₁ ^ 2 + (19 / 2400) * t₁ ^ 3 +
        (-7 / 400) * t₁ ^ 4 + (71 / 6000) * t₁ ^ 5
    refine toReal_lintegral4_nonPRDS_eval g P2 P3 P4 (361 / 72000) (by norm_num) ?_ ?_
      (by fun_prop) ?_ ?_ (by fun_prop) ?_ (by fun_prop) ?_
    · intro t₁ t₂ w₂ w₁ hnot; simp only [g]; split_ifs with h
      · exact absurd ⟨h.2.1.trans h.2.2, h.2.1, h.2.2⟩ hnot
      · rfl
    · intro t₁ ht₁ t₂ ht₂ _ w₂ hw₂
      have h_eq : ∀ w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ENNReal.ofReal (g t₁ t₂ w₂ w₁) =
          ENNReal.ofReal (if (1 / 2 : ℝ) < w₁ ∧ w₁ < t₂ then
            (1 / 50 : ℝ) * (w₁ + w₂ + t₁) * (-3 * w₁ + 2 * w₂ + 2 * t₂) else 0) := by
        intro w₁ hw₁
        by_cases hlt : w₁ < t₂
        · have hc : (1 / 2 : ℝ) < w₁ ∧ w₁ < t₂ := ⟨hw₁.1, hlt⟩
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlt, hw₂.1, hw₂.2⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        · have hng : ¬ (w₁ < t₂ ∧ t₂ < w₂ ∧ w₂ < t₁) := fun h ↦ hlt h.1
          have hnc : ¬ ((1 / 2 : ℝ) < w₁ ∧ w₁ < t₂) := fun h ↦ hlt h.2
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hng,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnc]
      rw [setLIntegral_congr_fun measurableSet_Ioc h_eq]
      refine lintegral_Ioc_ofReal_eq_Ioo (by norm_num) le_rfl ht₂.1.le (ht₂.2)
        (by continuity) ?_ ?_
      · intro w₁ hw₁
        have ht2_pos : 0 < t₂ := by linarith [ht₂.1]
        have hw2_pos : 0 < w₂ := by linarith [hw₂.1, ht2_pos]
        have hw1_pos : 0 ≤ w₁ := by linarith [hw₁.1]
        have ht1_pos : 0 < t₁ := by linarith [ht₁.1]
        have hlin : 0 ≤ -3 * w₁ + 2 * w₂ + 2 * t₂ := by linarith [hw₁.2, hw₂.1, ht2_pos]
        positivity
      · have h_p :
            (fun w₁ ↦ (1 / 50 : ℝ) * (w₁ + w₂ + t₁) * (-3 * w₁ + 2 * w₂ + 2 * t₂)) =
            fun w₁ ↦ ((1 / 50) * (w₂ + t₁) * (2 * w₂ + 2 * t₂)) +
              ((1 / 50) * (2 * w₂ + 2 * t₂ - 3 * (w₂ + t₁))) * w₁ +
              (-3 / 50) * w₁ ^ 2 + 0 * w₁ ^ 3 + 0 * w₁ ^ 4 + 0 * w₁ ^ 5 := by ext w₁; ring
        rw [h_p, intervalIntegral_poly5]; simp only [P2]; ring
    · intro t₁ ht₁ t₂ ht₂ w₂ hw₂
      have h_p :
          (fun w₁ ↦ (1 / 50 : ℝ) * (w₁ + w₂ + t₁) * (-3 * w₁ + 2 * w₂ + 2 * t₂)) =
          fun w₁ ↦ ((1 / 50) * (w₂ + t₁) * (2 * w₂ + 2 * t₂)) +
            ((1 / 50) * (2 * w₂ + 2 * t₂ - 3 * (w₂ + t₁))) * w₁ +
            (-3 / 50) * w₁ ^ 2 + 0 * w₁ ^ 3 + 0 * w₁ ^ 4 + 0 * w₁ ^ 5 := by ext w₁; ring
      have h_int : ∫ w₁ in (1 / 2 : ℝ)..t₂,
          (1 / 50 : ℝ) * (w₁ + w₂ + t₁) * (-3 * w₁ + 2 * w₂ + 2 * t₂) = P2 t₁ t₂ w₂ := by
        rw [h_p, intervalIntegral_poly5]; simp only [P2]; ring
      rw [← h_int]
      refine intervalIntegral.integral_nonneg ht₂.1 fun w₁ hw₁ ↦ ?_
      have ht2_pos : 0 < t₂ := by linarith [ht₂.1]
      have hw2_pos : 0 ≤ w₂ := by linarith [hw₂.1, ht2_pos]
      have hw1_pos : 0 ≤ w₁ := by linarith [hw₁.1]
      have ht1_pos : 0 < t₁ := by linarith [ht₁.1]
      have hlin : 0 ≤ -3 * w₁ + 2 * w₂ + 2 * t₂ := by linarith [hw₁.2, hw₂.1, ht2_pos]
      positivity
    · intro t₁ t₂
      have h_p : (fun w₂ ↦ P2 t₁ t₂ w₂) =
          fun w₂ ↦ ((1 / 400) - (1 / 200) * t₂ + (3 / 400) * t₁ - (1 / 50) * t₁ * t₂ +
              (1 / 100) * t₁ * t₂ ^ 2) +
            ((1 / 400) - (1 / 50) * t₂ + (3 / 100) * t₂ ^ 2 - (1 / 50) * t₁ +
              (1 / 25) * t₁ * t₂) * w₂ +
            ((-1 / 50) + (1 / 25) * t₂) * w₂ ^ 2 + 0 * w₂ ^ 3 +
            0 * w₂ ^ 4 + 0 * w₂ ^ 5 := by ext w₂; simp only [P2]; ring
      rw [h_p, intervalIntegral_poly5]; simp only [P3]; ring
    · intro t₁
      have h_p : (fun t₂ ↦ P3 t₁ t₂) =
          fun t₂ ↦ ((1 / 400) * t₁ + (7 / 800) * t₁ ^ 2 - (1 / 60) * t₁ ^ 3) +
            ((-1 / 400) - (1 / 80) * t₁ - (3 / 100) * t₁ ^ 2 + (1 / 30) * t₁ ^ 3) * t₂ +
            ((3 / 800) + (3 / 100) * t₁ + (1 / 40) * t₁ ^ 2) * t₂ ^ 2 +
            ((1 / 60) - (3 / 100) * t₁) * t₂ ^ 3 + (-17 / 600) * t₂ ^ 4 + 0 * t₂ ^ 5 := by
        ext t₂; simp only [P3]; ring
      rw [h_p, intervalIntegral_poly5]; simp only [P4]; ring
    · rw [show P4 = fun t₁ ↦ (7 / 96000) + (-3 / 6400) * t₁ + (-1 / 2400) * t₁ ^ 2 +
        (19 / 2400) * t₁ ^ 3 + (-7 / 400) * t₁ ^ 4 + (71 / 6000) * t₁ ^ 5 from rfl,
        intervalIntegral_poly5]
      norm_num
  · intro w₁ hw₁ w₂ hw₂ t₁ ht₁ t₂ ht₂ hw12 ht11 ht12 ht21 ht22 _
    rw [unif01_p1_le_one_tenth hw₁ hw₂ ht₁ ht11 ht12]
    by_cases h_ord : w₁ < t₂ ∧ t₂ < w₂
    · have hQ₂_eq : {u₂ | Q₂ w₁ w₂ t₂ u₂} = {u₂ | 3 / 5 ≤ nonPRDSCoordPVal w₁ w₂ t₂ u₂} := by
        ext u₂; simp only [Set.mem_ofPred_eq, Q₂, h_ord, true_and]
      rw [hQ₂_eq, unif01_p2_ge_three_fifths_between_cal hw₁ hw₂ ht₂ ht21 ht22 h_ord]
      by_cases h1 : w₁ < t₁ ∧ w₂ < t₁
      · simp only [h1, h_ord.1, h_ord.2, ↓reduceIte, g, and_self]
        have ht1_ne : t₁ ≠ 0 := by linarith [ht₁.1]
        have ht2_ne : t₂ ≠ 0 := by linarith [ht₂.1]
        field_simp [ht1_ne, ht2_ne]
        ring
      · have hg0 : g t₁ t₂ w₂ w₁ = 0 := by
          dsimp only [g]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1.trans (h.2.1.trans h.2.2), h.2.2⟩ h1
        rw [hg0, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        ring
    · have hQ₂_empty : {u₂ | Q₂ w₁ w₂ t₂ u₂} = ∅ := by
        ext u₂
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Q₂]
        intro ⟨h1, h2, _⟩
        exact h_ord ⟨h1, h2⟩
      have hg0 : g t₁ t₂ w₂ w₁ = 0 := by
        dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ h_ord
      rw [hQ₂_empty, measureReal_empty, mul_zero, hg0, mul_zero]

end ExactIntegrals

end Papers.arxiv_2307_09291
