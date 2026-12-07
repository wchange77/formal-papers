module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Y. Cheung, Tucker J. Netherton,
   Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan, "Bias-Aware Conformal Prediction
   for Metric-Based Imaging Pipelines", arXiv:2410.05263 (v2), https://arxiv.org/abs/2410.05263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05263.Quantiles

import Mathlib.Tactic.Linarith

/-!
# Symmetric and Asymmetric Split Conformal Interval Lengths under Bias

This module formalizes Section 3 (Theoretical Analysis) of `arXiv:2410.05263v2`
(`notemplate.tex`), analyzing how a constant additive prediction bias `b ∈ ℝ` affects the lengths of
symmetrically and asymmetrically adjusted split conformal prediction intervals for canonical
translation-equivariant adjustment pairs `(f_lo, f_hi)` (covering both `L_1` absolute residual and
Conformalized Quantile Regression (CQR) non-conformity scores).

## Main declarations

- `Papers.arxiv_2410_05263.IsTranslationEquivariant`: translation-equivariance predicate
  `f (shift b yhat) = f yhat + b`, instantiated for point predictions (`id` on `ℝ`) and ensemble
  quantile predictions (`empiricalQuantile` on `Fin m → ℝ`).
- `Papers.arxiv_2410_05263.symScore`, `Papers.arxiv_2410_05263.symAdjustment`,
  `Papers.arxiv_2410_05263.symInterval`, `Papers.arxiv_2410_05263.symLength`,
  `Papers.arxiv_2410_05263.symLengthOfCal`: canonical symmetric non-conformity score, quantile
  adjustment, prediction interval, and interval length.
- `Papers.arxiv_2410_05263.asymScoreLo`, `Papers.arxiv_2410_05263.asymScoreHi`,
  `Papers.arxiv_2410_05263.asymAdjustmentLo`, `Papers.arxiv_2410_05263.asymAdjustmentHi`,
  `Papers.arxiv_2410_05263.asymInterval`, `Papers.arxiv_2410_05263.asymLength`,
  `Papers.arxiv_2410_05263.asymLengthOfCal`: canonical asymmetric non-conformity scores,
  adjustments, prediction interval, and interval length.
- `Papers.arxiv_2410_05263.symLength_biased_le` (Proposition 1): upper bound
  `L_{sym}(\hat{Y}_{n+1}^b) ≤ L_{sym}(\hat{Y}_{n+1}^0) + 2 |b|`, with `L_1` and CQR
  specializations.
- `Papers.arxiv_2410_05263.asymLength_biased_eq` (Proposition 2): exact bias-invariance
  `L_{asym}(\hat{Y}_{n+1}^b) = L_{asym}(\hat{Y}_{n+1}^0)` (and interval invariance
  `asymInterval_biased_eq`), with `L_1` and CQR specializations.
- `Papers.arxiv_2410_05263.asymLength_le_symLength_imp` (Corollary 1),
  `Papers.arxiv_2410_05263.asymLength_le_symLength_of_largeBias`,
  `Papers.arxiv_2410_05263.asymLength_le_symLength_of_lowerSym`: necessary condition of
  Corollary 1 and supplementary sufficient conditions under which asymmetrically adjusted intervals
  are no longer than symmetrically adjusted intervals.

## Source correspondence

From `notemplate.tex` (`arXiv:2410.05263v2`):

- Section 3 (Theoretical Analysis, canonical symmetric formulation): `IsTranslationEquivariant`,
  `symScore`, `symAdjustment`, `symInterval`, `symLength`, `symLengthOfCal`, `symScore_id_eq_abs`.
- Section 3 (Proposition 1): `symLength_biased_le`, `symLength_l1_biased_le`,
  `symLength_cqr_biased_le`.
- Section 3 (canonical asymmetric formulation and Proposition 2): `asymScoreLo`, `asymScoreHi`,
  `asymAdjustmentLo`, `asymAdjustmentHi`, `asymInterval`, `asymLength`, `asymLengthOfCal`,
  `asymInterval_biased_eq`, `asymLength_biased_eq`, `asymLength_l1_biased_eq`,
  `asymLength_cqr_biased_eq`.
- Section 3 (Corollary 1 and supplementary sufficient conditions): `asymLength_le_symLength_imp`
  (Corollary 1), `asymLength_le_symLength_of_largeBias`, `asymLength_le_symLength_of_lowerSym`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05263

open Finset

/-! ### Translation-equivariant adjustment functions -/

/-- Translation equivariance of an adjustment functional `f : P → ℝ` with respect to an additive
bias shift action `shift : ℝ → P → P`: `f (shift b yhat) = f yhat + b`. -/
def IsTranslationEquivariant {P : Type*} (shift : ℝ → P → P) (f : P → ℝ) : Prop :=
  ∀ (yhat : P) (b : ℝ), f (shift b yhat) = f yhat + b

/-- Unfolding lemma for `IsTranslationEquivariant`. -/
theorem isTranslationEquivariant_def {P : Type*} (shift : ℝ → P → P) (f : P → ℝ) :
    IsTranslationEquivariant shift f ↔ ∀ (yhat : P) (b : ℝ), f (shift b yhat) = f yhat + b :=
  Iff.rfl

/-- Point-prediction identity adjustments `(id : ℝ → ℝ)` are translation-equivariant under
`fun b yhat ↦ yhat + b`. -/
theorem isTranslationEquivariant_id :
    IsTranslationEquivariant (fun b (yhat : ℝ) ↦ yhat + b) id :=
  fun _ _ ↦ rfl

/-- Empirical quantile adjustments on sample sets `Fin m → ℝ` (`0 < m`) are
translation-equivariant under coordinatewise addition `fun b v j ↦ v j + b`. -/
theorem isTranslationEquivariant_empiricalQuantile {m : ℕ} (hm : 0 < m) (p : ℝ) :
    IsTranslationEquivariant (fun b (v : Fin m → ℝ) j ↦ v j + b)
      (fun v ↦ empiricalQuantile hm v p) :=
  fun v b ↦ empiricalQuantile_add_const hm v b p

/-! ### Canonical symmetric non-conformity score, adjustment, and interval length -/

/-- Canonical symmetric non-conformity score `max (f_lo yhat - y) (y - f_hi yhat)`
(Section 3, canonical symmetric formulation). -/
def symScore {P : Type*} (f_lo f_hi : P → ℝ) (yhat : P) (y : ℝ) : ℝ :=
  max (f_lo yhat - y) (y - f_hi yhat)

/-- Unfolding lemma for `symScore`. -/
theorem symScore_def {P : Type*} (f_lo f_hi : P → ℝ) (yhat : P) (y : ℝ) :
    symScore f_lo f_hi yhat y = max (f_lo yhat - y) (y - f_hi yhat) :=
  rfl

/-- For `f_lo = f_hi = id` on `ℝ`, `symScore` reduces to the `L_1` absolute residual
`|y - yhat|`. -/
@[simp]
theorem symScore_id_eq_abs (yhat y : ℝ) :
    symScore id id yhat y = |y - yhat| := by
  rw [symScore_def, id_eq, max_comm, abs_eq_max_neg]
  congr 1
  ring

/-- Symmetric conformal quantile adjustment `q = Q_{1 - \hat{\alpha}}(\{s_i\}_{i=1}^n)` on a
nonempty calibration set (`0 < n`). -/
def symAdjustment {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α : ℝ) : ℝ :=
  empiricalQuantile hn (fun i ↦ symScore f_lo f_hi (Yhat i) (Y i))
    (1 - adjustedMiscoverage α n)

/-- Unfolding lemma for `symAdjustment`. -/
theorem symAdjustment_def {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α : ℝ) :
    symAdjustment hn f_lo f_hi Yhat Y α =
      empiricalQuantile hn (fun i ↦ symScore f_lo f_hi (Yhat i) (Y i))
        (1 - adjustedMiscoverage α n) :=
  rfl

/-- Symmetrically adjusted prediction interval `[f_lo(\hat{y}) - q, f_hi(\hat{y}) + q]`. -/
def symInterval {P : Type*} (f_lo f_hi : P → ℝ) (q : ℝ) (yhat_test : P) : Set ℝ :=
  Set.Icc (f_lo yhat_test - q) (f_hi yhat_test + q)

/-- Unfolding lemma for `symInterval`. -/
theorem symInterval_def {P : Type*} (f_lo f_hi : P → ℝ) (q : ℝ) (yhat_test : P) :
    symInterval f_lo f_hi q yhat_test = Set.Icc (f_lo yhat_test - q) (f_hi yhat_test + q) :=
  rfl

/-- Symmetrically adjusted prediction interval length `f_hi(\hat{y}) - f_lo(\hat{y}) + 2 q`. -/
def symLength {P : Type*} (f_lo f_hi : P → ℝ) (q : ℝ) (yhat_test : P) : ℝ :=
  f_hi yhat_test - f_lo yhat_test + 2 * q

/-- Unfolding lemma for `symLength`. -/
theorem symLength_def {P : Type*} (f_lo f_hi : P → ℝ) (q : ℝ) (yhat_test : P) :
    symLength f_lo f_hi q yhat_test = f_hi yhat_test - f_lo yhat_test + 2 * q :=
  rfl

/-- End-to-end symmetrically adjusted interval length calibrated on `(Yhat, Y)` at miscoverage
level `α` and evaluated at test prediction `yhat_test`. -/
def symLengthOfCal {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α : ℝ) (yhat_test : P) : ℝ :=
  symLength f_lo f_hi (symAdjustment hn f_lo f_hi Yhat Y α) yhat_test

/-- Unfolding lemma for `symLengthOfCal`. -/
theorem symLengthOfCal_def {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α : ℝ) (yhat_test : P) :
    symLengthOfCal hn f_lo f_hi Yhat Y α yhat_test =
      symLength f_lo f_hi (symAdjustment hn f_lo f_hi Yhat Y α) yhat_test :=
  rfl

/-! ### Canonical asymmetric non-conformity scores, adjustments, and interval length -/

/-- Canonical lower asymmetric non-conformity score `f_lo(\hat{y}) - y`
(Section 3, canonical asymmetric formulation). -/
def asymScoreLo {P : Type*} (f_lo : P → ℝ) (yhat : P) (y : ℝ) : ℝ :=
  f_lo yhat - y

/-- Unfolding lemma for `asymScoreLo`. -/
theorem asymScoreLo_def {P : Type*} (f_lo : P → ℝ) (yhat : P) (y : ℝ) :
    asymScoreLo f_lo yhat y = f_lo yhat - y :=
  rfl

/-- Canonical upper asymmetric non-conformity score `y - f_hi(\hat{y})`
(Section 3, canonical asymmetric formulation). -/
def asymScoreHi {P : Type*} (f_hi : P → ℝ) (yhat : P) (y : ℝ) : ℝ :=
  y - f_hi yhat

/-- Unfolding lemma for `asymScoreHi`. -/
theorem asymScoreHi_def {P : Type*} (f_hi : P → ℝ) (yhat : P) (y : ℝ) :
    asymScoreHi f_hi yhat y = y - f_hi yhat :=
  rfl

/-- Lower asymmetric quantile adjustment
`q_{lo} = Q_{1 - \hat{\alpha}_{lo}}(\{s_{i,lo}\}_{i=1}^n)`. -/
def asymAdjustmentLo {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo : ℝ) : ℝ :=
  empiricalQuantile hn (fun i ↦ asymScoreLo f_lo (Yhat i) (Y i))
    (1 - adjustedMiscoverage α_lo n)

/-- Unfolding lemma for `asymAdjustmentLo`. -/
theorem asymAdjustmentLo_def {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo : ℝ) :
    asymAdjustmentLo hn f_lo Yhat Y α_lo =
      empiricalQuantile hn (fun i ↦ asymScoreLo f_lo (Yhat i) (Y i))
        (1 - adjustedMiscoverage α_lo n) :=
  rfl

/-- Upper asymmetric quantile adjustment
`q_{hi} = Q_{1 - \hat{\alpha}_{hi}}(\{s_{i,hi}\}_{i=1}^n)`. -/
def asymAdjustmentHi {P : Type*} {n : ℕ} (hn : 0 < n) (f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_hi : ℝ) : ℝ :=
  empiricalQuantile hn (fun i ↦ asymScoreHi f_hi (Yhat i) (Y i))
    (1 - adjustedMiscoverage α_hi n)

/-- Unfolding lemma for `asymAdjustmentHi`. -/
theorem asymAdjustmentHi_def {P : Type*} {n : ℕ} (hn : 0 < n) (f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_hi : ℝ) :
    asymAdjustmentHi hn f_hi Yhat Y α_hi =
      empiricalQuantile hn (fun i ↦ asymScoreHi f_hi (Yhat i) (Y i))
        (1 - adjustedMiscoverage α_hi n) :=
  rfl

/-- Asymmetrically adjusted prediction interval
`[f_lo(\hat{y}) - q_{lo}, f_hi(\hat{y}) + q_{hi}]`. -/
def asymInterval {P : Type*} (f_lo f_hi : P → ℝ) (q_lo q_hi : ℝ) (yhat_test : P) : Set ℝ :=
  Set.Icc (f_lo yhat_test - q_lo) (f_hi yhat_test + q_hi)

/-- Unfolding lemma for `asymInterval`. -/
theorem asymInterval_def {P : Type*} (f_lo f_hi : P → ℝ) (q_lo q_hi : ℝ) (yhat_test : P) :
    asymInterval f_lo f_hi q_lo q_hi yhat_test =
      Set.Icc (f_lo yhat_test - q_lo) (f_hi yhat_test + q_hi) :=
  rfl

/-- Asymmetrically adjusted prediction interval length
`f_hi(\hat{y}) - f_lo(\hat{y}) + q_{hi} + q_{lo}`. -/
def asymLength {P : Type*} (f_lo f_hi : P → ℝ) (q_lo q_hi : ℝ) (yhat_test : P) : ℝ :=
  f_hi yhat_test - f_lo yhat_test + q_hi + q_lo

/-- Unfolding lemma for `asymLength`. -/
theorem asymLength_def {P : Type*} (f_lo f_hi : P → ℝ) (q_lo q_hi : ℝ) (yhat_test : P) :
    asymLength f_lo f_hi q_lo q_hi yhat_test = f_hi yhat_test - f_lo yhat_test + q_hi + q_lo :=
  rfl

/-- End-to-end asymmetrically adjusted interval length calibrated on `(Yhat, Y)` at miscoverage
levels `(α_lo, α_hi)` and evaluated at test prediction `yhat_test`. -/
def asymLengthOfCal {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo α_hi : ℝ) (yhat_test : P) : ℝ :=
  asymLength f_lo f_hi
    (asymAdjustmentLo hn f_lo Yhat Y α_lo)
    (asymAdjustmentHi hn f_hi Yhat Y α_hi)
    yhat_test

/-- Unfolding lemma for `asymLengthOfCal`. -/
theorem asymLengthOfCal_def {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo α_hi : ℝ) (yhat_test : P) :
    asymLengthOfCal hn f_lo f_hi Yhat Y α_lo α_hi yhat_test =
      asymLength f_lo f_hi
        (asymAdjustmentLo hn f_lo Yhat Y α_lo)
        (asymAdjustmentHi hn f_hi Yhat Y α_hi)
        yhat_test :=
  rfl

/-! ### Proposition 1: Upper bound on symmetrically adjusted interval lengths under bias -/

/-- Pointwise symmetric non-conformity score bound under additive bias `b`:
`s^b ≤ s^0 + |b|`. -/
theorem symScore_biased_le {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    (yhat : P) (y b : ℝ) :
    symScore f_lo f_hi (shift b yhat) y ≤ symScore f_lo f_hi yhat y + |b| := by
  rw [symScore_def, symScore_def, hlo yhat b, hhi yhat b]
  refine max_le ?_ ?_
  · have hb : b ≤ |b| := le_abs_self b
    have h1 : f_lo yhat - y ≤ max (f_lo yhat - y) (y - f_hi yhat) := le_max_left _ _
    linarith
  · have hb : -b ≤ |b| := neg_le_abs b
    have h2 : y - f_hi yhat ≤ max (f_lo yhat - y) (y - f_hi yhat) := le_max_right _ _
    linarith

/-- Negative-bias regime decomposition: when the upper-tail residual dominates
(`f_lo (\hat{y}^b) - y ≤ y - f_hi (\hat{y}^b)`), the symmetric score equals
`s_{hi}^0 - b ≤ s^0 - b`. -/
theorem symScore_neg_bias_eq_and_le {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hhi : IsTranslationEquivariant shift f_hi)
    (yhat : P) (y b : ℝ)
    (hdom : f_lo (shift b yhat) - y ≤ y - f_hi (shift b yhat)) :
    symScore f_lo f_hi (shift b yhat) y = y - f_hi yhat - b ∧
      symScore f_lo f_hi (shift b yhat) y ≤ symScore f_lo f_hi yhat y - b := by
  rw [symScore_def, max_eq_right hdom, hhi yhat b]
  refine ⟨by ring, ?_⟩
  have h2 : y - f_hi yhat ≤ symScore f_lo f_hi yhat y := le_max_right _ _
  linarith

/-- Positive-bias regime decomposition: when the lower-tail residual dominates
(`y - f_hi (\hat{y}^b) ≤ f_lo (\hat{y}^b) - y`), the symmetric score equals
`s_{lo}^0 + b ≤ s^0 + b`. -/
theorem symScore_pos_bias_eq_and_le {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo)
    (yhat : P) (y b : ℝ)
    (hdom : y - f_hi (shift b yhat) ≤ f_lo (shift b yhat) - y) :
    symScore f_lo f_hi (shift b yhat) y = f_lo yhat - y + b ∧
      symScore f_lo f_hi (shift b yhat) y ≤ symScore f_lo f_hi yhat y + b := by
  rw [symScore_def, max_eq_left hdom, hlo yhat b]
  refine ⟨by ring, ?_⟩
  have h1 : f_lo yhat - y ≤ symScore f_lo f_hi yhat y := le_max_left _ _
  linarith

/-- Symmetric quantile adjustment upper bound under bias `b`: `q^b ≤ q^0 + |b|`. -/
theorem symAdjustment_biased_le {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ) (α b : ℝ) :
    symAdjustment hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α ≤
      symAdjustment hn f_lo f_hi Yhat Y α + |b| := by
  rw [symAdjustment_def, symAdjustment_def, ← empiricalQuantile_add_const hn]
  exact empiricalQuantile_mono hn (fun i ↦ symScore_biased_le hlo hhi (Yhat i) (Y i) b) _

/-- **Proposition 1**: under a constant additive prediction bias `b ∈ ℝ`, the
symmetrically adjusted split conformal prediction interval length satisfies
`L_{sym}(\hat{Y}_{n+1}^b) ≤ L_{sym}(\hat{Y}_{n+1}^0) + 2 |b|`. -/
theorem symLength_biased_le {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ) (α b : ℝ) (yhat_test : P) :
    symLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α (shift b yhat_test) ≤
      symLengthOfCal hn f_lo f_hi Yhat Y α yhat_test + 2 * |b| := by
  rw [symLengthOfCal_def, symLengthOfCal_def, symLength_def, symLength_def,
    hhi yhat_test b, hlo yhat_test b]
  have hq := symAdjustment_biased_le hlo hhi hn Yhat Y α b
  linarith

/-- Specialization of Proposition 1 to the `L_1` absolute-residual non-conformity score. -/
theorem symLength_l1_biased_le {n : ℕ} (hn : 0 < n) (Yhat : Fin n → ℝ) (Y : Fin n → ℝ)
    (α b yhat_test : ℝ) :
    symLengthOfCal hn id id (fun i ↦ Yhat i + b) Y α (yhat_test + b) ≤
      symLengthOfCal hn id id Yhat Y α yhat_test + 2 * |b| :=
  symLength_biased_le isTranslationEquivariant_id isTranslationEquivariant_id
    hn Yhat Y α b yhat_test

/-- Specialization of Proposition 1 to the Conformalized Quantile Regression (CQR) non-conformity
score on sample sets of size `m > 0`. -/
theorem symLength_cqr_biased_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (Yhat : Fin n → Fin m → ℝ) (Y : Fin n → ℝ) (α α_lo α_hi b : ℝ) (yhat_test : Fin m → ℝ) :
    symLengthOfCal hn (fun v ↦ empiricalQuantile hm v α_lo)
        (fun v ↦ empiricalQuantile hm v (1 - α_hi))
        (fun i j ↦ Yhat i j + b) Y α (fun j ↦ yhat_test j + b) ≤
      symLengthOfCal hn (fun v ↦ empiricalQuantile hm v α_lo)
        (fun v ↦ empiricalQuantile hm v (1 - α_hi))
        Yhat Y α yhat_test + 2 * |b| :=
  symLength_biased_le (isTranslationEquivariant_empiricalQuantile hm α_lo)
    (isTranslationEquivariant_empiricalQuantile hm (1 - α_hi)) hn Yhat Y α b yhat_test

/-! ### Proposition 2: Bias-independence of asymmetrically adjusted interval lengths -/

/-- Lower asymmetric non-conformity score shifts by `+b` under additive bias `b`. -/
@[simp]
theorem asymScoreLo_biased_eq {P : Type*} {shift : ℝ → P → P} {f_lo : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (yhat : P) (y b : ℝ) :
    asymScoreLo f_lo (shift b yhat) y = asymScoreLo f_lo yhat y + b := by
  rw [asymScoreLo_def, asymScoreLo_def, hlo yhat b]
  ring

/-- Upper asymmetric non-conformity score shifts by `-b` under additive bias `b`. -/
@[simp]
theorem asymScoreHi_biased_eq {P : Type*} {shift : ℝ → P → P} {f_hi : P → ℝ}
    (hhi : IsTranslationEquivariant shift f_hi) (yhat : P) (y b : ℝ) :
    asymScoreHi f_hi (shift b yhat) y = asymScoreHi f_hi yhat y - b := by
  rw [asymScoreHi_def, asymScoreHi_def, hhi yhat b]
  ring

/-- Lower asymmetric adjustment shifts by `+b` under additive bias `b`. -/
@[simp]
theorem asymAdjustmentLo_biased_eq {P : Type*} {shift : ℝ → P → P} {f_lo : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo b : ℝ) :
    asymAdjustmentLo hn f_lo (fun i ↦ shift b (Yhat i)) Y α_lo =
      asymAdjustmentLo hn f_lo Yhat Y α_lo + b := by
  simp only [asymAdjustmentLo_def, asymScoreLo_biased_eq hlo, empiricalQuantile_add_const]

/-- Upper asymmetric adjustment shifts by `-b` under additive bias `b`. -/
@[simp]
theorem asymAdjustmentHi_biased_eq {P : Type*} {shift : ℝ → P → P} {f_hi : P → ℝ}
    (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_hi b : ℝ) :
    asymAdjustmentHi hn f_hi (fun i ↦ shift b (Yhat i)) Y α_hi =
      asymAdjustmentHi hn f_hi Yhat Y α_hi - b := by
  simp only [asymAdjustmentHi_def, asymScoreHi_biased_eq hhi, empiricalQuantile_sub_const]

/-- Exact invariance of the asymmetrically adjusted prediction interval itself under bias `b`. -/
theorem asymInterval_biased_eq {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo α_hi b : ℝ) (yhat_test : P) :
    asymInterval f_lo f_hi
        (asymAdjustmentLo hn f_lo (fun i ↦ shift b (Yhat i)) Y α_lo)
        (asymAdjustmentHi hn f_hi (fun i ↦ shift b (Yhat i)) Y α_hi)
        (shift b yhat_test) =
      asymInterval f_lo f_hi
        (asymAdjustmentLo hn f_lo Yhat Y α_lo)
        (asymAdjustmentHi hn f_hi Yhat Y α_hi)
        yhat_test := by
  rw [asymInterval_def, asymInterval_def, hlo yhat_test b, hhi yhat_test b,
    asymAdjustmentLo_biased_eq hlo hn Yhat Y α_lo b,
    asymAdjustmentHi_biased_eq hhi hn Yhat Y α_hi b]
  congr 1 <;> ring

/-- **Proposition 2**: under a constant additive prediction bias
`b ∈ ℝ`, the asymmetrically adjusted split conformal prediction interval length is completely
invariant to `b`: `L_{asym}(\hat{Y}_{n+1}^b) = L_{asym}(\hat{Y}_{n+1}^0)`. -/
theorem asymLength_biased_eq {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ) (α_lo α_hi b : ℝ) (yhat_test : P) :
    asymLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α_lo α_hi (shift b yhat_test) =
      asymLengthOfCal hn f_lo f_hi Yhat Y α_lo α_hi yhat_test := by
  rw [asymLengthOfCal_def, asymLengthOfCal_def, asymLength_def, asymLength_def,
    hlo yhat_test b, hhi yhat_test b,
    asymAdjustmentLo_biased_eq hlo hn Yhat Y α_lo b,
    asymAdjustmentHi_biased_eq hhi hn Yhat Y α_hi b]
  ring

/-- Specialization of Proposition 2 to the `L_1` absolute-residual non-conformity score. -/
theorem asymLength_l1_biased_eq {n : ℕ} (hn : 0 < n) (Yhat : Fin n → ℝ) (Y : Fin n → ℝ)
    (α_lo α_hi b yhat_test : ℝ) :
    asymLengthOfCal hn id id (fun i ↦ Yhat i + b) Y α_lo α_hi (yhat_test + b) =
      asymLengthOfCal hn id id Yhat Y α_lo α_hi yhat_test :=
  asymLength_biased_eq isTranslationEquivariant_id isTranslationEquivariant_id
    hn Yhat Y α_lo α_hi b yhat_test

/-- Specialization of Proposition 2 to the Conformalized Quantile Regression (CQR) non-conformity
score on sample sets of size `m > 0`. -/
theorem asymLength_cqr_biased_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (Yhat : Fin n → Fin m → ℝ) (Y : Fin n → ℝ) (α_lo α_hi b : ℝ) (yhat_test : Fin m → ℝ) :
    asymLengthOfCal hn (fun v ↦ empiricalQuantile hm v α_lo)
        (fun v ↦ empiricalQuantile hm v (1 - α_hi))
        (fun i j ↦ Yhat i j + b) Y α_lo α_hi (fun j ↦ yhat_test j + b) =
      asymLengthOfCal hn (fun v ↦ empiricalQuantile hm v α_lo)
        (fun v ↦ empiricalQuantile hm v (1 - α_hi))
        Yhat Y α_lo α_hi yhat_test :=
  asymLength_biased_eq (isTranslationEquivariant_empiricalQuantile hm α_lo)
    (isTranslationEquivariant_empiricalQuantile hm (1 - α_hi))
    hn Yhat Y α_lo α_hi b yhat_test

/-! ### Corollary 1: Comparison of symmetric and asymmetric interval lengths under bias -/

/-- **Corollary 1 (Necessary condition)**: whenever the
asymmetrically adjusted interval length is at most the symmetrically adjusted interval length
under bias `b`, the bias magnitude satisfies
`2 |b| ≥ L_{asym}(\hat{Y}_{n+1}^0) - L_{sym}(\hat{Y}_{n+1}^0)`. -/
theorem asymLength_le_symLength_imp {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ)
    (α α_lo α_hi b : ℝ) (yhat_test : P)
    (hle : asymLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α_lo α_hi (shift b yhat_test) ≤
      symLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α (shift b yhat_test)) :
    asymLengthOfCal hn f_lo f_hi Yhat Y α_lo α_hi yhat_test -
      symLengthOfCal hn f_lo f_hi Yhat Y α yhat_test ≤ 2 * |b| := by
  have hasym := asymLength_biased_eq hlo hhi hn Yhat Y α_lo α_hi b yhat_test
  have hsym := symLength_biased_le hlo hhi hn Yhat Y α b yhat_test
  linarith

/-- **Supplementary sufficient condition in the large-bias regime**: when the symmetric
adjustment saturates its upper bound `L_{sym}(\hat{Y}_{n+1}^b) = L_{sym}(\hat{Y}_{n+1}^0) + 2 |b|`,
the threshold `2 |b| ≥ L_{asym}(\hat{Y}_{n+1}^0) - L_{sym}(\hat{Y}_{n+1}^0)` guarantees
`L_{asym}(\hat{Y}_{n+1}^b) ≤ L_{sym}(\hat{Y}_{n+1}^b)`. -/
theorem asymLength_le_symLength_of_largeBias {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ)
    (α α_lo α_hi b : ℝ) (yhat_test : P)
    (hlarge : symLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α (shift b yhat_test) =
      symLengthOfCal hn f_lo f_hi Yhat Y α yhat_test + 2 * |b|)
    (hcond : asymLengthOfCal hn f_lo f_hi Yhat Y α_lo α_hi yhat_test -
      symLengthOfCal hn f_lo f_hi Yhat Y α yhat_test ≤ 2 * |b|) :
    asymLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α_lo α_hi (shift b yhat_test) ≤
      symLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α (shift b yhat_test) := by
  have hasym := asymLength_biased_eq hlo hhi hn Yhat Y α_lo α_hi b yhat_test
  linarith

/-- Lower-envelope symmetric non-conformity score `min (f_lo \hat{y} - y) (y - f_hi \hat{y})`,
providing an unconditional lower bound `s^b ≥ \underline{s}^0 + |b|` for all `b ∈ ℝ`. -/
def lowerSymScore {P : Type*} (f_lo f_hi : P → ℝ) (yhat : P) (y : ℝ) : ℝ :=
  min (f_lo yhat - y) (y - f_hi yhat)

/-- Unconditional lower-envelope symmetric interval length at `b = 0`. -/
def lowerSymLengthOfCal {P : Type*} {n : ℕ} (hn : 0 < n) (f_lo f_hi : P → ℝ)
    (Yhat : Fin n → P) (Y : Fin n → ℝ) (α : ℝ) (yhat_test : P) : ℝ :=
  symLength f_lo f_hi
    (empiricalQuantile hn (fun i ↦ lowerSymScore f_lo f_hi (Yhat i) (Y i))
      (1 - adjustedMiscoverage α n))
    yhat_test

/-- **Unconditional sufficient condition for
`L_{asym}(\hat{Y}_{n+1}^b) ≤ L_{sym}(\hat{Y}_{n+1}^b)`**:
because `max (u + b) (v - b) ≥ min u v + |b|` for every `u, v, b ∈ ℝ`, the threshold
`2 |b| ≥ L_{asym}(\hat{Y}_{n+1}^0) - \underline{L}_{sym}(\hat{Y}_{n+1}^0)` guarantees
`L_{asym}(\hat{Y}_{n+1}^b) ≤ L_{sym}(\hat{Y}_{n+1}^b)` for every `b ∈ ℝ` without any
large-bias side hypothesis. -/
theorem asymLength_le_symLength_of_lowerSym {P : Type*} {shift : ℝ → P → P} {f_lo f_hi : P → ℝ}
    (hlo : IsTranslationEquivariant shift f_lo) (hhi : IsTranslationEquivariant shift f_hi)
    {n : ℕ} (hn : 0 < n) (Yhat : Fin n → P) (Y : Fin n → ℝ)
    (α α_lo α_hi b : ℝ) (yhat_test : P)
    (hcond : asymLengthOfCal hn f_lo f_hi Yhat Y α_lo α_hi yhat_test -
      lowerSymLengthOfCal hn f_lo f_hi Yhat Y α yhat_test ≤ 2 * |b|) :
    asymLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α_lo α_hi (shift b yhat_test) ≤
      symLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α (shift b yhat_test) := by
  have hscore_ge : ∀ i,
      lowerSymScore f_lo f_hi (Yhat i) (Y i) + |b| ≤
        symScore f_lo f_hi (shift b (Yhat i)) (Y i) := by
    intro i
    rw [lowerSymScore, symScore_def, hlo (Yhat i) b, hhi (Yhat i) b]
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb]
      have hmin := min_le_left (f_lo (Yhat i) - Y i) (Y i - f_hi (Yhat i))
      have hmax := le_max_left (f_lo (Yhat i) + b - Y i) (Y i - (f_hi (Yhat i) + b))
      linarith
    · rw [abs_of_neg hb]
      have hmin := min_le_right (f_lo (Yhat i) - Y i) (Y i - f_hi (Yhat i))
      have hmax := le_max_right (f_lo (Yhat i) + b - Y i) (Y i - (f_hi (Yhat i) + b))
      linarith
  have hq_ge :
      empiricalQuantile hn (fun i ↦ lowerSymScore f_lo f_hi (Yhat i) (Y i))
          (1 - adjustedMiscoverage α n) + |b| ≤
        symAdjustment hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α := by
    rw [symAdjustment_def, ← empiricalQuantile_add_const hn]
    exact empiricalQuantile_mono hn hscore_ge _
  have hsym_ge :
      lowerSymLengthOfCal hn f_lo f_hi Yhat Y α yhat_test + 2 * |b| ≤
        symLengthOfCal hn f_lo f_hi (fun i ↦ shift b (Yhat i)) Y α (shift b yhat_test) := by
    rw [lowerSymLengthOfCal, symLengthOfCal_def, symLength_def, symLength_def,
      hhi yhat_test b, hlo yhat_test b]
    linarith
  have hasym := asymLength_biased_eq hlo hhi hn Yhat Y α_lo α_hi b yhat_test
  linarith

end Papers.arxiv_2410_05263
