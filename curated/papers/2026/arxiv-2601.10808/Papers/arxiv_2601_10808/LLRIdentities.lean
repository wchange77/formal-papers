module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Chernikov, Peter Trifonov,
   "Efficient LLR-Domain Decoding of ABS+ Polar Codes", arXiv:2601.10808 (v2),
   https://arxiv.org/abs/2601.10808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2601_10808.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double-Bit-Input Approximate LLRs and Recursive Identities (Lemma 2)

This module formalizes the approximate log-likelihood ratio (LLR) operators `dbiLeftLLR` and
`dbiRightLLR` and proves all recursive LLR transformation identities
of Lemma 2 (`\label{lm:approx-llrs}`, `\label{eq:llr-transform}`:
`\label{eq:llr-oria}`--`\label{eq:llr-addc-right}`) from Section 3.1 of Mikhail Chernikov and
Peter Trifonov, *"Efficient LLR-Domain Decoding of ABS+ Polar Codes"* (`arXiv:2601.10808v2`).

## Main definitions

* `Papers.arxiv_2601_10808.dbiLeftLLR`, `Papers.arxiv_2601_10808.dbiRightLLR`
* `Papers.arxiv_2601_10808.lemma2G`

## Main results

* `Papers.arxiv_2601_10808.llrMinSum_log_div`,
  `Papers.arxiv_2601_10808.llrCheckNode_log_div`
* `Papers.arxiv_2601_10808.llr_dbiOriA`, `Papers.arxiv_2601_10808.llr_dbiSwpA`,
  `Papers.arxiv_2601_10808.llr_dbiAddA`, `Papers.arxiv_2601_10808.llr_dbiOriB`,
  `Papers.arxiv_2601_10808.rightLLR_dbiOriA`, `Papers.arxiv_2601_10808.llr_dbiSwpB`,
  `Papers.arxiv_2601_10808.rightLLR_dbiSwpA`, `Papers.arxiv_2601_10808.llr_dbiAddB`,
  `Papers.arxiv_2601_10808.rightLLR_dbiAddA`, `Papers.arxiv_2601_10808.llr_dbiOriC`,
  `Papers.arxiv_2601_10808.rightLLR_dbiOriB`, `Papers.arxiv_2601_10808.rightLLR_dbiSwpB_zero`,
  `Papers.arxiv_2601_10808.llr_dbiSwpC_zero`, `Papers.arxiv_2601_10808.rightLLR_dbiSwpB_one`,
  `Papers.arxiv_2601_10808.llr_dbiSwpC_one`, `Papers.arxiv_2601_10808.rightLLR_dbiAddB_zero`,
  `Papers.arxiv_2601_10808.llr_dbiAddC_zero`, `Papers.arxiv_2601_10808.rightLLR_dbiAddB_one`,
  `Papers.arxiv_2601_10808.llr_dbiAddC_one`, `Papers.arxiv_2601_10808.rightLLR_dbiOriC`,
  `Papers.arxiv_2601_10808.rightLLR_dbiSwpC`, `Papers.arxiv_2601_10808.rightLLR_dbiAddC`
* `Papers.arxiv_2601_10808.lemma2_eq_llr_b_counterexample`: counterexample to the printed
  sign in equation `\label{eq:llr-b}` of `arXiv:2601.10808v2` for both $s = 0$ and $s = 1$.

## Source correspondence

* Section 3.1: `dbiLeftLLR`, `dbiRightLLR`.
* Section 3.1, Lemma 2 (`\label{lm:approx-llrs}`,
  `\label{eq:llr-oria}`--`\label{eq:llr-addc-right}`): all recursive LLR identity theorems.
  In `arXiv:2601.10808v2`, the printed compact display `\label{eq:llr-b}` using
  $g(a, b, c) = a - \max\{0, b\} + \max\{0, c\}$ has opposite signs on the $\max$ terms relative
  to the paper's own Appendix proof ($s = 0$) and the $s = 1$ identity; this discrepancy is
  witnessed by `lemma2_eq_llr_b_counterexample`, while `llr_dbiSwpB`, `rightLLR_dbiSwpA`,
  `llr_dbiAddB`, and `rightLLR_dbiAddA` establish the sharp corrected identities.
-/

public section

namespace Papers.arxiv_2601_10808

private theorem zmod_two_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ x : ZMod 2, P x := by
  intro x
  fin_cases x
  · exact h0
  · exact h1

/-- Core algebraic identity connecting `llrMinSum` to max-product log ratios:
`llrMinSum x y = max (x + y) 0 - max x y` for all `x y : ℝ`. -/
theorem llrMinSum_eq_max_sub_max (x y : ℝ) :
    llrMinSum x y = max (x + y) 0 - max x y := by
  rw [llrMinSum_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, abs_of_neg hx, abs_of_neg hy,
      min_def, max_def, max_def]
    split_ifs <;> linarith
  · simp [abs_of_neg hx, max_def]
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, abs_of_neg hx, abs_of_pos hy,
      min_def, max_def, max_def]
    split_ifs <;> linarith
  · simp [abs_of_neg hy, max_def]; split_ifs <;> linarith
  · simp
  · simp [abs_of_pos hy, max_def]; split_ifs <;> linarith
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, abs_of_pos hx, abs_of_neg hy,
      min_def, max_def, max_def]
    split_ifs <;> linarith
  · simp [abs_of_pos hx, max_def]
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, abs_of_pos hx, abs_of_pos hy,
      min_def, max_def, max_def]
    split_ifs <;> linarith

private theorem log_max_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b) = max (Real.log a) (Real.log b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (Real.log_le_log ha hab)]
  · rw [max_eq_left hba, max_eq_left (Real.log_le_log hb hba)]

private theorem max_mul_of_pos {a b c : ℝ} (hc : 0 < c) :
    max (a * c) (b * c) = max a b * c := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_right hab hc.le)]
  · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_right hba hc.le)]

private theorem mul_max_of_pos {c a b : ℝ} (hc : 0 < c) :
    max (c * a) (c * b) = c * max a b := by
  simpa [mul_comm c] using max_mul_of_pos hc

/-- Max-product logarithm formula for `llrMinSum`:
`llrMinSum (log (a₀ / a₁)) (log (b₀ / b₁))` equals
`log (max (a₀ * b₀) (a₁ * b₁) / max (a₁ * b₀) (a₀ * b₁))`. -/
theorem llrMinSum_log_div {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    llrMinSum (Real.log (a₀ / a₁)) (Real.log (b₀ / b₁)) =
      Real.log (max (a₀ * b₀) (a₁ * b₁) / max (a₁ * b₀) (a₀ * b₁)) := by
  rw [llrMinSum_eq_max_sub_max]
  have h1 : 0 < max (a₀ * b₀) (a₁ * b₁) := lt_max_of_lt_left (mul_pos ha₀ hb₀)
  have h2 : 0 < max (a₁ * b₀) (a₀ * b₁) := lt_max_of_lt_left (mul_pos ha₁ hb₀)
  rw [Real.log_div h1.ne' h2.ne']
  rw [log_max_eq (mul_pos ha₀ hb₀) (mul_pos ha₁ hb₁)]
  rw [log_max_eq (mul_pos ha₁ hb₀) (mul_pos ha₀ hb₁)]
  rw [Real.log_div ha₀.ne' ha₁.ne', Real.log_div hb₀.ne' hb₁.ne']
  rw [Real.log_mul ha₀.ne' hb₀.ne', Real.log_mul ha₁.ne' hb₁.ne',
    Real.log_mul ha₁.ne' hb₀.ne', Real.log_mul ha₀.ne' hb₁.ne']
  have hL : max (Real.log a₀ - Real.log a₁ + (Real.log b₀ - Real.log b₁)) 0 =
      max (Real.log a₀ + Real.log b₀) (Real.log a₁ + Real.log b₁) -
        (Real.log a₁ + Real.log b₁) := by
    rcases le_total (Real.log a₀ + Real.log b₀) (Real.log a₁ + Real.log b₁) with hle | hle
    · rw [max_eq_right (by linarith), max_eq_right hle, sub_self]
    · rw [max_eq_left (by linarith), max_eq_left hle]; ring
  have hR : max (Real.log a₀ - Real.log a₁) (Real.log b₀ - Real.log b₁) =
      max (Real.log a₀ + Real.log b₁) (Real.log a₁ + Real.log b₀) -
        (Real.log a₁ + Real.log b₁) := by
    rcases le_total (Real.log a₀ + Real.log b₁) (Real.log a₁ + Real.log b₀) with hle | hle
    · rw [max_eq_right (by linarith), max_eq_right hle]; ring
    · rw [max_eq_left (by linarith), max_eq_left hle]; ring
  rw [hL, hR, max_comm (Real.log a₀ + Real.log b₁) (Real.log a₁ + Real.log b₀)]
  ring

/-- Product logarithm formula for `llrCheckNode`:
`llrCheckNode (log (a₀ / a₁)) (log (b₀ / b₁)) u` equals
`log (((if u = 0 then a₀ else a₁) * b₀) / ((if u = 0 then a₁ else a₀) * b₁))`. -/
theorem llrCheckNode_log_div {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (u : ZMod 2) :
    llrCheckNode (Real.log (a₀ / a₁)) (Real.log (b₀ / b₁)) u =
      Real.log (((if u = 0 then a₀ else a₁) * b₀) /
        ((if u = 0 then a₁ else a₀) * b₁)) := by
  induction u using zmod_two_cases
  · simp only [llrCheckNode_zero, ↓reduceIte]
    rw [Real.log_div ha₀.ne' ha₁.ne', Real.log_div hb₀.ne' hb₁.ne',
      Real.log_div (mul_pos ha₀ hb₀).ne' (mul_pos ha₁ hb₁).ne',
      Real.log_mul ha₀.ne' hb₀.ne', Real.log_mul ha₁.ne' hb₁.ne']
    ring
  · simp only [llrCheckNode_one, one_ne_zero, ↓reduceIte]
    rw [Real.log_div ha₀.ne' ha₁.ne', Real.log_div hb₀.ne' hb₁.ne',
      Real.log_div (mul_pos ha₁ hb₀).ne' (mul_pos ha₀ hb₁).ne',
      Real.log_mul ha₁.ne' hb₀.ne', Real.log_mul ha₀.ne' hb₁.ne']
    ring

/-! ### DBI approximate LLRs -/

/-- Left-bit approximate LLR of a DBI channel $V : \mathbb{F}_2^2 \to \mathcal{Y}$:
$$L(y) = \ln \frac{\max_{b \in \{0,1\}} V(y \mid 0, b)}{\max_{b \in \{0,1\}} V(y \mid 1, b)}.$$ -/
noncomputable def dbiLeftLLR {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) (y : Y) : ℝ :=
  Real.log (max (V (0, 0) y) (V (0, 1) y) / max (V (1, 0) y) (V (1, 1) y))

/-- Right-bit conditional approximate LLR of a DBI channel $V : \mathbb{F}_2^2 \to \mathcal{Y}$:
$$R(y; b) = \ln \frac{V(y \mid b, 0)}{V(y \mid b, 1)}.$$ -/
noncomputable def dbiRightLLR {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ)
    (y : Y) (b : ZMod 2) : ℝ :=
  Real.log (V (b, 0) y / V (b, 1) y)

/-- Definitional unfolding of `dbiLeftLLR`. -/
theorem dbiLeftLLR_def {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) (y : Y) :
    dbiLeftLLR V y =
      Real.log (max (V (0, 0) y) (V (0, 1) y) / max (V (1, 0) y) (V (1, 1) y)) := by
  rfl

/-- Definitional unfolding of `dbiRightLLR`. -/
theorem dbiRightLLR_def {Y : Type*} (V : (ZMod 2 × ZMod 2) → Y → ℝ) (y : Y) (b : ZMod 2) :
    dbiRightLLR V y b = Real.log (V (b, 0) y / V (b, 1) y) := by
  rfl

private theorem max_four_factor_ori {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (a : ZMod 2) :
    max (max (V (a, 0) y₁ * V (0, 0) y₂) (V (a, 1) y₁ * V (0, 1) y₂))
        (max (V (a, 1) y₁ * V (0, 0) y₂) (V (a, 0) y₁ * V (0, 1) y₂)) =
      max (V (a, 0) y₁) (V (a, 1) y₁) * max (V (0, 0) y₂) (V (0, 1) y₂) := by
  have h1 : max (V (a, 0) y₁ * V (0, 0) y₂) (V (a, 1) y₁ * V (0, 0) y₂) =
      max (V (a, 0) y₁) (V (a, 1) y₁) * V (0, 0) y₂ :=
    max_mul_of_pos (hV _ _)
  have h2 : max (V (a, 1) y₁ * V (0, 1) y₂) (V (a, 0) y₁ * V (0, 1) y₂) =
      max (V (a, 0) y₁) (V (a, 1) y₁) * V (0, 1) y₂ := by
    rw [max_comm]; exact max_mul_of_pos (hV _ _)
  calc max (max (V (a, 0) y₁ * V (0, 0) y₂) (V (a, 1) y₁ * V (0, 1) y₂))
           (max (V (a, 1) y₁ * V (0, 0) y₂) (V (a, 0) y₁ * V (0, 1) y₂))
      = max (max (V (a, 0) y₁ * V (0, 0) y₂) (V (a, 1) y₁ * V (0, 0) y₂))
            (max (V (a, 1) y₁ * V (0, 1) y₂) (V (a, 0) y₁ * V (0, 1) y₂)) := by
          ac_rfl
    _ = max (max (V (a, 0) y₁) (V (a, 1) y₁) * V (0, 0) y₂)
            (max (V (a, 0) y₁) (V (a, 1) y₁) * V (0, 1) y₂) := by
          rw [h1, h2]
    _ = max (V (a, 0) y₁) (V (a, 1) y₁) * max (V (0, 0) y₂) (V (0, 1) y₂) :=
          mul_max_of_pos (lt_max_of_lt_left (hV _ _))

private theorem max_four_factor_one {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (a : ZMod 2) :
    max (max (V (a, 0) y₁ * V (1, 0) y₂) (V (a, 1) y₁ * V (1, 1) y₂))
        (max (V (a, 1) y₁ * V (1, 0) y₂) (V (a, 0) y₁ * V (1, 1) y₂)) =
      max (V (a, 0) y₁) (V (a, 1) y₁) * max (V (1, 0) y₂) (V (1, 1) y₂) := by
  have h1 : max (V (a, 0) y₁ * V (1, 0) y₂) (V (a, 1) y₁ * V (1, 0) y₂) =
      max (V (a, 0) y₁) (V (a, 1) y₁) * V (1, 0) y₂ :=
    max_mul_of_pos (hV _ _)
  have h2 : max (V (a, 1) y₁ * V (1, 1) y₂) (V (a, 0) y₁ * V (1, 1) y₂) =
      max (V (a, 0) y₁) (V (a, 1) y₁) * V (1, 1) y₂ := by
    rw [max_comm]; exact max_mul_of_pos (hV _ _)
  calc max (max (V (a, 0) y₁ * V (1, 0) y₂) (V (a, 1) y₁ * V (1, 1) y₂))
           (max (V (a, 1) y₁ * V (1, 0) y₂) (V (a, 0) y₁ * V (1, 1) y₂))
      = max (max (V (a, 0) y₁ * V (1, 0) y₂) (V (a, 1) y₁ * V (1, 0) y₂))
            (max (V (a, 1) y₁ * V (1, 1) y₂) (V (a, 0) y₁ * V (1, 1) y₂)) := by
          ac_rfl
    _ = max (max (V (a, 0) y₁) (V (a, 1) y₁) * V (1, 0) y₂)
            (max (V (a, 0) y₁) (V (a, 1) y₁) * V (1, 1) y₂) := by
          rw [h1, h2]
    _ = max (V (a, 0) y₁) (V (a, 1) y₁) * max (V (1, 0) y₂) (V (1, 1) y₂) :=
          mul_max_of_pos (lt_max_of_lt_left (hV _ _))

/-! ### Twelve recursive LLR transformation identities (Lemma 2) -/

/-- Lemma 2, equation \eqref{eq:llr-oria} (original branch, $s = -1$):
$L_{-1}^{(0)}(y_1, y_2) = f_-(L(y_1), L(y_2))$. -/
theorem llr_dbiOriA {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) :
    dbiLeftLLR (dbiOriA V) (y₁, y₂) = llrMinSum (dbiLeftLLR V y₁) (dbiLeftLLR V y₂) := by
  rw [dbiLeftLLR_def, dbiLeftLLR_def, dbiLeftLLR_def]
  rw [llrMinSum_log_div (lt_max_of_lt_left (hV _ _)) (lt_max_of_lt_left (hV _ _))
    (lt_max_of_lt_left (hV _ _)) (lt_max_of_lt_left (hV _ _))]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [dbiOriA_apply, zero_add, add_zero, h11]
  rw [max_four_factor_ori hV y₁ y₂ 0, max_four_factor_one hV y₁ y₂ 1,
    max_four_factor_ori hV y₁ y₂ 1, max_four_factor_one hV y₁ y₂ 0]

/-- Lemma 2, equation \eqref{eq:llr-oria} (swap branch, $s = 0$):
$L_0^{(0)}(y_1, y_2) = f_-(L(y_1), L(y_2))$. -/
theorem llr_dbiSwpA {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) :
    dbiLeftLLR (dbiSwpA V) (y₁, y₂) = llrMinSum (dbiLeftLLR V y₁) (dbiLeftLLR V y₂) := by
  rw [← llr_dbiOriA hV y₁ y₂, dbiLeftLLR_def, dbiLeftLLR_def]
  simp only [dbiSwpA_eq_max_dbiSwpB, dbiOriA_eq_max_dbiOriB, dbiSwpB_eq_dbiOriB_swap]
  have h0 :
      max (max (dbiOriB V (0, 0) (y₁, y₂, 0)) (dbiOriB V (1, 0) (y₁, y₂, 0)))
          (max (dbiOriB V (0, 1) (y₁, y₂, 0)) (dbiOriB V (1, 1) (y₁, y₂, 0))) =
      max (max (dbiOriB V (0, 0) (y₁, y₂, 0)) (dbiOriB V (0, 1) (y₁, y₂, 0)))
          (max (dbiOriB V (1, 0) (y₁, y₂, 0)) (dbiOriB V (1, 1) (y₁, y₂, 0))) := by
    ac_rfl
  have h1 :
      max (max (dbiOriB V (0, 0) (y₁, y₂, 1)) (dbiOriB V (1, 0) (y₁, y₂, 1)))
          (max (dbiOriB V (0, 1) (y₁, y₂, 1)) (dbiOriB V (1, 1) (y₁, y₂, 1))) =
      max (max (dbiOriB V (0, 0) (y₁, y₂, 1)) (dbiOriB V (0, 1) (y₁, y₂, 1)))
          (max (dbiOriB V (1, 0) (y₁, y₂, 1)) (dbiOriB V (1, 1) (y₁, y₂, 1))) := by
    ac_rfl
  rw [h0, h1]

/-- Lemma 2, equation \eqref{eq:llr-oria} (addition branch, $s = 1$):
$L_1^{(0)}(y_1, y_2) = f_-(L(y_1), L(y_2))$. -/
theorem llr_dbiAddA {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) :
    dbiLeftLLR (dbiAddA V) (y₁, y₂) = llrMinSum (dbiLeftLLR V y₁) (dbiLeftLLR V y₂) := by
  rw [← llr_dbiOriA hV y₁ y₂, dbiLeftLLR_def, dbiLeftLLR_def]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [dbiAddA_eq_max_dbiAddB, dbiOriA_eq_max_dbiOriB, dbiAddB_eq_dbiOriB_add,
    zero_add, add_zero, h11]
  ac_rfl

/-- Lemma 2, equation \eqref{eq:llr-orib} (left LLR of $V_{-1}^{(1)}$):
$L_{-1}^{(1)}(y_1, y_2, u_1) = f_+(L(y_1), L(y_2), u_1)$. -/
theorem llr_dbiOriB {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) =
      llrCheckNode (dbiLeftLLR V y₁) (dbiLeftLLR V y₂) u₁ := by
  rw [dbiLeftLLR_def, dbiLeftLLR_def, dbiLeftLLR_def]
  rw [llrCheckNode_log_div (lt_max_of_lt_left (hV _ _)) (lt_max_of_lt_left (hV _ _))
    (lt_max_of_lt_left (hV _ _)) (lt_max_of_lt_left (hV _ _)) u₁]
  have hmax : ∀ a b : ZMod 2,
      max (max (V (a, 0) y₁ * V (b, 0) y₂) (V (a, 1) y₁ * V (b, 1) y₂))
          (max (V (a, 1) y₁ * V (b, 0) y₂) (V (a, 0) y₁ * V (b, 1) y₂)) =
        max (V (a, 0) y₁) (V (a, 1) y₁) * max (V (b, 0) y₂) (V (b, 1) y₂) := by
    intro a b
    have h1 : max (V (a, 0) y₁ * V (b, 0) y₂) (V (a, 1) y₁ * V (b, 0) y₂) =
        max (V (a, 0) y₁) (V (a, 1) y₁) * V (b, 0) y₂ := max_mul_of_pos (hV _ _)
    have h2 : max (V (a, 1) y₁ * V (b, 1) y₂) (V (a, 0) y₁ * V (b, 1) y₂) =
        max (V (a, 0) y₁) (V (a, 1) y₁) * V (b, 1) y₂ := by
      rw [max_comm]; exact max_mul_of_pos (hV _ _)
    calc max (max (V (a, 0) y₁ * V (b, 0) y₂) (V (a, 1) y₁ * V (b, 1) y₂))
             (max (V (a, 1) y₁ * V (b, 0) y₂) (V (a, 0) y₁ * V (b, 1) y₂))
        = max (max (V (a, 0) y₁ * V (b, 0) y₂) (V (a, 1) y₁ * V (b, 0) y₂))
              (max (V (a, 1) y₁ * V (b, 1) y₂) (V (a, 0) y₁ * V (b, 1) y₂)) := by ac_rfl
      _ = max (max (V (a, 0) y₁) (V (a, 1) y₁) * V (b, 0) y₂)
              (max (V (a, 0) y₁) (V (a, 1) y₁) * V (b, 1) y₂) := by rw [h1, h2]
      _ = max (V (a, 0) y₁) (V (a, 1) y₁) * max (V (b, 0) y₂) (V (b, 1) y₂) :=
            mul_max_of_pos (lt_max_of_lt_left (hV _ _))
  have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  induction u₁ using zmod_two_cases
  · simp only [dbiOriB_apply, zero_add, add_zero, h11, ↓reduceIte]
    rw [hmax 0 0, hmax 1 1]
  · simp only [dbiOriB_apply, add_zero, h01, h11, one_ne_zero, ↓reduceIte]
    rw [hmax 1 0, hmax 0 1]

/-- Lemma 2, equation \eqref{eq:llr-orib} (right LLR of $V_{-1}^{(0)}$):
$R_{-1}^{(0)}(y_1, y_2; u_1) = f_+(L(y_1), L(y_2), u_1)$. -/
theorem rightLLR_dbiOriA {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiOriA V) (y₁, y₂) u₁ =
      llrCheckNode (dbiLeftLLR V y₁) (dbiLeftLLR V y₂) u₁ := by
  rw [← llr_dbiOriB hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiOriA_eq_max_dbiOriB, dbiOriA_eq_max_dbiOriB]

private theorem log_max_eq_add_max_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = Real.log y + max 0 (Real.log (x / y)) := by
  rw [log_max_eq hx hy, Real.log_div hx.ne' hy.ne']
  rcases le_total x y with h | h
  · have hl := Real.log_le_log hx h
    rw [max_eq_right hl, max_eq_left (by linarith), add_zero]
  · have hl := Real.log_le_log hy h
    rw [max_eq_left hl, max_eq_right (by linarith)]
    ring

private theorem log_max_eq_sub_min_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = Real.log x - min 0 (Real.log (x / y)) := by
  rw [log_max_eq hx hy, Real.log_div hx.ne' hy.ne']
  rcases le_total x y with h | h
  · have hl := Real.log_le_log hx h
    rw [max_eq_right hl, min_eq_right (by linarith)]
    ring
  · have hl := Real.log_le_log hy h
    rw [max_eq_left hl, min_eq_left (by linarith), sub_zero]

private theorem log_max_div_max_eq_add_max_sub_max {ν : ZMod 2 → ZMod 2 → ℝ}
    (hν : ∀ a b, 0 < ν a b) :
    Real.log (max (ν 0 0) (ν 0 1) / max (ν 1 0) (ν 1 1)) =
      Real.log (ν 0 1 / ν 1 1) +
        max 0 (Real.log (ν 0 0 / ν 0 1)) - max 0 (Real.log (ν 1 0 / ν 1 1)) := by
  rw [Real.log_div (lt_max_of_lt_left (hν 0 0)).ne' (lt_max_of_lt_left (hν 1 0)).ne',
    Real.log_div (hν 0 1).ne' (hν 1 1).ne',
    log_max_eq_add_max_zero (hν 0 0) (hν 0 1),
    log_max_eq_add_max_zero (hν 1 0) (hν 1 1)]
  ring

private theorem log_max_div_max_eq_sub_min_add_min {ν : ZMod 2 → ZMod 2 → ℝ}
    (hν : ∀ a b, 0 < ν a b) :
    Real.log (max (ν 0 0) (ν 0 1) / max (ν 1 0) (ν 1 1)) =
      Real.log (ν 0 0 / ν 1 0) -
        min 0 (Real.log (ν 0 0 / ν 0 1)) + min 0 (Real.log (ν 1 0 / ν 1 1)) := by
  rw [Real.log_div (lt_max_of_lt_left (hν 0 0)).ne' (lt_max_of_lt_left (hν 1 0)).ne',
    Real.log_div (hν 0 0).ne' (hν 1 0).ne',
    log_max_eq_sub_min_zero (hν 0 0) (hν 0 1),
    log_max_eq_sub_min_zero (hν 1 0) (hν 1 1)]
  ring

private theorem log_max_div_max_eq_add_max_add_min {ν : ZMod 2 → ZMod 2 → ℝ}
    (hν : ∀ a b, 0 < ν a b) :
    Real.log (max (ν 0 0) (ν 0 1) / max (ν 1 0) (ν 1 1)) =
      Real.log (ν 0 1 / ν 1 0) +
        max 0 (Real.log (ν 0 0 / ν 0 1)) + min 0 (Real.log (ν 1 0 / ν 1 1)) := by
  rw [Real.log_div (lt_max_of_lt_left (hν 0 0)).ne' (lt_max_of_lt_left (hν 1 0)).ne',
    Real.log_div (hν 0 1).ne' (hν 1 0).ne',
    log_max_eq_add_max_zero (hν 0 0) (hν 0 1),
    log_max_eq_sub_min_zero (hν 1 0) (hν 1 1)]
  ring

private theorem log_max_div_max_eq_sub_min_sub_max {ν : ZMod 2 → ZMod 2 → ℝ}
    (hν : ∀ a b, 0 < ν a b) :
    Real.log (max (ν 0 0) (ν 0 1) / max (ν 1 0) (ν 1 1)) =
      Real.log (ν 0 0 / ν 1 1) -
        min 0 (Real.log (ν 0 0 / ν 0 1)) - max 0 (Real.log (ν 1 0 / ν 1 1)) := by
  rw [Real.log_div (lt_max_of_lt_left (hν 0 0)).ne' (lt_max_of_lt_left (hν 1 0)).ne',
    Real.log_div (hν 0 0).ne' (hν 1 1).ne',
    log_max_eq_sub_min_zero (hν 0 0) (hν 0 1),
    log_max_eq_add_max_zero (hν 1 0) (hν 1 1)]
  ring

/-- Lemma 2, equation \eqref{eq:llr-b} ($s = 0$, left LLR of $V_0^{(1)}$, corrected form matching
the Appendix proof `abs-decoding.tex:L925`):
$L_0^{(1)}(y_1, y_2, u_1) = R_{-1}^{(1)}(y_1, y_2, u_1; 1) +
\max(0, R_0^{(1)}(y_1, y_2, u_1; 0)) - \max(0, R_0^{(1)}(y_1, y_2, u_1; 1))$. -/
theorem llr_dbiSwpB {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiSwpB V) (y₁, y₂, u₁) =
      dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1 +
        max 0 (dbiRightLLR (dbiSwpB V) (y₁, y₂, u₁) 0) -
        max 0 (dbiRightLLR (dbiSwpB V) (y₁, y₂, u₁) 1) := by
  let ν : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ dbiSwpB V (a, b) (y₁, y₂, u₁)
  have hν : ∀ a b, 0 < ν a b := fun a b ↦ (pos_dbiTransforms hV y₁ y₂ u₁ a b 0).2.2.2.2.1
  have hid := log_max_div_max_eq_add_max_sub_max hν
  have h01 : ν 0 1 = dbiOriB V (1, 0) (y₁, y₂, u₁) := dbiSwpB_eq_dbiOriB_swap V y₁ y₂ u₁ 0 1
  have h11 : ν 1 1 = dbiOriB V (1, 1) (y₁, y₂, u₁) := dbiSwpB_eq_dbiOriB_swap V y₁ y₂ u₁ 1 1
  rw [dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  change Real.log (max (ν 0 0) (ν 0 1) / max (ν 1 0) (ν 1 1)) = _
  rw [hid, h01, h11]
  simp [ν]

/-- Lemma 2, equation \eqref{eq:llr-b} ($s = 0$, right LLR of $V_0^{(0)}$, corrected form
matching the Appendix proof `abs-decoding.tex:L925`). -/
theorem rightLLR_dbiSwpA {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiSwpA V) (y₁, y₂) u₁ =
      dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1 +
        max 0 (dbiRightLLR (dbiSwpB V) (y₁, y₂, u₁) 0) -
        max 0 (dbiRightLLR (dbiSwpB V) (y₁, y₂, u₁) 1) := by
  rw [← llr_dbiSwpB hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiSwpA_eq_max_dbiSwpB, dbiSwpA_eq_max_dbiSwpB]

/-- Lemma 2, equation \eqref{eq:llr-b} ($s = 1$, left LLR of $V_1^{(1)}$, corrected form):
$L_1^{(1)}(y_1, y_2, u_1) = -R_{-1}^{(1)}(y_1, y_2, u_1; 1) +
\max(0, R_1^{(1)}(y_1, y_2, u_1; 0)) + \min(0, R_1^{(1)}(y_1, y_2, u_1; 1))$. -/
theorem llr_dbiAddB {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiAddB V) (y₁, y₂, u₁) =
      -dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1 +
        max 0 (dbiRightLLR (dbiAddB V) (y₁, y₂, u₁) 0) +
        min 0 (dbiRightLLR (dbiAddB V) (y₁, y₂, u₁) 1) := by
  let ν : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ dbiAddB V (a, b) (y₁, y₂, u₁)
  have hν : ∀ a b, 0 < ν a b := fun a b ↦ (pos_dbiTransforms hV y₁ y₂ u₁ a b 0).2.2.2.2.2.2.2.1
  have hid := log_max_div_max_eq_add_max_add_min hν
  have h01 : ν 0 1 = dbiOriB V (1, 1) (y₁, y₂, u₁) := by
    simp [ν]
  have h10 : ν 1 0 = dbiOriB V (1, 0) (y₁, y₂, u₁) := by
    simp [ν]
  have hlog : Real.log (ν 0 1 / ν 1 0) =
      -Real.log (dbiOriB V (1, 0) (y₁, y₂, u₁) / dbiOriB V (1, 1) (y₁, y₂, u₁)) := by
    rw [h01, h10, ← Real.log_inv, inv_div]
  rw [dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  change Real.log (max (ν 0 0) (ν 0 1) / max (ν 1 0) (ν 1 1)) = _
  rw [hid, hlog]

/-- Lemma 2, equation \eqref{eq:llr-b} ($s = 1$, right LLR of $V_1^{(0)}$, corrected form). -/
theorem rightLLR_dbiAddA {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiAddA V) (y₁, y₂) u₁ =
      -dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1 +
        max 0 (dbiRightLLR (dbiAddB V) (y₁, y₂, u₁) 0) +
        min 0 (dbiRightLLR (dbiAddB V) (y₁, y₂, u₁) 1) := by
  rw [← llr_dbiAddB hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiAddA_eq_max_dbiAddB, dbiAddA_eq_max_dbiAddB]

/-- Lemma 2, equation \eqref{eq:llr-oric} (left LLR of $V_{-1}^{(2)}$):
$L_{-1}^{(2)}(y_1, y_2, u_1, u_2) = f_-(R(y_1; u_1 + u_2), R(y_2; u_2))$. -/
theorem llr_dbiOriC {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ u₂ : ZMod 2) :
    dbiLeftLLR (dbiOriC V) (y₁, y₂, u₁, u₂) =
      llrMinSum (dbiRightLLR V y₁ (u₁ + u₂)) (dbiRightLLR V y₂ u₂) := by
  rw [dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  rw [llrMinSum_log_div (hV _ _) (hV _ _) (hV _ _) (hV _ _)]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [dbiOriC_apply, zero_add, add_zero, h11]

/-- Lemma 2, equation \eqref{eq:llr-oric} (right LLR of $V_{-1}^{(1)}$):
$R_{-1}^{(1)}(y_1, y_2, u_1; u_2) = f_-(R(y_1; u_1 + u_2), R(y_2; u_2))$. -/
theorem rightLLR_dbiOriB {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ u₂ : ZMod 2) :
    dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) u₂ =
      llrMinSum (dbiRightLLR V y₁ (u₁ + u₂)) (dbiRightLLR V y₂ u₂) := by
  rw [← llr_dbiOriC hV y₁ y₂ u₁ u₂, dbiLeftLLR_def, dbiRightLLR_def,
    dbiOriB_eq_max_dbiOriC, dbiOriB_eq_max_dbiOriC]

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 0$, $u_2 = 0$, right LLR of $V_0^{(1)}$):
$R_0^{(1)}(y_1, y_2, u_1; 0) = L_{-1}^{(1)}(y_1, y_2, u_1) +
\min(0, R_{-1}^{(1)}(y_1, y_2, u_1; 0)) - \min(0, R_{-1}^{(1)}(y_1, y_2, u_1; 1))$. -/
theorem rightLLR_dbiSwpB_zero {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiSwpB V) (y₁, y₂, u₁) 0 =
      dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) +
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) -
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  let μ : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ dbiOriB V (a, b) (y₁, y₂, u₁)
  have hμ : ∀ a b, 0 < μ a b := fun a b ↦ (pos_dbiTransforms hV y₁ y₂ u₁ a b 0).2.1
  have hid := log_max_div_max_eq_sub_min_add_min hμ
  rw [dbiRightLLR_def, dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def,
    dbiSwpB_eq_dbiOriB_swap V y₁ y₂ u₁ 0 0, dbiSwpB_eq_dbiOriB_swap V y₁ y₂ u₁ 0 1]
  change Real.log (μ 0 0 / μ 1 0) =
    Real.log (max (μ 0 0) (μ 0 1) / max (μ 1 0) (μ 1 1)) +
      min 0 (Real.log (μ 0 0 / μ 0 1)) - min 0 (Real.log (μ 1 0 / μ 1 1))
  linarith

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 0$, $u_2 = 0$, left LLR of $V_0^{(2)}$). -/
theorem llr_dbiSwpC_zero {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiSwpC V) (y₁, y₂, u₁, 0) =
      dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) +
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) -
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  rw [← rightLLR_dbiSwpB_zero hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiSwpB_eq_max_dbiSwpC, dbiSwpB_eq_max_dbiSwpC]

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 0$, $u_2 = 1$, right LLR of $V_0^{(1)}$):
$R_0^{(1)}(y_1, y_2, u_1; 1) = L_{-1}^{(1)}(y_1, y_2, u_1) -
\max(0, R_{-1}^{(1)}(y_1, y_2, u_1; 0)) + \max(0, R_{-1}^{(1)}(y_1, y_2, u_1; 1))$. -/
theorem rightLLR_dbiSwpB_one {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiSwpB V) (y₁, y₂, u₁) 1 =
      dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) -
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  let μ : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ dbiOriB V (a, b) (y₁, y₂, u₁)
  have hμ : ∀ a b, 0 < μ a b := fun a b ↦ (pos_dbiTransforms hV y₁ y₂ u₁ a b 0).2.1
  have hid := log_max_div_max_eq_add_max_sub_max hμ
  rw [dbiRightLLR_def, dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def,
    dbiSwpB_eq_dbiOriB_swap V y₁ y₂ u₁ 1 0, dbiSwpB_eq_dbiOriB_swap V y₁ y₂ u₁ 1 1]
  change Real.log (μ 0 1 / μ 1 1) =
    Real.log (max (μ 0 0) (μ 0 1) / max (μ 1 0) (μ 1 1)) -
      max 0 (Real.log (μ 0 0 / μ 0 1)) + max 0 (Real.log (μ 1 0 / μ 1 1))
  linarith

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 0$, $u_2 = 1$, left LLR of $V_0^{(2)}$). -/
theorem llr_dbiSwpC_one {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiSwpC V) (y₁, y₂, u₁, 1) =
      dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) -
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  rw [← rightLLR_dbiSwpB_one hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiSwpB_eq_max_dbiSwpC, dbiSwpB_eq_max_dbiSwpC]

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 1$, $u_2 = 0$, right LLR of $V_1^{(1)}$):
$R_1^{(1)}(y_1, y_2, u_1; 0) = L_{-1}^{(1)}(y_1, y_2, u_1) +
\min(0, R_{-1}^{(1)}(y_1, y_2, u_1; 0)) + \max(0, R_{-1}^{(1)}(y_1, y_2, u_1; 1))$. -/
theorem rightLLR_dbiAddB_zero {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiAddB V) (y₁, y₂, u₁) 0 =
      dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) +
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  let μ : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ dbiOriB V (a, b) (y₁, y₂, u₁)
  have hμ : ∀ a b, 0 < μ a b := fun a b ↦ (pos_dbiTransforms hV y₁ y₂ u₁ a b 0).2.1
  have hid := log_max_div_max_eq_sub_min_sub_max hμ
  rw [dbiRightLLR_def, dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  have h00 : dbiAddB V (0, 0) (y₁, y₂, u₁) = μ 0 0 := by
    simp [μ]
  have h01 : dbiAddB V (0, 1) (y₁, y₂, u₁) = μ 1 1 := by
    simp [μ]
  rw [h00, h01]
  change Real.log (μ 0 0 / μ 1 1) =
    Real.log (max (μ 0 0) (μ 0 1) / max (μ 1 0) (μ 1 1)) +
      min 0 (Real.log (μ 0 0 / μ 0 1)) + max 0 (Real.log (μ 1 0 / μ 1 1))
  linarith

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 1$, $u_2 = 0$, left LLR of $V_1^{(2)}$). -/
theorem llr_dbiAddC_zero {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiAddC V) (y₁, y₂, u₁, 0) =
      dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) +
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) +
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  rw [← rightLLR_dbiAddB_zero hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiAddB_eq_max_dbiAddC, dbiAddB_eq_max_dbiAddC]

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 1$, $u_2 = 1$, right LLR of $V_1^{(1)}$):
$R_1^{(1)}(y_1, y_2, u_1; 1) = -L_{-1}^{(1)}(y_1, y_2, u_1) +
\max(0, R_{-1}^{(1)}(y_1, y_2, u_1; 0)) + \min(0, R_{-1}^{(1)}(y_1, y_2, u_1; 1))$. -/
theorem rightLLR_dbiAddB_one {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiRightLLR (dbiAddB V) (y₁, y₂, u₁) 1 =
      -dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) +
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) +
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  let μ : ZMod 2 → ZMod 2 → ℝ := fun a b ↦ dbiOriB V (a, b) (y₁, y₂, u₁)
  have hμ : ∀ a b, 0 < μ a b := fun a b ↦ (pos_dbiTransforms hV y₁ y₂ u₁ a b 0).2.1
  have hid := log_max_div_max_eq_add_max_add_min hμ
  rw [dbiRightLLR_def, dbiLeftLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  have h10 : dbiAddB V (1, 0) (y₁, y₂, u₁) = μ 1 0 := by
    simp [μ]
  have h11 : dbiAddB V (1, 1) (y₁, y₂, u₁) = μ 0 1 := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [μ, add_assoc, h2]
  have hlog : Real.log (μ 1 0 / μ 0 1) = -Real.log (μ 0 1 / μ 1 0) := by
    rw [← Real.log_inv, inv_div]
  rw [h10, h11, hlog]
  dsimp only [μ] at hid ⊢
  linarith [hid]

/-- Lemma 2, equation \eqref{eq:llr-c-0} ($s = 1$, $u_2 = 1$, left LLR of $V_1^{(2)}$). -/
theorem llr_dbiAddC_one {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    dbiLeftLLR (dbiAddC V) (y₁, y₂, u₁, 1) =
      -dbiLeftLLR (dbiOriB V) (y₁, y₂, u₁) +
        max 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 0) +
        min 0 (dbiRightLLR (dbiOriB V) (y₁, y₂, u₁) 1) := by
  rw [← rightLLR_dbiAddB_one hV y₁ y₂ u₁, dbiLeftLLR_def, dbiRightLLR_def,
    dbiAddB_eq_max_dbiAddC, dbiAddB_eq_max_dbiAddC]

/-- Lemma 2, equation \eqref{eq:llr-oric-right} (right LLR of $V_{-1}^{(2)}$):
$R_{-1}^{(2)}(y_1, y_2, u_1, u_2; b) = f_+(R(y_1; u_1 + u_2), R(y_2; u_2), b)$. -/
theorem rightLLR_dbiOriC {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ u₂ b : ZMod 2) :
    dbiRightLLR (dbiOriC V) (y₁, y₂, u₁, u₂) b =
      llrCheckNode (dbiRightLLR V y₁ (u₁ + u₂)) (dbiRightLLR V y₂ u₂) b := by
  rw [dbiRightLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  rw [llrCheckNode_log_div (hV _ _) (hV _ _) (hV _ _) (hV _ _) b]
  simp only [dbiOriC_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  induction b using zmod_two_cases
  · simp
  · simp [h11]

/-- Lemma 2, equation \eqref{eq:llr-swpc-right} (right LLR of $V_0^{(2)}$):
$R_0^{(2)}(y_1, y_2, u_1, u_2; b) = f_+(R(y_1; u_1 + b), R(y_2; b), u_2)$. -/
theorem rightLLR_dbiSwpC {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ u₂ b : ZMod 2) :
    dbiRightLLR (dbiSwpC V) (y₁, y₂, u₁, u₂) b =
      llrCheckNode (dbiRightLLR V y₁ (u₁ + b)) (dbiRightLLR V y₂ b) u₂ := by
  rw [dbiRightLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  rw [llrCheckNode_log_div (hV _ _) (hV _ _) (hV _ _) (hV _ _) u₂]
  simp only [dbiSwpC_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  induction u₂ using zmod_two_cases
  · simp
  · simp [h11]

/-- Lemma 2, equation \eqref{eq:llr-addc-right} (right LLR of $V_1^{(2)}$):
$R_1^{(2)}(y_1, y_2, u_1, u_2; b) =
f_+(R(y_1; u_1 + u_2 + b), R(y_2; u_2 + b), b)$. -/
theorem rightLLR_dbiAddC {Y : Type*} {V : (ZMod 2 × ZMod 2) → Y → ℝ}
    (hV : ∀ u y, 0 < V u y) (y₁ y₂ : Y) (u₁ u₂ b : ZMod 2) :
    dbiRightLLR (dbiAddC V) (y₁, y₂, u₁, u₂) b =
      llrCheckNode (dbiRightLLR V y₁ (u₁ + u₂ + b)) (dbiRightLLR V y₂ (u₂ + b)) b := by
  rw [dbiRightLLR_def, dbiRightLLR_def, dbiRightLLR_def]
  rw [llrCheckNode_log_div (hV _ _) (hV _ _) (hV _ _) (hV _ _) b]
  simp only [dbiAddC_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  induction b using zmod_two_cases
  · simp
  · simp [h11, add_assoc]

/-! ### Auxiliary function $g$ and counterexample to printed equation \eqref{eq:llr-b} -/

/-- Auxiliary function $g(a, b, c) = a - \max\{0, b\} + \max\{0, c\}$ from Lemma 2
(`\label{lm:approx-llrs}`, `arXiv:2601.10808v2`, `abs-decoding.tex:L483`). -/
def lemma2G (a b c : ℝ) : ℝ :=
  a - max 0 b + max 0 c

/-- Definitional unfolding of `lemma2G`. -/
theorem lemma2G_def (a b c : ℝ) :
    lemma2G a b c = a - max 0 b + max 0 c := by
  rfl

/-- Counterexample to the printed compact equation \eqref{eq:llr-b} in Lemma 2
(`arXiv:2601.10808v2`, `abs-decoding.tex:L456-460,L483`) for both $s = 0$ and $s = 1$:
with $g(a, b, c) = a - \max\{0, b\} + \max\{0, c\}$, the normalized positive binary-output DBI
channel $V((0,0), \mathrm{false}) = e / (e + 1)$, $V((0,0), \mathrm{true}) = 1 / (e + 1)$,
and $V(u, \mathrm{false}) = 1 / (e + 1)$, $V(u, \mathrm{true}) = e / (e + 1)$ for $u \neq (0,0)$
satisfies at $(y_1, y_2, u_1) = (\mathrm{false}, \mathrm{false}, 0)$ that $L_0^{(1)} = 1 \neq -1 =
g(R_{-1}^{(1)}(1), R_0^{(1)}(0), R_0^{(1)}(1))$ and $L_1^{(1)} = 1 \neq -2 =
g(-R_{-1}^{(1)}(1), R_1^{(1)}(0), R_1^{(1)}(1))$. -/
theorem lemma2_eq_llr_b_counterexample :
    ∃ V : (ZMod 2 × ZMod 2) → Bool → ℝ,
      (∀ u y, 0 < V u y) ∧
      (∀ u, V u false + V u true = 1) ∧
      dbiLeftLLR (dbiSwpB V) (false, false, 0) ≠
        lemma2G (dbiRightLLR (dbiOriB V) (false, false, 0) 1)
          (dbiRightLLR (dbiSwpB V) (false, false, 0) 0)
          (dbiRightLLR (dbiSwpB V) (false, false, 0) 1) ∧
      dbiLeftLLR (dbiAddB V) (false, false, 0) ≠
        lemma2G (-dbiRightLLR (dbiOriB V) (false, false, 0) 1)
          (dbiRightLLR (dbiAddB V) (false, false, 0) 0)
          (dbiRightLLR (dbiAddB V) (false, false, 0) 1) := by
  let c : ℝ := (Real.exp 1 + 1)⁻¹
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hden : 0 < Real.exp 1 + 1 := by linarith
  have hc : 0 < c := inv_pos.mpr hden
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hsum : Real.exp 1 * c + c = 1 := by
    have hne : Real.exp 1 + 1 ≠ 0 := ne_of_gt hden
    dsimp only [c]
    field_simp
  let V : (ZMod 2 × ZMod 2) → Bool → ℝ :=
    fun u y ↦
      if u = (0, 0) then (if y then c else Real.exp 1 * c)
      else (if y then Real.exp 1 * c else c)
  have hV : ∀ u y, 0 < V u y := fun u y ↦ by
    dsimp only [V]
    split_ifs
    · exact hc
    · exact mul_pos he1 hc
    · exact mul_pos he1 hc
    · exact hc
  have hVnorm : ∀ u, V u false + V u true = 1 := fun u ↦ by
    dsimp only [V]
    by_cases hu : u = (0, 0)
    · simp only [hu, ↓reduceIte, Bool.false_eq_true]
      exact hsum
    · simp only [hu, ↓reduceIte, Bool.false_eq_true]
      linarith [hsum]
  have hV00 : V (0, 0) false = Real.exp 1 * c := by simp [V]
  have hV01 : V (0, 1) false = c := by
    have hne : ((0, 1) : ZMod 2 × ZMod 2) ≠ (0, 0) := by decide
    simp [V, hne]
  have hV10 : V (1, 0) false = c := by
    have hne : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 0) := by decide
    simp [V, hne]
  have hV11 : V (1, 1) false = c := by
    have hne : ((1, 1) : ZMod 2 × ZMod 2) ≠ (0, 0) := by decide
    simp [V, hne]
  have h00 : (0 : ZMod 2) + 0 = 0 := zero_add 0
  have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  have h10 : (1 : ZMod 2) + 0 = 1 := add_zero 1
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hori00 : dbiOriB V (0, 0) (false, false, 0) = Real.exp 2 * c ^ 2 := by
    rw [dbiOriB_apply, h00, h01, hV00, hV01]
    have hlhs : (Real.exp 1 * c) * (Real.exp 1 * c) = Real.exp 2 * c ^ 2 := by
      have h11r : (1 : ℝ) + 1 = 2 := by ring
      calc (Real.exp 1 * c) * (Real.exp 1 * c)
          = (Real.exp 1 * Real.exp 1) * c ^ 2 := by ring
        _ = Real.exp (1 + 1) * c ^ 2 := by rw [← Real.exp_add]
        _ = Real.exp 2 * c ^ 2 := by rw [h11r]
    have hrhs : c * c = c ^ 2 := by ring
    rw [hlhs, hrhs]
    refine max_eq_left ?_
    have hle : (1 : ℝ) ≤ Real.exp 2 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [hc2]
  have hori01 : dbiOriB V (0, 1) (false, false, 0) = Real.exp 1 * c ^ 2 := by
    rw [dbiOriB_apply, h00, h11, hV01, hV00]
    have h1 : c * (Real.exp 1 * c) = Real.exp 1 * c ^ 2 := by ring
    have h2 : (Real.exp 1 * c) * c = Real.exp 1 * c ^ 2 := by ring
    rw [h1, h2, max_self]
  have hori10 : dbiOriB V (1, 0) (false, false, 0) = c ^ 2 := by
    rw [dbiOriB_apply, h01, hV10, hV11]
    have h1 : c * c = c ^ 2 := by ring
    rw [h1, max_self]
  have hori11 : dbiOriB V (1, 1) (false, false, 0) = c ^ 2 := by
    rw [dbiOriB_apply, h01, h11, hV11, hV10]
    have h1 : c * c = c ^ 2 := by ring
    rw [h1, max_self]
  have hc2ne : c ^ 2 ≠ 0 := ne_of_gt hc2
  have hRori1 : dbiRightLLR (dbiOriB V) (false, false, 0) 1 = 0 := by
    rw [dbiRightLLR_def, hori10, hori11, div_self hc2ne, Real.log_one]
  have hRswp0 : dbiRightLLR (dbiSwpB V) (false, false, 0) 0 = 2 := by
    rw [dbiRightLLR_def, dbiSwpB_eq_dbiOriB_swap, dbiSwpB_eq_dbiOriB_swap, hori00, hori10,
      mul_div_cancel_right₀ _ hc2ne, Real.log_exp]
  have hRswp1 : dbiRightLLR (dbiSwpB V) (false, false, 0) 1 = 1 := by
    rw [dbiRightLLR_def, dbiSwpB_eq_dbiOriB_swap, dbiSwpB_eq_dbiOriB_swap, hori01, hori11,
      mul_div_cancel_right₀ _ hc2ne, Real.log_exp]
  have hRadd0 : dbiRightLLR (dbiAddB V) (false, false, 0) 0 = 2 := by
    rw [dbiRightLLR_def, dbiAddB_eq_dbiOriB_add, dbiAddB_eq_dbiOriB_add, h00, h01, hori00, hori11,
      mul_div_cancel_right₀ _ hc2ne, Real.log_exp]
  have hRadd1 : dbiRightLLR (dbiAddB V) (false, false, 0) 1 = -1 := by
    rw [dbiRightLLR_def, dbiAddB_eq_dbiOriB_add, dbiAddB_eq_dbiOriB_add, h10, h11, hori10, hori01]
    have hdiv : c ^ 2 / (Real.exp 1 * c ^ 2) = (Real.exp 1)⁻¹ := by
      field_simp [hc2ne]
    rw [hdiv, Real.log_inv, Real.log_exp]
  refine ⟨V, hV, hVnorm, ?_, ?_⟩
  · rw [llr_dbiSwpB hV false false 0, lemma2G_def, hRori1, hRswp0, hRswp1,
      max_eq_right (by linarith : (0 : ℝ) ≤ 2), max_eq_right (by linarith : (0 : ℝ) ≤ 1)]
    intro h
    linarith
  · rw [llr_dbiAddB hV false false 0, lemma2G_def, hRori1, hRadd0, hRadd1,
      max_eq_right (by linarith : (0 : ℝ) ≤ 2), min_eq_right (by linarith : (-1 : ℝ) ≤ 0),
      max_eq_left (by linarith : (-1 : ℝ) ≤ 0)]
    intro h
    linarith

end Papers.arxiv_2601_10808
