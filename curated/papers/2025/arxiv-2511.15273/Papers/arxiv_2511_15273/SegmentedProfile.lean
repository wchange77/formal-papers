module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "RLS Framework with
   Segmentation of the Forgetting Profile and Low Rank Updates", arXiv:2511.15273,
   https://arxiv.org/abs/2511.15273, DOI: https://doi.org/10.5120/ijca2025925940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Segmented Exponential Forgetting Profile and Telescoping Window Updates

Formalization of the three-segment forgetting profile, sliding-window weighted least squares
objective, batch information matrix $A_k$, single-rate exponential information matrix, augmented
regressor matrix $Q_k$, diagonal sign signature matrix $D$, augmented output vector $\tilde{y}_k$,
and shift-telescoping recursion from Sections `\label{fp}` and `\label{reclr}` of *RLS Framework
with Segmentation of the Forgetting Profile and Low Rank Updates* (`arXiv:2511.15273`).

Over a sliding window of length $w \ge p + 1$, the segmented profile weights recent samples
$0 \le j \le p$ with rapid forgetting factor $\beta^j$ and older samples $p + 1 \le j \le w - 1$
with dropped slow-forgetting tail $\lambda^{m + (j - p)}$. Telescoping across consecutive windows
yields $A_k = \lambda A_{k-1} + Q_k D Q_k^{\mathsf{T}}$ and the matching right-hand side update
$b_k = \lambda b_{k-1} + Q_k D \tilde{y}_k$ as rank-$(p+3)$ updates (both for $w \ge p + 2$ and at
the sharp boundary $w = p + 1$).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.15273»`:

* `segWeight`, `segWeight_le_pow_of_le`, `segWeight_tail_ge_pow`, `segWeight_ge_pow_of_succ_le`:
  three-segment forgetting weights $w_j$ on the sliding window and comparisons with single-rate
  curves $\lambda^j$ and $\beta^j$.
* `segLag`, `segScale`, `segDiag`, `segSignature`: rank-$(p + 3)$ lag offsets, square-root scaling
  factors, diagonal signs, and signature matrix $D$.
* `augRegressor`, `augOutput`, `batchInfo`, `expWindowInfo`, `batchRhs`, `segWlsObjective`:
  augmented regressor $Q_k$, output $\tilde{y}_k$, segmented batch information matrix $A_k$,
  single-rate exponential window information matrix, normal-equation vector $b_k$, and weighted
  least squares objective.
* `batchInfo_eq_recent_add_tail`, `batchInfo_zero_zero_eq_expWindowInfo`: recent-plus-tail
  decomposition of $A_k$ for $p + 1 \le w$ and reduction to `expWindowInfo` at $p = m = 0$.
* `batchInfo_eq_update`, `batchRhs_eq_update`, `batchInfo_eq_update_of_add_one_le`,
  `batchRhs_eq_update_of_add_one_le`: exact telescoping update identities
  $A_k = \lambda A_{k-1} + Q_k D Q_k^{\mathsf{T}}$ and $b_k = \lambda b_{k-1} + Q_k D \tilde{y}_k$
  for $w \ge p + 2$ and sharp $w \ge p + 1$.
* `expWindowInfo_isSymm`, `expWindowInfo_posSemidef`, `expWindowInfo_sub_batchInfo_posSemidef`,
  `batchInfo_sub_expWindowInfo_posSemidef`, `batchInfo_sub_batchInfo_posSemidef_of_param_le`,
  `sum_vecMulVec_sub_batchInfo_posSemidef`: symmetry, positive semidefiniteness, and
  three-profile Loewner comparisons.
* `segWlsObjective_eq_add_of_normalEq`, `isMinOn_segWlsObjective_iff_normalEq`,
  `isMinOn_segWlsObjective_iff_eq_inv_mulVec`: global weighted least squares optimality and
  uniqueness under invertible information matrices.
* `paperSegProfile_valid_witness`, `smallWindow_telescoping_witness`,
  `telescoping_fails_when_w_le_p`: benchmark profile verification and sharpness witness when
  $w \le p$ ($w = 1, p = 1$).

## Source correspondence

From `LowRank_Arxiv2.tex` (`arXiv:2511.15273`):
* Section `\label{fp}`, Fig. `\label{figseg1}`, Fig. `\label{figcimer1}`:
  `Papers.«arxiv-2511.15273».segWeight`, `Papers.«arxiv-2511.15273».segWeight_drop_lt`,
  `Papers.«arxiv-2511.15273».segWeight_le_pow_of_le`,
  `Papers.«arxiv-2511.15273».segWeight_tail_ge_pow`,
  `Papers.«arxiv-2511.15273».segWeight_ge_pow_of_succ_le`,
  `Papers.«arxiv-2511.15273».expWindowInfo`,
  `Papers.«arxiv-2511.15273».expWindowInfo_sub_batchInfo_posSemidef`,
  `Papers.«arxiv-2511.15273».batchInfo_sub_expWindowInfo_posSemidef`,
  `Papers.«arxiv-2511.15273».batchInfo_eq_recent_add_tail`,
  `Papers.«arxiv-2511.15273».batchInfo_zero_zero_eq_expWindowInfo`,
  `Papers.«arxiv-2511.15273».paperSegProfile_valid_witness`.
* Section `\label{reclr}`, Eq. `\label{imupdate}`: `Papers.«arxiv-2511.15273».segScale`,
  `Papers.«arxiv-2511.15273».segSignature`, `Papers.«arxiv-2511.15273».augRegressor`,
  `Papers.«arxiv-2511.15273».augOutput`, `Papers.«arxiv-2511.15273».batchInfo_eq_update`,
  `Papers.«arxiv-2511.15273».batchRhs_eq_update`,
  `Papers.«arxiv-2511.15273».batchInfo_eq_update_of_add_one_le`,
  `Papers.«arxiv-2511.15273».batchRhs_eq_update_of_add_one_le`.

## Formalization notes

See `Papers/arxiv-2511.15273/README.md` for formalization notes.
-/

public section

namespace Papers.arxiv_2511_15273

open scoped Matrix

/-! ### Three-Segment Forgetting Profile Weights -/

section SegWeight

/-- Segmented exponential forgetting profile weight at lag $j \in \mathbb{N}$:
$\beta^j$ for recent observations $j \le p$ and $\lambda^{m + (j - p)}$ for older observations
$j > p$. -/
def segWeight (p m : ℕ) (β lam : ℝ) (j : ℕ) : ℝ :=
  if j ≤ p then β ^ j else lam ^ (m + (j - p))

lemma segWeight_def (p m : ℕ) (β lam : ℝ) (j : ℕ) :
    segWeight p m β lam j = if j ≤ p then β ^ j else lam ^ (m + (j - p)) := by
  unfold segWeight; rfl

@[simp, grind =]
lemma segWeight_zero (p m : ℕ) (β lam : ℝ) : segWeight p m β lam 0 = 1 := by
  simp [segWeight]

lemma segWeight_of_le {p m : ℕ} (β lam : ℝ) {j : ℕ} (hj : j ≤ p) :
    segWeight p m β lam j = β ^ j := by
  simp [segWeight, hj]

lemma segWeight_of_gt {p m : ℕ} (β lam : ℝ) {j : ℕ} (hj : p < j) :
    segWeight p m β lam j = lam ^ (m + (j - p)) := by
  simp [segWeight, Nat.not_le.mpr hj]

lemma segWeight_at_p (p m : ℕ) (β lam : ℝ) : segWeight p m β lam p = β ^ p :=
  segWeight_of_le β lam le_rfl

lemma segWeight_at_succ_p (p m : ℕ) (β lam : ℝ) :
    segWeight p m β lam (p + 1) = lam ^ (m + 1) := by
  rw [segWeight_of_gt β lam (Nat.lt_succ_self p)]
  simp

/-- Positivity of every weight in the segmented forgetting profile when $0 < \beta$ and
$0 < \lambda$. -/
theorem segWeight_pos {p m : ℕ} {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (j : ℕ) :
    0 < segWeight p m β lam j := by
  by_cases hj : j ≤ p
  · rw [segWeight_of_le β lam hj]
    exact pow_pos hβ j
  · rw [segWeight_of_gt β lam (Nat.lt_of_not_ge hj)]
    exact pow_pos hlam _

/-- Nonnegativity of every weight in the segmented forgetting profile when $0 \le \beta$ and
$0 \le \lambda$. -/
theorem segWeight_nonneg {p m : ℕ} {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (j : ℕ) :
    0 ≤ segWeight p m β lam j := by
  by_cases hj : j ≤ p
  · rw [segWeight_of_le β lam hj]
    exact pow_nonneg hβ j
  · rw [segWeight_of_gt β lam (Nat.lt_of_not_ge hj)]
    exact pow_nonneg hlam _

/-- Upper bound $w_j \le 1$ when $0 \le \beta \le 1$ and $0 \le \lambda \le 1$. -/
theorem segWeight_le_one {p m : ℕ} {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (j : ℕ) :
    segWeight p m β lam j ≤ 1 := by
  by_cases hj : j ≤ p
  · rw [segWeight_of_le β lam hj]
    exact pow_le_one₀ hβ0 hβ1
  · rw [segWeight_of_gt β lam (Nat.lt_of_not_ge hj)]
    exact pow_le_one₀ hlam0 hlam1

/-- Drop inequality across the segment boundary between lag $p$ and lag $p + 1$. -/
theorem segWeight_drop_lt {p m : ℕ} {β lam : ℝ} (hdrop : lam ^ (m + 1) < β ^ p) :
    segWeight p m β lam (p + 1) < segWeight p m β lam p := by
  rwa [segWeight_at_succ_p, segWeight_at_p]

/-- Global antitonicity of the segmented profile under $0 \le \beta \le 1$, $0 \le \lambda \le 1$,
and the transition condition $\lambda^{m+1} \le \beta^p$. -/
theorem segWeight_antitone {p m : ℕ} {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hdrop : lam ^ (m + 1) ≤ β ^ p) :
    Antitone (segWeight p m β lam) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  by_cases h1 : j + 1 ≤ p
  · rw [segWeight_of_le β lam h1, segWeight_of_le β lam (Nat.le_of_succ_le h1), pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hβ0 j) hβ1
  · by_cases h2 : j ≤ p
    · have hj : j = p := by omega
      subst hj
      rwa [segWeight_at_succ_p, segWeight_at_p]
    · have hgt : p < j := Nat.lt_of_not_ge h2
      rw [segWeight_of_gt β lam (by omega), segWeight_of_gt β lam hgt,
        show m + (j + 1 - p) = (m + (j - p)) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hlam0 _) hlam1

/-- Upper bound comparing the segmented profile to the slow exponential curve $\lambda^j$
(Section `\label{fp}`, Fig. `\label{figseg1}`): when $0 \le \beta \le \lambda \le 1$ and
$p \le m$, every weight satisfies $w_j \le \lambda^j$. -/
theorem segWeight_le_pow_of_le {p m : ℕ} {β lam : ℝ} (hβ : 0 ≤ β) (hβlam : β ≤ lam)
    (hlam : lam ≤ 1) (hpm : p ≤ m) (j : ℕ) :
    segWeight p m β lam j ≤ lam ^ j := by
  by_cases hj : j ≤ p
  · rw [segWeight_of_le β lam hj]
    exact pow_le_pow_left₀ hβ hβlam j
  · rw [segWeight_of_gt β lam (Nat.lt_of_not_ge hj)]
    exact pow_le_pow_of_le_one (hβ.trans hβlam) hlam (by omega)

/-- Tail crossover bound comparing the segmented profile to the rapid exponential curve $\beta^j$
(Section `\label{fp}`, Fig. `\label{figseg1}`): once the slow-forgetting tail overtakes
$\beta^{j_0}$ at some lag $j_0 > p$, i.e. $\beta^{j_0} \le \lambda^{m + (j_0 - p)}$, we have
$\beta^j \le w_j$ for all $j \ge j_0$. -/
theorem segWeight_tail_ge_pow {p m j₀ : ℕ} {β lam : ℝ} (hβ : 0 < β) (hβlam : β ≤ lam)
    (hpj₀ : p < j₀) (hcross : β ^ j₀ ≤ lam ^ (m + (j₀ - p))) {j : ℕ} (hj : j₀ ≤ j) :
    β ^ j ≤ segWeight p m β lam j := by
  rw [segWeight_of_gt β lam (lt_of_lt_of_le hpj₀ hj)]
  have hpow : β ^ (j - j₀) ≤ lam ^ (j - j₀) := pow_le_pow_left₀ hβ.le hβlam (j - j₀)
  have hmul : β ^ j₀ * β ^ (j - j₀) ≤ lam ^ (m + (j₀ - p)) * lam ^ (j - j₀) :=
    mul_le_mul hcross hpow (pow_nonneg hβ.le _) (pow_nonneg (hβ.le.trans hβlam) _)
  rw [← pow_add, ← pow_add, show j₀ + (j - j₀) = j by omega,
    show m + (j₀ - p) + (j - j₀) = m + (j - p) by omega] at hmul
  exact hmul

/-- Global lower comparison against the rapid exponential curve $\beta^j$: when $0 < \beta \le
\lambda$ and $\beta^{p+1} \le \lambda^{m+1}$, we have $\beta^j \le w_j$ for all $j \in
\mathbb{N}$. -/
theorem segWeight_ge_pow_of_succ_le {p m : ℕ} {β lam : ℝ} (hβ : 0 < β) (hβlam : β ≤ lam)
    (hcross : β ^ (p + 1) ≤ lam ^ (m + 1)) (j : ℕ) :
    β ^ j ≤ segWeight p m β lam j := by
  by_cases hj : j ≤ p
  · rw [segWeight_of_le β lam hj]
  · have hpj : p < j := Nat.lt_of_not_ge hj
    have hcross' : β ^ (p + 1) ≤ lam ^ (m + ((p + 1) - p)) := by
      simpa using hcross
    exact segWeight_tail_ge_pow hβ hβlam (Nat.lt_succ_self p) hcross' hpj

end SegWeight

/-! ### Rank-(p+3) Scaling Factors and Signature Matrix -/

section SegRankUpdate

/-- Time-lag offsets $c \in \{0, \dots, p + 2\}$ appearing in the rank-$(p + 3)$ segmented
update: lags $0, 1, \dots, p + 1$ for indices $0 \dots p + 1$ and lag $w$ for index $p + 2$. -/
def segLag (w p : ℕ) (c : Fin (p + 3)) : ℕ :=
  if c.val ≤ p + 1 then c.val else w

lemma segLag_def (w p : ℕ) (c : Fin (p + 3)) :
    segLag w p c = if c.val ≤ p + 1 then c.val else w := by
  unfold segLag; rfl

@[simp, grind =]
lemma segLag_of_le {w p : ℕ} {c : Fin (p + 3)} (hc : c.val ≤ p + 1) :
    segLag w p c = c.val := by
  simp [segLag, hc]

@[simp, grind =]
lemma segLag_last (w p : ℕ) : segLag w p (Fin.last (p + 2)) = w := by
  simp [segLag]

/-- Scaling coefficient multiplying the $c$-th column of $Q_k$ and entry of $\tilde{y}_k$. -/
noncomputable def segScale (p m w : ℕ) (β lam : ℝ) (c : Fin (p + 3)) : ℝ :=
  if c.val = 0 then 1
  else if c.val ≤ p then Real.sqrt (|β - lam| * β ^ (c.val - 1))
  else if c.val = p + 1 then Real.sqrt (|lam ^ m - β ^ p| * lam)
  else Real.sqrt (lam ^ (m + w - p))

lemma segScale_def (p m w : ℕ) (β lam : ℝ) (c : Fin (p + 3)) :
    segScale p m w β lam c =
      if c.val = 0 then 1
      else if c.val ≤ p then Real.sqrt (|β - lam| * β ^ (c.val - 1))
      else if c.val = p + 1 then Real.sqrt (|lam ^ m - β ^ p| * lam)
      else Real.sqrt (lam ^ (m + w - p)) := by
  unfold segScale; rfl

@[simp, grind =]
lemma segScale_zero (p m w : ℕ) (β lam : ℝ) : segScale p m w β lam 0 = 1 := by
  simp [segScale]

@[simp, grind =]
lemma segScale_last (p m w : ℕ) (β lam : ℝ) :
    segScale p m w β lam (Fin.last (p + 2)) = Real.sqrt (lam ^ (m + w - p)) := by
  simp [segScale]

/-- Diagonal entries of the rank-$(p + 3)$ sign signature matrix $D$. -/
noncomputable def segDiag (p m : ℕ) (β lam : ℝ) (c : Fin (p + 3)) : ℝ :=
  if c.val = 0 then 1
  else if c.val ≤ p then Real.sign (β - lam)
  else if c.val = p + 1 then Real.sign (lam ^ m - β ^ p)
  else -1

lemma segDiag_def (p m : ℕ) (β lam : ℝ) (c : Fin (p + 3)) :
    segDiag p m β lam c =
      if c.val = 0 then 1
      else if c.val ≤ p then Real.sign (β - lam)
      else if c.val = p + 1 then Real.sign (lam ^ m - β ^ p)
      else -1 := by
  unfold segDiag; rfl

@[simp, grind =]
lemma segDiag_zero (p m : ℕ) (β lam : ℝ) : segDiag p m β lam 0 = 1 := by
  simp [segDiag]

@[simp, grind =]
lemma segDiag_last (p m : ℕ) (β lam : ℝ) : segDiag p m β lam (Fin.last (p + 2)) = -1 := by
  simp [segDiag]

/-- Diagonal sign signature matrix $D \in \mathbb{R}^{(p+3) \times (p+3)}$ from Eq. `(6)`. -/
noncomputable def segSignature (p m : ℕ) (β lam : ℝ) : Matrix (Fin (p + 3)) (Fin (p + 3)) ℝ :=
  Matrix.diagonal (segDiag p m β lam)

lemma segSignature_def (p m : ℕ) (β lam : ℝ) :
    segSignature p m β lam = Matrix.diagonal (segDiag p m β lam) := by
  unfold segSignature; rfl

@[simp, grind =]
lemma segSignature_apply (p m : ℕ) (β lam : ℝ) (a b : Fin (p + 3)) :
    segSignature p m β lam a b = Matrix.diagonal (segDiag p m β lam) a b := by
  unfold segSignature; rfl

private lemma real_sign_mul_abs (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

private lemma real_sign_sq_eq_one_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    Real.sign r * Real.sign r = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> simp [h]

private lemma segDiag_mul_sq_segScale_zero (p m w : ℕ) (β lam : ℝ) :
    segDiag p m β lam 0 * segScale p m w β lam 0 ^ 2 = 1 := by
  simp

private lemma segDiag_mul_sq_segScale_seg1 {p m w : ℕ} {β lam : ℝ} (hβ : 0 ≤ β)
    {c : Fin (p + 3)} (hc0 : c.val ≠ 0) (hcp : c.val ≤ p) :
    segDiag p m β lam c * segScale p m w β lam c ^ 2 =
      segWeight p m β lam c.val - lam * segWeight p m β lam (c.val - 1) := by
  rw [segDiag_def, segScale_def, ite_eq_right hc0, ite_eq_left hcp, ite_eq_right hc0,
    ite_eq_left hcp, Real.sq_sqrt (mul_nonneg (abs_nonneg _) (pow_nonneg hβ _)),
    ← mul_assoc, real_sign_mul_abs, segWeight_of_le β lam hcp,
    segWeight_of_le β lam (by omega : c.val - 1 ≤ p)]
  have hpow : β ^ c.val = β * β ^ (c.val - 1) := by
    have hcv : c.val = (c.val - 1) + 1 := by omega
    conv_lhs => rw [hcv, pow_succ]
    ring
  rw [hpow]
  ring

private lemma segDiag_mul_sq_segScale_drop {p m w : ℕ} {β lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin (p + 3)} (hcp1 : c.val = p + 1) :
    segDiag p m β lam c * segScale p m w β lam c ^ 2 =
      segWeight p m β lam (p + 1) - lam * segWeight p m β lam p := by
  have hc0 : c.val ≠ 0 := by omega
  have hcp : ¬ c.val ≤ p := by omega
  rw [segDiag_def, segScale_def, ite_eq_right hc0, ite_eq_right hcp, ite_eq_left hcp1,
    ite_eq_right hc0, ite_eq_right hcp, ite_eq_left hcp1,
    Real.sq_sqrt (mul_nonneg (abs_nonneg _) hlam),
    ← mul_assoc, real_sign_mul_abs, segWeight_at_succ_p, segWeight_at_p, pow_succ]
  ring

private lemma segDiag_mul_sq_segScale_last {p m w : ℕ} {β lam : ℝ} (hlam : 0 ≤ lam)
    (hpw : p + 2 ≤ w) :
    segDiag p m β lam (Fin.last (p + 2)) * segScale p m w β lam (Fin.last (p + 2)) ^ 2 =
      -(lam * segWeight p m β lam (w - 1)) := by
  rw [segDiag_last, segScale_last, Real.sq_sqrt (pow_nonneg hlam _),
    segWeight_of_gt β lam (by omega : p < w - 1),
    show m + w - p = (m + (w - 1 - p)) + 1 by omega, pow_succ]
  ring

/-- Any zero diagonal entry in `segDiag` forces the corresponding scaling entry `segScale` to
vanish (the initial update and final downdate entries have `segDiag` equal to `1` and `-1`,
respectively, so only the intermediate sign-change entries can vanish). -/
theorem segScale_eq_zero_of_segDiag_eq_zero {p m w : ℕ} {β lam : ℝ} {c : Fin (p + 3)}
    (hc : segDiag p m β lam c = 0) : segScale p m w β lam c = 0 := by
  rw [segDiag_def] at hc
  rw [segScale_def]
  by_cases h0 : c.val = 0
  · simp [h0] at hc
  · rw [ite_eq_right h0] at hc ⊢
    by_cases hp : c.val ≤ p
    · rw [ite_eq_left hp] at hc ⊢
      rw [Real.sign_eq_zero_iff] at hc
      simp [hc]
    · rw [ite_eq_right hp] at hc ⊢
      by_cases h1 : c.val = p + 1
      · rw [ite_eq_left h1] at hc ⊢
        rw [Real.sign_eq_zero_iff] at hc
        simp [hc]
      · rw [ite_eq_right h1] at hc
        norm_num at hc

/-- Characterization of everywhere-nonzero diagonal signs of `segSignature`. -/
theorem forall_segDiag_ne_zero_iff (p m : ℕ) (β lam : ℝ) :
    (∀ c : Fin (p + 3), segDiag p m β lam c ≠ 0) ↔ (p = 0 ∨ β ≠ lam) ∧ lam ^ m ≠ β ^ p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_cases hp : p = 0
      · exact Or.inl hp
      · right
        intro heq
        have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp
        let c1 : Fin (p + 3) := Fin.mk 1 (by omega)
        have hc1_val : c1.val = 1 := rfl
        have h1 := h c1
        have h1_ne0 : c1.val ≠ 0 := by rw [hc1_val]; decide
        have h1_lep : c1.val ≤ p := by rw [hc1_val]; exact hp_pos
        rw [segDiag_def, ite_eq_right h1_ne0, ite_eq_left h1_lep, heq, sub_self,
          Real.sign_zero] at h1
        exact h1 rfl
    · let cp1 : Fin (p + 3) := Fin.mk (p + 1) (by omega)
      have hcp1_val : cp1.val = p + 1 := rfl
      have hp1 := h cp1
      have hp1_ne0 : cp1.val ≠ 0 := by rw [hcp1_val]; omega
      have hp1_nle : ¬ cp1.val ≤ p := by rw [hcp1_val]; omega
      rw [segDiag_def, ite_eq_right hp1_ne0, ite_eq_right hp1_nle, ite_eq_left hcp1_val] at hp1
      intro heq
      rw [heq, sub_self, Real.sign_zero] at hp1
      exact hp1 rfl
  · rintro ⟨hp, hm⟩ c
    rw [segDiag_def]
    split_ifs with h0 hle h1
    · exact one_ne_zero
    · have hne : β - lam ≠ 0 := by
        rcases hp with rfl | hne
        · omega
        · exact sub_ne_zero.mpr hne
      rw [ne_eq, Real.sign_eq_zero_iff]
      exact hne
    · rw [ne_eq, Real.sign_eq_zero_iff]
      exact sub_ne_zero.mpr hm
    · norm_num

/-- `segSignature * segSignature = 1` iff every diagonal entry of `segDiag` is nonzero, i.e., iff
`(p = 0 ∨ β ≠ lam) ∧ lam ^ m ≠ β ^ p`. -/
theorem segSignature_mul_self_iff (p m : ℕ) (β lam : ℝ) :
    segSignature p m β lam * segSignature p m β lam = 1 ↔
      (p = 0 ∨ β ≠ lam) ∧ lam ^ m ≠ β ^ p := by
  rw [← forall_segDiag_ne_zero_iff]
  constructor
  · intro hmul c heq
    have hcc := congrArg (fun M : Matrix (Fin (p + 3)) (Fin (p + 3)) ℝ ↦ M c c) hmul
    simp only [segSignature_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, heq,
      mul_zero, Matrix.one_apply_eq] at hcc
    exact zero_ne_one hcc
  · intro hnz
    rw [segSignature_def, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      have hc := hnz a
      have hsq : segDiag p m β lam a * segDiag p m β lam a = 1 := by
        rw [segDiag_def] at hc ⊢
        split_ifs with h0 hp h1
        · norm_num
        · rw [ite_eq_right h0, ite_eq_left hp] at hc
          exact real_sign_sq_eq_one_of_ne_zero (Real.sign_eq_zero_iff.not.mp hc)
        · rw [ite_eq_right h0, ite_eq_right hp, ite_eq_left h1] at hc
          exact real_sign_sq_eq_one_of_ne_zero (Real.sign_eq_zero_iff.not.mp hc)
        · norm_num
      simpa using hsq
    · simp [Matrix.diagonal, hab]

theorem segSignature_mul_self {p m : ℕ} {β lam : ℝ} (hp : p = 0 ∨ β ≠ lam)
    (hm : lam ^ m ≠ β ^ p) :
    segSignature p m β lam * segSignature p m β lam = 1 :=
  (segSignature_mul_self_iff p m β lam).mpr ⟨hp, hm⟩

theorem isUnit_segSignature_iff (p m : ℕ) (β lam : ℝ) :
    IsUnit (segSignature p m β lam) ↔ (p = 0 ∨ β ≠ lam) ∧ lam ^ m ≠ β ^ p := by
  rw [Matrix.isUnit_iff_isUnit_det, segSignature_def, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff, ← forall_segDiag_ne_zero_iff]
  simp

theorem isUnit_segSignature {p m : ℕ} {β lam : ℝ} (hp : p = 0 ∨ β ≠ lam)
    (hm : lam ^ m ≠ β ^ p) : IsUnit (segSignature p m β lam) :=
  (isUnit_segSignature_iff p m β lam).mpr ⟨hp, hm⟩

theorem segSignature_inv {p m : ℕ} {β lam : ℝ} (hp : p = 0 ∨ β ≠ lam)
    (hm : lam ^ m ≠ β ^ p) :
    (segSignature p m β lam)⁻¹ = segSignature p m β lam :=
  Matrix.inv_eq_right_inv (segSignature_mul_self hp hm)

end SegRankUpdate

/-! ### Window Matrices `Q_k`, `A_k`, Outputs `\tilde{y}_k`, `b_k`, and Telescoping Updates -/

section WindowTelescoping

variable {n : Type*}

/-- Augmented regressor matrix $Q_k \in \mathbb{R}^{n \times (p+3)}$ from Eq. `(6)`. -/
noncomputable def augRegressor (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    Matrix n (Fin (p + 3)) ℝ :=
  Matrix.of fun i c ↦ segScale p m w β lam c * φ (k - (segLag w p c : ℤ)) i

lemma augRegressor_def (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    augRegressor φ w p m β lam k =
      Matrix.of fun i c ↦ segScale p m w β lam c * φ (k - (segLag w p c : ℤ)) i := by
  unfold augRegressor; rfl

@[simp, grind =]
lemma augRegressor_apply (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (i : n) (c : Fin (p + 3)) :
    augRegressor φ w p m β lam k i c = segScale p m w β lam c * φ (k - (segLag w p c : ℤ)) i := by
  unfold augRegressor; rfl

/-- Augmented output vector $\tilde{y}_k \in \mathbb{R}^{p+3}$ from Eq. `(8)`. -/
noncomputable def augOutput (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) : Fin (p + 3) → ℝ :=
  fun c ↦ segScale p m w β lam c * y (k - (segLag w p c : ℤ))

lemma augOutput_def (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    augOutput y w p m β lam k =
      fun c ↦ segScale p m w β lam c * y (k - (segLag w p c : ℤ)) := by
  unfold augOutput; rfl

@[simp, grind =]
lemma augOutput_apply (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (c : Fin (p + 3)) :
    augOutput y w p m β lam k c = segScale p m w β lam c * y (k - (segLag w p c : ℤ)) := by
  unfold augOutput; rfl

/-- Sliding-window segmented information matrix
$A_k = \sum_{j=0}^{w-1} w_j \varphi_{k-j} \varphi_{k-j}^{\mathsf{T}}$. -/
def batchInfo (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) : Matrix n n ℝ :=
  ∑ j : Fin w,
    segWeight p m β lam j.val • Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ)))

lemma batchInfo_def (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    batchInfo φ w p m β lam k = ∑ j : Fin w,
      segWeight p m β lam j.val • Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
  unfold batchInfo; rfl

@[simp, grind =]
lemma batchInfo_apply (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (i l : n) :
    batchInfo φ w p m β lam k i l =
      ∑ j : Fin w, segWeight p m β lam j.val * (φ (k - (j.val : ℤ)) i * φ (k - (j.val : ℤ)) l) := by
  simp [batchInfo_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- Single-rate exponential forgetting sliding-window information matrix
$\sum_{j=0}^{w-1} \gamma^j \varphi_{k-j} \varphi_{k-j}^{\mathsf{T}}$ (representing the rapid
dashed curve $\gamma = \beta$ and slow tail curve $\gamma = \lambda$ in Fig. `\label{figseg1}`). -/
def expWindowInfo (φ : ℤ → n → ℝ) (w : ℕ) (γ : ℝ) (k : ℤ) : Matrix n n ℝ :=
  ∑ j : Fin w, γ ^ j.val • Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ)))

lemma expWindowInfo_def (φ : ℤ → n → ℝ) (w : ℕ) (γ : ℝ) (k : ℤ) :
    expWindowInfo φ w γ k = ∑ j : Fin w,
      γ ^ j.val • Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
  unfold expWindowInfo; rfl

@[simp, grind =]
lemma expWindowInfo_apply (φ : ℤ → n → ℝ) (w : ℕ) (γ : ℝ) (k : ℤ) (i l : n) :
    expWindowInfo φ w γ k i l =
      ∑ j : Fin w, γ ^ j.val * (φ (k - (j.val : ℤ)) i * φ (k - (j.val : ℤ)) l) := by
  simp [expWindowInfo_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- When $p = 0$ and $m = 0$, the segmented batch information matrix reduces identically to the
single-rate exponential window information matrix `expWindowInfo φ w lam k`. -/
theorem batchInfo_zero_zero_eq_expWindowInfo (φ : ℤ → n → ℝ) (w : ℕ) (β lam : ℝ) (k : ℤ) :
    batchInfo φ w 0 0 β lam k = expWindowInfo φ w lam k := by
  rw [batchInfo_def, expWindowInfo_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · simp [hj]
  · rw [segWeight_of_gt β lam hj]
    simp

/-- Two-segment decomposition of the batch information matrix $A_k$ for $p + 1 \le w$ into the
rapidly forgetting recent segment ($0 \le j \le p$) and the dropped slow-forgetting tail
($p + 1 \le j < w$). -/
theorem batchInfo_eq_recent_add_tail (φ : ℤ → n → ℝ) {w p : ℕ} (m : ℕ) (β lam : ℝ)
    (hpw : p + 1 ≤ w) (k : ℤ) :
    batchInfo φ w p m β lam k =
      (∑ j ∈ Finset.range (p + 1),
        β ^ j • Matrix.vecMulVec (φ (k - (j : ℤ))) (φ (k - (j : ℤ)))) +
        ∑ j ∈ Finset.Ico (p + 1) w,
          lam ^ (m + (j - p)) • Matrix.vecMulVec (φ (k - (j : ℤ))) (φ (k - (j : ℤ))) := by
  rw [batchInfo_def,
    Fin.sum_univ_eq_sum_range (fun j ↦
      segWeight p m β lam j • Matrix.vecMulVec (φ (k - (j : ℤ))) (φ (k - (j : ℤ)))),
    ← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (p + 1)) hpw,
    Nat.Ico_zero_eq_range]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [segWeight_of_le β lam (Nat.lt_succ_iff.mp hj)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [segWeight_of_gt β lam (Nat.lt_of_succ_le hj.1)]

/-- Sliding-window normal-equation right-hand side
$b_k = \sum_{j=0}^{w-1} w_j y_{k-j} \varphi_{k-j}$. -/
def batchRhs (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) : n → ℝ :=
  ∑ j : Fin w, (segWeight p m β lam j.val * y (k - (j.val : ℤ))) • φ (k - (j.val : ℤ))

lemma batchRhs_def (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    batchRhs φ y w p m β lam k =
      ∑ j : Fin w, (segWeight p m β lam j.val * y (k - (j.val : ℤ))) • φ (k - (j.val : ℤ)) := by
  unfold batchRhs; rfl

@[simp, grind =]
lemma batchRhs_apply (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) (i : n) :
    batchRhs φ y w p m β lam k i =
      ∑ j : Fin w, segWeight p m β lam j.val * y (k - (j.val : ℤ)) * φ (k - (j.val : ℤ)) i := by
  simp [batchRhs_def, Finset.sum_apply, smul_eq_mul]

/-- Segmented sliding-window weighted least squares objective
$\sum_{j=0}^{w-1} w_j (y_{k-j} - \varphi_{k-j}^{\mathsf{T}} \theta)^2$. -/
def segWlsObjective [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (θ : n → ℝ) : ℝ :=
  ∑ j : Fin w, segWeight p m β lam j.val * (y (k - (j.val : ℤ)) - φ (k - (j.val : ℤ)) ⬝ᵥ θ) ^ 2

lemma segWlsObjective_def [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (θ : n → ℝ) :
    segWlsObjective φ y w p m β lam k θ =
      ∑ j : Fin w, segWeight p m β lam j.val *
        (y (k - (j.val : ℤ)) - φ (k - (j.val : ℤ)) ⬝ᵥ θ) ^ 2 := by
  unfold segWlsObjective; rfl

@[simp, grind =]
lemma segWlsObjective_apply [Fintype n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) (β lam : ℝ)
    (k : ℤ) (θ : n → ℝ) :
    segWlsObjective φ y w p m β lam k θ =
      ∑ j : Fin w, segWeight p m β lam j.val *
        (y (k - (j.val : ℤ)) - φ (k - (j.val : ℤ)) ⬝ᵥ θ) ^ 2 := by
  unfold segWlsObjective; rfl

private lemma window_sum_telescoping {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (g : ℕ → ℝ) :
    (∑ j : Fin w, segWeight p m β lam j.val * g j.val) -
        lam * (∑ j : Fin w, segWeight p m β lam j.val * g (j.val + 1)) =
      ∑ c : Fin (p + 3),
        segDiag p m β lam c * segScale p m w β lam c ^ 2 * g (segLag w p c) := by
  have hw0 : 0 < w := by omega
  have h1p : 1 ≤ p + 1 := by omega
  have hp1w : p + 1 ≤ w := by omega
  have hp2w : p + 2 ≤ w := hpw
  have hL1 : (∑ j : Fin w, segWeight p m β lam j.val * g j.val) =
      g 0 + ∑ j ∈ Finset.Ico 1 w, segWeight p m β lam j * g j := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ segWeight p m β lam j * g j),
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hw0, zero_add, segWeight_zero,
      one_mul]
  have hL2 : lam * (∑ j : Fin w, segWeight p m β lam j.val * g (j.val + 1)) =
      (∑ j ∈ Finset.Ico 1 w, lam * segWeight p m β lam (j - 1) * g j) +
        lam * segWeight p m β lam (w - 1) * g w := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ segWeight p m β lam j * g (j + 1)), Finset.mul_sum,
      ← Nat.Ico_zero_eq_range]
    have hshift :
        (∑ j ∈ Finset.Ico 0 w, lam * (segWeight p m β lam j * g (j + 1))) =
          ∑ j ∈ Finset.Ico 1 (w + 1), lam * segWeight p m β lam (j - 1) * g j := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; simp [mul_assoc]
    rw [hshift, Finset.sum_Ico_succ_top (by omega : 1 ≤ w)]
  have hdiff_Ico :
      (∑ j ∈ Finset.Ico 1 w, segWeight p m β lam j * g j) -
          (∑ j ∈ Finset.Ico 1 w, lam * segWeight p m β lam (j - 1) * g j) =
        (∑ j ∈ Finset.Ico 1 (p + 1),
            (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j) +
          (segWeight p m β lam (p + 1) - lam * segWeight p m β lam p) * g (p + 1) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [← Finset.sum_Ico_consecutive _ h1p hp1w,
      ← Finset.sum_Ico_consecutive _ (by omega : p + 1 ≤ p + 2) hp2w,
      Finset.sum_Ico_succ_top (le_refl (p + 1))]
    have htail :
        (∑ j ∈ Finset.Ico (p + 2) w,
            (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [segWeight_of_gt β lam (by omega), segWeight_of_gt β lam (by omega),
        show m + (j - p) = (m + (j - 1 - p)) + 1 by omega, pow_succ]
      ring
    simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, zero_add, add_zero, htail]
  have hRHS :
      (∑ c : Fin (p + 3),
          segDiag p m β lam c * segScale p m w β lam c ^ 2 * g (segLag w p c)) =
        g 0 +
          (∑ j ∈ Finset.Ico 1 (p + 1),
            (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j) +
          (segWeight p m β lam (p + 1) - lam * segWeight p m β lam p) * g (p + 1) -
          lam * segWeight p m β lam (w - 1) * g w := by
    rw [Fin.sum_univ_castSucc, segDiag_mul_sq_segScale_last hlam hpw, segLag_last]
    have hcast :
        (∑ i : Fin (p + 2),
            segDiag p m β lam i.castSucc * segScale p m w β lam i.castSucc ^ 2 *
              g (segLag w p i.castSucc)) =
          (∑ i : Fin (p + 1),
            segDiag p m β lam i.castSucc.castSucc *
              segScale p m w β lam i.castSucc.castSucc ^ 2 *
              g (segLag w p i.castSucc.castSucc)) +
            (segWeight p m β lam (p + 1) - lam * segWeight p m β lam p) * g (p + 1) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      have hc1 : (Fin.last (p + 1) : Fin (p + 2)).castSucc.val = p + 1 := rfl
      rw [segDiag_mul_sq_segScale_drop hlam hc1, segLag_of_le (by omega), hc1]
    have hseg1 :
        (∑ i : Fin (p + 1),
            segDiag p m β lam i.castSucc.castSucc *
              segScale p m w β lam i.castSucc.castSucc ^ 2 *
              g (segLag w p i.castSucc.castSucc)) =
          g 0 + ∑ j ∈ Finset.Ico 1 (p + 1),
            (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j := by
      rw [Fin.sum_univ_succ]
      congr 1
      · change segDiag p m β lam 0 * segScale p m w β lam 0 ^ 2 * g (segLag w p 0) = g 0
        rw [segDiag_mul_sq_segScale_zero, segLag_of_le (by simp)]
        simp
      · refine Finset.sum_bij (fun (j : Fin p) _ ↦ j.val + 1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro j _
          let c : Fin (p + 3) := j.succ.castSucc.castSucc
          have hc0 : c.val ≠ 0 := by dsimp [c]; omega
          have hcp : c.val ≤ p := by dsimp [c]; omega
          have hval : c.val = j.val + 1 := rfl
          change segDiag p m β lam c * segScale p m w β lam c ^ 2 * g (segLag w p c) =
            (segWeight p m β lam (j.val + 1) - lam * segWeight p m β lam (j.val + 1 - 1)) *
              g (j.val + 1)
          rw [segDiag_mul_sq_segScale_seg1 hβ hc0 hcp, segLag_of_le (by omega), hval]
    rw [hcast, hseg1]
    ring
  rw [hL1, hL2, hRHS]
  linarith

/-- **Information matrix rank-(p+3) telescoping update**:
$A_k = \lambda A_{k-1} + Q_k D Q_k^{\mathsf{T}}$ for all $k \in \mathbb{Z}$, provided
$p + 2 \le w$, $0 \le \beta$, and $0 \le \lambda$. -/
theorem batchInfo_eq_update (φ : ℤ → n → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) :
    batchInfo φ w p m β lam k =
      lam • batchInfo φ w p m β lam (k - 1) +
        augRegressor φ w p m β lam k * segSignature p m β lam *
          (augRegressor φ w p m β lam k)ᵀ := by
  ext i l
  simp only [Matrix.add_apply, Matrix.smul_apply, batchInfo_apply, smul_eq_mul, segSignature_def]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, augRegressor_apply]
  have hk_shift : ∀ j : ℕ, k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) := fun j ↦ by
    push_cast; ring
  simp_rw [hk_shift]
  have htel := window_sum_telescoping (m := m) hpw hβ hlam
    (fun j ↦ φ (k - (j : ℤ)) i * φ (k - (j : ℤ)) l)
  have hQ :
      (∑ c : Fin (p + 3),
          segScale p m w β lam c * φ (k - (segLag w p c : ℤ)) i * segDiag p m β lam c *
            (segScale p m w β lam c * φ (k - (segLag w p c : ℤ)) l)) =
        ∑ c : Fin (p + 3),
          segDiag p m β lam c * segScale p m w β lam c ^ 2 *
            (φ (k - (segLag w p c : ℤ)) i * φ (k - (segLag w p c : ℤ)) l) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hQ]
  linarith

/-- **Normal-equation RHS rank-(p+3) telescoping update**:
$b_k = \lambda b_{k-1} + Q_k D \tilde{y}_k$ for all $k \in \mathbb{Z}$, provided
$p + 2 \le w$, $0 \le \beta$, and $0 \le \lambda$. -/
theorem batchRhs_eq_update (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 2 ≤ w) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) :
    batchRhs φ y w p m β lam k =
      lam • batchRhs φ y w p m β lam (k - 1) +
        augRegressor φ w p m β lam k *ᵥ
          (segSignature p m β lam *ᵥ augOutput y w p m β lam k) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, batchRhs_apply, smul_eq_mul, segSignature_def]
  rw [Matrix.mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal, augRegressor_apply, augOutput_apply]
  have hk_shift : ∀ j : ℕ, k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) := fun j ↦ by
    push_cast; ring
  simp_rw [hk_shift]
  have htel := window_sum_telescoping (m := m) hpw hβ hlam
    (fun j ↦ y (k - (j : ℤ)) * φ (k - (j : ℤ)) i)
  have hQ :
      (∑ c : Fin (p + 3),
          segScale p m w β lam c * φ (k - (segLag w p c : ℤ)) i *
            (segDiag p m β lam c *
              (segScale p m w β lam c * y (k - (segLag w p c : ℤ))))) =
        ∑ c : Fin (p + 3),
          segDiag p m β lam c * segScale p m w β lam c ^ 2 *
            (y (k - (segLag w p c : ℤ)) * φ (k - (segLag w p c : ℤ)) i) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hassoc : ∀ (j : ℕ) (t : ℤ),
      segWeight p m β lam j * y t * φ t i = segWeight p m β lam j * (y t * φ t i) :=
    fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hassoc]
  rw [hQ]
  linarith

private lemma window_sum_telescoping_add_one {p m : ℕ} {β lam : ℝ}
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (g : ℕ → ℝ) :
    (∑ j : Fin (p + 1), segWeight p m β lam j.val * g j.val) -
        lam * (∑ j : Fin (p + 1), segWeight p m β lam j.val * g (j.val + 1)) =
      ∑ c : Fin (p + 3),
        segDiag p m β lam c * segScale p m (p + 1) β lam c ^ 2 * g (segLag (p + 1) p c) := by
  have hL1 : (∑ j : Fin (p + 1), segWeight p m β lam j.val * g j.val) =
      g 0 + ∑ j ∈ Finset.Ico 1 (p + 1), segWeight p m β lam j * g j := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ segWeight p m β lam j * g j),
      ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p),
      zero_add, segWeight_zero, one_mul]
  have hL2 : lam * (∑ j : Fin (p + 1), segWeight p m β lam j.val * g (j.val + 1)) =
      (∑ j ∈ Finset.Ico 1 (p + 1), lam * segWeight p m β lam (j - 1) * g j) +
        lam * β ^ p * g (p + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ segWeight p m β lam j * g (j + 1)), Finset.mul_sum,
      ← Nat.Ico_zero_eq_range]
    have hshift :
        (∑ j ∈ Finset.Ico 0 (p + 1), lam * (segWeight p m β lam j * g (j + 1))) =
          ∑ j ∈ Finset.Ico 1 (p + 2), lam * segWeight p m β lam (j - 1) * g j := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; simp [mul_assoc]
    rw [hshift, Finset.sum_Ico_succ_top (by omega : 1 ≤ p + 1), Nat.add_sub_cancel,
      segWeight_at_p]
  have hdiff_Ico :
      (∑ j ∈ Finset.Ico 1 (p + 1), segWeight p m β lam j * g j) -
          (∑ j ∈ Finset.Ico 1 (p + 1), lam * segWeight p m β lam (j - 1) * g j) =
        ∑ j ∈ Finset.Ico 1 (p + 1),
          (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
  have hlast :
      segDiag p m β lam (Fin.last (p + 2)) * segScale p m (p + 1) β lam (Fin.last (p + 2)) ^ 2 =
        -(lam ^ (m + 1)) := by
    rw [segDiag_last, segScale_last, show m + (p + 1) - p = m + 1 by omega,
      Real.sq_sqrt (pow_nonneg hlam _)]
    ring
  have hRHS :
      (∑ c : Fin (p + 3),
          segDiag p m β lam c * segScale p m (p + 1) β lam c ^ 2 * g (segLag (p + 1) p c)) =
        g 0 +
          (∑ j ∈ Finset.Ico 1 (p + 1),
            (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j) +
          (lam ^ (m + 1) - lam * β ^ p) * g (p + 1) -
          lam ^ (m + 1) * g (p + 1) := by
    rw [Fin.sum_univ_castSucc, hlast, segLag_last]
    have hcast :
        (∑ i : Fin (p + 2),
            segDiag p m β lam i.castSucc * segScale p m (p + 1) β lam i.castSucc ^ 2 *
              g (segLag (p + 1) p i.castSucc)) =
          (∑ i : Fin (p + 1),
            segDiag p m β lam i.castSucc.castSucc *
              segScale p m (p + 1) β lam i.castSucc.castSucc ^ 2 *
              g (segLag (p + 1) p i.castSucc.castSucc)) +
            (lam ^ (m + 1) - lam * β ^ p) * g (p + 1) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      have hc1 : (Fin.last (p + 1) : Fin (p + 2)).castSucc.val = p + 1 := rfl
      rw [segDiag_mul_sq_segScale_drop hlam hc1, segLag_of_le (by omega), hc1,
        segWeight_at_succ_p, segWeight_at_p]
    have hseg1 :
        (∑ i : Fin (p + 1),
            segDiag p m β lam i.castSucc.castSucc *
              segScale p m (p + 1) β lam i.castSucc.castSucc ^ 2 *
              g (segLag (p + 1) p i.castSucc.castSucc)) =
          g 0 + ∑ j ∈ Finset.Ico 1 (p + 1),
            (segWeight p m β lam j - lam * segWeight p m β lam (j - 1)) * g j := by
      rw [Fin.sum_univ_succ]
      congr 1
      · change segDiag p m β lam 0 * segScale p m (p + 1) β lam 0 ^ 2 *
          g (segLag (p + 1) p 0) = g 0
        rw [segDiag_mul_sq_segScale_zero, segLag_of_le (by simp)]
        simp
      · refine Finset.sum_bij (fun (j : Fin p) _ ↦ j.val + 1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro j _
          let c : Fin (p + 3) := j.succ.castSucc.castSucc
          have hc0 : c.val ≠ 0 := by dsimp [c]; omega
          have hcp : c.val ≤ p := by dsimp [c]; omega
          have hval : c.val = j.val + 1 := rfl
          change segDiag p m β lam c * segScale p m (p + 1) β lam c ^ 2 *
              g (segLag (p + 1) p c) =
            (segWeight p m β lam (j.val + 1) - lam * segWeight p m β lam (j.val + 1 - 1)) *
              g (j.val + 1)
          rw [segDiag_mul_sq_segScale_seg1 hβ hc0 hcp, segLag_of_le (by omega), hval]
    rw [hcast, hseg1]
    ring
  rw [hL1, hL2, hRHS]
  linarith

/-- **Sharp information matrix rank-(p+3) telescoping update**:
$A_k = \lambda A_{k-1} + Q_k D Q_k^{\mathsf{T}}$ for all $k \in \mathbb{Z}$ under the sharp
window-length condition $p + 1 \le w$ (splitting $w = p + 1$, where the drop and downdate columns
coincide at lag $p + 1$ and cancel $\lambda^{m+1}$, from $w \ge p + 2$). -/
theorem batchInfo_eq_update_of_add_one_le (φ : ℤ → n → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 1 ≤ w) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) :
    batchInfo φ w p m β lam k =
      lam • batchInfo φ w p m β lam (k - 1) +
        augRegressor φ w p m β lam k * segSignature p m β lam *
          (augRegressor φ w p m β lam k)ᵀ := by
  rcases eq_or_lt_of_le hpw with rfl | hpw2
  · ext i l
    simp only [Matrix.add_apply, Matrix.smul_apply, batchInfo_apply, smul_eq_mul, segSignature_def]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, augRegressor_apply]
    have hk_shift : ∀ j : ℕ, k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) := fun j ↦ by
      push_cast; ring
    simp_rw [hk_shift]
    have htel := window_sum_telescoping_add_one (p := p) (m := m) hβ hlam
      (fun j ↦ φ (k - (j : ℤ)) i * φ (k - (j : ℤ)) l)
    have hQ :
        (∑ c : Fin (p + 3),
            segScale p m (p + 1) β lam c * φ (k - (segLag (p + 1) p c : ℤ)) i *
              segDiag p m β lam c *
              (segScale p m (p + 1) β lam c * φ (k - (segLag (p + 1) p c : ℤ)) l)) =
          ∑ c : Fin (p + 3),
            segDiag p m β lam c * segScale p m (p + 1) β lam c ^ 2 *
              (φ (k - (segLag (p + 1) p c : ℤ)) i * φ (k - (segLag (p + 1) p c : ℤ)) l) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hQ]
    linarith
  · exact batchInfo_eq_update φ hpw2 hβ hlam k

/-- **Sharp normal-equation RHS rank-(p+3) telescoping update**:
$b_k = \lambda b_{k-1} + Q_k D \tilde{y}_k$ for all $k \in \mathbb{Z}$ under the sharp
window-length condition $p + 1 \le w$ (splitting $w = p + 1$ from $w \ge p + 2$). -/
theorem batchRhs_eq_update_of_add_one_le (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hpw : p + 1 ≤ w) (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) :
    batchRhs φ y w p m β lam k =
      lam • batchRhs φ y w p m β lam (k - 1) +
        augRegressor φ w p m β lam k *ᵥ
          (segSignature p m β lam *ᵥ augOutput y w p m β lam k) := by
  rcases eq_or_lt_of_le hpw with rfl | hpw2
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, batchRhs_apply, smul_eq_mul, segSignature_def]
    rw [Matrix.mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, augRegressor_apply, augOutput_apply]
    have hk_shift : ∀ j : ℕ, k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) := fun j ↦ by
      push_cast; ring
    simp_rw [hk_shift]
    have htel := window_sum_telescoping_add_one (p := p) (m := m) hβ hlam
      (fun j ↦ y (k - (j : ℤ)) * φ (k - (j : ℤ)) i)
    have hQ :
        (∑ c : Fin (p + 3),
            segScale p m (p + 1) β lam c * φ (k - (segLag (p + 1) p c : ℤ)) i *
              (segDiag p m β lam c *
                (segScale p m (p + 1) β lam c * y (k - (segLag (p + 1) p c : ℤ))))) =
          ∑ c : Fin (p + 3),
            segDiag p m β lam c * segScale p m (p + 1) β lam c ^ 2 *
              (y (k - (segLag (p + 1) p c : ℤ)) * φ (k - (segLag (p + 1) p c : ℤ)) i) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    have hassoc : ∀ (j : ℕ) (t : ℤ),
        segWeight p m β lam j * y t * φ t i = segWeight p m β lam j * (y t * φ t i) :=
      fun _ _ ↦ mul_assoc _ _ _
    simp_rw [hassoc]
    rw [hQ]
    linarith
  · exact batchRhs_eq_update φ y hpw2 hβ hlam k

end WindowTelescoping

/-! ### Symmetry, Positive Semidefiniteness, Loewner Bounds, and WLS Optimality -/

section OptimalityAndLoewner

variable {n : Type*}

/-- Symmetry of the sliding-window information matrix `batchInfo`. -/
lemma batchInfo_isSymm (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ) :
    (batchInfo φ w p m β lam k).IsSymm := by
  ext i l
  simp only [Matrix.transpose_apply, batchInfo_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of the single-rate exponential sliding-window information matrix `expWindowInfo`. -/
lemma expWindowInfo_isSymm (φ : ℤ → n → ℝ) (w : ℕ) (γ : ℝ) (k : ℤ) :
    (expWindowInfo φ w γ k).IsSymm := by
  ext i l
  simp only [Matrix.transpose_apply, expWindowInfo_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of `batchInfo` whenever $0 \le \beta$ and $0 \le \lambda$. -/
theorem batchInfo_posSemidef [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ) {β lam : ℝ}
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) :
    (batchInfo φ w p m β lam k).PosSemidef := by
  rw [batchInfo_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul
        (segWeight_nonneg hβ hlam j.val)

/-- Positive semidefiniteness of `expWindowInfo` whenever $0 \le \gamma$. -/
theorem expWindowInfo_posSemidef [Finite n] (φ : ℤ → n → ℝ) (w : ℕ) {γ : ℝ}
    (hγ : 0 ≤ γ) (k : ℤ) :
    (expWindowInfo φ w γ k).PosSemidef := by
  rw [expWindowInfo_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul
        (pow_nonneg hγ j.val)

/-- Quadratic form identity
$v^{\mathsf{T}} A_k v = \sum_{j < w} w_j (\varphi_{k-j}^{\mathsf{T}} v)^2$. -/
theorem dotProduct_batchInfo_mulVec [Fintype n] (φ : ℤ → n → ℝ) (w p m : ℕ) (β lam : ℝ) (k : ℤ)
    (v : n → ℝ) :
    v ⬝ᵥ (batchInfo φ w p m β lam k *ᵥ v) =
      ∑ j : Fin w, segWeight p m β lam j.val * (φ (k - (j.val : ℤ)) ⬝ᵥ v) ^ 2 := by
  rw [batchInfo_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, pow_two]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Under $0 < \beta$ and $0 < \lambda$, full window excitation ($\varphi_{k-j}^{\mathsf{T}} v = 0$
for all $j < w$ implies $v = 0$) guarantees strict positive definiteness of `batchInfo`. -/
theorem batchInfo_posDef_of_injective [Fintype n] (φ : ℤ → n → ℝ) {w p m : ℕ} {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (k : ℤ)
    (hinj : ∀ v : n → ℝ, (∀ j : Fin w, φ (k - (j.val : ℤ)) ⬝ᵥ v = 0) → v = 0) :
    (batchInfo φ w p m β lam k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (batchInfo_isSymm φ w p m β lam k)) fun v hv ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_batchInfo_mulVec]
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin w)),
      0 ≤ segWeight p m β lam j.val * (φ (k - (j.val : ℤ)) ⬝ᵥ v) ^ 2 := fun j _ ↦
    mul_nonneg (segWeight_pos hβ hlam j.val).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) (fun hsum ↦ hv ?_)
  rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum
  refine hinj v fun j ↦ ?_
  have hj := hsum j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj with hw | hsq
  · exact absurd hw (segWeight_pos hβ hlam j.val).ne'
  · exact sq_eq_zero_iff.mp hsq

/-- Loewner monotonicity in the forgetting parameters $(\beta, \lambda)$. -/
theorem batchInfo_sub_batchInfo_posSemidef_of_param_le [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β₁ β₂ lam₁ lam₂ : ℝ} (hβ : β₁ ≤ β₂) (hlam : lam₁ ≤ lam₂)
    (hβ₁ : 0 ≤ β₁) (hlam₁ : 0 ≤ lam₁) (k : ℤ) :
    (batchInfo φ w p m β₂ lam₂ k - batchInfo φ w p m β₁ lam₁ k).PosSemidef := by
  have hsub :
      batchInfo φ w p m β₂ lam₂ k - batchInfo φ w p m β₁ lam₁ k =
        ∑ j : Fin w, (segWeight p m β₂ lam₂ j.val - segWeight p m β₁ lam₁ j.val) •
          Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp only [batchInfo_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hsub]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦ ?_
  have hw_le : segWeight p m β₁ lam₁ j.val ≤ segWeight p m β₂ lam₂ j.val := by
    by_cases hj : j.val ≤ p
    · rw [segWeight_of_le _ _ hj, segWeight_of_le _ _ hj]
      exact pow_le_pow_left₀ hβ₁ hβ j.val
    · rw [segWeight_of_gt _ _ (Nat.lt_of_not_ge hj),
        segWeight_of_gt _ _ (Nat.lt_of_not_ge hj)]
      exact pow_le_pow_left₀ hlam₁ hlam _
  exact (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul (sub_nonneg.mpr hw_le)

/-- Loewner upper bound $A_k \preceq \sum_{j=0}^{w-1} \varphi_{k-j} \varphi_{k-j}^{\mathsf{T}}$
when $0 \le \beta \le 1$ and $0 \le \lambda \le 1$. -/
theorem sum_vecMulVec_sub_batchInfo_posSemidef [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (k : ℤ) :
    ((∑ j : Fin w, Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ)))) -
      batchInfo φ w p m β lam k).PosSemidef := by
  have hsub :
      (∑ j : Fin w, Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ)))) -
          batchInfo φ w p m β lam k =
        ∑ j : Fin w, (1 - segWeight p m β lam j.val) •
          Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp only [batchInfo_def, ← Finset.sum_sub_distrib, sub_smul, one_smul]
  rw [hsub]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul
        (sub_nonneg.mpr (segWeight_le_one hβ0 hβ1 hlam0 hlam1 j.val))

/-- Three-profile Loewner comparison (Section `\label{fp}`, Fig. `\label{figseg1}`): under
$0 \le \beta \le \lambda \le 1$ and $p \le m$, the segmented information matrix is Loewner-dominated
by the slow-forgetting exponential window information matrix `expWindowInfo φ w lam k`. -/
theorem expWindowInfo_sub_batchInfo_posSemidef [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β lam : ℝ} (hβ : 0 ≤ β) (hβlam : β ≤ lam) (hlam : lam ≤ 1) (hpm : p ≤ m) (k : ℤ) :
    (expWindowInfo φ w lam k - batchInfo φ w p m β lam k).PosSemidef := by
  have hsub :
      expWindowInfo φ w lam k - batchInfo φ w p m β lam k =
        ∑ j : Fin w, (lam ^ j.val - segWeight p m β lam j.val) •
          Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp only [expWindowInfo_def, batchInfo_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hsub]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul
        (sub_nonneg.mpr (segWeight_le_pow_of_le hβ hβlam hlam hpm j.val))

/-- Rapid-profile Loewner comparison (Section `\label{fp}`, Fig. `\label{figseg1}`): when
$0 < \beta \le \lambda$ and $\beta^{p+1} \le \lambda^{m+1}$, the segmented information matrix
Loewner-dominates the rapid single-rate exponential window information matrix
`expWindowInfo φ w β k`. -/
theorem batchInfo_sub_expWindowInfo_posSemidef [Finite n] (φ : ℤ → n → ℝ) (w p m : ℕ)
    {β lam : ℝ} (hβ : 0 < β) (hβlam : β ≤ lam)
    (hcross : β ^ (p + 1) ≤ lam ^ (m + 1)) (k : ℤ) :
    (batchInfo φ w p m β lam k - expWindowInfo φ w β k).PosSemidef := by
  have hsub :
      batchInfo φ w p m β lam k - expWindowInfo φ w β k =
        ∑ j : Fin w, (segWeight p m β lam j.val - β ^ j.val) •
          Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) := by
    simp only [batchInfo_def, expWindowInfo_def, ← Finset.sum_sub_distrib, sub_smul]
  rw [hsub]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦
      (Matrix.posSemidef_vecMulVec_self_star (φ (k - (j.val : ℤ)))).smul
        (sub_nonneg.mpr (segWeight_ge_pow_of_succ_le hβ hβlam hcross j.val))

variable [Fintype n]

/-- Nonnegativity of `segWlsObjective` when $0 \le \beta$ and $0 \le \lambda$. -/
lemma segWlsObjective_nonneg (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) {β lam : ℝ}
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) (θ : n → ℝ) :
    0 ≤ segWlsObjective φ y w p m β lam k θ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (segWeight_nonneg hβ hlam j.val) (sq_nonneg _)

private lemma segWlsObjective_add_perturbation (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ)
    (β lam : ℝ) (k : ℤ) (θ₀ δ : n → ℝ) :
    segWlsObjective φ y w p m β lam k (θ₀ + δ) =
      segWlsObjective φ y w p m β lam k θ₀ + δ ⬝ᵥ (batchInfo φ w p m β lam k *ᵥ δ) +
        2 * (δ ⬝ᵥ (batchInfo φ w p m β lam k *ᵥ θ₀ - batchRhs φ y w p m β lam k)) := by
  have hterm : ∀ j : Fin w,
      segWeight p m β lam j.val * (y (k - (j.val : ℤ)) - φ (k - (j.val : ℤ)) ⬝ᵥ (θ₀ + δ)) ^ 2 =
        segWeight p m β lam j.val * (y (k - (j.val : ℤ)) - φ (k - (j.val : ℤ)) ⬝ᵥ θ₀) ^ 2 +
          segWeight p m β lam j.val * (φ (k - (j.val : ℤ)) ⬝ᵥ δ) ^ 2 +
          2 * (segWeight p m β lam j.val * (φ (k - (j.val : ℤ)) ⬝ᵥ δ) *
            (φ (k - (j.val : ℤ)) ⬝ᵥ θ₀ - y (k - (j.val : ℤ)))) := fun j ↦ by
    rw [dotProduct_add]
    ring
  simp_rw [segWlsObjective_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    dotProduct_batchInfo_mulVec]
  congr 1
  congr 1
  rw [dotProduct_sub, batchInfo_def, batchRhs_def, Matrix.sum_mulVec, dotProduct_sum,
    dotProduct_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hvv : δ ⬝ᵥ (Matrix.vecMulVec (φ (k - (j.val : ℤ))) (φ (k - (j.val : ℤ))) *ᵥ θ₀) =
      (φ (k - (j.val : ℤ)) ⬝ᵥ δ) * (φ (k - (j.val : ℤ)) ⬝ᵥ θ₀) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hvv, dotProduct_comm δ (φ (k - (j.val : ℤ)))]
  ring

/-- Exact quadratic excess identity around any solution $\theta_0$ of $A_k \theta_0 = b_k$. -/
theorem segWlsObjective_eq_add_of_normalEq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ)
    (β lam : ℝ) (k : ℤ) {θ₀ : n → ℝ}
    (hθ₀ : batchInfo φ w p m β lam k *ᵥ θ₀ = batchRhs φ y w p m β lam k) (θ : n → ℝ) :
    segWlsObjective φ y w p m β lam k θ =
      segWlsObjective φ y w p m β lam k θ₀ +
        (θ - θ₀) ⬝ᵥ (batchInfo φ w p m β lam k *ᵥ (θ - θ₀)) := by
  have heq : θ = θ₀ + (θ - θ₀) := (add_sub_cancel θ₀ θ).symm
  conv_lhs => rw [heq]
  rw [segWlsObjective_add_perturbation, hθ₀, sub_self, dotProduct_zero, mul_zero, add_zero]

/-- Unconstrained variational characterization of weighted least squares minimizers:
when $0 \le \beta$ and $0 \le \lambda$, $\theta_0$ minimizes `segWlsObjective ... k` on `Set.univ`
iff it solves the normal equations `batchInfo ... *ᵥ θ₀ = batchRhs ...`. -/
theorem isMinOn_segWlsObjective_iff_normalEq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ)
    {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam) (k : ℤ) (θ₀ : n → ℝ) :
    IsMinOn (segWlsObjective φ y w p m β lam k) Set.univ θ₀ ↔
      batchInfo φ w p m β lam k *ᵥ θ₀ = batchRhs φ y w p m β lam k := by
  refine ⟨fun hmin ↦ ?_, fun hnorm θ _ ↦ ?_⟩
  · set g : n → ℝ := batchInfo φ w p m β lam k *ᵥ θ₀ - batchRhs φ y w p m β lam k
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hgnorm : 0 < g ⬝ᵥ g := by
      rw [dotProduct]
      by_contra hle
      push Not at hle
      have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ g i * g i := fun i _ ↦ mul_self_nonneg (g i)
      have hzero := le_antisymm hle (Finset.sum_nonneg hnonneg)
      rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hzero
      exact hg_ne (funext fun i ↦ mul_self_eq_zero.mp (hzero i (Finset.mem_univ i)))
    set qform : ℝ := g ⬝ᵥ (batchInfo φ w p m β lam k *ᵥ g)
    have hq_nonneg : 0 ≤ qform := by
      simpa only [qform, star_trivial] using
        (batchInfo_posSemidef φ w p m hβ hlam k).dotProduct_mulVec_nonneg g
    have hq1_pos : 0 < qform + 1 := by linarith
    set t : ℝ := (g ⬝ᵥ g) / (qform + 1)
    have hstep := hmin (Set.mem_univ (θ₀ + (-t) • g))
    change segWlsObjective φ y w p m β lam k θ₀ ≤
      segWlsObjective φ y w p m β lam k (θ₀ + (-t) • g) at hstep
    rw [segWlsObjective_add_perturbation] at hstep
    have hquad_smul : ((-t) • g) ⬝ᵥ (batchInfo φ w p m β lam k *ᵥ ((-t) • g)) =
        t ^ 2 * qform := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hlin_smul : ((-t) • g) ⬝ᵥ g = -t * (g ⬝ᵥ g) := by
      rw [smul_dotProduct, smul_eq_mul]
    rw [hquad_smul, hlin_smul] at hstep
    have hcalc : t ^ 2 * qform + 2 * (-t * (g ⬝ᵥ g)) =
        -((g ⬝ᵥ g) ^ 2 * (qform + 2)) / (qform + 1) ^ 2 := by
      dsimp [t]
      field_simp [hq1_pos.ne']
      ring
    have hdiff : 0 ≤ t ^ 2 * qform + 2 * (-t * (g ⬝ᵥ g)) := by linarith
    rw [hcalc] at hdiff
    have hneg : -((g ⬝ᵥ g) ^ 2 * (qform + 2)) / (qform + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [sq_pos_of_pos hgnorm]
      · positivity
    linarith
  · change segWlsObjective φ y w p m β lam k θ₀ ≤ segWlsObjective φ y w p m β lam k θ
    rw [segWlsObjective_eq_add_of_normalEq φ y w p m β lam k hnorm θ, dotProduct_batchInfo_mulVec]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (segWeight_nonneg hβ hlam j.val) (sq_nonneg _))

/-- Unique global weighted least squares minimizer when `batchInfo` is invertible. -/
theorem isMinOn_segWlsObjective_iff_eq_inv_mulVec [DecidableEq n]
    (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w p m : ℕ) {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    (k : ℤ) (hA : IsUnit (batchInfo φ w p m β lam k)) (θ : n → ℝ) :
    IsMinOn (segWlsObjective φ y w p m β lam k) Set.univ θ ↔
      θ = (batchInfo φ w p m β lam k)⁻¹ *ᵥ batchRhs φ y w p m β lam k := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [isMinOn_segWlsObjective_iff_normalEq φ y w p m hβ hlam k θ]
  refine ⟨fun hnorm ↦ ?_, fun hθ ↦ ?_⟩
  · rw [← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [hθ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end OptimalityAndLoewner

/-! ### Paper Parameter Profile and Boundary Witnesses -/

section Witnesses

/-- Benchmark profile from Fig. 2 (`w = 400`, `p = 1`, `β = 0.89`, `λ = 0.99`, `m = 250`):
verifies `p + 2 ≤ w`, exponential drop `λ^(m + 1) < β^p`, exact diagonal sign pattern
`![1, -1, -1, -1]`, involutive signature `D * D = 1`, and weight bounds `0 < w_j ≤ 1`. -/
theorem paperSegProfile_valid_witness :
    let w : ℕ := 400
    let p : ℕ := 1
    let m : ℕ := 250
    let β : ℝ := 89 / 100
    let lam : ℝ := 99 / 100
    p + 2 ≤ w ∧
      lam ^ (m + 1) < β ^ p ∧
      segDiag p m β lam = ![1, -1, -1, -1] ∧
      segSignature p m β lam * segSignature p m β lam = 1 ∧
      (∀ j : ℕ, 0 < segWeight p m β lam j ∧ segWeight p m β lam j ≤ 1) := by
  intro w p m β lam
  have h12 : lam ^ 12 < β := by
    dsimp only [β, lam]
    norm_num
  have hm_lt : lam ^ m < β ^ p := by
    have hpow : lam ^ m < lam ^ 12 :=
      pow_lt_pow_right_of_lt_one₀ (by dsimp [lam]; norm_num) (by dsimp [lam]; norm_num)
        (by dsimp [m]; omega)
    dsimp only [p]
    rw [pow_one]
    exact hpow.trans h12
  have hm1_lt : lam ^ (m + 1) < β ^ p := by
    have hpow : lam ^ (m + 1) < lam ^ 12 :=
      pow_lt_pow_right_of_lt_one₀ (by dsimp [lam]; norm_num) (by dsimp [lam]; norm_num)
        (by dsimp [m]; omega)
    dsimp only [p]
    rw [pow_one]
    exact hpow.trans h12
  have hdiag : segDiag p m β lam = ![1, -1, -1, -1] := by
    ext c
    fin_cases c
    · simp
    · change segDiag p m β lam 1 = -1
      rw [segDiag_def, ite_eq_right (by decide), ite_eq_left (by decide)]
      exact Real.sign_of_neg (by dsimp [β, lam]; norm_num)
    · change segDiag p m β lam 2 = -1
      rw [segDiag_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      exact Real.sign_of_neg (sub_neg.mpr hm_lt)
    · exact segDiag_last p m β lam
  have hsig : segSignature p m β lam * segSignature p m β lam = 1 :=
    segSignature_mul_self (Or.inr (by dsimp [β, lam]; norm_num)) hm_lt.ne
  refine ⟨by dsimp [w, p]; omega, hm1_lt, hdiag, hsig, fun j ↦ ?_⟩
  exact ⟨segWeight_pos (by dsimp [β]; norm_num) (by dsimp [lam]; norm_num) j,
    segWeight_le_one (by dsimp [β]; norm_num) (by dsimp [β]; norm_num)
      (by dsimp [lam]; norm_num) (by dsimp [lam]; norm_num) j⟩

/-- Small-window telescoping check (`w = 6`, `p = 1`, `β = 89/100`, `λ = 99/100`, `m = 250`)
verifying both the telescoping condition `p + 2 ≤ w` and drop inequality `λ^(m + 1) < β^p`. -/
theorem smallWindow_telescoping_witness :
    let w : ℕ := 6
    let p : ℕ := 1
    let m : ℕ := 250
    let β : ℝ := 89 / 100
    let lam : ℝ := 99 / 100
    p + 2 ≤ w ∧ lam ^ (m + 1) < β ^ p ∧
      segSignature p m β lam * segSignature p m β lam = 1 := by
  obtain ⟨_, hdrop, _, hsig, _⟩ := paperSegProfile_valid_witness
  exact ⟨by decide, hdrop, hsig⟩

/-- Sharpness witness for the window-length lower bound: when `w ≤ p` (`w = 1, p = 1`, so
Segment 3 is absent and lag `p + 1 = 2` exceeds the window), the telescoping update identity
`batchInfo k = lam • batchInfo (k - 1) + Q_k * D * Q_kᵀ` fails for `φ k _ = 1`. -/
theorem telescoping_fails_when_w_le_p :
    let w : ℕ := 1
    let p : ℕ := 1
    let m : ℕ := 1
    let β : ℝ := 1 / 2
    let lam : ℝ := 1 / 4
    let φ : ℤ → Fin 1 → ℝ := fun _ _ ↦ 1
    batchInfo φ w p m β lam 0 ≠
      lam • batchInfo φ w p m β lam (-1) +
        augRegressor φ w p m β lam 0 * segSignature p m β lam *
          (augRegressor φ w p m β lam 0)ᵀ := by
  intro w p m β lam φ heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
  dsimp only [w, p, m, β, lam, φ] at h00
  simp only [Matrix.add_apply, Matrix.smul_apply, batchInfo_apply, smul_eq_mul,
    Fin.sum_univ_one, mul_one] at h00
  rw [segSignature_def, Matrix.mul_apply] at h00
  have heq4 (f : Fin (1 + 3) → ℝ) : (∑ c, f c) = f 0 + f 1 + f 2 + f 3 := by
    rw [← Equiv.sum_comp (finCongr rfl : Fin 4 ≃ Fin (1 + 3)), Fin.sum_univ_four]
    rfl
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, augRegressor_apply, mul_one] at h00
  rw [heq4] at h00
  simp only [Fin.isValue, segDiag, segScale] at h00
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Real.sign, hs4, hs16] at h00

end Witnesses

end Papers.arxiv_2511_15273
