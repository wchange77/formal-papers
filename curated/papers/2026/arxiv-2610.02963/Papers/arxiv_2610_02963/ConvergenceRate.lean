module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang,
   "An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical
   Performance", arXiv:2610.02963, https://arxiv.org/abs/2610.02963.
   Original paper copyright (c) 2026 Yi Zhang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2610_02963.Defs

import Mathlib.Analysis.PSeries

/-!
# Discrete Lyapunov Function and Last-Iterate Convergence Rate of ASPPA

Formalization of the discrete Lyapunov energy analysis and last-iterate squared residual
convergence rates for the Adaptive Symplectic Proximal Point Algorithm (ASPPA) solving the
monotone inclusion problem $0 \in A(x^*)$ on a real Hilbert space $H$, proved in Lean with
standard axioms.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `asppaLyapunov`, `asppaLyapunov_def`, `asppaLyapunov_zero`: discrete Lyapunov function
  $\mathcal{E}(k)$ and its initial value $\mathcal{E}(0) = \frac{r - 1}{2 c} \|x_0 - x^*\|^2$.
- `asppaLyapunov_eq_sum_three_terms`, `asppaLyapunov_nonneg`: three-term sum-of-squares
  decomposition and nonnegativity $\mathcal{E}(k) \ge 0$ when $x^* \in \mathrm{zero}(A)$.
- `asppaLyapunov_succ_sub_eq_stepQuad_sub`, `asppaLyapunov_succ_sub_eq_of_asppaA_succ_ne_zero`,
  `asppaLyapunov_succ_sub_eq_of_notMem_zeroSet`, `asppaLyapunov_succ_sub_le`,
  `asppaLyapunov_succ_sub_nonpos`, `asppaLyapunov_antitone`, `asppaLyapunov_le_init`,
  `exists_tendsto_asppaLyapunov`: single-step Lyapunov difference identity, unconditional upper
  bound across active, loop-break, and halted transitions, monotonicity, and convergence of
  $\mathcal{E}(k)$.
- `asppaRateDenom_pos`, `norm_asppaA_sq_le`, `asppaPhi_sq_mul_norm_asppaA_sq_le`,
  `norm_asppaA_sq_le_natCast`, `tendsto_asppaA_zero`: last-iterate $O(1 / \varphi_k^2)$ and
  $O(1 / k^2)$ bounds on $\|a_k\|^2$ and strong convergence $a_k \to 0$.
- `summable_sub_asppaPhi_mul_norm_asppaA_succ_sq`,
  `tsum_sub_asppaPhi_mul_norm_asppaA_succ_sq_le`: summability and explicit series bound for
  $\sum_{k=0}^\infty (\varphi_{k+1} - \varphi_k) \varphi_k \|a_{k+1}\|^2$ when $\alpha \in (0, 1)$.
- `summable_natCast_mul_norm_asppaA_succ_sq`, `isBoundedUnder_ge_natCast_sq_mul_norm_asppaA_sq`,
  `isBoundedUnder_le_natCast_sq_mul_norm_asppaA_sq`, `frequently_natCast_sq_mul_norm_asppaA_sq_lt`,
  `liminf_natCast_sq_mul_norm_asppaA_sq_eq_zero`: summability of $k \|a_{k+1}\|^2$, boundedness
  guards, and $\liminf_{k \to \infty} k^2 \|a_k\|^2 = 0$.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- `\label{eq:lyapunovdiscrete}`: `asppaLyapunov`, `asppaLyapunov_def`, `asppaLyapunov_zero`.
- `\label{lem:lyapunovdiscretenonnegative}`: `asppaLyapunov_eq_sum_three_terms`,
  `asppaLyapunov_nonneg`.
- `\label{thm:lyapunovdiscrete}` and `\label{eq:differenceestimation}`:
  `asppaLyapunov_succ_sub_eq_stepQuad_sub`, `asppaLyapunov_succ_sub_eq_of_asppaA_succ_ne_zero`,
  `asppaLyapunov_succ_sub_eq_of_notMem_zeroSet`, `asppaLyapunov_succ_sub_le`,
  `asppaLyapunov_succ_sub_nonpos`, `asppaLyapunov_antitone`, `asppaLyapunov_le_init`,
  `exists_tendsto_asppaLyapunov`.
- `\label{eq:lastiterate}`: `asppaRateDenom_pos`, `norm_asppaA_sq_le`,
  `asppaPhi_sq_mul_norm_asppaA_sq_le`, `norm_asppaA_sq_le_natCast`, `tendsto_asppaA_zero`.
- `\label{eq:sumalpha}`: `summable_sub_asppaPhi_mul_norm_asppaA_succ_sq`,
  `tsum_sub_asppaPhi_mul_norm_asppaA_succ_sq_le`.
- `\label{coro:1}`: `summable_natCast_mul_norm_asppaA_succ_sq`,
  `isBoundedUnder_ge_natCast_sq_mul_norm_asppaA_sq`,
  `isBoundedUnder_le_natCast_sq_mul_norm_asppaA_sq`,
  `frequently_natCast_sq_mul_norm_asppaA_sq_lt`,
  `liminf_natCast_sq_mul_norm_asppaA_sq_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2610_02963

/-! ### Discrete Lyapunov Function and Three-Term Decomposition -/

section LyapunovDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete Lyapunov energy $\mathcal{E}(k) = \frac{(\varphi_k + r)\varphi_k}{2 r^2} \|a_k\|^2 +
\frac{\varphi_k}{r} \langle a_k, x_k - z_k \rangle + \frac{r - 1}{2 c} \|z_k - x^*\|^2$ associated
with the ASPPA trajectory relative to a reference point $x^* \in H$. -/
noncomputable def asppaLyapunov (A : H → Set H) (r c α : ℝ) (x₀ xStar : H) (k : ℕ) : ℝ :=
  (asppaPhi A r c α x₀ k + r) * asppaPhi A r c α x₀ k / (2 * r ^ 2) * ‖asppaA A r c α x₀ k‖ ^ 2 +
    asppaPhi A r c α x₀ k / r *
      ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - asppaZ A r c α x₀ k⟫_ℝ +
    (r - 1) / (2 * c) * ‖asppaZ A r c α x₀ k - xStar‖ ^ 2

/-- Definitional unfolding of `asppaLyapunov`. -/
theorem asppaLyapunov_def (A : H → Set H) (r c α : ℝ) (x₀ xStar : H) (k : ℕ) :
    asppaLyapunov A r c α x₀ xStar k =
      (asppaPhi A r c α x₀ k + r) * asppaPhi A r c α x₀ k / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ k‖ ^ 2 +
        asppaPhi A r c α x₀ k / r *
          ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - asppaZ A r c α x₀ k⟫_ℝ +
        (r - 1) / (2 * c) * ‖asppaZ A r c α x₀ k - xStar‖ ^ 2 := rfl

/-- Initial value $\mathcal{E}(0) = \frac{r - 1}{2 c} \|x_0 - x^*\|^2$ of `asppaLyapunov` at
$k = 0$. -/
@[simp, grind =]
theorem asppaLyapunov_zero (A : H → Set H) (r c α : ℝ) (x₀ xStar : H) :
    asppaLyapunov A r c α x₀ xStar 0 = (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 := by
  rw [asppaLyapunov_def]
  simp

/-- Three-term completion-of-squares representation of `asppaLyapunov` when $r > 1$ and
$c > 0$. -/
theorem asppaLyapunov_eq_sum_three_terms (A : H → Set H) {r c : ℝ} (hr : 1 < r) (hc0 : 0 < c)
    (α : ℝ) (x₀ xStar : H) (k : ℕ) :
    asppaLyapunov A r c α x₀ xStar k =
      ((r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 + r * (r - 1) * asppaPhi A r c α x₀ k) /
          (2 * r ^ 2 * (r - 1)) * ‖asppaA A r c α x₀ k‖ ^ 2 +
        asppaPhi A r c α x₀ k / r * ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - xStar⟫_ℝ +
        1 / 2 * ‖(asppaPhi A r c α x₀ k / r * Real.sqrt (c / (r - 1))) • asppaA A r c α x₀ k +
          Real.sqrt ((r - 1) / c) • (xStar - asppaZ A r c α x₀ k)‖ ^ 2 := by
  rw [asppaLyapunov_def]
  set φk : ℝ := asppaPhi A r c α x₀ k
  set ak : H := asppaA A r c α x₀ k
  set xk : H := asppaX A r c α x₀ k
  set zk : H := asppaZ A r c α x₀ k
  set s₁ : ℝ := Real.sqrt (c / (r - 1))
  set s₂ : ℝ := Real.sqrt ((r - 1) / c)
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr0 : r ≠ 0 := by linarith
  have hr1_ne : r - 1 ≠ 0 := hr1.ne'
  have hc_ne : c ≠ 0 := hc0.ne'
  have hs₁_sq : s₁ ^ 2 = c / (r - 1) := Real.sq_sqrt (div_pos hc0 hr1).le
  have hs₂_sq : s₂ ^ 2 = (r - 1) / c := Real.sq_sqrt (div_pos hr1 hc0).le
  have hs_mul : s₁ * s₂ = 1 := by
    rw [← Real.sqrt_mul (div_pos hc0 hr1).le]
    have hprod : c / (r - 1) * ((r - 1) / c) = 1 := by field_simp
    rw [hprod, Real.sqrt_one]
  have hnorm_sq : ‖(φk / r * s₁) • ak + s₂ • (xStar - zk)‖ ^ 2 =
      c * φk ^ 2 / (r ^ 2 * (r - 1)) * ‖ak‖ ^ 2 +
        2 * (φk / r) * ⟪ak, xStar - zk⟫_ℝ +
        (r - 1) / c * ‖zk - xStar‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, hs₁_sq, hs₂_sq, real_inner_smul_left,
      real_inner_smul_right, norm_sub_rev xStar zk]
    calc
      (φk / r) ^ 2 * (c / (r - 1)) * ‖ak‖ ^ 2 +
          2 * (φk / r * s₁ * (s₂ * ⟪ak, xStar - zk⟫_ℝ)) +
          (r - 1) / c * ‖zk - xStar‖ ^ 2 =
        (φk / r) ^ 2 * (c / (r - 1)) * ‖ak‖ ^ 2 +
          2 * (φk / r) * ((s₁ * s₂) * ⟪ak, xStar - zk⟫_ℝ) +
          (r - 1) / c * ‖zk - xStar‖ ^ 2 := by ring
      _ = c * φk ^ 2 / (r ^ 2 * (r - 1)) * ‖ak‖ ^ 2 +
          2 * (φk / r) * ⟪ak, xStar - zk⟫_ℝ +
          (r - 1) / c * ‖zk - xStar‖ ^ 2 := by
        rw [hs_mul, one_mul]
        field_simp
  have hinner_split : ⟪ak, xk - zk⟫_ℝ = ⟪ak, xk - xStar⟫_ℝ + ⟪ak, xStar - zk⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [hnorm_sq, hinner_split]
  field_simp
  ring

end LyapunovDef

section LyapunovNonneg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma asppaPhi_div_r_mul_inner_nonneg {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    0 ≤ asppaPhi A r c α x₀ k / r * ⟪asppaA A r c α x₀ k, asppaX A r c α x₀ k - xStar⟫_ℝ := by
  cases k with
  | zero => simp
  | succ m =>
    have hφ : 0 ≤ asppaPhi A r c α x₀ (m + 1) :=
      asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ (m + 1)
    have hmono : 0 ≤ ⟪asppaX A r c α x₀ (m + 1) - xStar,
        asppaA A r c α x₀ (m + 1) - 0⟫_ℝ :=
      hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos m))
        (mem_zeroSet_iff.mp hxStar)
    rw [sub_zero, real_inner_comm] at hmono
    exact mul_nonneg (div_nonneg hφ (by linarith)) hmono

private lemma first_term_le_asppaLyapunov {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    ((r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 + r * (r - 1) * asppaPhi A r c α x₀ k) /
        (2 * r ^ 2 * (r - 1)) * ‖asppaA A r c α x₀ k‖ ^ 2 ≤
      asppaLyapunov A r c α x₀ xStar k := by
  rw [asppaLyapunov_eq_sum_three_terms A hr hc0 α x₀ xStar k]
  have h2 := asppaPhi_div_r_mul_inner_nonneg hA hr hc0 hcr hα1 x₀ hxStar k
  have h3 : 0 ≤ 1 / 2 *
      ‖(asppaPhi A r c α x₀ k / r * Real.sqrt (c / (r - 1))) • asppaA A r c α x₀ k +
        Real.sqrt ((r - 1) / c) • (xStar - asppaZ A r c α x₀ k)‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Nonnegativity of `asppaLyapunov`: for a maximally monotone operator $A$ on a real Hilbert
space, $r > 1$, $0 < c < r - 1$, $\alpha < 1$, and $x^* \in \mathrm{zero}(A)$, the discrete
Lyapunov energy satisfies $\mathcal{E}(k) \ge 0$ for all $k \in \mathbb{N}$. -/
theorem asppaLyapunov_nonneg {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    0 ≤ asppaLyapunov A r c α x₀ xStar k := by
  have hφ : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hnum : 0 ≤ (r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 +
      r * (r - 1) * asppaPhi A r c α x₀ k :=
    add_nonneg (mul_nonneg hrc.le (sq_nonneg _))
      (mul_nonneg (mul_pos (by linarith) hr1).le hφ)
  have hden : 0 < 2 * r ^ 2 * (r - 1) := mul_pos (by positivity) hr1
  have h1 : 0 ≤ ((r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 +
      r * (r - 1) * asppaPhi A r c α x₀ k) / (2 * r ^ 2 * (r - 1)) *
      ‖asppaA A r c α x₀ k‖ ^ 2 :=
    mul_nonneg (div_nonneg hnum hden.le) (sq_nonneg _)
  exact h1.trans (first_term_le_asppaLyapunov hA hr hc0 hcr hα1 x₀ hxStar k)

end LyapunovNonneg

/-! ### Single-Step Lyapunov Difference Estimation and Monotonicity -/

section LyapunovDiffBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Active-step algebraic identity relating the Lyapunov difference
$\mathcal{E}(k+1) - \mathcal{E}(k)$ to the quadratic polynomial `asppaStepQuad` evaluated at
$\varphi_{k+1}$. -/
theorem asppaLyapunov_succ_sub_eq_stepQuad_sub {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) (hφr : asppaPhi A r c α x₀ k + r ≠ 0)
    (hr : r ≠ 0) (hc : c ≠ 0) (xStar : H) :
    asppaLyapunov A r c α x₀ xStar (k + 1) - asppaLyapunov A r c α x₀ xStar k =
      asppaStepQuad A r c α x₀ k (asppaPhi A r c α x₀ (k + 1)) -
        α * (2 * (r - 1 - c) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
              asppaPhi A r c α x₀ k + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
            ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 -
          (r - 1) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r *
            ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ := by
  rw [asppaLyapunov_def, asppaLyapunov_def, asppaStepQuad_def, asppaQuad_eq_expanded,
    asppaZ_succ_eq A r c α x₀ k]
  set φk : ℝ := asppaPhi A r c α x₀ k
  set φNext : ℝ := asppaPhi A r c α x₀ (k + 1)
  set xk : H := asppaX A r c α x₀ k
  set xNext : H := asppaX A r c α x₀ (k + 1)
  set zk : H := asppaZ A r c α x₀ k
  set ak : H := asppaA A r c α x₀ k
  set aNext : H := asppaA A r c α x₀ (k + 1)
  have hz_diff : zk - (c * (φNext - φk) / r) • aNext - xStar =
      (zk - xStar) - (c * (φNext - φk) / r) • aNext := by abel
  have hnorm_z : ‖(zk - xStar) - (c * (φNext - φk) / r) • aNext‖ ^ 2 =
      ‖zk - xStar‖ ^ 2 - 2 * (c * (φNext - φk) / r) * ⟪aNext, zk - xStar⟫_ℝ +
        (c * (φNext - φk) / r) ^ 2 * ‖aNext‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (zk - xStar) aNext, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hx_sub_zNext : xNext - (zk - (c * (φNext - φk) / r) • aNext) =
      (xNext - zk) + (c * (φNext - φk) / r) • aNext := by abel
  have hinner_zNext : ⟪aNext, (xNext - zk) + (c * (φNext - φk) / r) • aNext⟫_ℝ =
      ⟪aNext, xNext - zk⟫_ℝ + (c * (φNext - φk) / r) * ‖aNext‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hrel1 : φk * ⟪aNext, xNext - xk⟫_ℝ =
      -(r * ⟪aNext, xNext - zk⟫_ℝ) - (φk + r) * ‖aNext‖ ^ 2 := by
    have hv : ⟪aNext, φk • (xNext - xk)⟫_ℝ =
        ⟪aNext, r • (zk - xNext) - (φk + r) • aNext⟫_ℝ :=
      congrArg (⟪aNext, ·⟫_ℝ) (asppaPhi_smul_asppaX_succ_sub h hφr)
    rw [real_inner_smul_right, inner_sub_right aNext (r • (zk - xNext)) ((φk + r) • aNext),
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show zk - xNext = -(xNext - zk) by abel, inner_neg_right] at hv
    linarith
  have hrel2 : r * ⟪aNext - ak, xk - zk⟫_ℝ =
      -(φk + r) * ⟪aNext - ak, aNext⟫_ℝ - (φk + r) * ⟪aNext - ak, xNext - xk⟫_ℝ := by
    have hv : ⟪aNext - ak, r • (zk - xk)⟫_ℝ =
        ⟪aNext - ak, (φk + r) • (aNext + xNext - xk)⟫_ℝ :=
      congrArg (⟪aNext - ak, ·⟫_ℝ) (r_smul_asppaZ_sub_asppaX h hφr)
    rw [real_inner_smul_right, real_inner_smul_right,
      show aNext + xNext - xk = aNext + (xNext - xk) by abel, inner_add_right,
      show zk - xk = -(xk - zk) by abel, inner_neg_right] at hv
    linarith
  have hnorm_a : ⟪aNext - ak, aNext⟫_ℝ =
      (‖aNext‖ ^ 2 - ‖ak‖ ^ 2 + ‖aNext - ak‖ ^ 2) / 2 := by
    have hsq := norm_sub_sq_real aNext ak
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm aNext ak]
    linarith
  have hterm_ak : φk / r * ⟪ak, xk - zk⟫_ℝ =
      (r * φk * ⟪aNext, xNext - zk⟫_ℝ +
        r * (r * ⟪aNext, xNext - zk⟫_ℝ + (φk + r) * ‖aNext‖ ^ 2) +
        φk * (φk + r) * ((‖aNext‖ ^ 2 - ‖ak‖ ^ 2 + ‖aNext - ak‖ ^ 2) / 2) +
        φk * (φk + r) * ⟪aNext - ak, xNext - xk⟫_ℝ) / r ^ 2 := by
    have hsplit : ⟪ak, xk - zk⟫_ℝ =
        ⟪aNext, xNext - zk⟫_ℝ - ⟪aNext, xNext - xk⟫_ℝ - ⟪aNext - ak, xk - zk⟫_ℝ := by
      have h1 : ⟪aNext - ak, xk - zk⟫_ℝ = ⟪aNext, xk - zk⟫_ℝ - ⟪ak, xk - zk⟫_ℝ :=
        inner_sub_left aNext ak (xk - zk)
      have h2 : ⟪aNext, xk - zk⟫_ℝ = ⟪aNext, xNext - zk⟫_ℝ - ⟪aNext, xNext - xk⟫_ℝ := by
        rw [show xk - zk = (xNext - zk) - (xNext - xk) by abel, inner_sub_right]
      linarith
    rw [eq_div_iff (pow_ne_zero 2 hr)]
    calc
      φk / r * ⟪ak, xk - zk⟫_ℝ * r ^ 2 = φk * (r * ⟪ak, xk - zk⟫_ℝ) := by field_simp
      _ = φk * (r * ⟪aNext, xNext - zk⟫_ℝ - r * ⟪aNext, xNext - xk⟫_ℝ -
            r * ⟪aNext - ak, xk - zk⟫_ℝ) := by rw [hsplit]; ring
      _ = r * φk * ⟪aNext, xNext - zk⟫_ℝ - r * (φk * ⟪aNext, xNext - xk⟫_ℝ) -
            φk * (r * ⟪aNext - ak, xk - zk⟫_ℝ) := by ring
      _ = r * φk * ⟪aNext, xNext - zk⟫_ℝ +
            r * (r * ⟪aNext, xNext - zk⟫_ℝ + (φk + r) * ‖aNext‖ ^ 2) +
            φk * (φk + r) * ((‖aNext‖ ^ 2 - ‖ak‖ ^ 2 + ‖aNext - ak‖ ^ 2) / 2) +
            φk * (φk + r) * ⟪aNext - ak, xNext - xk⟫_ℝ := by
        rw [hrel1, hrel2, hnorm_a]
        ring
  have hinner_xStar : ⟪aNext, xNext - xStar⟫_ℝ =
      ⟪aNext, xNext - zk⟫_ℝ + ⟪aNext, zk - xStar⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [hz_diff, hnorm_z, hx_sub_zNext, hinner_zNext, hterm_ak, hinner_xStar]
  field_simp
  ring

end LyapunovDiffBridge

section LyapunovDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact single-step Lyapunov difference identity when $a_{k+1} \ne 0$, under $r > 1$,
$0 < c < r - 1$, and $\alpha < 1$. -/
theorem asppaLyapunov_succ_sub_eq_of_asppaA_succ_ne_zero {A : H → Set H}
    (hA : IsMaximalMonotone A) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα1 : α < 1) {x₀ : H} (xStar : H) {k : ℕ} (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    asppaLyapunov A r c α x₀ xStar (k + 1) - asppaLyapunov A r c α x₀ xStar k =
      -(α * (2 * (r - 1 - c) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
              asppaPhi A r c α x₀ k + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) -
        (r - 1) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r *
          ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ := by
  have hfalse : asppaHalted A r c α x₀ k = false :=
    asppaHalted_eq_false_of_asppaA_succ_ne_zero ha
  have hφk : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hφr : asppaPhi A r c α x₀ k + r ≠ 0 := by linarith
  have hr0 : r ≠ 0 := by linarith
  rw [asppaLyapunov_succ_sub_eq_stepQuad_sub hfalse hφr hr0 hc0.ne' xStar,
    asppaStepQuad_asppaPhi_succ_eq_zero hA hr hc0 hcr hα1 ha]
  ring

/-- Exact single-step Lyapunov difference identity whenever $x_{k+1} \notin \mathrm{zero}(A)$,
under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$. -/
theorem asppaLyapunov_succ_sub_eq_of_notMem_zeroSet {A : H → Set H}
    (hA : IsMaximalMonotone A) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα1 : α < 1) {x₀ : H} (xStar : H) {k : ℕ} (hx : asppaX A r c α x₀ (k + 1) ∉ zeroSet A) :
    asppaLyapunov A r c α x₀ xStar (k + 1) - asppaLyapunov A r c α x₀ xStar k =
      -(α * (2 * (r - 1 - c) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
              asppaPhi A r c α x₀ k + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) -
        (r - 1) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r *
          ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ :=
  asppaLyapunov_succ_sub_eq_of_asppaA_succ_ne_zero hA hr hc0 hcr hα1 xStar
    (asppaA_succ_ne_zero_of_notMem_zeroSet hA hx)

/-- Unconditional single-step Lyapunov difference upper bound valid at every iteration $k \in
\mathbb{N}$ (across active, loop-break, and halted transitions) for maximally monotone $A$,
$r > 1$, $0 < c < r - 1$, and $\alpha < 1$. -/
theorem asppaLyapunov_succ_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ xStar : H) (k : ℕ) :
    asppaLyapunov A r c α x₀ xStar (k + 1) - asppaLyapunov A r c α x₀ xStar k ≤
      -(α * (2 * (r - 1 - c) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
              asppaPhi A r c α x₀ k + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) -
        (r - 1) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r *
          ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ := by
  by_cases ha : asppaA A r c α x₀ (k + 1) ≠ 0
  · exact (asppaLyapunov_succ_sub_eq_of_asppaA_succ_ne_zero hA hr hc0 hcr hα1 xStar ha).le
  · push Not at ha
    cases h_halt : asppaHalted A r c α x₀ k
    · have hφk : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
      have hφr : asppaPhi A r c α x₀ k + r ≠ 0 := by linarith
      have hr0 : r ≠ 0 := by linarith
      rw [asppaLyapunov_succ_sub_eq_stepQuad_sub h_halt hφr hr0 hc0.ne' xStar]
      suffices hquad : asppaStepQuad A r c α x₀ k (asppaPhi A r c α x₀ (k + 1)) ≤ 0 by linarith
      rw [asppaStepQuad_def, asppaQuad_eq_expanded]
      have hφr_nn : 0 ≤ asppaPhi A r c α x₀ k * (asppaPhi A r c α x₀ k + r) :=
        mul_nonneg hφk (by linarith)
      have hmono_term : 0 ≤ asppaPhi A r c α x₀ k * (asppaPhi A r c α x₀ k + r) / r ^ 2 *
          ⟪asppaA A r c α x₀ (k + 1) - asppaA A r c α x₀ k,
            asppaX A r c α x₀ (k + 1) - asppaX A r c α x₀ k⟫_ℝ := by
        cases k with
        | zero => simp
        | succ m =>
          have hmono : 0 ≤ ⟪asppaX A r c α x₀ (m + 2) - asppaX A r c α x₀ (m + 1),
              asppaA A r c α x₀ (m + 2) - asppaA A r c α x₀ (m + 1)⟫_ℝ :=
            hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (by omega))
              (asppaA_mem_apply hA r c α x₀ (by omega))
          rw [real_inner_comm] at hmono
          exact mul_nonneg (div_nonneg hφr_nn (by positivity)) hmono
      have hsq_term : 0 ≤ asppaPhi A r c α x₀ k * (asppaPhi A r c α x₀ k + r) / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ (k + 1) - asppaA A r c α x₀ k‖ ^ 2 :=
        mul_nonneg (div_nonneg hφr_nn (by positivity)) (sq_nonneg _)
      have hnorm0 : ‖asppaA A r c α x₀ (k + 1)‖ = 0 := by rw [ha, norm_zero]
      have hinner0 : ⟪asppaA A r c α x₀ (k + 1),
          asppaX A r c α x₀ (k + 1) - asppaZ A r c α x₀ k⟫_ℝ = 0 := by rw [ha, inner_zero_left]
      rw [hnorm0, hinner0]
      linarith
    · have hak : asppaA A r c α x₀ k = 0 := asppaA_eq_zero_of_halted_eq_true h_halt
      have hzk : asppaZ A r c α x₀ (k + 1) = asppaZ A r c α x₀ k :=
        asppaZ_succ_of_halted_eq_true h_halt
      rw [asppaLyapunov_def, asppaLyapunov_def, ha, hak, hzk]
      simp

/-- Under $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$, and $x^* \in \mathrm{zero}(A)$, the
single-step Lyapunov difference satisfies $\mathcal{E}(k+1) - \mathcal{E}(k) \le 0$ for all
$k \in \mathbb{N}$. -/
theorem asppaLyapunov_succ_sub_nonpos {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    asppaLyapunov A r c α x₀ xStar (k + 1) - asppaLyapunov A r c α x₀ xStar k ≤ 0 := by
  have hle := asppaLyapunov_succ_sub_le hA hr hc0 hcr hα1 x₀ xStar k
  have hφk : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hstep : 0 ≤ asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k := by
    linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
  have hc_base : 0 < 2 * r ^ 2 - (r + 1) * (c + 1) := by nlinarith
  have hc_quad : 0 ≤ 2 * (r - 1 - c) *
      (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) * asppaPhi A r c α x₀ k :=
    mul_nonneg (mul_nonneg (by linarith) hstep) hφk
  have hterm1 : 0 ≤ α * (2 * (r - 1 - c) *
        (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) * asppaPhi A r c α x₀ k +
        2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
      ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hα0 (by linarith)) (by positivity)) (sq_nonneg _)
  have hmono : 0 ≤ ⟪asppaX A r c α x₀ (k + 1) - xStar, asppaA A r c α x₀ (k + 1) - 0⟫_ℝ :=
    hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos k))
      (mem_zeroSet_iff.mp hxStar)
  rw [sub_zero, real_inner_comm] at hmono
  have hterm2 : 0 ≤ (r - 1) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r *
      ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) hstep) (by linarith)) hmono
  linarith

/-- Under $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$, and $x^* \in \mathrm{zero}(A)$, the
discrete Lyapunov sequence $k \mapsto \mathcal{E}(k)$ is antitone. -/
theorem asppaLyapunov_antitone {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) :
    Antitone (asppaLyapunov A r c α x₀ xStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [asppaLyapunov_succ_sub_nonpos hA hr hc0 hcr hα0 hα1 x₀ hxStar k]

/-- Upper bound $\mathcal{E}(k) \le \frac{r - 1}{2 c} \|x_0 - x^*\|^2$ on the discrete Lyapunov
energy for maximally monotone $A$, $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$,
$x^* \in \mathrm{zero}(A)$, and all $k \in \mathbb{N}$. -/
theorem asppaLyapunov_le_init {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    asppaLyapunov A r c α x₀ xStar k ≤ (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 := by
  calc
    asppaLyapunov A r c α x₀ xStar k ≤ asppaLyapunov A r c α x₀ xStar 0 :=
      asppaLyapunov_antitone hA hr hc0 hcr hα0 hα1 x₀ hxStar (Nat.zero_le k)
    _ = (r - 1) / (2 * c) * ‖x₀ - xStar‖ ^ 2 := asppaLyapunov_zero A r c α x₀ xStar

/-- Convergence of the discrete Lyapunov energy $\mathcal{E}(k)$ to a finite nonnegative limit
for maximally monotone $A$, $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$, and
$x^* \in \mathrm{zero}(A)$. -/
theorem exists_tendsto_asppaLyapunov {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) :
    ∃ l ≥ 0, Filter.Tendsto (asppaLyapunov A r c α x₀ xStar) Filter.atTop (nhds l) := by
  have hanti := asppaLyapunov_antitone hA hr hc0 hcr hα0 hα1 x₀ hxStar
  have hnn : ∀ k, 0 ≤ asppaLyapunov A r c α x₀ xStar k :=
    asppaLyapunov_nonneg hA hr hc0 hcr hα1 x₀ hxStar
  have hbdd : BddBelow (Set.range (asppaLyapunov A r c α x₀ xStar)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hnn k
  exact ⟨⨅ k, asppaLyapunov A r c α x₀ xStar k, le_ciInf hnn, tendsto_atTop_ciInf hanti hbdd⟩

end LyapunovDiff

/-! ### Last-Iterate Squared Residual Rate and Weighted Summability -/

section LastIterateRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strict positivity of the denominator
$c \bigl((r - 1 - c) \varphi_k^2 + r (r - 1) \varphi_k\bigr)$ in the last-iterate rate bound
for maximally monotone $A$, $r > 1$, $0 < c < r - 1$, $\alpha < 1$, and $k \ge 1$. -/
theorem asppaRateDenom_pos {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    0 < c * ((r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 +
      r * (r - 1) * asppaPhi A r c α x₀ k) := by
  have hφ : 0 < asppaPhi A r c α x₀ k := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hinner : 0 < (r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 +
      r * (r - 1) * asppaPhi A r c α x₀ k :=
    add_pos (mul_pos hrc (sq_pos_of_pos hφ)) (mul_pos (mul_pos (by linarith) hr1) hφ)
  exact mul_pos hc0 hinner

/-- Last-iterate squared residual bound
$\|a_k\|^2 \le \frac{r^2 (r - 1)^2 \|x_0 - x^*\|^2}{c ((r - 1 - c)\varphi_k^2 + r(r - 1)\varphi_k)}$
holding for all $k \in \mathbb{N}$ under $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$, and
$x^* \in \mathrm{zero}(A)$. -/
theorem norm_asppaA_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    ‖asppaA A r c α x₀ k‖ ^ 2 ≤
      r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 /
        (c * ((r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 +
          r * (r - 1) * asppaPhi A r c α x₀ k)) := by
  cases k with
  | zero => simp
  | succ m =>
    have hden : 0 < c * ((r - 1 - c) * asppaPhi A r c α x₀ (m + 1) ^ 2 +
        r * (r - 1) * asppaPhi A r c α x₀ (m + 1)) :=
      asppaRateDenom_pos hA hr hc0 hcr hα1 x₀ (Nat.succ_pos m)
    rw [le_div_iff₀ hden]
    have h1 := (first_term_le_asppaLyapunov hA hr hc0 hcr hα1 x₀ hxStar (m + 1)).trans
      (asppaLyapunov_le_init hA hr hc0 hcr hα0 hα1 x₀ hxStar (m + 1))
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hd1 : 0 < 2 * r ^ 2 * (r - 1) := mul_pos (by positivity) hr1
    have hd2 : 0 < 2 * c := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hd1 hd2] at h1
    linarith

/-- Uniform bound $\varphi_k^2 \|a_k\|^2 \le \frac{r^2 (r - 1)^2 \|x_0 - x^*\|^2}{c (r - 1 - c)}$
for maximally monotone $A$, $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$,
$x^* \in \mathrm{zero}(A)$, and all $k \in \mathbb{N}$. -/
theorem asppaPhi_sq_mul_norm_asppaA_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (k : ℕ) :
    asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2 ≤
      r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c)) := by
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hφ : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hden : 0 < c * (r - 1 - c) := mul_pos hc0 hrc
  rw [le_div_iff₀ hden]
  have h1 := (first_term_le_asppaLyapunov hA hr hc0 hcr hα1 x₀ hxStar k).trans
    (asppaLyapunov_le_init hA hr hc0 hcr hα0 hα1 x₀ hxStar k)
  have hd1 : 0 < 2 * r ^ 2 * (r - 1) := mul_pos (by positivity) hr1
  have hd2 : 0 < 2 * c := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hd1 hd2] at h1
  have hextra : 0 ≤ r * (r - 1) * asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ k‖ ^ 2 * (2 * c) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_pos (by linarith) hr1).le hφ) (sq_nonneg _)) hd2.le
  linarith

/-- Explicit $O(1 / k^2)$ last-iterate squared residual bound
$\|a_k\|^2 \le \frac{r^2 (r - 1)^2 \|x_0 - x^*\|^2}{c ((r - 1 - c) k^2 + r (r - 1) k)}$ for
maximally monotone $A$, $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$, $x^* \in \mathrm{zero}(A)$,
and all $k \ge 1$. -/
theorem norm_asppaA_sq_le_natCast {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) {k : ℕ} (hk : 1 ≤ k) :
    ‖asppaA A r c α x₀ k‖ ^ 2 ≤
      r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 /
        (c * ((r - 1 - c) * (k : ℝ) ^ 2 + r * (r - 1) * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_le : (k : ℝ) ≤ asppaPhi A r c α x₀ k :=
    natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k
  have hk_sq : (k : ℝ) ^ 2 ≤ asppaPhi A r c α x₀ k ^ 2 := by nlinarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hden_nat : 0 < c * ((r - 1 - c) * (k : ℝ) ^ 2 + r * (r - 1) * (k : ℝ)) :=
    mul_pos hc0 (add_pos (mul_pos hrc (sq_pos_of_pos hk_pos))
      (mul_pos (mul_pos (by linarith) hr1) hk_pos))
  have hden_le : c * ((r - 1 - c) * (k : ℝ) ^ 2 + r * (r - 1) * (k : ℝ)) ≤
      c * ((r - 1 - c) * asppaPhi A r c α x₀ k ^ 2 + r * (r - 1) * asppaPhi A r c α x₀ k) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc0.le
    · exact mul_le_mul_of_nonneg_left hk_sq hrc.le
    · exact mul_le_mul_of_nonneg_left hk_le (mul_pos (by linarith) hr1).le
  exact (norm_asppaA_sq_le hA hr hc0 hcr hα0 hα1 x₀ hxStar k).trans
    (div_le_div_of_nonneg_left (by positivity) hden_nat hden_le)

/-- Strong convergence $a_k \to 0$ as $k \to \infty$ whenever $\mathrm{zero}(A)$ is nonempty,
$r > 1$, $0 < c < r - 1$, and $0 \le \alpha < 1$. -/
theorem tendsto_asppaA_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x₀ : H) :
    Filter.Tendsto (asppaA A r c α x₀) Filter.atTop (nhds 0) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c))
  have hC_nn : 0 ≤ C := div_nonneg (by positivity) (mul_pos hc0 (sub_pos.mpr hcr)).le
  have hsq_tendsto : Filter.Tendsto (fun k ↦ ‖asppaA A r c α x₀ k‖ ^ 2)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat C)
      (Filter.Eventually.of_forall fun k ↦ sq_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    rw [le_div_iff₀ hk_pos]
    have hk_le : (k : ℝ) ≤ asppaPhi A r c α x₀ k :=
      natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k
    have hk_le_sq : (k : ℝ) ≤ asppaPhi A r c α x₀ k ^ 2 := by nlinarith
    calc
      ‖asppaA A r c α x₀ k‖ ^ 2 * (k : ℝ) ≤
          asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hk_le_sq (sq_nonneg _)
      _ ≤ C := asppaPhi_sq_mul_norm_asppaA_sq_le hA hr hc0 hcr hα0 hα1 x₀ hxStar k
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖asppaA A r c α x₀ k‖ ^ 2))
      Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma sum_range_sub_asppaPhi_mul_norm_asppaA_succ_sq_le {A : H → Set H}
    (hA : IsMaximalMonotone A) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
          asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 ≤
      r ^ 2 * asppaLyapunov A r c α x₀ xStar 0 / (α * (r - 1 - c)) := by
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hden : 0 < α * (r - 1 - c) := mul_pos hα0 hrc
  have hstep_le : ∀ k : ℕ,
      α * (r - 1 - c) / r ^ 2 *
        ((asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
          asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) ≤
      asppaLyapunov A r c α x₀ xStar k - asppaLyapunov A r c α x₀ xStar (k + 1) := fun k ↦ by
    have hdiff := asppaLyapunov_succ_sub_le hA hr hc0 hcr hα1 x₀ xStar k
    have hstep : 0 ≤ asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k := by
      linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
    have hc_base : 0 < 2 * r ^ 2 - (r + 1) * (c + 1) := by nlinarith
    have hextra1 : 0 ≤ α * (2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
        ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_pos hα0 hc_base).le (by positivity)) (sq_nonneg _)
    have hmono : 0 ≤ ⟪asppaX A r c α x₀ (k + 1) - xStar, asppaA A r c α x₀ (k + 1) - 0⟫_ℝ :=
      hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (Nat.succ_pos k))
        (mem_zeroSet_iff.mp hxStar)
    rw [sub_zero, real_inner_comm] at hmono
    have hextra2 : 0 ≤ (r - 1) * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r *
        ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - xStar⟫_ℝ :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) hstep) (by linarith)) hmono
    have hsplit : α * (2 * (r - 1 - c) *
          (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) * asppaPhi A r c α x₀ k +
          2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 =
        α * (r - 1 - c) / r ^ 2 *
          ((asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
            asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) +
        α * (2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 := by
      have hr0 : r ≠ 0 := by linarith
      field_simp
      ring
    rw [hsplit] at hdiff
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ hstep_le k
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ asppaLyapunov A r c α x₀ xStar k) n] at hsum
  have hEn : 0 ≤ asppaLyapunov A r c α x₀ xStar n :=
    asppaLyapunov_nonneg hA hr hc0 hcr hα1 x₀ hxStar n
  have hmul : α * (r - 1 - c) / r ^ 2 *
      (∑ k ∈ Finset.range n,
        (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
          asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) ≤
      asppaLyapunov A r c α x₀ xStar 0 := by linarith
  rw [le_div_iff₀ hden]
  have hr2 : 0 < r ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hr2] at hmul
  linarith

/-- Summability of the weighted squared residual series
$\sum_{k=0}^\infty (\varphi_{k+1} - \varphi_k) \varphi_k \|a_{k+1}\|^2$ when $\mathrm{zero}(A)$ is
nonempty, $r > 1$, $0 < c < r - 1$, and $0 < \alpha < 1$. -/
theorem summable_sub_asppaPhi_mul_norm_asppaA_succ_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) :
    Summable (fun k ↦ (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
      asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  refine summable_of_sum_range_le (fun k ↦ ?_)
    (sum_range_sub_asppaPhi_mul_norm_asppaA_succ_sq_le hA hr hc0 hcr hα0 hα1 x₀ hxStar)
  have hφ : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hstep : 0 ≤ asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k := by
    linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
  exact mul_nonneg (mul_nonneg hstep hφ) (sq_nonneg _)

/-- Explicit telescoping upper bound
$\sum_{k=0}^\infty (\varphi_{k+1} - \varphi_k) \varphi_k \|a_{k+1}\|^2 \le
\frac{r^2 \mathcal{E}(0)}{\alpha (r - 1 - c)}$ when $x^* \in \mathrm{zero}(A)$ and
$0 < \alpha < 1$. -/
theorem tsum_sub_asppaPhi_mul_norm_asppaA_succ_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) :
    (∑' k, (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
        asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) ≤
      r ^ 2 * asppaLyapunov A r c α x₀ xStar 0 / (α * (r - 1 - c)) :=
  (summable_sub_asppaPhi_mul_norm_asppaA_succ_sq hA ⟨xStar, hxStar⟩ hr hc0 hcr hα0 hα1
    x₀).tsum_le_of_sum_range_le
    (sum_range_sub_asppaPhi_mul_norm_asppaA_succ_sq_le hA hr hc0 hcr hα0 hα1 x₀ hxStar)

end LastIterateRate

/-! ### Subsequential $o(1 / k^2)$ Residual Rate -/

section LiminfBoundedBelow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lower boundedness guard (`IsBoundedUnder (· ≥ ·)`) for $k^2 \|a_k\|^2$ along `Filter.atTop`,
ensuring `Filter.liminf` does not take a totalized default from below. -/
theorem isBoundedUnder_ge_natCast_sq_mul_norm_asppaA_sq (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ by positivity)⟩

end LiminfBoundedBelow

section LiminfRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Summability of $\sum_{k=0}^\infty k \|a_{k+1}\|^2$ when $\mathrm{zero}(A)$ is nonempty,
$r > 1$, $0 < c < r - 1$, and $0 < \alpha < 1$. -/
theorem summable_natCast_mul_norm_asppaA_succ_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := by
  refine (summable_sub_asppaPhi_mul_norm_asppaA_succ_sq hA hzero hr hc0 hcr hα0 hα1
    x₀).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hk_le : (k : ℝ) ≤ asppaPhi A r c α x₀ k :=
    natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k
  have hφ_nn : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hstep : 1 ≤ asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k := by
    linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k]
  have hcoef : (k : ℝ) ≤
      (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) * asppaPhi A r c α x₀ k := by
    nlinarith
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- Upper boundedness guard (`IsBoundedUnder (· ≤ ·)`) for $k^2 \|a_k\|^2$ along `Filter.atTop`
under $r > 1$, $0 < c < r - 1$, $0 \le \alpha < 1$, and nonempty $\mathrm{zero}(A)$. -/
theorem isBoundedUnder_le_natCast_sq_mul_norm_asppaA_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x₀ : H) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := hzero
  refine ⟨r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (c * (r - 1 - c)),
    Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  have hk_le : (k : ℝ) ≤ asppaPhi A r c α x₀ k :=
    natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_sq : (k : ℝ) ^ 2 ≤ asppaPhi A r c α x₀ k ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _)).trans
    (asppaPhi_sq_mul_norm_asppaA_sq_le hA hr hc0 hcr hα0 hα1 x₀ hxStar k)

/-- For every $\varepsilon > 0$, $k^2 \|a_k\|^2 < \varepsilon$ holds frequently as $k \to \infty$
under $r > 1$, $0 < c < r - 1$, $0 < \alpha < 1$, and nonempty $\mathrm{zero}(A)$. -/
theorem frequently_natCast_sq_mul_norm_asppaA_sq_lt {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2 < ε := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ε ≤ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2 :=
    hnot.mono fun _ hk ↦ le_of_not_gt hk
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let M : ℕ := max K 1
  have hsum_shift : Summable (fun n : ℕ ↦
      ((n + M : ℕ) : ℝ) * ‖asppaA A r c α x₀ (n + M + 1)‖ ^ 2) :=
    (summable_nat_add_iff M).mpr
      (summable_natCast_mul_norm_asppaA_succ_sq hA hzero hr hc0 hcr hα0 hα1 x₀)
  have hharm_shift : Summable (fun n : ℕ ↦ ε / 4 * (((n + M : ℕ) : ℝ))⁻¹) := by
    refine hsum_shift.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    have hm_ge_K : K ≤ n + M + 1 := le_trans (le_max_left K 1) (by omega)
    have hm_ge_1 : 1 ≤ n + M := le_trans (le_max_right K 1) (Nat.le_add_left M n)
    have hε_le : ε ≤ ((n + M + 1 : ℕ) : ℝ) ^ 2 * ‖asppaA A r c α x₀ (n + M + 1)‖ ^ 2 :=
      hK (n + M + 1) hm_ge_K
    have hm1 : (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) := by exact_mod_cast hm_ge_1
    set m : ℝ := ((n + M : ℕ) : ℝ)
    have hm_pos : 0 < m := by linarith
    have hm_succ : ((n + M + 1 : ℕ) : ℝ) = m + 1 := by
      simp only [m]
      push_cast
      ring
    rw [hm_succ] at hε_le
    have h4 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    have hε_le4 : ε ≤ 4 * m ^ 2 * ‖asppaA A r c α x₀ (n + M + 1)‖ ^ 2 :=
      hε_le.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
    have hrew : ε / 4 * m⁻¹ = ε / (4 * m) := by
      rw [inv_eq_one_div]
      ring
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith [show 4 * m ^ 2 * ‖asppaA A r c α x₀ (n + M + 1)‖ ^ 2 =
      m * ‖asppaA A r c α x₀ (n + M + 1)‖ ^ 2 * (4 * m) by ring]
  have hinv_shift : Summable (fun n : ℕ ↦ (((n + M : ℕ) : ℝ))⁻¹) := by
    have hmul := hharm_shift.mul_left (4 / ε)
    have hne : ε ≠ 0 := hε.ne'
    refine hmul.congr fun n ↦ ?_
    field_simp
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff M).mp hinv_shift)

/-- Subsequential $o(1 / k^2)$ residual rate $\liminf_{k \to \infty} k^2 \|a_k\|^2 = 0$ for
maximally monotone $A$ with nonempty $\mathrm{zero}(A)$, $r > 1$, $0 < c < r - 1$, and
$0 < \alpha < 1$. -/
theorem liminf_natCast_sq_mul_norm_asppaA_sq_eq_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzero : (zeroSet A).Nonempty) {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1)
    (hα0 : 0 < α) (hα1 : α < 1) (x₀ : H) :
    Filter.liminf (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) Filter.atTop = 0 := by
  set u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2
  have hge := isBoundedUnder_ge_natCast_sq_mul_norm_asppaA_sq A r c α x₀
  have hle := isBoundedUnder_le_natCast_sq_mul_norm_asppaA_sq hA hzero hr hc0 hcr hα0.le hα1 x₀
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hfreq : ∃ᶠ k in Filter.atTop, u k ≤ ε :=
      (frequently_natCast_sq_mul_norm_asppaA_sq_lt hA hzero hr hc0 hcr hα0 hα1 x₀ hε).mono
        fun _ hk ↦ hk.le
    exact Filter.liminf_le_of_frequently_le hfreq hge
  · exact Filter.le_liminf_of_le hle.isCobounded_ge
      (Filter.Eventually.of_forall fun k ↦ by positivity)

end LiminfRate

end Papers.arxiv_2610_02963
