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

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2610_02963.ConvergenceRate

/-!
# Exponential Convergence Under Strong Monotonicity and Concrete Operator Models

Formalization of the exponential parameter growth and $o(1 / \varphi_k^2)$ last-iterate residual
rate of the Adaptive Symplectic Proximal Point Algorithm (ASPPA) for maximally monotone and
$\mu$-strongly monotone operators on a real Hilbert space, together with the concrete Gram-type
strongly monotone matrix operator $\mu (M M^\top + I)$, the Park–Ryu resolvent contraction $T$,
the primal-dual Fenchel saddle formulation of the LASSO problem, and non-degenerate
infinite-dimensional and matrix inhabitation witnesses, proved under standard Lean axioms.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `existsUnique_mem_zeroSet_of_isSetStronglyMonotone`,
  `zeroSet_nonempty_of_isSetStronglyMonotone`: existence and uniqueness of a zero for maximally
  monotone, $\mu$-strongly monotone operators ($\mu > 0$) on a real Hilbert space.
- `exists_pos_asppaPhi_succ_ge`, `one_add_pow_sub_one_le_mul_asppaPhi`,
  `exists_pos_exponential_norm_asppaA_sq_le`: exponential growth
  $\varphi_{k+1} \ge (1 + \sigma) \varphi_k + 1$ ($\sigma > 0$) and geometric decay of $\|a_k\|^2$
  under $\mu$-strong monotonicity.
- `summable_asppaPhi_sq_mul_norm_asppaA_succ_sq`,
  `tendsto_asppaPhi_sq_mul_norm_asppaA_succ_sq_zero`,
  `isLittleO_norm_asppaA_succ_sq_inv_asppaPhi_sq`: summability of $\varphi_k^2 \|a_{k+1}\|^2$,
  convergence $\varphi_k^2 \|a_{k+1}\|^2 \to 0$, and asymptotic bound
  $\|a_{k+1}\|^2 = o(1 / \varphi_k^2)$ when $\alpha \in (0, 1)$.
- `gramRegMap`, `gramRegOp`, `isMaximalMonotone_gramRegOp`, `isSetStronglyMonotone_gramRegOp`,
  `zeroSet_gramRegOp`: the regularized Gram matrix operator $x \mapsto \mu (M M^\top + I) x$ on
  $\mathbb{R}^m$, its maximal and $\mu$-strong monotonicity, and $\mathrm{zero}(A) = \{0\}$.
- `stronglyMonotoneContractionOp`, `lipschitzWith_stronglyMonotoneContractionOp`,
  `contractingWith_stronglyMonotoneContractionOp`, `fixedPoints_stronglyMonotoneContractionOp`:
  the Park–Ryu resolvent contraction $T = (1 + \frac{1}{1 + 2\mu}) J_A - \frac{1}{1 + 2\mu} I$
  with contraction modulus $\frac{1}{1 + 2\mu} < 1$ and fixed-point set $\mathrm{zero}(A)$.
- `lassoObj`, `lassoSaddleObj`, `bddAbove_range_lassoSaddleObj`, `lassoSaddleObj_le_lassoObj`,
  `lassoSaddleObj_eq_lassoObj_at_residual`, `csSup_range_lassoSaddleObj_eq_lassoObj`: primal LASSO
  objective, Fenchel primal-dual saddle objective, and exact supremum equivalence over
  $v \in \mathbb{R}^m$.
- `exists_infiniteDimensional_stronglyMonotone_asppa_witness`, `exists_gramRegOp_fin4_fin2_witness`:
  non-degenerate infinite-dimensional $\ell^2(\mathbb{N})$ and $4 \times 2$ matrix inhabitation
  witnesses.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- Exponential rate theorem in Section 3.2 (lines 440–494):
  `existsUnique_mem_zeroSet_of_isSetStronglyMonotone`,
  `zeroSet_nonempty_of_isSetStronglyMonotone`, `exists_pos_asppaPhi_succ_ge`,
  `one_add_pow_sub_one_le_mul_asppaPhi`, `exists_pos_exponential_norm_asppaA_sq_le`,
  `summable_asppaPhi_sq_mul_norm_asppaA_succ_sq`,
  `tendsto_asppaPhi_sq_mul_norm_asppaA_succ_sq_zero`,
  `isLittleO_norm_asppaA_succ_sq_inv_asppaPhi_sq`.
- `\label{sec:3}` and `\label{eq:contraction}` (lines 499–509):
  `gramRegMap`, `gramRegOp`, `isMaximalMonotone_gramRegOp`, `isSetStronglyMonotone_gramRegOp`,
  `zeroSet_gramRegOp`, `stronglyMonotoneContractionOp`,
  `lipschitzWith_stronglyMonotoneContractionOp`,
  `contractingWith_stronglyMonotoneContractionOp`,
  `fixedPoints_stronglyMonotoneContractionOp`.
- `\label{eq:lasso}` and `\label{eq:lasso3}` (lines 534–566):
  `lassoObj`, `lassoSaddleObj`, `bddAbove_range_lassoSaddleObj`, `lassoSaddleObj_le_lassoObj`,
  `lassoSaddleObj_eq_lassoObj_at_residual`, `csSup_range_lassoSaddleObj_eq_lassoObj`.

## Formalization Notes

See `README.md#formalization-notes` for a minor proof-step note on the sign branch condition
in Section 3.2 (the theorem statement itself holds as stated and is proved without gaps).
-/

@[expose] public section

open Asymptotics MonotoneOperator
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2610_02963

/-! ### Unique Zero of Maximally Strongly Monotone Operators -/

section UniqueZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every maximally monotone and $\mu$-strongly monotone operator ($\mu > 0$) on a real Hilbert
space admits a unique zero $x^* \in \mathrm{zero}(A)$. -/
theorem existsUnique_mem_zeroSet_of_isSetStronglyMonotone
    {A : H → Set H} (hA : IsMaximalMonotone A) {μ : ℝ}
    (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) :
    ∃! xStar : H, xStar ∈ zeroSet A := by
  have hcontr := hA.contractingWith_resolvent_of_isSetStronglyMonotone zero_lt_one hμ hμA
  refine ⟨ContractingWith.fixedPoint (resolvent A 1) hcontr,
    (hA.isFixedPt_resolvent_iff zero_lt_one).mp hcontr.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hcontr.fixedPoint_unique ((hA.isFixedPt_resolvent_iff zero_lt_one).mpr hy)

/-- The zero set $\mathrm{zero}(A)$ of any maximally monotone and $\mu$-strongly monotone operator
($\mu > 0$) on a real Hilbert space is nonempty. -/
theorem zeroSet_nonempty_of_isSetStronglyMonotone
    {A : H → Set H} (hA : IsMaximalMonotone A) {μ : ℝ}
    (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) :
    (zeroSet A).Nonempty :=
  (existsUnique_mem_zeroSet_of_isSetStronglyMonotone hA hμA hμ).exists

end UniqueZero

/-! ### Exponential Parameter Growth and $o(1 / \varphi_k^2)$ Residual Rate -/

section ExponentialGrowthBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $\sigma > 0$ and the ASPPA parameter sequence satisfies
$(1 + \sigma) \varphi_k + 1 \le \varphi_{k+1}$ for all $k \in \mathbb{N}$, then
$(1 + \sigma)^k - 1 \le \sigma \varphi_k$ for all $k \in \mathbb{N}$. -/
theorem one_add_pow_sub_one_le_mul_asppaPhi {A : H → Set H} {r c α σ : ℝ} {x₀ : H}
    (hσ : 0 < σ)
    (hgrow : ∀ k : ℕ, (1 + σ) * asppaPhi A r c α x₀ k + 1 ≤ asppaPhi A r c α x₀ (k + 1))
    (k : ℕ) :
    (1 + σ) ^ k - 1 ≤ σ * asppaPhi A r c α x₀ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := hgrow m
    have hmul : (1 + σ) * ((1 + σ) ^ m - 1) ≤ (1 + σ) * (σ * asppaPhi A r c α x₀ m) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hnext : σ * ((1 + σ) * asppaPhi A r c α x₀ m + 1) ≤
        σ * asppaPhi A r c α x₀ (m + 1) :=
      mul_le_mul_of_nonneg_left hstep hσ.le
    rw [pow_succ']
    linarith

private lemma asppaStepQuad_eval_linear_growth {A : H → Set H} {r c α σ : ℝ} {x₀ : H} {k : ℕ}
    (hfalse : asppaHalted A r c α x₀ k = false)
    (hφr : asppaPhi A r c α x₀ k + r ≠ 0) (hr0 : r ≠ 0) :
    asppaStepQuad A r c α x₀ k ((1 + σ) * asppaPhi A r c α x₀ k + 1) =
      -(((2 * (1 - α) * (r - 1 - c) * σ - (1 + (r + 1) * c) * σ ^ 2) / (2 * r ^ 2)) *
            asppaPhi A r c α x₀ k ^ 2 +
          ((2 * (1 - α) * (r - 1 - c) + (2 * r ^ 2 - r - 2 - 2 * (r + 1) * c) * σ) /
              (2 * r ^ 2)) *
            asppaPhi A r c α x₀ k +
          (1 - α) * (2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2)) *
          ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 -
        (σ * asppaPhi A r c α x₀ k ^ 2 / r) *
          ⟪asppaA A r c α x₀ (k + 1), asppaX A r c α x₀ (k + 1) - asppaX A r c α x₀ k⟫_ℝ -
        asppaPhi A r c α x₀ k * (asppaPhi A r c α x₀ k + r) / r ^ 2 *
          ⟪asppaA A r c α x₀ (k + 1) - asppaA A r c α x₀ k,
            asppaX A r c α x₀ (k + 1) - asppaX A r c α x₀ k⟫_ℝ -
        asppaPhi A r c α x₀ k * (asppaPhi A r c α x₀ k + r) / (2 * r ^ 2) *
          ‖asppaA A r c α x₀ (k + 1) - asppaA A r c α x₀ k‖ ^ 2 := by
  rw [asppaStepQuad_def, asppaQuad_eq_expanded]
  set φk : ℝ := asppaPhi A r c α x₀ k
  set xk : H := asppaX A r c α x₀ k
  set zk : H := asppaZ A r c α x₀ k
  set ak : H := asppaA A r c α x₀ k
  set xNext : H := asppaX A r c α x₀ (k + 1)
  set aNext : H := asppaA A r c α x₀ (k + 1)
  have hinner_zk : ⟪aNext, xNext - zk⟫_ℝ =
      -(φk / r) * ⟪aNext, xNext - xk⟫_ℝ - ((φk + r) / r) * ‖aNext‖ ^ 2 := by
    have hv : ⟪aNext, φk • (xNext - xk)⟫_ℝ =
        ⟪aNext, r • (zk - xNext) - (φk + r) • aNext⟫_ℝ :=
      congrArg (⟪aNext, ·⟫_ℝ) (asppaPhi_smul_asppaX_succ_sub hfalse hφr)
    rw [real_inner_smul_right, inner_sub_right aNext (r • (zk - xNext)) ((φk + r) • aNext),
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show zk - xNext = -(xNext - zk) by abel, inner_neg_right] at hv
    have hr_eq : r * ⟪aNext, xNext - zk⟫_ℝ =
        -(φk * ⟪aNext, xNext - xk⟫_ℝ) - (φk + r) * ‖aNext‖ ^ 2 := by linarith
    calc
      ⟪aNext, xNext - zk⟫_ℝ = (r * ⟪aNext, xNext - zk⟫_ℝ) / r := by
        rw [mul_div_cancel_left₀ _ hr0]
      _ = (-(φk * ⟪aNext, xNext - xk⟫_ℝ) - (φk + r) * ‖aNext‖ ^ 2) / r := by rw [hr_eq]
      _ = -(φk / r) * ⟪aNext, xNext - xk⟫_ℝ - ((φk + r) / r) * ‖aNext‖ ^ 2 := by ring
  rw [hinner_zk]
  field_simp
  ring

private lemma mul_sq_norm_sub_le_of_isSetStronglyMonotone {A : H → Set H} {μ : ℝ}
    (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) {x y u v : H}
    (hu : u ∈ A x) (hv : v ∈ A y) :
    μ ^ 2 * ‖x - y‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have hstrong : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := hμA hu hv
  have hcs : ⟪x - y, u - v⟫_ℝ ≤ ‖x - y‖ * ‖u - v‖ := real_inner_le_norm (x - y) (u - v)
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · rw [← h0]
    nlinarith [sq_nonneg ‖u - v‖]
  · have hlin : μ * ‖x - y‖ ≤ ‖u - v‖ := by nlinarith
    have hnn : 0 ≤ μ * ‖x - y‖ := mul_nonneg hμ.le hpos.le
    nlinarith

end ExponentialGrowthBound

section StrongMonotoneConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exponential growth of the adaptive parameter $\varphi_k$ under strong monotonicity: if $A$ is
maximally monotone and $\mu$-strongly monotone ($\mu > 0$) on a real Hilbert space, $r > 1$,
$0 < c < r - 1$, and $\alpha < 1$, then there exists $\sigma > 0$ such that
$(1 + \sigma) \varphi_k + 1 \le \varphi_{k+1}$ for all $k \in \mathbb{N}$. -/
theorem exists_pos_asppaPhi_succ_ge {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1) (x₀ : H) :
    ∃ σ > 0, ∀ k : ℕ, (1 + σ) * asppaPhi A r c α x₀ k + 1 ≤ asppaPhi A r c α x₀ (k + 1) := by
  set M : ℝ := 2 * μ + μ ^ 2
  have hM : 0 < M := by positivity
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hr_pos : 0 < r := by linarith
  set D : ℝ := 1 + (r + 1) * c + r ^ 2 / M
  have hD : 0 < D := by positivity
  set σ : ℝ := min 1 (min ((1 - α) * (r - 1 - c) / D) ((1 - α) * (r - 1 - c) / r))
  have hσ_pos : 0 < σ :=
    lt_min zero_lt_one (lt_min (div_pos (mul_pos hα_pos hrc) hD)
      (div_pos (mul_pos hα_pos hrc) hr_pos))
  have hσ_le_one : σ ≤ 1 := min_le_left _ _
  have hσ_le_D : σ ≤ (1 - α) * (r - 1 - c) / D := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_le_r : σ ≤ (1 - α) * (r - 1 - c) / r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ, hσ_pos, fun k ↦ ?_⟩
  have hφk : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  by_cases ha : asppaA A r c α x₀ (k + 1) = 0
  · rw [asppaPhi_succ_of_asppaA_succ_eq_zero ha]
    nlinarith
  · refine le_asppaPhi_succ_of_asppaStepQuad_nonpos hr hc0 ha ?_
    have hfalse : asppaHalted A r c α x₀ k = false :=
      asppaHalted_eq_false_of_asppaA_succ_ne_zero ha
    have hφr : asppaPhi A r c α x₀ k + r ≠ 0 := by linarith
    rw [asppaStepQuad_eval_linear_growth hfalse hφr hr_pos.ne']
    set φk : ℝ := asppaPhi A r c α x₀ k
    set c0 : ℝ := (1 - α) * (2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2)
    set h1 : ℝ := (2 * (1 - α) * (r - 1 - c) * σ - (1 + (r + 1) * c) * σ ^ 2) / (2 * r ^ 2)
    set h2 : ℝ :=
      (2 * (1 - α) * (r - 1 - c) + (2 * r ^ 2 - r - 2 - 2 * (r + 1) * c) * σ) / (2 * r ^ 2)
    have hc0_pos : 0 < c0 :=
      div_pos (mul_pos hα_pos (by nlinarith)) (by positivity)
    cases k with
    | zero =>
      have hφ0 : φk = 0 := asppaPhi_zero A r c α x₀
      simp only [hφ0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_div, zero_add,
        sub_zero, neg_mul, neg_nonpos]
      exact mul_nonneg hc0_pos.le (sq_nonneg _)
    | succ m =>
      set xk : H := asppaX A r c α x₀ (m + 1)
      set xNext : H := asppaX A r c α x₀ (m + 2)
      set ak : H := asppaA A r c α x₀ (m + 1)
      set aNext : H := asppaA A r c α x₀ (m + 2)
      have hak : ak ∈ A xk := asppaA_mem_apply hA r c α x₀ (Nat.succ_pos m)
      have haNext : aNext ∈ A xNext := asppaA_mem_apply hA r c α x₀ (Nat.succ_pos (m + 1))
      have hstrong : μ * ‖xNext - xk‖ ^ 2 ≤ ⟪aNext - ak, xNext - xk⟫_ℝ := by
        rw [real_inner_comm]
        exact hμA haNext hak
      have hsq_a : μ ^ 2 * ‖xNext - xk‖ ^ 2 ≤ ‖aNext - ak‖ ^ 2 :=
        mul_sq_norm_sub_le_of_isSetStronglyMonotone hμA hμ haNext hak
      have hφ_sq_le : φk ^ 2 ≤ φk * (φk + r) := by nlinarith
      have hterm_inner :
          φk ^ 2 * μ / r ^ 2 * ‖xNext - xk‖ ^ 2 ≤
            φk * (φk + r) / r ^ 2 * ⟪aNext - ak, xNext - xk⟫_ℝ := by
        calc
          φk ^ 2 * μ / r ^ 2 * ‖xNext - xk‖ ^ 2 =
              (φk ^ 2 / r ^ 2) * (μ * ‖xNext - xk‖ ^ 2) := by ring
          _ ≤ (φk * (φk + r) / r ^ 2) * ⟪aNext - ak, xNext - xk⟫_ℝ :=
              mul_le_mul (div_le_div_of_nonneg_right hφ_sq_le (by positivity)) hstrong
                (by positivity) (div_nonneg (mul_nonneg hφk (by linarith)) (by positivity))
      have hterm_norm :
          φk ^ 2 * μ ^ 2 / (2 * r ^ 2) * ‖xNext - xk‖ ^ 2 ≤
            φk * (φk + r) / (2 * r ^ 2) * ‖aNext - ak‖ ^ 2 := by
        calc
          φk ^ 2 * μ ^ 2 / (2 * r ^ 2) * ‖xNext - xk‖ ^ 2 =
              (φk ^ 2 / (2 * r ^ 2)) * (μ ^ 2 * ‖xNext - xk‖ ^ 2) := by ring
          _ ≤ (φk * (φk + r) / (2 * r ^ 2)) * ‖aNext - ak‖ ^ 2 :=
              mul_le_mul (div_le_div_of_nonneg_right hφ_sq_le (by positivity)) hsq_a
                (by positivity) (div_nonneg (mul_nonneg hφk (by linarith)) (by positivity))
      have hyoung :
          -(σ * φk ^ 2 / r) * ⟪aNext, xNext - xk⟫_ℝ ≤
            (r ^ 2 * σ ^ 2 / M) / (2 * r ^ 2) * φk ^ 2 * ‖aNext‖ ^ 2 +
              M / (2 * r ^ 2) * φk ^ 2 * ‖xNext - xk‖ ^ 2 := by
        have hcs : -⟪aNext, xNext - xk⟫_ℝ ≤ ‖aNext‖ * ‖xNext - xk‖ := by
          have h := real_inner_le_norm (-aNext) (xNext - xk)
          rwa [inner_neg_left, norm_neg] at h
        have h1_le : -(σ * φk ^ 2 / r) * ⟪aNext, xNext - xk⟫_ℝ ≤
            (σ * φk ^ 2 / r) * (‖aNext‖ * ‖xNext - xk‖) := by
          have hcoef : 0 ≤ σ * φk ^ 2 / r := by positivity
          nlinarith
        have h2_le : (σ * φk ^ 2 / r) * (‖aNext‖ * ‖xNext - xk‖) ≤
            (r ^ 2 * σ ^ 2 / M) / (2 * r ^ 2) * φk ^ 2 * ‖aNext‖ ^ 2 +
              M / (2 * r ^ 2) * φk ^ 2 * ‖xNext - xk‖ ^ 2 := by
          have hden_pos : 0 < 2 * r ^ 2 * M := by positivity
          have hdiff :
              (r ^ 2 * σ ^ 2 / M) / (2 * r ^ 2) * φk ^ 2 * ‖aNext‖ ^ 2 +
                  M / (2 * r ^ 2) * φk ^ 2 * ‖xNext - xk‖ ^ 2 -
                (σ * φk ^ 2 / r) * (‖aNext‖ * ‖xNext - xk‖) =
              (r * σ * φk * ‖aNext‖ - M * φk * ‖xNext - xk‖) ^ 2 / (2 * r ^ 2 * M) := by
            have hr_ne : r ≠ 0 := hr_pos.ne'
            have hM_ne : M ≠ 0 := hM.ne'
            field_simp
            ring
          linarith [div_nonneg (sq_nonneg (r * σ * φk * ‖aNext‖ - M * φk * ‖xNext - xk‖))
            hden_pos.le]
        exact h1_le.trans h2_le
      have hh2_pos : 0 < h2 := by
        have hrσ : r * σ ≤ (1 - α) * (r - 1 - c) :=
          (le_div_iff₀' hr_pos).mp hσ_le_r
        have hlin_coef : -r < 2 * r ^ 2 - r - 2 - 2 * (r + 1) * c := by nlinarith
        have hmul_σ : -r * σ < (2 * r ^ 2 - r - 2 - 2 * (r + 1) * c) * σ :=
          mul_lt_mul_of_pos_right hlin_coef hσ_pos
        have hnum_pos :
            0 < 2 * (1 - α) * (r - 1 - c) + (2 * r ^ 2 - r - 2 - 2 * (r + 1) * c) * σ := by
          linarith [mul_pos hα_pos hrc]
        exact div_pos hnum_pos (by positivity)
      have hh1_ge : 0 ≤ h1 - (r ^ 2 * σ ^ 2 / M) / (2 * r ^ 2) := by
        have hDσ : D * σ ≤ (1 - α) * (r - 1 - c) :=
          (le_div_iff₀' hD).mp hσ_le_D
        have hrew : h1 - (r ^ 2 * σ ^ 2 / M) / (2 * r ^ 2) =
            σ * (2 * (1 - α) * (r - 1 - c) - D * σ) / (2 * r ^ 2) := by
          dsimp only [h1, D]
          ring
        rw [hrew]
        refine div_nonneg (mul_nonneg hσ_pos.le ?_) (by positivity)
        linarith [mul_pos hα_pos hrc]
      have ha_coeff_nn :
          0 ≤ ((h1 - (r ^ 2 * σ ^ 2 / M) / (2 * r ^ 2)) * φk ^ 2 + h2 * φk + c0) *
              ‖aNext‖ ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact add_nonneg (add_nonneg (mul_nonneg hh1_ge (sq_nonneg _))
          (mul_nonneg hh2_pos.le hφk)) hc0_pos.le
      have hcancel_x :
          M / (2 * r ^ 2) * φk ^ 2 * ‖xNext - xk‖ ^ 2 =
            φk ^ 2 * μ / r ^ 2 * ‖xNext - xk‖ ^ 2 +
              φk ^ 2 * μ ^ 2 / (2 * r ^ 2) * ‖xNext - xk‖ ^ 2 := by
        dsimp only [M]
        ring
      linarith

/-- Explicit exponential last-iterate squared residual bound under strong monotonicity: when $A$ is
maximally monotone and $\mu$-strongly monotone ($\mu > 0$), $r > 1$, $0 < c < r - 1$,
$0 \le \alpha < 1$, and $x^* \in \mathrm{zero}(A)$, there exists $\sigma > 0$ such that for all
$k \ge 1$,
$\|a_k\|^2 \le \frac{\sigma^2 r^2 (r - 1)^2 \|x_0 - x^*\|^2}{c (r - 1 - c) ((1 + \sigma)^k - 1)^2}$.
-/
theorem exists_pos_exponential_norm_asppaA_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet A) :
    ∃ σ > 0, ∀ k : ℕ, 1 ≤ k →
      ‖asppaA A r c α x₀ k‖ ^ 2 ≤
        σ ^ 2 * r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 /
          (c * (r - 1 - c) * ((1 + σ) ^ k - 1) ^ 2) := by
  obtain ⟨σ, hσ, hgrow⟩ := exists_pos_asppaPhi_succ_ge hA hμA hμ hr hc0 hcr hα1 x₀
  refine ⟨σ, hσ, fun k hk ↦ ?_⟩
  have hpow_gt : 1 < (1 + σ) ^ k := one_lt_pow₀ (by linarith) (by omega)
  have hpow_pos : 0 < (1 + σ) ^ k - 1 := sub_pos.mpr hpow_gt
  have hpow_le : (1 + σ) ^ k - 1 ≤ σ * asppaPhi A r c α x₀ k :=
    one_add_pow_sub_one_le_mul_asppaPhi hσ hgrow k
  have hpow_sq_le : ((1 + σ) ^ k - 1) ^ 2 ≤ σ ^ 2 * asppaPhi A r c α x₀ k ^ 2 := by
    have hsq := pow_le_pow_left₀ hpow_pos.le hpow_le 2
    linarith [show (σ * asppaPhi A r c α x₀ k) ^ 2 = σ ^ 2 * asppaPhi A r c α x₀ k ^ 2 by ring]
  have hrc : 0 < r - 1 - c := sub_pos.mpr hcr
  have hden1 : 0 < c * (r - 1 - c) := mul_pos hc0 hrc
  have hden : 0 < c * (r - 1 - c) * ((1 + σ) ^ k - 1) ^ 2 :=
    mul_pos hden1 (sq_pos_of_pos hpow_pos)
  have hbase := asppaPhi_sq_mul_norm_asppaA_sq_le hA hr hc0 hcr hα0 hα1 x₀ hxStar k
  rw [le_div_iff₀ hden1] at hbase
  rw [le_div_iff₀ hden]
  calc
    ‖asppaA A r c α x₀ k‖ ^ 2 * (c * (r - 1 - c) * ((1 + σ) ^ k - 1) ^ 2) =
        c * (r - 1 - c) * (((1 + σ) ^ k - 1) ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) := by ring
    _ ≤ c * (r - 1 - c) * (σ ^ 2 * asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_sq_le (sq_nonneg _)) hden1.le
    _ = σ ^ 2 * (asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ k‖ ^ 2 * (c * (r - 1 - c))) := by
        ring
    _ ≤ σ ^ 2 * (r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbase (sq_nonneg σ)
    _ = σ ^ 2 * r ^ 2 * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring

/-- Summability of $\sum_{k=0}^\infty \varphi_k^2 \|a_{k+1}\|^2$ when $A$ is maximally monotone and
$\mu$-strongly monotone ($\mu > 0$), $r > 1$, $0 < c < r - 1$, and $0 < \alpha < 1$. -/
theorem summable_asppaPhi_sq_mul_norm_asppaA_succ_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) :
    Summable (fun k ↦ asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) := by
  have hzero : (zeroSet A).Nonempty := zeroSet_nonempty_of_isSetStronglyMonotone hA hμA hμ
  have hsum := summable_sub_asppaPhi_mul_norm_asppaA_succ_sq hA hzero hr hc0 hcr hα0 hα1 x₀
  obtain ⟨σ, hσ, hgrow⟩ := exists_pos_asppaPhi_succ_ge hA hμA hμ hr hc0 hcr hα1 x₀
  refine (hsum.mul_left σ⁻¹).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hφk : 0 ≤ asppaPhi A r c α x₀ k := asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k
  have hstep : σ * asppaPhi A r c α x₀ k ≤
      asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k := by
    linarith [hgrow k]
  have hmul : σ * (asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) ≤
      (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
        asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 := by
    have h1 :=
      mul_le_mul_of_nonneg_right hstep (mul_nonneg hφk (sq_nonneg ‖asppaA A r c α x₀ (k + 1)‖))
    linarith [show σ * asppaPhi A r c α x₀ k *
        (asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) =
      σ * (asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) by ring,
      show (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
        (asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) =
      (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) *
        asppaPhi A r c α x₀ k * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 by ring]
  exact (le_inv_mul_iff₀ hσ).mpr hmul

/-- Convergence $\lim_{k \to \infty} \varphi_k^2 \|a_{k+1}\|^2 = 0$ when $A$ is maximally monotone
and $\mu$-strongly monotone ($\mu > 0$), $r > 1$, $0 < c < r - 1$, and $0 < \alpha < 1$. -/
theorem tendsto_asppaPhi_sq_mul_norm_asppaA_succ_sq_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) :
    Filter.Tendsto
      (fun k ↦ asppaPhi A r c α x₀ k ^ 2 * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2)
      Filter.atTop (nhds 0) :=
  (summable_asppaPhi_sq_mul_norm_asppaA_succ_sq hA hμA hμ hr hc0 hcr hα0 hα1 x₀).tendsto_atTop_zero

/-- Little-$o$ squared residual rate $\|a_{k+1}\|^2 = o(1 / \varphi_k^2)$ as $k \to \infty$ when
$A$ is maximally monotone and $\mu$-strongly monotone ($\mu > 0$), $r > 1$, $0 < c < r - 1$, and
$0 < \alpha < 1$. -/
theorem isLittleO_norm_asppaA_succ_sq_inv_asppaPhi_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα0 : 0 < α) (hα1 : α < 1)
    (x₀ : H) :
    (fun k ↦ ‖asppaA A r c α x₀ (k + 1)‖ ^ 2) =o[Filter.atTop]
      (fun k ↦ 1 / asppaPhi A r c α x₀ k ^ 2) := by
  rw [isLittleO_iff]
  intro ε hε
  have htend := tendsto_asppaPhi_sq_mul_norm_asppaA_succ_sq_zero hA hμA hμ hr hc0 hcr hα0 hα1 x₀
  filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hε)] with k hk hlt
  have hφ_pos : 0 < asppaPhi A r c α x₀ k := asppaPhi_pos_of_pos hA hr hc0 hcr hα1 x₀ hk
  have hφ_sq_pos : 0 < asppaPhi A r c α x₀ k ^ 2 := sq_pos_of_pos hφ_pos
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), mul_one_div,
    le_div_iff₀ hφ_sq_pos]
  linarith

end StrongMonotoneConvergence

/-! ### Regularized Gram Matrix Operator and Park–Ryu Resolvent Contraction -/

section GramRegOperator

variable {m n : ℕ}

/-- Linear map $x \mapsto \mu (M M^\top + I) x$ on Euclidean space $\mathbb{R}^m$ associated with
a matrix $M \in \mathbb{R}^{m \times n}$ and scalar $\mu \in \mathbb{R}$. -/
noncomputable def gramRegMap (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  μ • WithLp.toLp 2 ((M * M.transpose + 1).mulVec x.ofLp)

/-- Definitional unfolding of `gramRegMap`. -/
theorem gramRegMap_def (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    gramRegMap μ M x = μ • WithLp.toLp 2 ((M * M.transpose + 1).mulVec x.ofLp) := rfl

/-- Set-valued lift `ofFun (gramRegMap μ M)` of the regularized Gram matrix operator
$x \mapsto \mu (M M^\top + I) x$ on $\mathbb{R}^m$. -/
noncomputable def gramRegOp (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)) :=
  ofFun (gramRegMap μ M)

/-- Definitional unfolding of `gramRegOp`. -/
theorem gramRegOp_def (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    gramRegOp μ M = ofFun (gramRegMap μ M) := rfl

/-- Membership characterization for `gramRegOp`. -/
@[simp, grind =]
theorem mem_gramRegOp_iff {μ : ℝ} {M : Matrix (Fin m) (Fin n) ℝ}
    {x u : EuclideanSpace ℝ (Fin m)} :
    u ∈ gramRegOp μ M x ↔ u = gramRegMap μ M x := Iff.rfl

private noncomputable def gramRegCLM (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := gramRegMap μ M
      map_add' := fun x y ↦ by
        simp only [gramRegMap_def, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add, smul_add]
      map_smul' := fun c x ↦ by
        simp only [gramRegMap_def, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
          RingHom.id_apply, smul_comm μ c] }

private lemma inner_gramRegMap_eq (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪x, gramRegMap μ M x⟫_ℝ =
      μ * (∑ j : Fin n, (M.transpose.mulVec x.ofLp j) ^ 2 + ‖x‖ ^ 2) := by
  set y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((M * M.transpose + 1).mulVec x.ofLp)
  have hmap : gramRegMap μ M x = μ • y := rfl
  rw [hmap, real_inner_smul_right, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  congr 1
  have hsum :
      ∑ i : Fin m, ⟪x i, y i⟫_ℝ =
        ∑ i : Fin m, x i * (M.mulVec (M.transpose.mulVec x.ofLp) i) +
          ∑ i : Fin m, (x i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hyi : y i = M.mulVec (M.transpose.mulVec x.ofLp) i + x i := by
      change ((M * M.transpose + 1).mulVec x.ofLp) i = _
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec, Pi.add_apply]
    rw [hyi]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum]
  congr 1
  set w : Fin n → ℝ := M.transpose.mulVec x.ofLp
  calc
    ∑ i : Fin m, x i * (M.mulVec w i) =
        ∑ i : Fin m, ∑ j : Fin n, (M i j * x i) * w j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n, ∑ i : Fin m, (M.transpose j i * x i) * w j := by
      rw [Finset.sum_comm]
      rfl
    _ = ∑ j : Fin n, (w j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      change (∑ i : Fin m, M.transpose j i * x.ofLp i) * w j = (w j) ^ 2
      have hwj : ∑ i : Fin m, M.transpose j i * x.ofLp i = w j := rfl
      rw [hwj, sq]

private lemma mul_norm_sq_le_inner_gramRegMap {μ : ℝ} (hμ : 0 < μ)
    (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    μ * ‖x‖ ^ 2 ≤ ⟪x, gramRegMap μ M x⟫_ℝ := by
  rw [inner_gramRegMap_eq]
  have hsq : 0 ≤ ∑ j : Fin n, (M.transpose.mulVec x.ofLp j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- For $\mu > 0$ and any matrix $M \in \mathbb{R}^{m \times n}$, the regularized Gram matrix
operator `gramRegOp μ M` is maximally monotone on $\mathbb{R}^m$. -/
theorem isMaximalMonotone_gramRegOp {μ : ℝ} (hμ : 0 < μ) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsMaximalMonotone (gramRegOp μ M) := by
  rw [gramRegOp_def]
  exact isMaximalMonotone_ofFun_continuousLinearMap (S := gramRegCLM μ M) fun x ↦
    (mul_nonneg hμ.le (sq_nonneg ‖x‖)).trans (mul_norm_sq_le_inner_gramRegMap hμ M x)

/-- For $\mu > 0$ and any matrix $M \in \mathbb{R}^{m \times n}$, the regularized Gram matrix
operator `gramRegOp μ M` is $\mu$-strongly monotone on $\mathbb{R}^m$. -/
theorem isSetStronglyMonotone_gramRegOp {μ : ℝ} (hμ : 0 < μ) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsSetStronglyMonotone μ (gramRegOp μ M) := by
  rw [gramRegOp_def, isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]
  intro x y
  have hsub : gramRegMap μ M x - gramRegMap μ M y = gramRegMap μ M (x - y) :=
    ((gramRegCLM μ M).map_sub x y).symm
  rw [hsub, real_inner_comm]
  exact mul_norm_sq_le_inner_gramRegMap hμ M (x - y)

/-- For $\mu > 0$ and any matrix $M \in \mathbb{R}^{m \times n}$, the zero set of `gramRegOp μ M`
is the singleton $\{0\}$. -/
theorem zeroSet_gramRegOp {μ : ℝ} (hμ : 0 < μ) (M : Matrix (Fin m) (Fin n) ℝ) :
    zeroSet (gramRegOp μ M) = {0} := by
  ext x
  rw [gramRegOp_def, zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hle := mul_norm_sq_le_inner_gramRegMap hμ M x
    rw [hx, inner_zero_right] at hle
    have hsq0 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hμ
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  · subst hx
    exact (gramRegCLM μ M).map_zero

end GramRegOperator

section ContractionOpDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Over-relaxed resolvent contraction operator
$T(x) = \bigl(1 + \frac{1}{1 + 2\mu}\bigr) J_A(x) - \frac{1}{1 + 2\mu} x$ associated with a
$\mu$-strongly monotone operator $A$. -/
noncomputable def stronglyMonotoneContractionOp (A : H → Set H) (μ : ℝ) (x : H) : H :=
  (1 + 1 / (1 + 2 * μ)) • resolvent A 1 x - (1 / (1 + 2 * μ)) • x

/-- Definitional unfolding of `stronglyMonotoneContractionOp`. -/
theorem stronglyMonotoneContractionOp_def (A : H → Set H) (μ : ℝ) (x : H) :
    stronglyMonotoneContractionOp A μ x =
      (1 + 1 / (1 + 2 * μ)) • resolvent A 1 x - (1 / (1 + 2 * μ)) • x := rfl

end ContractionOpDef

section ContractionOpProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a maximally monotone and $\mu$-strongly monotone operator $A$ ($\mu > 0$) on a real Hilbert
space, `stronglyMonotoneContractionOp A μ` is $\frac{1}{1 + 2\mu}$-Lipschitz. -/
theorem lipschitzWith_stronglyMonotoneContractionOp {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) :
    LipschitzWith ⟨1 / (1 + 2 * μ), by positivity⟩ (stronglyMonotoneContractionOp A μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [dist_eq_norm]
  change ‖stronglyMonotoneContractionOp A μ x - stronglyMonotoneContractionOp A μ y‖ ≤
    (1 / (1 + 2 * μ)) * ‖x - y‖
  have h12 : 0 < 1 + 2 * μ := by linarith
  have hcoc : (1 + μ) * ‖resolvent A 1 x - resolvent A 1 y‖ ^ 2 ≤
      ⟪resolvent A 1 x - resolvent A 1 y, x - y⟫_ℝ := by
    simpa using (hA.isSetStronglyMonotone_iff_isCocoercive_resolvent zero_lt_one).mp hμA x y
  set dJ : H := resolvent A 1 x - resolvent A 1 y
  set dx : H := x - y
  have hvec : stronglyMonotoneContractionOp A μ x - stronglyMonotoneContractionOp A μ y =
      (1 / (1 + 2 * μ)) • ((2 * (1 + μ)) • dJ - dx) := by
    dsimp only [dJ, dx]
    rw [stronglyMonotoneContractionOp_def, stronglyMonotoneContractionOp_def, smul_sub, smul_smul]
    have hsc : (1 / (1 + 2 * μ)) * (2 * (1 + μ)) = 1 + 1 / (1 + 2 * μ) := by
      have hne : 1 + 2 * μ ≠ 0 := h12.ne'
      field_simp
      ring
    rw [hsc, smul_sub, smul_sub]
    abel
  have hsq_le : ‖(2 * (1 + μ)) • dJ - dx‖ ^ 2 ≤ ‖dx‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_smul_left]
    have hid : (2 * (1 + μ)) ^ 2 * ‖dJ‖ ^ 2 - 2 * (2 * (1 + μ) * ⟪dJ, dx⟫_ℝ) + ‖dx‖ ^ 2 =
        4 * (1 + μ) * ((1 + μ) * ‖dJ‖ ^ 2 - ⟪dJ, dx⟫_ℝ) + ‖dx‖ ^ 2 := by ring
    rw [hid]
    have hneg : 4 * (1 + μ) * ((1 + μ) * ‖dJ‖ ^ 2 - ⟪dJ, dx⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hnorm_le : ‖(2 * (1 + μ)) • dJ - dx‖ ≤ ‖dx‖ := by
    nlinarith [norm_nonneg ((2 * (1 + μ)) • dJ - dx), norm_nonneg dx]
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)

/-- For a maximally monotone and $\mu$-strongly monotone operator $A$ ($\mu > 0$) on a real Hilbert
space, `stronglyMonotoneContractionOp A μ` is a Banach contraction with modulus
$\frac{1}{1 + 2\mu} < 1$. -/
theorem contractingWith_stronglyMonotoneContractionOp {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) :
    ContractingWith ⟨1 / (1 + 2 * μ), by positivity⟩ (stronglyMonotoneContractionOp A μ) := by
  have hlt : 1 / (1 + 2 * μ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨by exact_mod_cast hlt, lipschitzWith_stronglyMonotoneContractionOp hA hμA hμ⟩

/-- For any maximally monotone operator $A$ on a real Hilbert space and $\mu > 0$, the fixed-point
set of `stronglyMonotoneContractionOp A μ` coincides with `zeroSet A`. -/
theorem fixedPoints_stronglyMonotoneContractionOp {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ : ℝ} (hμ : 0 < μ) :
    Function.fixedPoints (stronglyMonotoneContractionOp A μ) = zeroSet A := by
  ext x
  change stronglyMonotoneContractionOp A μ x = x ↔ x ∈ zeroSet A
  rw [stronglyMonotoneContractionOp_def, ← hA.isFixedPt_resolvent_iff zero_lt_one]
  have hcoef : 1 + 1 / (1 + 2 * μ) ≠ 0 := by positivity
  constructor
  · intro h
    have hsmul : (1 + 1 / (1 + 2 * μ)) • (resolvent A 1 x - x) = 0 := by
      rw [smul_sub, add_smul (1 : ℝ) (1 / (1 + 2 * μ)) x, one_smul]
      calc
        (1 + 1 / (1 + 2 * μ)) • resolvent A 1 x - (x + (1 / (1 + 2 * μ)) • x) =
            ((1 + 1 / (1 + 2 * μ)) • resolvent A 1 x - (1 / (1 + 2 * μ)) • x) - x := by abel
        _ = x - x := by rw [h]
        _ = 0 := sub_self x
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hcoef)
  · intro h
    rw [h, add_smul, one_smul, add_sub_cancel_right]

end ContractionOpProps

/-! ### LASSO Primal-Dual Fenchel Saddle Equivalence -/

section LassoSaddle

variable {m n : ℕ}

/-- Primal LASSO objective $\frac{1}{2} \|M u - b\|_2^2 + \lambda \|u\|_1$ for
$M \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, $\lambda \in \mathbb{R}$, and
$u \in \mathbb{R}^n$. -/
noncomputable def lassoObj (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ‖WithLp.toLp 2 (M.mulVec u.ofLp) - b‖ ^ 2 + lam * ∑ i : Fin n, |u i|

/-- Definitional unfolding of `lassoObj`. -/
theorem lassoObj_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    lassoObj M b lam u =
      1 / 2 * ‖WithLp.toLp 2 (M.mulVec u.ofLp) - b‖ ^ 2 + lam * ∑ i : Fin n, |u i| := rfl

/-- Primal-dual Fenchel saddle objective
$\lambda \|u\|_1 + \langle M u, v \rangle - \frac{1}{2} \|v\|_2^2 - \langle b, v \rangle$ for the
LASSO problem. -/
noncomputable def lassoSaddleObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  lam * ∑ i : Fin n, |u i| + ⟪WithLp.toLp 2 (M.mulVec u.ofLp), v⟫_ℝ -
    1 / 2 * ‖v‖ ^ 2 - ⟪b, v⟫_ℝ

/-- Definitional unfolding of `lassoSaddleObj`. -/
theorem lassoSaddleObj_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    lassoSaddleObj M b lam u v =
      lam * ∑ i : Fin n, |u i| + ⟪WithLp.toLp 2 (M.mulVec u.ofLp), v⟫_ℝ -
        1 / 2 * ‖v‖ ^ 2 - ⟪b, v⟫_ℝ := rfl

private lemma lassoSaddleObj_eq_lassoObj_sub_half_norm_sq (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    lassoSaddleObj M b lam u v =
      lassoObj M b lam u - 1 / 2 * ‖(WithLp.toLp 2 (M.mulVec u.ofLp) - b) - v‖ ^ 2 := by
  rw [lassoSaddleObj_def, lassoObj_def]
  set r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (M.mulVec u.ofLp) - b
  have hinner : ⟪WithLp.toLp 2 (M.mulVec u.ofLp), v⟫_ℝ - ⟪b, v⟫_ℝ = ⟪r, v⟫_ℝ :=
    (inner_sub_left _ b v).symm
  have hsq := norm_sub_sq_real r v
  linarith

/-- Pointwise Fenchel inequality bounding `lassoSaddleObj M b lam u v` above by
`lassoObj M b lam u` for every dual vector $v \in \mathbb{R}^m$. -/
theorem lassoSaddleObj_le_lassoObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    lassoSaddleObj M b lam u v ≤ lassoObj M b lam u := by
  rw [lassoSaddleObj_eq_lassoObj_sub_half_norm_sq]
  linarith [sq_nonneg ‖(WithLp.toLp 2 (M.mulVec u.ofLp) - b) - v‖]

/-- Upper boundedness of the dual range `Set.range (lassoSaddleObj M b lam u)` on $\mathbb{R}^m$. -/
theorem bddAbove_range_lassoSaddleObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range (lassoSaddleObj M b lam u)) := by
  refine ⟨lassoObj M b lam u, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact lassoSaddleObj_le_lassoObj M b lam u v

/-- Attainment of the dual supremum of `lassoSaddleObj M b lam u` at the primal residual
$v = M u - b$. -/
theorem lassoSaddleObj_eq_lassoObj_at_residual (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    lassoSaddleObj M b lam u (WithLp.toLp 2 (M.mulVec u.ofLp) - b) = lassoObj M b lam u := by
  rw [lassoSaddleObj_eq_lassoObj_sub_half_norm_sq, sub_self, norm_zero]
  ring

/-- Exact Fenchel conjugate supremum identity
$\sup_{v \in \mathbb{R}^m} \bigl(\lambda \|u\|_1 + \langle M u, v \rangle - \frac{1}{2} \|v\|_2^2
- \langle b, v \rangle\bigr) = \frac{1}{2} \|M u - b\|_2^2 + \lambda \|u\|_1$. -/
theorem csSup_range_lassoSaddleObj_eq_lassoObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    sSup (Set.range (lassoSaddleObj M b lam u)) = lassoObj M b lam u := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    exact lassoSaddleObj_le_lassoObj M b lam u v
  · rw [← lassoSaddleObj_eq_lassoObj_at_residual M b lam u]
    exact le_csSup (bddAbove_range_lassoSaddleObj M b lam u) (Set.mem_range_self _)

end LassoSaddle

/-! ### Non-Degenerate Infinite-Dimensional and Matrix Joint Inhabitation Witnesses -/

section Witnesses

private lemma asppaA_one_ne_zero_of_notMem_zeroSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {r : ℝ} (hr : r ≠ 0) (c α : ℝ) {x₀ : H} (hx₀ : x₀ ∉ zeroSet A) :
    asppaA A r c α x₀ 1 ≠ 0 := by
  intro ha1
  have h0 : asppaHalted A r c α x₀ 0 = false := asppaHalted_zero A r c α x₀
  have htilde : asppaTildeX A r c α x₀ 0 = x₀ := by
    rw [asppaTildeX_def, asppaPhi_zero, asppaX_zero, asppaZ_zero, zero_add, zero_div,
      div_self hr, zero_smul, one_smul, zero_add]
  have hx1 : asppaX A r c α x₀ 1 = resolvent A 1 x₀ := by
    rw [asppaX_succ_of_halted_eq_false h0, htilde]
  have ha_eq : asppaA A r c α x₀ 1 = x₀ - resolvent A 1 x₀ := by
    rw [asppaA_succ_of_halted_eq_false h0, htilde, hx1]
  rw [ha1] at ha_eq
  have hfix : resolvent A 1 x₀ = x₀ := (sub_eq_zero.mp ha_eq.symm).symm
  exact hx₀ ((hA.isFixedPt_resolvent_iff zero_lt_one).mp hfix)

private lemma not_finiteDimensional_l2_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
    refine ⟨fun n ↦ ?_, fun {i j} hij ↦ ?_⟩
    · simp [lp.norm_single]
    · dsimp only
      rw [lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hij]
      simp
  have : Finite ℕ := horth.linearIndependent.finite
  exact not_finite ℕ

private lemma norm_l2Diag_coord_le (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ‖(1 + 1 / ((n : ℝ) + 1)) * u n‖ ≤ ‖((2 : ℝ) • u) n‖ := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd_pos : 0 ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
  have hd_le : 1 + 1 / ((n : ℝ) + 1) ≤ 2 := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_pos, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)

private noncomputable def l2DiagCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun n ↦ (1 + 1 / ((n : ℝ) + 1)) * u n, ((2 : ℝ) • u).2.mono' (norm_l2Diag_coord_le u)⟩
      map_add' := fun u v ↦ by
        ext n
        change (1 + 1 / ((n : ℝ) + 1)) * (u n + v n) =
          (1 + 1 / ((n : ℝ) + 1)) * u n + (1 + 1 / ((n : ℝ) + 1)) * v n
        ring
      map_smul' := fun c u ↦ by
        ext n
        change (1 + 1 / ((n : ℝ) + 1)) * (c * u n) = c * ((1 + 1 / ((n : ℝ) + 1)) * u n)
        ring }
    2
    (fun u ↦ by
      calc
        ‖(⟨fun n ↦ (1 + 1 / ((n : ℝ) + 1)) * u n, _⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤
            ‖(2 : ℝ) • u‖ := lp.norm_mono (by norm_num) (norm_l2Diag_coord_le u)
        _ = 2 * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)])

/-- Infinite-dimensional joint inhabitation witness on $\ell^2(\mathbb{N})$: there exist a
non-scalar bounded linear diagonal operator $B : \ell^2(\mathbb{N}) \to_L \ell^2(\mathbb{N})$
given coordinatewise by $(B u)_n = (1 + \frac{1}{n + 1}) u_n$ and an initial point
$x_0 \in \ell^2(\mathbb{N})$ such that $\ell^2(\mathbb{N})$ is infinite-dimensional, `ofFun B` is
maximally monotone and $1$-strongly monotone with nonempty zero set, $x_0 \notin
\mathrm{zero}(\mathrm{ofFun}(B))$, and the first ASPPA residual at $(r, c, \alpha) =
(3, 1, \frac{1}{2})$ satisfies $a_1 \ne 0$. -/
theorem exists_infiniteDimensional_stronglyMonotone_asppa_witness :
    ∃ (B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ), (B u) n = (1 + 1 / ((n : ℝ) + 1)) * u n) ∧
      (¬ ∃ s : ℝ, ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, B u = s • u) ∧
      IsMaximalMonotone (ofFun B) ∧
      IsSetStronglyMonotone 1 (ofFun B) ∧
      (zeroSet (ofFun B)).Nonempty ∧
      x₀ ∉ zeroSet (ofFun B) ∧
      asppaA (ofFun B) 3 1 (1 / 2) x₀ 1 ≠ 0 := by
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ) + lp.single 2 1 (1 : ℝ)
  have hcoord : ∀ (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ),
      (l2DiagCLM u) n = (1 + 1 / ((n : ℝ) + 1)) * u n := fun _ _ ↦ rfl
  have hinner_ge : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2, ‖w‖ ^ 2 ≤ ⟪w, l2DiagCLM w⟫_ℝ := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine (lp.summable_inner w w).tsum_le_tsum (fun n ↦ ?_) (lp.summable_inner w (l2DiagCLM w))
    rw [hcoord w n]
    simp only [RCLike.inner_apply, conj_trivial]
    have hpos : 0 ≤ 1 / ((n : ℝ) + 1) * (w n) ^ 2 := by positivity
    linarith [show (1 + 1 / ((n : ℝ) + 1)) * w n * w n =
      w n * w n + 1 / ((n : ℝ) + 1) * (w n) ^ 2 by ring]
  have hmax : IsMaximalMonotone (ofFun l2DiagCLM) :=
    isMaximalMonotone_ofFun_continuousLinearMap fun w ↦ (sq_nonneg ‖w‖).trans (hinner_ge w)
  have hstrong : IsSetStronglyMonotone 1 (ofFun l2DiagCLM) := by
    rw [isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]
    intro x y
    rw [← map_sub, one_mul, real_inner_comm]
    exact hinner_ge (x - y)
  have hnonscalar : ¬ ∃ s : ℝ, ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, l2DiagCLM u = s • u := by
    rintro ⟨s, hs⟩
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) (hs (lp.single 2 0 (1 : ℝ)))
    have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 1) (hs (lp.single 2 1 (1 : ℝ)))
    simp only [hcoord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single,
      Pi.single_eq_same] at h0 h1
    norm_num at h0 h1
    linarith
  have hx₀_notMem : x₀ ∉ zeroSet (ofFun l2DiagCLM) := by
    rw [zeroSet_ofFun, Set.mem_ofPred_eq]
    intro hx₀_zero
    have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hx₀_zero
    simp only [hcoord, x₀, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1), lp.coeFn_zero, Pi.zero_apply] at h0
    norm_num at h0
  refine ⟨l2DiagCLM, x₀, not_finiteDimensional_l2_nat, hcoord, hnonscalar, hmax, hstrong,
    zeroSet_nonempty_of_isSetStronglyMonotone hmax hstrong zero_lt_one, hx₀_notMem,
    asppaA_one_ne_zero_of_notMem_zeroSet hmax (by norm_num) 1 (1 / 2) hx₀_notMem⟩

/-- Concrete $4 \times 2$ matrix inhabitation witness on $\mathbb{R}^4$: there exist a matrix
$M \in \mathbb{R}^{4 \times 2}$ with non-diagonal Gram term $M M^\top$ and an initial point
$x_0 \in \mathbb{R}^4$ such that `gramRegOp 1 M` is maximally monotone and $1$-strongly monotone
with unique zero $0$, its over-relaxed resolvent `stronglyMonotoneContractionOp (gramRegOp 1 M) 1`
is a contraction with modulus $\frac{1}{3}$, $x_0 \notin \mathrm{zero}(\mathrm{gramRegOp}(1, M))$,
and the first ASPPA residual at $(r, c, \alpha) = (3, 1, \frac{1}{2})$ satisfies $a_1 \ne 0$. -/
theorem exists_gramRegOp_fin4_fin2_witness :
    ∃ (M : Matrix (Fin 4) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 4)),
      (M * M.transpose) 0 1 ≠ 0 ∧
      IsMaximalMonotone (gramRegOp 1 M) ∧
      IsSetStronglyMonotone 1 (gramRegOp 1 M) ∧
      zeroSet (gramRegOp 1 M) = {0} ∧
      ContractingWith ⟨1 / (1 + 2 * (1 : ℝ)), by positivity⟩
        (stronglyMonotoneContractionOp (gramRegOp 1 M) 1) ∧
      x₀ ∉ zeroSet (gramRegOp 1 M) ∧
      asppaA (gramRegOp 1 M) 3 1 (1 / 2) x₀ 1 ≠ 0 := by
  let M : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hM_nondiag : (M * M.transpose) 0 1 ≠ 0 := by
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one]
    norm_num
  have hmax : IsMaximalMonotone (gramRegOp 1 M) := isMaximalMonotone_gramRegOp zero_lt_one M
  have hstrong : IsSetStronglyMonotone 1 (gramRegOp 1 M) :=
    isSetStronglyMonotone_gramRegOp zero_lt_one M
  have hzero : zeroSet (gramRegOp 1 M) = {0} := zeroSet_gramRegOp zero_lt_one M
  have hx₀_notMem : x₀ ∉ zeroSet (gramRegOp 1 M) := by
    rw [hzero, Set.mem_singleton_iff]
    intro hx0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hx0
    simp [x₀] at h0
  exact ⟨M, x₀, hM_nondiag, hmax, hstrong, hzero,
    contractingWith_stronglyMonotoneContractionOp hmax hstrong zero_lt_one, hx₀_notMem,
    asppaA_one_ne_zero_of_notMem_zeroSet hmax (by norm_num) 1 (1 / 2) hx₀_notMem⟩

end Witnesses

end Papers.arxiv_2610_02963
