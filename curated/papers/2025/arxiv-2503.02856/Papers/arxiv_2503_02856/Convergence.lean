module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis P. Lara, "An Extended
   Picard Method to solve non-linear systems of ODE with applications", arXiv:2503.02856 (v1),
   https://arxiv.org/abs/2503.02856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02856.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Extended Picard Method: Uniform Convergence and Segmentary Integration

This module proves the inductive difference bounds, uniform convergence of the Extended Picard
iterates and their derivatives, existence and uniqueness of the limiting ODE solution, and
continuity and uniform convergence of the segmentary integration scheme from Section 2 of
`arXiv:2503.02856v1`.

## Main declarations

- `Papers.arxiv_2503_02856.M_const`: Uniform operator norm bound $e^{2 \max(|a|, |b|) \|A\|}$.
- `Papers.arxiv_2503_02856.norm_extendedPicardIter_one_sub_zero_le`: First-step difference bound
  (Equations (9)–(10)).
- `Papers.arxiv_2503_02856.norm_extendedPicardIter_succ_sub_le`: Inductive $k$-th difference
  bound with sharp Lipschitz exponent $K^k$ for $k + 1$ (Equations (11)–(14)).
- `Papers.arxiv_2503_02856.extendedPicardLimit`,
  `Papers.arxiv_2503_02856.tendstoUniformlyOn_extendedPicardIter`,
  `Papers.arxiv_2503_02856.continuousOn_extendedPicardLimit`: Uniform convergence of iterates to
  a continuous limit on $[a, b]$.
- `Papers.arxiv_2503_02856.extendedPicardDerivIter`,
  `Papers.arxiv_2503_02856.extendedPicardDerivIter_succ_sub`,
  `Papers.arxiv_2503_02856.norm_deriv_extendedPicardIter_diff_le`,
  `Papers.arxiv_2503_02856.tendstoUniformlyOn_deriv_extendedPicardIter`: Uniform convergence of
  the derivative sequence (Equations (16)–(17)).
- `Papers.arxiv_2503_02856.extendedPicardLimit_integral_eq`,
  `Papers.arxiv_2503_02856.hasDerivWithinAt_extendedPicardLimit`,
  `Papers.arxiv_2503_02856.eq_extendedPicardLimit_of_hasDerivWithinAt`: Integral equation,
  ODE solution property, and uniqueness on $[a, b]$ (Equations (18)–(20)).
- `Papers.arxiv_2503_02856.homogPropagator`, `Papers.arxiv_2503_02856.segmentaryNodeVal`,
  `Papers.arxiv_2503_02856.segmentaryPicardApprox`,
  `Papers.arxiv_2503_02856.continuousOn_segmentaryPicardApprox`,
  `Papers.arxiv_2503_02856.tendstoUniformlyOn_segmentaryPicardApprox`: Segmentary integration
  continuity across all nodes and uniform convergence on partitioned intervals (Section 2.2).

## Source correspondence

- Equations (9)–(20), `PICARD_N.tex` (lines 113–192).
- Section 2.2 (Segmentary integration), `PICARD_N.tex`
  (lines 194–203).

## Formalization Notes

- Equations (9) and (11) print $e^{(s-x)A}$ inside the integral instead of $e^{(x-s)A}$; the
  uniform norm bound $M = e^{2c\|A\|}$ holds identically for both.
- Equations (13) and (14) print $K^2$ and $K^k$ instead of the sharp exponents $K$ and $K^{k-1}$
  (for paper index $k \ge 1$); the printed factor $K^k$ fails for $0 \le K < 1$.
- Equation (17) prints $K^{k+1}$ in both terms instead of $K^k$ (for paper index $k \ge 1$,
  corresponding to `K ^ (k + 1)` for `k : ℕ` indexing `y'_{k+2} - y'_{k+1}`) and omits the
  factor $1 / (k + 1)$ from integrating $(s - a)^k$.
-/

public section

namespace Papers.arxiv_2503_02856

open MeasureTheory intervalIntegral Filter

/-- Uniform matrix exponential bound $M = e^{2 \max(|a|, |b|) \|A\|}$ used in Section 2.1 of
`arXiv:2503.02856v1`. -/
noncomputable def M_const {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a b : ℝ) : ℝ :=
  Real.exp (2 * max |a| |b| * ‖matCLM A‖)

/-- Unfolding lemma for `M_const`. -/
theorem M_const_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a b : ℝ) :
    M_const A a b = Real.exp (2 * max |a| |b| * ‖matCLM A‖) := by
  rfl

/-- Positivity of `M_const A a b`. -/
theorem M_const_pos {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a b : ℝ) :
    0 < M_const A a b := by
  rw [M_const_def]
  exact Real.exp_pos _

/-- Nonnegativity of `M_const A a b`. -/
theorem M_const_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (a b : ℝ) :
    0 ≤ M_const A a b :=
  (M_const_pos A a b).le

private theorem norm_matExp_sub_le_M {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {a b s x : ℝ}
    (hs : s ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ‖matExp A (x - s)‖ ≤ M_const A a b := by
  rw [M_const_def]
  exact norm_matExp_sub_le A hs hx

private theorem integral_sub_left_pow (a x : ℝ) (k : ℕ) :
    (∫ s in a..x, (s - a) ^ k) = (x - a) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ k) a, sub_self, integral_pow]
  simp

private theorem intervalIntegrable_duhamel_diff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG : Continuous (Function.uncurry G)) (a : ℝ) {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₁ : Continuous y₁) (hy₂ : Continuous y₂) (x : ℝ) :
    IntervalIntegrable (fun s ↦ matExp A (x - s) (G s (y₁ s) - G s (y₂ s))) volume a x := by
  have h1 : Continuous (fun s ↦ matExp A (x - s)) :=
    (continuous_matExp A).comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun s ↦ G s (y₁ s) - G s (y₂ s)) :=
    (hG.comp (continuous_id.prodMk hy₁)).sub (hG.comp (continuous_id.prodMk hy₂))
  exact (h1.clm_apply h2).intervalIntegrable a x

private theorem intervalIntegrable_duhamel_iter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG : Continuous (Function.uncurry G)) (a : ℝ) {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₀ : Continuous y₀) (k : ℕ) (x : ℝ) :
    IntervalIntegrable (fun s ↦ matExp A (x - s) (G s (extendedPicardIter A G a y₀ k s)))
      volume a x := by
  have h1 : Continuous (fun s ↦ matExp A (x - s)) :=
    (continuous_matExp A).comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun s ↦ G s (extendedPicardIter A G a y₀ k s)) :=
    hG.comp (continuous_id.prodMk (continuous_extendedPicardIter A hG a hy₀ k))
  exact (h1.clm_apply h2).intervalIntegrable a x

private theorem extendedPicardIter_succ_sub {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG : Continuous (Function.uncurry G)) (a : ℝ) {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₀ : Continuous y₀) (k : ℕ) (x : ℝ) :
    extendedPicardIter A G a y₀ (k + 2) x - extendedPicardIter A G a y₀ (k + 1) x =
      ∫ s in a..x, matExp A (x - s)
        (G s (extendedPicardIter A G a y₀ (k + 1) s) -
          G s (extendedPicardIter A G a y₀ k s)) := by
  have h1 : extendedPicardIter A G a y₀ (k + 2) x =
      y₀ x + ∫ s in a..x, matExp A (x - s) (G s (extendedPicardIter A G a y₀ (k + 1) s)) := by
    rw [extendedPicardIter_succ, extendedPicardStep_def]
  have h2 : extendedPicardIter A G a y₀ (k + 1) x =
      y₀ x + ∫ s in a..x, matExp A (x - s) (G s (extendedPicardIter A G a y₀ k s)) := by
    rw [extendedPicardIter_succ, extendedPicardStep_def]
  rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_duhamel_iter A hG a hy₀ (k + 1) x)
    (intervalIntegrable_duhamel_iter A hG a hy₀ k x)]
  exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm

/-- Equations (9)–(10) of `arXiv:2503.02856v1`: for $x \in [a, b]$, if $\|\mathbf{G}(s,
\mathbf{y}_0(s))\| \le H$ on $[a, b]$, then $\|\mathbf{y}_1(x) - \mathbf{y}_0(x)\| \le M H
(x - a)$ where $M = e^{2 \max(|a|, |b|) \|A\|}$. -/
theorem norm_extendedPicardIter_one_sub_zero_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    ‖extendedPicardIter A G a y₀ 1 x - extendedPicardIter A G a y₀ 0 x‖ ≤
      M_const A a b * H * (x - a) := by
  rw [extendedPicardIter_succ, extendedPicardIter_zero, extendedPicardStep_def, add_sub_cancel_left]
  have h_int : IntervalIntegrable (fun s ↦ ‖matExp A (x - s) (G s (y₀ s))‖) volume a x := by
    simpa only [extendedPicardIter_zero] using
      (intervalIntegrable_duhamel_iter A hG_cont a hy₀_cont 0 x).norm
  have h_le : ‖∫ s in a..x, matExp A (x - s) (G s (y₀ s))‖ ≤
      ∫ s in a..x, ‖matExp A (x - s) (G s (y₀ s))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hx.1
  have h_mono : (∫ s in a..x, ‖matExp A (x - s) (G s (y₀ s))‖) ≤
      ∫ _ in a..x, M_const A a b * H := by
    refine intervalIntegral.integral_mono_on hx.1 h_int intervalIntegrable_const fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans hx.2⟩
    calc ‖matExp A (x - s) (G s (y₀ s))‖
      _ ≤ ‖matExp A (x - s)‖ * ‖G s (y₀ s)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖matExp A (x - s)‖ * H :=
        mul_le_mul_of_nonneg_left (hH s hs_mem) (norm_nonneg _)
      _ ≤ M_const A a b * H :=
        mul_le_mul_of_nonneg_right (norm_matExp_sub_le_M A hs_mem hx) hH_nonneg
  have h_const : (∫ _ in a..x, M_const A a b * H) = M_const A a b * H * (x - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact h_le.trans (h_mono.trans_eq h_const)

/-- Equations (11)–(14) of `arXiv:2503.02856v1` (with sharp Lipschitz exponent $K^k$ for
$\mathbf{y}_{k+1} - \mathbf{y}_k$): for all $k \in \mathbb{N}$ and $x \in [a, b]$,
$\|\mathbf{y}_{k+1}(x) - \mathbf{y}_k(x)\| \le H M^{k+1} K^k (x - a)^{k+1} / (k+1)!$. -/
theorem norm_extendedPicardIter_succ_sub_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖extendedPicardIter A G a y₀ (k + 1) x - extendedPicardIter A G a y₀ k x‖ ≤
      H * (M_const A a b) ^ (k + 1) * K ^ k * (x - a) ^ (k + 1) /
        ((k + 1).factorial : ℝ) := by
  induction k generalizing x with
  | zero =>
    simpa [Nat.factorial_one, mul_comm, mul_assoc, mul_left_comm] using
      norm_extendedPicardIter_one_sub_zero_le A hG_cont hy₀_cont hH_nonneg hH hx
  | succ k ih =>
    rw [extendedPicardIter_succ_sub A hG_cont a hy₀_cont k x]
    set C : ℝ := H * (M_const A a b) ^ (k + 2) * K ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hM := M_const_nonneg A a b
    have h_bound : ∀ᵐ s ∂volume, s ∈ Set.Ioc a x →
        ‖matExp A (x - s) (G s (extendedPicardIter A G a y₀ (k + 1) s) -
          G s (extendedPicardIter A G a y₀ k s))‖ ≤ C * (s - a) ^ (k + 1) := by
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans hx.2⟩
      have h_op := norm_matExp_sub_le_M A hs_mem hx
      have h_G := hLip s hs_mem (extendedPicardIter A G a y₀ (k + 1) s)
        (extendedPicardIter A G a y₀ k s)
      have h_ih := ih hs_mem
      calc ‖matExp A (x - s) (G s (extendedPicardIter A G a y₀ (k + 1) s) -
              G s (extendedPicardIter A G a y₀ k s))‖
        _ ≤ ‖matExp A (x - s)‖ * ‖G s (extendedPicardIter A G a y₀ (k + 1) s) -
              G s (extendedPicardIter A G a y₀ k s)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_const A a b * (K * ‖extendedPicardIter A G a y₀ (k + 1) s -
              extendedPicardIter A G a y₀ k s‖) := mul_le_mul h_op h_G (norm_nonneg _) hM
        _ ≤ M_const A a b * (K * (H * (M_const A a b) ^ (k + 1) * K ^ k *
              (s - a) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by gcongr
        _ = C * (s - a) ^ (k + 1) := by
          dsimp [C]
          ring
    have hg_int : IntervalIntegrable (fun s : ℝ ↦ C * (s - a) ^ (k + 1)) volume a x :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow (k + 1))).intervalIntegrable
        a x
    have h_int_le := intervalIntegral.norm_integral_le_of_norm_le hx.1 h_bound hg_int
    have h_eval : (∫ s in a..x, C * (s - a) ^ (k + 1)) =
        H * (M_const A a b) ^ (k + 2) * K ^ (k + 1) * (x - a) ^ (k + 2) /
          ((k + 2).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_sub_left_pow, Nat.factorial_succ,
        Nat.cast_mul]
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp [C]
      field_simp
    exact h_int_le.trans_eq h_eval

/-- Equation (14) of `arXiv:2503.02856v1`: uniform endpoint bound over $[a, b]$. -/
theorem norm_extendedPicardIter_succ_sub_le_endpoint {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖extendedPicardIter A G a y₀ (k + 1) x - extendedPicardIter A G a y₀ k x‖ ≤
      H * (M_const A a b) ^ (k + 1) * K ^ k * (b - a) ^ (k + 1) /
        ((k + 1).factorial : ℝ) := by
  have h1 := norm_extendedPicardIter_succ_sub_le A hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip k hx
  have hpow : (x - a) ^ (k + 1) ≤ (b - a) ^ (k + 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 a) (k + 1)
  have hM := M_const_nonneg A a b
  exact h1.trans (by gcongr)

private theorem summable_extendedPicard_bound (M H K d : ℝ) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hd : 0 ≤ d) :
    Summable (fun k : ℕ ↦ H * M ^ (k + 1) * K ^ k * d ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  have h_eq : (fun k : ℕ ↦ H * M ^ (k + 1) * K ^ k * d ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      fun k : ℕ ↦ (H * M * d) * ((M * K * d) ^ k / ((k + 1).factorial : ℝ)) := by
    ext k
    ring
  rw [h_eq]
  refine Summable.mul_left _ ?_
  have hr : 0 ≤ M * K * d := mul_nonneg (mul_nonneg hM hK) hd
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial (M * K * d))
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  exact div_le_div_of_nonneg_left (pow_nonneg hr k) (by positivity) hfac

/-- Equation (14) of `arXiv:2503.02856v1`: the uniform upper bound on successive iterate
differences tends to $0$ as $k \to \infty$. -/
theorem tendsto_extendedPicardIter_succ_sub_bound {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {a b H K : ℝ} (hab : a ≤ b) (hK_nonneg : 0 ≤ K) :
    Tendsto (fun k : ℕ ↦ H * (M_const A a b) ^ (k + 1) * K ^ k * (b - a) ^ (k + 1) /
      ((k + 1).factorial : ℝ)) atTop (nhds 0) :=
  (summable_extendedPicard_bound (M_const A a b) H K (b - a) (M_const_nonneg A a b)
    hK_nonneg (sub_nonneg.mpr hab)).tendsto_atTop_zero

/-- Uniform limit function $\mathbf{y}(x) = \mathbf{y}_0(x) + \sum_{k=0}^\infty
(\mathbf{y}_{k+1}(x) - \mathbf{y}_k(x))$ of the Extended Picard iterates. -/
noncomputable def extendedPicardLimit {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  y₀ x + ∑' k : ℕ, (extendedPicardIter A G a y₀ (k + 1) x - extendedPicardIter A G a y₀ k x)

/-- Unfolding lemma for `extendedPicardLimit`. -/
theorem extendedPicardLimit_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : ℝ) :
    extendedPicardLimit A G a y₀ x =
      y₀ x + ∑' k : ℕ,
        (extendedPicardIter A G a y₀ (k + 1) x - extendedPicardIter A G a y₀ k x) := by
  rfl

/-- At the initial point $x = a$, `extendedPicardLimit A G a y₀ a = y₀ a`. -/
@[simp]
theorem extendedPicardLimit_at_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) :
    extendedPicardLimit A G a y₀ a = y₀ a := by
  rw [extendedPicardLimit_def]
  simp

private theorem tendstoUniformlyOn_const_add {α E : Type*} [NormedAddCommGroup E]
    {F : ℕ → α → E} {f : α → E} {p : Filter ℕ} {s : Set α} (g : α → E)
    (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun n x ↦ g x + F n x) (fun x ↦ g x + f x) p s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  simpa [dist_eq_norm, add_sub_add_left_eq_sub] using hn x hx

/-- Uniform convergence of the Extended Picard sequence $\{\mathbf{y}_k\}_{k \ge 0}$ to
`extendedPicardLimit A G a y₀` on $[a, b]$ (`PICARD_N.tex`, line 149). -/
theorem tendstoUniformlyOn_extendedPicardIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖) :
    TendstoUniformlyOn (extendedPicardIter A G a y₀) (extendedPicardLimit A G a y₀)
      atTop (Set.Icc a b) := by
  let diff : ℕ → ℝ → EuclideanSpace ℝ (Fin N) :=
    fun k x ↦ extendedPicardIter A G a y₀ (k + 1) x - extendedPicardIter A G a y₀ k x
  let u : ℕ → ℝ := fun k ↦ H * (M_const A a b) ^ (k + 1) * K ^ k * (b - a) ^ (k + 1) /
      ((k + 1).factorial : ℝ)
  have hu := summable_extendedPicard_bound (M_const A a b) H K (b - a) (M_const_nonneg A a b)
    hK_nonneg (sub_nonneg.mpr hab)
  have hfu : ∀ k x, x ∈ Set.Icc a b → ‖diff k x‖ ≤ u k := fun k x hx ↦
    norm_extendedPicardIter_succ_sub_le_endpoint A hG_cont hy₀_cont hH_nonneg hH
      hK_nonneg hLip k hx
  have h_add := tendstoUniformlyOn_const_add y₀ (tendstoUniformlyOn_tsum_nat hu hfu)
  refine (h_add.congr (Filter.Eventually.of_forall fun k x _ ↦ ?_)).congr_right fun x _ ↦ ?_
  · dsimp only
    rw [Finset.sum_range_sub (fun j ↦ extendedPicardIter A G a y₀ j x) k,
      extendedPicardIter_zero, add_sub_cancel]
  · rw [extendedPicardLimit_def]

/-- Continuity of `extendedPicardLimit A G a y₀` on $[a, b]$ (`PICARD_N.tex`, line 149). -/
theorem continuousOn_extendedPicardLimit {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖) :
    ContinuousOn (extendedPicardLimit A G a y₀) (Set.Icc a b) :=
  (tendstoUniformlyOn_extendedPicardIter A hab hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip).continuousOn <| Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k ↦
        (continuous_extendedPicardIter A hG_cont a hy₀_cont k).continuousOn)

/-- The $(k+1)$-st derivative sequence $\mathbf{y}'_{k+1}(x) = A\mathbf{y}_{k+1}(x) +
\mathbf{G}(x, \mathbf{y}_k(x))$ for $k \ge 0$. -/
noncomputable def extendedPicardDerivIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) (k : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  matCLM A (extendedPicardIter A G a y₀ (k + 1) x) + G x (extendedPicardIter A G a y₀ k x)

/-- Unfolding lemma for `extendedPicardDerivIter`. -/
theorem extendedPicardDerivIter_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin N)) (k : ℕ) (x : ℝ) :
    extendedPicardDerivIter A G a y₀ k x =
      matCLM A (extendedPicardIter A G a y₀ (k + 1) x) + G x (extendedPicardIter A G a y₀ k x) := by
  rfl

/-- `extendedPicardDerivIter A G a y₀ k x` is the derivative of
`extendedPicardIter A G a y₀ (k + 1)` at `x`. -/
theorem hasDerivAt_extendedPicardIter_derivIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG_cont : Continuous (Function.uncurry G)) (a : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x) (k : ℕ) (x : ℝ) :
    HasDerivAt (extendedPicardIter A G a y₀ (k + 1))
      (extendedPicardDerivIter A G a y₀ k x) x := by
  rw [extendedPicardDerivIter_def]
  exact hasDerivAt_extendedPicardIter A hG_cont a hy₀ k x

/-- Commutation $e^{t A} (A \mathbf{v}) = A (e^{t A} \mathbf{v})$. -/
theorem matExp_comm_matCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    matExp A t (matCLM A v) = matCLM A (matExp A t v) := by
  have hc : Commute (matCLM A) (t • matCLM A) := (Commute.refl (matCLM A)).smul_right t
  have h : matExp A t * matCLM A = matCLM A * matExp A t := by
    rw [matExp_def]
    exact hc.exp_right.symm.eq
  exact DFunLike.congr_fun h v

/-- Equation (16) of `arXiv:2503.02856v1`: exact integral formula for
$\mathbf{y}'_{k+2}(x) - \mathbf{y}'_{k+1}(x)$. -/
theorem extendedPicardDerivIter_succ_sub {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hG_cont : Continuous (Function.uncurry G)) (a : ℝ)
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hy₀_cont : Continuous y₀) (k : ℕ) (x : ℝ) :
    extendedPicardDerivIter A G a y₀ (k + 1) x - extendedPicardDerivIter A G a y₀ k x =
      (G x (extendedPicardIter A G a y₀ (k + 1) x) -
        G x (extendedPicardIter A G a y₀ k x)) +
      ∫ s in a..x, matExp A (x - s)
        (matCLM A (G s (extendedPicardIter A G a y₀ (k + 1) s) -
          G s (extendedPicardIter A G a y₀ k s))) := by
  rw [extendedPicardDerivIter_def, extendedPicardDerivIter_def]
  have hy_sub := extendedPicardIter_succ_sub A hG_cont a hy₀_cont k x
  have hi := intervalIntegrable_duhamel_diff A hG_cont a
    (continuous_extendedPicardIter A hG_cont a hy₀_cont (k + 1))
    (continuous_extendedPicardIter A hG_cont a hy₀_cont k) x
  have h_comm :
      matCLM A (extendedPicardIter A G a y₀ (k + 2) x -
        extendedPicardIter A G a y₀ (k + 1) x) =
      ∫ s in a..x, matExp A (x - s)
        (matCLM A (G s (extendedPicardIter A G a y₀ (k + 1) s) -
          G s (extendedPicardIter A G a y₀ k s))) := by
    rw [hy_sub, ← (matCLM A).intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_congr fun s _ ↦ (matExp_comm_matCLM A (x - s) _).symm
  calc (matCLM A (extendedPicardIter A G a y₀ (k + 2) x) +
          G x (extendedPicardIter A G a y₀ (k + 1) x)) -
        (matCLM A (extendedPicardIter A G a y₀ (k + 1) x) +
          G x (extendedPicardIter A G a y₀ k x))
    _ = (G x (extendedPicardIter A G a y₀ (k + 1) x) -
          G x (extendedPicardIter A G a y₀ k x)) +
        matCLM A (extendedPicardIter A G a y₀ (k + 2) x -
          extendedPicardIter A G a y₀ (k + 1) x) := by
      rw [map_sub]
      abel
    _ = _ := by rw [h_comm]

/-- Equation (17) of `arXiv:2503.02856v1` (with sharp Lipschitz exponent $K^{k+1}$ for
$\mathbf{y}'_{k+2} - \mathbf{y}'_{k+1}$): uniform bound on derivative differences over $[a, b]$. -/
theorem norm_deriv_extendedPicardIter_diff_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖extendedPicardDerivIter A G a y₀ (k + 1) x - extendedPicardDerivIter A G a y₀ k x‖ ≤
      H * (M_const A a b) ^ (k + 1) * K ^ (k + 1) * (b - a) ^ (k + 1) /
        ((k + 1).factorial : ℝ) +
      H * ‖matCLM A‖ * (M_const A a b) ^ (k + 2) * K ^ (k + 1) * (b - a) ^ (k + 2) /
        ((k + 1).factorial : ℝ) := by
  rw [extendedPicardDerivIter_succ_sub A hG_cont a hy₀_cont k x]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hG := hLip x hx (extendedPicardIter A G a y₀ (k + 1) x)
      (extendedPicardIter A G a y₀ k x)
    have hy := norm_extendedPicardIter_succ_sub_le_endpoint A hG_cont hy₀_cont
      hH_nonneg hH hK_nonneg hLip k hx
    calc ‖G x (extendedPicardIter A G a y₀ (k + 1) x) -
            G x (extendedPicardIter A G a y₀ k x)‖
      _ ≤ K * ‖extendedPicardIter A G a y₀ (k + 1) x -
            extendedPicardIter A G a y₀ k x‖ := hG
      _ ≤ K * (H * (M_const A a b) ^ (k + 1) * K ^ k * (b - a) ^ (k + 1) /
            ((k + 1).factorial : ℝ)) := by gcongr
      _ = H * (M_const A a b) ^ (k + 1) * K ^ (k + 1) * (b - a) ^ (k + 1) /
            ((k + 1).factorial : ℝ) := by ring
  · set B : ℝ := H * ‖matCLM A‖ * (M_const A a b) ^ (k + 2) * K ^ (k + 1) *
        (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ)
    have hM := M_const_nonneg A a b
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hxa : |x - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact sub_le_sub_right hx.2 a
    calc ‖∫ s in a..x, matExp A (x - s)
            (matCLM A (G s (extendedPicardIter A G a y₀ (k + 1) s) -
              G s (extendedPicardIter A G a y₀ k s)))‖
      _ ≤ B * |x - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hx.1] at hs
        have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans hx.2⟩
        have h_op := norm_matExp_sub_le_M A hs_mem hx
        have hG := hLip s hs_mem (extendedPicardIter A G a y₀ (k + 1) s)
          (extendedPicardIter A G a y₀ k s)
        have hy := norm_extendedPicardIter_succ_sub_le_endpoint A hG_cont hy₀_cont
          hH_nonneg hH hK_nonneg hLip k hs_mem
        calc ‖matExp A (x - s) (matCLM A (G s (extendedPicardIter A G a y₀ (k + 1) s) -
                G s (extendedPicardIter A G a y₀ k s)))‖
          _ ≤ ‖matExp A (x - s)‖ * ‖matCLM A (G s (extendedPicardIter A G a y₀ (k + 1) s) -
                G s (extendedPicardIter A G a y₀ k s))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖matExp A (x - s)‖ * (‖matCLM A‖ * ‖G s (extendedPicardIter A G a y₀ (k + 1) s) -
                G s (extendedPicardIter A G a y₀ k s)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ M_const A a b * (‖matCLM A‖ * (K * ‖extendedPicardIter A G a y₀ (k + 1) s -
                extendedPicardIter A G a y₀ k s‖)) :=
            mul_le_mul h_op (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
          _ ≤ M_const A a b * (‖matCLM A‖ * (K * (H * (M_const A a b) ^ (k + 1) * K ^ k *
                (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ)))) := by gcongr
          _ = B := by dsimp [B]; ring
      _ ≤ B * (b - a) := mul_le_mul_of_nonneg_left hxa hB
      _ = H * ‖matCLM A‖ * (M_const A a b) ^ (k + 2) * K ^ (k + 1) * (b - a) ^ (k + 2) /
            ((k + 1).factorial : ℝ) := by dsimp [B]; ring

/-- Uniform convergence of the derivative sequence `extendedPicardDerivIter A G a y₀` on
$[a, b]$ to $A\mathbf{y}(x) + \mathbf{G}(x, \mathbf{y}(x))$ (Equation (17)–(18) of
`arXiv:2503.02856v1`). -/
theorem tendstoUniformlyOn_deriv_extendedPicardIter {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖) :
    TendstoUniformlyOn (extendedPicardDerivIter A G a y₀)
      (fun x ↦ matCLM A (extendedPicardLimit A G a y₀ x) +
        G x (extendedPicardLimit A G a y₀ x))
      atTop (Set.Icc a b) := by
  have hs_base := summable_extendedPicard_bound (M_const A a b) H K (b - a)
    (M_const_nonneg A a b) hK_nonneg (sub_nonneg.mpr hab)
  have hu1 : Summable (fun k : ℕ ↦ H * (M_const A a b) ^ (k + 1) * K ^ (k + 1) *
      (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    convert hs_base.mul_left K using 1
    ext k
    ring
  have hu2 : Summable (fun k : ℕ ↦ H * ‖matCLM A‖ * (M_const A a b) ^ (k + 2) * K ^ (k + 1) *
      (b - a) ^ (k + 2) / ((k + 1).factorial : ℝ)) := by
    convert hs_base.mul_left (‖matCLM A‖ * M_const A a b * K * (b - a)) using 1
    ext k
    ring
  have h_unif := tendstoUniformlyOn_tsum_nat (hu1.add hu2)
    (fun k x hx ↦ norm_deriv_extendedPicardIter_diff_le A hab hG_cont hy₀_cont hH_nonneg hH
      hK_nonneg hLip k hx)
  have h_congr : TendstoUniformlyOn (extendedPicardDerivIter A G a y₀)
      (fun x ↦ extendedPicardDerivIter A G a y₀ 0 x + ∑' k : ℕ,
        (extendedPicardDerivIter A G a y₀ (k + 1) x -
          extendedPicardDerivIter A G a y₀ k x))
      atTop (Set.Icc a b) := by
    refine (tendstoUniformlyOn_const_add (extendedPicardDerivIter A G a y₀ 0) h_unif).congr
      (Filter.Eventually.of_forall fun k x _ ↦ ?_)
    dsimp only
    rw [Finset.sum_range_sub (fun j ↦ extendedPicardDerivIter A G a y₀ j x) k, add_sub_cancel]
  refine h_congr.congr_right fun x hx ↦ ?_
  have h_y := (tendstoUniformlyOn_extendedPicardIter A hab hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip).tendsto_at hx
  have h_pt : Tendsto (fun k ↦ extendedPicardDerivIter A G a y₀ k x) atTop
      (nhds (matCLM A (extendedPicardLimit A G a y₀ x) +
        G x (extendedPicardLimit A G a y₀ x))) := by
    have h1 := (matCLM A).continuous.continuousAt.tendsto.comp (h_y.comp (tendsto_add_atTop_nat 1))
    have h2 : Continuous (fun v ↦ G x v) := hG_cont.comp (continuous_const.prodMk continuous_id)
    exact h1.add (h2.continuousAt.tendsto.comp h_y)
  exact tendsto_nhds_unique (h_congr.tendsto_at hx) h_pt

/-- Equation (19) of `arXiv:2503.02856v1`: the uniform limit $\mathbf{y}$ satisfies the
Duhamel integral fixed-point equation $\mathbf{y}(x) = \mathbf{y}_0(x) +
\int_a^x e^{(x-s)A} \mathbf{G}(s, \mathbf{y}(s))\,ds$ on $[a, b]$. -/
theorem extendedPicardLimit_integral_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G)) (hy₀_cont : Continuous y₀)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    extendedPicardLimit A G a y₀ x =
      y₀ x + ∫ s in a..x, matExp A (x - s) (G s (extendedPicardLimit A G a y₀ s)) := by
  have h_unif := tendstoUniformlyOn_extendedPicardIter A hab hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip
  have h_lhs : Tendsto (fun k ↦ extendedPicardIter A G a y₀ (k + 1) x) atTop
      (nhds (extendedPicardLimit A G a y₀ x)) :=
    (h_unif.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
  have hy_cont := continuousOn_extendedPicardLimit A hab hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip
  have h_int_lim : IntervalIntegrable
      (fun s ↦ matExp A (x - s) (G s (extendedPicardLimit A G a y₀ s))) volume a x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hx.1]
    have h1 : ContinuousOn (fun s ↦ matExp A (x - s)) (Set.Icc a x) :=
      ((continuous_matExp A).comp (continuous_const.sub continuous_id)).continuousOn
    have h2 : ContinuousOn (fun s ↦ G s (extendedPicardLimit A G a y₀ s)) (Set.Icc a x) :=
      hG_cont.comp_continuousOn
        (continuousOn_id.prodMk (hy_cont.mono (Set.Icc_subset_Icc_right hx.2)))
    exact h1.clm_apply h2
  have h_rhs : Tendsto (fun k ↦ extendedPicardIter A G a y₀ (k + 1) x) atTop
      (nhds (y₀ x + ∫ s in a..x,
        matExp A (x - s) (G s (extendedPicardLimit A G a y₀ s)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := M_const A a b * K * (b - a) + 1
    have hM := M_const_nonneg A a b
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hD : 0 < D := by dsimp [D]; positivity
    obtain ⟨N₀, hN₀⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp h_unif (ε / D) (div_pos hε hD)).exists_forall_of_atTop
    refine ⟨N₀, fun k hk ↦ ?_⟩
    rw [extendedPicardIter_succ, extendedPicardStep_def, dist_eq_norm, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_duhamel_iter A hG_cont a hy₀_cont k x) h_int_lim]
    have h_int_eq : (∫ s in a..x, (matExp A (x - s) (G s (extendedPicardIter A G a y₀ k s)) -
          matExp A (x - s) (G s (extendedPicardLimit A G a y₀ s)))) =
        ∫ s in a..x, matExp A (x - s) (G s (extendedPicardIter A G a y₀ k s) -
          G s (extendedPicardLimit A G a y₀ s)) :=
      intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
    rw [h_int_eq]
    have hC : 0 ≤ M_const A a b * K * (ε / D) := by positivity
    have hxa : |x - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact sub_le_sub_right hx.2 a
    have h_lt : M_const A a b * K * (b - a) < D := by dsimp [D]; linarith
    calc ‖∫ s in a..x, matExp A (x - s) (G s (extendedPicardIter A G a y₀ k s) -
            G s (extendedPicardLimit A G a y₀ s))‖
      _ ≤ M_const A a b * K * (ε / D) * |x - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hx.1] at hs
        have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans hx.2⟩
        have h_dist : ‖extendedPicardIter A G a y₀ k s - extendedPicardLimit A G a y₀ s‖ <
            ε / D := by
          simpa [dist_comm, dist_eq_norm] using hN₀ k hk s hs_mem
        calc ‖matExp A (x - s) (G s (extendedPicardIter A G a y₀ k s) -
                G s (extendedPicardLimit A G a y₀ s))‖
          _ ≤ ‖matExp A (x - s)‖ * ‖G s (extendedPicardIter A G a y₀ k s) -
                G s (extendedPicardLimit A G a y₀ s)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_const A a b * (K * ‖extendedPicardIter A G a y₀ k s -
                extendedPicardLimit A G a y₀ s‖) :=
            mul_le_mul (norm_matExp_sub_le_M A hs_mem hx) (hLip s hs_mem _ _)
              (norm_nonneg _) hM
          _ ≤ M_const A a b * (K * (ε / D)) := by gcongr
          _ = M_const A a b * K * (ε / D) := by ring
      _ ≤ M_const A a b * K * (ε / D) * (b - a) := mul_le_mul_of_nonneg_left hxa hC
      _ = (M_const A a b * K * (b - a)) * (ε / D) := by ring
      _ < D * (ε / D) := mul_lt_mul_of_pos_right h_lt (div_pos hε hD)
      _ = ε := mul_div_cancel₀ ε hD.ne'
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Equations (18) and (20) of `arXiv:2503.02856v1`: when $\mathbf{y}_0'(x) = A\mathbf{y}_0(x)$,
the uniform limit `extendedPicardLimit A G a y₀` solves $\mathbf{y}'(x) = A\mathbf{y}(x) +
\mathbf{G}(x, \mathbf{y}(x))$ within $[a, b]$ at every $x \in [a, b]$. -/
theorem hasDerivWithinAt_extendedPicardLimit {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G))
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    HasDerivWithinAt (extendedPicardLimit A G a y₀)
      (matCLM A (extendedPicardLimit A G a y₀ x) +
        G x (extendedPicardLimit A G a y₀ x))
      (Set.Icc a b) x := by
  have hy₀_cont : Continuous y₀ := continuous_iff_continuousAt.mpr fun u ↦ (hy₀ u).continuousAt
  have hy_cont := continuousOn_extendedPicardLimit A hab hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b :=
    fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_id : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht ↦ by
    dsimp [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let y_ext : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ extendedPicardLimit A G a y₀ (clamp t)
  have hy_ext_cont : Continuous y_ext := hy_cont.comp_continuous hclamp_cont hclamp_mem
  have hGy_ext : Continuous (fun s ↦ G s (y_ext s)) :=
    hG_cont.comp (continuous_id.prodMk hy_ext_cont)
  have h_step := hasDerivAt_extendedPicardStep A G a hy₀ hGy_ext x
  have h_eqOn : Set.EqOn (extendedPicardStep A G a y₀ y_ext)
      (extendedPicardLimit A G a y₀) (Set.Icc a b) := by
    intro t ht
    rw [extendedPicardStep_def]
    have h_int_eq :
        (∫ s in a..t, matExp A (t - s) (G s (y_ext s))) =
          ∫ s in a..t, matExp A (t - s) (G s (extendedPicardLimit A G a y₀ s)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      simp only [y_ext, hclamp_id s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [h_int_eq]
    exact (extendedPicardLimit_integral_eq A hab hG_cont hy₀_cont hH_nonneg hH
      hK_nonneg hLip ht).symm
  have h_val : extendedPicardStep A G a y₀ y_ext x = extendedPicardLimit A G a y₀ x := h_eqOn hx
  have h_yext_x : y_ext x = extendedPicardLimit A G a y₀ x := by simp only [y_ext, hclamp_id x hx]
  have h_deriv := (h_step.hasDerivWithinAt (s := Set.Icc a b)).congr
    (fun t ht ↦ (h_eqOn ht).symm) h_val.symm
  rwa [h_val, h_yext_x] at h_deriv

/-- Interior ordinary differentiability on $(a, b)$ (`HasDerivAt`) for
`extendedPicardLimit A G a y₀`. -/
theorem hasDerivAt_extendedPicardLimit_Ioo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G))
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (extendedPicardLimit A G a y₀)
      (matCLM A (extendedPicardLimit A G a y₀ x) +
        G x (extendedPicardLimit A G a y₀ x)) x :=
  (hasDerivWithinAt_extendedPicardLimit A hab hG_cont hy₀ hH_nonneg hH hK_nonneg hLip
    ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- Equation (18) of `arXiv:2503.02856v1`: on $(a, b)$, $\mathbf{y}'(x) =
\lim_{k \to \infty} \mathbf{y}'_{k+1}(x)$. -/
theorem tendsto_deriv_extendedPicardIter_Ioo {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G))
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    Tendsto (fun k : ℕ ↦ deriv (extendedPicardIter A G a y₀ (k + 1)) x) atTop
      (nhds (deriv (extendedPicardLimit A G a y₀) x)) := by
  have hy₀_cont : Continuous y₀ := continuous_iff_continuousAt.mpr fun u ↦ (hy₀ u).continuousAt
  have h_pt := (tendstoUniformlyOn_deriv_extendedPicardIter A hab hG_cont hy₀_cont
    hH_nonneg hH hK_nonneg hLip).tendsto_at ⟨hx.1.le, hx.2.le⟩
  have h_deriv_lim : deriv (extendedPicardLimit A G a y₀) x =
      matCLM A (extendedPicardLimit A G a y₀ x) + G x (extendedPicardLimit A G a y₀ x) :=
    (hasDerivAt_extendedPicardLimit_Ioo A hab hG_cont hy₀ hH_nonneg hH hK_nonneg hLip hx).deriv
  have h_deriv_iter : ∀ k : ℕ, deriv (extendedPicardIter A G a y₀ (k + 1)) x =
      extendedPicardDerivIter A G a y₀ k x := fun k ↦
    (hasDerivAt_extendedPicardIter_derivIter A hG_cont a hy₀ k x).deriv
  simpa only [h_deriv_iter, h_deriv_lim] using h_pt

/-- Grönwall uniqueness of solutions to $\mathbf{z}'(x) = A\mathbf{z}(x) + \mathbf{G}(x,
\mathbf{z}(x))$ on $[a, b]$ with common initial value at $x = a$. -/
theorem unique_solution_extendedPicard {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b K : ℝ}
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (hz₁_cont : ContinuousOn z₁ (Set.Icc a b))
    (hz₂_cont : ContinuousOn z₂ (Set.Icc a b))
    (hz₁_deriv : ∀ x ∈ Set.Ico a b,
      HasDerivWithinAt z₁ (matCLM A (z₁ x) + G x (z₁ x)) (Set.Ici x) x)
    (hz₂_deriv : ∀ x ∈ Set.Ico a b,
      HasDerivWithinAt z₂ (matCLM A (z₂ x) + G x (z₂ x)) (Set.Ici x) x)
    (ha : z₁ a = z₂ a) :
    Set.EqOn z₁ z₂ (Set.Icc a b) := by
  intro x hx
  have h_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t ↦ z₁ t - z₂ t)
    (f' := fun t ↦ (matCLM A (z₁ t) + G t (z₁ t)) - (matCLM A (z₂ t) + G t (z₂ t)))
    (K := ‖matCLM A‖ + K) (a := a) (b := b)
    (hz₁_cont.sub hz₂_cont) (fun t ht ↦ (hz₁_deriv t ht).sub (hz₂_deriv t ht))
    (sub_eq_zero.mpr ha) ?_ x hx
  · exact sub_eq_zero.mp h_zero
  · intro t ht
    have h_eq : (matCLM A (z₁ t) + G t (z₁ t)) - (matCLM A (z₂ t) + G t (z₂ t)) =
        matCLM A (z₁ t - z₂ t) + (G t (z₁ t) - G t (z₂ t)) := by rw [map_sub]; abel
    rw [h_eq]
    calc ‖matCLM A (z₁ t - z₂ t) + (G t (z₁ t) - G t (z₂ t))‖
      _ ≤ ‖matCLM A (z₁ t - z₂ t)‖ + ‖G t (z₁ t) - G t (z₂ t)‖ := norm_add_le _ _
      _ ≤ ‖matCLM A‖ * ‖z₁ t - z₂ t‖ + K * ‖z₁ t - z₂ t‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (hLip t ⟨ht.1, ht.2.le⟩ _ _)
      _ = (‖matCLM A‖ + K) * ‖z₁ t - z₂ t‖ := by ring

/-- Uniqueness relative to `extendedPicardLimit`: any continuous solution $\mathbf{z}$ on
$[a, b]$ with $\mathbf{z}(a) = \mathbf{y}_0(a)$ equals `extendedPicardLimit A G a y₀` on
$[a, b]$. -/
theorem eq_extendedPicardLimit_of_hasDerivWithinAt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b H K : ℝ}
    {y₀ z : ℝ → EuclideanSpace ℝ (Fin N)} (hab : a ≤ b)
    (hG_cont : Continuous (Function.uncurry G))
    (hy₀ : ∀ x : ℝ, HasDerivAt y₀ (matCLM A (y₀ x)) x)
    (hH_nonneg : 0 ≤ H) (hH : ∀ s ∈ Set.Icc a b, ‖G s (y₀ s)‖ ≤ H)
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (hz_cont : ContinuousOn z (Set.Icc a b)) (hza : z a = y₀ a)
    (hz_deriv : ∀ x ∈ Set.Ico a b,
      HasDerivWithinAt z (matCLM A (z x) + G x (z x)) (Set.Ici x) x) :
    Set.EqOn z (extendedPicardLimit A G a y₀) (Set.Icc a b) := by
  have hy₀_cont : Continuous y₀ := continuous_iff_continuousAt.mpr fun u ↦ (hy₀ u).continuousAt
  have hy_cont := continuousOn_extendedPicardLimit A hab hG_cont hy₀_cont hH_nonneg hH
    hK_nonneg hLip
  have hy_deriv : ∀ x ∈ Set.Ico a b,
      HasDerivWithinAt (extendedPicardLimit A G a y₀)
        (matCLM A (extendedPicardLimit A G a y₀ x) +
          G x (extendedPicardLimit A G a y₀ x)) (Set.Ici x) x := by
    intro x hx
    have h_nhds : Set.Icc a b ∈ nhdsWithin x (Set.Ici x) :=
      Set.ordConnected_Icc.mem_nhdsGE ⟨hx.1, hx.2.le⟩ ⟨hab, le_rfl⟩ hx.2
    exact (hasDerivWithinAt_extendedPicardLimit A hab hG_cont hy₀ hH_nonneg hH
      hK_nonneg hLip ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin h_nhds
  refine unique_solution_extendedPicard A hLip hz_cont hy_cont hz_deriv hy_deriv ?_
  rw [hza, extendedPicardLimit_at_left]

/-! ## Section 2.2: Segmentary Integration -/

/-- Homogeneous linear ODE propagator $x \mapsto e^{(x - x_0) A} \mathbf{v}$ solving
$\mathbf{y}' = A \mathbf{y}$ with $\mathbf{y}(x_0) = \mathbf{v}$. -/
noncomputable def homogPropagator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  matExp A (x - x₀) v

/-- Unfolding lemma for `homogPropagator`. -/
theorem homogPropagator_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : ℝ) :
    homogPropagator A x₀ v x = matExp A (x - x₀) v := by
  rfl

/-- At the anchor point $x_0$, `homogPropagator A x₀ v x₀ = v`. -/
@[simp]
theorem homogPropagator_at_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    homogPropagator A x₀ v x₀ = v := by
  rw [homogPropagator_def, sub_self, matExp_zero]
  rfl

/-- Continuity of `homogPropagator A x₀ v`. -/
theorem continuous_homogPropagator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    Continuous (homogPropagator A x₀ v) :=
  ((continuous_matExp A).comp (continuous_id.sub continuous_const)).clm_apply continuous_const

/-- `homogPropagator A x₀ v` solves $\mathbf{y}'(x) = A\mathbf{y}(x)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_homogPropagator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : ℝ) :
    HasDerivAt (homogPropagator A x₀ v) (matCLM A (homogPropagator A x₀ v x)) x := by
  have h1 : HasDerivAt (matExp A) (matCLM A * matExp A (x - x₀)) (x - x₀) := by
    have h_exp := hasDerivAt_exp_smul_const' (matCLM A) (x - x₀)
    have h_eq : (fun t : ℝ ↦ NormedSpace.exp (t • matCLM A)) = matExp A :=
      funext fun t ↦ (matExp_def A t).symm
    rw [h_eq, ← matExp_def] at h_exp
    exact h_exp
  have h_op : HasDerivAt (fun u : ℝ ↦ matExp A (u - x₀))
      ((1 : ℝ) • (matCLM A * matExp A (x - x₀))) x :=
    h1.scomp x ((hasDerivAt_id x).sub_const x₀)
  rw [one_smul] at h_op
  have h_clm := h_op.clm_apply (hasDerivAt_const x v)
  rw [map_zero, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h_clm
  have h_fun : homogPropagator A x₀ v = fun u ↦ matExp A (u - x₀) v :=
    funext fun u ↦ homogPropagator_def A x₀ v u
  rw [h_fun]
  exact h_clm

/-- Recursive node values at `nodes : Fin (m + 1) → ℝ` after $p$ Extended Picard iterations on
each segment starting from `v₀` at `nodes 0`. -/
noncomputable def segmentaryNodeVal {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin N)
  | ⟨0, _⟩ => v₀
  | ⟨k + 1, hk⟩ =>
    let prev := segmentaryNodeVal A G nodes v₀ p ⟨k, Nat.lt_of_succ_lt hk⟩
    extendedPicardIter A G (nodes ⟨k, Nat.lt_of_succ_lt hk⟩)
      (homogPropagator A (nodes ⟨k, Nat.lt_of_succ_lt hk⟩) prev) p (nodes ⟨k + 1, hk⟩)
termination_by s => s.val

/-- Initial node value `segmentaryNodeVal A G nodes v₀ p 0 = v₀`. -/
@[simp]
theorem segmentaryNodeVal_zero {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) :
    segmentaryNodeVal A G nodes v₀ p 0 = v₀ := by
  change segmentaryNodeVal A G nodes v₀ p ⟨0, Nat.zero_lt_succ m⟩ = v₀
  rw [segmentaryNodeVal]

/-- Recurrence step for `segmentaryNodeVal` at `k.succ`. -/
theorem segmentaryNodeVal_succ {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (k : Fin m) :
    segmentaryNodeVal A G nodes v₀ p k.succ =
      extendedPicardIter A G (nodes k.castSucc)
        (homogPropagator A (nodes k.castSucc) (segmentaryNodeVal A G nodes v₀ p k.castSucc))
        p (nodes k.succ) := by
  cases k with
  | mk kv hkv =>
    change segmentaryNodeVal A G nodes v₀ p ⟨kv + 1, Nat.succ_lt_succ hkv⟩ = _
    rw [segmentaryNodeVal]
    rfl

/-- Local Extended Picard approximate solution on segment $k$ (`[nodes k.castSucc, nodes k.succ]`)
with left node value given by `segmentaryNodeVal`. -/
noncomputable def segmentaryPiece {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ)
    (k : Fin m) (x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  extendedPicardIter A G (nodes k.castSucc)
    (homogPropagator A (nodes k.castSucc) (segmentaryNodeVal A G nodes v₀ p k.castSucc)) p x

/-- Unfolding lemma for `segmentaryPiece`. -/
theorem segmentaryPiece_def {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ)
    (k : Fin m) (x : ℝ) :
    segmentaryPiece A G nodes v₀ p k x =
      extendedPicardIter A G (nodes k.castSucc)
        (homogPropagator A (nodes k.castSucc) (segmentaryNodeVal A G nodes v₀ p k.castSucc))
        p x := by
  rfl

/-- Matching at the left endpoint of segment $k$. -/
@[simp]
theorem segmentaryPiece_at_left {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (k : Fin m) :
    segmentaryPiece A G nodes v₀ p k (nodes k.castSucc) =
      segmentaryNodeVal A G nodes v₀ p k.castSucc := by
  rw [segmentaryPiece_def, extendedPicardIter_at_left, homogPropagator_at_left]

/-- Matching at the right endpoint of segment $k$. -/
@[simp]
theorem segmentaryPiece_at_right {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 1) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (k : Fin m) :
    segmentaryPiece A G nodes v₀ p k (nodes k.succ) =
      segmentaryNodeVal A G nodes v₀ p k.succ := by
  rw [segmentaryPiece_def, ← segmentaryNodeVal_succ]

private theorem segmentaryNodeVal_init {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 2) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (i : Fin (m + 1)) :
    segmentaryNodeVal A G (fun j : Fin (m + 1) ↦ nodes j.castSucc) v₀ p i =
      segmentaryNodeVal A G nodes v₀ p i.castSucc := by
  cases i with
  | mk iv hiv =>
    induction iv with
    | zero =>
      change segmentaryNodeVal A G _ v₀ p 0 = segmentaryNodeVal A G nodes v₀ p 0
      simp
    | succ iv ih =>
      have hiv' : iv < m := Nat.lt_of_succ_lt_succ hiv
      let k : Fin m := ⟨iv, hiv'⟩
      have hi1 : (⟨iv + 1, hiv⟩ : Fin (m + 1)) = k.succ := rfl
      have h_ih : segmentaryNodeVal A G (fun j : Fin (m + 1) ↦ nodes j.castSucc) v₀ p k.castSucc =
          segmentaryNodeVal A G nodes v₀ p k.castSucc.castSucc :=
        ih (Nat.lt_succ_of_lt hiv')
      rw [hi1, Fin.castSucc_succ, segmentaryNodeVal_succ, segmentaryNodeVal_succ, h_ih]
      rfl

private theorem segmentaryPiece_init {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (nodes : Fin (m + 2) → ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (k : Fin m) (x : ℝ) :
    segmentaryPiece A G (fun j : Fin (m + 1) ↦ nodes j.castSucc) v₀ p k x =
      segmentaryPiece A G nodes v₀ p k.castSucc x := by
  rw [segmentaryPiece_def, segmentaryPiece_def, segmentaryNodeVal_init]

/-- Piecewise segmentary Extended Picard approximate solution on `[nodes 0, nodes (Fin.last m)]`
(Section 2.2 of `arXiv:2503.02856v1`). -/
noncomputable def segmentaryPicardApprox {N : ℕ} :
    ∀ {m : ℕ}, Matrix (Fin N) (Fin N) ℝ →
      (ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) →
      (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin N) → ℕ → ℝ → EuclideanSpace ℝ (Fin N)
  | 0, _, _, _, v₀, _, _ => v₀
  | m + 1, A, G, nodes, v₀, p, x =>
    if x ≤ nodes (Fin.last m).castSucc then
      segmentaryPicardApprox A G (fun i : Fin (m + 1) ↦ nodes i.castSucc) v₀ p x
    else
      segmentaryPiece A G nodes v₀ p (Fin.last m) x

/-- At every node `i : Fin (m + 1)`, `segmentaryPicardApprox` matches `segmentaryNodeVal`. -/
theorem segmentaryPicardApprox_at_node {N : ℕ} :
    ∀ {m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
      (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (nodes : Fin (m + 1) → ℝ), Monotone nodes →
      ∀ (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (i : Fin (m + 1)),
      segmentaryPicardApprox A G nodes v₀ p (nodes i) = segmentaryNodeVal A G nodes v₀ p i
  | 0, A, G, nodes, _, v₀, p, i => by
    rw [Fin.eq_zero i, segmentaryNodeVal_zero]
    rfl
  | m + 1, A, G, nodes, hmono, v₀, p, i => by
    rw [segmentaryPicardApprox]
    have hmono_init : Monotone (fun j : Fin (m + 1) ↦ nodes j.castSucc) :=
      fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    by_cases hi : i.val ≤ m
    · let j : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
      have h_le : nodes i ≤ nodes (Fin.last m).castSucc := hmono (Fin.le_def.mpr hi)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h_le hn)]
      have ih := segmentaryPicardApprox_at_node A G (fun l : Fin (m + 1) ↦ nodes l.castSucc)
        hmono_init v₀ p j
      exact ih.trans (segmentaryNodeVal_init A G nodes v₀ p j)
    · have hi_last : i = Fin.last (m + 1) := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      rw [hi_last]
      by_cases h_eq : nodes (Fin.last (m + 1)) ≤ nodes (Fin.last m).castSucc
      · have h_eq' : nodes (Fin.last (m + 1)) = nodes (Fin.last m).castSucc :=
          le_antisymm h_eq (hmono (Fin.le_last _))
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h_eq hn), h_eq']
        have ih := segmentaryPicardApprox_at_node A G (fun l : Fin (m + 1) ↦ nodes l.castSucc)
          hmono_init v₀ p (Fin.last m)
        have h1 := segmentaryNodeVal_init A G nodes v₀ p (Fin.last m)
        have h_last : segmentaryNodeVal A G nodes v₀ p (Fin.last (m + 1)) =
            segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc := by
          rw [← Fin.succ_last m, segmentaryNodeVal_succ]
          have h_at : nodes (Fin.last m).succ = nodes (Fin.last m).castSucc := by
            simpa [Fin.succ_last] using h_eq'
          rw [h_at, extendedPicardIter_at_left, homogPropagator_at_left]
        exact ih.trans (h1.trans h_last.symm)
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h_eq), ← Fin.succ_last m,
          segmentaryPiece_at_right]

/-- On each subinterval `[nodes k.castSucc, nodes k.succ]`, `segmentaryPicardApprox` agrees
with `segmentaryPiece A G nodes v₀ p k`. -/
theorem segmentaryPicardApprox_eq_piece {N : ℕ} :
    ∀ {m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
      (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (nodes : Fin (m + 1) → ℝ), Monotone nodes →
      ∀ (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ) (k : Fin m) {x : ℝ},
      x ∈ Set.Icc (nodes k.castSucc) (nodes k.succ) →
      segmentaryPicardApprox A G nodes v₀ p x = segmentaryPiece A G nodes v₀ p k x
  | 0, _, _, _, _, _, _, k, _, _ => Fin.elim0 k
  | m + 1, A, G, nodes, hmono, v₀, p, k, x, hx => by
    rw [segmentaryPicardApprox]
    have hmono_init : Monotone (fun j : Fin (m + 1) ↦ nodes j.castSucc) :=
      fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    by_cases hk : k = Fin.last m
    · subst hk
      by_cases hx_le : x ≤ nodes (Fin.last m).castSucc
      · have hx_eq : x = nodes (Fin.last m).castSucc := le_antisymm hx_le hx.1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx_le hn), hx_eq, segmentaryPiece_at_left]
        have h_at := segmentaryPicardApprox_at_node A G
          (fun l : Fin (m + 1) ↦ nodes l.castSucc) hmono_init v₀ p (Fin.last m)
        exact h_at.trans (segmentaryNodeVal_init A G nodes v₀ p (Fin.last m))
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx_le)]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have hx_le : x ≤ nodes (Fin.last m).castSucc :=
        hx.2.trans (hmono (Fin.le_def.mpr (by simp)))
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx_le hn)]
      have ih := segmentaryPicardApprox_eq_piece A G (fun l : Fin (m + 1) ↦ nodes l.castSucc)
        hmono_init v₀ p j hx
      exact ih.trans (segmentaryPiece_init A G nodes v₀ p j x)

/-- Continuity of `segmentaryPicardApprox A G nodes v₀ p` across the whole interval
`[nodes 0, nodes (Fin.last m)]` for any iteration count `p : ℕ` (Section 2.2 of
`arXiv:2503.02856v1`). -/
theorem continuousOn_segmentaryPicardApprox {N : ℕ} :
    ∀ {m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
      {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      Continuous (Function.uncurry G) →
      ∀ (nodes : Fin (m + 1) → ℝ), Monotone nodes →
      ∀ (v₀ : EuclideanSpace ℝ (Fin N)) (p : ℕ),
      ContinuousOn (segmentaryPicardApprox A G nodes v₀ p)
        (Set.Icc (nodes 0) (nodes (Fin.last m)))
  | 0, _, _, _, _, _, _, _ => continuousOn_const
  | m + 1, A, G, hG_cont, nodes, hmono, v₀, p => by
    have hmono_init : Monotone (fun j : Fin (m + 1) ↦ nodes j.castSucc) :=
      fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have h_left_cont := continuousOn_segmentaryPicardApprox A hG_cont
      (fun j : Fin (m + 1) ↦ nodes j.castSucc) hmono_init v₀ p
    have h_right_cont : Continuous (segmentaryPiece A G nodes v₀ p (Fin.last m)) :=
      continuous_extendedPicardIter A hG_cont _ (continuous_homogPropagator A _ _) p
    let c : ℝ := nodes (Fin.last m).castSucc
    have h_match : ∀ x ∈ Set.Icc (nodes 0) (nodes (Fin.last (m + 1))) ∩
        frontier {t : ℝ | t ≤ c},
        segmentaryPicardApprox A G (fun j : Fin (m + 1) ↦ nodes j.castSucc) v₀ p x =
          segmentaryPiece A G nodes v₀ p (Fin.last m) x := by
      intro x hx
      rw [frontier_Iic_subset c hx.2, segmentaryPiece_at_left]
      have h_at := segmentaryPicardApprox_at_node A G
        (fun j : Fin (m + 1) ↦ nodes j.castSucc) hmono_init v₀ p (Fin.last m)
      exact h_at.trans (segmentaryNodeVal_init A G nodes v₀ p (Fin.last m))
    have h_left_sub : Set.Icc (nodes 0) (nodes (Fin.last (m + 1))) ∩
        closure {t : ℝ | t ≤ c} ⊆ Set.Icc (nodes 0) c := by
      intro x hx
      rw [show {t : ℝ | t ≤ c} = Set.Iic c from rfl, closure_Iic] at hx
      exact ⟨hx.1.1, hx.2⟩
    refine ContinuousOn.if h_match (h_left_cont.mono h_left_sub) h_right_cont.continuousOn

/-- Initial-value perturbation stability for Extended Picard iterates on `[a, b]`:
varying the initial value `v` at `a` changes the `p`-th iterate at `x ∈ [a, b]` by at most
$M e^{M K (b - a)} \|v_1 - v_2\|$. -/
theorem norm_extendedPicardIter_init_sub_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {a b K : ℝ}
    (hab : a ≤ b) (hG_cont : Continuous (Function.uncurry G)) (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc a b, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖extendedPicardIter A G a (homogPropagator A a v₁) p x -
        extendedPicardIter A G a (homogPropagator A a v₂) p x‖ ≤
      M_const A a b * Real.exp (M_const A a b * K * (b - a)) * ‖v₁ - v₂‖ := by
  let c : ℝ := M_const A a b * K
  have hM := M_const_nonneg A a b
  have h_exp : ∀ q : ℕ, ∀ t ∈ Set.Icc a b,
      ‖extendedPicardIter A G a (homogPropagator A a v₁) q t -
          extendedPicardIter A G a (homogPropagator A a v₂) q t‖ ≤
        M_const A a b * ‖v₁ - v₂‖ * Real.exp (c * (t - a)) := by
    intro q
    induction q with
    | zero =>
      intro t ht
      rw [extendedPicardIter_zero, extendedPicardIter_zero, homogPropagator_def,
        homogPropagator_def, ← map_sub]
      have h_op : ‖matExp A (t - a) (v₁ - v₂)‖ ≤ M_const A a b * ‖v₁ - v₂‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_matExp_sub_le_M A ⟨le_rfl, hab⟩ ht) (norm_nonneg _))
      have h_one : 1 ≤ Real.exp (c * (t - a)) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg hM hK_nonneg) (sub_nonneg.mpr ht.1))
      calc ‖matExp A (t - a) (v₁ - v₂)‖
        _ ≤ M_const A a b * ‖v₁ - v₂‖ * 1 := by simpa using h_op
        _ ≤ M_const A a b * ‖v₁ - v₂‖ * Real.exp (c * (t - a)) :=
          mul_le_mul_of_nonneg_left h_one (mul_nonneg hM (norm_nonneg _))
    | succ q ih =>
      intro t ht
      rw [extendedPicardIter_succ, extendedPicardIter_succ, extendedPicardStep_def,
        extendedPicardStep_def]
      have h_re : ∀ u₁ u₂ I₁ I₂ : EuclideanSpace ℝ (Fin N),
          (u₁ + I₁) - (u₂ + I₂) = (u₁ - u₂) + (I₁ - I₂) := fun _ _ _ _ ↦ by abel
      rw [h_re, homogPropagator_def, homogPropagator_def, ← map_sub,
        ← intervalIntegral.integral_sub
          (intervalIntegrable_duhamel_iter A hG_cont a (continuous_homogPropagator A a v₁) q t)
          (intervalIntegrable_duhamel_iter A hG_cont a (continuous_homogPropagator A a v₂) q t)]
      have h_int_eq : (∫ s in a..t, (matExp A (t - s)
            (G s (extendedPicardIter A G a (homogPropagator A a v₁) q s)) -
          matExp A (t - s)
            (G s (extendedPicardIter A G a (homogPropagator A a v₂) q s)))) =
          ∫ s in a..t, matExp A (t - s)
            (G s (extendedPicardIter A G a (homogPropagator A a v₁) q s) -
              G s (extendedPicardIter A G a (homogPropagator A a v₂) q s)) :=
        intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
      rw [h_int_eq]
      have h_op0 : ‖matExp A (t - a) (v₁ - v₂)‖ ≤ M_const A a b * ‖v₁ - v₂‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_matExp_sub_le_M A ⟨le_rfl, hab⟩ ht) (norm_nonneg _))
      have h_bound : ∀ᵐ s ∂volume, s ∈ Set.Ioc a t →
          ‖matExp A (t - s) (G s (extendedPicardIter A G a (homogPropagator A a v₁) q s) -
            G s (extendedPicardIter A G a (homogPropagator A a v₂) q s))‖ ≤
          M_const A a b * ‖v₁ - v₂‖ * (c * Real.exp (c * (s - a))) := by
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hG := hLip s hs_mem (extendedPicardIter A G a (homogPropagator A a v₁) q s)
          (extendedPicardIter A G a (homogPropagator A a v₂) q s)
        have h_ih := ih s hs_mem
        calc ‖matExp A (t - s) (G s (extendedPicardIter A G a (homogPropagator A a v₁) q s) -
                G s (extendedPicardIter A G a (homogPropagator A a v₂) q s))‖
          _ ≤ ‖matExp A (t - s)‖ *
                ‖G s (extendedPicardIter A G a (homogPropagator A a v₁) q s) -
                  G s (extendedPicardIter A G a (homogPropagator A a v₂) q s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_const A a b * (K *
                ‖extendedPicardIter A G a (homogPropagator A a v₁) q s -
                  extendedPicardIter A G a (homogPropagator A a v₂) q s‖) :=
            mul_le_mul (norm_matExp_sub_le_M A hs_mem ht) hG (norm_nonneg _) hM
          _ ≤ M_const A a b * (K * (M_const A a b * ‖v₁ - v₂‖ * Real.exp (c * (s - a)))) := by
            gcongr
          _ = M_const A a b * ‖v₁ - v₂‖ * (c * Real.exp (c * (s - a))) := by
            dsimp [c]
            ring
      have h_cont_g : Continuous (fun s : ℝ ↦ c * Real.exp (c * (s - a))) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const)))
      have h_int_le := intervalIntegral.norm_integral_le_of_norm_le ht.1 h_bound
        ((continuous_const.mul h_cont_g).intervalIntegrable a t)
      have h_ftc : (∫ s in a..t, c * Real.exp (c * (s - a))) = Real.exp (c * (t - a)) - 1 := by
        have h_deriv : ∀ s ∈ Set.uIcc a t,
            HasDerivAt (fun u : ℝ ↦ Real.exp (c * (u - a))) (c * Real.exp (c * (s - a))) s := by
          intro s _
          have hd : HasDerivAt (fun u : ℝ ↦ c * (u - a)) (c * 1) s :=
            ((hasDerivAt_id s).sub_const a).const_mul c
          simpa [mul_comm] using hd.exp
        have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
          (h_cont_g.intervalIntegrable a t)
        simpa using h_eq
      calc ‖matExp A (t - a) (v₁ - v₂) + ∫ s in a..t, matExp A (t - s)
              (G s (extendedPicardIter A G a (homogPropagator A a v₁) q s) -
                G s (extendedPicardIter A G a (homogPropagator A a v₂) q s))‖
        _ ≤ ‖matExp A (t - a) (v₁ - v₂)‖ + ‖∫ s in a..t, matExp A (t - s)
              (G s (extendedPicardIter A G a (homogPropagator A a v₁) q s) -
                G s (extendedPicardIter A G a (homogPropagator A a v₂) q s))‖ :=
          norm_add_le _ _
        _ ≤ M_const A a b * ‖v₁ - v₂‖ +
              ∫ s in a..t, M_const A a b * ‖v₁ - v₂‖ * (c * Real.exp (c * (s - a))) :=
          add_le_add h_op0 h_int_le
        _ = M_const A a b * ‖v₁ - v₂‖ * (1 + ∫ s in a..t, c * Real.exp (c * (s - a))) := by
          rw [intervalIntegral.integral_const_mul]
          ring
        _ = M_const A a b * ‖v₁ - v₂‖ * Real.exp (c * (t - a)) := by
          rw [h_ftc]
          ring
  have h_le_exp : Real.exp (c * (x - a)) ≤ Real.exp (M_const A a b * K * (b - a)) := by
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (mul_nonneg hM hK_nonneg)
  calc ‖extendedPicardIter A G a (homogPropagator A a v₁) p x -
          extendedPicardIter A G a (homogPropagator A a v₂) p x‖
    _ ≤ M_const A a b * ‖v₁ - v₂‖ * Real.exp (c * (x - a)) := h_exp p x hx
    _ ≤ M_const A a b * ‖v₁ - v₂‖ * Real.exp (M_const A a b * K * (b - a)) :=
      mul_le_mul_of_nonneg_left h_le_exp (mul_nonneg hM (norm_nonneg _))
    _ = M_const A a b * Real.exp (M_const A a b * K * (b - a)) * ‖v₁ - v₂‖ := by ring

private theorem tendstoUniformlyOn_union {α E : Type*} [NormedAddCommGroup E]
    {F : ℕ → α → E} {f : α → E} {p : Filter ℕ} {s t : Set α}
    (hs : TendstoUniformlyOn F f p s) (ht : TendstoUniformlyOn F f p t) :
    TendstoUniformlyOn F f p (s ∪ t) := by
  rw [Metric.tendstoUniformlyOn_iff] at hs ht ⊢
  intro ε hε
  filter_upwards [hs ε hε, ht ε hε] with n hns hnt x hx
  rcases hx with hxs | hxt
  · exact hns x hxs
  · exact hnt x hxt

/-- Single-step propagation error control and uniform convergence of the segmentary approximate
solution `segmentaryPicardApprox A G nodes v₀ p` to the exact solution on
`[nodes 0, nodes (Fin.last m)]` as `p → ∞` (Section 2.2 of `arXiv:2503.02856v1`). -/
theorem tendstoUniformlyOn_segmentaryPicardApprox {N : ℕ} :
    ∀ {m : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
      {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {K : ℝ},
      Continuous (Function.uncurry G) → 0 ≤ K →
      ∀ (nodes : Fin (m + 1) → ℝ), Monotone nodes →
      (∀ s ∈ Set.Icc (nodes 0) (nodes (Fin.last m)),
        ∀ u v : EuclideanSpace ℝ (Fin N), ‖G s u - G s v‖ ≤ K * ‖u - v‖) →
      ∀ (v₀ : EuclideanSpace ℝ (Fin N)),
      TendstoUniformlyOn (fun p ↦ segmentaryPicardApprox A G nodes v₀ p)
        (extendedPicardLimit A G (nodes 0) (homogPropagator A (nodes 0) v₀))
        atTop (Set.Icc (nodes 0) (nodes (Fin.last m)))
  | 0, A, G, K, _, _, nodes, _, _, v₀ => by
    rw [Fin.last_zero, Set.Icc_self, tendstoUniformlyOn_singleton_iff_tendsto]
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [extendedPicardLimit_at_left, homogPropagator_at_left]
    rfl
  | m + 1, A, G, K, hG_cont, hK_nonneg, nodes, hmono, hLip, v₀ => by
    let a : ℝ := nodes 0
    let c : ℝ := nodes (Fin.last m).castSucc
    let b : ℝ := nodes (Fin.last (m + 1))
    have hac : a ≤ c := hmono (Fin.zero_le _)
    have hcb : c ≤ b := hmono (Fin.le_last _)
    have hab : a ≤ b := hac.trans hcb
    have hmono_init : Monotone (fun j : Fin (m + 1) ↦ nodes j.castSucc) :=
      fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hLip_init : ∀ s ∈ Set.Icc a c, ∀ u v : EuclideanSpace ℝ (Fin N),
        ‖G s u - G s v‖ ≤ K * ‖u - v‖ :=
      fun s hs ↦ hLip s ⟨hs.1, hs.2.trans hcb⟩
    have h_left_unif : TendstoUniformlyOn (fun p ↦ segmentaryPicardApprox A G nodes v₀ p)
        (extendedPicardLimit A G a (homogPropagator A a v₀)) atTop (Set.Icc a c) := by
      have ih := tendstoUniformlyOn_segmentaryPicardApprox A hG_cont hK_nonneg
        (fun j : Fin (m + 1) ↦ nodes j.castSucc) hmono_init hLip_init v₀
      refine ih.congr (Filter.Eventually.of_forall fun p x hx ↦ ?_)
      have h_eq : segmentaryPicardApprox A G nodes v₀ p x =
          segmentaryPicardApprox A G (fun j : Fin (m + 1) ↦ nodes j.castSucc) v₀ p x := by
        rw [segmentaryPicardApprox]
        exact ite_eq_left_iff.mpr (fun hn ↦ absurd hx.2 hn)
      exact h_eq.symm
    let y_exact := extendedPicardLimit A G a (homogPropagator A a v₀)
    obtain ⟨H₀, hH₀_mem⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
      ((hG_cont.comp (continuous_id.prodMk (continuous_homogPropagator A a v₀))).norm).continuousOn
    have hH₀ : ∀ s ∈ Set.Icc a b, ‖G s (homogPropagator A a v₀ s)‖ ≤ H₀ :=
      fun s hs ↦ hH₀_mem ⟨s, hs, rfl⟩
    obtain ⟨H₁, hH₁_mem⟩ := (isCompact_Icc (a := c) (b := b)).bddAbove_image
      ((hG_cont.comp
        (continuous_id.prodMk (continuous_homogPropagator A c (y_exact c)))).norm).continuousOn
    have hH₁ : ∀ s ∈ Set.Icc c b, ‖G s (homogPropagator A c (y_exact c) s)‖ ≤ H₁ :=
      fun s hs ↦ hH₁_mem ⟨s, hs, rfl⟩
    have hLip_cb : ∀ s ∈ Set.Icc c b, ∀ u v : EuclideanSpace ℝ (Fin N),
        ‖G s u - G s v‖ ≤ K * ‖u - v‖ :=
      fun s hs ↦ hLip s ⟨hac.trans hs.1, hs.2⟩
    have hy_exact_eq : Set.EqOn y_exact
        (extendedPicardLimit A G c (homogPropagator A c (y_exact c))) (Set.Icc c b) := by
      have hy_cont := continuousOn_extendedPicardLimit A hab hG_cont
        (continuous_homogPropagator A a v₀) (le_max_right H₀ 0)
        (fun s hs ↦ (hH₀ s hs).trans (le_max_left _ _)) hK_nonneg hLip
      have hy_deriv : ∀ x ∈ Set.Ico c b,
          HasDerivWithinAt y_exact (matCLM A (y_exact x) + G x (y_exact x)) (Set.Ici x) x := by
        intro x hx
        have h_mem : x ∈ Set.Icc a b := ⟨hac.trans hx.1, hx.2.le⟩
        have h_nhds : Set.Icc a b ∈ nhdsWithin x (Set.Ici x) :=
          Set.ordConnected_Icc.mem_nhdsGE h_mem ⟨hab, le_rfl⟩ hx.2
        exact (hasDerivWithinAt_extendedPicardLimit A hab hG_cont
          (hasDerivAt_homogPropagator A a v₀) (le_max_right H₀ 0)
          (fun s hs ↦ (hH₀ s hs).trans (le_max_left _ _)) hK_nonneg hLip
          h_mem).mono_of_mem_nhdsWithin h_nhds
      exact eq_extendedPicardLimit_of_hasDerivWithinAt A hcb hG_cont
        (hasDerivAt_homogPropagator A c (y_exact c)) (le_max_right H₁ 0)
        (fun s hs ↦ (hH₁ s hs).trans (le_max_left _ _)) hK_nonneg hLip_cb
        (hy_cont.mono (Set.Icc_subset_Icc_left hac)) (homogPropagator_at_left A c (y_exact c)).symm
        hy_deriv
    have h_exact_cb := tendstoUniformlyOn_extendedPicardIter A hcb hG_cont
      (continuous_homogPropagator A c (y_exact c)) (le_max_right H₁ 0)
      (fun s hs ↦ (hH₁ s hs).trans (le_max_left _ _)) hK_nonneg hLip_cb
    have h_node_tendsto : Tendsto
        (fun p ↦ segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc)
        atTop (nhds (y_exact c)) :=
      (h_left_unif.tendsto_at ⟨hac, le_rfl⟩).congr' (Filter.Eventually.of_forall fun p ↦
        segmentaryPicardApprox_at_node A G nodes hmono v₀ p (Fin.last m).castSucc)
    have h_right_unif : TendstoUniformlyOn (fun p ↦ segmentaryPicardApprox A G nodes v₀ p)
        y_exact atTop (Set.Icc c b) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let C_stab : ℝ := M_const A c b * Real.exp (M_const A c b * K * (b - c)) + 1
      have hM := M_const_nonneg A c b
      have hC_stab : 0 < C_stab := by dsimp [C_stab]; positivity
      have h_node_ev : ∀ᶠ p in atTop,
          ‖segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc - y_exact c‖ <
            (ε / 2) / C_stab := by
        rw [Metric.tendsto_atTop] at h_node_tendsto
        obtain ⟨N₁, hN₁⟩ := h_node_tendsto ((ε / 2) / C_stab) (div_pos (half_pos hε) hC_stab)
        exact Filter.eventually_atTop.mpr ⟨N₁, fun p hp ↦ by
          simpa [dist_eq_norm] using hN₁ p hp⟩
      have h_exact_ev : ∀ᶠ p in atTop, ∀ x ∈ Set.Icc c b,
          ‖extendedPicardIter A G c (homogPropagator A c (y_exact c)) p x - y_exact x‖ <
            ε / 2 := by
        have h' := Metric.tendstoUniformlyOn_iff.mp h_exact_cb (ε / 2) (half_pos hε)
        filter_upwards [h'] with p hp x hx
        have hpx := hp x hx
        rw [← hy_exact_eq hx] at hpx
        simpa [dist_eq_norm, norm_sub_rev] using hpx
      filter_upwards [h_node_ev, h_exact_ev] with p hp_node hp_exact x hx
      rw [dist_comm, dist_eq_norm,
        segmentaryPicardApprox_eq_piece A G nodes hmono v₀ p (Fin.last m) hx, segmentaryPiece_def]
      have h_stab := norm_extendedPicardIter_init_sub_le A hcb hG_cont hK_nonneg hLip_cb
        (segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc) (y_exact c) p hx
      have h1 : M_const A c b * Real.exp (M_const A c b * K * (b - c)) *
          ‖segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc - y_exact c‖ < ε / 2 := by
        have h_lt : M_const A c b * Real.exp (M_const A c b * K * (b - c)) < C_stab := by
          dsimp [C_stab]
          linarith
        calc M_const A c b * Real.exp (M_const A c b * K * (b - c)) *
              ‖segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc - y_exact c‖
          _ ≤ M_const A c b * Real.exp (M_const A c b * K * (b - c)) * ((ε / 2) / C_stab) :=
            mul_le_mul_of_nonneg_left hp_node.le (by positivity)
          _ < C_stab * ((ε / 2) / C_stab) :=
            mul_lt_mul_of_pos_right h_lt (div_pos (half_pos hε) hC_stab)
          _ = ε / 2 := mul_div_cancel₀ _ hC_stab.ne'
      have h_tri := norm_sub_le_norm_sub_add_norm_sub
        (extendedPicardIter A G c (homogPropagator A c
          (segmentaryNodeVal A G nodes v₀ p (Fin.last m).castSucc)) p x)
        (extendedPicardIter A G c (homogPropagator A c (y_exact c)) p x)
        (y_exact x)
      linarith [h_tri, h_stab, h1, hp_exact x hx]
    have h_union : Set.Icc a b = Set.Icc a c ∪ Set.Icc c b := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro hx
        by_cases hxc : x ≤ c
        · exact Or.inl ⟨hx.1, hxc⟩
        · exact Or.inr ⟨(not_le.mp hxc).le, hx.2⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.trans hcb⟩
        · exact ⟨hac.trans hx.1, hx.2⟩
    rw [h_union]
    exact tendstoUniformlyOn_union h_left_unif h_right_unif

/-- Two-segment error control corollary (Section 2.2 of `arXiv:2503.02856v1`): for nodes
$x_0 \le x_1 \le x_2$, the two-segment approximation matching at $x_1$ converges uniformly to
the exact solution on $[x_0, x_2]$ as $p \to \infty$. -/
theorem tendstoUniformlyOn_segmentaryPicardApprox_two {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {x₀ x₁ x₂ K : ℝ}
    (hx₀₁ : x₀ ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hG_cont : Continuous (Function.uncurry G))
    (hK_nonneg : 0 ≤ K)
    (hLip : ∀ s ∈ Set.Icc x₀ x₂, ∀ u v : EuclideanSpace ℝ (Fin N),
      ‖G s u - G s v‖ ≤ K * ‖u - v‖)
    (v₀ : EuclideanSpace ℝ (Fin N)) :
    TendstoUniformlyOn
      (fun p x ↦ if x ≤ x₁ then
          extendedPicardIter A G x₀ (homogPropagator A x₀ v₀) p x
        else
          extendedPicardIter A G x₁
            (homogPropagator A x₁
              (extendedPicardIter A G x₀ (homogPropagator A x₀ v₀) p x₁)) p x)
      (extendedPicardLimit A G x₀ (homogPropagator A x₀ v₀))
      atTop (Set.Icc x₀ x₂) := by
  let nodes : Fin 3 → ℝ := ![x₀, x₁, x₂]
  have hmono : Monotone nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [nodes, hx₀₁.trans hx₁₂]
  have h_unif := tendstoUniformlyOn_segmentaryPicardApprox A hG_cont hK_nonneg nodes hmono
    (by simpa [nodes] using hLip) v₀
  refine h_unif.congr (Filter.Eventually.of_forall fun p x hx_mem ↦ ?_)
  dsimp only
  by_cases hx : x ≤ x₁
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn)]
    rw [segmentaryPicardApprox_eq_piece A G nodes hmono v₀ p 0 ⟨hx_mem.1, hx⟩, segmentaryPiece_def]
    simp [nodes]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx)]
    rw [segmentaryPicardApprox_eq_piece A G nodes hmono v₀ p 1 ⟨(not_le.mp hx).le, hx_mem.2⟩,
      segmentaryPiece_def]
    have h1 : segmentaryNodeVal A G nodes v₀ p (1 : Fin 2).castSucc =
        extendedPicardIter A G x₀ (homogPropagator A x₀ v₀) p x₁ := by
      have h_succ : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [h_succ, segmentaryNodeVal_succ]
      simp [nodes]
    rw [h1]
    rfl

end Papers.arxiv_2503_02856
