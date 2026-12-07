module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Peter Richtárik, "Shifted
   Compression Framework: Generalizations and Improvements", arXiv:2206.10452 (v1),
   https://arxiv.org/abs/2206.10452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_10452.Defs

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Distributed Meta-Algorithm (`DCGD-SHIFT`) and Stochastic Trajectory Unrolling

Distributed finite-sum differential calculus, parameter aggregates (`maxParam`, `minParam`),
local gradient mappings, the shifted gradient estimator `dcgdShiftEstimator` and `DCGD-SHIFT` step
(Algorithm 1), scalar and coupled Lyapunov contraction recursions (`gorbunov_unified_sgd_one_step`),
and infinite i.i.d. product-space trajectory lifting (`iidTraj`,
`integrable_and_integral_iidTraj_le`) from Shulgin and Richtárik, *Shifted Compression Framework:
Generalizations and Improvements* (`arXiv:2206.10452v1`), proved under standard Lean axioms.

## Main declarations

- **Distributed calculus & parameter aggregates**: `Papers.arxiv_2206_10452.maxParam`,
  `Papers.arxiv_2206_10452.minParam`, `Papers.arxiv_2206_10452.differentiable_finiteSumObj`,
  `Papers.arxiv_2206_10452.gradient_finiteSumObj`,
  `Papers.arxiv_2206_10452.bregmanDivergence_finiteSumObj`,
  `Papers.arxiv_2206_10452.isLSmooth_finiteSumObj_maxParam`,
  `Papers.arxiv_2206_10452.gradient_eq_zero_of_isMinOn_univ`.
- **Local gradient mapping & `DCGD-SHIFT` meta-algorithm**:
  `Papers.arxiv_2206_10452.localGradientMap`,
  `Papers.arxiv_2206_10452.norm_localGradientMap_sub_sq_le`,
  `Papers.arxiv_2206_10452.avg_norm_localGradientMap_sub_sq_le`,
  `Papers.arxiv_2206_10452.dcgdShiftEstimator`,
  `Papers.arxiv_2206_10452.dcgdShiftEstimator_eq_master_add_msg`,
  `Papers.arxiv_2206_10452.dcgdShiftStep`,
  `Papers.arxiv_2206_10452.memLp_dcgdShiftEstimator`,
  `Papers.arxiv_2206_10452.integral_dcgdShiftEstimator`,
  `Papers.arxiv_2206_10452.integral_norm_dcgdShiftEstimator_sub_grad_sq_le`,
  `Papers.arxiv_2206_10452.integral_norm_dcgdShiftEstimator_sub_opt_sq_le`,
  `Papers.arxiv_2206_10452.integral_norm_dcgdShiftStep_sub_sq_le`.
- **Linear recursions, Gorbunov-Hanzely-Richtárik coupled step & `iidTraj` lifting**:
  `Papers.arxiv_2206_10452.linear_recursion_unroll`,
  `Papers.arxiv_2206_10452.hom_linear_recursion_unroll`,
  `Papers.arxiv_2206_10452.gorbunov_unified_sgd_one_step`,
  `Papers.arxiv_2206_10452.iidTraj`,
  `Papers.arxiv_2206_10452.measurable_iidTraj`,
  `Papers.arxiv_2206_10452.integrable_and_integral_iidTraj_le`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10452v1`):
- Problem: `differentiable_finiteSumObj`, `gradient_finiteSumObj`,
  `bregmanDivergence_finiteSumObj`, `isLSmooth_finiteSumObj_maxParam`.
- Algorithm 1 & `\label{eq:grad_estimator}`: `dcgdShiftEstimator`,
  `dcgdShiftEstimator_eq_master_add_msg`, `dcgdShiftStep`.
- Unbiasedness & expected smoothness (`arxiv.tex:799-847`, `arxiv.tex:966-987`):
  `integral_dcgdShiftEstimator`, `integral_norm_dcgdShiftEstimator_sub_grad_sq_le`,
  `integral_norm_dcgdShiftEstimator_sub_opt_sq_le`, `integral_norm_dcgdShiftStep_sub_sq_le`.
- Local gradient mapping bound (`\label{eq:unroll_mapping}`, `arxiv.tex:1285-1301`):
  `localGradientMap`, `norm_localGradientMap_sub_sq_le`, `avg_norm_localGradientMap_sub_sq_le`.
- Coupled Lyapunov step (Gorbunov, Hanzely & Richtárik, AISTATS 2020, Theorem 4.1, cited at
  `arxiv.tex:948, 1017, 1034, 1075`): `gorbunov_unified_sgd_one_step`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream theorem notes.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped BigOperators ENNReal InnerProductSpace NNReal unitInterval

namespace Papers.arxiv_2206_10452

/-! ### Distributed Problem, Parameter Aggregates, and `DCGD-SHIFT` Meta-Algorithm -/

section DistributedMeta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Maximum $\max_{i \in [n]} v_i$ over workers `Fin n` (`n > 0` via `[NeZero n]`). -/
def maxParam {n : ℕ} [NeZero n] (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

theorem maxParam_def {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    maxParam v = Finset.univ.sup' Finset.univ_nonempty v := by rfl

theorem le_maxParam {n : ℕ} [NeZero n] (v : Fin n → ℝ) (i : Fin n) :
    v i ≤ maxParam v :=
  Finset.le_sup' v (Finset.mem_univ i)

theorem maxParam_le_iff {n : ℕ} [NeZero n] {v : Fin n → ℝ} {c : ℝ} :
    maxParam v ≤ c ↔ ∀ i : Fin n, v i ≤ c := by
  rw [maxParam_def, Finset.sup'_le_iff]
  simp

theorem maxParam_nonneg {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ maxParam v :=
  (hv 0).trans (le_maxParam v 0)

/-- Minimum $\min_{i \in [n]} v_i$ over workers `Fin n` (`n > 0` via `[NeZero n]`). -/
def minParam {n : ℕ} [NeZero n] (v : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

theorem minParam_def {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    minParam v = Finset.univ.inf' Finset.univ_nonempty v := by rfl

theorem minParam_le {n : ℕ} [NeZero n] (v : Fin n → ℝ) (i : Fin n) :
    minParam v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

theorem le_minParam_iff {n : ℕ} [NeZero n] {v : Fin n → ℝ} {c : ℝ} :
    c ≤ minParam v ↔ ∀ i : Fin n, c ≤ v i := by
  rw [minParam_def, Finset.le_inf'_iff]
  simp

theorem minParam_pos {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) :
    0 < minParam v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  rw [minParam_def, hi]
  exact hv i

omit [CompleteSpace H] in
/-- Differentiability of the distributed finite-sum objective
$f(x) = \frac{1}{n}\sum_{i=1}^n f_i(x)$ (`TauCeti.finiteSumObj`). -/
theorem differentiable_finiteSumObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (TauCeti.finiteSumObj f) := by
  intro x
  rw [funext (TauCeti.finiteSumObj_def f)]
  exact (DifferentiableAt.fun_sum fun i _ ↦ hf i x).const_mul (n : ℝ)⁻¹

/-- Gradient of the distributed objective:
$\nabla f(x) = \frac{1}{n}\sum_{i=1}^n \nabla f_i(x)$. -/
theorem gradient_finiteSumObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : H) :
    gradient (TauCeti.finiteSumObj f) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x := by
  rw [funext (TauCeti.finiteSumObj_def f)]
  exact PaperLib.Optimization.gradient_avg f (fun i ↦ hf i x)

/-- Bregman divergence of the distributed objective averages local Bregman divergences:
$D_f(x, y) = \frac{1}{n}\sum_{i=1}^n D_{f_i}(x, y)$. -/
theorem bregmanDivergence_finiteSumObj {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x y : H) :
    bregmanDivergence (TauCeti.finiteSumObj f) x y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence (f i) x y := by
  have hdf : Differentiable ℝ (TauCeti.finiteSumObj f) := differentiable_finiteSumObj hf
  rw [bregmanDivergence_eq_sub_inner_grad hdf, gradient_finiteSumObj hf y,
    TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def, real_inner_smul_left, sum_inner]
  simp_rw [bregmanDivergence_eq_sub_inner_grad (hf _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- Global $L_{\max}$-smoothness of `TauCeti.finiteSumObj f` from local $L_i$-smoothness. -/
theorem isLSmooth_finiteSumObj_maxParam {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    {f : Fin n → H → ℝ} (hsmooth : ∀ i, IsLSmooth (L i) (f i)) :
    IsLSmooth (maxParam L) (TauCeti.finiteSumObj f) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [isLSmooth_iff]
  refine ⟨maxParam_nonneg (fun i ↦ (hsmooth i).nonneg),
    differentiable_finiteSumObj (fun i ↦ (hsmooth i).differentiable), fun x y ↦ ?_⟩
  rw [TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def,
    gradient_finiteSumObj (fun i ↦ (hsmooth i).differentiable) y, real_inner_smul_left, sum_inner]
  have hsum : ∑ i : Fin n, f i x ≤
      ∑ i : Fin n, (f i y + ⟪gradient (f i) y, x - y⟫_ℝ + maxParam L / 2 * ‖x - y‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact ((hsmooth i).mono (le_maxParam L i)).quad_upper x y
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hmul
  have havg : (n : ℝ)⁻¹ * ((n : ℝ) * (maxParam L / 2 * ‖x - y‖ ^ 2)) =
      maxParam L / 2 * ‖x - y‖ ^ 2 := by
    field_simp [hn_pos.ne']
  linarith

/-- First-order optimality $\nabla f(x^\star) = 0$ at any global minimizer $x^\star$. -/
theorem gradient_eq_zero_of_isMinOn_univ {f : H → ℝ} (hf : Differentiable ℝ f)
    {xStar : H} (hmin : IsMinOn f univ xStar) :
    gradient f xStar = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • gradient f xStar)
  have hloc : IsLocalMin φ 0 :=
    (Filter.Eventually.of_forall fun t ↦ by
      simpa [φ] using hmin (mem_univ (xStar + t • gradient f xStar)))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • gradient f xStar) (gradient f xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient f xStar)).const_add xStar
  have hd : HasDerivAt φ (‖gradient f xStar‖ ^ 2) 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ (gradient f xStar))
        (xStar + (0 : ℝ) • gradient f xStar) := by
      simpa only [zero_smul, add_zero] using
        hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf xStar).hasGradientAt
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using
      HasFDerivAt.comp_hasDerivAt 0 hf0 hpath
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (IsLocalMin.hasDerivAt_eq_zero hloc hd))

/-- Local gradient mapping $\mathcal{T}_i(x) = x - \gamma \nabla f_i(x)$ used in `GDCI` and
`VR-GDCI` (`arxiv.tex:1141`, `arxiv.tex:1250`). -/
noncomputable def localGradientMap (f : H → ℝ) (γ : ℝ) (x : H) : H :=
  x - γ • gradient f x

theorem localGradientMap_def (f : H → ℝ) (γ : ℝ) (x : H) :
    localGradientMap f γ x = x - γ • gradient f x := by rfl

@[simp, grind =]
theorem localGradientMap_apply (f : H → ℝ) (γ : ℝ) (x : H) :
    localGradientMap f γ x = x - γ • gradient f x := by rfl

/-- Squared distance bound for a convex $L_i$-smooth local gradient mapping (`arxiv.tex:1287-1298`):
$\|\mathcal{T}_i(x) - \mathcal{T}_i(y)\|^2 \le \|x - y\|^2 - 2\gamma(1 - \gamma L_i) D_{f_i}(x,y)$
whenever $\gamma \ge 0$. -/
theorem norm_localGradientMap_sub_sq_le {L γ : ℝ} {f : H → ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : IsLSmooth L f) (hγ : 0 ≤ γ) (x y : H) :
    ‖localGradientMap f γ x - localGradientMap f γ y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * γ * (1 - γ * L) * bregmanDivergence f x y := by
  have hsub : localGradientMap f γ x - localGradientMap f γ y =
      (x - y) - γ • (gradient f x - gradient f y) := by
    simp only [localGradientMap_apply, smul_sub]
    abel
  have hcomm : ⟪x - y, gradient f x - gradient f y⟫_ℝ =
      ⟪gradient f x - gradient f y, x - y⟫_ℝ := real_inner_comm _ _
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
    hcomm]
  have hbreg1 := bregman_strongConvex_ineq (strongConvexOn_zero.mpr hconv) hsmooth.differentiable
    x y
  simp only [zero_div, zero_mul, add_zero] at hbreg1
  have hbreg2 := bregman_smooth_ineq hconv hsmooth x y
  nlinarith [sq_nonneg γ]

/-- Distributed average bound for local gradient mappings (`\label{eq:unroll_mapping}`,
`arxiv.tex:1285-1301`): when each $f_i$ is convex and $L_i$-smooth and the average $f$ is
$\mu$-strongly convex,
$\frac{1}{n}\sum_{i=1}^n \|\mathcal{T}_i(x) - \mathcal{T}_i(y)\|^2 \le
(1 - \gamma\mu)\|x - y\|^2 - 2\gamma(1 - \gamma L_{\max}) D_f(x, y)$. -/
theorem avg_norm_localGradientMap_sub_sq_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} {μ γ : ℝ}
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f)) (hγ : 0 ≤ γ) (x y : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖localGradientMap (f i) γ x - localGradientMap (f i) γ y‖ ^ 2 ≤
      (1 - γ * μ) * ‖x - y‖ ^ 2 -
        2 * γ * (1 - γ * maxParam L) * bregmanDivergence (TauCeti.finiteSumObj f) x y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdf : Differentiable ℝ (TauCeti.finiteSumObj f) :=
    differentiable_finiteSumObj (fun i ↦ (hsmooth i).differentiable)
  have hexp : ∀ i : Fin n,
      ‖localGradientMap (f i) γ x - localGradientMap (f i) γ y‖ ^ 2 ≤
        ‖x - y‖ ^ 2 - 2 * γ * ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ +
          γ ^ 2 * (2 * L i * bregmanDivergence (f i) x y) := fun i ↦ by
    have hsub : localGradientMap (f i) γ x - localGradientMap (f i) γ y =
        (x - y) - γ • (gradient (f i) x - gradient (f i) y) := by
      simp only [localGradientMap_apply, smul_sub]
      abel
    have hcomm : ⟪x - y, gradient (f i) x - gradient (f i) y⟫_ℝ =
        ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ := real_inner_comm _ _
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow,
      hcomm]
    nlinarith [bregman_smooth_ineq (hconv i) (hsmooth i) x y, sq_nonneg γ]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hexp i
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  have hinner_avg :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ =
        ⟪gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y, x - y⟫_ℝ := by
    rw [gradient_finiteSumObj (fun i ↦ (hsmooth i).differentiable) x,
      gradient_finiteSumObj (fun i ↦ (hsmooth i).differentiable) y, ← smul_sub,
      real_inner_smul_left, ← Finset.sum_sub_distrib, sum_inner]
  have hbreg_sc := bregman_strongConvex_ineq hf_sc hdf x y
  have hbreg_max :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * L i * bregmanDivergence (f i) x y) ≤
        2 * maxParam L * bregmanDivergence (TauCeti.finiteSumObj f) x y := by
    rw [bregmanDivergence_finiteSumObj (fun i ↦ (hsmooth i).differentiable) x y]
    have hpt : ∑ i : Fin n, (2 * L i * bregmanDivergence (f i) x y) ≤
        ∑ i : Fin n, (2 * maxParam L * bregmanDivergence (f i) x y) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn := bregmanDivergence_nonneg_of_convexOn (hconv i) (hsmooth i).differentiable x y
      nlinarith [le_maxParam L i]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * L i * bregmanDivergence (f i) x y)
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * maxParam L * bregmanDivergence (f i) x y) :=
          mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hn_pos.le)
      _ = 2 * maxParam L * ((n : ℝ)⁻¹ * ∑ i : Fin n, bregmanDivergence (f i) x y) := by
          rw [← Finset.mul_sum]
          ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hmul
  have h1 : (n : ℝ)⁻¹ * ((n : ℝ) * ‖x - y‖ ^ 2 -
      2 * γ * ∑ i : Fin n, ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ +
      γ ^ 2 * ∑ i : Fin n, 2 * L i * bregmanDivergence (f i) x y) =
      ‖x - y‖ ^ 2 - 2 * γ * ((n : ℝ)⁻¹ *
        ∑ i : Fin n, ⟪gradient (f i) x - gradient (f i) y, x - y⟫_ℝ) +
      γ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, 2 * L i * bregmanDivergence (f i) x y) := by
    field_simp [hn_pos.ne']
  rw [h1, hinner_avg] at hmul
  have hbreg_avg :
      2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x y + γ * μ * ‖x - y‖ ^ 2 ≤
        2 * γ * ⟪gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) y,
          x - y⟫_ℝ := by
    have hmul' := mul_le_mul_of_nonneg_left hbreg_sc (by linarith : 0 ≤ 2 * γ)
    linarith
  have hsq_bound :
      γ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, 2 * L i * bregmanDivergence (f i) x y) ≤
        γ ^ 2 * (2 * maxParam L * bregmanDivergence (TauCeti.finiteSumObj f) x y) :=
    mul_le_mul_of_nonneg_left hbreg_max (sq_nonneg γ)
  linarith

/-- Aggregated shifted gradient estimator (`\label{eq:grad_estimator}`, Algorithm 1 lines 7, 11–12):
$g_h(x) = \frac{1}{n}\sum_{i=1}^n (h_i + \mathcal{Q}_i(\nabla f_i(x) - h_i))$. -/
noncomputable def dcgdShiftEstimator {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (h : Fin n → H) (ξ : ∀ i, Ξ i) (x : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (h i + Q i (ξ i) (gradient (f i) x - h i))

theorem dcgdShiftEstimator_def {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (h : Fin n → H) (ξ : ∀ i, Ξ i) (x : H) :
    dcgdShiftEstimator Q f h ξ x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (h i + Q i (ξ i) (gradient (f i) x - h i)) := by rfl

@[simp, grind =]
theorem dcgdShiftEstimator_apply {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (h : Fin n → H) (ξ : ∀ i, Ξ i) (x : H) :
    dcgdShiftEstimator Q f h ξ x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (h i + Q i (ξ i) (gradient (f i) x - h i)) := by rfl

/-- Equivalent server-aggregation form of Algorithm 1 (`\label{alg:dcgd_shift}`, lines 2, 11–12,
14): $g^k = h^k + m^k$, where $h^k = \frac{1}{n}\sum_i h_i^k$ and
$m^k = \frac{1}{n}\sum_i \mathcal{Q}_i(\nabla f_i(x^k) - h_i^k)$. -/
theorem dcgdShiftEstimator_eq_master_add_msg {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (h : Fin n → H) (ξ : ∀ i, Ξ i) (x : H) :
    dcgdShiftEstimator Q f h ξ x =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, h i) +
        ((n : ℝ)⁻¹ • ∑ i : Fin n, Q i (ξ i) (gradient (f i) x - h i)) := by
  rw [dcgdShiftEstimator_apply, Finset.sum_add_distrib, smul_add]

/-- One gradient-descent step of `DCGD-SHIFT` (Algorithm 1, line 13):
$x^{k+1} = x^k - \gamma g_h(x^k)$. -/
noncomputable def dcgdShiftStep {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H)
    (ξ : ∀ i, Ξ i) (x : H) : H :=
  x - γ • dcgdShiftEstimator Q f h ξ x

theorem dcgdShiftStep_def {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H)
    (ξ : ∀ i, Ξ i) (x : H) :
    dcgdShiftStep Q f γ h ξ x = x - γ • dcgdShiftEstimator Q f h ξ x := by rfl

@[simp, grind =]
theorem dcgdShiftStep_apply {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H)
    (ξ : ∀ i, Ξ i) (x : H) :
    dcgdShiftStep Q f γ h ξ x = x - γ • dcgdShiftEstimator Q f h ξ x := by rfl

/-- $L^2(\bigotimes_i \mu_i)$ membership of `dcgdShiftEstimator` for independent unbiased
compressors $\mathcal{Q}_i \in \mathbb{U}(\omega_i)$. -/
theorem memLp_dcgdShiftEstimator {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) (ω i))
    (f : Fin n → H → ℝ) (h : Fin n → H) (x : H) :
    MemLp (fun ξ : ∀ i, Ξ i ↦ dcgdShiftEstimator Q f h ξ x) 2 (Measure.pi μ) := by
  refine (memLp_finsetSum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
  have hcomp : MemLp (fun ξ : ∀ i, Ξ i ↦ Q i (ξ i) (gradient (f i) x - h i)) 2 (Measure.pi μ) :=
    ((hQ i).memLp_apply (gradient (f i) x - h i)).comp_measurePreserving
      (measurePreserving_eval μ i)
  exact (memLp_const (h i)).add hcomp

/-- Unbiasedness of `dcgdShiftEstimator` (`arxiv.tex:799`, Lemma 4(1)):
$\mathbb{E}[g_h(x)] = \nabla f(x)$. -/
theorem integral_dcgdShiftEstimator {n : ℕ} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) (ω i))
    {f : Fin n → H → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) (h : Fin n → H) (x : H) :
    ∫ ξ, dcgdShiftEstimator Q f h ξ x ∂(Measure.pi μ) =
      gradient (TauCeti.finiteSumObj f) x := by
  have hint_term : ∀ i : Fin n,
      Integrable (fun ξ : ∀ j, Ξ j ↦ h i + Q i (ξ i) (gradient (f i) x - h i)) (Measure.pi μ) := by
    intro i
    have hcomp : MemLp (fun ξ : ∀ j, Ξ j ↦ Q i (ξ i) (gradient (f i) x - h i)) 2 (Measure.pi μ) :=
      ((hQ i).memLp_apply (gradient (f i) x - h i)).comp_measurePreserving
        (measurePreserving_eval μ i)
    exact ((memLp_const (h i)).add hcomp).integrable one_le_two
  change ∫ ξ, (n : ℝ)⁻¹ • ∑ i : Fin n, (h i + Q i (ξ i) (gradient (f i) x - h i))
    ∂(Measure.pi μ) = _
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i,
    gradient_finiteSumObj hf x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp_int : Integrable (fun ξ : ∀ j, Ξ j ↦ Q i (ξ i) (gradient (f i) x - h i))
      (Measure.pi μ) :=
    (((hQ i).memLp_apply (gradient (f i) x - h i)).comp_measurePreserving
      (measurePreserving_eval μ i)).integrable one_le_two
  rw [integral_add (integrable_const (h i)) hcomp_int, integral_const, probReal_univ, one_smul,
    integral_comp_eval ((hQ i).aestronglyMeasurable (gradient (f i) x - h i)),
    (hQ i).integral_eq (gradient (f i) x - h i), add_sub_cancel]

/-- Exact variance of `dcgdShiftEstimator` for heterogeneous independent compressors
$\mathcal{Q}_i \in \mathbb{U}(\omega_i)$ (`arxiv.tex:813-825`):
$\mathbb{E}[\|g_h(x) - \nabla f(x)\|^2] \le \frac{1}{n^2}\sum_{i=1}^n \omega_i \|\nabla f_i(x) -
h_i\|^2$. -/
theorem integral_norm_dcgdShiftEstimator_sub_grad_sq_le {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) (ω i))
    {f : Fin n → H → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) (h : Fin n → H) (x : H) :
    ∫ ξ, ‖dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) x‖ ^ 2
        ∂(Measure.pi μ) ≤
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ‖gradient (f i) x - h i‖ ^ 2 := by
  let P : Measure (∀ i, Ξ i) := Measure.pi μ
  let u : Fin n → H := fun i ↦ gradient (f i) x - h i
  let b : Fin n → (∀ i, Ξ i) → H := fun i ξ ↦ Q i (ξ i) (u i) - u i
  have hb_mem : ∀ i : Fin n, MemLp (b i) 2 P := fun i ↦
    ((hQ i).memLp_sub (u i)).comp_measurePreserving (measurePreserving_eval μ i)
  have hb_zero : ∀ i : Fin n, ∫ ξ, b i ξ ∂P = 0 := fun i ↦
    (integral_comp_eval ((hQ i).memLp_sub (u i)).aestronglyMeasurable).trans
      ((hQ i).integral_sub_eq_zero (u i))
  have hcross : ∀ {i j : Fin n}, i ≠ j → ∫ ξ, ⟪b i ξ, b j ξ⟫_ℝ ∂P = 0 := by
    intro i j hij
    have hind : (fun ξ : ∀ k, Ξ k ↦ ξ i) ⟂ᵢ[P] (fun ξ ↦ ξ j) :=
      (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij
    have hint_i : Integrable (fun z ↦ Q i z (u i) - u i) (P.map (Function.eval i)) := by
      rw [(measurePreserving_eval μ i).map_eq]
      exact (hQ i).integrable_sub (u i)
    have hint_j : Integrable (fun z ↦ Q j z (u j) - u j) (P.map (Function.eval j)) := by
      rw [(measurePreserving_eval μ j).map_eq]
      exact (hQ j).integrable_sub (u j)
    have hbilin := hind.integral_bilin_comp_comp
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      hint_i hint_j (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
    dsimp only [P] at hbilin
    simp only [innerSL_apply_apply ℝ] at hbilin
    change ∫ ξ, ⟪b i ξ, b j ξ⟫_ℝ ∂(Measure.pi μ) = 0
    rw [hbilin, hb_zero i, hb_zero j, inner_zero_left]
  have hinner_int : ∀ i j : Fin n, Integrable (fun ξ ↦ ⟪b i ξ, b j ξ⟫_ℝ) P := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hb_mem i) (hb_mem j))
  have herr_eq : ∀ ξ : ∀ i, Ξ i,
      dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) x =
        (n : ℝ)⁻¹ • ∑ i : Fin n, b i ξ := fun ξ ↦ by
    rw [dcgdShiftEstimator_apply, gradient_finiteSumObj hf x, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b, u]
    abel
  have hnorm_expand : ∀ ξ : ∀ i, Ξ i,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, b i ξ‖ ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪b i ξ, b j ξ⟫_ℝ := fun ξ ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  simp_rw [herr_eq, hnorm_expand]
  change ∫ ξ, ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ⟪b i ξ, b j ξ⟫_ℝ ∂P ≤ _
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hinner_int i j]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr (sq_nonneg _))
  rw [integral_finsetSum Finset.univ fun j _ ↦ hinner_int i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hcross hji.symm) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [real_inner_self_eq_norm_sq]
  have hcomp_int :
      ∫ ξ, ‖b i ξ‖ ^ 2 ∂P = ∫ z, ‖Q i z (u i) - u i‖ ^ 2 ∂(μ i) :=
    integral_comp_eval (((hQ i).memLp_sub (u i)).aestronglyMeasurable.norm.pow 2)
  rw [hcomp_int]
  exact (hQ i).integral_norm_sub_sq_le (u i)

/-- Expected Smoothness / variance-plus-Bregman bound (`arxiv.tex:826-847`, Lemma 4(2)):
if each $f_i$ is convex and $L_i$-smooth and $f$ is $L$-smooth with $\nabla f(x^\star) = 0$, then
$\mathbb{E}[\|g_h(x) - \nabla f(x^\star)\|^2] \le
2\left(\frac{2}{n}\max_i(\omega_i L_i) + L\right) D_f(x, x^\star) +
\frac{2}{n^2}\sum_{i=1}^n \omega_i \|h_i - \nabla f_i(x^\star)\|^2$. -/
theorem integral_norm_dcgdShiftEstimator_sub_opt_sq_le {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω L : Fin n → ℝ} {Lf : ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) (ω i)) (hω : ∀ i, 0 ≤ ω i)
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (h : Fin n → H) (x xStar : H) :
    ∫ ξ, ‖dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2
        ∂(Measure.pi μ) ≤
      2 * (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + Lf) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  have hf_conv : ConvexOn ℝ univ (TauCeti.finiteSumObj f) := TauCeti.convexOn_finiteSumObj hconv
  have hmem := memLp_dcgdShiftEstimator hQ f h x
  have hmean := integral_dcgdShiftEstimator hQ hdf h x
  rw [integral_norm_sub_sq_eq_variance_add hmem (gradient (TauCeti.finiteSumObj f) xStar), hmean]
  have hvar := integral_norm_dcgdShiftEstimator_sub_grad_sq_le hQ hdf h x
  have hgrad_f := bregman_smooth_ineq hf_conv hf_smooth x xStar
  have hsum_bound :
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ‖gradient (f i) x - h i‖ ^ 2 ≤
        4 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
    have hpt : ∀ i : Fin n,
        ω i * ‖gradient (f i) x - h i‖ ^ 2 ≤
          4 * maxParam (fun j ↦ ω j * L j) * bregmanDivergence (f i) x xStar +
            2 * ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := fun i ↦ by
      have hsplit : gradient (f i) x - h i =
          (gradient (f i) x - gradient (f i) xStar) - (h i - gradient (f i) xStar) := by abel
      have htri : ‖gradient (f i) x - h i‖ ^ 2 ≤
          2 * ‖gradient (f i) x - gradient (f i) xStar‖ ^ 2 +
            2 * ‖h i - gradient (f i) xStar‖ ^ 2 := by
        rw [hsplit]
        exact norm_sub_sq_le_two_mul _ _
      have hsm := bregman_smooth_ineq (hconv i) (hsmooth i) x xStar
      have hbreg_nn := bregmanDivergence_nonneg_of_convexOn (hconv i) (hdf i) x xStar
      have hmax := le_maxParam (fun j ↦ ω j * L j) i
      have h1 : ω i * ‖gradient (f i) x - h i‖ ^ 2 ≤
          2 * (ω i * L i) * (2 * bregmanDivergence (f i) x xStar) +
            2 * ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
        nlinarith [hω i]
      nlinarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul
    have hrhs :
        ((n : ℝ) ^ 2)⁻¹ *
            (4 * maxParam (fun j ↦ ω j * L j) * ∑ i : Fin n, bregmanDivergence (f i) x xStar +
              ∑ i : Fin n, 2 * ω i * ‖h i - gradient (f i) xStar‖ ^ 2) =
          4 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) *
              bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
            2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
      rw [bregmanDivergence_finiteSumObj hdf x xStar]
      have h2sum : ∑ i : Fin n, 2 * ω i * ‖h i - gradient (f i) xStar‖ ^ 2 =
          2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2sum]
      field_simp [hn_pos.ne']
    linarith
  have hgrad_rhs :
      2 * (2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + Lf) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar =
        4 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          2 * Lf * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by ring
  linarith [hvar, hgrad_f, hsum_bound, hgrad_rhs]

/-- Conditional one-step distance recursion for `dcgdShiftStep`: for any $x, x^\star \in H$ with
$\nabla f(x^\star) = 0$ and $\mu$-strongly convex $f$,
$\mathbb{E}[\|x - \gamma g_h(x) - x^\star\|^2] \le (1 - \gamma\mu)\|x - x^\star\|^2 -
2\gamma D_f(x, x^\star) + \gamma^2 \mathbb{E}[\|g_h(x) - \nabla f(x^\star)\|^2]$. -/
theorem integral_norm_dcgdShiftStep_sub_sq_le {n : ℕ}
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω : Fin n → ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) (ω i))
    {f : Fin n → H → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    {μ γ : ℝ} (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f)) (hγ : 0 ≤ γ)
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (h : Fin n → H) (x : H) :
    ∫ ξ, ‖dcgdShiftStep Q f γ h ξ x - xStar‖ ^ 2 ∂(Measure.pi μP) ≤
      (1 - γ * μ) * ‖x - xStar‖ ^ 2 - 2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        γ ^ 2 * ∫ ξ, ‖dcgdShiftEstimator Q f h ξ x -
          gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂(Measure.pi μP) := by
  let P : Measure (∀ i, Ξ i) := Measure.pi μP
  have hdf : Differentiable ℝ (TauCeti.finiteSumObj f) := differentiable_finiteSumObj hf
  have hg_star : gradient (TauCeti.finiteSumObj f) xStar = 0 :=
    gradient_eq_zero_of_isMinOn_univ hdf hxStar
  have hmem_est := memLp_dcgdShiftEstimator hQ f h x
  have hmem_diff : MemLp (fun ξ ↦ dcgdShiftEstimator Q f h ξ x -
      gradient (TauCeti.finiteSumObj f) xStar) 2 P :=
    hmem_est.sub (memLp_const _)
  have hint_diff : Integrable (fun ξ ↦ dcgdShiftEstimator Q f h ξ x -
      gradient (TauCeti.finiteSumObj f) xStar) P :=
    hmem_diff.integrable one_le_two
  have hint1 : Integrable (fun _ : ∀ i, Ξ i ↦ ‖x - xStar‖ ^ 2) P := integrable_const _
  have hint2 : Integrable (fun ξ ↦ 2 * γ * ⟪x - xStar,
      dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar⟫_ℝ) P :=
    (hint_diff.const_inner (x - xStar)).const_mul (2 * γ)
  have hint3 : Integrable (fun ξ ↦ γ ^ 2 * ‖dcgdShiftEstimator Q f h ξ x -
      gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hmem_diff.aestronglyMeasurable).mp hmem_diff).const_mul
      (γ ^ 2)
  have hexp : ∀ ξ, ‖dcgdShiftStep Q f γ h ξ x - xStar‖ ^ 2 =
      (‖x - xStar‖ ^ 2 - 2 * γ * ⟪x - xStar,
        dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar⟫_ℝ) +
      γ ^ 2 * ‖dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 := by
    intro ξ
    have hstep : dcgdShiftStep Q f γ h ξ x - xStar =
        (x - xStar) - γ • (dcgdShiftEstimator Q f h ξ x -
          gradient (TauCeti.finiteSumObj f) xStar) := by
      rw [dcgdShiftStep_apply, hg_star, sub_zero]
      abel
    rw [hstep, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ, mul_pow]
    ring
  simp_rw [hexp]
  change ∫ ξ, (‖x - xStar‖ ^ 2 - 2 * γ * ⟪x - xStar,
      dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar⟫_ℝ) +
      γ ^ 2 * ‖dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂P ≤
    (1 - γ * μ) * ‖x - xStar‖ ^ 2 - 2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
      γ ^ 2 * ∫ ξ, ‖dcgdShiftEstimator Q f h ξ x -
        gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂P
  have hint12 : Integrable (fun ξ ↦ ‖x - xStar‖ ^ 2 - 2 * γ * ⟪x - xStar,
      dcgdShiftEstimator Q f h ξ x - gradient (TauCeti.finiteSumObj f) xStar⟫_ℝ) P :=
    hint1.sub hint2
  have hcomm :
      ⟪x - xStar, gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) xStar⟫_ℝ =
        ⟪gradient (TauCeti.finiteSumObj f) x - gradient (TauCeti.finiteSumObj f) xStar,
          x - xStar⟫_ℝ := real_inner_comm _ _
  rw [integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_inner hint_diff (x - xStar),
    integral_sub (hmem_est.integrable one_le_two) (integrable_const _),
    integral_dcgdShiftEstimator hQ hf h x, integral_const, probReal_univ, one_smul,
    integral_const_mul, hcomm]
  have hbreg := bregman_strongConvex_ineq hf_sc hdf x xStar
  nlinarith

/-- Unrolling a scalar linear-plus-constant contraction recursion
$a_{k+1} \le (1 - c) a_k + B$ (`c > 0`):
$a_k \le (1 - c)^k a_0 + \frac{B}{c}$. -/
theorem linear_recursion_unroll {a : ℕ → ℝ} {c B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hB : 0 ≤ B)
    (hstep : ∀ k : ℕ, a (k + 1) ≤ (1 - c) * a k + B) (k : ℕ) :
    a k ≤ (1 - c) ^ k * a 0 + B / c := by
  have hgeom : ∀ m : ℕ, a m ≤ (1 - c) ^ m * a 0 + B * ∑ j ∈ Finset.range m, (1 - c) ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
      have hsum_step : (1 - c) * ∑ j ∈ Finset.range m, (1 - c) ^ j + 1 =
          ∑ j ∈ Finset.range (m + 1), (1 - c) ^ j := by
        rw [Finset.mul_sum]
        simp_rw [← pow_succ']
        rw [Finset.sum_range_succ' (fun j ↦ (1 - c) ^ j) m, pow_zero]
      calc a (m + 1)
          ≤ (1 - c) * a m + B := hstep m
        _ ≤ (1 - c) * ((1 - c) ^ m * a 0 + B * ∑ j ∈ Finset.range m, (1 - c) ^ j) + B := by
            linarith [mul_le_mul_of_nonneg_left ih h1c]
        _ = (1 - c) ^ (m + 1) * a 0 +
              B * ((1 - c) * ∑ j ∈ Finset.range m, (1 - c) ^ j + 1) := by ring
        _ = (1 - c) ^ (m + 1) * a 0 + B * ∑ j ∈ Finset.range (m + 1), (1 - c) ^ j := by
            rw [hsum_step]
  have hsum_le : ∑ j ∈ Finset.range k, (1 - c) ^ j ≤ 1 / c := by
    have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    have hpow_nn : 0 ≤ (1 - c) ^ k := pow_nonneg h1c k
    have htel : c * ∑ j ∈ Finset.range k, (1 - c) ^ j = 1 - (1 - c) ^ k := by
      have h := geom_sum_mul_neg (1 - c) k
      linarith
    rw [le_div_iff₀ hc, mul_comm]
    linarith
  have hBc : B * ∑ j ∈ Finset.range k, (1 - c) ^ j ≤ B * (1 / c) :=
    mul_le_mul_of_nonneg_left hsum_le hB
  rw [mul_one_div] at hBc
  exact (hgeom k).trans (add_le_add_right hBc ((1 - c) ^ k * a 0))

/-- Unrolling a homogeneous scalar contraction $a_{k+1} \le \rho a_k$ (`0 ≤ ρ`):
$a_k \le \rho^k a_0$. -/
theorem hom_linear_recursion_unroll {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k : ℕ, a (k + 1) ≤ ρ * a k) (k : ℕ) :
    a k ≤ ρ ^ k * a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a (k + 1) ≤ ρ * a k := hstep k
      _ ≤ ρ * (ρ ^ k * a 0) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * a 0 := by ring

/-- Coupled two-sequence Lyapunov contraction (`Gorbunov, Hanzely & Richtárik, AISTATS 2020,
Theorem 4.1`, cited at `arxiv.tex:948`, `arxiv.tex:1017`, `arxiv.tex:1034`, `arxiv.tex:1075`):
if one-step expectations satisfy
$R_+ \le (1 - \gamma\mu) R - 2\gamma D + \gamma^2 (2 A D + B S_k)$ and
$S_{\mathrm{next}} \le (1 - \theta) S_k + 2 C D$ with $0 \le \gamma$, $0 < M$, $0 \le D$, and
$\gamma (A + M C) \le 1$, then
$R_+ + M \gamma^2 S_{\mathrm{next}} \le
\max(1 - \gamma\mu, 1 - \theta + B / M) (R + M \gamma^2 S_k)$. -/
theorem gorbunov_unified_sgd_one_step {R R_next S_k S_next D γ μ A B θ C M : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S_k) (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hM : 0 < M)
    (hstep_R : R_next ≤ (1 - γ * μ) * R - 2 * γ * D + γ ^ 2 * (2 * A * D + B * S_k))
    (hstep_S : S_next ≤ (1 - θ) * S_k + 2 * C * D)
    (hγ_bound : γ * (A + M * C) ≤ 1) :
    R_next + M * γ ^ 2 * S_next ≤
      max (1 - γ * μ) (1 - θ + B / M) * (R + M * γ ^ 2 * S_k) := by
  have hcomb : R_next + M * γ ^ 2 * S_next ≤
      (1 - γ * μ) * R + (1 - θ + B / M) * (M * γ ^ 2 * S_k) -
        2 * γ * (1 - γ * (A + M * C)) * D := by
    have hS_scaled : M * γ ^ 2 * S_next ≤ M * γ ^ 2 * ((1 - θ) * S_k + 2 * C * D) :=
      mul_le_mul_of_nonneg_left hstep_S (by positivity)
    have hB : γ ^ 2 * B * S_k + M * γ ^ 2 * ((1 - θ) * S_k) =
        (1 - θ + B / M) * (M * γ ^ 2 * S_k) := by
      field_simp [hM.ne']
      ring
    have halg : (1 - γ * μ) * R - 2 * γ * D + γ ^ 2 * (2 * A * D + B * S_k) +
        M * γ ^ 2 * ((1 - θ) * S_k + 2 * C * D) =
        (1 - γ * μ) * R + (1 - θ + B / M) * (M * γ ^ 2 * S_k) -
          2 * γ * (1 - γ * (A + M * C)) * D := by
      linarith
    linarith [hstep_R, hS_scaled, halg]
  have hD_term : 0 ≤ 2 * γ * (1 - γ * (A + M * C)) * D :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hγ_bound)) hD
  have h1 : (1 - γ * μ) * R ≤ max (1 - γ * μ) (1 - θ + B / M) * R :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hR
  have h2 : (1 - θ + B / M) * (M * γ ^ 2 * S_k) ≤
      max (1 - γ * μ) (1 - θ + B / M) * (M * γ ^ 2 * S_k) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

end DistributedMeta

/-! ### Stochastic Trajectory Lifting on Infinite i.i.d. Product Spaces -/

section StochasticTraj

/-- Trajectory induced by a deterministic state transition `step : S → Ξ → S` driven by an
infinite sequence of step noises `ω : ℕ → Ξ`. -/
def iidTraj {S Ξ : Type*} (step : S → Ξ → S) (s₀ : S) : ℕ → (ℕ → Ξ) → S
  | 0, _ => s₀
  | k + 1, ω => step (iidTraj step s₀ k ω) (ω k)

theorem iidTraj_zero {S Ξ : Type*} (step : S → Ξ → S) (s₀ : S) (ω : ℕ → Ξ) :
    iidTraj step s₀ 0 ω = s₀ := by rfl

theorem iidTraj_succ {S Ξ : Type*} (step : S → Ξ → S) (s₀ : S) (k : ℕ) (ω : ℕ → Ξ) :
    iidTraj step s₀ (k + 1) ω = step (iidTraj step s₀ k ω) (ω k) := by rfl

private theorem measurable_iidTraj_prefix {S Ξ : Type*} [MeasurableSpace S] [MeasurableSpace Ξ]
    {step : S → Ξ → S} (hstep : Measurable (Function.uncurry step)) (s₀ : S) :
    ∀ k : ℕ, ∃ f : ((i : Finset.range k) → Ξ) → S,
      Measurable f ∧ ∀ ω : ℕ → Ξ, iidTraj step s₀ k ω = f ((Finset.range k).restrict ω)
  | 0 => ⟨fun _ ↦ s₀, measurable_const, fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨fk, hfk_meas, hfk⟩ := measurable_iidTraj_prefix hstep s₀ k
      have hproj1 : Measurable (fun p : (i : Finset.range (k + 1)) → Ξ ↦
          fk fun i : Finset.range k ↦ p ⟨i.1, Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
        hfk_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      have hproj2 : Measurable (fun p : (i : Finset.range (k + 1)) → Ξ ↦
          p ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩) :=
        measurable_pi_apply _
      refine ⟨fun p ↦ step (fk fun i ↦ p ⟨i.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)
        (p ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩),
        hstep.comp (hproj1.prodMk hproj2), fun ω ↦ ?_⟩
      rw [iidTraj_succ, hfk ω]
      rfl

private theorem measurePreserving_restrict_prod_eval {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → Ξ ↦ ((Finset.range k).restrict ω, ω k))
      (Measure.infinitePi fun _ : ℕ ↦ ν)
      ((Measure.pi fun _ : Finset.range k ↦ ν).prod ν) := by
  let s : Finset ℕ := Finset.range k
  have hk_not : k ∉ s := Finset.notMem_range_self
  have hdj : Disjoint s {k} := Finset.disjoint_singleton_right.mpr hk_not
  have h1 :
      MeasurePreserving (s ∪ {k}).restrict (Measure.infinitePi fun _ : ℕ ↦ ν)
        (Measure.pi fun _ : ↥(s ∪ {k}) ↦ ν) := by
    refine ⟨(s ∪ {k}).measurable_restrict, ?_⟩
    exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ ν)
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Ξ) hdj
  have h2 :
      MeasurePreserving e.symm
        (Measure.pi fun _ : ↥(s ∪ {k}) ↦ ν)
        ((Measure.pi fun _ : s ↦ ν).prod (Measure.pi fun _ : ({k} : Finset ℕ) ↦ ν)) :=
    (measurePreserving_piFinsetUnion hdj (fun _ : ℕ ↦ ν)).symm
  have huniq :
      MeasurePreserving (MeasurableEquiv.piUnique (fun _ : ({k} : Finset ℕ) ↦ Ξ))
        (Measure.pi fun _ : ({k} : Finset ℕ) ↦ ν) ν :=
    measurePreserving_piUnique (fun _ : ({k} : Finset ℕ) ↦ ν)
  have h3 :
      MeasurePreserving
        (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({k} : Finset ℕ) ↦ Ξ)))
        ((Measure.pi fun _ : s ↦ ν).prod (Measure.pi fun _ : ({k} : Finset ℕ) ↦ ν))
        ((Measure.pi fun _ : s ↦ ν).prod ν) :=
    (MeasurePreserving.id _).prod huniq
  have hcomp_eq :
      (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({k} : Finset ℕ) ↦ Ξ))) ∘
        e.symm ∘ (s ∪ {k}).restrict =
        fun ω : ℕ → Ξ ↦ (s.restrict ω, ω k) := by
    ext ω : 1
    have he : e (s.restrict ω, fun _ : ({k} : Finset ℕ) ↦ ω k) = (s ∪ {k}).restrict ω := by
      ext ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with his | hik
      · exact Equiv.piFinsetUnion_left (fun _ : ℕ ↦ Ξ) hdj his hi
      · rw [Finset.mem_singleton] at hik
        subst hik
        exact Equiv.piFinsetUnion_right (fun _ : ℕ ↦ Ξ) hdj
          (Finset.mem_singleton_self i) hi
    have he_symm :
        e.symm ((s ∪ {k}).restrict ω) = (s.restrict ω, fun _ : ({k} : Finset ℕ) ↦ ω k) :=
      e.symm_apply_eq.mpr he.symm
    simp only [Function.comp_apply, Prod.map_apply, id_eq,
      MeasurableEquiv.piUnique_apply, he_symm]
  rw [← hcomp_eq]
  exact h3.comp (h2.comp h1)

/-- Measurability of `iidTraj` at every step `k`. -/
theorem measurable_iidTraj {S Ξ : Type*} [MeasurableSpace S] [MeasurableSpace Ξ]
    {step : S → Ξ → S} (hstep : Measurable (Function.uncurry step)) (s₀ : S) (k : ℕ) :
    Measurable (iidTraj step s₀ k) := by
  obtain ⟨fk, hfk_meas, hfk⟩ := measurable_iidTraj_prefix hstep s₀ k
  have heq : iidTraj step s₀ k = fun ω ↦ fk ((Finset.range k).restrict ω) := funext hfk
  rw [heq]
  exact hfk_meas.comp (Finset.range k).measurable_restrict

/-- Lifting a deterministic pointwise Lyapunov bound `Φ (step s ξ) ≤ ...` on `(Ξ, ν)` to the
full stochastic process `iidTraj step s₀` on `(ℕ → Ξ, Measure.infinitePi (fun _ ↦ ν))`:
preserves integrability at every step and yields `𝔼[Φ(s_{k+1})] ≤ c * 𝔼[Φ(s_k)] + B`. -/
theorem integrable_and_integral_iidTraj_le {S Ξ : Type*} [MeasurableSpace S] [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {step : S → Ξ → S} (hstep : Measurable (Function.uncurry step)) (s₀ : S)
    {Φ : S → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nonneg : ∀ s, 0 ≤ Φ s)
    (hstep_int : ∀ s : S, Integrable (fun ξ ↦ Φ (step s ξ)) ν)
    {c B : ℝ}
    (hstep_le : ∀ s : S, ∫ ξ, Φ (step s ξ) ∂ν ≤ c * Φ s + B) :
    (∀ k : ℕ,
        Integrable (fun ω ↦ Φ (iidTraj step s₀ k ω)) (Measure.infinitePi fun _ : ℕ ↦ ν)) ∧
      (∀ k : ℕ,
        ∫ ω, Φ (iidTraj step s₀ (k + 1) ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ≤
          c * (∫ ω, Φ (iidTraj step s₀ k ω) ∂(Measure.infinitePi fun _ : ℕ ↦ ν)) + B) := by
  let P : Measure (ℕ → Ξ) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hint_and_step : ∀ k : ℕ,
      Integrable (fun ω ↦ Φ (iidTraj step s₀ k ω)) P ∧
      Integrable (fun ω ↦ Φ (iidTraj step s₀ (k + 1) ω)) P ∧
      ∫ ω, Φ (iidTraj step s₀ (k + 1) ω) ∂P ≤
        c * (∫ ω, Φ (iidTraj step s₀ k ω) ∂P) + B := by
    intro k
    induction k with
    | zero =>
      have h0 : Integrable (fun ω ↦ Φ (iidTraj step s₀ 0 ω)) P := by
        simp only [iidTraj_zero]
        exact integrable_const _
      have hmp_ev : MeasurePreserving (Function.eval 0) P ν :=
        measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
      have h1_int : Integrable (fun ω ↦ Φ (iidTraj step s₀ 1 ω)) P := by
        simp only [iidTraj_succ, iidTraj_zero]
        exact hmp_ev.integrable_comp_of_integrable (hstep_int s₀)
      refine ⟨h0, h1_int, ?_⟩
      simp only [iidTraj_succ, iidTraj_zero]
      have hint_eq1 : ∫ ω, Φ (step s₀ (ω 0)) ∂P = ∫ ξ, Φ (step s₀ ξ) ∂ν := by
        have hg0 : AEStronglyMeasurable (fun ξ ↦ Φ (step s₀ ξ)) (P.map (Function.eval 0)) := by
          rw [hmp_ev.map_eq]
          exact (hΦ_meas.comp
            (hstep.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        calc ∫ ω, Φ (step s₀ (ω 0)) ∂P
            = ∫ ω, (fun ξ ↦ Φ (step s₀ ξ)) (Function.eval 0 ω) ∂P := rfl
          _ = ∫ ξ, Φ (step s₀ ξ) ∂(P.map (Function.eval 0)) :=
              (integral_map hmp_ev.measurable.aemeasurable hg0).symm
          _ = ∫ ξ, Φ (step s₀ ξ) ∂ν := by rw [hmp_ev.map_eq]
      have hint_eq0 : ∫ _ : ℕ → Ξ, Φ s₀ ∂P = Φ s₀ := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hint_eq1, hint_eq0]
      exact hstep_le s₀
    | succ k ih =>
      rcases ih with ⟨_, hk1_int, _⟩
      obtain ⟨fk, hfk_meas, hfk⟩ := measurable_iidTraj_prefix hstep s₀ (k + 1)
      let P_k : Measure (Finset.range (k + 1) → Ξ) := Measure.pi fun _ : Finset.range (k + 1) ↦ ν
      have hmp_res : MeasurePreserving (Finset.range (k + 1)).restrict P P_k :=
        ⟨(Finset.range (k + 1)).measurable_restrict,
          Measure.infinitePi_map_restrict (fun _ : ℕ ↦ ν)⟩
      have hmp_prod :
          MeasurePreserving (fun ω : ℕ → Ξ ↦ ((Finset.range (k + 1)).restrict ω, ω (k + 1)))
            P (P_k.prod ν) := measurePreserving_restrict_prod_eval ν (k + 1)
      have hfk_int : Integrable (fun p : Finset.range (k + 1) → Ξ ↦ Φ (fk p)) P_k := by
        refine (hmp_res.integrable_comp (hΦ_meas.comp hfk_meas).aestronglyMeasurable).mp ?_
        have hcomp_eq : (fun p ↦ Φ (fk p)) ∘ (Finset.range (k + 1)).restrict =
            fun ω ↦ Φ (iidTraj step s₀ (k + 1) ω) := funext fun ω ↦ by
          simp only [Function.comp_apply, hfk ω]
        change Integrable ((fun p ↦ Φ (fk p)) ∘ (Finset.range (k + 1)).restrict) P
        rwa [hcomp_eq]
      let g : (Finset.range (k + 1) → Ξ) × Ξ → ℝ := fun q ↦ Φ (step (fk q.1) q.2)
      have hg_meas : Measurable g :=
        hΦ_meas.comp (hstep.comp ((hfk_meas.comp measurable_fst).prodMk measurable_snd))
      have hg_int_outer :
          Integrable (fun p : Finset.range (k + 1) → Ξ ↦ ∫ ξ, ‖g (p, ξ)‖ ∂ν) P_k := by
        have hbd : ∀ p : Finset.range (k + 1) → Ξ,
            ∫ ξ, ‖g (p, ξ)‖ ∂ν ≤ c * Φ (fk p) + B := fun p ↦ by
          have hnorm : (fun ξ ↦ ‖g (p, ξ)‖) = fun ξ ↦ Φ (step (fk p) ξ) := funext fun ξ ↦ by
            simp only [g, Real.norm_of_nonneg (hΦ_nonneg _)]
          rw [hnorm]
          exact hstep_le (fk p)
        refine Integrable.mono' ((hfk_int.const_mul c).add (integrable_const B)) ?_
          (Filter.Eventually.of_forall fun p ↦ ?_)
        · exact hg_meas.aestronglyMeasurable.norm.integral_prod_right'
        · have hnn : 0 ≤ ∫ ξ, ‖g (p, ξ)‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
          simpa only [Real.norm_of_nonneg hnn, Pi.add_apply] using hbd p
      have hg_int_prod : Integrable g (P_k.prod ν) :=
        (integrable_prod_iff hg_meas.aestronglyMeasurable).mpr
          ⟨Filter.Eventually.of_forall fun p ↦ hstep_int (fk p), hg_int_outer⟩
      have hk2_int : Integrable (fun ω ↦ Φ (iidTraj step s₀ (k + 2) ω)) P := by
        have hcomp_eq : (fun ω ↦ Φ (iidTraj step s₀ (k + 2) ω)) =
            g ∘ (fun ω : ℕ → Ξ ↦ ((Finset.range (k + 1)).restrict ω, ω (k + 1))) :=
          funext fun ω ↦ by
            simp only [Function.comp_apply, iidTraj_succ, g, ← hfk ω]
        rw [hcomp_eq]
        exact hmp_prod.integrable_comp_of_integrable hg_int_prod
      refine ⟨hk1_int, hk2_int, ?_⟩
      have hcomp_eq2 : ∫ ω, Φ (iidTraj step s₀ (k + 2) ω) ∂P = ∫ q, g q ∂(P_k.prod ν) := by
        have heq : (fun ω ↦ Φ (iidTraj step s₀ (k + 2) ω)) =
            g ∘ (fun ω : ℕ → Ξ ↦ ((Finset.range (k + 1)).restrict ω, ω (k + 1))) :=
          funext fun ω ↦ by
            simp only [Function.comp_apply, iidTraj_succ, g, ← hfk ω]
        rw [heq]
        have hg_map : AEStronglyMeasurable g (P.map fun ω : ℕ → Ξ ↦
            ((Finset.range (k + 1)).restrict ω, ω (k + 1))) := by
          rw [hmp_prod.map_eq]
          exact hg_meas.aestronglyMeasurable
        calc ∫ ω, g ((Finset.range (k + 1)).restrict ω, ω (k + 1)) ∂P
            = ∫ q, g q ∂(P.map fun ω : ℕ → Ξ ↦
                ((Finset.range (k + 1)).restrict ω, ω (k + 1))) :=
              (integral_map hmp_prod.measurable.aemeasurable hg_map).symm
          _ = ∫ q, g q ∂(P_k.prod ν) := by rw [hmp_prod.map_eq]
      have hcomp_eq1 : ∫ ω, Φ (iidTraj step s₀ (k + 1) ω) ∂P = ∫ p, Φ (fk p) ∂P_k := by
        have heq : (fun ω ↦ Φ (iidTraj step s₀ (k + 1) ω)) =
            (fun p ↦ Φ (fk p)) ∘ (Finset.range (k + 1)).restrict := funext fun ω ↦ by
          simp only [Function.comp_apply, hfk ω]
        rw [heq]
        have hfk_map : AEStronglyMeasurable (fun p ↦ Φ (fk p))
            (P.map (Finset.range (k + 1)).restrict) := by
          rw [hmp_res.map_eq]
          exact (hΦ_meas.comp hfk_meas).aestronglyMeasurable
        calc ∫ ω, (fun p ↦ Φ (fk p)) ((Finset.range (k + 1)).restrict ω) ∂P
            = ∫ p, Φ (fk p) ∂(P.map (Finset.range (k + 1)).restrict) :=
              (integral_map hmp_res.measurable.aemeasurable hfk_map).symm
          _ = ∫ p, Φ (fk p) ∂P_k := by rw [hmp_res.map_eq]
      rw [hcomp_eq2, integral_prod g hg_int_prod, hcomp_eq1]
      have hinner_int : Integrable (fun p : Finset.range (k + 1) → Ξ ↦ ∫ ξ, g (p, ξ) ∂ν) P_k :=
        hg_int_prod.integral_prod_left
      have hpt : ∫ p, (∫ ξ, g (p, ξ) ∂ν) ∂P_k ≤ ∫ p, (c * Φ (fk p) + B) ∂P_k :=
        integral_mono hinner_int ((hfk_int.const_mul c).add (integrable_const B))
          fun p ↦ hstep_le (fk p)
      rw [integral_add (hfk_int.const_mul c) (integrable_const B), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hpt
      exact hpt
  exact ⟨fun k ↦ (hint_and_step k).1, fun k ↦ (hint_and_step k).2.2⟩

end StochasticTraj

end Papers.arxiv_2206_10452
