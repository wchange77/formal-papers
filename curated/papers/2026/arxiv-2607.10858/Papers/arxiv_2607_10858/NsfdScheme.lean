module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "Structure-Preserving Neural ODEs via Nonstandard Finite Difference
   Discretization", arXiv:2607.10858, https://arxiv.org/abs/2607.10858. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2607_10858.GainLossNode

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# NSFD Discretization for Gain-Loss Neural ODEs: Consistency, Positivity, and Differentiability

This module formalizes Section 3 (`\label{S3}`) of Zinihi, Ehrhardt, and Sidi Ammi
(`arXiv:2607.10858`, July 2026):
- the semi-implicit NSFD update `\eqref{E2}` and its closed-form rational realization `\eqref{E3}`
  for gain-loss Neural ODEs;
- Proposition 1 (`\label{P1}`): first-order temporal consistency ($O(\Delta t^2)$ one-step
  truncation error and $O(\Delta t)$ semi-implicit residual) for smooth solutions of `\eqref{E1}`;
- Theorem 2 (`\label{T1}`): unconditional positivity preservation $x^n \in \mathbb{R}_+^d$ for all
  $n \ge 0$ and arbitrary step sizes $\Delta t > 0$, together with boundedness on positively
  invariant subsets $\Omega \subset \mathbb{R}_+^d$;
- Proposition 3 (`\label{P2}`): differentiability of the unrolled NSFD trajectory $x^n(\theta)$
  with respect to the network parameters $\theta$ for every $n \ge 0$.

## Main declarations

- `Papers.arxiv_2607_10858.softplusNsfdStep`, `Papers.arxiv_2607_10858.softplusNsfdStep_apply`,
  `Papers.arxiv_2607_10858.softplusNsfdStep_eq_iff`,
  `Papers.arxiv_2607_10858.softplusNsfdStep_denom_pos`,
  `Papers.arxiv_2607_10858.softplusNsfdIter`, `Papers.arxiv_2607_10858.softplusNsfdIter_zero`,
  `Papers.arxiv_2607_10858.softplusNsfdIter_succ`:
  explicit rational NSFD layer `\eqref{E3}` for softplus gain-loss networks.
- `Papers.arxiv_2607_10858.proposition1_consistency`,
  `Papers.arxiv_2607_10858.proposition1_consistency_of_c1_rhs`,
  `Papers.arxiv_2607_10858.proposition1_residual_isBigO`:
  Proposition 1 (`\label{P1}`), first-order consistency in time.
- `Papers.arxiv_2607_10858.theorem1_unconditional_positivity`,
  `Papers.arxiv_2607_10858.theorem1_softplus_unconditional_positivity`,
  `Papers.arxiv_2607_10858.theorem1_invariant_boundedness`:
  Theorem 2 (`\label{T1}`), unconditional positivity and boundedness.
- `Papers.arxiv_2607_10858.proposition2_differentiability_oneStep`,
  `Papers.arxiv_2607_10858.proposition2_differentiability_iter`,
  `Papers.arxiv_2607_10858.proposition2_differentiability_iter_component`:
  Proposition 3 (`\label{P2}`), parameter differentiability across unrolled NSFD steps.

## Source correspondence

- `\label{S3}` (`paper.tex`, lines 206–315): Section 3 overview.
- `\label{E2}`, `\label{E3}` (`paper.tex`, lines 208–222): `softplusNsfdStep`,
  `softplusNsfdStep_eq_iff`, `softplusNsfdIter`.
- `\label{P1}` (`paper.tex`, lines 229–263): `proposition1_consistency`,
  `proposition1_consistency_of_c1_rhs`, `proposition1_residual_isBigO`.
- `\label{T1}` (`paper.tex`, lines 268–285): `theorem1_unconditional_positivity`,
  `theorem1_softplus_unconditional_positivity`, `theorem1_invariant_boundedness`.
- `\label{P2}` and Remark 1 (`paper.tex`, lines 297–311): `proposition2_differentiability_oneStep`,
  `proposition2_differentiability_iter`, `proposition2_differentiability_iter_component`.
-/

@[expose] public section

namespace Papers.arxiv_2607_10858

open Filter Asymptotics NumericalAnalysis
open scoped Topology

/-! ### Softplus NSFD Layer (`\eqref{E2}` and `\eqref{E3}`) -/

/-- Closed-form explicit NSFD update `\eqref{E3}` for softplus-parameterized gain-loss
Neural ODEs:
$$x_i^{\mathrm{new}} = \frac{x_i + \phi(\Delta t)\, G_{\theta, i}(x, t)}
{1 + \phi(\Delta t)\, L_{\theta, i}(x, t)}.$$ -/
noncomputable def softplusNsfdStep {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (φ : ℝ → ℝ) (dt t : ℝ) (θ : Θ) (x : ι → ℝ) (i : ι) : ℝ :=
  nsfdGainLossStep (softplusGain g θ) (softplusLoss l θ) φ dt t x i

/-- Function-level unfolding of `softplusNsfdStep`. -/
theorem softplusNsfdStep_def {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (φ : ℝ → ℝ) (dt t : ℝ) (θ : Θ) (x : ι → ℝ) :
    softplusNsfdStep g l φ dt t θ x =
      fun i ↦ (x i + φ dt * softplusGain g θ x t i) / (1 + φ dt * softplusLoss l θ x t i) :=
  rfl

/-- Pointwise evaluation of `softplusNsfdStep`. -/
@[simp, grind =]
theorem softplusNsfdStep_apply {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (φ : ℝ → ℝ) (dt t : ℝ) (θ : Θ) (x : ι → ℝ) (i : ι) :
    softplusNsfdStep g l φ dt t θ x i =
      (x i + φ dt * softplusGain g θ x t i) / (1 + φ dt * softplusLoss l θ x t i) :=
  rfl

/-- Strict positivity of the denominator $1 + \phi(\Delta t) L_{\theta, i}(x, t) \ge 1 > 0$
for every $\phi(\Delta t) \ge 0$ and unconstrained $\theta \in \Theta$. -/
theorem softplusNsfdStep_denom_pos {Θ ι : Type*} (l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    {φ : ℝ → ℝ} {dt : ℝ} (hφ : 0 ≤ φ dt) (θ : Θ) (x : ι → ℝ) (t : ℝ) (i : ι) :
    0 < 1 + φ dt * softplusLoss l θ x t i := by
  linarith [mul_nonneg hφ (softplusLoss_nonneg l θ x t i)]

/-- Equivalence between the explicit rational layer `softplusNsfdStep` (`\eqref{E3}`) and the
semi-implicit finite difference relation (`\eqref{E2}`) whenever $\phi(\Delta t) > 0$. -/
theorem softplusNsfdStep_eq_iff {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    {φ : ℝ → ℝ} {dt : ℝ} (hφ : 0 < φ dt) (t : ℝ) (θ : Θ) (x : ι → ℝ) (i : ι) (y : ℝ) :
    y = softplusNsfdStep g l φ dt t θ x i ↔
      (y - x i) / φ dt = softplusGain g θ x t i - softplusLoss l θ x t i * y :=
  nsfdGainLossStep_eq_iff (softplusGain g θ) (softplusLoss l θ) φ hφ.ne' x i
    (softplusNsfdStep_denom_pos l hφ.le θ x t i).ne' y

/-- Unrolled NSFD trajectory $x^n$ generated by the softplus gain-loss network from $x^0 = x_0$
on the uniform grid $t_n = n \Delta t$. -/
noncomputable def softplusNsfdIter {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (φ : ℝ → ℝ) (dt : ℝ) (θ : Θ) (x₀ : ι → ℝ) : ℕ → ι → ℝ :=
  nsfdGainLossIter (softplusGain g θ) (softplusLoss l θ) φ dt x₀

/-- Initial state $x^0 = x_0$ for `softplusNsfdIter`. -/
@[simp, grind =]
theorem softplusNsfdIter_zero {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (φ : ℝ → ℝ) (dt : ℝ) (θ : Θ) (x₀ : ι → ℝ) :
    softplusNsfdIter g l φ dt θ x₀ 0 = x₀ :=
  rfl

/-- Step recurrence for `softplusNsfdIter`. -/
@[simp, grind =]
theorem softplusNsfdIter_succ {Θ ι : Type*} (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ)
    (φ : ℝ → ℝ) (dt : ℝ) (θ : Θ) (x₀ : ι → ℝ) (n : ℕ) :
    softplusNsfdIter g l φ dt θ x₀ (n + 1) =
      softplusNsfdStep g l φ dt ((n : ℝ) * dt) θ (softplusNsfdIter g l φ dt θ x₀ n) :=
  rfl

/-! ### Proposition 1: First-Order Temporal Consistency (`\label{P1}`) -/

/-- **Proposition 1 (`\label{P1}`, One-step truncation error)**:
Let $\phi$ be an admissible NSFD denominator function and let $x$ be a solution of `\eqref{E1}`
on $[0, T]$ with $0 \le L_i(x(t), t)$. Whenever $s \mapsto x(s)_i$ is twice continuously
differentiable at $t \in [0, T)$, the one-step local truncation error satisfies
$$\tau_i(t, \Delta t) := x_i(t + \Delta t) -
\frac{x_i(t) + \phi(\Delta t) G_i(x(t), t)}{1 + \phi(\Delta t) L_i(x(t), t)} = O(\Delta t^2)
\qquad \text{as } \Delta t \to 0^+.$$ -/
theorem proposition1_consistency {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    {x : ℝ → ι → ℝ} {T t : ℝ} {i : ι}
    (hsol : IsGainLossSolution G L x (Set.Icc 0 T))
    (ht : t ∈ Set.Ico 0 T)
    (hc2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ x s i) t)
    (hL : 0 ≤ L (x t) t i) :
    (fun dt : ℝ ↦ x (t + dt) i - nsfdGainLossStep G L φ dt t (x t) i) =O[𝓝[>] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) :=
  nsfdGainLossStep_oneStepError_isBigO_of_contDiffAt hφ hc2
    (hsol t ⟨ht.1, ht.2.le⟩ i) hL

/-- **Proposition 1 (`\label{P1}`, Smooth right-hand side form)**:
If $x$ solves `\eqref{E1}` on a neighborhood of $t \in [0, T)$ and the right-hand side
$s \mapsto G_i(x(s), s) - L_i(x(s), s) x_i(s)$ is continuously differentiable at $t$ (as holds when
$G_i, L_i$ are $C^1$ and $x$ is $C^1$), then the NSFD scheme `\eqref{E3}` has $O(\Delta t^2)$
one-step truncation error as $\Delta t \to 0^+$. -/
theorem proposition1_consistency_of_c1_rhs {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    {x : ℝ → ι → ℝ} {t : ℝ} {i : ι}
    (hnhds : ∀ᶠ s : ℝ in 𝓝 t,
      HasDerivAt (fun τ : ℝ ↦ x τ i) (G (x s) s i - L (x s) s i * x s i) s)
    (hrhs_c1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ G (x s) s i - L (x s) s i * x s i) t)
    (hL : 0 ≤ L (x t) t i) :
    (fun dt : ℝ ↦ x (t + dt) i - nsfdGainLossStep G L φ dt t (x t) i) =O[𝓝[>] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
  refine nsfdGainLossStep_oneStepError_isBigO hφ hL ?_
  set rhs : ℝ → ℝ := fun s ↦ G (x s) s i - L (x s) s i * x s i
  have hrhs_diff : DifferentiableAt ℝ rhs t := hrhs_c1.differentiableAt one_ne_zero
  have hrhs_bigo : (fun s : ℝ ↦ rhs s - rhs t) =O[𝓝 t] (fun s : ℝ ↦ s - t) :=
    hrhs_diff.hasDerivAt.isBigO_sub
  obtain ⟨K, hK_pos, hK⟩ := isBigO_iff'.mp hrhs_bigo
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hnhds.and hK)
  rw [isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with dt hdt
  have hderiv_s : ∀ s ∈ Set.Icc t (t + dt),
      HasDerivAt (fun τ : ℝ ↦ x τ i - τ * rhs t) (rhs s - rhs t) s := by
    intro s hs
    have hs_ball : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hdt.1, hdt.2]
    simpa [rhs] using (hδ hs_ball).1.fun_sub ((hasDerivAt_id s).mul_const (rhs t))
  have hbound : ∀ s ∈ Set.Icc t (t + dt), ‖rhs s - rhs t‖ ≤ K * dt := by
    intro s hs
    have hs_ball : s ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, hdt.1, hdt.2]
    have hs_lip := (hδ hs_ball).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hs_lip
    rw [Real.norm_eq_abs]
    have hs_dist : |s - t| ≤ dt := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    calc
      |rhs s - rhs t| ≤ K * |s - t| := hs_lip
      _ ≤ K * dt := mul_le_mul_of_nonneg_left hs_dist hK_pos.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv_s s hs).hasDerivWithinAt) hbound (convex_Icc t (t + dt))
    (Set.left_mem_Icc.mpr (by linarith [hdt.1])) (Set.right_mem_Icc.mpr (by linarith [hdt.1]))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)]
  have halg : x (t + dt) i - x t i - dt * rhs t =
      (x (t + dt) i - (t + dt) * rhs t) - (x t i - t * rhs t) := by ring
  rw [halg]
  calc
    |(x (t + dt) i - (t + dt) * rhs t) - (x t i - t * rhs t)|
        ≤ K * dt * ‖(t + dt) - t‖ := hmvt
    _ = K * dt ^ 2 := by
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hdt.1]
      ring

/-- **Proposition 1 (`\label{P1}`, Semi-implicit residual form)**:
Under the hypotheses of `proposition1_consistency`, substituting the exact solution $x(t)$ into
the semi-implicit difference quotient `\eqref{E2}` yields an $O(\Delta t)$ consistency residual
as $\Delta t \to 0^+$. -/
theorem proposition1_residual_isBigO {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    {x : ℝ → ι → ℝ} {T t : ℝ} {i : ι}
    (hsol : IsGainLossSolution G L x (Set.Icc 0 T))
    (ht : t ∈ Set.Ico 0 T)
    (hc2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ x s i) t)
    (hL : 0 ≤ L (x t) t i) :
    (fun dt : ℝ ↦ (x (t + dt) i - x t i) / φ dt -
      (G (x t) t i - L (x t) t i * x (t + dt) i)) =O[𝓝[>] (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
  have hone := proposition1_consistency hφ hsol ht hc2 hL
  set g₀ := G (x t) t i
  set l₀ := L (x t) t i
  have hrel : (fun dt : ℝ ↦
      (x (t + dt) i - nsfdGainLossStep G L φ dt t (x t) i) * (1 + φ dt * l₀)) =O[𝓝[>] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
    have h1 : (fun dt : ℝ ↦ 1 + φ dt * l₀) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hprod : (fun dt : ℝ ↦ φ dt * l₀) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (hφ.tendsto_zero.mul tendsto_const_nhds).isBigO_one ℝ
      exact (isBigO_const_const (1 : ℝ) one_ne_zero _).add hprod
    simpa using hone.mul h1
  have hdiv_phi : (fun dt : ℝ ↦
      ((x (t + dt) i - nsfdGainLossStep G L φ dt t (x t) i) *
        (1 + φ dt * l₀)) / φ dt) =O[𝓝[>] (0 : ℝ)]
      (fun dt : ℝ ↦ dt) := by
    rw [isBigO_iff'] at hrel ⊢
    obtain ⟨C, hC_pos, hC⟩ := hrel
    have hphi_lower : ∃ c > 0, ∀ᶠ dt : ℝ in 𝓝[>] (0 : ℝ), c * dt ≤ φ dt := by
      have hsub := isBigO_iff.mp hφ.sub_self_isBigO
      obtain ⟨M, hM⟩ := hsub
      let δ := min (1 : ℝ) (1 / (2 * (|M| + 1)))
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      refine ⟨1 / 2, by norm_num, ?_⟩
      filter_upwards [hM, Ioo_mem_nhdsGT hδ] with dt hdt hdt_ioo
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)] at hdt
      have h1 : -(M * dt ^ 2) ≤ φ dt - dt := (abs_le.mp hdt).1
      have h2 : M * dt ≤ 1 / 2 := by
        have hMle : M ≤ |M| + 1 := by linarith [le_abs_self M]
        have hdt_le : dt ≤ 1 / (2 * (|M| + 1)) := hdt_ioo.2.le.trans (min_le_right _ _)
        have hposM : 0 < |M| + 1 := by positivity
        calc
          M * dt ≤ (|M| + 1) * dt := mul_le_mul_of_nonneg_right hMle hdt_ioo.1.le
          _ ≤ (|M| + 1) * (1 / (2 * (|M| + 1))) :=
            mul_le_mul_of_nonneg_left hdt_le hposM.le
          _ = 1 / 2 := by field_simp [hposM.ne']
      nlinarith [hdt_ioo.1]
    obtain ⟨c, hc_pos, hc_ev⟩ := hphi_lower
    refine ⟨C / c, div_pos hC_pos hc_pos, ?_⟩
    filter_upwards [hC, hc_ev, self_mem_nhdsWithin] with dt hdt_rel hdt_phi (hdt_pos : 0 < dt)
    have hφpos : 0 < φ dt := hφ.pos hdt_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hφpos, abs_of_pos hdt_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)] at hdt_rel
    calc
      |(x (t + dt) i - nsfdGainLossStep G L φ dt t (x t) i) * (1 + φ dt * l₀)| / φ dt
          ≤ (C * dt ^ 2) / (c * dt) :=
            div_le_div₀ (by positivity) hdt_rel (mul_pos hc_pos hdt_pos) hdt_phi
      _ = (C / c) * dt := by field_simp [hc_pos.ne', hdt_pos.ne']
  refine hdiv_phi.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with dt (hdt_pos : 0 < dt)
  have hφne : φ dt ≠ 0 := (hφ.pos hdt_pos).ne'
  have hden_pos : 0 < 1 + φ dt * l₀ := by linarith [mul_nonneg (hφ.nonneg hdt_pos) hL]
  have hden_ne : 1 + φ dt * L (x t) t i ≠ 0 := hden_pos.ne'
  rw [nsfdGainLossStep_apply]
  dsimp [g₀, l₀]
  field_simp [hφne, hden_ne]
  ring

/-! ### Theorem 2: Unconditional Positivity and Boundedness (`\label{T1}`) -/

/-- **Theorem 2 (`\label{T1}`, Unconditional Positivity)**:
Let $x^0 \in \mathbb{R}_+^\iota$. For any admissible NSFD denominator $\phi$, any nonnegative gain
and loss rates $G, L \ge 0$ on $\mathbb{R}_+^\iota$, and **arbitrary** step size $\Delta t > 0$,
the sequence generated by `\eqref{E3}` satisfies $x^n \in \mathbb{R}_+^\iota$ for all $n \ge 0$. -/
theorem theorem1_unconditional_positivity {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    (hGL : ∀ x : ι → ℝ, IsNonnegState x → ∀ t : ℝ, ∀ i : ι, 0 ≤ G x t i ∧ 0 ≤ L x t i)
    {dt : ℝ} (hdt : 0 < dt) {x₀ : ι → ℝ} (hx₀ : IsNonnegState x₀) (n : ℕ) :
    IsNonnegState (nsfdGainLossIter G L φ dt x₀ n) :=
  nsfdGainLossIter_nonneg (hφ.nonneg hdt) hGL hx₀ n

/-- **Theorem 2 (`\label{T1}`, Unconditional Positivity for Softplus Neural ODEs)**:
For any unconstrained parameter vector $\theta \in \Theta$, any $x^0 \in \mathbb{R}_+^\iota$, any
admissible NSFD denominator $\phi$, and any step size $\Delta t > 0$, the unrolled softplus NSFD
sequence satisfies $x^n \in \mathbb{R}_+^\iota$ for all $n \ge 0$. -/
theorem theorem1_softplus_unconditional_positivity {Θ ι : Type*}
    (g l : Θ → (ι → ℝ) → ℝ → ι → ℝ) {φ : ℝ → ℝ} (hφ : IsNsfdDenominator φ)
    {dt : ℝ} (hdt : 0 < dt) (θ : Θ) {x₀ : ι → ℝ} (hx₀ : IsNonnegState x₀) (n : ℕ) :
    IsNonnegState (softplusNsfdIter g l φ dt θ x₀ n) :=
  theorem1_unconditional_positivity hφ
    (fun x _ t i ↦ ⟨softplusGain_nonneg g θ x t i, softplusLoss_nonneg l θ x t i⟩)
    hdt hx₀ n

/-- **Theorem 2 (`\label{T1}`, Invariant-Set Preservation and Boundedness)**:
If the NSFD scheme `\eqref{E3}` preserves a bounded subset $\Omega \subseteq \mathbb{R}_+^\iota$
containing $x^0$, then $x^n \in \Omega$ for all $n \ge 0$ and the numerical trajectory
$\{x^n : n \in \mathbb{N}\}$ is bounded. -/
theorem theorem1_invariant_boundedness {ι : Type*}
    {G L : (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ}
    {dt : ℝ} {Ω : Set (ι → ℝ)}
    (hΩ_nonneg : ∀ x ∈ Ω, IsNonnegState x)
    (hbdd : Bornology.IsBounded Ω)
    (hinv : ∀ n : ℕ, Set.MapsTo (nsfdGainLossStep G L φ dt ((n : ℝ) * dt)) Ω Ω)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Ω) :
    (∀ n : ℕ, nsfdGainLossIter G L φ dt x₀ n ∈ Ω ∧
        IsNonnegState (nsfdGainLossIter G L φ dt x₀ n)) ∧
      Bornology.IsBounded (Set.range (nsfdGainLossIter G L φ dt x₀)) := by
  refine ⟨fun n ↦ ?_, isBounded_range_nsfdGainLossIter hbdd hinv hx₀⟩
  have hmem := nsfdGainLossIter_mem_of_mapsTo hinv hx₀ n
  exact ⟨hmem, hΩ_nonneg _ hmem⟩

/-! ### Proposition 3: Differentiability with Respect to Parameters (`\label{P2}`) -/

/-- **Proposition 3 (`\label{P2}`, One-step parameter differentiability)**:
For fixed state $x$ and time $t$, if $\theta \mapsto g_{\theta, i}(x, t)$ and
$\theta \mapsto \ell_{\theta, i}(x, t)$ are differentiable on $\Theta$ and $\phi(\Delta t) \ge 0$,
then the updated state component $\theta \mapsto x_i^{\mathrm{new}}(\theta)$ is differentiable
on $\Theta$. -/
theorem proposition2_differentiability_oneStep {Θ ι : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g l : Θ → (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} {dt t : ℝ} (hφ : 0 ≤ φ dt)
    {x : ι → ℝ} {i : ι}
    (hg : Differentiable ℝ (fun θ : Θ ↦ g θ x t i))
    (hl : Differentiable ℝ (fun θ : Θ ↦ l θ x t i)) :
    Differentiable ℝ (fun θ : Θ ↦ softplusNsfdStep g l φ dt t θ x i) := by
  have hnum : Differentiable ℝ (fun θ : Θ ↦ x i + φ dt * softplusGain g θ x t i) :=
    (differentiable_const _).add
      ((differentiable_const _).mul (differentiable_softplusGain_param hg))
  have hden : Differentiable ℝ (fun θ : Θ ↦ 1 + φ dt * softplusLoss l θ x t i) :=
    (differentiable_const _).add
      ((differentiable_const _).mul (differentiable_softplusLoss_param hl))
  simpa only [softplusNsfdStep_apply, div_eq_mul_inv] using
    hnum.fun_mul (hden.fun_inv fun θ ↦ (softplusNsfdStep_denom_pos l hφ θ x t i).ne')

/-- **Proposition 3 (`\label{P2}`, Unrolled trajectory differentiability)**:
If $g_{\theta, i}$ and $\ell_{\theta, i}$ are jointly differentiable in $(\theta, x)$ at each
grid time $t_n = n \Delta t$ and $\phi(\Delta t) \ge 0$, then for every $n \ge 0$ the unrolled
NSFD trajectory $\theta \mapsto x^n(\theta)$ is differentiable with respect to $\theta$ (allowing
recursive reverse-mode automatic differentiation without implicit-function-theorem solves). -/
theorem proposition2_differentiability_iter {Θ ι : Type*} [Finite ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g l : Θ → (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} {dt : ℝ} (hφ : 0 ≤ φ dt)
    {x₀ : Θ → ι → ℝ} (hx₀ : Differentiable ℝ x₀)
    (hg : ∀ n : ℕ, ∀ i : ι, Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ g p.1 p.2 ((n : ℝ) * dt) i))
    (hl : ∀ n : ℕ, ∀ i : ι, Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ l p.1 p.2 ((n : ℝ) * dt) i))
    (n : ℕ) :
    Differentiable ℝ (fun θ : Θ ↦ softplusNsfdIter g l φ dt θ (x₀ θ) n) := by
  let _ := Fintype.ofFinite ι
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [differentiable_pi]
    intro i
    have hpair : Differentiable ℝ (fun θ : Θ ↦ (θ, softplusNsfdIter g l φ dt θ (x₀ θ) n)) :=
      differentiable_id.prodMk ih
    have hxi : Differentiable ℝ (fun θ : Θ ↦ softplusNsfdIter g l φ dt θ (x₀ θ) n i) :=
      (differentiable_pi.mp ih) i
    have hg_comp : Differentiable ℝ
        (fun θ : Θ ↦
          softplusGain g θ (softplusNsfdIter g l φ dt θ (x₀ θ) n) ((n : ℝ) * dt) i) :=
      (differentiable_softplusGain_prod (hg n i)).comp hpair
    have hl_comp : Differentiable ℝ
        (fun θ : Θ ↦
          softplusLoss l θ (softplusNsfdIter g l φ dt θ (x₀ θ) n) ((n : ℝ) * dt) i) :=
      (differentiable_softplusLoss_prod (hl n i)).comp hpair
    have hnum : Differentiable ℝ (fun θ : Θ ↦
        softplusNsfdIter g l φ dt θ (x₀ θ) n i +
          φ dt *
            softplusGain g θ (softplusNsfdIter g l φ dt θ (x₀ θ) n) ((n : ℝ) * dt) i) :=
      hxi.add ((differentiable_const _).mul hg_comp)
    have hden : Differentiable ℝ (fun θ : Θ ↦
        1 + φ dt *
          softplusLoss l θ (softplusNsfdIter g l φ dt θ (x₀ θ) n) ((n : ℝ) * dt) i) :=
      (differentiable_const _).add ((differentiable_const _).mul hl_comp)
    simpa only [softplusNsfdIter_succ, softplusNsfdStep_apply, div_eq_mul_inv] using
      hnum.fun_mul (hden.fun_inv fun θ ↦ (softplusNsfdStep_denom_pos l hφ θ _ _ i).ne')

/-- Componentwise corollary of Proposition 3 (`\label{P2}`): for every $n \ge 0$ and every
compartment $i \in \iota$, $\theta \mapsto x_i^n(\theta)$ is differentiable on $\Theta$. -/
theorem proposition2_differentiability_iter_component {Θ ι : Type*} [Finite ι]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g l : Θ → (ι → ℝ) → ℝ → ι → ℝ} {φ : ℝ → ℝ} {dt : ℝ} (hφ : 0 ≤ φ dt)
    {x₀ : Θ → ι → ℝ} (hx₀ : Differentiable ℝ x₀)
    (hg : ∀ n : ℕ, ∀ i : ι, Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ g p.1 p.2 ((n : ℝ) * dt) i))
    (hl : ∀ n : ℕ, ∀ i : ι, Differentiable ℝ (fun p : Θ × (ι → ℝ) ↦ l p.1 p.2 ((n : ℝ) * dt) i))
    (n : ℕ) (i : ι) :
    Differentiable ℝ (fun θ : Θ ↦ softplusNsfdIter g l φ dt θ (x₀ θ) n i) := by
  let _ := Fintype.ofFinite ι
  exact (differentiable_pi.mp (proposition2_differentiability_iter hφ hx₀ hg hl n)) i

end Papers.arxiv_2607_10858
