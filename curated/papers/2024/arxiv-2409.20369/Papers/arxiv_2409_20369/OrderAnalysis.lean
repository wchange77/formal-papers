module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo H. O. Salgado, João P. R.
   Romanelli, "Numerical solutions of ordinary differential equations using Spline-Integral
   Operator", arXiv:2409.20369, https://arxiv.org/abs/2409.20369. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20369.SplineOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Order of Approximation of the Spline-Integral Operator

Formalization of Section 3 of Salgado and Romanelli,
*Numerical solutions of ordinary differential equations using Spline-Integral Operator*
(`arXiv:2409.20369`), including:
- The auxiliary integral curve $g_w(t) = y_0 + \int_{t_0}^t f(\tau, S_m(t_0, \tau, w))\,d\tau$
  with $G_h(w) = g_w(t_0 + h)$,
- Agreement of spline derivatives $S_m^{(k)}(t_0, t_0, w) = y^{(k)}(t_0)$ for $k < m$ and
  $S_m^{(m)}(t_0, t_0, w) = m!\, s_m$,
- Agreement of auxiliary derivatives $g_w^{(k)}(t_0) = y^{(k)}(t_0)$ for $k \le m$ ($m \ge 1$) and
  the $(m+1)$-st derivative identity
  $g_w^{(m+1)}(t_0) = y^{(m+1)}(t_0) + \partial_y f(t_0, y_0)(m!\, s_m - y^{(m)}(t_0))$,
- Repaired quantitative $\mathcal{O}(h^{m+1})$ approximation theorem (`prop:G_h(w)_approx_m`)
  for $G_h(w(h))$ when $w(h) - y(t_0 + h) = \mathcal{O}(h^m)$ (equivalently $s_m(h) =
  \mathcal{O}(1)$),
- Unconditional $\mathcal{O}(h^{m+2})$ approximation at the fixed point $\tilde{w}(h)$
  (`coro:G_h(w)_approx_m`) and finite Picard iterates.

Concrete counterexamples on $y' = y$, $y(0) = 1$ showing why the literal fixed-$w$ formulation
of `prop:G_h(w)_approx_m` fails are formalized in `Examples.lean`.

## Main declarations

- `Papers.arxiv_2409_20369.sioAuxFun`: the integral curve
  $g_w(t) = y(t_0) + \int_{t_0}^t f(\tau, S_m(t_0, \tau, w))\,d\tau$.
- `Papers.arxiv_2409_20369.iteratedDeriv_sioSpline_self_lt`:
  $S_m^{(k)}(t_0, t_0, w) = y^{(k)}(t_0)$ for $k < m$.
- `Papers.arxiv_2409_20369.iteratedDeriv_sioSpline_self_eq`:
  $S_m^{(m)}(t_0, t_0, w) = m!\, s_m$.
- `Papers.arxiv_2409_20369.iteratedDeriv_sioAuxFun_self_le`:
  $g_w^{(k)}(t_0) = y^{(k)}(t_0)$ for $k \le m$ (with $m \ge 1$).
- `Papers.arxiv_2409_20369.iteratedDeriv_sioAuxFun_self_succ`:
  $(m+1)$-st derivative formula at $t_0$ involving $\partial_y f(t_0, y_0)$.
- `Papers.arxiv_2409_20369.sioOperator_sub_isBigO`:
  Repaired Proposition 3.1 (`prop:G_h(w)_approx_m`),
  $|G_h(w(h)) - y(t_0 + h)| = \mathcal{O}(h^{m+1})$ when $w(h) - y(t_0 + h) = \mathcal{O}(h^m)$.
- `Papers.arxiv_2409_20369.sioFixedPoint_sub_isBigO`:
  Corollary 3.2 (`coro:G_h(w)_approx_m`), $|\tilde{w}(h) - y(t_0 + h)| = \mathcal{O}(h^{m+2})$.
- `Papers.arxiv_2409_20369.iterate_sioOperator_sub_isBigO`:
  $\mathcal{O}(h^{m+2})$ order of finite Picard iterates $G_h^{[n]}(w_0)$ for $n \ge m + 2$.

## Source correspondence

- `manuscript_Spline_integral_operator.tex`:
  - Section 3 setup: `sioAuxFun`, `iteratedDeriv_sioSpline_self_lt`,
    `iteratedDeriv_sioSpline_self_eq`
  - `\label{eq:prop_G_h(w)_approx_m}`: `iteratedDeriv_sioAuxFun_self_le`,
    `iteratedDeriv_sioAuxFun_self_succ`
  - `\label{prop:G_h(w)_approx_m}`: `sioOperator_sub_isBigO` (repaired; counterexamples in
    `Examples.lean`)
  - `\label{coro:G_h(w)_approx_m}`: `exists_eventually_fixedPoint_sioOperator`,
    `sioFixedPoint_sub_isBigO`

## Formalization Notes

See `README.md#formalization-notes` for `prop:G_h(w)_approx_m` in Section 3: for fixed $w \in I$
independent of $h$,
$s_m = (w - T_{m-1}(t_0, t_0 + h)) / h^m$ grows like $h^{-m}$ (or $h^{1-m}$ when $w = y_0$ and
$m \ge 2$), so $|G_h(w) - y(t_0 + h)|$ is not $\mathcal{O}(h^{m+1})$ as $h \to 0$. The bound
holds when $w = w(h)$ satisfies $w(h) - y(t_0 + h) = \mathcal{O}(h^m)$ (equivalently
$s_m(h) = \mathcal{O}(1)$).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology Nat

namespace Papers.arxiv_2409_20369

/-! ### Auxiliary Function $g_w(t)$ and Spline Derivatives at $t_0$ -/

/-- Auxiliary function $g_w(t) = y(t_0) + \int_{t_0}^t f(\tau, S_m(t_0, \tau, w))\,d\tau$; at
$t = t_0 + h$ it equals $G_h(w)$. -/
noncomputable def sioAuxFun (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w t : ℝ) : ℝ :=
  y t₀ + ∫ τ in t₀..t, f τ (sioSpline y m t₀ h w τ)

/-- Definitional unfolding of `sioAuxFun`. -/
lemma sioAuxFun_def (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    sioAuxFun f y m t₀ h w =
      fun t ↦ y t₀ + ∫ τ in t₀..t, f τ (sioSpline y m t₀ h w τ) := rfl

/-- Evaluation formula for `sioAuxFun`. -/
@[simp, grind =]
lemma sioAuxFun_apply (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w t : ℝ) :
    sioAuxFun f y m t₀ h w t = y t₀ + ∫ τ in t₀..t, f τ (sioSpline y m t₀ h w τ) := rfl

/-- At `t = t₀`, `sioAuxFun` equals `y t₀`. -/
@[grind =]
lemma sioAuxFun_self (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    sioAuxFun f y m t₀ h w t₀ = y t₀ := by
  simp [sioAuxFun]

/-- At `t = t₀ + h`, `sioAuxFun` equals `sioOperator`. -/
@[grind =]
lemma sioAuxFun_add (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    sioAuxFun f y m t₀ h w (t₀ + h) = sioOperator f y m t₀ h w := rfl

private lemma iteratedDeriv_sub_pow {j m : ℕ} (hj : j ≤ m) (t₀ t : ℝ) :
    iteratedDeriv j (fun u : ℝ ↦ (u - t₀) ^ m) t =
      (Nat.descFactorial m j : ℝ) * (t - t₀) ^ (m - j) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv j (fun u : ℝ ↦ (u - t₀) ^ m) =
        fun u : ℝ ↦ (Nat.descFactorial m j : ℝ) * (u - t₀) ^ (m - j) :=
      funext (ih (Nat.le_of_succ_le hj))
    rw [hfn]
    have hhas : HasDerivAt (fun u : ℝ ↦ (Nat.descFactorial m j : ℝ) * (u - t₀) ^ (m - j))
        ((Nat.descFactorial m j : ℝ) * (((m - j : ℕ) : ℝ) * (t - t₀) ^ (m - j - 1))) t := by
      have h1 := ((hasDerivAt_id t).sub_const t₀).pow (m - j)
      simpa [mul_one] using h1.const_mul (Nat.descFactorial m j : ℝ)
    rw [hhas.deriv, Nat.descFactorial_succ m j, show m - (j + 1) = m - j - 1 by omega]
    push_cast
    ring

private lemma iteratedDeriv_sub_pow_eq_zero_of_lt {j r : ℕ} (hr : j < r) (t₀ : ℝ) :
    iteratedDeriv r (fun u : ℝ ↦ (u - t₀) ^ j) = 0 := by
  induction r with
  | zero => omega
  | succ r ihr =>
    by_cases hjr : r = j
    · rw [hjr]
      ext u
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv j (fun u : ℝ ↦ (u - t₀) ^ j) = fun _ : ℝ ↦ (j ! : ℝ) := by
        ext v
        rw [iteratedDeriv_sub_pow le_rfl t₀ v, Nat.sub_self, pow_zero, mul_one,
          Nat.descFactorial_self]
      rw [hfn, deriv_const]
      rfl
    · have hjr' : j < r := by omega
      ext u
      rw [iteratedDeriv_succ, ihr hjr']
      simp

private lemma iteratedDeriv_sub_pow_self_lt {k m : ℕ} (hk : k < m) (t₀ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (t - t₀) ^ m) t₀ = 0 := by
  rw [iteratedDeriv_sub_pow hk.le t₀ t₀, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hk), mul_zero]

private lemma iteratedDeriv_sub_pow_self_eq (m : ℕ) (t₀ : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ (t - t₀) ^ m) t₀ = (m ! : ℝ) := by
  rw [iteratedDeriv_sub_pow le_rfl t₀ t₀, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]

private lemma sioTaylorPoly_eq_sum_fn (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) :
    sioTaylorPoly y m t₀ =
      ∑ j ∈ Finset.range m, fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j y t₀) * (t - t₀) ^ j := by
  ext t
  simp only [sioTaylorPoly_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma iteratedDeriv_sioTaylorPoly_self_lt (y : ℝ → ℝ) {k m : ℕ} (hk : k < m) (t₀ : ℝ) :
    iteratedDeriv k (sioTaylorPoly y m t₀) t₀ = iteratedDeriv k y t₀ := by
  rw [sioTaylorPoly_eq_sum_fn]
  have hcont : ∀ j ∈ Finset.range m,
      ContDiffAt ℝ k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j y t₀) * (t - t₀) ^ j) t₀ :=
    fun j _ ↦ (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).contDiffAt
  rw [iteratedDeriv_sum hcont]
  have hterm : ∀ j ∈ Finset.range m,
      iteratedDeriv k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j y t₀) * (t - t₀) ^ j) t₀ =
        if j = k then iteratedDeriv k y t₀ else 0 := by
    intro j _
    rw [iteratedDeriv_const_mul_field]
    split_ifs with hjk
    · subst hjk
      rw [iteratedDeriv_sub_pow_self_eq j t₀]
      have hfac : (j ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [mul_right_comm, inv_mul_cancel₀ hfac, one_mul]
    · rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [iteratedDeriv_sub_pow_eq_zero_of_lt hlt t₀]
        simp
      · rw [iteratedDeriv_sub_pow_self_lt hgt t₀, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk]

private lemma iteratedDeriv_sioTaylorPoly_self_eq (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) :
    iteratedDeriv m (sioTaylorPoly y m t₀) t₀ = 0 := by
  rw [sioTaylorPoly_eq_sum_fn]
  have hcont : ∀ j ∈ Finset.range m,
      ContDiffAt ℝ m (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * iteratedDeriv j y t₀) * (t - t₀) ^ j) t₀ :=
    fun j _ ↦ (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).contDiffAt
  rw [iteratedDeriv_sum hcont]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_eq_zero_of_lt hj t₀]
  simp

private lemma contDiff_sioTaylorPoly (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) :
    ContDiff ℝ ⊤ (sioTaylorPoly y m t₀) := by
  rw [sioTaylorPoly_def]
  exact ContDiff.sum fun j _ ↦
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).mul contDiff_const

private lemma contDiff_sioSpline (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    ContDiff ℝ ⊤ (sioSpline y m t₀ h w) := by
  have hadd : sioSpline y m t₀ h w =
      sioTaylorPoly y m t₀ + fun t : ℝ ↦ sioCoeff y m t₀ h w * (t - t₀) ^ m := rfl
  rw [hadd]
  exact (contDiff_sioTaylorPoly y m t₀).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m))

/-- For every $k < m$, the $k$-th derivative of $S_m(t_0, \cdot, w)$ at $t_0$ coincides with
$y^{(k)}(t_0)$. -/
theorem iteratedDeriv_sioSpline_self_lt (y : ℝ → ℝ) {k m : ℕ} (hk : k < m) (t₀ h w : ℝ) :
    iteratedDeriv k (sioSpline y m t₀ h w) t₀ = iteratedDeriv k y t₀ := by
  have h1 : ContDiffAt ℝ k (sioTaylorPoly y m t₀) t₀ :=
    ((contDiff_sioTaylorPoly y m t₀).of_le le_top).contDiffAt
  have h2 : ContDiffAt ℝ k (fun t : ℝ ↦ sioCoeff y m t₀ h w * (t - t₀) ^ m) t₀ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)).contDiffAt
  have hadd : sioSpline y m t₀ h w =
      sioTaylorPoly y m t₀ + fun t : ℝ ↦ sioCoeff y m t₀ h w * (t - t₀) ^ m := rfl
  rw [hadd, iteratedDeriv_add h1 h2, iteratedDeriv_sioTaylorPoly_self_lt y hk t₀,
    iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_self_lt hk t₀, mul_zero, add_zero]

/-- The $m$-th derivative of $S_m(t_0, \cdot, w)$ at $t_0$ equals $m!\, s_m$. -/
theorem iteratedDeriv_sioSpline_self_eq (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    iteratedDeriv m (sioSpline y m t₀ h w) t₀ = (m ! : ℝ) * sioCoeff y m t₀ h w := by
  have h1 : ContDiffAt ℝ m (sioTaylorPoly y m t₀) t₀ :=
    ((contDiff_sioTaylorPoly y m t₀).of_le le_top).contDiffAt
  have h2 : ContDiffAt ℝ m (fun t : ℝ ↦ sioCoeff y m t₀ h w * (t - t₀) ^ m) t₀ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)).contDiffAt
  have hadd : sioSpline y m t₀ h w =
      sioTaylorPoly y m t₀ + fun t : ℝ ↦ sioCoeff y m t₀ h w * (t - t₀) ^ m := rfl
  rw [hadd, iteratedDeriv_add h1 h2, iteratedDeriv_sioTaylorPoly_self_eq y m t₀, zero_add,
    iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_self_eq m t₀, mul_comm]

/-! ### Derivatives of $g_w(t)$ at $t_0$ (`eq:prop_G_h(w)_approx_m`) -/

/-- If $f$ is continuous near $(t_0, y(t_0))$ and $m \ge 1$, then $g_w'(t) = f(t, S_m(t_0, t, w))$
on a neighborhood of $t_0$. -/
theorem hasDerivAt_sioAuxFun_eventually {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ h w : ℝ} (hf : ∃ s ∈ 𝓝 (t₀, y t₀), ContinuousOn (Function.uncurry f) s) :
    ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (sioAuxFun f y m t₀ h w) (f t (sioSpline y m t₀ h w t)) t := by
  obtain ⟨s, hs_mem, hs_cont⟩ := hf
  rw [Metric.mem_nhds_iff] at hs_mem
  obtain ⟨ε, hε_pos, hball⟩ := hs_mem
  have hcont_at : ContinuousAt (fun t ↦ (t, sioSpline y m t₀ h w t)) t₀ :=
    (continuous_id.prodMk (continuous_sioSpline y m t₀ h w)).continuousAt
  have hpre : ∀ᶠ t in 𝓝 t₀, (t, sioSpline y m t₀ h w t) ∈ Metric.ball (t₀, y t₀) ε := by
    have h0 : (t₀, sioSpline y m t₀ h w t₀) = (t₀, y t₀) := by rw [sioSpline_self y hm t₀ h w]
    rw [← h0]
    exact hcont_at.preimage_mem_nhds (Metric.ball_mem_nhds _ hε_pos)
  rw [Metric.eventually_nhds_iff] at hpre
  obtain ⟨δ, hδ_pos, hδ⟩ := hpre
  have hcont_ball : ContinuousOn (fun t ↦ f t (sioSpline y m t₀ h w t)) (Metric.ball t₀ δ) := by
    refine hs_cont.comp (continuous_id.prodMk (continuous_sioSpline y m t₀ h w)).continuousOn ?_
    intro t ht
    exact hball (hδ ht)
  filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
  have hint : IntervalIntegrable (fun τ ↦ f τ (sioSpline y m t₀ h w τ)) volume t₀ t :=
    (hcont_ball.mono ((convex_ball t₀ δ).ordConnected.uIcc_subset
      (Metric.mem_ball_self hδ_pos) ht)).intervalIntegrable
  have hca : ContinuousAt (fun τ ↦ f τ (sioSpline y m t₀ h w τ)) t :=
    hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ f τ (sioSpline y m t₀ h w τ)) (𝓝 t) volume :=
    hcont_ball.stronglyMeasurableAtFilter Metric.isOpen_ball t ht
  simpa only [sioAuxFun_def] using
    (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).const_add (y t₀)

private lemma eq_zero_of_sum_isLittleO {n : ℕ} {c : ℕ → ℝ} {t₀ : ℝ}
    (hc : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), c k * (t - t₀) ^ k) =o[𝓝 t₀]
      fun t : ℝ ↦ (t - t₀) ^ n) :
    ∀ k ≤ n, c k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsplit : (fun t : ℝ ↦ c k * (t - t₀) ^ k) =
        (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1), c j * (t - t₀) ^ j) -
        (fun t : ℝ ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * (t - t₀) ^ j) := by
      ext t
      have hsub1 := Finset.sum_range_add_sum_Ico (fun j ↦ c j * (t - t₀) ^ j)
        (by omega : k ≤ n + 1)
      have hsub2 := Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n + 1)
        (f := fun j ↦ c j * (t - t₀) ^ j)
      have hzero : ∑ j ∈ Finset.range k, c j * (t - t₀) ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [ih j hj (by omega), zero_mul]
      dsimp only [Pi.sub_apply]
      linarith
    have hpow_le : (fun t : ℝ ↦ (t - t₀) ^ n) =O[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ k := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg _) ht.le hk
    have h1 : (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1), c j * (t - t₀) ^ j) =o[𝓝 t₀]
        fun t : ℝ ↦ (t - t₀) ^ k := hc.trans_isBigO hpow_le
    have h2 : (fun t : ℝ ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * (t - t₀) ^ j) =o[𝓝 t₀]
        fun t : ℝ ↦ (t - t₀) ^ k := by
      have heq_sum : (fun t : ℝ ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * (t - t₀) ^ j) =
          ∑ j ∈ Finset.Ico (k + 1) (n + 1), fun t : ℝ ↦ c j * (t - t₀) ^ j := by
        ext t; simp only [Finset.sum_apply]
      rw [heq_sum]
      refine IsLittleO.sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hlt : (fun t : ℝ ↦ (t - t₀) ^ j) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ k := by
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
        filter_upwards [Metric.ball_mem_nhds t₀ hmin] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
        have hle : j = k + (j - k) := by omega
        have hpos : 1 ≤ j - k := by omega
        rw [hle, pow_add]
        have hpow_le' : |t - t₀| ^ (j - k) ≤ |t - t₀| ^ 1 :=
          pow_le_pow_of_le_one (abs_nonneg _) (ht.le.trans (min_le_right _ _)) hpos
        rw [pow_one] at hpow_le'
        calc
          |t - t₀| ^ k * |t - t₀| ^ (j - k) ≤ |t - t₀| ^ k * |t - t₀| := by gcongr
          _ ≤ |t - t₀| ^ k * ε := by gcongr; exact ht.le.trans (min_le_left _ _)
          _ = ε * |t - t₀| ^ k := by ring
      exact hlt.const_mul_left (c j)
    have hck : (fun t : ℝ ↦ c k * (t - t₀) ^ k) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ k := by
      rw [hsplit]
      exact h1.sub h2
    rw [Asymptotics.isLittleO_iff] at hck
    by_contra hne
    have hpos : 0 < |c k| / 2 := by positivity
    have hev := hck hpos
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let t := t₀ + δ / 2
    have ht_ball : dist t t₀ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hbound := hδ ht_ball
    have hpow_pos : 0 < |(t - t₀) ^ k| := by
      rw [abs_pow]
      exact pow_pos (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; positivity) k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hbound
    have hcontr : |c k| ≤ |c k| / 2 := (mul_le_mul_iff_left₀ hpow_pos).mp hbound
    linarith

private lemma contDiffAt_taylorWithinEval_isLittleO {g : ℝ → ℝ} {n : ℕ} {t₀ : ℝ}
    (h : ContDiffAt ℝ n g t₀) :
    ∃ ε : ℝ, 0 < ε ∧
      (fun t : ℝ ↦ g t - taylorWithinEval g n (Metric.ball t₀ ε) t₀ t) =o[𝓝 t₀]
        fun t : ℝ ↦ (t - t₀) ^ n := by
  obtain ⟨s, hs_mem, hs_diff⟩ := h.contDiffOn (m := n) le_rfl (by simp)
  rw [Metric.mem_nhds_iff] at hs_mem
  obtain ⟨ε, hε_pos, hball⟩ := hs_mem
  have htay := taylor_isLittleO (convex_ball t₀ ε) (Metric.mem_ball_self hε_pos)
    (hs_diff.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds t₀ hε_pos)] at htay
  exact ⟨ε, hε_pos, htay⟩

private lemma iteratedDeriv_eq_zero_of_isLittleO {g : ℝ → ℝ} {n : ℕ} {t₀ : ℝ}
    (hdiff : ContDiffAt ℝ n g t₀)
    (ho : g =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ n) :
    ∀ k ≤ n, iteratedDeriv k g t₀ = 0 := by
  obtain ⟨ε, hε_pos, htay⟩ := contDiffAt_taylorWithinEval_isLittleO hdiff
  have hpoly : (fun t : ℝ ↦ taylorWithinEval g n (Metric.ball t₀ ε) t₀ t) =o[𝓝 t₀]
      fun t : ℝ ↦ (t - t₀) ^ n := by
    have heq : (fun t : ℝ ↦ taylorWithinEval g n (Metric.ball t₀ ε) t₀ t) =
        g - (fun t : ℝ ↦ g t - taylorWithinEval g n (Metric.ball t₀ ε) t₀ t) := by
      ext t; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact ho.sub htay
  have hsum : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      ((k ! : ℝ)⁻¹ * iteratedDeriv k g t₀) * (t - t₀) ^ k) =o[𝓝 t₀]
      fun t : ℝ ↦ (t - t₀) ^ n := by
    refine hpoly.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε_pos)]
    ring
  intro k hk
  have hc := eq_zero_of_sum_isLittleO hsum k hk
  have hfac : (k ! : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)
  exact (mul_eq_zero.mp hc).resolve_left hfac

private lemma sub_taylor_isLittleO_of_iteratedDeriv_eq {u v : ℝ → ℝ} {n : ℕ} {t₀ : ℝ}
    (hu : ContDiffAt ℝ n u t₀) (hv : ContDiffAt ℝ n v t₀)
    (heq : ∀ k ≤ n, iteratedDeriv k u t₀ = iteratedDeriv k v t₀) :
    (u - v) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ n := by
  have huv : ContDiffAt ℝ n (u - v) t₀ := hu.sub hv
  obtain ⟨ε, hε_pos, htay⟩ := contDiffAt_taylorWithinEval_isLittleO huv
  have hzero : ∀ t : ℝ, taylorWithinEval (u - v) n (Metric.ball t₀ ε) t₀ t = 0 := by
    intro t
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε_pos)]
    have hu_k : ContDiffAt ℝ k u t₀ := hu.of_le (by exact_mod_cast hk)
    have hv_k : ContDiffAt ℝ k v t₀ := hv.of_le (by exact_mod_cast hk)
    have hsub : iteratedDeriv k (u - v) t₀ = iteratedDeriv k u t₀ - iteratedDeriv k v t₀ :=
      iteratedDeriv_sub hu_k hv_k
    rw [hsub, heq k hk, sub_self, smul_zero]
  change (fun t : ℝ ↦ (u - v) t) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ n
  simpa only [hzero, sub_zero] using htay

private lemma contDiffAt_uncurry_lipschitz_in_y {f : ℝ → ℝ → ℝ} {t₀ y₀ : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, y₀)) :
    ∃ L δ : ℝ, 0 < δ ∧
      ∀ t y₁ y₂, |t - t₀| < δ → |y₁ - y₀| < δ → |y₂ - y₀| < δ →
        |f t y₁ - f t y₂| ≤ L * |y₁ - y₂| := by
  obtain ⟨s, hs_mem, hs_diff⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  rw [Metric.mem_nhds_iff] at hs_mem
  obtain ⟨ε, hε_pos, hball⟩ := hs_mem
  have hcont_fd : ContinuousOn (fderiv ℝ (Function.uncurry f)) (Metric.ball (t₀, y₀) ε) :=
    (hs_diff.mono hball).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < ε := half_lt_self hε_pos
  have hcb_sub : Metric.closedBall (t₀, y₀) r ⊆ Metric.ball (t₀, y₀) ε :=
    Metric.closedBall_subset_ball hr_lt
  have hcomp : IsCompact (Metric.closedBall (t₀, y₀) r) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (t₀, y₀) r).Nonempty :=
    ⟨(t₀, y₀), Metric.mem_closedBall_self hr_pos.le⟩
  obtain ⟨p, _, hp_max⟩ := hcomp.exists_isMaxOn hne (hcont_fd.mono hcb_sub).norm
  let L : ℝ := ‖fderiv ℝ (Function.uncurry f) p‖
  refine ⟨L, r / 2, by positivity, fun t y₁ y₂ ht hy₁ hy₂ ↦ ?_⟩
  have hconv : Convex ℝ (Metric.closedBall (t₀, y₀) r) := convex_closedBall _ _
  have hr_half : r / 2 ≤ r := by linarith
  have hm1 : (t, y₁) ∈ Metric.closedBall (t₀, y₀) r := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨ht.le.trans hr_half, hy₁.le.trans hr_half⟩
  have hm2 : (t, y₂) ∈ Metric.closedBall (t₀, y₀) r := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨ht.le.trans hr_half, hy₂.le.trans hr_half⟩
  have hderiv : ∀ q ∈ Metric.closedBall (t₀, y₀) r,
      HasFDerivWithinAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) q)
        (Metric.closedBall (t₀, y₀) r) q ∧ ‖fderiv ℝ (Function.uncurry f) q‖ ≤ L := by
    intro q hq
    have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) q) q :=
      ((hs_diff.mono hball).differentiableOn one_ne_zero q (hcb_sub hq)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hcb_sub hq)) |>.hasFDerivAt
    exact ⟨hd.hasFDerivWithinAt, hp_max hq⟩
  have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun q hq ↦ (hderiv q hq).1) (fun q hq ↦ (hderiv q hq).2) hm2 hm1
  have hdist : ‖(t, y₁) - (t, y₂)‖ = |y₁ - y₂| := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg _)]
  simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs, hdist] using hmvt

/-- For $m \ge 1$, if $y$ solves $y'(t) = f(t, y(t))$ near $t_0$ with $y \in C^m$ at $t_0$
and $f \in C^m$ at $(t_0, y(t_0))$, then $g_w^{(k)}(t_0) = y^{(k)}(t_0)$ for all $k \le m$. -/
theorem iteratedDeriv_sioAuxFun_self_le {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ h w : ℝ} (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hy_diff : ContDiffAt ℝ m y t₀)
    (hf_diff : ContDiffAt ℝ m (Function.uncurry f) (t₀, y t₀)) :
    ∀ k ≤ m, iteratedDeriv k (sioAuxFun f y m t₀ h w) t₀ = iteratedDeriv k y t₀ := by
  intro k hk
  cases k with
  | zero => simp
  | succ j =>
    have hj : j < m := by omega
    have hf1 : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, y t₀) :=
      hf_diff.of_le (by exact_mod_cast hm)
    obtain ⟨s, hs_mem, hs_diff⟩ := hf1.contDiffOn (m := 1) le_rfl (by simp)
    have hhas : ∀ᶠ t in 𝓝 t₀,
        HasDerivAt (sioAuxFun f y m t₀ h w) (f t (sioSpline y m t₀ h w t)) t :=
      hasDerivAt_sioAuxFun_eventually hm ⟨s, hs_mem, hs_diff.continuousOn⟩
    have hderiv_g : deriv (sioAuxFun f y m t₀ h w) =ᶠ[𝓝 t₀]
        fun t ↦ f t (sioSpline y m t₀ h w t) :=
      hhas.mono fun _ hd ↦ hd.deriv
    have hderiv_y : deriv y =ᶠ[𝓝 t₀] fun t ↦ f t (y t) :=
      hy_sol.mono fun _ hd ↦ hd.deriv
    rw [iteratedDeriv_succ', hderiv_g.iteratedDeriv_eq j,
      iteratedDeriv_succ', hderiv_y.iteratedDeriv_eq j]
    have hcd_spline : ContDiffAt ℝ j (sioSpline y m t₀ h w) t₀ :=
      ((contDiff_sioSpline y m t₀ h w).of_le le_top).contDiffAt
    have hcd_y_j : ContDiffAt ℝ j y t₀ := hy_diff.of_le (by exact_mod_cast hj.le)
    have hs_sub : (sioSpline y m t₀ h w - y) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ j :=
      sub_taylor_isLittleO_of_iteratedDeriv_eq hcd_spline hcd_y_j fun r hr ↦
        iteratedDeriv_sioSpline_self_lt y (lt_of_le_of_lt hr hj) t₀ h w
    obtain ⟨L, δ, hδ_pos, hlip⟩ := contDiffAt_uncurry_lipschitz_in_y hf1
    have hcomp_lip : (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t)) =o[𝓝 t₀]
        fun t : ℝ ↦ (t - t₀) ^ j := by
      have hbig : (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t)) =O[𝓝 t₀]
          (sioSpline y m t₀ h w - y) := by
        refine IsBigO.of_bound L ?_
        have hs_lim : Tendsto (sioSpline y m t₀ h w) (𝓝 t₀) (𝓝 (y t₀)) := by
          have h0 : sioSpline y m t₀ h w t₀ = y t₀ := sioSpline_self y hm t₀ h w
          rw [← h0]
          exact (continuous_sioSpline y m t₀ h w).continuousAt
        have hy_lim : Tendsto y (𝓝 t₀) (𝓝 (y t₀)) := hy_diff.continuousAt
        filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos,
          hs_lim (Metric.ball_mem_nhds (y t₀) hδ_pos),
          hy_lim (Metric.ball_mem_nhds (y t₀) hδ_pos)] with t ht1 ht2 ht3
        rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht2 ht3
        rw [Metric.mem_ball, Real.dist_eq] at ht1
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using hlip t _ _ ht1 ht2 ht3
      exact hbig.trans_isLittleO hs_sub
    have hcd_f_spline : ContDiffAt ℝ j (fun t ↦ f t (sioSpline y m t₀ h w t)) t₀ := by
      have hp : ContDiffAt ℝ j (fun t ↦ (t, sioSpline y m t₀ h w t)) t₀ :=
        contDiffAt_id.prodMk hcd_spline
      have h0 : (t₀, sioSpline y m t₀ h w t₀) = (t₀, y t₀) := by rw [sioSpline_self y hm t₀ h w]
      have hf_at : ContDiffAt ℝ j (Function.uncurry f) (t₀, sioSpline y m t₀ h w t₀) := by
        rw [h0]; exact hf_diff.of_le (by exact_mod_cast hj.le)
      change ContDiffAt ℝ j (Function.uncurry f ∘ fun t ↦ (t, sioSpline y m t₀ h w t)) t₀
      exact hf_at.comp t₀ hp
    have hcd_f_y : ContDiffAt ℝ j (fun t ↦ f t (y t)) t₀ := by
      change ContDiffAt ℝ j (Function.uncurry f ∘ fun t ↦ (t, y t)) t₀
      exact (hf_diff.of_le (by exact_mod_cast hj.le)).comp t₀ (contDiffAt_id.prodMk hcd_y_j)
    have hzero := iteratedDeriv_eq_zero_of_isLittleO (hcd_f_spline.sub hcd_f_y) hcomp_lip j le_rfl
    change iteratedDeriv j ((fun t ↦ f t (sioSpline y m t₀ h w t)) - fun t ↦ f t (y t)) t₀ = 0
      at hzero
    rw [iteratedDeriv_sub hcd_f_spline hcd_f_y] at hzero
    linarith

/-- Exact $(m+1)$-st derivative formula at $t_0$:
$$g_w^{(m+1)}(t_0) = y^{(m+1)}(t_0) + \frac{\partial f}{\partial y}(t_0, y(t_0))
  \left(m!\, s_m - y^{(m)}(t_0)\right).$$ -/
theorem iteratedDeriv_sioAuxFun_self_succ {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ h w : ℝ} (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hy_diff : ContDiffAt ℝ m y t₀)
    (hf_diff : ContDiffAt ℝ m (Function.uncurry f) (t₀, y t₀)) :
    iteratedDeriv (m + 1) (sioAuxFun f y m t₀ h w) t₀ =
      iteratedDeriv (m + 1) y t₀ +
        deriv (f t₀) (y t₀) * ((m ! : ℝ) * sioCoeff y m t₀ h w - iteratedDeriv m y t₀) := by
  have hf1 : ContDiffAt ℝ 1 (Function.uncurry f) (t₀, y t₀) :=
    hf_diff.of_le (by exact_mod_cast hm)
  obtain ⟨s, hs_mem, hs_diff1⟩ := hf1.contDiffOn (m := 1) le_rfl (by simp)
  have hhas : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (sioAuxFun f y m t₀ h w) (f t (sioSpline y m t₀ h w t)) t :=
    hasDerivAt_sioAuxFun_eventually hm ⟨s, hs_mem, hs_diff1.continuousOn⟩
  have hderiv_g : deriv (sioAuxFun f y m t₀ h w) =ᶠ[𝓝 t₀]
      fun t ↦ f t (sioSpline y m t₀ h w t) :=
    hhas.mono fun _ hd ↦ hd.deriv
  have hderiv_y : deriv y =ᶠ[𝓝 t₀] fun t ↦ f t (y t) :=
    hy_sol.mono fun _ hd ↦ hd.deriv
  rw [iteratedDeriv_succ', hderiv_g.iteratedDeriv_eq m,
    iteratedDeriv_succ', hderiv_y.iteratedDeriv_eq m]
  let c : ℝ := sioCoeff y m t₀ h w - (m ! : ℝ)⁻¹ * iteratedDeriv m y t₀
  let u : ℝ → ℝ := fun t ↦ sioSpline y m t₀ h w t - c * (t - t₀) ^ m
  have hcd_spline : ContDiffAt ℝ m (sioSpline y m t₀ h w) t₀ :=
    ((contDiff_sioSpline y m t₀ h w).of_le le_top).contDiffAt
  have hcd_pow : ContDiffAt ℝ m (fun t : ℝ ↦ c * (t - t₀) ^ m) t₀ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)).contDiffAt
  have hcd_u : ContDiffAt ℝ m u t₀ := hcd_spline.sub hcd_pow
  have hu_deriv : ∀ r ≤ m, iteratedDeriv r u t₀ = iteratedDeriv r y t₀ := by
    intro r hr
    have hu_eq : u = sioSpline y m t₀ h w - fun t : ℝ ↦ c * (t - t₀) ^ m := rfl
    rw [hu_eq, iteratedDeriv_sub (hcd_spline.of_le (by exact_mod_cast hr))
      (hcd_pow.of_le (by exact_mod_cast hr)), iteratedDeriv_const_mul_field]
    rcases lt_or_eq_of_le hr with hlt | heqr
    · rw [iteratedDeriv_sioSpline_self_lt y hlt t₀ h w, iteratedDeriv_sub_pow_self_lt hlt t₀,
        mul_zero, sub_zero]
    · rw [heqr, iteratedDeriv_sioSpline_self_eq y m t₀ h w, iteratedDeriv_sub_pow_self_eq m t₀]
      have hfac : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      simp only [c]
      field_simp [hfac]
      ring
  have hu_sub : (u - y) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ m :=
    sub_taylor_isLittleO_of_iteratedDeriv_eq hcd_u hy_diff hu_deriv
  have hspline_sub : (sioSpline y m t₀ h w - y) =O[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ m := by
    have heq : (sioSpline y m t₀ h w - y) = (u - y) + fun t : ℝ ↦ c * (t - t₀) ^ m := by
      ext t; simp only [Pi.sub_apply, Pi.add_apply, u]; ring
    rw [heq]
    exact hu_sub.isBigO.add ((isBigO_refl _ _).const_mul_left c)
  have hfd_cont :
      ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1)) (t₀, y t₀) := by
    rw [Metric.mem_nhds_iff] at hs_mem
    obtain ⟨ε, hε_pos, hball⟩ := hs_mem
    have hc_on : ContinuousOn (fderiv ℝ (Function.uncurry f)) (Metric.ball (t₀, y t₀) ε) :=
      (hs_diff1.mono hball).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hc_at : ContinuousAt (fderiv ℝ (Function.uncurry f)) (t₀, y t₀) :=
      hc_on.continuousAt (Metric.ball_mem_nhds _ hε_pos)
    exact hc_at.clm_apply continuousAt_const
  have hmvt_o : (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t) -
      deriv (f t₀) (y t₀) * (sioSpline y m t₀ h w t - y t)) =o[𝓝 t₀]
      (sioSpline y m t₀ h w - y) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.mem_nhds_iff] at hs_mem
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := hs_mem
    have hfd_at := Metric.continuousAt_iff.mp hfd_cont ε hε
    obtain ⟨η, hη_pos, hη⟩ := hfd_at
    let δ : ℝ := min ρ η
    have hδ_pos : 0 < δ := lt_min hρ_pos hη_pos
    have hs_lim : Tendsto (sioSpline y m t₀ h w) (𝓝 t₀) (𝓝 (y t₀)) := by
      have h0 : sioSpline y m t₀ h w t₀ = y t₀ := sioSpline_self y hm t₀ h w
      rw [← h0]
      exact (continuous_sioSpline y m t₀ h w).continuousAt
    have hy_lim : Tendsto y (𝓝 t₀) (𝓝 (y t₀)) := hy_diff.continuousAt
    filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos,
      hs_lim (Metric.ball_mem_nhds (y t₀) hδ_pos),
      hy_lim (Metric.ball_mem_nhds (y t₀) hδ_pos)] with t ht1 ht2 ht3
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht2 ht3
    rw [Metric.mem_ball, Real.dist_eq] at ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply]
    rcases eq_or_ne (y t) (sioSpline y m t₀ h w t) with heq | hne
    · simp [heq]
    · have hseg : ∀ z ∈ uIcc (y t) (sioSpline y m t₀ h w t),
          (t, z) ∈ Metric.ball (t₀, y t₀) ρ ∧ (t, z) ∈ Metric.ball (t₀, y t₀) η := by
        intro z hz
        have hzb : |z - y t₀| < δ := by
          rw [mem_uIcc] at hz
          rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_sub_lt_iff] at ht2 ht3 ⊢ <;>
            constructor <;> linarith
        simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
        exact ⟨⟨ht1.trans_le (min_le_left _ _), hzb.trans_le (min_le_left _ _)⟩,
          ⟨ht1.trans_le (min_le_right _ _), hzb.trans_le (min_le_right _ _)⟩⟩
      have hdiff_y : ∀ z ∈ uIcc (y t) (sioSpline y m t₀ h w t),
          HasDerivAt (f t) (fderiv ℝ (Function.uncurry f) (t, z) (0, 1)) z := by
        intro z hz
        have hmem := hρ_ball (hseg z hz).1
        have hf_at : HasFDerivAt (Function.uncurry f)
            (fderiv ℝ (Function.uncurry f) (t, z)) (t, z) :=
          ((hs_diff1.differentiableOn one_ne_zero (t, z) hmem).differentiableAt
            (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hseg z hz).1)
              hρ_ball)).hasFDerivAt
        have hlin : HasDerivAt (fun z' : ℝ ↦ (t, z')) (0, 1) z :=
          (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
        exact hf_at.comp_hasDerivAt z hlin
      have h0_mem : (t₀, y t₀) ∈ Metric.ball (t₀, y t₀) ρ := Metric.mem_ball_self hρ_pos
      have hf_at0 : HasFDerivAt (Function.uncurry f)
          (fderiv ℝ (Function.uncurry f) (t₀, y t₀)) (t₀, y t₀) :=
        ((hs_diff1.differentiableOn one_ne_zero _ (hρ_ball h0_mem)).differentiableAt
          (Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ_pos) hρ_ball)).hasFDerivAt
      have hd0 : HasDerivAt (f t₀) (fderiv ℝ (Function.uncurry f) (t₀, y t₀) (0, 1)) (y t₀) :=
        hf_at0.comp_hasDerivAt (y t₀) ((hasDerivAt_const (y t₀) t₀).prodMk (hasDerivAt_id (y t₀)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (f t) _ hlt
          (fun z hz ↦ (hdiff_y z (uIcc_of_le hlt.le ▸ hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦ hdiff_y z (uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hz))
        have hξ_uicc : ξ ∈ uIcc (y t) (sioSpline y m t₀ h w t) :=
          uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hξ
        have hdiff_ξ : |fderiv ℝ (Function.uncurry f) (t, ξ) (0, 1) - deriv (f t₀) (y t₀)| < ε := by
          rw [hd0.deriv]
          exact Real.dist_eq _ _ ▸ hη (hseg ξ hξ_uicc).2
        have hsub_eq : f t (sioSpline y m t₀ h w t) - f t (y t) =
            fderiv ℝ (Function.uncurry f) (t, ξ) (0, 1) * (sioSpline y m t₀ h w t - y t) :=
          (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
        rw [hsub_eq, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right hdiff_ξ.le (abs_nonneg _)
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (f t) _ hgt
          (fun z hz ↦ (hdiff_y z (uIcc_of_ge hgt.le ▸ hz)).continuousAt.continuousWithinAt)
          (fun z hz ↦ hdiff_y z (uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hz))
        have hξ_uicc : ξ ∈ uIcc (y t) (sioSpline y m t₀ h w t) :=
          uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hξ
        have hdiff_ξ : |fderiv ℝ (Function.uncurry f) (t, ξ) (0, 1) - deriv (f t₀) (y t₀)| < ε := by
          rw [hd0.deriv]
          exact Real.dist_eq _ _ ▸ hη (hseg ξ hξ_uicc).2
        have hsub_eq : f t (sioSpline y m t₀ h w t) - f t (y t) =
            fderiv ℝ (Function.uncurry f) (t, ξ) (0, 1) * (sioSpline y m t₀ h w t - y t) := by
          have h1 := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
          linarith
        rw [hsub_eq, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right hdiff_ξ.le (abs_nonneg _)
  have hrem_o : (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t) -
      (deriv (f t₀) (y t₀) * c) * (t - t₀) ^ m) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ m := by
    have h1 := hmvt_o.trans_isBigO hspline_sub
    have h2 : (fun t ↦ deriv (f t₀) (y t₀) * (u t - y t)) =o[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ m :=
      hu_sub.const_mul_left (deriv (f t₀) (y t₀))
    have heq : (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t) -
        (deriv (f t₀) (y t₀) * c) * (t - t₀) ^ m) =
        (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t) -
          deriv (f t₀) (y t₀) * (sioSpline y m t₀ h w t - y t)) +
        (fun t ↦ deriv (f t₀) (y t₀) * (u t - y t)) := by
      ext t; simp only [Pi.add_apply, u]; ring
    rw [heq]
    exact h1.add h2
  have hcd_f_spline : ContDiffAt ℝ m (fun t ↦ f t (sioSpline y m t₀ h w t)) t₀ := by
    have hp : ContDiffAt ℝ m (fun t ↦ (t, sioSpline y m t₀ h w t)) t₀ :=
      contDiffAt_id.prodMk hcd_spline
    have h0 : (t₀, sioSpline y m t₀ h w t₀) = (t₀, y t₀) := by rw [sioSpline_self y hm t₀ h w]
    have hf_at : ContDiffAt ℝ m (Function.uncurry f) (t₀, sioSpline y m t₀ h w t₀) := by
      rw [h0]; exact hf_diff
    change ContDiffAt ℝ m (Function.uncurry f ∘ fun t ↦ (t, sioSpline y m t₀ h w t)) t₀
    exact hf_at.comp t₀ hp
  have hcd_f_y : ContDiffAt ℝ m (fun t ↦ f t (y t)) t₀ := by
    change ContDiffAt ℝ m (Function.uncurry f ∘ fun t ↦ (t, y t)) t₀
    exact hf_diff.comp t₀ (contDiffAt_id.prodMk hy_diff)
  have hcd_term : ContDiffAt ℝ m (fun t : ℝ ↦ (deriv (f t₀) (y t₀) * c) * (t - t₀) ^ m) t₀ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)).contDiffAt
  have hcd_diff : ContDiffAt ℝ m (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t)) t₀ :=
    hcd_f_spline.sub hcd_f_y
  have hzero := iteratedDeriv_eq_zero_of_isLittleO (hcd_diff.sub hcd_term) hrem_o m le_rfl
  change iteratedDeriv m
      ((fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t)) -
        fun t ↦ (deriv (f t₀) (y t₀) * c) * (t - t₀) ^ m) t₀ = 0 at hzero
  have hsub1 : iteratedDeriv m (fun t ↦ f t (sioSpline y m t₀ h w t) - f t (y t)) t₀ =
      iteratedDeriv m (fun t ↦ f t (sioSpline y m t₀ h w t)) t₀ -
        iteratedDeriv m (fun t ↦ f t (y t)) t₀ :=
    iteratedDeriv_sub hcd_f_spline hcd_f_y
  rw [iteratedDeriv_sub hcd_diff hcd_term, hsub1, iteratedDeriv_const_mul_field,
    iteratedDeriv_sub_pow_self_eq m t₀] at hzero
  have hfac : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hprod : deriv (f t₀) (y t₀) * c * (m ! : ℝ) =
      deriv (f t₀) (y t₀) * ((m ! : ℝ) * sioCoeff y m t₀ h w - iteratedDeriv m y t₀) := by
    simp only [c]
    field_simp [hfac]
  linarith

/-! ### Asymptotic Approximation Order $\mathcal{O}(h^{m+1})$ and $\mathcal{O}(h^{m+2})$ -/

private lemma sub_sioTaylorPoly_isBigO {y : ℝ → ℝ} {n : ℕ} {t₀ : ℝ}
    (hy : ContDiffAt ℝ n y t₀) :
    (fun t : ℝ ↦ y t - sioTaylorPoly y n t₀ t) =O[𝓝 t₀] fun t : ℝ ↦ (t - t₀) ^ n := by
  obtain ⟨ε, hε_pos, htay⟩ := contDiffAt_taylorWithinEval_isLittleO hy
  have heq : (fun t : ℝ ↦ y t - sioTaylorPoly y n t₀ t) =
      (fun t : ℝ ↦ y t - taylorWithinEval y n (Metric.ball t₀ ε) t₀ t) +
      (fun t : ℝ ↦ ((n ! : ℝ)⁻¹ * iteratedDeriv n y t₀) * (t - t₀) ^ n) := by
    ext t
    simp only [Pi.add_apply, taylor_within_apply]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k y (Metric.ball t₀ ε) t₀ =
        (∑ k ∈ Finset.range n,
          ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k y (Metric.ball t₀ ε) t₀) +
        ((n ! : ℝ)⁻¹ * (t - t₀) ^ n) • iteratedDerivWithin n y (Metric.ball t₀ ε) t₀ :=
      Finset.sum_range_succ _ n
    have hsum_eq : ∑ k ∈ Finset.range n,
        ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k y (Metric.ball t₀ ε) t₀ =
        sioTaylorPoly y n t₀ t := by
      rw [sioTaylorPoly_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul,
        iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε_pos)]
    rw [hsplit, hsum_eq, smul_eq_mul,
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε_pos)]
    ring
  rw [heq]
  exact htay.isBigO.add ((isBigO_refl _ _).const_mul_left _)

private lemma abs_integral_sub_pow_le {t₀ h C : ℝ} {m : ℕ} {g : ℝ → ℝ}
    (hint : IntervalIntegrable g volume t₀ (t₀ + h))
    (hbd : ∀ t ∈ uIcc t₀ (t₀ + h), |g t| ≤ C * |t - t₀| ^ m) (hC : 0 ≤ C) :
    |∫ t in t₀..(t₀ + h), g t| ≤ (C / ((m : ℝ) + 1)) * |h| ^ (m + 1) := by
  have h1 := intervalIntegral.norm_integral_le_abs_integral_norm
    (a := t₀) (b := t₀ + h) (μ := volume) (f := g)
  have hint_norm : IntervalIntegrable (fun t ↦ ‖g t‖) volume t₀ (t₀ + h) := hint.norm
  have hint_rhs : IntervalIntegrable (fun t ↦ C * |t - t₀| ^ m) volume t₀ (t₀ + h) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow m)).intervalIntegrable _ _
  have h2 : |∫ t in t₀..(t₀ + h), ‖g t‖| ≤ |∫ t in t₀..(t₀ + h), C * |t - t₀| ^ m| := by
    rcases le_or_gt t₀ (t₀ + h) with hle | hlt
    · have hmono := intervalIntegral.integral_mono_on hle hint_norm hint_rhs fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hbd t (uIcc_of_le hle ▸ ht)
      have hn1 : 0 ≤ ∫ t in t₀..(t₀ + h), ‖g t‖ :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
      have hn2 : 0 ≤ ∫ t in t₀..(t₀ + h), C * |t - t₀| ^ m :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ by positivity
      rwa [abs_of_nonneg hn1, abs_of_nonneg hn2]
    · have hle : t₀ + h ≤ t₀ := hlt.le
      have hmono := intervalIntegral.integral_mono_on hle hint_norm.symm hint_rhs.symm fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hbd t (uIcc_of_ge hle ▸ ht)
      have hn1 : 0 ≤ ∫ t in (t₀ + h)..t₀, ‖g t‖ :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
      have hn2 : 0 ≤ ∫ t in (t₀ + h)..t₀, C * |t - t₀| ^ m :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ by positivity
      rw [intervalIntegral.integral_symm (t₀ + h) t₀,
        intervalIntegral.integral_symm (t₀ + h) t₀, abs_neg, abs_neg,
        abs_of_nonneg hn1, abs_of_nonneg hn2]
      exact hmono
  have hint_shift :
      (∫ t in t₀..(t₀ + h), |t - t₀| ^ m) = ∫ u in (0 : ℝ)..h, |u| ^ m := by
    have hshift := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ |u| ^ m) t₀
      (a := t₀) (b := t₀ + h)
    simpa [sub_self, add_sub_cancel_left] using hshift
  have habs_int : |∫ t in t₀..(t₀ + h), C * |t - t₀| ^ m| =
      (C / ((m : ℝ) + 1)) * |h| ^ (m + 1) := by
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC, hint_shift]
    have hval : |∫ u in (0 : ℝ)..h, |u| ^ m| = |h| ^ (m + 1) / ((m : ℝ) + 1) := by
      rcases le_or_gt 0 h with hh | hh
      · have heq : ∫ u in (0 : ℝ)..h, |u| ^ m = ∫ u in (0 : ℝ)..h, u ^ m :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le hh] at hu; rw [abs_of_nonneg hu.1]
        rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
          abs_of_nonneg (by positivity), abs_of_nonneg hh]
      · have hsymm : (∫ u in (0 : ℝ)..h, |u| ^ m) = -(∫ u in h..(0 : ℝ), |u| ^ m) :=
          intervalIntegral.integral_symm h 0
        have heq : (∫ u in h..(0 : ℝ), |u| ^ m) = ∫ u in h..(0 : ℝ), (-u) ^ m :=
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [uIcc_of_le hh.le] at hu; rw [abs_of_nonpos hu.2]
        have hshift : (∫ u in h..(0 : ℝ), (-u) ^ m) = ∫ v in (0 : ℝ)..(-h), v ^ m := by
          simpa using intervalIntegral.integral_comp_neg (fun v : ℝ ↦ v ^ m) (a := h) (b := 0)
        have hpos : 0 ≤ (-h) ^ (m + 1) / ((m : ℝ) + 1) := by
          have hneg : 0 < -h := neg_pos.mpr hh
          positivity
        rw [hsymm, heq, hshift, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, abs_neg,
          abs_of_nonneg hpos, abs_of_neg hh]
    rw [hval]
    ring
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (h2.trans_eq habs_int)

private lemma ivp_integral_eventually {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {t₀ y₀ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy₀ : y t₀ = y₀)
    (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧
      (∀ t, |t - t₀| ≤ δ → (t, y t) ∈ ivpRectangle t₀ y₀ a b) ∧
      (∀ t, |t - t₀| ≤ δ → y t = y₀ + ∫ τ in t₀..t, f τ (y τ)) ∧
      (∀ t, |t - t₀| ≤ δ → IntervalIntegrable (fun τ ↦ f τ (y τ)) volume t₀ t) := by
  rw [Metric.eventually_nhds_iff] at hy_sol
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hy_sol
  have hy_cont : ContinuousAt y t₀ :=
    (hr₁ (Metric.mem_ball_self hr₁_pos)).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hy_cont (b / 2) (by positivity)
  let δ : ℝ := min a (min (r₁ / 2) (r₂ / 2))
  have hδ_pos : 0 < δ := lt_min ha (lt_min (by positivity) (by positivity))
  have hδ_le_a : δ ≤ a := min_le_left _ _
  have hδ_lt_r₁ : δ < r₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
    (half_lt_self hr₁_pos))
  have hδ_lt_r₂ : δ < r₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt
    (half_lt_self hr₂_pos))
  have hmem : ∀ t, |t - t₀| ≤ δ → (t, y t) ∈ ivpRectangle t₀ y₀ a b := by
    intro t ht
    rw [mem_ivpRectangle_iff]
    refine ⟨ht.trans hδ_le_a, ?_⟩
    have hdist : dist t t₀ < r₂ := by rw [Real.dist_eq]; exact ht.trans_lt hδ_lt_r₂
    have hy_bd := hr₂ hdist
    rw [Real.dist_eq, hy₀] at hy_bd
    linarith
  have hsol_on : IsIVPSolutionOn f t₀ y₀ (Icc (t₀ - δ) (t₀ + δ)) y := by
    refine ⟨hy₀, fun t ht ↦ ?_⟩
    have hdist : dist t t₀ < r₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ht.1, ht.2, hδ_lt_r₁]
    exact (hr₁ hdist).hasDerivWithinAt
  have hcont_on : ContinuousOn (fun τ ↦ f τ (y τ)) (Icc (t₀ - δ) (t₀ + δ)) := by
    have hcont_y_on : ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) := fun t ht ↦
      (hsol_on.2 t ht).continuousWithinAt
    refine hf_cont.comp (continuousOn_id.prodMk hcont_y_on) fun t ht ↦ hmem t ?_
    rw [abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ, hδ_pos, hδ_le_a, hmem, ?_, ?_⟩
  · intro t ht
    have ht_icc : t ∈ Icc (t₀ - δ) (t₀ + δ) := by
      rw [abs_sub_le_iff] at ht; constructor <;> linarith [ht.1, ht.2]
    have ht₀_icc : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := by constructor <;> linarith
    exact eq_add_integral_of_isIVPSolutionOn (convex_Icc _ _).ordConnected ht₀_icc hsol_on
      hcont_on ht_icc
  · intro t ht
    have ht_icc : t ∈ Icc (t₀ - δ) (t₀ + δ) := by
      rw [abs_sub_le_iff] at ht; constructor <;> linarith [ht.1, ht.2]
    have ht₀_icc : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := by constructor <;> linarith
    exact (hcont_on.mono ((convex_Icc _ _).ordConnected.uIcc_subset ht₀_icc
      ht_icc)).intervalIntegrable

private lemma uIcc_abs_sub_le' {t₀ h t : ℝ} (ht : t ∈ uIcc t₀ (t₀ + h)) : |t - t₀| ≤ |h| := by
  rcases le_or_gt 0 h with hh | hh
  · rw [uIcc_of_le (by linarith)] at ht
    rw [abs_of_nonneg hh, abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2]
  · rw [uIcc_of_ge (by linarith)] at ht
    rw [abs_of_neg hh, abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2]

/-- Suppose $m \ge 1$, $y$ solves $y'(t) = f(t, y(t))$ near $t_0$ with $y(t_0) = y_0$ and
$y \in C^m$ at $t_0$, $f$ is continuous on
$\mathcal{R} = [t_0 - a, t_0 + a] \times [y_0 - b, y_0 + b]$ and $K$-Lipschitz in $y$, and the
weight family $w(h)$ eventually lies in $I = [y_0 - b/3, y_0 + b/3]$ and approximates $y(t_0 + h)$
to order $m$ ($w(h) - y(t_0 + h) = \mathcal{O}(h^m)$ on punctured neighborhoods of $0$). Then
$$|G_h(w(h)) - y(t_0 + h)| = \mathcal{O}(h^{m+1}) \quad \text{as } h \to 0.$$ -/
theorem sioOperator_sub_isBigO {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ y₀ a b : ℝ} {K : NNReal} (ha : 0 < a) (hb : 0 < b) (hy₀ : y t₀ = y₀)
    (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hy_diff : ContDiffAt ℝ m y t₀)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_lip : ∀ t, |t - t₀| ≤ a → LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b)))
    {w : ℝ → ℝ} (hw_mem : ∀ᶠ h in 𝓝 0, w h ∈ Icc (y₀ - b / 3) (y₀ + b / 3))
    (hw_order : (fun h ↦ w h - y (t₀ + h)) =O[𝓝[≠] 0] fun h ↦ h ^ m) :
    (fun h ↦ sioOperator f y m t₀ h (w h) - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (m + 1) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le_a, hy_mem, hy_int, hy_intable⟩ :=
    ivp_integral_eventually ha hb hy₀ hy_sol hf_cont
  have hrem_y := sub_sioTaylorPoly_isBigO hy_diff
  rw [Asymptotics.isBigO_iff] at hrem_y hw_order
  obtain ⟨C₁, hC₁⟩ := hrem_y
  obtain ⟨C₂, hC₂⟩ := hw_order
  let C : ℝ := max C₁ 0 + (max C₂ 0 + max C₁ 0)
  have hC_nonneg : 0 ≤ C := by positivity
  rw [Metric.eventually_nhds_iff] at hC₁ hw_mem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₂
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hC₁
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hC₂
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := hw_mem
  have hcont_tay : ContinuousAt (sioTaylorPoly y m t₀) t₀ :=
    (continuous_sioTaylorPoly y m t₀).continuousAt
  obtain ⟨r₄, hr₄_pos, hr₄⟩ := Metric.continuousAt_iff.mp hcont_tay (b / 3) (by positivity)
  let r : ℝ := min δ₁ (min r₁ (min r₂ (min r₃ r₄)))
  have hr_pos : 0 < r := lt_min hδ₁_pos (lt_min hr₁_pos (lt_min hr₂_pos (lt_min hr₃_pos hr₄_pos)))
  refine Asymptotics.isBigO_iff.mpr ⟨(K : ℝ) * C / ((m : ℝ) + 1), ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh_δ₁ : |h| ≤ δ₁ := hh.le.trans (min_le_left _ _)
  have hh_r₁ : |h| < r₁ := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_r₂ : |h| < r₂ := hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hh_r₃ : |h| < r₃ := hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hh_r₄ : |h| < r₄ := hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp [hy₀]
  · have hw_in : w h ∈ Icc (y₀ - b / 3) (y₀ + b / 3) :=
      hr₃ (by rw [dist_zero_right, Real.norm_eq_abs]; exact hh_r₃)
    have hw_abs : |w h - y₀| ≤ b / 3 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hw_in.1, hw_in.2]
    have htay_lt : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 := by
      intro t ht
      have hdist : dist t t₀ < r₄ := by rw [Real.dist_eq]; exact ht.trans_lt hh_r₄
      have hval := hr₄ hdist
      rwa [Real.dist_eq, sioTaylorPoly_self y hm t₀, hy₀] at hval
    have hmem_s : ∀ t ∈ uIcc t₀ (t₀ + h),
        (t, sioSpline y m t₀ h (w h) t) ∈ ivpRectangle t₀ y₀ a b := by
      intro t ht
      exact mem_ivpRectangle_of_sioTaylorPoly_lt (hh_δ₁.trans hδ₁_le_a) hh_ne hw_abs htay_lt
        (uIcc_abs_sub_le' ht)
    have hint_s : IntervalIntegrable (fun t ↦ f t (sioSpline y m t₀ h (w h) t)) volume t₀
        (t₀ + h) := by
      refine ContinuousOn.intervalIntegrable ?_
      exact hf_cont.comp (continuous_id.prodMk (continuous_sioSpline y m t₀ h (w h))).continuousOn
        fun t ht ↦ hmem_s t ht
    have hint_y : IntervalIntegrable (fun t ↦ f t (y t)) volume t₀ (t₀ + h) := by
      refine hy_intable (t₀ + h) ?_
      simpa only [add_sub_cancel_left] using hh_δ₁
    have hy_eq := hy_int (t₀ + h) (by simpa only [add_sub_cancel_left] using hh_δ₁)
    have hsub_eq : sioOperator f y m t₀ h (w h) - y (t₀ + h) =
        ∫ t in t₀..(t₀ + h), (f t (sioSpline y m t₀ h (w h) t) - f t (y t)) := by
      rw [sioOperator_apply, hy₀, hy_eq, add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub hint_s hint_y).symm
    have hcoeff_bd : |sioCoeff y m t₀ h (w h)| ≤ max C₂ 0 + max C₁ 0 := by
      have hw_bd := hr₂ (by rw [dist_zero_right, Real.norm_eq_abs]; exact hh_r₂) hh_ne
      have hy_bd := hr₁ (by rw [Real.dist_eq, add_sub_cancel_left]; exact hh_r₁)
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_pow] at hw_bd hy_bd
      have htri : |w h - sioTaylorPoly y m t₀ (t₀ + h)| ≤
          |w h - y (t₀ + h)| + |y (t₀ + h) - sioTaylorPoly y m t₀ (t₀ + h)| := by
        have heq : w h - sioTaylorPoly y m t₀ (t₀ + h) =
            (w h - y (t₀ + h)) + (y (t₀ + h) - sioTaylorPoly y m t₀ (t₀ + h)) := by ring
        rw [heq]; exact abs_add_le _ _
      have hsum_le : |w h - sioTaylorPoly y m t₀ (t₀ + h)| ≤ (max C₂ 0 + max C₁ 0) * |h| ^ m := by
        calc
          |w h - sioTaylorPoly y m t₀ (t₀ + h)|
              ≤ C₂ * |h| ^ m + C₁ * |h| ^ m := htri.trans (add_le_add hw_bd hy_bd)
          _ ≤ max C₂ 0 * |h| ^ m + max C₁ 0 * |h| ^ m := by
                gcongr <;> [exact le_max_left _ _; exact le_max_left _ _]
          _ = (max C₂ 0 + max C₁ 0) * |h| ^ m := by ring
      rw [sioCoeff_def, abs_div, abs_pow]
      have hpow_pos : 0 < |h| ^ m := pow_pos (abs_pos.mpr hh_ne) m
      exact (div_le_iff₀ hpow_pos).mpr hsum_le
    have hpt_bd : ∀ t ∈ uIcc t₀ (t₀ + h),
        |f t (sioSpline y m t₀ h (w h) t) - f t (y t)| ≤ ((K : ℝ) * C) * |t - t₀| ^ m := by
      intro t ht
      have ht_le_h : |t - t₀| ≤ |h| := uIcc_abs_sub_le' ht
      have ht_r₁ : |t - t₀| < r₁ := ht_le_h.trans_lt hh_r₁
      have ht_δ₁ : |t - t₀| ≤ δ₁ := ht_le_h.trans hh_δ₁
      have hs_mem := hmem_s t ht
      have hy_mem_t := hy_mem t ht_δ₁
      rw [mem_ivpRectangle_iff] at hs_mem hy_mem_t
      have hsb := abs_sub_le_iff.mp hs_mem.2
      have hyb := abs_sub_le_iff.mp hy_mem_t.2
      have hs_icc : sioSpline y m t₀ h (w h) t ∈ Icc (y₀ - b) (y₀ + b) :=
        ⟨by linarith [hsb.2], by linarith [hsb.1]⟩
      have hy_icc : y t ∈ Icc (y₀ - b) (y₀ + b) :=
        ⟨by linarith [hyb.2], by linarith [hyb.1]⟩
      have hlip_t := (hf_lip t hs_mem.1).dist_le_mul _ hs_icc _ hy_icc
      rw [Real.dist_eq, Real.dist_eq] at hlip_t
      have hsp_y : |sioSpline y m t₀ h (w h) t - y t| ≤ C * |t - t₀| ^ m := by
        have hrem_t := hr₁ (by rw [Real.dist_eq]; exact ht_r₁)
        simp only [Real.norm_eq_abs, abs_pow] at hrem_t
        have htri : |sioSpline y m t₀ h (w h) t - y t| ≤
            |sioTaylorPoly y m t₀ t - y t| + |sioCoeff y m t₀ h (w h) * (t - t₀) ^ m| := by
          have heq : sioSpline y m t₀ h (w h) t - y t =
              (sioTaylorPoly y m t₀ t - y t) + sioCoeff y m t₀ h (w h) * (t - t₀) ^ m := by
            rw [sioSpline_apply]; ring
          rw [heq]; exact abs_add_le _ _
        rw [abs_sub_comm (sioTaylorPoly y m t₀ t) (y t), abs_mul, abs_pow] at htri
        have hmul_le : |sioCoeff y m t₀ h (w h)| * |t - t₀| ^ m ≤
            (max C₂ 0 + max C₁ 0) * |t - t₀| ^ m :=
          mul_le_mul_of_nonneg_right hcoeff_bd (pow_nonneg (abs_nonneg _) m)
        calc
          |sioSpline y m t₀ h (w h) t - y t|
              ≤ C₁ * |t - t₀| ^ m + (max C₂ 0 + max C₁ 0) * |t - t₀| ^ m :=
                htri.trans (add_le_add hrem_t hmul_le)
          _ ≤ max C₁ 0 * |t - t₀| ^ m + (max C₂ 0 + max C₁ 0) * |t - t₀| ^ m := by
                gcongr; exact le_max_left _ _
          _ = C * |t - t₀| ^ m := by simp only [C]; ring
      calc
        |f t (sioSpline y m t₀ h (w h) t) - f t (y t)|
            ≤ (K : ℝ) * |sioSpline y m t₀ h (w h) t - y t| := hlip_t
        _ ≤ (K : ℝ) * (C * |t - t₀| ^ m) := by gcongr
        _ = ((K : ℝ) * C) * |t - t₀| ^ m := by ring
    have hint_bd := abs_integral_sub_pow_le (hint_s.sub hint_y) hpt_bd (by positivity)
    rw [hsub_eq]
    simpa only [mul_div_assoc', div_mul_eq_mul_div] using hint_bd

/-- Variant of `sioOperator_sub_isBigO` phrased directly in terms of boundedness of the spline
parameter `sioCoeff y m t₀ h (w h) = O(1)` as `h → 0`. -/
theorem sioOperator_sub_isBigO_of_coeff_isBigO {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ y₀ a b : ℝ} {K : NNReal} (ha : 0 < a) (hb : 0 < b) (hy₀ : y t₀ = y₀)
    (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hy_diff : ContDiffAt ℝ m y t₀)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_lip : ∀ t, |t - t₀| ≤ a → LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b)))
    {w : ℝ → ℝ} (hw_mem : ∀ᶠ h in 𝓝 0, w h ∈ Icc (y₀ - b / 3) (y₀ + b / 3))
    (hsm : (fun h ↦ sioCoeff y m t₀ h (w h)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ))) :
    (fun h ↦ sioOperator f y m t₀ h (w h) - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (m + 1) := by
  have hrem_y := sub_sioTaylorPoly_isBigO hy_diff
  have hrem_h : (fun h : ℝ ↦ sioTaylorPoly y m t₀ (t₀ + h) - y (t₀ + h)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ m := by
    have htend : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[≠] 0) (𝓝 t₀) := by
      have hcont : ContinuousAt (fun h : ℝ ↦ t₀ + h) 0 :=
        continuousAt_const.add continuousAt_id
      have ht0 : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
        simpa only [add_zero] using hcont.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hcomp := (hrem_y.comp_tendsto htend).neg_left
    refine hcomp.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun h ↦ ?_)
    · simp [Function.comp_apply]
    · simp [Function.comp_apply]
  have hdiff_tay : (fun h : ℝ ↦ w h - sioTaylorPoly y m t₀ (t₀ + h)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ m := by
    rw [Asymptotics.isBigO_iff] at hsm ⊢
    obtain ⟨C, hC⟩ := hsm
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
    have hne' : h ≠ 0 := hne
    have hpow_ne : h ^ m ≠ 0 := pow_ne_zero m hne'
    have heq : w h - sioTaylorPoly y m t₀ (t₀ + h) = sioCoeff y m t₀ h (w h) * h ^ m := by
      rw [sioCoeff_def, div_mul_cancel₀ _ hpow_ne]
    rw [heq, Real.norm_eq_abs, abs_mul]
    rw [Real.norm_eq_abs, norm_one, mul_one] at hh
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg (h ^ m))
  have hw_order : (fun h ↦ w h - y (t₀ + h)) =O[𝓝[≠] 0] fun h ↦ h ^ m := by
    have heq : (fun h ↦ w h - y (t₀ + h)) =
        (fun h ↦ w h - sioTaylorPoly y m t₀ (t₀ + h)) +
          (fun h ↦ sioTaylorPoly y m t₀ (t₀ + h) - y (t₀ + h)) := by
      ext h; simp only [Pi.add_apply]; ring
    rw [heq]
    exact hdiff_tay.add hrem_h
  exact sioOperator_sub_isBigO hm ha hb hy₀ hy_sol hy_diff hf_cont hf_lip hw_mem hw_order

/-! ### Fixed-Point Error Order $\mathcal{O}(h^{m+2})$ -/

/-- Existence of a family of fixed points $\tilde{w}(h) \in [y_0 - b/3, y_0 + b/3]$ of $G_h$
for all sufficiently small $h$. -/
theorem exists_eventually_fixedPoint_sioOperator {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ y₀ a b M : ℝ} {K : NNReal} (ha : 0 < a) (hb : 0 < b) (hy₀ : y t₀ = y₀)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - t₀| ≤ a → LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b))) :
    ∃ wTilde : ℝ → ℝ, ∀ᶠ h in 𝓝 0,
      wTilde h ∈ Icc (y₀ - b / 3) (y₀ + b / 3) ∧ sioOperator f y m t₀ h (wTilde h) = wTilde h := by
  have hM : 0 ≤ M := (abs_nonneg (f t₀ y₀)).trans
    (hf_bound t₀ y₀ (mem_ivpRectangle_iff.mpr ⟨by simp [ha.le], by simp [hb.le]⟩))
  have hcont_tay : ContinuousAt (sioTaylorPoly y m t₀) t₀ :=
    (continuous_sioTaylorPoly y m t₀).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_tay (b / 3) (by positivity)
  let h₀ : ℝ := min a (δ / 2)
  have hh₀_pos : 0 < h₀ := lt_min ha (by positivity)
  have hh₀_le_a : |h₀| ≤ a := by rw [abs_of_pos hh₀_pos]; exact min_le_left _ _
  have hh₀_lt_δ : h₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have htaylor : ∀ t, |t - t₀| ≤ |h₀| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 := by
    intro t ht
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq]; exact ht.trans_lt (by rwa [abs_of_pos hh₀_pos])
    have hval := hδ hdist
    rwa [Real.dist_eq, sioTaylorPoly_self y hm t₀, hy₀] at hval
  let r₁ : ℝ := min h₀ (min ((b / 3) / (M + 1)) (((m : ℝ) + 1) / ((K : ℝ) + 1)))
  have hr₁_pos : 0 < r₁ := lt_min hh₀_pos (lt_min (by positivity) (by positivity))
  have hex : ∀ α : ℝ, |α| < r₁ →
      ∃ w, w ∈ Icc (y₀ - b / 3) (y₀ + b / 3) ∧ sioOperator f y m t₀ α w = w := by
    intro α hα
    have hαh : |α| < |h₀| := by
      rw [abs_of_pos hh₀_pos]; exact hα.trans_le (min_le_left _ _)
    have hαM : M * |α| < b / 3 := by
      have h1 : |α| < (b / 3) / (M + 1) :=
        hα.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : (M + 1) * |α| < b / 3 := (lt_div_iff₀' (by positivity : 0 < M + 1)).mp h1
      nlinarith [abs_nonneg α]
    have hαK : (K : ℝ) * |α| < (m : ℝ) + 1 := by
      have h1 : |α| < ((m : ℝ) + 1) / ((K : ℝ) + 1) :=
        hα.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : ((K : ℝ) + 1) * |α| < (m : ℝ) + 1 :=
        (lt_div_iff₀' (by positivity : 0 < (K : ℝ) + 1)).mp h1
      nlinarith [abs_nonneg α]
    exact (existsUnique_fixedPoint_sioOperator hb hy₀ hh₀_le_a hαh hαM hαK htaylor
      hf_cont hf_bound hf_lip).exists
  classical
  refine ⟨fun α ↦ if h : |α| < r₁ then Classical.choose (hex α h) else y₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr₁_pos] with α hα
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hα
  simp only [hα, ↓reduceDIte]
  exact Classical.choose_spec (hex α hα)

/-- Suppose $m \ge 1$, $y$ solves $y'(t) = f(t, y(t))$ near $t_0$ with $y(t_0) = y_0$ and
$y \in C^{m+1}$ at $t_0$, and $f$ is continuous and $K$-Lipschitz in $y$ on $\mathcal{R}$. Then
for any family of fixed points $\tilde{w}(h) \in I = [y_0 - b/3, y_0 + b/3]$ of $G_h$ near
$h = 0$,
$$|\tilde{w}(h) - y(t_0 + h)| = \mathcal{O}(h^{m+2}) \quad \text{as } h \to 0.$$ -/
theorem sioFixedPoint_sub_isBigO {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {t₀ y₀ a b : ℝ} {K : NNReal} (ha : 0 < a) (hb : 0 < b) (hy₀ : y t₀ = y₀)
    (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hy_diff : ContDiffAt ℝ (m + 1) y t₀)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_lip : ∀ t, |t - t₀| ≤ a → LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b)))
    {wTilde : ℝ → ℝ}
    (hwTilde : ∀ᶠ h in 𝓝 0,
      wTilde h ∈ Icc (y₀ - b / 3) (y₀ + b / 3) ∧ sioOperator f y m t₀ h (wTilde h) = wTilde h) :
    (fun h ↦ wTilde h - y (t₀ + h)) =O[𝓝 0] fun h ↦ h ^ (m + 2) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le_a, hy_mem, hy_int, hy_intable⟩ :=
    ivp_integral_eventually ha hb hy₀ hy_sol hf_cont
  have hrem_y := sub_sioTaylorPoly_isBigO hy_diff
  rw [Asymptotics.isBigO_iff] at hrem_y
  obtain ⟨C₂, hC₂⟩ := hrem_y
  let C : ℝ := max C₂ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  rw [Metric.eventually_nhds_iff] at hC₂
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hC₂
  have hcont_tay : ContinuousAt (sioTaylorPoly y m t₀) t₀ :=
    (continuous_sioTaylorPoly y m t₀).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_tay (b / 3) (by positivity)
  have hy_cont : ContinuousAt y t₀ := hy_diff.continuousAt
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.continuousAt_iff.mp hy_cont (b / 3) (by positivity)
  let r₄ : ℝ := ((m : ℝ) + 1) / (2 * ((K : ℝ) + 1))
  have hr₄_pos : 0 < r₄ := by positivity
  rw [Metric.eventually_nhds_iff] at hwTilde
  obtain ⟨r₅, hr₅_pos, hr₅⟩ := hwTilde
  let h₀ : ℝ := min δ₁ (min r₁ (min (r₂ / 2) (min r₃ (min r₄ r₅))))
  have hh₀_pos : 0 < h₀ :=
    lt_min hδ₁_pos (lt_min hr₁_pos (lt_min (by positivity) (lt_min hr₃_pos
      (lt_min hr₄_pos hr₅_pos))))
  have hh₀_le_a : |h₀| ≤ a := by
    rw [abs_of_pos hh₀_pos]
    exact (min_le_left _ _).trans hδ₁_le_a
  have hh₀_lt_r₂ : h₀ < r₂ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self hr₂_pos)))
  have htaylor₀ : ∀ t, |t - t₀| ≤ |h₀| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 := by
    intro t ht
    have hdist : dist t t₀ < r₂ := by
      rw [Real.dist_eq]; exact ht.trans_lt (by rwa [abs_of_pos hh₀_pos])
    have hval := hr₂ hdist
    rwa [Real.dist_eq, sioTaylorPoly_self y hm t₀, hy₀] at hval
  refine Asymptotics.isBigO_iff.mpr ⟨4 * (K : ℝ) * C / ((m : ℝ) + 1), ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hh₀_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh_h₀ : |h| < |h₀| := by rwa [abs_of_pos hh₀_pos]
  have hh_δ₁ : |h| ≤ δ₁ := hh.le.trans (min_le_left _ _)
  have hh_r₁ : |h| < r₁ := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_r₂ : |h| < r₂ := hh.trans hh₀_lt_r₂
  have hh_r₃ : |h| < r₃ := hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hh_r₄ : |h| < r₄ := hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hh_r₅ : |h| < r₅ := hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hw_spec := hr₅ (by rw [dist_zero_right, Real.norm_eq_abs]; exact hh_r₅)
  rcases eq_or_ne h 0 with rfl | hh_ne
  · have hfp0 := hw_spec.2
    rw [sioOperator_zero, hy₀] at hfp0
    simp [← hfp0, hy₀]
  · have hyh_in : y (t₀ + h) ∈ Icc (y₀ - b / 3) (y₀ + b / 3) := by
      have hd : dist (t₀ + h) t₀ < r₃ := by
        rw [Real.dist_eq, add_sub_cancel_left]; exact hh_r₃
      have hval := hr₃ hd
      rw [Real.dist_eq, hy₀, abs_sub_lt_iff] at hval
      constructor <;> linarith [hval.1, hval.2]
    have hlip_op := (lipschitzOnWith_sioOperator hh₀_le_a hh_h₀ htaylor₀ hf_cont
      hf_lip).dist_le_mul _ hw_spec.1 _ hyh_in
    rw [Real.dist_eq, Real.dist_eq, hw_spec.2] at hlip_op
    have hcoef_eq : ↑((K : NNReal) * ⟨|h|, abs_nonneg h⟩ / ⟨(m : ℝ) + 1, by positivity⟩) =
        (K : ℝ) * |h| / ((m : ℝ) + 1) := rfl
    rw [hcoef_eq] at hlip_op
    have hmem_s : ∀ t ∈ uIcc t₀ (t₀ + h),
        (t, sioSpline y m t₀ h (y (t₀ + h)) t) ∈ ivpRectangle t₀ y₀ a b := by
      intro t ht
      have hy_abs : |y (t₀ + h) - y₀| ≤ b / 3 := by
        rw [abs_sub_le_iff]; constructor <;> linarith [hyh_in.1, hyh_in.2]
      exact mem_ivpRectangle_of_sioTaylorPoly_lt (hh_δ₁.trans hδ₁_le_a) hh_ne hy_abs
        (fun t' ht' ↦ htaylor₀ t' (ht'.trans hh_h₀.le)) (uIcc_abs_sub_le' ht)
    have hint_s : IntervalIntegrable (fun t ↦ f t (sioSpline y m t₀ h (y (t₀ + h)) t)) volume t₀
        (t₀ + h) :=
      ContinuousOn.intervalIntegrable (hf_cont.comp
        (continuous_id.prodMk (continuous_sioSpline y m t₀ h (y (t₀ + h)))).continuousOn
        fun t ht ↦ hmem_s t ht)
    have hint_y : IntervalIntegrable (fun t ↦ f t (y t)) volume t₀ (t₀ + h) :=
      hy_intable (t₀ + h) (by simpa only [add_sub_cancel_left] using hh_δ₁)
    have hy_eq := hy_int (t₀ + h) (by simpa only [add_sub_cancel_left] using hh_δ₁)
    have hsub_eq : sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h) =
        ∫ t in t₀..(t₀ + h), (f t (sioSpline y m t₀ h (y (t₀ + h)) t) - f t (y t)) := by
      rw [sioOperator_apply, hy₀]
      nth_rw 2 [hy_eq]
      rw [add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub hint_s hint_y).symm
    let c₀ : ℝ := (m ! : ℝ)⁻¹ * iteratedDeriv m y t₀
    have htay_succ : ∀ t : ℝ, sioTaylorPoly y (m + 1) t₀ t =
        sioTaylorPoly y m t₀ t + c₀ * (t - t₀) ^ m := by
      intro t
      simp only [sioTaylorPoly_apply, Finset.sum_range_succ, c₀]
      ring
    have hcoeff_c₀ : |sioCoeff y m t₀ h (y (t₀ + h)) - c₀| ≤ C * |h| := by
      have hy_rem := hr₁ (by rw [Real.dist_eq, add_sub_cancel_left]; exact hh_r₁)
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_pow, htay_succ] at hy_rem
      have hle_C : |y (t₀ + h) - (sioTaylorPoly y m t₀ (t₀ + h) + c₀ * h ^ m)| ≤
          C * |h| ^ (m + 1) := by
        refine hy_rem.trans ?_
        gcongr
        exact le_max_left _ _
      have hpow_pos : 0 < |h| ^ m := pow_pos (abs_pos.mpr hh_ne) m
      have heq_sub : sioCoeff y m t₀ h (y (t₀ + h)) - c₀ =
          (y (t₀ + h) - (sioTaylorPoly y m t₀ (t₀ + h) + c₀ * h ^ m)) / h ^ m := by
        rw [sioCoeff_def]
        have hpow_ne : h ^ m ≠ 0 := pow_ne_zero m hh_ne
        field_simp [hpow_ne]
        ring
      rw [heq_sub, abs_div, abs_pow, div_le_iff₀ hpow_pos]
      calc
        |y (t₀ + h) - (sioTaylorPoly y m t₀ (t₀ + h) + c₀ * h ^ m)|
            ≤ C * |h| ^ (m + 1) := hle_C
        _ = (C * |h|) * |h| ^ m := by rw [pow_succ]; ring
    have hpt_bd : ∀ t ∈ uIcc t₀ (t₀ + h),
        |f t (sioSpline y m t₀ h (y (t₀ + h)) t) - f t (y t)| ≤
          (2 * (K : ℝ) * C * |h|) * |t - t₀| ^ m := by
      intro t ht
      have ht_le_h : |t - t₀| ≤ |h| := uIcc_abs_sub_le' ht
      have ht_r₁ : |t - t₀| < r₁ := ht_le_h.trans_lt hh_r₁
      have ht_δ₁ : |t - t₀| ≤ δ₁ := ht_le_h.trans hh_δ₁
      have hs_mem := hmem_s t ht
      have hy_mem_t := hy_mem t ht_δ₁
      rw [mem_ivpRectangle_iff] at hs_mem hy_mem_t
      have hsb := abs_sub_le_iff.mp hs_mem.2
      have hyb := abs_sub_le_iff.mp hy_mem_t.2
      have hs_icc : sioSpline y m t₀ h (y (t₀ + h)) t ∈ Icc (y₀ - b) (y₀ + b) :=
        ⟨by linarith [hsb.2], by linarith [hsb.1]⟩
      have hy_icc : y t ∈ Icc (y₀ - b) (y₀ + b) :=
        ⟨by linarith [hyb.2], by linarith [hyb.1]⟩
      have hlip_t := (hf_lip t hs_mem.1).dist_le_mul _ hs_icc _ hy_icc
      rw [Real.dist_eq, Real.dist_eq] at hlip_t
      have hy_rem_t := hr₁ (by rw [Real.dist_eq]; exact ht_r₁)
      simp only [Real.norm_eq_abs, abs_pow, htay_succ] at hy_rem_t
      have hsp_y : |sioSpline y m t₀ h (y (t₀ + h)) t - y t| ≤ (2 * C * |h|) * |t - t₀| ^ m := by
        have heq_sp : sioSpline y m t₀ h (y (t₀ + h)) t - y t =
            ((sioTaylorPoly y m t₀ t + c₀ * (t - t₀) ^ m) - y t) +
              (sioCoeff y m t₀ h (y (t₀ + h)) - c₀) * (t - t₀) ^ m := by
          rw [sioSpline_apply]; ring
        rw [heq_sp]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm, abs_mul, abs_pow]
        have h1 : |y t - (sioTaylorPoly y m t₀ t + c₀ * (t - t₀) ^ m)| ≤
            C * |h| * |t - t₀| ^ m := by
          calc
            |y t - (sioTaylorPoly y m t₀ t + c₀ * (t - t₀) ^ m)|
                ≤ C₂ * |t - t₀| ^ (m + 1) := hy_rem_t
            _ ≤ C * |t - t₀| ^ (m + 1) := by gcongr; exact le_max_left _ _
            _ = (C * |t - t₀|) * |t - t₀| ^ m := by rw [pow_succ]; ring
            _ ≤ (C * |h|) * |t - t₀| ^ m := by gcongr
        have h2 : |sioCoeff y m t₀ h (y (t₀ + h)) - c₀| * |t - t₀| ^ m ≤
            (C * |h|) * |t - t₀| ^ m :=
          mul_le_mul_of_nonneg_right hcoeff_c₀ (pow_nonneg (abs_nonneg _) m)
        calc
          |y t - (sioTaylorPoly y m t₀ t + c₀ * (t - t₀) ^ m)| +
              |sioCoeff y m t₀ h (y (t₀ + h)) - c₀| * |t - t₀| ^ m
              ≤ (C * |h|) * |t - t₀| ^ m + (C * |h|) * |t - t₀| ^ m := add_le_add h1 h2
          _ = (2 * C * |h|) * |t - t₀| ^ m := by ring
      calc
        |f t (sioSpline y m t₀ h (y (t₀ + h)) t) - f t (y t)|
            ≤ (K : ℝ) * |sioSpline y m t₀ h (y (t₀ + h)) t - y t| := hlip_t
        _ ≤ (K : ℝ) * ((2 * C * |h|) * |t - t₀| ^ m) := by gcongr
        _ = (2 * (K : ℝ) * C * |h|) * |t - t₀| ^ m := by ring
    have hgy_bd : |sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h)| ≤
        (2 * (K : ℝ) * C / ((m : ℝ) + 1)) * |h| ^ (m + 2) := by
      have hint_bd := abs_integral_sub_pow_le (hint_s.sub hint_y) hpt_bd (by positivity)
      rw [hsub_eq]
      refine hint_bd.trans_eq ?_
      rw [show m + 2 = m + 1 + 1 by omega, pow_succ]
      ring
    have htri : |wTilde h - y (t₀ + h)| ≤
        ((K : ℝ) * |h| / ((m : ℝ) + 1)) * |wTilde h - y (t₀ + h)| +
          |sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h)| := by
      have heq : wTilde h - y (t₀ + h) =
          (wTilde h - sioOperator f y m t₀ h (y (t₀ + h))) +
            (sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h)) := by ring
      calc
        |wTilde h - y (t₀ + h)|
            ≤ |wTilde h - sioOperator f y m t₀ h (y (t₀ + h))| +
                |sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h)| := by
              rw [heq]; exact abs_add_le _ _
        _ ≤ ((K : ℝ) * |h| / ((m : ℝ) + 1)) * |wTilde h - y (t₀ + h)| +
              |sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h)| := by
              gcongr
    have hk_half : (K : ℝ) * |h| / ((m : ℝ) + 1) ≤ 1 / 2 := by
      have h1 : |h| < ((m : ℝ) + 1) / (2 * ((K : ℝ) + 1)) := hh_r₄
      have h2 : 2 * ((K : ℝ) + 1) * |h| < (m : ℝ) + 1 := (lt_div_iff₀' (by positivity)).mp h1
      have h3 : 2 * (K : ℝ) * |h| ≤ (m : ℝ) + 1 := by nlinarith [abs_nonneg h]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hhalf_le : (1 / 2 : ℝ) * |wTilde h - y (t₀ + h)| ≤
        (1 - (K : ℝ) * |h| / ((m : ℝ) + 1)) * |wTilde h - y (t₀ + h)| := by
      gcongr
      linarith
    have hcomb : (1 / 2 : ℝ) * |wTilde h - y (t₀ + h)| ≤
        (2 * (K : ℝ) * C / ((m : ℝ) + 1)) * |h| ^ (m + 2) := by
      calc
        (1 / 2 : ℝ) * |wTilde h - y (t₀ + h)|
            ≤ (1 - (K : ℝ) * |h| / ((m : ℝ) + 1)) * |wTilde h - y (t₀ + h)| := hhalf_le
        _ ≤ |sioOperator f y m t₀ h (y (t₀ + h)) - y (t₀ + h)| := by linarith
        _ ≤ (2 * (K : ℝ) * C / ((m : ℝ) + 1)) * |h| ^ (m + 2) := hgy_bd
    calc
      |wTilde h - y (t₀ + h)| = 2 * ((1 / 2 : ℝ) * |wTilde h - y (t₀ + h)|) := by ring
      _ ≤ 2 * ((2 * (K : ℝ) * C / ((m : ℝ) + 1)) * |h| ^ (m + 2)) := by gcongr
      _ = (4 * (K : ℝ) * C / ((m : ℝ) + 1)) * |h| ^ (m + 2) := by ring

/-- Finite Picard iterates `(sioOperator f y m t₀ h)^[n] (w₀ h)` starting from any family
`w₀ h ∈ [y₀ - b/3, y₀ + b/3]` achieve full order $\mathcal{O}(h^{m+2})$ whenever `m + 2 ≤ n`. -/
theorem iterate_sioOperator_sub_isBigO {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m n : ℕ} (hm : 1 ≤ m)
    (hn : m + 2 ≤ n) {t₀ y₀ a b M : ℝ} {K : NNReal} (ha : 0 < a) (hb : 0 < b)
    (hy₀ : y t₀ = y₀) (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hy_diff : ContDiffAt ℝ (m + 1) y t₀)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - t₀| ≤ a → LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b)))
    {w₀ : ℝ → ℝ} (hw₀ : ∀ᶠ h in 𝓝 0, w₀ h ∈ Icc (y₀ - b / 3) (y₀ + b / 3)) :
    (fun h ↦ (sioOperator f y m t₀ h)^[n] (w₀ h) - y (t₀ + h)) =O[𝓝 0]
      fun h ↦ h ^ (m + 2) := by
  have hM : 0 ≤ M := (abs_nonneg (f t₀ y₀)).trans
    (hf_bound t₀ y₀ (mem_ivpRectangle_iff.mpr ⟨by simp [ha.le], by simp [hb.le]⟩))
  obtain ⟨wTilde, hwTilde⟩ := exists_eventually_fixedPoint_sioOperator hm ha hb hy₀ hf_cont
    hf_bound hf_lip
  have hfp_order := sioFixedPoint_sub_isBigO hm ha hb hy₀ hy_sol hy_diff hf_cont hf_lip hwTilde
  have hiter_fp : (fun h ↦ (sioOperator f y m t₀ h)^[n] (w₀ h) - wTilde h) =O[𝓝 0]
      fun h ↦ h ^ (m + 2) := by
    have hcont_tay : ContinuousAt (sioTaylorPoly y m t₀) t₀ :=
      (continuous_sioTaylorPoly y m t₀).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_tay (b / 3) (by positivity)
    let h₀ : ℝ := min a (min (δ / 2) (min ((b / 3) / (M + 1)) 1))
    have hh₀_pos : 0 < h₀ := lt_min ha (lt_min (by positivity) (lt_min (by positivity) zero_lt_one))
    have hh₀_le_a : |h₀| ≤ a := by rw [abs_of_pos hh₀_pos]; exact min_le_left _ _
    have hh₀_lt_δ : h₀ < δ :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have htaylor : ∀ t, |t - t₀| ≤ |h₀| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 := by
      intro t ht
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq]; exact ht.trans_lt (by rwa [abs_of_pos hh₀_pos])
      have hval := hδ hdist
      rwa [Real.dist_eq, sioTaylorPoly_self y hm t₀, hy₀] at hval
    refine Asymptotics.isBigO_iff.mpr
      ⟨((K : ℝ) / ((m : ℝ) + 1)) ^ n * (2 * b / 3), ?_⟩
    filter_upwards [Metric.ball_mem_nhds 0 hh₀_pos, hw₀, hwTilde] with h hh hw0 hwT
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh_h₀ : |h| < |h₀| := by rwa [abs_of_pos hh₀_pos]
    have hh_M : M * |h| < b / 3 := by
      have h1 : |h| < (b / 3) / (M + 1) :=
        hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : (M + 1) * |h| < b / 3 := (lt_div_iff₀' (by positivity)).mp h1
      nlinarith [abs_nonneg h]
    have hh_le_one : |h| ≤ 1 :=
      (hh.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hcontr := norm_iterate_sioOperator_sub_fixedPoint_le hb hy₀ hh₀_le_a hh_h₀ hh_M htaylor
      hf_cont hf_bound hf_lip hw0 hwT.1 hwT.2 n
    have hdiff_w : |w₀ h - wTilde h| ≤ 2 * b / 3 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hw0.1, hw0.2, hwT.1.1, hwT.1.2]
    have hpow_le : |h| ^ n ≤ |h| ^ (m + 2) :=
      pow_le_pow_of_le_one (abs_nonneg h) hh_le_one hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc
      |(sioOperator f y m t₀ h)^[n] (w₀ h) - wTilde h|
          ≤ ((K : ℝ) * |h| / ((m : ℝ) + 1)) ^ n * |w₀ h - wTilde h| := hcontr
      _ = ((K : ℝ) / ((m : ℝ) + 1)) ^ n * |h| ^ n * |w₀ h - wTilde h| := by
            rw [mul_div_right_comm, mul_pow]
      _ ≤ ((K : ℝ) / ((m : ℝ) + 1)) ^ n * |h| ^ (m + 2) * (2 * b / 3) := by
            gcongr
      _ = ((K : ℝ) / ((m : ℝ) + 1)) ^ n * (2 * b / 3) * |h| ^ (m + 2) := by ring
  have heq : (fun h ↦ (sioOperator f y m t₀ h)^[n] (w₀ h) - y (t₀ + h)) =
      (fun h ↦ (sioOperator f y m t₀ h)^[n] (w₀ h) - wTilde h) +
        (fun h ↦ wTilde h - y (t₀ + h)) := by
    ext h; simp only [Pi.add_apply]; ring
  rw [heq]
  exact hiter_fp.add hfp_order

end Papers.arxiv_2409_20369
