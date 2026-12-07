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

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Spline-Integral Operator (SIO)

Formalization of Sections 1 and 2 of Salgado and Romanelli,
*Numerical solutions of ordinary differential equations using Spline-Integral Operator*
(`arXiv:2409.20369`): the initial value problem and its integral formulation, the degree-$m$
hermite-type interpolating spline $S_m(t_0, t, w)$, invariance in the rectangle $\mathcal{R}$,
definition of the Spline-Integral Operator $G_h(w)$, and Banach-contraction existence and
uniqueness of the fixed point on $[y_0 - b/3, y_0 + b/3]$.

## Main declarations

- `Papers.arxiv_2409_20369.ivpRectangle`: closed rectangle
  $\{(t, y) \mid |t - t_0| \le a,\ |y - y_0| \le b\}$.
- `Papers.arxiv_2409_20369.IsIVPSolutionOn`: predicate for an ODE solution satisfying
  $y(t_0) = y_0$ and $y'(t) = f(t, y(t))$ on a domain $s$.
- `Papers.arxiv_2409_20369.eq_add_integral_of_isIVPSolutionOn`: integral formulation
  $y(t) = y_0 + \int_{t_0}^t f(\tau, y(\tau))\,d\tau$.
- `Papers.arxiv_2409_20369.sioTaylorPoly`: truncated Taylor polynomial $T_{m-1}(t_0, t)$
  agreeing with Mathlib's `taylorWithinEval` for $m \ge 1$.
- `Papers.arxiv_2409_20369.sioCoeff`, `Papers.arxiv_2409_20369.sioSpline`: spline parameter
  $s_m$ and spline $S_m(t_0, t, w)$ interpolating $w$ at $t_0 + h$.
- `Papers.arxiv_2409_20369.exists_step_weight_mem_ivpRectangle`: existence of $(h, w)$ keeping
  the spline graph inside $\mathcal{R}$ with $f(t, S_m(t_0, t, w))$ interval-integrable.
- `Papers.arxiv_2409_20369.sioOperator`: the Spline-Integral Operator $G_h(w)$.
- `Papers.arxiv_2409_20369.sioOperator_mapsTo_interval`,
  `Papers.arxiv_2409_20369.contractingWith_sioOperator`,
  `Papers.arxiv_2409_20369.existsUnique_fixedPoint_sioOperator`: self-mapping, contraction,
  and unique fixed point of $G_\alpha$ on $[y_0 - b/3, y_0 + b/3]$.

## Source correspondence

- `manuscript_Spline_integral_operator.tex`:
  - `\label{eq:ivp}`: `IsIVPSolutionOn`
  - `\label{eq:spline}`, `\label{eq:taylor_m-1}`: `sioSpline`, `sioCoeff`,
    `sioTaylorPoly`
  - `\label{eq:int_form_I}`: `eq_add_integral_of_isIVPSolutionOn`
  - `\label{prop:SsubsetR}`: `ivpRectangle`,
    `mem_ivpRectangle_of_sioTaylorPoly_lt`, `exists_step_weight_mem_ivpRectangle`
  - `\label{eq:G_operator}`: `sioOperator`
  - `\label{th:G_contraction}`: `sioOperator_mapsTo_interval`,
    `contractingWith_sioOperator`, `existsUnique_fixedPoint_sioOperator`

## Formalization Notes

None in Sections 1–2 (see `OrderAnalysis.lean` and `README.md#formalization-notes` for Section 3).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Nat

namespace Papers.arxiv_2409_20369

/-! ### Initial Value Problem and Integral Formulation -/

/-- Closed rectangle `{(t, y) | |t - t₀| ≤ a ∧ |y - y₀| ≤ b}` around `(t₀, y₀)`. -/
def ivpRectangle (t₀ y₀ a b : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - t₀| ≤ a ∧ |p.2 - y₀| ≤ b}

/-- Definitional unfolding of `ivpRectangle`. -/
lemma ivpRectangle_def (t₀ y₀ a b : ℝ) :
    ivpRectangle t₀ y₀ a b = {p | |p.1 - t₀| ≤ a ∧ |p.2 - y₀| ≤ b} := rfl

/-- Membership characterization for `ivpRectangle`. -/
@[simp, grind =]
lemma mem_ivpRectangle_iff {t₀ y₀ a b t y : ℝ} :
    (t, y) ∈ ivpRectangle t₀ y₀ a b ↔ |t - t₀| ≤ a ∧ |y - y₀| ≤ b := Iff.rfl

/-- `ivpRectangle t₀ y₀ a b` as a product of closed intervals `Icc`. -/
lemma ivpRectangle_eq_prod (t₀ y₀ a b : ℝ) :
    ivpRectangle t₀ y₀ a b = Icc (t₀ - a) (t₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b) := by
  ext ⟨t, y⟩
  simp [mem_ivpRectangle_iff, abs_sub_le_iff]
  grind

/-- `ivpRectangle` is closed in `ℝ × ℝ`. -/
lemma isClosed_ivpRectangle (t₀ y₀ a b : ℝ) : IsClosed (ivpRectangle t₀ y₀ a b) := by
  rw [ivpRectangle_eq_prod]
  exact isClosed_Icc.prod isClosed_Icc

/-- `ivpRectangle` is compact in `ℝ × ℝ`. -/
lemma isCompact_ivpRectangle (t₀ y₀ a b : ℝ) : IsCompact (ivpRectangle t₀ y₀ a b) := by
  rw [ivpRectangle_eq_prod]
  exact isCompact_Icc.prod isCompact_Icc

/-- A function `y : ℝ → ℝ` is a solution of the IVP `y'(t) = f(t, y(t))`, `y(t₀) = y₀` on a set
`s : Set ℝ` if `y t₀ = y₀` and `HasDerivWithinAt y (f t (y t)) s t` for every `t ∈ s`. -/
def IsIVPSolutionOn (f : ℝ → ℝ → ℝ) (t₀ y₀ : ℝ) (s : Set ℝ) (y : ℝ → ℝ) : Prop :=
  y t₀ = y₀ ∧ ∀ t ∈ s, HasDerivWithinAt y (f t (y t)) s t

/-- Definitional unfolding of `IsIVPSolutionOn`. -/
lemma isIVPSolutionOn_def (f : ℝ → ℝ → ℝ) (t₀ y₀ : ℝ) (s : Set ℝ) (y : ℝ → ℝ) :
    IsIVPSolutionOn f t₀ y₀ s y =
      (y t₀ = y₀ ∧ ∀ t ∈ s, HasDerivWithinAt y (f t (y t)) s t) := rfl

/-- Characterization of `IsIVPSolutionOn`. -/
@[simp, grind =]
lemma isIVPSolutionOn_iff {f : ℝ → ℝ → ℝ} {t₀ y₀ : ℝ} {s : Set ℝ} {y : ℝ → ℝ} :
    IsIVPSolutionOn f t₀ y₀ s y ↔
      y t₀ = y₀ ∧ ∀ t ∈ s, HasDerivWithinAt y (f t (y t)) s t := Iff.rfl

/-- Integral formulation of the IVP: any solution `y` on an order-connected set `s` containing `t₀`
with continuous vector field `t ↦ f t (y t)` satisfies `y t = y₀ + ∫ τ in t₀..t, f τ (y τ)`. -/
theorem eq_add_integral_of_isIVPSolutionOn {f : ℝ → ℝ → ℝ} {t₀ y₀ : ℝ} {s : Set ℝ} {y : ℝ → ℝ}
    (hs : s.OrdConnected) (ht₀ : t₀ ∈ s) (hy : IsIVPSolutionOn f t₀ y₀ s y)
    (hcont : ContinuousOn (fun τ ↦ f τ (y τ)) s) {t : ℝ} (ht : t ∈ s) :
    y t = y₀ + ∫ τ in t₀..t, f τ (y τ) := by
  have hsub : uIcc t₀ t ⊆ s := hs.uIcc_subset ht₀ ht
  have hint : IntervalIntegrable (fun τ ↦ f τ (y τ)) volume t₀ t :=
    (hcont.mono hsub).intervalIntegrable
  have hcont_y : ContinuousOn y (uIcc t₀ t) := fun τ hτ ↦
    ((hy.2 τ (hsub hτ)).continuousWithinAt).mono hsub
  have hderiv : ∀ τ ∈ Ioo (min t₀ t) (max t₀ t),
      HasDerivWithinAt y (f τ (y τ)) (Ioi τ) τ := by
    intro τ hτ
    have hmem : τ ∈ uIcc t₀ t := Ioo_subset_Icc_self hτ
    have hnhds : Ioo (min t₀ t) (max t₀ t) ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hτ
    have hd : HasDerivAt y (f τ (y τ)) τ :=
      ((hy.2 τ (hsub hmem)).mono hsub).hasDerivAt
        (Filter.mem_of_superset hnhds Ioo_subset_Icc_self)
    exact hd.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_y hderiv hint
  linarith [hy.1]

/-! ### Taylor Polynomial and Interpolating Spline -/

/-- The Taylor polynomial $T_{m-1}(t_0, t) = \sum_{k=0}^{m-1} \frac{y^{(k)}(t_0)}{k!} (t - t_0)^k$
of degree at most $m - 1$ for $y$ around $t_0$. -/
noncomputable def sioTaylorPoly (y : ℝ → ℝ) (m : ℕ) (t₀ t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) * iteratedDeriv k y t₀

/-- Definitional unfolding of `sioTaylorPoly`. -/
lemma sioTaylorPoly_def (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) :
    sioTaylorPoly y m t₀ =
      fun t ↦ ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) * iteratedDeriv k y t₀ := rfl

/-- Evaluation formula for `sioTaylorPoly`. -/
@[simp, grind =]
lemma sioTaylorPoly_apply (y : ℝ → ℝ) (m : ℕ) (t₀ t : ℝ) :
    sioTaylorPoly y m t₀ t =
      ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ * (t - t₀) ^ k) * iteratedDeriv k y t₀ := rfl

/-- At `m = 0`, `sioTaylorPoly` vanishes identically. -/
@[simp, grind =]
lemma sioTaylorPoly_zero (y : ℝ → ℝ) (t₀ t : ℝ) :
    sioTaylorPoly y 0 t₀ t = 0 := by
  simp [sioTaylorPoly]

/-- At `t = t₀`, `sioTaylorPoly y m t₀ t₀ = y t₀` whenever `1 ≤ m`. -/
@[grind =]
lemma sioTaylorPoly_self (y : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) (t₀ : ℝ) :
    sioTaylorPoly y m t₀ t₀ = y t₀ := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  subst hk
  simp only [sioTaylorPoly_apply, Finset.sum_range_succ', sub_self]
  have hsum : ∑ x ∈ Finset.range k,
      (((x + 1)! : ℝ)⁻¹ * (0 : ℝ) ^ (x + 1)) * iteratedDeriv (x + 1) y t₀ = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [zero_pow (Nat.succ_ne_zero x)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDeriv_zero, hsum, zero_add, one_mul]

/-- For `m ≥ 1`, `sioTaylorPoly y m t₀ t` coincides with Mathlib's
`taylorWithinEval y (m - 1) Set.univ t₀ t`. -/
theorem sioTaylorPoly_eq_taylorWithinEval (y : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) (t₀ t : ℝ) :
    sioTaylorPoly y m t₀ t = taylorWithinEval y (m - 1) Set.univ t₀ t := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [taylor_within_apply, hm1, sioTaylorPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, iteratedDerivWithin_univ]

/-- `sioTaylorPoly y m t₀` is continuous on `ℝ`. -/
@[continuity, fun_prop]
lemma continuous_sioTaylorPoly (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) :
    Continuous (sioTaylorPoly y m t₀) := by
  unfold sioTaylorPoly
  fun_prop

/-- The spline leading coefficient
$s_m = \frac{1}{h^m}\left(w - T_{m-1}(t_0, t_0 + h)\right)$. -/
noncomputable def sioCoeff (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) : ℝ :=
  (w - sioTaylorPoly y m t₀ (t₀ + h)) / h ^ m

/-- Definitional unfolding of `sioCoeff`. -/
lemma sioCoeff_def (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    sioCoeff y m t₀ h w = (w - sioTaylorPoly y m t₀ (t₀ + h)) / h ^ m := rfl

/-- The degree-$m$ interpolating spline
$S_m(t_0, t, w) = T_{m-1}(t_0, t) + s_m (t - t_0)^m$. -/
noncomputable def sioSpline (y : ℝ → ℝ) (m : ℕ) (t₀ h w t : ℝ) : ℝ :=
  sioTaylorPoly y m t₀ t + sioCoeff y m t₀ h w * (t - t₀) ^ m

/-- Definitional unfolding of `sioSpline`. -/
lemma sioSpline_def (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    sioSpline y m t₀ h w =
      fun t ↦ sioTaylorPoly y m t₀ t + sioCoeff y m t₀ h w * (t - t₀) ^ m := rfl

/-- Evaluation formula for `sioSpline`. -/
@[simp, grind =]
lemma sioSpline_apply (y : ℝ → ℝ) (m : ℕ) (t₀ h w t : ℝ) :
    sioSpline y m t₀ h w t =
      sioTaylorPoly y m t₀ t + sioCoeff y m t₀ h w * (t - t₀) ^ m := rfl

/-- At `t = t₀` (with `1 ≤ m`), the spline takes the value `y t₀`. -/
@[grind =]
lemma sioSpline_self (y : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) (t₀ h w : ℝ) :
    sioSpline y m t₀ h w t₀ = y t₀ := by
  have hm0 : m ≠ 0 := by omega
  rw [sioSpline_apply, sioTaylorPoly_self y hm t₀, sub_self, zero_pow hm0, mul_zero, add_zero]

/-- For `h ≠ 0`, the spline satisfies the interpolation condition
`S_m(t₀, t₀ + h, w) = w`. -/
@[grind =]
lemma sioSpline_add (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (w : ℝ) :
    sioSpline y m t₀ h w (t₀ + h) = w := by
  have hpow : h ^ m ≠ 0 := pow_ne_zero m hh
  simp only [sioSpline_apply, sioCoeff_def, add_sub_cancel_left]
  rw [div_mul_cancel₀ _ hpow, add_sub_cancel]

/-- For any fixed parameters `(y, m, t₀, h, w)`, the spline `t ↦ sioSpline y m t₀ h w t` is
continuous on `ℝ`. -/
@[continuity, fun_prop]
lemma continuous_sioSpline (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    Continuous (sioSpline y m t₀ h w) := by
  unfold sioSpline
  fun_prop

/-- Difference of two splines with distinct target values `w₁, w₂` at the same `(t₀, h)`
for `h ≠ 0`: `S_m(t₀, t, w₁) - S_m(t₀, t, w₂) = (w₁ - w₂) * ((t - t₀) / h) ^ m`. -/
theorem sioSpline_sub_sioSpline (y : ℝ → ℝ) (m : ℕ) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (w₁ w₂ t : ℝ) :
    sioSpline y m t₀ h w₁ t - sioSpline y m t₀ h w₂ t =
      (w₁ - w₂) * ((t - t₀) / h) ^ m := by
  have hpow : h ^ m ≠ 0 := pow_ne_zero m hh
  simp only [sioSpline_apply, sioCoeff_def]
  rw [div_pow]
  field_simp [hpow]
  ring

/-! ### Rectangle Invariance and Definition of the Spline-Integral Operator -/

/-- If `|h| ≤ a`, `h ≠ 0`, `|w - y₀| ≤ b / 3`, and `|T_{m-1}(t₀, t) - y₀| < b / 3` for all
`|t - t₀| ≤ |h|`, then the spline graph `(t, S_m(t₀, t, w))` stays inside `ivpRectangle t₀ y₀ a b`
for every `t` with `|t - t₀| ≤ |h|`. -/
theorem mem_ivpRectangle_of_sioTaylorPoly_lt {y : ℝ → ℝ} {m : ℕ} {t₀ y₀ a b h w : ℝ}
    (ha : |h| ≤ a) (hh : h ≠ 0) (hw : |w - y₀| ≤ b / 3)
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    {t : ℝ} (ht : |t - t₀| ≤ |h|) :
    (t, sioSpline y m t₀ h w t) ∈ ivpRectangle t₀ y₀ a b := by
  rw [mem_ivpRectangle_iff]
  refine ⟨ht.trans ha, ?_⟩
  have hth : |sioTaylorPoly y m t₀ (t₀ + h) - y₀| < b / 3 := by
    apply htaylor (t₀ + h)
    simp
  have htt : |sioTaylorPoly y m t₀ t - y₀| < b / 3 := htaylor t ht
  have hpow : |t - t₀| ^ m ≤ |h| ^ m := pow_le_pow_left₀ (abs_nonneg _) ht m
  have hhpow : 0 < |h| ^ m := pow_pos (abs_pos.mpr hh) m
  have hsm_mul : |sioCoeff y m t₀ h w * (t - t₀) ^ m| ≤ |w - sioTaylorPoly y m t₀ (t₀ + h)| := by
    rw [sioCoeff_def, abs_mul, abs_div, abs_pow, abs_pow]
    calc
      |w - sioTaylorPoly y m t₀ (t₀ + h)| / |h| ^ m * |t - t₀| ^ m
          ≤ |w - sioTaylorPoly y m t₀ (t₀ + h)| / |h| ^ m * |h| ^ m := by
            gcongr
      _ = |w - sioTaylorPoly y m t₀ (t₀ + h)| := div_mul_cancel₀ _ hhpow.ne'
  have htri1 : |sioSpline y m t₀ h w t - y₀| ≤
      |sioTaylorPoly y m t₀ t - y₀| + |sioCoeff y m t₀ h w * (t - t₀) ^ m| := by
    rw [sioSpline_apply, add_sub_right_comm]
    exact abs_add_le _ _
  have htri2 : |w - sioTaylorPoly y m t₀ (t₀ + h)| ≤
      |w - y₀| + |sioTaylorPoly y m t₀ (t₀ + h) - y₀| := by
    have heq : w - sioTaylorPoly y m t₀ (t₀ + h) =
        (w - y₀) - (sioTaylorPoly y m t₀ (t₀ + h) - y₀) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-- Given a rectangle $\mathcal{R}$ around $(t_0, y_0)$ with $a, b > 0$ on which $f$ is
continuous, and a function $y$ with $y(t_0) = y_0$ and $m \ge 1$, there exist $h \neq 0$ and $w$
such that $(t, S_m(t_0, t, w)) \in \mathcal{R}$ for all $|t - t_0| \le |h|$, and consequently
$t \mapsto f(t, S_m(t_0, t, w))$ is interval-integrable on $t_0 .. (t_0 + h)$. -/
theorem exists_step_weight_mem_ivpRectangle {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m)
    (hy₀ : y t₀ = y₀) (hf : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b)) :
    ∃ h w : ℝ, h ≠ 0 ∧ |h| ≤ a ∧
      (∀ t, |t - t₀| ≤ |h| → (t, sioSpline y m t₀ h w t) ∈ ivpRectangle t₀ y₀ a b) ∧
      IntervalIntegrable (fun t ↦ f t (sioSpline y m t₀ h w t)) volume t₀ (t₀ + h) := by
  have hcont : ContinuousAt (sioTaylorPoly y m t₀) t₀ :=
    (continuous_sioTaylorPoly y m t₀).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (b / 3) (by positivity)
  let h : ℝ := min a (δ / 2)
  have hh_pos : 0 < h := lt_min ha (by positivity)
  have hh_le_a : |h| ≤ a := by rw [abs_of_pos hh_pos]; exact min_le_left _ _
  have hh_lt_δ : h < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 := by
    intro t ht
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq]
      exact ht.trans_lt (by rwa [abs_of_pos hh_pos])
    have hval := hδ hdist
    rwa [Real.dist_eq, sioTaylorPoly_self y hm t₀, hy₀] at hval
  have hw0 : |y₀ - y₀| ≤ b / 3 := by
    rw [sub_self, abs_zero]
    positivity
  refine ⟨h, y₀, hh_pos.ne', hh_le_a, ?_, ?_⟩
  · intro t ht
    exact mem_ivpRectangle_of_sioTaylorPoly_lt hh_le_a hh_pos.ne' hw0 htaylor ht
  · refine ContinuousOn.intervalIntegrable ?_
    have hcomp : ContinuousOn (fun t ↦ (t, sioSpline y m t₀ h y₀ t)) (uIcc t₀ (t₀ + h)) :=
      (continuous_id.prodMk (continuous_sioSpline y m t₀ h y₀)).continuousOn
    refine hf.comp hcomp fun t ht ↦ ?_
    refine mem_ivpRectangle_of_sioTaylorPoly_lt hh_le_a hh_pos.ne' hw0 htaylor ?_
    rw [uIcc_of_le (by linarith)] at ht
    rw [abs_of_pos hh_pos, abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2]

/-- The Spline-Integral Operator (SIO):
$$G_h(w) = y(t_0) + \int_{t_0}^{t_0 + h} f(t, S_m(t_0, t, w))\,dt.$$ -/
noncomputable def sioOperator (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) : ℝ :=
  y t₀ + ∫ t in t₀..(t₀ + h), f t (sioSpline y m t₀ h w t)

/-- Definitional unfolding of `sioOperator`. -/
lemma sioOperator_def (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h : ℝ) :
    sioOperator f y m t₀ h =
      fun w ↦ y t₀ + ∫ t in t₀..(t₀ + h), f t (sioSpline y m t₀ h w t) := rfl

/-- Evaluation formula for `sioOperator`. -/
@[simp, grind =]
lemma sioOperator_apply (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ h w : ℝ) :
    sioOperator f y m t₀ h w = y t₀ + ∫ t in t₀..(t₀ + h), f t (sioSpline y m t₀ h w t) := rfl

/-- At step size `h = 0`, `sioOperator` reduces to the constant `y t₀`. -/
@[grind =]
lemma sioOperator_zero (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (t₀ w : ℝ) :
    sioOperator f y m t₀ 0 w = y t₀ := by
  simp [sioOperator]

/-! ### Self-Mapping and Banach Contraction (`th:G_contraction`) -/

private lemma uIcc_abs_sub_le {t₀ α t : ℝ} (ht : t ∈ uIcc t₀ (t₀ + α)) :
    |t - t₀| ≤ |α| := by
  rcases le_or_gt 0 α with hα | hα
  · rw [uIcc_of_le (by linarith)] at ht
    rw [abs_of_nonneg hα, abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2]
  · rw [uIcc_of_ge (by linarith)] at ht
    rw [abs_of_neg hα, abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2]

private lemma intervalIntegrable_f_sioSpline {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b h α w : ℝ} (ha : |h| ≤ a) (hαh : |α| < |h|) (hw : w ∈ Icc (y₀ - b / 3) (y₀ + b / 3))
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b)) :
    IntervalIntegrable (fun t ↦ f t (sioSpline y m t₀ α w t)) volume t₀ (t₀ + α) := by
  by_cases hα0 : α = 0
  · subst hα0
    simpa only [add_zero] using IntervalIntegrable.refl
  · have hα_le_a : |α| ≤ a := hαh.le.trans ha
    have hw' : |w - y₀| ≤ b / 3 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hw.1, hw.2]
    have htaylor' : ∀ t, |t - t₀| ≤ |α| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 :=
      fun t ht ↦ htaylor t (ht.trans hαh.le)
    refine ContinuousOn.intervalIntegrable ?_
    have hcomp : ContinuousOn (fun t ↦ (t, sioSpline y m t₀ α w t)) (uIcc t₀ (t₀ + α)) :=
      (continuous_id.prodMk (continuous_sioSpline y m t₀ α w)).continuousOn
    exact hf_cont.comp hcomp fun t ht ↦
      mem_ivpRectangle_of_sioTaylorPoly_lt hα_le_a hα0 hw' htaylor' (uIcc_abs_sub_le ht)

/-- Self-mapping of $I = [y_0 - b/3, y_0 + b/3]$ under $G_\alpha$ when $f$ is continuous and
bounded by $M$ on $\mathcal{R}$, $|T_{m-1}(t_0, t) - y_0| < b/3$ for $|t - t_0| \le |h|$,
$|\alpha| < |h|$, and $M |\alpha| < b/3$. -/
theorem sioOperator_mapsTo_interval {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b M h α : ℝ} (hb : 0 < b) (hy₀ : y t₀ = y₀) (ha : |h| ≤ a)
    (hαh : |α| < |h|) (hαM : M * |α| < b / 3)
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M) :
    MapsTo (sioOperator f y m t₀ α) (Icc (y₀ - b / 3) (y₀ + b / 3))
      (Icc (y₀ - b / 3) (y₀ + b / 3)) := by
  intro w hw
  by_cases hα0 : α = 0
  · subst hα0
    simp only [sioOperator_zero, hy₀, mem_Icc]
    constructor <;> linarith
  · have hα_le_a : |α| ≤ a := hαh.le.trans ha
    have hw' : |w - y₀| ≤ b / 3 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hw.1, hw.2]
    have htaylor' : ∀ t, |t - t₀| ≤ |α| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 :=
      fun t ht ↦ htaylor t (ht.trans hαh.le)
    have hint := intervalIntegrable_f_sioSpline ha hαh hw htaylor hf_cont
    have hbd : ∀ t ∈ uIcc t₀ (t₀ + α), ‖f t (sioSpline y m t₀ α w t)‖ ≤ M := by
      intro t ht
      rw [Real.norm_eq_abs]
      exact hf_bound t _ (mem_ivpRectangle_of_sioTaylorPoly_lt hα_le_a hα0 hw' htaylor'
        (uIcc_abs_sub_le ht))
    have hnorm : |sioOperator f y m t₀ α w - y₀| ≤ M * |α| := by
      rw [sioOperator_apply, hy₀, add_sub_cancel_left, ← Real.norm_eq_abs]
      rcases le_or_gt 0 α with hα | hα
      · have hle_int := intervalIntegral.norm_integral_le_integral_norm
          (f := fun t ↦ f t (sioSpline y m t₀ α w t)) (μ := volume) (by linarith : t₀ ≤ t₀ + α)
        have hmono := intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + α) hint.norm
          intervalIntegrable_const fun t ht ↦ hbd t (by rw [uIcc_of_le (by linarith)]; exact ht)
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono
        simpa [abs_of_nonneg hα, mul_comm] using hle_int.trans hmono
      · rw [intervalIntegral.integral_symm (t₀ + α) t₀, norm_neg]
        have hle_int := intervalIntegral.norm_integral_le_integral_norm
          (f := fun t ↦ f t (sioSpline y m t₀ α w t)) (μ := volume) (by linarith : t₀ + α ≤ t₀)
        have hmono := intervalIntegral.integral_mono_on (by linarith : t₀ + α ≤ t₀) hint.symm.norm
          intervalIntegrable_const fun t ht ↦ hbd t (by rw [uIcc_of_ge (by linarith)]; exact ht)
        rw [intervalIntegral.integral_const, sub_add_cancel_left, smul_eq_mul] at hmono
        simpa [abs_of_neg hα, mul_comm] using hle_int.trans hmono
    have hle : |sioOperator f y m t₀ α w - y₀| ≤ b / 3 := hnorm.trans hαM.le
    rw [mem_Icc]
    rw [abs_sub_le_iff] at hle
    constructor <;> linarith [hle.1, hle.2]

private lemma integral_abs_sub_pow_eq (t₀ α : ℝ) (m : ℕ) :
    |∫ t in t₀..(t₀ + α), |t - t₀| ^ m| = |α| ^ (m + 1) / ((m : ℝ) + 1) := by
  have hint_shift :
      (∫ t in t₀..(t₀ + α), |t - t₀| ^ m) = ∫ u in (0 : ℝ)..α, |u| ^ m := by
    have h := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ |u| ^ m) t₀ (a := t₀)
      (b := t₀ + α)
    simpa [sub_self, add_sub_cancel_left] using h
  rw [hint_shift]
  rcases le_or_gt 0 α with hα | hα
  · have heq : ∫ u in (0 : ℝ)..α, |u| ^ m = ∫ u in (0 : ℝ)..α, u ^ m := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hα] at hu
      rw [abs_of_nonneg hu.1]
    rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, abs_of_nonneg (by positivity),
      abs_of_nonneg hα]
  · have hsymm : (∫ u in (0 : ℝ)..α, |u| ^ m) = -(∫ u in α..(0 : ℝ), |u| ^ m) := by
      rw [intervalIntegral.integral_symm α 0]
    have heq : (∫ u in α..(0 : ℝ), |u| ^ m) = ∫ u in α..(0 : ℝ), (-u) ^ m := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hα.le] at hu
      rw [abs_of_nonpos hu.2]
    have hshift : (∫ u in α..(0 : ℝ), (-u) ^ m) = ∫ v in (0 : ℝ)..(-α), v ^ m := by
      have h := intervalIntegral.integral_comp_neg (fun v : ℝ ↦ v ^ m) (a := α) (b := 0)
      simpa using h
    have hpos : 0 ≤ (-α) ^ (m + 1) / ((m : ℝ) + 1) := by
      have hneg : 0 < -α := neg_pos.mpr hα
      positivity
    rw [hsymm, heq, hshift, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, abs_neg,
      abs_of_nonneg hpos, abs_of_neg hα]

/-- On $I = [y_0 - b/3, y_0 + b/3]$, the operator $G_\alpha$ is Lipschitz with constant
$\frac{K|\alpha|}{m+1}$. -/
theorem lipschitzOnWith_sioOperator {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b h α : ℝ} {K : NNReal} (ha : |h| ≤ a) (hαh : |α| < |h|)
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_lip : ∀ t, |t - t₀| ≤ a →
      LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b))) :
    LipschitzOnWith ((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩)
      (sioOperator f y m t₀ α) (Icc (y₀ - b / 3) (y₀ + b / 3)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro w₁ hw₁ w₂ hw₂
  by_cases hα0 : α = 0
  · subst hα0
    simp only [sioOperator_zero, dist_self, abs_zero]
    positivity
  · have hα_le_a : |α| ≤ a := hαh.le.trans ha
    have hw₁' : |w₁ - y₀| ≤ b / 3 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hw₁.1, hw₁.2]
    have hw₂' : |w₂ - y₀| ≤ b / 3 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hw₂.1, hw₂.2]
    have htaylor' : ∀ t, |t - t₀| ≤ |α| → |sioTaylorPoly y m t₀ t - y₀| < b / 3 :=
      fun t ht ↦ htaylor t (ht.trans hαh.le)
    have hint1 : IntervalIntegrable (fun t ↦ f t (sioSpline y m t₀ α w₁ t)) volume t₀ (t₀ + α) :=
      intervalIntegrable_f_sioSpline ha hαh hw₁ htaylor hf_cont
    have hint2 : IntervalIntegrable (fun t ↦ f t (sioSpline y m t₀ α w₂ t)) volume t₀ (t₀ + α) :=
      intervalIntegrable_f_sioSpline ha hαh hw₂ htaylor hf_cont
    have hpt : ∀ t ∈ uIcc t₀ (t₀ + α),
        ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖ ≤
          ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m := by
      intro t ht
      have hmem1 := mem_ivpRectangle_of_sioTaylorPoly_lt hα_le_a hα0 hw₁' htaylor'
        (uIcc_abs_sub_le ht)
      have hmem2 := mem_ivpRectangle_of_sioTaylorPoly_lt hα_le_a hα0 hw₂' htaylor'
        (uIcc_abs_sub_le ht)
      rw [mem_ivpRectangle_iff] at hmem1 hmem2
      have hb1 := abs_sub_le_iff.mp hmem1.2
      have hb2 := abs_sub_le_iff.mp hmem2.2
      have hy1 : sioSpline y m t₀ α w₁ t ∈ Icc (y₀ - b) (y₀ + b) := by
        constructor <;> linarith [hb1.1, hb1.2]
      have hy2 : sioSpline y m t₀ α w₂ t ∈ Icc (y₀ - b) (y₀ + b) := by
        constructor <;> linarith [hb2.1, hb2.2]
      have hlip := (hf_lip t hmem1.1).dist_le_mul _ hy1 _ hy2
      rw [Real.dist_eq, Real.dist_eq, sioSpline_sub_sioSpline y m t₀ hα0 w₁ w₂ t] at hlip
      rw [Real.norm_eq_abs]
      calc
        |f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)|
            ≤ (K : ℝ) * |(w₁ - w₂) * ((t - t₀) / α) ^ m| := hlip
        _ = (K : ℝ) * (|w₁ - w₂| * (|t - t₀| ^ m / |α| ^ m)) := by
              rw [abs_mul, abs_pow, abs_div, div_pow]
        _ = ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m := by ring
    have hsub_int : sioOperator f y m t₀ α w₁ - sioOperator f y m t₀ α w₂ =
        ∫ t in t₀..(t₀ + α), (f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)) := by
      simp only [sioOperator_apply, add_sub_add_left_eq_sub]
      exact (intervalIntegral.integral_sub hint1 hint2).symm
    have hnorm_le :
        ‖∫ t in t₀..(t₀ + α),
            (f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t))‖ ≤
          |∫ t in t₀..(t₀ + α), ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m| := by
      have h1 := intervalIntegral.norm_integral_le_abs_integral_norm
        (a := t₀) (b := t₀ + α) (μ := volume)
        (f := fun t ↦ f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t))
      have hint_norm : IntervalIntegrable
          (fun t ↦ ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖)
          volume t₀ (t₀ + α) := (hint1.sub hint2).norm
      have hint_bd : IntervalIntegrable
          (fun t ↦ ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m) volume t₀ (t₀ + α) :=
        (continuous_const.mul ((continuous_id.sub continuous_const).abs.pow m)).intervalIntegrable
          _ _
      have h2 : |∫ t in t₀..(t₀ + α),
          ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖| ≤
          |∫ t in t₀..(t₀ + α), ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m| := by
        rcases le_or_gt t₀ (t₀ + α) with hle | hlt
        · have hpt_icc : ∀ t ∈ Icc t₀ (t₀ + α),
              ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖ ≤
                ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m :=
            fun t ht ↦ hpt t (uIcc_of_le hle ▸ ht)
          have hmono := intervalIntegral.integral_mono_on hle hint_norm hint_bd hpt_icc
          have hnonneg1 : 0 ≤ ∫ t in t₀..(t₀ + α),
              ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖ :=
            intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
          have hnonneg2 : 0 ≤ ∫ t in t₀..(t₀ + α),
              ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m :=
            intervalIntegral.integral_nonneg hle fun _ _ ↦ by positivity
          rwa [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2]
        · have hle : t₀ + α ≤ t₀ := hlt.le
          have hpt' : ∀ t ∈ Icc (t₀ + α) t₀,
              ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖ ≤
                ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m :=
            fun t ht ↦ hpt t (uIcc_of_ge hle ▸ ht)
          have hmono := intervalIntegral.integral_mono_on hle hint_norm.symm hint_bd.symm hpt'
          have hnonneg1 : 0 ≤ ∫ t in (t₀ + α)..t₀,
              ‖f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)‖ :=
            intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
          have hnonneg2 : 0 ≤ ∫ t in (t₀ + α)..t₀,
              ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m :=
            intervalIntegral.integral_nonneg hle fun _ _ ↦ by positivity
          rw [intervalIntegral.integral_symm (t₀ + α) t₀,
            intervalIntegral.integral_symm (t₀ + α) t₀, abs_neg, abs_neg,
            abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2]
          exact hmono
      exact h1.trans h2
    have hconst_int : |∫ t in t₀..(t₀ + α), ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m| =
        ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * (|α| ^ (m + 1) / ((m : ℝ) + 1)) := by
      rw [intervalIntegral.integral_const_mul, abs_mul,
        abs_of_nonneg (by positivity), integral_abs_sub_pow_eq]
    rw [Real.dist_eq, Real.dist_eq, hsub_int]
    have hpow_ne : |α| ^ m ≠ 0 := pow_ne_zero m (abs_ne_zero.mpr hα0)
    have hcoef_eq : ((K : ℝ) * |α| / ((m : ℝ) + 1)) =
        ↑((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩) := rfl
    calc
      |∫ t in t₀..(t₀ + α), f t (sioSpline y m t₀ α w₁ t) - f t (sioSpline y m t₀ α w₂ t)|
          ≤ |∫ t in t₀..(t₀ + α), ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * |t - t₀| ^ m| := by
            simpa only [Real.norm_eq_abs] using hnorm_le
      _ = ((K : ℝ) * |w₁ - w₂| / |α| ^ m) * (|α| ^ (m + 1) / ((m : ℝ) + 1)) := hconst_int
      _ = ((K : ℝ) * |α| / ((m : ℝ) + 1)) * |w₁ - w₂| := by
            rw [pow_succ]; field_simp [hpow_ne]
      _ = ↑((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩) *
            |w₁ - w₂| := by
            rw [hcoef_eq]

/-- Restricted to the closed interval $I = [y_0 - b/3, y_0 + b/3]$, the operator $G_\alpha$ is
a contraction with factor $\frac{K |\alpha|}{m + 1} < 1$ whenever $f$ is continuous, bounded
by $M$, and $K$-Lipschitz in $y$ on $\mathcal{R}$, $|T_{m-1}(t_0, t) - y_0| < b/3$ for
$|t - t_0| \le |h|$, $|\alpha| < |h|$, $M |\alpha| < b/3$, and $K |\alpha| < m + 1$. -/
theorem contractingWith_sioOperator {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b M h α : ℝ} {K : NNReal} (hb : 0 < b) (hy₀ : y t₀ = y₀) (ha : |h| ≤ a)
    (hαh : |α| < |h|) (hαM : M * |α| < b / 3) (hαK : (K : ℝ) * |α| < (m : ℝ) + 1)
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - t₀| ≤ a →
      LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b))) :
    let I := Icc (y₀ - b / 3) (y₀ + b / 3)
    let hmaps := sioOperator_mapsTo_interval hb hy₀ ha hαh hαM htaylor hf_cont hf_bound
    ContractingWith
      ((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩)
      (hmaps.restrict (sioOperator f y m t₀ α) I I) := by
  intro I hmaps
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    change (K : ℝ) * |α| / ((m : ℝ) + 1) < 1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact (div_lt_one hm_pos).mpr hαK
  · intro u v
    have hlip := lipschitzOnWith_sioOperator ha hαh htaylor hf_cont hf_lip
    have hsub := (lipschitzOnWith_iff_dist_le_mul.mp hlip) u.1 u.2 v.1 v.2
    rw [edist_dist, edist_dist]
    have hdist : dist (hmaps.restrict (sioOperator f y m t₀ α) I I u)
        (hmaps.restrict (sioOperator f y m t₀ α) I I v) =
        dist (sioOperator f y m t₀ α u.1) (sioOperator f y m t₀ α v.1) := rfl
    rw [hdist, Subtype.dist_eq]
    calc
      ENNReal.ofReal (dist (sioOperator f y m t₀ α u.1) (sioOperator f y m t₀ α v.1))
          ≤ ENNReal.ofReal
              (↑((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩) *
                dist u.1 v.1) := ENNReal.ofReal_le_ofReal hsub
      _ = ↑((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩) *
            ENNReal.ofReal (dist u.1 v.1) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- Under the contraction hypotheses on $\mathcal{R}$ (`hf_cont`, `hf_bound`, `hf_lip`,
`htaylor`, `|\alpha| < |h|`, `M |\alpha| < b/3`, `K |\alpha| < m + 1`), $G_\alpha$ has a
unique fixed point in $I = [y_0 - b/3, y_0 + b/3]$. -/
theorem existsUnique_fixedPoint_sioOperator {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b M h α : ℝ} {K : NNReal} (hb : 0 < b) (hy₀ : y t₀ = y₀) (ha : |h| ≤ a)
    (hαh : |α| < |h|) (hαM : M * |α| < b / 3) (hαK : (K : ℝ) * |α| < (m : ℝ) + 1)
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - t₀| ≤ a →
      LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b))) :
    ∃! w, w ∈ Icc (y₀ - b / 3) (y₀ + b / 3) ∧ sioOperator f y m t₀ α w = w := by
  let I : Set ℝ := Icc (y₀ - b / 3) (y₀ + b / 3)
  have hmaps := sioOperator_mapsTo_interval hb hy₀ ha hαh hαM htaylor hf_cont hf_bound
  have hc := contractingWith_sioOperator hb hy₀ ha hαh hαM hαK htaylor hf_cont hf_bound hf_lip
  have hcomp : IsComplete I := isClosed_Icc.isComplete
  have hy₀_mem : y₀ ∈ I := by constructor <;> linarith
  obtain ⟨wStar, hwStar_mem, hfp, _, _⟩ :=
    hc.exists_fixedPoint' hcomp hmaps hy₀_mem (edist_ne_top _ _)
  refine ⟨wStar, ⟨hwStar_mem, hfp⟩, ?_⟩
  rintro w ⟨hw, hweq⟩
  have hsub_eq : hmaps.restrict (sioOperator f y m t₀ α) I I ⟨w, hw⟩ = ⟨w, hw⟩ :=
    Subtype.ext hweq
  have hnonempty : Nonempty I := ⟨⟨y₀, hy₀_mem⟩⟩
  have hcomplete : CompleteSpace I := isClosed_Icc.completeSpace_coe
  have h1 := hc.fixedPoint_unique hsub_eq
  have h2 := hc.fixedPoint_unique (Subtype.ext hfp :
    hmaps.restrict (sioOperator f y m t₀ α) I I ⟨wStar, hwStar_mem⟩ = ⟨wStar, hwStar_mem⟩)
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- Fixed-point convergence from any initial guess $w_0 \in [y_0 - b/3, y_0 + b/3]$: the
Picard sequence $w_{n+1} = G_\alpha(w_n)$ converges to the unique fixed point in $I$ with
geometric rate $(K|\alpha|/(m+1))^n$. -/
theorem norm_iterate_sioOperator_sub_fixedPoint_le {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ}
    {t₀ y₀ a b M h α : ℝ} {K : NNReal} (hb : 0 < b) (hy₀ : y t₀ = y₀) (ha : |h| ≤ a)
    (hαh : |α| < |h|) (hαM : M * |α| < b / 3)
    (htaylor : ∀ t, |t - t₀| ≤ |h| → |sioTaylorPoly y m t₀ t - y₀| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle t₀ y₀ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle t₀ y₀ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - t₀| ≤ a →
      LipschitzOnWith K (f t) (Icc (y₀ - b) (y₀ + b)))
    {w₀ wStar : ℝ} (hw₀ : w₀ ∈ Icc (y₀ - b / 3) (y₀ + b / 3))
    (hwStar : wStar ∈ Icc (y₀ - b / 3) (y₀ + b / 3))
    (hfp : sioOperator f y m t₀ α wStar = wStar) (n : ℕ) :
    |((sioOperator f y m t₀ α)^[n] w₀) - wStar| ≤
      ((K : ℝ) * |α| / ((m : ℝ) + 1)) ^ n * |w₀ - wStar| := by
  have hmaps := sioOperator_mapsTo_interval hb hy₀ ha hαh hαM htaylor hf_cont hf_bound
  have hlip := lipschitzOnWith_sioOperator ha hαh htaylor hf_cont hf_lip
  have hc_nonneg : 0 ≤ (K : ℝ) * |α| / ((m : ℝ) + 1) := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (sioOperator f y m t₀ α)^[n] w₀ ∈ Icc (y₀ - b / 3) (y₀ + b / 3) :=
      hmaps.iterate n hw₀
    rw [Function.iterate_succ_apply']
    have hstep := hlip.dist_le_mul _ hmem _ hwStar
    rw [hfp, Real.dist_eq, Real.dist_eq] at hstep
    have hcoef_eq :
        ↑((K : NNReal) * ⟨|α|, abs_nonneg α⟩ / ⟨(m : ℝ) + 1, by positivity⟩) =
          (K : ℝ) * |α| / ((m : ℝ) + 1) := rfl
    rw [hcoef_eq] at hstep
    calc
      |sioOperator f y m t₀ α ((sioOperator f y m t₀ α)^[n] w₀) - wStar|
          ≤ ((K : ℝ) * |α| / ((m : ℝ) + 1)) * |((sioOperator f y m t₀ α)^[n] w₀) - wStar| :=
            hstep
      _ ≤ ((K : ℝ) * |α| / ((m : ℝ) + 1)) *
            (((K : ℝ) * |α| / ((m : ℝ) + 1)) ^ n * |w₀ - wStar|) := by gcongr
      _ = ((K : ℝ) * |α| / ((m : ℝ) + 1)) ^ (n + 1) * |w₀ - wStar| := by
            rw [pow_succ']; ring

end Papers.arxiv_2409_20369
