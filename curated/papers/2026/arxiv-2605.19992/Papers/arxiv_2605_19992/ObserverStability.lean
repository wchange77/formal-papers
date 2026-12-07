module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_19992.Comparison

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Disturbance Estimation Error Analysis (Section 5.1 and Theorem 3.1)

Formalizes Sections 3.2 and 5.1 of Yongchun Bi, Jun Zheng, Guchuan Zhu, and Jiye Zhang, *Robust
synchronization for multi-agent systems governed by PDEs with observable and unobservable
disturbances* (`arXiv:2605.19992v1`):

1. **Young's inequality and asymptotic limit**: `youngConst`, `young_ineq_two_mul_p`,
   `young_ineq_two_mul_p_signed`, and `tendsto_youngConst_div_rpow`.
2. **Weighted $L^{2p}$ Lyapunov functional and estimate**: `observerLyapunovVp` (Equation (35)) and
   `observer_error_weighted_estimate` (Equation (38)).
3. **Theorem 3.1 and zero-disturbance decay**: `theorem_3_1_observer_field_bound`
   (Equations (38)–(39)), `theorem_3_1_observer_error_bound` (Equation (12)), and
   `theorem_3_1_exp_decay_of_zero_disturbance`.

## Main declarations

* `Papers.arxiv_2605_19992.youngConst`, `Papers.arxiv_2605_19992.young_ineq_two_mul_p`,
  `Papers.arxiv_2605_19992.young_ineq_two_mul_p_signed`,
  `Papers.arxiv_2605_19992.tendsto_youngConst_div_rpow`
* `Papers.arxiv_2605_19992.observerLyapunovVp`,
  `Papers.arxiv_2605_19992.observer_error_weighted_estimate`,
  `Papers.arxiv_2605_19992.theorem_3_1_observer_field_bound`,
  `Papers.arxiv_2605_19992.theorem_3_1_observer_error_bound`,
  `Papers.arxiv_2605_19992.theorem_3_1_exp_decay_of_zero_disturbance`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 3.2 (Theorem 3.1,
  Equation (12), line 504) and Section 5.1 (Equations (35)–(40)).

## Formalization Notes

None in this module (see `Papers.arxiv_2605_19992.ExamplesAndErrata` and
`README.md#formalization-notes` for the literal middle expression in Equation (12)).
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Young's inequality with exponent $2p$ and asymptotic constant limit -/

/-- The Young inequality constant
$C_{p,\varepsilon} := \frac{1}{2p}\left(\frac{2p - 1}{2p\varepsilon}\right)^{2p - 1}$ from
Section 5.1 (line 941). -/
def youngConst (p : ℕ) (ε : ℝ) : ℝ :=
  (1 / (2 * (p : ℝ))) * ((2 * (p : ℝ) - 1) / (2 * (p : ℝ) * ε)) ^ (2 * p - 1)

theorem youngConst_def (p : ℕ) (ε : ℝ) :
    youngConst p ε =
      (1 / (2 * (p : ℝ))) * ((2 * (p : ℝ) - 1) / (2 * (p : ℝ) * ε)) ^ (2 * p - 1) := by
  unfold youngConst; rfl

/-- Positivity of the Young inequality constant $C_{p,\varepsilon} > 0$ for $p \ge 1$ and
$\varepsilon > 0$. -/
theorem youngConst_pos {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) : 0 < youngConst p ε := by
  dsimp [youngConst]
  have hp_real : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  exact mul_pos (div_pos zero_lt_one (by linarith))
    (pow_pos (div_pos (by linarith) (mul_pos (by linarith) hε)) _)

private lemma nat_weighted_am_gm (n : ℕ) (hn : 1 ≤ n) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (n : ℝ) * u ^ (n - 1) * v ≤ ((n : ℝ) - 1) * u ^ n + v ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 + (k + 1) - 1 = 1 + k := by omega
    have h2 : 1 + k - 1 = k := by omega
    rw [h2] at ih; rw [h1]
    have hdiff : 0 ≤ (u - v) * (u ^ (1 + k) - v ^ (1 + k)) := by
      rcases le_total u v with huv | hvu
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv)
          (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _))
      · exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))
    have hmul := mul_le_mul_of_nonneg_right ih hu
    have hid : (((1 + (k + 1) : ℕ) : ℝ) - 1) * u ^ (1 + (k + 1)) + v ^ (1 + (k + 1)) -
        ((1 + (k + 1) : ℕ) : ℝ) * u ^ (1 + k) * v =
        ((((1 + k : ℕ) : ℝ) - 1) * u ^ (1 + k) + v ^ (1 + k) -
          ((1 + k : ℕ) : ℝ) * u ^ k * v) * u +
        (u - v) * (u ^ (1 + k) - v ^ (1 + k)) := by
      push_cast
      rw [pow_add u 1 (k + 1), pow_add u 1 k, pow_add v 1 (k + 1), pow_add v 1 k,
        pow_add u k 1, pow_one, pow_one]; ring
    linarith

/-- Young's inequality with exponent $2p$:
$|a|^{2p-1} |b| \le \varepsilon a^{2p} + C_{p,\varepsilon} b^{2p}$ (Section 5.1, line 939). -/
theorem young_ineq_two_mul_p {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |a| ^ (2 * p - 1) * |b| ≤ ε * a ^ (2 * p) + youngConst p ε * b ^ (2 * p) := by
  have hn : 1 ≤ 2 * p := by omega
  have hp_real : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by linarith
  have h2pm1_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
  let c : ℝ := (2 * (p : ℝ) - 1) / (2 * (p : ℝ) * ε)
  have hc_pos : 0 < c := div_pos h2pm1_pos (mul_pos h2p_pos hε)
  have ham := nat_weighted_am_gm (2 * p) hn (abs_nonneg a)
    (mul_nonneg hc_pos.le (abs_nonneg b))
  rw [Nat.cast_mul, Nat.cast_two] at ham
  have ham2 := mul_le_mul_of_nonneg_left ham (div_pos hε h2pm1_pos).le
  have hlhs : (ε / (2 * (p : ℝ) - 1)) * (2 * (p : ℝ) * |a| ^ (2 * p - 1) * (c * |b|)) =
      |a| ^ (2 * p - 1) * |b| := by dsimp [c]; field_simp
  have habs_a : |a| ^ (2 * p) = a ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
  have habs_b : |b| ^ (2 * p) = b ^ (2 * p) := by rw [pow_mul, pow_mul, sq_abs]
  have hc_pow : (c * |b|) ^ (2 * p) = c ^ (2 * p - 1) * c * b ^ (2 * p) := by
    rw [mul_pow, habs_b, ← pow_succ, Nat.sub_add_cancel hn]
  have hrhs : (ε / (2 * (p : ℝ) - 1)) *
      ((2 * (p : ℝ) - 1) * |a| ^ (2 * p) + (c * |b|) ^ (2 * p)) =
      ε * a ^ (2 * p) + youngConst p ε * b ^ (2 * p) := by
    rw [hc_pow, habs_a]; dsimp [youngConst, c]; field_simp
  linarith

/-- Signed form of Young's inequality with exponent $2p$:
$a^{2p-1} b \le \varepsilon a^{2p} + C_{p,\varepsilon} b^{2p}$. -/
theorem young_ineq_two_mul_p_signed {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    a ^ (2 * p - 1) * b ≤ ε * a ^ (2 * p) + youngConst p ε * b ^ (2 * p) := by
  calc a ^ (2 * p - 1) * b ≤ |a ^ (2 * p - 1) * b| := le_abs_self _
    _ = |a| ^ (2 * p - 1) * |b| := by rw [abs_mul, abs_pow]
    _ ≤ ε * a ^ (2 * p) + youngConst p ε * b ^ (2 * p) := young_ineq_two_mul_p hp hε a b

private lemma tendsto_log_two_mul_div_two_mul :
    Tendsto (fun p : ℕ ↦ Real.log (2 * (p : ℝ)) / (2 * (p : ℝ))) atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun p : ℕ ↦ 2 / Real.sqrt (2 * (p : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ ↦ 2 * (p : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp1 : (1 : ℝ) ≤ 2 * (p : ℝ) := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hp]
    exact div_nonneg (Real.log_nonneg hp1) (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hx_pos : 0 < 2 * (p : ℝ) := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hp]
    have hs_pos : 0 < Real.sqrt (2 * (p : ℝ)) := Real.sqrt_pos.mpr hx_pos
    have hlog : Real.log (2 * (p : ℝ)) ≤ 2 * Real.sqrt (2 * (p : ℝ)) := by
      calc Real.log (2 * (p : ℝ))
          = Real.log ((Real.sqrt (2 * (p : ℝ))) ^ 2) := by rw [Real.sq_sqrt hx_pos.le]
        _ = 2 * Real.log (Real.sqrt (2 * (p : ℝ))) := by rw [Real.log_pow, Nat.cast_two]
        _ ≤ 2 * Real.sqrt (2 * (p : ℝ)) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc Real.log (2 * (p : ℝ)) / (2 * (p : ℝ))
        ≤ (2 * Real.sqrt (2 * (p : ℝ))) /
            (Real.sqrt (2 * (p : ℝ)) * Real.sqrt (2 * (p : ℝ))) := by
          rw [Real.mul_self_sqrt hx_pos.le]; exact div_le_div_of_nonneg_right hlog hx_pos.le
      _ = 2 / Real.sqrt (2 * (p : ℝ)) := by rw [mul_div_mul_right _ _ hs_pos.ne']

/-- Asymptotic limit of the Young constant factor from Section 5.1 (line 963):
$\lim_{p \to \infty} (C_{p,\varepsilon} / c)^{\frac{1}{2p}} = \frac{1}{\varepsilon}$
for any $\varepsilon > 0$ and $c > 0$. -/
theorem tendsto_youngConst_div_rpow {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ (youngConst p ε / c) ^ (1 / (2 * (p : ℝ)))) atTop (𝓝 (1 / ε)) := by
  have hinv_2p : Tendsto (fun p : ℕ ↦ 1 / (2 * (p : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun p : ℕ ↦ (2 * (p : ℝ) - 1) / (2 * (p : ℝ))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun p : ℕ ↦ (1 : ℝ) - 1 / (2 * (p : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv_2p
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hp]
    rw [sub_div, div_self h2p_pos.ne']
  have hlog_ratio :
      Tendsto (fun p : ℕ ↦ Real.log ((2 * (p : ℝ) - 1) / (2 * (p : ℝ) * ε))) atTop
        (𝓝 (Real.log (1 / ε))) := by
    have hdiv := hratio.mul (tendsto_const_nhds (x := 1 / ε))
    rw [one_mul] at hdiv
    refine (((Real.continuousAt_log (one_div_pos.mpr hε).ne').tendsto).comp hdiv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p _; dsimp; congr 1; ring
  have hlog_c : Tendsto (fun p : ℕ ↦ Real.log c * (1 / (2 * (p : ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv_2p
  have hlog_total : Tendsto (fun p : ℕ ↦
      -Real.log (2 * (p : ℝ)) / (2 * (p : ℝ)) - Real.log c * (1 / (2 * (p : ℝ))) +
        ((2 * (p : ℝ) - 1) / (2 * (p : ℝ))) *
          Real.log ((2 * (p : ℝ) - 1) / (2 * (p : ℝ) * ε)))
      atTop (𝓝 (Real.log (1 / ε))) := by
    simpa [neg_div] using (tendsto_log_two_mul_div_two_mul.neg.sub hlog_c).add
      (hratio.mul hlog_ratio)
  have hexp := (Real.continuous_exp.tendsto (Real.log (1 / ε))).comp hlog_total
  rw [Real.exp_log (one_div_pos.mpr hε)] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp; dsimp
  have hp_real : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by linarith
  have h2pm1_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
  rw [Real.rpow_def_of_pos (div_pos (youngConst_pos hp hε) hc)]
  congr 1; dsimp [youngConst]
  have hpow_pos : 0 < ((2 * (p : ℝ) - 1) / (2 * (p : ℝ) * ε)) ^ (2 * p - 1) :=
    pow_pos (div_pos h2pm1_pos (mul_pos h2p_pos hε)) _
  rw [Real.log_div (mul_pos (div_pos zero_lt_one h2p_pos) hpow_pos).ne' hc.ne',
    Real.log_mul (div_pos zero_lt_one h2p_pos).ne' hpow_pos.ne',
    one_div (2 * (p : ℝ)), Real.log_inv, Real.log_pow,
    show ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]]
  ring

/-! ### Section 2: Weighted $L^{2p}$ Lyapunov functional, weighted estimate, and Theorem 3.1 -/

/-- The weighted $L^{2p}$ Lyapunov functional
$V_p(t) := \int_0^1 (e^{\sigma t} \widetilde{q}(x, t))^{2p}\,\mathrm{d}x$ from Equation (35). -/
def observerLyapunovVp (qTilde : ℝ → ℝ → ℝ) (σ : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (Real.exp (σ * t) * qTilde x t) ^ (2 * p)

theorem observerLyapunovVp_def (qTilde : ℝ → ℝ → ℝ) (σ : ℝ) (p : ℕ) (t : ℝ) :
    observerLyapunovVp qTilde σ p t =
      ∫ x in (0 : ℝ)..1, (Real.exp (σ * t) * qTilde x t) ^ (2 * p) := by
  unfold observerLyapunovVp; rfl

/-- Nonnegativity of the weighted $L^{2p}$ Lyapunov functional $V_p(t) \ge 0$. -/
theorem observerLyapunovVp_nonneg (qTilde : ℝ → ℝ → ℝ) (σ : ℝ) (p : ℕ) (t : ℝ) :
    0 ≤ observerLyapunovVp qTilde σ p t := by
  dsimp [observerLyapunovVp]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x _; rw [mul_comm 2 p, pow_mul]; exact sq_nonneg _

/-- Weighted observer estimation error bound (Equation (38) in Section 5.1). -/
theorem observer_error_weighted_estimate {N : ℕ} (P : MASParams N)
    {qTilde f : ℝ → ℝ → ℝ} {qTilde₀ : ℝ → ℝ}
    (hsol : IsObserverErrorSolution P qTilde f qTilde₀)
    (hf : ContinuousOn (Function.uncurry f) qBarInfty)
    {σ ε t : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < P.lam - σ) (ht : 0 ≤ t) :
    normC01 (fun x ↦ Real.exp (σ * t) * qTilde x t) ≤
      Real.exp (-(P.lam - σ - ε) * t) * normC01 qTilde₀ +
        (1 / ε) * normCQt t (fun y s ↦ Real.exp (σ * s) * f y s) := by
  let σ' : ℝ := P.lam - ε
  have hbound := observer_error_weighted_max_bound P hsol hf (by dsimp [σ']; linarith : σ' < P.lam)
    ht
  rw [show P.lam - σ' = ε by dsimp [σ']; ring] at hbound
  have hq_cont := hsol.regularity.continuousOn_slice ht
  rw [normC01_const_mul hq_cont (Real.exp_pos _).le] at hbound ⊢
  rw [show Real.exp (σ * t) = Real.exp (-(P.lam - σ - ε) * t) * Real.exp (σ' * t) by
    rw [← Real.exp_add]; congr 1; dsimp [σ']; ring, mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-(P.lam - σ - ε) * t)).le
  have hwf : ContinuousOn (Function.uncurry (fun x s ↦ Real.exp (σ * s) * f x s))
      (qBarTau t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (hf.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  have h1 := exp_neg_mul_normCQt_exp_mul_le ht (by linarith : 0 ≤ P.lam - σ - ε) hwf
  have hcongr : (fun x s ↦ Real.exp ((P.lam - σ - ε) * s) * (Real.exp (σ * s) * f x s)) =
      (fun x s ↦ Real.exp (σ' * s) * f x s) := by
    ext x s; rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp [σ']; ring
  rw [hcongr] at h1
  have h1ε_pos : 0 ≤ 1 / ε := div_nonneg zero_le_one hε_pos.le
  nlinarith

/-- Observer estimation error bound in the spatial uniform norm for $t > 0$ (Section 3.2 and
Equations (38)–(39) in Section 5.1). -/
theorem theorem_3_1_observer_field_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    normC01 (fun x ↦ observerErrorField u v qHat i x t) ≤
      Real.exp (-σ * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ i) +
        (1 / (P.lam - σ)) * normCQt t (f i) := by
  have hobs := hcl.toIsObserverErrorSolution i
  have hfi := (hcl.agent_sol i).continuousOn_f
  have hbound := normC01_le_of_exp_weighted_le (hobs.regularity.continuousOn_slice ht.le) σ t _
    (observer_error_weighted_max_bound P hobs hfi hσlam ht.le)
  have hf_le := exp_neg_mul_normCQt_exp_mul_le ht.le hσ0.le
    (hfi.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  have hcoef : 0 ≤ 1 / (P.lam - σ) := div_nonneg zero_le_one (sub_pos.mpr hσlam).le
  nlinarith

/-- Boundary disturbance estimation error bound $|q^{(i)}(t) - \hat{q}^{(i)}(0, t)|$ for $t > 0$
(Equation (12) in Section 3.2). -/
theorem theorem_3_1_observer_error_bound {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {σ t : ℝ} (hσ0 : 0 < σ) (hσlam : σ < P.lam) (ht : 0 < t) :
    |q i t - qHat i 0 t| ≤
      Real.exp (-σ * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ i) +
        (1 / (P.lam - σ)) * normCQt t (f i) := by
  rw [hcl.q_sub_qHat_zero_eq_observerErrorField_zero i ht]
  have hobs := hcl.toIsObserverErrorSolution i
  exact (abs_le_normC01 (hobs.regularity.continuousOn_slice ht.le) ⟨le_rfl, zero_le_one⟩).trans
    (theorem_3_1_observer_field_bound P hcl i hσ0 hσlam ht)

/-- Exponential decay of the boundary and spatial observer estimation error in the absence of the
in-domain disturbance $f^{(i)}$ on $\overline{Q}_\infty$ (Section 3.2, line 504). -/
theorem theorem_3_1_exp_decay_of_zero_disturbance {N : ℕ} [NeZero N] (P : MASParams N)
    {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
    {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) (hf0 : ∀ x t : ℝ, x ∈ Icc (0 : ℝ) 1 → 0 ≤ t → f i x t = 0) :
    (∀ σ ∈ Ioo (0 : ℝ) P.lam, ∀ t : ℝ, 0 < t →
      |q i t - qHat i 0 t| ≤ normC01 (fun x ↦ observerErrorField u v qHat i x t) ∧
        normC01 (fun x ↦ observerErrorField u v qHat i x t) ≤
          Real.exp (-σ * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ i)) ∧
      Tendsto (fun t ↦ |q i t - qHat i 0 t|) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ normC01 (fun x ↦ observerErrorField u v qHat i x t)) atTop (𝓝 0) := by
  have hbound : ∀ σ ∈ Ioo (0 : ℝ) P.lam, ∀ t : ℝ, 0 < t →
      |q i t - qHat i 0 t| ≤ normC01 (fun x ↦ observerErrorField u v qHat i x t) ∧
        normC01 (fun x ↦ observerErrorField u v qHat i x t) ≤
          Real.exp (-σ * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ i) := by
    intro σ hσ t ht
    have hobs := hcl.toIsObserverErrorSolution i
    have hbd_pt : |q i t - qHat i 0 t| ≤ normC01 (fun x ↦ observerErrorField u v qHat i x t) := by
      rw [hcl.q_sub_qHat_zero_eq_observerErrorField_zero i ht]
      exact abs_le_normC01 (hobs.regularity.continuousOn_slice ht.le) ⟨le_rfl, zero_le_one⟩
    have hf_zero : normCQt t (f i) = 0 := le_antisymm
      (normCQt_le ht.le fun x hx s hs ↦ by rw [hf0 x s hx hs.1, abs_zero])
      (normCQt_nonneg t (f i))
    have hbd_norm := theorem_3_1_observer_field_bound P hcl i hσ.1 hσ.2 ht
    rw [hf_zero, mul_zero, add_zero] at hbd_norm
    exact ⟨hbd_pt, hbd_norm⟩
  have hσ₀ : P.lam / 2 ∈ Ioo (0 : ℝ) P.lam := ⟨half_pos P.lam_pos, half_lt_self P.lam_pos⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(P.lam / 2) * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hσ₀.1 tendsto_id))).congr
        fun t ↦ by simp [neg_mul]
  have hlim_exp : Tendsto (fun t : ℝ ↦
      Real.exp (-(P.lam / 2) * t) * normC01 (observerErrorInit u₀ v₀ qHat₀ i)) atTop (𝓝 0) := by
    simpa using hexp.mul_const (normC01 (observerErrorInit u₀ v₀ qHat₀ i))
  have hlim_field :
      Tendsto (fun t ↦ normC01 (fun x ↦ observerErrorField u v qHat i x t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Eventually.of_forall fun t ↦ normC01_nonneg _)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact (hbound (P.lam / 2) hσ₀ t ht).2)
  have hlim_err : Tendsto (fun t ↦ |q i t - qHat i 0 t|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_field
      (Eventually.of_forall fun t ↦ abs_nonneg _)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact (hbound (P.lam / 2) hσ₀ t ht).1)
  exact ⟨hbound, hlim_err, hlim_field⟩

attribute [nolint defsWithUnderscore] youngConst observerLyapunovVp

end Papers.arxiv_2605_19992

end
