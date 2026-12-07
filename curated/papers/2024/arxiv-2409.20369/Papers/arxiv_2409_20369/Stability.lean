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

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Papers.arxiv_2409_20369.SplineOperator

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Analysis and Iterative Recursion of the SIO Method

Formalization of Section 4 (with Eq. `(eq:G_opt_ti)` from Section 3 and the iterative recursion
`(eq:num_SIO)` from Section 5) of Salgado and Romanelli,
*Numerical solutions of ordinary differential equations using Spline-Integral Operator*
(`arXiv:2409.20369`):
- Linear test problem $y'(t) = \lambda y(t)$, $y(t_0) = y_0$ ($\lambda \in \mathbb{C}$),
- Explicit evaluation of the complex spline $S_m(t_0, t, w)$ and linear SIO operator $G_h(w)$,
- Closed-form fixed point $\tilde{w}_1$ and $i$-step iterate $\tilde{w}_i$, pole non-existence, and
  stability condition (`prop:stab_SIO`),
- Equivalence of $\mathrm{SIO}(2)$ ($m = 1$) with the implicit trapezoidal rule and half-plane
  $A$-stability $\mathrm{Re}(\lambda h) < 0$ (and `Dahlquist.IsAStableAmplification`),
- Canonical ODE total-derivative jet `sioODEJet`, multi-step implicit recursion `(eq:G_opt_ti)`,
  Picard inner-loop iteration `(eq:num_SIO)`, and single-step contraction / linear-test links.

## Main declarations

- `Papers.arxiv_2409_20369.sioComplexTaylorPoly`,
  `Papers.arxiv_2409_20369.sioComplexLinearSpline`,
  `Papers.arxiv_2409_20369.sioComplexLinearOperator`: complex spline and SIO operator for
  $y' = \lambda y$.
- `Papers.arxiv_2409_20369.sioComplexLinearOperator_eq`: closed-form affine formula for
  $G_h(w)$ on $y' = \lambda y$.
- `Papers.arxiv_2409_20369.sioStabilityNum`, `Papers.arxiv_2409_20369.sioAmplification`:
  numerator $m + 1 + \sum_{k=0}^{m-1} \frac{(m - k) z^{k+1}}{(k+1)!}$ and amplification factor
  $R_m(z) = \frac{1}{m + 1 - z}\left(m + 1 + \sum_{k=0}^{m-1}\frac{(m-k) z^{k+1}}{(k+1)!}\right)$.
- `Papers.arxiv_2409_20369.sioComplexLinearOperator_fixedPoint_eq`,
  `Papers.arxiv_2409_20369.sioComplexLinearOperator_ne_self_of_denom_eq_zero`,
  `Papers.arxiv_2409_20369.sioLinearFixedIterate_def`,
  `Papers.arxiv_2409_20369.sioLinearFixedIterate_succ_isFixedPoint`,
  `Papers.arxiv_2409_20369.sioLinearFixedIterate_succ`: fixed point $\tilde{w}_1$, pole
  non-existence, and $i$-step closed form $\tilde{w}_i = R_m(\lambda h)^i y_0$.
- `Papers.arxiv_2409_20369.sioLinearStability_orbit_iff`,
  `Papers.arxiv_2409_20369.sioLinearStability_iff` (`prop:stab_SIO`): strict stability
  $|R_m(\lambda h)| < 1$ characterization away from the pole $m + 1 - \lambda h = 0$, plus the
  $m = 1$ ($\mathrm{SIO}(2)$) trapezoidal identity, $\mathrm{Re}(\lambda h) < 0$ stability
  equivalence, and `isAStableAmplification_sioAmplification_one`.
- `Papers.arxiv_2409_20369.sioODEJet`, `Papers.arxiv_2409_20369.sioODEJet_eq_iteratedDeriv`,
  `Papers.arxiv_2409_20369.sioStepOperator`, `Papers.arxiv_2409_20369.IsSIOImplicitOrbit`,
  `Papers.arxiv_2409_20369.sioInnerIter`, `Papers.arxiv_2409_20369.sioPicardRollout`,
  `Papers.arxiv_2409_20369.existsUnique_fixedPoint_sioStepOperator`,
  `Papers.arxiv_2409_20369.norm_sioInnerIter_sub_fixedPoint_le`: canonical ODE jet,
  multi-step implicit SIO schema `(eq:G_opt_ti)`, nested Picard iteration `(eq:num_SIO)`, and
  contraction/convergence links.

## Source correspondence

- `manuscript_Spline_integral_operator.tex`:
  - `\label{eq:G_opt_ti}`: `sioODEJet`, `sioStepOperator`, `IsSIOImplicitOrbit`,
    `sioStepOperator_eq_sioOperator`, `isSIOImplicitOrbit_linear_re`
  - `\label{eq:linear_ivp}`, Section 4 derivations: `sioComplexTaylorPoly`,
    `sioComplexLinearSpline`, `sioComplexLinearOperator`, `sioComplexLinearOperator_eq`,
    `sioComplexLinearOperator_fixedPoint_eq`, `sioLinearFixedIterate_def`,
    `sioLinearFixedIterate_succ_isFixedPoint`, `sioLinearFixedIterate_succ`
  - `\label{prop:stab_SIO}`: `sioAmplification`,
    `sioLinearStability_orbit_iff`, `sioLinearStability_iff`, `sioAmplification_one_eq`,
    `sioLinearStability_one_iff`, `isAStableAmplification_sioAmplification_one`
  - `\label{eq:num_SIO}`: `sioInnerIter`, `sioPicardRollout`,
    `existsUnique_fixedPoint_sioStepOperator`, `norm_sioInnerIter_sub_fixedPoint_le`

## Formalization Notes

None in Section 4 (see `OrderAnalysis.lean` and `README.md#formalization-notes` for Section 3).
-/

@[expose] public section

open Filter MeasureTheory Set Complex
open scoped Topology Nat

namespace Papers.arxiv_2409_20369

/-! ### Complex Linear Test Problem and Amplification Factor (`sec:stab_analysis`) -/

/-- Truncated exponential Taylor polynomial $y_0 \sum_{k=0}^{m-1} \frac{(\lambda (t - t_0))^k}{k!}$
for the complex linear test equation $y' = \lambda y$, $y(t_0) = y_0$. -/
noncomputable def sioComplexTaylorPoly (lam : ℂ) (m : ℕ) (t₀ : ℝ) (y₀ : ℂ) (t : ℝ) : ℂ :=
  y₀ * ∑ k ∈ Finset.range m, lam ^ k * ((t - t₀ : ℝ) : ℂ) ^ k / (k ! : ℂ)

/-- Definitional unfolding of `sioComplexTaylorPoly`. -/
lemma sioComplexTaylorPoly_def (lam : ℂ) (m : ℕ) (t₀ : ℝ) (y₀ : ℂ) :
    sioComplexTaylorPoly lam m t₀ y₀ =
      fun t ↦ y₀ * ∑ k ∈ Finset.range m, lam ^ k * ((t - t₀ : ℝ) : ℂ) ^ k / (k ! : ℂ) := rfl

/-- Evaluation formula for `sioComplexTaylorPoly`. -/
@[simp, grind =]
lemma sioComplexTaylorPoly_apply (lam : ℂ) (m : ℕ) (t₀ : ℝ) (y₀ : ℂ) (t : ℝ) :
    sioComplexTaylorPoly lam m t₀ y₀ t =
      y₀ * ∑ k ∈ Finset.range m, lam ^ k * ((t - t₀ : ℝ) : ℂ) ^ k / (k ! : ℂ) := rfl

/-- Complex degree-$m$ spline $S_m(t_0, t, w)$ associated with the linear IVP
$y' = \lambda y$, $y(t_0) = y_0$. -/
noncomputable def sioComplexLinearSpline (lam : ℂ) (m : ℕ) (t₀ h : ℝ) (y₀ w : ℂ) (t : ℝ) : ℂ :=
  sioComplexTaylorPoly lam m t₀ y₀ t +
    ((w - sioComplexTaylorPoly lam m t₀ y₀ (t₀ + h)) / (h : ℂ) ^ m) * ((t - t₀ : ℝ) : ℂ) ^ m

/-- Definitional unfolding of `sioComplexLinearSpline`. -/
lemma sioComplexLinearSpline_def (lam : ℂ) (m : ℕ) (t₀ h : ℝ) (y₀ w : ℂ) :
    sioComplexLinearSpline lam m t₀ h y₀ w = fun t ↦
      sioComplexTaylorPoly lam m t₀ y₀ t +
        ((w - sioComplexTaylorPoly lam m t₀ y₀ (t₀ + h)) / (h : ℂ) ^ m) *
          ((t - t₀ : ℝ) : ℂ) ^ m := rfl

/-- Evaluation formula for `sioComplexLinearSpline`. -/
@[simp, grind =]
lemma sioComplexLinearSpline_apply (lam : ℂ) (m : ℕ) (t₀ h : ℝ) (y₀ w : ℂ) (t : ℝ) :
    sioComplexLinearSpline lam m t₀ h y₀ w t =
      sioComplexTaylorPoly lam m t₀ y₀ t +
        ((w - sioComplexTaylorPoly lam m t₀ y₀ (t₀ + h)) / (h : ℂ) ^ m) *
          ((t - t₀ : ℝ) : ℂ) ^ m := rfl

/-- The complex Spline-Integral Operator
$G_h(w) = y_0 + \int_{t_0}^{t_0 + h} \lambda S_m(t_0, t, w)\,dt$
for the linear test equation $y' = \lambda y$. -/
noncomputable def sioComplexLinearOperator (lam : ℂ) (m : ℕ) (t₀ h : ℝ) (y₀ w : ℂ) : ℂ :=
  y₀ + ∫ t in t₀..(t₀ + h), lam * sioComplexLinearSpline lam m t₀ h y₀ w t

/-- Definitional unfolding of `sioComplexLinearOperator`. -/
lemma sioComplexLinearOperator_def (lam : ℂ) (m : ℕ) (t₀ h : ℝ) (y₀ w : ℂ) :
    sioComplexLinearOperator lam m t₀ h y₀ w =
      y₀ + ∫ t in t₀..(t₀ + h), lam * sioComplexLinearSpline lam m t₀ h y₀ w t := rfl

/-- Evaluation formula for `sioComplexLinearOperator`. -/
@[simp, grind =]
lemma sioComplexLinearOperator_apply (lam : ℂ) (m : ℕ) (t₀ h : ℝ) (y₀ w : ℂ) :
    sioComplexLinearOperator lam m t₀ h y₀ w =
      y₀ + ∫ t in t₀..(t₀ + h), lam * sioComplexLinearSpline lam m t₀ h y₀ w t := rfl

/-- Numerator polynomial $m + 1 + \sum_{k=0}^{m-1} \frac{(m - k) z^{k+1}}{(k+1)!}$ in the
$\mathrm{SIO}(m+1)$ stability amplification factor. -/
noncomputable def sioStabilityNum (m : ℕ) (z : ℂ) : ℂ :=
  ((m : ℂ) + 1) + ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℂ) * z ^ (k + 1) / (((k + 1)! : ℕ) : ℂ)

/-- Definitional unfolding of `sioStabilityNum`. -/
lemma sioStabilityNum_def (m : ℕ) (z : ℂ) :
    sioStabilityNum m z =
      ((m : ℂ) + 1) +
        ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℂ) * z ^ (k + 1) / (((k + 1)! : ℕ) : ℂ) := rfl

/-- Evaluation formula for `sioStabilityNum`. -/
@[simp, grind =]
lemma sioStabilityNum_apply (m : ℕ) (z : ℂ) :
    sioStabilityNum m z =
      ((m : ℂ) + 1) +
        ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℂ) * z ^ (k + 1) / (((k + 1)! : ℕ) : ℂ) := rfl

/-- Amplification factor of the $\mathrm{SIO}(m+1)$ method:
$R_m(z) = \frac{1}{m + 1 - z}(m + 1 + \sum_{k=0}^{m-1} \frac{(m - k) z^{k+1}}{(k+1)!})$. -/
noncomputable def sioAmplification (m : ℕ) (z : ℂ) : ℂ :=
  sioStabilityNum m z / ((m : ℂ) + 1 - z)

/-- Definitional unfolding of `sioAmplification`. -/
lemma sioAmplification_def (m : ℕ) (z : ℂ) :
    sioAmplification m z = sioStabilityNum m z / ((m : ℂ) + 1 - z) := rfl

/-- Evaluation formula for `sioAmplification`. -/
@[simp, grind =]
lemma sioAmplification_apply (m : ℕ) (z : ℂ) :
    sioAmplification m z = sioStabilityNum m z / ((m : ℂ) + 1 - z) := rfl

private lemma integral_ofReal_sub_pow (t₀ h : ℝ) (k : ℕ) :
    ∫ t in t₀..(t₀ + h), ((t - t₀ : ℝ) : ℂ) ^ k = (h : ℂ) ^ (k + 1) / ((k : ℂ) + 1) := by
  have hint : ∫ t in t₀..(t₀ + h), ((t - t₀ : ℝ) : ℂ) ^ k =
      ∫ u in (0 : ℝ)..h, (u : ℂ) ^ k := by
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ (u : ℂ) ^ k) t₀ (a := t₀) (b := t₀ + h)
    simpa [sub_self, add_sub_cancel_left] using hsub
  rw [hint]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) ((u : ℂ) ^ k) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) u := by
      exact Complex.ofRealCLM.hasDerivAt
    have hpow := (h1.pow (k + 1)).div_const ((k : ℂ) + 1)
    have hnz : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    convert hpow using 1
    have hc : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
    rw [Nat.add_sub_cancel, mul_one, hc, mul_comm ((k : ℂ) + 1), mul_div_cancel_right₀ _ hnz]
  have hcont : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ k) volume 0 h :=
    (Continuous.pow Complex.continuous_ofReal k).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp [zero_pow (Nat.succ_ne_zero k)]

private lemma intervalIntegrable_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b :=
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b :=
      intervalIntegrable_finset_sum (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have heq : ∫ t in a..b, (f i t + ∑ j ∈ s, f j t) =
        (∫ t in a..b, f i t) + ∫ t in a..b, ∑ j ∈ s, f j t :=
      intervalIntegral.integral_add hfi hfs
    rw [← ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), ← heq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact Finset.sum_insert hi

/-- Explicit algebraic form of $G_h(w)$ for the complex linear IVP $y' = \lambda y$,
$y(t_0) = y_0$ when $h \neq 0$:
$$G_h(w) = \frac{\lambda h w}{m + 1} +
  y_0 \left(1 + \sum_{k=0}^{m-1} \frac{(m - k)(\lambda h)^{k+1}}{(m + 1)(k + 1)!}\right).$$ -/
theorem sioComplexLinearOperator_eq (lam : ℂ) (m : ℕ) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (y₀ w : ℂ) :
    sioComplexLinearOperator lam m t₀ h y₀ w =
      (lam * (h : ℂ)) * w / ((m : ℂ) + 1) +
        y₀ * (sioStabilityNum m (lam * (h : ℂ)) / ((m : ℂ) + 1)) := by
  have hm_nz : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hh_nz : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hhpow_nz : (h : ℂ) ^ m ≠ 0 := pow_ne_zero m hh_nz
  let csm : ℂ := (w - sioComplexTaylorPoly lam m t₀ y₀ (t₀ + h)) / (h : ℂ) ^ m
  have hsplit : sioComplexLinearOperator lam m t₀ h y₀ w =
      y₀ + lam * (y₀ * ∑ k ∈ Finset.range m,
          (lam ^ k / (k ! : ℂ)) * ∫ t in t₀..(t₀ + h), ((t - t₀ : ℝ) : ℂ) ^ k) +
        lam * csm * ∫ t in t₀..(t₀ + h), ((t - t₀ : ℝ) : ℂ) ^ m := by
    rw [sioComplexLinearOperator_apply]
    have hcont_tay : Continuous (sioComplexTaylorPoly lam m t₀ y₀) := by
      unfold sioComplexTaylorPoly
      fun_prop
    have hcont_sm : Continuous (fun t : ℝ ↦ csm * ((t - t₀ : ℝ) : ℂ) ^ m) := by
      fun_prop
    have hint1 : IntervalIntegrable (sioComplexTaylorPoly lam m t₀ y₀) volume t₀ (t₀ + h) :=
      hcont_tay.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ csm * ((t - t₀ : ℝ) : ℂ) ^ m) volume t₀ (t₀ + h) :=
      hcont_sm.intervalIntegrable _ _
    have hmul_int :
        ∫ t in t₀..(t₀ + h), lam * sioComplexLinearSpline lam m t₀ h y₀ w t =
          lam * ∫ t in t₀..(t₀ + h), sioComplexLinearSpline lam m t₀ h y₀ w t :=
      intervalIntegral.integral_const_mul lam _
    have hadd_int :
        ∫ t in t₀..(t₀ + h), sioComplexLinearSpline lam m t₀ h y₀ w t =
          (∫ t in t₀..(t₀ + h), sioComplexTaylorPoly lam m t₀ y₀ t) +
            ∫ t in t₀..(t₀ + h), csm * ((t - t₀ : ℝ) : ℂ) ^ m := by
      simpa only [sioComplexLinearSpline_apply] using intervalIntegral.integral_add hint1 hint2
    have htay_int :
        ∫ t in t₀..(t₀ + h), sioComplexTaylorPoly lam m t₀ y₀ t =
          y₀ * ∑ k ∈ Finset.range m,
            (lam ^ k / (k ! : ℂ)) * ∫ t in t₀..(t₀ + h), ((t - t₀ : ℝ) : ℂ) ^ k := by
      simp only [sioComplexTaylorPoly_apply]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hterm : ∀ k ∈ Finset.range m, IntervalIntegrable
          (fun t : ℝ ↦ lam ^ k * ((t - t₀ : ℝ) : ℂ) ^ k / (k ! : ℂ)) volume t₀ (t₀ + h) :=
        fun k _ ↦ ((continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).pow k)).div_const _).intervalIntegrable _ _
      rw [intervalIntegral_finset_sum hterm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq_fn : (fun t : ℝ ↦ lam ^ k * ((t - t₀ : ℝ) : ℂ) ^ k / (k ! : ℂ)) =
          (fun t : ℝ ↦ (lam ^ k / (k ! : ℂ)) * ((t - t₀ : ℝ) : ℂ) ^ k) := by
        ext t; ring
      rw [heq_fn, intervalIntegral.integral_const_mul]
    have hsm_int :
        ∫ t in t₀..(t₀ + h), csm * ((t - t₀ : ℝ) : ℂ) ^ m =
          csm * ∫ t in t₀..(t₀ + h), ((t - t₀ : ℝ) : ℂ) ^ m :=
      intervalIntegral.integral_const_mul csm _
    rw [hmul_int, hadd_int, htay_int, hsm_int]
    ring
  rw [hsplit]
  simp_rw [integral_ofReal_sub_pow]
  have hcsm : lam * csm * ((h : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) =
      (lam * (h : ℂ)) / ((m : ℂ) + 1) *
        (w - y₀ * ∑ k ∈ Finset.range m, (lam * (h : ℂ)) ^ k / (k ! : ℂ)) := by
    simp only [csm, sioComplexTaylorPoly_apply, add_sub_cancel_left]
    have hpow_mul : ∀ k : ℕ, lam ^ k * (h : ℂ) ^ k = (lam * (h : ℂ)) ^ k :=
      fun k ↦ (mul_pow lam (h : ℂ) k).symm
    simp_rw [hpow_mul]
    rw [pow_succ]
    field_simp [hhpow_nz, hm_nz]
  have hsum1 : lam * (y₀ * ∑ k ∈ Finset.range m,
      (lam ^ k / (k ! : ℂ)) * ((h : ℂ) ^ (k + 1) / ((k : ℂ) + 1))) =
      y₀ * ∑ k ∈ Finset.range m, (lam * (h : ℂ)) ^ (k + 1) / (((k + 1)! : ℕ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_nz : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfac_nz : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfac : (((k + 1)! : ℕ) : ℂ) = ((k : ℂ) + 1) * (k ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ, pow_succ, mul_pow]
    field_simp [hk_nz, hfac_nz]
  have hsum2 : (lam * (h : ℂ)) / ((m : ℂ) + 1) *
      (w - y₀ * ∑ k ∈ Finset.range m, (lam * (h : ℂ)) ^ k / (k ! : ℂ)) =
      (lam * (h : ℂ)) * w / ((m : ℂ) + 1) -
        y₀ * ∑ k ∈ Finset.range m,
          (lam * (h : ℂ)) ^ (k + 1) / (((m : ℂ) + 1) * (k ! : ℂ)) := by
    rw [mul_sub, mul_comm ((lam * (h : ℂ)) / ((m : ℂ) + 1)) (y₀ * _), mul_assoc, Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfac_nz : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [pow_succ, mul_pow]
      field_simp [hm_nz, hfac_nz]
  rw [hcsm, hsum1, hsum2]
  have hcomb :
      y₀ + y₀ * (∑ k ∈ Finset.range m, (lam * (h : ℂ)) ^ (k + 1) / (((k + 1)! : ℕ) : ℂ)) +
        ((lam * (h : ℂ)) * w / ((m : ℂ) + 1) -
          y₀ * ∑ k ∈ Finset.range m,
            (lam * (h : ℂ)) ^ (k + 1) / (((m : ℂ) + 1) * (k ! : ℂ))) =
        (lam * (h : ℂ)) * w / ((m : ℂ) + 1) +
          y₀ * (1 + ∑ k ∈ Finset.range m,
            ((m - k : ℕ) : ℂ) * (lam * (h : ℂ)) ^ (k + 1) /
              (((m : ℂ) + 1) * (((k + 1)! : ℕ) : ℂ))) := by
    have hterm_eq : ∀ k ∈ Finset.range m,
        (lam * (h : ℂ)) ^ (k + 1) / (((k + 1)! : ℕ) : ℂ) -
          (lam * (h : ℂ)) ^ (k + 1) / (((m : ℂ) + 1) * (k ! : ℂ)) =
          ((m - k : ℕ) : ℂ) * (lam * (h : ℂ)) ^ (k + 1) /
            (((m : ℂ) + 1) * (((k + 1)! : ℕ) : ℂ)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_nz : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hfac : (((k + 1)! : ℕ) : ℂ) = ((k : ℂ) + 1) * (k ! : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hmk : ((m - k : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) := by
        rw [Nat.cast_sub hk.le]
      rw [hmk, hfac]
      field_simp [hm_nz, hk_nz]
      ring
    calc
      y₀ + y₀ * (∑ k ∈ Finset.range m, (lam * (h : ℂ)) ^ (k + 1) / (((k + 1)! : ℕ) : ℂ)) +
          ((lam * (h : ℂ)) * w / ((m : ℂ) + 1) -
            y₀ * ∑ k ∈ Finset.range m,
              (lam * (h : ℂ)) ^ (k + 1) / (((m : ℂ) + 1) * (k ! : ℂ)))
          = (lam * (h : ℂ)) * w / ((m : ℂ) + 1) +
              y₀ * (1 + ∑ k ∈ Finset.range m,
                ((lam * (h : ℂ)) ^ (k + 1) / (((k + 1)! : ℕ) : ℂ) -
                  (lam * (h : ℂ)) ^ (k + 1) / (((m : ℂ) + 1) * (k ! : ℂ)))) := by
            rw [Finset.sum_sub_distrib]; ring
      _ = (lam * (h : ℂ)) * w / ((m : ℂ) + 1) +
            y₀ * (1 + ∑ k ∈ Finset.range m,
              ((m - k : ℕ) : ℂ) * (lam * (h : ℂ)) ^ (k + 1) /
                (((m : ℂ) + 1) * (((k + 1)! : ℕ) : ℂ))) := by
            congr 2; congr 1; exact Finset.sum_congr rfl hterm_eq
  rw [hcomb]
  congr 1
  congr 1
  rw [sioStabilityNum_apply, add_div, div_self hm_nz, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_div, mul_comm (((k + 1)! : ℕ) : ℂ) ((m : ℂ) + 1)]

/-- Unique fixed point of the complex linear SIO operator $G_h(w)$ when $h \neq 0$ and
$m + 1 - \lambda h \neq 0$:
$$\tilde{w}_1 = \frac{y_0}{m + 1 - \lambda h}
  \left(m + 1 + \sum_{k=0}^{m-1} \frac{(m - k)(\lambda h)^{k+1}}{(k+1)!}\right).$$ -/
theorem sioComplexLinearOperator_fixedPoint_eq (lam : ℂ) (m : ℕ) (t₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) (y₀ : ℂ) (hdenom : (m : ℂ) + 1 - lam * (h : ℂ) ≠ 0) (w : ℂ) :
    sioComplexLinearOperator lam m t₀ h y₀ w = w ↔
      w = y₀ * sioAmplification m (lam * (h : ℂ)) := by
  have hm_nz : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [sioComplexLinearOperator_eq lam m t₀ hh y₀ w, sioAmplification_apply]
  constructor
  · intro hfp
    have hmul := congrArg (· * ((m : ℂ) + 1)) hfp
    have h1 : (lam * (h : ℂ) * w / ((m : ℂ) + 1) +
        y₀ * (sioStabilityNum m (lam * (h : ℂ)) / ((m : ℂ) + 1))) * ((m : ℂ) + 1) =
        lam * (h : ℂ) * w + y₀ * sioStabilityNum m (lam * (h : ℂ)) := by
      field_simp [hm_nz]
    have heq : lam * (h : ℂ) * w + y₀ * sioStabilityNum m (lam * (h : ℂ)) =
        w * ((m : ℂ) + 1) := h1.symm.trans hmul
    have hfac : w * ((m : ℂ) + 1 - lam * (h : ℂ)) =
        y₀ * sioStabilityNum m (lam * (h : ℂ)) := by
      linear_combination -heq
    rw [mul_div_assoc']
    exact eq_div_of_mul_eq hdenom hfac
  · rintro rfl
    field_simp [hm_nz, hdenom]
    ring

/-- The explicit linear $\mathrm{SIO}(m+1)$ iterate $\tilde{w}_i$ satisfying
$\tilde{w}_0 = y_0$ and $\tilde{w}_{i+1}$ is the fixed point starting from $\tilde{w}_i$. -/
noncomputable def sioLinearFixedIterate (lam : ℂ) (m : ℕ) (y₀ : ℂ) (h : ℝ) (i : ℕ) : ℂ :=
  y₀ * (sioAmplification m (lam * (h : ℂ))) ^ i

/-- Definitional unfolding of `sioLinearFixedIterate`. -/
lemma sioLinearFixedIterate_def (lam : ℂ) (m : ℕ) (y₀ : ℂ) (h : ℝ) (i : ℕ) :
    sioLinearFixedIterate lam m y₀ h i = y₀ * (sioAmplification m (lam * (h : ℂ))) ^ i := rfl

/-- At `i = 0`, `sioLinearFixedIterate` equals `y₀`. -/
@[simp, grind =]
lemma sioLinearFixedIterate_zero (lam : ℂ) (m : ℕ) (y₀ : ℂ) (h : ℝ) :
    sioLinearFixedIterate lam m y₀ h 0 = y₀ := by
  simp [sioLinearFixedIterate]

/-- Each step `i + 1` of `sioLinearFixedIterate` is the fixed point of the linear SIO
operator starting from `sioLinearFixedIterate ... i`. -/
theorem sioLinearFixedIterate_succ_isFixedPoint (lam : ℂ) (m : ℕ) (t₀ : ℝ) (y₀ : ℂ)
    {h : ℝ} (hh : h ≠ 0) (hdenom : (m : ℂ) + 1 - lam * (h : ℂ) ≠ 0) (i : ℕ) :
    sioComplexLinearOperator lam m t₀ h (sioLinearFixedIterate lam m y₀ h i)
      (sioLinearFixedIterate lam m y₀ h (i + 1)) =
        sioLinearFixedIterate lam m y₀ h (i + 1) := by
  rw [sioComplexLinearOperator_fixedPoint_eq lam m t₀ hh _ hdenom]
  simp [sioLinearFixedIterate_def, pow_succ, mul_assoc]

/-- One-step recurrence for `sioLinearFixedIterate`: `w_{i+1} = R_m(λ h) * w_i`. -/
theorem sioLinearFixedIterate_succ (lam : ℂ) (m : ℕ) (y₀ : ℂ) (h : ℝ) (i : ℕ) :
    sioLinearFixedIterate lam m y₀ h (i + 1) =
      sioLinearFixedIterate lam m y₀ h i * sioAmplification m (lam * (h : ℂ)) := by
  simp [sioLinearFixedIterate_def, pow_succ, mul_assoc]

/-- For real `x ≥ 0`, the stability numerator `sioStabilityNum m x` has strictly positive real
part (`≥ m + 1`), and hence is nonzero. -/
theorem sioStabilityNum_re_pos_of_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (m : ℝ) + 1 ≤ (sioStabilityNum m (x : ℂ)).re := by
  rw [sioStabilityNum_apply]
  have heq : (sioStabilityNum m (x : ℂ)) =
      (((m : ℝ) + 1 + ∑ k ∈ Finset.range m,
        ((m - k : ℕ) : ℝ) * x ^ (k + 1) / (((k + 1)! : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [sioStabilityNum_apply]
    push_cast
    rfl
  rw [← sioStabilityNum_apply, heq, Complex.ofReal_re]
  have hsum : 0 ≤ ∑ k ∈ Finset.range m,
      ((m - k : ℕ) : ℝ) * x ^ (k + 1) / (((k + 1)! : ℕ) : ℝ) := by
    refine Finset.sum_nonneg fun k _ ↦ by positivity
  linarith

/-- At the pole $m + 1 - \lambda h = 0$ with $h \neq 0$ and $y_0 \neq 0$, the complex linear
$\mathrm{SIO}(m+1)$ operator has no fixed point. -/
theorem sioComplexLinearOperator_ne_self_of_denom_eq_zero (lam : ℂ) (m : ℕ) (t₀ : ℝ)
    {h : ℝ} (hh : h ≠ 0) {y₀ : ℂ} (hy₀ : y₀ ≠ 0)
    (hdenom : (m : ℂ) + 1 - lam * (h : ℂ) = 0) (w : ℂ) :
    sioComplexLinearOperator lam m t₀ h y₀ w ≠ w := by
  intro hfp
  have hm_nz : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [sioComplexLinearOperator_eq lam m t₀ hh y₀ w] at hfp
  have hmul := congrArg (· * ((m : ℂ) + 1)) hfp
  have h1 : (lam * (h : ℂ) * w / ((m : ℂ) + 1) +
      y₀ * (sioStabilityNum m (lam * (h : ℂ)) / ((m : ℂ) + 1))) * ((m : ℂ) + 1) =
      lam * (h : ℂ) * w + y₀ * sioStabilityNum m (lam * (h : ℂ)) := by
    field_simp [hm_nz]
  have heq : lam * (h : ℂ) * w + y₀ * sioStabilityNum m (lam * (h : ℂ)) = w * ((m : ℂ) + 1) :=
    h1.symm.trans hmul
  have hlam : lam * (h : ℂ) = (m : ℂ) + 1 := (sub_eq_zero.mp hdenom).symm
  rw [hlam] at heq
  have hprod : y₀ * sioStabilityNum m ((m : ℂ) + 1) = 0 := by linear_combination heq
  have hre : (m : ℝ) + 1 ≤ (sioStabilityNum m ((((m : ℝ) + 1 : ℝ) : ℂ))).re :=
    sioStabilityNum_re_pos_of_nonneg m (by positivity)
  have hnum_ne : sioStabilityNum m ((m : ℂ) + 1) ≠ 0 := by
    intro h0
    have hre0 : (sioStabilityNum m ((((m : ℝ) + 1 : ℝ) : ℂ))).re = 0 := by
      have : ((((m : ℝ) + 1 : ℝ) : ℂ)) = (m : ℂ) + 1 := by push_cast; rfl
      rw [this, h0, Complex.zero_re]
    linarith [(by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  rcases mul_eq_zero.mp hprod with hy | hn
  · exact hy₀ hy
  · exact hnum_ne hn

/-- Every fixed-point orbit `w` of `sioComplexLinearOperator` starting from `w 0 = y₀` (with
`h ≠ 0` and `m + 1 - λ h ≠ 0`) equals `sioLinearFixedIterate lam m y₀ h`. -/
theorem sioLinearOrbit_eq_iterate (lam : ℂ) (m : ℕ) (t₀ : ℝ) {y₀ : ℂ} {h : ℝ} (hh : h ≠ 0)
    (hdenom : (m : ℂ) + 1 - lam * (h : ℂ) ≠ 0) {w : ℕ → ℂ} (hw₀ : w 0 = y₀)
    (hw : ∀ i : ℕ, sioComplexLinearOperator lam m t₀ h (w i) (w (i + 1)) = w (i + 1))
    (i : ℕ) :
    w i = sioLinearFixedIterate lam m y₀ h i := by
  induction i with
  | zero => simp [hw₀]
  | succ i ih =>
    have hfp := (sioComplexLinearOperator_fixedPoint_eq lam m t₀ hh (w i) hdenom (w (i + 1))).mp
      (hw i)
    rw [hfp, ih, sioLinearFixedIterate_succ, mul_comm]

/-- For nonzero initial data $y_0 \neq 0$, nonzero step $h \neq 0$, and non-pole parameter
$m + 1 - \lambda h \neq 0$, any fixed-point orbit $w$ of the complex linear $\mathrm{SIO}(m+1)$
operator starting at $y_0$ decays to zero ($\|w_i\| \to 0$) if and only if
$|R_m(\lambda h)| < 1$. -/
theorem sioLinearStability_orbit_iff (lam : ℂ) (m : ℕ) (t₀ : ℝ) {y₀ : ℂ} (hy₀ : y₀ ≠ 0)
    {h : ℝ} (hh : h ≠ 0) (hdenom : (m : ℂ) + 1 - lam * (h : ℂ) ≠ 0) {w : ℕ → ℂ}
    (hw₀ : w 0 = y₀)
    (hw : ∀ i : ℕ, sioComplexLinearOperator lam m t₀ h (w i) (w (i + 1)) = w (i + 1)) :
    Tendsto w atTop (𝓝 0) ↔ ‖sioAmplification m (lam * (h : ℂ))‖ < 1 := by
  have heq : w = sioLinearFixedIterate lam m y₀ h :=
    funext (sioLinearOrbit_eq_iterate lam m t₀ hh hdenom hw₀ hw)
  rw [heq]
  have hnorm_eq : (fun i : ℕ ↦ ‖sioLinearFixedIterate lam m y₀ h i‖) =
      (fun i : ℕ ↦ ‖y₀‖ * ‖sioAmplification m (lam * (h : ℂ))‖ ^ i) := by
    ext i
    simp [sioLinearFixedIterate_def, norm_pow]
  rw [tendsto_zero_iff_norm_tendsto_zero, hnorm_eq]
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  constructor
  · intro htend
    have hpow : Tendsto (fun i : ℕ ↦ ‖sioAmplification m (lam * (h : ℂ))‖ ^ i) atTop (𝓝 0) := by
      have hdiv := htend.const_mul (‖y₀‖⁻¹)
      simpa [mul_left_comm, hy₀_pos.ne'] using hdiv
    by_contra hge
    rw [not_lt] at hge
    have hle : ∀ i : ℕ, 1 ≤ ‖sioAmplification m (lam * (h : ℂ))‖ ^ i :=
      fun i ↦ one_le_pow₀ hge
    have hlim : 1 ≤ (0 : ℝ) := ge_of_tendsto hpow (Eventually.of_forall hle)
    linarith
  · intro hlt
    have hpow : Tendsto (fun i : ℕ ↦ ‖sioAmplification m (lam * (h : ℂ))‖ ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
    simpa using hpow.const_mul ‖y₀‖

/-- For nonzero initial data $y_0 \neq 0$, nonzero step $h \neq 0$, and non-pole parameter
$m + 1 - \lambda h \neq 0$, the linear $\mathrm{SIO}(m+1)$ fixed-point iterates $\tilde{w}_i$
decay strictly to zero ($\|\tilde{w}_i\| \to 0$ as $i \to \infty$) if and only if
$|R_m(\lambda h)| < 1$, i.e.,
$$\frac{1}{|m + 1 - \lambda h|}
  \left|m + 1 + \sum_{k=0}^{m-1} \frac{(m - k)(\lambda h)^{k+1}}{(k+1)!}\right| < 1.$$ -/
theorem sioLinearStability_iff (lam : ℂ) (m : ℕ) {y₀ : ℂ} (hy₀ : y₀ ≠ 0) {h : ℝ} (hh : h ≠ 0)
    (hdenom : (m : ℂ) + 1 - lam * (h : ℂ) ≠ 0) :
    Tendsto (fun i : ℕ ↦ sioLinearFixedIterate lam m y₀ h i) atTop (𝓝 0) ↔
      ‖sioAmplification m (lam * (h : ℂ))‖ < 1 :=
  sioLinearStability_orbit_iff lam m 0 hy₀ hh hdenom (sioLinearFixedIterate_zero lam m y₀ h)
    (sioLinearFixedIterate_succ_isFixedPoint lam m 0 y₀ hh hdenom)

/-- For $m = 1$ ($\mathrm{SIO}(2)$), the amplification factor equals that of the implicit
trapezoidal method, $R_1(z) = \frac{2 + z}{2 - z}$. -/
@[grind =]
theorem sioAmplification_one_eq (z : ℂ) :
    sioAmplification 1 z = (2 + z) / (2 - z) := by
  simp only [sioAmplification_apply, sioStabilityNum_apply, Finset.sum_range_one]
  norm_num

/-- For $m = 1$ ($\mathrm{SIO}(2)$), the $i$-step iterate is
$\tilde{w}_i = y_0 \left(\frac{2 + \lambda h}{2 - \lambda h}\right)^i$. -/
theorem sioLinearFixedIterate_one_eq (lam y₀ : ℂ) (h : ℝ) (i : ℕ) :
    sioLinearFixedIterate lam 1 y₀ h i =
      y₀ * ((2 + lam * (h : ℂ)) / (2 - lam * (h : ℂ))) ^ i := by
  rw [sioLinearFixedIterate_def, sioAmplification_one_eq]

/-- Absolute stability region of $\mathrm{SIO}(2)$ ($m = 1$) away from the pole $z = 2$:
$\|R_1(z)\| < 1$ if and only if $\mathrm{Re}(z) < 0$. -/
theorem sioLinearStability_one_iff {z : ℂ} (hz : z ≠ 2) :
    ‖sioAmplification 1 z‖ < 1 ↔ z.re < 0 := by
  have h2 : 2 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [sioAmplification_one_eq, norm_div, div_lt_one (norm_pos_iff.mpr h2)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hn1 : ‖2 + z‖ ^ 2 = Complex.normSq (2 + z) := (Complex.normSq_eq_norm_sq _).symm
  have hn2 : ‖2 - z‖ ^ 2 = Complex.normSq (2 - z) := (Complex.normSq_eq_norm_sq _).symm
  rw [hn1, hn2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> intro h <;> linarith

/-- Every point in the open left half-plane $\mathrm{Re}(z) < 0$ lies in the
absolute stability region of $\mathrm{SIO}(2)$. -/
theorem sioAmplification_one_lt_one_of_re_neg {z : ℂ} (hz : z.re < 0) :
    ‖sioAmplification 1 z‖ < 1 := by
  have hne : z ≠ 2 := by
    intro h
    rw [h, Complex.re_ofNat] at hz
    linarith
  exact (sioLinearStability_one_iff hne).mpr hz

/-- Every point in the closed left half-plane $\mathrm{Re}(z) \le 0$ satisfies
$\|R_1(z)\| \le 1$, so $\mathrm{SIO}(2)$ is $A$-stable in the sense of
`Dahlquist.IsAStableAmplification`. -/
theorem isAStableAmplification_sioAmplification_one :
    Dahlquist.IsAStableAmplification (sioAmplification 1) := by
  intro z hz
  have h2 : 2 - z ≠ 0 := by
    intro h
    have heq : z = 2 := (sub_eq_zero.mp h).symm
    rw [heq, Complex.re_ofNat] at hz
    linarith
  rw [sioAmplification_one_eq, norm_div, div_le_one (norm_pos_iff.mpr h2)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hn1 : ‖2 + z‖ ^ 2 = Complex.normSq (2 + z) := (Complex.normSq_eq_norm_sq _).symm
  have hn2 : ‖2 - z‖ ^ 2 = Complex.normSq (2 - z) := (Complex.normSq_eq_norm_sq _).symm
  rw [hn1, hn2]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
  linarith

/-! ### Canonical ODE Jet, Multi-Step Implicit Recursion, and Inner Picard Iteration -/

/-- Canonical recursive total-derivative jet of an ODE $y' = f(t, y)$:
`sioODEJet f 0 t w = w`, and
`sioODEJet f (k + 1) t w = ∂_t(sioODEJet f k)(t, w) + ∂_y(sioODEJet f k)(t, w) * f t w`. -/
noncomputable def sioODEJet (f : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ w ↦ w
  | k + 1 => fun t w ↦
      deriv (fun τ ↦ sioODEJet f k τ w) t +
        deriv (fun η ↦ sioODEJet f k t η) w * f t w

/-- Evaluation of `sioODEJet` at `0`. -/
@[simp, grind =]
lemma sioODEJet_zero (f : ℝ → ℝ → ℝ) (t w : ℝ) : sioODEJet f 0 t w = w := rfl

/-- Evaluation of `sioODEJet` at `k + 1`. -/
@[simp, grind =]
lemma sioODEJet_succ (f : ℝ → ℝ → ℝ) (k : ℕ) (t w : ℝ) :
    sioODEJet f (k + 1) t w =
      deriv (fun τ ↦ sioODEJet f k τ w) t +
        deriv (fun η ↦ sioODEJet f k t η) w * f t w := rfl

/-- At `k = 1`, the canonical ODE jet reduces to `f t w`. -/
@[grind =]
lemma sioODEJet_one (f : ℝ → ℝ → ℝ) (t w : ℝ) : sioODEJet f 1 t w = f t w := by
  simp [sioODEJet_succ, deriv_const', deriv_id'']

/-- Regularity preservation for `sioODEJet`: if `f` is `C^n` at `p = (t₀, y₀)` and `k ≤ n`,
then `sioODEJet f k` is `C^(n - k)` at `p`. -/
theorem contDiffAt_sioODEJet {f : ℝ → ℝ → ℝ} {n k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) p) :
    ContDiffAt ℝ (n - k : ℕ) (Function.uncurry (sioODEJet f k)) p := by
  induction k generalizing p with
  | zero =>
    have h0 : Function.uncurry (sioODEJet f 0) = Prod.snd := rfl
    rw [h0]
    exact contDiffAt_snd
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hprev_nhds : ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ (n - k : ℕ) (Function.uncurry (sioODEJet f k)) q := by
      obtain ⟨s, hs_mem, hs_diff⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
      rw [eventually_nhds_iff]
      refine ⟨interior s, fun q hq ↦ ih hk_le ?_, isOpen_interior,
        mem_interior_iff_mem_nhds.mpr hs_mem⟩
      exact hs_diff.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hq) interior_subset)
    have hprev_p : ContDiffAt ℝ (n - k : ℕ) (Function.uncurry (sioODEJet f k)) p := ih hk_le hf
    have hnk_ge : 1 ≤ n - k := by omega
    have hderiv_eq : Function.uncurry (sioODEJet f (k + 1)) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry (sioODEJet f k)) q (1, 0) +
            fderiv ℝ (Function.uncurry (sioODEJet f k)) q (0, 1) * Function.uncurry f q := by
      filter_upwards [hprev_nhds] with q hq
      have hfd : HasFDerivAt (Function.uncurry (sioODEJet f k))
          (fderiv ℝ (Function.uncurry (sioODEJet f k)) q) q :=
        (hq.differentiableAt (by positivity)).hasFDerivAt
      have hdt : HasDerivAt (fun τ : ℝ ↦ sioODEJet f k τ q.2)
          (fderiv ℝ (Function.uncurry (sioODEJet f k)) q (1, 0)) q.1 := by
        have hline : HasDerivAt (fun τ : ℝ ↦ (τ, q.2)) (1, 0) q.1 :=
          (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        exact hfd.comp_hasDerivAt q.1 hline
      have hdw : HasDerivAt (fun η : ℝ ↦ sioODEJet f k q.1 η)
          (fderiv ℝ (Function.uncurry (sioODEJet f k)) q (0, 1)) q.2 := by
        have hline : HasDerivAt (fun η : ℝ ↦ (q.1, η)) (0, 1) q.2 :=
          (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
        exact hfd.comp_hasDerivAt q.2 hline
      simp only [Function.uncurry, sioODEJet_succ, hdt.deriv, hdw.deriv]
    have hm1 : ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - k : ℕ) : WithTop ℕ∞) := by
      have hsub : n - (k + 1) + 1 = n - k := by omega
      exact_mod_cast hsub.le
    have hfd_cd : ContDiffAt ℝ (n - (k + 1) : ℕ)
        (fderiv ℝ (Function.uncurry (sioODEJet f k))) p :=
      hprev_p.fderiv_right hm1
    have hf_cd : ContDiffAt ℝ (n - (k + 1) : ℕ) (Function.uncurry f) p :=
      hf.of_le (by exact_mod_cast (by omega : n - (k + 1) ≤ n))
    have hrhs_cd : ContDiffAt ℝ (n - (k + 1) : ℕ)
        (fun q : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry (sioODEJet f k)) q (1, 0) +
            fderiv ℝ (Function.uncurry (sioODEJet f k)) q (0, 1) * Function.uncurry f q) p :=
      (hfd_cd.clm_apply contDiffAt_const).add
        ((hfd_cd.clm_apply contDiffAt_const).mul hf_cd)
    exact hrhs_cd.congr_of_eventuallyEq hderiv_eq

private lemma sioODEJet_eventually_eq_iteratedDeriv {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m k : ℕ}
    (hk : k ≤ m) {t₀ : ℝ} (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hf_diff : ContDiffAt ℝ m (Function.uncurry f) (t₀, y t₀)) :
    ∀ᶠ t in 𝓝 t₀, sioODEJet f k t (y t) = iteratedDeriv k y t := by
  induction k with
  | zero =>
    exact Eventually.of_forall fun t ↦ by simp
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    have hprev := ih hk_le
    have hy_cont : ContinuousAt y t₀ := hy_sol.self_of_nhds.continuousAt
    have hpair_tend : Tendsto (fun t ↦ (t, y t)) (𝓝 t₀) (𝓝 (t₀, y t₀)) :=
      continuousAt_id.prodMk hy_cont
    have hm1 : 1 ≤ m - k := by omega
    have hcd_k : ∀ᶠ q in 𝓝 (t₀, y t₀),
        ContDiffAt ℝ 1 (Function.uncurry (sioODEJet f k)) q := by
      obtain ⟨s, hs_mem, hs_diff⟩ :=
        ((contDiffAt_sioODEJet hk_le hf_diff).of_le
          (by exact_mod_cast hm1 : (1 : WithTop ℕ∞) ≤ _)).contDiffOn
          (m := 1) le_rfl (by simp)
      rw [eventually_nhds_iff]
      refine ⟨interior s, fun q hq ↦ ?_, isOpen_interior, mem_interior_iff_mem_nhds.mpr hs_mem⟩
      exact hs_diff.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hq) interior_subset)
    have hcd_y : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ 1 (Function.uncurry (sioODEJet f k)) (t, y t) :=
      hpair_tend.eventually hcd_k
    obtain ⟨U, hU_spec, hU_open, hU_mem⟩ :=
      eventually_nhds_iff.mp (hprev.and (hy_sol.and hcd_y))
    rw [eventually_nhds_iff]
    refine ⟨U, fun t ht ↦ ?_, hU_open, hU_mem⟩
    have hlocal : ∀ᶠ τ in 𝓝 t,
        sioODEJet f k τ (y τ) = iteratedDeriv k y τ :=
      eventually_nhds_iff.mpr ⟨U, fun τ hτ ↦ (hU_spec τ hτ).1, hU_open, ht⟩
    have hspec := hU_spec t ht
    have hsol_t : HasDerivAt y (f t (y t)) t := hspec.2.1
    have hfd : HasFDerivAt (Function.uncurry (sioODEJet f k))
        (fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t)) (t, y t) :=
      (hspec.2.2.differentiableAt one_ne_zero).hasFDerivAt
    have hdt : HasDerivAt (fun τ : ℝ ↦ sioODEJet f k τ (y t))
        (fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t) (1, 0)) t := by
      have hline : HasDerivAt (fun τ : ℝ ↦ (τ, y t)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (y t))
      exact hfd.comp_hasDerivAt t hline
    have hdw : HasDerivAt (fun η : ℝ ↦ sioODEJet f k t η)
        (fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t) (0, 1)) (y t) := by
      have hline : HasDerivAt (fun η : ℝ ↦ (t, η)) (0, 1) (y t) :=
        (hasDerivAt_const (y t) t).prodMk (hasDerivAt_id (y t))
      exact hfd.comp_hasDerivAt (y t) hline
    have hcomp : HasDerivAt (fun τ : ℝ ↦ sioODEJet f k τ (y τ))
        (fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t) (1, f t (y t))) t := by
      have hline : HasDerivAt (fun τ : ℝ ↦ (τ, y τ)) (1, f t (y t)) t :=
        (hasDerivAt_id t).prodMk hsol_t
      exact hfd.comp_hasDerivAt t hline
    have hlin : fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t) (1, f t (y t)) =
        fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t) (1, 0) +
          fderiv ℝ (Function.uncurry (sioODEJet f k)) (t, y t) (0, 1) * f t (y t) := by
      have hvec : ((1 : ℝ), f t (y t)) = (1, 0) + f t (y t) • (0, 1) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul, mul_comm]
    rw [iteratedDeriv_succ, ← Filter.EventuallyEq.deriv_eq hlocal, hcomp.deriv, hlin,
      sioODEJet_succ, hdt.deriv, hdw.deriv]

/-- Along a local ODE solution $y' = f(t, y)$ with $f \in C^m$ at $(t_0, y(t_0))$, the canonical
recursive jet `sioODEJet f k t₀ (y t₀)` equals `iteratedDeriv k y t₀` for all `k ≤ m`. -/
theorem sioODEJet_eq_iteratedDeriv {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m k : ℕ} (hk : k ≤ m)
    {t₀ : ℝ} (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hf_diff : ContDiffAt ℝ m (Function.uncurry f) (t₀, y t₀)) :
    sioODEJet f k t₀ (y t₀) = iteratedDeriv k y t₀ :=
  (sioODEJet_eventually_eq_iteratedDeriv hk hy_sol hf_diff).self_of_nhds

/-- On the real linear test ODE $y' = \lambda y$, the canonical jet evaluates to
`sioODEJet (fun _ y ↦ lam * y) k t w = lam ^ k * w`. -/
@[simp]
theorem sioODEJet_linear (lam : ℝ) (k : ℕ) (t w : ℝ) :
    sioODEJet (fun _ y ↦ lam * y) k t w = lam ^ k * w := by
  induction k generalizing t w with
  | zero => simp
  | succ k ih =>
    have hdt : deriv (fun τ : ℝ ↦ sioODEJet (fun _ y ↦ lam * y) k τ w) t = 0 := by
      have hfn : (fun τ : ℝ ↦ sioODEJet (fun _ y ↦ lam * y) k τ w) = fun _ ↦ lam ^ k * w := by
        ext τ; exact ih τ w
      rw [hfn, deriv_const']
    have hdw : deriv (fun η : ℝ ↦ sioODEJet (fun _ y ↦ lam * y) k t η) w = lam ^ k := by
      have hfn : (fun η : ℝ ↦ sioODEJet (fun _ y ↦ lam * y) k t η) = fun η ↦ lam ^ k * η := by
        ext η; exact ih t η
      rw [hfn, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    rw [sioODEJet_succ, hdt, hdw, zero_add, pow_succ']
    ring

/-- Taylor polynomial of degree $m - 1$ centered at $t_i$ constructed from derivative jet values
`d : ℕ → ℝ`. -/
noncomputable def sioJetTaylorPoly (d : ℕ → ℝ) (m : ℕ) (tᵢ t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ * (t - tᵢ) ^ k) * d k

/-- Definitional unfolding of `sioJetTaylorPoly`. -/
lemma sioJetTaylorPoly_def (d : ℕ → ℝ) (m : ℕ) (tᵢ : ℝ) :
    sioJetTaylorPoly d m tᵢ =
      fun t ↦ ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ * (t - tᵢ) ^ k) * d k := rfl

/-- Evaluation formula for `sioJetTaylorPoly`. -/
@[simp, grind =]
lemma sioJetTaylorPoly_apply (d : ℕ → ℝ) (m : ℕ) (tᵢ t : ℝ) :
    sioJetTaylorPoly d m tᵢ t =
      ∑ k ∈ Finset.range m, ((k ! : ℝ)⁻¹ * (t - tᵢ) ^ k) * d k := rfl

private lemma sioJetTaylorPoly_self {d : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (tᵢ : ℝ) :
    sioJetTaylorPoly d m tᵢ tᵢ = d 0 := by
  rw [sioJetTaylorPoly_apply, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one]
  have hrest : ∑ k ∈ (Finset.range m).erase 0,
      ((k ! : ℝ)⁻¹ * (tᵢ - tᵢ) ^ k) * d k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    rw [sub_self, zero_pow hk0, mul_zero, zero_mul]
  linarith

private lemma iteratedDeriv_sub_pow_self {j k : ℕ} (tᵢ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (t - tᵢ) ^ j) tᵢ = if k = j then (j ! : ℝ) else 0 := by
  have hgen : ∀ r ≤ j, ∀ t : ℝ,
      iteratedDeriv r (fun u : ℝ ↦ (u - tᵢ) ^ j) t =
        (Nat.descFactorial j r : ℝ) * (t - tᵢ) ^ (j - r) := by
    intro r hr t
    induction r generalizing t with
    | zero => simp
    | succ r ih =>
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv r (fun u : ℝ ↦ (u - tᵢ) ^ j) =
          fun u : ℝ ↦ (Nat.descFactorial j r : ℝ) * (u - tᵢ) ^ (j - r) :=
        funext (ih (Nat.le_of_succ_le hr))
      rw [hfn]
      have hhas : HasDerivAt (fun u : ℝ ↦ (Nat.descFactorial j r : ℝ) * (u - tᵢ) ^ (j - r))
          ((Nat.descFactorial j r : ℝ) * (((j - r : ℕ) : ℝ) * (t - tᵢ) ^ (j - r - 1))) t := by
        simpa [mul_one] using (((hasDerivAt_id t).sub_const tᵢ).pow (j - r)).const_mul
          (Nat.descFactorial j r : ℝ)
      rw [hhas.deriv, Nat.descFactorial_succ j r, show j - (r + 1) = j - r - 1 by omega]
      push_cast
      ring
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, hgen k le_rfl tᵢ, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
  · simp only [hkj, ↓reduceIte]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [hgen k hlt.le tᵢ, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
    · have hzero : ∀ r : ℕ, j < r → iteratedDeriv r (fun u : ℝ ↦ (u - tᵢ) ^ j) = 0 := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ihr =>
          by_cases hrj : r = j
          · subst hrj
            ext u
            rw [iteratedDeriv_succ]
            have hfn : iteratedDeriv r (fun u : ℝ ↦ (u - tᵢ) ^ r) = fun _ : ℝ ↦ (r ! : ℝ) := by
              ext v
              rw [hgen r le_rfl v, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
            rw [hfn, deriv_const']
            rfl
          · ext u
            rw [iteratedDeriv_succ, ihr (by omega)]
            simp
      rw [hzero k hgt]
      rfl

private lemma iteratedDeriv_sioJetTaylorPoly_self {d : ℕ → ℝ} {m k : ℕ} (hk : k < m) (tᵢ : ℝ) :
    iteratedDeriv k (sioJetTaylorPoly d m tᵢ) tᵢ = d k := by
  have hfn : sioJetTaylorPoly d m tᵢ =
      ∑ j ∈ Finset.range m, fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * d j) * (t - tᵢ) ^ j := by
    ext t
    simp only [sioJetTaylorPoly_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfn]
  have hcd : ∀ j ∈ Finset.range m,
      ContDiffAt ℝ k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * d j) * (t - tᵢ) ^ j) tᵢ :=
    fun j _ ↦ (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).contDiffAt
  rw [iteratedDeriv_sum hcd]
  have hterm : ∀ j ∈ Finset.range m,
      iteratedDeriv k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * d j) * (t - tᵢ) ^ j) tᵢ =
        if j = k then d k else 0 := by
    intro j _
    have hcdj : ContDiffAt ℝ k (fun t : ℝ ↦ (t - tᵢ) ^ j) tᵢ :=
      ((contDiff_id.sub contDiff_const).pow j).contDiffAt
    rw [iteratedDeriv_const_mul _ hcdj, iteratedDeriv_sub_pow_self tᵢ]
    by_cases hjk : j = k
    · subst hjk
      have hfac : (j ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      simp only [↓reduceIte]
      field_simp [hfac]
    · simp only [hjk, ↓reduceIte, Ne.symm hjk, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk]

private lemma sioTaylorPoly_sioJetTaylorPoly {d : ℕ → ℝ} {m : ℕ} (tᵢ : ℝ) :
    sioTaylorPoly (sioJetTaylorPoly d m tᵢ) m tᵢ = sioJetTaylorPoly d m tᵢ := by
  ext t
  rw [sioTaylorPoly_apply, sioJetTaylorPoly_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDeriv_sioJetTaylorPoly_self (Finset.mem_range.mp hk) tᵢ]

/-- Spline $S_m(t_i, t, w)$ built from a local derivative jet `d : ℕ → ℝ` at $t_i$ with
$S_m(t_i, t_i + h, w) = w$ for $h \neq 0$. -/
noncomputable def sioSplineFromCoeffs (d : ℕ → ℝ) (m : ℕ) (tᵢ h w t : ℝ) : ℝ :=
  sioJetTaylorPoly d m tᵢ t +
    ((w - sioJetTaylorPoly d m tᵢ (tᵢ + h)) / h ^ m) * (t - tᵢ) ^ m

/-- Definitional unfolding of `sioSplineFromCoeffs`. -/
lemma sioSplineFromCoeffs_def (d : ℕ → ℝ) (m : ℕ) (tᵢ h w : ℝ) :
    sioSplineFromCoeffs d m tᵢ h w =
      fun t ↦ sioJetTaylorPoly d m tᵢ t +
        ((w - sioJetTaylorPoly d m tᵢ (tᵢ + h)) / h ^ m) * (t - tᵢ) ^ m := rfl

/-- Evaluation formula for `sioSplineFromCoeffs`. -/
@[simp, grind =]
lemma sioSplineFromCoeffs_apply (d : ℕ → ℝ) (m : ℕ) (tᵢ h w t : ℝ) :
    sioSplineFromCoeffs d m tᵢ h w t =
      sioJetTaylorPoly d m tᵢ t +
        ((w - sioJetTaylorPoly d m tᵢ (tᵢ + h)) / h ^ m) * (t - tᵢ) ^ m := rfl

/-- When the jet equals `fun k ↦ iteratedDeriv k y t₀`, `sioSplineFromCoeffs` coincides with
`sioSpline`. -/
theorem sioSplineFromCoeffs_eq_sioSpline (y : ℝ → ℝ) (m : ℕ) (t₀ h w t : ℝ) :
    sioSplineFromCoeffs (fun k ↦ iteratedDeriv k y t₀) m t₀ h w t =
      sioSpline y m t₀ h w t := rfl

/-- One-step SIO operator $G_h(t_i, w) = w_i + \int_{t_i}^{t_i + h} f(t, S_m(t_i, t, w))\,dt$
at node $(t_i, w_i)$ using the canonical ODE total-derivative jet `sioODEJet f · tᵢ wᵢ`. -/
noncomputable def sioStepOperator (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ w : ℝ) : ℝ :=
  wᵢ + ∫ t in tᵢ..(tᵢ + h),
    f t (sioSplineFromCoeffs (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ h w t)

/-- Definitional unfolding of `sioStepOperator`. -/
lemma sioStepOperator_def (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ : ℝ) :
    sioStepOperator f m tᵢ h wᵢ =
      fun w ↦ wᵢ + ∫ t in tᵢ..(tᵢ + h),
        f t (sioSplineFromCoeffs (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ h w t) := rfl

/-- Evaluation formula for `sioStepOperator`. -/
@[simp, grind =]
lemma sioStepOperator_apply (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ w : ℝ) :
    sioStepOperator f m tᵢ h wᵢ w =
      wᵢ + ∫ t in tᵢ..(tᵢ + h),
        f t (sioSplineFromCoeffs (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ h w t) := rfl

/-- Along a local ODE solution $y' = f(t, y)$ with $f \in C^m$ at $(t_0, y(t_0))$,
`sioStepOperator` agrees identically with `sioOperator`. -/
theorem sioStepOperator_eq_sioOperator {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {m : ℕ} {t₀ : ℝ}
    (hy_sol : ∀ᶠ t in 𝓝 t₀, HasDerivAt y (f t (y t)) t)
    (hf_diff : ContDiffAt ℝ m (Function.uncurry f) (t₀, y t₀)) (h w : ℝ) :
    sioStepOperator f m t₀ h (y t₀) w = sioOperator f y m t₀ h w := by
  simp only [sioStepOperator_apply, sioOperator_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  simp only [sioSplineFromCoeffs_apply, sioSpline_apply, sioCoeff_def]
  have htay : sioJetTaylorPoly (fun k ↦ sioODEJet f k t₀ (y t₀)) m t₀ =
      sioTaylorPoly y m t₀ := by
    ext τ
    simp only [sioJetTaylorPoly_apply, sioTaylorPoly_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [sioODEJet_eq_iteratedDeriv (Finset.mem_range.mp hk).le hy_sol hf_diff]
  rw [htay]

/-- For $m \ge 1$, `sioStepOperator` equals `sioOperator` applied to the local jet Taylor
polynomial $P(t) = \mathrm{sioJetTaylorPoly}\,(\mathrm{sioODEJet}\,f\,\cdot\,t_i\,w_i)\,m\,t_i$. -/
theorem sioStepOperator_eq_sioOperator_poly (f : ℝ → ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (tᵢ h wᵢ w : ℝ) :
    sioStepOperator f m tᵢ h wᵢ w =
      sioOperator f (sioJetTaylorPoly (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ) m tᵢ h w := by
  have hP0 : sioJetTaylorPoly (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ tᵢ = wᵢ :=
    sioJetTaylorPoly_self hm tᵢ
  rw [sioStepOperator_apply, sioOperator_apply, hP0]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  simp only [sioSplineFromCoeffs_apply, sioSpline_apply, sioCoeff_def,
    sioTaylorPoly_sioJetTaylorPoly]

/-- On the real linear ODE $y' = \lambda y$, the complex cast of `sioStepOperator` coincides
with `sioComplexLinearOperator`. -/
theorem sioStepOperator_linear_eq (lam : ℝ) (m : ℕ) (tᵢ h wᵢ w : ℝ) :
    (sioStepOperator (fun _ y ↦ lam * y) m tᵢ h wᵢ w : ℂ) =
      sioComplexLinearOperator (lam : ℂ) m tᵢ h (wᵢ : ℂ) (w : ℂ) := by
  simp only [sioStepOperator_apply, sioComplexLinearOperator_apply]
  push_cast
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have htay : ∀ τ : ℝ,
      ((sioJetTaylorPoly (fun k ↦ sioODEJet (fun _ y ↦ lam * y) k tᵢ wᵢ) m tᵢ τ : ℝ) : ℂ) =
        sioComplexTaylorPoly (lam : ℂ) m tᵢ (wᵢ : ℂ) τ := by
    intro τ
    simp only [sioJetTaylorPoly_apply, sioComplexTaylorPoly_apply, sioODEJet_linear]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [sioSplineFromCoeffs_apply, sioComplexLinearSpline_apply]
  push_cast
  rw [htay t, htay (tᵢ + h)]

/-- Multi-step implicit SIO recursion: $w_0 = y_0$ and at each step $i < N$,
$w_{i+1}$ is a fixed point of $w \mapsto \mathrm{sioStepOperator}\ f\ m\ (t_0 + i h)\ h\ w_i\ w$. -/
def IsSIOImplicitOrbit (f : ℝ → ℝ → ℝ) (m : ℕ) (t₀ y₀ h : ℝ) (N : ℕ) (w : ℕ → ℝ) : Prop :=
  w 0 = y₀ ∧ ∀ i < N, sioStepOperator f m (t₀ + i * h) h (w i) (w (i + 1)) = w (i + 1)

/-- Definitional unfolding of `IsSIOImplicitOrbit`. -/
lemma isSIOImplicitOrbit_def (f : ℝ → ℝ → ℝ) (m : ℕ) (t₀ y₀ h : ℝ) (N : ℕ) (w : ℕ → ℝ) :
    IsSIOImplicitOrbit f m t₀ y₀ h N w =
      (w 0 = y₀ ∧ ∀ i < N,
        sioStepOperator f m (t₀ + i * h) h (w i) (w (i + 1)) = w (i + 1)) := rfl

/-- Characterization of `IsSIOImplicitOrbit`. -/
@[simp, grind =]
lemma isSIOImplicitOrbit_iff {f : ℝ → ℝ → ℝ} {m : ℕ} {t₀ y₀ h : ℝ} {N : ℕ} {w : ℕ → ℝ} :
    IsSIOImplicitOrbit f m t₀ y₀ h N w ↔
      w 0 = y₀ ∧ ∀ i < N,
        sioStepOperator f m (t₀ + i * h) h (w i) (w (i + 1)) = w (i + 1) := Iff.rfl

/-- For the real linear ODE $y' = \lambda y$ with $h \neq 0$ and $(m + 1) - \lambda h \neq 0$,
the real linear iterate sequence `i ↦ (sioLinearFixedIterate (lam : ℂ) m (y₀ : ℂ) h i).re`
forms a genuine `IsSIOImplicitOrbit` for every horizon `N`. -/
theorem isSIOImplicitOrbit_linear_re (lam : ℝ) (m : ℕ) (t₀ y₀ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hdenom : (m : ℝ) + 1 - lam * h ≠ 0) (N : ℕ) :
    IsSIOImplicitOrbit (fun _ y ↦ lam * y) m t₀ y₀ h N
      (fun i ↦ (sioLinearFixedIterate (lam : ℂ) m (y₀ : ℂ) h i).re) := by
  have hamp_real : ∃ r : ℝ, sioAmplification m ((lam : ℂ) * (h : ℂ)) = (r : ℂ) := by
    refine ⟨((m : ℝ) + 1 + ∑ k ∈ Finset.range m,
        ((m - k : ℕ) : ℝ) * (lam * h) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) /
      ((m : ℝ) + 1 - lam * h), ?_⟩
    simp only [sioAmplification_apply, sioStabilityNum_apply]
    push_cast
    rfl
  obtain ⟨r, hr⟩ := hamp_real
  have hre_cast : ∀ i : ℕ,
      ((sioLinearFixedIterate (lam : ℂ) m (y₀ : ℂ) h i).re : ℂ) =
        sioLinearFixedIterate (lam : ℂ) m (y₀ : ℂ) h i := by
    intro i
    simp only [sioLinearFixedIterate_def, hr]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdenomC : (m : ℂ) + 1 - (lam : ℂ) * (h : ℂ) ≠ 0 := by
    intro hc
    apply hdenom
    have hre := congrArg Complex.re hc
    simpa using hre
  refine ⟨by simp, fun i _ ↦ ?_⟩
  apply Complex.ofReal_injective
  rw [sioStepOperator_linear_eq, hre_cast i, hre_cast (i + 1)]
  exact sioLinearFixedIterate_succ_isFixedPoint (lam : ℂ) m (t₀ + i * h) (y₀ : ℂ) hh hdenomC i

/-- Inner fixed-point iteration at node $t_i$ starting from $w_{i+1}^{[0]} = w_i$:
$w_{i+1}^{[\ell]} = w_i + \int_{t_i}^{t_i + h} f(t, S_m(t_i, t, w_{i+1}^{[\ell - 1]}))\,dt$. -/
noncomputable def sioInnerIter (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ : ℝ) : ℕ → ℝ
  | 0 => wᵢ
  | ell + 1 => sioStepOperator f m tᵢ h wᵢ (sioInnerIter f m tᵢ h wᵢ ell)

/-- Evaluation of `sioInnerIter` at `0`. -/
@[simp, grind =]
lemma sioInnerIter_zero (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ : ℝ) :
    sioInnerIter f m tᵢ h wᵢ 0 = wᵢ := rfl

/-- Evaluation of `sioInnerIter` at `ell + 1`. -/
@[simp, grind =]
lemma sioInnerIter_succ (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ : ℝ) (ell : ℕ) :
    sioInnerIter f m tᵢ h wᵢ (ell + 1) =
      sioStepOperator f m tᵢ h wᵢ (sioInnerIter f m tᵢ h wᵢ ell) := rfl

/-- `sioInnerIter` equals `Nat.iterate` of `sioStepOperator`. -/
theorem sioInnerIter_eq_iterate (f : ℝ → ℝ → ℝ) (m : ℕ) (tᵢ h wᵢ : ℝ) (ell : ℕ) :
    sioInnerIter f m tᵢ h wᵢ ell = (sioStepOperator f m tᵢ h wᵢ)^[ell] wᵢ := by
  induction ell with
  | zero => rfl
  | succ ell ih => rw [sioInnerIter_succ, ih, Function.iterate_succ_apply']

/-- Outer recursive rollout using $M$ inner fixed-point iterations at each discretization node
$t_i = t_0 + i h$. -/
noncomputable def sioPicardRollout (f : ℝ → ℝ → ℝ) (m M : ℕ) (t₀ y₀ h : ℝ) : ℕ → ℝ
  | 0 => y₀
  | i + 1 => sioInnerIter f m (t₀ + i * h) h (sioPicardRollout f m M t₀ y₀ h i) M

/-- Evaluation of `sioPicardRollout` at `0`. -/
@[simp, grind =]
lemma sioPicardRollout_zero (f : ℝ → ℝ → ℝ) (m M : ℕ) (t₀ y₀ h : ℝ) :
    sioPicardRollout f m M t₀ y₀ h 0 = y₀ := rfl

/-- Evaluation of `sioPicardRollout` at `i + 1`. -/
@[simp, grind =]
lemma sioPicardRollout_succ (f : ℝ → ℝ → ℝ) (m M : ℕ) (t₀ y₀ h : ℝ) (i : ℕ) :
    sioPicardRollout f m M t₀ y₀ h (i + 1) =
      sioInnerIter f m (t₀ + i * h) h (sioPicardRollout f m M t₀ y₀ h i) M := rfl

/-- Existence and uniqueness of the one-step fixed point of `sioStepOperator` on
$[w_i - b/3, w_i + b/3]$ under the rectangle contraction hypotheses at $(t_i, w_i)$. -/
theorem existsUnique_fixedPoint_sioStepOperator {f : ℝ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {tᵢ wᵢ a b M h α : ℝ} {K : NNReal} (hb : 0 < b) (ha : |h| ≤ a)
    (hαh : |α| < |h|) (hαM : M * |α| < b / 3) (hαK : (K : ℝ) * |α| < (m : ℝ) + 1)
    (htaylor : ∀ t, |t - tᵢ| ≤ |h| →
      |sioJetTaylorPoly (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ t - wᵢ| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle tᵢ wᵢ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle tᵢ wᵢ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - tᵢ| ≤ a → LipschitzOnWith K (f t) (Icc (wᵢ - b) (wᵢ + b))) :
    ∃! w, w ∈ Icc (wᵢ - b / 3) (wᵢ + b / 3) ∧ sioStepOperator f m tᵢ α wᵢ w = w := by
  let P : ℝ → ℝ := sioJetTaylorPoly (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ
  have hP0 : P tᵢ = wᵢ := sioJetTaylorPoly_self hm tᵢ
  have htay' : ∀ t, |t - tᵢ| ≤ |h| → |sioTaylorPoly P m tᵢ t - wᵢ| < b / 3 := by
    intro t ht
    rw [show sioTaylorPoly P m tᵢ t = P t from congrFun (sioTaylorPoly_sioJetTaylorPoly tᵢ) t]
    exact htaylor t ht
  have hop : ∀ w, sioStepOperator f m tᵢ α wᵢ w = sioOperator f P m tᵢ α w :=
    fun w ↦ sioStepOperator_eq_sioOperator_poly f hm tᵢ α wᵢ w
  simpa only [hop] using existsUnique_fixedPoint_sioOperator hb hP0 ha hαh hαM hαK htay'
    hf_cont hf_bound hf_lip

/-- Geometric convergence of the inner Picard iterates `sioInnerIter` to the step fixed point
`wStar` at rate $(K |\alpha| / (m + 1))^\ell$. -/
theorem norm_sioInnerIter_sub_fixedPoint_le {f : ℝ → ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {tᵢ wᵢ a b M h α : ℝ} {K : NNReal} (hb : 0 < b) (ha : |h| ≤ a)
    (hαh : |α| < |h|) (hαM : M * |α| < b / 3)
    (htaylor : ∀ t, |t - tᵢ| ≤ |h| →
      |sioJetTaylorPoly (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ t - wᵢ| < b / 3)
    (hf_cont : ContinuousOn (Function.uncurry f) (ivpRectangle tᵢ wᵢ a b))
    (hf_bound : ∀ t y, (t, y) ∈ ivpRectangle tᵢ wᵢ a b → |f t y| ≤ M)
    (hf_lip : ∀ t, |t - tᵢ| ≤ a → LipschitzOnWith K (f t) (Icc (wᵢ - b) (wᵢ + b)))
    {wStar : ℝ} (hwStar : wStar ∈ Icc (wᵢ - b / 3) (wᵢ + b / 3))
    (hfp : sioStepOperator f m tᵢ α wᵢ wStar = wStar) (ell : ℕ) :
    |sioInnerIter f m tᵢ α wᵢ ell - wStar| ≤
      ((K : ℝ) * |α| / ((m : ℝ) + 1)) ^ ell * |wᵢ - wStar| := by
  let P : ℝ → ℝ := sioJetTaylorPoly (fun k ↦ sioODEJet f k tᵢ wᵢ) m tᵢ
  have hP0 : P tᵢ = wᵢ := sioJetTaylorPoly_self hm tᵢ
  have htay' : ∀ t, |t - tᵢ| ≤ |h| → |sioTaylorPoly P m tᵢ t - wᵢ| < b / 3 := by
    intro t ht
    rw [show sioTaylorPoly P m tᵢ t = P t from congrFun (sioTaylorPoly_sioJetTaylorPoly tᵢ) t]
    exact htaylor t ht
  have hop_fun : sioStepOperator f m tᵢ α wᵢ = sioOperator f P m tᵢ α :=
    funext fun w ↦ sioStepOperator_eq_sioOperator_poly f hm tᵢ α wᵢ w
  have hwᵢ_mem : wᵢ ∈ Icc (wᵢ - b / 3) (wᵢ + b / 3) := by constructor <;> linarith
  rw [sioInnerIter_eq_iterate, hop_fun]
  rw [hop_fun] at hfp
  exact norm_iterate_sioOperator_sub_fixedPoint_le hb hP0 ha hαh hαM htay' hf_cont hf_bound
    hf_lip hwᵢ_mem hwStar hfp ell

end Papers.arxiv_2409_20369
