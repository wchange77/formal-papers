module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, Ziming Liu, Jeff Gore, "FOCUS:
   First Order Concentrated Updating Scheme", arXiv:2501.12243 (v1),
   https://arxiv.org/abs/2501.12243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12243.ProjectedOptimizer

import Mathlib.Tactic.Positivity

/-!
# Online Convex Optimization Convergence Analysis and Regret Bounds for FOCUS

Formalization under standard Lean axioms of Section 4 (Theorem 4.2, `FOCUS.tex:308–316`) and
Appendix C (Theorem C.3, `FOCUS.tex:615–693`) of Yizhou Liu, Ziming Liu, and Jeff Gore,
*FOCUS: First Order Concentrated Updating Scheme* (`arXiv:2501.12243v1`, `FOCUS.tex`),
establishing:

1. The conditional `O(√T)` static regret bounds for unprojected, box-projected, and general
   compact-convex weighted-projected FOCUS when the diagonal preconditioning weights
   `focusPrecondWeight` are nondecreasing in `t` (`focus_regret_bound_of_monotone_weights`,
   `projectedFocus_regret_bound_of_monotone_weights`,
   `convexProjectedFocus_regret_bound_of_monotone_weights`,
   `convexProjectedFocus_regret_bound_of_monotone_weights_of_isClosed`).
2. The positive-variation static regret bounds (`focus_regret_bound_variation`,
   `projectedFocus_regret_bound_variation`, `convexProjectedFocus_regret_bound_variation`).
3. The unconditional repaired static regret bounds (`focus_regret_bound_unconditional`,
   `projectedFocus_regret_bound_unconditional`, `convexProjectedFocus_regret_bound_unconditional`)
   replacing `√T` in the first term by `∑ t ∈ Finset.Icc 2 T, √t ≤ (T - 1) √T`.
4. The unconditional `O(T)` linear static regret bound (`focus_regret_bound_linear`).

## Main declarations

- `Papers.arxiv_2501_12243.focus_regret_bound_of_monotone_weights`
- `Papers.arxiv_2501_12243.projectedFocus_regret_bound_of_monotone_weights`
- `Papers.arxiv_2501_12243.convexProjectedFocus_regret_bound_of_monotone_weights`
- `Papers.arxiv_2501_12243.convexProjectedFocus_regret_bound_of_monotone_weights_of_isClosed`
- `Papers.arxiv_2501_12243.focus_regret_bound_variation`
- `Papers.arxiv_2501_12243.projectedFocus_regret_bound_variation`
- `Papers.arxiv_2501_12243.convexProjectedFocus_regret_bound_variation`
- `Papers.arxiv_2501_12243.focus_regret_bound_unconditional`
- `Papers.arxiv_2501_12243.projectedFocus_regret_bound_unconditional`
- `Papers.arxiv_2501_12243.convexProjectedFocus_regret_bound_unconditional`
- `Papers.arxiv_2501_12243.focus_regret_bound_linear`

## Source correspondence

Corresponds to `FOCUS.tex` (`arXiv:2501.12243v1`), Section 4
Theorem 4.2 (`FOCUS.tex:308–316`) and Appendix C Theorem C.3 (`FOCUS.tex:615–693`,
eqs. (11)–(21)).

## Formalization Notes

See `README.md#formalization-notes` and
`Papers/arxiv_2501_12243/ConvergenceCounterexample.lean` for the compiling counterexamples to
the unconditioned `O(√T)` bound when `focusPrecondWeight` is non-monotone.
-/

public section

namespace Papers.arxiv_2501_12243

open Optimization

section RegretBounds

private lemma step_coordinate_regret_le
    {η β1 γ θt θNext θStar mPrev mCur gCur θHat : ℝ}
    (hη : 0 < η) (hβ1 : β1 < 1)
    (hm : mCur = β1 * mPrev + (1 - β1) * gCur)
    (hstep : (θNext - θStar) ^ 2 ≤
      ((θt - η * (Real.sign mCur + γ * Real.sign (θt - θHat))) - θStar) ^ 2) :
    gCur * (θt - θStar) ≤
      (|mCur| / (2 * η * (1 - β1))) * ((θt - θStar) ^ 2 - (θNext - θStar) ^ 2) -
        (β1 / (1 - β1)) * mPrev * (θt - θStar) -
        (|mCur| * γ / (1 - β1)) * (θt - θStar) * Real.sign (θt - θHat) +
        (|mCur| * η / (2 * (1 - β1))) * (1 + |γ|) ^ 2 := by
  set u : ℝ := Real.sign mCur + γ * Real.sign (θt - θHat)
  have hu_sq : u ^ 2 ≤ (1 + |γ|) ^ 2 :=
    sign_add_mul_sign_sq_le (Real.sign mCur) (Real.sign (θt - θHat)) γ
      (abs_sign_le_one mCur) (abs_sign_le_one (θt - θHat))
  have hexp :
      ((θt - η * u) - θStar) ^ 2 =
        (θt - θStar) ^ 2 - 2 * η * (θt - θStar) * u + η ^ 2 * u ^ 2 := by ring
  have h2η : 2 * η * (θt - θStar) * u ≤
      (θt - θStar) ^ 2 - (θNext - θStar) ^ 2 + η ^ 2 * u ^ 2 := by linarith
  have hm_nonneg : 0 ≤ |mCur| := abs_nonneg mCur
  have hmul :
      |mCur| * (2 * η * (θt - θStar) * u) ≤
        |mCur| * ((θt - θStar) ^ 2 - (θNext - θStar) ^ 2 + η ^ 2 * u ^ 2) :=
    mul_le_mul_of_nonneg_left h2η hm_nonneg
  have hlhs :
      |mCur| * (2 * η * (θt - θStar) * u) =
        2 * η * (1 - β1) * (gCur * (θt - θStar)) +
          2 * η * β1 * mPrev * (θt - θStar) +
          2 * η * |mCur| * γ * (θt - θStar) * Real.sign (θt - θHat) := by
    have hpol : |mCur| * Real.sign mCur = mCur := abs_mul_sign_self mCur
    calc
      |mCur| * (2 * η * (θt - θStar) * (Real.sign mCur + γ * Real.sign (θt - θHat)))
        = 2 * η * (θt - θStar) * (|mCur| * Real.sign mCur) +
            2 * η * |mCur| * γ * (θt - θStar) * Real.sign (θt - θHat) := by ring
      _ = 2 * η * (θt - θStar) * (β1 * mPrev + (1 - β1) * gCur) +
            2 * η * |mCur| * γ * (θt - θStar) * Real.sign (θt - θHat) := by rw [hpol, hm]
      _ = 2 * η * (1 - β1) * (gCur * (θt - θStar)) +
            2 * η * β1 * mPrev * (θt - θStar) +
            2 * η * |mCur| * γ * (θt - θStar) * Real.sign (θt - θHat) := by ring
  have hrhs_u :
      |mCur| * ((θt - θStar) ^ 2 - (θNext - θStar) ^ 2 + η ^ 2 * u ^ 2) ≤
        |mCur| * ((θt - θStar) ^ 2 - (θNext - θStar) ^ 2) +
          |mCur| * η ^ 2 * (1 + |γ|) ^ 2 := by
    have hη2 : 0 ≤ |mCur| * η ^ 2 := mul_nonneg hm_nonneg (sq_nonneg η)
    have hterm : |mCur| * η ^ 2 * u ^ 2 ≤ |mCur| * η ^ 2 * (1 + |γ|) ^ 2 :=
      mul_le_mul_of_nonneg_left hu_sq hη2
    linarith
  have hden : 0 < 2 * η * (1 - β1) := mul_pos (mul_pos two_pos hη) (sub_pos.mpr hβ1)
  have h1β : 1 - β1 ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hdiv_lhs :
      (2 * η * (1 - β1) * (gCur * (θt - θStar))) / (2 * η * (1 - β1)) =
        gCur * (θt - θStar) := by
    field_simp [hη_ne, h1β]
  have hdiv_rhs :
      (|mCur| * ((θt - θStar) ^ 2 - (θNext - θStar) ^ 2) +
          |mCur| * η ^ 2 * (1 + |γ|) ^ 2 -
          2 * η * β1 * mPrev * (θt - θStar) -
          2 * η * |mCur| * γ * (θt - θStar) * Real.sign (θt - θHat)) /
        (2 * η * (1 - β1)) =
        (|mCur| / (2 * η * (1 - β1))) * ((θt - θStar) ^ 2 - (θNext - θStar) ^ 2) -
          (β1 / (1 - β1)) * mPrev * (θt - θStar) -
          (|mCur| * γ / (1 - β1)) * (θt - θStar) * Real.sign (θt - θHat) +
          (|mCur| * η / (2 * (1 - β1))) * (1 + |γ|) ^ 2 := by
    field_simp [hη_ne, h1β]
    ring
  rw [← hdiv_lhs, ← hdiv_rhs]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private noncomputable def focusRegretDecompTail (cfg : FocusParams) (d T : ℕ)
    (GInf DInf : ℝ) : ℝ :=
  (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta) +
    |cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
      (GInf * DInf / (1 - cfg.beta1)) +
    GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2

private lemma regret_decomposition_from_traj
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {m : ℕ → Fin d → ℝ}
    {θHat : ℕ → Fin d → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ} {GInf DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (L t) (θ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |gradient (L t) (θ t) i| ≤ GInf)
    (hm0 : ∀ i : Fin d, m 0 i = 0)
    (hmStep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      m t i = focusBeta1At cfg t * m (t - 1) i +
        (1 - focusBeta1At cfg t) * gradient (L t) (θ t) i)
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ m s i) t * (θ (t + 1) i - θStar i) ^ 2 ≤
        ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((θ t i - focusOcoStepSize cfg t *
            (Real.sign (m t i) + focusGammaAt cfg t * Real.sign (θ t i - θHat t i))) -
            θStar i) ^ 2)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |θ t i - θStar i| ≤ DInf) :
    staticRegret L θ θStar T ≤
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)) +
      focusRegretDecompTail cfg d T GInf DInf := by
  have hm_bound : ∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf := by
    intro t ht i
    induction t with
    | zero => simpa [hm0 i] using hG0
    | succ t ih =>
      have htT : t ≤ T := Nat.le_of_succ_le ht
      have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht⟩
      rw [hmStep (t + 1) hmem i, Nat.add_sub_cancel]
      have hβ0 : 0 ≤ focusBeta1At cfg (t + 1) :=
        focusBeta1At_nonneg hcfg.beta1_nonneg hcfg.lambdaBeta_nonneg (t + 1)
      have hβ1 : 0 ≤ 1 - focusBeta1At cfg (t + 1) :=
        sub_nonneg.mpr (focusBeta1At_lt_one hcfg (t + 1)).le
      have hih := ih htT
      have hg' := hg (t + 1) hmem i
      calc
        |focusBeta1At cfg (t + 1) * m t i +
            (1 - focusBeta1At cfg (t + 1)) * gradient (L (t + 1)) (θ (t + 1)) i|
          ≤ |focusBeta1At cfg (t + 1) * m t i| +
              |(1 - focusBeta1At cfg (t + 1)) * gradient (L (t + 1)) (θ (t + 1)) i| :=
              abs_add_le _ _
        _ = focusBeta1At cfg (t + 1) * |m t i| +
              (1 - focusBeta1At cfg (t + 1)) * |gradient (L (t + 1)) (θ (t + 1)) i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hβ1]
        _ ≤ focusBeta1At cfg (t + 1) * GInf + (1 - focusBeta1At cfg (t + 1)) * GInf := by gcongr
        _ = GInf := by ring
  have h1β_pos : 0 < 1 - cfg.beta1 := sub_pos.mpr hcfg.beta1_lt_one
  have h1βt_ge : ∀ t, 1 - cfg.beta1 ≤ 1 - focusBeta1At cfg t := fun t ↦
    sub_le_sub_left (focusBeta1At_le_beta1 hcfg.beta1_nonneg hcfg.lambdaBeta_nonneg
      hcfg.lambdaBeta_lt_one.le t) 1
  let θUnproj : ℕ → Fin d → ℝ := fun t i ↦
    θ t i - focusOcoStepSize cfg t *
      (Real.sign (m t i) + focusGammaAt cfg t * Real.sign (θ t i - θHat t i))
  have hcoord : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      gradient (L t) (θ t) i * (θ t i - θStar i) ≤
        focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((θ t i - θStar i) ^ 2 - (θUnproj t i - θStar i) ^ 2) -
          (focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i) -
          (|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
            (θ t i - θStar i) * Real.sign (θ t i - θHat t i) +
          (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
            (1 + |cfg.gamma|) ^ 2 := by
    intro t ht i
    have ht_ne : t ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ht).1
    have hη_pos : 0 < focusOcoStepSize cfg t := focusOcoStepSize_pos hcfg.lr_pos ht_ne
    have hβt_lt : focusBeta1At cfg t < 1 := focusBeta1At_lt_one hcfg t
    have hraw := step_coordinate_regret_le hη_pos hβt_lt (hmStep t ht i)
      (le_refl ((θUnproj t i - θStar i) ^ 2))
    have hγ_le : |focusGammaAt cfg t| ≤ |cfg.gamma| :=
      abs_focusGammaAt_le hcfg.lambdaGamma_nonneg hcfg.lambdaGamma_lt_one.le t
    have hsq_le : (1 + |focusGammaAt cfg t|) ^ 2 ≤ (1 + |cfg.gamma|) ^ 2 := by
      nlinarith [abs_nonneg (focusGammaAt cfg t), abs_nonneg cfg.gamma]
    have hcoeff_nonneg :
        0 ≤ |m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t)) := by
      have h1βt_pos : 0 < 1 - focusBeta1At cfg t := sub_pos.mpr hβt_lt
      exact div_nonneg (mul_nonneg (abs_nonneg _) hη_pos.le) (mul_nonneg two_pos.le h1βt_pos.le)
    have hlast :
        (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
            (1 + |focusGammaAt cfg t|) ^ 2 ≤
          (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
            (1 + |cfg.gamma|) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le hcoeff_nonneg
    rw [focusPrecondWeight_apply]
    linarith
  have hterm2 :
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i)) ≤
        (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta)) *
          (GInf * DInf / (1 - cfg.beta1)) := by
    have hpoint : ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T,
        -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i) ≤
          (cfg.beta1 * GInf * DInf / (1 - cfg.beta1)) * cfg.lambdaBeta ^ t := by
      intro i t ht
      have htT : t - 1 ≤ T := Nat.le_trans (Nat.sub_le t 1) (Finset.mem_Icc.mp ht).2
      have hβt_nonneg : 0 ≤ focusBeta1At cfg t :=
        focusBeta1At_nonneg hcfg.beta1_nonneg hcfg.lambdaBeta_nonneg t
      have h1βt_pos : 0 < 1 - focusBeta1At cfg t := sub_pos.mpr (focusBeta1At_lt_one hcfg t)
      have hneg_le :
          -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i) ≤
            (focusBeta1At cfg t / (1 - focusBeta1At cfg t)) *
              |m (t - 1) i| * |θ t i - θStar i| := by
        calc
          -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i)
            ≤ |-(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i *
                (θ t i - θStar i)| := le_abs_self _
          _ = (focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * |m (t - 1) i| *
                |θ t i - θStar i| := by
              rw [abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (div_nonneg hβt_nonneg h1βt_pos.le)]
      have hdiv_le :
          focusBeta1At cfg t / (1 - focusBeta1At cfg t) ≤
            focusBeta1At cfg t / (1 - cfg.beta1) :=
        div_le_div_of_nonneg_left hβt_nonneg h1β_pos (h1βt_ge t)
      have hm_le : |m (t - 1) i| ≤ GInf := hm_bound (t - 1) htT i
      have hd_le : |θ t i - θStar i| ≤ DInf := hdistInf t ht i
      have hfrac_nonneg : 0 ≤ focusBeta1At cfg t / (1 - cfg.beta1) :=
        div_nonneg hβt_nonneg h1β_pos.le
      have h1 : (focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * |m (t - 1) i| ≤
          (focusBeta1At cfg t / (1 - cfg.beta1)) * GInf :=
        mul_le_mul hdiv_le hm_le (abs_nonneg _) hfrac_nonneg
      have hprod :
          (focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * |m (t - 1) i| * |θ t i - θStar i| ≤
            (focusBeta1At cfg t / (1 - cfg.beta1)) * GInf * DInf :=
        mul_le_mul h1 hd_le (abs_nonneg _) (mul_nonneg hfrac_nonneg hG0)
      have hrew :
          (focusBeta1At cfg t / (1 - cfg.beta1)) * GInf * DInf =
            (cfg.beta1 * GInf * DInf / (1 - cfg.beta1)) * cfg.lambdaBeta ^ t := by
        rw [focusBeta1At_apply]
        ring
      exact hneg_le.trans (hprod.trans_eq hrew)
    have hcoeff_nonneg : 0 ≤ cfg.beta1 * GInf * DInf / (1 - cfg.beta1) :=
      div_nonneg (mul_nonneg (mul_nonneg hcfg.beta1_nonneg hG0) hDInf0) h1β_pos.le
    calc
      ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i)
        ≤ ∑ _i : Fin d, ∑ t ∈ Finset.Icc 1 T,
            (cfg.beta1 * GInf * DInf / (1 - cfg.beta1)) * cfg.lambdaBeta ^ t :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ hpoint i t ht
      _ = (d : ℝ) * ((cfg.beta1 * GInf * DInf / (1 - cfg.beta1)) *
            ∑ t ∈ Finset.Icc 1 T, cfg.lambdaBeta ^ t) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((cfg.beta1 * GInf * DInf / (1 - cfg.beta1)) *
            (cfg.lambdaBeta / (1 - cfg.lambdaBeta))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (sum_pow_Icc_le hcfg.lambdaBeta_nonneg hcfg.lambdaBeta_lt_one T) hcoeff_nonneg)
              (Nat.cast_nonneg d)
      _ = (cfg.beta1 * cfg.lambdaBeta * (d : ℝ) / (1 - cfg.lambdaBeta)) *
            (GInf * DInf / (1 - cfg.beta1)) := by ring
  have hterm3 :
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
          (θ t i - θStar i) * Real.sign (θ t i - θHat t i)) ≤
        (|cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
          (GInf * DInf / (1 - cfg.beta1)) := by
    have hpoint : ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T,
        -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
          (θ t i - θStar i) * Real.sign (θ t i - θHat t i) ≤
          (|cfg.gamma| * GInf * DInf / (1 - cfg.beta1)) * cfg.lambdaGamma ^ t := by
      intro i t ht
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have h1βt_pos : 0 < 1 - focusBeta1At cfg t := sub_pos.mpr (focusBeta1At_lt_one hcfg t)
      have hneg_le :
          -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
            (θ t i - θStar i) * Real.sign (θ t i - θHat t i) ≤
            (|m t i| * |focusGammaAt cfg t| / (1 - focusBeta1At cfg t)) *
              |θ t i - θStar i| * |Real.sign (θ t i - θHat t i)| := by
        calc
          -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
              (θ t i - θStar i) * Real.sign (θ t i - θHat t i)
            ≤ |-(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
                (θ t i - θStar i) * Real.sign (θ t i - θHat t i)| := le_abs_self _
          _ = (|m t i| * |focusGammaAt cfg t| / (1 - focusBeta1At cfg t)) *
                |θ t i - θStar i| * |Real.sign (θ t i - θHat t i)| := by
              rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_abs,
                abs_of_pos h1βt_pos]
      have hγpow_nonneg : 0 ≤ |cfg.gamma| * cfg.lambdaGamma ^ t :=
        mul_nonneg (abs_nonneg _) (pow_nonneg hcfg.lambdaGamma_nonneg t)
      have hnum_nonneg : 0 ≤ |m t i| * |focusGammaAt cfg t| :=
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hdiv_le :
          |m t i| * |focusGammaAt cfg t| / (1 - focusBeta1At cfg t) ≤
            GInf * (|cfg.gamma| * cfg.lambdaGamma ^ t) / (1 - cfg.beta1) := by
        have hnum :
            |m t i| * |focusGammaAt cfg t| ≤ GInf * (|cfg.gamma| * cfg.lambdaGamma ^ t) := by
          rw [focusGammaAt_apply, abs_mul, abs_pow, abs_of_nonneg hcfg.lambdaGamma_nonneg]
          exact mul_le_mul (hm_bound t htT i) le_rfl hγpow_nonneg hG0
        exact div_le_div₀ (mul_nonneg hG0 hγpow_nonneg) hnum h1β_pos (h1βt_ge t)
      have hdiv_nonneg : 0 ≤ GInf * (|cfg.gamma| * cfg.lambdaGamma ^ t) / (1 - cfg.beta1) :=
        div_nonneg (mul_nonneg hG0 hγpow_nonneg) h1β_pos.le
      have hprod1 :
          (|m t i| * |focusGammaAt cfg t| / (1 - focusBeta1At cfg t)) * |θ t i - θStar i| ≤
            (GInf * (|cfg.gamma| * cfg.lambdaGamma ^ t) / (1 - cfg.beta1)) * DInf :=
        mul_le_mul hdiv_le (hdistInf t ht i) (abs_nonneg _) hdiv_nonneg
      have hprod2 :
          (|m t i| * |focusGammaAt cfg t| / (1 - focusBeta1At cfg t)) *
              |θ t i - θStar i| * |Real.sign (θ t i - θHat t i)| ≤
            ((GInf * (|cfg.gamma| * cfg.lambdaGamma ^ t) / (1 - cfg.beta1)) * DInf) * 1 :=
        mul_le_mul hprod1 (abs_sign_le_one _) (abs_nonneg _) (mul_nonneg hdiv_nonneg hDInf0)
      have hrew :
          ((GInf * (|cfg.gamma| * cfg.lambdaGamma ^ t) / (1 - cfg.beta1)) * DInf) * 1 =
            (|cfg.gamma| * GInf * DInf / (1 - cfg.beta1)) * cfg.lambdaGamma ^ t := by ring
      exact hneg_le.trans (hprod2.trans_eq hrew)
    have hcoeff_nonneg : 0 ≤ |cfg.gamma| * GInf * DInf / (1 - cfg.beta1) :=
      div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hG0) hDInf0) h1β_pos.le
    calc
      ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
            (θ t i - θStar i) * Real.sign (θ t i - θHat t i)
        ≤ ∑ _i : Fin d, ∑ t ∈ Finset.Icc 1 T,
            (|cfg.gamma| * GInf * DInf / (1 - cfg.beta1)) * cfg.lambdaGamma ^ t :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ hpoint i t ht
      _ = (d : ℝ) * ((|cfg.gamma| * GInf * DInf / (1 - cfg.beta1)) *
            ∑ t ∈ Finset.Icc 1 T, cfg.lambdaGamma ^ t) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((|cfg.gamma| * GInf * DInf / (1 - cfg.beta1)) *
            (cfg.lambdaGamma / (1 - cfg.lambdaGamma))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (sum_pow_Icc_le hcfg.lambdaGamma_nonneg hcfg.lambdaGamma_lt_one T) hcoeff_nonneg)
              (Nat.cast_nonneg d)
      _ = (|cfg.gamma| * cfg.lambdaGamma * (d : ℝ) / (1 - cfg.lambdaGamma)) *
            (GInf * DInf / (1 - cfg.beta1)) := by ring
  have hterm4 :
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
          (1 + |cfg.gamma|) ^ 2) ≤
        GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2 := by
    have hpoint : ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T,
        (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
          (1 + |cfg.gamma|) ^ 2 ≤
          (GInf * cfg.lr * (1 + |cfg.gamma|) ^ 2 / (2 * (1 - cfg.beta1))) *
            (Real.sqrt t)⁻¹ := by
      intro i t ht
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hdiv :
          |m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t)) ≤
            GInf * (cfg.lr * (Real.sqrt t)⁻¹) / (2 * (1 - cfg.beta1)) := by
        have hsqrt_inv_nonneg : 0 ≤ cfg.lr * (Real.sqrt t)⁻¹ :=
          mul_nonneg hcfg.lr_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        have hnum : |m t i| * focusOcoStepSize cfg t ≤ GInf * (cfg.lr * (Real.sqrt t)⁻¹) := by
          rw [focusOcoStepSize_apply, div_eq_mul_inv]
          exact mul_le_mul (hm_bound t htT i) le_rfl hsqrt_inv_nonneg hG0
        exact div_le_div₀ (mul_nonneg hG0 hsqrt_inv_nonneg) hnum
          (mul_pos two_pos h1β_pos) (by linarith [h1βt_ge t])
      have hmul :
          (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
              (1 + |cfg.gamma|) ^ 2 ≤
            (GInf * (cfg.lr * (Real.sqrt t)⁻¹) / (2 * (1 - cfg.beta1))) *
              (1 + |cfg.gamma|) ^ 2 :=
        mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      have hrew :
          (GInf * (cfg.lr * (Real.sqrt t)⁻¹) / (2 * (1 - cfg.beta1))) * (1 + |cfg.gamma|) ^ 2 =
            (GInf * cfg.lr * (1 + |cfg.gamma|) ^ 2 / (2 * (1 - cfg.beta1))) *
              (Real.sqrt t)⁻¹ := by ring
      exact hmul.trans_eq hrew
    have hcoeff_nonneg : 0 ≤ GInf * cfg.lr * (1 + |cfg.gamma|) ^ 2 / (2 * (1 - cfg.beta1)) :=
      div_nonneg (mul_nonneg (mul_nonneg hG0 hcfg.lr_pos.le) (sq_nonneg _))
        (mul_pos two_pos h1β_pos).le
    calc
      ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
            (1 + |cfg.gamma|) ^ 2
        ≤ ∑ _i : Fin d, ∑ t ∈ Finset.Icc 1 T,
            (GInf * cfg.lr * (1 + |cfg.gamma|) ^ 2 / (2 * (1 - cfg.beta1))) *
              (Real.sqrt t)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ hpoint i t ht
      _ = (d : ℝ) * ((GInf * cfg.lr * (1 + |cfg.gamma|) ^ 2 / (2 * (1 - cfg.beta1))) *
            ∑ t ∈ Finset.Icc 1 T, (Real.sqrt t)⁻¹) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ((GInf * cfg.lr * (1 + |cfg.gamma|) ^ 2 / (2 * (1 - cfg.beta1))) *
            (2 * Real.sqrt T)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le T) hcoeff_nonneg) (Nat.cast_nonneg d)
      _ = GInf * cfg.lr * (d : ℝ) * Real.sqrt T / (1 - cfg.beta1) * (1 + |cfg.gamma|) ^ 2 := by
            field_simp [h1β_pos.ne']
  have hlin := staticRegret_le_sum_gradient_mul hconv hdiff (θStar := θStar)
  have hstep_sum : ∀ t ∈ Finset.Icc 1 T,
      (∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ m s i) t *
        ((θ t i - θStar i) ^ 2 - (θUnproj t i - θStar i) ^ 2)) ≤
      ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ m s i) t *
        ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2) := by
    intro t ht
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact sub_le_sub_left (hstep t ht) _
  have hcoord' : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      gradient (L t) (θ t) i * (θ t i - θStar i) ≤
        focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((θ t i - θStar i) ^ 2 - (θUnproj t i - θStar i) ^ 2) +
          (-(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i)) +
          (-(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
            (θ t i - θStar i) * Real.sign (θ t i - θHat t i)) +
          (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
            (1 + |cfg.gamma|) ^ 2 := by
    intro t ht i
    have hc := hcoord t ht i
    linarith
  have hsum_t : ∀ t ∈ Finset.Icc 1 T,
      (∑ i : Fin d, gradient (L t) (θ t) i * (θ t i - θStar i)) ≤
        (∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)) +
        (∑ i : Fin d, -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) *
          m (t - 1) i * (θ t i - θStar i)) +
        (∑ i : Fin d, -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
          (θ t i - θStar i) * Real.sign (θ t i - θHat t i)) +
        (∑ i : Fin d, (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
          (1 + |cfg.gamma|) ^ 2) := by
    intro t ht
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord' t ht i
    simp only [Finset.sum_add_distrib] at hs
    linarith [hstep_sum t ht]
  have hsum_all :
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, gradient (L t) (θ t) i * (θ t i - θStar i)) ≤
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          focusPrecondWeight cfg (fun s ↦ m s i) t *
            ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)) +
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i)) +
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
            (θ t i - θStar i) * Real.sign (θ t i - θHat t i)) +
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
            (1 + |cfg.gamma|) ^ 2) := by
    have hs := Finset.sum_le_sum fun t ht ↦ hsum_t t ht
    simp only [Finset.sum_add_distrib] at hs
    rw [Finset.sum_comm (f := fun t i ↦ focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)),
      Finset.sum_comm (f := fun t i ↦
        -(focusBeta1At cfg t / (1 - focusBeta1At cfg t)) * m (t - 1) i * (θ t i - θStar i)),
      Finset.sum_comm (f := fun t i ↦
        -(|m t i| * focusGammaAt cfg t / (1 - focusBeta1At cfg t)) *
          (θ t i - θStar i) * Real.sign (θ t i - θHat t i)),
      Finset.sum_comm (f := fun t i ↦
        (|m t i| * focusOcoStepSize cfg t / (2 * (1 - focusBeta1At cfg t))) *
          (1 + |cfg.gamma|) ^ 2)] at hs
    exact hs
  dsimp only [focusRegretDecompTail]
  linarith

private lemma term1_denom_setup (cfg : FocusParams) (hcfg : cfg.IsAdmissible) :
    0 < 1 - cfg.beta1 ∧ 0 < 2 * cfg.lr * (1 - cfg.beta1) ∧
      ∀ t, 1 - cfg.beta1 ≤ 1 - focusBeta1At cfg t :=
  ⟨sub_pos.mpr hcfg.beta1_lt_one,
    mul_pos (mul_pos two_pos hcfg.lr_pos) (sub_pos.mpr hcfg.beta1_lt_one),
    fun t ↦ sub_le_sub_left (focusBeta1At_le_beta1 hcfg.beta1_nonneg hcfg.lambdaBeta_nonneg
      hcfg.lambdaBeta_lt_one.le t) 1⟩

private lemma term1_sq_sub_le {d n : ℕ} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)} {DInf : ℝ}
    (hdistInf : ∀ t ∈ Finset.Icc 1 (n + 1), ∀ i : Fin d, |θ t i - θStar i| ≤ DInf) :
    ∀ t ∈ Finset.Icc 2 (n + 1), ∀ i : Fin d, (θ t i - θStar i) ^ 2 ≤ DInf ^ 2 := by
  intro t ht i
  have ht_mem : t ∈ Finset.Icc 1 (n + 1) :=
    Finset.mem_Icc.mpr ⟨Nat.le_trans (by decide) (Finset.mem_Icc.mp ht).1,
      (Finset.mem_Icc.mp ht).2⟩
  rw [← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (θ t i - θStar i), hdistInf t ht_mem i])
    (hdistInf t ht_mem i)

private lemma term1_sum_sq1_le {d : ℕ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)} {D : ℝ}
    (hdist1 : ‖θ₁ - θStar‖ ≤ D) :
    ∑ i : Fin d, (θ₁ i - θStar i) ^ 2 ≤ D ^ 2 := by
  have hnorm_sq : ∑ i : Fin d, (θ₁ i - θStar i) ^ 2 = ‖θ₁ - θStar‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm_sq]
  exact sq_le_sq' (by linarith [norm_nonneg (θ₁ - θStar), hdist1]) hdist1

private lemma term1_weight_le {d n : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {m : ℕ → Fin d → ℝ} {GInf : ℝ} (hG0 : 0 ≤ GInf)
    (hm : ∀ t ≤ n + 1, ∀ i : Fin d, |m t i| ≤ GInf)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (n + 1)) (i : Fin d) :
    focusPrecondWeight cfg (fun s ↦ m s i) t ≤
      GInf * Real.sqrt t / (2 * cfg.lr * (1 - cfg.beta1)) := by
  obtain ⟨_, hden_pos, h1βt_ge⟩ := term1_denom_setup cfg hcfg
  have ht_mem := Finset.mem_Icc.mp ht
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht_mem.1)
  rw [focusPrecondWeight_apply, focusOcoStepSize_apply]
  have hrew :
      |m t i| / (2 * (cfg.lr / Real.sqrt (t : ℝ)) * (1 - focusBeta1At cfg t)) =
        (|m t i| * Real.sqrt (t : ℝ)) / (2 * cfg.lr * (1 - focusBeta1At cfg t)) := by
    field_simp [hsqrt_pos.ne']
  rw [hrew]
  exact div_le_div₀ (mul_nonneg hG0 hsqrt_pos.le)
    (mul_le_mul_of_nonneg_right (hm t ht_mem.2 i) hsqrt_pos.le)
    hden_pos (mul_le_mul_of_nonneg_left (h1βt_ge t) (mul_nonneg two_pos.le hcfg.lr_pos.le))

private lemma term1_assemble_bound {d : ℕ} {A B C D : ℝ}
    {f : Fin d → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    (hA0 : 0 ≤ A) (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hsum : ∑ i : Fin d, f i ≤ ∑ i : Fin d, (A * (θ₁ i - θStar i) ^ 2 + B))
    (hconst : A * D ^ 2 + (d : ℝ) * B = C) :
    ∑ i : Fin d, f i ≤ C := by
  have hsum_sq1 := term1_sum_sq1_le hdist1
  calc
    ∑ i : Fin d, f i
      ≤ ∑ i : Fin d, (A * (θ₁ i - θStar i) ^ 2 + B) := hsum
    _ = A * (∑ i : Fin d, (θ₁ i - θStar i) ^ 2) + (d : ℝ) * B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
    _ ≤ A * D ^ 2 + (d : ℝ) * B := by gcongr
    _ = C := hconst

private lemma term1_monotone_bound
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {m : ℕ → Fin d → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf)
    (hm : ∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf)
    (hdist1 : ‖θ 1 - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |θ t i - θStar i| ≤ DInf)
    (hmono : ∀ t ∈ Finset.Icc 2 T, ∀ i : Fin d,
      focusPrecondWeight cfg (fun s ↦ m s i) (t - 1) ≤
        focusPrecondWeight cfg (fun s ↦ m s i) t) :
    (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
      focusPrecondWeight cfg (fun s ↦ m s i) t *
        ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)) ≤
      GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * Real.sqrt T) /
        (2 * cfg.lr * (1 - cfg.beta1)) := by
  obtain ⟨_, hden_pos, _⟩ := term1_denom_setup cfg hcfg
  cases T with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega)]
    simp only [Finset.sum_empty, Finset.sum_const_zero, Nat.cast_zero, Real.sqrt_zero,
      mul_zero, add_zero]
    exact div_nonneg (mul_nonneg hG0 (sq_nonneg D)) hden_pos.le
  | succ n =>
    have hmax : max 1 (n + 1) = n + 1 := Nat.max_eq_right (Nat.succ_pos n)
    have hx := term1_sq_sub_le hdistInf
    have hcoord : ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 (n + 1),
          focusPrecondWeight cfg (fun s ↦ m s i) t *
            ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2) ≤
          focusPrecondWeight cfg (fun s ↦ m s i) 1 * (θ 1 i - θStar i) ^ 2 +
            focusPrecondWeight cfg (fun s ↦ m s i) (n + 1) * DInf ^ 2 := by
      intro i
      have htel := sum_weighted_sq_sub_le_of_monotone
        (focusPrecondWeight_nonneg cfg hcfg (fun s ↦ m s i) 1)
        (fun t ht ↦ hmono t ht i)
        (fun t ht ↦ hx t ht i)
      rw [hmax] at htel
      have hsub : (focusPrecondWeight cfg (fun s ↦ m s i) (n + 1) -
          focusPrecondWeight cfg (fun s ↦ m s i) 1) * DInf ^ 2 ≤
          focusPrecondWeight cfg (fun s ↦ m s i) (n + 1) * DInf ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (sub_le_self _ (focusPrecondWeight_nonneg cfg hcfg (fun s ↦ m s i) 1)) (sq_nonneg _)
      linarith
    have hw1_le : ∀ i : Fin d,
        focusPrecondWeight cfg (fun s ↦ m s i) 1 ≤ GInf / (2 * cfg.lr * (1 - cfg.beta1)) := by
      intro i
      have hw := term1_weight_le cfg hcfg hG0 hm (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) i
      simpa using hw
    have hwT_le : ∀ i : Fin d,
        focusPrecondWeight cfg (fun s ↦ m s i) (n + 1) ≤
          GInf * Real.sqrt (n + 1 : ℕ) / (2 * cfg.lr * (1 - cfg.beta1)) := fun i ↦
      term1_weight_le cfg hcfg hG0 hm (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) i
    refine term1_assemble_bound (div_nonneg hG0 hden_pos.le) hdist1
      (C := GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * Real.sqrt (n + 1 : ℕ)) /
        (2 * cfg.lr * (1 - cfg.beta1)))
      (B := (GInf * Real.sqrt (n + 1 : ℕ) / (2 * cfg.lr * (1 - cfg.beta1))) * DInf ^ 2) ?_
      (by ring)
    refine Finset.sum_le_sum fun i _ ↦ (hcoord i).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hw1_le i) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (hwT_le i) (sq_nonneg _)))

private lemma term1_variation_bound
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {m : ℕ → Fin d → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf)
    (hm : ∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf)
    (hdist1 : ‖θ 1 - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |θ t i - θStar i| ≤ DInf) :
    (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
      focusPrecondWeight cfg (fun s ↦ m s i) t *
        ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)) ≤
      GInf * D ^ 2 / (2 * cfg.lr * (1 - cfg.beta1)) +
        DInf ^ 2 * ∑ i : Fin d, ∑ t ∈ Finset.Icc 2 T,
          max (focusPrecondWeight cfg (fun s ↦ m s i) t -
            focusPrecondWeight cfg (fun s ↦ m s i) (t - 1)) 0 := by
  obtain ⟨_, hden_pos, _⟩ := term1_denom_setup cfg hcfg
  cases T with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.Icc_eq_empty_of_lt (by omega)]
    simp only [Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero]
    exact div_nonneg (mul_nonneg hG0 (sq_nonneg D)) hden_pos.le
  | succ n =>
    have hx := term1_sq_sub_le hdistInf
    have hw1_le : ∀ i : Fin d,
        focusPrecondWeight cfg (fun s ↦ m s i) 1 ≤ GInf / (2 * cfg.lr * (1 - cfg.beta1)) := by
      intro i
      have hw := term1_weight_le cfg hcfg hG0 hm
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) i
      simpa using hw
    have hcoord : ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 (n + 1),
          focusPrecondWeight cfg (fun s ↦ m s i) t *
            ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2) ≤
          (GInf / (2 * cfg.lr * (1 - cfg.beta1))) * (θ 1 i - θStar i) ^ 2 +
            DInf ^ 2 * ∑ t ∈ Finset.Icc 2 (n + 1),
              max (focusPrecondWeight cfg (fun s ↦ m s i) t -
                focusPrecondWeight cfg (fun s ↦ m s i) (t - 1)) 0 := by
      intro i
      have hvar := sum_weighted_sq_sub_le_variation
        (focusPrecondWeight_nonneg cfg hcfg (fun s ↦ m s i) 1)
        (fun t _ ↦ focusPrecondWeight_nonneg cfg hcfg (fun s ↦ m s i) t)
        (fun t ht ↦ hx t ht i)
      have hterm1 :
          focusPrecondWeight cfg (fun s ↦ m s i) 1 * (θ 1 i - θStar i) ^ 2 ≤
            (GInf / (2 * cfg.lr * (1 - cfg.beta1))) * (θ 1 i - θStar i) ^ 2 :=
        mul_le_mul_of_nonneg_right (hw1_le i) (sq_nonneg _)
      linarith
    have hsum_sq1 := term1_sum_sq1_le hdist1
    calc
      ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 (n + 1),
          focusPrecondWeight cfg (fun s ↦ m s i) t *
            ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)
        ≤ ∑ i : Fin d,
            ((GInf / (2 * cfg.lr * (1 - cfg.beta1))) * (θ 1 i - θStar i) ^ 2 +
              DInf ^ 2 * ∑ t ∈ Finset.Icc 2 (n + 1),
                max (focusPrecondWeight cfg (fun s ↦ m s i) t -
                  focusPrecondWeight cfg (fun s ↦ m s i) (t - 1)) 0) :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (GInf / (2 * cfg.lr * (1 - cfg.beta1))) * (∑ i : Fin d, (θ 1 i - θStar i) ^ 2) +
            DInf ^ 2 * ∑ i : Fin d, ∑ t ∈ Finset.Icc 2 (n + 1),
              max (focusPrecondWeight cfg (fun s ↦ m s i) t -
                focusPrecondWeight cfg (fun s ↦ m s i) (t - 1)) 0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (GInf / (2 * cfg.lr * (1 - cfg.beta1))) * D ^ 2 +
            DInf ^ 2 * ∑ i : Fin d, ∑ t ∈ Finset.Icc 2 (n + 1),
              max (focusPrecondWeight cfg (fun s ↦ m s i) t -
                focusPrecondWeight cfg (fun s ↦ m s i) (t - 1)) 0 := by
            have hcoeff : 0 ≤ GInf / (2 * cfg.lr * (1 - cfg.beta1)) := div_nonneg hG0 hden_pos.le
            gcongr
      _ = GInf * D ^ 2 / (2 * cfg.lr * (1 - cfg.beta1)) +
            DInf ^ 2 * ∑ i : Fin d, ∑ t ∈ Finset.Icc 2 (n + 1),
              max (focusPrecondWeight cfg (fun s ↦ m s i) t -
                focusPrecondWeight cfg (fun s ↦ m s i) (t - 1)) 0 := by
            ring

private lemma term1_nonneg_bound
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {m : ℕ → Fin d → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf)
    (hm : ∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf)
    (hdist1 : ‖θ 1 - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |θ t i - θStar i| ≤ DInf) :
    (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
      focusPrecondWeight cfg (fun s ↦ m s i) t *
        ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2)) ≤
      GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * ∑ t ∈ Finset.Icc 2 T, Real.sqrt t) /
        (2 * cfg.lr * (1 - cfg.beta1)) := by
  obtain ⟨_, hden_pos, _⟩ := term1_denom_setup cfg hcfg
  cases T with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.Icc_eq_empty_of_lt (by omega)]
    simp only [Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero]
    exact div_nonneg (mul_nonneg hG0 (sq_nonneg D)) hden_pos.le
  | succ n =>
    have hx := term1_sq_sub_le hdistInf
    have hw_le : ∀ t ∈ Finset.Icc 1 (n + 1), ∀ i : Fin d,
        focusPrecondWeight cfg (fun s ↦ m s i) t ≤
          GInf * Real.sqrt t / (2 * cfg.lr * (1 - cfg.beta1)) :=
      fun t ht i ↦ term1_weight_le cfg hcfg hG0 hm ht i
    have hcoord : ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 (n + 1),
          focusPrecondWeight cfg (fun s ↦ m s i) t *
            ((θ t i - θStar i) ^ 2 - (θ (t + 1) i - θStar i) ^ 2) ≤
          (GInf / (2 * cfg.lr * (1 - cfg.beta1))) * (θ 1 i - θStar i) ^ 2 +
            (GInf * DInf ^ 2 / (2 * cfg.lr * (1 - cfg.beta1))) *
              ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t := by
      intro i
      have hnonneg := sum_weighted_sq_sub_le_of_nonneg
        (focusPrecondWeight_nonneg cfg hcfg (fun s ↦ m s i) 1)
        (fun t _ ↦ focusPrecondWeight_nonneg cfg hcfg (fun s ↦ m s i) t)
        (fun t ht ↦ hx t ht i)
      have hw1 := hw_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) i
      simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hw1
      have hsum_w :
          ∑ t ∈ Finset.Icc 2 (n + 1), focusPrecondWeight cfg (fun s ↦ m s i) t ≤
            (GInf / (2 * cfg.lr * (1 - cfg.beta1))) *
              ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_mem : t ∈ Finset.Icc 1 (n + 1) :=
          Finset.mem_Icc.mpr ⟨Nat.le_trans (by decide) (Finset.mem_Icc.mp ht).1,
            (Finset.mem_Icc.mp ht).2⟩
        have hwt := hw_le t ht_mem i
        linarith [show GInf * Real.sqrt t / (2 * cfg.lr * (1 - cfg.beta1)) =
          GInf / (2 * cfg.lr * (1 - cfg.beta1)) * Real.sqrt t by ring]
      have hterm_a :
          focusPrecondWeight cfg (fun s ↦ m s i) 1 * (θ 1 i - θStar i) ^ 2 ≤
            (GInf / (2 * cfg.lr * (1 - cfg.beta1))) * (θ 1 i - θStar i) ^ 2 :=
        mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
      have hterm_b :
          DInf ^ 2 * ∑ t ∈ Finset.Icc 2 (n + 1), focusPrecondWeight cfg (fun s ↦ m s i) t ≤
            (GInf * DInf ^ 2 / (2 * cfg.lr * (1 - cfg.beta1))) *
              ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t := by
        have hm1 := mul_le_mul_of_nonneg_left hsum_w (sq_nonneg DInf)
        have hrew :
            DInf ^ 2 * ((GInf / (2 * cfg.lr * (1 - cfg.beta1))) *
                ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t) =
              (GInf * DInf ^ 2 / (2 * cfg.lr * (1 - cfg.beta1))) *
                ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t := by ring
        linarith
      linarith
    refine term1_assemble_bound (div_nonneg hG0 hden_pos.le) hdist1
      (C := GInf * (D ^ 2 + (d : ℝ) * DInf ^ 2 * ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t) /
        (2 * cfg.lr * (1 - cfg.beta1)))
      (B := (GInf * DInf ^ 2 / (2 * cfg.lr * (1 - cfg.beta1))) *
        ∑ t ∈ Finset.Icc 2 (n + 1), Real.sqrt t) ?_ (by ring)
    exact Finset.sum_le_sum fun i _ ↦ hcoord i

private noncomputable def focusOcoHat {d : ℕ} (cfg : FocusParams)
    (L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (st : ℕ → FocusState (Fin d)) (t : ℕ)
    (i : Fin d) : ℝ :=
  focusParamAvgHat cfg (focusStep cfg 0 (focusOcoStepSize cfg t) (st (t - 1))
    (lossGradOracle L t (st (t - 1)).params)) i

private lemma focus_unprojected_regret_decomp
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (L t) (focusOcoTraj cfg L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (focusOcoTraj cfg L θ₁ t) i| ≤ GInf)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |focusOcoTraj cfg L θ₁ t i - θStar i| ≤ DInf) :
    let m : ℕ → Fin d → ℝ :=
      fun s i ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i
    staticRegret L (focusOcoTraj cfg L θ₁) θStar T ≤
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((focusOcoTraj cfg L θ₁ t i - θStar i) ^ 2 -
            (focusOcoTraj cfg L θ₁ (t + 1) i - θStar i) ^ 2)) +
      focusRegretDecompTail cfg d T GInf DInf ∧
    (∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf) := by
  dsimp only
  let grad := lossGradOracle L
  let st : ℕ → FocusState (Fin d) := fun t ↦ focusOcoRollout cfg grad t θ₁
  let θHat := focusOcoHat cfg L st
  have hm0 : ∀ i : Fin d, (st 0).firstMoment i = 0 := fun _ ↦ rfl
  have hmStep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      (st t).firstMoment i = focusBeta1At cfg t * (st (t - 1)).firstMoment i +
        (1 - focusBeta1At cfg t) * gradient (L t) (focusOcoTraj cfg L θ₁ t) i := by
    intro t ht i
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, htk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
    subst htk
    simp only [st, focusOcoRollout_succ, focusStep_firstMoment,
      focusOcoRollout_step, focusOcoTraj_succ, grad, lossGradOracle_apply]
    rfl
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) t *
          (focusOcoTraj cfg L θ₁ (t + 1) i - θStar i) ^ 2 ≤
        ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) t *
          ((focusOcoTraj cfg L θ₁ t i - focusOcoStepSize cfg t *
            (Real.sign ((st t).firstMoment i) +
              focusGammaAt cfg t * Real.sign (focusOcoTraj cfg L θ₁ t i - θHat t i))) -
            θStar i) ^ 2 := by
    intro t ht
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (focusPrecondWeight_nonneg cfg hcfg _ t)
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, htk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
    subst htk
    simp only [focusOcoTraj_succ]
    dsimp only [st, θHat, focusOcoHat]
    rw [focusOcoRollout_succ, focusStep_params_eq_hat]
    simp only [focusOcoRollout_step, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
    exact le_rfl
  have hm_bound : ∀ t ≤ T, ∀ i : Fin d, |(st t).firstMoment i| ≤ GInf := by
    intro t ht i
    dsimp only [st]
    rw [focusOcoRollout_def]
    refine abs_focusRollout_init_firstMoment_le cfg 0 (focusOcoStepSize cfg) grad t θ₁ i GInf
      hcfg hG0 ?_
    intro k hk1 hkt
    have hmem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, hkt.trans ht⟩
    simpa [grad, lossGradOracle_apply, focusOcoTraj_apply, focusOcoRollout_def] using hg k hmem i
  have hdecomp := regret_decomposition_from_traj cfg hcfg hG0 hDInf0
    hconv hdiff hg hm0 hmStep hstep hdistInf
  exact ⟨hdecomp, hm_bound⟩

private lemma focus_projected_regret_decomp
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible) (a b : Fin d → ℝ)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_box : ∀ i : Fin d, a i ≤ θStar i ∧ θStar i ≤ b i)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (projectedFocusOcoTraj cfg a b L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (projectedFocusOcoTraj cfg a b L θ₁ t) i| ≤ GInf)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |projectedFocusOcoTraj cfg a b L θ₁ t i - θStar i| ≤ DInf) :
    let m : ℕ → Fin d → ℝ :=
      fun s i ↦ (projectedFocusOcoRollout cfg a b (lossGradOracle L) s θ₁).firstMoment i
    staticRegret L (projectedFocusOcoTraj cfg a b L θ₁) θStar T ≤
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((projectedFocusOcoTraj cfg a b L θ₁ t i - θStar i) ^ 2 -
            (projectedFocusOcoTraj cfg a b L θ₁ (t + 1) i - θStar i) ^ 2)) +
      focusRegretDecompTail cfg d T GInf DInf ∧
    (∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf) := by
  dsimp only
  let grad := lossGradOracle L
  let st : ℕ → FocusState (Fin d) := fun t ↦ projectedFocusOcoRollout cfg a b grad t θ₁
  let θHat := focusOcoHat cfg L st
  have hm0 : ∀ i : Fin d, (st 0).firstMoment i = 0 := fun _ ↦ rfl
  have hmStep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      (st t).firstMoment i = focusBeta1At cfg t * (st (t - 1)).firstMoment i +
        (1 - focusBeta1At cfg t) * gradient (L t) (projectedFocusOcoTraj cfg a b L θ₁ t) i := by
    intro t ht i
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, htk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
    subst htk
    simp only [st, projectedFocusOcoRollout_succ, projectedFocusStep_firstMoment,
      focusStep_firstMoment, projectedFocusOcoRollout_step, projectedFocusOcoTraj_succ, grad,
      lossGradOracle_apply]
    rfl
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) t *
          (projectedFocusOcoTraj cfg a b L θ₁ (t + 1) i - θStar i) ^ 2 ≤
        ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) t *
          ((projectedFocusOcoTraj cfg a b L θ₁ t i - focusOcoStepSize cfg t *
            (Real.sign ((st t).firstMoment i) +
              focusGammaAt cfg t *
                Real.sign (projectedFocusOcoTraj cfg a b L θ₁ t i - θHat t i))) -
            θStar i) ^ 2 := by
    intro t ht
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (focusPrecondWeight_nonneg cfg hcfg _ t)
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, htk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
    subst htk
    simp only [projectedFocusOcoTraj_succ]
    have hpar_unproj :
        (focusStep cfg 0 (focusOcoStepSize cfg (k + 1)) (st k)
          (grad (k + 1) (st k).params)).params i =
          (st k).params i - focusOcoStepSize cfg (k + 1) *
            (Real.sign ((st k.succ).firstMoment i) +
              focusGammaAt cfg (k + 1) * Real.sign ((st k).params i - θHat k.succ i)) := by
      dsimp only [st, θHat, focusOcoHat]
      rw [projectedFocusOcoRollout_succ, projectedFocusStep_firstMoment, focusStep_params_eq_hat]
      simp only [projectedFocusOcoRollout_step, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
      rfl
    dsimp only [st]
    rw [projectedFocusOcoRollout_succ, projectedFocusStep_params]
    have hbox := sq_boxClamp_sub_le a b
      (focusStep cfg 0 (focusOcoStepSize cfg (k + 1))
        (projectedFocusOcoRollout cfg a b grad k θ₁)
        (grad (k + 1) (projectedFocusOcoRollout cfg a b grad k θ₁).params)).params
      θStar i (hθStar_box i).1 (hθStar_box i).2
    simpa [Nat.succ_eq_add_one, hpar_unproj, st, θHat, focusOcoHat, grad] using hbox
  have hm_bound : ∀ t ≤ T, ∀ i : Fin d, |(st t).firstMoment i| ≤ GInf := by
    intro t ht i
    dsimp only [st]
    rw [projectedFocusOcoRollout_def]
    refine abs_projectedFocusRollout_init_firstMoment_le cfg a b 0 (focusOcoStepSize cfg) grad t
      θ₁ i GInf hcfg hG0 ?_
    intro k hk1 hkt
    have hmem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, hkt.trans ht⟩
    simpa [grad, lossGradOracle_apply, projectedFocusOcoTraj_apply,
      projectedFocusOcoRollout_def] using hg k hmem i
  have hdecomp := regret_decomposition_from_traj cfg hcfg hG0 hDInf0
    hconv hdiff hg hm0 hmStep hstep hdistInf
  exact ⟨hdecomp, hm_bound⟩

private lemma focus_convex_projected_regret_decomp
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F) (hconvF : Convex ℝ F)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_mem : θStar ∈ F)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i| ≤ GInf)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i| ≤ DInf) :
    let m : ℕ → Fin d → ℝ :=
      fun s i ↦ (convexProjectedFocusOcoRollout cfg F (lossGradOracle L) s θ₁).firstMoment i
    staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T ≤
      (∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        focusPrecondWeight cfg (fun s ↦ m s i) t *
          ((convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i) ^ 2 -
            (convexProjectedFocusOcoTraj cfg F L θ₁ (t + 1) i - θStar i) ^ 2)) +
      focusRegretDecompTail cfg d T GInf DInf ∧
    (∀ t ≤ T, ∀ i : Fin d, |m t i| ≤ GInf) := by
  dsimp only
  let grad := lossGradOracle L
  let st : ℕ → FocusState (Fin d) := fun t ↦ convexProjectedFocusOcoRollout cfg F grad t θ₁
  let θHat := focusOcoHat cfg L st
  have hm0 : ∀ i : Fin d, (st 0).firstMoment i = 0 := fun _ ↦ rfl
  have hmStep : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      (st t).firstMoment i = focusBeta1At cfg t * (st (t - 1)).firstMoment i +
        (1 - focusBeta1At cfg t) *
          gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i := by
    intro t ht i
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, htk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
    subst htk
    simp only [st, convexProjectedFocusOcoRollout_succ, convexProjectedFocusStep_firstMoment,
      focusStep_firstMoment, convexProjectedFocusOcoRollout_step,
      convexProjectedFocusOcoTraj_succ, grad, lossGradOracle_apply]
    rfl
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) t *
          (convexProjectedFocusOcoTraj cfg F L θ₁ (t + 1) i - θStar i) ^ 2 ≤
        ∑ i : Fin d, focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) t *
          ((convexProjectedFocusOcoTraj cfg F L θ₁ t i - focusOcoStepSize cfg t *
            (Real.sign ((st t).firstMoment i) +
              focusGammaAt cfg t *
                Real.sign (convexProjectedFocusOcoTraj cfg F L θ₁ t i - θHat t i))) -
            θStar i) ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, htk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
    subst htk
    let unproj := focusStep cfg 0 (focusOcoStepSize cfg (k + 1)) (st k)
      (grad (k + 1) (st k).params)
    have hw_eq : ∀ i : Fin d,
        focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) (k + 1) =
          |unproj.firstMoment i| /
            (2 * focusOcoStepSize cfg (k + 1) * (1 - focusBeta1At cfg (k + 1))) := by
      intro i
      rw [focusPrecondWeight_apply]
      have hm_eq : (st (k + 1)).firstMoment i = unproj.firstMoment i := by
        dsimp only [st, unproj]
        rw [convexProjectedFocusOcoRollout_succ, convexProjectedFocusStep_firstMoment]
      rw [hm_eq]
    have hpar_unproj : ∀ i : Fin d,
        unproj.params i =
          (st k).params i - focusOcoStepSize cfg (k + 1) *
            (Real.sign ((st (k + 1)).firstMoment i) +
              focusGammaAt cfg (k + 1) * Real.sign ((st k).params i - θHat (k + 1) i)) := by
      intro i
      dsimp only [unproj, st, θHat, focusOcoHat]
      rw [convexProjectedFocusOcoRollout_succ, convexProjectedFocusStep_firstMoment,
        focusStep_params_eq_hat]
      simp only [convexProjectedFocusOcoRollout_step, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
      rfl
    have hproj := sum_weighted_sq_convexWeightedProj_sub_le hcompact hconvF
      (w := fun i ↦ focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) (k + 1))
      (fun i ↦ focusPrecondWeight_nonneg cfg hcfg _ (k + 1))
      (WithLp.toLp 2 unproj.params) hθStar_mem
    have hnext_eq :
        convexProjectedFocusOcoTraj cfg F L θ₁ (k + 1 + 1) =
          convexWeightedProj F
            (fun i ↦ focusPrecondWeight cfg (fun s ↦ (st s).firstMoment i) (k + 1))
            (WithLp.toLp 2 unproj.params) := by
      rw [convexProjectedFocusOcoTraj_succ]
      dsimp only [st]
      rw [convexProjectedFocusOcoRollout_succ, convexProjectedFocusStep_params,
        convexProjectedFocusOcoRollout_step]
      have hfun_w :
          (fun i ↦ |(focusStep cfg 0 (focusOcoStepSize cfg (k + 1))
              (convexProjectedFocusOcoRollout cfg F grad k θ₁)
              (grad (k + 1)
                (convexProjectedFocusOcoRollout cfg F grad k θ₁).params)).firstMoment i| /
              (2 * focusOcoStepSize cfg (k + 1) * (1 - focusBeta1At cfg (k + 1)))) =
            (fun i ↦ focusPrecondWeight cfg
              (fun s ↦ (convexProjectedFocusOcoRollout cfg F grad s θ₁).firstMoment i)
              (k + 1)) := by
        ext i
        exact (hw_eq i).symm
      rw [hfun_w]
    rw [hnext_eq]
    simpa [convexProjectedFocusOcoTraj_succ, hpar_unproj, st, θHat, focusOcoHat, grad] using hproj
  have hm_bound : ∀ t ≤ T, ∀ i : Fin d, |(st t).firstMoment i| ≤ GInf := by
    intro t ht i
    dsimp only [st]
    rw [convexProjectedFocusOcoRollout_def]
    refine abs_convexProjectedFocusRollout_init_firstMoment_le cfg F 0 (focusOcoStepSize cfg)
      grad t θ₁ i GInf hcfg hG0 ?_
    intro k hk1 hkt
    have hmem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, hkt.trans ht⟩
    simpa [grad, lossGradOracle_apply, convexProjectedFocusOcoTraj_apply,
      convexProjectedFocusOcoRollout_def] using hg k hmem i
  have hdecomp := regret_decomposition_from_traj cfg hcfg hG0 hDInf0
    hconv hdiff hg hm0 hmStep hstep hdistInf
  exact ⟨hdecomp, hm_bound⟩

/-- Conditional `O(√T)` static regret bound `focusClaimedRegretBound` for unprojected FOCUS
(`focusOcoTraj`) when the diagonal preconditioning weights `focusPrecondWeight` are nondecreasing
across steps `2 ≤ t ≤ T`. -/
theorem focus_regret_bound_of_monotone_weights
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (focusOcoTraj cfg L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (focusOcoTraj cfg L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |focusOcoTraj cfg L θ₁ t i - θStar i| ≤ DInf)
    (hmono : ∀ t ∈ Finset.Icc 2 T, ∀ i : Fin d,
      focusPrecondWeight cfg
        (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) (t - 1) ≤
      focusPrecondWeight cfg
        (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) t) :
    staticRegret L (focusOcoTraj cfg L θ₁) θStar T ≤
      focusClaimedRegretBound cfg d GInf D DInf T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_unprojected_regret_decomp cfg hcfg θ₁ θStar
    hG0 hDInf0 hconv hdiff hg hdistInf
  have ht1_bound := term1_monotone_bound cfg hcfg hG0 hm_bound
    (by simpa [focusOcoTraj_one] using hdist1) hdistInf hmono
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusClaimedRegretBound_def]
  linarith

/-- Conditional `O(√T)` static regret bound for box-projected FOCUS (`projectedFocusOcoTraj`)
onto `[a, b]`, under the monotonicity hypothesis on `focusPrecondWeight`. -/
theorem projectedFocus_regret_bound_of_monotone_weights
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible) (a b : Fin d → ℝ)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_box : ∀ i : Fin d, a i ≤ θStar i ∧ θStar i ≤ b i)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (projectedFocusOcoTraj cfg a b L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (projectedFocusOcoTraj cfg a b L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |projectedFocusOcoTraj cfg a b L θ₁ t i - θStar i| ≤ DInf)
    (hmono : ∀ t ∈ Finset.Icc 2 T, ∀ i : Fin d,
      focusPrecondWeight cfg
        (fun s ↦ (projectedFocusOcoRollout cfg a b
          (lossGradOracle L) s θ₁).firstMoment i) (t - 1) ≤
      focusPrecondWeight cfg
        (fun s ↦ (projectedFocusOcoRollout cfg a b
          (lossGradOracle L) s θ₁).firstMoment i) t) :
    staticRegret L (projectedFocusOcoTraj cfg a b L θ₁) θStar T ≤
      focusClaimedRegretBound cfg d GInf D DInf T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_projected_regret_decomp cfg hcfg a b θ₁ θStar
    hG0 hDInf0 hθStar_box hconv hdiff hg hdistInf
  have ht1_bound := term1_monotone_bound cfg hcfg hG0 hm_bound
    (by simpa [projectedFocusOcoTraj_one] using hdist1) hdistInf hmono
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusClaimedRegretBound_def]
  linarith

/-- Positive-variation repaired static regret bound for unprojected FOCUS (`focusOcoTraj`),
holding unconditionally for all admissible trajectories. -/
theorem focus_regret_bound_variation
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (focusOcoTraj cfg L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (focusOcoTraj cfg L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |focusOcoTraj cfg L θ₁ t i - θStar i| ≤ DInf) :
    staticRegret L (focusOcoTraj cfg L θ₁) θStar T ≤
      focusVariationRegretBound cfg d GInf D DInf
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 2 T,
          max (focusPrecondWeight cfg
              (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) t -
            focusPrecondWeight cfg
              (fun s ↦ (focusOcoRollout cfg (lossGradOracle L) s θ₁).firstMoment i) (t - 1)) 0)
        T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_unprojected_regret_decomp cfg hcfg θ₁ θStar
    hG0 hDInf0 hconv hdiff hg hdistInf
  have ht1_bound := term1_variation_bound cfg hcfg hG0 hm_bound
    (by simpa [focusOcoTraj_one] using hdist1) hdistInf
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusVariationRegretBound_def]
  linarith

/-- Positive-variation repaired static regret bound for box-projected FOCUS
(`projectedFocusOcoTraj`) onto `[a, b]`. -/
theorem projectedFocus_regret_bound_variation
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible) (a b : Fin d → ℝ)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_box : ∀ i : Fin d, a i ≤ θStar i ∧ θStar i ≤ b i)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (projectedFocusOcoTraj cfg a b L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (projectedFocusOcoTraj cfg a b L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |projectedFocusOcoTraj cfg a b L θ₁ t i - θStar i| ≤ DInf) :
    staticRegret L (projectedFocusOcoTraj cfg a b L θ₁) θStar T ≤
      focusVariationRegretBound cfg d GInf D DInf
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 2 T,
          max (focusPrecondWeight cfg (fun s ↦ (projectedFocusOcoRollout cfg a b
              (lossGradOracle L) s θ₁).firstMoment i) t -
            focusPrecondWeight cfg (fun s ↦ (projectedFocusOcoRollout cfg a b
              (lossGradOracle L) s θ₁).firstMoment i) (t - 1)) 0)
        T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_projected_regret_decomp cfg hcfg a b θ₁ θStar
    hG0 hDInf0 hθStar_box hconv hdiff hg hdistInf
  have ht1_bound := term1_variation_bound cfg hcfg hG0 hm_bound
    (by simpa [projectedFocusOcoTraj_one] using hdist1) hdistInf
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusVariationRegretBound_def]
  linarith

/-- Unconditional repaired static regret bound for FOCUS (`focusOcoTraj`) holding for all
admissible trajectories without monotonicity of `focusPrecondWeight`. -/
theorem focus_regret_bound_unconditional
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (focusOcoTraj cfg L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (focusOcoTraj cfg L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |focusOcoTraj cfg L θ₁ t i - θStar i| ≤ DInf) :
    staticRegret L (focusOcoTraj cfg L θ₁) θStar T ≤
      focusUnconditionalRegretBound cfg d GInf D DInf T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_unprojected_regret_decomp cfg hcfg θ₁ θStar
    hG0 hDInf0 hconv hdiff hg hdistInf
  have ht1_bound := term1_nonneg_bound cfg hcfg hG0 hm_bound
    (by simpa [focusOcoTraj_one] using hdist1) hdistInf
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusUnconditionalRegretBound_def]
  linarith

/-- Unconditional repaired static regret bound for box-projected FOCUS
(`projectedFocusOcoTraj`) onto `[a, b]` holding for all admissible trajectories without
monotonicity of `focusPrecondWeight`. -/
theorem projectedFocus_regret_bound_unconditional
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible) (a b : Fin d → ℝ)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_box : ∀ i : Fin d, a i ≤ θStar i ∧ θStar i ≤ b i)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (projectedFocusOcoTraj cfg a b L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (projectedFocusOcoTraj cfg a b L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |projectedFocusOcoTraj cfg a b L θ₁ t i - θStar i| ≤ DInf) :
    staticRegret L (projectedFocusOcoTraj cfg a b L θ₁) θStar T ≤
      focusUnconditionalRegretBound cfg d GInf D DInf T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_projected_regret_decomp cfg hcfg a b θ₁ θStar
    hG0 hDInf0 hθStar_box hconv hdiff hg hdistInf
  have ht1_bound := term1_nonneg_bound cfg hcfg hG0 hm_bound
    (by simpa [projectedFocusOcoTraj_one] using hdist1) hdistInf
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusUnconditionalRegretBound_def]
  linarith

/-- Conditional `O(√T)` static regret bound for general compact-convex weighted-projected FOCUS
(`convexProjectedFocusOcoTraj`) onto any nonempty compact convex set `F`, under monotonicity of
`focusPrecondWeight`. -/
theorem convexProjectedFocus_regret_bound_of_monotone_weights
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F) (hconvF : Convex ℝ F)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_mem : θStar ∈ F)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i| ≤ DInf)
    (hmono : ∀ t ∈ Finset.Icc 2 T, ∀ i : Fin d,
      focusPrecondWeight cfg
        (fun s ↦ (convexProjectedFocusOcoRollout cfg F
          (lossGradOracle L) s θ₁).firstMoment i) (t - 1) ≤
      focusPrecondWeight cfg
        (fun s ↦ (convexProjectedFocusOcoRollout cfg F
          (lossGradOracle L) s θ₁).firstMoment i) t) :
    staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T ≤
      focusClaimedRegretBound cfg d GInf D DInf T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_convex_projected_regret_decomp cfg hcfg hcompact hconvF
    θ₁ θStar hG0 hDInf0 hθStar_mem hconv hdiff hg hdistInf
  have ht1_bound := term1_monotone_bound cfg hcfg hG0 hm_bound
    (by simpa [convexProjectedFocusOcoTraj_one] using hdist1) hdistInf hmono
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusClaimedRegretBound_def]
  linarith

/-- Conditional `O(√T)` static regret bound for general convex-projected FOCUS onto any closed
convex set `F` with diameter bounds `D` (in 2-norm) and `DInf` (in `∞`-norm), matching
`FOCUS.tex` Theorem 4.2 (`FOCUS.tex:308–316`) under monotonicity of `focusPrecondWeight`. -/
theorem convexProjectedFocus_regret_bound_of_monotone_weights_of_isClosed
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hclosed : IsClosed F) (hconvF : Convex ℝ F)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hθ₁_mem : θ₁ ∈ F) (hθStar_mem : θStar ∈ F)
    (hF_diam : ∀ x ∈ F, ∀ y ∈ F, ‖x - y‖ ≤ D ∧ ∀ i : Fin d, |x i - y i| ≤ DInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i| ≤ GInf)
    (hmono : ∀ t ∈ Finset.Icc 2 T, ∀ i : Fin d,
      focusPrecondWeight cfg
        (fun s ↦ (convexProjectedFocusOcoRollout cfg F
          (lossGradOracle L) s θ₁).firstMoment i) (t - 1) ≤
      focusPrecondWeight cfg
        (fun s ↦ (convexProjectedFocusOcoRollout cfg F
          (lossGradOracle L) s θ₁).firstMoment i) t) :
    staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T ≤
      focusClaimedRegretBound cfg d GInf D DInf T := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hlin := staticRegret_le_sum_gradient_mul hconv hdiff (θStar := θStar)
    have hzero :
        (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin 0,
          gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i *
            (convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i)) = 0 := by
      simp
    have hreg_nonpos : staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T ≤ 0 :=
      hlin.trans_eq hzero
    have hden_pos : 0 < 2 * cfg.lr * (1 - cfg.beta1) :=
      mul_pos (mul_pos two_pos hcfg.lr_pos) (sub_pos.mpr hcfg.beta1_lt_one)
    have hbound_nonneg : 0 ≤ focusClaimedRegretBound cfg 0 GInf D DInf T := by
      rw [focusClaimedRegretBound_def]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_div]
      exact div_nonneg (mul_nonneg hG0 (sq_nonneg D)) hden_pos.le
    exact hreg_nonpos.trans hbound_nonneg
  · have hcompact : IsCompact F :=
      isCompact_of_isClosed_diam hclosed ⟨θStar, hθStar_mem⟩ fun x hx y hy ↦ (hF_diam x hx y hy).1
    have i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hDInf0 : 0 ≤ DInf :=
      (abs_nonneg _).trans ((hF_diam θStar hθStar_mem θStar hθStar_mem).2 i0)
    have hdist1 : ‖θ₁ - θStar‖ ≤ D := (hF_diam θ₁ hθ₁_mem θStar hθStar_mem).1
    have hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
        |convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i| ≤ DInf :=
      fun t _ i ↦ (hF_diam _ (convexProjectedFocusOcoTraj_mem cfg hcompact L hθ₁_mem t)
        θStar hθStar_mem).2 i
    exact convexProjectedFocus_regret_bound_of_monotone_weights cfg hcfg hcompact hconvF
      θ₁ θStar hG0 hDInf0 hθStar_mem hconv hdiff hg hdist1 hdistInf hmono

/-- Positive-variation repaired static regret bound for general compact-convex weighted-projected
FOCUS (`convexProjectedFocusOcoTraj`). -/
theorem convexProjectedFocus_regret_bound_variation
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F) (hconvF : Convex ℝ F)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_mem : θStar ∈ F)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i| ≤ DInf) :
    staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T ≤
      focusVariationRegretBound cfg d GInf D DInf
        (∑ i : Fin d, ∑ t ∈ Finset.Icc 2 T,
          max (focusPrecondWeight cfg (fun s ↦ (convexProjectedFocusOcoRollout cfg F
              (lossGradOracle L) s θ₁).firstMoment i) t -
            focusPrecondWeight cfg (fun s ↦ (convexProjectedFocusOcoRollout cfg F
              (lossGradOracle L) s θ₁).firstMoment i) (t - 1)) 0)
        T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_convex_projected_regret_decomp cfg hcfg hcompact hconvF
    θ₁ θStar hG0 hDInf0 hθStar_mem hconv hdiff hg hdistInf
  have ht1_bound := term1_variation_bound cfg hcfg hG0 hm_bound
    (by simpa [convexProjectedFocusOcoTraj_one] using hdist1) hdistInf
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusVariationRegretBound_def]
  linarith

/-- Unconditional repaired static regret bound for general compact-convex weighted-projected FOCUS
(`convexProjectedFocusOcoTraj`) holding for all admissible trajectories without monotonicity of
`focusPrecondWeight`. -/
theorem convexProjectedFocus_regret_bound_unconditional
    {d : ℕ} (cfg : FocusParams) (hcfg : cfg.IsAdmissible)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcompact : IsCompact F) (hconvF : Convex ℝ F)
    {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) {T : ℕ} {GInf D DInf : ℝ}
    (hG0 : 0 ≤ GInf) (hDInf0 : 0 ≤ DInf)
    (hθStar_mem : θStar ∈ F)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T,
      DifferentiableAt ℝ (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |gradient (L t) (convexProjectedFocusOcoTraj cfg F L θ₁ t) i| ≤ GInf)
    (hdist1 : ‖θ₁ - θStar‖ ≤ D)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      |convexProjectedFocusOcoTraj cfg F L θ₁ t i - θStar i| ≤ DInf) :
    staticRegret L (convexProjectedFocusOcoTraj cfg F L θ₁) θStar T ≤
      focusUnconditionalRegretBound cfg d GInf D DInf T := by
  obtain ⟨hdecomp, hm_bound⟩ := focus_convex_projected_regret_decomp cfg hcfg hcompact hconvF
    θ₁ θStar hG0 hDInf0 hθStar_mem hconv hdiff hg hdistInf
  have ht1_bound := term1_nonneg_bound cfg hcfg hG0 hm_bound
    (by simpa [convexProjectedFocusOcoTraj_one] using hdist1) hdistInf
  dsimp only [focusRegretDecompTail] at hdecomp
  rw [focusUnconditionalRegretBound_def]
  linarith

/-- Unconditional `O(T)` linear static regret bound for any differentiable convex loss sequence
with `‖∇L_t(θ_t)‖_∞ ≤ G_∞` and `‖θ_t - θ^*‖_∞ ≤ D_∞`:
`staticRegret L θ θStar T ≤ (d : ℝ) * GInf * DInf * (T : ℝ)`. -/
theorem focus_regret_bound_linear
    {d : ℕ} {L : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin d)} {θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    {GInf DInf : ℝ} (hG0 : 0 ≤ GInf)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (L t))
    (hdiff : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ (L t) (θ t))
    (hg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |gradient (L t) (θ t) i| ≤ GInf)
    (hdistInf : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, |θ t i - θStar i| ≤ DInf) :
    staticRegret L θ θStar T ≤ (d : ℝ) * GInf * DInf * (T : ℝ) := by
  have hlin := staticRegret_le_sum_gradient_mul hconv hdiff (θStar := θStar)
  have hterm :
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, gradient (L t) (θ t) i * (θ t i - θStar i)) ≤
        ∑ _t ∈ Finset.Icc 1 T, ∑ _i : Fin d, GInf * DInf := by
    refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
    calc
      gradient (L t) (θ t) i * (θ t i - θStar i)
        ≤ |gradient (L t) (θ t) i * (θ t i - θStar i)| := le_abs_self _
      _ = |gradient (L t) (θ t) i| * |θ t i - θStar i| := abs_mul _ _
      _ ≤ GInf * DInf := mul_le_mul (hg t ht i) (hdistInf t ht i) (abs_nonneg _) hG0
  have hconst : (∑ _t ∈ Finset.Icc 1 T, ∑ _i : Fin d, GInf * DInf) =
      (d : ℝ) * GInf * DInf * (T : ℝ) := by
    simp only [Finset.sum_const, Finset.card_fin, Nat.card_Icc, nsmul_eq_mul]
    have hcard : T + 1 - 1 = T := by omega
    rw [hcard]
    ring
  linarith

end RegretBounds

end Papers.arxiv_2501_12243

end
