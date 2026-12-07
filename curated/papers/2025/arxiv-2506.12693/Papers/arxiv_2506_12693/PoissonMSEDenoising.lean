module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12693.PoissonMLDenoising

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalized Squared-Error Compression-Based Denoising under Poisson Noise

This module formalizes the non-asymptotic reconstruction guarantee for compression-based Poisson
denoising via the normalized squared-error surrogate objective $\|c - \frac{1}{\alpha} y\|_2^2$
from Section 3 and Appendix A.5 of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Normalized squared-error Poisson denoising constant and high-probability bounds**
   (`poissonMSEConst`, `poisson_mse_denoising_error_bound`, `poissonMSEDenoiser_error_bound`,
   `poissonMSEDenoiser_error_bound_productMeasure`,
   `openBoxUniformCode_poissonMSEDenoiser_error_bound`): unconditional per-symbol MSE guarantee
   \[
     \frac{1}{n} \|x - \hat{x}(\omega)\|_2^2 \le
       \delta + 4 \sqrt{\ln 2} (\sqrt{1 + \eta} + \sqrt{\eta} + 1) \sqrt{\frac{R}{n \alpha}}
   \]
   holding with probability strictly greater than $1 - 2^{-\eta R + 2}$ for any lossy compression
   code whose codebook lies in the open box $(x_{\min}, x_{\max})^n \subseteq (0, 1)^n$.
2. **Necessity of the codebook open-box constraint**
   (`poissonMSEDenoiser_unconstrained_codebook_counterexample`): an explicit construction on $n = 1$
   with non-singleton signal class $Q \subseteq (1/4, 1/2)^1$ and positive unconstrained codewords
   in $(0, \infty)^1$ showing that omitting the codebook box condition invalidates the claimed
   high-probability error bound.

## Main declarations

* `Papers.arxiv_2506_12693.poissonMSEConst`, `Papers.arxiv_2506_12693.poissonMSEConst_def`:
  rate-concentration multiplier $C = 4 \sqrt{\ln 2} (\sqrt{1 + \eta} + \sqrt{\eta} + 1)$.
* `Papers.arxiv_2506_12693.poisson_mse_denoising_error_bound`,
  `Papers.arxiv_2506_12693.poissonMSEDenoiser_error_bound`,
  `Papers.arxiv_2506_12693.poissonMSEDenoiser_error_bound_productMeasure`,
  `Papers.arxiv_2506_12693.openBoxUniformCode_poissonMSEDenoiser_error_bound`: unconditional
  high-probability per-symbol MSE bounds for Poisson normalized squared-error denoising.
* `Papers.arxiv_2506_12693.poissonMSEDenoiser_unconstrained_codebook_counterexample`:
  counterexample on $(1/4, 1/2)^1$ demonstrating that codebook open-box membership is necessary for
  the surrogate MSE denoiser bound.

## Source correspondence

* Section 3, Theorem 3 (`thm:4`, `main.tex` lines 329–335) and Appendix A.5 (`main.tex` lines
  1324–1403): `poissonMSEConst`, `poisson_mse_denoising_error_bound`,
  `poissonMSEDenoiser_error_bound`, `poissonMSEDenoiser_error_bound_productMeasure`,
  `openBoxUniformCode_poissonMSEDenoiser_error_bound`.

## Formalization Notes

In `arXiv:2506.12693v1`, Section 3 Theorem 3 (`thm:4`, `main.tex` lines 329–335) inherits the
lossy compression setup (`main.tex` line 249) where the decoder $g : \{1, \ldots, 2^R\} \to
\mathbb{R}^n$ is unconstrained outside $(x_{\min}, x_{\max})^n$, whereas Appendix A.5 (`main.tex`
lines 1363–1370) bounds the error-vector weights $w_i = c_i - x_i$ using $|w_i| \le x_{\max}$ and
$\sum_{i=1}^n w_i^2 \alpha x_i \le n \alpha x_{\max}^3$, which requires all codewords $c \in
\mathcal{C}$ to lie in the open box. Theorem
`poissonMSEDenoiser_unconstrained_codebook_counterexample` proves that without `hc : ∀ c ∈
C.codebook, InOpenBox x_min x_max c`, even positive codewords on $Q \subseteq (1/4, 1/2)^1$ allow a
nonzero photon count at small $\alpha$ to pull the normalized MSE minimizer to a distant codeword
with probability $1 - e^{-3/800} > 2^{-\eta R + 2}$. In addition, Appendix A.5 line 1380 assumes
$t_1 \le 3 n x_{\max}^2 \alpha$; when $t_1 > 3 n \alpha$, $(x_{\max} - x_{\min})^2 < 1 < 6 <
C \sqrt{R / (n \alpha)}$ makes the event hold deterministically, so
`poisson_mse_denoising_error_bound` holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Nat NNReal

noncomputable section

/-! ### 1. Constant and concentration helpers for Poisson normalized MSE denoising -/

/-- Rate-concentration constant $C = 4 \sqrt{\ln 2} (\sqrt{1 + \eta} + \sqrt{\eta} + 1)$ in the
Poisson normalized squared-error denoising bound. -/
def poissonMSEConst (η : ℝ) : ℝ :=
  4 * Real.sqrt (Real.log 2) * (Real.sqrt (1 + η) + Real.sqrt η + 1)

/-- Definitional expansion of `poissonMSEConst`. -/
theorem poissonMSEConst_def (η : ℝ) :
    poissonMSEConst η = 4 * Real.sqrt (Real.log 2) * (Real.sqrt (1 + η) + Real.sqrt η + 1) :=
  rfl

private lemma inner_rescaled_poissonObs_sub_eq {n : ℕ} {Ω : Type*} {α : ℝ} (hα : 0 < α)
    (Y : Fin n → Ω → ℕ) (ω : Ω) (x c : EuclideanSpace ℝ (Fin n)) :
    ⟪(1 / α) • poissonObs Y ω - x, c - x⟫_ℝ =
      (1 / α) * ∑ i : Fin n, (c i - x i) * ((Y i ω : ℝ) - α * x i) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, poissonObs_apply,
    RCLike.inner_apply, conj_trivial]
  field_simp [hα.ne']

private lemma abs_inner_rescaled_poissonObs_sub_eq {n : ℕ} {Ω : Type*} {α : ℝ} (hα : 0 < α)
    (Y : Fin n → Ω → ℕ) (ω : Ω) (x c : EuclideanSpace ℝ (Fin n)) :
    |⟪(1 / α) • poissonObs Y ω - x, c - x⟫_ℝ| =
      |∑ i : Fin n, (c i - x i) * ((Y i ω : ℝ) - α * x i)| / α := by
  rw [inner_rescaled_poissonObs_sub_eq hα, abs_mul, abs_of_pos (one_div_pos.mpr hα),
    one_div_mul_eq_div]

private lemma maxAbsWeight_sub_le_one {n : ℕ} {x_min x_max : ℝ}
    (hxmin : 0 < x_min) (hxmax : x_max < 1)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    maxAbsWeight (fun i : Fin n ↦ c i - x i) ≤ 1 := by
  refine maxAbsWeight_le zero_le_one fun i ↦ ?_
  have habs : |c i - x i| < x_max - x_min := by
    rw [abs_sub_comm]
    exact abs_sub_lt_of_inOpenBox hx hc i
  linarith

private lemma poissonWeightedVar_sub_le {n : ℕ} {α x_min x_max : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min) (hxmax : x_max < 1)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    poissonWeightedVar (fun i : Fin n ↦ c i - x i) (fun i ↦ α * x i) ≤ (n : ℝ) * α := by
  rw [poissonWeightedVar_def]
  have hx' := (inOpenBox_iff x_min x_max x).mp hx
  calc
    ∑ i : Fin n, (c i - x i) ^ 2 * (α * x i)
      ≤ ∑ _i : Fin n, 1 * α := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : |c i - x i| ≤ 1 := by
          linarith [abs_sub_lt_of_inOpenBox hc hx i]
        have hsq : (c i - x i) ^ 2 ≤ 1 := by
          rw [← sq_abs (c i - x i)]; nlinarith [abs_nonneg (c i - x i)]
        have hxi_le : x i ≤ 1 := ((hx' i).2.trans hxmax).le
        exact mul_le_mul hsq (by nlinarith)
          (mul_nonneg hα.le (hxmin.trans (hx' i).1).le) zero_le_one
    _ = (n : ℝ) * α := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma mse_sqrt_rate_div_eq {n : ℕ} (hn : 0 < n) {α R γ : ℝ}
    (hα : 0 < α) (hR : 0 ≤ R) (hγ : 0 ≤ γ) :
    2 * Real.sqrt ((n : ℝ) * Real.log 2 * γ * α * R) / ((n : ℝ) * α) =
      2 * Real.sqrt (Real.log 2) * Real.sqrt γ * Real.sqrt (R / ((n : ℝ) * α)) := by
  have hna_pos : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hrew : (n : ℝ) * Real.log 2 * γ * α * R =
      (Real.log 2 * γ) * (R * ((n : ℝ) * α)) := by ring
  have hsqrt_ne : Real.sqrt ((n : ℝ) * α) ≠ 0 := (Real.sqrt_pos.mpr hna_pos).ne'
  rw [hrew, Real.sqrt_mul (mul_nonneg hlog2_nn hγ), Real.sqrt_mul hlog2_nn, Real.sqrt_mul hR]
  calc
    2 * (Real.sqrt (Real.log 2) * Real.sqrt γ * (Real.sqrt R * Real.sqrt ((n : ℝ) * α))) /
        ((n : ℝ) * α)
      = 2 * (Real.sqrt (Real.log 2) * Real.sqrt γ * (Real.sqrt R * Real.sqrt ((n : ℝ) * α))) /
          (Real.sqrt ((n : ℝ) * α) * Real.sqrt ((n : ℝ) * α)) := by
        rw [Real.mul_self_sqrt hna_pos.le]
    _ = 2 * Real.sqrt (Real.log 2) * Real.sqrt γ *
          (Real.sqrt R / Real.sqrt ((n : ℝ) * α)) := by field_simp [hsqrt_ne]
    _ = 2 * Real.sqrt (Real.log 2) * Real.sqrt γ * Real.sqrt (R / ((n : ℝ) * α)) := by
        rw [← Real.sqrt_div hR]

private lemma measureReal_abs_sub_gt_lt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {α x_min x_max R γ : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min) (hxmax : x_max < 1) (hR : 0 < R) (hγ : 0 < γ)
    {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c)
    {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα.le
        (hxmin.trans ((inOpenBox_iff x_min x_max x).mp hx i).1).le⟩) P)
    (ht_le : 2 * Real.sqrt ((n : ℝ) * Real.log 2 * γ * α * R) ≤ 3 * (n : ℝ) * α) :
    let t := 2 * Real.sqrt ((n : ℝ) * Real.log 2 * γ * α * R)
    P.real {ω | t < |∑ i : Fin n, (c i - x i) * ((Y i ω : ℝ) - α * x i)|} <
      2 * (2 : ℝ) ^ (-γ * R) := by
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht_pos : 0 < t := by positivity
  let w : Fin n → ℝ := fun i ↦ c i - x i
  let D : ℝ := poissonWeightedVar w (fun i ↦ α * x i) + maxAbsWeight w * t / 3
  have hσ_nn : 0 ≤ poissonWeightedVar w (fun i ↦ α * x i) :=
    poissonWeightedVar_nonneg w fun i ↦
      mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp hx i).1).le
  have hwM_nn : 0 ≤ maxAbsWeight w := maxAbsWeight_nonneg w
  have hD_nn : 0 ≤ D := by positivity
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · have hwM0 : maxAbsWeight w = 0 := by dsimp [D] at hD0; nlinarith
    have hw0 : ∀ i : Fin n, w i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm ((abs_le_maxAbsWeight w i).trans hwM0.le) (abs_nonneg _))
    have h_empty :
        {ω : Ω | t < |∑ i : Fin n, (c i - x i) * ((Y i ω : ℝ) - α * x i)|} = ∅ := by
      ext ω
      have hsum0 : ∑ i : Fin n, (c i - x i) * ((Y i ω : ℝ) - α * x i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i, w]
      simp [hsum0, ht_pos.not_gt]
    rw [h_empty, measureReal_empty]
    positivity
  · have hch := lemma2_poisson_chernoff_abs_gt_lt hindep hY w ht_pos.le
    refine hch.trans_le ?_
    have hσ_le : poissonWeightedVar w (fun i ↦ α * x i) ≤ (n : ℝ) * α :=
      poissonWeightedVar_sub_le hα hxmin hxmax hx hc
    have hwM_le : maxAbsWeight w ≤ 1 := maxAbsWeight_sub_le_one hxmin hxmax hx hc
    have hD_le : D ≤ 2 * (n : ℝ) * α := by
      have hmul : maxAbsWeight w * t ≤ 1 * (3 * (n : ℝ) * α) :=
        mul_le_mul hwM_le ht_le ht_pos.le zero_le_one
      dsimp [D]; linarith
    have ht_sq : t ^ 2 = 4 * ((n : ℝ) * Real.log 2 * γ * α * R) := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hdiv_ge : Real.log 2 * (γ * R) ≤ t ^ 2 / (2 * D) := by
      have h1 : t ^ 2 / (4 * (n : ℝ) * α) ≤ t ^ 2 / (2 * D) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
      have h2 : t ^ 2 / (4 * (n : ℝ) * α) = Real.log 2 * (γ * R) := by
        rw [ht_sq]; field_simp [hn_pos.ne', hα.ne']
      linarith
    rw [Real.rpow_def_of_pos zero_lt_two]
    gcongr
    change (-t ^ 2) / (2 * D) ≤ Real.log 2 * (-γ * R)
    rw [neg_div]
    linarith [show Real.log 2 * (-γ * R) = -(Real.log 2 * (γ * R)) by ring]

private lemma perSymbolMSE_le_poissonMSE_of_conc {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Type*} (hn : 0 < n) {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q)
    (Y : Fin n → Ω → ℕ) (ω : Ω) {xhat : EuclideanSpace ℝ (Fin n)}
    (hxhat : IsPoissonMSEDenoiser C α (poissonObs Y ω) xhat)
    (hconc₁ : |∑ i : Fin n, (xhat i - x i) * ((Y i ω : ℝ) - α * x i)| ≤
      2 * Real.sqrt ((n : ℝ) * Real.log 2 * (1 + η) * α * C.rate))
    (hconc₂ : |∑ i : Fin n, (C.nearestCodeword x i - x i) * ((Y i ω : ℝ) - α * x i)| ≤
      2 * Real.sqrt ((n : ℝ) * Real.log 2 * η * α * C.rate)) :
    perSymbolMSE n x xhat ≤
      C.distortion + poissonMSEConst η * Real.sqrt (C.rate / ((n : ℝ) * α)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmse_den := (isPoissonMSEDenoiser_iff C α (poissonObs Y ω) xhat).mp hxhat
  have hproj := norm_sub_sq_le_of_norm_sub_sq_le x
    (hmse_den.2 (C.nearestCodeword x) (C.nearestCodeword_mem_codebook x))
  rw [abs_inner_rescaled_poissonObs_sub_eq hα Y ω x xhat,
    abs_inner_rescaled_poissonObs_sub_eq hα Y ω x (C.nearestCodeword x)] at hproj
  let t₁ : ℝ := 2 * Real.sqrt ((n : ℝ) * Real.log 2 * (1 + η) * α * C.rate)
  let t₂ : ℝ := 2 * Real.sqrt ((n : ℝ) * Real.log 2 * η * α * C.rate)
  have hb₁ : |∑ i : Fin n, (xhat i - x i) * ((Y i ω : ℝ) - α * x i)| / α ≤ t₁ / α :=
    div_le_div_of_nonneg_right hconc₁ hα.le
  have hb₂ : |∑ i : Fin n, (C.nearestCodeword x i - x i) * ((Y i ω : ℝ) - α * x i)| / α ≤
      t₂ / α :=
    div_le_div_of_nonneg_right hconc₂ hα.le
  have hnear : ‖C.nearestCodeword x - x‖ ^ 2 ≤ (n : ℝ) * C.distortion := by
    rw [norm_sub_rev]; exact C.norm_sub_nearestCodeword_sq_le_mul_distortion hx
  have hnorm_le : ‖x - xhat‖ ^ 2 ≤ (n : ℝ) * C.distortion + 2 * (t₁ + t₂) / α := by
    rw [norm_sub_rev x xhat]
    linarith [show 2 * (t₁ / α) + 2 * (t₂ / α) = 2 * (t₁ + t₂) / α by ring]
  have hdiv : perSymbolMSE n x xhat ≤
      C.distortion + 2 * (t₁ / ((n : ℝ) * α) + t₂ / ((n : ℝ) * α)) := by
    rw [perSymbolMSE_def]
    calc
      (1 / (n : ℝ)) * ‖x - xhat‖ ^ 2
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * C.distortion + 2 * (t₁ + t₂) / α) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = C.distortion + 2 * (t₁ / ((n : ℝ) * α) + t₂ / ((n : ℝ) * α)) := by
          field_simp [hn_pos.ne', hα.ne']
  refine hdiv.trans ?_
  dsimp [t₁, t₂]
  rw [mse_sqrt_rate_div_eq hn hα C.rate_nonneg (by linarith),
    mse_sqrt_rate_div_eq hn hα C.rate_nonneg hη]
  have hextra : 0 ≤ 4 * Real.sqrt (Real.log 2) * 1 * Real.sqrt (C.rate / ((n : ℝ) * α)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) zero_le_one)
      (Real.sqrt_nonneg _)
  unfold poissonMSEConst
  linarith

/-! ### 2. Main high-probability bounds for Poisson normalized MSE denoising -/

/-- Non-asymptotic high-probability error bound for Poisson normalized squared-error
compression-based denoising: for any signal class $Q \subseteq (x_{\min}, x_{\max})^n$ with
$0 < x_{\min} < x_{\max} < 1$, lossy compression code $C$ for $Q$ whose codebook lies in
$(x_{\min}, x_{\max})^n$, clean signal $x \in Q$, scaling $\alpha > 0$, parameter $\eta \ge 0$, and
independent observations $Y_i \sim \mathrm{Poiss}(\alpha x_i)$, any minimizer
$\hat{x}(\omega) \in \arg\min_{c \in \mathcal{C}} \|c - \frac{1}{\alpha} y(\omega)\|_2^2$ satisfies
\[
  \frac{1}{n} \|x - \hat{x}(\omega)\|_2^2 \le
    \delta + 4 \sqrt{\ln 2} (\sqrt{1 + \eta} + \sqrt{\eta} + 1) \sqrt{\frac{R}{n \alpha}}
\]
with probability strictly greater than $1 - 2^{-\eta R + 2}$. -/
theorem poisson_mse_denoising_error_bound
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q)
    (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp
        (hQ x hx) i).1).le⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsPoissonMSEDenoiser C α (poissonObs Y ω) (xhat ω)) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      P.real {ω | perSymbolMSE n x (xhat ω) ≤
        C.distortion + poissonMSEConst η * Real.sqrt (C.rate / ((n : ℝ) * α))} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Set Ω := {ω | perSymbolMSE n x (xhat ω) ≤
    C.distortion + poissonMSEConst η * Real.sqrt (C.rate / ((n : ℝ) * α))}
  change 1 - (2 : ℝ) ^ (-η * C.rate + 2) < P.real S
  rcases hη.eq_or_lt with rfl | hη_pos
  · calc
      1 - (2 : ℝ) ^ (-(0 : ℝ) * C.rate + 2) = -3 := by norm_num
      _ < 0 := by norm_num
      _ ≤ P.real S := measureReal_nonneg
  rcases C.rate_nonneg.eq_or_lt with hR0 | hR_pos
  · calc
      1 - (2 : ℝ) ^ (-η * C.rate + 2) = -3 := by rw [← hR0]; norm_num
      _ < 0 := by norm_num
      _ ≤ P.real S := measureReal_nonneg
  have hx_box : InOpenBox x_min x_max x := hQ x hx
  let t₁ : ℝ := 2 * Real.sqrt ((n : ℝ) * Real.log 2 * (1 + η) * α * C.rate)
  let t₂ : ℝ := 2 * Real.sqrt ((n : ℝ) * Real.log 2 * η * α * C.rate)
  rcases le_or_gt t₁ (3 * (n : ℝ) * α) with ht₁_le | ht₁_gt
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ht₂_le : t₂ ≤ 3 * (n : ℝ) * α := by
      refine le_trans ?_ ht₁_le
      dsimp [t₁, t₂]; gcongr; linarith
    let xtilde : EuclideanSpace ℝ (Fin n) := C.nearestCodeword x
    have hxtilde_box : InOpenBox x_min x_max xtilde :=
      hc xtilde (C.nearestCodeword_mem_codebook x)
    let B₁ : C.Index → Set Ω := fun idx ↦
      {ω | t₁ < |∑ i : Fin n, (C.decode idx i - x i) * ((Y i ω : ℝ) - α * x i)|}
    let F₁ : Set Ω := ⋃ idx ∈ (Finset.univ : Finset C.Index), B₁ idx
    let F₂ : Set Ω :=
      {ω | t₂ < |∑ i : Fin n, (xtilde i - x i) * ((Y i ω : ℝ) - α * x i)|}
    have hsub_compl : (F₁ ∪ F₂)ᶜ ⊆ S := by
      intro ω hω
      simp only [F₁, F₂, B₁, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_univ, exists_true_left, not_or, not_exists, not_lt,
        Set.mem_ofPred_eq] at hω
      obtain ⟨hω₁, hω₂⟩ := hω
      have hmse_den := (isPoissonMSEDenoiser_iff C α (poissonObs Y ω) (xhat ω)).mp (hxhat ω)
      rcases (mem_codebook_iff C).mp hmse_den.1 with ⟨idx_hat, hidx_hat⟩
      have hc₁ : |∑ i : Fin n, (xhat ω i - x i) * ((Y i ω : ℝ) - α * x i)| ≤ t₁ := by
        simpa [hidx_hat] using hω₁ idx_hat
      exact perSymbolMSE_le_poissonMSE_of_conc hn hα hη_pos.le hx C Y ω (hxhat ω) hc₁ hω₂
    have hB₁_lt : ∀ idx : C.Index, P.real (B₁ idx) < 2 * (2 : ℝ) ^ (-(1 + η) * C.rate) :=
      fun idx ↦ measureReal_abs_sub_gt_lt hn hα hxmin hxmax hR_pos (by linarith : 0 < 1 + η)
        hx_box (hc (C.decode idx) (C.decode_mem_codebook idx)) hindep hY ht₁_le
    have hF₁_lt : P.real F₁ < 2 * (2 : ℝ) ^ (-η * C.rate) := by
      calc
        P.real F₁ ≤ ∑ idx ∈ (Finset.univ : Finset C.Index), P.real (B₁ idx) :=
          measureReal_biUnion_finset_le Finset.univ B₁
        _ < ∑ _idx ∈ (Finset.univ : Finset C.Index), 2 * (2 : ℝ) ^ (-(1 + η) * C.rate) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun idx _ ↦ hB₁_lt idx
        _ = (Fintype.card C.Index : ℝ) * (2 * (2 : ℝ) ^ (-(1 + η) * C.rate)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ C.rate * (2 * (2 : ℝ) ^ (-(1 + η) * C.rate)) :=
          mul_le_mul_of_nonneg_right C.card_le (by positivity)
        _ = 2 * ((2 : ℝ) ^ C.rate * (2 : ℝ) ^ (-(1 + η) * C.rate)) := by ring
        _ = 2 * (2 : ℝ) ^ (-η * C.rate) := by
          rw [← Real.rpow_add zero_lt_two]; congr 2; ring
    have hF₂_lt : P.real F₂ < 2 * (2 : ℝ) ^ (-η * C.rate) :=
      measureReal_abs_sub_gt_lt hn hα hxmin hxmax hR_pos hη_pos hx_box hxtilde_box
        hindep hY ht₂_le
    have hfour_eq : 4 * (2 : ℝ) ^ (-η * C.rate) = (2 : ℝ) ^ (-η * C.rate + 2) := by
      rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
    have hunion_lt : P.real (F₁ ∪ F₂) < (2 : ℝ) ^ (-η * C.rate + 2) :=
      (measureReal_union_le F₁ F₂).trans_lt (by linarith)
    have hprob : 1 ≤ P.real (F₁ ∪ F₂)ᶜ + P.real (F₁ ∪ F₂) := by
      calc
        (1 : ℝ) = P.real Set.univ := by simp
        _ = P.real ((F₁ ∪ F₂)ᶜ ∪ (F₁ ∪ F₂)) := by rw [Set.compl_union_self]
        _ ≤ P.real (F₁ ∪ F₂)ᶜ + P.real (F₁ ∪ F₂) := measureReal_union_le _ _
    have hS_ge : P.real (F₁ ∪ F₂)ᶜ ≤ P.real S := measureReal_mono hsub_compl
    linarith
  · have hS_univ : S = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hna_pos : 0 < (n : ℝ) * α := mul_pos hn_pos hα
      have hmse_den := (isPoissonMSEDenoiser_iff C α (poissonObs Y ω) (xhat ω)).mp (hxhat ω)
      have hxhat_box : InOpenBox x_min x_max (xhat ω) := hc (xhat ω) hmse_den.1
      have hmse_le_one : perSymbolMSE n x (xhat ω) ≤ 1 := by
        rw [perSymbolMSE_def]
        have hbox_lt : (x_max - x_min) ^ 2 ≤ 1 := by nlinarith
        calc
          (1 / (n : ℝ)) * ‖x - xhat ω‖ ^ 2
            ≤ (1 / (n : ℝ)) * ((n : ℝ) * (x_max - x_min) ^ 2) :=
              mul_le_mul_of_nonneg_left (norm_sub_sq_le_of_inOpenBox h_lt hx_box hxhat_box)
                (by positivity)
          _ = (x_max - x_min) ^ 2 := by field_simp [hn_pos.ne']
          _ ≤ 1 := hbox_lt
      have hthree_lt : 3 < t₁ / ((n : ℝ) * α) := (lt_div_iff₀ hna_pos).mpr (by linarith)
      dsimp [t₁] at hthree_lt
      rw [mse_sqrt_rate_div_eq hn hα hR_pos.le (by linarith)] at hthree_lt
      have hextra_nn :
          0 ≤ 4 * Real.sqrt (Real.log 2) * (Real.sqrt η + 1) *
            Real.sqrt (C.rate / ((n : ℝ) * α)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (add_nonneg (Real.sqrt_nonneg _) zero_le_one)) (Real.sqrt_nonneg _)
      unfold poissonMSEConst
      linarith [C.distortion_nonneg]
    rw [hS_univ]
    simp only [probReal_univ]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-η * C.rate + 2)]

/-- Specialization of `poisson_mse_denoising_error_bound` to the concrete Poisson normalized MSE
denoiser `C.poissonMSEDenoiser`. -/
theorem poissonMSEDenoiser_error_bound
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q)
    (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η)
    {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp
        (hQ x hx) i).1).le⟩) P) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      P.real {ω | perSymbolMSE n x (C.poissonMSEDenoiser α (poissonObs Y ω)) ≤
        C.distortion + poissonMSEConst η * Real.sqrt (C.rate / ((n : ℝ) * α))} :=
  poisson_mse_denoising_error_bound hn hxmin h_lt hxmax hQ hx C hc hα hη hindep hY fun ω ↦
    C.isPoissonMSEDenoiser_poissonMSEDenoiser α (poissonObs Y ω)

/-- Product-space instantiation of `poissonMSEDenoiser_error_bound` on
$(\mathrm{Fin}\, n \to \mathbb{N}, \mathrm{poissonProductMeasure})$. -/
theorem poissonMSEDenoiser_error_bound_productMeasure
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q)
    (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      (poissonProductMeasure hα.le x
        (fun i ↦ (hxmin.trans ((inOpenBox_iff x_min x_max x).mp (hQ x hx) i).1).le)).real
        {ω | perSymbolMSE n x (C.poissonMSEDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          C.distortion + poissonMSEConst η * Real.sqrt (C.rate / ((n : ℝ) * α))} :=
  poissonMSEDenoiser_error_bound hn hxmin h_lt hxmax hQ hx C hc hα hη
    (iIndepFun_eval_poissonProductMeasure hα.le x _)
    (hasLaw_eval_poissonProductMeasure hα.le x _)

/-- Non-vacuity specialization of `poissonMSEDenoiser_error_bound_productMeasure` to the concrete
$m$-level uniform scalar quantizer `openBoxUniformCode` with $m \ge 2$ and $n \ge 1$. -/
theorem openBoxUniformCode_poissonMSEDenoiser_error_bound
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : InOpenBox x_min x_max x)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    1 - (2 : ℝ) ^ (-η * ((n : ℝ) * Real.logb 2 (m : ℝ)) + 2) <
      (poissonProductMeasure hα.le x
        (fun i ↦ (hxmin.trans ((inOpenBox_iff x_min x_max x).mp hx i).1).le)).real
        {ω | perSymbolMSE n x
          ((openBoxUniformCode n (by omega : 1 ≤ m) h_lt).poissonMSEDenoiser α
            (poissonObs (fun i ω ↦ ω i) ω)) ≤
          (x_max - x_min) ^ 2 / (4 * (m : ℝ) ^ 2) +
            poissonMSEConst η *
              Real.sqrt (((n : ℝ) * Real.logb 2 (m : ℝ)) / ((n : ℝ) * α))} :=
  poissonMSEDenoiser_error_bound_productMeasure (Q := {q | InOpenBox x_min x_max q})
    hn hxmin h_lt hxmax (fun _ hq ↦ hq) hx
    (openBoxUniformCode n (by omega : 1 ≤ m) h_lt)
    (inOpenBox_codebook_openBoxUniformCode n (by omega : 1 ≤ m) h_lt) hα hη

/-! ### 3. Counterexample without the codebook open-box constraint -/

private def mseCExBase : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (3 / 8 : ℝ))

private def mseCExSpike : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (3 / 8 + 100 : ℝ))

private def mseCExDecode (idx : Fin (2 ^ 24)) : EuclideanSpace ℝ (Fin 1) :=
  match idx.1 with
  | 0 => mseCExBase
  | 1 => mseCExSpike
  | k => WithLp.toLp 2 (fun _ ↦ (3 / 8 : ℝ) - (k : ℝ) / (8 * (2 ^ 24 : ℝ)))

private lemma mseCExDecode_injective : Function.Injective mseCExDecode := by
  intro i j h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  have htail : ∀ k : ℕ, (3 / 8 : ℝ) - ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 24 : ℝ)) < 3 / 8 := fun k ↦ by
    have : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 24 : ℝ)) := by positivity
    linarith
  rcases hi : i.1 with _ | _ | k <;> rcases hj : j.1 with _ | _ | m
  · exact Fin.ext (by omega)
  · simp [mseCExDecode, hi, hj, mseCExBase, mseCExSpike] at h0
  · simp only [mseCExDecode, hi, hj, mseCExBase, WithLp.ofLp_toLp] at h0
    linarith [htail m]
  · simp [mseCExDecode, hi, hj, mseCExBase, mseCExSpike] at h0
  · exact Fin.ext (by omega)
  · simp only [mseCExDecode, hi, hj, mseCExSpike, WithLp.ofLp_toLp] at h0
    linarith [htail m]
  · simp only [mseCExDecode, hi, hj, mseCExBase, WithLp.ofLp_toLp] at h0
    linarith [htail k]
  · simp only [mseCExDecode, hi, hj, mseCExSpike, WithLp.ofLp_toLp] at h0
    linarith [htail k]
  · simp only [mseCExDecode, hi, hj, WithLp.ofLp_toLp] at h0
    have hcast : ((k + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by linarith
    exact Fin.ext (by have := Nat.cast_injective hcast; omega)

private def mseCExClass : Set (EuclideanSpace ℝ (Fin 1)) :=
  {q | q 0 = 3 / 8 ∨ q 0 = 7 / 16}

private def mseCExCode : LossyCompressionCode 1 mseCExClass :=
  LossyCompressionCode.ofBitRate 1 24 mseCExClass
    (fun _ ↦ ⟨0, by positivity⟩) mseCExDecode (1 / 256) (by norm_num) fun q hq ↦ by
      rw [norm_sub_sq_eq_sum, Fin.sum_univ_one]
      rcases hq with h | h <;> norm_num [mseCExDecode, mseCExBase, h]

private lemma perSymbolMSE_mseCExSpike :
    perSymbolMSE 1 mseCExBase mseCExSpike = 10000 := by
  rw [perSymbolMSE_def, norm_sub_sq_eq_sum, Fin.sum_univ_one]
  norm_num [mseCExBase, mseCExSpike]

private lemma mseCExSpike_loss_lt {c : EuclideanSpace ℝ (Fin 1)} {ω : Fin 1 → ℕ}
    (hc_le : c 0 ≤ 3 / 8) (hω : 1 ≤ ω 0) :
    ‖mseCExSpike - (1 / (1 / 100 : ℝ)) • poissonObs (fun i ω ↦ ω i) ω‖ ^ 2 <
      ‖c - (1 / (1 / 100 : ℝ)) • poissonObs (fun i ω ↦ ω i) ω‖ ^ 2 := by
  rw [norm_sub_sq_eq_sum, norm_sub_sq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [mseCExSpike, PiLp.smul_apply, smul_eq_mul, poissonObs_apply]
  have hω_real : (1 : ℝ) ≤ (ω 0 : ℝ) := by exact_mod_cast hω
  nlinarith

private lemma mseCEx_bound_lt_1000 :
    mseCExCode.distortion +
      poissonMSEConst (1 / 2) * Real.sqrt (mseCExCode.rate / ((1 : ℝ) * (1 / 100 : ℝ))) < 1000 := by
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hsqrt_log2_lt : Real.sqrt (Real.log 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hsqrt_eta_lt : Real.sqrt (1 + (1 / 2 : ℝ)) + Real.sqrt (1 / 2 : ℝ) + 1 < 4 := by
    have h1 : Real.sqrt (1 + (1 / 2 : ℝ)) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : Real.sqrt (1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hconst_lt : poissonMSEConst (1 / 2) < 16 := by
    unfold poissonMSEConst
    nlinarith [Real.sqrt_nonneg (Real.log 2), Real.sqrt_nonneg (1 + (1 / 2 : ℝ)),
      Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hrate_sqrt_lt :
      Real.sqrt (mseCExCode.rate / ((1 : ℝ) * (1 / 100 : ℝ))) < 50 := by
    change Real.sqrt (((24 : ℕ) : ℝ) / ((1 : ℝ) * (1 / 100 : ℝ))) < 50
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  change (1 / 256 : ℝ) + _ < 1000
  have hconst_nn : 0 ≤ poissonMSEConst (1 / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one)
  nlinarith [Real.sqrt_nonneg (mseCExCode.rate / ((1 : ℝ) * (1 / 100 : ℝ)))]

/-- Explicit counterexample on $n = 1$ demonstrating that codebook open-box membership is necessary
for `poisson_mse_denoising_error_bound`: there exist a non-singleton signal class
$Q \subseteq (1/4, 1/2)^1$, clean signal $x \in Q$, and injective $2^{24}$-codeword compression
code $C$ at rate $R = 24$ with exact worst-case distortion $\delta = 1/256$ whose codewords have
strictly positive coordinates in $(0, \infty)^1$ (but do not all lie in $(1/4, 1/2)^1$) such that
for $\alpha = 1/100$ and $\eta = 1/2 \in (0, 1)$, the event
$\|x - \hat{x}(\omega)\|_2^2 \le \delta + C(\eta)\sqrt{R / \alpha}$ has probability at most
$800 / 803 < 1023 / 1024 = 1 - 2^{-\eta R + 2}$. -/
theorem poissonMSEDenoiser_unconstrained_codebook_counterexample :
    ∃ (x_min x_max : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 1)))
      (x : EuclideanSpace ℝ (Fin 1)) (C : LossyCompressionCode 1 Q)
      (α η : ℝ) (hα : 0 ≤ α) (hx_nn : ∀ i : Fin 1, 0 ≤ x i),
      0 < x_min ∧ x_min < x_max ∧ x_max < 1 ∧
      (∀ q ∈ Q, InOpenBox x_min x_max q) ∧ x ∈ Q ∧ (∃ q ∈ Q, q ≠ x) ∧
      Function.Injective C.decode ∧
      (∃ q ∈ Q, perSymbolMSE 1 q (C.decode (C.encode q)) = C.distortion) ∧
      (∀ c ∈ C.codebook, ∀ i : Fin 1, 0 < c i) ∧
      0 < α ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (poissonProductMeasure hα x hx_nn).real
        {ω | perSymbolMSE 1 x
          (C.poissonMSEDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          C.distortion +
            poissonMSEConst η * Real.sqrt (C.rate / ((1 : ℝ) * α))} ≤ 800 / 803 ∧
      1 - (2 : ℝ) ^ (-η * C.rate + 2) = 1023 / 1024 ∧
      (poissonProductMeasure hα x hx_nn).real
        {ω | perSymbolMSE 1 x
          (C.poissonMSEDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          C.distortion +
            poissonMSEConst η * Real.sqrt (C.rate / ((1 : ℝ) * α))} <
        1 - (2 : ℝ) ^ (-η * C.rate + 2) := by
  let α₀ : ℝ := (1 : ℝ) / 100
  let yObs : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) := poissonObs fun i ω ↦ ω i
  have hα : 0 ≤ α₀ := by norm_num [α₀]
  have hx_nn : ∀ i : Fin 1, 0 ≤ mseCExBase i := fun _ ↦ by simp [mseCExBase]; norm_num
  have hprob_le :
      (poissonProductMeasure hα mseCExBase hx_nn).real
        {ω | perSymbolMSE 1 mseCExBase (mseCExCode.poissonMSEDenoiser α₀ (yObs ω)) ≤
          mseCExCode.distortion +
            poissonMSEConst (1 / 2) *
              Real.sqrt (mseCExCode.rate / ((1 : ℝ) * α₀))} ≤ 800 / 803 := by
    have hsub :
        {ω : Fin 1 → ℕ | perSymbolMSE 1 mseCExBase (mseCExCode.poissonMSEDenoiser α₀ (yObs ω)) ≤
          mseCExCode.distortion +
            poissonMSEConst (1 / 2) * Real.sqrt (mseCExCode.rate / ((1 : ℝ) * α₀))} ⊆
          {(0 : Fin 1 → ℕ)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      rw [Set.mem_singleton_iff]
      rcases Nat.eq_zero_or_pos (ω 0) with hω0 | hω1
      · ext i; rw [Fin.eq_zero i, hω0]; rfl
      exfalso
      generalize hxhat : mseCExCode.poissonMSEDenoiser α₀ (yObs ω) = xhat at hω
      have hden : xhat ∈ mseCExCode.codebook ∧ ∀ c ∈ mseCExCode.codebook,
          ‖xhat - (1 / α₀) • yObs ω‖ ^ 2 ≤ ‖c - (1 / α₀) • yObs ω‖ ^ 2 := by
        rw [← isPoissonMSEDenoiser_iff, ← hxhat]
        exact LossyCompressionCode.isPoissonMSEDenoiser_poissonMSEDenoiser mseCExCode α₀ (yObs ω)
      have hspike_mem : mseCExSpike ∈ mseCExCode.codebook := ⟨⟨1, by norm_num⟩, rfl⟩
      rcases (mem_codebook_iff mseCExCode).mp hden.1 with ⟨idx, hidx⟩
      rcases hidx_val : idx.1 with _ | _ | k
      · have hxhat_le : xhat 0 ≤ 3 / 8 := by
          rw [← hidx]; change mseCExDecode idx 0 ≤ 3 / 8
          simp [mseCExDecode, hidx_val, mseCExBase]
        linarith [mseCExSpike_loss_lt hxhat_le hω1, hden.2 mseCExSpike hspike_mem]
      · have hspike : xhat = mseCExSpike := by
          rw [← hidx]; change mseCExDecode idx = mseCExSpike
          simp [mseCExDecode, hidx_val]
        have hmse : perSymbolMSE 1 mseCExBase xhat = 10000 := by
          rw [hspike, perSymbolMSE_mseCExSpike]
        linarith [show mseCExCode.distortion +
          poissonMSEConst (1 / 2) * Real.sqrt (mseCExCode.rate / ((1 : ℝ) * α₀)) < 1000 from
          mseCEx_bound_lt_1000]
      · have hxhat_le : xhat 0 ≤ 3 / 8 := by
          rw [← hidx]; change mseCExDecode idx 0 ≤ 3 / 8
          simp only [mseCExDecode, hidx_val, WithLp.ofLp_toLp]
          have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 24 : ℝ)) := by positivity
          linarith
        linarith [mseCExSpike_loss_lt hxhat_le hω1, hden.2 mseCExSpike hspike_mem]
    refine (measureReal_mono hsub
      (measure_ne_top (poissonProductMeasure hα mseCExBase hx_nn) _)).trans ?_
    let r : ℝ≥0 := ⟨α₀ * (3 / 8), mul_nonneg hα (by norm_num)⟩
    have hsing :
        (poissonProductMeasure hα mseCExBase hx_nn).real {(0 : Fin 1 → ℕ)} =
          Real.exp (-(3 / 800 : ℝ)) := by
      have hset : {(0 : Fin 1 → ℕ)} = (fun ω : Fin 1 → ℕ ↦ ω 0) ⁻¹' {0} := by
        ext ω; simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; rw [Fin.eq_zero i, h]; rfl⟩
      rw [measureReal_def, hset,
        ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton 0),
        (hasLaw_eval_poissonProductMeasure hα mseCExBase hx_nn 0).map_eq, ← measureReal_def]
      have hr_eq : (⟨α₀ * mseCExBase 0, mul_nonneg hα (hx_nn 0)⟩ : ℝ≥0) = r := by
        ext; simp [mseCExBase, r]
      have hr_val : (r : ℝ) = 3 / 800 := by change α₀ * (3 / 8) = 3 / 800; norm_num [α₀]
      rw [hr_eq, poissonMeasure_real_singleton, hr_val]; norm_num
    rw [hsing, Real.exp_neg]
    have hexp_ge : (803 / 800 : ℝ) ≤ Real.exp (3 / 800) := by
      linarith [Real.add_one_le_exp (3 / 800 : ℝ)]
    exact (inv_anti₀ (by norm_num) hexp_ge).trans_eq (by norm_num)
  have hrhs_eq : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ) * mseCExCode.rate + 2) = 1023 / 1024 := by
    simp only [mseCExCode, LossyCompressionCode.ofBitRate_rate]
    rw [show -(1 / 2 : ℝ) * ((24 : ℕ) : ℝ) + 2 = (-10 : ℝ) by norm_num]; norm_num
  refine ⟨1 / 4, 1 / 2, mseCExClass, mseCExBase, mseCExCode, α₀, 1 / 2, hα, hx_nn,
    by norm_num, by norm_num, by norm_num, ?_, Or.inl rfl, ?_, mseCExDecode_injective,
    ?_, ?_, by norm_num [α₀], ⟨by norm_num, by norm_num⟩,
    hprob_le, hrhs_eq, by linarith⟩
  · intro q hq; rw [inOpenBox_iff]; intro i; fin_cases i
    rcases hq with h | h <;> simp [h] <;> norm_num
  · refine ⟨WithLp.toLp 2 (fun _ ↦ (7 / 16 : ℝ)), Or.inr rfl, fun h_eq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h_eq
    simp [mseCExBase] at h0; linarith
  · refine ⟨WithLp.toLp 2 (fun _ ↦ (7 / 16 : ℝ)), Or.inr rfl, ?_⟩
    rw [perSymbolMSE_def, norm_sub_sq_eq_sum, Fin.sum_univ_one]
    simp [mseCExCode, mseCExDecode, mseCExBase]; norm_num
  · intro c hc_mem i; fin_cases i
    rcases (mem_codebook_iff mseCExCode).mp hc_mem with ⟨idx, rfl⟩
    change 0 < mseCExDecode idx 0
    rcases hidx : idx.1 with _ | _ | k
    · simp [mseCExDecode, hidx, mseCExBase]
    · simp [mseCExDecode, hidx, mseCExSpike]; norm_num
    · simp only [mseCExDecode, hidx, WithLp.ofLp_toLp]
      have hlt : ((k + 2 : ℕ) : ℝ) < (2 ^ 24 : ℝ) := by
        have : k + 2 < 2 ^ 24 := by omega
        exact_mod_cast this
      have hdiv : ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 24 : ℝ)) < 1 / 8 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith

end

end Papers.arxiv_2506_12693

end
