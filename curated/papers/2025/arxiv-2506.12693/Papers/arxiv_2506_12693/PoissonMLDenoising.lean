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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2506_12693.Defs
public import Papers.arxiv_2506_12693.PoissonChernoff
public import Papers.arxiv_2506_12693.PoissonKL

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Compression-Based Maximum Likelihood Denoising under Poisson Noise

This module formalizes Section 3 (Theorem 2) and Appendix A.4 of Ali Zafari, Xi Chen, and Shirin
Jalali, *Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms: `poissonObs`, `poissonProductMeasure`,
the multi-codeword uniform quantizer `openBoxUniformCode`, the high-probability bounds
`poisson_ml_denoising_sharp_error_bound`, `poisson_ml_denoising_error_bound`,
`poissonMLDenoiser_error_bound`, `poissonMLDenoiser_error_bound_productMeasure`, and
`openBoxUniformCode_poissonMLDenoiser_error_bound`, and the counterexamples
`poissonMLDenoiser_printed_C1_counterexample` and
`poissonMLDenoiser_unconstrained_codebook_counterexample`.

## Source correspondence

* Section 3, Theorem 2 (`thm:2`, `main.tex` lines 321–326) and Appendix A.4 (`main.tex` lines
  1235–1319): `poissonObs`, `poissonProductMeasure`, `poissonMLConst1`, `poissonMLConst2`,
  `poissonMLSharpConst1`, `poissonMLSharpConst2`, `poisson_ml_denoising_sharp_error_bound`,
  `poisson_ml_denoising_error_bound`, `poissonMLDenoiser_error_bound`,
  `poissonMLDenoiser_error_bound_productMeasure`.

## Formalization Notes

In `arXiv:2506.12693v1`, Theorem 2 (`main.tex` lines 321–326) and Appendix A.4 (`main.tex` lines
1235–1319) require two clarifications: (1) Section 3 line 249 allows unrestricted decoders, whereas
`eq:ML-Poiss` evaluates $\log c_i$ and Appendix A.4 lines 1248–1294 applies open-box KL bounds and
$|\log(1 / c_i)| \le \log(1 / x_{\min})$ to all $c \in \mathcal{C}$, so we include
`hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c` (instantiated on `openBoxUniformCode`; necessity
shown by `poissonMLDenoiser_unconstrained_codebook_counterexample`);
(2) Appendix A.4 line 1276 omits Lemma 1's factor $1/2$ and Section 3 line 322 prints
$C_1 = x_{\max}^5 / x_{\min}^2$ and
$C_2 = (x_{\max}^2 / x_{\min}^3) \beta \sqrt{4 / \ln 2} (\sqrt{1 + \eta} + \sqrt{\eta})$. Dividing
Lemma 1's vector KL bounds by $\frac{x_{\min}^2}{2 x_{\max}^3} \alpha n$ gives
$C_1 = x_{\max}^5 / x_{\min}^5$ (`poissonMLConst1`) and
$C_2 = \frac{2 x_{\max}^3}{x_{\min}^2} \beta \sqrt{4 / \ln 2} (\sqrt{1 + \eta} + \sqrt{\eta})$
(`poissonMLConst2`), while sharp Taylor KL bounds give $x_{\max}^3 / x_{\min}^3$ and
$\frac{2 x_{\max}^2}{x_{\min}} \beta \sqrt{4 / \ln 2} (\sqrt{1 + \eta} + \sqrt{\eta})$. Since
$x_{\max}^5 / x_{\min}^2 = 1/2 < 1$ at $x_{\min} = 1/4, x_{\max} = 1/2$, the printed constants fail
for large $\alpha$ (`poissonMLDenoiser_printed_C1_counterexample`). When $t_1 > 3 n \alpha \beta$
(outside line 1306), $(x_{\max} - x_{\min})^2$ is dominated by the rate term, so Theorem 2 holds
unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace Nat NNReal

noncomputable section

/-! ### 1. Poisson count observation carrier and canonical product space -/

/-- Euclidean vector embedding $y(\omega) = (Y_1(\omega), \ldots, Y_n(\omega)) \in \mathbb{R}^n$ of
count random variables $Y : \mathrm{Fin}\, n \to \Omega \to \mathbb{N}$. -/
def poissonObs {n : ℕ} {Ω : Type*} (Y : Fin n → Ω → ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ))

/-- Definitional expansion of `poissonObs`. -/
theorem poissonObs_def {n : ℕ} {Ω : Type*} (Y : Fin n → Ω → ℕ) (ω : Ω) :
    poissonObs Y ω = WithLp.toLp 2 (fun i ↦ (Y i ω : ℝ)) := rfl

/-- Coordinatewise evaluation of `poissonObs`. -/
@[simp, grind =]
theorem poissonObs_apply {n : ℕ} {Ω : Type*} (Y : Fin n → Ω → ℕ) (ω : Ω) (i : Fin n) :
    poissonObs Y ω i = (Y i ω : ℝ) := rfl

/-- Canonical $n$-dimensional product Poisson probability measure
$\bigotimes_{i=1}^n \mathrm{Poiss}(\alpha x_i)$ on $\mathrm{Fin}\, n \to \mathbb{N}$. -/
def poissonProductMeasure {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i) : Measure (Fin n → ℕ) :=
  Measure.pi fun i : Fin n ↦ poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩

/-- Definitional expansion of `poissonProductMeasure`. -/
theorem poissonProductMeasure_def {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i) :
    poissonProductMeasure hα x hx =
      Measure.pi fun i : Fin n ↦ poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩ := rfl

private lemma instProbPoisson (r : ℝ≥0) : IsProbabilityMeasure (poissonMeasure r) :=
  (hasSum_one_poissonMeasure r).isProbabilityMeasure_sum_dirac (fun _ ↦ by positivity)

/-- `poissonProductMeasure` is a probability measure on $\mathrm{Fin}\, n \to \mathbb{N}$. -/
instance isProbabilityMeasure_poissonProductMeasure {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i) :
    IsProbabilityMeasure (poissonProductMeasure hα x hx) :=
  @Measure.pi.instIsProbabilityMeasure (Fin n) _ _ _
    (fun i : Fin n ↦ poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩)
    (fun i ↦ instProbPoisson ⟨α * x i, mul_nonneg hα (hx i)⟩)

/-- Coordinate count projections $\omega \mapsto \omega_i$ are mutually independent under
`poissonProductMeasure`. -/
theorem iIndepFun_eval_poissonProductMeasure {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ ω i) (poissonProductMeasure hα x hx) := by
  have hprob := fun i : Fin n ↦ instProbPoisson ⟨α * x i, mul_nonneg hα (hx i)⟩
  simpa [poissonProductMeasure] using (@iIndepFun_pi (Fin n) _ (fun _ ↦ ℕ) _
    (fun i : Fin n ↦ poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩) hprob
    (fun _ ↦ ℕ) _ (fun _ ↦ id) (fun _ ↦ aemeasurable_id))

/-- Each coordinate count projection $\omega \mapsto \omega_i$ has law
$\mathrm{Poiss}(\alpha x_i)$ under `poissonProductMeasure`. -/
theorem hasLaw_eval_poissonProductMeasure {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i : Fin n, 0 ≤ x i) (i : Fin n) :
    HasLaw (fun (ω : Fin n → ℕ) ↦ ω i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα (hx i)⟩) (poissonProductMeasure hα x hx) := by
  have hprob := fun j : Fin n ↦ instProbPoisson ⟨α * x j, mul_nonneg hα (hx j)⟩
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (@MeasureTheory.measurePreserving_eval (Fin n) (fun _ ↦ ℕ) _ _
      (fun j : Fin n ↦ poissonMeasure ⟨α * x j, mul_nonneg hα (hx j)⟩) hprob i).map_eq⟩

/-! ### 2. Multi-codeword box-constrained uniform scalar quantizer -/

private lemma midpoint_in_Ioo {m : ℕ} (hm : 1 ≤ m) {x_min x_max : ℝ}
    (h_lt : x_min < x_max) (b : Fin m) :
    x_min < x_min + ((2 * (b : ℝ) + 1) / (2 * (m : ℝ))) * (x_max - x_min) ∧
      x_min + ((2 * (b : ℝ) + 1) / (2 * (m : ℝ))) * (x_max - x_min) < x_max := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hb_lt : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt b.isLt
  have hdiff : 0 < x_max - x_min := sub_pos.mpr h_lt
  have hfrac_pos : 0 < (2 * (b : ℝ) + 1) / (2 * (m : ℝ)) := by positivity
  have hfrac_lt : (2 * (b : ℝ) + 1) / (2 * (m : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sq_sub_midpoint_le {m : ℕ} (hm : 1 ≤ m) {x_min x_max t : ℝ}
    (h_lt : x_min < x_max) (ht1 : x_min < t) (ht2 : t < x_max) :
    let k : ℕ := min (m - 1) ⌊(t - x_min) / (x_max - x_min) * (m : ℝ)⌋₊
    (t - (x_min + ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * (x_max - x_min))) ^ 2 ≤
      (x_max - x_min) ^ 2 / (4 * (m : ℝ) ^ 2) := by
  intro k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hdiff : 0 < x_max - x_min := sub_pos.mpr h_lt
  let u : ℝ := (t - x_min) / (x_max - x_min) * (m : ℝ)
  have hu_pos : 0 < u := mul_pos (div_pos (sub_pos.mpr ht1) hdiff) hm_pos
  have hu_lt : u < (m : ℝ) := by
    have hdiv : (t - x_min) / (x_max - x_min) < 1 := (div_lt_one hdiff).mpr (by linarith)
    dsimp [u]; nlinarith
  have hk_eq : k = ⌊u⌋₊ :=
    Nat.min_eq_right (Nat.le_sub_one_of_lt ((Nat.floor_lt hu_pos.le).mpr hu_lt))
  have ht_eq : t = x_min + (u / (m : ℝ)) * (x_max - x_min) := by
    dsimp [u]; field_simp [hdiff.ne', hm_pos.ne']; ring
  have hsub : t - (x_min + ((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) * (x_max - x_min)) =
      ((2 * u - (2 * (⌊u⌋₊ : ℝ) + 1)) / (2 * (m : ℝ))) * (x_max - x_min) := by
    rw [hk_eq, ht_eq]; field_simp [hm_pos.ne']; ring
  have hnum_sq : (2 * u - (2 * (⌊u⌋₊ : ℝ) + 1)) ^ 2 ≤ 1 := by
    nlinarith [Nat.floor_le hu_pos.le, Nat.lt_floor_add_one u]
  rw [hsub, mul_pow, div_pow]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_sq (by positivity))
    (sq_nonneg _)).trans_eq (by ring)

/-- Concrete $m$-level coordinatewise midpoint uniform scalar quantizer on the open box
$Q = (x_{\min}, x_{\max})^n$, with index type $\mathrm{Fin}\, n \to \mathrm{Fin}\, m$, rate
$n \log_2 m$, and worst-case per-symbol MSE distortion $(x_{\max} - x_{\min})^2 / (4 m^2)$. -/
def openBoxUniformCode (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {x_min x_max : ℝ} (h_lt : x_min < x_max) :
    LossyCompressionCode n {x | InOpenBox x_min x_max x} where
  Index := Fin n → Fin m
  fintypeIndex := inferInstance
  nonemptyIndex := ⟨fun _ ↦ ⟨0, lt_of_lt_of_le zero_lt_one hm⟩⟩
  encode x i := ⟨min (m - 1) ⌊(x i - x_min) / (x_max - x_min) * (m : ℝ)⌋₊,
    lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hm zero_lt_one)⟩
  decode b := WithLp.toLp 2 fun i ↦
    x_min + ((2 * (b i : ℝ) + 1) / (2 * (m : ℝ))) * (x_max - x_min)
  rate := (n : ℝ) * Real.logb 2 (m : ℝ)
  distortion := (x_max - x_min) ^ 2 / (4 * (m : ℝ) ^ 2)
  rate_nonneg := mul_nonneg (Nat.cast_nonneg n) (Real.logb_nonneg one_lt_two (by exact_mod_cast hm))
  distortion_nonneg := by positivity
  card_le := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      mul_comm (n : ℝ) (Real.logb 2 (m : ℝ)), Real.rpow_mul zero_le_two, Real.rpow_natCast,
      Real.rpow_logb zero_lt_two (by norm_num) hm_pos]
  mse_bound x hx := by
    rw [Set.mem_ofPred_eq, inOpenBox_iff] at hx; rw [norm_sub_sq_eq_sum]
    refine (Finset.sum_le_sum fun i _ ↦ sq_sub_midpoint_le hm h_lt (hx i).1 (hx i).2).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]

/-- The rate of `openBoxUniformCode` equals $n \log_2 m$. -/
@[simp, grind =]
theorem openBoxUniformCode_rate (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {x_min x_max : ℝ}
    (h_lt : x_min < x_max) :
    (openBoxUniformCode n hm h_lt).rate = (n : ℝ) * Real.logb 2 (m : ℝ) := rfl

/-- The distortion parameter of `openBoxUniformCode` equals $(x_{\max} - x_{\min})^2 / (4 m^2)$. -/
@[simp, grind =]
theorem openBoxUniformCode_distortion (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {x_min x_max : ℝ}
    (h_lt : x_min < x_max) :
    (openBoxUniformCode n hm h_lt).distortion = (x_max - x_min) ^ 2 / (4 * (m : ℝ) ^ 2) := rfl

/-- Every codeword in the codebook of `openBoxUniformCode` lies strictly inside
$(x_{\min}, x_{\max})^n$. -/
theorem inOpenBox_codebook_openBoxUniformCode (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {x_min x_max : ℝ}
    (h_lt : x_min < x_max) :
    ∀ c ∈ (openBoxUniformCode n hm h_lt).codebook, InOpenBox x_min x_max c := by
  rintro c hc; rcases (mem_codebook_iff _).mp hc with ⟨b, rfl⟩
  exact (inOpenBox_iff x_min x_max _).mpr fun i ↦ midpoint_in_Ioo hm h_lt (b i)

/-! ### 3. Poisson ML denoising constants and high-probability error bounds -/

/-- Distortion multiplier $C_1 = x_{\max}^5 / x_{\min}^5$ in the Poisson ML denoising bound. -/
def poissonMLConst1 (x_min x_max : ℝ) : ℝ := x_max ^ 5 / x_min ^ 5

/-- Definitional expansion of `poissonMLConst1`. -/
theorem poissonMLConst1_def (x_min x_max : ℝ) :
    poissonMLConst1 x_min x_max = x_max ^ 5 / x_min ^ 5 := rfl

/-- Rate-concentration multiplier
$C_2 = \frac{2 x_{\max}^3}{x_{\min}^2} \log(1 / x_{\min}) \sqrt{4 / \ln 2}
(\sqrt{1 + \eta} + \sqrt{\eta})$ in the Poisson ML denoising bound. -/
def poissonMLConst2 (x_min x_max η : ℝ) : ℝ :=
  (2 * x_max ^ 3 / x_min ^ 2) * Real.log (1 / x_min) * Real.sqrt (4 / Real.log 2) *
    (Real.sqrt (1 + η) + Real.sqrt η)

/-- Definitional expansion of `poissonMLConst2`. -/
theorem poissonMLConst2_def (x_min x_max η : ℝ) :
    poissonMLConst2 x_min x_max η = (2 * x_max ^ 3 / x_min ^ 2) * Real.log (1 / x_min) *
      Real.sqrt (4 / Real.log 2) * (Real.sqrt (1 + η) + Real.sqrt η) := rfl

/-- Sharp distortion multiplier $C_1^{\mathrm{sharp}} = x_{\max}^3 / x_{\min}^3$ from the uniform
quadratic Taylor bounds on Poisson KL divergence. -/
def poissonMLSharpConst1 (x_min x_max : ℝ) : ℝ := x_max ^ 3 / x_min ^ 3

/-- Definitional expansion of `poissonMLSharpConst1`. -/
theorem poissonMLSharpConst1_def (x_min x_max : ℝ) :
    poissonMLSharpConst1 x_min x_max = x_max ^ 3 / x_min ^ 3 := rfl

/-- Sharp rate-concentration multiplier
$C_2^{\mathrm{sharp}} = \frac{2 x_{\max}^2}{x_{\min}} \log(1 / x_{\min}) \sqrt{4 / \ln 2}
(\sqrt{1 + \eta} + \sqrt{\eta})$ from quadratic Taylor bounds on Poisson KL divergence. -/
def poissonMLSharpConst2 (x_min x_max η : ℝ) : ℝ :=
  (2 * x_max ^ 2 / x_min) * Real.log (1 / x_min) * Real.sqrt (4 / Real.log 2) *
    (Real.sqrt (1 + η) + Real.sqrt η)

/-- Definitional expansion of `poissonMLSharpConst2`. -/
theorem poissonMLSharpConst2_def (x_min x_max η : ℝ) :
    poissonMLSharpConst2 x_min x_max η = (2 * x_max ^ 2 / x_min) * Real.log (1 / x_min) *
      Real.sqrt (4 / Real.log 2) * (Real.sqrt (1 + η) + Real.sqrt η) := rfl

private lemma abs_log_le_log_one_div_of_inOpenBox {n : ℕ} {x_min x_max : ℝ}
    (hxmin : 0 < x_min) (hxmax : x_max < 1)
    {c : EuclideanSpace ℝ (Fin n)} (hc : InOpenBox x_min x_max c) (i : Fin n) :
    |Real.log (c i)| ≤ Real.log (1 / x_min) := by
  obtain ⟨hci₁, hci₂⟩ := (inOpenBox_iff x_min x_max c).mp hc i
  have hci_pos : 0 < c i := hxmin.trans hci₁
  rw [abs_of_neg (Real.log_neg hci_pos (hci₂.trans hxmax)), ← Real.log_inv, ← one_div]
  exact Real.log_le_log (one_div_pos.mpr hci_pos) (one_div_le_one_div_of_le hxmin hci₁.le)

private lemma poissonWeightedVar_log_pos_and_le {n : ℕ} (hn : 0 < n) {α x_min x_max : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min) (hxmax : x_max < 1) {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c) :
    0 < poissonWeightedVar (fun i : Fin n ↦ Real.log (c i)) (fun i ↦ α * x i) ∧
      poissonWeightedVar (fun i : Fin n ↦ Real.log (c i)) (fun i ↦ α * x i) ≤
        (n : ℝ) * α * Real.log (1 / x_min) ^ 2 := by
  have hx' := (inOpenBox_iff x_min x_max x).mp hx
  have hc' := (inOpenBox_iff x_min x_max c).mp hc
  rw [poissonWeightedVar_def]; refine ⟨?_, ?_⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    have hlog := Real.log_neg (hxmin.trans (hc' i₀).1) ((hc' i₀).2.trans hxmax)
    exact (mul_pos (sq_pos_of_ne_zero hlog.ne) (mul_pos hα (hxmin.trans (hx' i₀).1))).trans_le <|
      Finset.single_le_sum (f := fun i : Fin n ↦ Real.log (c i) ^ 2 * (α * x i))
        (fun i _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg hα.le (hxmin.trans (hx' i).1).le))
        (Finset.mem_univ i₀)
  · refine (Finset.sum_le_sum (g := fun _ ↦ Real.log (1 / x_min) ^ 2 * α) fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    have habs := abs_log_le_log_one_div_of_inOpenBox hxmin hxmax hc i
    have hsq : Real.log (c i) ^ 2 ≤ Real.log (1 / x_min) ^ 2 := by
      rw [← sq_abs (Real.log (c i))]; nlinarith [abs_nonneg (Real.log (c i))]
    exact mul_le_mul hsq (by nlinarith [((hx' i).2.trans hxmax).le])
      (mul_nonneg hα.le (hxmin.trans (hx' i).1).le) (sq_nonneg _)

private lemma chernoff_exp_bound_of_le_three {n : ℕ} (hn : 0 < n) {α x_min x_max R γ : ℝ}
    (hα : 0 < α) (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hR : 0 < R) (hγ : 0 < γ) {x c : EuclideanSpace ℝ (Fin n)}
    (hx : InOpenBox x_min x_max x) (hc : InOpenBox x_min x_max c)
    (ht_le : Real.log (1 / x_min) * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * R * γ * α) ≤
      3 * (n : ℝ) * α * Real.log (1 / x_min)) :
    let w := fun i : Fin n ↦ Real.log (c i)
    let t := Real.log (1 / x_min) * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * R * γ * α)
    Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ α * x i) +
      maxAbsWeight w * t / 3))) ≤ (2 : ℝ) ^ (-γ * R) := by
  intro w t
  let β : ℝ := Real.log (1 / x_min)
  have hβ_pos : 0 < β := Real.log_pos ((one_lt_div hxmin).mpr (h_lt.trans hxmax))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  obtain ⟨hσ_pos, hσ_le⟩ := poissonWeightedVar_log_pos_and_le hn hα hxmin hxmax hx hc
  have hwM_le : maxAbsWeight w ≤ β :=
    maxAbsWeight_le hβ_pos.le (abs_log_le_log_one_div_of_inOpenBox hxmin hxmax hc)
  have ht_nn : 0 ≤ t := mul_nonneg hβ_pos.le (Real.sqrt_nonneg _)
  let D : ℝ := poissonWeightedVar w (fun i ↦ α * x i) + maxAbsWeight w * t / 3
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hσ_pos
    (div_nonneg (mul_nonneg (maxAbsWeight_nonneg w) ht_nn) (by norm_num))
  have hD_le : D ≤ 2 * (n : ℝ) * α * β ^ 2 := by
    have hmul := mul_le_mul hwM_le ht_le ht_nn hβ_pos.le
    dsimp [D, β] at hmul hσ_le ⊢; linarith
  have ht_sq : t ^ 2 = β ^ 2 * ((4 / Real.log 2) * (n : ℝ) * R * γ * α) := by
    dsimp [t, β]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdiv_ge : γ * R / Real.log 2 ≤ t ^ 2 / (2 * D) := by
    have h1 : t ^ 2 / (4 * (n : ℝ) * α * β ^ 2) ≤ t ^ 2 / (2 * D) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have h2 : t ^ 2 / (4 * (n : ℝ) * α * β ^ 2) = γ * R / Real.log 2 := by
      rw [ht_sq]; field_simp [hn_pos.ne', hα.ne', hβ_pos.ne', hlog2_pos.ne']
    linarith
  have hlog_le_div : Real.log 2 * (γ * R) ≤ γ * R / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith [mul_pos hγ hR, show Real.log 2 * Real.log 2 ≤ 1 by nlinarith]
  rw [Real.rpow_def_of_pos zero_lt_two, Real.exp_le_exp]
  change (-t ^ 2) / (2 * D) ≤ Real.log 2 * (-γ * R)
  rw [neg_div]; linarith [show Real.log 2 * (-γ * R) = -(Real.log 2 * (γ * R)) by ring]

private lemma sqrt_rate_div_eq {n : ℕ} (hn : 0 < n) {α R γ : ℝ}
    (hα : 0 < α) (hR : 0 ≤ R) (hγ : 0 ≤ γ) :
    Real.sqrt ((4 / Real.log 2) * (n : ℝ) * R * γ * α) / ((n : ℝ) * α) =
      Real.sqrt (4 / Real.log 2) * Real.sqrt γ * Real.sqrt (R / ((n : ℝ) * α)) := by
  have hna_pos : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα
  have hlog2_nn : 0 ≤ 4 / Real.log 2 := div_nonneg (by norm_num) (Real.log_nonneg one_le_two)
  have hsqrt_ne : Real.sqrt ((n : ℝ) * α) ≠ 0 := (Real.sqrt_pos.mpr hna_pos).ne'
  rw [show (4 / Real.log 2) * (n : ℝ) * R * γ * α =
      ((4 / Real.log 2) * γ) * (R * ((n : ℝ) * α)) by ring,
    Real.sqrt_mul (mul_nonneg hlog2_nn hγ), Real.sqrt_mul hlog2_nn, Real.sqrt_mul hR,
    Real.sqrt_div hR]
  nth_rw 2 [← Real.mul_self_sqrt hna_pos.le]
  field_simp [hsqrt_ne]

private lemma perSymbolMSE_le_poissonMLSharp_of_kl_bound
    {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) {α x_min x_max η : ℝ} (hα : 0 < α) (hxmin : 0 < x_min) (hη : 0 ≤ η)
    {x xhat : EuclideanSpace ℝ (Fin n)} (hx_mem : x ∈ Q)
    (hx : InOpenBox x_min x_max x) (hxhat : InOpenBox x_min x_max xhat)
    (C : LossyCompressionCode n Q) (hxc : InOpenBox x_min x_max (C.nearestCodeword x))
    (hkl : poissonVecKL α x xhat ≤
      poissonVecKL α x (C.nearestCodeword x) +
        Real.log (1 / x_min) * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * C.rate * (1 + η) * α) +
        Real.log (1 / x_min) * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * C.rate * η * α)) :
    perSymbolMSE n x xhat ≤
      poissonMLSharpConst1 x_min x_max * C.distortion +
        poissonMLSharpConst2 x_min x_max η * Real.sqrt (C.rate / ((n : ℝ) * α)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx0 := (inOpenBox_iff x_min x_max x).mp hx ⟨0, hn⟩
  have hxmax_pos : 0 < x_max := hxmin.trans (hx0.1.trans hx0.2)
  have hlow := sharp_poissonVecKL_lower_bound hα hxmin hx hxhat
  have hupp := (sharp_poissonVecKL_upper_bound hα hxmin hx hxc).trans
    (mul_le_mul_of_nonneg_left (C.norm_sub_nearestCodeword_sq_le_mul_distortion hx_mem)
      (by positivity))
  rw [norm_sub_sq_eq_mul_perSymbolMSE hn] at hlow
  let β : ℝ := Real.log (1 / x_min)
  let s₁ : ℝ := Real.sqrt ((4 / Real.log 2) * (n : ℝ) * C.rate * (1 + η) * α)
  let s₂ : ℝ := Real.sqrt ((4 / Real.log 2) * (n : ℝ) * C.rate * η * α)
  have hcomb : perSymbolMSE n x xhat * ((x_min / (2 * x_max ^ 2)) * ((n : ℝ) * α)) ≤
      ((x_max / (2 * x_min ^ 2)) * ((n : ℝ) * α)) * C.distortion + β * (s₁ + s₂) := by
    dsimp [β, s₁, s₂]; linarith
  rw [← le_div_iff₀ (by positivity)] at hcomb
  refine hcomb.trans (le_of_eq ?_)
  have hna_ne : (n : ℝ) * α ≠ 0 := (mul_pos hn_pos hα).ne'
  have hsplit : (((x_max / (2 * x_min ^ 2)) * ((n : ℝ) * α)) * C.distortion + β * (s₁ + s₂)) /
      ((x_min / (2 * x_max ^ 2)) * ((n : ℝ) * α)) =
      poissonMLSharpConst1 x_min x_max * C.distortion +
        (2 * x_max ^ 2 / x_min) * β * (s₁ / ((n : ℝ) * α) + s₂ / ((n : ℝ) * α)) := by
    unfold poissonMLSharpConst1; field_simp [hxmin.ne', hxmax_pos.ne', hna_ne]
  rw [hsplit]; dsimp [s₁, s₂, β]
  rw [sqrt_rate_div_eq hn hα C.rate_nonneg (by linarith),
    sqrt_rate_div_eq hn hα C.rate_nonneg hη]
  unfold poissonMLSharpConst2; ring

private lemma sq_sub_le_poissonMLSharpConst2_of_three_lt {n : ℕ} (hn : 0 < n)
    {α x_min x_max R η : ℝ} (hα : 0 < α) (hxmin : 0 < x_min) (h_lt : x_min < x_max)
    (hxmax : x_max < 1) (hR : 0 < R) (hη : 0 ≤ η)
    (ht_gt : 3 * (n : ℝ) * α * Real.log (1 / x_min) <
      Real.log (1 / x_min) * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * R * (1 + η) * α)) :
    (x_max - x_min) ^ 2 ≤
      poissonMLSharpConst2 x_min x_max η * Real.sqrt (R / ((n : ℝ) * α)) := by
  let β : ℝ := Real.log (1 / x_min)
  have hxmax_pos : 0 < x_max := hxmin.trans h_lt
  have hβ_pos : 0 < β := Real.log_pos ((one_lt_div hxmin).mpr (h_lt.trans hxmax))
  have hna_pos : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα
  let u : ℝ := x_min / x_max
  have hu_pos : 0 < u := div_pos hxmin hxmax_pos
  have hu_lt_one : u < 1 := (div_lt_one hxmax_pos).mpr h_lt
  have hone_sub_le_β : 1 - u ≤ β := by
    have h1 : 1 - u ≤ Real.log (1 / u) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hu_pos]
    refine h1.trans ?_
    rw [show 1 / u = x_max / x_min by dsimp [u]; rw [one_div_div]]
    exact Real.log_le_log (div_pos hxmax_pos hxmin)
      ((div_le_div_iff_of_pos_right hxmin).mpr hxmax.le)
  have hbox_le_β : (x_max - x_min) ^ 2 ≤ x_max ^ 2 * β := by
    rw [show (x_max - x_min) ^ 2 = x_max ^ 2 * (1 - u) ^ 2 by dsimp [u]; field_simp [hxmax_pos.ne']]
    exact mul_le_mul_of_nonneg_left ((show (1 - u) ^ 2 ≤ 1 - u by nlinarith).trans hone_sub_le_β)
      (sq_nonneg x_max)
  have hcoeff_ge : x_max ^ 2 ≤ (2 * x_max ^ 2 / x_min) * 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hxmin]; nlinarith [sq_nonneg x_max, (h_lt.trans hxmax).le]
  have hbox_le_three : (x_max - x_min) ^ 2 ≤ (2 * x_max ^ 2 / x_min) * β * 3 := by
    linarith [mul_le_mul_of_nonneg_right hcoeff_ge hβ_pos.le]
  have hcancel : 3 * ((n : ℝ) * α) <
      Real.sqrt ((4 / Real.log 2) * (n : ℝ) * R * (1 + η) * α) :=
    lt_of_mul_lt_mul_right (by simpa [β, mul_assoc, mul_left_comm, mul_comm] using ht_gt) hβ_pos.le
  rw [← lt_div_iff₀ hna_pos, sqrt_rate_div_eq hn hα hR.le (by linarith)] at hcancel
  have hthree_le_sum : 3 ≤ Real.sqrt (4 / Real.log 2) * (Real.sqrt (1 + η) + Real.sqrt η) *
      Real.sqrt (R / ((n : ℝ) * α)) := by
    linarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (4 / Real.log 2))
      (Real.sqrt_nonneg η)) (Real.sqrt_nonneg (R / ((n : ℝ) * α)))]
  refine hbox_le_three.trans ((mul_le_mul_of_nonneg_left hthree_le_sum (by positivity)).trans_eq ?_)
  unfold poissonMLSharpConst2; dsimp [β]; ring

section ErrorBounds

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Sharp non-asymptotic high-probability error bound for Poisson compression-based ML denoising:
for $Q \subseteq (x_{\min}, x_{\max})^n \subseteq (0, 1)^n$, compression code $C$ with codebook in
$(x_{\min}, x_{\max})^n$, $x \in Q$, $\alpha > 0$, $\eta \ge 0$, and independent
$Y_i \sim \mathrm{Poiss}(\alpha x_i)$, any ML denoiser output $\hat{x}(\omega)$ satisfies
$\frac{1}{n} \|x - \hat{x}(\omega)\|_2^2 \le C_1^{\mathrm{sharp}} \delta +
C_2^{\mathrm{sharp}} \sqrt{R / (n \alpha)}$ with probability $> 1 - 2^{-\eta R + 2}$. -/
theorem poisson_ml_denoising_sharp_error_bound
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp
        (hQ x hx) i).1).le⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsPoissonMLDenoiser C α (poissonObs Y ω) (xhat ω)) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) < P.real {ω | perSymbolMSE n x (xhat ω) ≤
      poissonMLSharpConst1 x_min x_max * C.distortion +
        poissonMLSharpConst2 x_min x_max η * Real.sqrt (C.rate / ((n : ℝ) * α))} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Set Ω := {ω | perSymbolMSE n x (xhat ω) ≤
    poissonMLSharpConst1 x_min x_max * C.distortion +
      poissonMLSharpConst2 x_min x_max η * Real.sqrt (C.rate / ((n : ℝ) * α))}
  change 1 - (2 : ℝ) ^ (-η * C.rate + 2) < P.real S
  rcases hη.eq_or_lt with rfl | hη_pos
  · exact lt_of_lt_of_le (by norm_num) (measureReal_nonneg (μ := P) (s := S))
  rcases C.rate_nonneg.eq_or_lt with hR0 | hR_pos
  · rw [← hR0]; exact lt_of_lt_of_le (by norm_num) (measureReal_nonneg (μ := P) (s := S))
  have hx_box : InOpenBox x_min x_max x := hQ x hx
  let β : ℝ := Real.log (1 / x_min)
  have hβ_pos : 0 < β := Real.log_pos ((one_lt_div hxmin).mpr (h_lt.trans hxmax))
  let t₁ : ℝ := β * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * C.rate * (1 + η) * α)
  let t₂ : ℝ := β * Real.sqrt ((4 / Real.log 2) * (n : ℝ) * C.rate * η * α)
  rcases le_or_gt t₁ (3 * (n : ℝ) * α * β) with ht₁_le | ht₁_gt
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ht₁_pos : 0 < t₁ := mul_pos hβ_pos (Real.sqrt_pos.mpr (by positivity))
    have ht₂_pos : 0 < t₂ := mul_pos hβ_pos (Real.sqrt_pos.mpr (by positivity))
    have ht₂_le : t₂ ≤ 3 * (n : ℝ) * α * β := by
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hβ_pos.le).trans ht₁_le
      nlinarith [show 0 ≤ (4 / Real.log 2) * (n : ℝ) * C.rate * α by positivity]
    let α_vec : Fin n → ℝ≥0 := fun i ↦
      ⟨α * x i, mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp hx_box i).1).le⟩
    let w : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun c i ↦ Real.log (c i)
    let xtilde : EuclideanSpace ℝ (Fin n) := C.nearestCodeword x
    have hxtilde_mem : xtilde ∈ C.codebook := C.nearestCodeword_mem_codebook x
    have hxtilde_box : InOpenBox x_min x_max xtilde := hc xtilde hxtilde_mem
    let B₁ : C.Index → Set Ω := fun idx ↦ {ω | ∑ i : Fin n, w (C.decode idx) i * (α_vec i : ℝ) +
      t₁ < ∑ i : Fin n, w (C.decode idx) i * (Y i ω : ℝ)}
    let F₁ : Set Ω := ⋃ idx ∈ (Finset.univ : Finset C.Index), B₁ idx
    let F₂ : Set Ω :=
      {ω | ∑ i : Fin n, w xtilde i * (Y i ω : ℝ) < ∑ i : Fin n, w xtilde i * (α_vec i : ℝ) - t₂}
    have hsub_compl : (F₁ ∪ F₂)ᶜ ⊆ S := by
      intro ω hω
      simp only [F₁, F₂, B₁, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_univ, exists_true_left, not_or, not_exists, not_lt, Set.mem_ofPred_eq] at hω
      have hml := (isPoissonMLDenoiser_iff C α (poissonObs Y ω) (xhat ω)).mp (hxhat ω)
      have hxhat_box : InOpenBox x_min x_max (xhat ω) := hc (xhat ω) hml.1
      have hkl₀ := poissonVecKL_le_of_poissonMLLoss_le hα
        (fun i ↦ hxmin.trans ((inOpenBox_iff x_min x_max x).mp hx_box i).1)
        (fun i ↦ hxmin.trans ((inOpenBox_iff x_min x_max (xhat ω)).mp hxhat_box i).1)
        (fun i ↦ hxmin.trans ((inOpenBox_iff x_min x_max xtilde).mp hxtilde_box i).1)
        (hml.2 xtilde hxtilde_mem)
      rcases (mem_codebook_iff C).mp hml.1 with ⟨idx_hat, hidx_hat⟩
      have hsum_eq : ∀ c : EuclideanSpace ℝ (Fin n),
          ∑ i : Fin n, (poissonObs Y ω i - α * x i) * Real.log (c i) =
            ∑ i : Fin n, w c i * (Y i ω : ℝ) - ∑ i : Fin n, w c i * (α_vec i : ℝ) := fun c ↦ by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (poissonObs Y ω i - α * x i) * Real.log (c i) =
          Real.log (c i) * (Y i ω : ℝ) - Real.log (c i) * (α * x i)
        rw [poissonObs_apply]; ring
      have hidx := hω.1 idx_hat; rw [hidx_hat] at hidx
      exact perSymbolMSE_le_poissonMLSharp_of_kl_bound hn hα hxmin hη_pos.le hx hx_box
        hxhat_box C hxtilde_box (by linarith [hsum_eq (xhat ω), hsum_eq xtilde, hω.2])
    have hB₁_lt : ∀ idx : C.Index, P.real (B₁ idx) < (2 : ℝ) ^ (-(1 + η) * C.rate) := fun idx ↦
      (lemma2_poisson_chernoff_upper_gt_lt hindep hY (w (C.decode idx)) ht₁_pos).trans_le
        (chernoff_exp_bound_of_le_three hn hα hxmin h_lt hxmax hR_pos (by linarith)
          hx_box (hc (C.decode idx) (C.decode_mem_codebook idx)) ht₁_le)
    have hF₁_lt : P.real F₁ < (2 : ℝ) ^ (-η * C.rate) := by
      refine (measureReal_biUnion_finset_le Finset.univ B₁).trans_lt <|
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun idx _ ↦ hB₁_lt idx).trans_le ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right C.card_le (by positivity)).trans_eq ?_
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    have hF₂_lt : P.real F₂ < (2 : ℝ) ^ (-η * C.rate) :=
      (lemma2_poisson_chernoff_lower_lt_lt hindep hY (w xtilde) ht₂_pos).trans_le
        (chernoff_exp_bound_of_le_three hn hα hxmin h_lt hxmax hR_pos hη_pos
          hx_box hxtilde_box ht₂_le)
    have hunion_lt : P.real (F₁ ∪ F₂) < (2 : ℝ) ^ (-η * C.rate + 2) := by
      rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      linarith [measureReal_union_le (μ := P) F₁ F₂, Real.rpow_pos_of_pos zero_lt_two (-η * C.rate)]
    have hprob : 1 ≤ P.real (F₁ ∪ F₂)ᶜ + P.real (F₁ ∪ F₂) := by
      rw [← probReal_univ (μ := P), ← Set.compl_union_self (F₁ ∪ F₂)]
      exact measureReal_union_le _ _
    linarith [measureReal_mono (μ := P) hsub_compl]
  · have hS_univ : S = Set.univ := by
      ext ω; simp only [Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
      have hml := (isPoissonMLDenoiser_iff C α (poissonObs Y ω) (xhat ω)).mp (hxhat ω)
      have hxhat_box : InOpenBox x_min x_max (xhat ω) := hc (xhat ω) hml.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hmse_box : perSymbolMSE n x (xhat ω) ≤ (x_max - x_min) ^ 2 := by
        rw [perSymbolMSE_def]
        exact (mul_le_mul_of_nonneg_left (norm_sub_sq_le_of_inOpenBox h_lt hx_box hxhat_box)
          (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
      have hbox_le := sq_sub_le_poissonMLSharpConst2_of_three_lt hn hα hxmin h_lt hxmax
        hR_pos hη_pos.le ht₁_gt
      have hxmax_pos : 0 < x_max := hxmin.trans h_lt
      have hterm1_nn : 0 ≤ poissonMLSharpConst1 x_min x_max * C.distortion := by
        unfold poissonMLSharpConst1; exact mul_nonneg (by positivity) C.distortion_nonneg
      linarith
    rw [hS_univ, probReal_univ]; linarith [Real.rpow_pos_of_pos zero_lt_two (-η * C.rate + 2)]

/-- Non-asymptotic high-probability error bound for Poisson compression-based ML denoising:
for $Q \subseteq (x_{\min}, x_{\max})^n \subseteq (0, 1)^n$, compression code $C$ with codebook in
$(x_{\min}, x_{\max})^n$, $x \in Q$, $\alpha > 0$, $\eta \ge 0$, and independent
$Y_i \sim \mathrm{Poiss}(\alpha x_i)$, any ML denoiser output $\hat{x}(\omega)$ satisfies
$\frac{1}{n} \|x - \hat{x}(\omega)\|_2^2 \le \frac{x_{\max}^5}{x_{\min}^5} \delta +
\frac{2 x_{\max}^3}{x_{\min}^2} \log(1 / x_{\min}) \sqrt{4 / \ln 2}
(\sqrt{1 + \eta} + \sqrt{\eta}) \sqrt{R / (n \alpha)}$ with probability $> 1 - 2^{-\eta R + 2}$. -/
theorem poisson_ml_denoising_error_bound
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp
        (hQ x hx) i).1).le⟩) P)
    {xhat : Ω → EuclideanSpace ℝ (Fin n)}
    (hxhat : ∀ ω, IsPoissonMLDenoiser C α (poissonObs Y ω) (xhat ω)) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) < P.real {ω | perSymbolMSE n x (xhat ω) ≤
      poissonMLConst1 x_min x_max * C.distortion +
        poissonMLConst2 x_min x_max η * Real.sqrt (C.rate / ((n : ℝ) * α))} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (poisson_ml_denoising_sharp_error_bound hn hxmin h_lt hxmax hQ hx C hc hα hη
    hindep hY hxhat).trans_le (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hxmax_pos : 0 < x_max := hxmin.trans h_lt
  have hC1 : poissonMLSharpConst1 x_min x_max ≤ poissonMLConst1 x_min x_max := by
    unfold poissonMLSharpConst1 poissonMLConst1
    rw [div_le_div_iff₀ (pow_pos hxmin 3) (pow_pos hxmin 5)]
    nlinarith [show 0 ≤ x_max ^ 3 * x_min ^ 3 by positivity,
      show x_min ^ 2 ≤ x_max ^ 2 by nlinarith]
  have hC2 : poissonMLSharpConst2 x_min x_max η ≤ poissonMLConst2 x_min x_max η := by
    have hlog := Real.log_nonneg ((one_le_div hxmin).mpr (h_lt.trans hxmax).le)
    have hfac := mul_nonneg (mul_nonneg hlog (Real.sqrt_nonneg (4 / Real.log 2)))
      (add_nonneg (Real.sqrt_nonneg (1 + η)) (Real.sqrt_nonneg η))
    unfold poissonMLSharpConst2 poissonMLConst2
    have hdiv : 2 * x_max ^ 2 / x_min ≤ 2 * x_max ^ 3 / x_min ^ 2 := by
      rw [div_le_div_iff₀ hxmin (sq_pos_of_pos hxmin)]
      nlinarith [mul_nonneg (mul_nonneg zero_le_two (sq_nonneg x_max)) hxmin.le]
    linarith [mul_le_mul_of_nonneg_right hdiv hfac]
  linarith [mul_le_mul_of_nonneg_right hC1 C.distortion_nonneg,
    mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg (C.rate / ((n : ℝ) * α)))]

/-- Specialization of `poisson_ml_denoising_error_bound` to `C.poissonMLDenoiser`. -/
theorem poissonMLDenoiser_error_bound
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) {Y : Fin n → Ω → ℕ} (hindep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i)
      (poissonMeasure ⟨α * x i, mul_nonneg hα.le (hxmin.trans ((inOpenBox_iff x_min x_max x).mp
        (hQ x hx) i).1).le⟩) P) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) < P.real {ω | perSymbolMSE n x
      (C.poissonMLDenoiser α (poissonObs Y ω)) ≤ poissonMLConst1 x_min x_max * C.distortion +
        poissonMLConst2 x_min x_max η * Real.sqrt (C.rate / ((n : ℝ) * α))} :=
  poisson_ml_denoising_error_bound hn hxmin h_lt hxmax hQ hx C hc hα hη hindep hY fun ω ↦
    C.isPoissonMLDenoiser_poissonMLDenoiser α (poissonObs Y ω)

end ErrorBounds

/-- Product-space instantiation of `poissonMLDenoiser_error_bound` on `poissonProductMeasure`. -/
theorem poissonMLDenoiser_error_bound_productMeasure {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    (hQ : ∀ q ∈ Q, InOpenBox x_min x_max q) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q)
    (C : LossyCompressionCode n Q) (hc : ∀ c ∈ C.codebook, InOpenBox x_min x_max c)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    1 - (2 : ℝ) ^ (-η * C.rate + 2) <
      (poissonProductMeasure hα.le x
        (fun i ↦ (hxmin.trans ((inOpenBox_iff x_min x_max x).mp (hQ x hx) i).1).le)).real
        {ω | perSymbolMSE n x (C.poissonMLDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          poissonMLConst1 x_min x_max * C.distortion +
            poissonMLConst2 x_min x_max η * Real.sqrt (C.rate / ((n : ℝ) * α))} :=
  poissonMLDenoiser_error_bound hn hxmin h_lt hxmax hQ hx C hc hα hη
    (iIndepFun_eval_poissonProductMeasure hα.le x _) (hasLaw_eval_poissonProductMeasure hα.le x _)

/-- Non-vacuity specialization of `poissonMLDenoiser_error_bound_productMeasure` to the concrete
$m$-level uniform scalar quantizer `openBoxUniformCode` with $m \ge 2$ and $n \ge 1$. -/
theorem openBoxUniformCode_poissonMLDenoiser_error_bound {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {x_min x_max : ℝ} (hxmin : 0 < x_min) (h_lt : x_min < x_max) (hxmax : x_max < 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : InOpenBox x_min x_max x)
    {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    1 - (2 : ℝ) ^ (-η * ((n : ℝ) * Real.logb 2 (m : ℝ)) + 2) <
      (poissonProductMeasure hα.le x
        (fun i ↦ (hxmin.trans ((inOpenBox_iff x_min x_max x).mp hx i).1).le)).real
        {ω | perSymbolMSE n x ((openBoxUniformCode n (by omega : 1 ≤ m) h_lt).poissonMLDenoiser α
          (poissonObs (fun i ω ↦ ω i) ω)) ≤
          poissonMLConst1 x_min x_max * ((x_max - x_min) ^ 2 / (4 * (m : ℝ) ^ 2)) +
            poissonMLConst2 x_min x_max η *
              Real.sqrt (((n : ℝ) * Real.logb 2 (m : ℝ)) / ((n : ℝ) * α))} :=
  poissonMLDenoiser_error_bound_productMeasure (Q := {q | InOpenBox x_min x_max q})
    hn hxmin h_lt hxmax (fun _ hq ↦ hq) hx (openBoxUniformCode n (by omega : 1 ≤ m) h_lt)
    (inOpenBox_codebook_openBoxUniformCode n (by omega : 1 ≤ m) h_lt) hα hη

/-! ### 4. Counterexample to the printed constants -/

/-- Printed distortion multiplier $x_{\max}^5 / x_{\min}^2$. -/
def poissonMLPrintedConst1 (x_min x_max : ℝ) : ℝ := x_max ^ 5 / x_min ^ 2

/-- Definitional expansion of `poissonMLPrintedConst1`. -/
theorem poissonMLPrintedConst1_def (x_min x_max : ℝ) :
    poissonMLPrintedConst1 x_min x_max = x_max ^ 5 / x_min ^ 2 := rfl

/-- Printed rate-concentration multiplier
$\frac{x_{\max}^2}{x_{\min}^3} \log(1 / x_{\min}) \sqrt{4 / \ln 2} (\sqrt{1 + \eta} + \sqrt{\eta})$.
-/
def poissonMLPrintedConst2 (x_min x_max η : ℝ) : ℝ :=
  (x_max ^ 2 / x_min ^ 3) * Real.log (1 / x_min) * Real.sqrt (4 / Real.log 2) *
    (Real.sqrt (1 + η) + Real.sqrt η)

/-- Definitional expansion of `poissonMLPrintedConst2`. -/
theorem poissonMLPrintedConst2_def (x_min x_max η : ℝ) :
    poissonMLPrintedConst2 x_min x_max η = (x_max ^ 2 / x_min ^ 3) * Real.log (1 / x_min) *
      Real.sqrt (4 / Real.log 2) * (Real.sqrt (1 + η) + Real.sqrt η) := rfl

private lemma printed_bound_lt_one_div_256 :
    poissonMLPrintedConst1 (1 / 4) (1 / 2) * (1 / 256) + poissonMLPrintedConst2 (1 / 4) (1 / 2)
      (1 / 2) * Real.sqrt (6 / ((1 : ℝ) * (10 : ℝ) ^ 12)) < 1 / 256 := by
  have hC1 : poissonMLPrintedConst1 (1 / 4) (1 / 2) * (1 / 256) = 1 / 512 := by
    unfold poissonMLPrintedConst1; norm_num
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4_lt : Real.log (1 / (1 / 4 : ℝ)) < 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)]
  have hsqrt_div : Real.sqrt (4 / Real.log 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]; linarith
  have hsqrt_eta : Real.sqrt (1 + (1 / 2 : ℝ)) + Real.sqrt (1 / 2 : ℝ) < 3 := by
    have h1 : Real.sqrt (1 + (1 / 2 : ℝ)) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : Real.sqrt (1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsqrt_rate : Real.sqrt (6 / ((1 : ℝ) * (10 : ℝ) ^ 12)) < 3 / (10 : ℝ) ^ 6 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num
  unfold poissonMLPrintedConst2 at *
  rw [show ((1 / 2 : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 3) = 16 by norm_num]
  have hp2 := (mul_le_mul (show 16 * Real.log (1 / (1 / 4 : ℝ)) ≤ 32 by linarith) hsqrt_div.le
    (Real.sqrt_nonneg _) (by norm_num)).trans (show (32 : ℝ) * 3 ≤ 96 by norm_num)
  have hp3 := (mul_le_mul hp2 hsqrt_eta.le (by positivity) (by norm_num)).trans
    (show (96 : ℝ) * 3 ≤ 288 by norm_num)
  linarith [mul_le_mul hp3 hsqrt_rate.le (Real.sqrt_nonneg _) (by norm_num),
    show (288 : ℝ) * (3 / (10 : ℝ) ^ 6) < 1 / 512 by norm_num]

private def mlCExPrintedDecode (idx : Fin (2 ^ 6)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (3 / 8 : ℝ) - (idx.1 : ℝ) / 4096)

private lemma mlCExPrintedDecode_injective : Function.Injective mlCExPrintedDecode := by
  intro i j h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp only [mlCExPrintedDecode, WithLp.ofLp_toLp] at h0
  have hcast : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- Explicit counterexample on genuine open-box Euclidean carriers ($n = 1$, $x_{\min} = 1/4$,
$x_{\max} = 1/2$) satisfying every hypothesis of the Poisson ML denoising setup together with
codebook open-box membership, an injective $2^6$-codeword decoder, exact worst-case distortion
attainment, and $\eta = 1/2 \in (0, 1)$, for which the bound using `poissonMLPrintedConst1` and
`poissonMLPrintedConst2` has probability $0 < 1/2 = 1 - 2^{-\eta R + 2}$. -/
theorem poissonMLDenoiser_printed_C1_counterexample :
    ∃ (x_min x_max : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 1)))
      (x : EuclideanSpace ℝ (Fin 1)) (C : LossyCompressionCode 1 Q)
      (α η : ℝ) (hα : 0 ≤ α) (hx_nn : ∀ i : Fin 1, 0 ≤ x i),
      0 < x_min ∧ x_min < x_max ∧ x_max < 1 ∧
      (∀ q ∈ Q, InOpenBox x_min x_max q) ∧ x ∈ Q ∧ (∃ q ∈ Q, q ≠ x) ∧
      Function.Injective C.decode ∧
      (∃ q ∈ Q, perSymbolMSE 1 q (C.decode (C.encode q)) = C.distortion) ∧
      (∀ c ∈ C.codebook, InOpenBox x_min x_max c) ∧ 0 < α ∧ η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (poissonProductMeasure hα x hx_nn).real
        {ω | perSymbolMSE 1 x (C.poissonMLDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          poissonMLPrintedConst1 x_min x_max * C.distortion +
            poissonMLPrintedConst2 x_min x_max η * Real.sqrt (C.rate / ((1 : ℝ) * α))} = 0 ∧
      1 - (2 : ℝ) ^ (-η * C.rate + 2) = 1 / 2 ∧
      (poissonProductMeasure hα x hx_nn).real
        {ω | perSymbolMSE 1 x (C.poissonMLDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          poissonMLPrintedConst1 x_min x_max * C.distortion +
            poissonMLPrintedConst2 x_min x_max η * Real.sqrt (C.rate / ((1 : ℝ) * α))} <
        1 - (2 : ℝ) ^ (-η * C.rate + 2) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (7 / 16 : ℝ))
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {q | q 0 = 3 / 8 ∨ q 0 = 7 / 16}
  have hmse : ∀ q ∈ Q, ‖q - mlCExPrintedDecode ⟨0, by norm_num⟩‖ ^ 2 ≤
      ((1 : ℕ) : ℝ) * (1 / 256) := fun q hq ↦ by
    rw [norm_sub_sq_eq_sum, Fin.sum_univ_one]
    rcases hq with h | h <;> norm_num [mlCExPrintedDecode, h]
  let C : LossyCompressionCode 1 Q := LossyCompressionCode.ofBitRate 1 6 Q
    (fun _ ↦ ⟨0, by norm_num⟩) mlCExPrintedDecode (1 / 256) (by norm_num) hmse
  have hα : (0 : ℝ) ≤ (10 : ℝ) ^ 12 := by positivity
  have hx_nn : ∀ i : Fin 1, 0 ≤ x i := fun _ ↦ by simp [x]; norm_num
  have h_empty : {ω : Fin 1 → ℕ | perSymbolMSE 1 x (C.poissonMLDenoiser ((10 : ℝ) ^ 12)
      (poissonObs (fun i ω ↦ ω i) ω)) ≤ poissonMLPrintedConst1 (1 / 4) (1 / 2) * C.distortion +
        poissonMLPrintedConst2 (1 / 4) (1 / 2) (1 / 2) *
          Real.sqrt (C.rate / ((1 : ℝ) * (10 : ℝ) ^ 12))} = ∅ := by
    ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_le]
    have hmem : C.poissonMLDenoiser ((10 : ℝ) ^ 12) (poissonObs (fun i ω ↦ ω i) ω) ∈ C.codebook :=
      (C.isPoissonMLDenoiser_poissonMLDenoiser ((10 : ℝ) ^ 12) _).1
    rcases (mem_codebook_iff C).mp hmem with ⟨idx, hidx⟩
    have hle : C.poissonMLDenoiser ((10 : ℝ) ^ 12) (poissonObs (fun i ω ↦ ω i) ω) 0 ≤ 3 / 8 := by
      rw [← hidx]; change (3 / 8 : ℝ) - (idx.1 : ℝ) / 4096 ≤ 3 / 8
      have : (0 : ℝ) ≤ (idx.1 : ℝ) / 4096 := by positivity
      linarith
    have hmse_ge : (1 / 256 : ℝ) ≤
        perSymbolMSE 1 x (C.poissonMLDenoiser ((10 : ℝ) ^ 12) (poissonObs (fun i ω ↦ ω i) ω)) := by
      rw [perSymbolMSE_def, norm_sub_sq_eq_sum, Fin.sum_univ_one]
      simp only [Nat.cast_one, one_div, inv_one, one_mul, x]
      nlinarith
    exact lt_of_lt_of_le (by simpa [C] using printed_bound_lt_one_div_256) hmse_ge
  have hrhs : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ) * C.rate + 2) = 1 / 2 := by
    simp only [C, LossyCompressionCode.ofBitRate_rate]
    rw [show -(1 / 2 : ℝ) * ((6 : ℕ) : ℝ) + 2 = -1 by norm_num]; norm_num
  refine ⟨1 / 4, 1 / 2, Q, x, C, (10 : ℝ) ^ 12, 1 / 2, hα, hx_nn,
    by norm_num, by norm_num, by norm_num, ?_, Or.inr rfl, ?_, mlCExPrintedDecode_injective,
    ?_, ?_, by positivity, ⟨by norm_num, by norm_num⟩,
    by rw [h_empty, measureReal_empty], hrhs, by rw [h_empty, measureReal_empty, hrhs]; norm_num⟩
  · intro q hq; rw [inOpenBox_iff]; intro i; fin_cases i
    rcases hq with hq0 | hq0 <;> simp [hq0] <;> norm_num
  · refine ⟨mlCExPrintedDecode ⟨0, by norm_num⟩,
      Or.inl (by simp [mlCExPrintedDecode]), fun h_eq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h_eq
    simp [mlCExPrintedDecode, x] at h0; linarith
  · refine ⟨x, Or.inr rfl, ?_⟩
    rw [perSymbolMSE_def, norm_sub_sq_eq_sum, Fin.sum_univ_one]
    simp [C, mlCExPrintedDecode, x]; norm_num
  · intro c hc_mem; rcases (mem_codebook_iff C).mp hc_mem with ⟨idx, rfl⟩
    rw [inOpenBox_iff]; intro i; fin_cases i
    have hidx_lt : (idx.1 : ℝ) < (2 ^ 6 : ℕ) := by exact_mod_cast idx.2
    have hidx_nn : (0 : ℝ) ≤ (idx.1 : ℝ) := Nat.cast_nonneg _
    change (1 / 4 : ℝ) < (3 / 8 : ℝ) - (idx.1 : ℝ) / 4096 ∧
      (3 / 8 : ℝ) - (idx.1 : ℝ) / 4096 < (1 / 2 : ℝ)
    push_cast at hidx_lt; constructor <;> linarith

/-! ### 5. Counterexample without the codebook open-box constraint -/

private def mlCExBase : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (3 / 8 : ℝ))

private def mlCExSpike : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (500 : ℝ))

private def mlCExUnconstrDecode (idx : Fin (2 ^ 30)) : EuclideanSpace ℝ (Fin 1) :=
  match idx.1 with
  | 0 => mlCExBase
  | 1 => mlCExSpike
  | k => WithLp.toLp 2 (fun _ ↦ (3 / 8 : ℝ) - (k : ℝ) / (8 * (2 ^ 30 : ℝ)))

private lemma mlCExUnconstrDecode_injective : Function.Injective mlCExUnconstrDecode := by
  intro i j h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  have htail : ∀ k : ℕ, (3 / 8 : ℝ) - ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 30 : ℝ)) < 3 / 8 := fun k ↦ by
    have : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 30 : ℝ)) := by positivity
    linarith
  rcases hi : i.1 with _ | _ | k <;> rcases hj : j.1 with _ | _ | m
  · exact Fin.ext (by omega)
  · simp [mlCExUnconstrDecode, hi, hj, mlCExBase, mlCExSpike] at h0; norm_num at h0
  · simp only [mlCExUnconstrDecode, hi, hj, mlCExBase, WithLp.ofLp_toLp] at h0
    linarith [htail m]
  · simp [mlCExUnconstrDecode, hi, hj, mlCExBase, mlCExSpike] at h0; norm_num at h0
  · exact Fin.ext (by omega)
  · simp only [mlCExUnconstrDecode, hi, hj, mlCExSpike, WithLp.ofLp_toLp] at h0
    linarith [htail m]
  · simp only [mlCExUnconstrDecode, hi, hj, mlCExBase, WithLp.ofLp_toLp] at h0
    linarith [htail k]
  · simp only [mlCExUnconstrDecode, hi, hj, mlCExSpike, WithLp.ofLp_toLp] at h0
    linarith [htail k]
  · simp only [mlCExUnconstrDecode, hi, hj, WithLp.ofLp_toLp] at h0
    have hcast : ((k + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by linarith
    exact Fin.ext (by have := Nat.cast_injective hcast; omega)

private lemma mlCExSpike_loss_lt {c : EuclideanSpace ℝ (Fin 1)} {ω : Fin 1 → ℕ}
    (hc_pos : 0 < c 0) (hc_le : c 0 ≤ 3 / 8) (hω : 1 ≤ ω 0) :
    poissonMLLoss (1 / 1000) mlCExSpike (poissonObs (fun i ω ↦ ω i) ω) <
      poissonMLLoss (1 / 1000) c (poissonObs (fun i ω ↦ ω i) ω) := by
  rw [poissonMLLoss_def, poissonMLLoss_def, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [mlCExSpike, WithLp.ofLp_toLp, poissonObs_apply]
  have hω_real : (1 : ℝ) ≤ (ω 0 : ℝ) := by exact_mod_cast hω
  have hlog_gt_one : (1 : ℝ) < Real.log (500 / c 0) := by
    have hexp_lt : Real.exp 1 < 500 / c 0 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [lt_div_iff₀ hc_pos]; nlinarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (500 / c 0) := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  rw [Real.log_div (by norm_num) hc_pos.ne'] at hlog_gt_one
  nlinarith

private lemma mlCExUnconstr_bound_lt_15000 :
    poissonMLConst1 (1 / 4) (1 / 2) * (1 / 256) +
      poissonMLConst2 (1 / 4) (1 / 2) (1 / 2) *
        Real.sqrt (30 / ((1 : ℝ) * (1 / 1000 : ℝ))) < 15000 := by
  have hC1 : poissonMLConst1 (1 / 4) (1 / 2) * (1 / 256) = 1 / 8 := by
    unfold poissonMLConst1; norm_num
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4_lt : Real.log (1 / (1 / 4 : ℝ)) < 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)]
  have hsqrt_div : Real.sqrt (4 / Real.log 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]; linarith
  have hsqrt_eta : Real.sqrt (1 + (1 / 2 : ℝ)) + Real.sqrt (1 / 2 : ℝ) < 3 := by
    have h1 : Real.sqrt (1 + (1 / 2 : ℝ)) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2 : Real.sqrt (1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsqrt_rate : Real.sqrt (30 / ((1 : ℝ) * (1 / 1000 : ℝ))) < 200 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold poissonMLConst2 at *
  rw [show 2 * (1 / 2 : ℝ) ^ 3 / (1 / 4 : ℝ) ^ 2 = 4 by norm_num]
  have hp2 := (mul_le_mul (show 4 * Real.log (1 / (1 / 4 : ℝ)) ≤ 8 by linarith) hsqrt_div.le
    (Real.sqrt_nonneg _) (by norm_num)).trans (show (8 : ℝ) * 3 ≤ 24 by norm_num)
  have hp3 := (mul_le_mul hp2 hsqrt_eta.le (by positivity) (by norm_num)).trans
    (show (24 : ℝ) * 3 ≤ 72 by norm_num)
  linarith [mul_le_mul hp3 hsqrt_rate.le (Real.sqrt_nonneg _) (by norm_num)]

/-- Explicit counterexample on $n = 1$ demonstrating that codebook open-box membership is necessary
for `poisson_ml_denoising_error_bound` even with the repaired constants `poissonMLConst1` and
`poissonMLConst2`: there exist a non-singleton signal class $Q \subseteq (1/4, 1/2)^1$, clean
signal $x \in Q$, and injective $2^{30}$-codeword compression code $C$ with strictly positive
codewords in $(0, \infty)^1$ and exact worst-case distortion $\delta = 1/256$ such that for
$\alpha = 1/1000$ and $\eta = 1/2 \in (0, 1)$, the success probability is at most
$8000 / 8003 < 8191 / 8192 = 1 - 2^{-\eta R + 2}$. -/
theorem poissonMLDenoiser_unconstrained_codebook_counterexample :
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
          (C.poissonMLDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          poissonMLConst1 x_min x_max * C.distortion +
            poissonMLConst2 x_min x_max η * Real.sqrt (C.rate / ((1 : ℝ) * α))} ≤ 8000 / 8003 ∧
      1 - (2 : ℝ) ^ (-η * C.rate + 2) = 8191 / 8192 ∧
      (poissonProductMeasure hα x hx_nn).real
        {ω | perSymbolMSE 1 x
          (C.poissonMLDenoiser α (poissonObs (fun i ω ↦ ω i) ω)) ≤
          poissonMLConst1 x_min x_max * C.distortion +
            poissonMLConst2 x_min x_max η * Real.sqrt (C.rate / ((1 : ℝ) * α))} <
        1 - (2 : ℝ) ^ (-η * C.rate + 2) := by
  let α₀ : ℝ := (1 : ℝ) / 1000
  let yObs : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) := poissonObs fun i ω ↦ ω i
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {q | q 0 = 3 / 8 ∨ q 0 = 7 / 16}
  have hmse : ∀ q ∈ Q, ‖q - mlCExUnconstrDecode ⟨0, by positivity⟩‖ ^ 2 ≤
      ((1 : ℕ) : ℝ) * (1 / 256) := fun q hq ↦ by
    rw [norm_sub_sq_eq_sum, Fin.sum_univ_one]
    rcases hq with h | h <;> norm_num [mlCExUnconstrDecode, mlCExBase, h]
  let C : LossyCompressionCode 1 Q := LossyCompressionCode.ofBitRate 1 30 Q
    (fun _ ↦ ⟨0, by positivity⟩) mlCExUnconstrDecode (1 / 256) (by norm_num) hmse
  have hα : 0 ≤ α₀ := by norm_num [α₀]
  have hx_nn : ∀ i : Fin 1, 0 ≤ mlCExBase i := fun _ ↦ by simp [mlCExBase]; norm_num
  have hpos_code : ∀ idx : Fin (2 ^ 30), 0 < mlCExUnconstrDecode idx 0 := fun idx ↦ by
    rcases hidx : idx.1 with _ | _ | k
    · simp [mlCExUnconstrDecode, hidx, mlCExBase]
    · simp [mlCExUnconstrDecode, hidx, mlCExSpike]
    · simp only [mlCExUnconstrDecode, hidx, WithLp.ofLp_toLp]
      have hlt : ((k + 2 : ℕ) : ℝ) < (2 ^ 30 : ℝ) := by
        have : k + 2 < 2 ^ 30 := by omega
        exact_mod_cast this
      have hdiv : ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 30 : ℝ)) < 1 / 8 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hprob_le :
      (poissonProductMeasure hα mlCExBase hx_nn).real
        {ω | perSymbolMSE 1 mlCExBase (C.poissonMLDenoiser α₀ (yObs ω)) ≤
          poissonMLConst1 (1 / 4) (1 / 2) * C.distortion +
            poissonMLConst2 (1 / 4) (1 / 2) (1 / 2) *
              Real.sqrt (C.rate / ((1 : ℝ) * α₀))} ≤ 8000 / 8003 := by
    have hsub :
        {ω : Fin 1 → ℕ | perSymbolMSE 1 mlCExBase (C.poissonMLDenoiser α₀ (yObs ω)) ≤
          poissonMLConst1 (1 / 4) (1 / 2) * C.distortion +
            poissonMLConst2 (1 / 4) (1 / 2) (1 / 2) *
              Real.sqrt (C.rate / ((1 : ℝ) * α₀))} ⊆ {(0 : Fin 1 → ℕ)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      rw [Set.mem_singleton_iff]
      rcases Nat.eq_zero_or_pos (ω 0) with hω0 | hω1
      · ext i; rw [Fin.eq_zero i, hω0]; rfl
      exfalso
      generalize hxhat : C.poissonMLDenoiser α₀ (yObs ω) = xhat at hω
      have hden := C.isPoissonMLDenoiser_poissonMLDenoiser α₀ (yObs ω)
      rw [hxhat] at hden
      have hspike_mem : mlCExSpike ∈ C.codebook := ⟨⟨1, by norm_num⟩, rfl⟩
      rcases (mem_codebook_iff C).mp hden.1 with ⟨idx, hidx⟩
      rcases hidx_val : idx.1 with _ | _ | k
      · have hxhat_pos : 0 < xhat 0 := by rw [← hidx]; exact hpos_code idx
        have hxhat_le : xhat 0 ≤ 3 / 8 := by
          rw [← hidx]; change mlCExUnconstrDecode idx 0 ≤ 3 / 8
          simp [mlCExUnconstrDecode, hidx_val, mlCExBase]
        linarith [mlCExSpike_loss_lt hxhat_pos hxhat_le hω1, hden.2 mlCExSpike hspike_mem]
      · have hspike : xhat = mlCExSpike := by
          rw [← hidx]; change mlCExUnconstrDecode idx = mlCExSpike
          simp [mlCExUnconstrDecode, hidx_val]
        have hmse_gt : (15000 : ℝ) < perSymbolMSE 1 mlCExBase xhat := by
          rw [hspike, perSymbolMSE_def, norm_sub_sq_eq_sum, Fin.sum_univ_one]
          simp [mlCExBase, mlCExSpike]; norm_num
        have hbd : poissonMLConst1 (1 / 4) (1 / 2) * C.distortion +
            poissonMLConst2 (1 / 4) (1 / 2) (1 / 2) *
              Real.sqrt (C.rate / ((1 : ℝ) * α₀)) < 15000 := by
          simpa [C, α₀] using mlCExUnconstr_bound_lt_15000
        linarith
      · have hxhat_pos : 0 < xhat 0 := by rw [← hidx]; exact hpos_code idx
        have hxhat_le : xhat 0 ≤ 3 / 8 := by
          rw [← hidx]; change mlCExUnconstrDecode idx 0 ≤ 3 / 8
          simp only [mlCExUnconstrDecode, hidx_val, WithLp.ofLp_toLp]
          have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / (8 * (2 ^ 30 : ℝ)) := by positivity
          linarith
        linarith [mlCExSpike_loss_lt hxhat_pos hxhat_le hω1, hden.2 mlCExSpike hspike_mem]
    refine (measureReal_mono hsub
      (measure_ne_top (poissonProductMeasure hα mlCExBase hx_nn) _)).trans ?_
    let r : ℝ≥0 := ⟨α₀ * (3 / 8), mul_nonneg hα (by norm_num)⟩
    have hsing :
        (poissonProductMeasure hα mlCExBase hx_nn).real {(0 : Fin 1 → ℕ)} =
          Real.exp (-(3 / 8000 : ℝ)) := by
      have hset : {(0 : Fin 1 → ℕ)} = (fun ω : Fin 1 → ℕ ↦ ω 0) ⁻¹' {0} := by
        ext ω; simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; rw [Fin.eq_zero i, h]; rfl⟩
      rw [measureReal_def, hset,
        ← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton 0),
        (hasLaw_eval_poissonProductMeasure hα mlCExBase hx_nn 0).map_eq, ← measureReal_def]
      have hr_eq : (⟨α₀ * mlCExBase 0, mul_nonneg hα (hx_nn 0)⟩ : ℝ≥0) = r := by
        ext; simp [mlCExBase, r]
      have hr_val : (r : ℝ) = 3 / 8000 := by change α₀ * (3 / 8) = 3 / 8000; norm_num [α₀]
      rw [hr_eq, poissonMeasure_real_singleton, hr_val]; norm_num
    rw [hsing, Real.exp_neg]
    have hexp_ge : (8003 / 8000 : ℝ) ≤ Real.exp (3 / 8000) := by
      linarith [Real.add_one_le_exp (3 / 8000 : ℝ)]
    exact (inv_anti₀ (by norm_num) hexp_ge).trans_eq (by norm_num)
  have hrhs_eq : 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ) * C.rate + 2) = 8191 / 8192 := by
    simp only [C, LossyCompressionCode.ofBitRate_rate]
    rw [show -(1 / 2 : ℝ) * ((30 : ℕ) : ℝ) + 2 = (-13 : ℝ) by norm_num]; norm_num
  refine ⟨1 / 4, 1 / 2, Q, mlCExBase, C, α₀, 1 / 2, hα, hx_nn,
    by norm_num, by norm_num, by norm_num, ?_, Or.inl rfl, ?_, mlCExUnconstrDecode_injective,
    ?_, ?_, by norm_num [α₀], ⟨by norm_num, by norm_num⟩,
    hprob_le, hrhs_eq, by linarith⟩
  · intro q hq; rw [inOpenBox_iff]; intro i; fin_cases i
    rcases hq with h | h <;> simp [h] <;> norm_num
  · refine ⟨WithLp.toLp 2 (fun _ ↦ (7 / 16 : ℝ)), Or.inr rfl, fun h_eq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h_eq
    simp [mlCExBase] at h0; linarith
  · refine ⟨WithLp.toLp 2 (fun _ ↦ (7 / 16 : ℝ)), Or.inr rfl, ?_⟩
    rw [perSymbolMSE_def, norm_sub_sq_eq_sum, Fin.sum_univ_one]
    simp [C, mlCExUnconstrDecode, mlCExBase]; norm_num
  · intro c hc_mem i; fin_cases i
    rcases (mem_codebook_iff C).mp hc_mem with ⟨idx, rfl⟩
    exact hpos_code idx

end

end Papers.arxiv_2506_12693

end
