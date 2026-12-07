module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre C. Bellec, Takuya Koriyama, "Error
   estimation and adaptive tuning for unregularized robust M-estimator", arXiv:2312.13257,
   https://arxiv.org/abs/2312.13257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13257.Asymptotics
public import Papers.arxiv_2312_13257.Defs
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.LossWitnesses

import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Formalization Discrepancy Witness: Positive Semidefinite Covariance `Σ = 0`

Formalizes a standard-Lean-axioms-only counterexample to the literal statement of
`main.tex` lines 514–515 (`arXiv:2312.13257`), which states that
`Σ` is merely symmetric positive semidefinite with no additional assumptions on `(β*, Σ)`, whereas
the whitening transformation `G = X Σ^{-1/2}` (`main.tex:994`) requires `Σ` to be positive
definite.

## Main declarations

- `Papers.arxiv_2312_13257.psd_sigma_zero_standing_hypotheses`: verifies that `Σ = 0`, `β* = 0`,
  `p n = (n + 1) / 2` (`p n / n → 1 / 2 ∈ (0, 1)`), `scalarHuberLoss 1`, and `gaussianReal 0 1`
  satisfy symmetric PSD covariance together with `AsLoss`, `AsTuning`, and `AsNoise`.
- `Papers.arxiv_2312_13257.estOutOfSampleRisk_sigma_zero_tendstoInProbability`: shows that for any
  estimator sequence `βHat`, `estOutOfSampleRisk` under `Σ = 0` converges in probability to a
  strictly positive limit `(1 / 2) * m₂ / q₁ ^ 2 > 0`.
- `Papers.arxiv_2312_13257.refute_th_ofs_of_posSemidef_sigma`: proves unconditionally under
  standard Lean axioms that consistency fails at `Σ = 0`, refuting the PSD-only formulation and
  witnessing the sharp repair `Sigma.PosDef`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2312.13257`): lines 514–515, 645–652, 994.
Logged in `Papers/arxiv_2312_13257/README.md` under `## Formalization Notes`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2312_13257

section ErratumHelpers

private lemma deriv_deriv_huberLoss_eq_ite {x : ℝ} (hx : |x| ≠ 1) :
    deriv (deriv (scalarHuberLoss 1)) x = if |x| < 1 then (1 : ℝ) else 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hx1 : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hlt
    have hev : deriv (scalarHuberLoss 1) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hx1] with y hy
      rw [deriv_scalarHuberLoss zero_le_one,
        scalarHuberDeriv_of_abs_le (abs_le.mpr ⟨hy.1.le, hy.2.le⟩), id]
    simp [hlt, ((hasDerivAt_id x).congr_of_eventuallyEq hev).deriv]
  · rcases lt_or_gt_of_ne (show x ≠ 0 by intro rfl; norm_num at hgt) with hxneg | hxpos
    · have hxlt : x < -1 := by rw [abs_of_neg hxneg] at hgt; linarith
      have hev : deriv (scalarHuberLoss 1) =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hxlt] with y hy
        rw [Set.mem_Iio] at hy
        rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_of_le_neg zero_le_one hy.le]
      simp [hgt.le, ((hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq hev).deriv]
    · have hxgt : 1 < x := by rwa [abs_of_pos hxpos] at hgt
      have hev : deriv (scalarHuberLoss 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxgt] with y hy
        rw [Set.mem_Ioi] at hy
        rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_of_le zero_le_one hy.le]
      simp [hgt.le, ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev).deriv]

private lemma measurable_abs_lt_one_ind :
    Measurable (fun x : ℝ ↦ if |x| < 1 then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    measurable_const measurable_const

private lemma tendstoInProbability_avg_iidGaussian {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ x : ℝ, |g x| ≤ 1) :
    TendstoInProbability (iidNoiseMeasure (gaussianReal 0 1))
      (fun n ε ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (ε i))
      (fun _ ↦ ∫ x : ℝ, g x ∂(gaussianReal 0 1)) := by
  let m := ∫ x : ℝ, g x ∂(gaussianReal 0 1)
  have hm_bd : |m| ≤ 1 := by
    have h1 := norm_integral_le_integral_norm g (μ := gaussianReal 0 1)
    have hint1 : Integrable (fun x : ℝ ↦ ‖g x‖) (gaussianReal 0 1) :=
      Integrable.of_bound hg_meas.norm.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa using hg_bd x)
    have h2 : ∫ x : ℝ, ‖g x‖ ∂(gaussianReal 0 1) ≤ ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
      integral_mono hint1 (integrable_const 1) fun x ↦ by simpa using hg_bd x
    simpa [Real.norm_eq_abs, m] using h1.trans h2
  have hbound : ∀ n ≥ 1, ∫ ε : EuclideanSpace ℝ (Fin n),
      ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε i) - m) ^ 2
        ∂(iidNoiseMeasure (gaussianReal 0 1) n) ≤ 4 / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let μp : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let e := (WithLp.equiv 2 (Fin n → ℝ)).symm
    have he_meas : Measurable e := WithLp.measurable_toLp 2 (Fin n → ℝ)
    have hmap_int : ∫ ε : EuclideanSpace ℝ (Fin n),
        ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε i) - m) ^ 2
          ∂(iidNoiseMeasure (gaussianReal 0 1) n) =
        ∫ x : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, (g (x i) - m)) ^ 2 ∂μp := by
      rw [iidNoiseMeasure_def, integral_map he_meas.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_sub, e]
        have hinv : (n : ℝ)⁻¹ * ((n : ℝ) * m) = m := by field_simp [hn_pos.ne']
        rw [hinv]
        rfl
      · refine (((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)).sub
          measurable_const).pow_const 2).aestronglyMeasurable
        exact hg_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    rw [hmap_int]
    let Y : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ g (x i) - m
    have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun i ↦
      (hg_meas.comp (measurable_pi_apply i)).sub measurable_const
    have hY_bd : ∀ i x, |Y i x| ≤ 2 := fun i x ↦ by
      dsimp [Y]
      exact (abs_sub (g (x i)) m).trans (by linarith [hg_bd (x i)])
    have hY_int : ∀ i, Integrable (Y i) μp := fun i ↦
      Integrable.of_bound (hY_meas i).aestronglyMeasurable 2
        (Eventually.of_forall fun x ↦ by simpa using hY_bd i x)
    have hY_zero : ∀ i, ∫ x, Y i x ∂μp = 0 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
      have hmp_int : ∫ x, (fun t : ℝ ↦ g t - m) (Function.eval i x) ∂μp =
          ∫ t : ℝ, (g t - m) ∂(gaussianReal 0 1) := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
          (hg_meas.sub measurable_const).aestronglyMeasurable]
      change ∫ x, (fun t : ℝ ↦ g t - m) (Function.eval i x) ∂μp = 0
      rw [hmp_int]
      have hg_int : Integrable g (gaussianReal 0 1) :=
        Integrable.of_bound hg_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun t ↦ by simpa using hg_bd t)
      rw [integral_sub hg_int (integrable_const m), integral_const]
      simp [m]
    have hindep : iIndepFun Y μp :=
      iIndepFun_pi (X := fun _ t ↦ g t - m) (fun _ ↦ (hg_meas.sub measurable_const).aemeasurable)
    have hsq_exp : ∀ x : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i x) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Y i x * Y j x := fun x ↦ by
      rw [mul_pow, sq (∑ i : Fin n, Y i x), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    have hY_mul_int : ∀ i j : Fin n, Integrable (fun x ↦ Y i x * Y j x) μp := fun i j ↦
      Integrable.of_bound ((hY_meas i).mul (hY_meas j)).aestronglyMeasurable 4
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Y i x| * |Y j x| ≤ 2 * 2 :=
                mul_le_mul (hY_bd i x) (hY_bd j x) (abs_nonneg _) (by norm_num)
            _ = 4 := by norm_num)
    have hint_eq : (fun x : Fin n → ℝ ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, Y i x) ^ 2) =
        fun x ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Y i x * Y j x := funext hsq_exp
    rw [hint_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hY_mul_int i j]
    have hcross : ∀ i : Fin n, ∑ j : Fin n, ∫ x, Y i x * Y j x ∂μp ≤ 4 := fun i ↦ by
      have hterm : ∀ j : Fin n, ∫ x, Y i x * Y j x ∂μp =
          if j = i then ∫ x, (Y i x) ^ 2 ∂μp else 0 := fun j ↦ by
        split_ifs with hji
        · subst hji; refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
        · have hij := hindep.indepFun (Ne.symm hji)
          rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hij
            (hY_int i).aestronglyMeasurable (hY_int j).aestronglyMeasurable,
            hY_zero i, zero_mul]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hle4 : ∫ x, (Y i x) ^ 2 ∂μp ≤ ∫ _ : Fin n → ℝ, (4 : ℝ) ∂μp :=
        integral_mono ((hY_mul_int i i).congr (Eventually.of_forall fun x ↦ by simp [sq]))
          (integrable_const 4) fun x ↦ by
            rw [← sq_abs]
            nlinarith [hY_bd i x, abs_nonneg (Y i x)]
      simpa [μp] using hle4
    calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∫ x, ∑ j : Fin n, Y i x * Y j x ∂μp
        = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∫ x, Y i x * Y j x ∂μp := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finsetSum _ fun j _ ↦ hY_mul_int i j
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _ : Fin n, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcross i) (sq_nonneg _)
      _ = 4 / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  rw [tendstoInProbability_def]
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (ε * δ ^ 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hnn : 0 ≤ (iidNoiseMeasure (gaussianReal 0 1) n).real
      {ε_v | δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m|} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hsub : {ε_v : EuclideanSpace ℝ (Fin n) |
        δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m|} ⊆
      {ε_v : EuclideanSpace ℝ (Fin n) |
        δ ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m) ^ 2} := fun ε_v hω ↦ by
    have h1 : δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m| := hω
    simpa [sq_abs] using pow_le_pow_left₀ hδ.le h1.le 2
  have hmeas_int : Integrable (fun ε_v : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m) ^ 2)
      (iidNoiseMeasure (gaussianReal 0 1) n) := by
    have hm1 : Measurable (fun ε_v : EuclideanSpace ℝ (Fin n) ↦
        ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m) ^ 2) := by
      refine ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)).sub
        measurable_const).pow_const 2
      exact hg_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    refine Integrable.of_bound hm1.aestronglyMeasurable 4 (Eventually.of_forall fun ε_v ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have havg : |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, g (ε_v i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |g (ε_v i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hg_bd _) (by positivity)
        _ = 1 := by simp [hn_pos.ne']
    have hdiff : |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m| ≤ 2 :=
      (abs_sub ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i)) m).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m)]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hmeas_int (δ ^ 2)
  have hmono_m : (iidNoiseMeasure (gaussianReal 0 1) n).real
      {ε_v | δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m|} ≤
      (iidNoiseMeasure (gaussianReal 0 1) n).real
        {ε_v | δ ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m) ^ 2} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have h1 : δ ^ 2 * (iidNoiseMeasure (gaussianReal 0 1) n).real
      {ε_v | δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m|} ≤ 4 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hmono_m (sq_nonneg δ)).trans (hmarkov.trans (hbound n hn1))
  have hlt : 4 / (n : ℝ) < ε * δ ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hN_lt : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
    have h4 : 4 / (ε * δ ^ 2) < (n : ℝ) := lt_of_lt_of_le hN hN_lt
    rw [div_lt_iff₀ hn_pos]
    have h4' := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hδ))).mp h4
    linarith
  have h2 : (iidNoiseMeasure (gaussianReal 0 1) n).real
      {ε_v | δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ε_v i) - m|} * δ ^ 2 < ε * δ ^ 2 := by
    linarith [h1, hlt]
  exact lt_of_mul_lt_mul_right h2 (sq_nonneg δ)

end ErratumHelpers

/-! ### 1. Positive Semidefinite `Σ = 0` Counterexample (`main.tex:514-515`) -/

section Counterexample

/-- Standing hypotheses satisfied by the `Σ = 0` counterexample configuration:
`p n = (n + 1) / 2` (`p n / n → 1 / 2 ∈ (0, 1)`), `Sigma n = 0` (symmetric positive semidefinite),
`βStar n = 0`, `scalarHuberLoss 1` (`AsLoss` and `AsTuning`), and `gaussianReal 0 1` (`AsNoise`). -/
theorem psd_sigma_zero_standing_hypotheses :
    let p : ℕ → ℕ := fun n ↦ (n + 1) / 2
    let Sigma : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ ↦ 0
    let γ : ℝ := 1 / 2
    0 < γ ∧ γ < 1 ∧
      Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ) ∧
      (∀ n, (Sigma n).IsSymm ∧ (Sigma n).PosSemidef) ∧
      AsLoss (scalarHuberLoss 1) ∧ AsTuning (scalarHuberLoss 1) ∧
      AsNoise (gaussianReal 0 1) (gaussianReal 0 1) (Measure.dirac 0) stdGaussianRealPotential ∧
      (∀ n : ℕ, Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
          minNormMEstimator (scalarHuberLoss 1) q.1 q.2) ∧
        ∀ q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n),
          IsMinOn (mEstimatorObj (scalarHuberLoss 1) q.1 q.2) Set.univ
            (minNormMEstimator (scalarHuberLoss 1) q.1 q.2)) := by
  intro p Sigma γ
  refine ⟨by norm_num, by norm_num, ?_, fun _ ↦ ⟨Matrix.isSymm_zero, Matrix.PosSemidef.zero⟩,
    asLoss_huberLoss, asTuning_huberLoss, asNoise_gaussianReal, fun n ↦ ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hdiv : ((p n : ℝ) / (n : ℝ)) - 1 / 2 =
        (((2 * p n : ℕ) : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
      push_cast; field_simp [hn_pos.ne']
    have hnat : n ≤ 2 * p n ∧ 2 * p n ≤ n + 1 := by dsimp [p]; omega
    have hdiff_nn : 0 ≤ (p n : ℝ) / (n : ℝ) - 1 / 2 := by
      rw [hdiv]; exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnat.1)) (by positivity)
    have hdiff_le : (p n : ℝ) / (n : ℝ) - 1 / 2 ≤ 1 / (2 * (n : ℝ)) := by
      rw [hdiv]
      exact div_le_div_of_nonneg_right
        (by linarith [show ((2 * p n : ℕ) : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hnat.2])
        (by positivity)
    rw [Real.dist_eq, abs_of_nonneg hdiff_nn]
    have hlt : 1 / (2 * (n : ℝ)) < ε := by
      have h1 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
      linarith
    exact hdiff_le.trans_lt hlt
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hp0 : p 0 = 0 := rfl
      have hm0 : (fun q : Matrix (Fin 0) (Fin (p 0)) ℝ × EuclideanSpace ℝ (Fin 0) ↦
          minNormMEstimator (scalarHuberLoss 1) q.1 q.2) = fun _ ↦ 0 := by
        ext q i; exact Fin.elim0 (hp0 ▸ i)
      refine ⟨hm0 ▸ measurable_const, fun q h _ ↦ by simp [mEstimatorObj_def]⟩
    · exact ⟨measurable_minNormMEstimator hn (convexOn_scalarHuberLoss zero_le_one)
        (differentiable_scalarHuberLoss zero_le_one) strictMinZero_huberLoss
        lipschitzWith_deriv_scalarHuberLoss_one abs_deriv_scalarHuberLoss_one_le_one,
        fun q ↦ isMinOn_minNormMEstimator hn (convexOn_scalarHuberLoss zero_le_one)
          (differentiable_scalarHuberLoss zero_le_one) strictMinZero_huberLoss q.1 q.2⟩

/-- Explicit asymptotic limit of `estOutOfSampleRisk` at `Σ = 0` under `scalarHuberLoss 1` and
`gaussianReal 0 1` noise: for any estimator sequence `βHat`, `estOutOfSampleRisk` converges in
probability to
`L = (1 / 2) * ∫ (deriv (scalarHuberLoss 1) z)^2 / ((gaussianReal 0 1).real {|z| < 1})^2 > 0`. -/
theorem estOutOfSampleRisk_sigma_zero_tendstoInProbability
    (βHat : ∀ n, Matrix (Fin n) (Fin ((n + 1) / 2)) ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin ((n + 1) / 2))) :
    let p : ℕ → ℕ := fun n ↦ (n + 1) / 2
    let m₂ : ℝ := ∫ z : ℝ, (deriv (scalarHuberLoss 1) z) ^ 2 ∂(gaussianReal 0 1)
    let q₁ : ℝ := (gaussianReal 0 1).real {z : ℝ | |z| < 1}
    let L : ℝ := (1 / 2) * m₂ / q₁ ^ 2
    0 < m₂ ∧ 0 < q₁ ∧ 0 < L ∧
      TendstoInProbability
        (fun n ↦ linearModelDataLaw (0 : Matrix (Fin (p n)) (Fin (p n)) ℝ) (gaussianReal 0 1) n)
        (fun n q ↦ estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1 (linearModelY q.1 0 q.2))
        (fun _ ↦ L) := by
  intro p m₂ q₁ L
  have hq₁_pos : 0 < q₁ := by
    have hset : {z : ℝ | |z| < 1} = Ioo (-1 : ℝ) 1 := by ext z; simp [abs_lt]
    dsimp [q₁]; rw [hset]
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((-1 : ℝ) : EReal)) (r := ((1 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.2 (by norm_num)) (by rw [EReal.preimage_coe_Ioo])
  have hm₂_pos : 0 < m₂ := by
    have hint : Integrable (fun z : ℝ ↦ (deriv (scalarHuberLoss 1) z) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound
        ((lipschitzWith_deriv_scalarHuberLoss_one.continuous.pow 2).aestronglyMeasurable) 1
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (abs_deriv_scalarHuberLoss_one_le_one z))
    have hsub : Ioo (1 / 2 : ℝ) 2 ⊆
        Function.support (fun z : ℝ ↦ (deriv (scalarHuberLoss 1) z) ^ 2) := by
      intro z hz
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff,
        deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_def]
      have hz1 : 0 < z := by linarith [hz.1]
      exact (lt_min zero_lt_one (lt_max_of_lt_right hz1)).ne'
    have hmeas_pos : 0 < gaussianReal 0 1 (Ioo (1 / 2 : ℝ) 2) :=
      (ENNReal.toReal_pos_iff.1 (TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := ((1 / 2 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.2 (by norm_num)) (by rw [EReal.preimage_coe_Ioo]))).1
    have hsupp :
        0 < gaussianReal 0 1 (Function.support fun z : ℝ ↦ (deriv (scalarHuberLoss 1) z) ^ 2) :=
      hmeas_pos.trans_le (measure_mono hsub)
    simpa [m₂] using (setIntegral_pos_iff_support_of_nonneg_ae (s := univ)
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint.integrableOn).2 (by rwa [inter_univ])
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨hm₂_pos, hq₁_pos, hL_pos, ?_⟩
  let μ : ∀ n, Measure (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun n ↦ linearModelDataLaw 0 (gaussianReal 0 1) n
  let A : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n q ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (deriv (scalarHuberLoss 1) (q.2 i)) ^ 2
  let B : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n q ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, if |q.2 i| < 1 then (1 : ℝ) else 0
  have hSnd : ∀ n, MeasurePreserving Prod.snd (μ n) (iidNoiseMeasure (gaussianReal 0 1) n) :=
    fun n ↦ by dsimp [μ]; rw [linearModelDataLaw_def]; exact measurePreserving_snd
  have hA_prob : TendstoInProbability μ A (fun _ ↦ m₂) := by
    rw [tendstoInProbability_def]
    intro δ hδ
    have h1 := (tendstoInProbability_def _ _ _).mp (tendstoInProbability_avg_iidGaussian
      (g := fun z ↦ (deriv (scalarHuberLoss 1) z) ^ 2)
      (lipschitzWith_deriv_scalarHuberLoss_one.continuous.pow 2).measurable
      (fun z ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_deriv_scalarHuberLoss_one_le_one z))) δ hδ
    have heq : ∀ n, (μ n).real {q | δ < |A n q - m₂|} =
        (iidNoiseMeasure (gaussianReal 0 1) n).real
          {ε | δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, (deriv (scalarHuberLoss 1) (ε i)) ^ 2 - m₂|} :=
      fun n ↦ by
      have hmset : MeasurableSet {ε : EuclideanSpace ℝ (Fin n) |
          δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, (deriv (scalarHuberLoss 1) (ε i)) ^ 2 - m₂|} :=
        measurableSet_lt measurable_const (((measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦
            (lipschitzWith_deriv_scalarHuberLoss_one.continuous.pow 2).measurable.comp
              (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)).sub
          measurable_const).norm)
      simpa [A, Measure.real] using congrArg ENNReal.toReal
        ((hSnd n).measure_preimage hmset.nullMeasurableSet)
    simp_rw [heq]; exact h1
  have hB_prob : TendstoInProbability μ B (fun _ ↦ q₁) := by
    rw [tendstoInProbability_def]
    intro δ hδ
    have hq₁_eq : q₁ = ∫ z : ℝ, (if |z| < 1 then (1 : ℝ) else 0) ∂(gaussianReal 0 1) := by
      have hfun : ∀ z : ℝ, (if |z| < 1 then (1 : ℝ) else 0) =
          Set.indicator {z : ℝ | |z| < 1} (fun _ ↦ (1 : ℝ)) z := fun z ↦ by simp [Set.indicator]
      simp_rw [hfun]
      rw [integral_indicator (measurableSet_lt continuous_abs.measurable measurable_const),
        setIntegral_const]
      simp [q₁, Measure.real]
    have h1 := (tendstoInProbability_def _ _ _).mp (tendstoInProbability_avg_iidGaussian
      (g := fun z ↦ if |z| < 1 then (1 : ℝ) else 0) measurable_abs_lt_one_ind
      (fun z ↦ by split_ifs <;> norm_num)) δ hδ
    rw [← hq₁_eq] at h1
    have heq : ∀ n, (μ n).real {q | δ < |B n q - q₁|} =
        (iidNoiseMeasure (gaussianReal 0 1) n).real
          {ε | δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, (if |ε i| < 1 then (1 : ℝ) else 0) - q₁|} := fun n ↦ by
      have hmset : MeasurableSet
          {ε : EuclideanSpace ℝ (Fin n) |
            δ < |(n : ℝ)⁻¹ * ∑ i : Fin n, (if |ε i| < 1 then (1 : ℝ) else 0) - q₁|} :=
        measurableSet_lt measurable_const (((measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ measurable_abs_lt_one_ind.comp
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)).sub
          measurable_const).norm)
      simpa [B, Measure.real] using congrArg ENNReal.toReal
        ((hSnd n).measure_preimage hmset.nullMeasurableSet)
    simp_rw [heq]; exact h1
  have hae_eq : ∀ᶠ n in atTop, ∀ᵐ q ∂(μ n),
      estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1 (linearModelY q.1 0 q.2) =
        ((p n : ℝ) / (n : ℝ)) * A n q / (B n q) ^ 2 := by
    filter_upwards [Ici_mem_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hX0 : ∀ᵐ q ∂(μ n), q.1 = 0 := by
      have hfst : (μ n).map Prod.fst = Measure.dirac 0 := by
        dsimp [μ]; rw [linearModelDataLaw_def, Measure.map_fst_prod,
          measure_univ, one_smul, TauCeti.Probability.matrixNormalMeasure_zero_right]
      have hnull : μ n {q | q.1 ≠ 0} = 0 := by
        have hpre :
            {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) | q.1 ≠ 0} =
            Prod.fst ⁻¹' ({0} : Set _)ᶜ := by ext q; simp
        rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton 0).compl, hfst]
        simp
      exact ae_iff.mpr hnull
    have hε_ne : ∀ᵐ q ∂(μ n), ∀ i : Fin n, |q.2 i| ≠ 1 := by
      rw [ae_all_iff]; intro i
      have hnull1 : (gaussianReal 0 1) ({(-1 : ℝ), 1} : Set ℝ) = 0 :=
        gaussianReal_absolutelyContinuous 0 one_ne_zero
          (Set.Countable.measure_zero (Set.to_countable _) volume)
      have hproj_mp : MeasurePreserving (fun ε : EuclideanSpace ℝ (Fin n) ↦ ε i)
          (iidNoiseMeasure (gaussianReal 0 1) n) (gaussianReal 0 1) := by
        have h1 : MeasurePreserving (WithLp.equiv 2 (Fin n → ℝ))
            (iidNoiseMeasure (gaussianReal 0 1) n)
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
          rw [iidNoiseMeasure_def,
            show (⇑(WithLp.equiv 2 (Fin n → ℝ))) = WithLp.ofLp from rfl,
            show (⇑(WithLp.equiv 2 (Fin n → ℝ)).symm) = WithLp.toLp 2 from rfl]
          refine ⟨WithLp.measurable_ofLp 2 (Fin n → ℝ), ?_⟩
          rw [Measure.map_map (WithLp.measurable_ofLp 2 (Fin n → ℝ))
            (WithLp.measurable_toLp 2 (Fin n → ℝ))]
          change Measure.map id (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = _
          exact Measure.map_id
        exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).comp h1
      have hae1 : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ∉ ({-1, 1} : Set ℝ) :=
        compl_mem_ae_iff.mpr hnull1
      have hfull := (hproj_mp.comp (hSnd n)).quasiMeasurePreserving.ae hae1
      filter_upwards [hfull] with q hq
      intro habs
      dsimp at hq
      rcases (abs_eq zero_le_one).mp habs with h1 | h1 <;> rw [h1] at hq <;> simp at hq
    filter_upwards [hX0, hε_ne] with q hq1 hq2
    rw [hq1, linearModelY_def]
    have h0lin : ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (0 : Matrix (Fin n) (Fin (p n)) ℝ).toEuclideanLin v = 0 := fun _ ↦ by ext i; simp
    rw [h0lin, zero_add]
    have hscore_fun : (fun y' : EuclideanSpace ℝ (Fin n) ↦
        mEstimatorResidScore (scalarHuberLoss 1) (βHat n) 0 y') =
        vecMap (deriv (scalarHuberLoss 1)) := by
      ext y' i; simp [mEstimatorResidScore_apply]
    have htrace : mEstimatorVTrace (scalarHuberLoss 1) (βHat n) 0 q.2 = (n : ℝ) * B n q := by
      rw [mEstimatorVTrace_def, hscore_fun, jacobianTrace_def]
      have hdiff_i : ∀ i : Fin n, DifferentiableAt ℝ (deriv (scalarHuberLoss 1)) (q.2 i) := fun i ↦
        (sq_deriv_add_deriv_deriv_scalarHuberLoss_one_ge_one (hq2 i)).1
      have hfd := (hasFDerivAt_vecMap hdiff_i).fderiv
      rw [← jacobianTrace_def, jacobianTrace_eq_matrix_trace hfd, Matrix.trace_diagonal]
      simp_rw [deriv_deriv_huberLoss_eq_ite (hq2 _)]
      dsimp [B]; field_simp [hn_pos.ne']
    have hscore_sq : ‖mEstimatorResidScore (scalarHuberLoss 1) (βHat n) 0 q.2‖ ^ 2 =
        (n : ℝ) * A n q := by
      change ‖(fun y' ↦ mEstimatorResidScore (scalarHuberLoss 1) (βHat n) 0 y') q.2‖ ^ 2 =
        (n : ℝ) * A n q
      rw [hscore_fun, EuclideanSpace.norm_sq_eq]
      simp only [vecMap_apply, Real.norm_eq_abs, sq_abs]
      dsimp [A]; field_simp [hn_pos.ne']
    rw [estOutOfSampleRisk_def, hscore_sq, htrace]
    dsimp [p]; field_simp [hn_pos.ne']
  obtain ⟨_, _, hp_lim, _, _, _, _, _⟩ := psd_sigma_zero_standing_hypotheses
  rw [tendstoInProbability_def]
  intro δ hδ
  have hL_diff : ∀ {p_r a b : ℝ}, |p_r - 1 / 2| ≤ min (1 / 4) (δ * q₁ ^ 2 / (8 * (m₂ + 1))) →
      |a - m₂| ≤ min 1 (δ * q₁ ^ 2 / 8) → |b - q₁| ≤ min (q₁ / 2) (δ * q₁ ^ 3 / (24 * (m₂ + 1))) →
      |p_r * a / b ^ 2 - L| ≤ δ := by
    intro p_r a b hp_r ha hb
    have hb_lo : q₁ / 2 ≤ b := by linarith [(abs_le.mp (hb.trans (min_le_left _ _))).1]
    have hb_hi : b ≤ 3 * q₁ / 2 := by linarith [(abs_le.mp (hb.trans (min_le_left _ _))).2]
    have hb_pos : 0 < b := lt_of_lt_of_le (half_pos hq₁_pos) hb_lo
    have ha_hi : |a| ≤ m₂ + 1 := by
      have h1 : |a - m₂| ≤ 1 := ha.trans (min_le_left _ _)
      have h2 := abs_sub_le a m₂ 0
      rw [sub_zero, sub_zero, abs_of_pos hm₂_pos] at h2
      linarith
    have hden_pos : 0 < b ^ 2 * q₁ ^ 2 := by positivity
    have halg : p_r * a / b ^ 2 - L =
        ((p_r - 1 / 2) * a * q₁ ^ 2 + (1 / 2) * (a - m₂) * q₁ ^ 2 +
          (1 / 2) * m₂ * (q₁ + b) * (q₁ - b)) / (b ^ 2 * q₁ ^ 2) := by
      dsimp [L]; field_simp [hb_pos.ne', hq₁_pos.ne']; ring
    rw [halg, abs_div, abs_of_pos hden_pos]
    have hqb_nn : 0 ≤ q₁ + b := add_nonneg hq₁_pos.le hb_pos.le
    have hqb_le : |q₁ + b| ≤ 5 * q₁ / 2 := by rw [abs_of_nonneg hqb_nn]; linarith
    have hnum : |(p_r - 1 / 2) * a * q₁ ^ 2 + (1 / 2) * (a - m₂) * q₁ ^ 2 +
        (1 / 2) * m₂ * (q₁ + b) * (q₁ - b)| ≤
        |p_r - 1 / 2| * (m₂ + 1) * q₁ ^ 2 + (1 / 2) * |a - m₂| * q₁ ^ 2 +
          (1 / 2) * (m₂ + 1) * (5 * q₁ / 2) * |b - q₁| := by
      have ht1 : |(p_r - 1 / 2) * a * q₁ ^ 2| ≤ |p_r - 1 / 2| * (m₂ + 1) * q₁ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg q₁)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_hi (abs_nonneg _)) (sq_nonneg q₁)
      have ht2 : |(1 / 2) * (a - m₂) * q₁ ^ 2| = (1 / 2) * |a - m₂| * q₁ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg q₁)]
      have ht3 : |(1 / 2) * m₂ * (q₁ + b) * (q₁ - b)| ≤
          (1 / 2) * (m₂ + 1) * (5 * q₁ / 2) * |b - q₁| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
          abs_of_pos hm₂_pos, abs_sub_comm q₁ b]
        have hm2_le : m₂ ≤ m₂ + 1 := by linarith
        gcongr
      calc |(p_r - 1 / 2) * a * q₁ ^ 2 + (1 / 2) * (a - m₂) * q₁ ^ 2 +
            (1 / 2) * m₂ * (q₁ + b) * (q₁ - b)|
          ≤ |(p_r - 1 / 2) * a * q₁ ^ 2 + (1 / 2) * (a - m₂) * q₁ ^ 2| +
            |(1 / 2) * m₂ * (q₁ + b) * (q₁ - b)| := abs_add_le _ _
        _ ≤ (|(p_r - 1 / 2) * a * q₁ ^ 2| + |(1 / 2) * (a - m₂) * q₁ ^ 2|) +
            |(1 / 2) * m₂ * (q₁ + b) * (q₁ - b)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by linarith
    have hden_lo : q₁ ^ 4 / 4 ≤ b ^ 2 * q₁ ^ 2 := by
      have hb2 : (q₁ / 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb_lo 2
      nlinarith [sq_nonneg q₁]
    have hnum_le : |p_r - 1 / 2| * (m₂ + 1) * q₁ ^ 2 + (1 / 2) * |a - m₂| * q₁ ^ 2 +
        (1 / 2) * (m₂ + 1) * (5 * q₁ / 2) * |b - q₁| ≤ δ * (q₁ ^ 4 / 4) := by
      have hp1 : |p_r - 1 / 2| ≤ δ * q₁ ^ 2 / (8 * (m₂ + 1)) := hp_r.trans (min_le_right _ _)
      have ha1 : |a - m₂| ≤ δ * q₁ ^ 2 / 8 := ha.trans (min_le_right _ _)
      have hb1 : |b - q₁| ≤ δ * q₁ ^ 3 / (24 * (m₂ + 1)) := hb.trans (min_le_right _ _)
      have hterm1 : |p_r - 1 / 2| * (m₂ + 1) * q₁ ^ 2 ≤ δ * q₁ ^ 4 / 8 := by
        calc |p_r - 1 / 2| * (m₂ + 1) * q₁ ^ 2
            ≤ (δ * q₁ ^ 2 / (8 * (m₂ + 1))) * (m₂ + 1) * q₁ ^ 2 := by gcongr
          _ = δ * q₁ ^ 4 / 8 := by field_simp [(show 0 < m₂ + 1 by positivity).ne']
      have hterm2 : (1 / 2 : ℝ) * |a - m₂| * q₁ ^ 2 ≤ δ * q₁ ^ 4 / 16 := by
        calc (1 / 2 : ℝ) * |a - m₂| * q₁ ^ 2
            ≤ (1 / 2 : ℝ) * (δ * q₁ ^ 2 / 8) * q₁ ^ 2 := by gcongr
          _ = δ * q₁ ^ 4 / 16 := by ring
      have hterm3 : (1 / 2 : ℝ) * (m₂ + 1) * (5 * q₁ / 2) * |b - q₁| ≤ δ * q₁ ^ 4 / 16 := by
        calc (1 / 2 : ℝ) * (m₂ + 1) * (5 * q₁ / 2) * |b - q₁|
            ≤ (1 / 2 : ℝ) * (m₂ + 1) * (5 * q₁ / 2) *
                (δ * q₁ ^ 3 / (24 * (m₂ + 1))) := by gcongr
          _ = (5 / 96 : ℝ) * (δ * q₁ ^ 4) := by
              field_simp [(show 0 < m₂ + 1 by positivity).ne']; ring
          _ ≤ δ * q₁ ^ 4 / 16 := by nlinarith [mul_nonneg hδ.le (pow_nonneg hq₁_pos.le 4)]
      linarith
    rw [div_le_iff₀ hden_pos]
    calc |(p_r - 1 / 2) * a * q₁ ^ 2 + (1 / 2) * (a - m₂) * q₁ ^ 2 +
          (1 / 2) * m₂ * (q₁ + b) * (q₁ - b)|
        ≤ δ * (q₁ ^ 4 / 4) := hnum.trans hnum_le
      _ ≤ δ * (b ^ 2 * q₁ ^ 2) := mul_le_mul_of_nonneg_left hden_lo hδ.le
  let r₁ : ℝ := min (1 / 4) (δ * q₁ ^ 2 / (8 * (m₂ + 1)))
  let r₂ : ℝ := min 1 (δ * q₁ ^ 2 / 8)
  let r₃ : ℝ := min (q₁ / 2) (δ * q₁ ^ 3 / (24 * (m₂ + 1)))
  have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
  have hr₂ : 0 < r₂ := lt_min one_pos (by positivity)
  have hr₃ : 0 < r₃ := lt_min (half_pos hq₁_pos) (by positivity)
  have hp_ev : ∀ᶠ n in atTop, |(p n : ℝ) / (n : ℝ) - 1 / 2| ≤ r₁ :=
    (hp_lim.eventually (Metric.ball_mem_nhds (1 / 2 : ℝ) hr₁)).mono fun n hn ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hn.le
  rw [tendstoInProbability_def] at hA_prob hB_prob
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hA_prob r₂ hr₂).add (hB_prob r₃ hr₃))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp_ev, hae_eq] with n hpn hae
  have hae_sub : ∀ᵐ q ∂(μ n), q ∈ ({q | δ < |estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
      (linearModelY q.1 0 q.2) - L|} : Set _) →
      q ∈ ({q | r₂ < |A n q - m₂|} ∪ {q | r₃ < |B n q - q₁|} : Set _) := by
    filter_upwards [hae] with q hq hδ_gt
    rw [hq] at hδ_gt
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    exact absurd (hL_diff hpn hnot.1 hnot.2) (not_le_of_gt hδ_gt)
  have hle_m : (μ n) {q | δ < |estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
      (linearModelY q.1 0 q.2) - L|} ≤
      (μ n) ({q | r₂ < |A n q - m₂|} ∪ {q | r₃ < |B n q - q₁|}) :=
    measure_mono_ae hae_sub
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_m).trans (measureReal_union_le _ _)

/-- **Refutation of the literal PSD-only formulation of Theorem 1 (`\label{th:ofs}`,
`main.tex:514-515, 645-652`)**: assuming only `(Sigma n).IsSymm ∧ (Sigma n).PosSemidef` without
`Sigma.PosDef`, `outOfSampleRisk - estOutOfSampleRisk` fails to converge in probability to `0`
(witnessed by `Sigma = 0`, `β* = 0`, `p n = (n + 1) / 2`, `scalarHuberLoss 1`, and
`gaussianReal 0 1`). -/
theorem refute_th_ofs_of_posSemidef_sigma :
    ¬ (∀ (p : ℕ → ℕ) (γ : ℝ)
        (Sigma : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
        (βStar : ∀ n, EuclideanSpace ℝ (Fin (p n)))
        (ρ : ℝ → ℝ) (F_eps F F_tilde : Measure ℝ) (φ : ℝ → ℝ)
        (βHat : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin (p n))),
        0 < γ → γ < 1 → Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ) →
        (∀ n, (Sigma n).IsSymm ∧ (Sigma n).PosSemidef) →
        AsLoss ρ → AsNoise F_eps F F_tilde φ →
        (∀ n : ℕ,
          Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
            βHat n q) ∧
          ∀ q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n),
            IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (βHat n q)) →
        TendstoInProbability
          (fun n ↦ linearModelDataLaw (Sigma n) F_eps n)
          (fun n q ↦
            outOfSampleRisk (Sigma n) (βStar n)
                (βHat n (q.1, linearModelY q.1 (βStar n) q.2)) -
              estOutOfSampleRisk ρ (βHat n) q.1 (linearModelY q.1 (βStar n) q.2))
          (fun _ ↦ 0)) := by
  intro hall
  let p : ℕ → ℕ := fun n ↦ (n + 1) / 2
  let Sigma : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ ↦ 0
  let βStar : ∀ n, EuclideanSpace ℝ (Fin (p n)) := fun _ ↦ 0
  let βHat : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (p n)) := fun _ q ↦ minNormMEstimator (scalarHuberLoss 1) q.1 q.2
  obtain ⟨hγ0, hγ1, hp_lim, hSigma, hloss, -, hnoise, hβ⟩ := psd_sigma_zero_standing_hypotheses
  have hconc := hall p (1 / 2) Sigma βStar (scalarHuberLoss 1) (gaussianReal 0 1) (gaussianReal 0 1)
    (Measure.dirac 0) stdGaussianRealPotential βHat hγ0 hγ1 hp_lim hSigma hloss hnoise hβ
  obtain ⟨_, _, hL_pos, hRhat⟩ := estOutOfSampleRisk_sigma_zero_tendstoInProbability βHat
  rw [tendstoInProbability_def] at hRhat hconc
  set m₂ : ℝ := ∫ z : ℝ, (deriv (scalarHuberLoss 1) z) ^ 2 ∂(gaussianReal 0 1)
  set q₁ : ℝ := (gaussianReal 0 1).real {z : ℝ | |z| < 1}
  set L : ℝ := (1 / 2) * m₂ / q₁ ^ 2
  let μ : ∀ n, Measure (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun n ↦ linearModelDataLaw (Sigma n) (gaussianReal 0 1) n
  have hL3 : 0 < L / 3 := by positivity
  have ht1 : Tendsto (fun n ↦ (μ n).real {q | L / 3 < |estOutOfSampleRisk (scalarHuberLoss 1)
      (βHat n) q.1 (linearModelY q.1 0 q.2) - L|}) atTop (𝓝 0) := hRhat (L / 3) hL3
  have ht2 : Tendsto (fun n ↦ (μ n).real {q | L / 3 < |0 - estOutOfSampleRisk (scalarHuberLoss 1)
      (βHat n) q.1 (linearModelY q.1 0 q.2) - 0|}) atTop (𝓝 0) := by
    simpa [μ, Sigma, βStar, outOfSampleRisk_zero] using hconc (L / 3) hL3
  have hsum : Tendsto (fun n ↦
      (μ n).real {q | L / 3 < |estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
        (linearModelY q.1 0 q.2) - L|} +
      (μ n).real {q | L / 3 < |0 - estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
        (linearModelY q.1 0 q.2) - 0|}) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  have hge1 : ∀ n : ℕ, 1 ≤
      (μ n).real {q | L / 3 < |estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
        (linearModelY q.1 0 q.2) - L|} +
      (μ n).real {q | L / 3 < |0 - estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
        (linearModelY q.1 0 q.2) - 0|} := fun n ↦ by
    have huniv : (Set.univ : Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n))) ⊆
        {q | L / 3 < |estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
          (linearModelY q.1 0 q.2) - L|} ∪
        {q | L / 3 < |0 - estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
          (linearModelY q.1 0 q.2) - 0|} := fun q _ ↦ by
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have h1 := (abs_le.mp hnot.1).1
      have h2 := abs_le.mp hnot.2
      simp only [zero_sub, sub_zero] at h2
      linarith [h1, h2.1, hL_pos]
    have hprob1 : (μ n).real Set.univ = 1 := by simp [μ]
    calc (1 : ℝ) = (μ n).real Set.univ := hprob1.symm
      _ ≤ (μ n).real {q | L / 3 < |estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
            (linearModelY q.1 0 q.2) - L|} +
          (μ n).real {q | L / 3 < |0 - estOutOfSampleRisk (scalarHuberLoss 1) (βHat n) q.1
            (linearModelY q.1 0 q.2) - 0|} :=
        (measureReal_mono huniv (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum (Eventually.of_forall hge1)
  linarith

end Counterexample

end Papers.arxiv_2312_13257

end
