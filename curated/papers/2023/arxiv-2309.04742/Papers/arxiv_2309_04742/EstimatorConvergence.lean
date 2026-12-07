module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04742.EstimatorMoments

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Moments.Covariance

/-!
# Estimator Convergence and A Priori Moment Bounds for ALDI

Uniform-in-time, $J$-independent $L^p(\Omega)$ convergence rates for the mean-field particle
estimators (`prop:convergence_estimators` Items 1–5), uniform $L^p(\Omega)$ moment bounds for the
interacting particle system empirical covariance (`prop:convergence_estimators` Items 6–7), and the
$J$-independent a priori $L^p(\Omega)$ bound on $\Delta_s^2$ and $\Delta_s$
(`prop:apriori_moment_bound`) for Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich, *Affine
Invariant ensemble transform methods to improve predictive uncertainty in neural networks*
(`arXiv:2309.04742v1`), under standard Lean axioms.

## Source correspondence

- `journal.tex` (`arXiv:2309.04742v1`): Section 3.2
  (`prop:apriori_moment_bound`, lines 651–656), Section C.2 (lines 1558–1636), and Section C.3
  (`prop:convergence_estimators`, lines 1802–1949).

## Formalization notes

See `Papers/arxiv_2309_04742/Errata.lean` and `Papers/arxiv_2309_04742/README.md` for Item 7
(`line 1824`), where the outer $L^p(\Omega)$ norm omitted in the print display is present in
`ips_cov_matOpNorm_moment_le`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev piGauss {D : ℕ} (m₀ : Vec D) (P₀ : Mat D) (J : ℕ) :=
  Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀

/-! ### 5. Proposition C.3: Convergence of Mean-Field Estimators and IPS Moments -/

section EstimatorConvergence

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) (P_prior : Matrix (Fin D) (Fin D) ℝ)
  (m₀ : EuclideanSpace ℝ (Fin D)) (P₀ : Matrix (Fin D) (Fin D) ℝ)

private lemma continuous_avg_eta_mat_sub {n J : ℕ} (s : ℝ) (g : Vec D → Mat n)
    (hg : ∀ i k, Continuous (fun x ↦ g x i k)) (M : Mat n) (i k : Fin n) :
    Continuous (fun ω : Fin J → Vec D ↦ (((J : ℝ)⁻¹) • ∑ j : Fin J,
      (g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - M)) i k) := by
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul]
  exact continuous_const.mul (continuous_finset_sum_aux Finset.univ fun j _ ↦ ((hg i k).comp
    ((continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp (continuous_apply j))).sub
    continuous_const)

private lemma memLp_matFrobNorm_avg_eta_sub {n J : ℕ} {p : ℝ} (hp : 1 ≤ p) (s : ℝ)
    (g : Vec D → Mat n) (hg : ∀ i k, Continuous (fun x ↦ g x i k)) (M : Mat n)
    (hLp : ∀ j i k, MemLp (fun ω : Fin J → Vec D ↦
      g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) i k - M i k)
      (ENNReal.ofReal (2 * p)) (piGauss m₀ P₀ J)) :
    MemLp (fun ω : Fin J → Vec D ↦ matFrobNorm (((J : ℝ)⁻¹) • ∑ j : Fin J,
      (g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - M)))
      (ENNReal.ofReal p) (piGauss m₀ P₀ J) := by
  have hsum : MemLp (fun ω : Fin J → Vec D ↦ ∑ i : Fin n, ∑ k : Fin n, |(((J : ℝ)⁻¹) • ∑ j : Fin J,
      (g (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - M)) i k|)
      (ENNReal.ofReal p) (piGauss m₀ P₀ J) :=
    memLp_finset_sum_fun' Finset.univ fun i _ ↦ memLp_finset_sum_fun' Finset.univ fun k _ ↦
      (((memLp_finset_sum_fun' Finset.univ fun j _ ↦ (hLp j i k).mono_exponent
        (ENNReal.ofReal_le_ofReal (by linarith : p ≤ 2 * p))).const_mul (J : ℝ)⁻¹).norm).ae_eq
        (.of_forall fun ω ↦ by simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
          smul_eq_mul, Real.norm_eq_abs])
  exact hsum.mono (continuous_matFrobNorm_comp _
    (continuous_avg_eta_mat_sub Φ d m_prior P_prior m₀ P₀ s g hg M)).aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (matFrobNorm_nonneg _),
      Real.norm_of_nonneg (by positivity)]; exact matFrobNorm_le_sum_abs _)

end EstimatorConvergence

section EstimatorConvergenceMain

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D)) {P_prior : Matrix (Fin D) (Fin D) ℝ}
  (hPprior : P_prior.PosDef) (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ}
  (hP₀ : P₀.PosSemidef)

include hPprior hP₀

private lemma integral_eta_sub_meanFieldMean_eq_zero {J : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Fin J) :
    ∫ ω : Fin J → Vec D, (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s) ∂(piGauss m₀ P₀ J) = 0 := by
  let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
  rw [integral_comp_eta (J := J) Φ d m_prior m₀ hPprior hP₀ hs j (g := fun x ↦ x - m_s)
    (by fun_prop), meanFieldMeasure_def, integral_sub (f := fun x ↦ x)
    (IsGaussian.integrable_id (μ := multivariateGaussian m_s P_s)) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  change (∫ x, x ∂multivariateGaussian m_s P_s) - m_s = 0
  rw [integral_id_multivariateGaussian, sub_self]

private lemma integral_eta_sq_sub_trace_eq_zero {J : ℕ} {s : ℝ} (hs : 0 ≤ s) (j : Fin J) :
    ∫ ω : Fin J → Vec D, (‖aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖ ^ 2 -
        (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace) ∂(piGauss m₀ P₀ J) = 0 := by
  set m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  set P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s; set μ_s := multivariateGaussian m_s P_s
  have hPs : P_s.PosSemidef := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s
  have hlp2 : MemLp (fun x : Vec D ↦ ‖x - m_s‖) 2 μ_s :=
    ((IsGaussian.memLp_id μ_s 2 ENNReal.ofNat_ne_top).sub (memLp_const m_s)).norm
  have htr : ∫ x : Vec D, ‖x - m_s‖ ^ 2 ∂μ_s = P_s.trace := by
    simpa [μ_s, TauCeti.Probability.covMatrix_multivariateGaussian m_s hPs] using
      TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (μ := μ_s) IsGaussian.memLp_two_id m_s
  rw [integral_comp_eta (J := J) Φ d m_prior m₀ hPprior hP₀ hs j
    (g := fun x ↦ ‖x - m_s‖ ^ 2 - P_s.trace) (by fun_prop), meanFieldMeasure_def]
  change ∫ x, ‖x - m_s‖ ^ 2 - P_s.trace ∂μ_s = 0
  rw [integral_sub (by simpa only [Pi.mul_def, sq] using hlp2.integrable_mul hlp2)
    (integrable_const _), integral_const, probReal_univ, one_smul, htr, sub_self]

private lemma integral_eta_entry_mul_sub_cov_eq_zero {J : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (j : Fin J) (i k : Fin D) :
    ∫ ω : Fin J → Vec D, ((aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s).ofLp i *
      (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) -
        meanFieldMean Φ d m_prior P_prior m₀ P₀ s).ofLp k -
        meanFieldCov Φ d m_prior P_prior m₀ P₀ s i k) ∂(piGauss m₀ P₀ J) = 0 := by
  set m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  set P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s; set μ_s := multivariateGaussian m_s P_s
  have hPs : P_s.PosSemidef := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s
  have hi_lp : MemLp (fun x : Vec D ↦ x i - m_s i) 2 μ_s := ((EuclideanSpace.proj (𝕜 := ℝ)
    i).comp_memLp' (IsGaussian.memLp_id μ_s 2 ENNReal.ofNat_ne_top)).sub (memLp_const _)
  have hk_lp : MemLp (fun x : Vec D ↦ x k - m_s k) 2 μ_s := ((EuclideanSpace.proj (𝕜 := ℝ)
    k).comp_memLp' (IsGaussian.memLp_id μ_s 2 ENNReal.ofNat_ne_top)).sub (memLp_const _)
  have hcov : ∫ x : Vec D, (x.ofLp i - m_s.ofLp i) * (x.ofLp k - m_s.ofLp k) ∂μ_s = P_s i k := by
    simpa only [ProbabilityTheory.covariance,
      TauCeti.Probability.integral_eval_multivariateGaussian m_s P_s i,
      TauCeti.Probability.integral_eval_multivariateGaussian m_s P_s k] using
      ProbabilityTheory.covariance_eval_multivariateGaussian hPs i k (μ := m_s)
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [integral_comp_eta (J := J) Φ d m_prior m₀ hPprior hP₀ hs j
    (g := fun x ↦ (x.ofLp i - m_s.ofLp i) * (x.ofLp k - m_s.ofLp k) - P_s i k) (by fun_prop),
    meanFieldMeasure_def]
  change ∫ x : Vec D, (x.ofLp i - m_s.ofLp i) * (x.ofLp k - m_s.ofLp k) - P_s i k ∂μ_s = 0
  have hint : Integrable (fun x : Vec D ↦ (x.ofLp i - m_s.ofLp i) * (x.ofLp k - m_s.ofLp k)) μ_s :=
    (hi_lp.integrable_mul hk_lp).congr (.of_forall fun _ ↦ rfl)
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, hcov,
    sub_self]

/-- **Proposition C.3 Item 1** (`prop:convergence_estimators`):
`‖empMean (η_s) - m_s‖_p ≤ C_{p,T} * J^(-1/2)` uniformly for `J ≥ 1` and `s ∈ [0, T]`. -/
theorem estimator_mean_convergence (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldMean Φ d m_prior P_prior m₀ P₀ s‖) ≤ C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  let M : ℝ := Real.sqrt (Real.exp (max T 0) * matFrobNorm P₀) * stdGaussianNormLp D (2 * p)
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _)
    (by rw [stdGaussianNormLp_def]; exact rvLpNorm_nonneg _ _ _)
  have hhm := highMomentsConst_nonneg p
  refine ⟨(D : ℝ) * highMomentsConst p * M, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J; let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  let ξ : Fin J → (Fin J → Vec D) → Vec D :=
    fun j ω ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j) - m_s
  have hbdd : ∀ j, MemLp (fun ω ↦ ‖ξ j ω‖) (ENNReal.ofReal (2 * p)) ℙJ ∧
      rvLpNorm ℙJ (2 * p) (fun ω ↦ ‖ξ j ω‖) ≤ M := fun j ↦ by
    simpa only [zero_add, one_mul] using memLp_and_rvLpNorm_comp_eta_of_linear_growth Φ d m_prior m₀
      hPprior hP₀ (by linarith : 1 ≤ 2 * p) (le_refl 0) zero_le_one hs (g := fun x ↦ ‖x - m_s‖)
      (by fun_prop) (fun x ↦ by rw [abs_of_nonneg (norm_nonneg _), zero_add, one_mul]) j
  have hmain := high_moments_bound_avg_euclidean hJ hp hM
    (iIndepFun_comp_eta (J := J) Φ d m_prior m₀ P_prior P₀ s (fun x ↦ x - m_s) (by fun_prop))
    (fun j ↦ integral_eta_sub_meanFieldMean_eq_zero Φ d m_prior hPprior m₀ hP₀ hs.1 j)
    (fun j ↦ (memLp_norm_iff ((continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp
      (continuous_apply j) |>.sub continuous_const).aestronglyMeasurable).mp (hbdd j).1)
    (fun j ↦ (hbdd j).2)
  rwa [show (fun ω ↦ ‖((J : ℝ)⁻¹) • ∑ j : Fin J, ξ j ω‖) = fun ω ↦
    ‖empMean (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - m_s‖ from
      funext fun ω ↦ by rw [← empMean_sub_const hJ _ m_s, empMean_eq_smul_sum]] at hmain

/-- **Proposition C.3 Item 2** (`prop:convergence_estimators`):
`‖√tr(P_{η_s}) - √tr(P_s)‖_p ≤ C_{p,T} * J^(-1/4)` uniformly for `J ≥ 1` and `s ∈ [0, T]`. -/
theorem estimator_trace_sqrt_convergence (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ Real.sqrt (empCov (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))).trace -
          Real.sqrt (meanFieldCov Φ d m_prior P_prior m₀ P₀ s).trace) ≤
        C * (J : ℝ) ^ (-1 / 4 : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₁, hC₁, hmean_bd⟩ := estimator_mean_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  let BP := Real.exp (max T 0) * matFrobNorm P₀
  have hBP : 0 ≤ BP := mul_nonneg (Real.exp_pos _).le (matFrobNorm_nonneg P₀)
  let C_tr : ℝ := highMomentsConst p * ((D : ℝ) * BP + BP * stdGaussianNormLp D (4 * p) ^ 2)
  have hC_tr : 0 ≤ C_tr := mul_nonneg (highMomentsConst_nonneg p) (by positivity)
  refine ⟨C₁ + Real.sqrt C_tr, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J; let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
  let η_s : (Fin J → Vec D) → Fin J → Vec D :=
    fun ω j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
  let T_tilde : (Fin J → Vec D) → ℝ := fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J, ‖η_s ω j - m_s‖ ^ 2
  let Z : (Fin J → Vec D) → ℝ := fun ω ↦ T_tilde ω - P_s.trace
  let ξ : Fin J → (Fin J → Vec D) → ℝ := fun j ω ↦ ‖η_s ω j - m_s‖ ^ 2 - P_s.trace
  have hPs := posSemidef_meanFieldCov Φ d m_prior P_prior m₀ hP₀ s
  have hPs_tr : P_s.trace ≤ (D : ℝ) * BP :=
    (Finset.sum_le_sum fun i _ ↦ ((le_abs_self _).trans (abs_apply_le_matOpNorm P_s i i)).trans
      (matOpNorm_meanFieldCov_le_exp_max Φ d m_prior m₀ hPprior hP₀ hs)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hbdd : ∀ j, MemLp (ξ j) (ENNReal.ofReal (2 * p)) ℙJ ∧
      rvLpNorm ℙJ (2 * p) (ξ j) ≤ (D : ℝ) * BP + BP * stdGaussianNormLp D (4 * p) ^ 2 := fun j ↦ by
    simpa only [one_mul, show 2 * (2 * p) = 4 * p by ring] using
      memLp_and_rvLpNorm_comp_eta_of_quadratic_growth (J := J) Φ d m_prior m₀ hPprior hP₀
        (by linarith : 1 ≤ 2 * p) (A := (D : ℝ) * BP) (by positivity) zero_le_one hs
        (g := fun x ↦ ‖x - m_s‖ ^ 2 - P_s.trace) (by fun_prop) (fun x ↦ by
          rw [one_mul]; refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hPs.trace_nonneg]; linarith) j
  have hZ_eq : Z = fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J, ξ j ω := funext fun ω ↦ by
    dsimp only [Z, T_tilde, ξ]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hJ.ne']
  have hZ_bd : rvLpNorm ℙJ p Z ≤ C_tr * (J : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [hZ_eq]; exact high_moments_bound_avg_of_le hp (by positivity) hJ
      (iIndepFun_comp_eta (J := J) Φ d m_prior m₀ P_prior P₀ s
        (fun x ↦ ‖x - m_s‖ ^ 2 - P_s.trace) (Continuous.measurable (by fun_prop)))
      (fun j ↦ integral_eta_sq_sub_trace_eq_zero Φ d m_prior hPprior m₀ hP₀ hs.1 j)
      (fun j ↦ (hbdd j).1) (fun j ↦ (hbdd j).2)
  have hZ_lp : MemLp Z (ENNReal.ofReal p) ℙJ := by
    rw [hZ_eq]; exact (memLp_finset_sum_fun' Finset.univ fun j _ ↦ (hbdd j).1.mono_exponent
      (ENNReal.ofReal_le_ofReal (by linarith : p ≤ 2 * p))).const_mul _
  have hsqrtZ_bd : rvLpNorm ℙJ p (fun ω ↦ Real.sqrt |Z ω|) ≤
      Real.sqrt C_tr * (J : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [rvLpNorm_sqrt_of_nonneg hp0 fun _ ↦ abs_nonneg _,
      show rvLpNorm ℙJ (p / 2) (fun ω ↦ |Z ω|) = rvLpNorm ℙJ (p / 2) Z by simp [rvLpNorm_def]]
    refine (Real.sqrt_le_sqrt ((rvLpNorm_le_of_le (half_pos hp0) (by linarith : p / 2 ≤ p)
      hZ_lp).trans hZ_bd)).trans_eq ?_
    rw [Real.sqrt_mul hC_tr]; congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg J)]
    norm_num
  have hmean_lp := memLp_norm_empMean_sub_meanFieldMean (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1
  have hdiff_lp := memLp_sqrt_trace_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1
  have htri := ((rvLpNorm_mono hp0 hdiff_lp.aestronglyMeasurable
    (hmean_lp.add (memLp_sqrt_of_memLp hZ_lp.norm)) (.of_forall fun ω ↦ by
      rw [Pi.add_apply, abs_of_nonneg (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      have hsplit : T_tilde ω = (empCov (η_s ω)).trace + ‖empMean (η_s ω) - m_s‖ ^ 2 := by
        dsimp only [T_tilde]; rw [← empCov_sub_const hJ _ m_s,
          avg_norm_sq_eq_norm_empMean_sq_add_trace_empCov hJ (fun j ↦ η_s ω j - m_s),
          empMean_sub_const hJ, add_comm]
      have h1 : |Real.sqrt (empCov (η_s ω)).trace - Real.sqrt (T_tilde ω)| ≤
          ‖empMean (η_s ω) - m_s‖ := by
        rw [hsplit]; exact (abs_sqrt_sub_sqrt_le (posSemidef_empCov _).trace_nonneg
          (add_nonneg (posSemidef_empCov _).trace_nonneg (sq_nonneg _))).trans_eq
          (by rw [show (empCov (η_s ω)).trace -
            ((empCov (η_s ω)).trace + ‖empMean (η_s ω) - m_s‖ ^ 2) =
              -(‖empMean (η_s ω) - m_s‖ ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg _),
            Real.sqrt_sq (norm_nonneg _)])
      exact (abs_sub_le _ _ _).trans (add_le_add h1 (abs_sqrt_sub_sqrt_le
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        hPs.trace_nonneg)))).trans
    (rvLpNorm_add_le hp hmean_lp (memLp_sqrt_of_memLp hZ_lp.norm))).trans
    (add_le_add (hmean_bd J hJ s hs) hsqrtZ_bd)
  have hpow : (J : ℝ) ^ (-1 / 2 : ℝ) ≤ (J : ℝ) ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ) (by norm_num)
  nlinarith

/-- **Proposition C.3 Item 3 (Frobenius norm)** (`prop:convergence_estimators`):
`‖matFrobNorm (empCov (η_s) - P_s)‖_p ≤ C_{p,T} * J^(-1/2)` uniformly for `J ≥ 1`, `s ∈ [0, T]`. -/
theorem estimator_cov_matFrobNorm_convergence (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ matFrobNorm (empCov (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₂p, _, hmean_2p⟩ :=
    estimator_mean_convergence Φ d m_prior hPprior m₀ hP₀ (2 * p) (by linarith) T
  let BP := Real.exp (max T 0) * matFrobNorm P₀
  have hBP : 0 ≤ BP := mul_nonneg (Real.exp_pos _).le (matFrobNorm_nonneg P₀)
  let M_c : ℝ := BP + BP * stdGaussianNormLp D (4 * p) ^ 2
  have hM_c : 0 ≤ M_c := by positivity
  have hhm := highMomentsConst_nonneg p
  refine ⟨(D : ℝ) * (D : ℝ) * highMomentsConst p * M_c + C₂p ^ 2, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J; let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
  let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
  let η_s : (Fin J → Vec D) → Fin J → Vec D :=
    fun ω j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
  let g : Vec D → Mat D := fun x ↦ Matrix.vecMulVec (x - m_s).ofLp (x - m_s).ofLp
  let Ξ : Fin J → (Fin J → Vec D) → Mat D := fun j ω ↦ g (η_s ω j) - P_s
  have hg_cont : ∀ i k, Continuous (fun x ↦ g x i k) := fun i k ↦ by dsimp only [g]; fun_prop
  have hP_le : matOpNorm P_s ≤ BP := matOpNorm_meanFieldCov_le_exp_max Φ d m_prior m₀ hPprior hP₀ hs
  have hbdd : ∀ j i k, MemLp (fun ω ↦ Ξ j ω i k) (ENNReal.ofReal (2 * p)) ℙJ ∧
      rvLpNorm ℙJ (2 * p) (fun ω ↦ Ξ j ω i k) ≤ M_c := fun j i k ↦ by
    simpa only [Ξ, η_s, g, Matrix.sub_apply, Matrix.vecMulVec_apply, one_mul,
      show 2 * (2 * p) = 4 * p by ring, BP, M_c] using
      memLp_and_rvLpNorm_comp_eta_of_quadratic_growth (J := J) Φ d m_prior m₀ hPprior hP₀
        (by linarith : 1 ≤ 2 * p) hBP zero_le_one hs
        (g := fun x ↦ (x - m_s) i * (x - m_s) k - P_s i k) (by fun_prop) (fun x ↦ by
          refine (abs_sub _ _).trans ((add_le_add ?_
            ((abs_apply_le_matOpNorm P_s i k).trans hP_le)).trans_eq (add_comm _ _))
          rw [abs_mul, one_mul]
          exact (mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - m_s) i)
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - m_s) k)
            (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm) j
  have hmat_bd := high_moments_bound_avg_matrix_frob hJ hp hM_c
    (iIndepFun_comp_eta (J := J) Φ d m_prior m₀ P_prior P₀ s (fun x ↦ g x - P_s)
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
        ((hg_cont i k).sub continuous_const).measurable))
    (fun j i k ↦ integral_eta_entry_mul_sub_cov_eq_zero Φ d m_prior hPprior m₀ hP₀ hs.1 j i k)
    (fun j i k ↦ (hbdd j i k).1) (fun j i k ↦ (hbdd j i k).2)
  have hA_lp := memLp_matFrobNorm_avg_eta_sub Φ d m_prior P_prior m₀ P₀ hp s g hg_cont P_s
    fun j i k ↦ (hbdd j i k).1
  have hB_lp := memLp_sq_of_memLp_two_mul hp0
    (memLp_norm_empMean_sub_meanFieldMean (J := J) Φ d m_prior hPprior m₀ hP₀ (2 * p) hs.1)
  have hB_bd : rvLpNorm ℙJ p (fun ω ↦ ‖empMean (η_s ω) - m_s‖ ^ 2) ≤
      C₂p ^ 2 * (J : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [rvLpNorm_sq_eq hp0]
    have h1 := pow_le_pow_left₀ (rvLpNorm_nonneg _ _ _) (hmean_2p J hJ s hs) 2
    rw [mul_pow, ← Real.rpow_natCast ((J : ℝ) ^ (-1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg J)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ) (by norm_num)) (sq_nonneg C₂p))
  have hmono := rvLpNorm_mono hp0
    (memLp_matFrobNorm_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1).aestronglyMeasurable
    (hA_lp.add hB_lp) (.of_forall fun ω ↦ by
      open scoped Matrix.Norms.Frobenius in
      have htri : matFrobNorm (((J : ℝ)⁻¹ • ∑ j : Fin J, Ξ j ω) -
          Matrix.vecMulVec (empMean (η_s ω) - m_s).ofLp (empMean (η_s ω) - m_s).ofLp) ≤
          matFrobNorm (((J : ℝ)⁻¹) • ∑ j : Fin J, Ξ j ω) + matFrobNorm
            (Matrix.vecMulVec (empMean (η_s ω) - m_s).ofLp (empMean (η_s ω) - m_s).ofLp) := by
        simpa only [matFrobNorm_def] using norm_sub_le _ _
      dsimp only [η_s, m_s, P_s, Ξ, g] at htri ⊢
      rw [Pi.add_apply, empCov_sub_eq_avg_vecMulVec_sub hJ (η_s ω) m_s P_s,
        abs_of_nonneg (matFrobNorm_nonneg _), abs_of_nonneg
          (add_nonneg (matFrobNorm_nonneg _) (sq_nonneg _))]
      rwa [matFrobNorm_vecMulVec_self] at htri)
  exact (hmono.trans (rvLpNorm_add_le hp hA_lp hB_lp)).trans ((add_le_add hmat_bd hB_bd).trans_eq
    (by ring))

/-- **Proposition C.3 Item 3 (Operator norm)** (`prop:convergence_estimators`):
`‖matOpNorm (empCov (η_s) - P_s)‖_p ≤ C_{p,T} * J^(-1/2)` uniformly for `J ≥ 1`, `s ∈ [0, T]`. -/
theorem estimator_cov_matOpNorm_convergence (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ matOpNorm (empCov (fun j ↦
          aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) -
          meanFieldCov Φ d m_prior P_prior m₀ P₀ s)) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbdd⟩ := estimator_cov_matFrobNorm_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  exact ⟨C, hC, fun J hJ s hs ↦ (rvLpNorm_matOpNorm_le_frob (zero_lt_one.trans_le hp)
    (continuous_empCov_eta_sub Φ d m_prior P_prior m₀ P₀ s
      (meanFieldCov Φ d m_prior P_prior m₀ P₀ s))
    (memLp_matFrobNorm_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p hs.1)).trans
    (hbdd J hJ s hs)⟩

/-- **Proposition C.3 Item 4** (`prop:convergence_estimators`):
`‖‖measureExp (empMeasure η_s) (logisticProb Φ) - measureExp μ_s (logisticProb Φ)‖‖_p ≤
C_p * J^(-1/2)` uniformly for `J ≥ 1` and `s ≥ 0`. -/
theorem estimator_prob_convergence (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ (s : ℝ), 0 ≤ s →
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ ‖measureExp (empMeasure (fun j ↦
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) (logisticProb Φ) -
          measureExp (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) (logisticProb Φ)‖) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  let M : ℝ := 2 * Real.sqrt N; have hM : 0 ≤ M := by positivity
  have hhm := highMomentsConst_nonneg p
  refine ⟨(N : ℝ) * highMomentsConst p * M, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J; let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  let y_s := measureExp μ_s (logisticProb Φ)
  let ξ : Fin J → (Fin J → Vec D) → Vec N :=
    fun j ω ↦ logisticProb Φ (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - y_s
  have hcont_y := continuous_logisticProb_aux Φ
  have hmean : ∀ j, ∫ ω, ξ j ω ∂ℙJ = 0 := fun j ↦ by
    have hint_y : Integrable (logisticProb Φ) μ_s := Integrable.of_bound
      hcont_y.aestronglyMeasurable (Real.sqrt N) (.of_forall (norm_logisticProb_le Φ))
    dsimp only [ξ]; rw [integral_comp_eta (J := J) Φ d m_prior m₀ hPprior hP₀ hs j
      (g := fun x ↦ logisticProb Φ x - y_s) (hcont_y.sub continuous_const),
      integral_sub hint_y (integrable_const _), integral_const, probReal_univ, one_smul]
    simp [y_s, measureExp_def]
  have hy_bd : ‖y_s‖ ≤ Real.sqrt N := by
    rw [show y_s = ∫ x, logisticProb Φ x ∂μ_s from measureExp_def _ _]
    exact (norm_integral_le_of_norm_le_const
      (.of_forall (norm_logisticProb_le Φ))).trans_eq (by simp)
  have hpt_bd : ∀ j ω, ‖ξ j ω‖ ≤ M := fun j ω ↦ (norm_sub_le _ _).trans <| by
    simpa only [M, two_mul] using add_le_add (norm_logisticProb_le Φ _) hy_bd
  have hLp : ∀ j, MemLp (ξ j) (ENNReal.ofReal (2 * p)) ℙJ := fun j ↦
    MemLp.of_bound ((hcont_y.sub continuous_const).comp
      ((continuous_aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s).comp
        (continuous_apply j))).aestronglyMeasurable M (.of_forall (hpt_bd j))
  have hmain := high_moments_bound_avg_euclidean hJ hp hM
    (iIndepFun_comp_eta (J := J) Φ d m_prior m₀ P_prior P₀ s
      (fun x ↦ logisticProb Φ x - y_s) (hcont_y.sub continuous_const).measurable) hmean hLp
    (fun j ↦ (rvLpNorm_mono (by linarith) (hLp j).aestronglyMeasurable.norm (memLp_const M)
      (.of_forall fun ω ↦ by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hpt_bd j ω)
      ).trans_eq (rvLpNorm_const_nonneg ℙJ (by linarith) hM))
  rwa [show (fun ω ↦ ‖((J : ℝ)⁻¹) • ∑ j : Fin J, ξ j ω‖) = fun ω ↦
    ‖measureExp (empMeasure (fun j ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)))
      (logisticProb Φ) - y_s‖ from funext fun ω ↦ by
      rw [measureExp_empMeasure, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne'), one_smul]] at hmain

/-- **Proposition C.3 Item 5** (`prop:convergence_estimators`):
`‖matOpNorm (measureExpMat (empMeasure η_s) (logisticWeightMat Φ) - measureExpMat μ_s ...)‖_p
≤ C_p * J^(-1/2)` uniformly for `J ≥ 1` and `s ≥ 0`. -/
theorem estimator_weightMat_convergence (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ (s : ℝ), 0 ≤ s →
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ matOpNorm (measureExpMat (empMeasure (fun j ↦
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) (logisticWeightMat Φ) -
          measureExpMat (meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s) (logisticWeightMat Φ))) ≤
        C * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  have hM : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhm := highMomentsConst_nonneg p
  refine ⟨(N : ℝ) * (N : ℝ) * highMomentsConst p * (1 / 2 : ℝ), by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J; let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
  let R_s := measureExpMat μ_s (logisticWeightMat Φ)
  let Ξ : Fin J → (Fin J → Vec D) → Mat N :=
    fun j ω ↦ logisticWeightMat Φ (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) - R_s
  have hcont := continuous_logisticWeightMat_entry Φ
  have hentry : ∀ x i k, |logisticWeightMat Φ x i k| ≤ 1 / 4 := fun x i k ↦
    (abs_apply_le_matOpNorm _ i k).trans (matOpNorm_logisticWeightMat_le Φ x)
  have hmean : ∀ j i k, ∫ ω, Ξ j ω i k ∂ℙJ = 0 := fun j i k ↦ by
    have hint_ik : Integrable (fun x ↦ logisticWeightMat Φ x i k) μ_s := Integrable.of_bound
      (hcont i k).aestronglyMeasurable (1 / 4 : ℝ)
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hentry x i k)
    dsimp only [Ξ, Matrix.sub_apply]; rw [integral_comp_eta (J := J) Φ d m_prior m₀ hPprior hP₀ hs j
      (g := fun x ↦ logisticWeightMat Φ x i k - R_s i k) ((hcont i k).sub continuous_const),
      integral_sub hint_ik (integrable_const _), integral_const, probReal_univ, one_smul]
    simp [R_s, measureExpMat_apply]
  have hpt : ∀ j ω i k, |Ξ j ω i k| ≤ (1 / 2 : ℝ) := fun j ω i k ↦ (abs_sub _ _).trans <| by
    linarith [add_le_add (hentry (aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)) i k)
      ((abs_apply_le_matOpNorm R_s i k).trans (matOpNorm_measureExpMat_logisticWeightMat_le Φ μ_s))]
  have hLp : ∀ j i k, MemLp (fun ω ↦ Ξ j ω i k) (ENNReal.ofReal (2 * p)) ℙJ := fun j i k ↦
    MemLp.of_bound (((hcont i k).sub continuous_const).comp ((continuous_aldiMeanFieldFlow Φ d
      m_prior P_prior m₀ P₀ s).comp (continuous_apply j))).aestronglyMeasurable (1 / 2 : ℝ)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt j ω i k)
  have hmain := high_moments_bound_avg_matrix_frob hJ hp hM
    (iIndepFun_comp_eta (J := J) Φ d m_prior m₀ P_prior P₀ s (fun x ↦ logisticWeightMat Φ x - R_s)
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
        ((hcont i k).sub continuous_const).measurable)) hmean hLp (fun j i k ↦
      (rvLpNorm_mono (by linarith) (hLp j i k).aestronglyMeasurable (memLp_const (1 / 2 : ℝ))
        (.of_forall fun ω ↦ by rw [abs_of_nonneg hM]; exact hpt j ω i k)).trans_eq
        (rvLpNorm_const_nonneg ℙJ (by linarith) hM))
  have heq : ∀ ω, ((J : ℝ)⁻¹) • ∑ j : Fin J, Ξ j ω = measureExpMat (empMeasure (fun j ↦
      aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j))) (logisticWeightMat Φ) - R_s :=
    fun ω ↦ by
    ext i k; rw [measureExpMat_empMeasure]
    simp only [Ξ, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hJ.ne')]
  exact (congrArg (rvLpNorm ℙJ p) (funext fun ω ↦ congrArg matOpNorm (heq ω).symm)).trans_le <|
    (rvLpNorm_matOpNorm_le_frob (zero_lt_one.trans_le hp) (continuous_avg_eta_mat_sub Φ d m_prior
      P_prior m₀ P₀ s (logisticWeightMat Φ) hcont R_s) (memLp_matFrobNorm_avg_eta_sub Φ d m_prior
      P_prior m₀ P₀ hp s (logisticWeightMat Φ) hcont R_s hLp)).trans hmain

/-- **Proposition C.3 Item 6** (`prop:convergence_estimators`):
`‖√tr(P_{θ_s})‖_p ≤ C_{p,T} * (1 + J^(-1/4))` uniformly for `J ≥ 1` and `s ∈ [0, T]`. -/
theorem ips_trace_sqrt_moment_le (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ Real.sqrt (empCov (aldiFlow Φ d m_prior P_prior s ω)).trace) ≤
        C * (1 + (J : ℝ) ^ (-1 / 4 : ℝ)) := by
  obtain ⟨C₂, _, htr₀⟩ :=
    estimator_trace_sqrt_convergence Φ d m_prior hPprior m₀ hP₀ p hp (max T 0)
  refine ⟨Real.sqrt (Real.exp (max T 0)) * max C₂ (Real.sqrt P₀.trace), by positivity,
    fun J hJ s hs ↦ ?_⟩
  have htr0_bd := htr₀ J hJ 0 ⟨le_rfl, le_max_right T 0⟩
  have hdiff_lp := memLp_sqrt_trace_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p le_rfl
  simp only [aldiMeanFieldFlow_zero, meanFieldCov_zero] at htr0_bd hdiff_lp
  exact rvLpNorm_le_mul_add_const_of_le (piGauss m₀ P₀ J) hp (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg J) _) (memLp_sqrt_trace_empCov_aldiFlow
      (J := J) Φ d m_prior hPprior m₀ hP₀ hJ p hs.1).aestronglyMeasurable hdiff_lp (fun ω ↦ by
      have hsq := (Real.sqrt_le_sqrt ((trace_empCov_aldiFlow_le hJ Φ d m_prior hPprior ω hs.1).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hs.2.trans (le_max_left T 0)))
          (posSemidef_empCov ω).trace_nonneg))).trans_eq (Real.sqrt_mul (Real.exp_pos _).le _)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hsq.trans (mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (Real.sqrt (empCov ω).trace - Real.sqrt P₀.trace)])
        (Real.sqrt_nonneg _))) htr0_bd

/-- **Proposition C.3 Item 7 (Frobenius norm)** (`prop:convergence_estimators`):
`‖matFrobNorm (empCov (θ_s))‖_p ≤ C_{p,T} * (1 + J^(-1/2))` uniformly for `J ≥ 1`, `s ∈ [0, T]`. -/
theorem ips_cov_matFrobNorm_moment_le (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ matFrobNorm (empCov (aldiFlow Φ d m_prior P_prior s ω))) ≤
        C * (1 + (J : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨C₃, _, hcov₀⟩ :=
    estimator_cov_matFrobNorm_convergence Φ d m_prior hPprior m₀ hP₀ p hp (max T 0)
  refine ⟨Real.exp (max T 0) * max C₃ (matFrobNorm P₀), mul_nonneg (Real.exp_pos _).le
    (le_trans (matFrobNorm_nonneg P₀) (le_max_right _ _)), fun J hJ s hs ↦ ?_⟩
  have hcov0_bd := hcov₀ J hJ 0 ⟨le_rfl, le_max_right T 0⟩
  have hdiff_lp := memLp_matFrobNorm_empCov_sub (J := J) Φ d m_prior hPprior m₀ hP₀ p le_rfl
  simp only [aldiMeanFieldFlow_zero, meanFieldCov_zero] at hcov0_bd hdiff_lp
  exact rvLpNorm_le_mul_add_const_of_le (piGauss m₀ P₀ J) hp (Real.exp_pos _).le
    (matFrobNorm_nonneg P₀) (Real.rpow_nonneg (Nat.cast_nonneg J) _)
    (memLp_matFrobNorm_empCov_aldiFlow (J := J) Φ d m_prior hPprior m₀ hP₀ hJ p
      hs.1).aestronglyMeasurable hdiff_lp (fun ω ↦ by
      open scoped Matrix.Norms.Frobenius in
      have htri : matFrobNorm (empCov ω) ≤ matFrobNorm (empCov ω - P₀) + matFrobNorm P₀ := by
        simpa only [matFrobNorm_def, sub_add_cancel] using norm_add_le (empCov ω - P₀) P₀
      have hbd := (matFrobNorm_empCov_aldiFlow_le hJ Φ d m_prior hPprior ω hs.1).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hs.2.trans (le_max_left T 0)))
          (matFrobNorm_nonneg _))
      rw [abs_of_nonneg (matFrobNorm_nonneg _), abs_of_nonneg (matFrobNorm_nonneg _)]
      exact hbd.trans (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le)) hcov0_bd

/-- **Proposition C.3 Item 7 (Operator norm)** (`prop:convergence_estimators`, corrected with outer
`L^p(Ω)` norm per `Errata.lean`):
`‖matOpNorm (empCov (θ_s))‖_p ≤ C_{p,T} * (1 + J^(-1/2))` uniformly for `J ≥ 1` and `s ∈ [0, T]`. -/
theorem ips_cov_matOpNorm_moment_le (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω ↦ matOpNorm (empCov (aldiFlow Φ d m_prior P_prior s ω))) ≤
        C * (1 + (J : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbdd⟩ := ips_cov_matFrobNorm_moment_le Φ d m_prior hPprior m₀ hP₀ p hp T
  exact ⟨C, hC, fun J hJ s hs ↦ (rvLpNorm_matOpNorm_le_frob (zero_lt_one.trans_le hp)
    (fun i k ↦ (continuous_empCov_entry i k).comp (continuous_aldiFlow hJ Φ d m_prior hPprior hs.1))
    (memLp_matFrobNorm_empCov_aldiFlow (J := J) Φ d m_prior hPprior m₀ hP₀ hJ p hs.1)).trans
    (hbdd J hJ s hs)⟩

/-- **Bundled Proposition C.3** (`prop:convergence_estimators`, Items 1–7): uniform-in-`s ∈ [0, T]`
and `J`-independent `L^p(Ω)` convergence bounds for mean-field estimators and IPS moments. -/
theorem proposition_convergence_estimators (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      let ℙJ := Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀
      let η_s := fun ω (j : Fin J) ↦ aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)
      let θ_s := fun ω ↦ aldiFlow Φ d m_prior P_prior s ω
      let m_s := meanFieldMean Φ d m_prior P_prior m₀ P₀ s
      let P_s := meanFieldCov Φ d m_prior P_prior m₀ P₀ s
      let μ_s := meanFieldMeasure Φ d m_prior P_prior m₀ P₀ s
      rvLpNorm ℙJ p (fun ω ↦ ‖empMean (η_s ω) - m_s‖) ≤ C * (J : ℝ) ^ (-1 / 2 : ℝ) ∧
      rvLpNorm ℙJ p (fun ω ↦ Real.sqrt (empCov (η_s ω)).trace - Real.sqrt P_s.trace) ≤
        C * (J : ℝ) ^ (-1 / 4 : ℝ) ∧
      (rvLpNorm ℙJ p (fun ω ↦ matFrobNorm (empCov (η_s ω) - P_s)) ≤ C * (J : ℝ) ^ (-1 / 2 : ℝ) ∧
       rvLpNorm ℙJ p (fun ω ↦ matOpNorm (empCov (η_s ω) - P_s)) ≤ C * (J : ℝ) ^ (-1 / 2 : ℝ)) ∧
      rvLpNorm ℙJ p (fun ω ↦ ‖measureExp (empMeasure (η_s ω)) (logisticProb Φ) -
        measureExp μ_s (logisticProb Φ)‖) ≤ C * (J : ℝ) ^ (-1 / 2 : ℝ) ∧
      rvLpNorm ℙJ p (fun ω ↦ matOpNorm (measureExpMat (empMeasure (η_s ω)) (logisticWeightMat Φ) -
        measureExpMat μ_s (logisticWeightMat Φ))) ≤ C * (J : ℝ) ^ (-1 / 2 : ℝ) ∧
      rvLpNorm ℙJ p (fun ω ↦ Real.sqrt (empCov (θ_s ω)).trace) ≤
        C * (1 + (J : ℝ) ^ (-1 / 4 : ℝ)) ∧
      (rvLpNorm ℙJ p (fun ω ↦ matFrobNorm (empCov (θ_s ω))) ≤ C * (1 + (J : ℝ) ^ (-1 / 2 : ℝ)) ∧
       rvLpNorm ℙJ p (fun ω ↦ matOpNorm (empCov (θ_s ω))) ≤ C * (1 + (J : ℝ) ^ (-1 / 2 : ℝ))) := by
  obtain ⟨C₁, hC₁, h1⟩ := estimator_mean_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₂, _, h2⟩ := estimator_trace_sqrt_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₃f, _, h3f⟩ := estimator_cov_matFrobNorm_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₃o, _, h3o⟩ := estimator_cov_matOpNorm_convergence Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₄, _, h4⟩ := estimator_prob_convergence Φ d m_prior hPprior m₀ hP₀ p hp
  obtain ⟨C₅, _, h5⟩ := estimator_weightMat_convergence Φ d m_prior hPprior m₀ hP₀ p hp
  obtain ⟨C₆, _, h6⟩ := ips_trace_sqrt_moment_le Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₇f, _, h7f⟩ := ips_cov_matFrobNorm_moment_le Φ d m_prior hPprior m₀ hP₀ p hp T
  obtain ⟨C₇o, _, h7o⟩ := ips_cov_matOpNorm_moment_le Φ d m_prior hPprior m₀ hP₀ p hp T
  let C := max C₁ (max C₂ (max C₃f (max C₃o (max C₄ (max C₅ (max C₆ (max C₇f C₇o)))))))
  refine ⟨C, hC₁.trans (le_max_left _ _), fun J hJ s hs ↦ ?_⟩
  have hle : ∀ {x y : ℝ}, 0 ≤ y → x ≤ C → x * y ≤ C * y := fun hy hx ↦
    mul_le_mul_of_nonneg_right hx hy
  have hJn : 0 ≤ (J : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg J) _
  have hJn4 : 0 ≤ (J : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg J) _
  refine ⟨(h1 J hJ s hs).trans (hle hJn (le_max_left _ _)),
    (h2 J hJ s hs).trans (hle hJn4 (by simp [C])),
    ⟨(h3f J hJ s hs).trans (hle hJn (by simp [C])),
     (h3o J hJ s hs).trans (hle hJn (by simp [C]))⟩,
    (h4 J hJ s hs.1).trans (hle hJn (by simp [C])),
    (h5 J hJ s hs.1).trans (hle hJn (by simp [C])),
    (h6 J hJ s hs).trans (hle (by positivity) (by simp [C])),
    ⟨(h7f J hJ s hs).trans (hle (by positivity) (by simp [C])),
     (h7o J hJ s hs).trans (hle (by positivity) (by simp [C]))⟩⟩

/-! ### 6. Proposition `prop:apriori_moment_bound`: Uniform A Priori $L^p$ Bounds -/

/-- **Proposition `prop:apriori_moment_bound` (quadratic form)** (`journal.tex:651–656, 1558–1636`):
`(1 / J) ∑_j ‖θ_s^j - η_s^j‖^2` belongs to `L^p(Ω)` and has `L^p(Ω)` norm bounded independently
of `J ≥ 1` and `s ∈ [0, T]`. -/
theorem apriori_avg_norm_sq_diff_moment_bound (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          (1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          (1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2) ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; let T' := max T 0
  have hT' : 0 ≤ T' := le_max_right T 0
  let B_m := meanFieldMeanBound Φ d m_prior P_prior m₀ P₀ T'
  have hBm : 0 ≤ B_m :=
    (norm_nonneg _).trans (norm_meanFieldMean_le Φ d m_prior hPprior m₀ hP₀ ⟨le_rfl, hT'⟩)
  let M_sq := 2 * B_m ^ 2 + 2 * (Real.exp T' * matFrobNorm P₀) * stdGaussianNormLp D (2 * p) ^ 2
  have hBP : 0 ≤ Real.exp T' * matFrobNorm P₀ :=
    mul_nonneg (Real.exp_pos _).le (matFrobNorm_nonneg P₀)
  have hM_sq : 0 ≤ M_sq := by positivity
  let K_ap := aldiAprioriConst Φ d m_prior P_prior T'
  have hK_ap : 0 ≤ K_ap := (aldiAprioriConst_pos Φ d m_prior P_prior T').le
  refine ⟨(2 * K_ap + 2) * M_sq, by positivity, fun J hJ s hs ↦ ?_⟩
  let ℙJ := piGauss m₀ P₀ J; have hs' : s ∈ Set.Icc 0 T' := ⟨hs.1, hs.2.trans (le_max_left T 0)⟩
  obtain ⟨h0_lp, h0_bd⟩ := avg_eta_norm_sq_memLp_and_bound (J := J) Φ d m_prior hPprior m₀ hP₀ hJ hp
    (T := T) ⟨le_rfl, hT'⟩
  obtain ⟨hs_lp, hs_bd⟩ := avg_eta_norm_sq_memLp_and_bound (J := J) Φ d m_prior hPprior m₀ hP₀ hJ hp
    (T := T) hs'
  have hdiff_lp := memLp_avg_norm_sq_aldiFlow_sub_meanField (J := J) Φ d m_prior hPprior m₀ hP₀ hJ p
    hs.1
  have htri := (rvLpNorm_mono hp0 hdiff_lp.aestronglyMeasurable
    ((h0_lp.const_mul (2 * K_ap)).add (hs_lp.const_mul 2)) (.of_forall fun ω ↦ by
      rw [Pi.add_apply, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact avg_diff_sq_le_apriori Φ d m_prior hPprior m₀ hJ hs' ω)).trans
    (rvLpNorm_add_le hp (h0_lp.const_mul (2 * K_ap)) (hs_lp.const_mul 2))
  rw [rvLpNorm_const_mul ℙJ hp0 (2 * K_ap), rvLpNorm_const_mul ℙJ hp0 2,
    abs_of_nonneg (by positivity : 0 ≤ 2 * K_ap), abs_of_nonneg zero_le_two] at htri
  refine ⟨hdiff_lp, htri.trans ((add_le_add (mul_le_mul_of_nonneg_left h0_bd (by positivity))
    (mul_le_mul_of_nonneg_left hs_bd zero_le_two)).trans_eq (by ring))⟩

/-- **Proposition `prop:apriori_moment_bound` (RMS `Δ_s` corollary)** (`journal.tex:600, 651–656`):
`Δ_s = √((1 / J) ∑_j ‖θ_s^j - η_s^j‖^2)` belongs to `L^p(Ω)` and has `L^p(Ω)` norm bounded
independently of `J ≥ 1` and `s ∈ [0, T]`. -/
theorem apriori_rms_diff_moment_bound (p : ℝ) (hp : 1 ≤ p) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℕ), 0 < J → ∀ s ∈ Set.Icc 0 T,
      MemLp (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2))
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) ∧
      rvLpNorm (Measure.pi fun _ : Fin J ↦ multivariateGaussian m₀ P₀) p
        (fun ω : Fin J → EuclideanSpace ℝ (Fin D) ↦
          Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖aldiFlow Φ d m_prior P_prior s ω j -
            aldiMeanFieldFlow Φ d m_prior P_prior m₀ P₀ s (ω j)‖ ^ 2)) ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, _, hbdd⟩ := apriori_avg_norm_sq_diff_moment_bound Φ d m_prior hPprior m₀ hP₀ p hp T
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun J hJ s hs ↦ ?_⟩
  obtain ⟨hsq_lp, hsq_bd⟩ := hbdd J hJ s hs; refine ⟨memLp_sqrt_of_memLp hsq_lp, ?_⟩
  rw [rvLpNorm_sqrt_of_nonneg hp0 fun _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt
    ((rvLpNorm_le_of_le (half_pos hp0) (by linarith : p / 2 ≤ p) hsq_lp).trans hsq_bd)

end EstimatorConvergenceMain

end Papers.arxiv_2309_04742
