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

public import Papers.arxiv_2309_04742.TimeStepping
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

/-!
# Compiled-Source Statement Discrepancies and Concrete Witnesses

Formal documentation and genuine-carrier witnesses for four typographical and notational
discrepancies in the compiled preprint of Diksha Bhandari, Jakiw Pidstrigach, and Sebastian Reich,
*Affine Invariant ensemble transform methods to improve predictive uncertainty in neural networks*
(`arXiv:2309.04742v1`), proved under standard Lean axioms:

1. **Continuity-equation prefactor (Equation (30), `equ:deterministic_noise_pde`, line 527 vs.
   Proposition 1, `prop:motivation_deterministic_noise`, lines 537–551)**: line 527 omits the
   `1/2` factor on `-\mathrm{div}(\mu_s(\cdot - m_s))` derived on line 548;
   `fokkerPlanckRHS_ne_literalDeterministicNoiseContinuityRHS` shows the unscaled expression
   differs from `fokkerPlanckRHS` on `N(0, I_1)`.
2. **Prior-precision sign (Equation (24), `equ:aldi mf particles`, lines 484–489 vs. Equation (14),
   `equ:aldiode`, line 295 and Equation (23), `equ:mflmeancovevolution`, lines 474–480)**: line 487
   prints `+(1/2)` on the prior precision term instead of `-(1/2)`;
   `literalAldiMeanField_not_preserve_stationary_gaussian` shows that at equilibrium `(0, I_1)`,
   the `+` flow expands standard Gaussian particles by `e^s`, whereas `aldiMeanFieldParticleRHS`
   preserves `N(0, I_1)`.
3. **Target-measure notation in Theorem 3.3 (`thm:mfl_deterministic_aldi`, lines 574–580
   vs. Equation (31), `equ:w2_upper_bound_coupling`, lines 589–592 and Appendix C.3, lines
   1639–1800)**:
   the display prints `\mathcal{W}_2(\mu_{\theta_s}, \mu_s^N) \le C_T J^{-1/2}`, whereas the proof
   bounds `\mathbb{E}[\mathcal{W}_2(\mu_{\theta_s}, \mu_{\eta_s})] \le C_T J^{-1/2}` against the
   empirical measure `\mu_{\eta_s}`; in `D = 5`,
   `wassersteinEDist_empMeasure_stdGaussian_fin5_ge` and
   `not_exists_rate_half_empMeasure_to_gaussian_fin5` prove
   `\mathcal{W}_2(\mu_\theta, N(0, I_5)) \ge c J^{-1/5}` and rule out any `J^{-1/2}` rate to
   `N(0, I_5)` even for `N = 1` at `s = 0`.
4. **Omitted outer `L^p(\Omega)` norm in Proposition 6 Item 7
   (`prop:convergence_estimators`, line 1824)**: Item 7 omits the outer `\|\cdot\|_p` norm
   of Items 1–6; `not_exists_ae_le_matOpNorm_empCov` shows `matOpNorm (empCov ω)` has no finite
   almost-sure upper bound under i.i.d. Gaussian initialization.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

private lemma posDef_one_fin (D : ℕ) : (1 : Matrix (Fin D) (Fin D) ℝ).PosDef := by
  rw [← Matrix.diagonal_one]
  exact Matrix.PosDef.diagonal fun _ ↦ one_pos

/-! ### 1. Continuity-Equation Prefactor Discrepancy (`Section 3.1`) -/

section ContinuityPrefactorDiscrepancy

/-- Literal continuity-equation right-hand side `-div(ρ b) - div(ρ (· - m))` printed without the
`1 / 2` factor in `equ:deterministic_noise_pde`. -/
def literalDeterministicNoiseContinuityRHS {D : ℕ} (m : EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x -
    EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x

theorem literalDeterministicNoiseContinuityRHS_def {D : ℕ} (m : EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    literalDeterministicNoiseContinuityRHS m b ρ = fun x ↦
      -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x -
        EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x := (rfl)

@[simp]
theorem literalDeterministicNoiseContinuityRHS_apply {D : ℕ} (m : EuclideanSpace ℝ (Fin D))
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    literalDeterministicNoiseContinuityRHS m b ρ x =
      -EuclideanSpace.divergence (fun y ↦ ρ y • b y) x -
        EuclideanSpace.divergence (fun y ↦ ρ y • (y - m)) x := (rfl)

/-- For the 1D standard Gaussian density `N(0, 1)` with zero drift `b = 0` at `x = 0`,
`fokkerPlanckRHS` (`= -(1/2) ρ(0)`) differs from the unscaled
`literalDeterministicNoiseContinuityRHS` (`= -ρ(0)`). -/
theorem fokkerPlanckRHS_ne_literalDeterministicNoiseContinuityRHS :
    fokkerPlanckRHS (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (TauCeti.Probability.multivariateGaussianPDFReal 0 1) 0 ≠
      literalDeterministicNoiseContinuityRHS (0 : EuclideanSpace ℝ (Fin 1)) 0
        (TauCeti.Probability.multivariateGaussianPDFReal 0 1) 0 := by
  have hP : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one_fin 1
  have hρ_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin 1)) 1 0 :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hP.det_pos 0 0
  have hdiv0 :
      EuclideanSpace.divergence
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 y •
            (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) y) 0 = 0 := by
    simp
  rw [fokkerPlanckRHS_eq_deterministicNoiseContinuityRHS 0 hP 0 0,
    deterministicNoiseContinuityRHS_apply, literalDeterministicNoiseContinuityRHS_apply, hdiv0,
    divergence_gaussianPDFReal_mul_sub_self]
  intro heq; norm_num at heq; linarith

end ContinuityPrefactorDiscrepancy

/-! ### 2. Prior-Precision Sign Discrepancy in Mean-Field Particle ODE (`Section 3.1`) -/

section MeanFieldParticleSignDiscrepancy

/-- Literal mean-field particle ODE right-hand side printed in `equ:aldi mf particles` with a `+`
sign on `(1 / 2) P P_prior⁻¹ (x + m - 2 m_prior)`. -/
def literalAldiMeanFieldParticleRHS {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  -(1 / 2 : ℝ) • P.toEuclideanLin
      (Φ.toEuclideanLin
        ((measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ)).toEuclideanLin
            (Φᵀ.toEuclideanLin (x - m)) +
          (2 : ℝ) • (measureExp (multivariateGaussian m P) (logisticProb Φ) - d))) +
    (1 / 2 : ℝ) • P.toEuclideanLin (P_prior⁻¹.toEuclideanLin (x + m - (2 : ℝ) • m_prior)) +
    (1 / 2 : ℝ) • (x - m)

theorem literalAldiMeanFieldParticleRHS_def {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) :
    literalAldiMeanFieldParticleRHS Φ d m_prior P_prior m P = fun x ↦
      -(1 / 2 : ℝ) • P.toEuclideanLin
          (Φ.toEuclideanLin
            ((measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ)).toEuclideanLin
                (Φᵀ.toEuclideanLin (x - m)) +
              (2 : ℝ) • (measureExp (multivariateGaussian m P) (logisticProb Φ) - d))) +
        (1 / 2 : ℝ) • P.toEuclideanLin (P_prior⁻¹.toEuclideanLin (x + m - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (x - m) := (rfl)

@[simp]
theorem literalAldiMeanFieldParticleRHS_apply {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) (m_prior : EuclideanSpace ℝ (Fin D))
    (P_prior : Matrix (Fin D) (Fin D) ℝ) (m : EuclideanSpace ℝ (Fin D))
    (P : Matrix (Fin D) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    literalAldiMeanFieldParticleRHS Φ d m_prior P_prior m P x =
      -(1 / 2 : ℝ) • P.toEuclideanLin
          (Φ.toEuclideanLin
            ((measureExpMat (multivariateGaussian m P) (logisticWeightMat Φ)).toEuclideanLin
                (Φᵀ.toEuclideanLin (x - m)) +
              (2 : ℝ) • (measureExp (multivariateGaussian m P) (logisticProb Φ) - d))) +
        (1 / 2 : ℝ) • P.toEuclideanLin (P_prior⁻¹.toEuclideanLin (x + m - (2 : ℝ) • m_prior)) +
        (1 / 2 : ℝ) • (x - m) := (rfl)

/-- Sign-discrepancy witness on `(D, N) = (1, 1)` with `Φ = 0`, `d = 0`, `m_prior = 0`,
`P_prior = 1`: `(0, 1)` is a stationary mean-field Gaussian solution, yet the literal `+`
particle ODE has flow `η_s = e^s • η₀` whose pushforward at `s = 1` does not preserve `N(0, 1)`,
whereas the `-` sign in `aldiMeanFieldParticleRHS` preserves `N(0, 1)`. -/
theorem literalAldiMeanField_not_preserve_stationary_gaussian :
    (meanFieldMeanRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 0 1 = 0 ∧
      meanFieldCovRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 1 = 0) ∧
    (∀ (η₀ : EuclideanSpace ℝ (Fin 1)) (s : ℝ),
      HasDerivAt (fun t ↦ Real.exp t • η₀)
        (literalAldiMeanFieldParticleRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 0 1
          (Real.exp s • η₀)) s) ∧
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map (fun η₀ ↦ Real.exp 1 • η₀) ≠
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
    (∀ (η₀ : EuclideanSpace ℝ (Fin 1)) (s : ℝ),
      HasDerivAt (fun _ : ℝ ↦ η₀)
        (aldiMeanFieldParticleRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 0 1 η₀) s) ∧
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map id =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  have hP1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one_fin 1
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  refine ⟨⟨by simp [meanFieldMeanRHS_def], by simp [meanFieldCovRHS_def, hinv1]⟩, ?_, ?_, ?_,
    Measure.map_id⟩
  · intro η₀ s
    have hrhs : literalAldiMeanFieldParticleRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 0 1
        (Real.exp s • η₀) = Real.exp s • η₀ := by
      ext i; simp [literalAldiMeanFieldParticleRHS_apply, hinv1]; ring
    rw [hrhs]; exact (Real.hasDerivAt_exp s).smul_const η₀
  · intro hmap
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
    have htr : ∫ x, ‖x‖ ^ 2 ∂μ = 1 := by
      have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (μ := μ) ProbabilityTheory.IsGaussian.memLp_two_id 0
      have h1 : (TauCeti.covMatrix μ).trace = 1 := by
        rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hP1.posSemidef]; simp
      have hm0 : ∫ x, x ∂μ = 0 := by
        simp [μ]
      simpa only [sub_zero, hm0, norm_zero, zero_pow two_ne_zero, zero_add, h1] using hcov
    have hmap_int : ∫ x, ‖x‖ ^ 2 ∂(μ.map (fun η₀ ↦ Real.exp 1 • η₀)) = Real.exp 1 ^ 2 := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.exp 1 • x‖ ^ 2) =
          fun x ↦ Real.exp 1 ^ 2 * ‖x‖ ^ 2 := by
        funext x; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos 1).le, mul_pow]
      rw [hfn, integral_const_mul, htr, mul_one]
    have heq : Real.exp 1 ^ 2 = 1 := hmap_int.symm.trans (congrArg (fun ν ↦ ∫ x, ‖x‖ ^ 2 ∂ν) hmap
      |>.trans htr)
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith
  · intro η₀ s
    have hrhs : aldiMeanFieldParticleRHS (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 0 1 η₀ = 0 := by
      rw [aldiMeanFieldParticleRHS_eq _ _ _ _ _ hP1.posSemidef]; ext i; simp [hinv1]
    rw [hrhs]; exact hasDerivAt_const s η₀

end MeanFieldParticleSignDiscrepancy

/-! ### 3. Target-Measure vs. Empirical-Coupling Rate Discrepancy (`Section 3.2`) -/

section TargetMeasureQuantizationDiscrepancy

private lemma multivariateGaussianPDF_zero_one_fin5_le_one (x : EuclideanSpace ℝ (Fin 5)) :
    TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin 5)) 1 x ≤ 1 := by
  have hinv1 : (1 : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, sub_zero, hinv1,
    Matrix.toLpLin_one, LinearMap.id_apply]
  have hpi : (2 * Real.pi) ^ (-(5 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have hexp : Real.exp (-⟪x, x⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [real_inner_self_nonneg (x := x)])
  have hprod : (2 * Real.pi) ^ (-(5 : ℝ) / 2) * Real.exp (-⟪x, x⟫ / 2) ≤ 1 :=
    (mul_le_mul hpi hexp (Real.exp_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact ENNReal.ofReal_le_one.mpr (by simpa [neg_div] using hprod)

private lemma stdGaussian_fin5_closedBall_le (y : EuclideanSpace ℝ (Fin 5)) {r : ℝ}
    (hr : 0 ≤ r) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1 (Metric.closedBall y r) ≤
      ENNReal.ofReal (32 * r ^ 5) := by
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1
  have hball_meas : MeasurableSet (Metric.closedBall y r) :=
    Metric.isClosed_closedBall.measurableSet
  have hdens : μ₀ (Metric.closedBall y r) ≤ volume (Metric.closedBall y r) := by
    rw [show μ₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) from
      TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_one_fin 5) 0,
      withDensity_apply _ hball_meas]
    exact (setLIntegral_mono measurable_const fun x _ ↦
      multivariateGaussianPDF_zero_one_fin5_le_one x).trans_eq (by simp)
  let a : Fin 5 → ℝ := fun i ↦ y i - r
  let b : Fin 5 → ℝ := fun i ↦ y i + r
  have hcube_sub : Metric.closedBall y r ⊆ WithLp.ofLp ⁻¹' Set.Icc a b := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsq : ∑ i : Fin 5, ‖(z - y) i‖ ^ 2 ≤ r ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hcoord : ∀ i : Fin 5, |z i - y i| ≤ r := fun i ↦ by
      have hi : (z i - y i) ^ 2 ≤ r ^ 2 := by
        have hterm := Finset.single_le_sum (f := fun k : Fin 5 ↦ ‖(z - y) k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
        simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hterm.trans hsq
      exact (sq_le_sq.mp hi).trans_eq (abs_of_nonneg hr)
    exact ⟨fun i ↦ by linarith [(abs_le.mp (hcoord i)).1],
      fun i ↦ by linarith [(abs_le.mp (hcoord i)).2]⟩
  have hvol_cube : volume (WithLp.ofLp ⁻¹' Set.Icc a b : Set (EuclideanSpace ℝ (Fin 5))) =
      ENNReal.ofReal (32 * r ^ 5) := by
    rw [(PiLp.volume_preserving_ofLp (ι := Fin 5)).measure_preimage
      isClosed_Icc.measurableSet.nullMeasurableSet, Real.volume_Icc_pi]
    have hsub : ∀ i : Fin 5, b i - a i = 2 * r := fun i ↦ by dsimp [a, b]; ring
    simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr) 5]
    congr 1; ring
  exact hdens.trans ((measure_mono hcube_sub).trans_eq hvol_cube)

private lemma ae_mem_range_empMeasure {D J : ℕ} (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    ∀ᵐ y ∂empMeasure θ, y ∈ Set.range θ := by
  rw [ae_iff]
  change empMeasure θ (Set.range θ)ᶜ = 0
  have hmeas : MeasurableSet (Set.range θ)ᶜ := (Set.finite_range θ).isClosed.measurableSet.compl
  rw [empMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_apply hmeas]
  simp

private lemma hasFiniteMoment_two_stdGaussian_fin5 :
    TauCeti.HasFiniteMoment 2 (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  rw [TauCeti.hasFiniteMoment_def]
  exact ⟨0, (ProbabilityTheory.IsGaussian.memLp_two_id
    (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1)).eNorm.ae_eq
    (.of_forall fun y ↦ (edist_zero_left y).symm)⟩

/-- **Deterministic `W_2` quantization lower bound in `D = 5`**: there exists `c > 0` such that
every `J`-point empirical measure (`0 < J`) has `W_2` distance at least `c * J ^ (-1 / 5)` to
`N(0, I_5)`. -/
theorem wassersteinEDist_empMeasure_stdGaussian_fin5_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (J : ℕ), 0 < J →
      ∀ θ : Fin J → EuclideanSpace ℝ (Fin 5),
        c * (J : ℝ) ^ (-1 / 5 : ℝ) ≤
          (TauCeti.wassersteinEDist 2 (empMeasure θ)
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal := by
  let c : ℝ := (64 : ℝ) ^ (-1 / 5 : ℝ) / Real.sqrt 2
  have hc_pos : 0 < c :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr zero_lt_two)
  refine ⟨c, hc_pos, fun J hJ θ ↦ ?_⟩
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have : IsProbabilityMeasure (empMeasure θ) := by rw [empMeasure_def]; infer_instance
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1
  let r : ℝ := (64 : ℝ) ^ (-1 / 5 : ℝ) * (J : ℝ) ^ (-1 / 5 : ℝ)
  have hr_pos : 0 < r := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hJ) _)
  let U : Set (EuclideanSpace ℝ (Fin 5)) := ⋃ j : Fin J, Metric.closedBall (θ j) r
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun j ↦ Metric.isClosed_closedBall.measurableSet
  have hr5 : 32 * (J : ℝ) * r ^ 5 = 1 / 2 := by
    have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    have h1 : ((64 : ℝ) ^ (-1 / 5 : ℝ)) ^ (5 : ℕ) = (64 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : ((J : ℝ) ^ (-1 / 5 : ℝ)) ^ (5 : ℕ) = (J : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (Nat.cast_nonneg J)]
      norm_num [Real.rpow_neg_one]
    dsimp [r]; rw [mul_pow, h1, h2]; field_simp; norm_num
  have hμU : μ₀ U ≤ ENNReal.ofReal (1 / 2) := by
    calc
      μ₀ U ≤ ∑ j : Fin J, μ₀ (Metric.closedBall (θ j) r) := measure_iUnion_fintype_le μ₀ _
      _ ≤ ∑ _j : Fin J, ENNReal.ofReal (32 * r ^ 5) :=
        Finset.sum_le_sum fun j _ ↦ stdGaussian_fin5_closedBall_le (θ j) hr_pos.le
      _ = ENNReal.ofReal (32 * (J : ℝ) * r ^ 5) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast J, ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
        congr 1; ring
      _ = ENNReal.ofReal (1 / 2) := by rw [hr5]
  have hμUc : ENNReal.ofReal (1 / 2) ≤ μ₀ Uᶜ := by
    have htot : μ₀ U + μ₀ Uᶜ = 1 := (measure_add_measure_compl hU_meas).trans measure_univ
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    refine ENNReal.le_of_add_le_add_left (a := ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top ?_
    calc
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = μ₀ U + μ₀ Uᶜ :=
        h1.symm.trans htot.symm
      _ ≤ ENNReal.ofReal (1 / 2) + μ₀ Uᶜ := by gcongr
  have hind_le : ∀ x : EuclideanSpace ℝ (Fin 5),
      (Uᶜ.indicator fun _ ↦ ENNReal.ofReal r) x ≤ Metric.infEDist x (Set.range θ) := fun x ↦ by
    by_cases hx : x ∈ Uᶜ
    · rw [Set.indicator_of_mem hx]
      refine le_iInf₂ fun y hy ↦ ?_
      rcases hy with ⟨j, rfl⟩
      have hnot : x ∉ Metric.closedBall (θ j) r := fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      rw [Metric.mem_closedBall, not_le] at hnot
      exact edist_dist x (θ j) ▸ ENNReal.ofReal_le_ofReal hnot.le
    · simp [hx]
  have hw_ge : ENNReal.ofReal (c * (J : ℝ) ^ (-1 / 5 : ℝ)) ≤
      TauCeti.wassersteinEDist 2 (empMeasure θ) μ₀ := by
    have heq_cr : c * (J : ℝ) ^ (-1 / 5 : ℝ) = r / Real.sqrt 2 := by dsimp [c, r]; ring
    have hr_half : ENNReal.ofReal (r / Real.sqrt 2) =
        ENNReal.ofReal r * ENNReal.ofReal (1 / 2) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      have hsq : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
      have hpow : ENNReal.ofReal (1 / 2) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_pos (p := 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [ENNReal.toReal_ofNat, hpow, hsq, ← ENNReal.ofReal_mul hr_pos.le, div_eq_mul_inv]
    rw [heq_cr, hr_half, TauCeti.wassersteinEDist_comm measurable_edist]
    calc
      ENNReal.ofReal r * ENNReal.ofReal (1 / 2) ^ (1 / (2 : ℝ≥0∞).toReal)
          ≤ ENNReal.ofReal r * μ₀ Uᶜ ^ (1 / (2 : ℝ≥0∞).toReal) := by
            gcongr
      _ = eLpNorm (Uᶜ.indicator fun _ ↦ ENNReal.ofReal r) 2 μ₀ := by
            rw [eLpNorm_indicator_const hU_meas.compl.nullMeasurableSet (by norm_num)
              (by norm_num), eNorm_eq_self]
      _ ≤ eLpNorm (fun x ↦ Metric.infEDist x (Set.range θ)) 2 μ₀ :=
            eLpNorm_mono_eNorm (measurable_const.indicator hU_meas.compl).aestronglyMeasurable
              fun x ↦ by simpa using hind_le x
      _ ≤ TauCeti.wassersteinEDist 2 μ₀ (empMeasure θ) :=
            TauCeti.eLpNorm_infEDist_le_wassersteinEDist (ae_mem_range_empMeasure θ) 2
  have hfin : TauCeti.wassersteinEDist 2 (empMeasure θ) μ₀ ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    have hemp_mom : TauCeti.HasFiniteMoment 2 (empMeasure θ) := by
      refine TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 5))
        (s := Finset.univ.image θ) ?_
      filter_upwards [ae_mem_range_empMeasure θ] with y hy
      rcases hy with ⟨j, rfl⟩
      exact Finset.mem_image_of_mem θ (Finset.mem_univ j)
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hasFiniteMoment_two_stdGaussian_fin5).mp hemp_mom
  have htoReal := ENNReal.toReal_mono hfin hw_ge
  rwa [ENNReal.toReal_ofReal
    (mul_pos hc_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hJ) _)).le] at htoReal

private lemma integrable_sum_norm_pi {J : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin 5))) [IsProbabilityMeasure μ₀]
    (h1 : MemLp (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖) 1 μ₀) (s : Finset (Fin J)) :
    Integrable (fun ω : Fin J → EuclideanSpace ℝ (Fin 5) ↦ ∑ j ∈ s, ‖ω j‖)
      (Measure.pi fun _ : Fin J ↦ μ₀) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((h1.comp_measurePreserving (MeasureTheory.measurePreserving_eval _ j)).integrable
      le_rfl).add ih

private lemma integrable_wasserstein_empMeasure_stdGaussian_fin5 {J : ℕ} (hJ : 0 < J) :
    Integrable
      (fun ω : Fin J → EuclideanSpace ℝ (Fin 5) ↦
        (TauCeti.wassersteinEDist 2 (empMeasure ω)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal)
      (Measure.pi fun _ : Fin J ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1
  let ℙ_J := Measure.pi fun _ : Fin J ↦ μ₀
  let μ₀P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 5)) := ⟨μ₀, inferInstance⟩
  have hemp_eq : ∀ ω : Fin J → EuclideanSpace ℝ (Fin 5),
      (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (EuclideanSpace ℝ (Fin 5))) =
        empMeasure ω := fun ω ↦ by
    rw [empMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  have hmeas : Measurable (fun ω : Fin J → EuclideanSpace ℝ (Fin 5) ↦
      (TauCeti.wassersteinEDist 2 (empMeasure ω) μ₀).toReal) := by
    have hm1 : Measurable (fun ω : Fin J → EuclideanSpace ℝ (Fin 5) ↦
        (TauCeti.Probability.empiricalMeasureOfFintype ω, μ₀P)) :=
      TauCeti.Probability.measurable_empiricalMeasureOfFintype.prodMk measurable_const
    have hm2 := ENNReal.measurable_toReal.comp ((TauCeti.measurable_wassersteinEDist 2).comp hm1)
    have hfn : (ENNReal.toReal ∘ (fun q : ProbabilityMeasure (EuclideanSpace ℝ (Fin 5)) ×
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 5)) ↦
          TauCeti.wassersteinEDist 2 q.1.toMeasure q.2.toMeasure) ∘
        fun ω : Fin J → EuclideanSpace ℝ (Fin 5) ↦
          (TauCeti.Probability.empiricalMeasureOfFintype ω, μ₀P)) =
        fun ω ↦ (TauCeti.wassersteinEDist 2 (empMeasure ω) μ₀).toReal := by
      funext ω
      dsimp only [Function.comp_def, μ₀P]
      rw [ProbabilityMeasure.coe_mk, hemp_eq ω]
    rwa [hfn] at hm2
  have hw0_fin : TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ₀ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist 0 μ₀).mp
      hasFiniteMoment_two_stdGaussian_fin5
  let C₀ : ℝ := (TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ₀).toReal
  have hid1 : MemLp (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖) 1 μ₀ :=
    ((ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ₀)).mono_exponent one_le_two).norm
  have hdom_int : Integrable (fun ω : Fin J → EuclideanSpace ℝ (Fin 5) ↦
      (∑ j : Fin J, ‖ω j‖) + C₀) ℙ_J :=
    (integrable_sum_norm_pi μ₀ hid1 Finset.univ).add (integrable_const C₀)
  refine hdom_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have : IsProbabilityMeasure (empMeasure ω) := by rw [empMeasure_def]; infer_instance
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hemp_dirac : TauCeti.wassersteinEDist 2 (empMeasure ω) (Measure.dirac 0) ≤
      ENNReal.ofReal (∑ j : Fin J, ‖ω j‖) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hm_ed : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 5) ↦ edist x 0)
        (empMeasure ω) :=
      (measurable_edist.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    calc
      eLpNorm (fun x ↦ edist x 0) 2 (empMeasure ω)
          ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin 5) ↦ ENNReal.ofReal (∑ j : Fin J, ‖ω j‖))
              2 (empMeasure ω) := by
            refine eLpNorm_mono_eNorm_ae hm_ed ?_
            filter_upwards [ae_mem_range_empMeasure ω] with x hx
            rcases hx with ⟨k, rfl⟩
            simp only [eNorm_eq_self, edist_zero_right, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal
              (Finset.single_le_sum (fun j _ ↦ norm_nonneg (ω j)) (Finset.mem_univ k))
      _ = ENNReal.ofReal (∑ j : Fin J, ‖ω j‖) := by
            rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]; simp
  have htri : TauCeti.wassersteinEDist 2 (empMeasure ω) μ₀ ≤
      ENNReal.ofReal (∑ j : Fin J, ‖ω j‖) + TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ₀ :=
    (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two (empMeasure ω)
      (Measure.dirac 0) μ₀).trans (add_le_add hemp_dirac le_rfl)
  have hrhs_fin : ENNReal.ofReal (∑ j : Fin J, ‖ω j‖) +
      TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ₀ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw0_fin⟩
  have htoReal := ENNReal.toReal_mono hrhs_fin htri
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hw0_fin,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ norm_nonneg (ω j))] at htoReal

/-- **No `J ^ (-1 / 2)` convergence rate to the continuous Gaussian law in `D = 5`**: at `s = 0`
under i.i.d. `N(0, I_5)` initialization, no constant `C_T` bounds
`𝔼[W_2(empMeasure ω, N(0, I_5))]` by `C_T * J ^ (-1 / 2)` for all `J ≥ 1`. -/
theorem not_exists_rate_half_empMeasure_to_gaussian_fin5 :
    ¬ ∃ C_T : ℝ, ∀ (J : ℕ), 0 < J →
      (∫ ω,
        (TauCeti.wassersteinEDist 2 (empMeasure ω)
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal
        ∂(Measure.pi fun _ : Fin J ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1)) ≤
        C_T * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  rintro ⟨C_T, hC⟩
  obtain ⟨c, hc_pos, hquant⟩ := wassersteinEDist_empMeasure_stdGaussian_fin5_ge
  let B : ℝ := max C_T 1
  let M : ℕ := Nat.ceil (B / c) + 2
  have hM_gt : B / c < (M : ℝ) := by
    have hle : B / c ≤ (Nat.ceil (B / c) : ℝ) := Nat.le_ceil (B / c)
    push_cast [M]; linarith
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  let J : ℕ := M ^ 10
  have hJ_pos : 0 < J := pow_pos (by omega : 0 < M) 10
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 5)) 1
  let ℙ_J := Measure.pi fun _ : Fin J ↦ μ₀
  have hlow : c * (J : ℝ) ^ (-1 / 5 : ℝ) ≤
      ∫ ω, (TauCeti.wassersteinEDist 2 (empMeasure ω) μ₀).toReal ∂ℙ_J := by
    have hconst : c * (J : ℝ) ^ (-1 / 5 : ℝ) = ∫ _ω, c * (J : ℝ) ^ (-1 / 5 : ℝ) ∂ℙ_J := by simp
    rw [hconst]
    exact integral_mono (integrable_const _)
      (integrable_wasserstein_empMeasure_stdGaussian_fin5 hJ_pos) fun ω ↦ hquant J hJ_pos ω
  have hupp : ∫ ω, (TauCeti.wassersteinEDist 2 (empMeasure ω) μ₀).toReal ∂ℙ_J ≤
      B * (J : ℝ) ^ (-1 / 2 : ℝ) :=
    (hC J hJ_pos).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_T 1) (Real.rpow_nonneg (Nat.cast_nonneg J) _))
  have hineq := mul_le_mul_of_nonneg_right (hlow.trans hupp)
    (Real.rpow_nonneg (Nat.cast_nonneg J) (1 / 2 : ℝ))
  have hJ_cast : (J : ℝ) = (M : ℝ) ^ (10 : ℕ) := by push_cast [J]; rfl
  have hlhs : c * (J : ℝ) ^ (-1 / 5 : ℝ) * (J : ℝ) ^ (1 / 2 : ℝ) = c * (M : ℝ) ^ 3 := by
    rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hJ_pos),
      show (-1 / 5 : ℝ) + 1 / 2 = 3 / 10 by norm_num, hJ_cast, ← Real.rpow_natCast (M : ℝ) 10,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hrhs : B * (J : ℝ) ^ (-1 / 2 : ℝ) * (J : ℝ) ^ (1 / 2 : ℝ) = B := by
    rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hJ_pos),
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero, mul_one]
  rw [hlhs, hrhs] at hineq
  have hM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM_ge_one (by norm_num : 1 ≤ 3)
  have hBc : B < c * (M : ℝ) := by
    have h := (div_lt_iff₀ hc_pos).mp hM_gt
    linarith
  nlinarith

end TargetMeasureQuantizationDiscrepancy

/-! ### 4. Omitted Outer `L^p(Ω)` Norm in Proposition 6 Item 7 (`Appendix C`) -/

section EstimatorOuterNormDiscrepancy

/-- Under i.i.d. standard Gaussian initialization `ℙ = N(0, I_1)^{⊗ 2}` on `(D, J) = (1, 2)`,
`matOpNorm (empCov ω)` admits no finite almost-sure upper bound (confirming that Proposition 6
Item 7 is an `L^p(Ω)` bound `‖matOpNorm (empCov θ_s)‖_p ≲ C_{p,T}(1 + J^{-1/2})`). -/
theorem not_exists_ae_le_matOpNorm_empCov :
    ¬ ∃ C : ℝ,
      ∀ᵐ ω ∂(Measure.pi fun _ : Fin 2 ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1),
        matOpNorm (empCov ω) ≤ C := by
  rintro ⟨C, hC⟩
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
  let ℙ₂ := Measure.pi fun _ : Fin 2 ↦ μ₁
  let M : ℝ := max C 0 + 1
  have hM_ge_one : 1 ≤ M := by linarith [le_max_right C 0]
  have hC_lt_M2 : C < M ^ 2 := by
    have hCM : C < M := by linarith [le_max_left C 0]
    nlinarith
  let A₀ : Set (EuclideanSpace ℝ (Fin 1)) := {x | M < x 0}
  let A₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < -M}
  let S : Set (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    Set.pi Set.univ fun j : Fin 2 ↦ if j = 0 then A₀ else A₁
  have hsupp : μ₁.support = Set.univ := by
    rw [TauCeti.Probability.support_multivariateGaussian (posDef_one_fin 1).posSemidef 0,
      Matrix.toLpLin_one, LinearMap.range_id]
    ext x; simp
  have hA₀_ne : μ₁ A₀ ≠ 0 := by
    have hopen : IsOpen A₀ :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (M + 1)
    have hmem : x₀ ∈ A₀ := by simp [A₀, x₀]
    have hx₀_supp : x₀ ∈ μ₁.support := by rw [hsupp]; trivial
    exact ((MeasureTheory.Measure.mem_support_iff_forall x₀).mp hx₀_supp A₀
      (hopen.mem_nhds hmem)).ne'
  have hA₁_ne : μ₁ A₁ ≠ 0 := by
    have hopen : IsOpen A₁ :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-(M + 1))
    have hmem : x₁ ∈ A₁ := by simp [A₁, x₁]
    have hx₁_supp : x₁ ∈ μ₁.support := by rw [hsupp]; trivial
    exact ((MeasureTheory.Measure.mem_support_iff_forall x₁).mp hx₁_supp A₁
      (hopen.mem_nhds hmem)).ne'
  have hS_ne : ℙ₂ S ≠ 0 := by
    rw [MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
    exact mul_ne_zero hA₀_ne hA₁_ne
  have hS_sub : S ⊆ {ω | ¬ matOpNorm (empCov ω) ≤ C} := by
    intro ω hω
    have h0 : M < ω 0 0 := by simpa [S, A₀] using hω 0 (Set.mem_univ 0)
    have h1 : ω 1 0 < -M := by simpa [S, A₁] using hω 1 (Set.mem_univ 1)
    have hcov00 : empCov ω 0 0 = (1 / 4 : ℝ) * (ω 0 0 - ω 1 0) ^ 2 := by
      have hmean : empMean ω 0 = (1 / 2 : ℝ) * (ω 0 0 + ω 1 0) := by
        rw [empMean_eq_smul_sum, Fin.sum_univ_two]
        simp only [Nat.cast_ofNat, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, one_div]
      rw [empCov_eq_smul_sum_vecMulVec, Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_two]
      simp only [Nat.cast_ofNat, smul_eq_mul, Matrix.vecMulVec_apply, PiLp.sub_apply, hmean]
      ring
    have hgt : M ^ 2 < empCov ω 0 0 := by
      rw [hcov00]
      have hdiff : 2 * M < ω 0 0 - ω 1 0 := by linarith
      nlinarith
    have hop : empCov ω 0 0 ≤ matOpNorm (empCov ω) :=
      (le_abs_self _).trans (abs_apply_le_matOpNorm (empCov ω) 0 0)
    exact not_le.mpr (hC_lt_M2.trans (hgt.trans_le hop))
  exact hS_ne (measure_mono_null hS_sub (ae_iff.mp hC))

/-- Pointwise corollary: `matOpNorm (empCov ω)` has no uniform bound over `Fin 2 → ℝ^1`. -/
theorem not_exists_forall_le_matOpNorm_empCov :
    ¬ ∃ C : ℝ, ∀ ω : Fin 2 → EuclideanSpace ℝ (Fin 1), matOpNorm (empCov ω) ≤ C := by
  rintro ⟨C, hC⟩
  exact not_exists_ae_le_matOpNorm_empCov ⟨C, Filter.Eventually.of_forall hC⟩

end EstimatorOuterNormDiscrepancy

end Papers.arxiv_2309_04742
