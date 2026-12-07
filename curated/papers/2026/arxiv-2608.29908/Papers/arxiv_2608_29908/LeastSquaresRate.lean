module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.MartingaleLeastSquares
public import Papers.arxiv_2608_29908.AnalyticBMSB
public import Papers.arxiv_2608_29908.ProblemFormulation
public import Papers.arxiv_2608_29908.SystemExamples

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Asymptotic Convergence Rates of Least-Squares Estimation for Analytic LPN Systems

This module formalizes the finite-sample ordinary least-squares (LSE) error analysis for
linearly parameterized nonlinear (LPN) systems with real-analytic features and semi-continuous
bounded i.i.d. noises from Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite
Sample Identification of Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».lse_spectralNorm_error_bound_of_bmsb_repaired` and
  `Papers.«arxiv-2608.29908».lse_spectralNorm_error_bound_of_bmsb_one_indexed`: repaired
  high-probability spectral-norm LSE error bound under block-martingale small-ball (BMSB)
  excitation with the missing Gram upper-envelope dominance $\bar{\Gamma} - \Gamma_{\mathrm{sb}}
  \succeq 0$ restored (Proposition 3).
* `Papers.«arxiv-2608.29908».prop_general_lse_counterexample`: counterexample showing
  Proposition 3 fails as stated without $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$.
* `Papers.«arxiv-2608.29908».bmsb_scale_le_norm_bound` and
  `Papers.«arxiv-2608.29908».sum_range_vecMulVec_self_le`: isotropic BMSB scale dominance
  $s_\phi \le \phi_{\max}$ and empirical Gram matrix upper envelope.
* `Papers.«arxiv-2608.29908».lpn_openLoop_lse_convergence_of_bmsb`,
  `Papers.«arxiv-2608.29908».lpn_openLoop_lse_convergence`, and
  `Papers.«arxiv-2608.29908».lpnMinNormLSE_openLoop_convergence`: non-asymptotic $O(1/\sqrt{T})$
  LSE convergence rate under open-loop stability and i.i.d. random inputs (Theorem 2).
* `Papers.«arxiv-2608.29908».lpn_closedLoop_bmsb_and_lse_convergence` and
  `Papers.«arxiv-2608.29908».lpnMinNormLSE_closedLoop_convergence`: closed-loop BMSB excitation
  and $O(1/\sqrt{T})$ LSE convergence rate under randomly perturbed stabilizing real-analytic
  policies (Corollary 1).
* `Papers.«arxiv-2608.29908».pendulum_closedLoop_lse_convergence`: joint non-vacuity and
  closed-loop LSE convergence rate on the discrete-time pendulum system.

## Source correspondence

* Section 3.2 (`Main_Results.tex:46-65`): Theorem 2 (`\label{thm: LSE open loop}`).
* Section 3.3 (`Main_Results.tex:96-98`) & Appendix A.1 (`appendix_1.tex:4-23`): Corollary 1
  (`\label{cor: bmsb closed loop}`).
* Section 4.2 (`proof_main.tex:197-229`): Proposition 3 (`\label{prop: general LSE}`, with
  repaired Loewner dominance $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$ and counterexample
  without it) and the proof of Theorem 2.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric Real Set ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2608_29908

/-! ### 1. General Linear Regression LSE Bound Under BMSB (Proposition 3) -/

section GeneralLinearRegressionLSE

/-- **Repaired Proposition 3 (general window `[t₀, t₀ + T)`)**: for linear regression
$y_t = \Theta_* x_t + w_t$ with conditionally $\kappa_w$-sub-Gaussian disturbances $w_t$,
$(k, \Gamma_{\mathrm{sb}}, p)$-BMSB covariates $x_t$ ($n_x > 0$), Gram upper envelope
$\bar{\Gamma} \succeq \Gamma_{\mathrm{sb}}$ failing with probability at most $\delta \in (0, 1/3)$,
and sufficient horizon $T$, any least-squares estimator $\hat{\Theta}_T$ achieves the
non-asymptotic spectral-norm error bound with probability at least $1 - 3\delta$. -/
theorem lse_spectralNorm_error_bound_of_bmsb_repaired
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ} [NeZero dx]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {y w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ_star : Matrix (Fin dy) (Fin dx) ℝ} {κ_w p δ : ℝ} {k t₀ T : ℕ}
    {Γsb Γbar : Matrix (Fin dx) (Fin dx) ℝ}
    (hmodel : ∀ ω, ∀ t ∈ Finset.Ico t₀ (t₀ + T), y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hw : IsCondSubgaussianVec w ℱ μ κ_w) (hx : IsBlockMartingaleSmallBall x ℱ μ k Γsb p)
    (hLe : (Γbar - Γsb).PosSemidef) (hub : μ.real {ω | ¬ (∑ t ∈ Finset.Ico t₀ (t₀ + T),
      Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤ (T : ℝ) • Γbar)} ≤ δ)
    (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) (hT : (10 * (k : ℝ) / p ^ 2) * (Real.log (1 / δ) +
      Real.log (Γbar * Γsb⁻¹).det + 2 * (dx : ℝ) * Real.log (10 / p)) ≤ (T : ℝ))
    {Θ_hat : Ω → Matrix (Fin dy) (Fin dx) ℝ}
    (hlse : ∀ ω, Matrix.IsMatrixLeastSquaresSol
      (Matrix.of fun (s : Fin T) j ↦ (x (t₀ + s) ω).ofLp j)
      (Matrix.of fun (s : Fin T) i ↦ (y (t₀ + s) ω).ofLp i) (Θ_hat ω)ᵀ) :
    1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * κ_w / p) *
      Real.sqrt (((dy : ℝ) + Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
        (dx : ℝ) * Real.log (10 / p)) / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue))} :=
  ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb hmodel hw hx hLe hub hδ0 hδ3 hT hlse

/-- Equivalence between `Matrix.IsMatrixLeastSquaresSol` on `Finset.Ico 1 (1 + T)` and minimizing
$\sum_{t=1}^{T} \|y_t - \Theta x_t\|_2^2$. -/
theorem isMatrixLeastSquaresSol_one_indexed_iff_sum_norm_sq_le
    {dx dy T : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin dx)) (y : ℕ → EuclideanSpace ℝ (Fin dy))
    (Θ_hat : Matrix (Fin dy) (Fin dx) ℝ) :
    Matrix.IsMatrixLeastSquaresSol
        (Matrix.of fun (s : Fin T) j ↦ (x (1 + s)).ofLp j)
        (Matrix.of fun (s : Fin T) i ↦ (y (1 + s)).ofLp i) Θ_hatᵀ ↔
      ∀ Θ : Matrix (Fin dy) (Fin dx) ℝ,
        ∑ t ∈ Finset.Ico 1 (1 + T), ‖y t - Θ_hat.toEuclideanLin (x t)‖ ^ 2 ≤
          ∑ t ∈ Finset.Ico 1 (1 + T), ‖y t - Θ.toEuclideanLin (x t)‖ ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) :=
    Prod.snd
  let z : ℕ → EuclideanSpace ℝ (Fin dy) × EuclideanSpace ℝ (Fin dx) := fun s ↦ (0, x (1 + s))
  have hdes : lpnDesignMatrix φ z T = Matrix.of fun (s : Fin T) j ↦ (x (1 + s)).ofLp j := by
    ext s j; simp [lpnDesignMatrix_apply, φ, z]
  have hresp : lpnResponseMatrix y T = Matrix.of fun (s : Fin T) i ↦ (y (1 + s)).ofLp i := by
    ext s i; simp [lpnResponseMatrix_apply, Nat.add_comm]
  rw [← hdes, ← hresp, ← isLPNLeastSquaresEstimator_iff (φ := φ) (z := z) (x := y),
    isLPNLeastSquaresEstimator_iff_sum_norm_sq_le]
  refine forall_congr' fun Θ ↦ ?_
  have hsum : ∀ M : Matrix (Fin dy) (Fin dx) ℝ,
      ∑ s ∈ Finset.range T, ‖y (s + 1) - M.toEuclideanLin (φ (z s))‖ ^ 2 =
        ∑ t ∈ Finset.Ico 1 (1 + T), ‖y t - M.toEuclideanLin (x t)‖ ^ 2 := fun M ↦ by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [φ, z, Nat.add_comm]
  rw [hsum Θ_hat, hsum Θ]

/-- **Repaired Proposition 3 (`1`-indexed horizon `1, ..., T`)**: direct formalization of
Proposition 3 on $t \in \{1, \dots, T\}$ (`Finset.Ico 1 (1 + T)`) with the repaired Loewner
dominance condition $(\bar{\Gamma} - \Gamma_{\mathrm{sb}}) \succeq 0$ and Euclidean residual
least-squares optimality $\hat{\Theta}_T = \arg\min_\Theta \sum_{t=1}^{T} \|y_t - \Theta x_t\|_2^2$.
-/
theorem lse_spectralNorm_error_bound_of_bmsb_one_indexed
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {dx dy : ℕ} [NeZero dx]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin dx)} {y w : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    {ℱ : Filtration ℕ m₀} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ_star : Matrix (Fin dy) (Fin dx) ℝ} {κ_w p δ : ℝ} {k T : ℕ}
    {Γsb Γbar : Matrix (Fin dx) (Fin dx) ℝ}
    (hmodel : ∀ ω, ∀ t ∈ Finset.Ico 1 (1 + T), y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω)
    (hw : IsCondSubgaussianVec w ℱ μ κ_w) (hx : IsBlockMartingaleSmallBall x ℱ μ k Γsb p)
    (hLe : (Γbar - Γsb).PosSemidef) (hub : μ.real {ω | ¬ (∑ t ∈ Finset.Ico 1 (1 + T),
      Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤ (T : ℝ) • Γbar)} ≤ δ)
    (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) (hT : (10 * (k : ℝ) / p ^ 2) * (Real.log (1 / δ) +
      Real.log (Γbar * Γsb⁻¹).det + 2 * (dx : ℝ) * Real.log (10 / p)) ≤ (T : ℝ))
    {Θ_hat : Ω → Matrix (Fin dy) (Fin dx) ℝ}
    (hlse : ∀ ω, ∀ Θ : Matrix (Fin dy) (Fin dx) ℝ,
      ∑ t ∈ Finset.Ico 1 (1 + T), ‖y t ω - (Θ_hat ω).toEuclideanLin (x t ω)‖ ^ 2 ≤
        ∑ t ∈ Finset.Ico 1 (1 + T), ‖y t ω - Θ.toEuclideanLin (x t ω)‖ ^ 2) :
    1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * κ_w / p) *
      Real.sqrt (((dy : ℝ) + Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
        (dx : ℝ) * Real.log (10 / p)) / ((T : ℝ) * hx.posDef.isHermitian.minEigenvalue))} :=
  lse_spectralNorm_error_bound_of_bmsb_repaired hmodel hw hx hLe hub hδ0 hδ3 hT fun ω ↦
    (isMatrixLeastSquaresSol_one_indexed_iff_sum_norm_sq_le
      (fun t ↦ x t ω) (fun t ↦ y t ω) (Θ_hat ω)).mpr (hlse ω)

/-- **Counterexample to un-repaired Proposition 3 without $\Gamma_{\mathrm{sb}} \preceq
\bar{\Gamma}$**: without $(\bar{\Gamma} - \Gamma_{\mathrm{sb}}) \succeq 0$, the error bound in
Proposition 3 can fail even when $\bar{\Gamma} \succ 0$,
$\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) > 0$, the radical numerator is strictly positive,
block coverage holds, and all remaining hypotheses hold simultaneously. -/
theorem prop_general_lse_counterexample :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : @Measure Ω m₀) (ℱ : Filtration ℕ m₀)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (y w : ℕ → Ω → EuclideanSpace ℝ (Fin 100))
      (Θ_star : Matrix (Fin 100) (Fin 1) ℝ) (Θ_hat : Ω → Matrix (Fin 100) (Fin 1) ℝ)
      (Γsb Γbar : Matrix (Fin 1) (Fin 1) ℝ)
      (hx : IsBlockMartingaleSmallBall x ℱ μ 1 Γsb (1 / 10)),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω m₀ μ ∧ Γbar.PosDef ∧ 0 < (Γbar * Γsb⁻¹).det ∧
      0 < (100 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
        (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ)) ∧
      (56 / 57 : ℝ) * (1 : ℝ) ≤ (((1 / 1) * 1 : ℕ) : ℝ) ∧
      (∀ ω, ∀ t ∈ Finset.range 1, y t ω = Θ_star.toEuclideanLin (x t ω) + w t ω) ∧
      IsCondSubgaussianVec w ℱ μ 1 ∧
      μ.real {ω | ¬ (∑ t ∈ Finset.range 1, Matrix.vecMulVec (x t ω).ofLp (x t ω).ofLp ≤
          (1 : ℝ) • Γbar)} ≤ (1 / 4 : ℝ) ∧
      (10 * (1 : ℝ) / (1 / 10 : ℝ) ^ 2) * (Real.log (1 / (1 / 4 : ℝ)) +
        Real.log (Γbar * Γsb⁻¹).det + 2 * (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ))) ≤ (1 : ℝ) ∧
      (∀ ω, Matrix.IsMatrixLeastSquaresSol (Matrix.of fun (s : Fin 1) j ↦ (x s ω).ofLp j)
        (Matrix.of fun (s : Fin 1) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ) ∧
      μ.real {ω | Matrix.spectralNorm (Θ_hat ω - Θ_star) ≤ (90 * (1 : ℝ) / (1 / 10 : ℝ)) *
        Real.sqrt (((100 : ℝ) + Real.log (1 / (1 / 4 : ℝ)) + Real.log (Γbar * Γsb⁻¹).det +
          (1 : ℝ) * Real.log (10 / (1 / 10 : ℝ))) /
            ((1 : ℝ) * hx.posDef.isHermitian.minEigenvalue))} < 1 - 3 * (1 / 4 : ℝ) :=
  ProbabilityTheory.exists_counterexample_lse_without_gram_dominance

end GeneralLinearRegressionLSE

/-! ### 2. Isotropic BMSB Scale Dominance, Gram Upper Envelope, and Log-Det Algebra -/

section IsotropicBMSBAlgebra

/-- For an isotropic $(1, s^2 I_d, p)$-BMSB process in positive dimension $d > 0$ with $s > 0$,
an almost-sure Euclidean norm upper bound $\|y_1\| \le M$ implies $s \le M$. -/
theorem bmsb_scale_le_norm_bound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d) {ℱ : Filtration ℕ m₀}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s p M : ℝ}
    (hbmsb : IsBlockMartingaleSmallBall y ℱ μ 1 ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) p)
    (hs : 0 < s) (hy1 : ∀ᵐ ω ∂μ, ‖y 1 ω‖ ≤ M) : s ≤ M := by
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hsb := (isBlockMartingaleSmallBall_one_smul_one_iff hs).mp hbmsb
  let E : Set Ω := {ω' | s ≤ |⟪v₀, y 1 ω'⟫_ℝ|}
  have hy1_meas : Measurable (y 1) := (hbmsb.stronglyAdapted 1).measurable.mono (ℱ.le 1) le_rfl
  have hE_meas : MeasurableSet E :=
    (isClosed_le continuous_const
      (continuous_abs.comp (innerSL ℝ v₀).continuous)).measurableSet.preimage hy1_meas
  have hce_ae : ∀ᵐ ω ∂μ, p ≤ (μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ 0]) ω := by
    simpa [E] using hsb.2.2.2 0 v₀ hv₀
  have hint_le : p ≤ ∫ ω, (μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ 0]) ω ∂μ := by
    have h1 : ∫ _ : Ω, p ∂μ ≤ ∫ ω, (μ[Set.indicator E (fun _ ↦ (1 : ℝ)) | ℱ 0]) ω ∂μ :=
      integral_mono_ae (integrable_const p) integrable_condExp hce_ae
    simpa using h1
  rw [integral_condExp (ℱ.le 0), integral_indicator hE_meas, setIntegral_const,
    smul_eq_mul, mul_one] at hint_le
  have hE_pos : 0 < μ E := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hr0 : μ.real E = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith [hbmsb.p_pos]
  have hnull : μ {ω' | ¬ ‖y 1 ω'‖ ≤ M} = 0 := ae_iff.mp hy1
  have hnot_sub : ¬ (E ⊆ {ω' | ¬ ‖y 1 ω'‖ ≤ M}) := fun hsub ↦
    hE_pos.ne' (measure_mono_null hsub hnull)
  obtain ⟨ω', hω'E, hω'M⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_ofPred_eq, not_not] at hω'M
  have hmem : s ≤ |⟪v₀, y 1 ω'⟫_ℝ| := hω'E
  calc s ≤ |⟪v₀, y 1 ω'⟫_ℝ| := hmem
    _ ≤ ‖v₀‖ * ‖y 1 ω'‖ := abs_real_inner_le_norm v₀ (y 1 ω')
    _ = ‖y 1 ω'‖ := by rw [hv₀, one_mul]
    _ ≤ M := hω'M

/-- Loewner dominance $(M^2 I_d - s^2 I_d) \succeq 0$ when $0 < s \le M$. -/
theorem smul_one_sub_smul_one_posSemidef (d : ℕ) {s M : ℝ} (hs : 0 < s) (hsM : s ≤ M) :
    ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have heq : (M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (M ^ 2 - s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [sub_smul]
  rw [heq]
  exact Matrix.PosDef.one.posSemidef.smul (by nlinarith)

/-- Rank-one outer product bound $u u^\intercal \preceq M^2 I_d$ whenever $\|u\|_2 \le M$. -/
theorem vecMulVec_self_le_sq_smul_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hu : ‖u‖ ≤ M) :
    Matrix.vecMulVec u.ofLp u.ofLp ≤ (M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]
  have hH : ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      Matrix.vecMulVec u.ofLp u.ofLp).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      star_trivial, conjTranspose_eq_transpose_of_trivial]
    congr 1; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have h1 : x ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have h2 : x ⬝ᵥ Matrix.vecMulVec u.ofLp u.ofLp *ᵥ x = ⟪u, WithLp.toLp 2 x⟫_ℝ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs : ⟪u, WithLp.toLp 2 x⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u (WithLp.toLp 2 x)) 2
  have hu2 : ‖u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, h1, h2, sub_nonneg]
  calc ⟪u, WithLp.toLp 2 x⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := hcs
    _ ≤ M ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)

/-- Empirical Gram matrix upper envelope $\sum_{t=0}^{T-1} z_t z_t^\intercal \preceq T M^2 I_d$
when $\|z_t\|_2 \le M$ for all $t$. -/
theorem sum_range_vecMulVec_self_le {d : ℕ} (z : ℕ → EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hz : ∀ t : ℕ, ‖z t‖ ≤ M) (T : ℕ) :
    ∑ t ∈ Finset.range T, Matrix.vecMulVec (z t).ofLp (z t).ofLp ≤
      (T : ℝ) • ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  calc ∑ t ∈ Finset.range T, Matrix.vecMulVec (z t).ofLp (z t).ofLp
      ≤ ∑ _t ∈ Finset.range T, (M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
        Finset.sum_le_sum fun t _ ↦ vecMulVec_self_le_sq_smul_one (z t) (hz t)
    _ = (T : ℝ) • ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Determinant identity $\det\big((M^2 I_d)(s^2 I_d)^{-1}\big) = (M^2 / s^2)^d$ for $s \ne 0$. -/
theorem det_smul_one_mul_inv_smul_one (d : ℕ) {s M : ℝ} (hs : s ≠ 0) :
    (((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).det = (M ^ 2 / s ^ 2) ^ d := by
  have hinv : ((s ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (s ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hs),
      one_smul, Matrix.one_mul]
  rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← div_eq_mul_inv,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- Horizon lower-bound logarithm identity matching Theorem 2:
$\log \det((M^2 I_{n_\phi})(s^2 I_{n_\phi})^{-1}) + 2 n_\phi \log(10 / p) =
2 n_\phi \log(10 M / (p s))$. -/
theorem log_det_add_two_mul_log_eq (nφ : ℕ) {s p M : ℝ} (hs : 0 < s) (hp : 0 < p) (hM : 0 < M) :
    Real.log (((M ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) *
        ((s ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ))⁻¹).det +
      2 * (nφ : ℝ) * Real.log (10 / p) =
      2 * (nφ : ℝ) * Real.log (10 * M / (p * s)) := by
  rw [det_smul_one_mul_inv_smul_one nφ hs.ne', Real.log_pow,
    show M ^ 2 / s ^ 2 = (M / s) ^ 2 by ring, Real.log_pow]
  push_cast
  have hmul : (nφ : ℝ) * (2 * Real.log (M / s)) + 2 * (nφ : ℝ) * Real.log (10 / p) =
      2 * (nφ : ℝ) * (Real.log (M / s) + Real.log (10 / p)) := by ring
  rw [hmul, ← Real.log_mul (div_pos hM hs).ne' (div_pos (by norm_num) hp).ne']
  congr 2; ring

/-- Error-bound numerator logarithm identity matching Theorem 2:
$\log \det((M^2 I_{n_\phi})(s^2 I_{n_\phi})^{-1}) + n_\phi \log(10 / p) =
n_\phi \log(10 M^2 / (p s^2))$. -/
theorem log_det_add_log_eq (nφ : ℕ) {s p M : ℝ} (hs : 0 < s) (hp : 0 < p) (hM : 0 < M) :
    Real.log (((M ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) *
        ((s ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ))⁻¹).det +
      (nφ : ℝ) * Real.log (10 / p) =
      (nφ : ℝ) * Real.log (10 * M ^ 2 / (p * s ^ 2)) := by
  rw [det_smul_one_mul_inv_smul_one nφ hs.ne', Real.log_pow, ← mul_add,
    ← Real.log_mul (div_pos (sq_pos_of_pos hM) (sq_pos_of_pos hs)).ne'
      (div_pos (by norm_num) hp).ne']
  congr 2; ring

/-- Minimum eigenvalue $\lambda_{\min}(s^2 I_{n_\phi}) = s^2$ when $n_\phi > 0$. -/
theorem minEigenvalue_sq_smul_one {nφ : ℕ} [NeZero nφ] (s : ℝ)
    (hH : ((s ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)).IsHermitian) :
    hH.minEigenvalue = s ^ 2 := by
  have h0 : (0 : Matrix (Fin nφ) (Fin nφ) ℝ).IsHermitian := Matrix.isHermitian_zero
  rw [hH.minEigenvalue_congr (by simp) (h0.smul_one_add (s ^ 2)),
    h0.minEigenvalue_smul_one_add, Matrix.IsHermitian.minEigenvalue_zero, add_zero]

end IsotropicBMSBAlgebra

/-! ### 3. Open-Loop Least-Squares Convergence Rate (Theorem 2) -/

section OpenLoopLSERate

private lemma isCondSubgaussianVec_openLoop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    IsCondSubgaussianVec w (sysFiltration x w η) μ κ_w := by
  intro x
  have := hnoise.isProbabilityMeasure
  exact IsCondSubgaussianVec.of_indep_hasSubgaussianMGF hnoise.κ_w_nonneg
    (stronglyMeasurable_w_succ x hnoise)
    (indep_w_sysFiltration sys hφ hnoise) hnoise.hasSubgaussianMGF_w

/-- **Parameterized Theorem 2 (`\label{thm: LSE open loop}`)**: non-asymptotic spectral-norm
error bound for any ordinary least-squares estimator $\hat{\Theta}_T$ on an open-loop LPN
trajectory given explicit $(1, s_\phi^2 I_{n_\phi}, p_\phi)$-BMSB excitation and uniform feature
norm bound $\phi_{\max}$. -/
theorem lpn_openLoop_lse_convergence_of_bmsb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    {s_φ p_φ φ_max : ℝ} (hs_φ : 0 < s_φ)
    (hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      ‖sys.φ (sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t)‖ ≤ φ_max)
    (hbmsb : ProbabilityTheory.IsBlockMartingaleSmallBall
      (fun t ω ↦ sys.φ (sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t))
      (sysFiltration (fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t) w η)
      μ 1 ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ)
    {δ : ℝ} {T : ℕ} (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3)
    (hT : (10 / p_φ ^ 2) * (Real.log (1 / δ) +
      2 * (nφ : ℝ) * Real.log (10 * φ_max / (p_φ * s_φ))) ≤ (T : ℝ))
    {Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ}
    (hlse : ∀ ω, IsLPNLeastSquaresEstimator sys.φ
      (sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω))
      (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω)) T (Θ_hat ω)) :
    1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤
      (90 * κ_w / p_φ) * Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
        (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) / ((T : ℝ) * s_φ ^ 2))} := by
  have := hnoise.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos nφ with rfl | hnφ
  · have hgood : {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤
        (90 * κ_w / p_φ) * Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
          ((0 : ℕ) : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) /
            ((T : ℝ) * s_φ ^ 2))} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hsn0 : Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤ 0 := by
        refine (Matrix.spectralNorm_le_iff le_rfl).mpr fun v ↦ ?_
        rw [Subsingleton.elim v 0]
        simp
      have hκ := hnoise.κ_w_nonneg
      have hp := hbmsb.p_pos
      exact hsn0.trans (by positivity)
    rw [hgood, probReal_univ]
    linarith
  · have : NeZero nφ := ⟨hnφ.ne'⟩
    have hs_le : s_φ ≤ φ_max := bmsb_scale_le_norm_bound hnφ hbmsb hs_φ
      (hae_φ.mono fun ω hω ↦ hω 1)
    have hφ_pos : 0 < φ_max := lt_of_lt_of_le hs_φ hs_le
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let z : ℕ → Ω → EuclideanSpace ℝ (Fin nφ) :=
      fun t ω ↦ sys.φ (sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t)
    let y : ℕ → Ω → EuclideanSpace ℝ (Fin nx) := fun t ω ↦ x (t + 1) ω
    let Γsb : Matrix (Fin nφ) (Fin nφ) ℝ := (s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)
    let Γbar : Matrix (Fin nφ) (Fin nφ) ℝ := (φ_max ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)
    have hmodel : ∀ ω, ∀ t ∈ Finset.range T,
        y t ω = sys.Θ_star.toEuclideanLin (z t ω) + w t ω := fun ω t _ ↦ by
      simp [y, z, x, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply,
        LPNSystem.openLoopStateAction_apply]
    have hw : IsCondSubgaussianVec w (sysFiltration x w η) μ κ_w :=
      isCondSubgaussianVec_openLoop sys hφ.measurable hnoise
    have hLe : (Γbar - Γsb).PosSemidef := smul_one_sub_smul_one_posSemidef nφ hs_φ hs_le
    have hub : μ.real {ω | ¬ (∑ t ∈ Finset.range T,
        Matrix.vecMulVec (z t ω).ofLp (z t ω).ofLp ≤ (T : ℝ) • Γbar)} ≤ δ := by
      have hsub : {ω | ¬ (∑ t ∈ Finset.range T,
          Matrix.vecMulVec (z t ω).ofLp (z t ω).ofLp ≤ (T : ℝ) • Γbar)} ⊆
          {ω | ¬ ∀ t : ℕ, ‖z t ω‖ ≤ φ_max} := fun ω hnot hall ↦
        hnot (sum_range_vecMulVec_self_le (fun t ↦ z t ω) hall T)
      have hnull : μ {ω | ¬ ∀ t : ℕ, ‖z t ω‖ ≤ φ_max} = 0 := ae_iff.mp hae_φ
      rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
      exact hδ0.le
    have hT' : (10 * ((1 : ℕ) : ℝ) / p_φ ^ 2) * (Real.log (1 / δ) +
        Real.log (Γbar * Γsb⁻¹).det + 2 * (nφ : ℝ) * Real.log (10 / p_φ)) ≤ (T : ℝ) := by
      rw [Nat.cast_one, mul_one, add_assoc,
        log_det_add_two_mul_log_eq nφ hs_φ hbmsb.p_pos hφ_pos]
      exact hT
    have hlse' : ∀ ω, Matrix.IsMatrixLeastSquaresSol
        (Matrix.of fun (s : Fin T) j ↦ (z s ω).ofLp j)
        (Matrix.of fun (s : Fin T) i ↦ (y s ω).ofLp i) (Θ_hat ω)ᵀ := fun ω ↦ by
      simpa [z, y, x, lpnDesignMatrix_def, lpnResponseMatrix_def] using
        (isLPNLeastSquaresEstimator_iff.mp (hlse ω))
    have hbound := ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb_range
      hmodel hw hbmsb hLe hub hδ0 hδ3 hT' hlse'
    have hcongr : {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤ (90 * κ_w / p_φ) *
        Real.sqrt (((nx : ℝ) + Real.log (1 / δ) + Real.log (Γbar * Γsb⁻¹).det +
          (nφ : ℝ) * Real.log (10 / p_φ)) / ((T : ℝ) * hbmsb.posDef.isHermitian.minEigenvalue))} =
        {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤ (90 * κ_w / p_φ) *
          Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
            (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) / ((T : ℝ) * s_φ ^ 2))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, add_assoc]
      rw [log_det_add_log_eq nφ hs_φ hbmsb.p_pos hφ_pos,
        minEigenvalue_sq_smul_one s_φ hbmsb.posDef.isHermitian]
    rwa [hcongr] at hbound

/-- **Theorem 2 (`\label{thm: LSE open loop}` — Convergence Rate of LSE)**: under real-analytic
features, bounded semi-continuous i.i.d. noises, and open-loop local input-to-state stability,
there exist horizon-independent constants $s_\phi > 0$, $p_\phi \in (0, 1)$, and $\phi_{\max} > 0$
such that $\|\phi(x_t, \eta_t)\|_2 \le \phi_{\max}$ almost surely, $\{\phi(x_t, \eta_t)\}_{t \ge 0}$
satisfies $(1, s_\phi^2 I_{n_\phi}, p_\phi)$-BMSB, and for any $\delta \in (0, 1/3)$ and
sufficiently large horizon $T$, any least-squares estimator $\hat{\Theta}_T$ achieves the
non-asymptotic $O(1/\sqrt{T})$ spectral-norm error bound with probability at least $1 - 3\delta$. -/
theorem lpn_openLoop_lse_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let z : ℕ → Ω → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (z t ω)‖ ≤ φ_max) ∧
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (z t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ ∧
      ∀ (δ : ℝ) (T : ℕ), 0 < δ → δ < 1 / 3 →
        (10 / p_φ ^ 2) * (Real.log (1 / δ) +
          2 * (nφ : ℝ) * Real.log (10 * φ_max / (p_φ * s_φ))) ≤ (T : ℝ) →
        ∀ Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ,
          (∀ ω, IsLPNLeastSquaresEstimator sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T
            (Θ_hat ω)) →
          1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤
            (90 * κ_w / p_φ) * Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
              (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) / ((T : ℝ) * s_φ ^ 2))} := by
  intro x z
  obtain ⟨s_φ, p_φ, hs_φ, hp0, hp1, hbmsb_raw⟩ := lpn_openLoop_bmsb sys hφ hnoise hliss
  obtain ⟨φ_raw, _, hae_raw⟩ := exists_ae_openLoop_feature_norm_bound sys hφ hnoise hliss
  let φ_max : ℝ := max φ_raw s_φ
  have hφ_pos : 0 < φ_max := lt_of_lt_of_le hs_φ (le_max_right _ _)
  have hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (z t ω)‖ ≤ φ_max := by
    refine hae_raw.mono fun ω hω t ↦ ?_
    dsimp only [z]
    rw [sys.openLoopStateAction_apply]
    exact (hω t).trans (le_max_left _ _)
  have hz_eq : (fun t ω ↦ sys.φ (z t ω)) =
      fun t ω ↦ sys.φ
        ((fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t) t ω, η t ω) := by
    funext t ω
    dsimp only [z]
    rw [sys.openLoopStateAction_apply]
  have hbmsb : ProbabilityTheory.IsBlockMartingaleSmallBall
      (fun t ω ↦ sys.φ (z t ω)) (sysFiltration x w η) μ 1
      ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ := by
    rw [hz_eq]
    exact hbmsb_raw
  exact ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hae_φ, hbmsb,
    fun δ T hδ0 hδ3 hT Θ_hat hlse ↦
      lpn_openLoop_lse_convergence_of_bmsb sys hφ hnoise hs_φ hae_φ hbmsb hδ0 hδ3 hT hlse⟩

/-- Concrete instantiation of Theorem 2 on the explicit Moore–Penrose minimum-norm least-squares
estimator `lpnMinNormLSE`. -/
theorem lpnMinNormLSE_openLoop_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hliss : SatisfiesOpenLoopLISS sys η_max w_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let z : ℕ → Ω → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      ∀ (δ : ℝ) (T : ℕ), 0 < δ → δ < 1 / 3 →
        (10 / p_φ ^ 2) * (Real.log (1 / δ) +
          2 * (nφ : ℝ) * Real.log (10 * φ_max / (p_φ * s_φ))) ≤ (T : ℝ) →
        1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm
          (lpnMinNormLSE sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T - sys.Θ_star) ≤
            (90 * κ_w / p_φ) * Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
              (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) / ((T : ℝ) * s_φ ^ 2))} := by
  intro x z
  obtain ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, _, _, hrate⟩ :=
    lpn_openLoop_lse_convergence sys hφ hnoise hliss
  exact ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, fun δ T hδ0 hδ3 hT ↦
    hrate δ T hδ0 hδ3 hT _ fun ω ↦ isLPNLeastSquaresEstimator_lpnMinNormLSE _ _ _ _⟩

end OpenLoopLSERate

/-! ### 4. Closed-Loop BMSB and Least-Squares Convergence Rate (Corollary 1) -/

section ClosedLoopLSERate

/-- **Corollary 1 (`\label{cor: bmsb closed loop}` — Randomly Perturbed Control Policy)**: under
real-analytic features, bounded semi-continuous i.i.d. noises, and a stabilizing real-analytic
feedback controller $\pi$ ($u_t = \pi(x_t) + \eta_t$), the closed-loop feature vectors
$\{\phi(x_t, u_t)\}_{t \ge 0}$ satisfy $(1, \tilde{s}_\phi^2 I_{n_\phi}, \tilde{p}_\phi)$-BMSB
with $\tilde{s}_\phi > 0$ and $\tilde{p}_\phi \in (0, 1)$, remain uniformly bounded by
$\tilde{\phi}_{\max} < \infty$ almost surely, and any least-squares estimator $\hat{\Theta}_T$
enjoys both the explicit finite-sample spectral-norm bound and the $O(1/\sqrt{T})$ convergence
rate. -/
theorem lpn_closedLoop_bmsb_and_lse_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (π_ctrl : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hπ : IsStabilizingAnalyticPolicy sys π_ctrl η_max w_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.closedLoopTrajectory π_ctrl (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let z : ℕ → Ω → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.closedLoopStateAction π_ctrl (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (z t ω)‖ ≤ φ_max) ∧
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (z t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ ∧
      (∀ (δ : ℝ) (T : ℕ), 0 < δ → δ < 1 / 3 →
        (10 / p_φ ^ 2) * (Real.log (1 / δ) +
          2 * (nφ : ℝ) * Real.log (10 * φ_max / (p_φ * s_φ))) ≤ (T : ℝ) →
        ∀ Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ,
          (∀ ω, IsLPNLeastSquaresEstimator sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T
            (Θ_hat ω)) →
          1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤
            (90 * κ_w / p_φ) * Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
              (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) /
                ((T : ℝ) * s_φ ^ 2))}) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 / 3 →
        ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ 0 < T₀ ∧
          ∀ T : ℕ, T₀ ≤ T →
            ∀ Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ,
              (∀ ω, IsLPNLeastSquaresEstimator sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T
                (Θ_hat ω)) →
              1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤
                C / Real.sqrt (T : ℝ)}) := by
  intro x z
  have := hnoise.isProbabilityMeasure
  let sys_cl := sys.toClosedLoop π_ctrl hπ
  have hφ_cl : HasRealAnalyticFeatures sys_cl.φ :=
    sys.hasRealAnalyticFeatures_toClosedLoop π_ctrl hφ hπ
  have hliss_cl : SatisfiesOpenLoopLISS sys_cl η_max w_max :=
    sys.satisfiesOpenLoopLISS_toClosedLoop π_ctrl hπ
  obtain ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hae_cl, hbmsb_cl, hrate_cl⟩ :=
    lpn_openLoop_lse_convergence sys_cl hφ_cl hnoise hliss_cl
  have hx_eq : x = fun t ω ↦ sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t := by
    funext t ω
    exact congrFun
      (sys.closedLoopTrajectory_eq_openLoopTrajectory_toClosedLoop π_ctrl hπ (fun s ↦ w s ω)
        (fun s ↦ η s ω)) t
  have hφ_pt : ∀ t ω, sys.φ (z t ω) =
      sys_cl.φ (sys_cl.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t) := fun t ω ↦
    sys.φ_closedLoopStateAction_eq_toClosedLoop π_ctrl hπ (fun s ↦ w s ω) (fun s ↦ η s ω) t
  have hφ_eq : (fun t ω ↦ sys.φ (z t ω)) =
      fun t ω ↦ sys_cl.φ (sys_cl.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω) t) := by
    funext t ω
    exact hφ_pt t ω
  have hae_φ : ∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (z t ω)‖ ≤ φ_max :=
    hae_cl.mono fun ω hω t ↦ by rw [hφ_pt]; exact hω t
  have hbmsb : ProbabilityTheory.IsBlockMartingaleSmallBall
      (fun t ω ↦ sys.φ (z t ω)) (sysFiltration x w η) μ 1
      ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ := by
    rw [hφ_eq, hx_eq]
    exact hbmsb_cl
  have hrate : ∀ (δ : ℝ) (T : ℕ), 0 < δ → δ < 1 / 3 →
      (10 / p_φ ^ 2) * (Real.log (1 / δ) +
        2 * (nφ : ℝ) * Real.log (10 * φ_max / (p_φ * s_φ))) ≤ (T : ℝ) →
      ∀ Θ_hat : Ω → Matrix (Fin nx) (Fin nφ) ℝ,
        (∀ ω, IsLPNLeastSquaresEstimator sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T
          (Θ_hat ω)) →
        1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm (Θ_hat ω - sys.Θ_star) ≤
          (90 * κ_w / p_φ) * Real.sqrt (((nx : ℝ) + Real.log (1 / δ) +
            (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))) /
              ((T : ℝ) * s_φ ^ 2))} := by
    intro δ T hδ0 hδ3 hT Θ_hat hlse
    have hlse' : ∀ ω, IsLPNLeastSquaresEstimator sys_cl.φ
        (sys_cl.openLoopStateAction (fun s ↦ w s ω) (fun s ↦ η s ω))
        (sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω)) T (Θ_hat ω) := fun ω ↦
      (sys.isLPNLeastSquaresEstimator_closedLoop_iff_toClosedLoop π_ctrl hπ
        (fun s ↦ w s ω) (fun s ↦ η s ω) T (Θ_hat ω)).mp (hlse ω)
    have hΘ : sys_cl.Θ_star = sys.Θ_star := sys.toClosedLoop_Θ_star π_ctrl hπ
    have hres := hrate_cl δ T hδ0 hδ3 hT Θ_hat hlse'
    rwa [hΘ] at hres
  refine ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hae_φ, hbmsb, hrate, ?_⟩
  intro δ hδ0 hδ3
  let num : ℝ := (nx : ℝ) + Real.log (1 / δ) +
    (nφ : ℝ) * Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2))
  have hnum_nn : 0 ≤ num := by
    have hlogδ : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    rcases Nat.eq_zero_or_pos nφ with rfl | hnφ
    · dsimp only [num]
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact add_nonneg (Nat.cast_nonneg nx) hlogδ
    · have hs_le : s_φ ≤ φ_max := bmsb_scale_le_norm_bound hnφ hbmsb hs_φ
        (hae_φ.mono fun ω hω ↦ hω 1)
      have hs2_le : s_φ ^ 2 ≤ φ_max ^ 2 := pow_le_pow_left₀ hs_φ.le hs_le 2
      have hgt1 : 1 ≤ 10 * φ_max ^ 2 / (p_φ * s_φ ^ 2) := by
        rw [le_div_iff₀ (mul_pos hp0 (sq_pos_of_pos hs_φ))]
        nlinarith [sq_pos_of_pos hs_φ]
      have hlog_nn : 0 ≤ Real.log (10 * φ_max ^ 2 / (p_φ * s_φ ^ 2)) := Real.log_nonneg hgt1
      dsimp only [num]; positivity
  let C_raw : ℝ := (90 * κ_w / (p_φ * s_φ)) * Real.sqrt num
  have hCraw_nn : 0 ≤ C_raw := by
    have hκ := hnoise.κ_w_nonneg
    dsimp only [C_raw]; positivity
  let C : ℝ := C_raw + 1
  let T_min : ℝ := (10 / p_φ ^ 2) * (Real.log (1 / δ) +
    2 * (nφ : ℝ) * Real.log (10 * φ_max / (p_φ * s_φ)))
  let T₀ : ℕ := Nat.ceil T_min + 1
  refine ⟨C, T₀, by dsimp only [C]; linarith, Nat.succ_pos _, fun T hT0 Θ_hat hlse ↦ ?_⟩
  have hT_ge : T_min ≤ (T : ℝ) := by
    have h1 : (Nat.ceil T_min : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ _) hT0)
    exact (Nat.le_ceil T_min).trans h1
  have hT_pos : (0 : ℝ) < T := by
    have : 0 < T := lt_of_lt_of_le (Nat.succ_pos _) hT0
    exact Nat.cast_pos.mpr this
  refine (hrate δ T hδ0 hδ3 hT_ge Θ_hat hlse).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hsqrt_eq : (90 * κ_w / p_φ) * Real.sqrt (num / ((T : ℝ) * s_φ ^ 2)) =
      C_raw / Real.sqrt (T : ℝ) := by
    have hdiv : num / ((T : ℝ) * s_φ ^ 2) = (num / s_φ ^ 2) / (T : ℝ) := by ring
    rw [hdiv, Real.sqrt_div (div_nonneg hnum_nn (sq_nonneg s_φ)),
      Real.sqrt_div hnum_nn, Real.sqrt_sq hs_φ.le]
    dsimp only [C_raw]; ring
  refine hω.trans ?_
  change (90 * κ_w / p_φ) * Real.sqrt (num / ((T : ℝ) * s_φ ^ 2)) ≤ C / Real.sqrt (T : ℝ)
  rw [hsqrt_eq]
  exact div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _)

/-- Concrete instantiation of Corollary 1 on the explicit Moore–Penrose minimum-norm
least-squares estimator `lpnMinNormLSE`. -/
theorem lpnMinNormLSE_closedLoop_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (π_ctrl : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (hφ : HasRealAnalyticFeatures sys.φ)
    (hnoise : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (hπ : IsStabilizingAnalyticPolicy sys π_ctrl η_max w_max) :
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin nx) :=
      fun t ω ↦ sys.closedLoopTrajectory π_ctrl (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let z : ℕ → Ω → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) :=
      fun t ω ↦ sys.closedLoopStateAction π_ctrl (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∀ δ : ℝ, 0 < δ → δ < 1 / 3 →
      ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ 0 < T₀ ∧
        ∀ T : ℕ, T₀ ≤ T →
          1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm
            (lpnMinNormLSE sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T - sys.Θ_star) ≤
              C / Real.sqrt (T : ℝ)} := by
  intro x z δ hδ0 hδ3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrate⟩ :=
    lpn_closedLoop_bmsb_and_lse_convergence sys π_ctrl hφ hnoise hπ
  obtain ⟨C, T₀, hC, hT₀, hbound⟩ := hrate δ hδ0 hδ3
  exact ⟨C, T₀, hC, hT₀, fun T hT ↦
    hbound T hT _ fun ω ↦ isLPNLeastSquaresEstimator_lpnMinNormLSE _ _ _ _⟩

end ClosedLoopLSERate

/-! ### 5. Joint Non-Vacuity on the Controlled Pendulum System -/

section PendulumNonVacuity

/-- **Non-vacuous realization of Corollary 1 on the discrete-time pendulum**: under the
real-analytic stabilizing PD policy `pendulumPDPolicy` and i.i.d. $\mathrm{Uniform}([-1, 1])$
process and exploration noises, the closed-loop pendulum feature process satisfies
$(1, s_\phi^2 I_4, p_\phi)$-BMSB with uniform feature bound $\phi_{\max} > 0$, and the
explicit Moore–Penrose least-squares estimator `lpnMinNormLSE` converges in spectral norm at rate
$O(1/\sqrt{T})$ with high probability. -/
theorem pendulum_closedLoop_lse_convergence :
    let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
    let μ := uniformNoiseMeasure 2 1
    let w := uniformProcessNoise 2 1
    let η := uniformExplorationNoise 2 1
    let x : ℕ → UniformNoiseSampleSpace 2 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ sys.closedLoopTrajectory pendulumPDPolicy (fun s ↦ w s ω) (fun s ↦ η s ω) t
    let z : ℕ → UniformNoiseSampleSpace 2 1 →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ sys.closedLoopStateAction pendulumPDPolicy (fun s ↦ w s ω) (fun s ↦ η s ω) t
    ∃ (s_φ p_φ φ_max : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧ 0 < φ_max ∧
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ‖sys.φ (z t ω)‖ ≤ φ_max) ∧
      ProbabilityTheory.IsBlockMartingaleSmallBall
        (fun t ω ↦ sys.φ (z t ω)) (sysFiltration x w η) μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) p_φ ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 3 →
        ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧ 0 < T₀ ∧
          ∀ T : ℕ, T₀ ≤ T →
            1 - 3 * δ ≤ μ.real {ω | Matrix.spectralNorm
              (lpnMinNormLSE sys.φ (fun s ↦ z s ω) (fun s ↦ x s ω) T - sys.Θ_star) ≤
                C / Real.sqrt (T : ℝ)} := by
  intro sys μ w η x z
  have hφ : HasRealAnalyticFeatures sys.φ := by
    simpa only [sys, pendulumLPNSystem_φ] using hasRealAnalyticFeatures_pendulumFeatures
  have hπ : IsStabilizingAnalyticPolicy sys pendulumPDPolicy 1 1 :=
    isStabilizingAnalyticPolicy_pendulumPDPolicy 1 1
  have hnoise : SatisfiesNoiseAssumptions μ w η (1 / 2) (1 / 2) (Real.sqrt 2) 1 1 1 := by
    simpa [μ, w, η] using satisfiesNoiseAssumptions_uniformNoise 2 1
  obtain ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hae_φ, hbmsb, _, hrate⟩ :=
    lpn_closedLoop_bmsb_and_lse_convergence sys pendulumPDPolicy hφ hnoise hπ
  refine ⟨s_φ, p_φ, φ_max, hs_φ, hp0, hp1, hφ_pos, hae_φ, hbmsb, fun δ hδ0 hδ3 ↦ ?_⟩
  obtain ⟨C, T₀, hC, hT₀, hbound⟩ := hrate δ hδ0 hδ3
  exact ⟨C, T₀, hC, hT₀, fun T hT ↦
    hbound T hT _ fun ω ↦ isLPNLeastSquaresEstimator_lpnMinNormLSE _ _ _ _⟩

end PendulumNonVacuity

end Papers.arxiv_2608_29908
