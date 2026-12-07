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
public import Papers.arxiv_2312_13257.Invariance
public import Papers.arxiv_2312_13257.OutOfSampleConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistencySub
public import Papers.arxiv_2312_13257.SmoothedConvergenceSub
public import Papers.arxiv_2312_13257.TraceLowerBound

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz

/-!
# Scaled Risk Control, Trace Reciprocal Bounds, and Gaussian Operator-Norm Tails

Establishes the building blocks for Section 3 and Appendix B:
1. `scaledLoss_alpha_sq_le` and `prop_scaled_control` (`\label{prop:scaled_control}`,
   `main.tex:756-764, 1898-1941`): well-posedness of the scaled-loss nonlinear system
   `IsMEstimatorSystemSol (scaledLoss ρ lam) F_eps γ`, convergence `R(lam) →^p α²(lam)` and
   `R̂(lam) →^p α²(lam)`, and uniform quadratic control `α²(lam) ≤ C * (lam ^ 2 + 1)`.
2. `curvatureLowerBound_scaledLoss` and `lm_tr_lambda_bound` (`\label{lm:tr_lambda_bound}`,
   `main.tex:1949-1981`): universal bound `|tr[V_lam]| ≤ n` and high-probability reciprocal
   bound `tr[V_lam] ≠ 0 ∧ n ^ 2 / tr[V_lam] ^ 2 ≤ C_tr * (1 + lam⁻¹ ^ 2)`.
3. `opNorm_stdGaussianMatrix_tail`, `opNorm_whitenDesign_tail`, and high-probability event
   intersection utilities: `ℙ(‖G‖_op ≤ 3 * √n) → 1` via Gaussian Poincaré concentration and
   Gaussian comparison.

## Main declarations

- `Papers.arxiv_2312_13257.scaledLoss_alpha_sq_le`
- `Papers.arxiv_2312_13257.prop_scaled_control`
- `Papers.arxiv_2312_13257.curvatureLowerBound_scaledLoss`
- `Papers.arxiv_2312_13257.lm_tr_lambda_bound`
- `Papers.arxiv_2312_13257.opNorm_stdGaussianMatrix_tail`
- `Papers.arxiv_2312_13257.opNorm_whitenDesign_tail`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 756–764, 1898–1981.

## Formalization notes

- Per `main.tex:514-515, 994`, whitening requires `(Sigma n).PosDef` (see `ErrataWitness.lean` and
  `README.md`).
- In `main.tex:1960-1961`, `ψ_λ(x)^2 / ‖ψ_λ‖_∞^2 + ψ_λ'(x)` prints `‖ψ‖_∞` without the square
  and `η^2` in place of `η`; the formalization preserves the exact squared norm `‖ψ‖_∞^2` and `η`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Scaled Risk Control (`prop:scaled_control`) -/

section ScaledControl

/-- Uniform quadratic bound `α²(λ) ≤ C (λ² + 1)` and unique solvability for the `λ`-scaled
nonlinear system (`main.tex:756-764, 1901-1940`). -/
theorem scaledLoss_alpha_sq_le
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ) :
    ∃ C > (0 : ℝ), ∀ {lam : ℝ}, 0 < lam →
      (∃! sol : ℝ × ℝ, IsMEstimatorSystemSol (scaledLoss ρ lam) F_eps γ sol.1 sol.2) ∧
        (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 ≤ C * (lam ^ 2 + 1) := by
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  obtain ⟨C, hC0, hC⟩ := scaledLoss_existsUnique_and_sq_le hγ0 hγ1 hρ.convex
    hρ.differentiable hρ.strictMinZero hρ.abs_deriv_le F_eps hnoise.toReal_singleton_zero
  refine ⟨C, hC0, fun {lam} hlam ↦ ?_⟩
  obtain ⟨huniq, hbd⟩ := hC hlam
  exact ⟨huniq, hbd (systemAlpha (scaledLoss ρ lam) F_eps γ,
    systemKappa (scaledLoss ρ lam) F_eps γ) (isMEstimatorSystemSol_systemSol huniq.exists)⟩

/-- **Proposition 2 (`\label{prop:scaled_control}`, `main.tex:756-764, 1898-1941`)**: under
`AsLoss ρ`, `AsNoise F_eps F F_tilde φ`, `(Sigma n).PosDef`, and `p n / n → γ ∈ (0, 1)`, the
scaled system admits a unique solution `(α(λ), κ(λ))` for every `λ > 0`, and there exists a
constant `C > 0` independent of `λ` such that `α(λ)^2 ≤ C * (λ^2 + 1)`, `R(λ) →^p α(λ)^2`, and
`R̂(λ) →^p α(λ)^2`. -/
theorem prop_scaled_control
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let R := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      outOfSampleRisk (Sigma n) (βStar n) (βHat lam n (q.1, linearModelY q.1 (βStar n) q.2))
    let Rhat := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      estOutOfSampleRisk (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
    ∃ C > (0 : ℝ), ∀ {lam : ℝ}, 0 < lam →
      (∃! sol : ℝ × ℝ, IsMEstimatorSystemSol (scaledLoss ρ lam) F_eps γ sol.1 sol.2) ∧
        (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 ≤ C * (lam ^ 2 + 1) ∧
        TendstoInProbability P (R lam) (fun _ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2) ∧
        TendstoInProbability P (Rhat lam)
          (fun _ ↦ (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2) := by
  intro P R Rhat
  obtain ⟨C, hC0, hC⟩ := scaledLoss_alpha_sq_le hγ0 hγ1 hρ hnoise
  refine ⟨C, hC0, fun {lam} hlam ↦ ?_⟩
  obtain ⟨huniq, hbd⟩ := hC hlam
  obtain ⟨_, hR, hRhat⟩ := th_ofs_limits hγ0 hγ1 hp hSigma βStar (hρ.scaledLoss hlam)
    hnoise (hmeas hlam) (hopt hlam)
  exact ⟨huniq, hbd, hR, hRhat⟩

end ScaledControl

/-! ### 2. Scaled Curvature Bound and Uniform Trace Reciprocal Bound (`lm:tr_lambda_bound`) -/

section TraceLambdaBound

/-- Scaling preserves the curvature-plus-score lower bound `η` identically for every `λ > 0`. -/
theorem curvatureLowerBound_scaledLoss {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {η : ℝ}
    (hcurv : ∀ᵐ x : ℝ ∂volume, η ≤ (deriv ρ x) ^ 2 / (psiSupNorm ρ) ^ 2 + deriv (deriv ρ) x)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ x : ℝ ∂volume,
      η ≤ (deriv (scaledLoss ρ lam) x) ^ 2 / (psiSupNorm (scaledLoss ρ lam)) ^ 2 +
        deriv (deriv (scaledLoss ρ lam)) x := by
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  have hLip : LipschitzWith ⟨psiSupNorm ρ, hM_pos.le⟩ ρ :=
    lipschitzWith_of_nnNorm_deriv_le hρ.differentiable fun x ↦ hρ.abs_deriv_le x
  obtain ⟨_, _, _, _, _, hscale⟩ :=
    scaledLoss_regularity_and_coercivity hM_pos hρ.convex hρ.differentiable hρ.strictMinZero hLip
  obtain ⟨_, _, hderiv_l, _, _, _⟩ := hscale hlam
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ x / lam) volume volume :=
    ⟨(measurable_id.div_const lam).aemeasurable, by
      rw [show (fun x : ℝ ↦ x / lam) = (· * lam⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _,
        Real.map_volume_mul_right (inv_ne_zero hlam.ne'), inv_inv]
      exact Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _⟩
  filter_upwards [hqmp.ae (hρ.lipschitzOne.ae_differentiableAt.and hcurv)] with x ⟨hd, hcx⟩
  have hhd : HasDerivAt (deriv (scaledLoss ρ lam)) (deriv (deriv ρ) (x / lam)) x := by
    rw [show deriv (scaledLoss ρ lam) = fun t ↦ lam * deriv ρ (t / lam) from funext hderiv_l]
    have h2 := (hd.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).div_const lam)).const_mul lam
    simp only [Function.comp_def] at h2
    exact (show lam * (deriv (deriv ρ) (x / lam) * lam⁻¹) = deriv (deriv ρ) (x / lam) by
      field_simp [hlam.ne']) ▸ h2
  rw [hderiv_l x, psiSupNorm_scaledLoss hρ.bddDeriv hlam, hhd.deriv]
  exact (show (lam * deriv ρ (x / lam)) ^ 2 / (lam * psiSupNorm ρ) ^ 2 =
    (deriv ρ (x / lam)) ^ 2 / (psiSupNorm ρ) ^ 2 by field_simp [hlam.ne']) ▸ hcx

/-- **Uniform trace bound and high-probability reciprocal bound (`\label{lm:tr_lambda_bound}`,
`main.tex:1949-1981`)**: for every `λ > 0`, `|tr[V_λ]| ≤ n` deterministically, and there is a
constant `C_tr > 0` independent of `λ` such that
`ℙ(tr[V_λ] ≠ 0 ∧ n² / tr[V_λ]² ≤ C_tr (1 + λ⁻²)) → 1`. -/
theorem lm_tr_lambda_bound
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (βStar : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {βHat : ℝ → ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ {lam : ℝ}, 0 < lam → ∀ n : ℕ, Measurable (βHat lam n))
    (hopt : ∀ {lam : ℝ}, 0 < lam →
      ∀ n X y, IsMinOn (mEstimatorObj (scaledLoss ρ lam) X y) Set.univ (βHat lam n (X, y))) :
    let P := fun n ↦ linearModelDataLaw (Sigma n) F_eps n
    let trV := fun (lam : ℝ) (n : ℕ)
        (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      mEstimatorVTrace (scaledLoss ρ lam) (βHat lam n) q.1 (linearModelY q.1 (βStar n) q.2)
    (∀ {lam : ℝ}, 0 < lam → ∀ n X y,
      |mEstimatorVTrace (scaledLoss ρ lam) (βHat lam n) X y| ≤ (n : ℝ)) ∧
    ∃ C_tr > (0 : ℝ), ∀ {lam : ℝ}, 0 < lam →
      Tendsto (fun n : ℕ ↦
        (P n).real {q | trV lam n q ≠ 0 ∧ (n : ℝ) ^ 2 / (trV lam n q) ^ 2 ≤
          C_tr * (1 + lam⁻¹ ^ 2)}) atTop (𝓝 1) := by
  intro P trV
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  refine ⟨fun {lam} hlam n X y ↦ ?_, ?_⟩
  · rw [mEstimatorVTrace_def, show (fun y' ↦ mEstimatorResidScore (scaledLoss ρ lam)
        (βHat lam n) X y') = fun ε' ↦ vecMap (deriv (scaledLoss ρ lam))
          (ε' - X.toEuclideanLin (βHat lam n (X, ε'))) from
      funext fun _ ↦ mEstimatorResidScore_def _ _ _ _]
    exact abs_unregJacobianTrace_le (hρ.scaledLoss hlam) (hopt hlam n) X y
  obtain ⟨η, hη0, hcurv⟩ := hρ.curvatureLowerBound
  obtain ⟨C_α, hCα_pos, hCα⟩ := scaledLoss_alpha_sq_le hγ0 hγ1 hρ hnoise
  have hc_pos : 0 < lbTraceConst γ := lbTraceConst_pos hγ0 hγ1
  have hM_pos : 0 < psiSupNorm ρ := hρ.psiSupNorm_pos
  let B₀ : ℝ := lbTraceConst γ * min (η ^ 2) ((psiSupNorm ρ) ^ 2 * η / C_α)
  have hB₀_pos : 0 < B₀ := mul_pos hc_pos (lt_min (sq_pos_of_pos hη0) (by positivity))
  refine ⟨B₀⁻¹, inv_pos.mpr hB₀_pos, fun {lam} hlam ↦ ?_⟩
  obtain ⟨huniq, hα_sq_le⟩ := hCα hlam
  have hsol := isMEstimatorSystemSol_systemSol huniq.exists
  have hα_pos : 0 < systemAlpha (scaledLoss ρ lam) F_eps γ :=
    (isMEstimatorSystemSol_iff.mp hsol).1
  let hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n)) :=
    fun n ↦ unwhitenMEstimator (βStar n) (Sigma n) (βHat lam n)
  have hmeas_w : ∀ n : ℕ, Measurable (hHat n) := fun n ↦
    measurable_unwhitenMEstimator (βStar n) (Sigma n) (hmeas hlam n)
  have hopt_w : ∀ n q, IsMinOn (mEstimatorObj (scaledLoss ρ lam) q.1 q.2) Set.univ (hHat n q) :=
    fun n q ↦ isMinOn_unwhitenMEstimator (hSigma n) (βStar n) (hopt hlam n) q.1 q.2
  have hcurv_l := curvatureLowerBound_scaledLoss hρ hcurv hlam
  obtain ⟨_, hlb_w⟩ := lm_lb_trace hγ0 hγ1 hp (hρ.scaledLoss hlam) hη0 hcurv_l hnoise
    hmeas_w hopt_w
  let B_lam : ℝ := lbTraceConst γ * min (η ^ 2)
    ((psiSupNorm (scaledLoss ρ lam)) ^ 2 * η /
      (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2)
  let b_low : ℝ := B₀ * (lam ^ 2 / (1 + lam ^ 2))
  have hlam_ratio_pos : 0 < lam ^ 2 / (1 + lam ^ 2) := by positivity
  have hlam_ratio_le_one : lam ^ 2 / (1 + lam ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hb_pos : 0 < b_low := mul_pos hB₀_pos hlam_ratio_pos
  have hb_inv : b_low⁻¹ = B₀⁻¹ * (1 + lam⁻¹ ^ 2) := by
    dsimp only [b_low]
    rw [mul_inv, inv_div]
    have hid : (1 + lam ^ 2) / lam ^ 2 = 1 + lam⁻¹ ^ 2 := by
      field_simp [hlam.ne']
      ring
    rw [hid]
  have hb_le_Blam : b_low ≤ B_lam := by
    dsimp only [b_low, B₀, B_lam]
    rw [mul_assoc, mul_le_mul_iff_right₀ hc_pos, min_mul_of_nonneg _ _ hlam_ratio_pos.le]
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (mul_le_of_le_one_right (sq_nonneg η) hlam_ratio_le_one)
    · have hfrac : (psiSupNorm ρ) ^ 2 * η / C_α * (lam ^ 2 / (1 + lam ^ 2)) ≤
          (psiSupNorm (scaledLoss ρ lam)) ^ 2 * η /
            (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 := by
        rw [psiSupNorm_scaledLoss hρ.bddDeriv hlam]
        have hden : 0 < (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 := sq_pos_of_pos hα_pos
        have hden_le : (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 ≤ C_α * (1 + lam ^ 2) := by
          linarith [hα_sq_le]
        calc (psiSupNorm ρ) ^ 2 * η / C_α * (lam ^ 2 / (1 + lam ^ 2))
            = ((lam * psiSupNorm ρ) ^ 2 * η) / (C_α * (1 + lam ^ 2)) := by
              field_simp [hCα_pos.ne', (show 1 + lam ^ 2 ≠ 0 by positivity)]
          _ ≤ ((lam * psiSupNorm ρ) ^ 2 * η) / (systemAlpha (scaledLoss ρ lam) F_eps γ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) hden hden_le
      exact (min_le_right _ _).trans hfrac
  let P_w := fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (iidNoiseMeasure F_eps n)
  let trV_w := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
    jacobianTrace (fun ε' ↦ vecMap (deriv (scaledLoss ρ lam))
      (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
  have hm_trV_w : ∀ n : ℕ, Measurable (trV_w n) := fun n ↦
    measurable_unregJacobianTrace (hρ.scaledLoss hlam) (hmeas_w n) fun G ε' ↦ hopt_w n (G, ε')
  have htrV_eq : ∀ n q, trV lam n q = trV_w n (whitenDesign (Sigma n) q.1, q.2) := fun n q ↦
    mEstimatorVTrace_eq_jacobianTrace_unwhiten (scaledLoss ρ lam) (hSigma n) (βStar n)
      (βHat lam n) q.1 q.2
  let S_w : ∀ n : ℕ, Set (Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) := fun n ↦
    {q | trV_w n q ≠ 0 ∧ (n : ℝ) ^ 2 / (trV_w n q) ^ 2 ≤ B₀⁻¹ * (1 + lam⁻¹ ^ 2)}
  have hS_sub : ∀ n ≥ 1,
      {q | B_lam ≤ (trV_w n q) ^ 2 / (n : ℝ) ^ 2} ⊆ S_w n := fun n hn q hq ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlow : b_low ≤ (trV_w n q) ^ 2 / (n : ℝ) ^ 2 := hb_le_Blam.trans hq
    have hpos_div : 0 < (trV_w n q) ^ 2 / (n : ℝ) ^ 2 := hb_pos.trans_le hlow
    have hne : trV_w n q ≠ 0 := by
      intro hz
      rw [hz, zero_pow two_ne_zero, zero_div] at hpos_div
      exact lt_irrefl _ hpos_div
    refine ⟨hne, ?_⟩
    have hinv_le : ((trV_w n q) ^ 2 / (n : ℝ) ^ 2)⁻¹ ≤ b_low⁻¹ :=
      inv_anti₀ hb_pos hlow
    rwa [inv_div, hb_inv] at hinv_le
  have hSw_tend : Tendsto (fun n : ℕ ↦ (P_w n).real (S_w n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_w tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact measureReal_mono (hS_sub n hn) (measure_ne_top _ _)
  refine hSw_tend.congr' (Eventually.of_forall fun n ↦ ?_)
  have hS_ne : MeasurableSet {q | trV_w n q ≠ 0} := by
    have heq : {q | trV_w n q ≠ 0} = {q | trV_w n q < 0} ∪ {q | 0 < trV_w n q} := by
      ext q; exact ne_iff_lt_or_gt
    rw [heq]
    exact (measurableSet_lt (hm_trV_w n) measurable_const).union
      (measurableSet_lt measurable_const (hm_trV_w n))
  have hS_meas : MeasurableSet (S_w n) :=
    hS_ne.inter
      (measurableSet_le (measurable_const.div ((hm_trV_w n).pow_const 2)) measurable_const)
  have hpre : (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (whitenDesign (Sigma n) q.1, q.2)) ⁻¹' (S_w n) =
      {q | trV lam n q ≠ 0 ∧ (n : ℝ) ^ 2 / (trV lam n q) ^ 2 ≤ B₀⁻¹ * (1 + lam⁻¹ ^ 2)} := by
    ext q
    simp only [mem_preimage, S_w, mem_ofPred_eq, htrV_eq n q]
  dsimp only
  rw [Measure.real, Measure.real, ← hpre,
    (measurePreserving_whitenPair (hSigma n) F_eps).measure_preimage hS_meas.nullMeasurableSet]

end TraceLambdaBound

/-! ### 3. Gaussian Operator-Norm Tails and Event Intersections -/

section OperatorNormTails

/-- Every coordinate-wise high-probability sequence `(A n, B n)` satisfies `ℙ(A n ∩ B n) → 1`. -/
theorem tendsto_measureReal_inter_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A B : ∀ n, Set (Ω n)} (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real (A n ∩ B n)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n ↦ (P n).real (A n) + (P n).real (B n) - 1) atTop (𝓝 1) := by
    simpa only [add_sub_cancel_right] using (hA.add hB).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have hcomp : (P n).real (A n ∩ B n) = 1 - (P n).real ((A n ∩ B n)ᶜ) := by
    have h := measureReal_compl ((hAm n).inter (hBm n)) (μ := P n)
    rw [probReal_univ] at h
    linarith
  have hunion : (P n).real ((A n ∩ B n)ᶜ) ≤ (P n).real (A n)ᶜ + (P n).real (B n)ᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  have hAc : (P n).real (A n)ᶜ = 1 - (P n).real (A n) := by
    rw [measureReal_compl (hAm n), probReal_univ]
  have hBc : (P n).real (B n)ᶜ = 1 - (P n).real (B n) := by
    rw [measureReal_compl (hBm n), probReal_univ]
  linarith

/-- Measurability of the operator-norm map `G ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem measurable_toEuclideanCLM_opNorm (n k : ℕ) :
    Measurable (fun G : Matrix (Fin n) (Fin k) ℝ ↦
      ‖G.toEuclideanLin.toContinuousLinearMap‖) := by
  let L : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun G ↦ G.toEuclideanLin.toContinuousLinearMap
      map_add' := fun G H ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun r G ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  exact (L.continuous_of_finiteDimensional.norm).measurable

private lemma lipschitzWith_opNorm_euclidean (n k : ℕ) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n × Fin k) ↦
      ‖(Matrix.of fun i j ↦ v (i, j)).toEuclideanLin.toContinuousLinearMap‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  let A : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ u (i, j)
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ v (i, j)
  have hsub_lin : (A - B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap - B.toEuclideanLin.toContinuousLinearMap := by
    ext x i; simp [Matrix.toLpLin_apply]
  have hrev : |‖A.toEuclideanLin.toContinuousLinearMap‖ -
      ‖B.toEuclideanLin.toContinuousLinearMap‖| ≤
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hsub_lin]
    exact abs_norm_sub_norm_le _ _
  open scoped Matrix.Norms.Frobenius in
  have hop_frob : ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ ≤ ‖A - B‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (frobenius_opNorm_le_toEuclideanLin (A - B))
  open scoped Matrix.Norms.Frobenius in
  have hfrob_eq : ‖A - B‖ = ‖u - v‖ := by
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
    · rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [A, B, Real.norm_eq_abs, sq_abs]
    · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.frobenius_norm_def,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      simp [A, B, Real.norm_eq_abs, sq_abs]
  exact hrev.trans (hop_frob.trans_eq hfrob_eq)

/-- **Standard Gaussian matrix operator-norm tail bound**: under `p n / n → γ < 1`,
`ℙ(‖G‖_op ≤ 3 * √n) → 1` under `stdGaussianMatrix n (p n)`. -/
theorem opNorm_stdGaussianMatrix_tail
    {γ : ℝ} (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).real
      {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)}) atTop (𝓝 1) := by
  have hle_n : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) := by
    have hp1 : ∀ᶠ n : ℕ in atTop, (p n : ℝ) / (n : ℝ) ≤ 1 :=
      hp.eventually (Iic_mem_nhds hγ1)
    filter_upwards [hp1, eventually_ge_atTop 1] with n hdiv hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_le_one hn_pos).mp hdiv
  have htail0 : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).real
      {G | 3 * Real.sqrt (n : ℝ) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖})
      atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hle_n, eventually_ge_atTop 1] with n hpn hn
    let f : EuclideanSpace ℝ (Fin n × Fin (p n)) → ℝ := fun v ↦
      ‖(Matrix.of fun i j ↦ v (i, j)).toEuclideanLin.toContinuousLinearMap‖
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin (p n)))
    have hP : μ.PoincareInequality (1 : ℝ≥0) :=
      TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin n × Fin (p n)))
    have hf : LipschitzWith (1 : ℝ≥0) f := lipschitzWith_opNorm_euclidean n (p n)
    have hf_mem : MemLp f 2 μ := by
      have hid2 : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
      refine ((memLp_const |f 0|).add hid2.norm).mono'
        hf.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      have hdist : |f v - f 0| ≤ ‖v‖ := by
        simpa [Real.dist_eq, dist_zero_right] using hf.dist_le_mul v 0
      rw [Real.norm_eq_abs]
      change |f v| ≤ |f 0| + ‖v‖
      linarith [(abs_sub_abs_le_abs_sub (f v) (f 0)).trans hdist]
    have hint_f : Integrable f μ := hf_mem.integrable one_le_two
    have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix n (p n)
    have hint_eq : ∫ v, f v ∂μ =
        ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
          ∂(TauCeti.Probability.stdGaussianMatrix n (p n)) := by
      have hcomp : ∫ v, f v ∂μ =
          ∫ G, f (WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2)
            ∂(TauCeti.Probability.stdGaussianMatrix n (p n)) := by
        calc ∫ v, f v ∂μ
            = ∫ v, f v ∂(Measure.map (fun G : Matrix (Fin n) (Fin (p n)) ℝ ↦
                WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2)
                (TauCeti.Probability.stdGaussianMatrix n (p n))) := by
              congr 1; exact hmp.map_eq.symm
          _ = ∫ G, f (WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2)
                ∂(TauCeti.Probability.stdGaussianMatrix n (p n)) :=
              integral_map hmp.measurable.aemeasurable
                hf.continuous.measurable.aestronglyMeasurable
      rw [hcomp]
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      change ‖(Matrix.of fun i j ↦ G i j).toEuclideanLin.toContinuousLinearMap‖ =
        ‖G.toEuclideanLin.toContinuousLinearMap‖
      rfl
    have h1_op (m : ℕ) :
        ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]
        simp
    have h1_tr (m : ℕ) : ((1 : Matrix (Fin m) (Fin m) ℝ)ᵀ * 1).trace = (m : ℝ) := by
      simp
    have hcomp_bd := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
      (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)
    have heq_G : ∫ G, ‖((1 : Matrix (Fin n) (Fin n) ℝ) * G *
        (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)).toEuclideanLin.toContinuousLinearMap‖
        ∂(TauCeti.Probability.stdGaussianMatrix n (p n)) =
        ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
          ∂(TauCeti.Probability.stdGaussianMatrix n (p n)) := by
      refine integral_congr_ae (ae_of_all _ fun G ↦ by simp)
    rw [heq_G, h1_tr, h1_tr] at hcomp_bd
    have hint_bd : ∫ v, f v ∂μ ≤ 2 * Real.sqrt (n : ℝ) := by
      rw [hint_eq]
      calc ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
              ∂(TauCeti.Probability.stdGaussianMatrix n (p n))
          ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
                Real.sqrt (p n : ℝ) +
              Real.sqrt (n : ℝ) *
                ‖(1 : Matrix (Fin (p n)) (Fin (p n)) ℝ).toEuclideanLin.toContinuousLinearMap‖ :=
            hcomp_bd
        _ ≤ 1 * Real.sqrt (p n : ℝ) + Real.sqrt (n : ℝ) * 1 := by
            gcongr
            · exact h1_op n
            · exact h1_op (p n)
        _ ≤ Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by
            rw [one_mul, mul_one]
            gcongr
        _ = 2 * Real.sqrt (n : ℝ) := by ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hvar_le : variance f μ ≤ 1 := by
      have hv := hP.variance_le_of_lipschitzWith zero_le_one hf hf_mem
      simpa using hv
    have hcheb : μ.real {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} ≤ 1 / (n : ℝ) := by
      have hcheb_abs := meas_ge_le_variance_div_sq hf_mem (Real.sqrt_pos.mpr hn_pos)
      have hsub_abs : {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} ⊆
          {v | Real.sqrt (n : ℝ) ≤ |f v - μ[f]|} := fun v hv ↦ by
        simp only [mem_ofPred_eq] at hv ⊢
        exact hv.trans (le_abs_self _)
      have hreal_cheb : μ.real {v | Real.sqrt (n : ℝ) ≤ |f v - μ[f]|} ≤
          variance f μ / (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (variance_nonneg f μ) (sq_nonneg _)) hcheb_abs
      refine (measureReal_mono hsub_abs (measure_ne_top _ _)).trans (hreal_cheb.trans ?_)
      rw [Real.sq_sqrt hn_pos.le]
      exact div_le_div_of_nonneg_right hvar_le hn_pos.le
    have hpre_sub : (fun G : Matrix (Fin n) (Fin (p n)) ℝ ↦
          WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2) ⁻¹'
          {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} ⊇
        {G | 3 * Real.sqrt (n : ℝ) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} := by
      intro G hG
      simp only [mem_preimage, mem_ofPred_eq, f] at hG ⊢
      have hG_norm : ‖(Matrix.of fun i j ↦ (WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2)
          (i, j)).toEuclideanLin.toContinuousLinearMap‖ =
          ‖G.toEuclideanLin.toContinuousLinearMap‖ := rfl
      linarith
    have hS_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin n × Fin (p n)) |
        Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} :=
      measurableSet_le measurable_const ((hf.continuous.measurable).sub measurable_const)
    have hprob_le : (TauCeti.Probability.stdGaussianMatrix n (p n)).real
          {G | 3 * Real.sqrt (n : ℝ) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
        μ.real {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} := by
      calc (TauCeti.Probability.stdGaussianMatrix n (p n)).real
              {G | 3 * Real.sqrt (n : ℝ) ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖}
          ≤ (TauCeti.Probability.stdGaussianMatrix n (p n)).real
              ((fun G : Matrix (Fin n) (Fin (p n)) ℝ ↦
                WithLp.toLp 2 fun q : Fin n × Fin (p n) ↦ G q.1 q.2) ⁻¹'
                {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ}) :=
            measureReal_mono (μ := TauCeti.Probability.stdGaussianMatrix n (p n))
              hpre_sub (measure_ne_top _ _)
        _ = μ.real {v | Real.sqrt (n : ℝ) ≤ f v - ∫ w, f w ∂μ} :=
            congrArg ENNReal.toReal (hmp.measure_preimage hS_meas.nullMeasurableSet)
    exact hprob_le.trans hcheb
  have hcompl : ∀ n : ℕ, (TauCeti.Probability.stdGaussianMatrix n (p n)).real
        {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)} =
      1 - (TauCeti.Probability.stdGaussianMatrix n (p n)).real
        {G | 3 * Real.sqrt (n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} := fun n ↦ by
    have hm : MeasurableSet {G : Matrix (Fin n) (Fin (p n)) ℝ |
        ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)} :=
      measurableSet_le (measurable_toEuclideanCLM_opNorm n (p n)) measurable_const
    have heq : {G : Matrix (Fin n) (Fin (p n)) ℝ |
        3 * Real.sqrt (n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖} =
        ({G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)})ᶜ := by
      ext G; simp
    rw [heq, measureReal_compl hm, probReal_univ]; ring
  have hlt0 : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).real
      {G | 3 * Real.sqrt (n : ℝ) < ‖G.toEuclideanLin.toContinuousLinearMap‖}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail0
      (fun _ ↦ measureReal_nonneg) fun n ↦
      measureReal_mono (fun _ h ↦ le_of_lt (show 3 * Real.sqrt (n : ℝ) < _ from h))
        (measure_ne_top _ _)
  simp_rw [hcompl]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlt0

/-- Pullback of `opNorm_stdGaussianMatrix_tail` to the unwhitened design `whitenDesign Sigma X`
under `linearModelDataLaw (Sigma n) F_eps n`. -/
theorem opNorm_whitenDesign_tail
    {γ : ℝ} (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {Sigma : ∀ n : ℕ, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    (hSigma : ∀ n : ℕ, (Sigma n).PosDef)
    (F_eps : Measure ℝ) [IsProbabilityMeasure F_eps] :
    Tendsto (fun n : ℕ ↦ (linearModelDataLaw (Sigma n) F_eps n).real
      {q | ‖(whitenDesign (Sigma n) q.1).toEuclideanLin.toContinuousLinearMap‖ ≤
        3 * Real.sqrt (n : ℝ)}) atTop (𝓝 1) := by
  have htail := opNorm_stdGaussianMatrix_tail hγ1 hp
  refine htail.congr fun n ↦ ?_
  let S : Set (Matrix (Fin n) (Fin (p n)) ℝ) :=
    {G | ‖G.toEuclideanLin.toContinuousLinearMap‖ ≤ 3 * Real.sqrt (n : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_toEuclideanCLM_opNorm n (p n)) measurable_const
  have hmp1 := measurePreserving_whitenDesign (n := n) (hSigma n)
  have hmp2 : MeasurePreserving
      (fun q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1)
      (linearModelDataLaw (Sigma n) F_eps n)
      (TauCeti.Probability.matrixNormalMeasure 0 1 (Sigma n)) := by
    rw [linearModelDataLaw_def]; exact measurePreserving_fst
  have hmp := hmp1.comp hmp2
  have hpre : (whitenDesign (Sigma n) ∘ Prod.fst) ⁻¹' S =
      {q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) |
        ‖(whitenDesign (Sigma n) q.1).toEuclideanLin.toContinuousLinearMap‖ ≤
          3 * Real.sqrt (n : ℝ)} := rfl
  rw [Measure.real, Measure.real, ← hpre, hmp.measure_preimage hS.nullMeasurableSet]

end OperatorNormTails

end Papers.arxiv_2312_13257

end
