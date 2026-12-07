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
public import Papers.arxiv_2312_13257.SmoothedConsistency
public import Papers.arxiv_2312_13257.SmoothedConsistencySub
public import Papers.arxiv_2312_13257.SmoothedConvergenceSub

import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vanishing Smooth Noise Jacobian Consistency (`lemma_vanishing`)

Proves the relaxed noise consistency result for vanishing smooth noise scale `σ n → 0`
satisfying `n ^ (-c / 2) ≤ σ n` eventually:
1. `lemma_vanishing_moment_bound` (`\label{concl_vanishing_noise}`, `main.tex:1628-1644`):
   `𝔼[|tr[V₀] - tr[V_μ]| / n] ≤ 𝔼[min 2 ((‖φ'(z)‖ / √n) √(‖h_μ‖ ‖h₀ - h_μ‖))] +
   2 √B ‖ψ‖_∞ / (σ √n) + 2 / √n`.
2. `lemma_vanishing` (`\label{lemma_vanishing}`, `main.tex:1619-1709`):
   `|trV_0 - trV_μ| / n → 0` in `L¹` and in probability, and
   `(trV_0) ^ 2 - (trV_μ) ^ 2 = o_P(n ^ 2)`.

## Main declarations

- `Papers.arxiv_2312_13257.lemma_vanishing_moment_bound`
- `Papers.arxiv_2312_13257.lemma_vanishing`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1619–1709.

## Formalization notes

- In `main.tex:1636, 1647, 1699`, the square root is omitted on `‖h_μ‖ ‖h - h_μ‖` in the
  min-moment bound derived from `‖ψ_μ - ψ‖^2 ≤ n μ ‖h_μ‖ ‖h - h_μ‖` (`\eqref{UNION_2}`). We state
  and prove the sound repaired factor `Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)`.
- In `main.tex:1641, 1673, 1705`, `‖φ''‖_∞` is erroneously squared (`‖φ''‖_∞^2`) in the
  second-order Stein bound, giving `B` instead of `√B` in the `σ √n` term. We prove the sharp
  repaired factor `Real.sqrt B`.
- In `main.tex:1678-1679`, the proof writes `0 ≤ tr[V] ≤ n` and `0 ≤ tr[V_μ] ≤ n` everywhere;
  pointwise everywhere only `|tr[V]|, |tr[V_μ]| ≤ n` holds (`abs_unregJacobianTrace_le`,
  `abs_ridgeJacobianTrace_le`), giving `|tr[V] - tr[V_μ]| ≤ 2n` everywhere.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

section VanishingNoise

private lemma lemma_vanishing_pointwise_bound {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ σ : ℝ} (hμ : 0 < μ) (hσ_lb : Real.sqrt μ ≤ σ) (φ : ℝ → ℝ)
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hopt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat (G, ε')))
    (q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    let ε := steinJointEps σ q
    let h₀ := hHat (q.1, ε)
    let h_μ := ridgeMEstimator ρ μ q.1 ε
    let trV_0 := jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (hHat (q.1, ε')))) ε
    let trV_μ := jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 ε'))) ε
    let phiDerivNorm := Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2)
    let err := steinJointErr ρ ρ φ σ (fun pr ↦ ridgeMEstimator ρ μ pr.1 pr.2) hHat q
    |trV_0 - trV_μ| / (n : ℝ) ≤
      min 2 ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) +
        |err| / (n : ℝ) := by
  intro ε h₀ h_μ trV_0 trV_μ phiDerivNorm err
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hμ) hσ_lb
  set zScore : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i))
  set ψ_μ := vecMap (deriv ρ) (ε - q.1.toEuclideanLin h_μ)
  set ψ_0 := vecMap (deriv ρ) (ε - q.1.toEuclideanLin h₀)
  have htr1 : |trV_0| ≤ (n : ℝ) := abs_unregJacobianTrace_le hρ hopt _ _
  have htr2 : |trV_μ| ≤ (n : ℝ) := abs_ridgeJacobianTrace_le hρ hμ _ _
  have h2n : |trV_0 - trV_μ| ≤ 2 * (n : ℝ) := (abs_sub _ _).trans (by linarith)
  have htri : |trV_0 - trV_μ| ≤ |σ⁻¹ * ⟪zScore, ψ_μ - ψ_0⟫_ℝ| + |err| := by
    have hsub_eq : trV_μ - trV_0 = σ⁻¹ * ⟪zScore, ψ_μ - ψ_0⟫_ℝ - err := by
      dsimp only [err]
      rw [steinJointErr_def]
      change trV_μ - trV_0 =
        σ⁻¹ * ⟪zScore, ψ_μ - ψ_0⟫_ℝ - (σ⁻¹ * ⟪zScore, ψ_μ - ψ_0⟫_ℝ - (trV_μ - trV_0))
      ring
    rw [abs_sub_comm, hsub_eq]
    exact abs_sub _ _
  have hcs : |σ⁻¹ * ⟪zScore, ψ_μ - ψ_0⟫_ℝ| ≤ σ⁻¹ * phiDerivNorm * ‖ψ_μ - ψ_0‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
    have hz_norm : ‖zScore‖ = phiDerivNorm := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [zScore, Real.norm_eq_abs, sq_abs]
    calc σ⁻¹ * |⟪zScore, ψ_μ - ψ_0⟫_ℝ|
        ≤ σ⁻¹ * (‖zScore‖ * ‖ψ_μ - ψ_0‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.mpr hσ).le
      _ = σ⁻¹ * phiDerivNorm * ‖ψ_μ - ψ_0‖ := by rw [hz_norm, mul_assoc]
  have hψ_bd : ‖ψ_μ - ψ_0‖ ≤
      Real.sqrt (n : ℝ) * Real.sqrt μ * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖) := by
    have hsq := norm_vecMap_ridge_sub_unreg_sq_le hn hμ.le hρ.convex hρ.differentiable
      hρ.lipschitzOne (hopt q.1 ε)
      (isMinOn_ridgeMEstimator hμ hρ.convex hρ.differentiable q.1 ε)
    have hsq' : ‖ψ_μ - ψ_0‖ ^ 2 ≤ ((n : ℝ) * μ) * (‖h_μ‖ * ‖h₀ - h_μ‖) := by
      simpa [ψ_μ, ψ_0, h_μ, h₀, mul_assoc] using hsq
    have hrt := Real.sqrt_le_sqrt hsq'
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hn_pos.le] at hrt
    exact hrt
  have hσ_mul : σ⁻¹ * Real.sqrt μ ≤ 1 := (inv_mul_le_one₀ hσ).mpr hσ_lb
  have hinner_bd : |σ⁻¹ * ⟪zScore, ψ_μ - ψ_0⟫_ℝ| ≤
      (n : ℝ) * ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) := by
    have h1 : σ⁻¹ * phiDerivNorm * ‖ψ_μ - ψ_0‖ ≤
        (σ⁻¹ * Real.sqrt μ) *
          (phiDerivNorm * Real.sqrt (n : ℝ) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) := by
      calc σ⁻¹ * phiDerivNorm * ‖ψ_μ - ψ_0‖
          ≤ σ⁻¹ * phiDerivNorm *
              (Real.sqrt (n : ℝ) * Real.sqrt μ * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) :=
            mul_le_mul_of_nonneg_left hψ_bd (by positivity)
        _ = (σ⁻¹ * Real.sqrt μ) *
              (phiDerivNorm * Real.sqrt (n : ℝ) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) := by ring
    have h2 : (σ⁻¹ * Real.sqrt μ) *
          (phiDerivNorm * Real.sqrt (n : ℝ) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) ≤
        1 * (phiDerivNorm * Real.sqrt (n : ℝ) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) :=
      mul_le_mul_of_nonneg_right hσ_mul (by positivity)
    have h3 : 1 * (phiDerivNorm * Real.sqrt (n : ℝ) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) =
        (n : ℝ) * ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) := by
      have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsqrt_ne]
      rw [mul_assoc phiDerivNorm, Real.sq_sqrt hn_pos.le]
      ring
    exact hcs.trans ((h1.trans h2).trans_eq h3)
  have hmin_le : |trV_0 - trV_μ| ≤
      (n : ℝ) * min 2 ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) +
        |err| := by
    rcases le_total 2 ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖))
        with hle | hle
    · rw [min_eq_left hle]; linarith [h2n, abs_nonneg err]
    · rw [min_eq_right hle]; linarith [htri, hinner_bd]
  rw [div_le_iff₀ hn_pos]
  calc |trV_0 - trV_μ|
      ≤ (n : ℝ) * min 2 ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) +
          |err| := hmin_le
    _ = (min 2 ((phiDerivNorm / Real.sqrt (n : ℝ)) * Real.sqrt (‖h_μ‖ * ‖h₀ - h_μ‖)) +
          |err| / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']

/-- **Moment bound for vanishing smooth noise (`\label{concl_vanishing_noise}`,
`main.tex:1628-1644`)**: under `0 < n`, `0 < μ`, `Real.sqrt μ ≤ σ`, `AsLoss ρ`, `φ` `C²` with
`|φ''| ≤ B`, `[IsProbabilityMeasure (logDensityMeasure φ)]`, and `[IsProbabilityMeasure F_tilde]`,
`𝔼[|tr[V₀] - tr[V_μ]| / n] ≤ 𝔼[min 2 ((‖φ'(z)‖ / √n) √(‖h_μ‖ ‖h₀ - h_μ‖))] +
  2 √B ‖ψ‖_∞ / (σ √n) + 2 / √n`. -/
theorem lemma_vanishing_moment_bound {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {μ σ : ℝ} (hμ : 0 < μ) (hσ_lb : Real.sqrt μ ≤ σ)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
    {hHat : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmeas : Measurable hHat)
    (hopt : ∀ G ε', IsMinOn (mEstimatorObj ρ G ε') Set.univ (hHat (G, ε'))) :
    let Q := (TauCeti.Probability.stdGaussianMatrix n p).prod
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ))
    let ε := fun q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ * q.2.2 i)
    let h₀ := fun q ↦ hHat (q.1, ε q)
    let h_μ := fun q ↦ ridgeMEstimator ρ μ q.1 (ε q)
    let trV_0 := fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (hHat (q.1, ε')))) (ε q)
    let trV_μ := fun q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ μ q.1 ε'))) (ε q)
    let phiDerivNorm := fun q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2)
    ∫ q, |trV_0 q - trV_μ q| / (n : ℝ) ∂Q ≤
      (∫ q, min 2 ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
          Real.sqrt (‖h_μ q‖ * ‖h₀ q - h_μ q‖)) ∂Q) +
        2 * Real.sqrt B * psiSupNorm ρ / (σ * Real.sqrt (n : ℝ)) +
        2 / Real.sqrt (n : ℝ) := by
  intro Q ε h₀ h_μ trV_0 trV_μ phiDerivNorm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hμ) hσ_lb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ psiSupNorm ρ := psiSupNorm_nonneg ρ
  have hQ_eq : Q = steinJointMeasure n p F_tilde φ := (steinJointMeasure_def n p F_tilde φ).symm
  have hε_eq : ε = steinJointEps (n := n) (p := p) σ := funext fun q ↦ (steinJointEps_def σ q).symm
  let hμ_p : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun pr ↦ ridgeMEstimator ρ μ pr.1 pr.2
  have hhμ_p : Measurable hμ_p := measurable_ridgeMEstimator hn hρ hμ
  have hstein := secondOrderStein_resid_diff_joint hn hρ hρ hμ.le le_rfl hσ hφ hB F_tilde
    hhμ_p hmeas
    (fun G ε' ↦ isMinOn_ridgeMEstimator hμ hρ.convex hρ.differentiable G ε')
    (fun G ε' ↦ by
      simpa only [show ridgeMEstimatorObj ρ 0 G ε' = mEstimatorObj ρ G ε' from
        funext (ridgeMEstimatorObj_zero_mu ρ G ε')] using hopt G ε')
  have hstein2 : ∫ q, (steinJointErr ρ ρ φ σ
      (fun pr ↦ ridgeMEstimator ρ μ pr.1 pr.2) hHat q) ^ 2
        ∂(steinJointMeasure n p F_tilde φ) ≤
      (B * (2 * psiSupNorm ρ / σ) ^ 2 + 4) * (n : ℝ) := by
    simpa only [two_mul] using hstein.2
  have hε_meas : Measurable (steinJointEps (n := n) (p := p) σ) := measurable_steinJointEps σ
  have hε_eq_pt : ∀ q, ε q = steinJointEps (n := n) (p := p) σ q :=
    fun q ↦ (steinJointEps_def σ q).symm
  let trV_0_p : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun pr ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - pr.1.toEuclideanLin (hHat (pr.1, ε')))) pr.2
  have htr0_p : Measurable trV_0_p := measurable_unregJacobianTrace hρ hmeas hopt
  have htr0_meas : Measurable trV_0 := by
    have heq : trV_0 = fun q ↦ trV_0_p (q.1, steinJointEps σ q) :=
      funext fun q ↦ by simp only [trV_0, trV_0_p, hε_eq_pt]
    rw [heq]
    exact htr0_p.comp (measurable_fst.prodMk hε_meas)
  let trV_μ_p : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun pr ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - pr.1.toEuclideanLin (ridgeMEstimator ρ μ pr.1 ε'))) pr.2
  have htrμ_p : Measurable trV_μ_p := measurable_ridgeJacobianTrace hρ hμ
  have htrμ_meas : Measurable trV_μ := by
    have heq : trV_μ = fun q ↦ trV_μ_p (q.1, steinJointEps σ q) :=
      funext fun q ↦ by simp only [trV_μ, trV_μ_p, hε_eq_pt]
    rw [heq]
    exact htrμ_p.comp (measurable_fst.prodMk hε_meas)
  have hh0_meas : Measurable h₀ := by
    have heq : h₀ = fun q ↦ hHat (q.1, steinJointEps σ q) :=
      funext fun q ↦ by simp only [h₀, hε_eq_pt]
    rw [heq]
    exact hmeas.comp (measurable_fst.prodMk hε_meas)
  have hhμ_meas : Measurable h_μ := by
    have heq : h_μ = fun q ↦ hμ_p (q.1, steinJointEps σ q) :=
      funext fun q ↦ by simp only [h_μ, hμ_p, hε_eq_pt]
    rw [heq]
    exact hhμ_p.comp (measurable_fst.prodMk hε_meas)
  have hz_meas : Measurable phiDerivNorm :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ.differentiable_deriv_two.continuous.pow 2).measurable.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).sqrt
  have hmin_meas : Measurable (fun q ↦
      min (2 : ℝ) ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
        Real.sqrt (‖h_μ q‖ * ‖h₀ q - h_μ q‖))) :=
    measurable_const.min ((hz_meas.div_const _).mul ((hhμ_meas.norm.mul (hh0_meas.sub
      hhμ_meas).norm).sqrt))
  have hlhs_int : Integrable (fun q ↦ |trV_0 q - trV_μ q| / (n : ℝ)) Q := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp (htr0_meas.sub htrμ_meas)).div_const _).aestronglyMeasurable
      2 (ae_of_all _ fun q ↦ ?_)
    have h1 : |trV_0 q| ≤ (n : ℝ) := abs_unregJacobianTrace_le hρ hopt _ _
    have h2 : |trV_μ q| ≤ (n : ℝ) := abs_ridgeJacobianTrace_le hρ hμ _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hn_pos.le),
      div_le_iff₀ hn_pos]
    exact (abs_sub _ _).trans (by linarith)
  have hmin_int : Integrable (fun q ↦
      min (2 : ℝ) ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
        Real.sqrt (‖h_μ q‖ * ‖h₀ q - h_μ q‖))) Q := by
    refine Integrable.of_bound hmin_meas.aestronglyMeasurable 2 (ae_of_all _ fun q ↦ ?_)
    have hnn : 0 ≤ (phiDerivNorm q / Real.sqrt (n : ℝ)) *
        Real.sqrt (‖h_μ q‖ * ‖h₀ q - h_μ q‖) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) hnn)]
    exact min_le_left _ _
  let err := steinJointErr ρ ρ φ σ (fun pr ↦ ridgeMEstimator ρ μ pr.1 pr.2) hHat
  have herr_meas := measurable_steinJointErr hρ hρ hφ σ hμ.le le_rfl hhμ_p hmeas
    (fun G ε' ↦ isMinOn_ridgeMEstimator hμ hρ.convex hρ.differentiable G ε')
    (fun G ε' ↦ by
      simpa only [show ridgeMEstimatorObj ρ 0 G ε' = mEstimatorObj ρ G ε' from
        funext (ridgeMEstimatorObj_zero_mu ρ G ε')] using hopt G ε')
  have : IsProbabilityMeasure Q := by
    rw [hQ_eq]; exact isProbabilityMeasure_steinJoint n p F_tilde φ
  have herr_memLp : MemLp err 2 Q := by
    rw [hQ_eq]
    exact (memLp_two_iff_integrable_sq herr_meas.aestronglyMeasurable).mpr hstein.1
  have herr_int_div : Integrable (fun q ↦ |err q| / (n : ℝ)) Q :=
    (herr_memLp.integrable one_le_two).abs.div_const (n : ℝ)
  have hint_le : ∫ q, |trV_0 q - trV_μ q| / (n : ℝ) ∂Q ≤
      (∫ q, min 2 ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
          Real.sqrt (‖h_μ q‖ * ‖h₀ q - h_μ q‖)) ∂Q) +
        (∫ q, |err q| / (n : ℝ) ∂Q) := by
    have hpt : ∀ q, |trV_0 q - trV_μ q| / (n : ℝ) ≤
        min 2 ((phiDerivNorm q / Real.sqrt (n : ℝ)) *
            Real.sqrt (‖h_μ q‖ * ‖h₀ q - h_μ q‖)) +
          |err q| / (n : ℝ) := fun q ↦ by
      simpa only [trV_0, trV_μ, h₀, h_μ, err, hε_eq] using
        lemma_vanishing_pointwise_bound hn hρ hμ hσ_lb φ hopt q
    exact (integral_mono hlhs_int (hmin_int.add herr_int_div) hpt).trans_eq
      (integral_add hmin_int herr_int_div)
  have herr_l1 : ∫ q, |err q| ∂Q ≤ Real.sqrt ((B * (2 * psiSupNorm ρ / σ) ^ 2 + 4) * (n : ℝ)) := by
    have hl := integral_abs_le_sqrt_sq_of_memLp herr_memLp
    rw [hQ_eq] at hl ⊢
    exact hl.trans (Real.sqrt_le_sqrt hstein2)
  have herr_sqrt : Real.sqrt ((B * (2 * psiSupNorm ρ / σ) ^ 2 + 4) * (n : ℝ)) ≤
      (2 * Real.sqrt B * psiSupNorm ρ / σ + 2) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt (B * (2 * psiSupNorm ρ / σ) ^ 2 + 4) ≤
        Real.sqrt (B * (2 * psiSupNorm ρ / σ) ^ 2) + Real.sqrt 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have ha : 0 ≤ B * (2 * psiSupNorm ρ / σ) ^ 2 := by positivity
      have hb : (0 : ℝ) ≤ 4 := by norm_num
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
        Real.sqrt_nonneg (B * (2 * psiSupNorm ρ / σ) ^ 2), Real.sqrt_nonneg 4]
    have h2 : Real.sqrt (B * (2 * psiSupNorm ρ / σ) ^ 2) =
        Real.sqrt B * (2 * psiSupNorm ρ / σ) := by
      rw [Real.sqrt_mul hB0, Real.sqrt_sq (by positivity)]
    have h3 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, h3] at h1
    calc Real.sqrt (B * (2 * psiSupNorm ρ / σ) ^ 2 + 4) * Real.sqrt (n : ℝ)
        ≤ (Real.sqrt B * (2 * psiSupNorm ρ / σ) + 2) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt B * psiSupNorm ρ / σ + 2) * Real.sqrt (n : ℝ) := by ring
  have herr_div_le : ∫ q, |err q| / (n : ℝ) ∂Q ≤
      2 * Real.sqrt B * psiSupNorm ρ / (σ * Real.sqrt (n : ℝ)) + 2 / Real.sqrt (n : ℝ) := by
    rw [integral_div]
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    calc (∫ q, |err q| ∂Q) / (n : ℝ)
        ≤ ((2 * Real.sqrt B * psiSupNorm ρ / σ + 2) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (herr_l1.trans herr_sqrt) hn_pos.le
      _ = ((2 * Real.sqrt B * psiSupNorm ρ / σ + 2) * Real.sqrt (n : ℝ)) /
            (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by nth_rw 2 [← hsq_n]
      _ = (2 * Real.sqrt B * psiSupNorm ρ / σ + 2) / Real.sqrt (n : ℝ) :=
          mul_div_mul_right _ _ hsqrt_ne
      _ = 2 * Real.sqrt B * psiSupNorm ρ / (σ * Real.sqrt (n : ℝ)) + 2 / Real.sqrt (n : ℝ) := by
          rw [add_div, div_div]
  linarith only [hint_le, herr_div_le]

private lemma isLittleOP_sqrt_nonneg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ}
    (hX : IsLittleOP P X (fun _ ↦ 1)) :
    IsLittleOP P (fun n q ↦ Real.sqrt (X n q)) (fun _ ↦ 1) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (δ ^ 2) (sq_pos_of_pos hδ)) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
  simp only [mem_ofPred_eq, abs_one, mul_one] at hq ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hq
  have hsq := pow_lt_pow_left₀ hq hδ.le two_ne_zero
  have hX_pos : 0 < X n q := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hq
    linarith
  rw [Real.sq_sqrt hX_pos.le] at hsq
  exact hsq.trans_le (le_abs_self _)

private lemma tendsto_integral_min_two_of_isLittleOP {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
    {X : ∀ n, Ω n → ℝ} (hX_meas : ∀ n, Measurable (X n)) (hX_nn : ∀ n q, 0 ≤ X n q)
    (hX : IsLittleOP Q X (fun _ ↦ 1)) :
    Tendsto (fun n ↦ ∫ q, min 2 (X n q) ∂(Q n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have ht := (isLittleOP_one_iff_tendstoInProbability Q X).mp hX
  rw [tendstoInProbability_def] at ht
  have hprob := (ht δ hδ).eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hprob
  refine ⟨N, fun n hn ↦ ?_⟩
  have hm_int : Integrable (fun q ↦ min 2 (X n q)) (Q n) :=
    Integrable.of_bound (measurable_const.min (hX_meas n)).aestronglyMeasurable 2
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (hX_nn n q))]
        exact min_le_left _ _)
  let S : Set (Ω n) := {q | δ < X n q}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (hX_meas n)
  have hpt : ∀ q, min 2 (X n q) ≤ δ + S.indicator (fun _ ↦ (2 : ℝ)) q := fun q ↦ by
    by_cases hq : q ∈ S
    · simp only [Set.indicator_of_mem hq]
      linarith [min_le_left (2 : ℝ) (X n q)]
    · have hle : X n q ≤ δ := not_lt.mp hq
      simp only [Set.indicator_of_notMem hq, add_zero]
      exact (min_le_right _ _).trans hle
  have hint_rhs : Integrable (fun q ↦ δ + S.indicator (fun _ ↦ (2 : ℝ)) q) (Q n) :=
    (integrable_const δ).add ((integrable_const 2).indicator hS_meas)
  have hle_int : ∫ q, min 2 (X n q) ∂(Q n) ≤ δ + 2 * (Q n).real S := by
    calc ∫ q, min 2 (X n q) ∂(Q n)
        ≤ ∫ q, (δ + S.indicator (fun _ ↦ (2 : ℝ)) q) ∂(Q n) := integral_mono hm_int hint_rhs hpt
      _ = δ + 2 * (Q n).real S := by
          rw [integral_add (integrable_const δ) ((integrable_const 2).indicator hS_meas),
            integral_const, probReal_univ, one_smul, integral_indicator hS_meas,
            setIntegral_const, smul_eq_mul, mul_comm ((Q n).real S) 2]
  have hprob_n : (Q n).real S < ε / 4 := by
    have hhn := hN n hn
    have hS_eq : {ω | δ < |X n ω - 0|} = S := by
      ext ω
      simp only [S, mem_ofPred_eq, sub_zero, abs_of_nonneg (hX_nn n ω)]
    rwa [hS_eq] at hhn
  have hnn_int : 0 ≤ ∫ q, min 2 (X n q) ∂(Q n) :=
    integral_nonneg fun q ↦ le_min (by norm_num) (hX_nn n q)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  dsimp only [δ] at hle_int hprob_n
  linarith only [hle_int, hprob_n]

private lemma lemma_vanishing_integrand_isLittleOP
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
    {c : ℝ} (hc0 : 0 < c) {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let Q := fun n : ℕ ↦ steinJointMeasure n (p n) F_tilde φ
    let ε := fun n q ↦ steinJointEps (p := p n) (σ n) q
    let phiDerivNorm := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) ↦
      Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2)
    IsLittleOP Q (fun n q ↦ (phiDerivNorm n q / Real.sqrt (n : ℝ)) *
      Real.sqrt (‖ridgeMEstimator ρ (μ n) q.1 (ε n q)‖ *
        ‖hHat n (q.1, ε n q) - ridgeMEstimator ρ (μ n) q.1 (ε n q)‖))
      (fun _ ↦ 1) := by
  intro μ Q ε phiDerivNorm
  let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
    (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n)
  let splitMap : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (q.1, ε n q)
  have hmp : ∀ n : ℕ, MeasurePreserving (splitMap n) (Q n) (P n) := fun n ↦ by
    have hsp : splitMap n = fun q ↦
        (q.1, WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ n * q.2.2 i)) :=
      funext fun q ↦ Prod.ext rfl (steinJointEps_def (σ n) q)
    rw [show Q n = (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
        ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ)) from
      steinJointMeasure_def n (p n) F_tilde φ, hsp]
    exact (MeasurePreserving.id _).prod (measurePreserving_cgmtNoise_split F_tilde φ (σ n) n)
  have hh_P := lm_h_diff_cgmt hγ0 hγ1 hp hρ F_tilde (logDensityMeasure φ) hc0 hσ hmeas
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt n))
  have hh_norm_little_P : IsLittleOP P (fun n q ↦
      ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖) (fun _ ↦ 1) := by
    have h1 := hh_P.2.2.1
    rw [isLittleOP_def] at h1 ⊢
    intro δ hδ
    have h2 := h1 (δ ^ 2) (sq_pos_of_pos hδ)
    have heq : (fun n : ℕ ↦ (P n).real {q | δ * |(1 : ℝ)| <
          |‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖|}) =
        fun n : ℕ ↦ (P n).real {q | δ ^ 2 * |(1 : ℝ)| <
          |‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖ ^ 2|} := by
      funext n; congr 1; ext q
      dsimp only [mem_ofPred_eq]
      rw [abs_one, mul_one, mul_one, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sq_nonneg _)]
      exact (sq_lt_sq₀ hδ.le (norm_nonneg _)).symm
    rwa [heq]
  have hh_norm_big_P : IsBigOP P (fun n q ↦ ‖ridgeMEstimator ρ (μ n) q.1 q.2‖) (fun _ ↦ 1) := by
    have h1 := hh_P.2.2.2.1
    rw [isBigOP_def] at h1 ⊢
    intro δ hδ
    obtain ⟨M, hM, hev⟩ := h1 δ hδ
    refine ⟨Real.sqrt M + 1, by positivity, ?_⟩
    filter_upwards [hev] with n hn
    refine (measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)).trans hn
    dsimp only [mem_ofPred_eq] at hq ⊢
    rw [abs_one, mul_one, abs_of_nonneg (norm_nonneg _)] at hq
    rw [abs_one, mul_one, abs_of_nonneg (sq_nonneg _)]
    have hlt : Real.sqrt M < ‖ridgeMEstimator ρ (μ n) q.1 q.2‖ := lt_of_le_of_lt (by linarith) hq
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg M) two_ne_zero
    rwa [Real.sq_sqrt hM.le] at hsq
  have hprod_P :=
    isLittleOP_sqrt_nonneg (by simpa using hh_norm_big_P.mul_isLittleOP hh_norm_little_P)
  have hprod_meas_P : ∀ n, Measurable (fun q : Matrix (Fin n) (Fin (p n)) ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖ridgeMEstimator ρ (μ n) q.1 q.2‖ *
        ‖hHat n q - ridgeMEstimator ρ (μ n) q.1 q.2‖)) := fun n ↦
    ((measurable_ridgeMEstimator_nat hρ p c n).norm.mul
      ((hmeas n).sub (measurable_ridgeMEstimator_nat hρ p c n)).norm).sqrt
  have hprod_Q : IsLittleOP Q (fun n q ↦
      Real.sqrt (‖ridgeMEstimator ρ (μ n) q.1 (ε n q)‖ *
        ‖hHat n (q.1, ε n q) - ridgeMEstimator ρ (μ n) q.1 (ε n q)‖)) (fun _ ↦ 1) :=
    (isLittleOP_comp_measurePreserving hmp hprod_meas_P).mpr hprod_P
  have : ∀ n, IsProbabilityMeasure (Q n) :=
    fun n ↦ isProbabilityMeasure_steinJoint n (p n) F_tilde φ
  have hphi_big_Q := zScore_div_sqrt_isBigOP (p := p) hφ hB F_tilde
  have hmul := hphi_big_Q.mul_isLittleOP hprod_Q
  dsimp only [Q, phiDerivNorm]
  simpa only [mul_one] using hmul

private lemma isLittleOP_sq_sub_comm {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {f g : ∀ n, Ω n → ℝ}
    (h : IsLittleOP P (fun n q ↦ g n q ^ 2 - f n q ^ 2) (fun n ↦ (n : ℝ) ^ (2 : ℝ))) :
    IsLittleOP P (fun n q ↦ f n q ^ 2 - g n q ^ 2) (fun n ↦ (n : ℝ) ^ (2 : ℕ)) := by
  rw [isLittleOP_def] at h ⊢
  intro δ hδ
  have heq (n : ℕ) : (P n).real {q | δ * |(n : ℝ) ^ (2 : ℕ)| < |f n q ^ 2 - g n q ^ 2|} =
      (P n).real {q | δ * |(n : ℝ) ^ (2 : ℝ)| < |g n q ^ 2 - f n q ^ 2|} := by
    congr 1; ext q
    simp only [mem_ofPred_eq, abs_sub_comm, Real.rpow_two]
  simp_rw [heq]
  exact h δ hδ

private lemma isLittleOP_sub_comm_rpow_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {f g : ∀ n, Ω n → ℝ}
    (h : IsLittleOP P (fun n q ↦ f n q - g n q) (fun n ↦ (n : ℝ))) :
    IsLittleOP P (fun n q ↦ g n q - f n q) (fun n ↦ (n : ℝ) ^ (1 : ℝ)) := by
  rw [isLittleOP_def] at h ⊢
  intro δ hδ
  have heq (n : ℕ) : (P n).real {q | δ * |(n : ℝ) ^ (1 : ℝ)| < |g n q - f n q|} =
      (P n).real {q | δ * |(n : ℝ)| < |f n q - g n q|} := by
    congr 1; ext q
    simp only [mem_ofPred_eq, abs_sub_comm, Real.rpow_one]
  simp_rw [heq]
  exact h δ hδ

/-- **Vanishing smooth noise component (`\label{lemma_vanishing}`, `main.tex:1619-1709`)**:
for `c ∈ (0, 1)`, `μ n = n ^ (-c)`, and vanishing smooth noise amplitude `σ n → 0` satisfying
`n ^ (-c / 2) ≤ σ n` eventually, `|tr[V₀] - tr[V_μ]| / n → 0` in `L¹` and in probability, and
`tr[V₀] ^ 2 - tr[V_μ] ^ 2 = o_P(n ^ 2)`. -/
theorem lemma_vanishing
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    (hσ_lb : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-c / 2) ≤ σ n)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let Q := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ))
    let ε := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) ↦
      WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ n * q.2.2 i)
    let trV_0_Q := fun n q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) (ε n q)
    let trV_μ_Q := fun n q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
      (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) (ε n q)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (cgmtNoiseMeasure F_tilde (logDensityMeasure φ) (σ n) n)
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    Tendsto (fun n ↦ ∫ q, |trV_0_Q n q - trV_μ_Q n q| / (n : ℝ) ∂(Q n)) atTop (𝓝 0) ∧
      IsLittleOP P (fun n q ↦ trV_0 n q - trV_μ n q) (fun n ↦ (n : ℝ)) ∧
      IsLittleOP P (fun n q ↦ (trV_0 n q) ^ 2 - (trV_μ n q) ^ 2) (fun n ↦ (n : ℝ) ^ 2) := by
  intro μ Q ε trV_0_Q trV_μ_Q P trV_0 trV_μ
  have hQ_eq : ∀ n, steinJointMeasure n (p n) F_tilde φ = Q n :=
    fun n ↦ steinJointMeasure_def n (p n) F_tilde φ
  have hε_eq_pt : ∀ n q, steinJointEps (p := p n) (σ n) q = ε n q :=
    fun n q ↦ steinJointEps_def (σ n) q
  have hε_eq : (fun n q ↦ steinJointEps (p := p n) (σ n) q) = ε :=
    funext fun n ↦ funext fun q ↦ hε_eq_pt n q
  let splitMap : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (q.1, ε n q)
  have hmp : ∀ n : ℕ, MeasurePreserving (splitMap n) (Q n) (P n) := fun n ↦
    (MeasurePreserving.id _).prod (measurePreserving_cgmtNoise_split F_tilde φ (σ n) n)
  have hX_Q0 := lemma_vanishing_integrand_isLittleOP hγ0 hγ1 hp hρ hφ hB F_tilde hc0 hσ
    hmeas hopt
  have hX_Q : IsLittleOP Q (fun n q ↦
      (Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2) / Real.sqrt (n : ℝ)) *
        Real.sqrt (‖ridgeMEstimator ρ (μ n) q.1 (ε n q)‖ *
          ‖hHat n (q.1, ε n q) - ridgeMEstimator ρ (μ n) q.1 (ε n q)‖)) (fun _ ↦ 1) := by
    simpa only [hQ_eq, hε_eq_pt] using hX_Q0
  let phiDerivNorm : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun n q ↦ Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2)
  let X_Q : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun n q ↦ (phiDerivNorm n q / Real.sqrt (n : ℝ)) *
      Real.sqrt (‖ridgeMEstimator ρ (μ n) q.1 (ε n q)‖ *
        ‖hHat n (q.1, ε n q) - ridgeMEstimator ρ (μ n) q.1 (ε n q)‖)
  have hε_meas : ∀ n, Measurable (ε n) := fun n ↦ by
    simpa only [← hε_eq] using measurable_steinJointEps (n := n) (p := p n) (σ n)
  let prod_P : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n pr ↦ Real.sqrt (‖ridgeMEstimator ρ (μ n) pr.1 pr.2‖ *
      ‖hHat n pr - ridgeMEstimator ρ (μ n) pr.1 pr.2‖)
  have hprod_meas_P : ∀ n, Measurable (prod_P n) := fun n ↦
    ((measurable_ridgeMEstimator_nat hρ p c n).norm.mul
      ((hmeas n).sub (measurable_ridgeMEstimator_nat hρ p c n)).norm).sqrt
  have hX_meas : ∀ n, Measurable (X_Q n) := fun n ↦ by
    have heq : X_Q n = fun q ↦
        (phiDerivNorm n q / Real.sqrt (n : ℝ)) * prod_P n (q.1, ε n q) := rfl
    rw [heq]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ.differentiable_deriv_two.continuous.pow 2).measurable.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).sqrt.div_const
      _).mul ((hprod_meas_P n).comp (measurable_fst.prodMk (hε_meas n)))
  have hX_nn : ∀ n q, 0 ≤ X_Q n q := fun n q ↦ by dsimp [X_Q]; positivity
  have hmin_tend := tendsto_integral_min_two_of_isLittleOP hX_meas hX_nn hX_Q
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ psiSupNorm ρ := psiSupNorm_nonneg ρ
  have htail1 : Tendsto (fun n : ℕ ↦
      2 * Real.sqrt B * psiSupNorm ρ / (σ n * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦
        2 * Real.sqrt B * psiSupNorm ρ * (n : ℝ) ^ (-(1 - c) / 2)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - c) / 2)).comp
        tendsto_natCast_atTop_atTop
      have ht' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - c) / 2)) atTop (𝓝 0) :=
        ht.congr fun n ↦ by dsimp; congr 1; ring
      simpa using ht'.const_mul (2 * Real.sqrt B * psiSupNorm ρ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (hσ_lb.mono fun n hσn ↦ by
        have hσ_nn : 0 ≤ σ n := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hσn
        positivity)
      ?_
    filter_upwards [hσ_lb, eventually_ge_atTop 1] with n hσn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hr_le : (n : ℝ) ^ ((1 - c) / 2) ≤ σ n * Real.sqrt (n : ℝ) := by
      calc (n : ℝ) ^ ((1 - c) / 2)
          = (n : ℝ) ^ (-c / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ = (n : ℝ) ^ (-c / 2) * Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow]
        _ ≤ σ n * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hσn (Real.sqrt_nonneg _)
    have hinv_le : (σ n * Real.sqrt (n : ℝ))⁻¹ ≤ (n : ℝ) ^ (-(1 - c) / 2) := by
      calc (σ n * Real.sqrt (n : ℝ))⁻¹
          ≤ ((n : ℝ) ^ ((1 - c) / 2))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hr_le
        _ = (n : ℝ) ^ (-((1 - c) / 2)) := (Real.rpow_neg hn_pos.le _).symm
        _ = (n : ℝ) ^ (-(1 - c) / 2) := by congr 1; ring
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 2 * Real.sqrt B * psiSupNorm ρ)
  have htail2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv, Real.sqrt_eq_rpow, Real.rpow_neg] using ht.const_mul 2
  have hrhs_tend : Tendsto (fun n ↦ (∫ q, min 2 (X_Q n q) ∂(Q n)) +
      2 * Real.sqrt B * psiSupNorm ρ / (σ n * Real.sqrt (n : ℝ)) + 2 / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    simpa using (hmin_tend.add htail1).add htail2
  have hl1_tend : Tendsto (fun n ↦ ∫ q, |trV_0_Q n q - trV_μ_Q n q| / (n : ℝ) ∂(Q n))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ by positivity) ?_
    filter_upwards [hσ_lb, eventually_ge_atTop 1] with n hσn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos hn_pos (-c)
    have hsqrt_μ : Real.sqrt (μ n) ≤ σ n := by
      have hsq : Real.sqrt ((n : ℝ) ^ (-c)) = (n : ℝ) ^ (-c / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      simpa [μ, hsq] using hσn
    exact lemma_vanishing_moment_bound hn1 hρ hμ_pos hsqrt_μ hφ hB F_tilde (hmeas n)
      (fun G ε' ↦ hopt n (G, ε'))
  have hdiff_Q : IsLittleOP Q (fun n q ↦ trV_0_Q n q - trV_μ_Q n q) (fun n ↦ (n : ℝ)) := by
    rw [isLittleOP_def]
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hl1_tend.div_const δ)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos hn_pos (-c)
    have htr_int : Integrable (fun q ↦ |trV_0_Q n q - trV_μ_Q n q| / (n : ℝ)) (Q n) := by
      let trV_0_p : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun pr ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - pr.1.toEuclideanLin (hHat n (pr.1, ε')))) pr.2
      have hm0_p : Measurable trV_0_p :=
        measurable_unregJacobianTrace hρ (hmeas n) (fun G ε' ↦ hopt n (G, ε'))
      have hm0 : Measurable (trV_0_Q n) := by
        have heq : trV_0_Q n = fun q ↦ trV_0_p (q.1, ε n q) := rfl
        rw [heq]
        exact hm0_p.comp (measurable_fst.prodMk (hε_meas n))
      let trV_μ_p : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
        fun pr ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - pr.1.toEuclideanLin (ridgeMEstimator ρ (μ n) pr.1 ε'))) pr.2
      have hmμ_p : Measurable trV_μ_p := measurable_ridgeJacobianTrace hρ hμ_pos
      have hmμ : Measurable (trV_μ_Q n) := by
        have heq : trV_μ_Q n = fun q ↦ trV_μ_p (q.1, ε n q) := rfl
        rw [heq]
        exact hmμ_p.comp (measurable_fst.prodMk (hε_meas n))
      refine Integrable.of_bound
        ((continuous_abs.measurable.comp (hm0.sub hmμ)).div_const _).aestronglyMeasurable 2
        (ae_of_all _ fun q ↦ ?_)
      have h1 : |trV_0_Q n q| ≤ (n : ℝ) := abs_unregJacobianTrace_le hρ
        (fun G ε' ↦ hopt n (G, ε')) _ _
      have h2 : |trV_μ_Q n q| ≤ (n : ℝ) := abs_ridgeJacobianTrace_le hρ hμ_pos _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hn_pos.le),
        div_le_iff₀ hn_pos]
      exact (abs_sub _ _).trans (by linarith)
    have hsub : {q | δ * |(n : ℝ)| < |trV_0_Q n q - trV_μ_Q n q|} ⊆
        {q | δ ≤ |trV_0_Q n q - trV_μ_Q n q| / (n : ℝ)} := fun q hq ↦ by
      simp only [mem_ofPred_eq, abs_of_nonneg hn_pos.le] at hq ⊢
      exact (le_div_iff₀ hn_pos).mpr hq.le
    have hm_le := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      htr_int δ
    calc (Q n).real {q | δ * |(n : ℝ)| < |trV_0_Q n q - trV_μ_Q n q|}
        ≤ (Q n).real {q | δ ≤ |trV_0_Q n q - trV_μ_Q n q| / (n : ℝ)} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (∫ q, |trV_0_Q n q - trV_μ_Q n q| / (n : ℝ) ∂(Q n)) / δ :=
          (le_div_iff₀' hδ).mpr hm_le
  have htr_meas_P : ∀ n, Measurable (fun q ↦ trV_0 n q - trV_μ n q) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.measurable
    · have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
      exact (measurable_unregJacobianTrace hρ (hmeas n) (fun G ε' ↦ hopt n (G, ε'))).sub
        (measurable_ridgeJacobianTrace hρ hμ_pos)
  have hdiff_P := (isLittleOP_comp_measurePreserving hmp htr_meas_P).mp hdiff_Q
  refine ⟨hl1_tend, hdiff_P, ?_⟩
  have hdiff_rev : IsLittleOP P (fun n q ↦ trV_μ n q - trV_0 n q) (fun n ↦ (n : ℝ) ^ (1 : ℝ)) :=
    isLittleOP_sub_comm_rpow_one hdiff_P
  exact isLittleOP_sq_sub_comm
    (trV_sq_diff_isLittleOP hρ (by norm_num : (1 : ℝ) + 1 = 2) hopt hdiff_rev)

end VanishingNoise

end Papers.arxiv_2312_13257

end
