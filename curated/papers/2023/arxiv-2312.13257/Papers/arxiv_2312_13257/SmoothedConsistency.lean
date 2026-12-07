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
public import Papers.arxiv_2312_13257.SmoothedConsistencySub
public import Papers.arxiv_2312_13257.SmoothedConvergence

import PaperLib.Statistics.HighDimensional.MEstimator.GaussianStein
import PaperLib.Statistics.HighDimensional.MEstimator.LogDensityStein
import PaperLib.Statistics.HighDimensional.MEstimator.SecondOrderStein
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Consistency of the Smoothed Residual Jacobian Trace (`lm:diff_V`)

Proves the smoothed vs. unregularized Jacobian trace consistency result for unregularized
M-estimation via the second-order Stein inequality on `prodLogDensityMeasure`:
- `secondOrderStein_resid_diff_fixed` and `secondOrderStein_resid_diff_joint`: `L²` bounds for
  the second-order Stein identity on residual score differences of two M-estimators.
- `lm_diff_V` (`\label{lm:diff_V}`, `main.tex:1555-1605`): under `AsLoss ρ`,
  `AsNoise F_eps F F_tilde φ`, `c ∈ (0, 1)`, and `μ n = n ^ (-c)`,
  `trV_μ - trV_0 = o_P(n ^ (1 - c / 2))` and `(trV_μ) ^ 2 - (trV_0) ^ 2 = o_P(n ^ (2 - c / 2))`.

## Main declarations

- `Papers.arxiv_2312_13257.secondOrderStein_resid_diff_fixed`
- `Papers.arxiv_2312_13257.secondOrderStein_resid_diff_joint`
- `Papers.arxiv_2312_13257.lm_diff_V`

## Source correspondence

`main.tex` (`arXiv:2312.13257`): lines 1555–1605.

## Formalization notes

- In `main.tex:1572`, the second-order Stein argument writes
  `φ'(z)ᵀ (ψ_μ - ψ) - tr[V - V_μ]` instead of `φ'(z)ᵀ (ψ_μ - ψ) - (tr[V_μ] - tr[V])` (matching
  `main.tex:1199`); we apply second-order Stein directly with `f = (ψ_μ - ψ) / σ` and trace
  `tr[V_μ] - tr[V]`.
- In `main.tex:1579, 1582`, `‖φ''‖_∞` is erroneously squared (`‖φ''‖_∞^2`) in the second-order
  Stein upper bound (`B M^2 + L_E^2`, not `B^2 M^2 + L_E^2`); we prove the sharp bound with `B`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2312_13257

/-! ### 1. Second-Order Stein `L²` Bounds for Residual Score Differences -/

section SteinTraceDiff

private lemma norm_vecMap_resid_le {n : ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    (r : EuclideanSpace ℝ (Fin n)) :
    ‖vecMap (deriv ρ) r‖ ≤ Real.sqrt (n : ℝ) * psiSupNorm ρ := by
  have hM_nn : 0 ≤ psiSupNorm ρ := psiSupNorm_nonneg ρ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum : ∑ i : Fin n, ‖(vecMap (deriv ρ) r) i‖ ^ 2 ≤ ∑ _ : Fin n, psiSupNorm ρ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [vecMap_apply, Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [hρ.abs_deriv_le (r i), abs_nonneg (deriv ρ (r i))])
      (hρ.abs_deriv_le (r i))
  exact hsum.trans_eq (by simp)

private lemma measurable_vecMap_resid {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {Gfn : Ω → Matrix (Fin n) (Fin p) ℝ} (hG : Measurable Gfn)
    {efn : Ω → EuclideanSpace ℝ (Fin n)} (he : Measurable efn)
    {hfn : Ω → EuclideanSpace ℝ (Fin p)} (hh : Measurable hfn) :
    Measurable (fun q ↦ vecMap (deriv ρ) (efn q - (Gfn q).toEuclideanLin (hfn q))) := by
  have hm_lin : Measurable (fun q ↦ (Gfn q).toEuclideanLin (hfn q)) := by
    have heq : (fun q ↦ (Gfn q).toEuclideanLin (hfn q)) =
        fun q ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin p, Gfn q i j * (hfn q) j) := by
      ext q i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hG).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hh))
  exact (lipschitzWith_vecMap hρ.lipschitzOne).continuous.measurable.comp (he.sub hm_lin)

/-- Fixed-`G` and fixed-`δ` second-order Stein `L²` bound on `prodLogDensityMeasure` for the
difference between two M-estimator residual scores and their Jacobian traces. -/
theorem secondOrderStein_resid_diff_fixed {n p : ℕ} (hn : 0 < n) {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁ : AsLoss ρ₁) (hρ₂ : AsLoss ρ₂) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {σ : ℝ} (hσ : 0 < σ)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (G : Matrix (Fin n) (Fin p) ℝ)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmin₁ : ∀ ε, IsMinOn (ridgeMEstimatorObj ρ₁ μ₁ G ε) Set.univ (h₁ ε))
    (hmin₂ : ∀ ε, IsMinOn (ridgeMEstimatorObj ρ₂ μ₂ G ε) Set.univ (h₂ ε))
    (δ : EuclideanSpace ℝ (Fin n)) :
    let T : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z ↦ δ + σ • WithLp.toLp 2 z
    let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun ε ↦ vecMap (deriv ρ₁) (ε - G.toEuclideanLin (h₁ ε))
    let F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun ε ↦ vecMap (deriv ρ₂) (ε - G.toEuclideanLin (h₂ ε))
    ∫ z : Fin n → ℝ,
      (σ⁻¹ * ⟪WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (z i)), F₁ (T z) - F₂ (T z)⟫_ℝ -
        (jacobianTrace F₁ (T z) - jacobianTrace F₂ (T z))) ^ 2 ∂(prodLogDensityMeasure n φ) ≤
      (B * ((psiSupNorm ρ₁ + psiSupNorm ρ₂) / σ) ^ 2 + 4) * (n : ℝ) := by
  intro T F₁ F₂
  let M : ℝ := psiSupNorm ρ₁ + psiSupNorm ρ₂
  have hM₁_nn : 0 ≤ psiSupNorm ρ₁ := psiSupNorm_nonneg ρ₁
  have hM₂_nn : 0 ≤ psiSupNorm ρ₂ := psiSupNorm_nonneg ρ₂
  let f : (Fin n → ℝ) → Fin n → ℝ := fun z i ↦ σ⁻¹ * ((F₁ (T z)) i - (F₂ (T z)) i)
  have hfM : ∀ z : Fin n → ℝ, ‖f z‖ ≤ M / σ := fun z ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
      rw [Real.norm_eq_abs]
      dsimp [f]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
      have h1 : |(F₁ (T z)) i| ≤ psiSupNorm ρ₁ := hρ₁.abs_deriv_le _
      have h2 : |(F₂ (T z)) i| ≤ psiSupNorm ρ₂ := hρ₂.abs_deriv_le _
      have hdiff : |(F₁ (T z)) i - (F₂ (T z)) i| ≤ M :=
        (abs_sub _ _).trans (by dsimp [M]; linarith)
      calc σ⁻¹ * |(F₁ (T z)) i - (F₂ (T z)) i|
          ≤ σ⁻¹ * M := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hσ).le
        _ = M / σ := by ring
  have hF₁ := ae_differentiableAt_and_norm_fderiv_le_one_of_isMinOn hn hμ₁ hρ₁.convex
    hρ₁.differentiable hρ₁.lipschitzOne G hmin₁
  have hF₂ := ae_differentiableAt_and_norm_fderiv_le_one_of_isMinOn hn hμ₂ hρ₂.convex
    hρ₂.differentiable hρ₂.lipschitzOne G hmin₂
  have hfLE : LipschitzWith 2
      (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (f w.ofLp)) := by
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (f w.ofLp)) =
        fun w ↦ σ⁻¹ • (F₁ (δ + σ • w) - F₂ (δ + σ • w)) := by
      ext w i
      simp [f, T]
    rw [heq]
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    have hdiff_arg : ‖(δ + σ • u) - (δ + σ • v)‖ = σ * ‖u - v‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hσ.le]
    have hL₁ : ‖F₁ (δ + σ • u) - F₁ (δ + σ • v)‖ ≤ σ * ‖u - v‖ := by
      have h : ‖F₁ (δ + σ • u) - F₁ (δ + σ • v)‖ ≤ ‖(δ + σ • u) - (δ + σ • v)‖ := by
        simpa [F₁, dist_eq_norm] using hF₁.1.dist_le_mul (δ + σ • u) (δ + σ • v)
      exact h.trans_eq hdiff_arg
    have hL₂ : ‖F₂ (δ + σ • u) - F₂ (δ + σ • v)‖ ≤ σ * ‖u - v‖ := by
      have h : ‖F₂ (δ + σ • u) - F₂ (δ + σ • v)‖ ≤ ‖(δ + σ • u) - (δ + σ • v)‖ := by
        simpa [F₂, dist_eq_norm] using hF₂.1.dist_le_mul (δ + σ • u) (δ + σ • v)
      exact h.trans_eq hdiff_arg
    calc ‖σ⁻¹ • (F₁ (δ + σ • u) - F₂ (δ + σ • u)) -
            σ⁻¹ • (F₁ (δ + σ • v) - F₂ (δ + σ • v))‖
        = ‖σ⁻¹ • ((F₁ (δ + σ • u) - F₁ (δ + σ • v)) -
            (F₂ (δ + σ • u) - F₂ (δ + σ • v)))‖ := by
          congr 1; rw [← smul_sub]; congr 1; abel
      _ = σ⁻¹ * ‖(F₁ (δ + σ • u) - F₁ (δ + σ • v)) -
            (F₂ (δ + σ • u) - F₂ (δ + σ • v))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]
      _ ≤ σ⁻¹ * (‖F₁ (δ + σ • u) - F₁ (δ + σ • v)‖ +
            ‖F₂ (δ + σ • u) - F₂ (δ + σ • v)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_pos.mpr hσ).le
      _ ≤ σ⁻¹ * (σ * ‖u - v‖ + σ * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hL₁ hL₂) (inv_pos.mpr hσ).le
      _ = (σ⁻¹ * σ) * (2 * ‖u - v‖) := by ring
      _ = 2 * ‖u - v‖ := by rw [inv_mul_cancel₀ hσ.ne', one_mul]
  have hstein := secondOrderStein_sq_le_mul_nat_of_lipschitzWith hφ hB hfM hfLE
  have hq1 : QuasiMeasurePreserving (id : (Fin n → ℝ) → Fin n → ℝ)
      (prodLogDensityMeasure n φ) volume :=
    ⟨measurable_id.aemeasurable, by simpa using prodLogDensityMeasure_absolutelyContinuous n⟩
  have hq2 : QuasiMeasurePreserving
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving
  have hq3 : QuasiMeasurePreserving
      (fun w : EuclideanSpace ℝ (Fin n) ↦ σ • w) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hσ.ne'
  have hq4 : QuasiMeasurePreserving
      (fun w : EuclideanSpace ℝ (Fin n) ↦ δ + w) volume volume :=
    (measurePreserving_add_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) δ).quasiMeasurePreserving
  have hqT : QuasiMeasurePreserving T (prodLogDensityMeasure n φ) volume :=
    hq4.comp (hq3.comp (hq2.comp hq1))
  have hae_diff : ∀ᵐ z ∂(prodLogDensityMeasure n φ),
      DifferentiableAt ℝ F₁ (T z) ∧ DifferentiableAt ℝ F₂ (T z) :=
    hqT.ae (hF₁.2.1.and hF₂.2.1)
  have hcongr :
      ∫ z : Fin n → ℝ,
        (σ⁻¹ * ⟪WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (z i)), F₁ (T z) - F₂ (T z)⟫_ℝ -
          (jacobianTrace F₁ (T z) - jacobianTrace F₂ (T z))) ^ 2 ∂(prodLogDensityMeasure n φ) =
      ∫ z : Fin n → ℝ,
        ((∑ i : Fin n, deriv φ (z i) * f z i) -
          ∑ i : Fin n, fderiv ℝ f z (Pi.single i 1) i) ^ 2 ∂(prodLogDensityMeasure n φ) := by
    refine integral_congr_ae (hae_diff.mono fun z ⟨hd₁, hd₂⟩ ↦ ?_)
    have hinner :
        σ⁻¹ * ⟪WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (z i)), F₁ (T z) - F₂ (T z)⟫_ℝ =
          ∑ i : Fin n, deriv φ (z i) * f z i := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [f, RCLike.inner_apply, conj_trivial]
      ring
    have htr :
        jacobianTrace F₁ (T z) - jacobianTrace F₂ (T z) =
          ∑ i : Fin n, fderiv ℝ f z (Pi.single i 1) i := by
      let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
      let e_inv : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
      have hT_fd : HasFDerivAt T (σ • e) z := (σ • e).hasFDerivAt.const_add δ
      have hF_fd : HasFDerivAt (fun w ↦ σ⁻¹ • (F₁ (T w) - F₂ (T w)))
          (σ⁻¹ • ((fderiv ℝ F₁ (T z) - fderiv ℝ F₂ (T z)).comp (σ • e))) z :=
        ((hd₁.hasFDerivAt.comp z hT_fd).sub (hd₂.hasFDerivAt.comp z hT_fd)).const_smul σ⁻¹
      have hf_fd : HasFDerivAt f
          (e_inv.comp (σ⁻¹ • ((fderiv ℝ F₁ (T z) - fderiv ℝ F₂ (T z)).comp (σ • e)))) z := by
        refine (e_inv.hasFDerivAt.comp z hF_fd).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ ?_)
        ext i
        simp [f, e_inv]
      have hfd_eq := hf_fd.fderiv
      rw [jacobianTrace_eq_sum F₁ (T z), jacobianTrace_eq_sum F₂ (T z), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he_single : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
        ext j
        simp [e, PiLp.toLp_single]
      have hcoord : fderiv ℝ f z (Pi.single i 1) i =
          (fderiv ℝ F₁ (T z) (EuclideanSpace.single i 1)).ofLp i -
            (fderiv ℝ F₂ (T z) (EuclideanSpace.single i 1)).ofLp i := by
        rw [hfd_eq]
        simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, he_single, map_smul,
          map_sub, smul_sub, inv_smul_smul₀ hσ.ne', e_inv, ContinuousLinearEquiv.coe_coe,
          EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
        rfl
      exact hcoord.symm
    dsimp only
    rw [hinner, htr]
  calc ∫ z : Fin n → ℝ,
        (σ⁻¹ * ⟪WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (z i)), F₁ (T z) - F₂ (T z)⟫_ℝ -
          (jacobianTrace F₁ (T z) - jacobianTrace F₂ (T z))) ^ 2 ∂(prodLogDensityMeasure n φ)
      = ∫ z : Fin n → ℝ, ((∑ i : Fin n, deriv φ (z i) * f z i) -
          ∑ i : Fin n, fderiv ℝ f z (Pi.single i 1) i) ^ 2 ∂(prodLogDensityMeasure n φ) := hcongr
    _ ≤ (B * (M / σ) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2) * (n : ℝ) := hstein
    _ = (B * ((psiSupNorm ρ₁ + psiSupNorm ρ₂) / σ) ^ 2 + 4) * (n : ℝ) := by norm_num [M]

private lemma integrable_sum_deriv_sq_prodLogDensity {n : ℕ} {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)] :
    Integrable (fun z : Fin n → ℝ ↦ ∑ i : Fin n, deriv φ (z i) ^ 2)
      (prodLogDensityMeasure n φ) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  rw [prodLogDensityMeasure_def]
  exact MeasureTheory.integrable_comp_eval (ι := Fin n) (X := fun _ ↦ ℝ)
    (μ := fun _ ↦ logDensityMeasure φ) (i := i) (integrable_deriv_sq_logDensityMeasure hφ hB)

/-- Joint sample space law `(G, (δ, z))` for two-step second-order Stein bounds. -/
def steinJointMeasure (n p : ℕ) (F_tilde : Measure ℝ) (φ : ℝ → ℝ) :
    Measure (Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :=
  (TauCeti.Probability.stdGaussianMatrix n p).prod
    ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ))

/-- Definition unfolding lemma for `steinJointMeasure`. -/
theorem steinJointMeasure_def (n p : ℕ) (F_tilde : Measure ℝ) (φ : ℝ → ℝ) :
    steinJointMeasure n p F_tilde φ = (TauCeti.Probability.stdGaussianMatrix n p).prod
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ)) := by rfl

/-- Combined noise vector `δ + σ z` on `steinJointMeasure`. -/
def steinJointEps {n p : ℕ} (σ : ℝ)
    (q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ * q.2.2 i)

/-- Definition unfolding lemma for `steinJointEps`. -/
theorem steinJointEps_def {n p : ℕ} (σ : ℝ)
    (q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    steinJointEps σ q = WithLp.toLp 2 (fun i : Fin n ↦ q.2.1 i + σ * q.2.2 i) := by rfl

/-- Measurability of the combined noise map `steinJointEps σ`. -/
theorem measurable_steinJointEps {n p : ℕ} (σ : ℝ) :
    Measurable (steinJointEps (n := n) (p := p) σ) :=
  (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).add
      (measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

/-- Second-order Stein remainder `σ⁻¹ ⟪φ'(z), ψ₁ - ψ₂⟫ - (tr[V₁] - tr[V₂])` for two M-estimators. -/
def steinJointErr {n p : ℕ} (ρ₁ ρ₂ φ : ℝ → ℝ) (σ : ℝ)
    (h₁ h₂ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) : ℝ :=
  let ε := steinJointEps σ q
  let zScore : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i))
  let ψ₁ := vecMap (deriv ρ₁) (ε - q.1.toEuclideanLin (h₁ (q.1, ε)))
  let ψ₂ := vecMap (deriv ρ₂) (ε - q.1.toEuclideanLin (h₂ (q.1, ε)))
  let trV₁ := jacobianTrace (fun ε' ↦ vecMap (deriv ρ₁)
    (ε' - q.1.toEuclideanLin (h₁ (q.1, ε')))) ε
  let trV₂ := jacobianTrace (fun ε' ↦ vecMap (deriv ρ₂)
    (ε' - q.1.toEuclideanLin (h₂ (q.1, ε')))) ε
  σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ - (trV₁ - trV₂)

/-- Definition unfolding lemma for `steinJointErr`. -/
theorem steinJointErr_def {n p : ℕ} (ρ₁ ρ₂ φ : ℝ → ℝ) (σ : ℝ)
    (h₁ h₂ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ q =
      σ⁻¹ * ⟪(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) : EuclideanSpace ℝ (Fin n)),
        vecMap (deriv ρ₁)
            (steinJointEps σ q - q.1.toEuclideanLin (h₁ (q.1, steinJointEps σ q))) -
          vecMap (deriv ρ₂)
            (steinJointEps σ q - q.1.toEuclideanLin (h₂ (q.1, steinJointEps σ q)))⟫_ℝ -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ₁)
            (ε' - q.1.toEuclideanLin (h₁ (q.1, ε')))) (steinJointEps σ q) -
          jacobianTrace (fun ε' ↦ vecMap (deriv ρ₂)
            (ε' - q.1.toEuclideanLin (h₂ (q.1, ε')))) (steinJointEps σ q)) := by rfl

/-- Measurability of the joint second-order Stein remainder `steinJointErr`. -/
theorem measurable_steinJointErr {n p : ℕ} {ρ₁ ρ₂ φ : ℝ → ℝ}
    (hρ₁ : AsLoss ρ₁) (hρ₂ : AsLoss ρ₂)
    (hφ : ContDiff ℝ 2 φ) {μ₁ μ₂ : ℝ} (σ : ℝ) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {h₁ h₂ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (hopt₁ : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ₁ μ₁ G ε') Set.univ (h₁ (G, ε')))
    (hopt₂ : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ₂ μ₂ G ε') Set.univ (h₂ (G, ε'))) :
    Measurable (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂) := by
  have hε := measurable_steinJointEps (n := n) (p := p) σ
  have hz : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      (WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) : EuclideanSpace ℝ (Fin n))) :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      hφ.differentiable_deriv_two.continuous.measurable.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hψ₁ := measurable_vecMap_resid hρ₁ measurable_fst hε
    (hm₁.comp (measurable_fst.prodMk hε))
  have hψ₂ := measurable_vecMap_resid hρ₂ measurable_fst hε
    (hm₂.comp (measurable_fst.prodMk hε))
  have htr₁ := (measurable_jacobianTrace_of_isMinOn hρ₁ hμ₁ hm₁ hopt₁).comp
    (measurable_fst.prodMk hε)
  have htr₂ := (measurable_jacobianTrace_of_isMinOn hρ₂ hμ₂ hm₂ hopt₂).comp
    (measurable_fst.prodMk hε)
  exact (measurable_const.mul (continuous_inner.measurable.comp (hz.prodMk (hψ₁.sub hψ₂)))).sub
    (htr₁.sub htr₂)

private lemma steinJointErr_sq_le {n p : ℕ} {ρ₁ ρ₂ φ : ℝ → ℝ}
    (hρ₁ : AsLoss ρ₁) (hρ₂ : AsLoss ρ₂)
    {μ₁ μ₂ σ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hσ : 0 < σ)
    {h₁ h₂ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hopt₁ : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ₁ μ₁ G ε') Set.univ (h₁ (G, ε')))
    (hopt₂ : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ₂ μ₂ G ε') Set.univ (h₂ (G, ε')))
    (q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ))) :
    (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ q) ^ 2 ≤
      2 * (σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂))) ^ 2 *
        (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2) + 8 * (n : ℝ) ^ 2 := by
  have hM₁_nn : 0 ≤ psiSupNorm ρ₁ := psiSupNorm_nonneg ρ₁
  have hM₂_nn : 0 ≤ psiSupNorm ρ₂ := psiSupNorm_nonneg ρ₂
  set ε := steinJointEps σ q
  set zScore : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i))
  set ψ₁ := vecMap (deriv ρ₁) (ε - q.1.toEuclideanLin (h₁ (q.1, ε)))
  set ψ₂ := vecMap (deriv ρ₂) (ε - q.1.toEuclideanLin (h₂ (q.1, ε)))
  set trV₁ := jacobianTrace (fun ε' ↦ vecMap (deriv ρ₁) (ε' - q.1.toEuclideanLin (h₁ (q.1, ε')))) ε
  set trV₂ := jacobianTrace (fun ε' ↦ vecMap (deriv ρ₂) (ε' - q.1.toEuclideanLin (h₂ (q.1, ε')))) ε
  have hψ_diff : ‖ψ₁ - ψ₂‖ ≤ Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂) := by
    calc ‖ψ₁ - ψ₂‖ ≤ ‖ψ₁‖ + ‖ψ₂‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (n : ℝ) * psiSupNorm ρ₁ + Real.sqrt (n : ℝ) * psiSupNorm ρ₂ :=
          add_le_add (norm_vecMap_resid_le hρ₁ _) (norm_vecMap_resid_le hρ₂ _)
      _ = Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂) := by ring
  have hz_sq : ‖zScore‖ ^ 2 = ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [zScore, Real.norm_eq_abs, sq_abs]
  have ha : (σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ) ^ 2 ≤
      (σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂))) ^ 2 *
        (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2) := by
    have h1 : |σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ| ≤
        σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂)) * ‖zScore‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
      calc σ⁻¹ * |⟪zScore, ψ₁ - ψ₂⟫_ℝ|
          ≤ σ⁻¹ * (‖zScore‖ * ‖ψ₁ - ψ₂‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.mpr hσ).le
        _ ≤ σ⁻¹ * (‖zScore‖ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hψ_diff (norm_nonneg _)) (inv_pos.mpr hσ).le
        _ = σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂)) * ‖zScore‖ := by ring
    rw [← sq_abs]
    calc |σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ| ^ 2
        ≤ (σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂)) * ‖zScore‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂))) ^ 2 * ‖zScore‖ ^ 2 := by
          ring
      _ = _ := by rw [hz_sq]
  have hb : (trV₁ - trV₂) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
    have h1 : |trV₁| ≤ (n : ℝ) := abs_jacobianTrace_le_of_isMinOn hρ₁ hμ₁ hopt₁ _ _
    have h2 : |trV₂| ≤ (n : ℝ) := abs_jacobianTrace_le_of_isMinOn hρ₂ hμ₂ hopt₂ _ _
    have h12 : |trV₁ - trV₂| ≤ 2 * (n : ℝ) := (abs_sub _ _).trans (by linarith)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h12 2).trans_eq (by ring)
  have hsq : (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ q) ^ 2 ≤
      2 * (σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ) ^ 2 + 2 * (trV₁ - trV₂) ^ 2 := by
    change (σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ - (trV₁ - trV₂)) ^ 2 ≤ _
    nlinarith [sq_nonneg (σ⁻¹ * ⟪zScore, ψ₁ - ψ₂⟫_ℝ + (trV₁ - trV₂))]
  linarith [hsq, ha, hb]

/-- Joint second-order Stein `L²` bound over `(G, δ, z)` on `steinJointMeasure` for two
M-estimators with losses `ρ₁, ρ₂` and ridge penalties `μ₁, μ₂ ≥ 0`. -/
theorem secondOrderStein_resid_diff_joint {n p : ℕ} (hn : 0 < n) {ρ₁ ρ₂ : ℝ → ℝ}
    (hρ₁ : AsLoss ρ₁) (hρ₂ : AsLoss ρ₂) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    {σ : ℝ} (hσ : 0 < σ)
    {φ : ℝ → ℝ} {B : ℝ} (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde]
    {h₁ h₂ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (hopt₁ : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ₁ μ₁ G ε') Set.univ (h₁ (G, ε')))
    (hopt₂ : ∀ G ε', IsMinOn (ridgeMEstimatorObj ρ₂ μ₂ G ε') Set.univ (h₂ (G, ε'))) :
    Integrable (fun q ↦ (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ q) ^ 2)
        (steinJointMeasure n p F_tilde φ) ∧
      ∫ q, (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ q) ^ 2 ∂(steinJointMeasure n p F_tilde φ) ≤
        (B * ((psiSupNorm ρ₁ + psiSupNorm ρ₂) / σ) ^ 2 + 4) * (n : ℝ) := by
  have herr_meas := measurable_steinJointErr hρ₁ hρ₂ hφ σ hμ₁ hμ₂ hm₁ hm₂ hopt₁ hopt₂
  let C_dom : ℝ := 2 * (σ⁻¹ * (Real.sqrt (n : ℝ) * (psiSupNorm ρ₁ + psiSupNorm ρ₂))) ^ 2
  let dom : (Fin n → ℝ) → ℝ := fun z ↦ C_dom * (∑ i : Fin n, deriv φ (z i) ^ 2) + 8 * (n : ℝ) ^ 2
  have hdom_z : Integrable dom (prodLogDensityMeasure n φ) :=
    ((integrable_sum_deriv_sq_prodLogDensity hφ hB).const_mul C_dom).add (integrable_const _)
  have hdom_δz : Integrable (fun pr : (Fin n → ℝ) × (Fin n → ℝ) ↦ dom pr.2)
      ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ)) :=
    hdom_z.comp_snd (Measure.pi fun _ : Fin n ↦ F_tilde)
  have hdom_Q : Integrable (fun q : Matrix (Fin n) (Fin p) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      dom q.2.2) (steinJointMeasure n p F_tilde φ) := by
    rw [steinJointMeasure]
    exact hdom_δz.comp_snd _
  have hint_Q : Integrable (fun q ↦ (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ q) ^ 2)
      (steinJointMeasure n p F_tilde φ) :=
    hdom_Q.mono' (herr_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact steinJointErr_sq_le hρ₁ hρ₂ hμ₁ hμ₂ hσ hopt₁ hopt₂ q)
  refine ⟨hint_Q, ?_⟩
  rw [steinJointMeasure, integral_prod _ hint_Q]
  have hG_bound : ∀ G : Matrix (Fin n) (Fin p) ℝ,
      ∫ pr : (Fin n → ℝ) × (Fin n → ℝ), (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ (G, pr)) ^ 2
        ∂((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ)) ≤
      (B * ((psiSupNorm ρ₁ + psiSupNorm ρ₂) / σ) ^ 2 + 4) * (n : ℝ) := fun G ↦ by
    have hG_int : Integrable
        (fun pr : (Fin n → ℝ) × (Fin n → ℝ) ↦ (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ (G, pr)) ^ 2)
        ((Measure.pi fun _ : Fin n ↦ F_tilde).prod (prodLogDensityMeasure n φ)) :=
      hdom_δz.mono' ((herr_meas.comp (measurable_const.prodMk measurable_id)).pow_const
        2).aestronglyMeasurable (ae_of_all _ fun pr ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact steinJointErr_sq_le hρ₁ hρ₂ hμ₁ hμ₂ hσ hopt₁ hopt₂ (G, pr))
    rw [integral_prod _ hG_int]
    have hinner : ∀ δ : Fin n → ℝ,
        ∫ z : Fin n → ℝ, (steinJointErr ρ₁ ρ₂ φ σ h₁ h₂ (G, (δ, z))) ^ 2
            ∂(prodLogDensityMeasure n φ) ≤
          (B * ((psiSupNorm ρ₁ + psiSupNorm ρ₂) / σ) ^ 2 + 4) * (n : ℝ) := fun δ ↦ by
      have hfix := secondOrderStein_resid_diff_fixed hn hρ₁ hρ₂ hμ₁ hμ₂ hσ hφ hB G
        (fun ε' ↦ hopt₁ G ε') (fun ε' ↦ hopt₂ G ε') (WithLp.toLp 2 δ)
      refine le_trans (le_of_eq ?_) hfix
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hε_eq : steinJointEps (p := p) σ (G, (δ, z)) =
          WithLp.toLp 2 δ + σ • WithLp.toLp 2 z := by
        ext i; simp [steinJointEps]
      dsimp only [steinJointErr]
      rw [hε_eq]
    exact (integral_mono hG_int.integral_prod_left (integrable_const _) hinner).trans_eq (by simp)
  exact (integral_mono hint_Q.integral_prod_left (integrable_const _) hG_bound).trans_eq (by simp)

end SteinTraceDiff

/-! ### 2. Jacobian Trace Difference (`lm:diff_V`, `main.tex:1555-1605`) -/

section TraceDifference

/-- Measure-preserving pull-back invariance for `IsLittleOP`. -/
theorem isLittleOP_comp_measurePreserving
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {Q : ∀ n, Measure (Ω₁ n)} {P : ∀ n, Measure (Ω₂ n)}
    {T : ∀ n, Ω₁ n → Ω₂ n} (hmp : ∀ n, MeasurePreserving (T n) (Q n) (P n))
    {Y : ∀ n, Ω₂ n → ℝ} (hY : ∀ n, Measurable (Y n)) {r : ℕ → ℝ} :
    IsLittleOP Q (fun n q ↦ Y n (T n q)) r ↔ IsLittleOP P Y r := by
  rw [isLittleOP_def, isLittleOP_def]
  refine forall₂_congr fun δ _ ↦ ?_
  have heq (n : ℕ) : (Q n).real {q | δ * |r n| < |Y n (T n q)|} =
      (P n).real {x | δ * |r n| < |Y n x|} := by
    have hs : MeasurableSet {x : Ω₂ n | δ * |r n| < |Y n x|} :=
      measurableSet_lt measurable_const (hY n).norm
    have hpre : (T n) ⁻¹' {x | δ * |r n| < |Y n x|} = {q | δ * |r n| < |Y n (T n q)|} := rfl
    rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hs.nullMeasurableSet]
  simp_rw [heq]

/-- Measure-preserving pull-back invariance for `IsBigOP`. -/
theorem isBigOP_comp_measurePreserving
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {Q : ∀ n, Measure (Ω₁ n)} {P : ∀ n, Measure (Ω₂ n)}
    {T : ∀ n, Ω₁ n → Ω₂ n} (hmp : ∀ n, MeasurePreserving (T n) (Q n) (P n))
    {Y : ∀ n, Ω₂ n → ℝ} (hY : ∀ n, Measurable (Y n)) {r : ℕ → ℝ} :
    IsBigOP Q (fun n q ↦ Y n (T n q)) r ↔ IsBigOP P Y r := by
  rw [isBigOP_def, isBigOP_def]
  refine forall₂_congr fun ε _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  have heq (n : ℕ) : (Q n).real {q | M * |r n| < |Y n (T n q)|} =
      (P n).real {x | M * |r n| < |Y n x|} := by
    have hs : MeasurableSet {x : Ω₂ n | M * |r n| < |Y n x|} :=
      measurableSet_lt measurable_const (hY n).norm
    have hpre : (T n) ⁻¹' {x | M * |r n| < |Y n x|} = {q | M * |r n| < |Y n (T n q)|} := rfl
    rw [Measure.real, Measure.real, ← hpre, (hmp n).measure_preimage hs.nullMeasurableSet]
  simp_rw [heq]

private lemma isLittleOP_of_isBigOP_of_tendsto_div
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Q : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (Q n)]
    {X : ∀ n, Ω n → ℝ} {r s : ℕ → ℝ}
    (hX : IsBigOP Q X r) (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hs : ∀ᶠ n in atTop, 0 < s n)
    (htend : Tendsto (fun n ↦ r n / s n) atTop (𝓝 0)) :
    IsLittleOP Q X s := by
  rw [isLittleOP_def]
  rw [isBigOP_def] at hX
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM, hevX⟩ := hX (ε / 2) (half_pos hε)
  have hm : Tendsto (fun n ↦ M * (r n / s n)) atTop (𝓝 0) := by
    simpa using htend.const_mul M
  have hrate : ∀ᶠ n in atTop, M * (r n / s n) ≤ δ := hm.eventually (Iic_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevX.and (hr.and (hs.and hrate)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hXn, hrn, hsn, hMn⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hle : M * |r n| ≤ δ * |s n| := by
    rw [abs_of_nonneg hrn, abs_of_pos hsn]
    calc M * r n = (M * (r n / s n)) * s n := by field_simp [hsn.ne']
      _ ≤ δ * s n := mul_le_mul_of_nonneg_right hMn hsn.le
  have hsub : {q | δ * |s n| < |X n q|} ⊆ {q | M * |r n| < |X n q|} :=
    fun q hq ↦ lt_of_le_of_lt hle hq
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    (lt_of_le_of_lt hXn (half_lt_self hε))

private lemma isLittleOP_norm_of_sq_rpow' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {a : ℝ}
    (hX : IsLittleOP P (fun n q ↦ (X n q) ^ 2) (fun n ↦ (n : ℝ) ^ a)) :
    IsLittleOP P X (fun n ↦ (n : ℝ) ^ (a / 2)) := by
  rw [isLittleOP_def] at hX ⊢
  intro δ hδ
  have h1 := hX (δ ^ 2) (sq_pos_of_pos hδ)
  have heq : ∀ᶠ n : ℕ in atTop,
      (P n).real {q | δ * |(n : ℝ) ^ (a / 2)| < |X n q|} =
        (P n).real {q | δ ^ 2 * |(n : ℝ) ^ a| < |(X n q) ^ 2|} := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hr1 : 0 ≤ (n : ℝ) ^ (a / 2) := Real.rpow_nonneg hn_nn _
    have hr2 : 0 ≤ (n : ℝ) ^ a := Real.rpow_nonneg hn_nn _
    have hsq : ((n : ℝ) ^ (a / 2)) ^ 2 = (n : ℝ) ^ a := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_nn]
      congr 1; norm_num
    congr 1; ext q
    simp only [mem_ofPred_eq, abs_of_nonneg hr1, abs_of_nonneg hr2]
    rw [abs_of_nonneg (sq_nonneg (X n q)), ← sq_abs (X n q)]
    have hpow := (sq_lt_sq₀ (mul_nonneg hδ.le hr1) (abs_nonneg (X n q))).symm
    rwa [mul_pow, hsq] at hpow
  exact h1.congr' (heq.mono fun _ h ↦ h.symm)

/-- `steinJointMeasure n p F_tilde φ` is a probability measure whenever `F_tilde` and
`logDensityMeasure φ` are probability measures. -/
theorem isProbabilityMeasure_steinJoint (n p : ℕ) (F_tilde : Measure ℝ)
    [IsProbabilityMeasure F_tilde] (φ : ℝ → ℝ) [IsProbabilityMeasure (logDensityMeasure φ)] :
    IsProbabilityMeasure (steinJointMeasure n p F_tilde φ) := by
  rw [steinJointMeasure]
  infer_instance

private lemma zScore_norm_isBigOP {p : ℕ → ℕ} {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde] :
    IsBigOP (fun n ↦ steinJointMeasure n (p n) F_tilde φ)
      (fun n q ↦ ‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) :
        EuclideanSpace ℝ (Fin n))‖)
      (fun n ↦ Real.sqrt (n : ℝ)) := by
  have : ∀ n, IsProbabilityMeasure (steinJointMeasure n (p n) F_tilde φ) := fun n ↦
    isProbabilityMeasure_steinJoint n (p n) F_tilde φ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hconc := (lem_phi_concentrates hφ hB).2
  rw [isBigOP_def]
  intro ε hε
  refine ⟨Real.sqrt (B + 1) + 1, by positivity, ?_⟩
  have hprob := hconc.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  filter_upwards [hprob, eventually_ge_atTop 1] with n hn_conc hn1
  have hn_pos : 0 < n := hn1
  let Good : Set (Fin n → ℝ) := {z | ∑ i : Fin n, deriv φ (z i) ^ 2 ≤ (n : ℝ) * (B + 1)}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ.differentiable_deriv_two.continuous.pow 2).measurable.comp (measurable_pi_apply i))
      measurable_const
  have hsub : {q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
        (Real.sqrt (B + 1) + 1) * |Real.sqrt (n : ℝ)| <
          |‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) : EuclideanSpace ℝ (Fin n))‖|} ⊆
      {q | q.2.2 ∈ Goodᶜ} := fun q hq ↦ by
    simp only [mem_ofPred_eq, mem_compl_iff, Good, not_le] at hq ⊢
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at hq
    have hlt : Real.sqrt ((n : ℝ) * (B + 1)) <
        ‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) : EuclideanSpace ℝ (Fin n))‖ := by
      calc Real.sqrt ((n : ℝ) * (B + 1))
          = Real.sqrt (B + 1) * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm]
        _ < (Real.sqrt (B + 1) + 1) * Real.sqrt (n : ℝ) :=
            mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))
        _ < _ := hq
    have hz_sq :
        ‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ∑ i : Fin n, deriv φ (q.2.2 i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hsq_lt := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity), hz_sq] at hsq_lt
  have hmp_z : MeasurePreserving
      (fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ q.2.2)
      (steinJointMeasure n (p n) F_tilde φ) (prodLogDensityMeasure n φ) :=
    measurePreserving_snd.comp measurePreserving_snd
  have hcompl_eq : (steinJointMeasure n (p n) F_tilde φ).real {q | q.2.2 ∈ Goodᶜ} =
      1 - (prodLogDensityMeasure n φ).real Good := by
    have hpre : (fun q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ q.2.2) ⁻¹'
        Goodᶜ = {q | q.2.2 ∈ Goodᶜ} := rfl
    rw [Measure.real, ← hpre, hmp_z.measure_preimage hGood_meas.compl.nullMeasurableSet,
      ← Measure.real, measureReal_compl hGood_meas, probReal_univ]
  have hmeas_q := measureReal_mono (μ := steinJointMeasure n (p n) F_tilde φ) hsub
    (measure_ne_top _ _)
  linarith [hmeas_q, hcompl_eq, hn_conc]

/-- On `steinJointMeasure`, `‖φ'(z)‖ / √n` is `O_P(1)`. -/
theorem zScore_div_sqrt_isBigOP {p : ℕ → ℕ} {φ : ℝ → ℝ} {B : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hB : ∀ x : ℝ, |deriv (deriv φ) x| ≤ B)
    [IsProbabilityMeasure (logDensityMeasure φ)]
    (F_tilde : Measure ℝ) [IsProbabilityMeasure F_tilde] :
    IsBigOP (fun n ↦ steinJointMeasure n (p n) F_tilde φ)
      (fun n q ↦ Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2) / Real.sqrt (n : ℝ))
      (fun _ ↦ 1) := by
  have hz := zScore_norm_isBigOP (p := p) hφ hB F_tilde
  rw [isBigOP_def] at hz ⊢
  intro δ hδ
  obtain ⟨M, hM, hev⟩ := hz δ hδ
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have heq : {q : Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
        M * |(1 : ℝ)| < |Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2) / Real.sqrt (n : ℝ)|} =
      {q | M * |Real.sqrt (n : ℝ)| <
        |‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) : EuclideanSpace ℝ (Fin n))‖|} := by
    ext q
    have hzn : ‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) :
        EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (∑ i : Fin n, deriv φ (q.2.2 i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [Real.norm_eq_abs, sq_abs]
    simp only [mem_ofPred_eq, abs_one, mul_one, hzn, abs_of_nonneg hrt_pos.le,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hrt_pos.le),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact lt_div_iff₀ hrt_pos
  rw [heq]
  exact hn

private lemma isBigOP_trV_sum {p : ℕ → ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {c : ℝ}
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))}
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n)
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    IsBigOP P (fun n q ↦ trV_μ n q + trV_0 n q) (fun n ↦ (n : ℝ)) := by
  intro μ P trV_μ trV_0
  refine isBigOP_of_eventually_ae_le (C := 2) (eventually_ge_atTop 1 |>.mono fun n hn ↦
    ae_of_all _ fun q ↦ ?_)
  have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
  have h1 : |trV_μ n q| ≤ (n : ℝ) := abs_ridgeJacobianTrace_le hρ hμ_pos q.1 q.2
  have h2 : |trV_0 n q| ≤ (n : ℝ) :=
    abs_unregJacobianTrace_le hρ (fun G ε' ↦ hopt n (G, ε')) q.1 q.2
  calc |trV_μ n q + trV_0 n q| ≤ |trV_μ n q| + |trV_0 n q| := abs_add_le _ _
    _ ≤ (n : ℝ) + (n : ℝ) := add_le_add h1 h2
    _ = 2 * |(n : ℝ)| := by rw [abs_of_nonneg (Nat.cast_nonneg n)]; ring

/-- Difference of squares of smoothed and unregularized Jacobian traces from linear rate
`n ^ a` to `n ^ b` (`a + 1 = b`). -/
theorem trV_sq_diff_isLittleOP {p : ℕ → ℕ} {ρ : ℝ → ℝ} (hρ : AsLoss ρ) {c a b : ℝ}
    (hab : a + 1 = b)
    {P_ε : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))} [∀ n, IsProbabilityMeasure (P_ε n)]
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q))
    (hdiff : IsLittleOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2 -
        jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2)
      (fun n ↦ (n : ℝ) ^ a)) :
    IsLittleOP (fun n ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod (P_ε n))
      (fun n q ↦ (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ ((n : ℝ) ^ (-c)) q.1 ε'))) q.2) ^ 2 -
        (jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
          (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2) ^ 2)
      (fun n ↦ (n : ℝ) ^ b) := by
  have hsum_big := isBigOP_trV_sum hρ (c := c) (P_ε := P_ε) hopt
  have hprod_sq := hdiff.mul_isBigOP hsum_big
  rw [isLittleOP_def] at hprod_sq ⊢
  intro δ hδ
  refine (hprod_sq δ hδ).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrate : (n : ℝ) ^ a * (n : ℝ) = (n : ℝ) ^ b := by
    calc (n : ℝ) ^ a * (n : ℝ) = (n : ℝ) ^ a * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (a + 1) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ b := by rw [hab]
  congr 1; ext q
  have hsq_eq : ∀ u v : ℝ, (u - v) * (u + v) = u ^ 2 - v ^ 2 := fun u v ↦ by ring
  dsimp only [mem_ofPred_eq]
  rw [hrate, hsq_eq]

/-- **Consistency of the smoothed Jacobian trace difference (`\label{lm:diff_V}`,
`main.tex:1555-1605`)**: under `0 < γ < 1`, `p n / n → γ`, `AsLoss ρ`,
`AsNoise F_eps F F_tilde φ`, `c ∈ (0, 1)`, and `μ n = n ^ (-c)`,
`trV_μ - trV_0 = o_P(n ^ (1 - c / 2))` and `(trV_μ) ^ 2 - (trV_0) ^ 2 = o_P(n ^ (2 - c / 2))`. -/
theorem lm_diff_V
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {p : ℕ → ℕ} (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (n : ℝ)) atTop (𝓝 γ))
    {ρ : ℝ → ℝ} (hρ : AsLoss ρ)
    {F_eps F F_tilde : Measure ℝ} {φ : ℝ → ℝ} (hnoise : AsNoise F_eps F F_tilde φ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {hHat : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (p n))}
    (hmeas : ∀ n : ℕ, Measurable (hHat n))
    (hopt : ∀ n q, IsMinOn (mEstimatorObj ρ q.1 q.2) Set.univ (hHat n q)) :
    let μ := fun n : ℕ ↦ (n : ℝ) ^ (-c)
    let P := fun n : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix n (p n)).prod
      (iidNoiseMeasure F_eps n)
    let trV_μ := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (ridgeMEstimator ρ (μ n) q.1 ε'))) q.2
    let trV_0 := fun n (q : Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      jacobianTrace (fun ε' ↦ vecMap (deriv ρ)
        (ε' - q.1.toEuclideanLin (hHat n (q.1, ε')))) q.2
    IsLittleOP P (fun n q ↦ trV_μ n q - trV_0 n q) (fun n ↦ (n : ℝ) ^ (1 - c / 2)) ∧
      IsLittleOP P (fun n q ↦ (trV_μ n q) ^ 2 - (trV_0 n q) ^ 2)
        (fun n ↦ (n : ℝ) ^ (2 - c / 2)) := by
  intro μ P trV_μ trV_0
  have : IsProbabilityMeasure F := hnoise.isProbF
  have : IsProbabilityMeasure F_tilde := hnoise.isProbTilde
  have : IsProbabilityMeasure F_eps := hnoise.isProbabilityMeasure_F_eps
  have : IsProbabilityMeasure (logDensityMeasure φ) := by
    rw [← hnoise.eq_logDensity]; exact hnoise.isProbF
  obtain ⟨B, -, hB⟩ := hnoise.exists_second_deriv_bound
  have hP_eq : ∀ n : ℕ,
      iidNoiseMeasure F_eps n = cgmtNoiseMeasure F_tilde (logDensityMeasure φ) 1 n := fun n ↦ by
    rw [hnoise.eq_conv, hnoise.eq_logDensity, iidNoiseMeasure_conv_eq_cgmtNoiseMeasure_one]
  let Q := fun n : ℕ ↦ steinJointMeasure n (p n) F_tilde φ
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦
    isProbabilityMeasure_steinJoint n (p n) F_tilde φ
  let splitMap : ∀ n : ℕ,
      Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) →
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) :=
    fun n q ↦ (q.1, steinJointEps 1 q)
  have hmp : ∀ n : ℕ, MeasurePreserving (splitMap n) (Q n) (P n) := fun n ↦ by
    dsimp [P, Q, steinJointMeasure, splitMap, steinJointEps]
    rw [hP_eq n]
    exact (MeasurePreserving.id _).prod (measurePreserving_cgmtNoise_split F_tilde φ 1 n)
  let h_μ : ∀ n, Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (p n)) :=
    fun n q ↦ ridgeMEstimator ρ (μ n) q.1 q.2
  let err : ∀ n : ℕ, Matrix (Fin n) (Fin (p n)) ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun n q ↦ steinJointErr ρ ρ φ 1 (h_μ n) (hHat n) q
  have hstein_joint : ∀ n ≥ 1,
      Integrable (fun q ↦ (err n q) ^ 2) (Q n) ∧
        ∫ q, (err n q) ^ 2 ∂(Q n) ≤ (B * (2 * psiSupNorm ρ / 1) ^ 2 + 4) * (n : ℝ) :=
    fun n hn ↦ by
      have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
      have hs := secondOrderStein_resid_diff_joint hn hρ hρ hμ_pos.le le_rfl one_pos
        hnoise.contDiff_phi hB F_tilde (measurable_ridgeMEstimator hn hρ hμ_pos) (hmeas n)
        (fun G ε' ↦ isMinOn_ridgeMEstimator hμ_pos hρ.convex hρ.differentiable G ε')
        (fun G ε' ↦ by
          simpa only [show ridgeMEstimatorObj ρ 0 G ε' = mEstimatorObj ρ G ε' from
            funext (ridgeMEstimatorObj_zero_mu ρ G ε')] using hopt n (G, ε'))
      simpa only [two_mul] using hs
  have herr_big : IsBigOP Q err (fun n ↦ Real.sqrt (n : ℝ)) := by
    refine isBigOP_of_eventually_second_moment_le (C := B * (2 * psiSupNorm ρ / 1) ^ 2 + 4)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hstein_joint n hn).1)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (hstein_joint n hn).2
  have herr_little : IsLittleOP Q err (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
    refine isLittleOP_of_isBigOP_of_tendsto_div herr_big
      (Eventually.of_forall fun n ↦ Real.sqrt_nonneg _)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) ?_
    have ht0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 - c) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (1 - c) / 2)).comp
        tendsto_natCast_atTop_atTop
    refine ht0.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    symm
    dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    congr 1; ring
  have hpsi_P := lm_psi_diff hγ0 hγ1 hp hρ hnoise hc0 hmeas
    (Eventually.of_forall fun n ↦ ae_of_all _ (hopt n))
  have hpsi_norm_P := isLittleOP_norm_of_sq_rpow' hpsi_P.1
  have hpsi_meas : ∀ n, Measurable (fun x :
      Matrix (Fin n) (Fin (p n)) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ‖vecMap (deriv ρ) (x.2 - x.1.toEuclideanLin (h_μ n x)) -
        vecMap (deriv ρ) (x.2 - x.1.toEuclideanLin (hHat n x))‖) := fun n ↦
    ((measurable_vecMap_resid hρ measurable_fst measurable_snd
        (measurable_ridgeMEstimator_nat hρ p c n)).sub
      (measurable_vecMap_resid hρ measurable_fst measurable_snd (hmeas n))).norm
  have hpsi_norm_Q := (isLittleOP_comp_measurePreserving hmp hpsi_meas).mpr hpsi_norm_P
  have hz_big := zScore_norm_isBigOP (p := p) hnoise.contDiff_phi hB F_tilde
  have hprod_little : IsLittleOP Q
      (fun n q ↦ ‖(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) :
          EuclideanSpace ℝ (Fin n))‖ *
        ‖vecMap (deriv ρ)
            ((splitMap n q).2 - (splitMap n q).1.toEuclideanLin (h_μ n (splitMap n q))) -
          vecMap (deriv ρ)
            ((splitMap n q).2 - (splitMap n q).1.toEuclideanLin (hHat n (splitMap n q)))‖)
      (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
    have hm := hz_big.mul_isLittleOP hpsi_norm_Q
    rw [isLittleOP_def] at hm ⊢
    intro δ hδ
    refine (hm δ hδ).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrate : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 - c) / 2) = (n : ℝ) ^ (1 - c / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; ring
    congr 1; ext q; simp [hrate, splitMap]
  have hinner_little : IsLittleOP Q
      (fun n q ↦ (1 : ℝ)⁻¹ * ⟪(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) :
          EuclideanSpace ℝ (Fin n)),
        vecMap (deriv ρ)
            ((splitMap n q).2 - (splitMap n q).1.toEuclideanLin (h_μ n (splitMap n q))) -
          vecMap (deriv ρ)
            ((splitMap n q).2 - (splitMap n q).1.toEuclideanLin (hHat n (splitMap n q)))⟫_ℝ)
      (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
    refine IsLittleOP.of_eventually_ae_le (Eventually.of_forall fun n ↦ ae_of_all _ fun q ↦ ?_)
      hprod_little
    rw [inv_one, one_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact abs_real_inner_le_norm _ _
  have hdiff_Q : IsLittleOP Q
      (fun n q ↦ trV_μ n (splitMap n q) - trV_0 n (splitMap n q))
      (fun n ↦ (n : ℝ) ^ (1 - c / 2)) := by
    have heq : (fun n q ↦ trV_μ n (splitMap n q) - trV_0 n (splitMap n q)) =
        fun n q ↦ (1 : ℝ)⁻¹ * ⟪(WithLp.toLp 2 (fun i : Fin n ↦ deriv φ (q.2.2 i)) :
            EuclideanSpace ℝ (Fin n)),
          vecMap (deriv ρ) ((splitMap n q).2 -
            (splitMap n q).1.toEuclideanLin (h_μ n (splitMap n q))) -
          vecMap (deriv ρ) ((splitMap n q).2 -
            (splitMap n q).1.toEuclideanLin (hHat n (splitMap n q)))⟫_ℝ - err n q := by
      funext n q
      dsimp only [err, steinJointErr, trV_μ, trV_0, h_μ, splitMap]
      ring
    rw [heq]
    exact hinner_little.sub herr_little
  have htr_meas : ∀ n, Measurable (fun q ↦ trV_μ n q - trV_0 n q) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.measurable
    · have hμ_pos : 0 < μ n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)
      exact (measurable_ridgeJacobianTrace hρ hμ_pos).sub
        (measurable_unregJacobianTrace hρ (hmeas n) fun G ε' ↦ hopt n (G, ε'))
  have hdiff_P := (isLittleOP_comp_measurePreserving hmp htr_meas).mp hdiff_Q
  exact ⟨hdiff_P, trV_sq_diff_isLittleOP hρ (by ring) hopt hdiff_P⟩

end TraceDifference

end Papers.arxiv_2312_13257

end
