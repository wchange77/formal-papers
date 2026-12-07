module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "No-Harm Physics-Informed
   Inverse Learning with Residual-Calibrated Uncertainty", arXiv:2606.07153 (v1),
   https://arxiv.org/abs/2606.07153v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2606_07153.NoHarm
public import Papers.arxiv_2606_07153.Residuals
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Optimization Residual, Linear PDE Stability, Validation Metrics, and Concrete Witnesses

Formalization of Section 7, Appendix A.6, and the linear PDE conditional-stability setup and
validation metrics of Section 8.1 of Ronald Katende, *No-Harm Physics-Informed Inverse Learning
with Residual-Calibrated Uncertainty* (`arXiv:2606.07153v1`), together with concrete
non-degenerate intended-domain joint witnesses on the discrete 1D Dirichlet Laplacian Poisson
inverse source problem under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_07153.HasLocalOptErrorBound`: local optimization error bound
  `Metric.infDist θ θStar ≤ cOpt * optResidual L θ` on a neighbourhood `𝒱 ∈ 𝓝 θHat` with
  respect to a nonempty stationary set `θStar` (`∀ θ ∈ θStar, HasGradientAt L 0 θ`).
- `Papers.arxiv_2606_07153.opt_distance_bound`: distance-to-stationarity bound
  `Metric.infDist θHat θStar ≤ cOpt * optResidual L θHat`.
- `Papers.arxiv_2606_07153.opt_contribution_lower_bound`,
  `Papers.arxiv_2606_07153.opt_distance_le_totalResidualCertificate`: lower bound on the
  optimization contribution `α_opt * r_opt(θHat)` and on the total residual certificate `η`.
- `Papers.arxiv_2606_07153.stopping_rule_opt_distance_bound`: distance-to-stationarity control
  `Metric.infDist θHat θStar ≤ (cOpt / αOpt) * τCert` under the practical stopping rule.
- `Papers.arxiv_2606_07153.linear_inverse_conditional_stability_pde_consistent`,
  `Papers.arxiv_2606_07153.linear_inverse_conditional_stability`: conditional Lipschitz inverse
  stability (`p = 1`) for linear PDE inverse problems `K u = B c` with observation map
  `F = H K⁻¹ B`, both on the PDE-consistent manifold and on `Set.univ`.
- `Papers.arxiv_2606_07153.quadLoss`, `Papers.arxiv_2606_07153.hasGradientAt_quadLoss`,
  `Papers.arxiv_2606_07153.optResidual_quadLoss`,
  `Papers.arxiv_2606_07153.hasLocalOptErrorBound_quadLoss`: explicit Hilbert-space quadratic
  training loss satisfying the local optimization error bound with sharp constant `1`.
- `Papers.arxiv_2606_07153.relativeError`,
  `Papers.arxiv_2606_07153.relativeError_le_uncertaintyRadius_div`: Section 8.1 relative
  reconstruction error `‖qHat - q†‖ / ‖q†‖` and its a posteriori upper bound.
- `Papers.arxiv_2606_07153.radiusSharpnessRatio`,
  `Papers.arxiv_2606_07153.one_le_radiusSharpnessRatio`: Section 8.1 radius sharpness ratio
  `R_δ^op / ‖qHat - q†‖` and its unit lower bound under valid certification.
- `Papers.arxiv_2606_07153.coverageIndicator`,
  `Papers.arxiv_2606_07153.coverageIndicator_eq_one_iff`,
  `Papers.arxiv_2606_07153.coverageIndicator_eq_zero_iff`,
  `Papers.arxiv_2606_07153.coverageIndicator_eq_one_of_certified`,
  `Papers.arxiv_2606_07153.coverageIndicator_eq_one_of_operational`: Section 8.1 hindsight
  certificate coverage indicator and guaranteed coverage under conditional stability.
- `Papers.arxiv_2606_07153.poisson1DOperator`,
  `Papers.arxiv_2606_07153.poisson1D_joint_intended_domain_witness`: concrete non-degenerate
  intended-domain witness on `EuclideanSpace ℝ (Fin 2)` using
  `Matrix.dirichletLaplacian1D 2 (1/3)` verifying jointly observation noise, conditional
  stability, a posteriori error control, certified containment, no-harm dominance and strict
  no-harm accept/reject decisions, and optimization stopping-rule distance control.

## Source correspondence

From `arxiv_final_copy.tex` (`arXiv:2606.07153v1`):

- Assumption 3, Eq. (7.2) (`arxiv_final_copy.tex:1172–1183`): `HasLocalOptErrorBound`,
  `hasLocalOptErrorBound_iff`.
- Proposition 1, Eq. (7.3) (`arxiv_final_copy.tex:1187–1197`) and Appendix A.6
  (`arxiv_final_copy.tex:2098–2137`): `opt_distance_bound`, `opt_contribution_lower_bound`,
  `opt_distance_le_totalResidualCertificate`.
- Eq. (7.4) (`arxiv_final_copy.tex:1206–1217`): `stopping_rule_opt_distance_bound`.
- Section 8.1, Eq. (8.1) (`arxiv_final_copy.tex:1225–1277`):
  `linear_inverse_conditional_stability_pde_consistent`,
  `linear_inverse_conditional_stability`, `relativeError`, `relativeError_nonneg`,
  `relativeError_le_uncertaintyRadius_div`, `radiusSharpnessRatio`,
  `one_le_radiusSharpnessRatio`, `coverageIndicator`, `coverageIndicator_eq_one_iff`,
  `coverageIndicator_eq_zero_iff`, `coverageIndicator_eq_one_of_certified`,
  `coverageIndicator_eq_one_of_operational`, `poisson1D_joint_intended_domain_witness`.

## Formalization Notes

None for Section 7, Appendix A.6, or the validation setup and metrics of Section 8.1.
-/

public section

namespace Papers.arxiv_2606_07153

open scoped Topology

/-! ### 1. Local Optimization Error Bound and Practical Stopping Rule -/

section OptimizationResidual

variable {X Q Y Z B₀ Θ : Type*}

/-- Local optimization error bound around a computed parameter `θHat` with respect to a nonempty
stationary set `θStar` (`∀ θ ∈ θStar, HasGradientAt L 0 θ`) and constant `cOpt > 0`: on a
neighbourhood `𝒱 ∈ 𝓝 θHat`, every `θ ∈ 𝒱` satisfies
`Metric.infDist θ θStar ≤ cOpt * optResidual L θ`. -/
def HasLocalOptErrorBound [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (θHat : Θ) (𝒱 θStar : Set Θ) (cOpt : ℝ) : Prop :=
  𝒱 ∈ 𝓝 θHat ∧ 0 < cOpt ∧ θStar.Nonempty ∧ (∀ θ ∈ θStar, HasGradientAt L 0 θ) ∧
    ∀ θ ∈ 𝒱, Metric.infDist θ θStar ≤ cOpt * optResidual L θ

/-- Unfolding characterization of `HasLocalOptErrorBound`. -/
@[simp]
theorem hasLocalOptErrorBound_iff [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (θHat : Θ) (𝒱 θStar : Set Θ) (cOpt : ℝ) :
    HasLocalOptErrorBound L θHat 𝒱 θStar cOpt ↔
      𝒱 ∈ 𝓝 θHat ∧ 0 < cOpt ∧ θStar.Nonempty ∧ (∀ θ ∈ θStar, HasGradientAt L 0 θ) ∧
        ∀ θ ∈ 𝒱, Metric.infDist θ θStar ≤ cOpt * optResidual L θ :=
  Iff.rfl

/-- **Optimization distance bound**: under the local optimization error bound around `θHat`, the
distance from `θHat` to the stationary set `θStar` satisfies
`Metric.infDist θHat θStar ≤ cOpt * optResidual L θHat`. -/
theorem opt_distance_bound [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {L : Θ → ℝ} {θHat : Θ} {𝒱 θStar : Set Θ} {cOpt : ℝ}
    (hopt : HasLocalOptErrorBound L θHat 𝒱 θStar cOpt) :
    Metric.infDist θHat θStar ≤ cOpt * optResidual L θHat := by
  rcases (hasLocalOptErrorBound_iff L θHat 𝒱 θStar cOpt).mp hopt with ⟨h𝒱, _, _, _, hbound⟩
  exact hbound θHat (mem_of_mem_nhds h𝒱)

/-- **Optimization contribution lower bound**: under the local optimization error bound and
`0 ≤ αOpt`, the weighted optimization term `αOpt * r_opt(θHat)` lower-bounds
`(αOpt / cOpt) * dist(θHat, Θ★)`. -/
theorem opt_contribution_lower_bound [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] {L : Θ → ℝ} {θHat : Θ} {𝒱 θStar : Set Θ} {cOpt αOpt : ℝ}
    (hopt : HasLocalOptErrorBound L θHat 𝒱 θStar cOpt) (hα : 0 ≤ αOpt) :
    (αOpt / cOpt) * Metric.infDist θHat θStar ≤ αOpt * optResidual L θHat := by
  have hc : 0 < cOpt := ((hasLocalOptErrorBound_iff L θHat 𝒱 θStar cOpt).mp hopt).2.1
  have hdist : Metric.infDist θHat θStar ≤ cOpt * optResidual L θHat := opt_distance_bound hopt
  have hdiv : Metric.infDist θHat θStar / cOpt ≤ optResidual L θHat :=
    (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hdist)
  calc
    (αOpt / cOpt) * Metric.infDist θHat θStar = αOpt * (Metric.infDist θHat θStar / cOpt) := by
      ring
    _ ≤ αOpt * optResidual L θHat := mul_le_mul_of_nonneg_left hdiv hα

/-- Under the local optimization error bound and nonnegative scaling weights `αPde`, `αBc`,
`αOpt`, the total residual certificate `η(u, q, θHat)` lower-bounds
`(αOpt / cOpt) * dist(θHat, Θ★)`. -/
theorem opt_distance_le_totalResidualCertificate [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {L : Θ → ℝ} {yδ : Y}
    {αPde αBc αOpt cOpt : ℝ} {u : X} {q : Q} {θHat : Θ} {𝒱 θStar : Set Θ}
    (hopt : HasLocalOptErrorBound L θHat 𝒱 θStar cOpt)
    (hPde : 0 ≤ αPde) (hBc : 0 ≤ αBc) (hOpt : 0 ≤ αOpt) :
    (αOpt / cOpt) * Metric.infDist θHat θStar ≤
      totalResidualCertificate H N B L yδ αPde αBc αOpt u q θHat := by
  have h1 : (αOpt / cOpt) * Metric.infDist θHat θStar ≤ αOpt * optResidual L θHat :=
    opt_contribution_lower_bound hopt hOpt
  have hdata : 0 ≤ dataResidual H yδ u := dataResidual_nonneg H yδ u
  have hpde : 0 ≤ αPde * pdeResidual N u q := mul_nonneg hPde (pdeResidual_nonneg N u q)
  have hbc : 0 ≤ αBc * bcResidual B u q := mul_nonneg hBc (bcResidual_nonneg B u q)
  rw [totalResidualCertificate_def]
  linarith

/-- **Practical stopping rule optimization control**: if `(u, q, θHat)` is residual-certified at
tolerance `τCert` with `0 ≤ αPde`, `0 ≤ αBc`, and `0 < αOpt`, then under the local optimization
error bound the stationary distance satisfies `dist(θHat, Θ★) ≤ (cOpt / αOpt) * τCert`. -/
theorem stopping_rule_opt_distance_bound [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {L : Θ → ℝ} {yδ : Y}
    {αPde αBc αOpt τCert cOpt : ℝ} {u : X} {q : Q} {θHat : Θ} {𝒱 θStar : Set Θ}
    (hopt : HasLocalOptErrorBound L θHat 𝒱 θStar cOpt)
    (hcert : IsResidualCertified H N B L yδ αPde αBc αOpt τCert u q θHat)
    (hPde : 0 ≤ αPde) (hBc : 0 ≤ αBc) (hOpt : 0 < αOpt) :
    Metric.infDist θHat θStar ≤ (cOpt / αOpt) * τCert := by
  have hc : 0 < cOpt := ((hasLocalOptErrorBound_iff L θHat 𝒱 θStar cOpt).mp hopt).2.1
  have htot : totalResidualCertificate H N B L yδ αPde αBc αOpt u q θHat ≤ τCert :=
    ((isResidualCertified_iff H N B L yδ αPde αBc αOpt τCert u q θHat).mp hcert).2
  have hlow :
      (αOpt / cOpt) * Metric.infDist θHat θStar ≤
        totalResidualCertificate H N B L yδ αPde αBc αOpt u q θHat :=
    opt_distance_le_totalResidualCertificate hopt hPde hBc hOpt.le
  have hle : (αOpt / cOpt) * Metric.infDist θHat θStar ≤ τCert := hlow.trans htot
  have hpos : 0 < cOpt / αOpt := div_pos hc hOpt
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  have hcancel : (cOpt / αOpt) * ((αOpt / cOpt) * Metric.infDist θHat θStar) =
      Metric.infDist θHat θStar := by
    field_simp [hc.ne', hOpt.ne']
  simpa [hcancel] using hmul

end OptimizationResidual

/-! ### 2. Linear PDE Inverse Problem Conditional Stability -/

section LinearPDEStability

variable {Eu Eq Ey : Type*}
  [SeminormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  [SeminormedAddCommGroup Eq] [NormedSpace ℝ Eq]
  [SeminormedAddCommGroup Ey] [NormedSpace ℝ Ey]

/-- Conditional Lipschitz stability (`p = 1`) on the PDE-consistent admissible manifold
`{(u, c) | K u = B c}` for a linear PDE inverse problem with invertible forward operator
`K : Eu ≃L[ℝ] Eu`, source basis map `Bbasis : Eq →L[ℝ] Eu`, observation map `H : Eu →L[ℝ] Ey`,
and observation-to-parameter map `F = H ∘ K⁻¹ ∘ Bbasis` bounded below by `σMin > 0`. -/
theorem linear_inverse_conditional_stability_pde_consistent
    (K : Eu ≃L[ℝ] Eu) (Bbasis : Eq →L[ℝ] Eu) (H : Eu →L[ℝ] Ey)
    {σMin : ℝ} (hσ : 0 < σMin)
    (hF : ∀ c : Eq, σMin * ‖c‖ ≤ ‖(H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) c‖)
    {uExact : Eu} {qExact : Eq} (hexact : K uExact = Bbasis qExact) :
    HasConditionalStability H (fun u c ↦ K u - Bbasis c) (fun _ _ ↦ (0 : ℝ))
      uExact qExact σMin⁻¹ 1 {p : Eu × Eq | K p.1 = Bbasis p.2} := by
  rw [hasConditionalStability_iff]
  refine ⟨inv_pos.mpr hσ, by norm_num, le_rfl, ?_⟩
  intro u c huc
  have huEq : K u = Bbasis c := huc
  have hdiffU : u - uExact = K.symm (Bbasis (c - qExact)) := by
    apply K.injective
    calc
      K (u - uExact) = K u - K uExact := map_sub K u uExact
      _ = Bbasis c - Bbasis qExact := by rw [huEq, hexact]
      _ = Bbasis (c - qExact) := (map_sub Bbasis c qExact).symm
      _ = K (K.symm (Bbasis (c - qExact))) := (K.apply_symm_apply _).symm
  have hFc :
      (H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) (c - qExact) = H u - H uExact := by
    calc
      (H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) (c - qExact)
          = H (K.symm (Bbasis (c - qExact))) := rfl
      _ = H (u - uExact) := by rw [← hdiffU]
      _ = H u - H uExact := map_sub H u uExact
  have hlower : σMin * ‖c - qExact‖ ≤ ‖H u - H uExact‖ := by
    simpa [hFc] using hF (c - qExact)
  have hinv : ‖c - qExact‖ ≤ σMin⁻¹ * ‖H u - H uExact‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlower (inv_pos.mpr hσ).le
    have hcancel : σMin⁻¹ * (σMin * ‖c - qExact‖) = ‖c - qExact‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
    simpa [hcancel] using hmul
  have hpde : 0 ≤ ‖K u - Bbasis c‖ := norm_nonneg _
  rw [Real.rpow_one, norm_zero, add_zero]
  exact hinv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpde) (inv_pos.mpr hσ).le)

/-- Unconstrained conditional Lipschitz stability (`p = 1`) on `Set.univ` allowing nonzero PDE
residuals `r = K u - B c`: under the lower bound `σMin * ‖c‖ ≤ ‖(H ∘ K⁻¹ ∘ Bbasis) c‖`, the
stability constant is `max 1 ‖H ∘ K⁻¹‖ / σMin`. -/
theorem linear_inverse_conditional_stability
    (K : Eu ≃L[ℝ] Eu) (Bbasis : Eq →L[ℝ] Eu) (H : Eu →L[ℝ] Ey)
    {σMin : ℝ} (hσ : 0 < σMin)
    (hF : ∀ c : Eq, σMin * ‖c‖ ≤ ‖(H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) c‖)
    {uExact : Eu} {qExact : Eq} (hexact : K uExact = Bbasis qExact) :
    HasConditionalStability H (fun u c ↦ K u - Bbasis c) (fun _ _ ↦ (0 : ℝ))
      uExact qExact (max 1 ‖H.comp K.symm.toContinuousLinearMap‖ / σMin) 1 Set.univ := by
  set M : ℝ := max 1 ‖H.comp K.symm.toContinuousLinearMap‖
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMop : ‖H.comp K.symm.toContinuousLinearMap‖ ≤ M := le_max_right _ _
  rw [hasConditionalStability_iff]
  refine ⟨div_pos hMpos hσ, by norm_num, le_rfl, ?_⟩
  intro u c _
  have hdiffU : u - uExact - K.symm (K u - Bbasis c) = K.symm (Bbasis (c - qExact)) := by
    apply K.injective
    calc
      K (u - uExact - K.symm (K u - Bbasis c))
          = K u - K uExact - K (K.symm (K u - Bbasis c)) := by
            rw [map_sub, map_sub]
      _ = K u - Bbasis qExact - (K u - Bbasis c) := by
            rw [hexact, K.apply_symm_apply]
      _ = Bbasis c - Bbasis qExact := by abel
      _ = Bbasis (c - qExact) := (map_sub Bbasis c qExact).symm
      _ = K (K.symm (Bbasis (c - qExact))) := (K.apply_symm_apply _).symm
  have hFc :
      (H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) (c - qExact) =
        (H u - H uExact) - (H.comp K.symm.toContinuousLinearMap) (K u - Bbasis c) := by
    calc
      (H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) (c - qExact)
          = H (K.symm (Bbasis (c - qExact))) := rfl
      _ = H (u - uExact - K.symm (K u - Bbasis c)) := by rw [← hdiffU]
      _ = (H u - H uExact) - (H.comp K.symm.toContinuousLinearMap) (K u - Bbasis c) := by
            rw [map_sub, map_sub]
            rfl
  have hnormFc :
      ‖(H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) (c - qExact)‖ ≤
        ‖H u - H uExact‖ + ‖H.comp K.symm.toContinuousLinearMap‖ * ‖K u - Bbasis c‖ := by
    rw [hFc]
    calc
      ‖(H u - H uExact) - (H.comp K.symm.toContinuousLinearMap) (K u - Bbasis c)‖
          ≤ ‖H u - H uExact‖ + ‖(H.comp K.symm.toContinuousLinearMap) (K u - Bbasis c)‖ :=
            norm_sub_le _ _
      _ ≤ ‖H u - H uExact‖ + ‖H.comp K.symm.toContinuousLinearMap‖ * ‖K u - Bbasis c‖ :=
            add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
  have hMsum :
      ‖H u - H uExact‖ + ‖H.comp K.symm.toContinuousLinearMap‖ * ‖K u - Bbasis c‖ ≤
        M * (‖H u - H uExact‖ + ‖K u - Bbasis c‖) := by
    have h1 : ‖H u - H uExact‖ ≤ M * ‖H u - H uExact‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hM1
    have h2 :
        ‖H.comp K.symm.toContinuousLinearMap‖ * ‖K u - Bbasis c‖ ≤ M * ‖K u - Bbasis c‖ :=
      mul_le_mul_of_nonneg_right hMop (norm_nonneg _)
    linarith
  have hlower : σMin * ‖c - qExact‖ ≤ M * (‖H u - H uExact‖ + ‖K u - Bbasis c‖) :=
    (hF (c - qExact)).trans (hnormFc.trans hMsum)
  rw [Real.rpow_one, norm_zero, add_zero]
  have hdiv : ‖c - qExact‖ ≤ (M / σMin) * (‖H u - H uExact‖ + ‖K u - Bbasis c‖) := by
    have hmul := mul_le_mul_of_nonneg_left hlower (inv_pos.mpr hσ).le
    have hcancel : σMin⁻¹ * (σMin * ‖c - qExact‖) = ‖c - qExact‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
    have hrhs : σMin⁻¹ * (M * (‖H u - H uExact‖ + ‖K u - Bbasis c‖)) =
        (M / σMin) * (‖H u - H uExact‖ + ‖K u - Bbasis c‖) := by
      ring
    simpa [hcancel, hrhs] using hmul
  exact hdiv

end LinearPDEStability

/-! ### 3. Quadratic Training Loss Witness -/

section QuadraticLoss

variable {Θ : Type*} [NormedAddCommGroup Θ]

/-- Half-squared-distance quadratic loss `L(θ) = (1 / 2) * ‖θ - θ★‖^2` on a real Hilbert space. -/
noncomputable def quadLoss (θStarPt : Θ) (θ : Θ) : ℝ :=
  (1 / 2 : ℝ) * ‖θ - θStarPt‖ ^ 2

/-- Definitional equation for `quadLoss`. -/
theorem quadLoss_def (θStarPt θ : Θ) :
    quadLoss θStarPt θ = (1 / 2 : ℝ) * ‖θ - θStarPt‖ ^ 2 := by
  rfl

variable [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- The Fréchet gradient of `quadLoss θStarPt` at `θ` is `θ - θStarPt`. -/
theorem hasGradientAt_quadLoss (θStarPt θ : Θ) :
    HasGradientAt (quadLoss θStarPt) (θ - θStarPt) θ := by
  have hsub : HasFDerivAt (fun x : Θ ↦ x - θStarPt) (ContinuousLinearMap.id ℝ Θ) θ :=
    (hasFDerivAt_id θ).sub_const θStarPt
  have hsq : HasFDerivAt (fun x : Θ ↦ ‖x - θStarPt‖ ^ 2)
      (2 • (innerSL ℝ (θ - θStarPt)).comp (ContinuousLinearMap.id ℝ Θ)) θ :=
    hsub.norm_sq
  have hscaled : HasFDerivAt (fun x : Θ ↦ (1 / 2 : ℝ) * ‖x - θStarPt‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (θ - θStarPt)).comp (ContinuousLinearMap.id ℝ Θ))) θ :=
    hsq.const_mul (1 / 2 : ℝ)
  have hL : (fun x : Θ ↦ (1 / 2 : ℝ) * ‖x - θStarPt‖ ^ 2) = quadLoss θStarPt := by
    ext x
    rw [quadLoss_def]
  rw [hasGradientAt_iff_hasFDerivAt, ← hL]
  convert hscaled using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- The optimization residual of `quadLoss θStarPt` at `θ` equals `‖θ - θStarPt‖`. -/
@[simp]
theorem optResidual_quadLoss (θStarPt θ : Θ) :
    optResidual (quadLoss θStarPt) θ = ‖θ - θStarPt‖ :=
  optResidual_eq_norm_of_hasGradientAt (hasGradientAt_quadLoss θStarPt θ)

/-- The quadratic loss `quadLoss θStarPt` globally satisfies the local optimization error bound
with `𝒱 = Set.univ`, stationary set `{θStarPt}`, and sharp constant `cOpt = 1`. -/
theorem hasLocalOptErrorBound_quadLoss (θStarPt θHat : Θ) :
    HasLocalOptErrorBound (quadLoss θStarPt) θHat Set.univ {θStarPt} 1 := by
  rw [hasLocalOptErrorBound_iff]
  refine ⟨Filter.univ_mem, by norm_num, ⟨θStarPt, rfl⟩, ?_, ?_⟩
  · intro θ hθ
    rw [Set.mem_singleton_iff.mp hθ]
    simpa only [sub_self] using hasGradientAt_quadLoss θStarPt θStarPt
  · intro θ _
    rw [Metric.infDist_singleton, dist_eq_norm, one_mul, optResidual_quadLoss]

end QuadraticLoss

/-! ### 4. Validation Protocol Metrics (Section 8.1) -/

section ValidationMetrics

variable {X Q Y Z B₀ : Type*}

/-- Relative parameter reconstruction error `‖qHat - q†‖ / ‖q†‖` reported in Section 8.1. -/
noncomputable def relativeError [SeminormedAddCommGroup Q] (qExact qHat : Q) : ℝ :=
  ‖qHat - qExact‖ / ‖qExact‖

/-- Definitional equation for `relativeError`. -/
theorem relativeError_def [SeminormedAddCommGroup Q] (qExact qHat : Q) :
    relativeError qExact qHat = ‖qHat - qExact‖ / ‖qExact‖ := by
  rfl

/-- The relative reconstruction error is always nonnegative. -/
@[simp]
theorem relativeError_nonneg [SeminormedAddCommGroup Q] (qExact qHat : Q) :
    0 ≤ relativeError qExact qHat :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- A posteriori upper bound on the relative reconstruction error under additive observation
noise, conditional inverse stability, and nonzero exact parameter `q† ≠ 0` on a normed space. -/
theorem relativeError_le_uncertaintyRadius_div [NormedAddCommGroup Q]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    (hq : qExact ≠ 0) {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) :
    relativeError qExact qHat ≤
      uncertaintyRadius H N B yδ cStab p δ uHat qHat / ‖qExact‖ := by
  rw [relativeError_def]
  exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hq)).mpr
    (norm_sub_le_uncertaintyRadius hobs hstab hadm)

/-- Radius sharpness ratio `R_δ^op / ‖qHat - q†‖` measuring how conservative a certified radius
`rOp` is relative to the observed reconstruction error (Section 8.1). -/
noncomputable def radiusSharpnessRatio [SeminormedAddCommGroup Q] (qExact qHat : Q)
    (rOp : ℝ) : ℝ :=
  rOp / ‖qHat - qExact‖

/-- Definitional equation for `radiusSharpnessRatio`. -/
theorem radiusSharpnessRatio_def [SeminormedAddCommGroup Q] (qExact qHat : Q) (rOp : ℝ) :
    radiusSharpnessRatio qExact qHat rOp = rOp / ‖qHat - qExact‖ := by
  rfl

/-- The radius sharpness ratio is nonnegative whenever `0 ≤ rOp`. -/
theorem radiusSharpnessRatio_nonneg [SeminormedAddCommGroup Q] (qExact qHat : Q) {rOp : ℝ}
    (hr : 0 ≤ rOp) :
    0 ≤ radiusSharpnessRatio qExact qHat rOp :=
  div_nonneg hr (norm_nonneg _)

/-- When the reconstruction error is strictly positive and certified by `rOp`
(`‖qHat - q†‖ ≤ rOp`), the radius sharpness ratio is at least `1`. -/
theorem one_le_radiusSharpnessRatio [SeminormedAddCommGroup Q] {qExact qHat : Q} {rOp : ℝ}
    (herr : 0 < ‖qHat - qExact‖) (hcov : ‖qHat - qExact‖ ≤ rOp) :
    1 ≤ radiusSharpnessRatio qExact qHat rOp := by
  rw [radiusSharpnessRatio_def]
  exact (one_le_div herr).mpr hcov

/-- Certificate coverage indicator from Section 8.1: equals `1` when the certified radius `rOp`
is at least as large as the observed error `‖qHat - q†‖`, and `0` otherwise. -/
noncomputable def coverageIndicator [SeminormedAddCommGroup Q] (qExact qHat : Q)
    (rOp : ℝ) : ℕ := by
  classical
  exact if ‖qHat - qExact‖ ≤ rOp then 1 else 0

/-- Definitional equation for `coverageIndicator`. -/
theorem coverageIndicator_def [SeminormedAddCommGroup Q] (qExact qHat : Q) (rOp : ℝ) :
    coverageIndicator qExact qHat rOp =
      @ite ℕ (‖qHat - qExact‖ ≤ rOp) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Characterization of when the hindsight coverage indicator equals `1`. -/
@[simp]
theorem coverageIndicator_eq_one_iff [SeminormedAddCommGroup Q] (qExact qHat : Q) (rOp : ℝ) :
    coverageIndicator qExact qHat rOp = 1 ↔ ‖qHat - qExact‖ ≤ rOp := by
  rw [coverageIndicator_def]
  split_ifs with h <;> simp [h]

/-- Characterization of when the hindsight coverage indicator equals `0`. -/
@[simp]
theorem coverageIndicator_eq_zero_iff [SeminormedAddCommGroup Q] (qExact qHat : Q) (rOp : ℝ) :
    coverageIndicator qExact qHat rOp = 0 ↔ rOp < ‖qHat - qExact‖ := by
  rw [coverageIndicator_def]
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

/-- Under the observation noise model and conditional inverse stability, every admissible
reconstruction `(uHat, qHat) ∈ A` achieves coverage indicator `1` with respect to the
theoretical uncertainty radius `uncertaintyRadius`. -/
theorem coverageIndicator_eq_one_of_certified [SeminormedAddCommGroup Q]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) :
    coverageIndicator qExact qHat (uncertaintyRadius H N B yδ cStab p δ uHat qHat) = 1 :=
  (coverageIndicator_eq_one_iff qExact qHat _).mpr
    (norm_sub_le_uncertaintyRadius hobs hstab hadm)

/-- Under the observation noise model, conditional inverse stability, and weights `1 ≤ α_pde`,
`1 ≤ α_bc`, `0 ≤ α_opt`, every admissible reconstruction achieves coverage indicator `1` with
respect to the operational radius `operationalRadius`. -/
theorem coverageIndicator_eq_one_of_operational {Θ : Type*} [SeminormedAddCommGroup Q]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {L : Θ → ℝ} {uExact : X} {qExact : Q}
    {yδ : Y} {cStab p δ αPde αBc αOpt : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    (hPde : 1 ≤ αPde) (hBc : 1 ≤ αBc) (hOpt : 0 ≤ αOpt)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) (θHat : Θ) :
    coverageIndicator qExact qHat
      (operationalRadius H N B L yδ cStab p δ αPde αBc αOpt uHat qHat θHat) = 1 := by
  rcases (hasConditionalStability_iff H N B uExact qExact cStab p A).mp hstab with ⟨hc, hp, _, _⟩
  exact (coverageIndicator_eq_one_iff qExact qHat _).mpr
    ((norm_sub_le_uncertaintyRadius hobs hstab hadm).trans
      (uncertaintyRadius_le_operationalRadius H N B L yδ hc.le hp.le
        hobs.noise_nonneg hPde hBc hOpt uHat qHat θHat))

end ValidationMetrics

/-! ### 5. Concrete 1D Discrete Dirichlet Laplacian Joint Intended-Domain Witness -/

section Poisson1DWitness

/-- Concrete 1D discrete Dirichlet Laplacian operator `K = dirichletLaplacian1D 2 (1/3)` acting
as a continuous linear equivalence on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def poisson1DOperator :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := by
  let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.dirichletLaplacian1D 2 (1 / 3)
  have hpos : Kmat.PosDef := Matrix.posDef_dirichletLaplacian1D 2 (by norm_num)
  have hunit : IsUnit Kmat := hpos.isUnit
  have hdet : IsUnit Kmat.det := (Matrix.isUnit_iff_isUnit_det Kmat).mp hunit
  have hlin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin Kmat) (Matrix.toEuclideanLin Kmat⁻¹)
      (by
        rw [Matrix.toEuclideanLin.eq_def, ← Matrix.toLpLin_mul 2 2 2,
          Matrix.mul_nonsing_inv Kmat hdet, Matrix.toLpLin_one])
      (by
        rw [Matrix.toEuclideanLin.eq_def, ← Matrix.toLpLin_mul 2 2 2,
          Matrix.nonsing_inv_mul Kmat hdet, Matrix.toLpLin_one])
  exact hlin.toContinuousLinearEquiv

/-- Explicit coordinate action of `poisson1DOperator` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem poisson1DOperator_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    poisson1DOperator u i =
      if i = 0 then 18 * u 0 - 9 * u 1 else -9 * u 0 + 18 * u 1 := by
  change (Matrix.toLpLin 2 2 (Matrix.dirichletLaplacian1D 2 (1 / 3)) u).ofLp i = _
  rw [Matrix.toLpLin_apply]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Explicit coordinate action of `poisson1DOperator.symm` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem poisson1DOperator_symm_apply (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    poisson1DOperator.symm q i =
      if i = 0 then (2 / 27 : ℝ) * q 0 + (1 / 27 : ℝ) * q 1
      else (1 / 27 : ℝ) * q 0 + (2 / 27 : ℝ) * q 1 := by
  set u : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![(2 / 27 : ℝ) * q 0 + (1 / 27 : ℝ) * q 1, (1 / 27 : ℝ) * q 0 + (2 / 27 : ℝ) * q 1]
  have hKu : poisson1DOperator u = q := by
    ext j
    rw [poisson1DOperator_apply]
    fin_cases j <;>
      simp [u, WithLp.equiv_symm_apply] <;>
      ring
  have hsymm : poisson1DOperator.symm q = u := by
    rw [← hKu, poisson1DOperator.symm_apply_apply]
  rw [hsymm]
  fin_cases i <;> simp [u, WithLp.equiv_symm_apply]

/-- Norm lower bound for `poisson1DOperator.symm` matching its smallest singular value
`σ_min(K⁻¹) = 1 / 27` (reciprocal of the maximum eigenvalue `27` of
`dirichletLaplacian1D 2 (1/3)`). -/
theorem poisson1DOperator_symm_norm_lower (c : EuclideanSpace ℝ (Fin 2)) :
    (1 / 27 : ℝ) * ‖c‖ ≤ ‖poisson1DOperator.symm c‖ := by
  have hsq : ((1 / 27 : ℝ) * ‖c‖) ^ 2 ≤ ‖poisson1DOperator.symm c‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, poisson1DOperator_symm_apply]
    have hnonneg : (0 : ℝ) ≤ (c 0 + c 1) ^ 2 := sq_nonneg _
    nlinarith
  have hnonnegL : 0 ≤ (1 / 27 : ℝ) * ‖c‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  have hnonnegR : 0 ≤ ‖poisson1DOperator.symm c‖ := norm_nonneg _
  nlinarith

/-- Operator norm bound `‖poisson1DOperator.symm‖ ≤ 1 / 9` (reciprocal of the minimum eigenvalue
`9` of `dirichletLaplacian1D 2 (1/3)`). -/
theorem poisson1DOperator_symm_opNorm_le :
    ‖poisson1DOperator.symm.toContinuousLinearMap‖ ≤ (1 / 9 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro v
  change ‖poisson1DOperator.symm v‖ ≤ (1 / 9 : ℝ) * ‖v‖
  have hsq : ‖poisson1DOperator.symm v‖ ^ 2 ≤ ((1 / 9 : ℝ) * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, poisson1DOperator_symm_apply]
    have hnonneg : (0 : ℝ) ≤ (v 0 - v 1) ^ 2 := sq_nonneg _
    nlinarith
  have hnonnegL : 0 ≤ ‖poisson1DOperator.symm v‖ := norm_nonneg _
  have hnonnegR : 0 ≤ (1 / 9 : ℝ) * ‖v‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith

/-- Auxiliary Euclidean norm calculation for a concrete vector in `EuclideanSpace ℝ (Fin 2)`. -/
private theorem euclidean2_norm_eq (a b : ℝ) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]

/-- Auxiliary Euclidean norm for a scaled `[2, -1]` residual vector `![2 * k, -k]` with `0 ≤ k`.
-/
private theorem euclidean2_two_neg_one_norm (k : ℝ) (hk : 0 ≤ k) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * k, -k]‖ = k * Real.sqrt 5 := by
  rw [euclidean2_norm_eq]
  have hsq : (2 * k) ^ 2 + (-k) ^ 2 = k ^ 2 * 5 := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- Coordinatewise characterization of `poisson1DOperator u - q` on `EuclideanSpace ℝ (Fin 2)`.
-/
private theorem poisson1DOperator_sub_eq (u q : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (h0 : 18 * u 0 - 9 * u 1 - q 0 = a) (h1 : -9 * u 0 + 18 * u 1 - q 1 = b) :
    poisson1DOperator u - q = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := by
  ext i
  simp only [PiLp.sub_apply]
  rw [poisson1DOperator_apply]
  fin_cases i
  · simpa [WithLp.equiv_symm_apply] using h0
  · simpa [WithLp.equiv_symm_apply] using h1

/-- **Concrete non-degenerate intended-domain joint witness** on the 1D discrete Dirichlet
Laplacian Poisson inverse source problem (`K = Matrix.dirichletLaplacian1D 2 (1 / 3)` on
`EuclideanSpace ℝ (Fin 2)` with full-state observation `H = id`, basis `B = id`, zero boundary
residual, and quadratic training loss `quadLoss`): exhibits nonzero exact state/source
`(uExact, qExact)` solving `K uExact = qExact`, nonzero observation noise `δ = 1`, nonzero data,
PDE, and optimization residuals, a baseline candidate `candBase`, an accepted learned candidate
`candLearnAcc` with strictly smaller uncertainty radius, and a rejected learned candidate
`candLearnRej` with strictly larger uncertainty radius, jointly verifying:
1. `HasObservationNoise`,
2. `HasConditionalStability` on `Set.univ` with `cStab = 27` and `p = 1`,
3. `residual_a_posteriori_error_bound` and `certified_containment`,
4. `no_harm_certificate_dominance` and `strict_no_harm_rule` for both the accepted and rejected
   learned candidates (with explicit `.accept` and `.reject` decisions and selector outputs), and
5. `HasLocalOptErrorBound`, `opt_distance_bound`, and `stopping_rule_opt_distance_bound` at
   nonzero optimization residual `r_opt(θHat) = 2`. -/
theorem poisson1D_joint_intended_domain_witness :
    let K := poisson1DOperator
    let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
    let Bbasis : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ _
    let N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u q ↦ K u - Bbasis q
    let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let uExact : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
    let qExact : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 27]
    let yδ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 2]
    let δ : ℝ := 1
    let cStab : ℝ := max 1 ‖H.comp K.symm.toContinuousLinearMap‖ / (1 / 27 : ℝ)
    let candBase : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![5, 2], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 27])
    let candLearnAcc : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 2], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![18, 18])
    let candLearnRej : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![10, 2], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 27])
    let cert : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun c ↦ uncertaintyRadius H N B yδ cStab 1 δ c.1 c.2
    let θStarPt : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let θHat : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 1]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := quadLoss θStarPt
    let τCert : ℝ := 50
    uExact ≠ 0 ∧ qExact ≠ 0 ∧ K uExact = Bbasis qExact ∧
      HasObservationNoise H uExact yδ δ ∧
      HasConditionalStability H N B uExact qExact cStab 1 Set.univ ∧
      0 < dataResidual H yδ candLearnAcc.1 ∧
      0 < pdeResidual N candLearnAcc.1 candLearnAcc.2 ∧
      0 < optResidual L θHat ∧
      ‖candLearnAcc.2 - qExact‖ ≤
        cStab * (dataResidual H yδ candLearnAcc.1 + pdeResidual N candLearnAcc.1 candLearnAcc.2 +
          bcResidual B candLearnAcc.1 candLearnAcc.2 + δ) ^ (1 : ℝ) ∧
      qExact ∈ certifiedUncertaintySet H N B yδ cStab 1 δ candLearnAcc.1 candLearnAcc.2 ∧
      noHarmDecision (cert candBase) (cert candLearnAcc) 0 = .accept ∧
      noHarmSelector (fun _ ↦ candBase) (fun _ ↦ candLearnAcc) cert 0 yδ = candLearnAcc ∧
      ‖(noHarmSelector (fun _ ↦ candBase) (fun _ ↦ candLearnAcc) cert 0 yδ).2 - qExact‖ ≤
        cert candBase ∧
      noHarmDecision (cert candBase) (cert candLearnRej) 0 = .reject ∧
      noHarmSelector (fun _ ↦ candBase) (fun _ ↦ candLearnRej) cert 0 yδ = candBase ∧
      ‖(noHarmSelector (fun _ ↦ candBase) (fun _ ↦ candLearnRej) cert 0 yδ).2 - qExact‖ ≤
        cert candBase ∧
      HasLocalOptErrorBound L θHat Set.univ {θStarPt} 1 ∧
      Metric.infDist θHat {θStarPt} ≤ 1 * optResidual L θHat ∧
      IsResidualCertified H N B L yδ (1 / 20) 0 (1 / 100) τCert
        candLearnAcc.1 candLearnAcc.2 θHat ∧
      Metric.infDist θHat {θStarPt} ≤ (1 / (1 / 100 : ℝ)) * τCert := by
  intro K H Bbasis N B uExact qExact yδ δ cStab candBase candLearnAcc candLearnRej cert
    θStarPt θHat L τCert
  have huNe : uExact ≠ 0 := by
    intro h
    have h0 : uExact 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [uExact, WithLp.equiv_symm_apply] at h0
  have hqNe : qExact ≠ 0 := by
    intro h
    have h1 : qExact 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [qExact, WithLp.equiv_symm_apply] at h1
  have hexact : K uExact = Bbasis qExact := by
    ext i
    rw [poisson1DOperator_apply]
    fin_cases i <;> simp [uExact, qExact, Bbasis, WithLp.equiv_symm_apply] <;> norm_num
  have hobs : HasObservationNoise H uExact yδ δ := by
    rw [hasObservationNoise_iff]
    have hsub : yδ - H uExact = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0] := by
      ext i
      fin_cases i <;> simp [yδ, uExact, H, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_norm_eq]
    norm_num [δ]
  have hF : ∀ c : EuclideanSpace ℝ (Fin 2),
      (1 / 27 : ℝ) * ‖c‖ ≤ ‖(H.comp (K.symm.toContinuousLinearMap.comp Bbasis)) c‖ := by
    intro c
    simpa [H, Bbasis] using poisson1DOperator_symm_norm_lower c
  have hstab : HasConditionalStability H N B uExact qExact cStab 1 Set.univ :=
    linear_inverse_conditional_stability K Bbasis H (by norm_num) hF hexact
  have hcStab_eq : cStab = 27 := by
    have hnorm_le : ‖H.comp K.symm.toContinuousLinearMap‖ ≤ 1 := by
      have hcomp : H.comp K.symm.toContinuousLinearMap = K.symm.toContinuousLinearMap := rfl
      rw [hcomp]
      exact poisson1DOperator_symm_opNorm_le.trans (by norm_num)
    simp only [cStab, max_eq_left hnorm_le]
    norm_num
  have hdataAcc : dataResidual H yδ candLearnAcc.1 = 1 := by
    rw [dataResidual_def]
    have hsub : H candLearnAcc.1 - yδ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0] := by
      ext i
      fin_cases i <;> simp [candLearnAcc, yδ, H, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_norm_eq]
    norm_num
  have hpdeAcc : pdeResidual N candLearnAcc.1 candLearnAcc.2 = 9 * Real.sqrt 5 := by
    rw [pdeResidual_def]
    have hsub : N candLearnAcc.1 candLearnAcc.2 =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * 9, -9] := by
      apply poisson1DOperator_sub_eq
      · simp [candLearnAcc, Bbasis, WithLp.equiv_symm_apply]; norm_num
      · simp [candLearnAcc, Bbasis, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_two_neg_one_norm 9 (by norm_num)]
  have hdataBase : dataResidual H yδ candBase.1 = 3 := by
    rw [dataResidual_def]
    have hsub : H candBase.1 - yδ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 0] := by
      ext i
      fin_cases i <;> simp [candBase, yδ, H, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_norm_eq]
    rw [show (3 : ℝ) ^ 2 + 0 ^ 2 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpdeBase : pdeResidual N candBase.1 candBase.2 = 36 * Real.sqrt 5 := by
    rw [pdeResidual_def]
    have hsub : N candBase.1 candBase.2 =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * 36, -36] := by
      apply poisson1DOperator_sub_eq
      · simp [candBase, Bbasis, WithLp.equiv_symm_apply]; norm_num
      · simp [candBase, Bbasis, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_two_neg_one_norm 36 (by norm_num)]
  have hdataRej : dataResidual H yδ candLearnRej.1 = 8 := by
    rw [dataResidual_def]
    have hsub : H candLearnRej.1 - yδ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![8, 0] := by
      ext i
      fin_cases i <;> simp [candLearnRej, yδ, H, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_norm_eq]
    rw [show (8 : ℝ) ^ 2 + 0 ^ 2 = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpdeRej : pdeResidual N candLearnRej.1 candLearnRej.2 = 81 * Real.sqrt 5 := by
    rw [pdeResidual_def]
    have hsub : N candLearnRej.1 candLearnRej.2 =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2 * 81, -81] := by
      apply poisson1DOperator_sub_eq
      · simp [candLearnRej, Bbasis, WithLp.equiv_symm_apply]; norm_num
      · simp [candLearnRej, Bbasis, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_two_neg_one_norm 81 (by norm_num)]
  have hoptVal : optResidual L θHat = 2 := by
    rw [optResidual_quadLoss]
    have hsub : θHat - θStarPt = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0] := by
      ext i
      fin_cases i <;> simp [θHat, θStarPt, WithLp.equiv_symm_apply]; norm_num
    rw [hsub, euclidean2_norm_eq]
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcertValidBase : IsCertificateValid qExact cert candBase :=
    isCertificateValid_uncertaintyRadius hobs hstab (Set.mem_univ _)
  have hcertValidAcc : IsCertificateValid qExact cert candLearnAcc :=
    isCertificateValid_uncertaintyRadius hobs hstab (Set.mem_univ _)
  have hcertValidRej : IsCertificateValid qExact cert candLearnRej :=
    isCertificateValid_uncertaintyRadius hobs hstab (Set.mem_univ _)
  have hAccLtBase : cert candLearnAcc ≤ cert candBase + 0 := by
    simp only [cert, uncertaintyRadius_def, bcResidual_def, B, norm_zero, add_zero, Real.rpow_one,
      hcStab_eq, hdataAcc, hpdeAcc, hdataBase, hpdeBase]
    linarith [Real.sqrt_nonneg 5]
  have hBaseLtRej : cert candBase + 0 < cert candLearnRej := by
    simp only [cert, uncertaintyRadius_def, bcResidual_def, B, norm_zero, add_zero, Real.rpow_one,
      hcStab_eq, hdataBase, hpdeBase, hdataRej, hpdeRej]
    linarith [Real.sqrt_nonneg 5]
  have hoptBound : HasLocalOptErrorBound L θHat Set.univ {θStarPt} 1 :=
    hasLocalOptErrorBound_quadLoss θStarPt θHat
  have hResCert : IsResidualCertified H N B L yδ (1 / 20) 0 (1 / 100) τCert
      candLearnAcc.1 candLearnAcc.2 θHat := by
    rw [isResidualCertified_iff, totalResidualCertificate_def, bcResidual_def]
    refine ⟨by norm_num [τCert], ?_⟩
    have hsqrt5 : Real.sqrt 5 ≤ 3 := by
      calc
        Real.sqrt 5 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 := Real.sqrt_sq (by norm_num)
    rw [hdataAcc, hpdeAcc, hoptVal]
    dsimp only [B, τCert]
    rw [norm_zero, mul_zero, add_zero]
    linarith
  refine ⟨huNe, hqNe, hexact, hobs, hstab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hoptBound, opt_distance_bound hoptBound, hResCert, ?_⟩
  · linarith
  · rw [hpdeAcc]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  · linarith
  · exact residual_a_posteriori_error_bound hobs hstab (Set.mem_univ _)
  · exact certified_containment hobs hstab (Set.mem_univ _)
  · rw [noHarmDecision_eq_accept_iff, noHarmAccepts_iff]
    exact hAccLtBase
  · exact noHarmSelector_of_le _ _ _ hAccLtBase
  · exact (strict_no_harm_rule (aBase := fun _ ↦ candBase) (aLearn := fun _ ↦ candLearnAcc)
      (yδ := yδ) hcertValidBase hcertValidAcc).1
  · rw [noHarmDecision_eq_reject_iff, noHarmAccepts_iff]
    linarith
  · exact noHarmSelector_of_gt _ _ _ hBaseLtRej
  · exact (strict_no_harm_rule (aBase := fun _ ↦ candBase) (aLearn := fun _ ↦ candLearnRej)
      (yδ := yδ) hcertValidBase hcertValidRej).1
  · exact stopping_rule_opt_distance_bound hoptBound hResCert (by norm_num) le_rfl (by norm_num)

end Poisson1DWitness

end Papers.arxiv_2606_07153
