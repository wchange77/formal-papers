module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.BellJets

/-!
# Ambient Estimation Residual and First-Order Curvature-Corrected Cramér--Rao Bound

Formalization of Section 3 of
Sunder Ram Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry
Perspective* (`CRB.tex`, `arXiv:2509.17886`): orthogonal
tangent-normal variance decomposition in $L^2(\mu)$, recovery of the classical Cramér--Rao lower
bound $\mathrm{Var}_\theta[T] \ge 1/\mathcal{I}(\theta)$, projection lower bound on the normal
residual $R_1(\theta)$ along the second fundamental vector $\mathrm{II}_1(\theta)$ with collinearity
equality condition, and the first-order curvature-corrected Cramér--Rao bound.

## Main declarations

- `Papers.arxiv_2509_17886.ambientResidual`,
  `Papers.arxiv_2509_17886.ambientResidual_mem_orthogonal`,
  `Papers.arxiv_2509_17886.variance_eq_jetBound_add_norm_ambientResidual_sq`,
  `Papers.arxiv_2509_17886.variance_eq_jetBound_one_add_norm_ambientResidual_sq`.
- `Papers.arxiv_2509_17886.rawFisherInfo_nonneg`,
  `Papers.arxiv_2509_17886.norm_jetLp_one_sq`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_one_iff_rawFisherInfo_pos`,
  `Papers.arxiv_2509_17886.jetLp_one_ne_zero_of_unbiased`,
  `Papers.arxiv_2509_17886.linearIndependent_jetTuple_one_of_unbiased`,
  `Papers.arxiv_2509_17886.rawFisherInfo_pos_of_unbiased`.
- `Papers.arxiv_2509_17886.jetBound_one_eq_inv_rawFisherInfo`,
  `Papers.arxiv_2509_17886.inv_rawFisherInfo_le_variance`,
  `Papers.arxiv_2509_17886.inner_ambientResidual_secondFundVec`,
  `Papers.arxiv_2509_17886.norm_starProjection_curvatureSpan_sq`,
  `Papers.arxiv_2509_17886.norm_ambientResidual_sq_ge`,
  `Papers.arxiv_2509_17886.norm_ambientResidual_sq_eq_iff`,
  `Papers.arxiv_2509_17886.norm_ambientResidual_one_sq_ge`,
  `Papers.arxiv_2509_17886.norm_ambientResidual_one_sq_eq_iff`,
  `Papers.arxiv_2509_17886.curvCorrectedBound_one_eq`,
  `Papers.arxiv_2509_17886.variance_ge_inv_rawFisherInfo_add_curvature`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 3 (`\label{thm:m1-corrected}`, `CRB.tex:486–592`):
  `ambientResidual`, `ambientResidual_mem_orthogonal`,
  `variance_eq_jetBound_one_add_norm_ambientResidual_sq`, `jetBound_one_eq_inv_rawFisherInfo`,
  `inv_rawFisherInfo_le_variance`, `norm_ambientResidual_one_sq_ge`,
  `norm_ambientResidual_one_sq_eq_iff`, `curvCorrectedBound_one_eq`,
  `variance_ge_inv_rawFisherInfo_add_curvature`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Submodule

private lemma starProjection_congr_first {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U W : Submodule ℝ H} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hUW : U = W) (z : H) : U.starProjection z = W.starProjection z :=
  U.eq_starProjection_of_mem_of_inner_eq_zero (hUW ▸ W.starProjection_apply_mem z)
    fun w hw ↦ W.starProjection_inner_eq_zero z w (hUW ▸ hw)

section FirstOrderCurvatureBound
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $m$-th order ambient estimation residual
$R_m(\theta) = \widetilde{Z}_0 - \mathrm{Proj}_{\mathcal{T}_m(\theta)} \widetilde{Z}_0 \in
\mathcal{T}_m(\theta)^\perp$ in $L^2(\mu)$. -/
def ambientResidual (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  ambientErrorLp μ f T θ - (jetSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ)

/-- Definitional equation for `ambientResidual`. -/
theorem ambientResidual_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    ambientResidual μ f T m θ =
      ambientErrorLp μ f T θ - (jetSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) := by
  rfl

/-- The ambient residual $R_m(\theta)$ lies in the normal space $\mathcal{T}_m(\theta)^\perp$. -/
theorem ambientResidual_mem_orthogonal (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) : ambientResidual μ f T m θ ∈ (jetSubspace μ f m θ)ᗮ := by
  rw [ambientResidual_def]
  exact (jetSubspace μ f m θ).sub_starProjection_mem_orthogonal (ambientErrorLp μ f T θ)

/-- Orthogonal decomposition $\mathrm{Proj}_{\mathcal{T}_m} \widetilde{Z}_0 + R_m = \widetilde{Z}_0$
in $L^2(\mu)$. -/
@[simp]
theorem starProjection_add_ambientResidual (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ)
    (θ : ℝ) :
    (jetSubspace μ f m θ).starProjection (ambientErrorLp μ f T θ) + ambientResidual μ f T m θ =
      ambientErrorLp μ f T θ := by
  rw [ambientResidual_def, add_sub_cancel]

/-- Pythagorean norm decomposition
$\|\widetilde{Z}_0\|^2 = \mathcal{B}^{(m)}_{\mathrm{jet}} + \|R_m\|^2$ in $L^2(\mu)$. -/
theorem norm_ambientErrorLp_sq_eq_jetBound_add_norm_ambientResidual_sq (μ : Measure Ω)
    (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (m : ℕ) (θ : ℝ) :
    ‖ambientErrorLp μ f T θ‖ ^ 2 = jetBound μ f T m θ + ‖ambientResidual μ f T m θ‖ ^ 2 := by
  have hpy := (jetSubspace μ f m θ).norm_sq_eq_add_norm_sq_starProjection (ambientErrorLp μ f T θ)
  rw [(jetSubspace μ f m θ).starProjection_orthogonal_val] at hpy
  rw [jetBound_def, ambientResidual_def]
  exact hpy

/-- Order-$m$ estimator variance decomposition
$\mathrm{Var}_\theta[T] = \mathcal{B}^{(m)}_{\mathrm{jet}} + \|R_m\|^2$. -/
theorem variance_eq_jetBound_add_norm_ambientResidual_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) (m : ℕ) :
    Var[T; densityMeasure μ f θ] = jetBound μ f T m θ + ‖ambientResidual μ f T m θ‖ ^ 2 := by
  rw [variance_eq_norm_ambientErrorLp_sq hM hT,
    norm_ambientErrorLp_sq_eq_jetBound_add_norm_ambientResidual_sq]

/-- First-order estimator variance decomposition
$\mathrm{Var}_\theta[T] = \mathcal{B}^{(1)}_{\mathrm{jet}} + \|R_1\|^2$. -/
theorem variance_eq_jetBound_one_add_norm_ambientResidual_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N : ℕ} {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    Var[T; densityMeasure μ f θ] = jetBound μ f T 1 θ + ‖ambientResidual μ f T 1 θ‖ ^ 2 :=
  variance_eq_jetBound_add_norm_ambientResidual_sq hM hT 1

/-- The first-order jet subspace is spanned by the single vector $\eta_1(\theta)$:
$\mathcal{T}_1(\theta) = \mathbb{R} \cdot \eta_1(\theta)$. -/
theorem jetSubspace_one_eq_span_singleton (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    jetSubspace μ f 1 θ = ℝ ∙ jetLp μ f 1 θ := by
  rw [jetSubspace_def]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_singleton_iff, jetTuple_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Fin.eq_zero i]; rfl, fun hv ↦ ⟨0, hv.symm⟩⟩

/-- Fisher information is always nonnegative: $0 \le \mathcal{I}(\theta)$. -/
theorem rawFisherInfo_nonneg (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    0 ≤ rawFisherInfo μ f θ := by
  rw [rawFisherInfo_def]
  exact integral_nonneg fun x ↦ sq_nonneg (rawScore f 1 θ x)

/-- Squared norm of the first jet: $\|\eta_1(\theta)\|^2 = \frac{1}{4} \mathcal{I}(\theta)$. -/
theorem norm_jetLp_one_sq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    ‖jetLp μ f 1 θ‖ ^ 2 = (1 / 4 : ℝ) * rawFisherInfo μ f θ := by
  rw [← real_inner_self_eq_norm_sq, inner_jetLp_one_self hM hN]

/-- Linear independence of the singleton jet tuple $(\eta_1(\theta))$ is equivalent to
$\eta_1(\theta) \neq 0$. -/
theorem linearIndependent_jetTuple_one_iff_jetLp_ne_zero (μ : Measure Ω) (f : ℝ → Ω → ℝ)
    (θ : ℝ) : LinearIndependent ℝ (jetTuple μ f 1 θ) ↔ jetLp μ f 1 θ ≠ 0 := by
  rw [linearIndependent_unique_iff]
  simp [jetTuple_apply]

/-- Under `IsRegularStatisticalModel` with `1 ≤ N`, linear independence of $(\eta_1(\theta))$ is
equivalent to strict positivity of Fisher information $0 < \mathcal{I}(\theta)$. -/
theorem linearIndependent_jetTuple_one_iff_rawFisherInfo_pos {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    LinearIndependent ℝ (jetTuple μ f 1 θ) ↔ 0 < rawFisherInfo μ f θ := by
  rw [linearIndependent_jetTuple_one_iff_jetLp_ne_zero]
  have hsq := norm_jetLp_one_sq hM hN
  constructor
  · intro hne
    have hpos : 0 < ‖jetLp μ f 1 θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  · intro hpos h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith

/-- Whenever a regular model admits a locally unbiased regular estimator at `θ` (`1 ≤ N`), the
first jet $\eta_1(\theta)$ is automatically nonzero since $\langle \widetilde{Z}_0, \eta_1 \rangle
= \frac{1}{2}$. -/
theorem jetLp_one_ne_zero_of_unbiased {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) : jetLp μ f 1 θ ≠ 0 := by
  intro h0
  have hinner := inner_ambientErrorLp_jetLp_one hM hN hT
  rw [h0, inner_zero_right] at hinner
  norm_num at hinner

/-- Whenever a regular model admits a locally unbiased regular estimator at `θ` (`1 ≤ N`), the
singleton jet tuple $(\eta_1(\theta))$ is linearly independent. -/
theorem linearIndependent_jetTuple_one_of_unbiased {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) : LinearIndependent ℝ (jetTuple μ f 1 θ) :=
  (linearIndependent_jetTuple_one_iff_jetLp_ne_zero μ f θ).mpr
    (jetLp_one_ne_zero_of_unbiased hM hN hT)

/-- Whenever a regular model admits a locally unbiased regular estimator at `θ` (`1 ≤ N`), the
Fisher information is strictly positive: $0 < \mathcal{I}(\theta)$. -/
theorem rawFisherInfo_pos_of_unbiased {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) : 0 < rawFisherInfo μ f θ :=
  (linearIndependent_jetTuple_one_iff_rawFisherInfo_pos hM hN).mp
    (linearIndependent_jetTuple_one_of_unbiased hM hN hT)

/-- Recovery of the classical Cramér--Rao lower bound from the first-order tangent-space
projection: $\mathcal{B}^{(1)}_{\mathrm{jet}} = \|\mathrm{Proj}_{\mathcal{T}_1} \widetilde{Z}_0\|^2
= 1 / \mathcal{I}(\theta)$. -/
theorem jetBound_one_eq_inv_rawFisherInfo {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    jetBound μ f T 1 θ = 1 / rawFisherInfo μ f θ := by
  have hI_ne : rawFisherInfo μ f θ ≠ 0 := (rawFisherInfo_pos_of_unbiased hM hN hT).ne'
  rw [jetBound_def, starProjection_congr_first (jetSubspace_one_eq_span_singleton μ f θ),
    Submodule.norm_starProjection_span_singleton_sq, inner_ambientErrorLp_jetLp_one hM hN hT,
    norm_jetLp_one_sq hM hN]
  field_simp [hI_ne]
  ring

/-- Classical Cramér--Rao inequality via the tangent projection decomposition:
$1 / \mathcal{I}(\theta) \le \mathrm{Var}_\theta[T]$. -/
theorem inv_rawFisherInfo_le_variance {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    1 / rawFisherInfo μ f θ ≤ Var[T; densityMeasure μ f θ] := by
  rw [variance_eq_jetBound_one_add_norm_ambientResidual_sq hM hT,
    jetBound_one_eq_inv_rawFisherInfo hM hN hT]
  linarith [sq_nonneg ‖ambientResidual μ f T 1 θ‖]

/-- Inner product invariance along the normal direction $\mathrm{II}_m$:
$\langle R_m, \mathrm{II}_m \rangle = \langle \widetilde{Z}_0, \mathrm{II}_m \rangle$. -/
theorem inner_ambientResidual_secondFundVec {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    ⟪ambientResidual μ f T m θ, secondFundVec μ f m θ⟫_ℝ =
      ⟪ambientErrorLp μ f T θ, secondFundVec μ f m θ⟫_ℝ := by
  rw [ambientResidual_def, inner_sub_left,
    (secondFundVec_mem_orthogonal hli) _ ((jetSubspace μ f m θ).starProjection_apply_mem _),
    sub_zero]

/-- Squared norm of the orthogonal projection onto the one-dimensional curvature span
$\mathcal{N}_m(\theta) = \mathrm{span}\{\mathrm{II}_m\}$ (evaluating to `0` when
$\mathrm{II}_m = 0$). -/
theorem norm_starProjection_curvatureSpan_sq (μ : Measure Ω) (f : ℝ → Ω → ℝ) (m : ℕ) (θ : ℝ)
    (z : Lp ℝ 2 μ) :
    ‖(curvatureSpan μ f m θ).starProjection z‖ ^ 2 =
      ⟪z, secondFundVec μ f m θ⟫_ℝ ^ 2 / ‖secondFundVec μ f m θ‖ ^ 2 := by
  rw [starProjection_congr_first (curvatureSpan_def μ f m θ),
    Submodule.norm_starProjection_span_singleton_sq]

/-- Order-$m$ curvature lower bound on the squared ambient residual norm:
$\langle \widetilde{Z}_0, \mathrm{II}_m \rangle^2 / \|\mathrm{II}_m\|^2 \le \|R_m\|^2$
(evaluating to `0 ≤ ‖R_m‖ ^ 2` when $\mathrm{II}_m = 0$). -/
theorem norm_ambientResidual_sq_ge {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    ⟪ambientErrorLp μ f T θ, secondFundVec μ f m θ⟫_ℝ ^ 2 / ‖secondFundVec μ f m θ‖ ^ 2 ≤
      ‖ambientResidual μ f T m θ‖ ^ 2 := by
  rw [ambientResidual_def]
  exact Submodule.norm_sub_starProjection_sq_ge_of_mem_orthogonal (jetSubspace μ f m θ)
    (secondFundVec_mem_orthogonal hli) (ambientErrorLp μ f T θ)

/-- Equality characterization for `norm_ambientResidual_sq_ge`:
$\|R_m\|^2 = \langle \widetilde{Z}_0, \mathrm{II}_m \rangle^2 / \|\mathrm{II}_m\|^2$ holds if and
only if $R_m \in \mathcal{N}_m(\theta)$ (including the degenerate case $\mathrm{II}_m = 0$, where
both sides vanish iff $R_m = 0$). -/
theorem norm_ambientResidual_sq_eq_iff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {m : ℕ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f m θ)) (T : Ω → ℝ) :
    ‖ambientResidual μ f T m θ‖ ^ 2 =
        ⟪ambientErrorLp μ f T θ, secondFundVec μ f m θ⟫_ℝ ^ 2 / ‖secondFundVec μ f m θ‖ ^ 2 ↔
      ambientResidual μ f T m θ ∈ curvatureSpan μ f m θ := by
  rw [eq_comm, ambientResidual_def, curvatureSpan_def]
  exact Submodule.norm_sub_starProjection_sq_eq_iff_of_mem_orthogonal (jetSubspace μ f m θ)
    (secondFundVec_mem_orthogonal hli) (ambientErrorLp μ f T θ)

/-- First-order curvature lower bound on the residual variance:
$\langle \widetilde{Z}_0, \mathrm{II}_1 \rangle^2 / \|\mathrm{II}_1\|^2 \le \|R_1\|^2$
(evaluating to `0 ≤ ‖R_1‖ ^ 2` when $\mathrm{II}_1 = 0$). -/
theorem norm_ambientResidual_one_sq_ge {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f 1 θ)) (T : Ω → ℝ) :
    ⟪ambientErrorLp μ f T θ, secondFundVec μ f 1 θ⟫_ℝ ^ 2 / ‖secondFundVec μ f 1 θ‖ ^ 2 ≤
      ‖ambientResidual μ f T 1 θ‖ ^ 2 :=
  norm_ambientResidual_sq_ge hli T

/-- Equality holds in `norm_ambientResidual_one_sq_ge` if and only if $R_1$ is collinear with
$\mathrm{II}_1$, i.e. $R_1 \in \mathcal{N}_1(\theta) = \mathrm{span}\{\mathrm{II}_1\}$. -/
theorem norm_ambientResidual_one_sq_eq_iff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ}
    (hli : LinearIndependent ℝ (jetTuple μ f 1 θ)) (T : Ω → ℝ) :
    ‖ambientResidual μ f T 1 θ‖ ^ 2 =
        ⟪ambientErrorLp μ f T θ, secondFundVec μ f 1 θ⟫_ℝ ^ 2 / ‖secondFundVec μ f 1 θ‖ ^ 2 ↔
      ambientResidual μ f T 1 θ ∈ curvatureSpan μ f 1 θ :=
  norm_ambientResidual_sq_eq_iff hli T

/-- Explicit formula for the first-order curvature-corrected bound:
$\mathcal{C}^{(1)} = 1 / \mathcal{I}(\theta) +
\langle \widetilde{Z}_0, \mathrm{II}_1 \rangle^2 / \|\mathrm{II}_1\|^2$. -/
theorem curvCorrectedBound_one_eq {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} {T : Ω → ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    curvCorrectedBound μ f T 1 θ =
      1 / rawFisherInfo μ f θ +
        ⟪ambientErrorLp μ f T θ, secondFundVec μ f 1 θ⟫_ℝ ^ 2 / ‖secondFundVec μ f 1 θ‖ ^ 2 := by
  rw [curvCorrectedBound_def, jetBound_one_eq_inv_rawFisherInfo hM hN hT,
    norm_starProjection_curvatureSpan_sq]

/-- Curvature-corrected Cramér--Rao lower bound ($m = 1$): for a twice-regular model (`2 ≤ N`) and
locally unbiased regular estimator `T`,
$1 / \mathcal{I}(\theta) + \langle \widetilde{Z}_0, \mathrm{II}_1 \rangle^2 / \|\mathrm{II}_1\|^2
\le \mathrm{Var}_\theta[T]$ (with the second term equal to `0` when $\mathrm{II}_1 = 0$). -/
theorem variance_ge_inv_rawFisherInfo_add_curvature {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} {T : Ω → ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 2 ≤ N)
    (hT : IsUnbiasedRegularEstimator μ f θ T) :
    1 / rawFisherInfo μ f θ +
        ⟪ambientErrorLp μ f T θ, secondFundVec μ f 1 θ⟫_ℝ ^ 2 / ‖secondFundVec μ f 1 θ‖ ^ 2 ≤
      Var[T; densityMeasure μ f θ] := by
  have hN1 : 1 ≤ N := by omega
  have hli : LinearIndependent ℝ (jetTuple μ f 1 θ) :=
    linearIndependent_jetTuple_one_of_unbiased hM hN1 hT
  rw [variance_eq_jetBound_one_add_norm_ambientResidual_sq hM hT,
    jetBound_one_eq_inv_rawFisherInfo hM hN1 hT]
  linarith [norm_ambientResidual_one_sq_ge hli T]

end FirstOrderCurvatureBound

end Papers.arxiv_2509_17886
