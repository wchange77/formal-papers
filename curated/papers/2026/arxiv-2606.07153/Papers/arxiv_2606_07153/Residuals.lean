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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Residual Certificates, Conditional Stability, and A Posteriori Error Control

Formalization of Sections 2–4 of Ronald Katende, *No-Harm Physics-Informed Inverse Learning with
Residual-Calibrated Uncertainty* (`arXiv:2606.07153v1`). This module defines the observation noise
model, the four residual components (data, physics, boundary/initial, and optimization), the total
residual certificate, residual-certified reconstructions, conditional inverse stability, the
deterministic and operational residual-calibrated uncertainty radii, and the certified uncertainty
set, and establishes the a posteriori reconstruction-error bound and certified containment theorem
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_07153.HasObservationNoise`: additive observation noise model
  `yδ = H u† + e` with `‖e‖ ≤ δ`.
- `Papers.arxiv_2606_07153.dataResidual`, `Papers.arxiv_2606_07153.pdeResidual`,
  `Papers.arxiv_2606_07153.bcResidual`, `Papers.arxiv_2606_07153.optResidual`: the four
  residual components.
- `Papers.arxiv_2606_07153.totalResidualCertificate`,
  `Papers.arxiv_2606_07153.IsResidualCertified`: weighted total residual certificate and
  residual-certification predicate.
- `Papers.arxiv_2606_07153.HasConditionalStability`: conditional Hölder/Lipschitz inverse
  stability on an admissible set `A ⊆ X × Q`.
- `Papers.arxiv_2606_07153.uncertaintyRadius`,
  `Papers.arxiv_2606_07153.certifiedUncertaintySet`,
  `Papers.arxiv_2606_07153.operationalRadius`: theoretical uncertainty radius, certified
  uncertainty ball, and operational decision radius.
- `Papers.arxiv_2606_07153.residual_a_posteriori_error_bound`: a posteriori parameter error
  bound from data, physics, and boundary residuals plus noise level.
- `Papers.arxiv_2606_07153.certified_containment`: membership of the exact parameter `q†` in
  the certified uncertainty set.

## Source correspondence

From `arxiv_final_copy.tex` (`arXiv:2606.07153v1`):

- Eq. (2.3) (`arxiv_final_copy.tex:109–114`): `HasObservationNoise`, `hasObservationNoise_iff`.
- Eq. (3.1) (`arxiv_final_copy.tex:169–174`): `dataResidual`.
- Eq. (3.2) (`arxiv_final_copy.tex:178–183`): `pdeResidual`.
- Eq. (3.3) (`arxiv_final_copy.tex:187–192`): `bcResidual`.
- Eq. (3.4) (`arxiv_final_copy.tex:198–203`): `optResidual`, `optResidual_eq_norm_of_hasGradientAt`.
- Eq. (3.5) (`arxiv_final_copy.tex:209–220`): `totalResidualCertificate`.
- Definition 1, Eq. (3.6) (`arxiv_final_copy.tex:223–230`): `IsResidualCertified`.
- Assumption 1, Eq. (4.1) (`arxiv_final_copy.tex:241–261`): `HasConditionalStability`.
- Eq. (4.3) (`arxiv_final_copy.tex:289–298`) and Eq. (A.1) (`arxiv_final_copy.tex:1754–1763`):
  `data_triangle_bound`.
- Theorem 1, Eq. (4.2) (`arxiv_final_copy.tex:267–285`): `residual_a_posteriori_error_bound`.
- Definition 2, Eqs. (4.4)–(4.5) (`arxiv_final_copy.tex:304–334`):
  `uncertaintyRadius`, `certifiedUncertaintySet`.
- Eq. (4.6) (`arxiv_final_copy.tex:337–353`):
  `operationalRadius`, `uncertaintyRadius_le_operationalRadius`.
- Corollary 1, Eq. (4.7) (`arxiv_final_copy.tex:358–365`): `certified_containment`.

## Formalization Notes

None for Sections 2–4.
-/

public section

namespace Papers.arxiv_2606_07153

/-! ### 1. Observation Model and Residual Components -/

section ObservationAndResiduals

variable {X Q Y Z B₀ : Type*}

/-- Additive observation noise model `yδ = H u† + e` with `‖e‖ ≤ δ`. -/
def HasObservationNoise [SeminormedAddCommGroup Y] (H : X → Y) (uExact : X) (yδ : Y) (δ : ℝ) :
    Prop :=
  ∃ e : Y, yδ = H uExact + e ∧ ‖e‖ ≤ δ

/-- Definitional unfolding of `HasObservationNoise`. -/
theorem hasObservationNoise_def [SeminormedAddCommGroup Y] (H : X → Y) (uExact : X) (yδ : Y)
    (δ : ℝ) :
    HasObservationNoise H uExact yδ δ ↔ ∃ e : Y, yδ = H uExact + e ∧ ‖e‖ ≤ δ :=
  Iff.rfl

/-- Characterization of the additive observation noise model by the observation discrepancy norm
`‖yδ - H u†‖ ≤ δ`. -/
@[simp]
theorem hasObservationNoise_iff [SeminormedAddCommGroup Y] (H : X → Y) (uExact : X) (yδ : Y)
    (δ : ℝ) :
    HasObservationNoise H uExact yδ δ ↔ ‖yδ - H uExact‖ ≤ δ := by
  constructor
  · rintro ⟨e, rfl, he⟩
    simpa [add_sub_cancel_left] using he
  · intro h
    exact ⟨yδ - H uExact, (add_sub_cancel _ _).symm, h⟩

/-- The noise level `δ` in the observation model is necessarily nonnegative. -/
theorem HasObservationNoise.noise_nonneg [SeminormedAddCommGroup Y] {H : X → Y} {uExact : X}
    {yδ : Y} {δ : ℝ} (h : HasObservationNoise H uExact yδ δ) : 0 ≤ δ :=
  (norm_nonneg _).trans ((hasObservationNoise_iff H uExact yδ δ).mp h)

/-- Data residual `r_data(u) = ‖H u - yδ‖` measuring agreement with noisy observations `yδ`. -/
def dataResidual [SeminormedAddCommGroup Y] (H : X → Y) (yδ : Y) (u : X) : ℝ :=
  ‖H u - yδ‖

/-- Definitional equation for `dataResidual`. -/
theorem dataResidual_def [SeminormedAddCommGroup Y] (H : X → Y) (yδ : Y) (u : X) :
    dataResidual H yδ u = ‖H u - yδ‖ := by
  rfl

/-- The data residual is nonnegative. -/
@[simp]
theorem dataResidual_nonneg [SeminormedAddCommGroup Y] (H : X → Y) (yδ : Y) (u : X) :
    0 ≤ dataResidual H yδ u :=
  norm_nonneg _

/-- Interior physics residual `r_pde(u, q) = ‖N(u, q)‖`. -/
def pdeResidual [SeminormedAddCommGroup Z] (N : X → Q → Z) (u : X) (q : Q) : ℝ :=
  ‖N u q‖

/-- Definitional equation for `pdeResidual`. -/
theorem pdeResidual_def [SeminormedAddCommGroup Z] (N : X → Q → Z) (u : X) (q : Q) :
    pdeResidual N u q = ‖N u q‖ := by
  rfl

/-- The physics residual is nonnegative. -/
@[simp]
theorem pdeResidual_nonneg [SeminormedAddCommGroup Z] (N : X → Q → Z) (u : X) (q : Q) :
    0 ≤ pdeResidual N u q :=
  norm_nonneg _

/-- Boundary or initial-condition residual `r_bc(u, q) = ‖B(u, q)‖`. -/
def bcResidual [SeminormedAddCommGroup B₀] (B : X → Q → B₀) (u : X) (q : Q) : ℝ :=
  ‖B u q‖

/-- Definitional equation for `bcResidual`. -/
theorem bcResidual_def [SeminormedAddCommGroup B₀] (B : X → Q → B₀) (u : X) (q : Q) :
    bcResidual B u q = ‖B u q‖ := by
  rfl

/-- The boundary/initial residual is nonnegative. -/
@[simp]
theorem bcResidual_nonneg [SeminormedAddCommGroup B₀] (B : X → Q → B₀) (u : X) (q : Q) :
    0 ≤ bcResidual B u q :=
  norm_nonneg _

/-- Triangle-inequality data bound: under the observation noise model `yδ = H u† + e` with
`‖e‖ ≤ δ`, the noise-free observation discrepancy satisfies `‖H u - H u†‖ ≤ r_data(u) + δ`. -/
theorem data_triangle_bound [SeminormedAddCommGroup Y] {H : X → Y} {uExact : X} {yδ : Y} {δ : ℝ}
    (hobs : HasObservationNoise H uExact yδ δ) (u : X) :
    ‖H u - H uExact‖ ≤ dataResidual H yδ u + δ := by
  have hy : ‖yδ - H uExact‖ ≤ δ := (hasObservationNoise_iff H uExact yδ δ).mp hobs
  calc
    ‖H u - H uExact‖ = ‖(H u - yδ) + (yδ - H uExact)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖H u - yδ‖ + ‖yδ - H uExact‖ := norm_add_le _ _
    _ ≤ dataResidual H yδ u + δ := by
      rw [dataResidual_def]
      exact add_le_add le_rfl hy

end ObservationAndResiduals

/-! ### 2. Optimization Residual and Total Residual Certificate -/

section OptimizationAndTotalCertificate

variable {X Q Y Z B₀ Θ : Type*}

/-- Physics-informed training loss combining data-misfit, PDE-residual, boundary/initial-condition,
and regularization terms with weights `αPde`, `αBc`, `αReg`:
`L(θ) = L_data(θ) + α_pde * L_pde(θ) + α_bc * L_bc(θ) + α_reg * L_reg(θ)`. -/
def pinnLoss (Ldata Lpde Lbc Lreg : Θ → ℝ) (αPde αBc αReg : ℝ) (θ : Θ) : ℝ :=
  Ldata θ + αPde * Lpde θ + αBc * Lbc θ + αReg * Lreg θ

/-- Definitional equation for `pinnLoss`. -/
theorem pinnLoss_def (Ldata Lpde Lbc Lreg : Θ → ℝ) (αPde αBc αReg : ℝ) (θ : Θ) :
    pinnLoss Ldata Lpde Lbc Lreg αPde αBc αReg θ =
      Ldata θ + αPde * Lpde θ + αBc * Lbc θ + αReg * Lreg θ := by
  rfl

/-- Optimization residual `r_opt(θ) = ‖∇_θ L(θ)‖` for a loss function `L : Θ → ℝ` on a real Hilbert
space `Θ`. At points where `L` is differentiable with gradient `g`, `optResidual L θ = ‖g‖`. -/
noncomputable def optResidual [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (θ : Θ) : ℝ :=
  ‖gradient L θ‖

/-- Definitional equation for `optResidual`. -/
theorem optResidual_def [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (θ : Θ) :
    optResidual L θ = ‖gradient L θ‖ := by
  rfl

/-- The optimization residual is nonnegative. -/
@[simp]
theorem optResidual_nonneg [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (θ : Θ) :
    0 ≤ optResidual L θ :=
  norm_nonneg _

/-- When `L` has Fréchet gradient `g` at `θ`, `optResidual L θ` equals `‖g‖`. -/
theorem optResidual_eq_norm_of_hasGradientAt [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] {L : Θ → ℝ} {g θ : Θ} (hg : HasGradientAt L g θ) :
    optResidual L θ = ‖g‖ := by
  rw [optResidual_def, hg.gradient]

/-- Total residual certificate combining data, physics, boundary/initial, and optimization
residuals with nonnegative scaling weights `α_pde`, `α_bc`, `α_opt`:
`η(u, q, θ) = r_data(u) + α_pde * r_pde(u, q) + α_bc * r_bc(u, q) + α_opt * r_opt(θ)`. -/
noncomputable def totalResidualCertificate [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (αPde αBc αOpt : ℝ) (u : X) (q : Q) (θ : Θ) : ℝ :=
  dataResidual H yδ u + αPde * pdeResidual N u q + αBc * bcResidual B u q +
    αOpt * optResidual L θ

/-- Definitional equation for `totalResidualCertificate`. -/
theorem totalResidualCertificate_def [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (αPde αBc αOpt : ℝ) (u : X) (q : Q) (θ : Θ) :
    totalResidualCertificate H N B L yδ αPde αBc αOpt u q θ =
      dataResidual H yδ u + αPde * pdeResidual N u q + αBc * bcResidual B u q +
        αOpt * optResidual L θ := by
  rfl

/-- The total residual certificate is nonnegative whenever all weights are nonnegative. -/
theorem totalResidualCertificate_nonneg [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    {αPde αBc αOpt : ℝ} (hPde : 0 ≤ αPde) (hBc : 0 ≤ αBc) (hOpt : 0 ≤ αOpt)
    (u : X) (q : Q) (θ : Θ) :
    0 ≤ totalResidualCertificate H N B L yδ αPde αBc αOpt u q θ := by
  rw [totalResidualCertificate_def]
  have h1 : 0 ≤ dataResidual H yδ u := dataResidual_nonneg H yδ u
  have h2 : 0 ≤ αPde * pdeResidual N u q := mul_nonneg hPde (pdeResidual_nonneg N u q)
  have h3 : 0 ≤ αBc * bcResidual B u q := mul_nonneg hBc (bcResidual_nonneg B u q)
  have h4 : 0 ≤ αOpt * optResidual L θ := mul_nonneg hOpt (optResidual_nonneg L θ)
  linarith

/-- A reconstruction `(u, q)` produced by parameters `θ` is residual-certified at level `ρ ≥ 0`
if `η(u, q, θ) ≤ ρ`. -/
def IsResidualCertified [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (αPde αBc αOpt ρ : ℝ) (u : X) (q : Q) (θ : Θ) : Prop :=
  0 ≤ ρ ∧ totalResidualCertificate H N B L yδ αPde αBc αOpt u q θ ≤ ρ

/-- Unfolding characterization of `IsResidualCertified`. -/
@[simp]
theorem isResidualCertified_iff [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (αPde αBc αOpt ρ : ℝ) (u : X) (q : Q) (θ : Θ) :
    IsResidualCertified H N B L yδ αPde αBc αOpt ρ u q θ ↔
      0 ≤ ρ ∧ totalResidualCertificate H N B L yδ αPde αBc αOpt u q θ ≤ ρ :=
  Iff.rfl

end OptimizationAndTotalCertificate

/-! ### 3. Conditional Stability and A Posteriori Error Control -/

section ConditionalStability

variable {X Q Y Z B₀ Θ : Type*}

/-- Conditional inverse stability on an admissible set `A ⊆ X × Q`: there exist a stability
constant `C_stab > 0` and an exponent `p ∈ (0, 1]` such that every `(u, q) ∈ A` satisfies
`‖q - q†‖ ≤ C_stab * (‖H u - H u†‖ + ‖N(u, q)‖ + ‖B(u, q)‖) ^ p`. -/
def HasConditionalStability [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (uExact : X) (qExact : Q)
    (cStab p : ℝ) (A : Set (X × Q)) : Prop :=
  0 < cStab ∧ 0 < p ∧ p ≤ 1 ∧
    ∀ u q, (u, q) ∈ A →
      ‖q - qExact‖ ≤ cStab * (‖H u - H uExact‖ + ‖N u q‖ + ‖B u q‖) ^ p

/-- Unfolding characterization of `HasConditionalStability`. -/
theorem hasConditionalStability_iff [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (uExact : X) (qExact : Q)
    (cStab p : ℝ) (A : Set (X × Q)) :
    HasConditionalStability H N B uExact qExact cStab p A ↔
      0 < cStab ∧ 0 < p ∧ p ≤ 1 ∧
        ∀ u q, (u, q) ∈ A →
          ‖q - qExact‖ ≤ cStab * (‖H u - H uExact‖ + ‖N u q‖ + ‖B u q‖) ^ p :=
  Iff.rfl

/-- Residual-calibrated uncertainty radius
`R_δ(u, q) = C_stab * (r_data(u) + r_pde(u, q) + r_bc(u, q) + δ) ^ p`. -/
noncomputable def uncertaintyRadius [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (yδ : Y) (cStab p δ : ℝ)
    (u : X) (q : Q) : ℝ :=
  cStab * (dataResidual H yδ u + pdeResidual N u q + bcResidual B u q + δ) ^ p

/-- Definitional equation for `uncertaintyRadius`. -/
theorem uncertaintyRadius_def [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (yδ : Y) (cStab p δ : ℝ)
    (u : X) (q : Q) :
    uncertaintyRadius H N B yδ cStab p δ u q =
      cStab * (dataResidual H yδ u + pdeResidual N u q + bcResidual B u q + δ) ^ p := by
  rfl

/-- The uncertainty radius is nonnegative when `0 ≤ C_stab` and `0 ≤ δ`. -/
theorem uncertaintyRadius_nonneg [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (yδ : Y) {cStab p δ : ℝ}
    (hc : 0 ≤ cStab) (hδ : 0 ≤ δ) (u : X) (q : Q) :
    0 ≤ uncertaintyRadius H N B yδ cStab p δ u q := by
  rw [uncertaintyRadius_def]
  have hsum : 0 ≤ dataResidual H yδ u + pdeResidual N u q + bcResidual B u q + δ := by
    have h1 := dataResidual_nonneg H yδ u
    have h2 := pdeResidual_nonneg N u q
    have h3 := bcResidual_nonneg B u q
    linarith
  exact mul_nonneg hc (Real.rpow_nonneg hsum p)

/-- Certified uncertainty set `U_δ(u, q) = {q̃ ∈ Q | ‖q̃ - q‖ ≤ R_δ(u, q)}`, expressed as the
closed ball around `q` of radius `uncertaintyRadius H N B yδ cStab p δ u q`. -/
noncomputable def certifiedUncertaintySet [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (yδ : Y) (cStab p δ : ℝ)
    (u : X) (q : Q) : Set Q :=
  Metric.closedBall q (uncertaintyRadius H N B yδ cStab p δ u q)

/-- Definitional equation for `certifiedUncertaintySet`. -/
theorem certifiedUncertaintySet_def [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (yδ : Y) (cStab p δ : ℝ)
    (u : X) (q : Q) :
    certifiedUncertaintySet H N B yδ cStab p δ u q =
      Metric.closedBall q (uncertaintyRadius H N B yδ cStab p δ u q) := by
  rfl

/-- Membership characterization for `certifiedUncertaintySet`:
`q̃ ∈ U_δ(u, q) ↔ ‖q̃ - q‖ ≤ R_δ(u, q)`. -/
@[simp]
theorem mem_certifiedUncertaintySet_iff [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (yδ : Y) (cStab p δ : ℝ)
    (u : X) (q qTilde : Q) :
    qTilde ∈ certifiedUncertaintySet H N B yδ cStab p δ u q ↔
      ‖qTilde - q‖ ≤ uncertaintyRadius H N B yδ cStab p δ u q := by
  rw [certifiedUncertaintySet_def, Metric.mem_closedBall, dist_eq_norm]

/-- Operational residual-calibrated radius including residual scaling weights and the
optimization residual:
`R_δ^op(u, q, θ) = C_stab * (r_data(u) + α_pde * r_pde(u, q) + α_bc * r_bc(u, q) + δ +
α_opt * r_opt(θ)) ^ p`. -/
noncomputable def operationalRadius [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (cStab p δ αPde αBc αOpt : ℝ) (u : X) (q : Q) (θ : Θ) : ℝ :=
  cStab * (dataResidual H yδ u + αPde * pdeResidual N u q + αBc * bcResidual B u q + δ +
    αOpt * optResidual L θ) ^ p

/-- Definitional equation for `operationalRadius`. -/
theorem operationalRadius_def [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (cStab p δ αPde αBc αOpt : ℝ) (u : X) (q : Q) (θ : Θ) :
    operationalRadius H N B L yδ cStab p δ αPde αBc αOpt u q θ =
      cStab * (dataResidual H yδ u + αPde * pdeResidual N u q + αBc * bcResidual B u q + δ +
        αOpt * optResidual L θ) ^ p := by
  rfl

/-- The operational radius is expressed directly in terms of the total residual certificate `η`
and the noise level `δ`. -/
theorem operationalRadius_eq_totalResidualCertificate [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    (cStab p δ αPde αBc αOpt : ℝ) (u : X) (q : Q) (θ : Θ) :
    operationalRadius H N B L yδ cStab p δ αPde αBc αOpt u q θ =
      cStab * (totalResidualCertificate H N B L yδ αPde αBc αOpt u q θ + δ) ^ p := by
  rw [operationalRadius_def, totalResidualCertificate_def]
  congr 2
  ring

/-- When the scaling weights satisfy `1 ≤ α_pde`, `1 ≤ α_bc`, and `0 ≤ α_opt`, the operational
radius dominates the theoretical uncertainty radius `R_δ(u, q)`. -/
theorem uncertaintyRadius_le_operationalRadius [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀] [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (H : X → Y) (N : X → Q → Z) (B : X → Q → B₀) (L : Θ → ℝ) (yδ : Y)
    {cStab p δ αPde αBc αOpt : ℝ} (hc : 0 ≤ cStab) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hPde : 1 ≤ αPde) (hBc : 1 ≤ αBc) (hOpt : 0 ≤ αOpt) (u : X) (q : Q) (θ : Θ) :
    uncertaintyRadius H N B yδ cStab p δ u q ≤
      operationalRadius H N B L yδ cStab p δ αPde αBc αOpt u q θ := by
  rw [uncertaintyRadius_def, operationalRadius_def]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hp) hc
  · have h1 := dataResidual_nonneg H yδ u
    have h2 := pdeResidual_nonneg N u q
    have h3 := bcResidual_nonneg B u q
    linarith
  · have h2 : pdeResidual N u q ≤ αPde * pdeResidual N u q :=
      le_mul_of_one_le_left (pdeResidual_nonneg N u q) hPde
    have h3 : bcResidual B u q ≤ αBc * bcResidual B u q :=
      le_mul_of_one_le_left (bcResidual_nonneg B u q) hBc
    have h4 : 0 ≤ αOpt * optResidual L θ := mul_nonneg hOpt (optResidual_nonneg L θ)
    linarith

/-- **Residual a posteriori error bound**: under the additive observation model `yδ = H u† + e`
(`‖e‖ ≤ δ`) and conditional inverse stability on the admissible set `A`, every admissible
reconstruction `(uHat, qHat) ∈ A` satisfies
`‖qHat - q†‖ ≤ C_stab * (r_data(uHat) + r_pde(uHat, qHat) + r_bc(uHat, qHat) + δ) ^ p`. -/
theorem residual_a_posteriori_error_bound [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) :
    ‖qHat - qExact‖ ≤
      cStab * (dataResidual H yδ uHat + pdeResidual N uHat qHat +
        bcResidual B uHat qHat + δ) ^ p := by
  rcases hstab with ⟨hc, hp, _, hbound⟩
  have hdata := data_triangle_bound hobs uHat
  have hsum_nonneg : 0 ≤ ‖H uHat - H uExact‖ + ‖N uHat qHat‖ + ‖B uHat qHat‖ := by
    have h1 : 0 ≤ ‖H uHat - H uExact‖ := norm_nonneg _
    have h2 : 0 ≤ ‖N uHat qHat‖ := norm_nonneg _
    have h3 : 0 ≤ ‖B uHat qHat‖ := norm_nonneg _
    linarith
  have hsum_le :
      ‖H uHat - H uExact‖ + ‖N uHat qHat‖ + ‖B uHat qHat‖ ≤
        dataResidual H yδ uHat + pdeResidual N uHat qHat + bcResidual B uHat qHat + δ := by
    rw [pdeResidual_def, bcResidual_def]
    linarith
  calc
    ‖qHat - qExact‖ ≤ cStab * (‖H uHat - H uExact‖ + ‖N uHat qHat‖ + ‖B uHat qHat‖) ^ p :=
      hbound uHat qHat hadm
    _ ≤ cStab *
        (dataResidual H yδ uHat + pdeResidual N uHat qHat + bcResidual B uHat qHat + δ) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum_nonneg hsum_le hp.le) hc.le

/-- **Residual a posteriori error bound** stated in terms of `uncertaintyRadius`. -/
theorem norm_sub_le_uncertaintyRadius [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) :
    ‖qHat - qExact‖ ≤ uncertaintyRadius H N B yδ cStab p δ uHat qHat := by
  rw [uncertaintyRadius_def]
  exact residual_a_posteriori_error_bound hobs hstab hadm

/-- **Certified containment**: under the observation noise model and conditional inverse stability,
the exact unknown parameter `q†` lies in the certified uncertainty set `U_δ(uHat, qHat)` for every
admissible reconstruction `(uHat, qHat) ∈ A`. -/
theorem certified_containment [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Z} {B : X → Q → B₀} {uExact : X} {qExact : Q} {yδ : Y}
    {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H N B uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) :
    qExact ∈ certifiedUncertaintySet H N B yδ cStab p δ uHat qHat := by
  rw [mem_certifiedUncertaintySet_iff, norm_sub_rev]
  exact norm_sub_le_uncertaintyRadius hobs hstab hadm

end ConditionalStability

end Papers.arxiv_2606_07153
