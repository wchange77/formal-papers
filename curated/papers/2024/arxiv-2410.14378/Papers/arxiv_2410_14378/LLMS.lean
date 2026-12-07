module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.Properness

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Tessarine LLMS Estimation, `𝕋_k`-Proper Dimension Reduction, and Innovations

This module formalizes the `𝕋`-linear least-mean-squares (LLMS) projection theory underlying
Section 2 (Remark 1), Section 3 dimension reduction (`template.tex:579`), and Appendix A
(`template.tex:1144-1205`) of `arXiv:2410.14378v1`.

## Main declarations

- `Papers.«arxiv-2410.14378».mse`: real mean-squared estimation error `∑ i, E[‖X_i - X̂_i‖²]`.
- `Papers.«arxiv-2410.14378».IsLLMSProj`: `𝕋`-linear LLMS projection characterization (linear span
  membership plus orthogonality `Γ_{(X - X̂) Y} = 0`).
- `Papers.«arxiv-2410.14378».mse_eq_add_of_isLLMSProj`, `mse_le_of_isLLMSProj`,
  `ae_eq_of_isLLMSProj`: Pythagorean MSE decomposition, global optimality over all `𝕋`-linear
  estimators, and almost-everywhere uniqueness.
- `Papers.«arxiv-2410.14378».isLLMSProj_mul_inv`, `errCov_of_isLLMSProj`: normal equations,
  explicit gain `Γ_{XY} Γ_{YY}⁻¹`, and error pseudo-covariance formula.
- `Papers.«arxiv-2410.14378».isLLMSProj_wl_of_proper_blockDiag`: `𝕋_k`-proper dimension-reduction
  theorem (Remark 1 and Section 3) showing that any `𝕋_k`-proper LLMS estimator coincides a.e. with
  the full `4n`-dimensional widely linear (WL) LLMS estimator.
- `Papers.«arxiv-2410.14378».isLLMSProj_innovations_step`, `errCov_innovations_step`: recursive
  orthogonal-innovations update and error-covariance recursion (Appendix A).

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Remark 1 (`template.tex:358-365`) & Section 3 dimension reduction (`template.tex:579`):
  `isLLMSProj_wl_of_proper_blockDiag`, `mse_wl_eq_reduced_of_proper_blockDiag`.
- Appendix A innovations framework (`template.tex:1146-1195`): `isLLMSProj_innovations_step`,
  `errCov_innovations_step`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2410_14378

section LLMSProjection

variable {Ω ι κ μ : Type*} [MeasurableSpace Ω]

private lemma norm_add_sq_tessarine (u v : Tessarine) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * rePart (u * star v) := by
  rw [← mkTessarine_parts u, ← mkTessarine_parts v]
  set a := rePart u; set b := etaPart u; set c := etaPrimePart u; set d := etaDoublePrimePart u
  set a' := rePart v; set b' := etaPart v; set c' := etaPrimePart v
  set d' := etaDoublePrimePart v
  have hadd : mkTessarine a b c d + mkTessarine a' b' c' d' =
      mkTessarine (a + a') (b + b') (c + c') (d + d') := by
    simp only [mkTessarine_def, add_smul]; abel
  have hmul : mkTessarine a b c d * star (mkTessarine a' b' c' d') =
      mkTessarine (a * a' + b * b' + c * c' + d * d')
        (b * a' - a * b' + d * c' - c * d')
        (c * a' + d * b' + a * c' + b * d')
        (d * a' - c * b' + b * c' - a * d') := by
    rw [star_mkTessarine]
    have h1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
    have h2 : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
    simp only [mkTessarine_def, add_mul, mul_add, mul_neg, smul_mul_smul_comm,
      mul_one, one_mul, eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
      eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
      eta_mul_etaDoublePrime, h1, h2, smul_neg, neg_smul, add_smul, sub_smul]
    module
  rw [hadd, hmul, rePart_mkTessarine, norm_sq_tessarine, norm_sq_tessarine, norm_sq_tessarine,
    Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [tessarinePart_zero, tessarinePart_one, tessarinePart_two, tessarinePart_three,
    rePart_mkTessarine, etaPart_mkTessarine, etaPrimePart_mkTessarine,
    etaDoublePrimePart_mkTessarine]
  ring

private lemma finite_tessarine_llms : Module.Finite ℝ Tessarine :=
  Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)

private lemma complete_tessarine_llms : CompleteSpace Tessarine := by
  have : Module.Finite ℝ Tessarine := finite_tessarine_llms
  exact FiniteDimensional.completeSpace ℝ Tessarine

private noncomputable def rePartCLM : Tessarine →L[ℝ] ℝ :=
  { rePart with
    cont := by
      have : Module.Finite ℝ Tessarine := finite_tessarine_llms
      exact LinearMap.continuous_of_finiteDimensional rePart }

/-- Mean-squared estimation error `∑ i, E[‖X_i - X̂_i‖²]` of an estimator `Xhat` for `X`. -/
noncomputable def mse [Fintype ι] (P : Measure Ω)
    (X Xhat : Ω → ι → Tessarine) : ℝ :=
  ∑ i : ι, ∫ ω, ‖X ω i - Xhat ω i‖ ^ 2 ∂P

/-- `Xhat` is a `𝕋`-linear LLMS projection of `X` onto `Y` iff `Xhat = G *ᵥ Y` for some
deterministic tessarine matrix `G` and the estimation error `X - Xhat` is orthogonal to `Y`
(`Γ_{(X - Xhat) Y} = 0`). -/
def IsLLMSProj [Fintype κ] (P : Measure Ω)
    (X : Ω → ι → Tessarine) (Y : Ω → κ → Tessarine) (Xhat : Ω → ι → Tessarine) : Prop :=
  (∃ G : Matrix ι κ Tessarine, Xhat = fun ω ↦ G *ᵥ Y ω) ∧
    pseudoCorr P (fun ω ↦ X ω - Xhat ω) Y = 0

/-- Normal-equation characterization of `IsLLMSProj`: `G *ᵥ Y` is an LLMS projection of `X`
onto `Y` iff `G * Γ_{YY} = Γ_{XY}`. -/
theorem isLLMSProj_iff_normalEq [Fintype κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y)
    (G : Matrix ι κ Tessarine) :
    IsLLMSProj P X Y (fun ω ↦ G *ᵥ Y ω) ↔ G * pseudoCorr P Y Y = pseudoCorr P X Y := by
  constructor
  · rintro ⟨_, horth⟩
    rw [pseudoCorr_sub_left hX (hY.mulVec G) hY, pseudoCorr_mulVec_left G hY hY,
      sub_eq_zero] at horth
    exact horth.symm
  · intro hnorm
    refine ⟨⟨G, rfl⟩, ?_⟩
    rw [pseudoCorr_sub_left hX (hY.mulVec G) hY, pseudoCorr_mulVec_left G hY hY, hnorm, sub_self]

/-- Pythagorean MSE decomposition: if `Xhat` is an LLMS projection of `X` onto `Y`, then for
every `𝕋`-linear estimator `H *ᵥ Y`, `mse(X, H Y) = mse(X, Xhat) + mse(Xhat, H Y)`. -/
theorem mse_eq_add_of_isLLMSProj [Fintype ι] [Fintype κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} {Xhat : Ω → ι → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) (hproj : IsLLMSProj P X Y Xhat)
    (H : Matrix ι κ Tessarine) :
    mse P X (fun ω ↦ H *ᵥ Y ω) =
      mse P X Xhat + mse P Xhat (fun ω ↦ H *ᵥ Y ω) := by
  have : CompleteSpace Tessarine := complete_tessarine_llms
  rcases hproj with ⟨⟨G, rfl⟩, horth⟩
  have hGX : IsL2 P (fun ω ↦ G *ᵥ Y ω) := hY.mulVec G
  have hHX : IsL2 P (fun ω ↦ H *ᵥ Y ω) := hY.mulVec H
  have hE : IsL2 P (fun ω ↦ X ω - G *ᵥ Y ω) := hX.sub hGX
  have hD : IsL2 P (fun ω ↦ G *ᵥ Y ω - H *ᵥ Y ω) := hGX.sub hHX
  have hD_eq : (fun ω ↦ G *ᵥ Y ω - H *ᵥ Y ω) = (fun ω ↦ (G - H) *ᵥ Y ω) := by
    funext ω; rw [Matrix.sub_mulVec]
  have hcross_zero : ∀ i : ι,
      ∫ ω, (X ω i - (G *ᵥ Y ω) i) * star ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i) ∂P = 0 := by
    intro i
    change pseudoCorr P (fun ω ↦ X ω - G *ᵥ Y ω) (fun ω ↦ G *ᵥ Y ω - H *ᵥ Y ω) i i = 0
    rw [hD_eq, pseudoCorr_mulVec_right (G - H) hE hY, horth, Matrix.zero_mul, Matrix.zero_apply]
  unfold mse
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∀ ω, ‖X ω i - (H *ᵥ Y ω) i‖ ^ 2 =
      ‖X ω i - (G *ᵥ Y ω) i‖ ^ 2 + ‖(G *ᵥ Y ω) i - (H *ᵥ Y ω) i‖ ^ 2 +
      2 * rePart ((X ω i - (G *ᵥ Y ω) i) * star ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i)) := fun ω ↦ by
    have hsub : X ω i - (H *ᵥ Y ω) i =
        (X ω i - (G *ᵥ Y ω) i) + ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i) := by abel
    rw [hsub, norm_add_sq_tessarine]
  simp_rw [hsplit]
  have hint1 : Integrable (fun ω ↦ ‖X ω i - (G *ᵥ Y ω) i‖ ^ 2) P :=
    integrable_norm_sq_of_memLp (hE i)
  have hint2 : Integrable (fun ω ↦ ‖(G *ᵥ Y ω) i - (H *ᵥ Y ω) i‖ ^ 2) P :=
    integrable_norm_sq_of_memLp (hD i)
  have hint12 : Integrable
      (fun ω ↦ ‖X ω i - (G *ᵥ Y ω) i‖ ^ 2 + ‖(G *ᵥ Y ω) i - (H *ᵥ Y ω) i‖ ^ 2) P :=
    hint1.add hint2
  have hint3_base : Integrable
      (fun ω ↦ (X ω i - (G *ᵥ Y ω) i) * star ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i)) P :=
    integrable_mul_star_of_memLp (hE i) (hD i)
  have hint3 : Integrable
      (fun ω ↦ 2 * rePart ((X ω i - (G *ᵥ Y ω) i) * star ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i))) P :=
    (rePartCLM.integrable_comp hint3_base).const_mul 2
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul]
  have hre : ∫ ω, rePart ((X ω i - (G *ᵥ Y ω) i) * star ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i)) ∂P = 0 := by
    have hcomm := rePartCLM.integral_comp_comm hint3_base
    change ∫ ω, rePartCLM ((X ω i - (G *ᵥ Y ω) i) * star ((G *ᵥ Y ω) i - (H *ᵥ Y ω) i)) ∂P = 0
    rw [hcomm, hcross_zero i, map_zero]
  rw [hre, mul_zero, add_zero]

/-- Global LLMS optimality: an LLMS projection minimizes `mse` over all `𝕋`-linear estimators
`H *ᵥ Y`. -/
theorem mse_le_of_isLLMSProj [Fintype ι] [Fintype κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} {Xhat : Ω → ι → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) (hproj : IsLLMSProj P X Y Xhat)
    (H : Matrix ι κ Tessarine) :
    mse P X Xhat ≤ mse P X (fun ω ↦ H *ᵥ Y ω) := by
  rw [mse_eq_add_of_isLLMSProj hX hY hproj H]
  have hnonneg : 0 ≤ mse P Xhat (fun ω ↦ H *ᵥ Y ω) :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- Almost-everywhere uniqueness of the `𝕋`-linear LLMS projection. -/
theorem ae_eq_of_isLLMSProj [Fintype κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} {Xhat₁ Xhat₂ : Ω → ι → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y)
    (h1 : IsLLMSProj P X Y Xhat₁) (h2 : IsLLMSProj P X Y Xhat₂) (i : ι) :
    (fun ω ↦ Xhat₁ ω i) =ᵐ[P] (fun ω ↦ Xhat₂ ω i) := by
  have : CompleteSpace Tessarine := complete_tessarine_llms
  rcases h1 with ⟨⟨G₁, rfl⟩, horth₁⟩
  rcases h2 with ⟨⟨G₂, rfl⟩, horth₂⟩
  have hD : IsL2 P (fun ω ↦ G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) := (hY.mulVec G₁).sub (hY.mulVec G₂)
  have hD_eq : (fun ω ↦ G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) = fun ω ↦ (G₁ - G₂) *ᵥ Y ω := by
    funext ω; rw [Matrix.sub_mulVec]
  have hD_orth_Y : pseudoCorr P (fun ω ↦ G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) Y = 0 := by
    have hrew : (fun ω ↦ G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) =
        fun ω ↦ (X ω - G₂ *ᵥ Y ω) - (X ω - G₁ *ᵥ Y ω) := by funext ω; abel
    rw [hrew, pseudoCorr_sub_left (hX.sub (hY.mulVec G₂)) (hX.sub (hY.mulVec G₁)) hY,
      horth₂, horth₁, sub_self]
  have hD_self : ∫ ω, (G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) i * star ((G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) i) ∂P = 0 := by
    change pseudoCorr P (fun ω ↦ G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) (fun ω ↦ G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) i i = 0
    rw [hD_eq, pseudoCorr_mulVec_right (G₁ - G₂) (hY.mulVec (G₁ - G₂)) hY,
      ← hD_eq, hD_orth_Y, Matrix.zero_mul, Matrix.zero_apply]
  have hnorm_eq : ∀ z : Tessarine, ‖z‖ ^ 2 = rePart (z * star z) := fun z ↦ by
    have h1 := norm_add_sq_tessarine z z
    have h2 : ‖z + z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
      have : z + z = (2 : ℝ) • z := by rw [two_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    linarith
  have hi : ∫ ω, ‖(G₁ *ᵥ Y ω) i - (G₂ *ᵥ Y ω) i‖ ^ 2 ∂P = 0 := by
    simp_rw [hnorm_eq]
    have hint := integrable_mul_star_of_memLp (hD i) (hD i)
    have hcomm := rePartCLM.integral_comp_comm hint
    change ∫ ω, rePartCLM ((G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) i * star ((G₁ *ᵥ Y ω - G₂ *ᵥ Y ω) i)) ∂P = 0
    rw [hcomm, hD_self, map_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _)
    (integrable_norm_sq_of_memLp (hD i))).1 hi
  filter_upwards [hae] with ω hω
  simp only [Pi.sub_apply, Pi.zero_apply] at hω
  have hnorm : ‖(G₁ *ᵥ Y ω) i - (G₂ *ᵥ Y ω) i‖ = 0 := by
    nlinarith [norm_nonneg ((G₁ *ᵥ Y ω) i - (G₂ *ᵥ Y ω) i)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- Explicit LLMS projection when the Gram matrix `Γ_{YY}` is invertible (`IsUnit`):
`Xhat = (Γ_{XY} * Γ_{YY}⁻¹) *ᵥ Y`. -/
theorem isLLMSProj_mul_inv [Fintype κ] [DecidableEq κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) (hunit : IsUnit (pseudoCorr P Y Y)) :
    IsLLMSProj P X Y (fun ω ↦ (pseudoCorr P X Y * (pseudoCorr P Y Y)⁻¹) *ᵥ Y ω) := by
  rw [isLLMSProj_iff_normalEq hX hY, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hunit), Matrix.mul_one]

/-- Error pseudo-covariance formula for any LLMS projection:
`Γ_{(X - Xhat)(X - Xhat)} = Γ_{XX} - G * Γ_{YX}` (and `Γ_{XX} - Γ_{XY} * Γ_{YY}⁻¹ * Γ_{YX}`
when `Γ_{YY}` is invertible). -/
theorem errCov_of_isLLMSProj [Fintype κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (hX : IsL2 P X) (hY : IsL2 P Y) {G : Matrix ι κ Tessarine}
    (hproj : IsLLMSProj P X Y (fun ω ↦ G *ᵥ Y ω)) :
    pseudoCorr P (fun ω ↦ X ω - G *ᵥ Y ω) (fun ω ↦ X ω - G *ᵥ Y ω) =
      pseudoCorr P X X - G * pseudoCorr P Y X := by
  have hGX : IsL2 P (fun ω ↦ G *ᵥ Y ω) := hY.mulVec G
  have hE : IsL2 P (fun ω ↦ X ω - G *ᵥ Y ω) := hX.sub hGX
  rw [pseudoCorr_sub_right hE hX hGX, pseudoCorr_mulVec_right G hE hY, hproj.2,
    Matrix.zero_mul, sub_zero, pseudoCorr_sub_left hX hGX hX, pseudoCorr_mulVec_left G hY hX]

/-- Linearity: LLMS projection of `X₁ + X₂` onto `Y` is the sum of their LLMS projections. -/
theorem IsLLMSProj.add [Fintype κ] {P : Measure Ω}
    {X₁ X₂ : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} {Xhat₁ Xhat₂ : Ω → ι → Tessarine}
    (hX₁ : IsL2 P X₁) (hX₂ : IsL2 P X₂) (hY : IsL2 P Y)
    (h1 : IsLLMSProj P X₁ Y Xhat₁) (h2 : IsLLMSProj P X₂ Y Xhat₂) :
    IsLLMSProj P (fun ω ↦ X₁ ω + X₂ ω) Y (fun ω ↦ Xhat₁ ω + Xhat₂ ω) := by
  rcases h1 with ⟨⟨G₁, rfl⟩, horth₁⟩
  rcases h2 with ⟨⟨G₂, rfl⟩, horth₂⟩
  refine ⟨⟨G₁ + G₂, by funext ω; rw [Matrix.add_mulVec]⟩, ?_⟩
  have hrew : (fun ω ↦ X₁ ω + X₂ ω - (G₁ *ᵥ Y ω + G₂ *ᵥ Y ω)) =
      fun ω ↦ (X₁ ω - G₁ *ᵥ Y ω) + (X₂ ω - G₂ *ᵥ Y ω) := by
    funext ω; abel
  rw [hrew, pseudoCorr_add_left (hX₁.sub (hY.mulVec G₁)) (hX₂.sub (hY.mulVec G₂)) hY,
    horth₁, horth₂, add_zero]

/-- Linearity: LLMS projection of `A *ᵥ X` onto `Y` is `A *ᵥ Xhat`. -/
theorem IsLLMSProj.mulVec [Fintype κ] [Fintype μ] {P : Measure Ω}
    (A : Matrix ι μ Tessarine) {X : Ω → μ → Tessarine} {Y : Ω → κ → Tessarine}
    {Xhat : Ω → μ → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y)
    (hproj : IsLLMSProj P X Y Xhat) :
    IsLLMSProj P (fun ω ↦ A *ᵥ X ω) Y (fun ω ↦ A *ᵥ Xhat ω) := by
  rcases hproj with ⟨⟨G, rfl⟩, horth⟩
  refine ⟨⟨A * G, by funext ω; rw [Matrix.mulVec_mulVec]⟩, ?_⟩
  have hrew : (fun ω ↦ A *ᵥ X ω - A *ᵥ (G *ᵥ Y ω)) = fun ω ↦ A *ᵥ (X ω - G *ᵥ Y ω) := by
    funext ω; rw [Matrix.mulVec_sub]
  rw [hrew, pseudoCorr_mulVec_left A (hX.sub (hY.mulVec G)) hY, horth, Matrix.mul_zero]

/-- If `X` is already in the `𝕋`-linear span of `Y`, then `X` is its own LLMS projection. -/
theorem isLLMSProj_of_eq_mulVec [Fintype κ] {P : Measure Ω}
    (A : Matrix ι κ Tessarine) (Y : Ω → κ → Tessarine) :
    IsLLMSProj P (fun ω ↦ A *ᵥ Y ω) Y (fun ω ↦ A *ᵥ Y ω) := by
  refine ⟨⟨A, rfl⟩, ?_⟩
  have hzero : (fun ω ↦ A *ᵥ Y ω - A *ᵥ Y ω) = fun _ _ ↦ (0 : Tessarine) := by
    funext ω i; simp
  rw [hzero, pseudoCorr_zero_left]

/-- If `X` is orthogonal to `Y`, then `0` is an LLMS projection of `X` onto `Y`. -/
theorem isLLMSProj_zero_of_orth [Fintype κ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine}
    (horth : pseudoCorr P X Y = 0) :
    IsLLMSProj P X Y (fun _ _ ↦ (0 : Tessarine)) := by
  refine ⟨⟨0, by funext ω i; simp⟩, ?_⟩
  have hsub : (fun ω ↦ X ω - fun _ ↦ (0 : Tessarine)) = X := by
    funext ω i; simp
  rw [hsub, horth]

/-- If `Xhat` is an LLMS projection of `X` onto `Y`, then `Xhat` is also an LLMS projection of
`X` onto any `Z` spanning the exact same `𝕋`-linear subspace as `Y` (`Y = A *ᵥ Z` and
`Z = B *ᵥ Y`). -/
theorem IsLLMSProj.of_equiv_span [Fintype κ] [Fintype μ] {P : Measure Ω}
    {X : Ω → ι → Tessarine} {Y : Ω → κ → Tessarine} {Z : Ω → μ → Tessarine}
    {Xhat : Ω → ι → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y)
    (A : Matrix κ μ Tessarine) (B : Matrix μ κ Tessarine)
    (hYZ : ∀ ω, Y ω = A *ᵥ Z ω) (hZY : ∀ ω, Z ω = B *ᵥ Y ω)
    (hproj : IsLLMSProj P X Y Xhat) :
    IsLLMSProj P X Z Xhat := by
  rcases hproj with ⟨⟨G, rfl⟩, horth⟩
  refine ⟨⟨G * A, by funext ω; rw [← Matrix.mulVec_mulVec, ← hYZ ω]⟩, ?_⟩
  have hZeq : Z = fun ω ↦ B *ᵥ Y ω := funext hZY
  rw [hZeq, pseudoCorr_mulVec_right B (hX.sub (hY.mulVec G)) hY, horth, Matrix.zero_mul]

end LLMSProjection

section DimensionReduction

variable {Ω ι_obs ι_x ι_y : Type*} [MeasurableSpace Ω]

/-- **`𝕋_k`-Proper Dimension-Reduction Theorem**:
Suppose `X : Ω → ι_x → 𝕋` and a finite family of observations `Y : ι_obs → Ω → ι_y → 𝕋` satisfy
`𝕋_k`-proper block vanishing (`k ≤ 4`, notably `k = 1` or `k = 2`), meaning the first `k`
conjugation blocks of `augVec X` and `augVec (Y s)` are orthogonal to the remaining `4 - k`
blocks of every `augVec (Y s')`. Then any `𝕋_k`-proper LLMS estimator `Xhat_k` of the reduced
`k`-block state `X_k` from the reduced `k`-block observations `{Y_k s}` is already a full
widely-linear (WL) LLMS estimator of `X_k` from `{augVec (Y s)}`, and therefore coincides a.e.
with the full WL LLMS estimator and attains the exact same MSE. -/
theorem isLLMSProj_wl_of_proper_blockDiag
    [Fintype ι_obs] [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    {P : Measure Ω} (k : ℕ) (hk : k ≤ 4)
    {X : Ω → ι_x → Tessarine} {Y : ι_obs → Ω → ι_y → Tessarine}
    (hX : IsL2 P X) (hY : ∀ s, IsL2 P (Y s))
    (hcross : ∀ (s : ι_obs) (a : Fin k) (b : Fin 4) (i : ι_x) (j : ι_y), k ≤ b.val →
      pseudoCorr P (fun ω ↦ augVec (X ω)) (fun ω ↦ augVec (Y s ω))
        (Fin.castLE hk a, i) (b, j) = 0)
    (hauto : ∀ (s s' : ι_obs) (a : Fin k) (b : Fin 4) (i j : ι_y), k ≤ b.val →
      pseudoCorr P (fun ω ↦ augVec (Y s ω)) (fun ω ↦ augVec (Y s' ω))
        (Fin.castLE hk a, i) (b, j) = 0)
    {Xhat_k : Ω → Fin k × ι_x → Tessarine}
    (hproj : IsLLMSProj P
      (fun ω ↦ projBlock k hk ι_x *ᵥ augVec (X ω))
      (fun ω (p : ι_obs × Fin k × ι_y) ↦ (projBlock k hk ι_y *ᵥ augVec (Y p.1 ω)) p.2)
      Xhat_k) :
    IsLLMSProj P
      (fun ω ↦ projBlock k hk ι_x *ᵥ augVec (X ω))
      (fun ω (p : ι_obs × Fin 4 × ι_y) ↦ augVec (Y p.1 ω) p.2)
      Xhat_k := by
  classical
  rcases hproj with ⟨⟨G, rfl⟩, horth⟩
  let P_obs : Matrix (ι_obs × Fin k × ι_y) (ι_obs × Fin 4 × ι_y) Tessarine :=
    Matrix.of fun p q ↦ if p.1 = q.1 then projBlock k hk ι_y p.2 q.2 else 0
  have hYred_eq :
      (fun ω (p : ι_obs × Fin k × ι_y) ↦ (projBlock k hk ι_y *ᵥ augVec (Y p.1 ω)) p.2) =
      fun ω ↦ P_obs *ᵥ (fun q : ι_obs × Fin 4 × ι_y ↦ augVec (Y q.1 ω) q.2) := by
    funext ω ⟨s, a, i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, P_obs, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte]
    · intro s' _ hs'
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Ne.symm hs']
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  refine ⟨⟨G * P_obs, by
    funext ω
    rw [← Matrix.mulVec_mulVec]
    exact congrArg (G *ᵥ ·) (congrFun hYred_eq ω)⟩, ?_⟩
  refine Matrix.ext fun ⟨a, i⟩ ⟨s', b, j⟩ ↦ ?_
  by_cases hb : b.val < k
  · have h0 := congrArg
      (fun M : Matrix (Fin k × ι_x) (ι_obs × Fin k × ι_y) Tessarine ↦
        M (a, i) (s', ⟨b.val, hb⟩, j)) horth
    simpa [pseudoCorr_apply, projBlock_mulVec] using h0
  · have hge : k ≤ b.val := Nat.le_of_not_lt hb
    have hXk : IsL2 P (fun ω ↦ projBlock k hk ι_x *ᵥ augVec (X ω)) :=
      hX.augVec.mulVec _
    have hYred : IsL2 P
        (fun ω (p : ι_obs × Fin k × ι_y) ↦ (projBlock k hk ι_y *ᵥ augVec (Y p.1 ω)) p.2) := by
      rintro ⟨s, c, l⟩
      simpa [projBlock_mulVec] using ((hY s).augVec) (Fin.castLE hk c, l)
    have hYfull : IsL2 P (fun ω (p : ι_obs × Fin 4 × ι_y) ↦ augVec (Y p.1 ω) p.2) := by
      rintro ⟨s, c, l⟩
      exact (hY s).augVec (c, l)
    have hsub := pseudoCorr_sub_left hXk (hYred.mulVec G) hYfull
    have hentry := congrArg
      (fun M : Matrix (Fin k × ι_x) (ι_obs × Fin 4 × ι_y) Tessarine ↦
        M (a, i) (s', b, j)) hsub
    rw [hentry, Matrix.sub_apply, Matrix.zero_apply]
    have hterm1 : pseudoCorr P (fun ω ↦ projBlock k hk ι_x *ᵥ augVec (X ω))
        (fun ω (p : ι_obs × Fin 4 × ι_y) ↦ augVec (Y p.1 ω) p.2) (a, i) (s', b, j) = 0 := by
      simpa [pseudoCorr_apply, projBlock_mulVec] using hcross s' a b i j hge
    have hterm2 : pseudoCorr P
        (fun ω ↦ G *ᵥ fun (p : ι_obs × Fin k × ι_y) ↦ (projBlock k hk ι_y *ᵥ augVec (Y p.1 ω)) p.2)
        (fun ω (p : ι_obs × Fin 4 × ι_y) ↦ augVec (Y p.1 ω) p.2) (a, i) (s', b, j) = 0 := by
      rw [pseudoCorr_mulVec_left G hYred hYfull, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rcases p with ⟨s, c, l⟩
      have hauto' : pseudoCorr P
          (fun ω (q : ι_obs × Fin k × ι_y) ↦ (projBlock k hk ι_y *ᵥ augVec (Y q.1 ω)) q.2)
          (fun ω (q : ι_obs × Fin 4 × ι_y) ↦ augVec (Y q.1 ω) q.2) (s, c, l) (s', b, j) = 0 := by
        simpa [pseudoCorr_apply, projBlock_mulVec] using hauto s s' c b l j hge
      rw [hauto', mul_zero]
    rw [hterm1, hterm2, sub_self]

end DimensionReduction

section Innovations

variable {Ω ι κ_prev κ_new : Type*} [MeasurableSpace Ω]

/-- **One-Step Orthogonal Innovations Update**:
Let `Y_prev` be past observations, `Y_new` be a new observation, `Y_hat_prev` be the LLMS
projection of `Y_new` onto `Y_prev`, and `eps := Y_new - Y_hat_prev` be the innovation vector.
If `Xhat_prev` is the LLMS projection of `X` onto `Y_prev` and `Ω = Γ_{eps, eps}` is invertible,
then `Xhat_new = Xhat_prev + (Γ_{X, eps} * Ω⁻¹) *ᵥ eps` is the LLMS projection of `X` onto
the combined observations `(Y_prev, Y_new)`. -/
theorem isLLMSProj_innovations_step
    [Fintype κ_prev] [Fintype κ_new] [DecidableEq κ_new] {P : Measure Ω}
    {X : Ω → ι → Tessarine}
    {Y_prev : Ω → κ_prev → Tessarine} {Y_new : Ω → κ_new → Tessarine}
    {Y_hat_prev : Ω → κ_new → Tessarine} {Xhat_prev : Ω → ι → Tessarine}
    (hX : IsL2 P X) (hYp : IsL2 P Y_prev) (hYn : IsL2 P Y_new)
    (hYproj : IsLLMSProj P Y_new Y_prev Y_hat_prev)
    (hXproj : IsLLMSProj P X Y_prev Xhat_prev)
    (hOmega : IsUnit (pseudoCorr P (fun ω ↦ Y_new ω - Y_hat_prev ω)
      (fun ω ↦ Y_new ω - Y_hat_prev ω))) :
    IsLLMSProj P X (fun ω ↦ Sum.elim (Y_prev ω) (Y_new ω))
      (fun ω ↦ Xhat_prev ω +
        (pseudoCorr P X (fun ω ↦ Y_new ω - Y_hat_prev ω) *
          (pseudoCorr P (fun ω ↦ Y_new ω - Y_hat_prev ω)
            (fun ω ↦ Y_new ω - Y_hat_prev ω))⁻¹) *ᵥ (Y_new ω - Y_hat_prev ω)) := by
  let eps : Ω → κ_new → Tessarine := fun ω ↦ Y_new ω - Y_hat_prev ω
  let L : Matrix ι κ_new Tessarine := pseudoCorr P X eps * (pseudoCorr P eps eps)⁻¹
  rcases hYproj with ⟨⟨Gy, hGy⟩, hYorth⟩
  rcases hXproj with ⟨⟨Gx, hGx⟩, hXorth⟩
  have hYhatL2 : IsL2 P Y_hat_prev := by rw [hGy]; exact hYp.mulVec Gy
  have hXhatL2 : IsL2 P Xhat_prev := by rw [hGx]; exact hYp.mulVec Gx
  have hepsL2 : IsL2 P eps := hYn.sub hYhatL2
  have hYcombL2 : IsL2 P (fun ω ↦ Sum.elim (Y_prev ω) (Y_new ω)) := by
    rintro (j | j)
    · exact hYp j
    · exact hYn j
  -- Span membership: Xhat_prev + L *ᵥ (Y_new - Gy *ᵥ Y_prev) = (Gx - L * Gy) *ᵥ Y_prev + L *ᵥ Y_new
  let G_comb : Matrix ι (κ_prev ⊕ κ_new) Tessarine :=
    Matrix.of fun i q ↦ match q with
      | Sum.inl j => (Gx - L * Gy) i j
      | Sum.inr j => L i j
  have hspan : (fun ω ↦ Xhat_prev ω + L *ᵥ eps ω) =
      fun ω ↦ G_comb *ᵥ Sum.elim (Y_prev ω) (Y_new ω) := by
    funext ω i
    have h1 : (Xhat_prev ω + L *ᵥ eps ω) i =
        ((Gx - L * Gy) *ᵥ Y_prev ω) i + (L *ᵥ Y_new ω) i := by
      simp only [eps, hGx, hGy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Pi.add_apply, Pi.sub_apply]
      abel
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, G_comb, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr]
  refine ⟨⟨G_comb, hspan⟩, ?_⟩
  -- Orthogonality against both Y_prev and Y_new
  have heps_orth_Yp : pseudoCorr P eps Y_prev = 0 := hYorth
  have hXhat_orth_eps : pseudoCorr P Xhat_prev eps = 0 := by
    have hYp_orth_eps : pseudoCorr P Y_prev eps = 0 := by
      rw [← pseudoCorr_conjTranspose hepsL2 hYp, heps_orth_Yp, Matrix.conjTranspose_zero]
    rw [hGx, pseudoCorr_mulVec_left Gx hYp hepsL2, hYp_orth_eps, Matrix.mul_zero]
  have hEnew_orth_Yp : pseudoCorr P (fun ω ↦ X ω - (Xhat_prev ω + L *ᵥ eps ω)) Y_prev = 0 := by
    have hrew : (fun ω ↦ X ω - (Xhat_prev ω + L *ᵥ eps ω)) =
        fun ω ↦ (X ω - Xhat_prev ω) - L *ᵥ eps ω := by funext ω; abel
    rw [hrew, pseudoCorr_sub_left (hX.sub hXhatL2) (hepsL2.mulVec L) hYp, hXorth,
      pseudoCorr_mulVec_left L hepsL2 hYp, heps_orth_Yp, Matrix.mul_zero, sub_self]
  have hEnew_orth_eps : pseudoCorr P (fun ω ↦ X ω - (Xhat_prev ω + L *ᵥ eps ω)) eps = 0 := by
    have hrew : (fun ω ↦ X ω - (Xhat_prev ω + L *ᵥ eps ω)) =
        fun ω ↦ (X ω - Xhat_prev ω) - L *ᵥ eps ω := by funext ω; abel
    rw [hrew, pseudoCorr_sub_left (hX.sub hXhatL2) (hepsL2.mulVec L) hepsL2,
      pseudoCorr_sub_left hX hXhatL2 hepsL2, hXhat_orth_eps, sub_zero,
      pseudoCorr_mulVec_left L hepsL2 hepsL2, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hOmega), Matrix.mul_one,
      sub_self]
  have hEnew_orth_Yn : pseudoCorr P (fun ω ↦ X ω - (Xhat_prev ω + L *ᵥ eps ω)) Y_new = 0 := by
    have hYn_eq : Y_new = fun ω ↦ eps ω + Gy *ᵥ Y_prev ω := by
      funext ω; simp [eps, hGy]
    have hEnewL2 : IsL2 P (fun ω ↦ X ω - (Xhat_prev ω + L *ᵥ eps ω)) :=
      hX.sub (hXhatL2.add (hepsL2.mulVec L))
    rw [hYn_eq, pseudoCorr_add_right hEnewL2 hepsL2 (hYp.mulVec Gy),
      hEnew_orth_eps, pseudoCorr_mulVec_right Gy hEnewL2 hYp, hEnew_orth_Yp,
      Matrix.zero_mul, add_zero]
  refine Matrix.ext fun i q ↦ ?_
  rcases q with j | j
  · simpa [pseudoCorr_apply] using congrArg (fun M ↦ M i j) hEnew_orth_Yp
  · simpa [pseudoCorr_apply] using congrArg (fun M ↦ M i j) hEnew_orth_Yn

/-- **Error Pseudo-Covariance Update for One-Step Innovations**:
`P_new = P_prev - Θ * Ω⁻¹ * Θᴴ`, where `Θ = Γ_{X, eps} = Γ_{(X - Xhat_prev), eps}` and
`Ω = Γ_{eps, eps}`. -/
theorem errCov_innovations_step
    [Fintype κ_prev] [Fintype κ_new] [DecidableEq κ_new] {P : Measure Ω}
    {X : Ω → ι → Tessarine}
    {Y_prev : Ω → κ_prev → Tessarine} {Y_new : Ω → κ_new → Tessarine}
    {Y_hat_prev : Ω → κ_new → Tessarine} {Xhat_prev : Ω → ι → Tessarine}
    (hX : IsL2 P X) (hYp : IsL2 P Y_prev) (hYn : IsL2 P Y_new)
    (hYproj : IsLLMSProj P Y_new Y_prev Y_hat_prev)
    (hXproj : IsLLMSProj P X Y_prev Xhat_prev)
    (hOmega : IsUnit (pseudoCorr P (fun ω ↦ Y_new ω - Y_hat_prev ω)
      (fun ω ↦ Y_new ω - Y_hat_prev ω))) :
    let eps := fun ω ↦ Y_new ω - Y_hat_prev ω
    let Θ := pseudoCorr P X eps
    let Ω_mat := pseudoCorr P eps eps
    let Xhat_new := fun ω ↦ Xhat_prev ω + (Θ * Ω_mat⁻¹) *ᵥ eps ω
    pseudoCorr P (fun ω ↦ X ω - Xhat_new ω) (fun ω ↦ X ω - Xhat_new ω) =
      pseudoCorr P (fun ω ↦ X ω - Xhat_prev ω) (fun ω ↦ X ω - Xhat_prev ω) -
        Θ * Ω_mat⁻¹ * Θᴴ := by
  intro eps Θ Ω_mat Xhat_new
  rcases hYproj with ⟨⟨Gy, hGy⟩, hYorth⟩
  rcases hXproj with ⟨⟨Gx, hGx⟩, _⟩
  have hYhatL2 : IsL2 P Y_hat_prev := by rw [hGy]; exact hYp.mulVec Gy
  have hXhatL2 : IsL2 P Xhat_prev := by rw [hGx]; exact hYp.mulVec Gx
  have hepsL2 : IsL2 P eps := hYn.sub hYhatL2
  have hEpL2 : IsL2 P (fun ω ↦ X ω - Xhat_prev ω) := hX.sub hXhatL2
  let L : Matrix ι κ_new Tessarine := Θ * Ω_mat⁻¹
  have hXhat_orth_eps : pseudoCorr P Xhat_prev eps = 0 := by
    have hYp_orth_eps : pseudoCorr P Y_prev eps = 0 := by
      rw [← pseudoCorr_conjTranspose hepsL2 hYp, hYorth, Matrix.conjTranspose_zero]
    rw [hGx, pseudoCorr_mulVec_left Gx hYp hepsL2, hYp_orth_eps, Matrix.mul_zero]
  have hEp_eps : pseudoCorr P (fun ω ↦ X ω - Xhat_prev ω) eps = Θ := by
    rw [pseudoCorr_sub_left hX hXhatL2 hepsL2, hXhat_orth_eps, sub_zero]
  have heps_Ep : pseudoCorr P eps (fun ω ↦ X ω - Xhat_prev ω) = Θᴴ := by
    rw [← pseudoCorr_conjTranspose hEpL2 hepsL2, hEp_eps]
  have hrew : (fun ω ↦ X ω - Xhat_new ω) = fun ω ↦ (X ω - Xhat_prev ω) - L *ᵥ eps ω := by
    funext ω; simp [Xhat_new, L]; abel
  have hinv : Ω_mat⁻¹ * Ω_mat = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.1 hOmega)
  have hHerm : Ω_matᴴ = Ω_mat := pseudoCorr_self_isHermitian hepsL2
  have hinv_H : (Ω_mat⁻¹)ᴴ = Ω_mat⁻¹ := by
    have h1 : Ω_mat * (Ω_mat⁻¹)ᴴ = 1 := by
      have hmul := congrArg Matrix.conjTranspose hinv
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hHerm] at hmul
      exact hmul
    calc
      (Ω_mat⁻¹)ᴴ = (Ω_mat⁻¹ * Ω_mat) * (Ω_mat⁻¹)ᴴ := by rw [hinv, Matrix.one_mul]
      _ = Ω_mat⁻¹ * (Ω_mat * (Ω_mat⁻¹)ᴴ) := by rw [Matrix.mul_assoc]
      _ = Ω_mat⁻¹ := by rw [h1, Matrix.mul_one]
  rw [hrew, pseudoCorr_sub_left hEpL2 (hepsL2.mulVec L) (hEpL2.sub (hepsL2.mulVec L)),
    pseudoCorr_sub_right hEpL2 hEpL2 (hepsL2.mulVec L),
    pseudoCorr_sub_right (hepsL2.mulVec L) hEpL2 (hepsL2.mulVec L),
    pseudoCorr_mulVec_right L hEpL2 hepsL2,
    pseudoCorr_mulVec_left L hepsL2 hEpL2,
    pseudoCorr_mulVec_left L hepsL2 (hepsL2.mulVec L),
    pseudoCorr_mulVec_right L hepsL2 hepsL2,
    hEp_eps, heps_Ep]
  change pseudoCorr P (fun ω ↦ X ω - Xhat_prev ω) (fun ω ↦ X ω - Xhat_prev ω) -
      Θ * (Θ * Ω_mat⁻¹)ᴴ -
      (Θ * Ω_mat⁻¹ * Θᴴ - Θ * Ω_mat⁻¹ * (Ω_mat * (Θ * Ω_mat⁻¹)ᴴ)) =
    pseudoCorr P (fun ω ↦ X ω - Xhat_prev ω) (fun ω ↦ X ω - Xhat_prev ω) -
      Θ * Ω_mat⁻¹ * Θᴴ
  rw [Matrix.conjTranspose_mul, hinv_H, ← Matrix.mul_assoc (Θ * Ω_mat⁻¹) Ω_mat,
    Matrix.mul_assoc Θ Ω_mat⁻¹ Ω_mat, hinv, Matrix.mul_one, Matrix.mul_assoc Θ Ω_mat⁻¹ Θᴴ]
  abel

end Innovations

end Papers.arxiv_2410_14378
