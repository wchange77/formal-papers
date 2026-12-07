module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Ahadi, Kamran Paynabar, "Certifying
   Distributionally Robust Decisions from Projection Observations", arXiv:2610.34493 (v1),
   https://arxiv.org/abs/2610.34493v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2610_34493.RiskModel
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.Compact

/-!
# One-Dimensional Contrast Profile and Interval Tangent Lower Bound

Formalization of Proposition 2, its computational-scope remark, and Appendix A.2 of Ahadi and
Paynabar, *Certifying Distributionally Robust Decisions from Projection Observations*
(`arXiv:2610.34493v1`, <https://arxiv.org/abs/2610.34493v1>):

1. **Variational square-root representation & scalar profile**: `profileIntegrand`,
`sqrt_eq_sInf_half_add`,
   `convexOn_profileIntegrand`, `lipschitzOnWith_sInf_profileIntegrand`, and
   `contrast_profile_eq_sInf`.
2. **Rotated second-order-cone epigraph & interval tangent bounds**:
   `convex_rotatedSOCEpigraph`, `rotated_soc_epigraph_eq`, `interval_tangent_lower_bound`,
   `convexOn_endpointTangentObjective`, `interval_profile_tangent_lower_bound`,
   `interval_profile_tangent_width_bound`, and `tendsto_interval_profile_tangent_gap_zero`.
3. **Concrete `droRisk` and affine covariance instantiations** (`\label{prop:contrast-profile}`
   and Remark on `\Sigma(\beta) = \Sigma_0 + \sum_{k=1}^r \beta_k A_k`):
   `droRisk_contrast_profile_eq_sInf`, `convexOn_droRisk_profileIntegrand`,
   `affineMomentCov`, `affineMomentMean`, `affineParam_contrast_profile_eq_sInf`, and
   `convexOn_affineParam_profileIntegrand`.

## Main declarations

- `Papers.arxiv_2610_34493.profileIntegrand`,
  `Papers.arxiv_2610_34493.convexOn_profileIntegrand`,
  `Papers.arxiv_2610_34493.contrast_profile_eq_sInf`,
  `Papers.arxiv_2610_34493.rotated_soc_epigraph_eq`,
  `Papers.arxiv_2610_34493.interval_profile_tangent_lower_bound`,
  `Papers.arxiv_2610_34493.interval_profile_tangent_width_bound`,
  `Papers.arxiv_2610_34493.tendsto_interval_profile_tangent_gap_zero`.
- `Papers.arxiv_2610_34493.droRisk_contrast_profile_eq_sInf`,
  `Papers.arxiv_2610_34493.convexOn_droRisk_profileIntegrand`,
  `Papers.arxiv_2610_34493.affineMomentCov`,
  `Papers.arxiv_2610_34493.affineParam_contrast_profile_eq_sInf`.

## Source correspondence

`main.tex` (`arXiv:2610.34493v1`):

- Section 4.2 (`\label{prop:contrast-profile}`, lines 228–242) and
  Appendix A.2 (`\label{app:proof2}`, lines 818–827): Sections 1 and 2.
- Section 4.2 Remark (lines 247–249): Section 3 (`affineMomentCov`,
  `affineParam_contrast_profile_eq_sInf`).

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix Topology
open scoped NNReal

namespace Papers.arxiv_2610_34493

/-! ### 1. Abstract One-Dimensional Profile and Rotated SOC Reformulation -/

/-- Fixed-scalar profile integrand
`h_τ(θ) = ℓ θ + c * vz θ / (2 * τ) + c * τ / 2 - c * Real.sqrt (vx θ)`. -/
noncomputable def profileIntegrand {E : Type*} (c : ℝ) (ℓ vx vz : E → ℝ)
    (τ : ℝ) (θ : E) : ℝ :=
  ℓ θ + c * vz θ / (2 * τ) + c * τ / 2 - c * Real.sqrt (vx θ)

theorem profileIntegrand_def {E : Type*} (c : ℝ) (ℓ vx vz : E → ℝ) (τ : ℝ) :
    profileIntegrand c ℓ vx vz τ =
      fun θ ↦ ℓ θ + c * vz θ / (2 * τ) + c * τ / 2 - c * Real.sqrt (vx θ) := by
  rfl

@[simp, grind =]
theorem profileIntegrand_apply {E : Type*} (c : ℝ) (ℓ vx vz : E → ℝ)
    (τ : ℝ) (θ : E) :
    profileIntegrand c ℓ vx vz τ θ =
      ℓ θ + c * vz θ / (2 * τ) + c * τ / 2 - c * Real.sqrt (vx θ) := by
  rfl

private lemma sqrt_le_half_add {v τ : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ) :
    Real.sqrt v ≤ v / (2 * τ) + τ / 2 := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hsq : 0 ≤ (τ - Real.sqrt v) ^ 2 / (2 * τ) := by positivity
  let s := Real.sqrt v
  have hs2 : s ^ 2 = v := Real.sq_sqrt hv
  have hid : v / (2 * τ) + τ / 2 - s = (τ - s) ^ 2 / (2 * τ) := by
    rw [← hs2]
    field_simp
    ring
  change Real.sqrt v ≤ v / (2 * τ) + τ / 2
  linarith

private lemma half_add_sqrt_self {v : ℝ} (hv : 0 < v) :
    v / (2 * Real.sqrt v) + Real.sqrt v / 2 = Real.sqrt v := by
  let s := Real.sqrt v
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hs2 : s ^ 2 = v := Real.sq_sqrt hv.le
  change v / (2 * s) + s / 2 = s
  rw [← hs2]
  field_simp
  ring

/-- Variational identity `Real.sqrt v = sInf {y | ∃ τ > 0, y = v / (2 * τ) + τ / 2}` for
`0 < v`, attained at `τ = Real.sqrt v`. -/
theorem sqrt_eq_sInf_half_add {v : ℝ} (hv : 0 < v) :
    Real.sqrt v = sInf {y : ℝ | ∃ τ : ℝ, 0 < τ ∧ y = v / (2 * τ) + τ / 2} := by
  symm
  refine IsLeast.csInf_eq
    ⟨⟨Real.sqrt v, Real.sqrt_pos.mpr hv, (half_add_sqrt_self hv).symm⟩, ?_⟩
  rintro y ⟨τ, hτ, rfl⟩
  exact sqrt_le_half_add hv.le hτ

private lemma sqrt_eq_sInf_half_add_Icc {vLo v vHi : ℝ} (hvLo : 0 < vLo)
    (hlo : vLo ≤ v) (hhi : v ≤ vHi) :
    Real.sqrt v =
      sInf ((fun τ ↦ v / (2 * τ) + τ / 2) '' Set.Icc (Real.sqrt vLo) (Real.sqrt vHi)) ∧
    Real.sqrt v ∈ Set.Icc (Real.sqrt vLo) (Real.sqrt vHi) ∧
    v / (2 * Real.sqrt v) + Real.sqrt v / 2 = Real.sqrt v := by
  have hv : 0 < v := hvLo.trans_le hlo
  have hmem : Real.sqrt v ∈ Set.Icc (Real.sqrt vLo) (Real.sqrt vHi) :=
    ⟨Real.sqrt_le_sqrt hlo, Real.sqrt_le_sqrt hhi⟩
  have hatt : v / (2 * Real.sqrt v) + Real.sqrt v / 2 = Real.sqrt v := half_add_sqrt_self hv
  refine ⟨?_, hmem, hatt⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨Real.sqrt v, hmem, hatt⟩, ?_⟩
  rintro y ⟨τ, hτ, rfl⟩
  exact sqrt_le_half_add hv.le ((Real.sqrt_pos.mpr hvLo).trans_le hτ.1)

private lemma concaveOn_sqrt_comp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {vx : E → ℝ} (hvx : ConcaveOn ℝ C vx)
    (hvx_nonneg : ∀ θ ∈ C, 0 ≤ vx θ) :
    ConcaveOn ℝ C (fun θ ↦ Real.sqrt (vx θ)) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 : a • Real.sqrt (vx x) + b • Real.sqrt (vx y) ≤
      Real.sqrt (a • vx x + b • vx y) :=
    Real.strictConcaveOn_sqrt.concaveOn.2 (hvx_nonneg x hx) (hvx_nonneg y hy) ha hb hab
  exact h1.trans (Real.sqrt_le_sqrt (hvx.2 hx hy ha hb hab))

/-- For fixed `τ > 0` and `c ≥ 0`, `profileIntegrand c ℓ vx vz τ` is convex on `C` whenever `ℓ`
and `vz` are convex on `C` and `vx` is concave and nonnegative on `C`. -/
theorem convexOn_profileIntegrand {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    {ℓ vx vz : E → ℝ} (hℓ : ConvexOn ℝ C ℓ) (hvz : ConvexOn ℝ C vz)
    (hvx : ConcaveOn ℝ C vx) (hvx_nonneg : ∀ θ ∈ C, 0 ≤ vx θ) :
    ConvexOn ℝ C (profileIntegrand c ℓ vx vz τ) := by
  have h1 : ConvexOn ℝ C (fun θ ↦ ℓ θ + (c / (2 * τ)) * vz θ) :=
    hℓ.add (hvz.smul (by positivity))
  have h2 : ConvexOn ℝ C (fun θ ↦ ℓ θ + (c / (2 * τ)) * vz θ + c * τ / 2) :=
    h1.add_const (c * τ / 2)
  have h3 : ConvexOn ℝ C (fun θ ↦ c * -Real.sqrt (vx θ)) :=
    (concaveOn_sqrt_comp hC hvx hvx_nonneg).neg.smul hc
  refine (h2.add h3).congr fun θ _ ↦ ?_
  simp only [profileIntegrand_apply, Pi.add_apply]
  ring

private lemma continuous_profileIntegrand {E : Type*} [TopologicalSpace E]
    (c τ : ℝ) {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx)
    (hvz : Continuous vz) :
    Continuous (profileIntegrand c ℓ vx vz τ) := by
  simp only [profileIntegrand_def]
  fun_prop

private lemma exists_isMinOn_profileIntegrand {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (c τ : ℝ)
    {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx) (hvz : Continuous vz) :
    ∃ θs ∈ C, IsMinOn (profileIntegrand c ℓ vx vz τ) C θs ∧
      sInf (profileIntegrand c ℓ vx vz τ '' C) = profileIntegrand c ℓ vx vz τ θs := by
  obtain ⟨θs, hθs, hmin⟩ :=
    hC_comp.exists_isMinOn hC_ne (continuous_profileIntegrand c τ hℓ hvx hvz).continuousOn
  refine ⟨θs, hθs, hmin, IsLeast.csInf_eq ⟨⟨θs, hθs, rfl⟩, ?_⟩⟩
  rintro y ⟨θ, hθ, rfl⟩
  exact hmin hθ

private lemma profileIntegrand_sub_le {E : Type*} {c vLo vHi τ₁ τ₂ : ℝ}
    (hc : 0 ≤ c) (hvLo : 0 < vLo) (hτ₁ : Real.sqrt vLo ≤ τ₁) (hτ₂ : Real.sqrt vLo ≤ τ₂)
    {ℓ vx vz : E → ℝ} {θ : E} (hvz_nonneg : 0 ≤ vz θ) (hvz_le : vz θ ≤ vHi) :
    profileIntegrand c ℓ vx vz τ₁ θ - profileIntegrand c ℓ vx vz τ₂ θ ≤
      c * (vHi / (2 * vLo) + 1 / 2) * |τ₁ - τ₂| := by
  have hvHi : 0 ≤ vHi := hvz_nonneg.trans hvz_le
  have h1_pos : 0 < τ₁ := (Real.sqrt_pos.mpr hvLo).trans_le hτ₁
  have h2_pos : 0 < τ₂ := (Real.sqrt_pos.mpr hvLo).trans_le hτ₂
  have h1_ne : τ₁ ≠ 0 := h1_pos.ne'
  have h2_ne : τ₂ ≠ 0 := h2_pos.ne'
  have hprod : vLo ≤ τ₁ * τ₂ := by
    calc vLo = Real.sqrt vLo * Real.sqrt vLo := (Real.mul_self_sqrt hvLo.le).symm
      _ ≤ τ₁ * τ₂ := mul_le_mul hτ₁ hτ₂ (Real.sqrt_nonneg _) h1_pos.le
  have hdiff : profileIntegrand c ℓ vx vz τ₁ θ - profileIntegrand c ℓ vx vz τ₂ θ =
      c * (vz θ * (τ₂ - τ₁) / (2 * (τ₁ * τ₂)) + (τ₁ - τ₂) / 2) := by
    simp only [profileIntegrand_apply]
    field_simp
    ring
  rw [hdiff]
  have hterm1 : vz θ * (τ₂ - τ₁) / (2 * (τ₁ * τ₂)) ≤ vHi / (2 * vLo) * |τ₁ - τ₂| := by
    calc vz θ * (τ₂ - τ₁) / (2 * (τ₁ * τ₂))
        ≤ vz θ * |τ₁ - τ₂| / (2 * (τ₁ * τ₂)) := by
          gcongr
          rw [abs_sub_comm]
          exact le_abs_self _
      _ ≤ vHi * |τ₁ - τ₂| / (2 * vLo) := by gcongr
      _ = vHi / (2 * vLo) * |τ₁ - τ₂| := by ring
  have hterm2 : (τ₁ - τ₂) / 2 ≤ 1 / 2 * |τ₁ - τ₂| := by
    calc (τ₁ - τ₂) / 2 ≤ |τ₁ - τ₂| / 2 := by gcongr; exact le_abs_self _
      _ = 1 / 2 * |τ₁ - τ₂| := by ring
  calc c * (vz θ * (τ₂ - τ₁) / (2 * (τ₁ * τ₂)) + (τ₁ - τ₂) / 2)
      ≤ c * (vHi / (2 * vLo) * |τ₁ - τ₂| + 1 / 2 * |τ₁ - τ₂|) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hc
    _ = c * (vHi / (2 * vLo) + 1 / 2) * |τ₁ - τ₂| := by ring

/-- Lipschitz continuity of the inner infimum `τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)` on
the positive interval `I = Set.Icc (Real.sqrt vLo) (Real.sqrt vHi)`. -/
theorem lipschitzOnWith_sInf_profileIntegrand {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c vLo : ℝ} (hc : 0 ≤ c) (hvLo : 0 < vLo)
    {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx) (hvz : Continuous vz)
    (hvz_ge : ∀ θ ∈ C, vLo ≤ vz θ) :
    let vHi := sSup (vz '' C)
    let I := Set.Icc (Real.sqrt vLo) (Real.sqrt vHi)
    ∃ K : ℝ≥0, (K : ℝ) = c * (vHi / (2 * vLo) + 1 / 2) ∧
      LipschitzOnWith K (fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) I := by
  intro vHi I
  rcases hC_ne with ⟨θ₀, hθ₀⟩
  have hbdd : BddAbove (vz '' C) := (hC_comp.image hvz).bddAbove
  have hvHi_nonneg : 0 ≤ vHi :=
    hvLo.le.trans ((hvz_ge θ₀ hθ₀).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩))
  have hK_nonneg : 0 ≤ c * (vHi / (2 * vLo) + 1 / 2) := by positivity
  let K : ℝ≥0 := ⟨c * (vHi / (2 * vLo) + 1 / 2), hK_nonneg⟩
  refine ⟨K, rfl, lipschitzOnWith_iff_dist_le_mul.mpr fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_⟩
  obtain ⟨θ₁, hθ₁, _, hmin₁⟩ :=
    exists_isMinOn_profileIntegrand ⟨θ₀, hθ₀⟩ hC_comp c τ₁ hℓ hvx hvz
  obtain ⟨θ₂, hθ₂, _, hmin₂⟩ :=
    exists_isMinOn_profileIntegrand ⟨θ₀, hθ₀⟩ hC_comp c τ₂ hℓ hvx hvz
  have hle₁₂ : sInf (profileIntegrand c ℓ vx vz τ₁ '' C) -
      sInf (profileIntegrand c ℓ vx vz τ₂ '' C) ≤
      c * (vHi / (2 * vLo) + 1 / 2) * |τ₁ - τ₂| := by
    have hinf₁ : sInf (profileIntegrand c ℓ vx vz τ₁ '' C) ≤
        profileIntegrand c ℓ vx vz τ₁ θ₂ :=
      csInf_le (hC_comp.image (continuous_profileIntegrand c τ₁ hℓ hvx hvz)).bddBelow
        ⟨θ₂, hθ₂, rfl⟩
    have hstep := profileIntegrand_sub_le hc hvLo hτ₁.1 hτ₂.1
      (hvLo.le.trans (hvz_ge θ₂ hθ₂)) (le_csSup hbdd ⟨θ₂, hθ₂, rfl⟩) (ℓ := ℓ) (vx := vx)
    linarith
  have hle₂₁ : sInf (profileIntegrand c ℓ vx vz τ₂ '' C) -
      sInf (profileIntegrand c ℓ vx vz τ₁ '' C) ≤
      c * (vHi / (2 * vLo) + 1 / 2) * |τ₁ - τ₂| := by
    have hinf₂ : sInf (profileIntegrand c ℓ vx vz τ₂ '' C) ≤
        profileIntegrand c ℓ vx vz τ₂ θ₁ :=
      csInf_le (hC_comp.image (continuous_profileIntegrand c τ₂ hℓ hvx hvz)).bddBelow
        ⟨θ₁, hθ₁, rfl⟩
    have hstep := profileIntegrand_sub_le hc hvLo hτ₂.1 hτ₁.1
      (hvLo.le.trans (hvz_ge θ₁ hθ₁)) (le_csSup hbdd ⟨θ₁, hθ₁, rfl⟩) (ℓ := ℓ) (vx := vx)
    rw [abs_sub_comm] at hstep
    linarith
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨hle₁₂, hle₂₁⟩

/-- **One-dimensional contrast profile**:
over a nonempty compact set `C` with `vLo ≤ vz θ` (`0 < vLo`) and `vHi = sSup (vz '' C)`, the
worst-case nonlinear contrast equals the nested infimum of `profileIntegrand c ℓ vx vz τ` over
`τ ∈ I = [√vLo, √vHi]` and `θ ∈ C`, and both infima are simultaneously attained at some
`(τs, θs) ∈ I × C`. -/
theorem contrast_profile_eq_sInf {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c vLo : ℝ} (hc : 0 ≤ c) (hvLo : 0 < vLo)
    {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx) (hvz : Continuous vz)
    (hvx_nonneg : ∀ θ ∈ C, 0 ≤ vx θ) (hvz_ge : ∀ θ ∈ C, vLo ≤ vz θ) :
    let vHi := sSup (vz '' C)
    let I := Set.Icc (Real.sqrt vLo) (Real.sqrt vHi)
    sInf ((fun θ ↦ ℓ θ + c * Real.sqrt (vz θ) - c * Real.sqrt (vx θ)) '' C) =
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' I) ∧
    ∃ τs ∈ I, ∃ θs ∈ C,
      profileIntegrand c ℓ vx vz τs θs =
        sInf ((fun θ ↦ ℓ θ + c * Real.sqrt (vz θ) - c * Real.sqrt (vx θ)) '' C) := by
  intro vHi I
  let φ : ℝ → ℝ := fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)
  let g : E → ℝ := fun θ ↦ ℓ θ + c * Real.sqrt (vz θ) - c * Real.sqrt (vx θ)
  have hbdd_vz : BddAbove (vz '' C) := (hC_comp.image hvz).bddAbove
  rcases hC_ne with ⟨θ₀, hθ₀⟩
  have hI_ne : I.Nonempty :=
    ⟨Real.sqrt vLo, le_rfl, Real.sqrt_le_sqrt ((hvz_ge θ₀ hθ₀).trans
      (le_csSup hbdd_vz ⟨θ₀, hθ₀, rfl⟩))⟩
  obtain ⟨K, _, hφ_lip⟩ :=
    lipschitzOnWith_sInf_profileIntegrand ⟨θ₀, hθ₀⟩ hC_comp hc hvLo hℓ hvx hvz hvz_ge
  obtain ⟨τs, hτs, hmin_τ⟩ := isCompact_Icc.exists_isMinOn hI_ne hφ_lip.continuousOn
  have hτs_pos : 0 < τs := (Real.sqrt_pos.mpr hvLo).trans_le hτs.1
  obtain ⟨θs, hθs, _, hmin_θ⟩ :=
    exists_isMinOn_profileIntegrand ⟨θ₀, hθ₀⟩ hC_comp c τs hℓ hvx hvz
  have hφ_eq : φ τs = profileIntegrand c ℓ vx vz τs θs := hmin_θ
  have hφ_sInf : sInf (φ '' I) = φ τs :=
    IsLeast.csInf_eq ⟨⟨τs, hτs, rfl⟩, fun _ ⟨τ, hτ, hft⟩ ↦ hft ▸ hmin_τ hτ⟩
  have hle_g : ∀ θ ∈ C, φ τs ≤ g θ := by
    intro θ hθ
    have hvz_θ : 0 < vz θ := hvLo.trans_le (hvz_ge θ hθ)
    have hsqrt_mem : Real.sqrt (vz θ) ∈ I :=
      ⟨Real.sqrt_le_sqrt (hvz_ge θ hθ), Real.sqrt_le_sqrt (le_csSup hbdd_vz ⟨θ, hθ, rfl⟩)⟩
    have h1 : φ τs ≤ φ (Real.sqrt (vz θ)) := hmin_τ hsqrt_mem
    have h2 : φ (Real.sqrt (vz θ)) ≤ profileIntegrand c ℓ vx vz (Real.sqrt (vz θ)) θ :=
      csInf_le (hC_comp.image (continuous_profileIntegrand c _ hℓ hvx hvz)).bddBelow ⟨θ, hθ, rfl⟩
    have h3 : profileIntegrand c ℓ vx vz (Real.sqrt (vz θ)) θ = g θ := by
      simp only [profileIntegrand_apply, g]
      have hs : c * vz θ / (2 * Real.sqrt (vz θ)) + c * Real.sqrt (vz θ) / 2 =
          c * Real.sqrt (vz θ) := by
        have hatt := half_add_sqrt_self hvz_θ
        linear_combination c * hatt
      linarith
    exact h1.trans (h2.trans_eq h3)
  have hg_le_φ : g θs ≤ φ τs := by
    rw [hφ_eq]
    simp only [profileIntegrand_apply, g]
    have hvx_θs := Real.sq_sqrt (hvx_nonneg θs hθs)
    have hle := sqrt_le_half_add (hvLo.le.trans (hvz_ge θs hθs)) hτs_pos
    have hcmul : c * Real.sqrt (vz θs) ≤ c * vz θs / (2 * τs) + c * τs / 2 := by
      linear_combination mul_le_mul_of_nonneg_left hle hc
    linarith [hvx_θs]
  have hg_eq : g θs = φ τs := le_antisymm hg_le_φ (hle_g θs hθs)
  have hg_sInf : sInf (g '' C) = φ τs :=
    IsLeast.csInf_eq ⟨⟨θs, hθs, hg_eq⟩, fun _ ⟨θ, hθ, hft⟩ ↦ hft ▸ hle_g θ hθ⟩
  refine ⟨hg_sInf.trans hφ_sInf.symm, τs, hτs, θs, hθs, ?_⟩
  rw [← hφ_eq, ← hg_sInf]

/-- Convexity of the rotated second-order-cone epigraph
`{p : E × ℝ | p.1 ∈ C ∧ 0 ≤ p.2 ∧ p.2 ^ 2 ≤ vx p.1}` when `C` is convex and `vx` is concave
on `C`. -/
theorem convex_rotatedSOCEpigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {vx : E → ℝ} (hvx : ConcaveOn ℝ C vx) :
    Convex ℝ {p : E × ℝ | p.1 ∈ C ∧ 0 ≤ p.2 ∧ p.2 ^ 2 ≤ vx p.1} := by
  intro p hp q hq a b ha hb hab
  refine ⟨hC hp.1 hq.1 ha hb hab, add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  have hsq : (a * p.2 + b * q.2) ^ 2 ≤ a * p.2 ^ 2 + b * q.2 ^ 2 := by
    have hid : a * p.2 ^ 2 + b * q.2 ^ 2 =
        (a * p.2 + b * q.2) ^ 2 + a * b * (p.2 - q.2) ^ 2 := by
      calc a * p.2 ^ 2 + b * q.2 ^ 2
          = (a + b) * (a * p.2 ^ 2 + b * q.2 ^ 2) := by rw [hab, one_mul]
        _ = (a * p.2 + b * q.2) ^ 2 + a * b * (p.2 - q.2) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (p.2 - q.2) ^ 2 := by positivity
    linarith
  have hvx_le : a * p.2 ^ 2 + b * q.2 ^ 2 ≤ vx (a • p.1 + b • q.1) := by
    have hle : a * p.2 ^ 2 + b * q.2 ^ 2 ≤ a * vx p.1 + b * vx q.1 :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
        (mul_le_mul_of_nonneg_left hq.2.2 hb)
    exact hle.trans (hvx.2 hp.1 hq.1 ha hb hab)
  exact hsq.trans hvx_le

private lemma sInf_eq_of_subset_of_forall_exists_le {S₁ S₂ : Set ℝ}
    (hsub : S₁ ⊆ S₂) (hle : ∀ y ∈ S₂, ∃ x ∈ S₁, x ≤ y) :
    sInf S₁ = sInf S₂ := by
  by_cases h1 : S₁.Nonempty
  · have h2 : S₂.Nonempty := h1.mono hsub
    by_cases hbdd1 : BddBelow S₁
    · have hbdd2 : BddBelow S₂ := by
        rcases hbdd1 with ⟨m, hm⟩
        refine ⟨m, fun y hy ↦ ?_⟩
        rcases hle y hy with ⟨x, hx, hxy⟩
        exact (hm hx).trans hxy
      refine le_antisymm ?_ (csInf_le_csInf hbdd2 h1 hsub)
      refine le_csInf h2 fun y hy ↦ ?_
      rcases hle y hy with ⟨x, hx, hxy⟩
      exact (csInf_le hbdd1 hx).trans hxy
    · have hbdd2 : ¬ BddBelow S₂ := fun h ↦ hbdd1 (h.mono hsub)
      rw [Real.sInf_of_not_bddBelow hbdd1, Real.sInf_of_not_bddBelow hbdd2]
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    have h2 : S₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rcases hle y hy with ⟨x, hx, _⟩
      simp [h1] at hx
    rw [h1, h2]

/-- **Rotated second-order-cone epigraph equivalence** (Appendix A.2): replacing
`- c * Real.sqrt (vx θ)` by `- c * s` over `0 ≤ s` with `s ^ 2 ≤ vx θ` preserves the exact
inner infimum over `C`. -/
theorem rotated_soc_epigraph_eq {E : Type*} {C : Set E} {c τ : ℝ}
    (hτ : 0 < τ) (hc : 0 ≤ c) {ℓ vx vz : E → ℝ} (hvx : ∀ θ ∈ C, 0 ≤ vx θ) :
    sInf (profileIntegrand c ℓ vx vz τ '' C) =
      sInf ((fun p : E × ℝ ↦ ℓ p.1 + c * vz p.1 / (2 * τ) + c * τ / 2 - c * p.2) ''
        {p : E × ℝ | p.1 ∈ C ∧ 0 ≤ p.2 ∧ p.2 ^ 2 ≤ vx p.1}) := by
  refine sInf_eq_of_subset_of_forall_exists_le ?_ ?_
  · rintro y ⟨θ, hθ, rfl⟩
    exact ⟨(θ, Real.sqrt (vx θ)), ⟨hθ, Real.sqrt_nonneg _, (Real.sq_sqrt (hvx θ hθ)).le⟩, rfl⟩
  · rintro y ⟨p, ⟨hpC, _, hpsq⟩, rfl⟩
    refine ⟨profileIntegrand c ℓ vx vz τ p.1, ⟨p.1, hpC, rfl⟩, ?_⟩
    have h2τ : 0 < 2 * τ := mul_pos two_pos hτ
    have hsqrt : p.2 ≤ Real.sqrt (vx p.1) := Real.le_sqrt_of_sq_le hpsq
    have hcmul : c * p.2 ≤ c * Real.sqrt (vx p.1) := mul_le_mul_of_nonneg_left hsqrt hc
    simp only [profileIntegrand_apply]
    linarith [h2τ]

/-! ### 2. Interval Tangent Lower Bounds and Width Convergence -/

private lemma half_add_sub_tangent_eq {e m τ v : ℝ} (hτ : τ ≠ 0) (hm : m ≠ 0) :
    v / (2 * τ) + τ / 2 - (e / 2 + (2 * m - e) / (2 * m ^ 2) * v) =
      (v * (τ - m) ^ 2 + τ * (τ - e) * (m ^ 2 - v)) / (2 * τ * m ^ 2) := by
  field_simp
  ring

private lemma half_add_mid_sub_tangent_eq {e m v : ℝ} (hm : m ≠ 0) :
    v / (2 * m) + m / 2 - (e / 2 + (2 * m - e) / (2 * m ^ 2) * v) =
      (m - e) * (m ^ 2 - v) / (2 * m ^ 2) := by
  field_simp
  ring

/-- **Pointwise interval tangent lower bound** (Appendix A.2): for `0 < a ≤ b`, midpoint
`m = (a + b) / 2`, `τ ∈ [a, b]`, and `0 ≤ v`, the minimum of the two endpoint tangents taken at
`m` lower-bounds `v / (2 * τ) + τ / 2`. -/
theorem interval_tangent_lower_bound {a b τ v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hτ : τ ∈ Set.Icc a b) (hv : 0 ≤ v) :
    let m := (a + b) / 2
    min (a / 2 + (2 * m - a) / (2 * m ^ 2) * v)
      (b / 2 + (2 * m - b) / (2 * m ^ 2) * v) ≤ v / (2 * τ) + τ / 2 := by
  intro m
  dsimp only [m]
  have hm_pos : 0 < (a + b) / 2 := by linarith
  have hτ_pos : 0 < τ := ha.trans_le hτ.1
  rcases le_total v (((a + b) / 2) ^ 2) with hvm | hmv
  · refine (min_le_left _ _).trans ?_
    have hid := half_add_sub_tangent_eq (e := a) (v := v) hτ_pos.ne' hm_pos.ne'
    have hnum : 0 ≤ v * (τ - (a + b) / 2) ^ 2 + τ * (τ - a) * (((a + b) / 2) ^ 2 - v) := by
      have h1 : 0 ≤ v * (τ - (a + b) / 2) ^ 2 := by positivity
      have h2 : 0 ≤ τ * (τ - a) * (((a + b) / 2) ^ 2 - v) :=
        mul_nonneg (mul_nonneg hτ_pos.le (sub_nonneg.mpr hτ.1)) (sub_nonneg.mpr hvm)
      linarith
    have hdiv :
        0 ≤ (v * (τ - (a + b) / 2) ^ 2 + τ * (τ - a) * (((a + b) / 2) ^ 2 - v)) /
          (2 * τ * ((a + b) / 2) ^ 2) :=
      div_nonneg hnum (by positivity)
    linarith
  · refine (min_le_right _ _).trans ?_
    have hid := half_add_sub_tangent_eq (e := b) (v := v) hτ_pos.ne' hm_pos.ne'
    have hnum : 0 ≤ v * (τ - (a + b) / 2) ^ 2 + τ * (τ - b) * (((a + b) / 2) ^ 2 - v) := by
      have h1 : 0 ≤ v * (τ - (a + b) / 2) ^ 2 := by positivity
      have h2 : 0 ≤ (τ - b) * (((a + b) / 2) ^ 2 - v) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hτ.2) (sub_nonpos.mpr hmv)
      have h3 : 0 ≤ τ * (τ - b) * (((a + b) / 2) ^ 2 - v) := by
        rw [mul_assoc]
        exact mul_nonneg hτ_pos.le h2
      linarith
    have hdiv :
        0 ≤ (v * (τ - (a + b) / 2) ^ 2 + τ * (τ - b) * (((a + b) / 2) ^ 2 - v)) /
          (2 * τ * ((a + b) / 2) ^ 2) :=
      div_nonneg hnum (by positivity)
    linarith

/-- Convexity of each fixed-coefficient endpoint tangent objective on `C` for `e ∈ {a, b}`. -/
theorem convexOn_endpointTangentObjective {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {c a b e : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b)
    (he : e = a ∨ e = b) {ℓ vx vz : E → ℝ} (hℓ : ConvexOn ℝ C ℓ) (hvz : ConvexOn ℝ C vz)
    (hvx : ConcaveOn ℝ C vx) (hvx_nonneg : ∀ θ ∈ C, 0 ≤ vx θ) :
    let m := (a + b) / 2
    ConvexOn ℝ C (fun θ ↦ ℓ θ + c * (e / 2 + (2 * m - e) / (2 * m ^ 2) * vz θ) -
      c * Real.sqrt (vx θ)) := by
  intro m
  dsimp only [m]
  have hm_pos : 0 < (a + b) / 2 := by linarith
  have h2me : 0 ≤ 2 * ((a + b) / 2) - e := by
    rcases he with rfl | rfl <;> linarith
  have hcoeff : 0 ≤ c * ((2 * ((a + b) / 2) - e) / (2 * ((a + b) / 2) ^ 2)) := by positivity
  have h1 : ConvexOn ℝ C
      (fun θ ↦ ℓ θ + c * ((2 * ((a + b) / 2) - e) / (2 * ((a + b) / 2) ^ 2)) * vz θ) :=
    hℓ.add (hvz.smul hcoeff)
  have h2 : ConvexOn ℝ C
      (fun θ ↦ ℓ θ + c * ((2 * ((a + b) / 2) - e) / (2 * ((a + b) / 2) ^ 2)) * vz θ +
        c * (e / 2)) :=
    h1.add_const (c * (e / 2))
  have h3 : ConvexOn ℝ C (fun θ ↦ c * -Real.sqrt (vx θ)) :=
    (concaveOn_sqrt_comp hC hvx hvx_nonneg).neg.smul hc
  refine (h2.add h3).congr fun θ _ ↦ ?_
  simp only [Pi.add_apply]
  ring

private lemma continuous_endpointTangentObjective {E : Type*} [TopologicalSpace E]
    (c e m : ℝ) {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx)
    (hvz : Continuous vz) :
    Continuous (fun θ ↦ ℓ θ + c * (e / 2 + (2 * m - e) / (2 * m ^ 2) * vz θ) -
      c * Real.sqrt (vx θ)) := by
  fun_prop

private lemma min_endpointTangent_le_profileIntegrand {E : Type*}
    {c a b τ : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) (hτ : τ ∈ Set.Icc a b)
    {ℓ vx vz : E → ℝ} {θ : E} (hvz_nonneg : 0 ≤ vz θ) :
    let m := (a + b) / 2
    min
      (ℓ θ + c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) - c * Real.sqrt (vx θ))
      (ℓ θ + c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) - c * Real.sqrt (vx θ)) ≤
      profileIntegrand c ℓ vx vz τ θ := by
  intro m
  have hpt := interval_tangent_lower_bound ha hab hτ hvz_nonneg
  have hcmul := mul_le_mul_of_nonneg_left hpt hc
  rw [mul_min_of_nonneg _ _ hc] at hcmul
  simp only [profileIntegrand_apply]
  rcases le_total (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ)
      (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) with hle | hle
  · have h1 : c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) ≤
        c * (vz θ / (2 * τ) + τ / 2) :=
      (min_eq_left (mul_le_mul_of_nonneg_left hle hc)).symm.trans_le hcmul
    have h2 : c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) ≤
        c * vz θ / (2 * τ) + c * τ / 2 := by
      linear_combination h1
    exact (min_le_left _ _).trans (by linarith)
  · have h1 : c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) ≤
        c * (vz θ / (2 * τ) + τ / 2) :=
      (min_eq_right (mul_le_mul_of_nonneg_left hle hc)).symm.trans_le hcmul
    have h2 : c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) ≤
        c * vz θ / (2 * τ) + c * τ / 2 := by
      linear_combination h1
    exact (min_le_right _ _).trans (by linarith)

/-- **Interval profile tangent lower bound** (Appendix A.2): minimizing the two endpoint tangent
objectives over `C` yields a valid lower bound for the scalar profile over `[a, b]`. -/
theorem interval_profile_tangent_lower_bound {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b)
    {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx) (hvz : Continuous vz)
    (hvz_nonneg : ∀ θ ∈ C, 0 ≤ vz θ) :
    let m := (a + b) / 2
    min
      (sInf ((fun θ ↦ ℓ θ + c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) -
        c * Real.sqrt (vx θ)) '' C))
      (sInf ((fun θ ↦ ℓ θ + c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) -
        c * Real.sqrt (vx θ)) '' C)) ≤
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' Set.Icc a b) := by
  intro m
  let fa : E → ℝ :=
    fun θ ↦ ℓ θ + c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) - c * Real.sqrt (vx θ)
  let fb : E → ℝ :=
    fun θ ↦ ℓ θ + c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) - c * Real.sqrt (vx θ)
  have hbdd_a : BddBelow (fa '' C) :=
    (hC_comp.image (continuous_endpointTangentObjective c a m hℓ hvx hvz)).bddBelow
  have hbdd_b : BddBelow (fb '' C) :=
    (hC_comp.image (continuous_endpointTangentObjective c b m hℓ hvx hvz)).bddBelow
  refine le_csInf ((Set.nonempty_Icc.mpr hab).image _) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  refine le_csInf (hC_ne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have hmin_pt : min (fa θ) (fb θ) ≤ profileIntegrand c ℓ vx vz τ θ :=
    min_endpointTangent_le_profileIntegrand hc ha hab hτ (hvz_nonneg θ hθ)
  have hinf_le : min (sInf (fa '' C)) (sInf (fb '' C)) ≤ min (fa θ) (fb θ) :=
    min_le_min (csInf_le hbdd_a ⟨θ, hθ, rfl⟩) (csInf_le hbdd_b ⟨θ, hθ, rfl⟩)
  exact hinf_le.trans hmin_pt

/-- Explicit linear width error bound between the interval profile infimum (and midpoint evaluation)
and the two-endpoint tangent lower bound over `[a, b]`. -/
theorem interval_profile_tangent_width_bound {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c a b vHi : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b)
    {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx) (hvz : Continuous vz)
    (hvz_bounds : ∀ θ ∈ C, 0 ≤ vz θ ∧ vz θ ≤ vHi) :
    let m := (a + b) / 2
    let lb := min
      (sInf ((fun θ ↦ ℓ θ + c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) -
        c * Real.sqrt (vx θ)) '' C))
      (sInf ((fun θ ↦ ℓ θ + c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) -
        c * Real.sqrt (vx θ)) '' C))
    let exactInf := sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' Set.Icc a b)
    let midVal := sInf (profileIntegrand c ℓ vx vz m '' C)
    0 ≤ exactInf - lb ∧ exactInf - lb ≤ midVal - lb ∧
      midVal - lb ≤ c * max (1 / 4) (vHi / (4 * a ^ 2)) * (b - a) := by
  intro m lb exactInf midVal
  have hm_eq : m = (a + b) / 2 := rfl
  have hm_pos : 0 < m := by linarith
  have hm_mem : m ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  rcases hC_ne with ⟨θ₀, hθ₀⟩
  have hvHi_nonneg : 0 ≤ vHi := (hvz_bounds θ₀ hθ₀).1.trans (hvz_bounds θ₀ hθ₀).2
  have hlb_le : lb ≤ exactInf :=
    interval_profile_tangent_lower_bound ⟨θ₀, hθ₀⟩ hC_comp hc ha hab hℓ hvx hvz
      (fun θ hθ ↦ (hvz_bounds θ hθ).1)
  have hexact_le_mid : exactInf ≤ midVal := by
    refine csInf_le ⟨lb, ?_⟩ ⟨m, hm_mem, rfl⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have hC_ne' : C.Nonempty := ⟨θ₀, hθ₀⟩
    refine le_csInf (hC_ne'.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    let fa : E → ℝ :=
      fun θ' ↦ ℓ θ' + c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ') - c * Real.sqrt (vx θ')
    let fb : E → ℝ :=
      fun θ' ↦ ℓ θ' + c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ') - c * Real.sqrt (vx θ')
    have hbdd_a : BddBelow (fa '' C) :=
      (hC_comp.image (continuous_endpointTangentObjective c a m hℓ hvx hvz)).bddBelow
    have hbdd_b : BddBelow (fb '' C) :=
      (hC_comp.image (continuous_endpointTangentObjective c b m hℓ hvx hvz)).bddBelow
    have hmin_pt : min (fa θ) (fb θ) ≤ profileIntegrand c ℓ vx vz τ θ :=
      min_endpointTangent_le_profileIntegrand hc ha hab hτ (hvz_bounds θ hθ).1
    exact (min_le_min (csInf_le hbdd_a ⟨θ, hθ, rfl⟩) (csInf_le hbdd_b ⟨θ, hθ, rfl⟩)).trans
      hmin_pt
  let fa : E → ℝ :=
    fun θ ↦ ℓ θ + c * (a / 2 + (2 * m - a) / (2 * m ^ 2) * vz θ) - c * Real.sqrt (vx θ)
  let fb : E → ℝ :=
    fun θ ↦ ℓ θ + c * (b / 2 + (2 * m - b) / (2 * m ^ 2) * vz θ) - c * Real.sqrt (vx θ)
  obtain ⟨θa, hθa, hmina⟩ :=
    hC_comp.exists_isMinOn ⟨θ₀, hθ₀⟩
      (continuous_endpointTangentObjective c a m hℓ hvx hvz).continuousOn
  obtain ⟨θb, hθb, hminb⟩ :=
    hC_comp.exists_isMinOn ⟨θ₀, hθ₀⟩
      (continuous_endpointTangentObjective c b m hℓ hvx hvz).continuousOn
  have hsInf_a : sInf (fa '' C) = fa θa :=
    IsLeast.csInf_eq ⟨⟨θa, hθa, rfl⟩, fun _ ⟨θ, hθ, hft⟩ ↦ hft ▸ hmina hθ⟩
  have hsInf_b : sInf (fb '' C) = fb θb :=
    IsLeast.csInf_eq ⟨⟨θb, hθb, rfl⟩, fun _ ⟨θ, hθ, hft⟩ ↦ hft ▸ hminb hθ⟩
  have hbdd_mid : BddBelow (profileIntegrand c ℓ vx vz m '' C) :=
    (hC_comp.image (continuous_profileIntegrand c m hℓ hvx hvz)).bddBelow
  have hgap_a : midVal ≤ sInf (fa '' C) + c * (1 / 4) * (b - a) := by
    rw [hsInf_a]
    have hmid_le : midVal ≤ profileIntegrand c ℓ vx vz m θa :=
      csInf_le hbdd_mid ⟨θa, hθa, rfl⟩
    have hid := half_add_mid_sub_tangent_eq (e := a) (v := vz θa) hm_pos.ne'
    have hma : m - a = (b - a) / 2 := by linarith
    have hbound : (m - a) * (m ^ 2 - vz θa) / (2 * m ^ 2) ≤ (1 / 4) * (b - a) := by
      rw [hma]
      have hnum : (b - a) / 2 * (m ^ 2 - vz θa) ≤ (b - a) / 2 * m ^ 2 := by
        gcongr
        linarith [(hvz_bounds θa hθa).1]
      calc (b - a) / 2 * (m ^ 2 - vz θa) / (2 * m ^ 2)
          ≤ (b - a) / 2 * m ^ 2 / (2 * m ^ 2) := by gcongr
        _ = (1 / 4) * (b - a) := by field_simp; ring
    have hpt : profileIntegrand c ℓ vx vz m θa - fa θa ≤ c * (1 / 4) * (b - a) := by
      have hdiff : profileIntegrand c ℓ vx vz m θa - fa θa =
          c * ((m - a) * (m ^ 2 - vz θa) / (2 * m ^ 2)) := by
        simp only [profileIntegrand_apply, fa]
        linear_combination c * hid
      rw [hdiff]
      have := mul_le_mul_of_nonneg_left hbound hc
      linarith
    linarith
  have hgap_b : midVal ≤ sInf (fb '' C) + c * (vHi / (4 * a ^ 2)) * (b - a) := by
    rw [hsInf_b]
    have hmid_le : midVal ≤ profileIntegrand c ℓ vx vz m θb :=
      csInf_le hbdd_mid ⟨θb, hθb, rfl⟩
    have hid := half_add_mid_sub_tangent_eq (e := b) (v := vz θb) hm_pos.ne'
    have hmb : (m - b) * (m ^ 2 - vz θb) = (b - a) / 2 * (vz θb - m ^ 2) := by
      rw [hm_eq]
      ring
    have ham : a ≤ m := by linarith
    have ha_le_m : a ^ 2 ≤ m ^ 2 := by gcongr
    have hbound : (m - b) * (m ^ 2 - vz θb) / (2 * m ^ 2) ≤ (vHi / (4 * a ^ 2)) * (b - a) := by
      rw [hmb]
      have h1 : (b - a) / 2 * (vz θb - m ^ 2) ≤ (b - a) / 2 * vHi := by
        gcongr
        linarith [(hvz_bounds θb hθb).2, sq_nonneg m]
      have h2 : (b - a) / 2 * vHi / (2 * m ^ 2) ≤ (b - a) / 2 * vHi / (2 * a ^ 2) := by gcongr
      have h3 : (b - a) / 2 * vHi / (2 * a ^ 2) = (vHi / (4 * a ^ 2)) * (b - a) := by ring
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (h2.trans_eq h3)
    have hpt : profileIntegrand c ℓ vx vz m θb - fb θb ≤ c * (vHi / (4 * a ^ 2)) * (b - a) := by
      have hdiff : profileIntegrand c ℓ vx vz m θb - fb θb =
          c * ((m - b) * (m ^ 2 - vz θb) / (2 * m ^ 2)) := by
        simp only [profileIntegrand_apply, fb]
        linear_combination c * hid
      rw [hdiff]
      have := mul_le_mul_of_nonneg_left hbound hc
      linarith
    linarith
  have hmid_ub : midVal - lb ≤ c * max (1 / 4) (vHi / (4 * a ^ 2)) * (b - a) := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hc1 : c * (1 / 4) * (b - a) ≤ c * max (1 / 4) (vHi / (4 * a ^ 2)) * (b - a) := by
      gcongr
      exact le_max_left _ _
    have hc2 : c * (vHi / (4 * a ^ 2)) * (b - a) ≤
        c * max (1 / 4) (vHi / (4 * a ^ 2)) * (b - a) := by
      gcongr
      exact le_max_right _ _
    rcases min_cases (sInf (fa '' C)) (sInf (fb '' C)) with ⟨hlb_eq, _⟩ | ⟨hlb_eq, _⟩
    · change midVal - min (sInf (fa '' C)) (sInf (fb '' C)) ≤ _
      rw [hlb_eq]
      linarith
    · change midVal - min (sInf (fa '' C)) (sInf (fb '' C)) ≤ _
      rw [hlb_eq]
      linarith
  exact ⟨sub_nonneg.mpr hlb_le, sub_le_sub_right hexact_le_mid lb, hmid_ub⟩

/-- Uniform convergence to `0` of the interval-tangent lower-bound gap as `b - a → 0` over
subintervals `[a, b]` with `Real.sqrt vLo ≤ a ≤ b` (`0 < vLo`). -/
theorem tendsto_interval_profile_tangent_gap_zero {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c vLo vHi : ℝ} (hc : 0 ≤ c) (hvLo : 0 < vLo)
    {ℓ vx vz : E → ℝ} (hℓ : Continuous ℓ) (hvx : Continuous vx) (hvz : Continuous vz)
    (hvz_bounds : ∀ θ ∈ C, vLo ≤ vz θ ∧ vz θ ≤ vHi)
    {l : Filter (ℝ × ℝ)}
    (hl_sub : ∀ᶠ p : ℝ × ℝ in l, Real.sqrt vLo ≤ p.1 ∧ p.1 ≤ p.2)
    (hl_width : Tendsto (fun p : ℝ × ℝ ↦ p.2 - p.1) l (nhds 0)) :
    Tendsto (fun p : ℝ × ℝ ↦
      let m := (p.1 + p.2) / 2
      let lb := min
        (sInf ((fun θ ↦ ℓ θ + c * (p.1 / 2 + (2 * m - p.1) / (2 * m ^ 2) * vz θ) -
          c * Real.sqrt (vx θ)) '' C))
        (sInf ((fun θ ↦ ℓ θ + c * (p.2 / 2 + (2 * m - p.2) / (2 * m ^ 2) * vz θ) -
          c * Real.sqrt (vx θ)) '' C))
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' Set.Icc p.1 p.2) - lb)
      l (nhds 0) := by
  let K : ℝ := c * max (1 / 4) (vHi / (4 * vLo))
  have h_ev_nonneg : ∀ᶠ p : ℝ × ℝ in l, 0 ≤
      (let m := (p.1 + p.2) / 2
      let lb := min
        (sInf ((fun θ ↦ ℓ θ + c * (p.1 / 2 + (2 * m - p.1) / (2 * m ^ 2) * vz θ) -
          c * Real.sqrt (vx θ)) '' C))
        (sInf ((fun θ ↦ ℓ θ + c * (p.2 / 2 + (2 * m - p.2) / (2 * m ^ 2) * vz θ) -
          c * Real.sqrt (vx θ)) '' C))
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' Set.Icc p.1 p.2) - lb) := by
    filter_upwards [hl_sub] with p ⟨hp1, hp12⟩
    have hp1_pos : 0 < p.1 := (Real.sqrt_pos.mpr hvLo).trans_le hp1
    exact (interval_profile_tangent_width_bound hC_ne hC_comp hc hp1_pos hp12 hℓ hvx hvz
      (fun θ hθ ↦ ⟨hvLo.le.trans (hvz_bounds θ hθ).1, (hvz_bounds θ hθ).2⟩)).1
  have h_ev_le : ∀ᶠ p : ℝ × ℝ in l,
      (let m := (p.1 + p.2) / 2
      let lb := min
        (sInf ((fun θ ↦ ℓ θ + c * (p.1 / 2 + (2 * m - p.1) / (2 * m ^ 2) * vz θ) -
          c * Real.sqrt (vx θ)) '' C))
        (sInf ((fun θ ↦ ℓ θ + c * (p.2 / 2 + (2 * m - p.2) / (2 * m ^ 2) * vz θ) -
          c * Real.sqrt (vx θ)) '' C))
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' Set.Icc p.1 p.2) - lb) ≤
      K * (p.2 - p.1) := by
    filter_upwards [hl_sub] with p ⟨hp1, hp12⟩
    have hp1_pos : 0 < p.1 := (Real.sqrt_pos.mpr hvLo).trans_le hp1
    have hw := interval_profile_tangent_width_bound hC_ne hC_comp hc hp1_pos hp12 hℓ hvx hvz
      (fun θ hθ ↦ ⟨hvLo.le.trans (hvz_bounds θ hθ).1, (hvz_bounds θ hθ).2⟩)
    rcases hC_ne with ⟨θ₀, hθ₀⟩
    have hvHi_nonneg : 0 ≤ vHi := hvLo.le.trans ((hvz_bounds θ₀ hθ₀).1.trans (hvz_bounds θ₀ hθ₀).2)
    have hvLo_le_sq : vLo ≤ p.1 ^ 2 := by
      calc vLo = (Real.sqrt vLo) ^ 2 := (Real.sq_sqrt hvLo.le).symm
        _ ≤ p.1 ^ 2 := by gcongr
    have hK_le : c * max (1 / 4) (vHi / (4 * p.1 ^ 2)) * (p.2 - p.1) ≤ K * (p.2 - p.1) := by
      have hba : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp12
      dsimp only [K]
      gcongr
    exact hw.2.1.trans (hw.2.2.trans hK_le)
  have h_tendsto_ub : Tendsto (fun p : ℝ × ℝ ↦ K * (p.2 - p.1)) l (nhds 0) := by
    simpa [mul_zero] using hl_width.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_ub
    h_ev_nonneg h_ev_le

/-! ### 3. Concrete `droRisk` and Affine Covariance Parameterizations -/

section ConcreteProfile

private lemma convexOn_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C) : ConvexOn ℝ C f := by
  have h : ∀ x : E, f x = f.linear x + f 0 := fun x ↦ by
    have hv := f.map_vadd 0 x
    rwa [vadd_eq_add, vadd_eq_add, add_zero] at hv
  exact ((f.linear.convexOn hC).add (convexOn_const (f 0) hC)).congr fun x _ ↦ (h x).symm

private lemma concaveOn_affineMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C) : ConcaveOn ℝ C f := by
  have h : ∀ x : E, f x = f.linear x + f 0 := fun x ↦ by
    have hv := f.map_vadd 0 x
    rwa [vadd_eq_add, vadd_eq_add, add_zero] at hv
  exact ((f.linear.concaveOn hC).add (concaveOn_const (f 0) hC)).congr fun x _ ↦ (h x).symm

/-- Convexity of the fixed-`τ` profile integrand for the concrete worst-case risk contrast
`droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)` over any convex moment set `C`. -/
theorem convexOn_droRisk_profileIntegrand {M : ℕ} {X : Type*} (φX : X → EuclideanSpace ℝ (Fin M))
    (x z : X) {C : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hC : Convex ℝ C) {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    (hvx_nonneg : ∀ θ ∈ C, 0 ≤ projVar θ.2 (φX x)) :
    ConvexOn ℝ C
      (profileIntegrand c
        (fun θ ↦ projMean θ.1 (φX z) - projMean θ.1 (φX x))
        (fun θ ↦ projVar θ.2 (φX x))
        (fun θ ↦ projVar θ.2 (φX z)) τ) := by
  have hℓ : ConvexOn ℝ C (fun θ ↦ projMean θ.1 (φX z) - projMean θ.1 (φX x)) :=
    (convexOn_affineMap (projMeanAffine (φX z) - projMeanAffine (φX x)) hC).congr fun θ _ ↦ by
      simp [projMeanAffine_apply]
  have hvz : ConvexOn ℝ C (fun θ ↦ projVar θ.2 (φX z)) :=
    (convexOn_affineMap (projVarAffine (φX z)) hC).congr fun θ _ ↦ projVarAffine_apply (φX z) θ
  have hvx : ConcaveOn ℝ C (fun θ ↦ projVar θ.2 (φX x)) :=
    (concaveOn_affineMap (projVarAffine (φX x)) hC).congr fun θ _ ↦ projVarAffine_apply (φX x) θ
  exact convexOn_profileIntegrand hC hc hτ hℓ hvz hvx hvx_nonneg

/-- Concrete Proposition 2 for `droRisk` contrasts
`droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)` over any nonempty compact set `C`
of moment parameters `(μ, S)`. -/
theorem droRisk_contrast_profile_eq_sInf {M : ℕ} {X : Type*}
    (φX : X → EuclideanSpace ℝ (Fin M)) (x z : X)
    {C : Set (EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ)}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c vLo : ℝ} (hc : 0 ≤ c) (hvLo : 0 < vLo)
    (hvx_nonneg : ∀ θ ∈ C, 0 ≤ projVar θ.2 (φX x))
    (hvz_ge : ∀ θ ∈ C, vLo ≤ projVar θ.2 (φX z)) :
    let ℓ : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ :=
      fun θ ↦ projMean θ.1 (φX z) - projMean θ.1 (φX x)
    let vx : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ :=
      fun θ ↦ projVar θ.2 (φX x)
    let vz : EuclideanSpace ℝ (Fin M) × Matrix (Fin M) (Fin M) ℝ → ℝ :=
      fun θ ↦ projVar θ.2 (φX z)
    let vHi := sSup (vz '' C)
    let I := Set.Icc (Real.sqrt vLo) (Real.sqrt vHi)
    sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' C) =
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' I) ∧
    ∃ τs ∈ I, ∃ θs ∈ C,
      profileIntegrand c ℓ vx vz τs θs =
        sInf ((fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) '' C) := by
  intro ℓ vx vz vHi I
  have hℓ : Continuous ℓ :=
    ((continuous_projMean_left (φX z)).comp continuous_fst).sub
      ((continuous_projMean_left (φX x)).comp continuous_fst)
  have hvx : Continuous vx := (continuous_projVar_left (φX x)).comp continuous_snd
  have hvz : Continuous vz := (continuous_projVar_left (φX z)).comp continuous_snd
  have heq : (fun θ ↦ droRisk c θ.1 θ.2 (φX z) - droRisk c θ.1 θ.2 (φX x)) =
      fun θ ↦ ℓ θ + c * Real.sqrt (vz θ) - c * Real.sqrt (vx θ) := by
    ext θ
    simp only [droRisk_def, ℓ, vx, vz]
    ring
  rw [heq]
  exact contrast_profile_eq_sInf hC_ne hC_comp hc hvLo hℓ hvx hvz hvx_nonneg hvz_ge

/-- Affine covariance parameterization `Σ(β) = Σ₀ + ∑ k : Fin r, β k • A k` (Section 4.2 Remark). -/
def affineMomentCov {M r : ℕ} (S₀ : Matrix (Fin M) (Fin M) ℝ)
    (A : Fin r → Matrix (Fin M) (Fin M) ℝ) (β : Fin r → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  S₀ + ∑ k : Fin r, β k • A k

@[simp, grind =]
theorem affineMomentCov_apply {M r : ℕ} (S₀ : Matrix (Fin M) (Fin M) ℝ)
    (A : Fin r → Matrix (Fin M) (Fin M) ℝ) (β : Fin r → ℝ) :
    affineMomentCov S₀ A β = S₀ + ∑ k : Fin r, β k • A k := by
  rfl

/-- Affine mean parameterization `μ(β) = μ₀ + ∑ k : Fin r, β k • m k`. -/
def affineMomentMean {M r : ℕ} (μ₀ : EuclideanSpace ℝ (Fin M))
    (m : Fin r → EuclideanSpace ℝ (Fin M)) (β : Fin r → ℝ) : EuclideanSpace ℝ (Fin M) :=
  μ₀ + ∑ k : Fin r, β k • m k

@[simp, grind =]
theorem affineMomentMean_apply {M r : ℕ} (μ₀ : EuclideanSpace ℝ (Fin M))
    (m : Fin r → EuclideanSpace ℝ (Fin M)) (β : Fin r → ℝ) :
    affineMomentMean μ₀ m β = μ₀ + ∑ k : Fin r, β k • m k := by
  rfl

/-- Affine-map representation of `β ↦ affineMomentMean μ₀ m β` for convex-profile transfer. -/
def affineMomentMeanMap {M r : ℕ} (μ₀ : EuclideanSpace ℝ (Fin M))
    (m : Fin r → EuclideanSpace ℝ (Fin M)) : (Fin r → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin M) :=
  { toFun := affineMomentMean μ₀ m
    linear :=
      { toFun := fun β ↦ ∑ k : Fin r, β k • m k
        map_add' := fun β₁ β₂ ↦ by
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a β ↦ by
          simp [Finset.smul_sum, mul_smul] }
    map_vadd' := fun β₁ β₂ ↦ by
      simp only [affineMomentMean_apply, vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel }

/-- Affine-map representation of `β ↦ affineMomentCov S₀ A β`. -/
def affineMomentCovMap {M r : ℕ} (S₀ : Matrix (Fin M) (Fin M) ℝ)
    (A : Fin r → Matrix (Fin M) (Fin M) ℝ) : (Fin r → ℝ) →ᵃ[ℝ] Matrix (Fin M) (Fin M) ℝ :=
  { toFun := affineMomentCov S₀ A
    linear :=
      { toFun := fun β ↦ ∑ k : Fin r, β k • A k
        map_add' := fun β₁ β₂ ↦ by
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a β ↦ by
          simp [Finset.smul_sum, mul_smul] }
    map_vadd' := fun β₁ β₂ ↦ by
      simp only [affineMomentCov_apply, vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel }

/-- Convexity of the fixed-`τ` inner profile objective under affine moment parameterization
`(μ(β), Σ(β))` (Section 4.2 Remark). -/
theorem convexOn_affineParam_profileIntegrand {M r : ℕ} {X : Type*}
    (φX : X → EuclideanSpace ℝ (Fin M)) (x z : X)
    (μ₀ : EuclideanSpace ℝ (Fin M)) (m : Fin r → EuclideanSpace ℝ (Fin M))
    (S₀ : Matrix (Fin M) (Fin M) ℝ) (A : Fin r → Matrix (Fin M) (Fin M) ℝ)
    {C : Set (Fin r → ℝ)} (hC : Convex ℝ C) {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    (hvx_nonneg : ∀ β ∈ C, 0 ≤ projVar (affineMomentCov S₀ A β) (φX x)) :
    ConvexOn ℝ C
      (profileIntegrand c
        (fun β ↦ projMean (affineMomentMean μ₀ m β) (φX z) -
          projMean (affineMomentMean μ₀ m β) (φX x))
        (fun β ↦ projVar (affineMomentCov S₀ A β) (φX x))
        (fun β ↦ projVar (affineMomentCov S₀ A β) (φX z)) τ) := by
  let hℓAff : (Fin r → ℝ) →ᵃ[ℝ] ℝ :=
    ((projMeanLinear (φX z) - projMeanLinear (φX x)).toAffineMap).comp (affineMomentMeanMap μ₀ m)
  let hvzAff : (Fin r → ℝ) →ᵃ[ℝ] ℝ :=
    (projVarLinear (φX z)).toAffineMap.comp (affineMomentCovMap S₀ A)
  let hvxAff : (Fin r → ℝ) →ᵃ[ℝ] ℝ :=
    (projVarLinear (φX x)).toAffineMap.comp (affineMomentCovMap S₀ A)
  have hℓ : ConvexOn ℝ C (fun β ↦ projMean (affineMomentMean μ₀ m β) (φX z) -
      projMean (affineMomentMean μ₀ m β) (φX x)) :=
    (convexOn_affineMap hℓAff hC).congr fun β _ ↦ by
      simp [hℓAff, affineMomentMeanMap]
  have hvz : ConvexOn ℝ C (fun β ↦ projVar (affineMomentCov S₀ A β) (φX z)) :=
    (convexOn_affineMap hvzAff hC).congr fun β _ ↦ by
      simp [hvzAff, affineMomentCovMap]
  have hvx : ConcaveOn ℝ C (fun β ↦ projVar (affineMomentCov S₀ A β) (φX x)) :=
    (concaveOn_affineMap hvxAff hC).congr fun β _ ↦ by
      simp [hvxAff, affineMomentCovMap]
  exact convexOn_profileIntegrand hC hc hτ hℓ hvz hvx hvx_nonneg

/-- Concrete scalar profile equality for affine covariance and mean parameterizations
`(μ(β), Σ(β))` over any compact parameter set `C ⊆ ℝ^r` (Section 4.2 Remark). -/
theorem affineParam_contrast_profile_eq_sInf {M r : ℕ} {X : Type*}
    (φX : X → EuclideanSpace ℝ (Fin M)) (x z : X)
    (μ₀ : EuclideanSpace ℝ (Fin M)) (m : Fin r → EuclideanSpace ℝ (Fin M))
    (S₀ : Matrix (Fin M) (Fin M) ℝ) (A : Fin r → Matrix (Fin M) (Fin M) ℝ)
    {C : Set (Fin r → ℝ)} (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {c vLo : ℝ} (hc : 0 ≤ c) (hvLo : 0 < vLo)
    (hvx_nonneg : ∀ β ∈ C, 0 ≤ projVar (affineMomentCov S₀ A β) (φX x))
    (hvz_ge : ∀ β ∈ C, vLo ≤ projVar (affineMomentCov S₀ A β) (φX z)) :
    let ℓ : (Fin r → ℝ) → ℝ := fun β ↦
      projMean (affineMomentMean μ₀ m β) (φX z) - projMean (affineMomentMean μ₀ m β) (φX x)
    let vx : (Fin r → ℝ) → ℝ := fun β ↦ projVar (affineMomentCov S₀ A β) (φX x)
    let vz : (Fin r → ℝ) → ℝ := fun β ↦ projVar (affineMomentCov S₀ A β) (φX z)
    let vHi := sSup (vz '' C)
    let I := Set.Icc (Real.sqrt vLo) (Real.sqrt vHi)
    sInf ((fun β ↦ droRisk c (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φX z) -
        droRisk c (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φX x)) '' C) =
      sInf ((fun τ ↦ sInf (profileIntegrand c ℓ vx vz τ '' C)) '' I) ∧
    ∃ τs ∈ I, ∃ βs ∈ C,
      profileIntegrand c ℓ vx vz τs βs =
        sInf ((fun β ↦ droRisk c (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φX z) -
          droRisk c (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φX x)) '' C) := by
  intro ℓ vx vz vHi I
  have hmean_eq : affineMomentMean μ₀ m = fun β ↦ μ₀ + ∑ k : Fin r, β k • m k :=
    funext (affineMomentMean_apply μ₀ m)
  have hmean_cont : Continuous (affineMomentMean μ₀ m) := by
    rw [hmean_eq]
    fun_prop
  have hcov_eq : affineMomentCov S₀ A = fun β ↦ S₀ + ∑ k : Fin r, β k • A k :=
    funext (affineMomentCov_apply S₀ A)
  have hcov_cont : Continuous (affineMomentCov S₀ A) := by
    rw [hcov_eq]
    fun_prop
  have hℓ : Continuous ℓ :=
    ((continuous_projMean_left (φX z)).comp hmean_cont).sub
      ((continuous_projMean_left (φX x)).comp hmean_cont)
  have hvx : Continuous vx := (continuous_projVar_left (φX x)).comp hcov_cont
  have hvz : Continuous vz := (continuous_projVar_left (φX z)).comp hcov_cont
  have heq :
      (fun β ↦ droRisk c (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φX z) -
        droRisk c (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φX x)) =
      fun β ↦ ℓ β + c * Real.sqrt (vz β) - c * Real.sqrt (vx β) := by
    ext β
    simp only [droRisk_def, ℓ, vx, vz]
    ring
  rw [heq]
  exact contrast_profile_eq_sInf hC_ne hC_comp hc hvLo hℓ hvx hvz hvx_nonneg hvz_ge

end ConcreteProfile

/-! ### 4. Concrete Non-Vacuity Witness -/

section ConcreteNonVacuityWitness

/-- Concrete `Fin 2` witness verifying joint consistency of `droRisk_contrast_profile_eq_sInf`,
`convexOn_droRisk_profileIntegrand`, `affineMomentCov`, `affineMomentMean`,
`convexOn_affineParam_profileIntegrand`, and `affineParam_contrast_profile_eq_sInf`. -/
theorem contrastProfile_fin_two_witness :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let μ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let m : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal ![1, 2]
    let C : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (1 : ℝ) 2
    let C_mom : Set (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) :=
      (fun β ↦ (affineMomentMean μ₀ m β, affineMomentCov S₀ A β)) '' C
    let ℓ_β : (Fin 1 → ℝ) → ℝ := fun β ↦
      projMean (affineMomentMean μ₀ m β) (φ 1) - projMean (affineMomentMean μ₀ m β) (φ 0)
    let vx_β : (Fin 1 → ℝ) → ℝ := fun β ↦ projVar (affineMomentCov S₀ A β) (φ 0)
    let vz_β : (Fin 1 → ℝ) → ℝ := fun β ↦ projVar (affineMomentCov S₀ A β) (φ 1)
    let I_β := Set.Icc (Real.sqrt 3) (Real.sqrt (sSup (vz_β '' C)))
    sInf ((fun β ↦ droRisk 1 (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φ 1) -
        droRisk 1 (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φ 0)) '' C) =
      sInf ((fun τ ↦ sInf (profileIntegrand 1 ℓ_β vx_β vz_β τ '' C)) '' I_β) ∧
    (∃ τs ∈ I_β, ∃ βs ∈ C,
      profileIntegrand 1 ℓ_β vx_β vz_β τs βs =
        sInf ((fun β ↦ droRisk 1 (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φ 1) -
          droRisk 1 (affineMomentMean μ₀ m β) (affineMomentCov S₀ A β) (φ 0)) '' C)) ∧
    ConvexOn ℝ C (profileIntegrand 1 ℓ_β vx_β vz_β 2) ∧
    (∃ τs ∈ Set.Icc (Real.sqrt 3) (Real.sqrt (sSup ((fun θ ↦ projVar θ.2 (φ 1)) '' C_mom))),
      ∃ θs ∈ C_mom,
        profileIntegrand 1
          (fun θ ↦ projMean θ.1 (φ 1) - projMean θ.1 (φ 0))
          (fun θ ↦ projVar θ.2 (φ 0))
          (fun θ ↦ projVar θ.2 (φ 1)) τs θs =
          sInf ((fun θ ↦ droRisk 1 θ.1 θ.2 (φ 1) - droRisk 1 θ.1 θ.2 (φ 0)) '' C_mom)) := by
  intro φ μ₀ m S₀ A C C_mom ℓ_β vx_β vz_β I_β
  have hC_ne : C.Nonempty := ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hC_comp : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hC_conv : Convex ℝ C := convex_pi fun _ _ ↦ convex_Icc 1 2
  have hvx_eval : ∀ β : Fin 1 → ℝ, projVar (affineMomentCov S₀ A β) (φ 0) = 1 + β 0 := by
    intro β
    simp [projVar_apply, affineMomentCov_apply, φ, S₀, A]
  have hvz_eval : ∀ β : Fin 1 → ℝ, projVar (affineMomentCov S₀ A β) (φ 1) = 1 + 2 * β 0 := by
    intro β
    simp [projVar_apply, affineMomentCov_apply, φ, S₀, A]
    ring
  have hvx_nonneg : ∀ β ∈ C, 0 ≤ projVar (affineMomentCov S₀ A β) (φ 0) := by
    intro β hβ
    have h0 := hβ 0 (Set.mem_univ 0)
    rw [hvx_eval]
    linarith [h0.1]
  have hvz_ge : ∀ β ∈ C, 3 ≤ projVar (affineMomentCov S₀ A β) (φ 1) := by
    intro β hβ
    have h0 := hβ 0 (Set.mem_univ 0)
    rw [hvz_eval]
    linarith [h0.1]
  obtain ⟨heq, hatt⟩ := affineParam_contrast_profile_eq_sInf φ 0 1 μ₀ m S₀ A
    hC_ne hC_comp zero_le_one (by norm_num : (0 : ℝ) < 3) hvx_nonneg hvz_ge
  have hconv := convexOn_affineParam_profileIntegrand φ 0 1 μ₀ m S₀ A
    hC_conv (c := 1) (τ := 2) zero_le_one (by norm_num) hvx_nonneg
  have hmean_cont : Continuous (affineMomentMean μ₀ m) := by
    rw [show affineMomentMean μ₀ m = fun β ↦ μ₀ + ∑ k : Fin 1, β k • m k from rfl]
    fun_prop
  have hcov_cont : Continuous (affineMomentCov S₀ A) := by
    rw [show affineMomentCov S₀ A = fun β ↦ S₀ + ∑ k : Fin 1, β k • A k from rfl]
    fun_prop
  have hCm_ne : C_mom.Nonempty := hC_ne.image _
  have hCm_comp : IsCompact C_mom := hC_comp.image (hmean_cont.prodMk hcov_cont)
  have hvxm_nonneg : ∀ θ ∈ C_mom, 0 ≤ projVar θ.2 (φ 0) := by
    rintro _ ⟨β, hβ, rfl⟩
    exact hvx_nonneg β hβ
  have hvzm_ge : ∀ θ ∈ C_mom, 3 ≤ projVar θ.2 (φ 1) := by
    rintro _ ⟨β, hβ, rfl⟩
    exact hvz_ge β hβ
  have hd := droRisk_contrast_profile_eq_sInf φ 0 1 hCm_ne hCm_comp zero_le_one
    (by norm_num : (0 : ℝ) < 3) hvxm_nonneg hvzm_ge
  exact ⟨heq, hatt, hconv, hd.2⟩

end ConcreteNonVacuityWitness

end Papers.arxiv_2610_34493
