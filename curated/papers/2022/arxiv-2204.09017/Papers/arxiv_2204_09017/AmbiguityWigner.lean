module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, "Short time
   quaternion quadratic phase Fourier transform and its uncertainty principles",
   arXiv:2204.09017 (v1), https://arxiv.org/abs/2204.09017. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09017.ShortTimeParseval

/-!
# Quaternion Quadratic Phase Ambiguity Function and Wigner–Ville Distribution

This module formalizes Section 4.1 (Definitions 4.2–4.3 and Theorems 4.5–4.6) of Bivek Gupta
and Amit K. Verma, *Short time quaternion quadratic phase Fourier transform and its uncertainty
principles* (`arXiv:2204.09017v1`).

## Main declarations

* `Papers.arxiv_2204_09017.quatReflect`,
  `Papers.arxiv_2204_09017.IsQuatWindowFun.reflect`,
  `Papers.arxiv_2204_09017.IsNontrivialQuatWindowFun.reflect`: spatial reflection
  `g̃(t) = g(-t)` preserving `L^p` norms and the quaternion window function property.
* `Papers.arxiv_2204_09017.qqpafFun`, `Papers.arxiv_2204_09017.qqpafFun_def`: two-sided
  Quaternion Quadratic Phase Ambiguity Function (QQPAF, Definition 4.2).
* `Papers.arxiv_2204_09017.qqpafFun_eq_stqqpftFun`,
  `Papers.arxiv_2204_09017.norm_qqpafFun_eq_norm_stqqpftFun`: relation between QQPAF and
  STQQPFT via phase modulation and frequency shear (Theorem 4.5).
* `Papers.arxiv_2204_09017.qqpwvdFun`, `Papers.arxiv_2204_09017.qqpwvdFun_def`: two-sided
  Quaternion Quadratic Phase Wigner–Ville Distribution (QQPWVD, Definition 4.3).
* `Papers.arxiv_2204_09017.psiI`, `Papers.arxiv_2204_09017.psiJ`,
  `Papers.arxiv_2204_09017.qqpwvdFun_eq_stqqpftFun`,
  `Papers.arxiv_2204_09017.norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun`: relation between QQPWVD
  and STQQPFT via doubled parameters `Λ' = (4A, 2B, C, 2D, E)` and reflected window `g̃`
  (Theorem 4.6).
* `Papers.arxiv_2204_09017.ambiguityPhaseShift`,
  `Papers.arxiv_2204_09017.measurePreserving_ambiguityPhaseShift`,
  `Papers.arxiv_2204_09017.wignerPhaseShift`,
  `Papers.arxiv_2204_09017.volume_image_wignerPhaseShift`,
  `Papers.arxiv_2204_09017.norm_sq_qqpafFun`,
  `Papers.arxiv_2204_09017.norm_sq_qqpwvdFun`: phase-space affine changes of variables and
  `L²(ℝ² × ℝ²)` energy identities for QQPAF and QQPWVD.

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Section 4.1:
* Definition 4.2 (`\label{P5Defn4.2}`): `qqpafFun`.
* Theorem 4.5 (`\label{P5Theo4.5}`): `qqpafFun_eq_stqqpftFun`,
  `norm_qqpafFun_eq_norm_stqqpftFun`.
* Definition 4.3 (`\label{P5Defn4.3}`): `qqpwvdFun`.
* Theorem 4.6 (`\label{P5Theo4.6}`): `psiI`, `psiJ`, `qqpwvdFun_eq_stqqpftFun`,
  `norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Spatial Reflection and Quaternion Window Functions -/

/-- Spatial reflection `g̃(t) = g(-t)` on `EuclideanSpace ℝ (Fin 2)`. -/
def quatReflect (g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  g (-t)

@[simp] theorem quatReflect_apply (g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    quatReflect g t = g (-t) := (rfl)

theorem memLp_quatReflect {g : EuclideanSpace ℝ (Fin 2) → ℍ} {p : ℝ≥0∞}
    (hg : MemLp g p volume) : MemLp (quatReflect g) p volume :=
  hg.comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem integral_norm_sq_quatReflect (g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    ∫ t : EuclideanSpace ℝ (Fin 2), ‖quatReflect g t‖ ^ 2 =
      ∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2 :=
  integral_neg_eq_self (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖g t‖ ^ 2) volume

theorem IsQuatWindowFun.reflect {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsQuatWindowFun g) : IsQuatWindowFun (quatReflect g) :=
  ⟨memLp_quatReflect hg.1, memLp_quatReflect hg.2⟩

theorem IsNontrivialQuatWindowFun.reflect {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) : IsNontrivialQuatWindowFun (quatReflect g) := by
  refine ⟨hg.1.reflect, ?_⟩
  rw [integral_norm_sq_quatReflect]
  exact hg.2

/-! ### 2. Quaternion Quadratic Phase Ambiguity Function (Definition 4.2 & Theorem 4.5) -/

/-- The **two-sided quaternion quadratic phase ambiguity function (QQPAF)** of `f` and `g`
(Definition 4.2):
`(𝒜^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ) =`
`∫ t, K^i_{Λ₁}(t₁, ξ₁) f(t + x/2) \overline{g(t - x/2)} K^j_{Λ₂}(t₂, ξ₂) dt`. -/
def qqpafFun (Λ₁ Λ₂ : QPFTParams) (f g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ t : EuclideanSpace ℝ (Fin 2),
    kernelI Λ₁ (t 0) (ξ 0) *
      (f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x))) *
      kernelJ Λ₂ (t 1) (ξ 1)

theorem qqpafFun_def (Λ₁ Λ₂ : QPFTParams) (f g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpafFun Λ₁ Λ₂ f g x ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ (t 0) (ξ 0) *
          (f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x))) *
          kernelJ Λ₂ (t 1) (ξ 1) := (rfl)

private lemma integrable_kernelI_mul_kernelJ (Λ₁ Λ₂ : QPFTParams) (η₀ η₁ : ℝ)
    {h : EuclideanSpace ℝ (Fin 2) → ℍ} (hh : Integrable h volume) :
    Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) η₀ * h t * kernelJ Λ₂ (t 1) η₁) volume := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcontI : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelI Λ₁ (t 0) η₀ :=
    (continuous_kernelI Λ₁).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      continuous_const)
  have hcontJ : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelJ Λ₂ (t 1) η₁ :=
    (continuous_kernelJ Λ₂).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).prodMk
      continuous_const)
  refine (hh.norm.const_mul (1 / (2 * Real.pi))).mono'
    ((hcontI.aestronglyMeasurable.mul hh.aestronglyMeasurable).mul
      hcontJ.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_kernelI, norm_kernelJ, mul_right_comm,
    one_div_mul_one_div, Real.mul_self_sqrt hpi.le]

/-- Integrability of the QQPAF integrand for `f, g ∈ L²(ℝ², ℍ)`. -/
theorem integrable_qqpafIntegrand (Λ₁ Λ₂ : QPFTParams)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) *
        (f (t + (1 / 2 : ℝ) • x) * star (g (t - (1 / 2 : ℝ) • x))) *
        kernelJ Λ₂ (t 1) (ξ 1)) volume := by
  have hf_sh : MemLp (fun t ↦ f (t + (1 / 2 : ℝ) • x)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume ((1 / 2 : ℝ) • x))
  have hg_sh : MemLp (fun t ↦ star (g (t - (1 / 2 : ℝ) • x))) 2 volume :=
    (hg.comp_measurePreserving (measurePreserving_sub_right volume ((1 / 2 : ℝ) • x))).star
  exact integrable_kernelI_mul_kernelJ Λ₁ Λ₂ (ξ 0) (ξ 1) (hf_sh.integrable_mul hg_sh)

/-- Frequency shear `ξ'_x = (ξ₁ - A₁ x₁ / B₁, ξ₂ - A₂ x₂ / B₂)` in Theorem 4.5. -/
def ambiguityFreqShift (Λ₁ Λ₂ : QPFTParams)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ξ 0 - Λ₁.A * x 0 / Λ₁.B, ξ 1 - Λ₂.A * x 1 / Λ₂.B]

@[simp] theorem ambiguityFreqShift_zero (Λ₁ Λ₂ : QPFTParams)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    ambiguityFreqShift Λ₁ Λ₂ x ξ 0 = ξ 0 - Λ₁.A * x 0 / Λ₁.B := (rfl)

@[simp] theorem ambiguityFreqShift_one (Λ₁ Λ₂ : QPFTParams)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    ambiguityFreqShift Λ₁ Λ₂ x ξ 1 = ξ 1 - Λ₂.A * x 1 / Λ₂.B := (rfl)

private lemma coe_mul_comm_aw (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma commute_exp_quatI_aw (a b : ℝ) :
    NormedSpace.exp (a • Quaternion.quatI) * NormedSpace.exp (b • Quaternion.quatI) =
      NormedSpace.exp (b • Quaternion.quatI) * NormedSpace.exp (a • Quaternion.quatI) := by
  rw [← Quaternion.exp_smul_quatI_add, ← Quaternion.exp_smul_quatI_add, add_comm]

private lemma commute_kernelI (Λ : QPFTParams) (t₁ ξ₁ t₂ ξ₂ : ℝ) :
    kernelI Λ t₁ ξ₁ * kernelI Λ t₂ ξ₂ = kernelI Λ t₂ ξ₂ * kernelI Λ t₁ ξ₁ := by
  rw [kernelI_def, kernelI_def]
  set c : ℍ := ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ)
  set e₁ := NormedSpace.exp
    (-(Λ.A * t₁ ^ 2 + Λ.B * t₁ * ξ₁ + Λ.C * ξ₁ ^ 2 + Λ.D * t₁ + Λ.E * ξ₁) • Quaternion.quatI)
  set e₂ := NormedSpace.exp
    (-(Λ.A * t₂ ^ 2 + Λ.B * t₂ * ξ₂ + Λ.C * ξ₂ ^ 2 + Λ.D * t₂ + Λ.E * ξ₂) • Quaternion.quatI)
  calc (c * e₁) * (c * e₂)
      = c * (e₁ * c) * e₂ := by simp only [mul_assoc]
    _ = c * (c * e₁) * e₂ := by dsimp only [c]; rw [← coe_mul_comm_aw]
    _ = c * (c * (e₁ * e₂)) := by simp only [mul_assoc]
    _ = c * (c * (e₂ * e₁)) := by rw [commute_exp_quatI_aw]
    _ = c * (e₂ * c) * e₁ := by dsimp only [c]; rw [← coe_mul_comm_aw]; simp only [mul_assoc]
    _ = (c * e₂) * (c * e₁) := by simp only [mul_assoc]

private lemma commute_kernelI_phiI' (Λ : QPFTParams) (hB : Λ.B ≠ 0) (t ξ r k η : ℝ) :
    kernelI Λ t ξ * phiI Λ r k η = phiI Λ r k η * kernelI Λ t ξ := by
  have hk0 := kernelI_add_mul Λ hB 0 r k η
  rw [zero_add] at hk0
  have hne0 : kernelI Λ 0 (η + 2 * r * k * Λ.A / Λ.B) ≠ 0 := by
    intro hz
    have hn := norm_kernelI Λ 0 (η + 2 * r * k * Λ.A / Λ.B)
    rw [hz, norm_zero] at hn
    have hpos : (0 : ℝ) < 1 / √(2 * Real.pi) := by positivity
    linarith
  set a := kernelI Λ 0 (η + 2 * r * k * Λ.A / Λ.B)
  set b := kernelI Λ (r * k) η
  set c := kernelI Λ t ξ
  apply mul_left_cancel₀ hne0
  calc a * (c * phiI Λ r k η)
      = c * (a * phiI Λ r k η) := by rw [← mul_assoc, commute_kernelI Λ, mul_assoc]
    _ = c * b := by rw [← hk0]
    _ = b * c := commute_kernelI Λ t ξ (r * k) η
    _ = (a * phiI Λ r k η) * c := by rw [hk0]
    _ = a * (phiI Λ r k η * c) := by rw [mul_assoc]

private lemma integral_const_mul_const' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℍ} (hf : Integrable f μ) (c d : ℍ) :
    ∫ x, c * f x * d ∂μ = c * (∫ x, f x ∂μ) * d := by
  let L : ℍ →L[ℝ] ℍ := (LinearMap.mulLeft ℝ c).mkContinuous ‖c‖ fun z ↦ norm_mul_le c z
  let R : ℍ →L[ℝ] ℍ := (LinearMap.mulRight ℝ d).mkContinuous ‖d‖ fun z ↦
    (norm_mul_le z d).trans_eq (mul_comm _ _)
  change ∫ x, R (L (f x)) ∂μ = R (L (∫ x, f x ∂μ))
  rw [R.integral_comp_comm (L.integrable_comp hf), L.integral_comp_comm hf]

/-- **Theorem 4.5 (Relation between QQPAF and STQQPFT)**:
`(𝒜^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ) =`
`ϕ^i_{Λ₁, -1/2}(x₁, ξ₁) (𝒮^{Λ₁, Λ₂}_{ℍ, g} f)(x, ξ'_x) ϕ^j_{Λ₂, -1/2}(x₂, ξ₂)`. -/
theorem qqpafFun_eq_stqqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpafFun Λ₁ Λ₂ f g x ξ =
      phiI Λ₁ (-1 / 2) (x 0) (ξ 0) *
        stqqpftFun Λ₁ Λ₂ g f x (ambiguityFreqShift Λ₁ Λ₂ x ξ) *
        phiJ Λ₂ (-1 / 2) (x 1) (ξ 1) := by
  rw [qqpafFun_def, ← integral_add_right_eq_self _ (-((1 / 2 : ℝ) • x))]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin 2),
      kernelI Λ₁ ((u + -((1 / 2 : ℝ) • x)) 0) (ξ 0) *
        (f (u + -((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • x) *
          star (g (u + -((1 / 2 : ℝ) • x) - (1 / 2 : ℝ) • x))) *
        kernelJ Λ₂ ((u + -((1 / 2 : ℝ) • x)) 1) (ξ 1) =
      phiI Λ₁ (-1 / 2) (x 0) (ξ 0) *
        (kernelI Λ₁ (u 0) (ambiguityFreqShift Λ₁ Λ₂ x ξ 0) * (f u * star (g (u - x))) *
          kernelJ Λ₂ (u 1) (ambiguityFreqShift Λ₁ Λ₂ x ξ 1)) *
        phiJ Λ₂ (-1 / 2) (x 1) (ξ 1) := by
    intro u
    have h0 : (u + -((1 / 2 : ℝ) • x)) 0 = u 0 + (-1 / 2 : ℝ) * x 0 := by
      simp [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 : (u + -((1 / 2 : ℝ) • x)) 1 = u 1 + (-1 / 2 : ℝ) * x 1 := by
      simp [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hu1 : u + -((1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • x = u := by abel
    have hu2 : u + -((1 / 2 : ℝ) • x) - (1 / 2 : ℝ) • x = u - x := by
      ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul] <;> ring
    have hξ0 : ξ 0 + 2 * (-1 / 2 : ℝ) * x 0 * Λ₁.A / Λ₁.B =
        ambiguityFreqShift Λ₁ Λ₂ x ξ 0 := by
      rw [ambiguityFreqShift_zero]; ring
    have hξ1 : ξ 1 + 2 * (-1 / 2 : ℝ) * x 1 * Λ₂.A / Λ₂.B =
        ambiguityFreqShift Λ₁ Λ₂ x ξ 1 := by
      rw [ambiguityFreqShift_one]; ring
    rw [h0, h1, hu1, hu2, kernelI_add_mul Λ₁ hB₁, kernelJ_add_mul Λ₂ hB₂, hξ0, hξ1,
      commute_kernelI_phiI' Λ₁ hB₁]
    simp only [mul_assoc]
  simp_rw [hpt]
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (u 0) (ambiguityFreqShift Λ₁ Λ₂ x ξ 0) * (f u * star (g (u - x))) *
        kernelJ Λ₂ (u 1) (ambiguityFreqShift Λ₁ Λ₂ x ξ 1)) volume :=
    integrable_kernelI_mul_kernelJ Λ₁ Λ₂ _ _
      (hf.integrable_mul (hg.comp_measurePreserving (measurePreserving_sub_right volume x)).star)
  rw [integral_const_mul_const' hint, stqqpftFun_def]

/-- Pointwise modulus identity between QQPAF and STQQPFT (Theorem 4.5). -/
theorem norm_qqpafFun_eq_norm_stqqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖qqpafFun Λ₁ Λ₂ f g x ξ‖ =
      ‖stqqpftFun Λ₁ Λ₂ g f x (ambiguityFreqShift Λ₁ Λ₂ x ξ)‖ := by
  rw [qqpafFun_eq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg x ξ, norm_mul, norm_mul,
    norm_phiI, norm_phiJ, one_mul, mul_one]

/-! ### 3. Quaternion Quadratic Phase Wigner–Ville Distribution (Definition 4.3 & Theorem 4.6) -/

/-- The **two-sided quaternion quadratic phase Wigner–Ville distribution (QQPWVD)** of `f` and `g`
(Definition 4.3):
`(𝒲^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ) =`
`∫ t, K^i_{Λ₁}(t₁, ξ₁) f(x + t/2) \overline{g(x - t/2)} K^j_{Λ₂}(t₂, ξ₂) dt`. -/
def qqpwvdFun (Λ₁ Λ₂ : QPFTParams) (f g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ t : EuclideanSpace ℝ (Fin 2),
    kernelI Λ₁ (t 0) (ξ 0) *
      (f (x + (1 / 2 : ℝ) • t) * star (g (x - (1 / 2 : ℝ) • t))) *
      kernelJ Λ₂ (t 1) (ξ 1)

theorem qqpwvdFun_def (Λ₁ Λ₂ : QPFTParams) (f g : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpwvdFun Λ₁ Λ₂ f g x ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ (t 0) (ξ 0) *
          (f (x + (1 / 2 : ℝ) • t) * star (g (x - (1 / 2 : ℝ) • t))) *
          kernelJ Λ₂ (t 1) (ξ 1) := (rfl)

/-- Integrability of the QQPWVD integrand for `f, g ∈ L²(ℝ², ℍ)`. -/
theorem integrable_qqpwvdIntegrand (Λ₁ Λ₂ : QPFTParams)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) *
        (f (x + (1 / 2 : ℝ) • t) * star (g (x - (1 / 2 : ℝ) • t))) *
        kernelJ Λ₂ (t 1) (ξ 1)) volume := by
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hf_sh : MemLp (fun t ↦ f (x + (1 / 2 : ℝ) • t)) 2 volume := by
    have hcomp : (fun t : EuclideanSpace ℝ (Fin 2) ↦ f (x + (1 / 2 : ℝ) • t)) =
        (fun y ↦ f (y + x)) ∘ coordScale (1 / 2) (1 / 2) := by
      funext t; dsimp only [Function.comp_apply]; congr 1
      ext i; fin_cases i <;>
        simp [coordScale_apply_zero, coordScale_apply_one, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, add_comm]
    rw [hcomp]
    exact (memLp_comp_coordScale_iff hhalf hhalf _ _).2
      (hf.comp_measurePreserving (measurePreserving_add_right volume x))
  have hg_sh_raw : MemLp (fun t ↦ g (x - (1 / 2 : ℝ) • t)) 2 volume := by
    have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    have hcomp : (fun t : EuclideanSpace ℝ (Fin 2) ↦ g (x - (1 / 2 : ℝ) • t)) =
        (fun y ↦ g (y + x)) ∘ coordScale (-1 / 2) (-1 / 2) := by
      funext t; dsimp only [Function.comp_apply]; congr 1
      ext i; fin_cases i <;>
        simp [coordScale_apply_zero, coordScale_apply_one, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [hcomp, hneg]
    exact (memLp_comp_coordScale_iff (neg_ne_zero.2 hhalf) (neg_ne_zero.2 hhalf) _ _).2
      (hg.comp_measurePreserving (measurePreserving_add_right volume x))
  exact integrable_kernelI_mul_kernelJ Λ₁ Λ₂ (ξ 0) (ξ 1)
    (hf_sh.integrable_mul hg_sh_raw.star)

/-- Phase factor `ψ^i_{Λ}(x, ξ)` in Theorem 4.6 (`\label{P5Theo4.6}`). -/
def psiI (Λ : QPFTParams) (x ξ : ℝ) : ℍ :=
  NormedSpace.exp (-(4 * Λ.A * x ^ 2 - 2 * Λ.B * x * ξ - 2 * Λ.D * x -
    16 * Λ.A ^ 2 * Λ.C * x ^ 2 / Λ.B ^ 2 +
    8 * Λ.A * Λ.C * x * ξ / Λ.B +
    4 * Λ.A * Λ.E * x / Λ.B) • Quaternion.quatI)

/-- Phase factor `ψ^j_{Λ}(x, ξ)` in Theorem 4.6 (`\label{P5Theo4.6}`). -/
def psiJ (Λ : QPFTParams) (x ξ : ℝ) : ℍ :=
  NormedSpace.exp (-(4 * Λ.A * x ^ 2 - 2 * Λ.B * x * ξ - 2 * Λ.D * x -
    16 * Λ.A ^ 2 * Λ.C * x ^ 2 / Λ.B ^ 2 +
    8 * Λ.A * Λ.C * x * ξ / Λ.B +
    4 * Λ.A * Λ.E * x / Λ.B) • Quaternion.quatJ)

@[simp] theorem norm_psiI (Λ : QPFTParams) (x ξ : ℝ) : ‖psiI Λ x ξ‖ = 1 :=
  Quaternion.norm_exp_smul_quatI _

@[simp] theorem norm_psiJ (Λ : QPFTParams) (x ξ : ℝ) : ‖psiJ Λ x ξ‖ = 1 :=
  Quaternion.norm_exp_smul_quatJ _

theorem continuous_psiI (Λ : QPFTParams) :
    Continuous (fun p : ℝ × ℝ ↦ psiI Λ p.1 p.2) := by
  simp_rw [psiI, Quaternion.exp_smul_quatI]
  exact (Quaternion.continuous_coe.comp (by fun_prop)).add (by fun_prop)

theorem continuous_psiJ (Λ : QPFTParams) :
    Continuous (fun p : ℝ × ℝ ↦ psiJ Λ p.1 p.2) := by
  simp_rw [psiJ, Quaternion.exp_smul_quatJ]
  exact (Quaternion.continuous_coe.comp (by fun_prop)).add (by fun_prop)

/-- Kernel scaling-shift identity along `i` in Theorem 4.6 (`\eqref{P5eqn39}`). -/
theorem kernelI_two_sub (Λ : QPFTParams) (hB : Λ.B ≠ 0) (u x ξ : ℝ) :
    kernelI Λ (2 * (u - x)) ξ =
      kernelI Λ.wignerScale u (ξ - 4 * Λ.A * x / Λ.B) * psiI Λ x ξ := by
  rw [kernelI_def, kernelI_def, QPFTParams.wignerScale_A, QPFTParams.wignerScale_B,
    QPFTParams.wignerScale_C, QPFTParams.wignerScale_D, QPFTParams.wignerScale_E, psiI,
    mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ), ← Quaternion.exp_smul_quatI_add]
  congr 2; congr 1
  field_simp [hB]; ring

/-- Kernel scaling-shift identity along `j` in Theorem 4.6 (`\eqref{P5eqn40}`). -/
theorem kernelJ_two_sub (Λ : QPFTParams) (hB : Λ.B ≠ 0) (u x ξ : ℝ) :
    kernelJ Λ (2 * (u - x)) ξ =
      kernelJ Λ.wignerScale u (ξ - 4 * Λ.A * x / Λ.B) * psiJ Λ x ξ := by
  rw [kernelJ_def, kernelJ_def, QPFTParams.wignerScale_A, QPFTParams.wignerScale_B,
    QPFTParams.wignerScale_C, QPFTParams.wignerScale_D, QPFTParams.wignerScale_E, psiJ,
    mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ), ← Quaternion.exp_smul_quatJ_add]
  congr 2; congr 1
  field_simp [hB]; ring

/-- Frequency shear `ξ'_x = (ξ₁ - 4 A₁ x₁ / B₁, ξ₂ - 4 A₂ x₂ / B₂)` in Theorem 4.6. -/
def wignerFreqShift (Λ₁ Λ₂ : QPFTParams)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ξ 0 - 4 * Λ₁.A * x 0 / Λ₁.B, ξ 1 - 4 * Λ₂.A * x 1 / Λ₂.B]

@[simp] theorem wignerFreqShift_zero (Λ₁ Λ₂ : QPFTParams)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    wignerFreqShift Λ₁ Λ₂ x ξ 0 = ξ 0 - 4 * Λ₁.A * x 0 / Λ₁.B := (rfl)

@[simp] theorem wignerFreqShift_one (Λ₁ Λ₂ : QPFTParams)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    wignerFreqShift Λ₁ Λ₂ x ξ 1 = ξ 1 - 4 * Λ₂.A * x 1 / Λ₂.B := (rfl)

private lemma commute_kernelI_psiI (Λ₁ Λ₂ : QPFTParams) (t ξ x η : ℝ) :
    kernelI Λ₁ t ξ * psiI Λ₂ x η = psiI Λ₂ x η * kernelI Λ₁ t ξ := by
  rw [kernelI_def, psiI]
  set c : ℍ := ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ)
  set e₁ := NormedSpace.exp
    (-(Λ₁.A * t ^ 2 + Λ₁.B * t * ξ + Λ₁.C * ξ ^ 2 + Λ₁.D * t + Λ₁.E * ξ) • Quaternion.quatI)
  set e₂ := NormedSpace.exp (-(4 * Λ₂.A * x ^ 2 - 2 * Λ₂.B * x * η - 2 * Λ₂.D * x -
    16 * Λ₂.A ^ 2 * Λ₂.C * x ^ 2 / Λ₂.B ^ 2 +
    8 * Λ₂.A * Λ₂.C * x * η / Λ₂.B +
    4 * Λ₂.A * Λ₂.E * x / Λ₂.B) • Quaternion.quatI)
  calc (c * e₁) * e₂
      = c * (e₁ * e₂) := by simp only [mul_assoc]
    _ = c * (e₂ * e₁) := by rw [commute_exp_quatI_aw]
    _ = (e₂ * c) * e₁ := by dsimp only [c]; rw [← coe_mul_comm_aw]; simp only [mul_assoc]
    _ = e₂ * (c * e₁) := by simp only [mul_assoc]

/-- **Theorem 4.6 (Relation between QQPWVD and STQQPFT)**:
`(𝒲^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ) =`
`4 ψ^i_{Λ₁}(x₁, ξ₁) (𝒮^{Λ₁', Λ₂'}_{ℍ, g̃} f)(2x, ξ'_x) ψ^j_{Λ₂}(x₂, ξ₂)`. -/
theorem qqpwvdFun_eq_stqqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpwvdFun Λ₁ Λ₂ f g x ξ =
      (4 : ℝ) • (psiI Λ₁ (x 0) (ξ 0) *
        stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f
          ((2 : ℝ) • x) (wignerFreqShift Λ₁ Λ₂ x ξ) *
        psiJ Λ₂ (x 1) (ξ 1)) := by
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hscale := integral_comp_coordScale
    (f := fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) * (f (x + (1 / 2 : ℝ) • t) * star (g (x - (1 / 2 : ℝ) • t))) *
        kernelJ Λ₂ (t 1) (ξ 1)) htwo htwo
  have habs : |((2 : ℝ) * (2 : ℝ))⁻¹| = (1 / 4 : ℝ) := by norm_num
  rw [habs] at hscale
  rw [qqpwvdFun_def]
  have hfour_int :
      (∫ t : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ (t 0) (ξ 0) * (f (x + (1 / 2 : ℝ) • t) * star (g (x - (1 / 2 : ℝ) • t))) *
          kernelJ Λ₂ (t 1) (ξ 1)) =
      (4 : ℝ) • ∫ u : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ ((coordScale 2 2 u) 0) (ξ 0) *
          (f (x + (1 / 2 : ℝ) • coordScale 2 2 u) * star (g (x - (1 / 2 : ℝ) • coordScale 2 2 u))) *
          kernelJ Λ₂ ((coordScale 2 2 u) 1) (ξ 1) := by
    rw [hscale, smul_smul]
    norm_num
  rw [hfour_int, ← integral_add_right_eq_self _ (-x)]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin 2),
      kernelI Λ₁ ((coordScale 2 2 (u + -x)) 0) (ξ 0) *
        (f (x + (1 / 2 : ℝ) • coordScale 2 2 (u + -x)) *
          star (g (x - (1 / 2 : ℝ) • coordScale 2 2 (u + -x)))) *
        kernelJ Λ₂ ((coordScale 2 2 (u + -x)) 1) (ξ 1) =
      psiI Λ₁ (x 0) (ξ 0) *
        (kernelI Λ₁.wignerScale (u 0) (wignerFreqShift Λ₁ Λ₂ x ξ 0) *
          (f u * star (quatReflect g (u - (2 : ℝ) • x))) *
          kernelJ Λ₂.wignerScale (u 1) (wignerFreqShift Λ₁ Λ₂ x ξ 1)) *
        psiJ Λ₂ (x 1) (ξ 1) := by
    intro u
    have hc0 : (coordScale 2 2 (u + -x)) 0 = 2 * (u 0 - x 0) := by
      rw [coordScale_apply_zero, PiLp.add_apply, PiLp.neg_apply, sub_eq_add_neg]
    have hc1 : (coordScale 2 2 (u + -x)) 1 = 2 * (u 1 - x 1) := by
      rw [coordScale_apply_one, PiLp.add_apply, PiLp.neg_apply, sub_eq_add_neg]
    have hu1 : x + (1 / 2 : ℝ) • coordScale 2 2 (u + -x) = u := by
      ext i; fin_cases i <;>
        simp [coordScale_apply_zero, coordScale_apply_one, PiLp.add_apply, PiLp.neg_apply,
          PiLp.smul_apply, smul_eq_mul]
    have hu2 : x - (1 / 2 : ℝ) • coordScale 2 2 (u + -x) = -(u - (2 : ℝ) • x) := by
      ext i; fin_cases i <;>
        simp [coordScale_apply_zero, coordScale_apply_one, PiLp.add_apply, PiLp.sub_apply,
          PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [hc0, hc1, hu1, hu2, quatReflect_apply,
      kernelI_two_sub Λ₁ hB₁, kernelJ_two_sub Λ₂ hB₂,
      wignerFreqShift_zero, wignerFreqShift_one, commute_kernelI_psiI]
    simp only [mul_assoc]
  simp_rw [hpt]
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁.wignerScale (u 0) (wignerFreqShift Λ₁ Λ₂ x ξ 0) *
        (f u * star (quatReflect g (u - (2 : ℝ) • x))) *
        kernelJ Λ₂.wignerScale (u 1) (wignerFreqShift Λ₁ Λ₂ x ξ 1)) volume :=
    integrable_kernelI_mul_kernelJ Λ₁.wignerScale Λ₂.wignerScale _ _
      (hf.integrable_mul
        ((memLp_quatReflect hg).comp_measurePreserving
          (measurePreserving_sub_right volume ((2 : ℝ) • x))).star)
  rw [integral_const_mul_const' hint, stqqpftFun_def]

/-- Pointwise modulus identity between QQPWVD and STQQPFT (Theorem 4.6). -/
theorem norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun
    (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖qqpwvdFun Λ₁ Λ₂ f g x ξ‖ =
      4 * ‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f
        ((2 : ℝ) • x) (wignerFreqShift Λ₁ Λ₂ x ξ)‖ := by
  rw [qqpwvdFun_eq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg x ξ, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_mul, norm_mul,
    norm_psiI, norm_psiJ, one_mul, mul_one]

/-! ### 4. Phase-Space Transformations and `L²` Energy Identities -/

/-- Phase-space shear `(x, ξ) ↦ (x, ξ'_x)` appearing in Theorem 4.5 and Corollary 4.8.1. -/
@[expose] def ambiguityPhaseShift (Λ₁ Λ₂ : QPFTParams)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (p.1, ambiguityFreqShift Λ₁ Λ₂ p.1 p.2)

private lemma measurable_toLp_fin2 {α : Type*} [MeasurableSpace α]
    {f₀ f₁ : α → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable fun a : α ↦ (WithLp.toLp 2 ![f₀ a, f₁ a] : EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  fin_cases i
  · simpa using hf₀
  · simpa using hf₁

/-- Measurable equivalence realizing `ambiguityPhaseShift Λ₁ Λ₂`. -/
@[expose] def ambiguityPhaseShiftEquiv (Λ₁ Λ₂ : QPFTParams) :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ᵐ
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun := ambiguityPhaseShift Λ₁ Λ₂
  invFun p := (p.1, !₂[p.2 0 + Λ₁.A * p.1 0 / Λ₁.B, p.2 1 + Λ₂.A * p.1 1 / Λ₂.B])
  left_inv p := by
    ext i <;> fin_cases i <;>
      simp [ambiguityPhaseShift, ambiguityFreqShift]
  right_inv p := by
    ext i <;> fin_cases i <;>
      simp [ambiguityPhaseShift, ambiguityFreqShift]
  measurable_toFun := by
    refine measurable_fst.prodMk (measurable_toLp_fin2 ?_ ?_)
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
      fun_prop
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
      fun_prop
  measurable_invFun := by
    refine measurable_fst.prodMk (measurable_toLp_fin2 ?_ ?_)
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
      fun_prop
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
      fun_prop

@[simp] theorem coe_ambiguityPhaseShiftEquiv (Λ₁ Λ₂ : QPFTParams) :
    ⇑(ambiguityPhaseShiftEquiv Λ₁ Λ₂) = ambiguityPhaseShift Λ₁ Λ₂ := rfl

/-- The shear `(x, ξ) ↦ (x, ξ'_x)` preserves Lebesgue measure on `ℝ² × ℝ²`. -/
theorem measurePreserving_ambiguityPhaseShift (Λ₁ Λ₂ : QPFTParams) :
    MeasurePreserving (ambiguityPhaseShift Λ₁ Λ₂) volume volume := by
  refine ⟨(ambiguityPhaseShiftEquiv Λ₁ Λ₂).measurable, ?_⟩
  ext s hs
  rw [← coe_ambiguityPhaseShiftEquiv Λ₁ Λ₂,
    Measure.map_apply (ambiguityPhaseShiftEquiv Λ₁ Λ₂).measurable hs,
    Measure.volume_eq_prod, Measure.prod_apply hs,
    Measure.prod_apply ((ambiguityPhaseShiftEquiv Λ₁ Λ₂).measurable hs)]
  refine lintegral_congr fun x ↦ ?_
  let c : EuclideanSpace ℝ (Fin 2) := !₂[Λ₁.A * x 0 / Λ₁.B, Λ₂.A * x 1 / Λ₂.B]
  have hpre : Prod.mk x ⁻¹' (⇑(ambiguityPhaseShiftEquiv Λ₁ Λ₂) ⁻¹' s) =
      (fun ξ ↦ ξ - c) ⁻¹' (Prod.mk x ⁻¹' s) := by
    ext ξ
    simp only [Set.mem_preimage, coe_ambiguityPhaseShiftEquiv, ambiguityPhaseShift,
      ambiguityFreqShift, c]
    have hvec : (!₂[ξ 0 - Λ₁.A * x 0 / Λ₁.B, ξ 1 - Λ₂.A * x 1 / Λ₂.B] :
        EuclideanSpace ℝ (Fin 2)) = ξ - !₂[Λ₁.A * x 0 / Λ₁.B, Λ₂.A * x 1 / Λ₂.B] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
  rw [hpre]
  exact (measurePreserving_sub_right volume c).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

/-- Phase-space dilation-shear `(x, ξ) ↦ (2x, ξ'_x)` appearing in Theorem 4.6 and
Corollary 4.8.2. -/
@[expose] def wignerPhaseShift (Λ₁ Λ₂ : QPFTParams)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ((2 : ℝ) • p.1, wignerFreqShift Λ₁ Λ₂ p.1 p.2)

private lemma measurable_smul_fst (c : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ c • p.1 :=
  ((continuous_const (y := c)).smul
    (continuous_fst (X := EuclideanSpace ℝ (Fin 2))
      (Y := EuclideanSpace ℝ (Fin 2)))).measurable

/-- Measurable equivalence realizing `wignerPhaseShift Λ₁ Λ₂`. -/
@[expose] def wignerPhaseShiftEquiv (Λ₁ Λ₂ : QPFTParams) :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ᵐ
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun := wignerPhaseShift Λ₁ Λ₂
  invFun p := ((1 / 2 : ℝ) • p.1,
    !₂[p.2 0 + 2 * Λ₁.A * p.1 0 / Λ₁.B, p.2 1 + 2 * Λ₂.A * p.1 1 / Λ₂.B])
  left_inv p := by
    ext i <;> fin_cases i <;>
      simp [wignerPhaseShift, wignerFreqShift, PiLp.smul_apply, smul_eq_mul] <;> ring
  right_inv p := by
    ext i <;> fin_cases i <;>
      simp [wignerPhaseShift, wignerFreqShift, PiLp.smul_apply, smul_eq_mul] <;> ring
  measurable_toFun := by
    refine (measurable_smul_fst 2).prodMk (measurable_toLp_fin2 ?_ ?_)
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
      fun_prop
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
      fun_prop
  measurable_invFun := by
    refine (measurable_smul_fst (1 / 2)).prodMk (measurable_toLp_fin2 ?_ ?_)
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
      fun_prop
    · have h0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_fst
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
      fun_prop

@[simp] theorem coe_wignerPhaseShiftEquiv (Λ₁ Λ₂ : QPFTParams) :
    ⇑(wignerPhaseShiftEquiv Λ₁ Λ₂) = wignerPhaseShift Λ₁ Λ₂ := rfl

private theorem measure_image_wignerPhaseShift_measurable (Λ₁ Λ₂ : QPFTParams)
    {s : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    volume (wignerPhaseShift Λ₁ Λ₂ '' s) = ENNReal.ofReal 4 * volume s := by
  have himg_eq : wignerPhaseShift Λ₁ Λ₂ '' s = (wignerPhaseShiftEquiv Λ₁ Λ₂).symm ⁻¹' s := by
    rw [← coe_wignerPhaseShiftEquiv]
    exact (wignerPhaseShiftEquiv Λ₁ Λ₂).image_eq_preimage_symm s
  have himg_meas : MeasurableSet (wignerPhaseShift Λ₁ Λ₂ '' s) := by
    rw [himg_eq]
    exact (wignerPhaseShiftEquiv Λ₁ Λ₂).symm.measurable hs
  rw [Measure.volume_eq_prod, Measure.prod_apply himg_meas, Measure.prod_apply hs]
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hmp_scale : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x)
      volume (ENNReal.ofReal (1 / 4) • volume) := by
    refine ⟨measurable_const_smul (2 : ℝ), ?_⟩
    have hm := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin 2))) htwo
    rw [finrank_euclideanSpace, Fintype.card_fin] at hm
    have habs : |((2 : ℝ) ^ 2)⁻¹| = (1 / 4 : ℝ) := by norm_num
    rwa [habs] at hm
  have hlint := hmp_scale.lintegral_comp_emb
    (Homeomorph.smulOfNeZero (2 : ℝ) htwo).measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      volume (Prod.mk y ⁻¹' (wignerPhaseShift Λ₁ Λ₂ '' s)))
  rw [lintegral_smul_measure] at hlint
  have hfiber : ∀ x : EuclideanSpace ℝ (Fin 2),
      volume (Prod.mk ((2 : ℝ) • x) ⁻¹' (wignerPhaseShift Λ₁ Λ₂ '' s)) =
        volume (Prod.mk x ⁻¹' s) := by
    intro x
    let c : EuclideanSpace ℝ (Fin 2) := !₂[4 * Λ₁.A * x 0 / Λ₁.B, 4 * Λ₂.A * x 1 / Λ₂.B]
    have hpre : Prod.mk ((2 : ℝ) • x) ⁻¹' (wignerPhaseShift Λ₁ Λ₂ '' s) =
        (fun ξ ↦ ξ + c) ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext ξ
      simp only [Set.mem_preimage]
      constructor
      · rintro ⟨⟨x', ξ'⟩, hmem, hp⟩
        simp only [wignerPhaseShift, Prod.mk.injEq] at hp
        have hx' : x' = x := smul_right_injective _ htwo hp.1
        subst hx'
        have hξ' : ξ' = ξ + c := by
          ext i; fin_cases i
          · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp.2
            simp only [wignerFreqShift, Matrix.cons_val_zero] at h0
            simp [c]; linarith
          · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp.2
            simp only [wignerFreqShift, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
            simp [c]; linarith
        rwa [hξ'] at hmem
      · intro hmem
        refine ⟨(x, ξ + c), hmem, ?_⟩
        simp only [wignerPhaseShift, Prod.mk.injEq, true_and]
        ext i; fin_cases i <;>
          simp [wignerFreqShift, c, PiLp.add_apply]
    rw [hpre]
    exact (measurePreserving_add_right volume c).measure_preimage
      (hs.preimage measurable_prodMk_left).nullMeasurableSet
  simp_rw [hfiber] at hlint
  have hfour_cancel : ENNReal.ofReal 4 * ENNReal.ofReal (1 / 4) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hlint, smul_eq_mul, ← mul_assoc, hfour_cancel, one_mul]

/-- Image volume under `(x, ξ) ↦ (2x, ξ'_x)` is `4 |Ω|` (`det(P⁻¹) = 4` in Corollary 4.8.2). -/
theorem volume_image_wignerPhaseShift (Λ₁ Λ₂ : QPFTParams)
    (Ω : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    volume (wignerPhaseShift Λ₁ Λ₂ '' Ω) = ENNReal.ofReal 4 * volume Ω := by
  have hmap : Measure.map (wignerPhaseShiftEquiv Λ₁ Λ₂).symm volume =
      ENNReal.ofReal 4 • volume := by
    ext s hs
    rw [Measure.map_apply (wignerPhaseShiftEquiv Λ₁ Λ₂).symm.measurable hs,
      ← (wignerPhaseShiftEquiv Λ₁ Λ₂).image_eq_preimage_symm s,
      coe_wignerPhaseShiftEquiv,
      measure_image_wignerPhaseShift_measurable Λ₁ Λ₂ hs,
      smul_apply, smul_eq_mul]
  have himg : wignerPhaseShift Λ₁ Λ₂ '' Ω = (wignerPhaseShiftEquiv Λ₁ Λ₂).symm ⁻¹' Ω := by
    rw [← coe_wignerPhaseShiftEquiv]
    exact (wignerPhaseShiftEquiv Λ₁ Λ₂).image_eq_preimage_symm Ω
  rw [himg, ← (wignerPhaseShiftEquiv Λ₁ Λ₂).symm.map_apply Ω, hmap,
    smul_apply, smul_eq_mul]

/-- Change of variables for Bochner integrals under `wignerPhaseShift Λ₁ Λ₂`. -/
theorem integral_comp_wignerPhaseShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ₁ Λ₂ : QPFTParams)
    (H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p, H (wignerPhaseShift Λ₁ Λ₂ p) = (1 / 4 : ℝ) • ∫ q, H q := by
  have hmp : MeasurePreserving (wignerPhaseShiftEquiv Λ₁ Λ₂)
      (ENNReal.ofReal 4 • volume) volume := by
    refine ⟨(wignerPhaseShiftEquiv Λ₁ Λ₂).measurable, ?_⟩
    ext s hs
    have hsurj : wignerPhaseShift Λ₁ Λ₂ '' (⇑(wignerPhaseShiftEquiv Λ₁ Λ₂) ⁻¹' s) = s := by
      rw [← coe_wignerPhaseShiftEquiv]
      exact (wignerPhaseShiftEquiv Λ₁ Λ₂).surjective.image_preimage s
    rw [Measure.map_apply (wignerPhaseShiftEquiv Λ₁ Λ₂).measurable hs, smul_apply,
      smul_eq_mul, ← volume_image_wignerPhaseShift Λ₁ Λ₂ _, hsurj]
  have h := hmp.integral_comp' H
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num)] at h
  simp_rw [coe_wignerPhaseShiftEquiv] at h
  calc ∫ p, H (wignerPhaseShift Λ₁ Λ₂ p)
      = (1 / 4 : ℝ) • ((4 : ℝ) • ∫ p, H (wignerPhaseShift Λ₁ Λ₂ p)) := by
        rw [smul_smul]; norm_num
    _ = (1 / 4 : ℝ) • ∫ q, H q := by rw [h]

/-- `L²(ℝ² × ℝ²)` energy identity for the QQPAF:
`∫∫ ‖(𝒜^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ)‖² dx dξ = (1 / |B₁ B₂|) (∫ ‖f‖²) (∫ ‖g‖²)`. -/
theorem norm_sq_qqpafFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖qqpafFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 =
      (1 / |Λ₁.B * Λ₂.B|) *
        (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
        (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) := by
  have hpt : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖qqpafFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 =
        ‖stqqpftFun Λ₁ Λ₂ g f (ambiguityPhaseShiftEquiv Λ₁ Λ₂ p).1
          (ambiguityPhaseShiftEquiv Λ₁ Λ₂ p).2‖ ^ 2 := fun p ↦ by
    rw [norm_qqpafFun_eq_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2]
    rfl
  simp_rw [hpt]
  have hmp : MeasurePreserving (ambiguityPhaseShiftEquiv Λ₁ Λ₂) volume volume := by
    simpa only [coe_ambiguityPhaseShiftEquiv] using measurePreserving_ambiguityPhaseShift Λ₁ Λ₂
  rw [hmp.integral_comp'
    (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖stqqpftFun Λ₁ Λ₂ g f q.1 q.2‖ ^ 2)]
  exact norm_sq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hg hf

/-- `L²(ℝ² × ℝ²)` energy identity for the QQPWVD:
`∫∫ ‖(𝒲^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ)‖² dx dξ = (1 / |B₁ B₂|) (∫ ‖f‖²) (∫ ‖g‖²)`. -/
theorem norm_sq_qqpwvdFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 =
      (1 / |Λ₁.B * Λ₂.B|) *
        (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
        (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) := by
  have hB₁' : Λ₁.wignerScale.B ≠ 0 := by
    rw [QPFTParams.wignerScale_B]; exact mul_ne_zero two_ne_zero hB₁
  have hB₂' : Λ₂.wignerScale.B ≠ 0 := by
    rw [QPFTParams.wignerScale_B]; exact mul_ne_zero two_ne_zero hB₂
  have hpt : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ‖qqpwvdFun Λ₁ Λ₂ f g p.1 p.2‖ ^ 2 =
        (16 : ℝ) • (‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f
          (wignerPhaseShift Λ₁ Λ₂ p).1 (wignerPhaseShift Λ₁ Λ₂ p).2‖ ^ 2) := fun p ↦ by
    rw [norm_qqpwvdFun_eq_four_mul_norm_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2,
      mul_pow, smul_eq_mul]
    norm_num; rfl
  simp_rw [hpt]
  rw [integral_smul, integral_comp_wignerPhaseShift Λ₁ Λ₂
    (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f q.1 q.2‖ ^ 2),
    norm_sq_stqqpftFun Λ₁.wignerScale Λ₂.wignerScale hB₁' hB₂' hg.reflect hf,
    integral_norm_sq_quatReflect]
  have hB_prod : |Λ₁.wignerScale.B * Λ₂.wignerScale.B| = 4 * |Λ₁.B * Λ₂.B| := by
    rw [QPFTParams.wignerScale_B, QPFTParams.wignerScale_B]
    have h4 : (2 * Λ₁.B) * (2 * Λ₂.B) = 4 * (Λ₁.B * Λ₂.B) := by ring
    rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hB_prod, smul_eq_mul]
  ring

/-- Joint strong measurability of `(x, ξ) ↦ (𝒜^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ)` on `ℝ² × ℝ²`. -/
theorem stronglyMeasurable_qqpafFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpafFun Λ₁ Λ₂ f g p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpafFun Λ₁ Λ₂ f g p.1 p.2) =
    fun p ↦ phiI Λ₁ (-1 / 2) (p.1 0) (p.2 0) *
      stqqpftFun Λ₁ Λ₂ g f (ambiguityPhaseShiftEquiv Λ₁ Λ₂ p).1
        (ambiguityPhaseShiftEquiv Λ₁ Λ₂ p).2 *
      phiJ Λ₂ (-1 / 2) (p.1 1) (p.2 1) := by
    funext p; exact qqpafFun_eq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2
  rw [heq]
  have hS : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁ Λ₂ g f (ambiguityPhaseShiftEquiv Λ₁ Λ₂ p).1
        (ambiguityPhaseShiftEquiv Λ₁ Λ₂ p).2) :=
    (stronglyMeasurable_stqqpftFun Λ₁ Λ₂ hg.1 hf).comp_measurable
      (ambiguityPhaseShiftEquiv Λ₁ Λ₂).measurable
  have hphiI_cont : Continuous (fun p : ℝ × ℝ ↦ phiI Λ₁ (-1 / 2) p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ phiI Λ₁ (-1 / 2) p.1 p.2) =
        fun p ↦ ((2 * Real.pi : ℝ) : ℍ) *
          star (kernelI Λ₁ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₁.A / Λ₁.B)) *
          kernelI Λ₁ (0 + (-1 / 2) * p.1) p.2 := by
      funext p
      have h := kernelI_add_mul Λ₁ hB₁ 0 (-1 / 2) p.1 p.2
      rw [h]
      have hstar : ((2 * Real.pi : ℝ) : ℍ) *
          (star (kernelI Λ₁ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₁.A / Λ₁.B)) *
            kernelI Λ₁ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₁.A / Λ₁.B)) = 1 := by
        have hsq : ∀ z : ℍ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℍ) := fun z ↦ by
          change star z * z = ((√(Quaternion.normSq z) ^ 2 : ℝ) : ℍ)
          rw [Real.sq_sqrt Quaternion.normSq_nonneg]
          ext <;> simp [Quaternion.normSq_def] <;> ring
        rw [hsq, norm_kernelI, ← Quaternion.coe_mul]
        norm_cast
        have hpi : 0 < 2 * Real.pi := by positivity
        rw [one_div_pow, Real.sq_sqrt hpi.le, mul_one_div_cancel hpi.ne', Quaternion.coe_one]
      simp only [← mul_assoc]
      rw [mul_assoc (((2 * Real.pi : ℝ) : ℍ)), hstar, one_mul]
    rw [heq]
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        kernelI Λ₁ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₁.A / Λ₁.B)) :=
      (continuous_kernelI Λ₁).comp (continuous_const.prodMk (by fun_prop))
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ kernelI Λ₁ (0 + (-1 / 2) * p.1) p.2) :=
      (continuous_kernelI Λ₁).comp
        (((continuous_const (y := (0 : ℝ))).add
          (continuous_const.mul continuous_fst)).prodMk continuous_snd)
    exact (continuous_const.mul hc1.star).mul hc2
  have hphiJ_cont : Continuous (fun p : ℝ × ℝ ↦ phiJ Λ₂ (-1 / 2) p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ phiJ Λ₂ (-1 / 2) p.1 p.2) =
        fun p ↦ ((2 * Real.pi : ℝ) : ℍ) *
          star (kernelJ Λ₂ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₂.A / Λ₂.B)) *
          kernelJ Λ₂ (0 + (-1 / 2) * p.1) p.2 := by
      funext p
      have h := kernelJ_add_mul Λ₂ hB₂ 0 (-1 / 2) p.1 p.2
      rw [h]
      have hstar : ((2 * Real.pi : ℝ) : ℍ) *
          (star (kernelJ Λ₂ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₂.A / Λ₂.B)) *
            kernelJ Λ₂ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₂.A / Λ₂.B)) = 1 := by
        have hsq : ∀ z : ℍ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℍ) := fun z ↦ by
          change star z * z = ((√(Quaternion.normSq z) ^ 2 : ℝ) : ℍ)
          rw [Real.sq_sqrt Quaternion.normSq_nonneg]
          ext <;> simp [Quaternion.normSq_def] <;> ring
        rw [hsq, norm_kernelJ, ← Quaternion.coe_mul]
        norm_cast
        have hpi : 0 < 2 * Real.pi := by positivity
        rw [one_div_pow, Real.sq_sqrt hpi.le, mul_one_div_cancel hpi.ne', Quaternion.coe_one]
      simp only [← mul_assoc]
      rw [mul_assoc (((2 * Real.pi : ℝ) : ℍ)), hstar, one_mul]
    rw [heq]
    have hc1 : Continuous (fun p : ℝ × ℝ ↦
        kernelJ Λ₂ 0 (p.2 + 2 * (-1 / 2) * p.1 * Λ₂.A / Λ₂.B)) :=
      (continuous_kernelJ Λ₂).comp (continuous_const.prodMk (by fun_prop))
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ kernelJ Λ₂ (0 + (-1 / 2) * p.1) p.2) :=
      (continuous_kernelJ Λ₂).comp
        (((continuous_const (y := (0 : ℝ))).add
          (continuous_const.mul continuous_fst)).prodMk continuous_snd)
    exact (continuous_const.mul hc1.star).mul hc2
  have hphiI : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      phiI Λ₁ (-1 / 2) (p.1 0) (p.2 0)) :=
    (hphiI_cont.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd))).stronglyMeasurable
  have hphiJ : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      phiJ Λ₂ (-1 / 2) (p.1 1) (p.2 1)) :=
    (hphiJ_cont.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd))).stronglyMeasurable
  exact StronglyMeasurable.mul (StronglyMeasurable.mul hphiI hS) hphiJ

/-- Joint strong measurability of `(x, ξ) ↦ (𝒲^{Λ₁, Λ₂}_ℍ(f, g))(x, ξ)` on `ℝ² × ℝ²`. -/
theorem stronglyMeasurable_qqpwvdFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : IsQuatWindowFun g) (hf : MemLp f 2 volume) :
    StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpwvdFun Λ₁ Λ₂ f g p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      qqpwvdFun Λ₁ Λ₂ f g p.1 p.2) =
    fun p ↦ (4 : ℝ) • (psiI Λ₁ (p.1 0) (p.2 0) *
      stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f
        (wignerPhaseShiftEquiv Λ₁ Λ₂ p).1 (wignerPhaseShiftEquiv Λ₁ Λ₂ p).2 *
      psiJ Λ₂ (p.1 1) (p.2 1)) := by
    funext p; exact qqpwvdFun_eq_stqqpftFun Λ₁ Λ₂ hB₁ hB₂ hf hg.1 p.1 p.2
  rw [heq]
  have hS : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      stqqpftFun Λ₁.wignerScale Λ₂.wignerScale (quatReflect g) f
        (wignerPhaseShiftEquiv Λ₁ Λ₂ p).1 (wignerPhaseShiftEquiv Λ₁ Λ₂ p).2) :=
    (stronglyMeasurable_stqqpftFun Λ₁.wignerScale Λ₂.wignerScale hg.reflect.1 hf).comp_measurable
      (wignerPhaseShiftEquiv Λ₁ Λ₂).measurable
  have hpsiI : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      psiI Λ₁ (p.1 0) (p.2 0)) :=
    ((continuous_psiI Λ₁).comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd))).stronglyMeasurable
  have hpsiJ : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      psiJ Λ₂ (p.1 1) (p.2 1)) :=
    ((continuous_psiJ Λ₂).comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd))).stronglyMeasurable
  exact (StronglyMeasurable.mul (StronglyMeasurable.mul hpsiI hS) hpsiJ).const_smul (4 : ℝ)

end Papers.arxiv_2204_09017
