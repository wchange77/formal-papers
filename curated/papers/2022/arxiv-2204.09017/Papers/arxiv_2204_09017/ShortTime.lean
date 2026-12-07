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

public import Papers.arxiv_2204_09017.Parseval

/-!
# Short-Time Quaternion Quadratic Phase Fourier Transform: Definitions and Basic Properties

This module formalizes the definition, kernel translation shift identities, and basic operator
properties of the Short-Time Quaternion Quadratic Phase Fourier Transform (STQQPFT) from
Section 4.1 of Bivek Gupta and Amit K. Verma, *Short time quaternion quadratic phase Fourier
transform and its uncertainty principles* (`arXiv:2204.09017v1`).

## Main declarations

* `Papers.arxiv_2204_09017.IsQuatWindowFun`,
  `Papers.arxiv_2204_09017.IsNontrivialQuatWindowFun`,
  `Papers.arxiv_2204_09017.stqqpftFun`: quaternion window functions and the Short-Time
  Quaternion Quadratic Phase Fourier Transform (STQQPFT, Definition 4.1).
* `Papers.arxiv_2204_09017.phiI`, `Papers.arxiv_2204_09017.phiJ`,
  `Papers.arxiv_2204_09017.kernelI_add_mul`, `Papers.arxiv_2204_09017.kernelJ_add_mul`:
  kernel translation shift identities (Lemma 4.1, `\eqref{P5eqn29}`–`\eqref{P5eqn32}`).
* `Papers.arxiv_2204_09017.norm_stqqpftFun_le`,
  `Papers.arxiv_2204_09017.stqqpftFun_linear_left`,
  `Papers.arxiv_2204_09017.stqqpftFun_antilinear_right`,
  `Papers.arxiv_2204_09017.quatTranslate`,
  `Papers.arxiv_2204_09017.stqqpftFun_translate`,
  `Papers.arxiv_2204_09017.quatScale`,
  `Papers.arxiv_2204_09017.stqqpftFun_scale`: boundedness, `ℂ_i`-linearity,
  `ℂ_j`-anti-linearity, translation covariance, and scaling covariance (Theorem 4.2(i)–(v)).

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Section 4.1:
* Definition 4.1 (`\label{P5Defn4.1}`): `IsQuatWindowFun`, `stqqpftFun`.
* Lemma 4.1 (`\label{P5Lemma4.1}`, `\eqref{P5eqn29}`–`\eqref{P5eqn32}`): `phiI`, `phiJ`,
  `kernelI_add_mul`, `kernelJ_add_mul`.
* Theorem 4.2 (`\label{P5Theo4.2}`): `norm_stqqpftFun_le`, `stqqpftFun_linear_left`,
  `stqqpftFun_antilinear_right`, `stqqpftFun_translate`, `stqqpftFun_scale`.

See `README.md#formalization-notes` for statement-level discrepancies in Lemma 4.1 and
Theorem 4.2(iv).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Quaternion Window Functions and Short-Time QQPFT (Definition 4.1) -/

/-- A **quaternion window function (QWF)** is a function `g ∈ L²(ℝ², ℍ) ∩ L^∞(ℝ², ℍ)`
(Definition 4.1). -/
@[expose] def IsQuatWindowFun (g : EuclideanSpace ℝ (Fin 2) → ℍ) : Prop :=
  MemLp g 2 volume ∧ MemLp g ∞ volume

/-- A **nontrivial quaternion window function** is a QWF with strictly positive `L²` energy
`0 < ∫ t, ‖g t‖ ^ 2`. -/
@[expose] def IsNontrivialQuatWindowFun (g : EuclideanSpace ℝ (Fin 2) → ℍ) : Prop :=
  IsQuatWindowFun g ∧ 0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2

theorem IsQuatWindowFun.memLp_two {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsQuatWindowFun g) : MemLp g 2 volume := hg.1

theorem IsQuatWindowFun.memLp_top {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsQuatWindowFun g) : MemLp g ∞ volume := hg.2

theorem IsNontrivialQuatWindowFun.isQuatWindowFun {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) : IsQuatWindowFun g := hg.1

theorem IsNontrivialQuatWindowFun.integral_norm_sq_pos {g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : IsNontrivialQuatWindowFun g) : 0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2 := hg.2

/-- The **Short-Time Quaternion Quadratic Phase Fourier Transform (STQQPFT)** of `f` with respect
to the window `g` (Definition 4.1):
`∫ t, kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1)`. -/
def stqqpftFun (Λ₁ Λ₂ : QPFTParams) (g f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ t : EuclideanSpace ℝ (Fin 2),
    kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1)

theorem stqqpftFun_def (Λ₁ Λ₂ : QPFTParams) (g f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    stqqpftFun Λ₁ Λ₂ g f x ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1) :=
  (rfl)

/-- For fixed shift `x`, `ξ ↦ stqqpftFun Λ₁ Λ₂ g f x ξ` is the QQPFT of
`t ↦ f t * star (g (t - x))`. -/
theorem stqqpftFun_eq_qqpftFun (Λ₁ Λ₂ : QPFTParams) (g f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    stqqpftFun Λ₁ Λ₂ g f x ξ = qqpftFun Λ₁ Λ₂ (fun t ↦ f t * star (g (t - x))) ξ := by
  rw [stqqpftFun_def, qqpftFun_def]

private lemma coe_mul_comm_st (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma memLp_sub_right {E : Type*} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin 2) → E} {p : ℝ≥0∞} (hg : MemLp g p volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    MemLp (fun t ↦ g (t - x)) p volume :=
  hg.comp_measurePreserving (measurePreserving_sub_right volume x)

private lemma integrable_mul_star_sub {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t ↦ f t * star (g (t - x))) volume :=
  hf.integrable_mul (memLp_sub_right hg x).star

private lemma integrable_stqqpft_kernel (Λ₁ Λ₂ : QPFTParams)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1)) volume := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfg : Integrable (fun t ↦ f t * star (g (t - x))) volume :=
    integrable_mul_star_sub hf hg x
  have hcontI : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelI Λ₁ (t 0) (ξ 0) :=
    (continuous_kernelI Λ₁).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      continuous_const)
  have hcontJ : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelJ Λ₂ (t 1) (ξ 1) :=
    (continuous_kernelJ Λ₂).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).prodMk
      continuous_const)
  refine (hfg.norm.const_mul (1 / (2 * Real.pi))).mono'
    ((hcontI.aestronglyMeasurable.mul hfg.aestronglyMeasurable).mul
      hcontJ.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_kernelI, norm_kernelJ, mul_right_comm,
    one_div_mul_one_div, Real.mul_self_sqrt hpi.le]

/-! ### 2. Kernel Translation Shift Lemma (Lemma 4.1) -/

/-- Phase factor `ϕ^i_{Λ, r}(k, ξ)` in Lemma 4.1 (`\eqref{P5eqn30}`, with the linear frequency
coefficient `E` included). -/
def phiI (Λ : QPFTParams) (r k ξ : ℝ) : ℍ :=
  NormedSpace.exp (-(Λ.A * r ^ 2 * k ^ 2 + Λ.D * r * k + Λ.B * r * k * ξ -
    4 * r ^ 2 * Λ.A ^ 2 * Λ.C * k ^ 2 / Λ.B ^ 2 -
    4 * r * Λ.A * Λ.C * k * ξ / Λ.B -
    2 * r * Λ.A * Λ.E * k / Λ.B) • Quaternion.quatI)

/-- Phase factor `ϕ^j_{Λ, r}(k, ξ)` in Lemma 4.1 (`\eqref{P5eqn32}`, with the linear frequency
coefficient `E` included). -/
def phiJ (Λ : QPFTParams) (r k ξ : ℝ) : ℍ :=
  NormedSpace.exp (-(Λ.A * r ^ 2 * k ^ 2 + Λ.D * r * k + Λ.B * r * k * ξ -
    4 * r ^ 2 * Λ.A ^ 2 * Λ.C * k ^ 2 / Λ.B ^ 2 -
    4 * r * Λ.A * Λ.C * k * ξ / Λ.B -
    2 * r * Λ.A * Λ.E * k / Λ.B) • Quaternion.quatJ)

@[simp] theorem norm_phiI (Λ : QPFTParams) (r k ξ : ℝ) : ‖phiI Λ r k ξ‖ = 1 :=
  Quaternion.norm_exp_smul_quatI _

@[simp] theorem norm_phiJ (Λ : QPFTParams) (r k ξ : ℝ) : ‖phiJ Λ r k ξ‖ = 1 :=
  Quaternion.norm_exp_smul_quatJ _

/-- **Kernel translation shift identity along `i`** (Lemma 4.1, `\eqref{P5eqn29}`). -/
theorem kernelI_add_mul (Λ : QPFTParams) (hB : Λ.B ≠ 0) (t r k ξ : ℝ) :
    kernelI Λ (t + r * k) ξ =
      kernelI Λ t (ξ + 2 * r * k * Λ.A / Λ.B) * phiI Λ r k ξ := by
  rw [kernelI_def, kernelI_def, phiI, mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ),
    ← Quaternion.exp_smul_quatI_add]
  congr 2; congr 1
  field_simp [hB]; ring

/-- **Kernel translation shift identity along `j`** (Lemma 4.1, `\eqref{P5eqn31}`). -/
theorem kernelJ_add_mul (Λ : QPFTParams) (hB : Λ.B ≠ 0) (t r k ξ : ℝ) :
    kernelJ Λ (t + r * k) ξ =
      kernelJ Λ t (ξ + 2 * r * k * Λ.A / Λ.B) * phiJ Λ r k ξ := by
  rw [kernelJ_def, kernelJ_def, phiJ, mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ),
    ← Quaternion.exp_smul_quatJ_add]
  congr 2; congr 1
  field_simp [hB]; ring

/-! ### 3. Basic Properties of the STQQPFT (Theorem 4.2) -/

/-- **Theorem 4.2(i) (Boundedness)**:
`‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ≤ (1 / (2 * π)) * √(∫ t, ‖g t‖²) * √(∫ t, ‖f t‖²)`. -/
theorem norm_stqqpftFun_le (Λ₁ Λ₂ : QPFTParams)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖ ≤
      (1 / (2 * Real.pi)) *
        Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
        Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcs : ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ * ‖g (t - x)‖ ≤
      Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
        Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g (t - x)‖ ^ 2) := by
    have hf' : MemLp (fun t ↦ ‖f t‖) (ENNReal.ofReal 2) volume := by
      convert hf.norm; norm_num
    have hg' : MemLp (fun t ↦ ‖g (t - x)‖) (ENNReal.ofReal 2) volume := by
      convert (memLp_sub_right hg x).norm; norm_num
    have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg
      (⟨by norm_num, by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
      (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ norm_nonneg _) hf' hg'
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hmul
  have hg_shift : ∫ t : EuclideanSpace ℝ (Fin 2), ‖g (t - x)‖ ^ 2 =
      ∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2 :=
    integral_sub_right_eq_self (μ := volume) (fun t ↦ ‖g t‖ ^ 2) x
  calc ‖stqqpftFun Λ₁ Λ₂ g f x ξ‖
      ≤ ∫ t : EuclideanSpace ℝ (Fin 2),
          ‖kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : EuclideanSpace ℝ (Fin 2), (1 / (2 * Real.pi)) * (‖f t‖ * ‖g (t - x)‖) := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, Quaternion.norm_star, norm_kernelI, norm_kernelJ,
          mul_right_comm, one_div_mul_one_div, Real.mul_self_sqrt hpi.le]
    _ = (1 / (2 * Real.pi)) * ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ * ‖g (t - x)‖ :=
        integral_const_mul _ _
    _ ≤ (1 / (2 * Real.pi)) *
          (Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) *
            Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g (t - x)‖ ^ 2)) := by
        gcongr
    _ = (1 / (2 * Real.pi)) *
          Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2) *
          Real.sqrt (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2) := by
        rw [hg_shift]; ring

/-- **Theorem 4.2(ii) (Left-linearity over `ℂ_i = {a + b i : a, b ∈ ℝ}`)**:
for `p, q : ℍ` commuting with `quatI` and `f₁, f₂ ∈ L²(ℝ², ℍ)`,
`stqqpftFun Λ₁ Λ₂ g (fun t ↦ p * f₁ t + q * f₂ t) x ξ =`
`p * stqqpftFun Λ₁ Λ₂ g f₁ x ξ + q * stqqpftFun Λ₁ Λ₂ g f₂ x ξ`. -/
theorem stqqpftFun_linear_left (Λ₁ Λ₂ : QPFTParams)
    {g f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : MemLp g 2 volume) (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    {p q : ℍ} (hp : p * Quaternion.quatI = Quaternion.quatI * p)
    (hq : q * Quaternion.quatI = Quaternion.quatI * q)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    stqqpftFun Λ₁ Λ₂ g (fun t ↦ p * f₁ t + q * f₂ t) x ξ =
      p * stqqpftFun Λ₁ Λ₂ g f₁ x ξ + q * stqqpftFun Λ₁ Λ₂ g f₂ x ξ := by
  have hcomm_kerI (u : ℍ) (hu : u * Quaternion.quatI = Quaternion.quatI * u) (t₁ ξ₁ : ℝ) :
      kernelI Λ₁ t₁ ξ₁ * u = u * kernelI Λ₁ t₁ ξ₁ := by
    rw [kernelI_def, Quaternion.exp_smul_quatI, mul_add, add_mul, mul_add]
    congr 1
    · rw [mul_assoc, coe_mul_comm_st _ u, ← mul_assoc, coe_mul_comm_st _ u, mul_assoc]
    · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      rw [mul_assoc, ← hu, ← mul_assoc, coe_mul_comm_st _ u, mul_assoc]
  have hmul_left (u : ℍ) (hu : u * Quaternion.quatI = Quaternion.quatI * u)
      (f : EuclideanSpace ℝ (Fin 2) → ℍ) (hf : MemLp f 2 volume) :
      stqqpftFun Λ₁ Λ₂ g (fun t ↦ u * f t) x ξ = u * stqqpftFun Λ₁ Λ₂ g f x ξ := by
    let mulL : ℍ →L[ℝ] ℍ := (LinearMap.mulLeft ℝ u).mkContinuous ‖u‖ fun z ↦ norm_mul_le u z
    rw [stqqpftFun_def, stqqpftFun_def]
    change _ = mulL (∫ t : EuclideanSpace ℝ (Fin 2),
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1))
    rw [← mulL.integral_comp_comm (integrable_stqqpft_kernel Λ₁ Λ₂ hg hf x ξ)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change kernelI Λ₁ (t 0) (ξ 0) * (u * f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1) =
      u * (kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1))
    rw [mul_assoc u (f t), ← mul_assoc (kernelI Λ₁ (t 0) (ξ 0)),
      hcomm_kerI u hu (t 0) (ξ 0), mul_assoc u, mul_assoc u]
  have hsplit (t : EuclideanSpace ℝ (Fin 2)) :
      kernelI Λ₁ (t 0) (ξ 0) * ((p * f₁ t + q * f₂ t) * star (g (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) =
      kernelI Λ₁ (t 0) (ξ 0) * ((p * f₁ t) * star (g (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) +
      kernelI Λ₁ (t 0) (ξ 0) * ((q * f₂ t) * star (g (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) := by
    simp only [add_mul, mul_add]
  rw [stqqpftFun_def]
  simp_rw [hsplit]
  rw [integral_add (integrable_stqqpft_kernel Λ₁ Λ₂ hg (hf₁.const_mul p) x ξ)
      (integrable_stqqpft_kernel Λ₁ Λ₂ hg (hf₂.const_mul q) x ξ)]
  change stqqpftFun Λ₁ Λ₂ g (fun t ↦ p * f₁ t) x ξ + stqqpftFun Λ₁ Λ₂ g (fun t ↦ q * f₂ t) x ξ = _
  rw [hmul_left p hp f₁ hf₁, hmul_left q hq f₂ hf₂]

/-- **Theorem 4.2(iii) (Right anti-linearity over `ℂ_j = {a + b j : a, b ∈ ℝ}`)**:
for `r, s : ℍ` commuting with `quatJ` and `g₁, g₂ ∈ L²(ℝ², ℍ)`,
`stqqpftFun Λ₁ Λ₂ (fun t ↦ r * g₁ t + s * g₂ t) f x ξ =`
`stqqpftFun Λ₁ Λ₂ g₁ f x ξ * star r + stqqpftFun Λ₁ Λ₂ g₂ f x ξ * star s`. -/
theorem stqqpftFun_antilinear_right (Λ₁ Λ₂ : QPFTParams)
    {g₁ g₂ f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume) (hf : MemLp f 2 volume)
    {r s : ℍ} (hr : r * Quaternion.quatJ = Quaternion.quatJ * r)
    (hs : s * Quaternion.quatJ = Quaternion.quatJ * s)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    stqqpftFun Λ₁ Λ₂ (fun t ↦ r * g₁ t + s * g₂ t) f x ξ =
      stqqpftFun Λ₁ Λ₂ g₁ f x ξ * star r + stqqpftFun Λ₁ Λ₂ g₂ f x ξ * star s := by
  have hstar_comm (u : ℍ) (hu : u * Quaternion.quatJ = Quaternion.quatJ * u) :
      star u * Quaternion.quatJ = Quaternion.quatJ * star u := by
    have h1 := congr_arg star hu
    simp only [star_mul, Quaternion.star_quatJ, neg_mul, mul_neg, neg_inj] at h1
    exact h1.symm
  have hcomm_kerJ (u : ℍ) (hu : u * Quaternion.quatJ = Quaternion.quatJ * u) (t₂ ξ₂ : ℝ) :
      star u * kernelJ Λ₂ t₂ ξ₂ = kernelJ Λ₂ t₂ ξ₂ * star u := by
    rw [kernelJ_def, Quaternion.exp_smul_quatJ, mul_add, mul_add, add_mul]
    congr 1
    · rw [← mul_assoc, ← coe_mul_comm_st _ (star u), mul_assoc,
        ← coe_mul_comm_st _ (star u), ← mul_assoc]
    · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      rw [← mul_assoc, ← coe_mul_comm_st _ (star u), mul_assoc, hstar_comm u hu, ← mul_assoc]
  have hmul_right (u : ℍ) (hu : u * Quaternion.quatJ = Quaternion.quatJ * u)
      (g : EuclideanSpace ℝ (Fin 2) → ℍ) (hg : MemLp g 2 volume) :
      stqqpftFun Λ₁ Λ₂ (fun t ↦ u * g t) f x ξ = stqqpftFun Λ₁ Λ₂ g f x ξ * star u := by
    let mulR : ℍ →L[ℝ] ℍ := (LinearMap.mulRight ℝ (star u)).mkContinuous ‖star u‖ fun z ↦
      (norm_mul_le z (star u)).trans_eq (mul_comm _ _)
    rw [stqqpftFun_def, stqqpftFun_def]
    change _ = mulR (∫ t : EuclideanSpace ℝ (Fin 2),
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1))
    rw [← mulR.integral_comp_comm (integrable_stqqpft_kernel Λ₁ Λ₂ hg hf x ξ)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change kernelI Λ₁ (t 0) (ξ 0) * (f t * star (u * g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1) =
      (kernelI Λ₁ (t 0) (ξ 0) * (f t * star (g (t - x))) * kernelJ Λ₂ (t 1) (ξ 1)) * star u
    rw [star_mul, ← mul_assoc (f t), mul_assoc (kernelI Λ₁ (t 0) (ξ 0)),
      mul_assoc (f t * star (g (t - x))), hcomm_kerJ u hu (t 1) (ξ 1),
      ← mul_assoc (kernelI Λ₁ (t 0) (ξ 0)), ← mul_assoc]
  have hsplit (t : EuclideanSpace ℝ (Fin 2)) :
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (r * g₁ (t - x) + s * g₂ (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) =
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (r * g₁ (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) +
      kernelI Λ₁ (t 0) (ξ 0) * (f t * star (s * g₂ (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) := by
    simp only [star_add, mul_add, add_mul]
  rw [stqqpftFun_def]
  simp_rw [hsplit]
  rw [integral_add (integrable_stqqpft_kernel Λ₁ Λ₂ (hg₁.const_mul r) hf x ξ)
      (integrable_stqqpft_kernel Λ₁ Λ₂ (hg₂.const_mul s) hf x ξ)]
  change stqqpftFun Λ₁ Λ₂ (fun t ↦ r * g₁ t) f x ξ + stqqpftFun Λ₁ Λ₂ (fun t ↦ s * g₂ t) f x ξ = _
  rw [hmul_right r hr g₁ hg₁, hmul_right s hs g₂ hg₂]

/-- Spatial translation `(τ_k f)(t) = f(t - k)` on `EuclideanSpace ℝ (Fin 2)`. -/
def quatTranslate (k : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  f (t - k)

private lemma integral_const_mul_const_st {u v : ℍ} {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) :
    ∫ t : EuclideanSpace ℝ (Fin 2), u * f t * v =
      u * (∫ t : EuclideanSpace ℝ (Fin 2), f t) * v := by
  let L : ℍ →L[ℝ] ℍ := (LinearMap.mulLeft ℝ u).mkContinuous ‖u‖ fun z ↦ norm_mul_le u z
  let R : ℍ →L[ℝ] ℍ := (LinearMap.mulRight ℝ v).mkContinuous ‖v‖ fun z ↦
    (norm_mul_le z v).trans_eq (mul_comm _ _)
  change ∫ t, R (L (f t)) = R (L (∫ t, f t))
  rw [R.integral_comp_comm (L.integrable_comp hf), L.integral_comp_comm hf]

/-- **Theorem 4.2(iv) (Translation covariance)**:
`(S^{Λ₁, Λ₂}_{ℍ, g}(τ_k f))(x, ξ) =`
`ϕ^i_{Λ₁, 1}(k₀, ξ₀) * (S^{Λ₁, Λ₂}_{ℍ, g} f)(x - k, (ξ₀ + 2 A₁ k₀ / B₁, ξ₁ + 2 A₂ k₁ / B₂)) *`
`ϕ^j_{Λ₂, 1}(k₁, ξ₁)`. -/
theorem stqqpftFun_translate (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {g f : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume)
    (k x ξ : EuclideanSpace ℝ (Fin 2)) :
    stqqpftFun Λ₁ Λ₂ g (quatTranslate k f) x ξ =
      phiI Λ₁ 1 (k 0) (ξ 0) *
        stqqpftFun Λ₁ Λ₂ g f (x - k)
          (WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * k 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * k 1 / Λ₂.B]) *
        phiJ Λ₂ 1 (k 1) (ξ 1) := by
  let ξ' : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![ξ 0 + 2 * Λ₁.A * k 0 / Λ₁.B, ξ 1 + 2 * Λ₂.A * k 1 / Λ₂.B]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) * (quatTranslate k f t * star (g (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1)) k
  rw [stqqpftFun_def, ← hshift]
  have hcommI (q : ℍ) (t₀ ξ₀ : ℝ) :
      (kernelI Λ₁ t₀ (ξ₀ + 2 * 1 * k 0 * Λ₁.A / Λ₁.B) * phiI Λ₁ 1 (k 0) ξ₀) * q =
        phiI Λ₁ 1 (k 0) ξ₀ * (kernelI Λ₁ t₀ (ξ₀ + 2 * 1 * k 0 * Λ₁.A / Λ₁.B) * q) := by
    rw [← mul_assoc]
    congr 1
    rw [kernelI_def, phiI, mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ),
      ← Quaternion.exp_smul_quatI_add, ← mul_assoc, ← coe_mul_comm_st,
      mul_assoc ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ),
      ← Quaternion.exp_smul_quatI_add]
    congr 2; congr 1; ring
  have hcommJ (q : ℍ) (t₁ ξ₁ : ℝ) :
      q * (kernelJ Λ₂ t₁ (ξ₁ + 2 * 1 * k 1 * Λ₂.A / Λ₂.B) * phiJ Λ₂ 1 (k 1) ξ₁) =
        (q * kernelJ Λ₂ t₁ (ξ₁ + 2 * 1 * k 1 * Λ₂.A / Λ₂.B)) * phiJ Λ₂ 1 (k 1) ξ₁ := by
    simp only [mul_assoc]
  have hpt : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ ((t + k) 0) (ξ 0) * (quatTranslate k f (t + k) * star (g (t + k - x))) *
        kernelJ Λ₂ ((t + k) 1) (ξ 1)) =
      fun t : EuclideanSpace ℝ (Fin 2) ↦
        phiI Λ₁ 1 (k 0) (ξ 0) *
          (kernelI Λ₁ (t 0) (ξ' 0) * (f t * star (g (t - (x - k)))) * kernelJ Λ₂ (t 1) (ξ' 1)) *
          phiJ Λ₂ 1 (k 1) (ξ 1) := by
    funext t
    have h0 : (t + k) 0 = t 0 + 1 * k 0 := by simp [one_mul]
    have h1 : (t + k) 1 = t 1 + 1 * k 1 := by simp [one_mul]
    have hξ0 : ξ' 0 = ξ 0 + 2 * 1 * k 0 * Λ₁.A / Λ₁.B := by
      dsimp only [ξ']; simp [Matrix.cons_val_zero]; ring
    have hξ1 : ξ' 1 = ξ 1 + 2 * 1 * k 1 * Λ₂.A / Λ₂.B := by
      dsimp only [ξ']; simp [Matrix.cons_val_one]; ring
    have hsub1 : quatTranslate k f (t + k) = f t := by simp [quatTranslate]
    have hsub2 : t + k - x = t - (x - k) := by abel
    rw [h0, h1, hsub1, hsub2, kernelI_add_mul Λ₁ hB₁, kernelJ_add_mul Λ₂ hB₂,
      hcommI, hcommJ, hξ0, hξ1]
    simp only [mul_assoc]
  rw [hpt, stqqpftFun_def,
    integral_const_mul_const_st (integrable_stqqpft_kernel Λ₁ Λ₂ hg hf (x - k) ξ')]

/-- `L²`-normalized dilation `(f_λ)(t) = (1 / λ) • f((1 / λ) • t)` (`λ ≠ 0`). -/
def quatScale (lam : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  (1 / lam : ℝ) • f ((1 / lam : ℝ) • t)

/-- **Theorem 4.2(v) (Scaling covariance)**:
for `lam ≠ 0`,
`(S^{Λ₁, Λ₂}_{ℍ, g_λ} f_λ)(x, ξ) = (S^{Λ₁.scale lam, Λ₂.scale lam}_{ℍ, g} f)((1 / lam) • x, ξ)`. -/
theorem stqqpftFun_scale (Λ₁ Λ₂ : QPFTParams) {lam : ℝ} (hlam : lam ≠ 0)
    (g f : EuclideanSpace ℝ (Fin 2) → ℍ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    stqqpftFun Λ₁ Λ₂ (quatScale lam g) (quatScale lam f) x ξ =
      stqqpftFun (Λ₁.scale lam) (Λ₂.scale lam) g f ((1 / lam : ℝ) • x) ξ := by
  have hsc := integral_comp_coordScale hlam hlam
    (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) * (quatScale lam f t * star (quatScale lam g (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1))
  have habs : |(lam * lam)⁻¹| = (1 / lam) ^ 2 := by
    have heq : (lam * lam)⁻¹ = (1 / lam) ^ 2 := by field_simp [hlam]
    rw [heq, abs_of_nonneg (sq_nonneg _)]
  have hsc_eq : ∫ t : EuclideanSpace ℝ (Fin 2),
      kernelI Λ₁ (t 0) (ξ 0) * (quatScale lam f t * star (quatScale lam g (t - x))) *
        kernelJ Λ₂ (t 1) (ξ 1) =
      (lam ^ 2 : ℝ) • ∫ t : EuclideanSpace ℝ (Fin 2),
        kernelI Λ₁ ((coordScale lam lam t) 0) (ξ 0) *
          (quatScale lam f (coordScale lam lam t) *
            star (quatScale lam g (coordScale lam lam t - x))) *
          kernelJ Λ₂ ((coordScale lam lam t) 1) (ξ 1) := by
    rw [hsc, habs, smul_smul]
    have hone : lam ^ 2 * (1 / lam) ^ 2 = 1 := by field_simp [hlam]
    rw [hone, one_smul]
  rw [stqqpftFun_def, stqqpftFun_def, hsc_eq, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hc0 : coordScale lam lam t 0 = lam * t 0 := coordScale_apply_zero lam lam t
  have hc1 : coordScale lam lam t 1 = lam * t 1 := coordScale_apply_one lam lam t
  have hinv_c : (1 / lam : ℝ) • coordScale lam lam t = t := by
    ext i; fin_cases i
    · change (1 / lam) * coordScale lam lam t 0 = t 0
      rw [coordScale_apply_zero, one_div, inv_mul_cancel_left₀ hlam]
    · change (1 / lam) * coordScale lam lam t 1 = t 1
      rw [coordScale_apply_one, one_div, inv_mul_cancel_left₀ hlam]
  have hinv_sub : (1 / lam : ℝ) • (coordScale lam lam t - x) = t - (1 / lam : ℝ) • x := by
    rw [smul_sub, hinv_c]
  dsimp only [Function.comp_apply, quatScale]
  rw [hc0, hc1, hinv_c, hinv_sub, kernelI_scale, kernelJ_scale]
  rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
    star_mul, Quaternion.star_coe]
  have hcancel : ((lam ^ 2 : ℝ) : ℍ) * (((1 / lam : ℝ) : ℍ) * ((1 / lam : ℝ) : ℍ)) = 1 := by
    rw [← Quaternion.coe_mul, ← Quaternion.coe_mul]
    have hreal : lam ^ 2 * ((1 / lam) * (1 / lam)) = 1 := by field_simp [hlam]
    rw [hreal, Quaternion.coe_one]
  set kI := kernelI (Λ₁.scale lam) (t 0) (ξ 0)
  set kJ := kernelJ (Λ₂.scale lam) (t 1) (ξ 1)
  set c : ℍ := ((1 / lam : ℝ) : ℍ)
  set X : ℍ := kI * (f t * star (g (t - (1 / lam : ℝ) • x))) * kJ
  have hc : ∀ q : ℍ, c * q = q * c := fun q ↦ coe_mul_comm_st (1 / lam) q
  calc ((lam ^ 2 : ℝ) : ℍ) * (kI * ((c * f t) * (star (g (t - (1 / lam : ℝ) • x)) * c)) * kJ)
      = ((lam ^ 2 : ℝ) : ℍ) * (c * X * c) := by
        congr 1
        dsimp only [X]
        rw [mul_assoc c (f t), ← mul_assoc kI c, ← hc kI, mul_assoc c kI, ← mul_assoc (f t),
          ← mul_assoc kI, mul_assoc c, mul_assoc (kI * _), hc kJ, ← mul_assoc (kI * _),
          ← mul_assoc c]
    _ = (((lam ^ 2 : ℝ) : ℍ) * (c * c)) * X := by
        rw [mul_assoc c X c, ← hc X, ← mul_assoc c c X, ← mul_assoc]
    _ = X := by rw [hcancel, one_mul]

end Papers.arxiv_2204_09017
