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

public import PaperLib.Analysis.Fourier.QuaternionFourier

/-!
# Quaternion Quadratic Phase Fourier Transform: Definitions and Relation to QFT

This module formalizes the quaternion inner product preliminaries, quadratic phase parameter
quintuples, two-sided quadratic phase kernels, the integral Quaternion Quadratic Phase Fourier
Transform (QQPFT), its inverse integral operator, and its chirp-modulated factorization via the
two-sided Quaternionic Fourier Transform (QFT) from Bivek Gupta and Amit K. Verma,
*Short time quaternion quadratic phase Fourier transform and its uncertainty principles*
(`arXiv:2204.09017v1`).

## Main declarations

* `Papers.arxiv_2204_09017.re_mul_comm`, `Papers.arxiv_2204_09017.re_mul_mul_cycle`:
  commutativity and cyclic invariance of the quaternion scalar part.
* `Papers.arxiv_2204_09017.quatInner`, `Papers.arxiv_2204_09017.realQuatInner`,
  `Papers.arxiv_2204_09017.quatInnerProd`, `Papers.arxiv_2204_09017.realQuatInnerProd`:
  quaternionic and real scalar `L²` inner products on `ℝ²` and `ℝ² × ℝ²`.
* `Papers.arxiv_2204_09017.QPFTParams`, `Papers.arxiv_2204_09017.QPFTParams.scale`,
  `Papers.arxiv_2204_09017.QPFTParams.wignerScale`,
  `Papers.arxiv_2204_09017.standardQPFTParams`, `Papers.arxiv_2204_09017.sampleQPFTParams`:
  quadratic phase parameter quintuples and scaling transformations.
* `Papers.arxiv_2204_09017.kernelI`, `Papers.arxiv_2204_09017.kernelJ`,
  `Papers.arxiv_2204_09017.qqpftFun`, `Papers.arxiv_2204_09017.qqpftInvFun`:
  two-sided quadratic phase kernels, integral QQPFT, and inverse QQPFT.
* `Papers.arxiv_2204_09017.chirpMod`, `Papers.arxiv_2204_09017.unnormQFT`,
  `Papers.arxiv_2204_09017.unnormQFT_eq_twoSidedQFT`,
  `Papers.arxiv_2204_09017.qqpftFun_eq_chirp_unnormQFT`,
  `Papers.arxiv_2204_09017.norm_qqpftFun_eq_norm_twoSidedQFT`,
  `Papers.arxiv_2204_09017.continuous_qqpftFun`:
  factorization of QQPFT via chirp modulation and the two-sided QFT.

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Sections 2 and 3.1:
* `\eqref{P5eqn3}`: `re_mul_comm`, `re_mul_mul_cycle`.
* `\eqref{P5eqn8}`, `\eqref{P5eqn9}`: `quatInner`, `realQuatInner`, `quatInnerProd`,
  `realQuatInnerProd`, `realQuatInner_eq_half_add`, `realQuatInner_eq_integral_re`,
  `realQuatInner_self_eq_integral_norm_sq`.
* Definition 3.1 (`\label{P5Defn3.1}`, `\eqref{P5eqn11}`–`\eqref{P5eqn14}`): `QPFTParams`,
  `kernelI`, `kernelJ`, `qqpftFun`, `qqpftInvFun`.
* Section 3.1 (`\eqref{P5eqn15}`–`\eqref{P5eqn17}`): `chirpMod`, `unnormQFT`,
  `unnormQFT_eq_twoSidedQFT`, `qqpftFun_eq_chirp_unnormQFT`, `norm_qqpftFun_eq_norm_twoSidedQFT`.

Minor typographical slips in `arXiv:2204.09017v1` Sections 2–3.1 are accounted for in the
formalized definitions (`i^2 = j^2 = k^2 = -1` in Section 2; `\mathcal{K}^j_{\wedge_2}` in
`\eqref{P5eqn13}`–`\eqref{P5eqn14}`; and `\xi_1^2, \xi_2^2` in `\eqref{P5eqn16}`).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Quaternion algebra and inner product preliminaries -/

/-- Commutativity of the real scalar part of a product of two quaternions. -/
theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by simp; ring

/-- Cyclic symmetry of the real scalar part of a triple product of quaternions. -/
theorem re_mul_mul_cycle (p q r : ℍ) :
    (p * q * r).re = (q * r * p).re ∧ (q * r * p).re = (r * p * q).re :=
  ⟨by simp; ring, by simp; ring⟩

private lemma coe_mul_comm (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma div_two_eq_half_smul (q : ℍ) : q / 2 = (1 / 2 : ℝ) • q := by
  have h2 : (2 : ℍ) = ((2 : ℝ) : ℍ) := by
    rw [← one_add_one_eq_two, ← Quaternion.coe_one, ← Quaternion.coe_add]; norm_num
  have hinv : (2 : ℍ)⁻¹ = ((1 / 2 : ℝ) : ℍ) :=
    inv_eq_of_mul_eq_one_right (by rw [h2, ← Quaternion.coe_mul]; norm_num)
  rw [div_eq_mul_inv, hinv, ← coe_mul_comm, Quaternion.coe_mul_eq_smul]

private noncomputable def quatReCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun q : ℍ ↦ q.re, map_add' := fun p q ↦ by simp, map_smul' := fun r q ↦ by simp }
    1 fun q ↦ by
      rw [one_mul, Real.norm_eq_abs, abs_le]
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg q)
      have hnq : Quaternion.normSq q = ‖q‖ ^ 2 := by
        rw [Quaternion.normSq_eq_norm_mul_self, sq]
      have hdef := Quaternion.normSq_def' q
      change q.re ^ 2 ≤ ‖q‖ ^ 2
      nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

private noncomputable def quatStarCLE : ℍ ≃L[ℝ] ℍ where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' r q := by
    rw [RingHom.id_apply, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, star_mul,
      Quaternion.star_coe, coe_mul_comm]
  left_inv := star_star
  right_inv := star_star
  continuous_toFun := continuous_star
  continuous_invFun := continuous_star

private lemma star_integral_quat {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℍ) :
    star (∫ x, f x ∂μ) = ∫ x, star (f x) ∂μ :=
  (quatStarCLE.integral_comp_comm f).symm

private lemma half_add_star_eq_coe_re (q : ℍ) :
    (1 / 2 : ℝ) • (q + star q) = ((q.re : ℝ) : ℍ) := by ext <;> simp; ring

private lemma four_mul_re_mul_star (p q : ℍ) :
    4 * (p * star q).re = ‖p + q‖ ^ 2 - ‖p - q‖ ^ 2 := by
  have h1 : ‖p + q‖ ^ 2 =
      (p + q).re ^ 2 + (p + q).imI ^ 2 + (p + q).imJ ^ 2 + (p + q).imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 : ‖p - q‖ ^ 2 =
      (p - q).re ^ 2 + (p - q).imI ^ 2 + (p - q).imJ ^ 2 + (p - q).imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [h1, h2]; simp; ring

private lemma integral_norm_sq_eq_lp_norm_sq {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) : ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity)
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
    congr 2; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [h1, integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num

private noncomputable def mulLeftRightLI (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := u * q * v
  invFun q := star u * q * star v
  map_add' p q := by simp [mul_add, add_mul]
  map_smul' r q := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
  left_inv q := by
    have hu' : star u * u = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu, mul_one,
        Quaternion.coe_one]
    have hv' : v * star v = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv, mul_one,
        Quaternion.coe_one]
    calc star u * (u * q * v) * star v = (star u * u) * q * (v * star v) := by
          simp only [mul_assoc]
      _ = q := by rw [hu', hv', one_mul, mul_one]
  right_inv q := by
    have hu' : u * star u = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu, mul_one,
        Quaternion.coe_one]
    have hv' : star v * v = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hv, mul_one,
        Quaternion.coe_one]
    calc u * (star u * q * star v) * v = (u * star u) * q * (star v * v) := by
          simp only [mul_assoc]
      _ = q := by rw [hu', hv', one_mul, mul_one]
  norm_map' q := by
    change ‖u * q * v‖ = ‖q‖
    rw [norm_mul, norm_mul, hu, hv, one_mul, mul_one]

private lemma integral_mul_left_right {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (f : α → ℍ) :
    ∫ x, u * f x * v ∂μ = u * (∫ x, f x ∂μ) * v :=
  (mulLeftRightLI u v hu hv).toLinearIsometry.integral_comp_comm f

private lemma exp_smul_quatI_mul_star (θ : ℝ) :
    NormedSpace.exp (θ • Quaternion.quatI) * star (NormedSpace.exp (θ • Quaternion.quatI)) = 1 := by
  rw [← Quaternion.exp_smul_quatI_neg, ← Quaternion.exp_smul_quatI_add, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma star_mul_exp_smul_quatI (θ : ℝ) :
    star (NormedSpace.exp (θ • Quaternion.quatI)) * NormedSpace.exp (θ • Quaternion.quatI) = 1 := by
  rw [← Quaternion.exp_smul_quatI_neg, ← Quaternion.exp_smul_quatI_add, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma exp_smul_quatJ_mul_star (θ : ℝ) :
    NormedSpace.exp (θ • Quaternion.quatJ) * star (NormedSpace.exp (θ • Quaternion.quatJ)) = 1 := by
  rw [← Quaternion.exp_smul_quatJ_neg, ← Quaternion.exp_smul_quatJ_add, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma star_mul_exp_smul_quatJ (θ : ℝ) :
    star (NormedSpace.exp (θ • Quaternion.quatJ)) * NormedSpace.exp (θ • Quaternion.quatJ) = 1 := by
  rw [← Quaternion.exp_smul_quatJ_neg, ← Quaternion.exp_smul_quatJ_add, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma exp_I_neg_mul (θ : ℝ) (q : ℍ) :
    NormedSpace.exp (θ • Quaternion.quatI) *
      (NormedSpace.exp ((-θ) • Quaternion.quatI) * q) = q := by
  rw [← mul_assoc, ← Quaternion.exp_smul_quatI_add, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, one_mul]

private lemma mul_exp_J_neg (θ : ℝ) (q : ℍ) :
    (q * NormedSpace.exp ((-θ) • Quaternion.quatJ)) *
      NormedSpace.exp (θ • Quaternion.quatJ) = q := by
  rw [mul_assoc, ← Quaternion.exp_smul_quatJ_add, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, mul_one]

private lemma continuous_exp_smul_quatI :
    Continuous fun θ : ℝ ↦ NormedSpace.exp (θ • Quaternion.quatI) := by
  rw [funext Quaternion.exp_smul_quatI]
  exact (Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)

private lemma continuous_exp_smul_quatJ :
    Continuous fun θ : ℝ ↦ NormedSpace.exp (θ • Quaternion.quatJ) := by
  rw [funext Quaternion.exp_smul_quatJ]
  exact (Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)

private lemma continuous_quadPhase (A B C D E : ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      -(A * p.1 ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 + D * p.1 + E * p.2) :=
  (((((continuous_const.mul (continuous_fst.pow 2)).add
    ((continuous_const.mul continuous_fst).mul continuous_snd)).add
    (continuous_const.mul (continuous_snd.pow 2))).add
    (continuous_const.mul continuous_fst)).add
    (continuous_const.mul continuous_snd)).neg

private lemma continuous_coordQuad (A D : ℝ) (i : Fin 2) :
    Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ -(A * (t i) ^ 2 + D * (t i)) := by
  have hi : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ t i :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  exact ((continuous_const.mul (hi.pow 2)).add (continuous_const.mul hi)).neg

private lemma quatL2Inner_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ g₁ g₂ : α → ℍ} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) :
    Quaternion.quatL2Inner μ f₁ g₁ = Quaternion.quatL2Inner μ f₂ g₂ := by
  rw [Quaternion.quatL2Inner_def, Quaternion.quatL2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

private lemma star_quatL2Inner {α : Type*} [MeasurableSpace α] (μ : Measure α) (f g : α → ℍ) :
    star (Quaternion.quatL2Inner μ f g) = Quaternion.quatL2Inner μ g f := by
  rw [Quaternion.quatL2Inner_def, Quaternion.quatL2Inner_def, star_integral_quat]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [star_mul, star_star]

private lemma re_quatL2Inner_eq_integral_re {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℍ} (hfg : Integrable (fun x ↦ f x * star (g x)) μ) :
    (Quaternion.quatL2Inner μ f g).re = ∫ x, (f x * star (g x)).re ∂μ := by
  rw [Quaternion.quatL2Inner_def]
  exact (quatReCLM.integral_comp_comm hfg).symm

/-- The quaternion-valued `L²` inner product `(f, g) = ∫ x, f x * star (g x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quatInner (f g : EuclideanSpace ℝ (Fin 2) → ℍ) : ℍ := Quaternion.quatL2Inner volume f g

theorem quatInner_def (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    quatInner f g = Quaternion.quatL2Inner volume f g := (rfl)

/-- Unfolding `quatInner` directly as a Bochner integral. -/
theorem quatInner_eq_integral (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    quatInner f g = ∫ x : EuclideanSpace ℝ (Fin 2), f x * star (g x) :=
  Quaternion.quatL2Inner_def volume f g

/-- Almost-everywhere equal functions have the same `quatInner`. -/
theorem quatInner_congr_ae {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) : quatInner f₁ g₁ = quatInner f₂ g₂ :=
  quatL2Inner_congr_ae hf hg

/-- Conjugate symmetry of `quatInner`: `star (quatInner f g) = quatInner g f`. -/
theorem star_quatInner (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    star (quatInner f g) = quatInner g f :=
  star_quatL2Inner volume f g

/-- The symmetric real scalar `L²` inner product `⟨f, g⟩ = (quatInner f g).re` on
`EuclideanSpace ℝ (Fin 2)`. -/
def realQuatInner (f g : EuclideanSpace ℝ (Fin 2) → ℍ) : ℝ := (quatInner f g).re

theorem realQuatInner_def (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInner f g = (quatInner f g).re := (rfl)

/-- Almost-everywhere equal functions have the same `realQuatInner`. -/
theorem realQuatInner_congr_ae {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    realQuatInner f₁ g₁ = realQuatInner f₂ g₂ := by
  rw [realQuatInner_def, realQuatInner_def, quatInner_congr_ae hf hg]

/-- Symmetry of `realQuatInner`. -/
theorem realQuatInner_symm (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInner f g = realQuatInner g f := by
  rw [realQuatInner_def, realQuatInner_def, ← star_quatInner f g]; simp

/-- Expression of `realQuatInner f g` as the real part of
`(1 / 2) • (quatInner f g + quatInner g f)`. -/
theorem realQuatInner_eq_half_add (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInner f g = ((1 / 2 : ℝ) • (quatInner f g + quatInner g f)).re := by
  rw [← star_quatInner f g, half_add_star_eq_coe_re, Quaternion.re_coe, realQuatInner_def]

/-- Half the sum `quatInner f g + quatInner g f` equals the real scalar `realQuatInner f g`
embedded in `ℍ`. -/
theorem half_add_quatInner_eq_coe_realQuatInner (f g : EuclideanSpace ℝ (Fin 2) → ℍ) :
    (quatInner f g + quatInner g f) / 2 = ((realQuatInner f g : ℝ) : ℍ) := by
  rw [div_two_eq_half_smul, ← star_quatInner f g, half_add_star_eq_coe_re, realQuatInner_def]

/-- Integral representation `realQuatInner f g = ∫ x, (f x * star (g x)).re` when `f * star g`
is integrable. -/
theorem realQuatInner_eq_integral_re_of_integrable {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hfg : Integrable (fun x ↦ f x * star (g x)) volume) :
    realQuatInner f g = ∫ x : EuclideanSpace ℝ (Fin 2), (f x * star (g x)).re :=
  re_quatL2Inner_eq_integral_re hfg

/-- Integral representation `realQuatInner f g = ∫ x, (f x * star (g x)).re` for `L²` functions. -/
theorem realQuatInner_eq_integral_re {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    realQuatInner f g = ∫ x : EuclideanSpace ℝ (Fin 2), (f x * star (g x)).re :=
  re_quatL2Inner_eq_integral_re (hf.integrable_mul hg.star)

/-- Diagonal identity `realQuatInner f f = ∫ x, ‖f x‖ ^ 2`. -/
theorem realQuatInner_self_eq_integral_norm_sq (f : EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInner f f = ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 :=
  Quaternion.quatL2Inner_self_re volume f

/-- Nonnegativity of `realQuatInner f f`. -/
theorem realQuatInner_self_nonneg (f : EuclideanSpace ℝ (Fin 2) → ℍ) : 0 ≤ realQuatInner f f := by
  rw [realQuatInner_self_eq_integral_norm_sq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Polarization identity for `realQuatInner` on `Lp ℍ 2 volume`. -/
theorem four_mul_realQuatInner_lp (f g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    4 * realQuatInner f g = ‖f + g‖ ^ 2 - ‖f - g‖ ^ 2 := by
  rw [realQuatInner_eq_integral_re (Lp.memLp f) (Lp.memLp g), ← integral_const_mul,
    ← integral_norm_sq_eq_lp_norm_sq (f + g), ← integral_norm_sq_eq_lp_norm_sq (f - g),
    ← integral_sub ((Lp.memLp (f + g)).integrable_norm_pow two_ne_zero)
      ((Lp.memLp (f - g)).integrable_norm_pow two_ne_zero)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
  rw [hadd, hsub, Pi.add_apply, Pi.sub_apply]
  exact four_mul_re_mul_star (f x) (g x)

/-- The quaternion-valued `L²` inner product `(F, G) = ∫ p, F p * star (G p)` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
def quatInnerProd (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) : ℍ :=
  Quaternion.quatL2Inner volume F G

theorem quatInnerProd_def (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    quatInnerProd F G = Quaternion.quatL2Inner volume F G := (rfl)

/-- Unfolding `quatInnerProd` directly as a Bochner integral. -/
theorem quatInnerProd_eq_integral (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    quatInnerProd F G =
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), F p * star (G p) :=
  Quaternion.quatL2Inner_def volume F G

/-- Almost-everywhere equal functions have the same `quatInnerProd`. -/
theorem quatInnerProd_congr_ae
    {F₁ F₂ G₁ G₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ}
    (hF : F₁ =ᵐ[volume] F₂) (hG : G₁ =ᵐ[volume] G₂) : quatInnerProd F₁ G₁ = quatInnerProd F₂ G₂ :=
  quatL2Inner_congr_ae hF hG

/-- Conjugate symmetry of `quatInnerProd`: `star (quatInnerProd F G) = quatInnerProd G F`. -/
theorem star_quatInnerProd (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    star (quatInnerProd F G) = quatInnerProd G F :=
  star_quatL2Inner volume F G

/-- The symmetric real scalar `L²` inner product `⟨F, G⟩ = (quatInnerProd F G).re` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
def realQuatInnerProd (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) : ℝ :=
  (quatInnerProd F G).re

theorem realQuatInnerProd_def (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInnerProd F G = (quatInnerProd F G).re := (rfl)

/-- Almost-everywhere equal functions have the same `realQuatInnerProd`. -/
theorem realQuatInnerProd_congr_ae
    {F₁ F₂ G₁ G₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ}
    (hF : F₁ =ᵐ[volume] F₂) (hG : G₁ =ᵐ[volume] G₂) :
    realQuatInnerProd F₁ G₁ = realQuatInnerProd F₂ G₂ := by
  rw [realQuatInnerProd_def, realQuatInnerProd_def, quatInnerProd_congr_ae hF hG]

/-- Symmetry of `realQuatInnerProd`. -/
theorem realQuatInnerProd_symm (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInnerProd F G = realQuatInnerProd G F := by
  rw [realQuatInnerProd_def, realQuatInnerProd_def, ← star_quatInnerProd F G]; simp

/-- Expression of `realQuatInnerProd F G` via
`(1 / 2) • (quatInnerProd F G + quatInnerProd G F)`. -/
theorem realQuatInnerProd_eq_half_add
    (F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInnerProd F G = ((1 / 2 : ℝ) • (quatInnerProd F G + quatInnerProd G F)).re := by
  rw [← star_quatInnerProd F G, half_add_star_eq_coe_re, Quaternion.re_coe, realQuatInnerProd_def]

/-- Integral representation `realQuatInnerProd F G = ∫ p, (F p * star (G p)).re` when
`F * star G` is integrable. -/
theorem realQuatInnerProd_eq_integral_re_of_integrable
    {F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ}
    (hFG : Integrable (fun p ↦ F p * star (G p)) volume) :
    realQuatInnerProd F G =
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), (F p * star (G p)).re :=
  re_quatL2Inner_eq_integral_re hFG

/-- Integral representation `realQuatInnerProd F G = ∫ p, (F p * star (G p)).re` for `L²`
functions on the product space. -/
theorem realQuatInnerProd_eq_integral_re
    {F G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    realQuatInnerProd F G =
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), (F p * star (G p)).re :=
  re_quatL2Inner_eq_integral_re (hF.integrable_mul hG.star)

/-- Diagonal identity `realQuatInnerProd F F = ∫ p, ‖F p‖ ^ 2`. -/
theorem realQuatInnerProd_self_eq_integral_norm_sq
    (F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℍ) :
    realQuatInnerProd F F =
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), ‖F p‖ ^ 2 :=
  Quaternion.quatL2Inner_self_re volume F

/-- Polarization identity for `realQuatInnerProd` on `Lp ℍ 2 volume` on the product space. -/
theorem four_mul_realQuatInnerProd_lp
    (F G : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) :
    4 * realQuatInnerProd F G = ‖F + G‖ ^ 2 - ‖F - G‖ ^ 2 := by
  have hint (H : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) :
      ∫ p, ‖H p‖ ^ 2 = ‖H‖ ^ 2 := by
    have h1 : ‖H‖ = (∫ p, ‖H p‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable H)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ by positivity)
        ((Lp.aestronglyMeasurable H).norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
      congr 2; refine lintegral_congr fun p ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    rw [h1, integral_congr_ae (Eventually.of_forall fun p ↦ Real.rpow_two ‖H p‖),
      ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num
  rw [realQuatInnerProd_eq_integral_re (Lp.memLp F) (Lp.memLp G), ← integral_const_mul,
    ← hint (F + G), ← hint (F - G),
    ← integral_sub ((Lp.memLp (F + G)).integrable_norm_pow two_ne_zero)
      ((Lp.memLp (F - G)).integrable_norm_pow two_ne_zero)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add F G, Lp.coeFn_sub F G] with p hadd hsub
  rw [hadd, hsub, Pi.add_apply, Pi.sub_apply]
  exact four_mul_re_mul_star (F p) (G p)

/-! ### 2. Quadratic phase parameters, kernels, QQPFT, and inverse QQPFT -/

/-- A quintuple `Λ = (A, B, C, D, E)` of real quadratic phase parameters. -/
@[ext]
structure QPFTParams where
  /-- Quadratic time-chirp coefficient `A`. -/
  A : ℝ
  /-- Bilinear time-frequency coupling coefficient `B`. -/
  B : ℝ
  /-- Quadratic frequency-chirp coefficient `C`. -/
  C : ℝ
  /-- Linear time-modulation coefficient `D`. -/
  D : ℝ
  /-- Linear frequency-modulation coefficient `E`. -/
  E : ℝ

namespace QPFTParams

/-- Dilation rescaling `Λ ↦ (r² A, r B, C, r D, E)` of quadratic phase parameters. -/
def scale (Λ : QPFTParams) (r : ℝ) : QPFTParams := ⟨r ^ 2 * Λ.A, r * Λ.B, Λ.C, r * Λ.D, Λ.E⟩

theorem scale_def (Λ : QPFTParams) (r : ℝ) :
    Λ.scale r = ⟨r ^ 2 * Λ.A, r * Λ.B, Λ.C, r * Λ.D, Λ.E⟩ := (rfl)

@[simp] theorem scale_A (Λ : QPFTParams) (r : ℝ) : (Λ.scale r).A = r ^ 2 * Λ.A := (rfl)
@[simp] theorem scale_B (Λ : QPFTParams) (r : ℝ) : (Λ.scale r).B = r * Λ.B := (rfl)
@[simp] theorem scale_C (Λ : QPFTParams) (r : ℝ) : (Λ.scale r).C = Λ.C := (rfl)
@[simp] theorem scale_D (Λ : QPFTParams) (r : ℝ) : (Λ.scale r).D = r * Λ.D := (rfl)
@[simp] theorem scale_E (Λ : QPFTParams) (r : ℝ) : (Λ.scale r).E = Λ.E := (rfl)

/-- Scaling by `1` leaves `QPFTParams` unchanged. -/
@[simp] theorem scale_one (Λ : QPFTParams) : Λ.scale 1 = Λ := by ext <;> simp

/-- Successive scalings multiply. -/
theorem scale_mul (Λ : QPFTParams) (r s : ℝ) : (Λ.scale r).scale s = Λ.scale (r * s) := by
  ext <;> simp <;> ring

/-- Wigner-Ville parameter rescaling `Λ ↦ (4 A, 2 B, C, 2 D, E)`. -/
def wignerScale (Λ : QPFTParams) : QPFTParams := ⟨4 * Λ.A, 2 * Λ.B, Λ.C, 2 * Λ.D, Λ.E⟩

theorem wignerScale_def (Λ : QPFTParams) :
    Λ.wignerScale = ⟨4 * Λ.A, 2 * Λ.B, Λ.C, 2 * Λ.D, Λ.E⟩ := (rfl)

@[simp] theorem wignerScale_A (Λ : QPFTParams) : Λ.wignerScale.A = 4 * Λ.A := (rfl)
@[simp] theorem wignerScale_B (Λ : QPFTParams) : Λ.wignerScale.B = 2 * Λ.B := (rfl)
@[simp] theorem wignerScale_C (Λ : QPFTParams) : Λ.wignerScale.C = Λ.C := (rfl)
@[simp] theorem wignerScale_D (Λ : QPFTParams) : Λ.wignerScale.D = 2 * Λ.D := (rfl)
@[simp] theorem wignerScale_E (Λ : QPFTParams) : Λ.wignerScale.E = Λ.E := (rfl)

/-- `wignerScale` agrees with `scale 2`. -/
theorem wignerScale_eq_scale_two (Λ : QPFTParams) : Λ.wignerScale = Λ.scale 2 := by
  ext <;> simp; norm_num

end QPFTParams

/-- Standard Fourier parameter quintuple `(0, 1, 0, 0, 0)`. -/
def standardQPFTParams : QPFTParams := ⟨0, 1, 0, 0, 0⟩

/-- Non-degenerate benchmark quadratic phase parameter quintuple `(1, 2, -1, 3, -2)`. -/
def sampleQPFTParams : QPFTParams := ⟨1, 2, -1, 3, -2⟩

instance : Inhabited QPFTParams := ⟨standardQPFTParams⟩

/-- Left quadratic phase kernel along imaginary unit `i`:
`kernelI Λ t ξ = (1 / √(2π)) * exp (-(A t² + B t ξ + C ξ² + D t + E ξ) • i)`. -/
def kernelI (Λ : QPFTParams) (t ξ : ℝ) : ℍ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
    NormedSpace.exp
      (-(Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatI)

/-- Right quadratic phase kernel along imaginary unit `j`:
`kernelJ Λ t ξ = (1 / √(2π)) * exp (-(A t² + B t ξ + C ξ² + D t + E ξ) • j)`. -/
def kernelJ (Λ : QPFTParams) (t ξ : ℝ) : ℍ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
    NormedSpace.exp
      (-(Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatJ)

theorem kernelI_def (Λ : QPFTParams) (t ξ : ℝ) :
    kernelI Λ t ξ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp
          (-(Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatI) :=
  (rfl)

theorem kernelJ_def (Λ : QPFTParams) (t ξ : ℝ) :
    kernelJ Λ t ξ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp
          (-(Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatJ) :=
  (rfl)

@[simp] theorem kernelI_apply (Λ : QPFTParams) (t ξ : ℝ) :
    kernelI Λ t ξ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp
          (-(Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatI) :=
  (rfl)

@[simp] theorem kernelJ_apply (Λ : QPFTParams) (t ξ : ℝ) :
    kernelJ Λ t ξ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp
          (-(Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatJ) :=
  (rfl)

/-- Constant modulus `1 / √(2π)` of `kernelI`. -/
theorem norm_kernelI (Λ : QPFTParams) (t ξ : ℝ) :
    ‖kernelI Λ t ξ‖ = 1 / Real.sqrt (2 * Real.pi) := by
  rw [kernelI_def, norm_mul, Quaternion.norm_coe, Quaternion.norm_exp_smul_quatI, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Constant modulus `1 / √(2π)` of `kernelJ`. -/
theorem norm_kernelJ (Λ : QPFTParams) (t ξ : ℝ) :
    ‖kernelJ Λ t ξ‖ = 1 / Real.sqrt (2 * Real.pi) := by
  rw [kernelJ_def, norm_mul, Quaternion.norm_coe, Quaternion.norm_exp_smul_quatJ, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Quaternion conjugate of `kernelI`. -/
theorem star_kernelI (Λ : QPFTParams) (t ξ : ℝ) :
    star (kernelI Λ t ξ) =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp
          ((Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatI) := by
  rw [kernelI_def, star_mul, Quaternion.star_coe, ← coe_mul_comm,
    ← Quaternion.exp_smul_quatI_neg, neg_neg]

/-- Quaternion conjugate of `kernelJ`. -/
theorem star_kernelJ (Λ : QPFTParams) (t ξ : ℝ) :
    star (kernelJ Λ t ξ) =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp
          ((Λ.A * t ^ 2 + Λ.B * t * ξ + Λ.C * ξ ^ 2 + Λ.D * t + Λ.E * ξ) • Quaternion.quatJ) := by
  rw [kernelJ_def, star_mul, Quaternion.star_coe, ← coe_mul_comm,
    ← Quaternion.exp_smul_quatJ_neg, neg_neg]

/-- Joint continuity of `kernelI Λ` on `ℝ × ℝ`. -/
theorem continuous_kernelI (Λ : QPFTParams) : Continuous fun p : ℝ × ℝ ↦ kernelI Λ p.1 p.2 :=
  continuous_const.mul (continuous_exp_smul_quatI.comp (continuous_quadPhase Λ.A Λ.B Λ.C Λ.D Λ.E))

/-- Joint continuity of `kernelJ Λ` on `ℝ × ℝ`. -/
theorem continuous_kernelJ (Λ : QPFTParams) : Continuous fun p : ℝ × ℝ ↦ kernelJ Λ p.1 p.2 :=
  continuous_const.mul (continuous_exp_smul_quatJ.comp (continuous_quadPhase Λ.A Λ.B Λ.C Λ.D Λ.E))

/-- Scaling covariance of `kernelI` in the time variable. -/
theorem kernelI_scale (Λ : QPFTParams) (r t ξ : ℝ) :
    kernelI Λ (r * t) ξ = kernelI (Λ.scale r) t ξ := by
  rw [kernelI_def, kernelI_def]; congr 2; congr 1
  simp only [QPFTParams.scale_A, QPFTParams.scale_B, QPFTParams.scale_C, QPFTParams.scale_D,
    QPFTParams.scale_E]; ring

/-- Scaling covariance of `kernelJ` in the time variable. -/
theorem kernelJ_scale (Λ : QPFTParams) (r t ξ : ℝ) :
    kernelJ Λ (r * t) ξ = kernelJ (Λ.scale r) t ξ := by
  rw [kernelJ_def, kernelJ_def]; congr 2; congr 1
  simp only [QPFTParams.scale_A, QPFTParams.scale_B, QPFTParams.scale_C, QPFTParams.scale_D,
    QPFTParams.scale_E]; ring

/-- The two-sided Quaternion Quadratic Phase Fourier Transform (QQPFT) integral operator
`(Q^{Λ₁, Λ₂}_ℍ f)(ξ) = ∫ t, kernelI Λ₁ (t 0) (ξ 0) * f t * kernelJ Λ₂ (t 1) (ξ 1)`. -/
def qqpftFun (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ t : EuclideanSpace ℝ (Fin 2), kernelI Λ₁ (t 0) (ξ 0) * f t * kernelJ Λ₂ (t 1) (ξ 1)

/-- The inverse two-sided QQPFT integral operator
`(|B₁ B₂|) • ∫ ξ, star (kernelI Λ₁ (t 0) (ξ 0)) * F ξ * star (kernelJ Λ₂ (t 1) (ξ 1))`. -/
def qqpftInvFun (Λ₁ Λ₂ : QPFTParams) (F : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  (|Λ₁.B * Λ₂.B| : ℝ) •
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
      star (kernelI Λ₁ (t 0) (ξ 0)) * F ξ * star (kernelJ Λ₂ (t 1) (ξ 1))

theorem qqpftFun_def (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ f ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2), kernelI Λ₁ (t 0) (ξ 0) * f t * kernelJ Λ₂ (t 1) (ξ 1) :=
  (rfl)

theorem qqpftInvFun_def (Λ₁ Λ₂ : QPFTParams) (F : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    qqpftInvFun Λ₁ Λ₂ F t =
      (|Λ₁.B * Λ₂.B| : ℝ) •
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
          star (kernelI Λ₁ (t 0) (ξ 0)) * F ξ * star (kernelJ Λ₂ (t 1) (ξ 1)) :=
  (rfl)

@[simp] theorem qqpftFun_apply (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ f ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2), kernelI Λ₁ (t 0) (ξ 0) * f t * kernelJ Λ₂ (t 1) (ξ 1) :=
  (rfl)

@[simp] theorem qqpftInvFun_apply (Λ₁ Λ₂ : QPFTParams) (F : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    qqpftInvFun Λ₁ Λ₂ F t =
      (|Λ₁.B * Λ₂.B| : ℝ) •
        ∫ ξ : EuclideanSpace ℝ (Fin 2),
          star (kernelI Λ₁ (t 0) (ξ 0)) * F ξ * star (kernelJ Λ₂ (t 1) (ξ 1)) :=
  (rfl)

private lemma continuous_kernelI_coord (Λ : QPFTParams) (ξ₀ : ℝ) :
    Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelI Λ (t 0) ξ₀ := by
  have ht0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  exact continuous_const.mul (continuous_exp_smul_quatI.comp
    (((((continuous_const.mul (ht0.pow 2)).add
      ((continuous_const.mul ht0).mul continuous_const)).add
      continuous_const).add (continuous_const.mul ht0)).add continuous_const).neg)

private lemma continuous_kernelJ_coord (Λ : QPFTParams) (ξ₁ : ℝ) :
    Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ kernelJ Λ (t 1) ξ₁ := by
  have ht1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact continuous_const.mul (continuous_exp_smul_quatJ.comp
    (((((continuous_const.mul (ht1.pow 2)).add
      ((continuous_const.mul ht1).mul continuous_const)).add
      continuous_const).add (continuous_const.mul ht1)).add continuous_const).neg)

private lemma integrable_qqpftFun_integrand (Λ₁ Λ₂ : QPFTParams)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      kernelI Λ₁ (t 0) (ξ 0) * f t * kernelJ Λ₂ (t 1) (ξ 1)) volume := by
  refine (hf.norm.const_mul (1 / (2 * Real.pi))).mono'
    (((continuous_kernelI_coord Λ₁ (ξ 0)).aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
      (continuous_kernelJ_coord Λ₂ (ξ 1)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_kernelI, norm_kernelJ]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc (1 / Real.sqrt (2 * Real.pi)) * ‖f t‖ * (1 / Real.sqrt (2 * Real.pi))
      = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖f t‖ := by ring
    _ ≤ (1 / (2 * Real.pi)) * ‖f t‖ := by rw [Real.mul_self_sqrt hpos.le]

/-- Pointwise `L¹ → L^∞` bound `‖qqpftFun Λ₁ Λ₂ f ξ‖ ≤ (1 / (2π)) * ∫ t, ‖f t‖`. -/
theorem norm_qqpftFun_le (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖qqpftFun Λ₁ Λ₂ f ξ‖ ≤ (1 / (2 * Real.pi)) * ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ := by
  rw [qqpftFun_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  dsimp only; rw [norm_mul, norm_mul, norm_kernelI, norm_kernelJ]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc (1 / Real.sqrt (2 * Real.pi)) * ‖f t‖ * (1 / Real.sqrt (2 * Real.pi))
      = (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) * ‖f t‖ := by ring
    _ = (1 / (2 * Real.pi)) * ‖f t‖ := by rw [Real.mul_self_sqrt hpos.le]

/-- Additivity of `qqpftFun` on integrable functions. -/
theorem qqpftFun_add (Λ₁ Λ₂ : QPFTParams) {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ (f + g) ξ = qqpftFun Λ₁ Λ₂ f ξ + qqpftFun Λ₁ Λ₂ g ξ := by
  rw [qqpftFun_def, qqpftFun_def, qqpftFun_def,
    ← integral_add (integrable_qqpftFun_integrand Λ₁ Λ₂ hf ξ)
      (integrable_qqpftFun_integrand Λ₁ Λ₂ hg ξ)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [mul_add, add_mul])

/-- Real scalar homogeneity of `qqpftFun`. -/
theorem qqpftFun_smul (Λ₁ Λ₂ : QPFTParams) (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ (c • f) ξ = c • qqpftFun Λ₁ Λ₂ f ξ := by
  rw [qqpftFun_def, qqpftFun_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc])

/-- Almost-everywhere equal functions have the same `qqpftFun`. -/
theorem qqpftFun_congr_ae (Λ₁ Λ₂ : QPFTParams) {f g : EuclideanSpace ℝ (Fin 2) → ℍ}
    (h : f =ᵐ[volume] g) (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ f ξ = qqpftFun Λ₁ Λ₂ g ξ := by
  rw [qqpftFun_def, qqpftFun_def]
  exact integral_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [ht])

/-! ### 3. Relation between QQPFT and two-sided QFT -/

/-- Two-sided quadratic-linear time chirp modulation
`f(t) ↦ exp (-(A₁ t₀² + D₁ t₀) • i) * f(t) * exp (-(A₂ t₁² + D₂ t₁) • j)`. -/
def chirpMod (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) * f t *
    NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)

theorem chirpMod_def (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    chirpMod Λ₁ Λ₂ f t =
      NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) * f t *
        NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) :=
  (rfl)

@[simp] theorem chirpMod_apply (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    chirpMod Λ₁ Λ₂ f t =
      NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) * f t *
        NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) :=
  (rfl)

/-- `chirpMod` preserves the pointwise quaternion norm. -/
theorem norm_chirpMod (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ‖chirpMod Λ₁ Λ₂ f t‖ = ‖f t‖ := by
  rw [chirpMod_def, norm_mul, norm_mul, Quaternion.norm_exp_smul_quatI,
    Quaternion.norm_exp_smul_quatJ, one_mul, mul_one]

/-- Inverse quadratic-linear time chirp demodulation. -/
def demodChirp (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) * f t *
    NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)

theorem demodChirp_def (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    demodChirp Λ₁ Λ₂ f t =
      NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) * f t *
        NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) :=
  (rfl)

/-- Left inverse relation `demodChirp Λ₁ Λ₂ (chirpMod Λ₁ Λ₂ f) t = f t`. -/
theorem demodChirp_chirpMod (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    demodChirp Λ₁ Λ₂ (chirpMod Λ₁ Λ₂ f) t = f t := by
  rw [demodChirp_def, chirpMod_def]
  have hL : NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
      NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) = 1 := by
    rw [← Quaternion.exp_smul_quatI_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hR : NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) *
      NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) = 1 := by
    rw [← Quaternion.exp_smul_quatJ_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
        (NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) * f t *
          NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)) *
        NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)
      = (NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
          NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI)) * f t *
        (NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) *
          NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)) := by
        simp only [mul_assoc]
    _ = f t := by rw [hL, hR, one_mul, mul_one]

private lemma star_chirpMod_eq (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ) :
    (fun t : EuclideanSpace ℝ (Fin 2) ↦
      star (NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI)) *
        chirpMod Λ₁ Λ₂ f t *
        star (NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ))) = f := by
  funext t
  rw [chirpMod_def, mul_assoc, mul_assoc, exp_smul_quatJ_mul_star, mul_one,
    ← mul_assoc, star_mul_exp_smul_quatI, one_mul]

/-- `chirpMod` preserves and reflects Bochner integrability. -/
theorem integrable_chirpMod_iff (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ) :
    Integrable (chirpMod Λ₁ Λ₂ f) volume ↔ Integrable f volume := by
  have hcL := continuous_exp_smul_quatI.comp (continuous_coordQuad Λ₁.A Λ₁.D 0)
  have hcR := continuous_exp_smul_quatJ.comp (continuous_coordQuad Λ₂.A Λ₂.D 1)
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.norm.mono'
    ((hcL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul hcR.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ (norm_chirpMod Λ₁ Λ₂ f t).le)⟩
  rw [← star_chirpMod_eq Λ₁ Λ₂ f]
  exact h.norm.mono'
    (((continuous_star.comp hcL).aestronglyMeasurable.mul h.aestronglyMeasurable).mul
      (continuous_star.comp hcR).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by simp [norm_mul])

/-- `chirpMod` preserves and reflects `MemLp · p volume`. -/
theorem memLp_chirpMod_iff (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (p : ℝ≥0∞) :
    MemLp (chirpMod Λ₁ Λ₂ f) p volume ↔ MemLp f p volume := by
  have hcL := continuous_exp_smul_quatI.comp (continuous_coordQuad Λ₁.A Λ₁.D 0)
  have hcR := continuous_exp_smul_quatJ.comp (continuous_coordQuad Λ₂.A Λ₂.D 1)
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.of_le
    ((hcL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul hcR.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ (norm_chirpMod Λ₁ Λ₂ f t).le)⟩
  rw [← star_chirpMod_eq Λ₁ Λ₂ f]
  exact h.of_le
    (((continuous_star.comp hcL).aestronglyMeasurable.mul h.aestronglyMeasurable).mul
      (continuous_star.comp hcR).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by simp [norm_mul])

/-- `eLpNorm` invariance under `chirpMod`. -/
theorem eLpNorm_chirpMod (Λ₁ Λ₂ : QPFTParams) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (p : ℝ≥0∞) :
    eLpNorm (chirpMod Λ₁ Λ₂ f) p volume = eLpNorm f p volume := by
  by_cases haesm : AEStronglyMeasurable f volume
  · have hcL := continuous_exp_smul_quatI.comp (continuous_coordQuad Λ₁.A Λ₁.D 0)
    have hcR := continuous_exp_smul_quatJ.comp (continuous_coordQuad Λ₂.A Λ₂.D 1)
    exact eLpNorm_congr_norm_ae
      ((hcL.aestronglyMeasurable.mul haesm).mul hcR.aestronglyMeasurable)
      haesm (Eventually.of_forall (norm_chirpMod Λ₁ Λ₂ f))
  · have haesm' : ¬ AEStronglyMeasurable (chirpMod Λ₁ Λ₂ f) volume := by
      intro h; apply haesm; rw [← star_chirpMod_eq Λ₁ Λ₂ f]
      have hcL' := continuous_star.comp
        (continuous_exp_smul_quatI.comp (continuous_coordQuad Λ₁.A Λ₁.D 0))
      have hcR' := continuous_star.comp
        (continuous_exp_smul_quatJ.comp (continuous_coordQuad Λ₂.A Λ₂.D 1))
      exact (hcL'.aestronglyMeasurable.mul h).mul hcR'.aestronglyMeasurable
    rw [eLpNorm_of_not_aestronglyMeasurable haesm', eLpNorm_of_not_aestronglyMeasurable haesm]

/-- The angular-frequency two-sided Quaternionic Fourier Transform
`(𝓕_ℍ f)(ξ) = ∫ t, (1 / √(2π)) exp(-t₀ ξ₀ i) f(t) (1 / √(2π)) exp(-t₁ ξ₁ j)`. -/
def unnormQFT (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ t : EuclideanSpace ℝ (Fin 2),
    ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
      NormedSpace.exp (-(t 0 * ξ 0) • Quaternion.quatI) * f t *
      (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
        NormedSpace.exp (-(t 1 * ξ 1) • Quaternion.quatJ))

theorem unnormQFT_def (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    unnormQFT f ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
          NormedSpace.exp (-(t 0 * ξ 0) • Quaternion.quatI) * f t *
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
            NormedSpace.exp (-(t 1 * ξ 1) • Quaternion.quatJ)) :=
  (rfl)

@[simp] theorem unnormQFT_apply (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    unnormQFT f ξ =
      ∫ t : EuclideanSpace ℝ (Fin 2),
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
          NormedSpace.exp (-(t 0 * ξ 0) • Quaternion.quatI) * f t *
          (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℍ) *
            NormedSpace.exp (-(t 1 * ξ 1) • Quaternion.quatJ)) :=
  (rfl)

/-- For `standardQPFTParams`, `qqpftFun` reduces to `unnormQFT`. -/
theorem qqpftFun_standard (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun standardQPFTParams standardQPFTParams f ξ = unnormQFT f ξ := by
  rw [qqpftFun_def, unnormQFT_def]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [standardQPFTParams])

private lemma mul_coe_left_right (r : ℝ) (a b c : ℍ) :
    ((r : ℍ) * a * b) * ((r : ℍ) * c) = ((r * r : ℝ) : ℍ) * (a * b * c) := by
  rw [Quaternion.coe_mul, ← mul_assoc ((r : ℍ) * a * b) (r : ℍ) c,
    ← coe_mul_comm r ((r : ℍ) * a * b)]
  simp only [mul_assoc]

private lemma expI_coe_expI (r α β γ : ℝ) :
    NormedSpace.exp (α • Quaternion.quatI) *
      (((r : ℍ) * NormedSpace.exp (β • Quaternion.quatI)) *
        NormedSpace.exp (γ • Quaternion.quatI)) =
      (r : ℍ) * NormedSpace.exp ((α + β + γ) • Quaternion.quatI) := by
  rw [← mul_assoc (NormedSpace.exp _), ← mul_assoc (NormedSpace.exp _), ← coe_mul_comm r,
    mul_assoc (r : ℍ), mul_assoc (r : ℍ),
    ← Quaternion.exp_smul_quatI_add, ← Quaternion.exp_smul_quatI_add]

private lemma expJ_coe_expJ (r α β γ : ℝ) :
    NormedSpace.exp (α • Quaternion.quatJ) *
      (((r : ℍ) * NormedSpace.exp (β • Quaternion.quatJ)) *
        NormedSpace.exp (γ • Quaternion.quatJ)) =
      (r : ℍ) * NormedSpace.exp ((α + β + γ) • Quaternion.quatJ) := by
  rw [← mul_assoc (NormedSpace.exp _), ← mul_assoc (NormedSpace.exp _), ← coe_mul_comm r,
    mul_assoc (r : ℍ), mul_assoc (r : ℍ),
    ← Quaternion.exp_smul_quatJ_add, ← Quaternion.exp_smul_quatJ_add]

/-- Exact relation between `unnormQFT` and `Quaternion.twoSidedQFT`. -/
theorem unnormQFT_eq_twoSidedQFT (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    unnormQFT f ξ =
      ((1 / (2 * Real.pi) : ℝ) : ℍ) *
        Quaternion.twoSidedQFT f
          (WithLp.toLp 2 ![ξ 0 / (2 * Real.pi), ξ 1 / (2 * Real.pi)]) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hsqrt : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) =
      1 / (2 * Real.pi) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [unnormQFT_def, Quaternion.twoSidedQFT_def, Quaternion.coe_mul_eq_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have he0 : -(t 0 * ξ 0) =
      -(2 * Real.pi * t 0 * (WithLp.toLp 2 ![ξ 0 / (2 * Real.pi), ξ 1 / (2 * Real.pi)] :
        EuclideanSpace ℝ (Fin 2)) 0) := by
    change -(t 0 * ξ 0) = -(2 * Real.pi * t 0 * (ξ 0 / (2 * Real.pi))); field_simp [hpi]
  have he1 : -(t 1 * ξ 1) =
      -(2 * Real.pi * t 1 * (WithLp.toLp 2 ![ξ 0 / (2 * Real.pi), ξ 1 / (2 * Real.pi)] :
        EuclideanSpace ℝ (Fin 2)) 1) := by
    change -(t 1 * ξ 1) = -(2 * Real.pi * t 1 * (ξ 1 / (2 * Real.pi))); field_simp [hpi]
  rw [he0, he1, mul_coe_left_right, hsqrt, Quaternion.coe_mul_eq_smul]

/-- Factorization of `qqpftFun` in terms of `unnormQFT` and `chirpMod`. -/
theorem qqpftFun_eq_chirp_unnormQFT (Λ₁ Λ₂ : QPFTParams)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ f ξ =
      NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) *
        unnormQFT (chirpMod Λ₁ Λ₂ f) (WithLp.toLp 2 ![Λ₁.B * ξ 0, Λ₂.B * ξ 1]) *
        NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ) := by
  rw [qqpftFun_def, unnormQFT_def, ← integral_mul_left_right volume _ _
    (Quaternion.norm_exp_smul_quatI _) (Quaternion.norm_exp_smul_quatJ _)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [kernelI_def, kernelJ_def, chirpMod_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set c := (1 / Real.sqrt (2 * Real.pi) : ℝ)
  set θ₁ := -(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0))
  set θ₂ := -(t 0 * (Λ₁.B * ξ 0))
  set θ₃ := -(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0))
  set φ₁ := -(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1))
  set φ₂ := -(t 1 * (Λ₂.B * ξ 1))
  set φ₃ := -(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1))
  have hassoc : NormedSpace.exp (θ₁ • Quaternion.quatI) *
      (((c : ℍ) * NormedSpace.exp (θ₂ • Quaternion.quatI)) *
        (NormedSpace.exp (θ₃ • Quaternion.quatI) * f t *
          NormedSpace.exp (φ₁ • Quaternion.quatJ)) *
        ((c : ℍ) * NormedSpace.exp (φ₂ • Quaternion.quatJ))) *
      NormedSpace.exp (φ₃ • Quaternion.quatJ) =
      (NormedSpace.exp (θ₁ • Quaternion.quatI) *
        (((c : ℍ) * NormedSpace.exp (θ₂ • Quaternion.quatI)) *
          NormedSpace.exp (θ₃ • Quaternion.quatI))) *
        f t *
        (NormedSpace.exp (φ₁ • Quaternion.quatJ) *
          (((c : ℍ) * NormedSpace.exp (φ₂ • Quaternion.quatJ)) *
            NormedSpace.exp (φ₃ • Quaternion.quatJ))) := by
    simp only [mul_assoc]
  rw [hassoc, expI_coe_expI c θ₁ θ₂ θ₃, expJ_coe_expJ c φ₁ φ₂ φ₃]
  congr 2
  · congr 2; congr 1; dsimp only [θ₁, θ₂, θ₃]
    set t₀ : ℝ := t 0; set ξ₀ : ℝ := ξ 0
    change -(Λ₁.A * t₀ ^ 2 + Λ₁.B * t₀ * ξ₀ + Λ₁.C * ξ₀ ^ 2 + Λ₁.D * t₀ + Λ₁.E * ξ₀) =
      -(Λ₁.C * ξ₀ ^ 2 + Λ₁.E * ξ₀) + -(t₀ * (Λ₁.B * ξ₀)) + -(Λ₁.A * t₀ ^ 2 + Λ₁.D * t₀)
    ring
  · congr 2; dsimp only [φ₁, φ₂, φ₃]
    set t₁ : ℝ := t 1; set ξ₁ : ℝ := ξ 1
    change -(Λ₂.A * t₁ ^ 2 + Λ₂.B * t₁ * ξ₁ + Λ₂.C * ξ₁ ^ 2 + Λ₂.D * t₁ + Λ₂.E * ξ₁) =
      -(Λ₂.A * t₁ ^ 2 + Λ₂.D * t₁) + -(t₁ * (Λ₂.B * ξ₁)) + -(Λ₂.C * ξ₁ ^ 2 + Λ₂.E * ξ₁)
    ring

/-- Pointwise modulus identity relating `qqpftFun` and `Quaternion.twoSidedQFT`. -/
theorem norm_qqpftFun_eq_norm_twoSidedQFT (Λ₁ Λ₂ : QPFTParams)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖qqpftFun Λ₁ Λ₂ f ξ‖ =
      (1 / (2 * Real.pi)) *
        ‖Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
          (WithLp.toLp 2 ![Λ₁.B * ξ 0 / (2 * Real.pi), Λ₂.B * ξ 1 / (2 * Real.pi)])‖ := by
  rw [qqpftFun_eq_chirp_unnormQFT, norm_mul, norm_mul, Quaternion.norm_exp_smul_quatI,
    Quaternion.norm_exp_smul_quatJ, one_mul, mul_one, unnormQFT_eq_twoSidedQFT, norm_mul,
    Quaternion.norm_coe, Real.norm_of_nonneg (by positivity)]
  rfl

/-- Continuity of `qqpftFun Λ₁ Λ₂ f` for integrable `f`. -/
theorem continuous_qqpftFun (Λ₁ Λ₂ : QPFTParams) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : Integrable f volume) : Continuous (qqpftFun Λ₁ Λ₂ f) := by
  have hfreq : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![Λ₁.B * ξ 0 / (2 * Real.pi), Λ₂.B * ξ 1 / (2 * Real.pi)] :
        EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa using (continuous_const.mul
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).div_const (2 * Real.pi)
    · simpa using (continuous_const.mul
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const (2 * Real.pi)
  have hcL := continuous_exp_smul_quatI.comp (continuous_coordQuad Λ₁.C Λ₁.E 0)
  have hcR := continuous_exp_smul_quatJ.comp (continuous_coordQuad Λ₂.C Λ₂.E 1)
  have hqft :=
    (Quaternion.continuous_twoSidedQFT ((integrable_chirpMod_iff Λ₁ Λ₂ f).2 hf)).comp hfreq
  have heq : qqpftFun Λ₁ Λ₂ f = fun ξ ↦
      NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) *
        (((1 / (2 * Real.pi) : ℝ) : ℍ) *
          Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
            (WithLp.toLp 2 ![Λ₁.B * ξ 0 / (2 * Real.pi), Λ₂.B * ξ 1 / (2 * Real.pi)])) *
        NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ) := by
    funext ξ; rw [qqpftFun_eq_chirp_unnormQFT, unnormQFT_eq_twoSidedQFT]; rfl
  rw [heq]; exact (hcL.mul (continuous_const.mul hqft)).mul hcR

end Papers.arxiv_2204_09017
