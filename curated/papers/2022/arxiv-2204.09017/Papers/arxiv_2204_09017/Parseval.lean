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

public import Papers.arxiv_2204_09017.Basic

/-!
# Anisotropic Coordinate Scaling, `L²` QQPFT, Inversion, and Parseval's Formula

This module establishes the anisotropic coordinate dilation calculus on `EuclideanSpace ℝ (Fin 2)`,
constructs the bounded `L²` Quaternion Quadratic Phase Fourier Transform (`qqpftL2`) and its
inverse (`qqpftL2Inv`), and proves the almost-everywhere and pointwise inversion formulas together
with Parseval's inner-product and energy identities from Bivek Gupta and Amit K. Verma,
*Short time quaternion quadratic phase Fourier transform and its uncertainty principles*
(`arXiv:2204.09017v1`).

## Main declarations

* `Papers.arxiv_2204_09017.coordScale`, `Papers.arxiv_2204_09017.integral_comp_coordScale`,
  `Papers.arxiv_2204_09017.eLpNorm_comp_coordScale`,
  `Papers.arxiv_2204_09017.integrable_comp_coordScale_iff`,
  `Papers.arxiv_2204_09017.memLp_comp_coordScale_iff`:
  anisotropic coordinate dilation on `EuclideanSpace ℝ (Fin 2)` and its Jacobian and `L^p` laws.
* `Papers.arxiv_2204_09017.qqpftL2Equiv`, `Papers.arxiv_2204_09017.qqpftL2`,
  `Papers.arxiv_2204_09017.qqpftL2Inv`, `Papers.arxiv_2204_09017.coeFn_qqpftL2_toLp`,
  `Papers.arxiv_2204_09017.coeFn_qqpftL2Inv_toLp`,
  `Papers.arxiv_2204_09017.qqpftL2_symm_qqpftL2`,
  `Papers.arxiv_2204_09017.qqpftInvFun_qqpftFun_ae`,
  `Papers.arxiv_2204_09017.qqpftInvFun_qqpftFun_of_continuous`:
  bounded `L²` QQPFT equivalence, almost-everywhere `L¹ ∩ L²` agreement, and inversion formulas.
* `Papers.arxiv_2204_09017.parseval_qqpftL2`, `Papers.arxiv_2204_09017.norm_sq_qqpftL2`,
  `Papers.arxiv_2204_09017.memLp_qqpftFun_two`, `Papers.arxiv_2204_09017.parseval_qqpftFun`,
  `Papers.arxiv_2204_09017.norm_sq_qqpftFun`:
  Parseval's inner-product and norm-squared formulas for the two-sided QQPFT.

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Section 3:
* `\eqref{P5eqn14}`: `qqpftL2_symm_qqpftL2`, `qqpftInvFun_qqpftFun_ae`,
  `qqpftInvFun_qqpftFun_of_continuous`.
* Theorem 3.2 (`\label{P5Theo3.2}`, `\eqref{P5eqn19}`, `\eqref{P5eqn20}`): `parseval_qqpftL2`,
  `norm_sq_qqpftL2`, `parseval_qqpftFun`, `norm_sq_qqpftFun`.

A minor typographical slip in `\eqref{P5eqn20}` (`L^2_\mathbb{H}(\mathbb{R}^2 \times \mathbb{R}^2)`
instead of `L^2_\mathbb{H}(\mathbb{R}^2)` on the right-hand side) is resolved in `norm_sq_qqpftL2`
and `norm_sq_qqpftFun`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Anisotropic coordinate scaling and phase multipliers on `L²` -/

private lemma coe_mul_comm' (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma exp_smul_quatI_mul_star' (θ : ℝ) :
    NormedSpace.exp (θ • Quaternion.quatI) * star (NormedSpace.exp (θ • Quaternion.quatI)) = 1 := by
  rw [← Quaternion.exp_smul_quatI_neg, ← Quaternion.exp_smul_quatI_add, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma star_mul_exp_smul_quatI' (θ : ℝ) :
    star (NormedSpace.exp (θ • Quaternion.quatI)) * NormedSpace.exp (θ • Quaternion.quatI) = 1 := by
  rw [← Quaternion.exp_smul_quatI_neg, ← Quaternion.exp_smul_quatI_add, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma exp_smul_quatJ_mul_star' (θ : ℝ) :
    NormedSpace.exp (θ • Quaternion.quatJ) * star (NormedSpace.exp (θ • Quaternion.quatJ)) = 1 := by
  rw [← Quaternion.exp_smul_quatJ_neg, ← Quaternion.exp_smul_quatJ_add, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma exp_I_neg_mul' (θ : ℝ) (q : ℍ) :
    NormedSpace.exp (θ • Quaternion.quatI) *
      (NormedSpace.exp ((-θ) • Quaternion.quatI) * q) = q := by
  rw [← mul_assoc, ← Quaternion.exp_smul_quatI_add, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, one_mul]

private lemma mul_exp_J_neg' (θ : ℝ) (q : ℍ) :
    (q * NormedSpace.exp ((-θ) • Quaternion.quatJ)) *
      NormedSpace.exp (θ • Quaternion.quatJ) = q := by
  rw [mul_assoc, ← Quaternion.exp_smul_quatJ_add, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, mul_one]

private lemma continuous_exp_smul_quatI' :
    Continuous fun θ : ℝ ↦ NormedSpace.exp (θ • Quaternion.quatI) := by
  rw [funext Quaternion.exp_smul_quatI]
  exact (Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)

private lemma continuous_exp_smul_quatJ' :
    Continuous fun θ : ℝ ↦ NormedSpace.exp (θ • Quaternion.quatJ) := by
  rw [funext Quaternion.exp_smul_quatJ]
  exact (Quaternion.continuous_coe.comp Real.continuous_cos).add
    (Real.continuous_sin.smul continuous_const)

private lemma continuous_coordQuad' (A D : ℝ) (i : Fin 2) :
    Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ -(A * (t i) ^ 2 + D * (t i)) := by
  have hi : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ t i :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  exact ((continuous_const.mul (hi.pow 2)).add (continuous_const.mul hi)).neg

private lemma mul_coe_left_right' (r : ℝ) (a b c : ℍ) :
    ((r : ℍ) * a * b) * ((r : ℍ) * c) = ((r * r : ℝ) : ℍ) * (a * b * c) := by
  rw [Quaternion.coe_mul, ← mul_assoc ((r : ℍ) * a * b) (r : ℍ) c,
    ← coe_mul_comm' r ((r : ℍ) * a * b)]
  simp only [mul_assoc]

private lemma expI_coe_expI' (r α β γ : ℝ) :
    NormedSpace.exp (α • Quaternion.quatI) *
      (((r : ℍ) * NormedSpace.exp (β • Quaternion.quatI)) *
        NormedSpace.exp (γ • Quaternion.quatI)) =
      (r : ℍ) * NormedSpace.exp ((α + β + γ) • Quaternion.quatI) := by
  rw [← mul_assoc (NormedSpace.exp _), ← mul_assoc (NormedSpace.exp _), ← coe_mul_comm' r,
    mul_assoc (r : ℍ), mul_assoc (r : ℍ),
    ← Quaternion.exp_smul_quatI_add, ← Quaternion.exp_smul_quatI_add]

private lemma expJ_coe_expJ' (r α β γ : ℝ) :
    NormedSpace.exp (α • Quaternion.quatJ) *
      (((r : ℍ) * NormedSpace.exp (β • Quaternion.quatJ)) *
        NormedSpace.exp (γ • Quaternion.quatJ)) =
      (r : ℍ) * NormedSpace.exp ((α + β + γ) • Quaternion.quatJ) := by
  rw [← mul_assoc (NormedSpace.exp _), ← mul_assoc (NormedSpace.exp _), ← coe_mul_comm' r,
    mul_assoc (r : ℍ), mul_assoc (r : ℍ),
    ← Quaternion.exp_smul_quatJ_add, ← Quaternion.exp_smul_quatJ_add]

/-- Coordinate-wise anisotropic dilation `(x₀, x₁) ↦ (a x₀, b x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def coordScale (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * x 0, b * x 1]

theorem coordScale_def (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordScale a b x = WithLp.toLp 2 ![a * x 0, b * x 1] := (rfl)

@[simp] theorem coordScale_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordScale a b x 0 = a * x 0 := (rfl)

@[simp] theorem coordScale_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordScale a b x 1 = b * x 1 := (rfl)

/-- Continuity of `coordScale a b`. -/
theorem continuous_coordScale (a b : ℝ) : Continuous (coordScale a b) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- Composition law for `coordScale`. -/
theorem coordScale_comp (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordScale a₁ b₁ (coordScale a₂ b₂ x) = coordScale (a₁ * a₂) (b₁ * b₂) x := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Identity law for `coordScale`. -/
@[simp] theorem coordScale_one_one (x : EuclideanSpace ℝ (Fin 2)) :
    coordScale 1 1 x = x := by
  ext i; fin_cases i <;> simp

private def coordScaleHomeomorph (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := coordScale a b
  invFun := coordScale a⁻¹ b⁻¹
  left_inv x := by rw [coordScale_comp, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, coordScale_one_one]
  right_inv x := by rw [coordScale_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, coordScale_one_one]
  continuous_toFun := continuous_coordScale a b
  continuous_invFun := continuous_coordScale a⁻¹ b⁻¹

private lemma map_coordScale (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Measure.map (coordScale a b) (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal |(a * b)⁻¹| • volume := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)
  have hcomp : coordScale a b =
      e.symm ∘ Prod.map (fun x : ℝ ↦ a * x) (fun x : ℝ ↦ b * x) ∘ e := by
    ext x i; fin_cases i <;> rfl
  have hm1 : Measure.map (fun x : ℝ ↦ a * x) (volume : Measure ℝ) =
      ENNReal.ofReal |a⁻¹| • volume := by
    simpa [smul_eq_mul, Module.finrank_self] using Measure.map_addHaar_smul (volume : Measure ℝ) ha
  have hm2 : Measure.map (fun x : ℝ ↦ b * x) (volume : Measure ℝ) =
      ENNReal.ofReal |b⁻¹| • volume := by
    simpa [smul_eq_mul, Module.finrank_self] using Measure.map_addHaar_smul (volume : Measure ℝ) hb
  have hprod : Measure.map (Prod.map (fun x : ℝ ↦ a * x) (fun x : ℝ ↦ b * x))
      ((volume : Measure ℝ).prod volume) =
      (Measure.map (fun x : ℝ ↦ a * x) volume).prod (Measure.map (fun x : ℝ ↦ b * x) volume) :=
    (Measure.map_prod_map volume volume (measurable_const_mul a) (measurable_const_mul b)).symm
  rw [hcomp, ← Measure.map_map e.symm.measurable ((measurable_const_mul a).prodMap
    (measurable_const_mul b) |>.comp e.measurable),
    ← Measure.map_map ((measurable_const_mul a).prodMap (measurable_const_mul b)) e.measurable,
    he.map_eq, hprod, hm1, hm2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ e.symm.measurable.aemeasurable, he.symm.map_eq,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← mul_inv]

/-- `coordScale a b` is quasi-measure-preserving with respect to Lebesgue measure when `a ≠ 0` and
`b ≠ 0`. -/
theorem quasiMeasurePreserving_coordScale (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    QuasiMeasurePreserving (coordScale a b) volume volume := by
  refine ⟨(continuous_coordScale a b).aemeasurable, ?_⟩
  rw [map_coordScale a b ha hb]; exact Measure.smul_absolutelyContinuous

/-- Jacobian change-of-variables formula for Bochner integrals under `coordScale a b`. -/
theorem integral_comp_coordScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f (coordScale a b x) =
      |(a * b)⁻¹| • ∫ y : EuclideanSpace ℝ (Fin 2), f y := by
  let h := (coordScaleHomeomorph a b ha hb).toMeasurableEquiv
  change ∫ x, f (h x) = _
  rw [← integral_map_equiv h f, show Measure.map h volume = ENNReal.ofReal |(a * b)⁻¹| • volume
    from map_coordScale a b ha hb, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- `eLpNorm` scaling law under `coordScale a b`. -/
theorem eLpNorm_comp_coordScale {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → E) (p : ℝ≥0∞) :
    eLpNorm (f ∘ coordScale a b) p volume =
      ENNReal.ofReal |(a * b)⁻¹| ^ p.toReal⁻¹ * eLpNorm f p volume := by
  have hemb : MeasurableEmbedding (coordScale a b) :=
    (coordScaleHomeomorph a b ha hb).measurableEmbedding
  rw [← hemb.eLpNorm_map_measure, map_coordScale a b ha hb,
    eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul, one_div, ENNReal.toReal_inv]

/-- Integrability invariance under `coordScale a b`. -/
theorem integrable_comp_coordScale_iff {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → E) :
    Integrable (f ∘ coordScale a b) volume ↔ Integrable f volume := by
  let h := (coordScaleHomeomorph a b ha hb).toMeasurableEquiv
  change Integrable (f ∘ h) volume ↔ Integrable f volume
  rw [← integrable_map_equiv h f, show Measure.map h volume = ENNReal.ofReal |(a * b)⁻¹| • volume
    from map_coordScale a b ha hb,
    integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]

private def mulLeftRightLI' (u v : ℍ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := u * q * v
  invFun q := star u * q * star v
  map_add' q₁ q₂ := by simp only [mul_add, add_mul]
  map_smul' r q := by
    rw [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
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
  (mulLeftRightLI' u v hu hv).toLinearIsometry.integral_comp_comm f

/-- `MemLp` invariance under `coordScale a b`. -/
theorem memLp_comp_coordScale_iff {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → E) (p : ℝ≥0∞) :
    MemLp (f ∘ coordScale a b) p volume ↔ MemLp f p volume := by
  have haesm :
      AEStronglyMeasurable (f ∘ coordScale a b) volume ↔ AEStronglyMeasurable f volume := by
    refine ⟨fun h ↦ ?_,
      fun h ↦ h.comp_quasiMeasurePreserving (quasiMeasurePreserving_coordScale a b ha hb)⟩
    have hinv := h.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_coordScale a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb))
    have hid : (f ∘ coordScale a b) ∘ coordScale a⁻¹ b⁻¹ = f := by
      funext x; simp [Function.comp_apply, coordScale_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
    rwa [hid] at hinv
  have henorm : eLpNorm (f ∘ coordScale a b) p volume < ∞ ↔ eLpNorm f p volume < ∞ := by
    rw [eLpNorm_comp_coordScale ha hb f p]
    set C : ℝ≥0∞ := ENNReal.ofReal |(a * b)⁻¹| ^ p.toReal⁻¹
    have hC0 : C ≠ 0 := (ENNReal.rpow_pos (by positivity) ENNReal.ofReal_ne_top).ne'
    have hCtop : C ≠ ∞ :=
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        ENNReal.ofReal_ne_top).ne
    refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCtop) h⟩
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hC0] at h
    exact lt_irrefl _ h
  exact henorm

private noncomputable def coordScaleLpAux (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  ((memLp_comp_coordScale_iff ha hb f 2).2 (Lp.memLp f)).toLp (f ∘ coordScale a b)

private lemma coordScaleLpAux_coeFn (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(coordScaleLpAux a b ha hb f) =ᵐ[volume] f ∘ coordScale a b :=
  ((memLp_comp_coordScale_iff ha hb f 2).2 (Lp.memLp f)).coeFn_toLp

private lemma norm_coordScaleLpAux (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖coordScaleLpAux a b ha hb f‖ = |(a * b)⁻¹| ^ (1 / (2 : ℝ)) * ‖f‖ := by
  rw [coordScaleLpAux, Lp.norm_toLp, eLpNorm_comp_coordScale ha hb f 2, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ← Lp.norm_def, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (abs_nonneg _), one_div]

private noncomputable def coordScaleCLM (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  LinearMap.mkContinuous
    { toFun := coordScaleLpAux a b ha hb
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [coordScaleLpAux_coeFn a b ha hb (f + g),
          coordScaleLpAux_coeFn a b ha hb f, coordScaleLpAux_coeFn a b ha hb g,
          (quasiMeasurePreserving_coordScale a b ha hb).ae_eq_comp (Lp.coeFn_add f g),
          Lp.coeFn_add (coordScaleLpAux a b ha hb f) (coordScaleLpAux a b ha hb g)]
          with x hfg hf hg hadd1 hadd2
        simp only [hfg, hadd1, hadd2, hf, hg, Function.comp_apply, Pi.add_apply]
      map_smul' := fun r f ↦ by
        ext1
        filter_upwards [coordScaleLpAux_coeFn a b ha hb (r • f),
          coordScaleLpAux_coeFn a b ha hb f,
          (quasiMeasurePreserving_coordScale a b ha hb).ae_eq_comp (Lp.coeFn_smul r f),
          Lp.coeFn_smul r (coordScaleLpAux a b ha hb f)] with x hrf hf hsm1 hsm2
        have hsm1' : (r • f) (coordScale a b x) = r • f (coordScale a b x) := hsm1
        rw [RingHom.id_apply, hrf, hsm2, Pi.smul_apply, hf, Function.comp_apply,
          Function.comp_apply, hsm1'] }
    (|(a * b)⁻¹| ^ (1 / (2 : ℝ)))
    (fun f ↦ (norm_coordScaleLpAux a b ha hb f).le)

private noncomputable def coordScaleCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  ContinuousLinearEquiv.equivOfInverse
    (coordScaleCLM a b ha hb) (coordScaleCLM a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb))
    (fun f ↦ by
      ext1
      filter_upwards [coordScaleLpAux_coeFn a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb)
          (coordScaleLpAux a b ha hb f),
        (quasiMeasurePreserving_coordScale a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb)).ae_eq_comp
          (coordScaleLpAux_coeFn a b ha hb f)] with x h1 h2
      change coordScaleLpAux a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb)
        (coordScaleLpAux a b ha hb f) x = f x
      rw [h1, Function.comp_apply]; rw [Function.comp_apply] at h2
      rw [h2, Function.comp_apply, Function.comp_apply, coordScale_comp,
        mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, coordScale_one_one])
    (fun g ↦ by
      ext1
      filter_upwards [coordScaleLpAux_coeFn a b ha hb
          (coordScaleLpAux a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb) g),
        (quasiMeasurePreserving_coordScale a b ha hb).ae_eq_comp
          (coordScaleLpAux_coeFn a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb) g)] with x h1 h2
      change coordScaleLpAux a b ha hb
        (coordScaleLpAux a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb) g) x = g x
      rw [h1, Function.comp_apply]; rw [Function.comp_apply] at h2
      rw [h2, Function.comp_apply, Function.comp_apply, coordScale_comp,
        inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, coordScale_one_one])

private lemma coordScaleCLE_coeFn (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(coordScaleCLE a b ha hb f) =ᵐ[volume] f ∘ coordScale a b :=
  coordScaleLpAux_coeFn a b ha hb f

private lemma coordScaleCLE_symm_coeFn (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((coordScaleCLE a b ha hb).symm g) =ᵐ[volume] g ∘ coordScale a⁻¹ b⁻¹ :=
  coordScaleLpAux_coeFn a⁻¹ b⁻¹ (inv_ne_zero ha) (inv_ne_zero hb) g

private lemma norm_coordScaleCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖coordScaleCLE a b ha hb f‖ = |(a * b)⁻¹| ^ (1 / (2 : ℝ)) * ‖f‖ :=
  norm_coordScaleLpAux a b ha hb f

private lemma memLp_phaseMul {u v f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (hf : MemLp f 2 volume) : MemLp (fun x ↦ u x * f x * v x) 2 volume :=
  hf.of_le ((hu.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_mul, hu1 x, hv1 x, one_mul, mul_one])

private noncomputable def phaseMulLp (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_phaseMul hu hv hu1 hv1 (Lp.memLp f)).toLp (fun x ↦ u x * f x * v x)

private lemma phaseMulLp_coeFn (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(phaseMulLp u v hu hv hu1 hv1 f) =ᵐ[volume] fun x ↦ u x * f x * v x :=
  (memLp_phaseMul hu hv hu1 hv1 (Lp.memLp f)).coeFn_toLp

private noncomputable def phaseMulInvLp (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  phaseMulLp (star ∘ u) (star ∘ v) (continuous_star.comp hu) (continuous_star.comp hv)
    (fun x ↦ (Quaternion.norm_star (u x)).trans (hu1 x))
    (fun x ↦ (Quaternion.norm_star (v x)).trans (hv1 x)) g

private lemma phaseMulInvLp_coeFn (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(phaseMulInvLp u v hu hv hu1 hv1 g) =ᵐ[volume] fun x ↦ star (u x) * g x * star (v x) :=
  phaseMulLp_coeFn (star ∘ u) (star ∘ v) (continuous_star.comp hu) (continuous_star.comp hv)
    (fun x ↦ (Quaternion.norm_star (u x)).trans (hu1 x))
    (fun x ↦ (Quaternion.norm_star (v x)).trans (hv1 x)) g

private lemma phaseMulLp_add (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (f g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    phaseMulLp u v hu hv hu1 hv1 (f + g) =
      phaseMulLp u v hu hv hu1 hv1 f + phaseMulLp u v hu hv hu1 hv1 g := by
  ext1
  filter_upwards [phaseMulLp_coeFn u v hu hv hu1 hv1 (f + g),
    phaseMulLp_coeFn u v hu hv hu1 hv1 f, phaseMulLp_coeFn u v hu hv hu1 hv1 g,
    Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMulLp u v hu hv hu1 hv1 f) (phaseMulLp u v hu hv hu1 hv1 g)]
    with x hfg hf hg hadd1 hadd2
  simp only [hfg, hadd1, hadd2, hf, hg, Pi.add_apply, mul_add, add_mul]

private lemma phaseMulLp_smul (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (r : ℝ) (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    phaseMulLp u v hu hv hu1 hv1 (r • f) = r • phaseMulLp u v hu hv hu1 hv1 f := by
  ext1
  filter_upwards [phaseMulLp_coeFn u v hu hv hu1 hv1 (r • f),
    phaseMulLp_coeFn u v hu hv hu1 hv1 f, Lp.coeFn_smul r f,
    Lp.coeFn_smul r (phaseMulLp u v hu hv hu1 hv1 f)] with x hrf hf hsm1 hsm2
  rw [hrf, hsm2, Pi.smul_apply, hf, hsm1, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

private lemma phaseMulLp_left_inv (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    phaseMulInvLp u v hu hv hu1 hv1 (phaseMulLp u v hu hv hu1 hv1 f) = f := by
  ext1
  filter_upwards [phaseMulInvLp_coeFn u v hu hv hu1 hv1 (phaseMulLp u v hu hv hu1 hv1 f),
    phaseMulLp_coeFn u v hu hv hu1 hv1 f] with x h1 h2
  rw [h1, h2]
  have hu' : star (u x) * u x = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu1 x, mul_one,
      Quaternion.coe_one]
  have hv' : v x * star (v x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv1 x, mul_one,
      Quaternion.coe_one]
  calc star (u x) * (u x * f x * v x) * star (v x)
      = (star (u x) * u x) * f x * (v x * star (v x)) := by simp only [mul_assoc]
    _ = 1 * f x * 1 := by rw [hu', hv']
    _ = f x := by rw [one_mul, mul_one]

private lemma phaseMulLp_right_inv (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    phaseMulLp u v hu hv hu1 hv1 (phaseMulInvLp u v hu hv hu1 hv1 g) = g := by
  ext1
  filter_upwards [phaseMulLp_coeFn u v hu hv hu1 hv1 (phaseMulInvLp u v hu hv hu1 hv1 g),
    phaseMulInvLp_coeFn u v hu hv hu1 hv1 g] with x h1 h2
  rw [h1, h2]
  have hu' : u x * star (u x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1 x, mul_one,
      Quaternion.coe_one]
  have hv' : star (v x) * v x = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hv1 x, mul_one,
      Quaternion.coe_one]
  calc u x * (star (u x) * g x * star (v x)) * v x
      = (u x * star (u x)) * g x * (star (v x) * v x) := by simp only [mul_assoc]
    _ = 1 * g x * 1 := by rw [hu', hv']
    _ = g x := by rw [one_mul, mul_one]

private lemma norm_phaseMulLp (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖phaseMulLp u v hu hv hu1 hv1 f‖ = ‖f‖ := by
  unfold phaseMulLp
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae
    ((hu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).mul hv.aestronglyMeasurable)
    (Lp.aestronglyMeasurable f) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, hu1 x, hv1 x, one_mul, mul_one]

private noncomputable def phaseMulLI (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  toFun := phaseMulLp u v hu hv hu1 hv1
  invFun := phaseMulInvLp u v hu hv hu1 hv1
  map_add' := phaseMulLp_add u v hu hv hu1 hv1
  map_smul' r f := by rw [RingHom.id_apply, phaseMulLp_smul]
  left_inv := phaseMulLp_left_inv u v hu hv hu1 hv1
  right_inv := phaseMulLp_right_inv u v hu hv hu1 hv1
  norm_map' := norm_phaseMulLp u v hu hv hu1 hv1

private lemma phaseMulLI_coeFn (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(phaseMulLI u v hu hv hu1 hv1 f) =ᵐ[volume] fun x ↦ u x * f x * v x :=
  phaseMulLp_coeFn u v hu hv hu1 hv1 f

private lemma phaseMulLI_symm_coeFn (u v : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hu : Continuous u) (hv : Continuous v) (hu1 : ∀ x, ‖u x‖ = 1) (hv1 : ∀ x, ‖v x‖ = 1)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((phaseMulLI u v hu hv hu1 hv1).symm g) =ᵐ[volume] fun x ↦ star (u x) * g x * star (v x) :=
  phaseMulInvLp_coeFn u v hu hv hu1 hv1 g

private noncomputable def smulCLE (c : ℝ) (hc : c ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  toFun f := c • f
  invFun g := c⁻¹ • g
  map_add' := smul_add c
  map_smul' r f := by rw [RingHom.id_apply, smul_comm]
  left_inv f := inv_smul_smul₀ hc f
  right_inv g := smul_inv_smul₀ hc g
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

/-! ### 2. `L²` QQPFT operator, inversion formulas, and Parseval's theorem -/

private noncomputable def preChirpLI (Λ₁ Λ₂ : QPFTParams) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  phaseMulLI
    (fun t ↦ NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI))
    (fun t ↦ NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ))
    (continuous_exp_smul_quatI'.comp (continuous_coordQuad' Λ₁.A Λ₁.D 0))
    (continuous_exp_smul_quatJ'.comp (continuous_coordQuad' Λ₂.A Λ₂.D 1))
    (fun _ ↦ Quaternion.norm_exp_smul_quatI _) (fun _ ↦ Quaternion.norm_exp_smul_quatJ _)

private lemma preChirpLI_coeFn (Λ₁ Λ₂ : QPFTParams)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(preChirpLI Λ₁ Λ₂ f) =ᵐ[volume] chirpMod Λ₁ Λ₂ f :=
  (phaseMulLI_coeFn _ _ _ _ _ _ f).trans
    (Eventually.of_forall fun t ↦ (chirpMod_apply Λ₁ Λ₂ f t).symm)

private lemma preChirpLI_symm_coeFn (Λ₁ Λ₂ : QPFTParams)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((preChirpLI Λ₁ Λ₂).symm g) =ᵐ[volume] fun t ↦
      star (NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI)) * g t *
        star (NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)) :=
  phaseMulLI_symm_coeFn _ _ _ _ _ _ g

private noncomputable def postChirpLI (Λ₁ Λ₂ : QPFTParams) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  phaseMulLI
    (fun ξ ↦ NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI))
    (fun ξ ↦ NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ))
    (continuous_exp_smul_quatI'.comp (continuous_coordQuad' Λ₁.C Λ₁.E 0))
    (continuous_exp_smul_quatJ'.comp (continuous_coordQuad' Λ₂.C Λ₂.E 1))
    (fun _ ↦ Quaternion.norm_exp_smul_quatI _) (fun _ ↦ Quaternion.norm_exp_smul_quatJ _)

private lemma postChirpLI_coeFn (Λ₁ Λ₂ : QPFTParams)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(postChirpLI Λ₁ Λ₂ g) =ᵐ[volume] fun ξ ↦
      NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) * g ξ *
        NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ) :=
  phaseMulLI_coeFn _ _ _ _ _ _ g

private lemma postChirpLI_symm_coeFn (Λ₁ Λ₂ : QPFTParams)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((postChirpLI Λ₁ Λ₂).symm g) =ᵐ[volume] fun ξ ↦
      star (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI)) * g ξ *
        star (NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ)) :=
  phaseMulLI_symm_coeFn _ _ _ _ _ _ g

/-- The `L²` QQPFT as a continuous `ℝ`-linear equivalence
`Lp ℍ 2 volume ≃L[ℝ] Lp ℍ 2 volume` when `Λ₁.B ≠ 0` and `Λ₂.B ≠ 0`. -/
def qqpftL2Equiv (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have ha : Λ₁.B / (2 * Real.pi) ≠ 0 := div_ne_zero hB₁ hpi
  have hb : Λ₂.B / (2 * Real.pi) ≠ 0 := div_ne_zero hB₂ hpi
  have hc : (1 / (2 * Real.pi) : ℝ) ≠ 0 := one_div_ne_zero hpi
  (((preChirpLI Λ₁ Λ₂).toContinuousLinearEquiv.trans
    Quaternion.twoSidedQFTL2.toContinuousLinearEquiv).trans
    (coordScaleCLE (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ha hb)).trans
    ((postChirpLI Λ₁ Λ₂).toContinuousLinearEquiv.trans (smulCLE (1 / (2 * Real.pi)) hc))

/-- The bounded `L²` extension of the two-sided QQPFT
`qqpftL2 Λ₁ Λ₂ hB₁ hB₂ : Lp ℍ 2 volume →L[ℝ] Lp ℍ 2 volume`. -/
def qqpftL2 (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).toContinuousLinearMap

/-- The bounded `L²` inverse QQPFT
`qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ : Lp ℍ 2 volume →L[ℝ] Lp ℍ 2 volume`. -/
def qqpftL2Inv (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).symm.toContinuousLinearMap

theorem qqpftL2_def (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) :
    qqpftL2 Λ₁ Λ₂ hB₁ hB₂ = (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).toContinuousLinearMap := (rfl)

theorem qqpftL2Inv_def (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) :
    qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ = (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).symm.toContinuousLinearMap := (rfl)

@[simp] theorem qqpftL2_apply (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f = qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂ f := (rfl)

@[simp] theorem qqpftL2Inv_apply (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ g = (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).symm g := (rfl)

/-- Left inverse identity `qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f) = f`. -/
theorem qqpftL2_symm_qqpftL2 (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f) = f :=
  (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).symm_apply_apply f

/-- Right inverse identity `qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ g) = g`. -/
theorem qqpftL2_qqpftL2Inv (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ g) = g :=
  (qqpftL2Equiv Λ₁ Λ₂ hB₁ hB₂).apply_symm_apply g

private lemma qqpftL2_apply_eq (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f =
      (1 / (2 * Real.pi) : ℝ) •
        postChirpLI Λ₁ Λ₂
          (coordScaleCLE (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi))
            (div_ne_zero hB₁ (by positivity)) (div_ne_zero hB₂ (by positivity))
            (Quaternion.twoSidedQFTL2 (preChirpLI Λ₁ Λ₂ f))) := rfl

private lemma qqpftL2Inv_apply_eq (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ g =
      (preChirpLI Λ₁ Λ₂).symm
        (Quaternion.twoSidedQFTL2.symm
          ((coordScaleCLE (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi))
            (div_ne_zero hB₁ (by positivity)) (div_ne_zero hB₂ (by positivity))).symm
            ((postChirpLI Λ₁ Λ₂).symm ((1 / (2 * Real.pi) : ℝ)⁻¹ • g)))) := rfl

private lemma qqpftFun_eq_smul_twoSidedQFT_coordScale (Λ₁ Λ₂ : QPFTParams)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    qqpftFun Λ₁ Λ₂ f ξ =
      (1 / (2 * Real.pi) : ℝ) •
        (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) *
          Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
            (coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ) *
          NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ)) := by
  rw [qqpftFun_eq_chirp_unnormQFT, unnormQFT_eq_twoSidedQFT]
  have hsc : (WithLp.toLp 2
      ![(WithLp.toLp 2 ![Λ₁.B * ξ 0, Λ₂.B * ξ 1] : EuclideanSpace ℝ (Fin 2)) 0 / (2 * Real.pi),
        (WithLp.toLp 2 ![Λ₁.B * ξ 0, Λ₂.B * ξ 1] : EuclideanSpace ℝ (Fin 2)) 1 / (2 * Real.pi)] :
      EuclideanSpace ℝ (Fin 2)) =
      coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ := by
    ext i; fin_cases i
    · change Λ₁.B * ξ 0 / (2 * Real.pi) = Λ₁.B / (2 * Real.pi) * ξ 0; ring
    · change Λ₂.B * ξ 1 / (2 * Real.pi) = Λ₂.B / (2 * Real.pi) * ξ 1; ring
  rw [hsc, Quaternion.coe_mul_eq_smul, ← smul_mul_assoc, ← mul_smul_comm]

/-- On `L¹ ∩ L²`, `qqpftL2` agrees almost everywhere with `qqpftFun`. -/
theorem coeFn_qqpftL2_toLp (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (hf₂.toLp f)) =ᵐ[volume] qqpftFun Λ₁ Λ₂ f := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have ha : Λ₁.B / (2 * Real.pi) ≠ 0 := div_ne_zero hB₁ hpi
  have hb : Λ₂.B / (2 * Real.pi) ≠ 0 := div_ne_zero hB₂ hpi
  have hch₁ : Integrable (chirpMod Λ₁ Λ₂ f) volume := (integrable_chirpMod_iff Λ₁ Λ₂ f).2 hf₁
  have hch₂ : MemLp (chirpMod Λ₁ Λ₂ f) 2 volume := (memLp_chirpMod_iff Λ₁ Λ₂ f 2).2 hf₂
  have hpre : preChirpLI Λ₁ Λ₂ (hf₂.toLp f) = hch₂.toLp (chirpMod Λ₁ Λ₂ f) := by
    ext1
    filter_upwards [preChirpLI_coeFn Λ₁ Λ₂ (hf₂.toLp f), hf₂.coeFn_toLp, hch₂.coeFn_toLp]
      with t h1 h2 h3
    rw [h1, h3, chirpMod_def, chirpMod_def, h2]
  let g₁ := Quaternion.twoSidedQFTL2 (preChirpLI Λ₁ Λ₂ (hf₂.toLp f))
  let g₂ := coordScaleCLE (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ha hb g₁
  let g₃ := postChirpLI Λ₁ Λ₂ g₂
  have hg₁ : ⇑g₁ =ᵐ[volume] Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) := by
    have hqft := Quaternion.coeFn_twoSidedQFTL2_toLp hch₁ hch₂
    simpa only [g₁, hpre] using hqft
  have hg₂ : ⇑g₂ =ᵐ[volume]
      Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) ∘
        coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) := by
    filter_upwards [coordScaleCLE_coeFn (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ha hb g₁,
      (quasiMeasurePreserving_coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi))
        ha hb).ae_eq_comp hg₁] with ξ h1 h2
    exact h1.trans h2
  have hg₃ : ⇑g₃ =ᵐ[volume] fun ξ ↦
      NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) *
        Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
          (coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ) *
        NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ) := by
    filter_upwards [postChirpLI_coeFn Λ₁ Λ₂ g₂, hg₂] with ξ h1 h2
    rw [h1, h2, Function.comp_apply]
  rw [qqpftL2_apply_eq]
  filter_upwards [Lp.coeFn_smul (1 / (2 * Real.pi)) g₃, hg₃] with ξ hsm h3
  rw [hsm, Pi.smul_apply, h3, qqpftFun_eq_smul_twoSidedQFT_coordScale]

private lemma two_pi_ne_zero' : (2 * Real.pi : ℝ) ≠ 0 := by positivity

private lemma div_two_pi_ne_zero {x : ℝ} (hx : x ≠ 0) : x / (2 * Real.pi) ≠ 0 :=
  div_ne_zero hx two_pi_ne_zero'

private lemma abs_inv_div_two_pi_mul (B₁ B₂ : ℝ) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) :
    |(B₁ / (2 * Real.pi) * (B₂ / (2 * Real.pi)))⁻¹| = (2 * Real.pi) ^ 2 / |B₁ * B₂| := by
  have heq : (B₁ / (2 * Real.pi) * (B₂ / (2 * Real.pi)))⁻¹ = (2 * Real.pi) ^ 2 / (B₁ * B₂) := by
    field_simp [two_pi_ne_zero', hB₁, hB₂]
  rw [heq, abs_div, abs_of_pos (by positivity)]

private lemma qqpftInvFun_eq_chirp_twoSidedQFTInv (Λ₁ Λ₂ : QPFTParams)
    (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) (F : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    qqpftInvFun Λ₁ Λ₂ F t =
      NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
        Quaternion.twoSidedQFTInv
          (fun ω : EuclideanSpace ℝ (Fin 2) ↦
            (2 * Real.pi : ℝ) •
              (NormedSpace.exp
                  ((Λ₁.C * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                      (Λ₂.B / (2 * Real.pi))⁻¹ ω 0) ^ 2 +
                    Λ₁.E * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                      (Λ₂.B / (2 * Real.pi))⁻¹ ω 0)) •
                    Quaternion.quatI) *
                F (coordScale (Λ₁.B / (2 * Real.pi))⁻¹ (Λ₂.B / (2 * Real.pi))⁻¹ ω) *
                NormedSpace.exp
                  ((Λ₂.C * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                      (Λ₂.B / (2 * Real.pi))⁻¹ ω 1) ^ 2 +
                    Λ₂.E * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                      (Λ₂.B / (2 * Real.pi))⁻¹ ω 1)) •
                    Quaternion.quatJ))) t *
        NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) := by
  have ha := div_two_pi_ne_zero hB₁
  have hb := div_two_pi_ne_zero hB₂
  let a := Λ₁.B / (2 * Real.pi)
  let b := Λ₂.B / (2 * Real.pi)
  let G : EuclideanSpace ℝ (Fin 2) → ℍ := fun ω ↦
    NormedSpace.exp ((2 * Real.pi * t 0 * ω 0) • Quaternion.quatI) *
      ((2 * Real.pi : ℝ) •
        (NormedSpace.exp
            ((Λ₁.C * (coordScale a⁻¹ b⁻¹ ω 0) ^ 2 + Λ₁.E * (coordScale a⁻¹ b⁻¹ ω 0)) •
              Quaternion.quatI) *
          F (coordScale a⁻¹ b⁻¹ ω) *
          NormedSpace.exp
            ((Λ₂.C * (coordScale a⁻¹ b⁻¹ ω 1) ^ 2 + Λ₂.E * (coordScale a⁻¹ b⁻¹ ω 1)) •
              Quaternion.quatJ))) *
      NormedSpace.exp ((2 * Real.pi * t 1 * ω 1) • Quaternion.quatJ)
  rw [Quaternion.twoSidedQFTInv_def]
  have hG_int : (∫ ω : EuclideanSpace ℝ (Fin 2),
      NormedSpace.exp ((2 * Real.pi * t 0 * ω 0) • Quaternion.quatI) *
        ((2 * Real.pi : ℝ) •
          (NormedSpace.exp
              ((Λ₁.C * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                  (Λ₂.B / (2 * Real.pi))⁻¹ ω 0) ^ 2 +
                Λ₁.E * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                  (Λ₂.B / (2 * Real.pi))⁻¹ ω 0)) •
                Quaternion.quatI) *
            F (coordScale (Λ₁.B / (2 * Real.pi))⁻¹ (Λ₂.B / (2 * Real.pi))⁻¹ ω) *
            NormedSpace.exp
              ((Λ₂.C * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                  (Λ₂.B / (2 * Real.pi))⁻¹ ω 1) ^ 2 +
                Λ₂.E * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                  (Λ₂.B / (2 * Real.pi))⁻¹ ω 1)) •
                Quaternion.quatJ))) *
        NormedSpace.exp ((2 * Real.pi * t 1 * ω 1) • Quaternion.quatJ)) =
      |(a * b)⁻¹|⁻¹ • ∫ ξ, G (coordScale a b ξ) := by
    have h1 : (∫ ω : EuclideanSpace ℝ (Fin 2),
        NormedSpace.exp ((2 * Real.pi * t 0 * ω 0) • Quaternion.quatI) *
          ((2 * Real.pi : ℝ) •
            (NormedSpace.exp
                ((Λ₁.C * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                    (Λ₂.B / (2 * Real.pi))⁻¹ ω 0) ^ 2 +
                  Λ₁.E * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                    (Λ₂.B / (2 * Real.pi))⁻¹ ω 0)) •
                  Quaternion.quatI) *
              F (coordScale (Λ₁.B / (2 * Real.pi))⁻¹ (Λ₂.B / (2 * Real.pi))⁻¹ ω) *
              NormedSpace.exp
                ((Λ₂.C * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                    (Λ₂.B / (2 * Real.pi))⁻¹ ω 1) ^ 2 +
                  Λ₂.E * (coordScale (Λ₁.B / (2 * Real.pi))⁻¹
                    (Λ₂.B / (2 * Real.pi))⁻¹ ω 1)) •
                  Quaternion.quatJ))) *
          NormedSpace.exp ((2 * Real.pi * t 1 * ω 1) • Quaternion.quatJ)) =
        ∫ ω, G ω := by dsimp only [G, a, b]
    rw [h1, integral_comp_coordScale ha hb G, smul_smul,
      inv_mul_cancel₀ (abs_ne_zero.2 (inv_ne_zero (mul_ne_zero ha hb))), one_smul]
  rw [hG_int]
  dsimp only [G]
  rw [mul_smul_comm, smul_mul_assoc]
  have hab : |(a * b)⁻¹|⁻¹ = |Λ₁.B * Λ₂.B| * (1 / (2 * Real.pi) ^ 2) := by
    rw [show a = Λ₁.B / (2 * Real.pi) from rfl, show b = Λ₂.B / (2 * Real.pi) from rfl,
      abs_inv_div_two_pi_mul Λ₁.B Λ₂.B hB₁ hB₂, inv_div]
    field_simp [two_pi_ne_zero']
  have hsqrt : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) =
      1 / (2 * Real.pi) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  rw [qqpftInvFun_def, hab, mul_smul]
  congr 1; rw [← smul_mul_assoc, ← mul_smul_comm]
  have hsmul :
      ((1 / (2 * Real.pi) ^ 2 : ℝ) •
          ∫ ξ, NormedSpace.exp ((2 * Real.pi * t 0 * (coordScale a b ξ) 0) • Quaternion.quatI) *
            (2 * Real.pi) • (NormedSpace.exp
              ((Λ₁.C * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 0) ^ 2 +
                Λ₁.E * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 0)) • Quaternion.quatI) *
              F (coordScale a⁻¹ b⁻¹ (coordScale a b ξ)) *
              NormedSpace.exp
                ((Λ₂.C * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 1) ^ 2 +
                  Λ₂.E * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 1)) • Quaternion.quatJ)) *
            NormedSpace.exp ((2 * Real.pi * t 1 * (coordScale a b ξ) 1) • Quaternion.quatJ)) =
        ∫ ξ, (1 / (2 * Real.pi) ^ 2 : ℝ) •
          (NormedSpace.exp ((2 * Real.pi * t 0 * (coordScale a b ξ) 0) • Quaternion.quatI) *
            (2 * Real.pi) • (NormedSpace.exp
              ((Λ₁.C * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 0) ^ 2 +
                Λ₁.E * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 0)) • Quaternion.quatI) *
              F (coordScale a⁻¹ b⁻¹ (coordScale a b ξ)) *
              NormedSpace.exp
                ((Λ₂.C * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 1) ^ 2 +
                  Λ₂.E * (coordScale a⁻¹ b⁻¹ (coordScale a b ξ) 1)) • Quaternion.quatJ)) *
            NormedSpace.exp ((2 * Real.pi * t 1 * (coordScale a b ξ) 1) • Quaternion.quatJ)) :=
    (integral_smul (𝕜 := ℝ) (1 / (2 * Real.pi) ^ 2) _).symm
  rw [hsmul, ← integral_mul_left_right volume _ _
    (Quaternion.norm_exp_smul_quatI _) (Quaternion.norm_exp_smul_quatJ _)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [G]
  have hinv_id : coordScale a⁻¹ b⁻¹ (coordScale a b ξ) = ξ := by
    rw [coordScale_comp, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, coordScale_one_one]
  have h0 : 2 * Real.pi * t 0 * (coordScale a b ξ 0) = Λ₁.B * t 0 * ξ 0 := by
    rw [coordScale_apply_zero]; dsimp only [a]; field_simp [two_pi_ne_zero']
  have h1 : 2 * Real.pi * t 1 * (coordScale a b ξ 1) = Λ₂.B * t 1 * ξ 1 := by
    rw [coordScale_apply_one]; dsimp only [b]; field_simp [two_pi_ne_zero']
  rw [hinv_id, h0, h1, star_kernelI, star_kernelJ]
  have hcomb : (1 / (2 * Real.pi) ^ 2 : ℝ) * (2 * Real.pi) = 1 / (2 * Real.pi) := by
    field_simp [two_pi_ne_zero']
  rw [mul_smul_comm (2 * Real.pi), smul_mul_assoc (2 * Real.pi), smul_smul, hcomb,
    ← Quaternion.coe_mul_eq_smul (1 / (2 * Real.pi)), ← hsqrt, Quaternion.coe_mul]
  set t₀ : ℝ := t 0
  set t₁ : ℝ := t 1
  set ξ₀ : ℝ := ξ 0
  set ξ₁ : ℝ := ξ 1
  simp only [mul_assoc, coe_mul_comm']
  have hexpI :
      NormedSpace.exp
        ((Λ₁.A * t₀ ^ 2 + Λ₁.B * (t₀ * ξ₀) + Λ₁.C * ξ₀ ^ 2 + Λ₁.D * t₀ + Λ₁.E * ξ₀) •
          Quaternion.quatI) =
      NormedSpace.exp ((Λ₁.A * t₀ ^ 2 + Λ₁.D * t₀) • Quaternion.quatI) *
        (NormedSpace.exp ((Λ₁.B * (t₀ * ξ₀)) • Quaternion.quatI) *
          NormedSpace.exp ((Λ₁.C * ξ₀ ^ 2 + Λ₁.E * ξ₀) • Quaternion.quatI)) := by
    rw [← Quaternion.exp_smul_quatI_add, ← Quaternion.exp_smul_quatI_add]
    congr 2; ring
  have hexpJ :
      NormedSpace.exp
        ((Λ₂.A * t₁ ^ 2 + Λ₂.B * (t₁ * ξ₁) + Λ₂.C * ξ₁ ^ 2 + Λ₂.D * t₁ + Λ₂.E * ξ₁) •
          Quaternion.quatJ) =
      NormedSpace.exp ((Λ₂.C * ξ₁ ^ 2 + Λ₂.E * ξ₁) • Quaternion.quatJ) *
        (NormedSpace.exp ((Λ₂.B * (t₁ * ξ₁)) • Quaternion.quatJ) *
          NormedSpace.exp ((Λ₂.A * t₁ ^ 2 + Λ₂.D * t₁) • Quaternion.quatJ)) := by
    rw [← Quaternion.exp_smul_quatJ_add, ← Quaternion.exp_smul_quatJ_add]
    congr 2; ring
  rw [hexpI, hexpJ]
  simp only [mul_assoc]

/-- On `L¹ ∩ L²`, `qqpftL2Inv` agrees almost everywhere with `qqpftInvFun`. -/
theorem coeFn_qqpftL2Inv_toLp (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → ℍ} (hF₁ : Integrable F volume) (hF₂ : MemLp F 2 volume) :
    ⇑(qqpftL2Inv Λ₁ Λ₂ hB₁ hB₂ (hF₂.toLp F)) =ᵐ[volume] qqpftInvFun Λ₁ Λ₂ F := by
  have ha := div_two_pi_ne_zero hB₁
  have hb := div_two_pi_ne_zero hB₂
  let H₀ : EuclideanSpace ℝ (Fin 2) → ℍ := fun ξ ↦
    (2 * Real.pi : ℝ) •
      (star (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI)) *
        F ξ *
        star (NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ)))
  let G₀ : EuclideanSpace ℝ (Fin 2) → ℍ :=
    H₀ ∘ coordScale (Λ₁.B / (2 * Real.pi))⁻¹ (Λ₂.B / (2 * Real.pi))⁻¹
  have hcL' :=
    continuous_star.comp (continuous_exp_smul_quatI'.comp (continuous_coordQuad' Λ₁.C Λ₁.E 0))
  have hcR' :=
    continuous_star.comp (continuous_exp_smul_quatJ'.comp (continuous_coordQuad' Λ₂.C Λ₂.E 1))
  have hH₀₁ : Integrable H₀ volume := by
    refine ((hF₁.norm.const_mul (2 * Real.pi)).mono'
      (((hcL'.aestronglyMeasurable.mul hF₁.aestronglyMeasurable).mul
        hcR'.aestronglyMeasurable).fun_const_smul _)
      (Eventually.of_forall fun ξ ↦ ?_))
    dsimp only [H₀]
    simp only [norm_smul, norm_mul, Quaternion.norm_star, Quaternion.norm_exp_smul_quatI,
      Quaternion.norm_exp_smul_quatJ, one_mul, mul_one,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), le_rfl]
  have hH₀₂ : MemLp H₀ 2 volume := by
    refine ((hF₂.const_smul (2 * Real.pi)).of_le
      (((hcL'.aestronglyMeasurable.mul hF₂.aestronglyMeasurable).mul
        hcR'.aestronglyMeasurable).fun_const_smul _)
      (Eventually.of_forall fun ξ ↦ ?_))
    dsimp only [H₀]
    simp only [Pi.smul_apply, norm_smul, norm_mul, Quaternion.norm_star,
      Quaternion.norm_exp_smul_quatI, Quaternion.norm_exp_smul_quatJ, one_mul, mul_one, le_rfl]
  have hG₀₁ : Integrable G₀ volume :=
    (integrable_comp_coordScale_iff (inv_ne_zero ha) (inv_ne_zero hb) H₀).2 hH₀₁
  have hG₀₂ : MemLp G₀ 2 volume :=
    (memLp_comp_coordScale_iff (inv_ne_zero ha) (inv_ne_zero hb) H₀ 2).2 hH₀₂
  have hstep1 : (postChirpLI Λ₁ Λ₂).symm ((1 / (2 * Real.pi) : ℝ)⁻¹ • hF₂.toLp F) =
      hH₀₂.toLp H₀ := by
    ext1
    filter_upwards [postChirpLI_symm_coeFn Λ₁ Λ₂ ((1 / (2 * Real.pi) : ℝ)⁻¹ • hF₂.toLp F),
      Lp.coeFn_smul (1 / (2 * Real.pi) : ℝ)⁻¹ (hF₂.toLp F),
      hF₂.coeFn_toLp, hH₀₂.coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, h4, h2, Pi.smul_apply, h3, one_div, inv_inv]
    dsimp only [H₀]; rw [mul_smul_comm, smul_mul_assoc]
  have hstep2 : (coordScaleCLE (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ha hb).symm
      (hH₀₂.toLp H₀) = hG₀₂.toLp G₀ := by
    ext1
    filter_upwards [coordScaleCLE_symm_coeFn (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ha hb
        (hH₀₂.toLp H₀),
      (quasiMeasurePreserving_coordScale (Λ₁.B / (2 * Real.pi))⁻¹ (Λ₂.B / (2 * Real.pi))⁻¹
        (inv_ne_zero ha) (inv_ne_zero hb)).ae_eq_comp hH₀₂.coeFn_toLp,
      hG₀₂.coeFn_toLp] with ω h1 h2 h3
    rw [h1, Function.comp_apply]; rw [Function.comp_apply] at h2
    rw [h2, h3]
  rw [qqpftL2Inv_apply_eq, hstep1, hstep2]
  filter_upwards [preChirpLI_symm_coeFn Λ₁ Λ₂ (Quaternion.twoSidedQFTL2.symm (hG₀₂.toLp G₀)),
    Quaternion.coeFn_twoSidedQFTL2_symm_toLp hG₀₁ hG₀₂] with t h1 h2
  rw [h1, h2, qqpftInvFun_eq_chirp_twoSidedQFTInv Λ₁ Λ₂ hB₁ hB₂ F t]
  simp only [← Quaternion.exp_smul_quatI_neg, ← Quaternion.exp_smul_quatJ_neg, neg_neg]
  congr 2; congr 1
  funext ω
  dsimp only [G₀, H₀, Function.comp_apply]
  simp only [← Quaternion.exp_smul_quatI_neg, ← Quaternion.exp_smul_quatJ_neg, neg_neg]

private lemma integrable_twoSidedQFT_chirpMod (Λ₁ Λ₂ : QPFTParams)
    (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hF : Integrable (qqpftFun Λ₁ Λ₂ f) volume) :
    Integrable (Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)) volume := by
  have ha := div_two_pi_ne_zero hB₁
  have hb := div_two_pi_ne_zero hB₂
  have h1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
        (coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ)) volume := by
    have hsc_eq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
          (coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ)) =
        fun ξ ↦ (2 * Real.pi : ℝ) •
          (star (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI)) *
            qqpftFun Λ₁ Λ₂ f ξ *
            star (NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ))) := by
      funext ξ
      rw [qqpftFun_eq_smul_twoSidedQFT_coordScale]
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_one_div_cancel two_pi_ne_zero', one_smul]
      calc Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
              (coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ)
          = (star (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI)) *
              NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI)) *
              Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
                (coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ) *
              (NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ) *
                star (NormedSpace.exp
                  (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ))) := by
            rw [star_mul_exp_smul_quatI', exp_smul_quatJ_mul_star', one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [hsc_eq]
    have hcL' :=
      continuous_star.comp (continuous_exp_smul_quatI'.comp (continuous_coordQuad' Λ₁.C Λ₁.E 0))
    have hcR' :=
      continuous_star.comp (continuous_exp_smul_quatJ'.comp (continuous_coordQuad' Λ₂.C Λ₂.E 1))
    refine (hF.norm.const_mul (2 * Real.pi)).mono'
      (((hcL'.aestronglyMeasurable.mul hF.aestronglyMeasurable).mul
        hcR'.aestronglyMeasurable).fun_const_smul _)
      (Eventually.of_forall fun ξ ↦ ?_)
    simp only [norm_smul, norm_mul, Quaternion.norm_star, Quaternion.norm_exp_smul_quatI,
      Quaternion.norm_exp_smul_quatJ, one_mul, mul_one,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), le_rfl]
  exact (integrable_comp_coordScale_iff ha hb (Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f))).1 h1

private lemma qqpftInvFun_qqpftFun_eq_chirp_qftInv_qft (Λ₁ Λ₂ : QPFTParams)
    (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    qqpftInvFun Λ₁ Λ₂ (qqpftFun Λ₁ Λ₂ f) t =
      NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
        Quaternion.twoSidedQFTInv (Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)) t *
        NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) := by
  have ha := div_two_pi_ne_zero hB₁
  have hb := div_two_pi_ne_zero hB₂
  rw [qqpftInvFun_eq_chirp_twoSidedQFTInv Λ₁ Λ₂ hB₁ hB₂ (qqpftFun Λ₁ Λ₂ f) t]
  congr 2; congr 1; funext ω
  set ξ := coordScale (Λ₁.B / (2 * Real.pi))⁻¹ (Λ₂.B / (2 * Real.pi))⁻¹ ω
  have hω : coordScale (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ξ = ω := by
    dsimp only [ξ]
    rw [coordScale_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, coordScale_one_one]
  rw [qqpftFun_eq_smul_twoSidedQFT_coordScale]
  have hL : NormedSpace.exp ((Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) *
      (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI) *
        Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) ω) =
      Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) ω :=
    exp_I_neg_mul' (Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) _
  have hR : (Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) ω *
      NormedSpace.exp (-(Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ)) *
      NormedSpace.exp ((Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) • Quaternion.quatJ) =
      Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) ω :=
    mul_exp_J_neg' (Λ₂.C * (ξ 1) ^ 2 + Λ₂.E * (ξ 1)) _
  rw [hω, mul_smul_comm, smul_mul_assoc, smul_smul, mul_one_div_cancel two_pi_ne_zero', one_smul,
    mul_assoc (NormedSpace.exp _), mul_assoc (NormedSpace.exp _),
    mul_assoc (NormedSpace.exp (-(Λ₁.C * (ξ 0) ^ 2 + Λ₁.E * (ξ 0)) • Quaternion.quatI)), hR, hL]

/-- **Almost-everywhere inversion** for the two-sided QQPFT on integrable functions with
integrable transform. -/
theorem qqpftInvFun_qqpftFun_ae (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (hF : Integrable (qqpftFun Λ₁ Λ₂ f) volume) :
    qqpftInvFun Λ₁ Λ₂ (qqpftFun Λ₁ Λ₂ f) =ᵐ[volume] f := by
  have hch : Integrable (chirpMod Λ₁ Λ₂ f) volume := (integrable_chirpMod_iff Λ₁ Λ₂ f).2 hf
  have hqft_int := integrable_twoSidedQFT_chirpMod Λ₁ Λ₂ hB₁ hB₂ hF
  filter_upwards [Quaternion.twoSidedQFTInv_twoSidedQFT_ae hch hqft_int] with t ht
  rw [qqpftInvFun_qqpftFun_eq_chirp_qftInv_qft Λ₁ Λ₂ hB₁ hB₂ f t, ht, ← demodChirp_def,
    demodChirp_chirpMod]

/-- **Pointwise inversion** for the two-sided QQPFT on continuous integrable functions with
integrable transform. -/
theorem qqpftInvFun_qqpftFun_of_continuous (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (qqpftFun Λ₁ Λ₂ f) volume) (t : EuclideanSpace ℝ (Fin 2)) :
    qqpftInvFun Λ₁ Λ₂ (qqpftFun Λ₁ Λ₂ f) t = f t := by
  have hch : Integrable (chirpMod Λ₁ Λ₂ f) volume := (integrable_chirpMod_iff Λ₁ Λ₂ f).2 hf
  have hch_cont : Continuous (chirpMod Λ₁ Λ₂ f) := by
    rw [funext (chirpMod_apply Λ₁ Λ₂ f)]
    exact ((continuous_exp_smul_quatI'.comp (continuous_coordQuad' Λ₁.A Λ₁.D 0)).mul hcont).mul
      (continuous_exp_smul_quatJ'.comp (continuous_coordQuad' Λ₂.A Λ₂.D 1))
  have hqft_int := integrable_twoSidedQFT_chirpMod Λ₁ Λ₂ hB₁ hB₂ hF
  rw [qqpftInvFun_qqpftFun_eq_chirp_qftInv_qft Λ₁ Λ₂ hB₁ hB₂ f t,
    Quaternion.twoSidedQFTInv_twoSidedQFT_of_continuous hch_cont hch hqft_int t,
    ← demodChirp_def, demodChirp_chirpMod]

/-- **Parseval's norm-squared identity on `L²`**:
`‖f‖ ^ 2 = |Λ₁.B * Λ₂.B| * ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f‖ ^ 2`. -/
theorem norm_sq_qqpftL2 (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖f‖ ^ 2 = |Λ₁.B * Λ₂.B| * ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f‖ ^ 2 := by
  have ha := div_two_pi_ne_zero hB₁
  have hb := div_two_pi_ne_zero hB₂
  let g₁ := Quaternion.twoSidedQFTL2 (preChirpLI Λ₁ Λ₂ f)
  let g₂ := coordScaleCLE (Λ₁.B / (2 * Real.pi)) (Λ₂.B / (2 * Real.pi)) ha hb g₁
  let g₃ := postChirpLI Λ₁ Λ₂ g₂
  have hnorm_g₁ : ‖g₁‖ = ‖f‖ := by
    rw [Quaternion.norm_twoSidedQFTL2, (preChirpLI Λ₁ Λ₂).norm_map]
  have hnorm_g₂ : ‖g₂‖ =
      |(Λ₁.B / (2 * Real.pi) * (Λ₂.B / (2 * Real.pi)))⁻¹| ^ (1 / (2 : ℝ)) * ‖f‖ := by
    rw [norm_coordScaleCLE, hnorm_g₁]
  have hnorm_g₃ : ‖g₃‖ =
      |(Λ₁.B / (2 * Real.pi) * (Λ₂.B / (2 * Real.pi)))⁻¹| ^ (1 / (2 : ℝ)) * ‖f‖ := by
    rw [(postChirpLI Λ₁ Λ₂).norm_map, hnorm_g₂]
  have hnorm_qq : ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f‖ = (1 / (2 * Real.pi)) * ‖g₃‖ := by
    change ‖(1 / (2 * Real.pi) : ℝ) • g₃‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hhalf : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
  rw [hnorm_qq, hnorm_g₃, mul_pow, mul_pow,
    ← Real.rpow_two (|(Λ₁.B / (2 * Real.pi) * (Λ₂.B / (2 * Real.pi)))⁻¹| ^ (1 / (2 : ℝ))),
    ← Real.rpow_mul (abs_nonneg _), hhalf, Real.rpow_one]
  have hBne : |Λ₁.B * Λ₂.B| ≠ 0 := abs_ne_zero.2 (mul_ne_zero hB₁ hB₂)
  rw [abs_inv_div_two_pi_mul Λ₁.B Λ₂.B hB₁ hB₂]
  field_simp [two_pi_ne_zero', hBne]

/-- **Parseval's inner product formula on `L²`**:
`realQuatInner f g =`
`|Λ₁.B * Λ₂.B| * realQuatInner (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f) (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g)`. -/
theorem parseval_qqpftL2 (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (f g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    realQuatInner f g =
      |Λ₁.B * Λ₂.B| * realQuatInner (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f) (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g) := by
  have h1 : 4 * realQuatInner f g = ‖f + g‖ ^ 2 - ‖f - g‖ ^ 2 :=
    four_mul_realQuatInner_lp f g
  have h2 : 4 * realQuatInner (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f) (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g) =
      ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f + qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 -
        ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f - qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 :=
    four_mul_realQuatInner_lp _ _
  have hadd : ‖f + g‖ ^ 2 =
      |Λ₁.B * Λ₂.B| * ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f + qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 := by
    rw [← map_add (qqpftL2 Λ₁ Λ₂ hB₁ hB₂) f g]
    exact norm_sq_qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (f + g)
  have hsub : ‖f - g‖ ^ 2 =
      |Λ₁.B * Λ₂.B| * ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f - qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 := by
    rw [← map_sub (qqpftL2 Λ₁ Λ₂ hB₁ hB₂) f g]
    exact norm_sq_qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (f - g)
  have h4 : 4 * realQuatInner f g =
      4 * (|Λ₁.B * Λ₂.B| * realQuatInner (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f)
        (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g)) := by
    calc 4 * realQuatInner f g = ‖f + g‖ ^ 2 - ‖f - g‖ ^ 2 := h1
      _ = |Λ₁.B * Λ₂.B| * ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f + qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 -
            |Λ₁.B * Λ₂.B| * ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f - qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 := by
          rw [hadd, hsub]
      _ = |Λ₁.B * Λ₂.B| * (‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f + qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2 -
            ‖qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f - qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g‖ ^ 2) := by ring
      _ = |Λ₁.B * Λ₂.B| * (4 * realQuatInner (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f)
            (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g)) := by rw [← h2]
      _ = 4 * (|Λ₁.B * Λ₂.B| * realQuatInner (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ f)
            (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ g)) := by ring
  linarith

/-- On `L¹ ∩ L²`, `qqpftFun Λ₁ Λ₂ f` lies in `L²`. -/
theorem memLp_qqpftFun_two (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (qqpftFun Λ₁ Λ₂ f) 2 volume :=
  (Lp.memLp (qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (hf₂.toLp f))).ae_eq
    (coeFn_qqpftL2_toLp Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂)

/-- **Parseval's inner product formula on `L¹ ∩ L²`**:
`realQuatInner f g = |Λ₁.B * Λ₂.B| * realQuatInner (qqpftFun Λ₁ Λ₂ f) (qqpftFun Λ₁ Λ₂ g)`. -/
theorem parseval_qqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    realQuatInner f g =
      |Λ₁.B * Λ₂.B| * realQuatInner (qqpftFun Λ₁ Λ₂ f) (qqpftFun Λ₁ Λ₂ g) := by
  rw [realQuatInner_congr_ae hf₂.coeFn_toLp.symm hg₂.coeFn_toLp.symm,
    parseval_qqpftL2 Λ₁ Λ₂ hB₁ hB₂ (hf₂.toLp f) (hg₂.toLp g),
    realQuatInner_congr_ae (coeFn_qqpftL2_toLp Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂)
      (coeFn_qqpftL2_toLp Λ₁ Λ₂ hB₁ hB₂ hg₁ hg₂)]

/-- **Parseval's energy identity on `L¹ ∩ L²`**:
`∫ t, ‖f t‖ ^ 2 = |Λ₁.B * Λ₂.B| * ∫ ξ, ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2`. -/
theorem norm_sq_qqpftFun (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 =
      |Λ₁.B * Λ₂.B| * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2 := by
  rw [← realQuatInner_self_eq_integral_norm_sq, ← realQuatInner_self_eq_integral_norm_sq]
  exact parseval_qqpftFun Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂ hf₁ hf₂

end Papers.arxiv_2204_09017
