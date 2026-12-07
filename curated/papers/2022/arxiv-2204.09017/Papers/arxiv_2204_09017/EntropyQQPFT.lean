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
public import PaperLib.Analysis.Fourier.SharpHausdorffYoung.Quaternion

/-!
# Sharp Hausdorff–Young Inequality and Entropy Uncertainty Principles for QQPFT

This module formalizes Sections 3.1 (Theorem 3.1) and 3.2 (Definition 3.2, Theorem 3.3, and the
limiting Shannon entropy remark) of Bivek Gupta and Amit K. Verma, *Short time quaternion quadratic
phase Fourier transform and its uncertainty principles* (`arXiv:2204.09017v1`).

## Main declarations

* `Papers.arxiv_2204_09017.eLpNorm_qqpftFun_le`,
  `Papers.arxiv_2204_09017.rpow_integral_norm_qqpftFun_le`: sharp Hausdorff–Young inequality for
  the two-sided Quaternion Quadratic Phase Fourier Transform (Theorem 3.1, `\eqref{P5eqn18}`).
* `Papers.arxiv_2204_09017.eLpNorm_qqpftFun_gaussian_eq`: exact chirp-modulated quaternionic
  Gaussian extremizer showing sharpness of Theorem 3.1 for all `1 ≤ p ≤ 2`.
* `Papers.arxiv_2204_09017.renyiEntropy`, `Papers.arxiv_2204_09017.shannonEntropy`: Rényi
  and Shannon differential entropies on `EuclideanSpace ℝ (Fin n)` (Definition 3.2,
  `\eqref{P5eqn21}`–`\eqref{P5eqn22}`).
* `Papers.arxiv_2204_09017.renyiEntropy_qqpft_ge`: Rényi entropy uncertainty principle for
  QQPFT (Theorem 3.3, `\eqref{P5eqn27}`).
* `Papers.arxiv_2204_09017.shannonEntropy_qqpft_ge`: Shannon entropy uncertainty principle for
  QQPFT obtained as the `α → 1⁻` limit (Remark `\eqref{P5eqn28}`).

## Source correspondence

Corresponds to `QPQWFT_Bivek_5th_Paper.tex` (`arXiv:2204.09017v1`),
Sections 3.1 and 3.2:
* Theorem 3.1 (`\label{P5Theo3.1}`, `\eqref{P5eqn18}`): `eLpNorm_qqpftFun_le`,
  `rpow_integral_norm_qqpftFun_le`, `eLpNorm_qqpftFun_gaussian_eq`.
* Definition 3.2 (`\label{P5Defn3.2}`, `\eqref{P5eqn21}`–`\eqref{P5eqn22}`): `renyiEntropy`,
  `shannonEntropy`.
* Theorem 3.3 (`\label{P5Theo3.3}`, `\eqref{P5eqn27}`): `renyiEntropy_qqpft_ge`.
* Remark (`\eqref{P5eqn28}`): `shannonEntropy_qqpft_ge`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion ENNReal

namespace Papers.arxiv_2204_09017

/-! ### 1. Sharp Hausdorff–Young Inequality for the Two-Sided QQPFT (Theorem 3.1) -/

private lemma toReal_inv_add_conjExponent_toReal_inv {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    p.toReal⁻¹ + p.conjExponent.toReal⁻¹ = 1 := by
  rcases hp₁.eq_or_lt with rfl | hp₁'
  · have hq : (1 : ℝ≥0∞).conjExponent = ∞ :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    simp [hq]
  · have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
    have hp_real_1 : 1 < p.toReal := by
      have : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_ne_top hp₁'
      simpa using this
    have : Fact (1 ≤ p) := ⟨hp₁⟩
    have hconj : p.toReal.HolderConjugate p.conjExponent.toReal :=
      ENNReal.HolderConjugate.toReal hp_real_1
    exact hconj.inv_add_inv_eq_one

private lemma conjExponent_ofReal_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q := by
  refine ENNReal.HolderConjugate.conjExponent_eq (h := ⟨?_⟩)
  rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.2 hpq.pos.le) (inv_nonneg.2 hpq.symm.pos.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  simp

private lemma qqpft_hy_const_eq (B₁ B₂ : ℝ) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    (1 / (2 * Real.pi)) *
        |((B₁ / (2 * Real.pi)) * (B₂ / (2 * Real.pi)))⁻¹| ^ p.conjExponent.toReal⁻¹ *
        MeasureTheory.becknerYoungConst p.toReal ^ 2 =
      (2 * Real.pi) ^ (1 / p.conjExponent.toReal - 1 / p.toReal) *
        MeasureTheory.becknerYoungConst p.toReal ^ 2 /
        |B₁ * B₂| ^ (1 / p.conjExponent.toReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hB : 0 < |B₁ * B₂| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  set r : ℝ := p.conjExponent.toReal⁻¹
  have hr_eq : 1 / p.conjExponent.toReal = r := one_div _
  have hab : |((B₁ / (2 * Real.pi)) * (B₂ / (2 * Real.pi)))⁻¹| =
      (2 * Real.pi) ^ 2 / |B₁ * B₂| := by
    have heq : ((B₁ / (2 * Real.pi)) * (B₂ / (2 * Real.pi)))⁻¹ =
        (2 * Real.pi) ^ 2 / (B₁ * B₂) := by
      field_simp [hpi.ne', hB₁, hB₂]
    rw [heq, abs_div, abs_of_pos (by positivity)]
  have hexp : 2 * r - 1 = r - 1 / p.toReal := by
    have hsum : p.toReal⁻¹ + p.conjExponent.toReal⁻¹ = 1 :=
      toReal_inv_add_conjExponent_toReal_inv hp₁ hp₂
    simp only [one_div] at hsum ⊢
    dsimp only [r]
    linarith
  rw [hab, hr_eq, Real.div_rpow (by positivity) hB.le,
    ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul hpi.le]
  have hpi_pow : (1 / (2 * Real.pi)) * ((2 * Real.pi) ^ ((2 : ℕ) * r)) =
      (2 * Real.pi) ^ (r - 1 / p.toReal) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hpi, ← hexp]
    congr 1; push_cast; ring
  calc (1 / (2 * Real.pi)) * ((2 * Real.pi) ^ ((2 : ℕ) * r) / |B₁ * B₂| ^ r) *
        MeasureTheory.becknerYoungConst p.toReal ^ 2
      = ((1 / (2 * Real.pi)) * (2 * Real.pi) ^ ((2 : ℕ) * r)) *
          MeasureTheory.becknerYoungConst p.toReal ^ 2 / |B₁ * B₂| ^ r := by ring
    _ = (2 * Real.pi) ^ (r - 1 / p.toReal) *
          MeasureTheory.becknerYoungConst p.toReal ^ 2 / |B₁ * B₂| ^ r := by rw [hpi_pow]

/-- **Sharp Hausdorff–Young inequality for the two-sided QQPFT (`eLpNorm` form)**
(Theorem 3.1, `\eqref{P5eqn18}`): for every `1 ≤ p ≤ 2` and every `f ∈ L¹(ℝ², ℍ)`,
`eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal ((2 * π)^(1/q - 1/p) * becknerYoungConst p ^ 2 / |B₁ B₂|^(1/q)) *`
`eLpNorm f p volume`. -/
theorem eLpNorm_qqpftFun_le (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p.conjExponent.toReal - 1 / p.toReal) *
        MeasureTheory.becknerYoungConst p.toReal ^ 2 /
        |Λ₁.B * Λ₂.B| ^ (1 / p.conjExponent.toReal)) * eLpNorm f p volume := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  let a := Λ₁.B / (2 * Real.pi)
  let b := Λ₂.B / (2 * Real.pi)
  have ha : a ≠ 0 := div_ne_zero hB₁ hpi
  have hb : b ≠ 0 := div_ne_zero hB₂ hpi
  let g := Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f)
  have hch : Integrable (chirpMod Λ₁ Λ₂ f) volume := (integrable_chirpMod_iff Λ₁ Λ₂ f).2 hf
  have haesm1 : AEStronglyMeasurable (qqpftFun Λ₁ Λ₂ f) volume :=
    (continuous_qqpftFun Λ₁ Λ₂ hf).aestronglyMeasurable
  have haesm2 : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (1 / (2 * Real.pi)) * ‖g (coordScale a b ξ)‖) volume :=
    (continuous_const.mul ((Quaternion.continuous_twoSidedQFT hch).comp
      (continuous_coordScale a b)).norm).aestronglyMeasurable
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖qqpftFun Λ₁ Λ₂ f ξ‖ = ‖(1 / (2 * Real.pi)) * ‖g (coordScale a b ξ)‖‖ := by
    intro ξ
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
      norm_qqpftFun_eq_norm_twoSidedQFT, coordScale_def]
    congr 3
    ext i
    fin_cases i <;> simp [a, b] <;> ring
  have hstep1 : eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume =
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        (ENNReal.ofReal |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ *
          eLpNorm g p.conjExponent volume) := by
    calc eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume
        = eLpNorm (fun ξ ↦ (1 / (2 * Real.pi)) * ‖g (coordScale a b ξ)‖)
            p.conjExponent volume :=
          eLpNorm_congr_norm_ae haesm1 haesm2 (ae_of_all _ hpt)
      _ = ENNReal.ofReal (1 / (2 * Real.pi)) *
            eLpNorm (g ∘ coordScale a b) p.conjExponent volume := by
          rw [show (fun ξ ↦ (1 / (2 * Real.pi)) * ‖g (coordScale a b ξ)‖) =
              (1 / (2 * Real.pi) : ℝ) • fun ξ ↦ ‖(g ∘ coordScale a b) ξ‖ from rfl,
            eLpNorm_const_smul, eLpNorm_norm]
          · congr 1
            rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
          · exact ((Quaternion.continuous_twoSidedQFT hch).comp
              (continuous_coordScale a b)).aestronglyMeasurable
      _ = ENNReal.ofReal (1 / (2 * Real.pi)) *
            (ENNReal.ofReal |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ *
              eLpNorm g p.conjExponent volume) := by
          rw [eLpNorm_comp_coordScale ha hb g p.conjExponent]
  have hstep2 : eLpNorm g p.conjExponent volume ≤
      ENNReal.ofReal (MeasureTheory.becknerYoungConst p.toReal ^ 2) * eLpNorm f p volume := by
    calc eLpNorm g p.conjExponent volume
        ≤ ENNReal.ofReal (MeasureTheory.becknerYoungConst p.toReal ^ 2) *
            eLpNorm (chirpMod Λ₁ Λ₂ f) p volume :=
          Quaternion.Integrable.eLpNorm_twoSidedQFT_le_becknerYoungConst hch hp₁ hp₂
      _ = ENNReal.ofReal (MeasureTheory.becknerYoungConst p.toReal ^ 2) *
            eLpNorm f p volume := by
          rw [eLpNorm_chirpMod]
  have hc_eq : ENNReal.ofReal (1 / (2 * Real.pi)) *
      (ENNReal.ofReal |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ *
        ENNReal.ofReal (MeasureTheory.becknerYoungConst p.toReal ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p.conjExponent.toReal - 1 / p.toReal) *
        MeasureTheory.becknerYoungConst p.toReal ^ 2 /
        |Λ₁.B * Λ₂.B| ^ (1 / p.conjExponent.toReal)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (inv_nonneg.2 ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    congr 1
    exact qqpft_hy_const_eq Λ₁.B Λ₂.B hB₁ hB₂ hp₁ hp₂
  calc eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume
      ≤ ENNReal.ofReal (1 / (2 * Real.pi)) *
          (ENNReal.ofReal |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ *
            (ENNReal.ofReal (MeasureTheory.becknerYoungConst p.toReal ^ 2) *
              eLpNorm f p volume)) := by
        rw [hstep1]; gcongr
    _ = (ENNReal.ofReal (1 / (2 * Real.pi)) *
          (ENNReal.ofReal |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ *
            ENNReal.ofReal (MeasureTheory.becknerYoungConst p.toReal ^ 2))) *
          eLpNorm f p volume := by ring
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (1 / p.conjExponent.toReal - 1 / p.toReal) *
          MeasureTheory.becknerYoungConst p.toReal ^ 2 /
          |Λ₁.B * Λ₂.B| ^ (1 / p.conjExponent.toReal)) * eLpNorm f p volume := by
        rw [hc_eq]

private lemma rpow_integral_norm_rpow_eq_toReal_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : AEStronglyMeasurable g volume) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ r) ^ (1 / r) =
      (eLpNorm g (ENNReal.ofReal r) volume).toReal := by
  have hr_ne_zero : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top hg, ENNReal.toReal_ofReal hr.le,
    one_div, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      (hg.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
  congr 2; refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]

/-- **Sharp Hausdorff–Young inequality for the two-sided QQPFT (`L^q` integral norm form)**
(Theorem 3.1, `\eqref{P5eqn18}`): for `1 < p ≤ 2`, `1/p + 1/q = 1`, and
`f ∈ L¹(ℝ², ℍ) ∩ L^p(ℝ², ℍ)`,
`(∫ ξ, ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ q) ^ (1/q) ≤`
`(2 * π)^(1/q - 1/p) * becknerYoungConst p ^ 2 / |B₁ B₂|^(1/q) * (∫ t, ‖f t‖ ^ p) ^ (1/p)`. -/
theorem rpow_integral_norm_qqpftFun_le (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hpq : p.HolderConjugate q)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ q) ^ (1 / q) ≤
      (2 * Real.pi) ^ (1 / q - 1 / p) * MeasureTheory.becknerYoungConst p ^ 2 /
        |Λ₁.B * Λ₂.B| ^ (1 / q) *
        (∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_enn1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₁.le
  have hp_enn2 : ENNReal.ofReal p ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp₂
  have hconj_enn : (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q :=
    conjExponent_ofReal_of_holderConjugate hpq
  have hmain := eLpNorm_qqpftFun_le Λ₁ Λ₂ hB₁ hB₂ hf₁ hp_enn1 hp_enn2
  rw [hconj_enn, ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le] at hmain
  set C : ℝ := (2 * Real.pi) ^ (1 / q - 1 / p) *
    MeasureTheory.becknerYoungConst p ^ 2 / |Λ₁.B * Λ₂.B| ^ (1 / q)
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
      (Real.rpow_nonneg hB.le _)
  have hmain_real : (eLpNorm (qqpftFun Λ₁ Λ₂ f) (ENNReal.ofReal q) volume).toReal ≤
      C * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp.eLpNorm_lt_top.ne) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at htoReal
  rwa [rpow_integral_norm_rpow_eq_toReal_eLpNorm hq_pos
        (continuous_qqpftFun Λ₁ Λ₂ hf₁).aestronglyMeasurable,
    rpow_integral_norm_rpow_eq_toReal_eLpNorm hp_pos hfp.aestronglyMeasurable]

/-- **Exact Gaussian extremizer for Theorem 3.1**: for any `q₀ : ℍ` and `1 ≤ p ≤ 2`, the
chirp-modulated anisotropic Gaussian
`t ↦ exp((A₁ t₀² + D₁ t₀) • i) * (exp(-π * ((t₀/a)² + (t₁/b)²)) * q₀) * exp((A₂ t₁² + D₂ t₁) • j)`
with `a = B₁ / (2π)`, `b = B₂ / (2π)` attains equality in `eLpNorm_qqpftFun_le`. -/
theorem eLpNorm_qqpftFun_gaussian_eq (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    (q₀ : ℍ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    let a := Λ₁.B / (2 * Real.pi)
    let b := Λ₂.B / (2 * Real.pi)
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦
      NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
        ((Real.exp (-Real.pi * ‖coordScale a⁻¹ b⁻¹ t‖ ^ 2) : ℍ) * q₀) *
        NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)
    eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p.conjExponent.toReal - 1 / p.toReal) *
        MeasureTheory.becknerYoungConst p.toReal ^ 2 /
        |Λ₁.B * Λ₂.B| ^ (1 / p.conjExponent.toReal)) * eLpNorm f p volume := by
  intro a b f
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have ha : a ≠ 0 := div_ne_zero hB₁ hpi
  have hb : b ≠ 0 := div_ne_zero hB₂ hpi
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦
    (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) * q₀
  have hch_eq : chirpMod Λ₁ Λ₂ f = g₀ ∘ coordScale a⁻¹ b⁻¹ := by
    funext t
    rw [chirpMod_def]
    dsimp only [f, g₀, Function.comp_apply]
    have hL : NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
        NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) = 1 := by
      rw [← Quaternion.exp_smul_quatI_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have hR : NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) *
        NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) = 1 := by
      rw [← Quaternion.exp_smul_quatJ_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    calc NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
          (NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
            ((Real.exp (-Real.pi * ‖coordScale a⁻¹ b⁻¹ t‖ ^ 2) : ℍ) * q₀) *
            NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)) *
          NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)
        = (NormedSpace.exp (-(Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI) *
            NormedSpace.exp ((Λ₁.A * (t 0) ^ 2 + Λ₁.D * (t 0)) • Quaternion.quatI)) *
            ((Real.exp (-Real.pi * ‖coordScale a⁻¹ b⁻¹ t‖ ^ 2) : ℍ) * q₀) *
          (NormedSpace.exp ((Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ) *
            NormedSpace.exp (-(Λ₂.A * (t 1) ^ 2 + Λ₂.D * (t 1)) • Quaternion.quatJ)) := by
          simp only [mul_assoc]
      _ = (Real.exp (-Real.pi * ‖coordScale a⁻¹ b⁻¹ t‖ ^ 2) : ℍ) * q₀ := by
          rw [hL, hR, one_mul, mul_one]
  have hg₀_int : Integrable g₀ volume := by
    have hC_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))
        volume := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos) 0 (0 : EuclideanSpace ℝ (Fin 2))
    refine (hC_int.norm.const_mul ‖q₀‖).mono'
      (((Quaternion.continuous_coe.comp
        (Real.continuous_exp.comp (by fun_prop))).mul continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [g₀]
    rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re, mul_comm]
  have hch_int : Integrable (chirpMod Λ₁ Λ₂ f) volume := by
    rw [hch_eq]
    exact (integrable_comp_coordScale_iff (inv_ne_zero ha) (inv_ne_zero hb) g₀).2 hg₀_int
  have hqft_scale : ∀ ω : EuclideanSpace ℝ (Fin 2),
      Quaternion.twoSidedQFT (chirpMod Λ₁ Λ₂ f) ω =
        |a * b| • Quaternion.twoSidedQFT g₀ (coordScale a b ω) := by
    intro ω
    rw [hch_eq, Quaternion.twoSidedQFT_def, Quaternion.twoSidedQFT_def]
    have hL_eq :
        (∫ x : EuclideanSpace ℝ (Fin 2),
          NormedSpace.exp (-(2 * Real.pi * x 0 * ω 0) • Quaternion.quatI) *
            (g₀ ∘ coordScale a⁻¹ b⁻¹) x *
            NormedSpace.exp (-(2 * Real.pi * x 1 * ω 1) • Quaternion.quatJ)) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          NormedSpace.exp (-(2 * Real.pi * (coordScale a⁻¹ b⁻¹ x) 0 * (coordScale a b ω) 0) •
            Quaternion.quatI) * g₀ (coordScale a⁻¹ b⁻¹ x) *
            NormedSpace.exp (-(2 * Real.pi * (coordScale a⁻¹ b⁻¹ x) 1 * (coordScale a b ω) 1) •
              Quaternion.quatJ) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [coordScale_apply_zero, coordScale_apply_one,
        coordScale_apply_zero, coordScale_apply_one]
      congr 1
      · congr 1; congr 1; congr 1; field_simp [ha, hb]
      · congr 1; congr 1; field_simp [ha, hb]
    have h1 := integral_comp_coordScale (inv_ne_zero ha) (inv_ne_zero hb)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        NormedSpace.exp (-(2 * Real.pi * x 0 * (coordScale a b ω) 0) • Quaternion.quatI) * g₀ x *
          NormedSpace.exp (-(2 * Real.pi * x 1 * (coordScale a b ω) 1) • Quaternion.quatJ))
    have hinv_ab : |(a⁻¹ * b⁻¹)⁻¹| = |a * b| := by
      have heq : (a⁻¹ * b⁻¹)⁻¹ = a * b := by field_simp [ha, hb]
      rw [heq]
    rw [hL_eq, h1, hinv_ab]
  have hqft_comp : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ‖qqpftFun Λ₁ Λ₂ f ξ‖ = ‖((1 / (2 * Real.pi)) * |a * b|) *
        ‖Quaternion.twoSidedQFT g₀ (coordScale (a ^ 2) (b ^ 2) ξ)‖‖ := by
    intro ξ
    rw [norm_qqpftFun_eq_norm_twoSidedQFT, hqft_scale, norm_smul,
      Real.norm_of_nonneg (abs_nonneg _),
      (Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.2 (by positivity))
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)))).symm,
      ← mul_assoc]
    congr 1
    rw [coordScale_def (a ^ 2) (b ^ 2), coordScale_def a b]
    congr 3
    ext i
    fin_cases i <;> simp [a, b] <;> ring
  have hf_int : Integrable f volume := (integrable_chirpMod_iff Λ₁ Λ₂ f).1 hch_int
  have haesm1 : AEStronglyMeasurable (qqpftFun Λ₁ Λ₂ f) volume :=
    (continuous_qqpftFun Λ₁ Λ₂ hf_int).aestronglyMeasurable
  have haesm2 : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((1 / (2 * Real.pi)) * |a * b|) *
          ‖Quaternion.twoSidedQFT g₀ (coordScale (a ^ 2) (b ^ 2) ξ)‖) volume :=
    (continuous_const.mul ((Quaternion.continuous_twoSidedQFT hg₀_int).comp
      (continuous_coordScale (a ^ 2) (b ^ 2))).norm).aestronglyMeasurable
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hlhs : eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume =
      ENNReal.ofReal ((1 / (2 * Real.pi)) * |a * b|) *
        (ENNReal.ofReal |((a ^ 2) * (b ^ 2))⁻¹| ^ p.conjExponent.toReal⁻¹ *
          eLpNorm (Quaternion.twoSidedQFT g₀) p.conjExponent volume) := by
    calc eLpNorm (qqpftFun Λ₁ Λ₂ f) p.conjExponent volume
        = eLpNorm (fun ξ ↦ ((1 / (2 * Real.pi)) * |a * b|) *
            ‖Quaternion.twoSidedQFT g₀ (coordScale (a ^ 2) (b ^ 2) ξ)‖)
            p.conjExponent volume :=
          eLpNorm_congr_norm_ae haesm1 haesm2 (ae_of_all _ hqft_comp)
      _ = ENNReal.ofReal ((1 / (2 * Real.pi)) * |a * b|) *
            eLpNorm (Quaternion.twoSidedQFT g₀ ∘ coordScale (a ^ 2) (b ^ 2))
              p.conjExponent volume := by
          rw [show (fun ξ ↦ ((1 / (2 * Real.pi)) * |a * b|) *
              ‖Quaternion.twoSidedQFT g₀ (coordScale (a ^ 2) (b ^ 2) ξ)‖) =
              ((1 / (2 * Real.pi)) * |a * b| : ℝ) •
                fun ξ ↦ ‖(Quaternion.twoSidedQFT g₀ ∘ coordScale (a ^ 2) (b ^ 2)) ξ‖ from rfl,
            eLpNorm_const_smul, eLpNorm_norm]
          · congr 1
            rw [Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
          · exact ((Quaternion.continuous_twoSidedQFT hg₀_int).comp
              (continuous_coordScale (a ^ 2) (b ^ 2))).aestronglyMeasurable
      _ = ENNReal.ofReal ((1 / (2 * Real.pi)) * |a * b|) *
            (ENNReal.ofReal |((a ^ 2) * (b ^ 2))⁻¹| ^ p.conjExponent.toReal⁻¹ *
              eLpNorm (Quaternion.twoSidedQFT g₀) p.conjExponent volume) := by
          rw [eLpNorm_comp_coordScale ha2 hb2 (Quaternion.twoSidedQFT g₀) p.conjExponent]
  have hrhs : eLpNorm f p volume =
      ENNReal.ofReal |(a⁻¹ * b⁻¹)⁻¹| ^ p.toReal⁻¹ * eLpNorm g₀ p volume := by
    rw [← eLpNorm_chirpMod Λ₁ Λ₂ f p, hch_eq,
      eLpNorm_comp_coordScale (inv_ne_zero ha) (inv_ne_zero hb) g₀ p]
  have hrpow1 : ENNReal.ofReal |((a ^ 2) * (b ^ 2))⁻¹| ^ p.conjExponent.toReal⁻¹ =
      ENNReal.ofReal (|((a ^ 2) * (b ^ 2))⁻¹| ^ p.conjExponent.toReal⁻¹) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hrpow2 : ENNReal.ofReal |(a⁻¹ * b⁻¹)⁻¹| ^ p.toReal⁻¹ =
      ENNReal.ofReal (|(a⁻¹ * b⁻¹)⁻¹| ^ p.toReal⁻¹) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (inv_nonneg.2 ENNReal.toReal_nonneg)
  rw [hlhs, hrhs, Quaternion.eLpNorm_twoSidedQFT_gaussian_eq q₀ hp₁ hp₂,
    ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [hrpow1, hrpow2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hab_pos : 0 < |a * b| := abs_pos.2 (mul_ne_zero ha hb)
  have h1 : |((a ^ 2) * (b ^ 2))⁻¹| = |a * b|⁻¹ ^ (2 : ℕ) := by
    have heq : ((a ^ 2) * (b ^ 2))⁻¹ = (a * b)⁻¹ ^ (2 : ℕ) := by ring
    rw [heq, abs_pow, abs_inv]
  have h2 : |(a⁻¹ * b⁻¹)⁻¹| = |a * b| := by
    have heq : (a⁻¹ * b⁻¹)⁻¹ = a * b := by field_simp [ha, hb]
    rw [heq]
  rw [h1, h2, ← Real.rpow_natCast (|a * b|⁻¹) 2, ← Real.rpow_mul (inv_nonneg.2 hab_pos.le)]
  have hsum : p.toReal⁻¹ + p.conjExponent.toReal⁻¹ = 1 :=
    toReal_inv_add_conjExponent_toReal_inv hp₁ hp₂
  have hexp_ab : 1 + (-((2 : ℕ) * p.conjExponent.toReal⁻¹)) =
      -p.conjExponent.toReal⁻¹ + p.toReal⁻¹ := by
    simp only [Nat.cast_ofNat]
    linarith
  have hab_combine :
      |a * b| * (|a * b|⁻¹ ^ ((2 : ℕ) * p.conjExponent.toReal⁻¹)) =
        |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ * |a * b| ^ p.toReal⁻¹ := by
    rw [Real.inv_rpow hab_pos.le, ← Real.rpow_neg hab_pos.le, abs_inv,
      Real.inv_rpow hab_pos.le, ← Real.rpow_neg hab_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one |a * b|]
    rw [← Real.rpow_add hab_pos, hexp_ab, Real.rpow_add hab_pos]
  calc ((1 / (2 * Real.pi)) * |a * b|) *
        (|a * b|⁻¹ ^ ((2 : ℕ) * p.conjExponent.toReal⁻¹)) *
        MeasureTheory.becknerYoungConst p.toReal ^ 2
      = (1 / (2 * Real.pi)) *
          (|a * b| * (|a * b|⁻¹ ^ ((2 : ℕ) * p.conjExponent.toReal⁻¹))) *
          MeasureTheory.becknerYoungConst p.toReal ^ 2 := by ring
    _ = ((1 / (2 * Real.pi)) * |(a * b)⁻¹| ^ p.conjExponent.toReal⁻¹ *
          MeasureTheory.becknerYoungConst p.toReal ^ 2) * |a * b| ^ p.toReal⁻¹ := by
        rw [hab_combine]; ring
    _ = (2 * Real.pi) ^ (1 / p.conjExponent.toReal - 1 / p.toReal) *
          MeasureTheory.becknerYoungConst p.toReal ^ 2 /
          |Λ₁.B * Λ₂.B| ^ (1 / p.conjExponent.toReal) * |a * b| ^ p.toReal⁻¹ := by
        rw [qqpft_hy_const_eq Λ₁.B Λ₂.B hB₁ hB₂ hp₁ hp₂]

/-! ### 2. Rényi and Shannon Entropies and Uncertainty Principles (Section 3.2) -/

/-- **Rényi entropy** of order `α` of a density `P : EuclideanSpace ℝ (Fin n) → ℝ`
(Definition 3.2, `\eqref{P5eqn21}`). -/
def renyiEntropy {n : ℕ} (α : ℝ) (P : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (1 / (1 - α)) * Real.log (∫ t, P t ^ α)

theorem renyiEntropy_def {n : ℕ} (α : ℝ) (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    renyiEntropy α P = (1 / (1 - α)) * Real.log (∫ t, P t ^ α) := (rfl)

/-- **Shannon differential entropy** of a density `P : EuclideanSpace ℝ (Fin n) → ℝ`
(Definition 3.2, `\eqref{P5eqn22}`). -/
def shannonEntropy {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  - ∫ t, P t * Real.log (P t)

theorem shannonEntropy_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) → ℝ) :
    shannonEntropy P = - ∫ t, P t * Real.log (P t) := (rfl)

private lemma memLp_of_integrable_and_memLp_two {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp₁
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f t‖ ^ p) volume := by
    refine (hf₁.norm.add (hf₂.integrable_norm_pow two_ne_zero)).mono'
      (hf₁.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases le_total ‖f t‖ 1 with hle | hge
    · have h1 : ‖f t‖ ^ p ≤ ‖f t‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge'
        (norm_nonneg _) hle zero_le_one hp₁
      rw [Real.rpow_one] at h1
      exact h1.trans (le_add_of_nonneg_right (sq_nonneg _))
    · have h2 : ‖f t‖ ^ p ≤ ‖f t‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge hp₂
      rw [Real.rpow_two] at h2
      exact h2.trans (le_add_of_nonneg_left (norm_nonneg _))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp_ne_top
    hf₁.aestronglyMeasurable]
  have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f t‖ₑ ^ (ENNReal.ofReal p).toReal) =
      fun t ↦ ‖‖f t‖ ^ p‖ₑ := by
    funext t
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [heq]
  exact hint.2

private lemma integral_norm_rpow_pos_of_integral_norm_sq_eq_one
    {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hunit : ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 = 1)
    {r : ℝ} (hr : 0 < r) (hint : Integrable (fun t ↦ ‖f t‖ ^ r) volume) :
    0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ r := by
  have hnn : 0 ≤ ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ r :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  rw [eq_comm, integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hint]
    at hzero
  have hsq_zero : (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f t‖ ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hzero] with t ht
    simp only [Pi.zero_apply] at ht ⊢
    have hft : ‖f t‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hr.ne').1 ht
    simp [hft]
  rw [integral_congr_ae hsq_zero] at hunit
  simp at hunit

/-- **Rényi entropy uncertainty principle for the two-sided QQPFT** (Theorem 3.3, sharp
constant): for a unit-energy signal `f ∈ L¹(ℝ², ℍ) ∩ L²(ℝ², ℍ)` and conjugate Rényi orders
`1/2 < α < 1`, `1/α + 1/β = 2`,
`H_α(|f|²) + H_β(|√|B₁ B₂| 𝒬 f|²) ≥ -log |B₁ B₂| + 2 log(2π) - (log(2α)/(1-α) + log(2β)/(1-β))`.
Equality holds for isotropic Gaussians; see `renyiEntropy_qqpft_ge_paper` for the weaker bound
with `- 2 log(2π)` printed in `\eqref{P5eqn27}`. -/
theorem renyiEntropy_qqpft_ge (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {α β : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) (hαβ : 1 / α + 1 / β = 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hunit : ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 = 1) :
    renyiEntropy α (fun t ↦ ‖f t‖ ^ 2) +
        renyiEntropy β (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ≥
      -Real.log |Λ₁.B * Λ₂.B| + 2 * Real.log (2 * Real.pi) -
        ((1 / (1 - α)) * Real.log (2 * α) + (1 / (1 - β)) * Real.log (2 * β)) := by
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα₂
  have hβ_pos : 0 < β := by
    have hinv : 1 / β = 2 - 1 / α := by linarith
    have hpos : 0 < 2 - 1 / α := by
      have : 1 / α < 2 := (div_lt_iff₀ hα_pos).2 (by linarith)
      linarith
    exact one_div_pos.1 (hinv ▸ hpos)
  have hβ_gt_one : 1 < β := by
    have hinv : 1 / β < 1 := by
      have : 1 < 1 / α := (one_lt_div hα_pos).2 hα₂
      linarith
    exact (div_lt_one hβ_pos).1 hinv
  have h1β_neg : 1 - β < 0 := sub_neg.2 hβ_gt_one
  set p : ℝ := 2 * α
  set q : ℝ := 2 * β
  have hp₁ : 1 < p := by dsimp only [p]; linarith
  have hp₂ : p ≤ 2 := by dsimp only [p]; linarith
  have hpq : p.HolderConjugate q := by
    have h1 : 1 / (2 * α) + 1 / (2 * β) = (1 / α + 1 / β) / 2 := by ring
    rw [Real.holderConjugate_iff]
    refine ⟨hp₁, ?_⟩
    dsimp only [p, q]
    have h1' : (2 * α)⁻¹ + (2 * β)⁻¹ = 1 := by
      simp only [one_div] at h1 hαβ
      linarith
    exact h1'
  have hfp : MemLp f (ENNReal.ofReal p) volume :=
    memLp_of_integrable_and_memLp_two hf₁ hf₂ hp₁.le hp₂
  have hhy := rpow_integral_norm_qqpftFun_le Λ₁ Λ₂ hB₁ hB₂ hp₁ hp₂ hpq hf₁ hfp
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hI_int : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦ ‖f t‖ ^ (2 * α)) volume := by
    have h :=
      hfp.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ p)] at h
  have hI_pos : 0 < ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ (2 * α) :=
    integral_norm_rpow_pos_of_integral_norm_sq_eq_one hunit (by positivity) hI_int
  have hF_mem : MemLp (qqpftFun Λ₁ Λ₂ f) (ENNReal.ofReal q) volume := by
    have hconj : (ENNReal.ofReal p).conjExponent = ENNReal.ofReal q :=
      conjExponent_ofReal_of_holderConjugate hpq
    have hp1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp₁.le
    have hp2_le : ENNReal.ofReal p ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp₂
    have hle := eLpNorm_qqpftFun_le Λ₁ Λ₂ hB₁ hB₂ hf₁ hp1_le hp2_le
    rw [hconj] at hle
    exact memLp_iff.2 (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top))
  have hF_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β))
      volume := by
    have h :=
      hF_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ q)] at h
  have hF_unit : ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖(Real.sqrt |Λ₁.B * Λ₂.B| : ℍ) * qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2 = 1 := by
    have hpars := norm_sq_qqpftFun Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂
    rw [hunit] at hpars
    have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ‖(Real.sqrt |Λ₁.B * Λ₂.B| : ℍ) * qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2) =
        fun ξ ↦ |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2 := by
      funext ξ
      rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hB.le]
    rw [heq, integral_const_mul, ← hpars]
  have hJ_pos_raw : 0 < ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β) := by
    have hpos := integral_norm_rpow_pos_of_integral_norm_sq_eq_one
      hF_unit (by positivity : 0 < 2 * β) ?_
    · have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ‖(Real.sqrt |Λ₁.B * Λ₂.B| : ℍ) * qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β)) =
          fun ξ ↦ |Λ₁.B * Λ₂.B| ^ β * ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β) := by
        funext ξ
        rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le, show (1 / 2 : ℝ) * (2 * β) = β by ring]
      rw [heq, integral_const_mul] at hpos
      exact pos_of_mul_pos_right hpos (Real.rpow_nonneg hB.le _)
    · have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ‖(Real.sqrt |Λ₁.B * Λ₂.B| : ℍ) * qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β)) =
          fun ξ ↦ |Λ₁.B * Λ₂.B| ^ β * ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β) := by
        funext ξ
        rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le, show (1 / 2 : ℝ) * (2 * β) = β by ring]
      rw [heq]
      exact hF_int.const_mul _
  set I : ℝ := ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ (2 * α)
  set J : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin 2),
    ((Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ^ β
  have hJ_eq : J = |Λ₁.B * Λ₂.B| ^ β * ∫ ξ, ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β) := by
    dsimp only [J]
    have heq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ^ β) =
        fun ξ ↦ |Λ₁.B * Λ₂.B| ^ β * ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ (2 * β) := by
      funext ξ
      rw [mul_pow, Real.sq_sqrt hB.le,
        Real.mul_rpow hB.le (sq_nonneg _), ← Real.rpow_natCast ‖qqpftFun Λ₁ Λ₂ f ξ‖ 2,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    rw [heq, integral_const_mul]
  have hJ_pos : 0 < J := by rw [hJ_eq]; positivity
  set A : ℝ := MeasureTheory.becknerYoungConst (2 * α)
  have hA_pos : 0 < A := MeasureTheory.becknerYoungConst_pos hp₁
  have hhy_sq : |Λ₁.B * Λ₂.B|⁻¹ * J ^ (1 / β) ≤
      (2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4 / |Λ₁.B * Λ₂.B| ^ (1 / β) * I ^ (1 / α) := by
    have hsq := pow_le_pow_left₀
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) hhy 2
    have h1 : ((∫ ξ, ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ q) ^ (1 / q)) ^ 2 =
        |Λ₁.B * Λ₂.B|⁻¹ * J ^ (1 / β) := by
      dsimp only [q]
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        hJ_eq, Real.mul_rpow (Real.rpow_nonneg hB.le _) hJ_pos_raw.le,
        ← Real.rpow_mul hB.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one,
        ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
      congr 1; push_cast; field_simp [hβ_pos.ne']
    have h2 : ((2 * Real.pi) ^ (1 / q - 1 / p) * A ^ 2 / |Λ₁.B * Λ₂.B| ^ (1 / q) *
        I ^ (1 / p)) ^ 2 =
        (2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4 / |Λ₁.B * Λ₂.B| ^ (1 / β) * I ^ (1 / α) := by
      dsimp only [p, q]
      rw [mul_pow, div_pow, mul_pow,
        ← Real.rpow_natCast ((2 * Real.pi) ^ _) 2, ← Real.rpow_mul hpi.le,
        ← Real.rpow_natCast (|Λ₁.B * Λ₂.B| ^ _) 2, ← Real.rpow_mul hB.le,
        ← Real.rpow_natCast (I ^ _) 2, ← Real.rpow_mul hI_pos.le, ← pow_mul]
      congr 1
      · congr 1
        · congr 1
          · congr 1; push_cast; field_simp [hα_pos.ne', hβ_pos.ne']
        · congr 1; push_cast; field_simp [hβ_pos.ne']
      · congr 1; push_cast; field_simp [hα_pos.ne']
    rwa [h1, h2] at hsq
  have hcross : |Λ₁.B * Λ₂.B| ^ (1 / β - 1) / ((2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4) ≤
      I ^ (1 / α) * J ^ (-1 / β) := by
    have hden_pos : 0 < (2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hB_pow : |Λ₁.B * Λ₂.B| ^ (1 / β - 1) =
        |Λ₁.B * Λ₂.B|⁻¹ * |Λ₁.B * Λ₂.B| ^ (1 / β) := by
      rw [Real.rpow_sub hB, Real.rpow_one, div_eq_mul_inv, mul_comm]
    have hJ_pow : J ^ (-1 / β) * J ^ (1 / β) = 1 := by
      rw [← Real.rpow_add hJ_pos]; ring_nf; exact Real.rpow_zero _
    calc |Λ₁.B * Λ₂.B| ^ (1 / β - 1)
        = (|Λ₁.B * Λ₂.B|⁻¹ * (J ^ (1 / β) * J ^ (-1 / β))) * |Λ₁.B * Λ₂.B| ^ (1 / β) := by
          rw [mul_comm (J ^ (1 / β)), hJ_pow, mul_one, hB_pow]
      _ = (|Λ₁.B * Λ₂.B|⁻¹ * J ^ (1 / β)) * (J ^ (-1 / β) * |Λ₁.B * Λ₂.B| ^ (1 / β)) := by ring
      _ ≤ ((2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4 / |Λ₁.B * Λ₂.B| ^ (1 / β) * I ^ (1 / α)) *
            (J ^ (-1 / β) * |Λ₁.B * Λ₂.B| ^ (1 / β)) := by
          gcongr
      _ = I ^ (1 / α) * J ^ (-1 / β) * ((2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4) := by
          field_simp [hB.ne']
  set γ : ℝ := α / (1 - α)
  have hγ_pos : 0 < γ := div_pos hα_pos h1α_pos
  have hγβ : γ = -β / (1 - β) := by
    dsimp only [γ]
    have hrel : (1 - α) / α = -(1 - β) / β := by
      have h1 : (1 - α) / α = 1 / α - 1 := by field_simp [hα_pos.ne']
      have h2 : -(1 - β) / β = 1 - 1 / β := by field_simp [hβ_pos.ne']; ring
      linarith
    have hne1 : 1 - α ≠ 0 := h1α_pos.ne'
    have hne2 : 1 - β ≠ 0 := h1β_neg.ne
    calc α / (1 - α) = ((1 - α) / α)⁻¹ := (inv_div _ _).symm
      _ = (-(1 - β) / β)⁻¹ := by rw [hrel]
      _ = -β / (1 - β) := by field_simp [hne2, hβ_pos.ne']
  have hrpow := Real.rpow_le_rpow (by positivity) hcross hγ_pos.le
  have hA4 : A ^ 4 = (2 * α) ^ (1 / α) / (2 * β) ^ (1 / β) := by
    dsimp only [A]
    rw [← show p = 2 * α from rfl, ← show q = 2 * β from rfl,
      MeasureTheory.becknerYoungConst_eq_of_holderConjugate hpq,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      Real.sq_sqrt (by positivity),
      div_pow, ← Real.rpow_natCast (p ^ _) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul (by positivity)]
    dsimp only [p, q]
    congr 2 <;> (push_cast; field_simp [hα_pos.ne', hβ_pos.ne'])
  have hlhs_rpow :
      (|Λ₁.B * Λ₂.B| ^ (1 / β - 1) / ((2 * Real.pi) ^ (1 / β - 1 / α) * A ^ 4)) ^ γ =
        |Λ₁.B * Λ₂.B| ^ (-1 : ℝ) * (2 * Real.pi) ^ (2 : ℝ) *
          (2 * α) ^ (-(1 / (1 - α))) * (2 * β) ^ (-(1 / (1 - β))) := by
    rw [Real.div_rpow (Real.rpow_nonneg hB.le _) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hpi.le _) (pow_nonneg hA_pos.le 4),
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hpi.le,
      hA4, Real.div_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have he1 : (1 / β - 1) * γ = -1 := by
      rw [hγβ]; field_simp [hβ_pos.ne', h1β_neg.ne]
    have he2 : (1 / β - 1 / α) * γ = -2 := by
      have hdiff : 1 / β - 1 / α = -(2 * (1 - α) / α) := by
        have : 1 / β = 2 - 1 / α := by linarith
        rw [this]; field_simp [hα_pos.ne']; ring
      rw [hdiff]; dsimp only [γ]; field_simp [hα_pos.ne', h1α_pos.ne']
    have he3 : (1 / α) * γ = 1 / (1 - α) := by
      dsimp only [γ]; field_simp [hα_pos.ne', h1α_pos.ne']
    have he4 : (1 / β) * γ = -(1 / (1 - β)) := by
      rw [hγβ]; field_simp [hβ_pos.ne', h1β_neg.ne]
    have hne1 : (2 * α) ^ (1 / (1 - α)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hne2 : (2 * β) ^ (1 / (1 - β)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [he1, he2, he3, he4, Real.rpow_neg hpi.le 2,
      Real.rpow_neg (by positivity) (1 / (1 - α)),
      Real.rpow_neg (by positivity) (1 / (1 - β))]
    field_simp [hpi.ne', hne1, hne2]
  have hrhs_rpow : (I ^ (1 / α) * J ^ (-1 / β)) ^ γ =
      I ^ (1 / (1 - α)) * J ^ (1 / (1 - β)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hI_pos.le _) (Real.rpow_nonneg hJ_pos.le _),
      ← Real.rpow_mul hI_pos.le, ← Real.rpow_mul hJ_pos.le]
    have he1 : (1 / α) * γ = 1 / (1 - α) := by
      dsimp only [γ]; field_simp [hα_pos.ne', h1α_pos.ne']
    have he2 : (-1 / β) * γ = 1 / (1 - β) := by
      rw [hγβ]; field_simp [hβ_pos.ne', h1β_neg.ne]
    rw [he1, he2]
  rw [hlhs_rpow, hrhs_rpow] at hrpow
  have hlog := Real.log_le_log (by positivity) hrpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.rpow_pos_of_pos hI_pos _).ne' (Real.rpow_pos_of_pos hJ_pos _).ne',
    Real.log_rpow hB, Real.log_rpow hpi, Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hI_pos, Real.log_rpow hJ_pos] at hlog
  have hrenyi1 : renyiEntropy α (fun t ↦ ‖f t‖ ^ 2) = (1 / (1 - α)) * Real.log I := by
    rw [renyiEntropy_def]
    congr 2; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [← Real.rpow_natCast ‖f t‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
  have hrenyi2 : renyiEntropy β (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) =
      (1 / (1 - β)) * Real.log J := by
    rw [renyiEntropy_def]
  rw [hrenyi1, hrenyi2]
  linarith

/-- Corollary of `renyiEntropy_qqpft_ge` yielding the weaker bound printed in
`\eqref{P5eqn27}` (where `- 2 * Real.log (2 * Real.pi)` replaces `+ 2 * Real.log (2 * Real.pi)`). -/
theorem renyiEntropy_qqpft_ge_paper (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {α β : ℝ} (hα₁ : 1 / 2 < α) (hα₂ : α < 1) (hαβ : 1 / α + 1 / β = 2)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hunit : ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 = 1) :
    renyiEntropy α (fun t ↦ ‖f t‖ ^ 2) +
        renyiEntropy β (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ≥
      -Real.log |Λ₁.B * Λ₂.B| - 2 * Real.log (2 * Real.pi) -
        ((1 / (1 - α)) * Real.log (2 * α) + (1 / (1 - β)) * Real.log (2 * β)) := by
  have hlog_pos : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.two_le_pi])
  linarith [renyiEntropy_qqpft_ge Λ₁ Λ₂ hB₁ hB₂ hα₁ hα₂ hαβ hf₁ hf₂ hunit]

private lemma hasDerivAt_const_rpow_id {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u ^ s) (u ^ t * Real.log u) t := by
  simpa [mul_comm] using (hasDerivAt_id t).const_rpow hu

private lemma abs_rpow_sub_div_le_below {u α : ℝ} (hu : 0 ≤ u) (hα0 : 3 / 4 ≤ α) (hα1 : α < 1) :
    |(u ^ α - u) / (1 - α)| ≤ |u * Real.log u| + 8 * (u ^ (3 / 4 : ℝ) + u) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hα_ne : α ≠ 0 := by linarith
    simp [Real.zero_rpow hα_ne, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  · have hsub : u ^ α - u = -(u ^ (1 : ℝ) - u ^ α) := by rw [Real.rpow_one]; ring
    rw [hsub, neg_div, abs_neg, abs_div, abs_of_pos h1α, div_le_iff₀ h1α, mul_comm _ (1 - α)]
    rcases le_total 1 u with hu1 | hu1
    · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
      have hle : u ^ (1 : ℝ) - u ^ α ≤ (1 - α) * (u * Real.log u) := by
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u ^ t)
          (fun t : ℝ ↦ u ^ t * Real.log u) hα1
          (fun t _ ↦ (hasDerivAt_const_rpow_id hu_pos t).continuousAt.continuousWithinAt)
          (fun t _ ↦ hasDerivAt_const_rpow_id hu_pos t)
        rw [eq_div_iff h1α.ne'] at hslope
        rw [← hslope, mul_comm _ (1 - α)]
        have huc : u ^ c ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hc.2.le
        rw [Real.rpow_one] at huc
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huc hlog_nn) h1α.le
      have hnn : 0 ≤ u ^ (1 : ℝ) - u ^ α :=
        sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hu1 hα1.le)
      rw [abs_of_nonneg hnn]
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ h1α.le)
      exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    · have hge : u ^ α ≤ u ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' hu_pos.le hu1 (by norm_num) hα0
      have hnp : u ^ (1 : ℝ) - u ^ α ≤ 0 :=
        sub_nonpos.2 (Real.rpow_le_rpow_of_exponent_ge' hu_pos.le hu1 (by positivity) hα1.le)
      rw [abs_of_nonpos hnp, neg_sub]
      have hdiff_le : u ^ α - u ^ (1 : ℝ) ≤ u ^ (3 / 4 : ℝ) + u := by
        rw [Real.rpow_one]; linarith [Real.rpow_pos_of_pos hu_pos 1]
      rcases lt_or_ge α (7 / 8) with hα_far | hα_near
      · have h18 : 1 / 8 ≤ 1 - α := by linarith
        have hsum_nn : 0 ≤ u ^ (3 / 4 : ℝ) + u := by positivity
        calc u ^ α - u ^ (1 : ℝ) ≤ u ^ (3 / 4 : ℝ) + u := hdiff_le
          _ = (1 / 8 : ℝ) * (8 * (u ^ (3 / 4 : ℝ) + u)) := by ring
          _ ≤ (1 - α) * (8 * (u ^ (3 / 4 : ℝ) + u)) :=
              mul_le_mul_of_nonneg_right h18 (by positivity)
          _ ≤ (1 - α) * (|u * Real.log u| + 8 * (u ^ (3 / 4 : ℝ) + u)) := by
              refine mul_le_mul_of_nonneg_left ?_ h1α.le
              linarith [abs_nonneg (u * Real.log u)]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u ^ t)
          (fun t : ℝ ↦ u ^ t * Real.log u) hα1
          (fun t _ ↦ (hasDerivAt_const_rpow_id hu_pos t).continuousAt.continuousWithinAt)
          (fun t _ ↦ hasDerivAt_const_rpow_id hu_pos t)
        rw [eq_div_iff h1α.ne'] at hslope
        have huc : u ^ c ≤ u ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hu_pos.le hu1 (by norm_num) (by linarith [hc.1])
        have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1
        calc u ^ α - u ^ (1 : ℝ) = -(u ^ (1 : ℝ) - u ^ α) := by ring
          _ = (1 - α) * (u ^ c * (-Real.log u)) := by rw [← hslope]; ring
          _ ≤ (1 - α) * (u ^ (7 / 8 : ℝ) * (-Real.log u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right huc (neg_nonneg.2 hlog_neg)) h1α.le
          _ ≤ (1 - α) * (|u * Real.log u| + 8 * (u ^ (3 / 4 : ℝ) + u)) := by
              have hlog_u : u ^ (7 / 8 : ℝ) * (-Real.log u) ≤
                  |u * Real.log u| + 8 * (u ^ (3 / 4 : ℝ) + u) := by
                have h18_log : u ^ (1 / 8 : ℝ) * (-Real.log u) ≤ 8 := by
                  have hpos8 : 0 < u ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hu_pos (1 / 8)
                  have hlog_le := Real.log_le_sub_one_of_pos (inv_pos.2 hpos8)
                  rw [Real.log_inv, Real.log_rpow hu_pos] at hlog_le
                  have hmul := mul_le_mul_of_nonneg_left hlog_le hpos8.le
                  rw [mul_sub, mul_inv_cancel₀ hpos8.ne', mul_one] at hmul
                  linarith
                have hprod : u ^ (7 / 8 : ℝ) * (-Real.log u) ≤ 8 * u ^ (3 / 4 : ℝ) := by
                  have heq : u ^ (7 / 8 : ℝ) = u ^ (3 / 4 : ℝ) * u ^ (1 / 8 : ℝ) := by
                    rw [← Real.rpow_add hu_pos]; norm_num
                  rw [heq, mul_assoc]
                  have := mul_le_mul_of_nonneg_left h18_log (Real.rpow_nonneg hu_pos.le (3 / 4 : ℝ))
                  linarith
                linarith [abs_nonneg (u * Real.log u), hu_pos]
              exact mul_le_mul_of_nonneg_left hlog_u h1α.le

private lemma abs_rpow_sub_div_le_above {u β β₀ : ℝ} (hu : 0 ≤ u)
    (hβ1 : 1 < β) (hβ0 : β ≤ (1 + β₀) / 2) :
    |(u ^ β - u) / (1 - β)| ≤ |u * Real.log u| + 2 * (u ^ β₀ + u) / (β₀ - 1) := by
  have hβ1' : 0 < β - 1 := sub_pos.2 hβ1
  have hβ0' : 0 < β₀ - 1 := by linarith
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [Real.zero_rpow (zero_lt_one.trans hβ1).ne',
      Real.zero_rpow (by linarith : β₀ ≠ 0)]
  · have hneg : 1 - β = -(β - 1) := by ring
    have hsub : (u ^ β - u) / (1 - β) = -((u ^ β - u ^ (1 : ℝ)) / (β - 1)) := by
      rw [Real.rpow_one, hneg, div_neg]
    rw [hsub, abs_neg, abs_div, abs_of_pos hβ1', div_le_iff₀ hβ1', mul_comm _ (β - 1)]
    rcases le_total 1 u with hu1 | hu1
    · have hnn : 0 ≤ u ^ β - u ^ (1 : ℝ) :=
        sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hu1 hβ1.le)
      rw [abs_of_nonneg hnn]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u ^ t)
        (fun t : ℝ ↦ u ^ t * Real.log u) hβ1
        (fun t _ ↦ (hasDerivAt_const_rpow_id hu_pos t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_const_rpow_id hu_pos t)
      rw [eq_div_iff hβ1'.ne'] at hslope
      rw [← hslope, mul_comm _ (β - 1)]
      have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
      set δ : ℝ := (β₀ - 1) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have huc : u ^ c ≤ u ^ (1 + δ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by dsimp only [δ]; linarith [hc.2])
      have hprod : u ^ (1 + δ) * Real.log u ≤ 2 * (u ^ β₀ + u) / (β₀ - 1) := by
        have hpos_d : 0 < u ^ (1 + δ) := Real.rpow_pos_of_pos hu_pos (1 + δ)
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos δ)
        rw [Real.log_rpow hu_pos] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hpos_d.le
        have hpow : u ^ (1 + δ) * u ^ δ = u ^ β₀ := by
          rw [← Real.rpow_add hu_pos]; congr 1; dsimp only [δ]; ring
        have hδ_le : δ * (u ^ (1 + δ) * Real.log u) ≤ u ^ β₀ + u := by
          have hmul' : δ * (u ^ (1 + δ) * Real.log u) ≤ u ^ β₀ - u ^ (1 + δ) := by
            linarith [show u ^ (1 + δ) * (δ * Real.log u) = δ * (u ^ (1 + δ) * Real.log u) by ring,
              show u ^ (1 + δ) * (u ^ δ - 1) = u ^ β₀ - u ^ (1 + δ) by rw [mul_sub, hpow, mul_one]]
          linarith [hpos_d]
        have hdiv : u ^ (1 + δ) * Real.log u ≤ (u ^ β₀ + u) / δ := by
          rw [le_div_iff₀ hδ, mul_comm]; exact hδ_le
        have heq_rhs : (u ^ β₀ + u) / δ = 2 * (u ^ β₀ + u) / (β₀ - 1) := by
          dsimp only [δ]; field_simp [hβ0'.ne']
        rwa [heq_rhs] at hdiv
      refine mul_le_mul_of_nonneg_left ?_ hβ1'.le
      calc u ^ c * Real.log u ≤ u ^ (1 + δ) * Real.log u := mul_le_mul_of_nonneg_right huc hlog_nn
        _ ≤ 2 * (u ^ β₀ + u) / (β₀ - 1) := hprod
        _ ≤ |u * Real.log u| + 2 * (u ^ β₀ + u) / (β₀ - 1) := le_add_of_nonneg_left (abs_nonneg _)
    · have hnp : u ^ β - u ^ (1 : ℝ) ≤ 0 :=
        sub_nonpos.2 (Real.rpow_le_rpow_of_exponent_ge' hu_pos.le hu1 (by positivity) hβ1.le)
      rw [abs_of_nonpos hnp, neg_sub]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ u ^ t)
        (fun t : ℝ ↦ u ^ t * Real.log u) hβ1
        (fun t _ ↦ (hasDerivAt_const_rpow_id hu_pos t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_const_rpow_id hu_pos t)
      rw [eq_div_iff hβ1'.ne'] at hslope
      have huc : u ^ c ≤ u ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' hu_pos.le hu1 (by positivity) hc.1.le
      rw [Real.rpow_one] at huc
      have hlog_neg : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1
      calc u ^ (1 : ℝ) - u ^ β = -(u ^ β - u ^ (1 : ℝ)) := by ring
        _ = (β - 1) * (u ^ c * (-Real.log u)) := by rw [← hslope]; ring
        _ ≤ (β - 1) * (u * (-Real.log u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right huc (neg_nonneg.2 hlog_neg)) hβ1'.le
        _ = (β - 1) * |u * Real.log u| := by
            rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu_pos.le hlog_neg)]; ring
        _ ≤ (β - 1) * (|u * Real.log u| + 2 * (u ^ β₀ + u) / (β₀ - 1)) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (div_nonneg (by positivity) hβ0'.le)) hβ1'.le

private def logQuotOne (y : ℝ) : ℝ :=
  if y = 1 then 1 else Real.log y / (y - 1)

private lemma continuousAt_logQuotOne : ContinuousAt logQuotOne 1 := by
  have hlog_slope :
      Tendsto (fun y : ℝ ↦ Real.log y / (y - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have hs : Tendsto (fun y : ℝ ↦ slope Real.log 1 y) (nhdsWithin 1 {1}ᶜ) (nhds (1 : ℝ)⁻¹) :=
      (Real.hasDerivAt_log one_ne_zero).tendsto_slope
    simpa [slope_def_field, Real.log_one, sub_zero] using hs
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have h1 : Tendsto logQuotOne (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    refine hlog_slope.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    simp [logQuotOne, Set.mem_compl_singleton_iff.1 hy]
  simpa [logQuotOne] using h1

private lemma log_eq_logQuotOne_mul (y : ℝ) : Real.log y = logQuotOne y * (y - 1) := by
  by_cases hy : y = 1
  · simp [hy]
  · simp [logQuotOne, hy, div_mul_cancel₀ _ (sub_ne_zero.2 hy)]

private lemma tendsto_renyiEntropy_below {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP_nn : ∀ x, 0 ≤ P x) (hP_meas : AEStronglyMeasurable P volume)
    (hP_int : Integrable P volume) (hP_unit : ∫ x, P x = 1)
    (hP_ent : Integrable (fun x ↦ P x * Real.log (P x)) volume)
    (hP_low : Integrable (fun x ↦ P x ^ (3 / 4 : ℝ)) volume)
    {α : ℕ → ℝ} (hα_low : ∀ n, 3 / 4 ≤ α n) (hα_lt : ∀ n, α n < 1)
    (hα_lim : Tendsto α atTop (nhds 1)) :
    Tendsto (fun n ↦ renyiEntropy (α n) P) atTop (nhds (shannonEntropy P)) := by
  have h1α_pos : ∀ n, 0 < 1 - α n := fun n ↦ sub_pos.2 (hα_lt n)
  have h1α_ne : ∀ n, 1 - α n ≠ 0 := fun n ↦ (h1α_pos n).ne'
  have h1α_lim : Tendsto (fun n ↦ 1 - α n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hα_lim
  have hq_lim : Tendsto (fun n ↦ ∫ x, (P x ^ α n - P x) / (1 - α n)) atTop
      (nhds (shannonEntropy P)) := by
    rw [shannonEntropy_def, ← integral_neg]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |P x * Real.log (P x)| + 8 * (P x ^ (3 / 4 : ℝ) + P x))
      (fun n ↦ (((hP_meas.aemeasurable.pow aemeasurable_const).sub hP_meas.aemeasurable).div_const
        _).aestronglyMeasurable)
      (hP_ent.norm.add ((hP_low.add hP_int).const_mul 8))
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rpow_sub_div_le_below (hP_nn x) (hα_low n) (hα_lt n))
      (ae_of_all _ fun x ↦ ?_)
    rcases (hP_nn x).eq_or_lt with hx0 | hx_pos
    · have h0 : (fun n ↦ (P x ^ α n - P x) / (1 - α n)) = fun _ ↦ 0 := by
        funext n
        rw [← hx0, Real.zero_rpow (by linarith [hα_low n] : α n ≠ 0), sub_self, zero_div]
      rw [h0, ← hx0, zero_mul, neg_zero]
      exact tendsto_const_nhds
    · have hslope : Tendsto (slope (fun s : ℝ ↦ P x ^ s) 1) (nhdsWithin 1 {1}ᶜ)
          (nhds (P x ^ (1 : ℝ) * Real.log (P x))) :=
        (hasDerivAt_const_rpow_id hx_pos 1).tendsto_slope
      have hcomp : Tendsto (fun n ↦ (P x ^ (1 + (α n - 1)) - P x ^ (1 : ℝ)) / (α n - 1))
          atTop (nhds (P x ^ (1 : ℝ) * Real.log (P x))) := by
        have h1 : Tendsto (fun n ↦ slope (fun s : ℝ ↦ P x ^ s) 1 (α n))
            atTop (nhds (P x ^ (1 : ℝ) * Real.log (P x))) := by
          refine hslope.comp ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hα_lim, Eventually.of_forall fun n ↦ (hα_lt n).ne⟩
        simpa [slope_def_field] using h1
      have heq : (fun n ↦ (P x ^ α n - P x) / (1 - α n)) =
          fun n ↦ -((P x ^ (1 + (α n - 1)) - P x ^ (1 : ℝ)) / (α n - 1)) := by
        funext n
        have hneg : 1 - α n = -(α n - 1) := by ring
        rw [add_sub_cancel, Real.rpow_one, hneg, div_neg]
      rw [heq]
      simpa using hcomp.neg
  have hP_rpow_int : ∀ n, Integrable (fun x ↦ P x ^ α n) volume := by
    intro n
    refine (hP_low.add hP_int).mono'
      (hP_meas.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hP_nn x) _)]
    rcases le_total 1 (P x) with hx1 | hx1
    · have h1 : P x ^ α n ≤ P x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (hα_lt n).le
      rw [Real.rpow_one] at h1
      exact h1.trans (le_add_of_nonneg_left (Real.rpow_nonneg (hP_nn x) _))
    · have h2 : P x ^ α n ≤ P x ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (hP_nn x) hx1 (by norm_num) (hα_low n)
      exact h2.trans (le_add_of_nonneg_right (hP_nn x))
  have hdiff_eq : ∀ n, ((∫ x, P x ^ α n) - 1) / (1 - α n) =
      ∫ x, (P x ^ α n - P x) / (1 - α n) := by
    intro n
    rw [integral_div, integral_sub (hP_rpow_int n) hP_int, hP_unit]
  have hI_lim : Tendsto (fun n ↦ ∫ x, P x ^ α n) atTop (nhds 1) := by
    have hmul : Tendsto (fun n ↦ (1 - α n) * (((∫ x, P x ^ α n) - 1) / (1 - α n)))
        atTop (nhds (0 * shannonEntropy P)) := by
      refine h1α_lim.mul ?_
      simpa only [← hdiff_eq] using hq_lim
    rw [zero_mul] at hmul
    have heq : (fun n ↦ ∫ x, P x ^ α n) =
        fun n ↦ (1 - α n) * (((∫ x, P x ^ α n) - 1) / (1 - α n)) + 1 := by
      funext n; field_simp [h1α_ne n]; ring
    rw [heq]; simpa using hmul.add tendsto_const_nhds
  have heq : (fun n ↦ renyiEntropy (α n) P) =
      fun n ↦ logQuotOne (∫ x, P x ^ α n) * (((∫ x, P x ^ α n) - 1) / (1 - α n)) := by
    funext n
    rw [renyiEntropy_def, log_eq_logQuotOne_mul]
    ring
  rw [heq]
  have hlim1 : Tendsto (fun n ↦ logQuotOne (∫ x, P x ^ α n)) atTop (nhds 1) := by
    simpa [logQuotOne, Function.comp_def] using continuousAt_logQuotOne.tendsto.comp hI_lim
  have hlim2 : Tendsto (fun n ↦ ((∫ x, P x ^ α n) - 1) / (1 - α n)) atTop
      (nhds (shannonEntropy P)) := by
    simpa only [← hdiff_eq] using hq_lim
  simpa using hlim1.mul hlim2

private lemma tendsto_renyiEntropy_above {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP_nn : ∀ x, 0 ≤ P x) (hP_meas : AEStronglyMeasurable P volume)
    (hP_int : Integrable P volume) (hP_unit : ∫ x, P x = 1)
    (hP_ent : Integrable (fun x ↦ P x * Real.log (P x)) volume)
    {β₀ : ℝ} (hP_high : Integrable (fun x ↦ P x ^ β₀) volume)
    {β : ℕ → ℝ} (hβ_gt : ∀ n, 1 < β n) (hβ_le : ∀ n, β n ≤ (1 + β₀) / 2)
    (hβ_lim : Tendsto β atTop (nhds 1)) :
    Tendsto (fun n ↦ renyiEntropy (β n) P) atTop (nhds (shannonEntropy P)) := by
  have h1β_neg : ∀ n, 1 - β n < 0 := fun n ↦ sub_neg.2 (hβ_gt n)
  have h1β_ne : ∀ n, 1 - β n ≠ 0 := fun n ↦ (h1β_neg n).ne
  have h1β_lim : Tendsto (fun n ↦ 1 - β n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hβ_lim
  have hq_lim : Tendsto (fun n ↦ ∫ x, (P x ^ β n - P x) / (1 - β n)) atTop
      (nhds (shannonEntropy P)) := by
    rw [shannonEntropy_def, ← integral_neg]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |P x * Real.log (P x)| + 2 * (P x ^ β₀ + P x) / (β₀ - 1))
      (fun n ↦ (((hP_meas.aemeasurable.pow aemeasurable_const).sub hP_meas.aemeasurable).div_const
        _).aestronglyMeasurable)
      (hP_ent.norm.add (((hP_high.add hP_int).const_mul 2).div_const _))
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_rpow_sub_div_le_above (hP_nn x) (hβ_gt n) (hβ_le n))
      (ae_of_all _ fun x ↦ ?_)
    rcases (hP_nn x).eq_or_lt with hx0 | hx_pos
    · simp only [← hx0, Real.zero_rpow (zero_lt_one.trans (hβ_gt _)).ne', zero_mul, neg_zero,
        zero_sub, zero_div]
      exact tendsto_const_nhds
    · have hslope : Tendsto (slope (fun s : ℝ ↦ P x ^ s) 1) (nhdsWithin 1 {1}ᶜ)
          (nhds (P x ^ (1 : ℝ) * Real.log (P x))) :=
        (hasDerivAt_const_rpow_id hx_pos 1).tendsto_slope
      have hcomp : Tendsto (fun n ↦ (P x ^ (1 + (β n - 1)) - P x ^ (1 : ℝ)) / (β n - 1))
          atTop (nhds (P x ^ (1 : ℝ) * Real.log (P x))) := by
        have h1 : Tendsto (fun n ↦ slope (fun s : ℝ ↦ P x ^ s) 1 (β n))
            atTop (nhds (P x ^ (1 : ℝ) * Real.log (P x))) := by
          refine hslope.comp ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hβ_lim, Eventually.of_forall fun n ↦ (hβ_gt n).ne'⟩
        simpa [slope_def_field] using h1
      have heq : (fun n ↦ (P x ^ β n - P x) / (1 - β n)) =
          fun n ↦ -((P x ^ (1 + (β n - 1)) - P x ^ (1 : ℝ)) / (β n - 1)) := by
        funext n
        have hneg : 1 - β n = -(β n - 1) := by ring
        rw [add_sub_cancel, Real.rpow_one, hneg, div_neg]
      rw [heq]
      simpa using hcomp.neg
  have hP_rpow_int : ∀ n, Integrable (fun x ↦ P x ^ β n) volume := by
    intro n
    refine (hP_high.add hP_int).mono'
      (hP_meas.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hP_nn x) _)]
    rcases le_total 1 (P x) with hx1 | hx1
    · have h1 : P x ^ β n ≤ P x ^ β₀ :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hβ_le n, hβ_gt n])
      exact h1.trans (le_add_of_nonneg_right (hP_nn x))
    · have h2 : P x ^ β n ≤ P x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (hP_nn x) hx1 (by positivity) (hβ_gt n).le
      rw [Real.rpow_one] at h2
      exact h2.trans (le_add_of_nonneg_left (Real.rpow_nonneg (hP_nn x) _))
  have hdiff_eq : ∀ n, ((∫ x, P x ^ β n) - 1) / (1 - β n) =
      ∫ x, (P x ^ β n - P x) / (1 - β n) := by
    intro n
    rw [integral_div, integral_sub (hP_rpow_int n) hP_int, hP_unit]
  have hI_lim : Tendsto (fun n ↦ ∫ x, P x ^ β n) atTop (nhds 1) := by
    have hmul : Tendsto (fun n ↦ (1 - β n) * (((∫ x, P x ^ β n) - 1) / (1 - β n)))
        atTop (nhds (0 * shannonEntropy P)) := by
      refine h1β_lim.mul ?_
      simpa only [← hdiff_eq] using hq_lim
    rw [zero_mul] at hmul
    have heq : (fun n ↦ ∫ x, P x ^ β n) =
        fun n ↦ (1 - β n) * (((∫ x, P x ^ β n) - 1) / (1 - β n)) + 1 := by
      funext n; field_simp [h1β_ne n]; ring
    rw [heq]; simpa using hmul.add tendsto_const_nhds
  have heq : (fun n ↦ renyiEntropy (β n) P) =
      fun n ↦ logQuotOne (∫ x, P x ^ β n) * (((∫ x, P x ^ β n) - 1) / (1 - β n)) := by
    funext n
    rw [renyiEntropy_def, log_eq_logQuotOne_mul]
    ring
  rw [heq]
  have hlim1 : Tendsto (fun n ↦ logQuotOne (∫ x, P x ^ β n)) atTop (nhds 1) := by
    simpa [logQuotOne, Function.comp_def] using continuousAt_logQuotOne.tendsto.comp hI_lim
  have hlim2 : Tendsto (fun n ↦ ((∫ x, P x ^ β n) - 1) / (1 - β n)) atTop
      (nhds (shannonEntropy P)) := by
    simpa only [← hdiff_eq] using hq_lim
  simpa using hlim1.mul hlim2

private lemma tendsto_renyiEntropy_rhs (Bprod : ℝ) (hB : 0 < Bprod) (N : ℕ) :
    let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 4)
    let β : ℕ → ℝ := fun n ↦ α n / (2 * α n - 1)
    Tendsto
      (fun k ↦ -Real.log Bprod + 2 * Real.log (2 * Real.pi) -
        ((1 / (1 - α (k + N))) * Real.log (2 * α (k + N)) +
          (1 / (1 - β (k + N))) * Real.log (2 * β (k + N))))
      atTop (nhds (Real.log (Real.exp 2 * Real.pi ^ 2 / Bprod))) := by
  intro α β
  have hα_pos : ∀ n, 0 < α n := by
    intro n; dsimp only [α]
    have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hβ_pos : ∀ n, 0 < β n := by
    intro n; dsimp only [β]
    have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
    have h1 : 0 < α n := by linarith
    have h2 : 0 < 2 * α n - 1 := by dsimp only [α]; linarith
    exact div_pos h1 h2
  have h4 : (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) =
      (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 3 := by
    funext n; simp [Function.comp_apply]; ring
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (nhds 0) := by
    rw [h4]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
  have hα_lim : Tendsto α atTop (nhds 1) := by
    simpa [α] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim
  have hβ_lim : Tendsto β atTop (nhds 1) := by
    have hden : Tendsto (fun n ↦ 2 * α n - 1) atTop (nhds (2 * 1 - 1)) :=
      (tendsto_const_nhds.mul hα_lim).sub tendsto_const_nhds
    convert hα_lim.div hden (by norm_num) using 1
    norm_num
  have hterm_eq : ∀ n : ℕ,
      (1 / (1 - α n)) * Real.log (2 * α n) + (1 / (1 - β n)) * Real.log (2 * β n) =
        2 * Real.log 2 - logQuotOne (α n) - logQuotOne (β n) := by
    intro n
    have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hα_val : α n = ((n : ℝ) + 3) / ((n : ℝ) + 4) := by
      dsimp only [α]; field_simp [hn4]; ring
    have hβ_val : β n = ((n : ℝ) + 3) / ((n : ℝ) + 2) := by
      dsimp only [β]; rw [hα_val]
      have hsub : 2 * (((n : ℝ) + 3) / ((n : ℝ) + 4)) - 1 = ((n : ℝ) + 2) / ((n : ℝ) + 4) := by
        field_simp [hn4]; ring
      rw [hsub, div_div_div_cancel_right₀ hn4]
    have h1α_inv : 1 / (1 - α n) = (n : ℝ) + 4 := by
      rw [hα_val]; field_simp [hn4]; ring
    have h1β_inv : 1 / (1 - β n) = -((n : ℝ) + 2) := by
      rw [hβ_val]; field_simp [hn2]; ring
    rw [Real.log_mul two_ne_zero (hα_pos n).ne',
      Real.log_mul two_ne_zero (hβ_pos n).ne',
      log_eq_logQuotOne_mul (α n), log_eq_logQuotOne_mul (β n), h1α_inv, h1β_inv]
    have h1 : ((n : ℝ) + 4) * (α n - 1) = -1 := by
      rw [hα_val]; field_simp [hn4]; ring
    have h2 : (-((n : ℝ) + 2)) * (β n - 1) = -1 := by
      rw [hβ_val]; field_simp [hn2]; ring
    calc ((n : ℝ) + 4) * (Real.log 2 + logQuotOne (α n) * (α n - 1)) +
          (-((n : ℝ) + 2)) * (Real.log 2 + logQuotOne (β n) * (β n - 1))
        = 2 * Real.log 2 + logQuotOne (α n) * (((n : ℝ) + 4) * (α n - 1)) +
            logQuotOne (β n) * ((-((n : ℝ) + 2)) * (β n - 1)) := by ring
      _ = 2 * Real.log 2 - logQuotOne (α n) - logQuotOne (β n) := by rw [h1, h2]; ring
  have hinner : Tendsto
      (fun k ↦ (1 / (1 - α (k + N))) * Real.log (2 * α (k + N)) +
        (1 / (1 - β (k + N))) * Real.log (2 * β (k + N)))
      atTop (nhds (2 * Real.log 2 - 1 - 1)) := by
    simp_rw [hterm_eq]
    have hgα : Tendsto (fun k ↦ logQuotOne (α (k + N))) atTop (nhds 1) := by
      simpa [logQuotOne, Function.comp_def] using
        continuousAt_logQuotOne.tendsto.comp (hα_lim.comp (tendsto_add_atTop_nat N))
    have hgβ : Tendsto (fun k ↦ logQuotOne (β (k + N))) atTop (nhds 1) := by
      simpa [logQuotOne, Function.comp_def] using
        continuousAt_logQuotOne.tendsto.comp (hβ_lim.comp (tendsto_add_atTop_nat N))
    exact (tendsto_const_nhds.sub hgα).sub hgβ
  have hconst :
      -Real.log Bprod + 2 * Real.log (2 * Real.pi) - (2 * Real.log 2 - 1 - 1) =
        Real.log (Real.exp 2 * Real.pi ^ 2 / Bprod) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.log_div (by positivity) hB.ne', Real.log_mul (Real.exp_pos 2).ne' (pow_pos hpi 2).ne',
      Real.log_exp, Real.log_pow, Real.log_mul two_ne_zero hpi.ne']
    push_cast; ring
  rw [← hconst]
  exact tendsto_const_nhds.sub hinner

/-- **Shannon entropy uncertainty principle for the two-sided QQPFT** (Remark `\eqref{P5eqn28}`,
sharp constant): passing to the limit `α → 1⁻`, `β → 1⁺` in Theorem 3.3 yields
`E(|f|²) + E(|√|B₁ B₂| 𝒬 f|²) ≥ log(e² π² / |B₁ B₂|)`. Equality holds for isotropic Gaussians;
see `shannonEntropy_qqpft_ge_paper` for the weaker bound printed in `\eqref{P5eqn28}`. -/
theorem shannonEntropy_qqpft_ge (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hunit : ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 = 1)
    (hent_f : Integrable (fun t ↦ ‖f t‖ ^ 2 * Real.log (‖f t‖ ^ 2)) volume)
    (hent_F : Integrable
      (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2 *
        Real.log ((Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2)) volume)
    {β₀ : ℝ} (hβ₀ : 1 < β₀)
    (hF_high : Integrable
      (fun ξ ↦ ((Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ^ β₀) volume) :
    shannonEntropy (fun t ↦ ‖f t‖ ^ 2) +
        shannonEntropy (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ≥
      Real.log (Real.exp 2 * Real.pi ^ 2 / |Λ₁.B * Λ₂.B|) := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  set P : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ ‖f t‖ ^ 2
  set Q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2
  have hP_int : Integrable P volume := by
    simpa [P] using hf₂.integrable_norm_pow two_ne_zero
  have hP_low : Integrable (fun t ↦ P t ^ (3 / 4 : ℝ)) volume := by
    have hmem := memLp_of_integrable_and_memLp_two hf₁ hf₂ (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    have hint := hmem.integrable_norm_rpow (by norm_num : ENNReal.ofReal (3 / 2) ≠ 0)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num)] at hint
    have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦ P t ^ (3 / 4 : ℝ)) =
        fun t ↦ ‖f t‖ ^ (3 / 2 : ℝ) := by
      funext t; dsimp only [P]
      rw [← Real.rpow_natCast ‖f t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num
    rwa [heq]
  have hQ_int : Integrable Q volume := by
    have heq : Q = fun ξ ↦ |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2 := by
      funext ξ; dsimp only [Q]; rw [mul_pow, Real.sq_sqrt hB.le]
    rw [heq]
    have h2 := (memLp_qqpftFun_two Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂).integrable_norm_pow two_ne_zero
    simpa using h2.const_mul |Λ₁.B * Λ₂.B|
  have hQ_unit : ∫ ξ, Q ξ = 1 := by
    have heq : Q = fun ξ ↦ |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖ ^ 2 := by
      funext ξ; dsimp only [Q]; rw [mul_pow, Real.sq_sqrt hB.le]
    rw [heq, integral_const_mul, ← norm_sq_qqpftFun Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂, hunit]
  let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 4)
  let β : ℕ → ℝ := fun n ↦ α n / (2 * α n - 1)
  have hα_low : ∀ n, 3 / 4 ≤ α n := by
    intro n; dsimp only [α]
    have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hα_lt : ∀ n, α n < 1 := by
    intro n; dsimp only [α]
    have : 0 < 1 / ((n : ℝ) + 4) := by positivity
    linarith
  have hα_half : ∀ n, 1 / 2 < α n := fun n ↦ by linarith [hα_low n]
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by linarith [hα_low n]
  have h2α_pos : ∀ n, 0 < 2 * α n - 1 := fun n ↦ by linarith [hα_low n]
  have hαβ : ∀ n, 1 / α n + 1 / β n = 2 := by
    intro n; dsimp only [β]
    field_simp [(hα_pos n).ne', (h2α_pos n).ne']; ring
  have hβ_gt : ∀ n, 1 < β n := by
    intro n; dsimp only [β]
    rw [one_lt_div (h2α_pos n)]
    linarith [hα_lt n]
  have h4 : (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) =
      (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ fun n : ℕ ↦ n + 3 := by
    funext n; simp [Function.comp_apply]; ring
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (nhds 0) := by
    rw [h4]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
  have hα_lim : Tendsto α atTop (nhds 1) := by
    simpa [α] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim
  have hβ_lim : Tendsto β atTop (nhds 1) := by
    have hden : Tendsto (fun n ↦ 2 * α n - 1) atTop (nhds (2 * 1 - 1)) :=
      (tendsto_const_nhds.mul hα_lim).sub tendsto_const_nhds
    convert hα_lim.div hden (by norm_num) using 1
    norm_num
  have hβ_ev : ∀ᶠ n in atTop, β n ≤ (1 + β₀) / 2 :=
    (hβ_lim.eventually (ge_mem_nhds (by linarith))).mono fun _ h ↦ h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hβ_ev
  have hP_meas : AEStronglyMeasurable P volume := by
    dsimp only [P]
    exact (hf₁.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  have hQ_cont : Continuous Q :=
    (continuous_const.mul (continuous_qqpftFun Λ₁ Λ₂ hf₁).norm).pow 2
  have hQ_meas : AEStronglyMeasurable Q volume := hQ_cont.aestronglyMeasurable
  have hlim_P : Tendsto (fun k ↦ renyiEntropy (α (k + N)) P) atTop (nhds (shannonEntropy P)) :=
    tendsto_renyiEntropy_below (P := P) (fun _ ↦ sq_nonneg _)
      hP_meas hP_int hunit hent_f hP_low (fun k ↦ hα_low (k + N))
      (fun k ↦ hα_lt (k + N)) (hα_lim.comp (tendsto_add_atTop_nat N))
  have hlim_Q : Tendsto (fun k ↦ renyiEntropy (β (k + N)) Q) atTop (nhds (shannonEntropy Q)) :=
    tendsto_renyiEntropy_above (P := Q) (fun _ ↦ sq_nonneg _)
      hQ_meas hQ_int hQ_unit hent_F hF_high (fun k ↦ hβ_gt (k + N))
      (fun k ↦ hN (k + N) (Nat.le_add_left N k)) (hβ_lim.comp (tendsto_add_atTop_nat N))
  have hrhs_lim := tendsto_renyiEntropy_rhs |Λ₁.B * Λ₂.B| hB N
  have hlim_sum : Tendsto
      (fun k ↦ renyiEntropy (α (k + N)) (fun t ↦ ‖f t‖ ^ 2) +
        renyiEntropy (β (k + N)) (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2))
      atTop (nhds (shannonEntropy (fun t ↦ ‖f t‖ ^ 2) +
        shannonEntropy (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2))) :=
    hlim_P.add hlim_Q
  exact le_of_tendsto_of_tendsto' hrhs_lim hlim_sum fun k ↦
    (renyiEntropy_qqpft_ge Λ₁ Λ₂ hB₁ hB₂ (hα_half (k + N)) (hα_lt (k + N))
      (hαβ (k + N)) hf₁ hf₂ hunit).le

/-- Corollary of `shannonEntropy_qqpft_ge` yielding the weaker bound printed in
`\eqref{P5eqn28}`. -/
theorem shannonEntropy_qqpft_ge_paper (Λ₁ Λ₂ : QPFTParams) (hB₁ : Λ₁.B ≠ 0) (hB₂ : Λ₂.B ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hunit : ∫ t : EuclideanSpace ℝ (Fin 2), ‖f t‖ ^ 2 = 1)
    (hent_f : Integrable (fun t ↦ ‖f t‖ ^ 2 * Real.log (‖f t‖ ^ 2)) volume)
    (hent_F : Integrable
      (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2 *
        Real.log ((Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2)) volume)
    {β₀ : ℝ} (hβ₀ : 1 < β₀)
    (hF_high : Integrable
      (fun ξ ↦ ((Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ^ β₀) volume) :
    shannonEntropy (fun t ↦ ‖f t‖ ^ 2) +
        shannonEntropy (fun ξ ↦ (Real.sqrt |Λ₁.B * Λ₂.B| * ‖qqpftFun Λ₁ Λ₂ f ξ‖) ^ 2) ≥
      Real.log (Real.exp 2 / (16 * Real.pi ^ 2 * |Λ₁.B * Λ₂.B|)) := by
  have hB : 0 < |Λ₁.B * Λ₂.B| := abs_pos.2 (mul_ne_zero hB₁ hB₂)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : Real.exp 2 / (16 * Real.pi ^ 2 * |Λ₁.B * Λ₂.B|) ≤
      Real.exp 2 * Real.pi ^ 2 / |Λ₁.B * Λ₂.B| := by
    rw [div_le_div_iff₀ (by positivity) hB]
    have h1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    have h2 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h3 : 1 ≤ 16 * Real.pi ^ 2 * Real.pi ^ 2 := by nlinarith
    have h4 : Real.exp 2 ≤ Real.exp 2 * (16 * Real.pi ^ 2 * Real.pi ^ 2) :=
      le_mul_of_one_le_right (Real.exp_pos 2).le h3
    calc Real.exp 2 * |Λ₁.B * Λ₂.B|
        ≤ (Real.exp 2 * (16 * Real.pi ^ 2 * Real.pi ^ 2)) * |Λ₁.B * Λ₂.B| :=
          mul_le_mul_of_nonneg_right h4 hB.le
      _ = Real.exp 2 * Real.pi ^ 2 * (16 * Real.pi ^ 2 * |Λ₁.B * Λ₂.B|) := by ring
  exact (Real.log_le_log (by positivity) hle).trans
    (shannonEntropy_qqpft_ge Λ₁ Λ₂ hB₁ hB₂ hf₁ hf₂ hunit hent_f hent_F hβ₀ hF_high)

end Papers.arxiv_2204_09017
