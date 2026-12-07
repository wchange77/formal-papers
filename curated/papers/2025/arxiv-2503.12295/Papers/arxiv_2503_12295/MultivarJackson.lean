module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Jackson.Favard
public import PaperLib.Analysis.Approximation.SimplexBernstein.MultivariateJackson
public import Papers.arxiv_2503_12295.Defs

import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic
import TauCeti.Analysis.Holder.Localization

/-!
# Multivariate Jackson Approximation and Pointwise Matrix Bounds

This module formalizes the repaired multivariate Jackson approximation theorems (both for
unmixed coordinatewise `(k, L)`-smoothness at degree `d ≥ 2 * n * k` via coordinatewise
de la Vallée Poussin kernels and algebraic Favard bounds, and for full Fréchet `C^k` regularity
via `PaperLib.Analysis.Approximation.SimplexBernstein.MultivariateJackson`) and pointwise matrix
approximation (`lem:pointwise-error-multivar`) for `arXiv:2503.12295v1`, proved under standard
Lean axioms. Balanced binary-tree arithmetic circuits and logarithmic-depth `BaseConv`
realizations (`lem:AC-construction-multivar-poly`, `cor:multivar-circuitpoly-to-BC`,
`app:thm_baseconv_multivariate_jacksons`) reside in
`Papers.«arxiv-2503.12295».MultivarJacksonCircuits`.

## Main declarations

* `Papers.«arxiv-2503.12295».multivar_unmixed_jacksons_theorem`,
  `Papers.«arxiv-2503.12295».multivarSmoothDegBound`,
  `Papers.«arxiv-2503.12295».multivar_unmixed_smooth_approx`: repaired unmixed multivariate
  Jackson bound (`d ≥ 2 * n * k`) and smooth approximation theorem (`cor:kl-smooth-error-multivar`).
* `Papers.«arxiv-2503.12295».isMultivarMixedSmooth_to_unmixed`,
  `Papers.«arxiv-2503.12295».multivar_mixed_jacksons_unconditional`,
  `Papers.«arxiv-2503.12295».multivar_mixed_smooth_approx`,
  `Papers.«arxiv-2503.12295».multivar_mixed_jacksons_theorem`: Fréchet-smooth multivariate
  Jackson approximation theorems (unconditional explicit `L`-bound and `O(d^{-k})` rate for all
  `d ≥ 1` on open neighborhoods of `unitCube n`).
* `Papers.«arxiv-2503.12295».pointwise_error_multivar`,
  `Papers.«arxiv-2503.12295».pointwise_error_multivar_mixed`: matrix infinity-norm approximation
  by `multivarPolySpace (N * D) d` families (`lem:pointwise-error-multivar`).

## Source correspondence

* `appendix/theorems/definitions.tex` (`thm:multivar-jacksonsTheorem`,
  `cor:kl-smooth-error-multivar`).
* `appendix/theorems/jackson.tex` (`def:multivar-smoothfunc-f`, `lem:pointwise-error-multivar`).

## Formalization notes

* `thm:multivar-jacksonsTheorem` (`definitions.tex:109-119`) and `cor:kl-smooth-error-multivar`
  (`definitions.tex:168-194`) require `d ≥ Ω(n * k)` (or full mixed-partial `IsMultivarMixedSmooth`
  regularity for `O(d^{-k})` decay for all `d ≥ 1`); see `Errata.lean` (`erratum_multivar_jackson`).
-/

public section

namespace Papers.arxiv_2503_12295

open Filter MeasureTheory Metric MvPolynomial Set
open scoped Finset NNReal Real

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### 1. De la Vallée Poussin Kernel and Repaired Unmixed Multivariate Jackson Theorem -/

private noncomputable def vpKernel (m : ℕ) : C(AddCircle (2 * Real.pi), ℂ) where
  toFun u :=
    2 * AddCircle.circleFejerKernel (2 * m) u - AddCircle.circleFejerKernel m u
  continuous_toFun :=
    (continuous_const.mul (AddCircle.continuous_circleFejerKernel (2 * m))).sub
      (AddCircle.continuous_circleFejerKernel m)

private theorem vpKernel_apply (m : ℕ) (u : AddCircle (2 * Real.pi)) :
    vpKernel m u =
      2 * AddCircle.circleFejerKernel (2 * m) u - AddCircle.circleFejerKernel m u := rfl

private theorem vpKernel_neg (m : ℕ) (u : AddCircle (2 * Real.pi)) :
    vpKernel m (-u) = vpKernel m u := by
  simp only [vpKernel_apply, AddCircle.circleFejerKernel_neg]

private theorem vpKernel_im (m : ℕ) (u : AddCircle (2 * Real.pi)) :
    (vpKernel m u).im = 0 := by
  simp only [vpKernel_apply, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    AddCircle.circleFejerKernel_im, zero_mul, mul_zero, add_zero, sub_zero]

private theorem vpKernel_mem_trigPolySubspace {m : ℕ} (hm : 1 ≤ m) :
    vpKernel m ∈ AddCircle.trigPolySubspace (2 * Real.pi) (2 * m - 1) := by
  have h2m : (⟨AddCircle.circleFejerKernel (2 * m),
      AddCircle.continuous_circleFejerKernel (2 * m)⟩ : C(AddCircle (2 * Real.pi), ℂ)) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) (2 * m - 1) :=
    AddCircle.circleFejerKernel_mem_trigPolySubspace (by omega)
  have hm1 : (⟨AddCircle.circleFejerKernel m,
      AddCircle.continuous_circleFejerKernel m⟩ : C(AddCircle (2 * Real.pi), ℂ)) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) (2 * m - 1) :=
    AddCircle.trigPolySubspace_mono (by omega)
      (AddCircle.circleFejerKernel_mem_trigPolySubspace hm)
  convert Submodule.sub_mem _ (Submodule.smul_mem _ (2 : ℂ) h2m) hm1 using 1
  ext u
  simp [vpKernel_apply, smul_eq_mul]

private theorem integral_norm_circleFejerKernel {N : ℕ} (hN : 1 ≤ N) :
    ∫ u : AddCircle (2 * Real.pi), ‖AddCircle.circleFejerKernel N u‖ ∂AddCircle.haarAddCircle =
      1 := by
  have hnorm (u : AddCircle (2 * Real.pi)) :
      ‖AddCircle.circleFejerKernel N u‖ = (AddCircle.circleFejerKernel N u).re := by
    conv_lhs => rw [← AddCircle.ofReal_re_circleFejerKernel N u]
    rw [Complex.norm_real, Real.norm_of_nonneg (AddCircle.circleFejerKernel_re_nonneg N u)]
  simp_rw [hnorm]
  have hint : Integrable (AddCircle.circleFejerKernel (T := 2 * Real.pi) N)
      AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleFejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : ∫ u : AddCircle (2 * Real.pi), (AddCircle.circleFejerKernel N u).re
      ∂AddCircle.haarAddCircle =
      (∫ u : AddCircle (2 * Real.pi), AddCircle.circleFejerKernel N u
        ∂AddCircle.haarAddCircle).re := by
    simpa using Complex.reCLM.integral_comp_comm hint
  rw [hre, AddCircle.integral_circleFejerKernel hN, Complex.one_re]

private theorem integral_norm_vpKernel_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : AddCircle (2 * Real.pi), ‖vpKernel m u‖ ∂AddCircle.haarAddCircle ≤ 3 := by
  have hint1 : Integrable (fun u : AddCircle (2 * Real.pi) ↦
      ‖AddCircle.circleFejerKernel (2 * m) u‖) AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleFejerKernel (2 * m)).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun u : AddCircle (2 * Real.pi) ↦
      ‖AddCircle.circleFejerKernel m u‖) AddCircle.haarAddCircle :=
    (AddCircle.continuous_circleFejerKernel m).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hintL : Integrable (fun u : AddCircle (2 * Real.pi) ↦ ‖vpKernel m u‖)
      AddCircle.haarAddCircle :=
    (vpKernel m).continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpt : ∀ u : AddCircle (2 * Real.pi), ‖vpKernel m u‖ ≤
      2 * ‖AddCircle.circleFejerKernel (2 * m) u‖ + ‖AddCircle.circleFejerKernel m u‖ := fun u ↦ by
    rw [vpKernel_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
  calc ∫ u : AddCircle (2 * Real.pi), ‖vpKernel m u‖ ∂AddCircle.haarAddCircle
      ≤ ∫ u : AddCircle (2 * Real.pi),
          (2 * ‖AddCircle.circleFejerKernel (2 * m) u‖ + ‖AddCircle.circleFejerKernel m u‖)
          ∂AddCircle.haarAddCircle :=
        integral_mono hintL ((hint1.const_mul 2).add hint2) hpt
    _ = 2 * ∫ u : AddCircle (2 * Real.pi), ‖AddCircle.circleFejerKernel (2 * m) u‖
          ∂AddCircle.haarAddCircle +
        ∫ u : AddCircle (2 * Real.pi), ‖AddCircle.circleFejerKernel m u‖
          ∂AddCircle.haarAddCircle := by
        rw [integral_add (hint1.const_mul 2) hint2, integral_const_mul]
    _ = 2 * 1 + 1 := by
        rw [integral_norm_circleFejerKernel (by omega), integral_norm_circleFejerKernel hm]
    _ = 3 := by norm_num

private theorem fourierCoeff_vpKernel_eq_one {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk : |k| ≤ (m : ℤ)) : fourierCoeff (T := 2 * Real.pi) (vpKernel m) k = 1 := by
  have hint1 : Integrable (fun u : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) (-k) u * (2 * AddCircle.circleFejerKernel (2 * m) u))
      AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul (continuous_const.mul
      (AddCircle.continuous_circleFejerKernel (2 * m)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun u : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) (-k) u * AddCircle.circleFejerKernel m u)
      AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul
      (AddCircle.continuous_circleFejerKernel m)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hfc : fourierCoeff (T := 2 * Real.pi) (vpKernel m) k =
      2 * fourierCoeff (T := 2 * Real.pi) (AddCircle.circleFejerKernel (2 * m)) k -
        fourierCoeff (T := 2 * Real.pi) (AddCircle.circleFejerKernel m) k := by
    simp only [fourierCoeff, vpKernel_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hint1 hint2]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; ring
  have hk_abs : |(k : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
  rw [hfc, AddCircle.fourierCoeff_circleFejerKernel (by omega) k,
    AddCircle.fourierCoeff_circleFejerKernel hm k,
    max_eq_right (sub_nonneg.mpr ((div_le_one h2m_pos).mpr (by push_cast; linarith))),
    max_eq_right (sub_nonneg.mpr ((div_le_one hm_pos).mpr hk_abs))]
  push_cast
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  field_simp [hm_ne]
  ring

private theorem circleConv_vpKernel_of_mem {m : ℕ} (hm : 1 ≤ m)
    {Q : C(AddCircle (2 * Real.pi), ℂ)} (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) m) :
    AddCircle.circleConv (vpKernel m) Q = Q := by
  have hvp_cont : Continuous (vpKernel m) := (vpKernel m).continuous
  rw [AddCircle.trigPolySubspace_def] at hQ
  induction hQ using Submodule.span_induction with
  | mem _ hg =>
      rcases hg with ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      ext x
      rw [AddCircle.circleConv_comm, AddCircle.circleConv_fourier_left,
        fourierCoeff_vpKernel_eq_one hm (abs_le.mpr hk), smul_eq_mul, mul_one]
  | zero =>
      ext x
      change AddCircle.circleConv (vpKernel m) (0 : AddCircle (2 * Real.pi) → ℂ) x = 0
      rw [AddCircle.circleConv_zero_right]; rfl
  | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hg₁ : Integrable (⇑g₁) AddCircle.haarAddCircle :=
        g₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hg₂ : Integrable (⇑g₂) AddCircle.haarAddCircle :=
        g₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      change AddCircle.circleConv (vpKernel m) (⇑g₁ + ⇑g₂) = ⇑(g₁ + g₂)
      rw [AddCircle.circleConv_add_right_of_continuous_left hvp_cont hg₁ hg₂, ih₁, ih₂]; rfl
  | smul c g _ ih =>
      ext x
      change AddCircle.circleConv (vpKernel m) (fun y ↦ c * g y) x = c * g x
      simp only [AddCircle.circleConv_apply, smul_eq_mul]
      have hmul : (fun y : AddCircle (2 * Real.pi) ↦ vpKernel m y * (c * g (x - y))) =
          fun y ↦ c * (vpKernel m y * g (x - y)) := funext fun y ↦ by ring
      rw [hmul, integral_const_mul]
      congr 1
      simpa only [AddCircle.circleConv_apply, smul_eq_mul] using congrFun ih x

private noncomputable def cosLift : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨Real.cos_periodic.lift, continuous_coinduced_dom.mpr Real.continuous_cos⟩

private theorem cosLift_coe (θ : ℝ) : cosLift (θ : AddCircle (2 * Real.pi)) = Real.cos θ := rfl

private theorem cosLift_neg (u : AddCircle (2 * Real.pi)) : cosLift (-u) = cosLift u := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  change cosLift (-(θ : AddCircle (2 * Real.pi))) = cosLift (θ : AddCircle (2 * Real.pi))
  rw [← AddCircle.coe_neg, cosLift_coe, cosLift_coe, Real.cos_neg]

private theorem poly_cosLift_mem_trigPolySubspace (p : Polynomial ℝ) (m : ℕ)
    (hp : p ∈ Polynomial.degreeLE ℝ m) :
    (⟨fun u ↦ ((p.eval (cosLift u) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (p.continuous.comp cosLift.continuous)⟩ :
        C(AddCircle (2 * Real.pi), ℂ)) ∈ AddCircle.trigPolySubspace (2 * Real.pi) m := by
  have hcos_eq : (⟨fun u ↦ (cosLift u : ℂ),
      Complex.continuous_ofReal.comp cosLift.continuous⟩ : C(AddCircle (2 * Real.pi), ℂ)) =
      AddCircle.trigCosine (2 * Real.pi) 1 := by
    ext u
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    rw [show (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) θ =
      (θ : AddCircle (2 * Real.pi)) from rfl]
    rw [ContinuousMap.coe_mk, cosLift_coe, AddCircle.trigCosine_coe]
    have h2pi : (2 * Real.pi * ((1 : ℕ) : ℝ) * θ / (2 * Real.pi)) = θ := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [h2pi]
  have hcos_mem : (⟨fun u ↦ (cosLift u : ℂ),
      Complex.continuous_ofReal.comp cosLift.continuous⟩ : C(AddCircle (2 * Real.pi), ℂ)) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) 1 := by
    rw [hcos_eq, AddCircle.trigCosine_def]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (AddCircle.fourier_mem_trigPolySubspace (by simp))
      (AddCircle.fourier_mem_trigPolySubspace (by simp)))
  have hpow : ∀ r : ℕ, (⟨fun u ↦ (((cosLift u) ^ r : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (cosLift.continuous.pow r)⟩ :
      C(AddCircle (2 * Real.pi), ℂ)) ∈ AddCircle.trigPolySubspace (2 * Real.pi) r := by
    intro r
    induction r with
    | zero =>
        convert AddCircle.one_mem_trigPolySubspace (2 * Real.pi) 0 using 1
        ext u; simp
    | succ r ih =>
        convert AddCircle.mul_mem_trigPolySubspace ih hcos_mem using 1
        ext u; simp [pow_succ]
  have hp_deg : p.natDegree < m + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))
  have hsum_eq : (⟨fun u ↦ ((p.eval (cosLift u) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (p.continuous.comp cosLift.continuous)⟩ :
      C(AddCircle (2 * Real.pi), ℂ)) =
      ∑ r ∈ Finset.range (m + 1), ((p.coeff r : ℝ) : ℂ) •
        (⟨fun u ↦ (((cosLift u) ^ r : ℝ) : ℂ),
          Complex.continuous_ofReal.comp (cosLift.continuous.pow r)⟩ :
          C(AddCircle (2 * Real.pi), ℂ)) := by
    ext u
    rw [ContinuousMap.coe_mk, Polynomial.eval_eq_sum_range' hp_deg (cosLift u),
      Complex.ofReal_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hsum_eq]
  refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
  exact AddCircle.trigPolySubspace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (hpow r)

private noncomputable def sliceMap {n : ℕ} (i : Fin n)
    (Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) (u : Fin n → AddCircle (2 * Real.pi)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun t ↦ Φ (Function.update u i t), Φ.continuous.comp (continuous_const.update i continuous_id)⟩

private theorem sliceMap_update_self {n : ℕ} (i : Fin n)
    (Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) (u : Fin n → AddCircle (2 * Real.pi))
    (t : AddCircle (2 * Real.pi)) :
    sliceMap i Φ (Function.update u i t) = sliceMap i Φ u := by
  ext s
  change Φ (Function.update (Function.update u i t) i s) = Φ (Function.update u i s)
  rw [Function.update_idem]

private noncomputable def coordVPOp {n : ℕ} (m : ℕ) (i : Fin n)
    (Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) :
    C(Fin n → AddCircle (2 * Real.pi), ℂ) where
  toFun u := AddCircle.circleConv (vpKernel m) (sliceMap i Φ u) (u i)
  continuous_toFun := by
    refine (continuous_of_dominated (μ := AddCircle.haarAddCircle)
      (bound := fun _ ↦ ‖vpKernel m‖ * ‖Φ‖)
      (fun u ↦ (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
        vpKernel m w * Φ (Function.update u i (u i - w))).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun w ↦ by
        rw [norm_mul]
        exact mul_le_mul ((vpKernel m).norm_coe_le_norm w) (Φ.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _))
      (integrable_const _)
      (Eventually.of_forall fun w ↦ continuous_const.mul (Φ.continuous.comp
        (continuous_id.update i ((continuous_apply i).sub continuous_const))))).congr
      fun u ↦ by simp [AddCircle.circleConv_apply, sliceMap]

private theorem coordVPOp_apply {n : ℕ} (m : ℕ) (i : Fin n)
    (Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) (u : Fin n → AddCircle (2 * Real.pi)) :
    coordVPOp m i Φ u = AddCircle.circleConv (vpKernel m) (sliceMap i Φ u) (u i) := rfl

private theorem coordVPOp_eq_integral {n : ℕ} (m : ℕ) (i : Fin n)
    (Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) (u : Fin n → AddCircle (2 * Real.pi)) :
    coordVPOp m i Φ u = ∫ w : AddCircle (2 * Real.pi),
      vpKernel m w * Φ (Function.update u i (u i - w)) ∂AddCircle.haarAddCircle := by
  rw [coordVPOp_apply, AddCircle.circleConv_apply]; rfl

private theorem coordVPOp_sub {n : ℕ} (m : ℕ) (i : Fin n)
    (Φ₁ Φ₂ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) :
    coordVPOp m i (Φ₁ - Φ₂) = coordVPOp m i Φ₁ - coordVPOp m i Φ₂ := by
  ext u
  simp only [ContinuousMap.sub_apply, coordVPOp_eq_integral]
  rw [← integral_sub
    ((by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; ring

private theorem norm_coordVPOp_le {n m : ℕ} (hm : 1 ≤ m) (i : Fin n)
    (Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)) :
    ‖coordVPOp m i Φ‖ ≤ 3 * ‖Φ‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro u
  rw [coordVPOp_apply]
  have hk_int : Integrable (vpKernel m) AddCircle.haarAddCircle :=
    (vpKernel m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbd : ∀ z : AddCircle (2 * Real.pi), ‖sliceMap i Φ u z‖ ≤ ‖Φ‖ := fun _ ↦
    Φ.norm_coe_le_norm _
  exact (AddCircle.norm_circleConv_le_of_norm_le hk_int hbd (u i)).trans
    (mul_le_mul_of_nonneg_right (integral_norm_vpKernel_le hm) (norm_nonneg Φ))

private theorem coordVPOp_even {n : ℕ} (m : ℕ) (i j : Fin n)
    {Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)}
    (heven : ∀ j u t, Φ (Function.update u j (-t)) = Φ (Function.update u j t))
    (u : Fin n → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    coordVPOp m i Φ (Function.update u j (-t)) =
      coordVPOp m i Φ (Function.update u j t) := by
  rcases eq_or_ne j i with rfl | hji
  · simp only [coordVPOp_eq_integral, Function.update_idem, Function.update_self]
    rw [← MeasureTheory.integral_neg_eq_self _ AddCircle.haarAddCircle]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [vpKernel_neg]
    congr 1
    rw [show -t - -w = -(t - w) by abel]
    exact heven j u (t - w)
  · simp only [coordVPOp_eq_integral, Function.update_of_ne (Ne.symm hji)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    congr 1
    rw [Function.update_comm hji, Function.update_comm hji]
    exact heven j _ t

private theorem coordVPOp_indep {n : ℕ} (m : ℕ) (i j : Fin n) (hji : j ≠ i)
    {Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)}
    (hindep : ∀ u t, Φ (Function.update u j t) = Φ u)
    (u : Fin n → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
    coordVPOp m i Φ (Function.update u j t) = coordVPOp m i Φ u := by
  simp only [coordVPOp_eq_integral, Function.update_of_ne (Ne.symm hji)]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  congr 1
  rw [Function.update_comm hji]
  exact hindep _ t

private theorem coordVPOp_im_eq_zero {n : ℕ} (m : ℕ) (i : Fin n)
    {Φ : C(Fin n → AddCircle (2 * Real.pi), ℂ)} (hreal : ∀ u, (Φ u).im = 0)
    (u : Fin n → AddCircle (2 * Real.pi)) : (coordVPOp m i Φ u).im = 0 := by
  rw [coordVPOp_eq_integral]
  have hint : Integrable (fun w : AddCircle (2 * Real.pi) ↦
      vpKernel m w * Φ (Function.update u i (u i - w))) AddCircle.haarAddCircle :=
    (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
      vpKernel m w * Φ (Function.update u i (u i - w))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have him : (∫ w : AddCircle (2 * Real.pi),
      vpKernel m w * Φ (Function.update u i (u i - w)) ∂AddCircle.haarAddCircle).im =
      ∫ w : AddCircle (2 * Real.pi),
        (vpKernel m w * Φ (Function.update u i (u i - w))).im ∂AddCircle.haarAddCircle := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  rw [him]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.mul_im, vpKernel_im, hreal]

private noncomputable def coordFourierCoeffRe {n : ℕ} (i : Fin n) (k : ℤ)
    (G_op : C(Fin n → AddCircle (2 * Real.pi), ℂ)) : C(Fin n → AddCircle (2 * Real.pi), ℂ) where
  toFun u := ((fourierCoeff (T := 2 * Real.pi) (fun t ↦ G_op (Function.update u i t)) k).re : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (Complex.continuous_re.comp <|
    (continuous_of_dominated (μ := AddCircle.haarAddCircle) (bound := fun _ ↦ ‖G_op‖)
      (fun u ↦ (by fun_prop : Continuous fun w : AddCircle (2 * Real.pi) ↦
        fourier (T := 2 * Real.pi) (-k) w * G_op (Function.update u i w)).aestronglyMeasurable)
      (fun u ↦ Eventually.of_forall fun w ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]; exact G_op.norm_coe_le_norm _)
      (integrable_const _)
      (Eventually.of_forall fun w ↦ continuous_const.mul
        (G_op.continuous.comp (continuous_id.update i continuous_const)))).congr
      fun _ ↦ by simp [fourierCoeff])

private theorem totalDegree_aeval_poly_le {σ : Type*} (P : Polynomial ℝ)
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ 1) :
    (P.aeval q).totalDegree ≤ P.natDegree := by
  rw [show P.aeval q = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • q ^ i by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        map_pow, Polynomial.aeval_X]]
  refine (totalDegree_finsetSum (Finset.range (P.natDegree + 1)) _).trans
    (Finset.sup_le fun i hi ↦ (totalDegree_smul_le _ _).trans ((totalDegree_pow q i).trans
      ((Nat.mul_le_mul_left i hq).trans (by rw [Finset.mem_range] at hi; omega))))

private theorem vars_aeval_poly_subset {σ : Type*} (P : Polynomial ℝ)
    (q : MvPolynomial σ ℝ) : (P.aeval q).vars ⊆ q.vars := by
  classical
  rw [show P.aeval q = ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * q ^ i by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; rfl]
  exact (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun i _ ↦
    (vars_mul _ _).trans (by rw [vars_C, Finset.empty_union]; exact vars_pow q i))

private theorem chebMv_props {n N₁ : ℕ} (i₀ : Fin n) (k : Finset.Icc (-(N₁ : ℤ)) N₁) :
    let q : MvPolynomial (Fin n) ℝ := (Polynomial.Chebyshev.T ℝ k.1).aeval (X i₀)
    q.totalDegree ≤ N₁ ∧ (∀ j ∈ q.vars, j = i₀) ∧ ∀ u : Fin n → AddCircle (2 * Real.pi),
      MvPolynomial.eval (fun i ↦ cosLift (u i)) q =
        (Polynomial.Chebyshev.T ℝ k.1).eval (cosLift (u i₀)) := by
  refine ⟨(totalDegree_aeval_poly_le _ (by simp [totalDegree_X])).trans
    (by rw [Polynomial.Chebyshev.natDegree_T]; have := Finset.mem_Icc.mp k.2; omega),
    fun j hj ↦ ?_, fun u ↦ ?_⟩
  · have h2 := vars_aeval_poly_subset (Polynomial.Chebyshev.T ℝ k.1) (X i₀) hj
    rwa [vars_X, Finset.mem_singleton] at h2
  · set P_T : Polynomial ℝ := Polynomial.Chebyshev.T ℝ k.1
    rw [show P_T.aeval (X i₀ : MvPolynomial (Fin n) ℝ) =
        ∑ l ∈ Finset.range (P_T.natDegree + 1), C (P_T.coeff l) * (X i₀) ^ l by
      conv_lhs => rw [P_T.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; rfl,
      map_sum, show P_T.eval (cosLift (u i₀)) = ∑ l ∈ Finset.range (P_T.natDegree + 1),
        P_T.coeff l * cosLift (u i₀) ^ l by
        conv_lhs => rw [P_T.as_sum_range_C_mul_X_pow]
        simp [Polynomial.eval_finsetSum]]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem re_eq_sum_fourierCoeff_chebyshev {N : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) (heven : ∀ u, Q (-u) = Q u) (θ : ℝ) :
    (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      (fourierCoeff (T := 2 * Real.pi) Q k).re *
        (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) := by
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N
  set c := b.repr ⟨Q, hQ⟩
  have hsum : Q = ∑ k : Finset.Icc (-(N : ℤ)) N, c k • fourier (T := 2 * Real.pi) k.1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, AddCircle.coe_trigPolyBasis, b, c]
      using congrArg Subtype.val (b.sum_repr ⟨Q, hQ⟩).symm
  have lhs_eq : (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k : Finset.Icc (-(N : ℤ)) N,
      (fourierCoeff (T := 2 * Real.pi) Q k.1).re *
        (Polynomial.Chebyshev.T ℝ k.1).eval (Real.cos θ) := by
    conv_lhs => rw [show Q (θ : AddCircle (2 * Real.pi)) = ((1 / 2 : ℝ) : ℂ) *
      (Q (θ : AddCircle (2 * Real.pi)) + Q (-(θ : AddCircle (2 * Real.pi)))) by
      rw [heven]; push_cast; ring, ← AddCircle.coe_neg, hsum]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum,
      Polynomial.Chebyshev.T_real_cos]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : fourierCoeff (T := 2 * Real.pi) (⇑Q) k.1 = c k :=
      (AddCircle.trigPolyBasis_repr_apply (T := 2 * Real.pi) N ⟨Q, hQ⟩ k).symm
    rw [hck, fourier_coe_apply, fourier_coe_apply]
    set z : ℂ := ((k.1 : ℝ) * θ : ℂ)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
          z * Complex.I by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show 2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * ((-θ : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
          -(z * Complex.I) by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show c k * Complex.exp (z * Complex.I) + c k * Complex.exp (-(z * Complex.I)) =
          c k * (2 * Complex.cos z) by rw [Complex.cos]; field_simp,
      show Complex.cos z = (Real.cos ((k.1 : ℝ) * θ) : ℂ) by
        rw [Complex.ofReal_cos]; congr 1; dsimp only [z]; push_cast; rfl,
      show (((1 / 2 : ℝ) : ℂ) * (c k * (2 * (Real.cos ((k.1 : ℝ) * θ) : ℂ)))) =
          c k * (Real.cos ((k.1 : ℝ) * θ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact lhs_eq.trans (Finset.sum_attach (Finset.Icc (-(N : ℤ)) N) fun k ↦
    (fourierCoeff (T := 2 * Real.pi) Q k).re * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ))

private theorem four_sum_three_pow_le (n : ℕ) :
    4 * ∑ l ∈ Finset.range n, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ n := by
  have hgeom : 2 * ∑ l ∈ Finset.range n, (3 : ℝ) ^ l + 1 = (3 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, pow_succ]
        linarith
  linarith

private theorem isUnivarSmooth_coordSlice {n k : ℕ} {L : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMultivarUnmixedSmooth k L f) {x : Fin n → ℝ} (hx : x ∈ unitCube n) (m : Fin n) :
    IsUnivarSmooth k L (coordSlice f x m) := by
  rw [isMultivarUnmixedSmooth_iff] at hf
  rw [isUnivarSmooth_iff]
  have hmap : Set.MapsTo (Function.update x m) (Set.Icc (-1 : ℝ) 1) (unitCube n) := by
    intro t ht
    rw [mem_unitCube_iff]
    intro j
    rcases eq_or_ne j m with rfl | hjm
    · simpa using ht
    · simpa [hjm] using (mem_unitCube_iff.mp hx) j
  have hline : ContDiff ℝ k (fun t : ℝ ↦ Function.update x m t) := by
    have heq : (fun t : ℝ ↦ Function.update x m t) =
        fun t : ℝ ↦ Function.update x m 0 + t • Pi.single m 1 := by
      ext t j
      rcases eq_or_ne j m with rfl | hjm <;> simp [*]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  rw [coordSlice_def]
  refine ⟨hf.1.comp hline.contDiffOn hmap, fun t ht ↦ ?_⟩
  have hxt : Function.update x m t ∈ unitCube n := hmap ht
  have hslice_eq : (fun s ↦ f (Function.update x m s)) =
      coordSlice f (Function.update x m t) m := by
    ext s; simp [coordSlice_apply]
  have hbd := hf.2 m (Function.update x m t) hxt
  rw [hslice_eq]
  simpa [Function.update_self] using hbd

/-- **Repaired Multivariate Jackson's Theorem (`thm:multivar-jacksonsTheorem`, unmixed)**:
for `1 ≤ n`, `1 ≤ k`, `2 * n * k ≤ d`, and every coordinatewise `(k, L)`-smooth function `f`
(`IsMultivarUnmixedSmooth k L f`), there exists `P ∈ multivarPolySpace n d` satisfying
`|f x - MvPolynomial.eval x P| ≤ 2 * 3^n * ((π / 2)^k / favardFallingProd (d / (2 * n)) k * L)`
uniformly on `unitCube n`. -/
theorem multivar_unmixed_jacksons_theorem {n d k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 * n * k ≤ d) {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hf : IsMultivarUnmixedSmooth k L f) :
    ∃ P ∈ multivarPolySpace n d, ∀ x ∈ unitCube n,
      |f x - MvPolynomial.eval x P| ≤
        2 * (3 : ℝ) ^ n *
          ((Real.pi / 2) ^ k / Polynomial.favardFallingProd (d / (2 * n)) k * L) := by
  let m : ℕ := d / (2 * n)
  have hk_le_m : k ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hd)
  have hm : 1 ≤ m := le_trans hk hk_le_m
  have hk_m1 : k ≤ m + 1 := Nat.le_succ_of_le hk_le_m
  have hL_nonneg : 0 ≤ L := by
    let x0 : Fin n → ℝ := 0
    have hx0 : x0 ∈ unitCube n := mem_unitCube_iff.mpr fun _ ↦ by norm_num
    have h0 := ((isMultivarUnmixedSmooth_iff.mp hf).2 ⟨0, hn⟩ x0 hx0)
    exact (abs_nonneg _).trans h0
  let E₁ : ℝ := (Real.pi / 2) ^ k / Polynomial.favardFallingProd m k * L
  have hE₁_nonneg : 0 ≤ E₁ :=
    mul_nonneg (div_nonneg (by positivity) (Polynomial.favardFallingProd_pos hk_m1).le) hL_nonneg
  let mapCos : (Fin n → AddCircle (2 * Real.pi)) → (Fin n → ℝ) := fun u i ↦ cosLift (u i)
  have hmapCos_mem (u : Fin n → AddCircle (2 * Real.pi)) : mapCos u ∈ unitCube n := by
    rw [mem_unitCube_iff]
    intro i
    dsimp only [mapCos]
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective _ (u i)
    rw [← hθ, show (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) θ =
      (θ : AddCircle (2 * Real.pi)) from rfl, cosLift_coe]
    exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hmapCos_cont : Continuous mapCos :=
    continuous_pi fun i ↦ cosLift.continuous.comp (continuous_apply i)
  have hf_cont : Continuous (fun u : Fin n → AddCircle (2 * Real.pi) ↦ f (mapCos u)) :=
    (isMultivarUnmixedSmooth_iff.mp hf).1.continuousOn.comp_continuous hmapCos_cont hmapCos_mem
  let F : C(Fin n → AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun u ↦ (f (mapCos u) : ℂ), Complex.continuous_ofReal.comp hf_cont⟩
  have hF_even (j : Fin n) (u : Fin n → AddCircle (2 * Real.pi)) (t : AddCircle (2 * Real.pi)) :
      F (Function.update u j (-t)) = F (Function.update u j t) := by
    change ((f (mapCos (Function.update u j (-t))) : ℝ) : ℂ) =
      (f (mapCos (Function.update u j t)) : ℂ)
    congr 2; ext i
    rcases eq_or_ne i j with rfl | hij <;> simp [mapCos, cosLift_neg, *]
  have hT_err (i : Fin n) : ‖F - coordVPOp m i F‖ ≤ 4 * E₁ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro u
    let x : Fin n → ℝ := mapCos u
    have hx : x ∈ unitCube n := hmapCos_mem u
    have hsl := isUnivarSmooth_coordSlice hf hx i
    rw [isUnivarSmooth_iff] at hsl
    obtain ⟨p, hp_mem, hp_err⟩ :=
      Polynomial.exists_degreeLE_sup_sub_le_iteratedDeriv_favard hk_m1 hsl.1 hL_nonneg hsl.2
    let Q : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun w ↦ ((p.eval (cosLift w) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (p.continuous.comp cosLift.continuous)⟩
    have hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) m :=
      poly_cosLift_mem_trigPolySubspace p m hp_mem
    let sl : C(AddCircle (2 * Real.pi), ℂ) := sliceMap i F u
    have hsl_Q : ‖sl - Q‖ ≤ E₁ := by
      rw [ContinuousMap.norm_le _ hE₁_nonneg]
      intro w
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ w
      rw [show (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) θ =
        (θ : AddCircle (2 * Real.pi)) from rfl]
      have hcw : cosLift (θ : AddCircle (2 * Real.pi)) ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [cosLift_coe]; exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have heq_sl : sl (θ : AddCircle (2 * Real.pi)) =
          ((coordSlice f x i (cosLift (θ : AddCircle (2 * Real.pi))) : ℝ) : ℂ) := by
        rw [coordSlice_apply]
        change ((f (mapCos (Function.update u i (θ : AddCircle (2 * Real.pi)))) : ℝ) : ℂ) = _
        congr 2
        ext j
        rcases eq_or_ne j i with rfl | hji <;> simp [x, mapCos, *]
      rw [ContinuousMap.sub_apply, heq_sl]
      dsimp only [Q, ContinuousMap.coe_mk]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hp_err (cosLift (θ : AddCircle (2 * Real.pi))) hcw
    have hvp_id : AddCircle.circleConv (vpKernel m) Q = Q := circleConv_vpKernel_of_mem hm hQ_mem
    have hk_int : Integrable (vpKernel m) AddCircle.haarAddCircle :=
      (vpKernel m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hvp_diff : ‖AddCircle.circleConv (vpKernel m) sl (u i) - Q (u i)‖ ≤ 3 * E₁ := by
      rw [← hvp_id, show AddCircle.circleConv (vpKernel m) ⇑sl (u i) -
          AddCircle.circleConv (vpKernel m) ⇑Q (u i) =
          AddCircle.circleConv (vpKernel m) (⇑(sl - Q)) (u i) by
        rw [← Pi.sub_apply,
          ← AddCircle.circleConv_sub_right_of_continuous_left (vpKernel m).continuous
          (sl.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (Q.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]; rfl]
      refine (AddCircle.norm_circleConv_le_of_norm_le hk_int
        (fun z ↦ (ContinuousMap.norm_coe_le_norm (sl - Q) z).trans hsl_Q) (u i)).trans ?_
      exact mul_le_mul_of_nonneg_right (integral_norm_vpKernel_le hm) hE₁_nonneg
    have hF_sl : (F - coordVPOp m i F) u =
        (sl (u i) - Q (u i)) + (Q (u i) - AddCircle.circleConv (vpKernel m) sl (u i)) := by
      simp only [ContinuousMap.sub_apply, coordVPOp_apply, sl, sliceMap, ContinuousMap.coe_mk,
        Function.update_eq_self]
      ring
    rw [hF_sl]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖sl (u i) - Q (u i)‖ ≤ E₁ :=
      (ContinuousMap.norm_coe_le_norm (sl - Q) (u i)).trans hsl_Q
    have h2 : ‖Q (u i) - AddCircle.circleConv (vpKernel m) sl (u i)‖ ≤ 3 * E₁ := by
      rw [norm_sub_rev]; exact hvp_diff
    linarith
  let N₁ : ℕ := 2 * m - 1
  have hstage : ∀ d' : ℕ, d' ≤ n →
      ∃ H_d : C(Fin n → AddCircle (2 * Real.pi), ℂ),
        ‖F - H_d‖ ≤ (∑ l ∈ Finset.range d', (3 : ℝ) ^ l) * (4 * E₁) ∧
        ∃ (ι : Type) (_ : Fintype ι) (Ps : ι → MvPolynomial (Fin n) ℝ)
          (Φs : ι → C(Fin n → AddCircle (2 * Real.pi), ℂ)),
          (∀ q, (Ps q).totalDegree ≤ d' * N₁) ∧ (∀ q, ∀ j ∈ (Ps q).vars, j.1 < d') ∧
          (∀ q u, (Φs q u).im = 0) ∧
          (∀ q (j : Fin n) u t, Φs q (Function.update u j (-t)) = Φs q (Function.update u j t)) ∧
          (∀ q (j : Fin n), j.1 < d' → ∀ u t, Φs q (Function.update u j t) = Φs q u) ∧
          (∀ u, H_d u = ∑ q : ι,
            ((MvPolynomial.eval (fun i ↦ cosLift (u i)) (Ps q) : ℝ) : ℂ) * Φs q u) := by
    intro d'
    induction d' with
    | zero =>
        intro _
        exact ⟨F, by simp, PUnit, inferInstance, fun _ ↦ 1, fun _ ↦ F,
          fun _ ↦ by simp, fun _ _ hj ↦ by simp at hj, fun _ _ ↦ Complex.ofReal_im _,
          fun _ ↦ hF_even, fun _ _ hj ↦ by omega, fun _ ↦ by simp⟩
    | succ d' ih =>
        intro hd'
        obtain ⟨H_d, hH_err, ι, hfin, Ps, Φs, hdeg, hvars, hreal, heven, hindep, hexp⟩ :=
          ih (by omega)
        let i₀ : Fin n := ⟨d', hd'⟩
        refine ⟨coordVPOp m i₀ H_d, ?_, ?_⟩
        · rw [show F - coordVPOp m i₀ H_d =
              (F - coordVPOp m i₀ F) + coordVPOp m i₀ (F - H_d) by
            rw [coordVPOp_sub]; abel]
          refine (norm_add_le _ _).trans ((add_le_add (hT_err i₀)
            ((norm_coordVPOp_le hm i₀ _).trans
              (mul_le_mul_of_nonneg_left hH_err (by positivity)))).trans_eq ?_)
          rw [show (∑ l ∈ Finset.range (d' + 1), (3 : ℝ) ^ l) =
              1 + 3 * ∑ l ∈ Finset.range d', (3 : ℝ) ^ l by
            rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
            congr 1; exact Finset.sum_congr rfl fun l _ ↦ pow_succ' 3 l]
          ring
        · let K_idx := Finset.Icc (-(N₁ : ℤ)) N₁
          let chebMv (k_i : K_idx) : MvPolynomial (Fin n) ℝ :=
            (Polynomial.Chebyshev.T ℝ k_i.1).aeval (X i₀)
          let Ps' (pk : ι × K_idx) : MvPolynomial (Fin n) ℝ := Ps pk.1 * chebMv pk.2
          let Φs' (pk : ι × K_idx) : C(Fin n → AddCircle (2 * Real.pi), ℂ) :=
            coordFourierCoeffRe i₀ pk.2.1 (coordVPOp m i₀ (Φs pk.1))
          refine ⟨ι × K_idx, inferInstance, Ps', Φs', fun pk ↦ ?_, fun pk j hj ↦ ?_,
            fun _ _ ↦ by dsimp only [Φs', coordFourierCoeffRe]; exact Complex.ofReal_im _,
            fun pk j u t ↦ ?_, fun pk j hj u t ↦ ?_, fun u ↦ ?_⟩
          · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hdeg pk.1)
              (chebMv_props i₀ pk.2).1).trans (by rw [Nat.succ_mul]))
          · rcases Finset.mem_union.mp (vars_mul _ _ hj) with h1 | h2
            · exact Nat.lt_succ_of_lt (hvars pk.1 j h1)
            · rw [(chebMv_props i₀ pk.2).2.1 j h2]; simp [i₀]
          · dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; congr 2
            rcases eq_or_ne j i₀ with rfl | hji
            · simp only [Function.update_idem]
            · simp only [fourierCoeff]
              refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
              dsimp only; congr 1
              rw [Function.update_comm hji, Function.update_comm hji]
              exact coordVPOp_even m i₀ j (heven pk.1) _ t
          · dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; congr 2
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjd | hjd
            · subst i₀; obtain rfl : j = ⟨d', hd'⟩ := Fin.ext hjd; simp only [Function.update_idem]
            · have hji : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hjd
              simp only [fourierCoeff]
              refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
              dsimp only; congr 1
              rw [Function.update_comm hji]
              exact coordVPOp_indep m i₀ j hji (hindep pk.1 j hjd) _ t
          · have hP_const (q : ι) (t : AddCircle (2 * Real.pi)) :
                MvPolynomial.eval (fun i ↦ cosLift ((Function.update u i₀ t) i)) (Ps q) =
                  MvPolynomial.eval (fun i ↦ cosLift (u i)) (Ps q) :=
              eval₂Hom_congr' rfl (fun j hj _ ↦ by
                rw [Function.update_of_ne fun h ↦ by
                  subst h; exact (lt_irrefl d') (hvars q _ hj)])
                rfl
            have hT_lin : coordVPOp m i₀ H_d u = ∑ q : ι,
                ((MvPolynomial.eval (fun i ↦ cosLift (u i)) (Ps q) : ℝ) : ℂ) *
                  coordVPOp m i₀ (Φs q) u := by
              simp only [coordVPOp_eq_integral, hexp]
              have hswap (w : AddCircle (2 * Real.pi)) :
                  vpKernel m w * ∑ q : ι, ((MvPolynomial.eval
                    (fun i ↦ cosLift ((Function.update u i₀ (u i₀ - w)) i)) (Ps q) : ℝ) : ℂ) *
                    Φs q (Function.update u i₀ (u i₀ - w)) =
                    ∑ q : ι, ((MvPolynomial.eval (fun i ↦ cosLift (u i)) (Ps q) : ℝ) : ℂ) *
                      (vpKernel m w * Φs q (Function.update u i₀ (u i₀ - w))) := by
                simp_rw [hP_const, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              simp_rw [hswap]
              rw [integral_finsetSum _ fun _ _ ↦
                (by fun_prop : Continuous fun w ↦ _).integrable_of_hasCompactSupport
                  (.of_compactSpace _)]
              exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
            rw [hT_lin, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            set sl_q := sliceMap i₀ (Φs q) u
            let Q_sl : C(AddCircle (2 * Real.pi), ℂ) :=
              ⟨AddCircle.circleConv (vpKernel m) sl_q,
                AddCircle.continuous_circleConv_left (vpKernel m).continuous
                  (sl_q.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩
            have hQ_mem : Q_sl ∈ AddCircle.trigPolySubspace (2 * Real.pi) N₁ :=
              AddCircle.circleConv_mem_trigPolySubspace (vpKernel_mem_trigPolySubspace hm) sl_q
            have hQ_eq (t : AddCircle (2 * Real.pi)) :
                Q_sl t = coordVPOp m i₀ (Φs q) (Function.update u i₀ t) := by
              rw [coordVPOp_apply, sliceMap_update_self, Function.update_self]; rfl
            have hQ_even (s : AddCircle (2 * Real.pi)) : Q_sl (-s) = Q_sl s := by
              rw [hQ_eq, hQ_eq]
              exact coordVPOp_even m i₀ i₀ (heven q) u s
            obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective _ (u i₀)
            have hθ' : (θ : AddCircle (2 * Real.pi)) = u i₀ := hθ
            have hQ_re : (Q_sl (u i₀)).re = ∑ k_i : K_idx,
                (fourierCoeff (T := 2 * Real.pi)
                  (fun t ↦ coordVPOp m i₀ (Φs q) (Function.update u i₀ t)) k_i.1).re *
                MvPolynomial.eval (fun i ↦ cosLift (u i)) (chebMv k_i) := by
              rw [← hθ', re_eq_sum_fourierCoeff_chebyshev hQ_mem hQ_even θ, ← Finset.sum_attach]
              refine Finset.sum_congr rfl fun k_i _ ↦ ?_
              rw [(chebMv_props i₀ k_i).2.2 u, ← hθ', cosLift_coe,
                show fourierCoeff (T := 2 * Real.pi) (⇑Q_sl) k_i.1 = _ by rw [funext hQ_eq]]
            have hQ_val : coordVPOp m i₀ (Φs q) u = ∑ k_i : K_idx,
                ((MvPolynomial.eval (fun i ↦ cosLift (u i)) (chebMv k_i) : ℝ) : ℂ) *
                  Φs' (q, k_i) u := by
              rw [show coordVPOp m i₀ (Φs q) u =
                  ((coordVPOp m i₀ (Φs q) u).re : ℂ) from Complex.ext rfl
                    (by simp [coordVPOp_im_eq_zero m i₀ (hreal q) u]),
                show (coordVPOp m i₀ (Φs q) u).re = (Q_sl (u i₀)).re by
                  rw [hQ_eq, Function.update_eq_self],
                hQ_re, Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun k_i _ ↦ by
                dsimp only [Φs', coordFourierCoeffRe, ContinuousMap.coe_mk]; push_cast; ring
            rw [hQ_val, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k_i _ ↦ by
              dsimp only [Ps']; rw [map_mul, Complex.ofReal_mul]; ring
  obtain ⟨H_n, hH_err, ι, hfin, Ps, Φs, hdeg, -, -, -, hindep, hexp⟩ := hstage n le_rfl
  have hconst (q : ι) (u : Fin n → AddCircle (2 * Real.pi)) : Φs q u = Φs q 0 := by
    have hupd (r : ℕ) (hr : r ≤ n) :
        Φs q (fun i : Fin n ↦ if i.1 < r then (0 : AddCircle (2 * Real.pi)) else u i) =
          Φs q u := by
      induction r with
      | zero => simp
      | succ r ih =>
          rw [show (fun i : Fin n ↦ if i.1 < r + 1 then (0 : AddCircle (2 * Real.pi)) else u i) =
              Function.update (fun i : Fin n ↦ if i.1 < r then 0 else u i) ⟨r, hr⟩ 0 by
            ext i
            rcases eq_or_ne i ⟨r, hr⟩ with rfl | hir
            · simp
            · rw [Function.update_of_ne hir]
              have hne : i.1 ≠ r := fun h ↦ hir (Fin.ext h)
              by_cases hlt : i.1 < r <;> simp [hlt, show (i.1 < r + 1) ↔ i.1 < r by omega],
            hindep q ⟨r, hr⟩ hr, ih (by omega)]
    simpa only [Fin.is_lt, ↓reduceIte, Pi.zero_def] using (hupd n le_rfl).symm
  let P : MvPolynomial (Fin n) ℝ := ∑ q : ι, (Φs q 0).re • Ps q
  have hP_deg : P.totalDegree ≤ d := by
    refine (totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun q _ ↦ ?_)
    refine (totalDegree_smul_le _ _).trans ((hdeg q).trans ?_)
    have hN1 : N₁ ≤ 2 * m := by dsimp [N₁]; omega
    calc n * N₁ ≤ n * (2 * m) := Nat.mul_le_mul_left n hN1
      _ = (2 * n) * m := by ring
      _ ≤ d := Nat.mul_div_le d (2 * n)
  refine ⟨P, (MvPolynomial.mem_restrictTotalDegree (Fin n) d P).mpr hP_deg, fun x hx ↦ ?_⟩
  let u : Fin n → AddCircle (2 * Real.pi) := fun i ↦ (Real.arccos (x i) : AddCircle (2 * Real.pi))
  have hcos_u (i : Fin n) : cosLift (u i) = x i := by
    have hi := mem_unitCube_iff.mp hx i
    exact Real.cos_arccos hi.1 hi.2
  have hmap_u : mapCos u = x := funext hcos_u
  have hP_re : (H_n u).re = MvPolynomial.eval x P := by
    rw [hexp u, Complex.re_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hconst q u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      smul_eq_C_mul, map_mul, eval_C, mul_comm]
    simp_rw [hcos_u]
  have h1 : |f x - MvPolynomial.eval x P| ≤ (4 * ∑ l ∈ Finset.range n, (3 : ℝ) ^ l) * E₁ := by
    rw [show f x - MvPolynomial.eval x P = ((F u).re - (H_n u).re) by
      rw [hP_re]
      change _ = ((f (mapCos u) : ℝ) : ℂ).re - _
      rw [Complex.ofReal_re, hmap_u], ← Complex.sub_re]
    refine ((Complex.abs_re_le_norm _).trans
      (((F - H_n).norm_coe_le_norm u).trans hH_err)).trans_eq ?_
    ring
  refine h1.trans ((mul_le_mul_of_nonneg_right (four_sum_three_pow_le n) hE₁_nonneg).trans_eq ?_)
  dsimp only [E₁, m]

/-- Explicit degree bound for `ε`-approximation of `(k, L)`-smooth `n`-variate functions on
`[-1, 1]^n`: `0` when `n = 0`, and `2 * n * (⌈(π / 2) * (2 * 3^n * L / ε)^(1/k)⌉ + k)` for
`n ≥ 1`. -/
noncomputable def multivarSmoothDegBound (n k : ℕ) (L ε : ℝ) : ℕ :=
  if n = 0 then 0
  else 2 * n * (Nat.ceil ((Real.pi / 2) * (2 * (3 : ℝ) ^ n * L / ε) ^ ((1 : ℝ) / (k : ℝ))) + k)

theorem multivarSmoothDegBound_def (n k : ℕ) (L ε : ℝ) :
    multivarSmoothDegBound n k L ε = if n = 0 then 0 else
      2 * n * (Nat.ceil ((Real.pi / 2) * (2 * (3 : ℝ) ^ n * L / ε) ^ ((1 : ℝ) / (k : ℝ))) + k) :=
  by rfl

private theorem le_favardFallingProd_of_le {m k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm : c ≤ (m : ℝ)) : c ^ k ≤ Polynomial.favardFallingProd (m + k) k := by
  have hprod : ∀ r ≤ k, c ^ r ≤ ∏ j ∈ Finset.range r, (((m + k : ℕ) : ℝ) + 1 - (j : ℝ)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
        rw [pow_succ, Finset.prod_range_succ]
        have hr_le : r ≤ k := Nat.le_of_succ_le hr
        have hfac : c ≤ (((m + k : ℕ) : ℝ) + 1 - (r : ℝ)) := by
          have hr_cast : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le
          push_cast; exact hm.trans (by linarith)
        have hih := ih hr_le
        exact mul_le_mul hih hfac hc ((pow_nonneg hc r).trans hih)
  simpa [Polynomial.favardFallingProd_def] using hprod k le_rfl

/-- **Repaired Multivariate `(k, L)`-Smooth Approximation (`cor:kl-smooth-error-multivar`)**:
for any `1 ≤ k`, `ε > 0`, and unmixed `(k, L)`-smooth function `f : (Fin n → ℝ) → ℝ`, there exists
`P ∈ multivarPolySpace n (multivarSmoothDegBound n k L ε)` with `|f x - MvPolynomial.eval x P| ≤ ε`
for every `x ∈ unitCube n`. -/
theorem multivar_unmixed_smooth_approx {n k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε)
    {f : (Fin n → ℝ) → ℝ} (hf : IsMultivarUnmixedSmooth k L f) :
    ∃ P ∈ multivarPolySpace n (multivarSmoothDegBound n k L ε),
      ∀ x ∈ unitCube n, |f x - MvPolynomial.eval x P| ≤ ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨MvPolynomial.C (f 0), ?_, fun x _ ↦ ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree, multivarSmoothDegBound_def]
      simp
    · rw [Subsingleton.elim x 0, MvPolynomial.eval_C, sub_self, abs_zero]
      exact hε.le
  · have hn_ne : n ≠ 0 := hn.ne'
    let m0 : ℕ := Nat.ceil ((Real.pi / 2) * (2 * (3 : ℝ) ^ n * L / ε) ^ ((1 : ℝ) / (k : ℝ)))
    let m : ℕ := m0 + k
    let d : ℕ := 2 * n * m
    have hd_eq : multivarSmoothDegBound n k L ε = d := by
      simp [multivarSmoothDegBound_def, hn_ne, d, m, m0]
    have hdiv : d / (2 * n) = m := Nat.mul_div_right m (by positivity)
    have hL_nonneg : 0 ≤ L := by
      let x0 : Fin n → ℝ := 0
      have hx0 : x0 ∈ unitCube n := mem_unitCube_iff.mpr fun _ ↦ by norm_num
      exact (abs_nonneg _).trans ((isMultivarUnmixedSmooth_iff.mp hf).2 ⟨0, hn⟩ x0 hx0)
    obtain ⟨P, hP_mem, hP_err⟩ :=
      multivar_unmixed_jacksons_theorem hn hk (Nat.mul_le_mul_left (2 * n) (Nat.le_add_left k m0))
        hf
    rw [show 2 * n * (m0 + k) = multivarSmoothDegBound n k L ε from hd_eq.symm] at hP_mem
    refine ⟨P, hP_mem, fun x hx ↦ (hP_err x hx).trans ?_⟩
    rw [hdiv]
    rcases hL_nonneg.eq_or_lt with rfl | hL_pos
    · simp [hε.le]
    · set R : ℝ := (Real.pi / 2) * (2 * (3 : ℝ) ^ n * L / ε) ^ ((1 : ℝ) / (k : ℝ))
      have hR_pos : 0 < R := by positivity
      have hfav_ge : R ^ k ≤ Polynomial.favardFallingProd m k :=
        le_favardFallingProd_of_le hR_pos.le (Nat.le_ceil R)
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hRk : R ^ k = (Real.pi / 2) ^ k * (2 * (3 : ℝ) ^ n * L / ε) := by
        dsimp [R]
        rw [mul_pow, ← Real.rpow_natCast ((2 * (3 : ℝ) ^ n * L / ε) ^ ((1 : ℝ) / (k : ℝ))) k,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_ne, Real.rpow_one]
      have hdiv_le : 2 * (3 : ℝ) ^ n * ((Real.pi / 2) ^ k / Polynomial.favardFallingProd m k * L) ≤
          2 * (3 : ℝ) ^ n * ((Real.pi / 2) ^ k / R ^ k * L) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL_pos.le) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hR_pos k) hfav_ge
      refine hdiv_le.trans_eq ?_
      rw [hRk]
      have hpi_ne : (Real.pi / 2) ^ k ≠ 0 := pow_ne_zero _ (by positivity)
      have h3_ne : (3 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hpi_ne, hL_pos.ne', hε.ne', h3_ne]

/-! ### 2. Fréchet Mixed-Partial Multivariate Jackson Theorems -/

private theorem uniqueDiffOn_unitCube (n : ℕ) : UniqueDiffOn ℝ (unitCube n) := by
  have hconv : Convex ℝ (unitCube n) := by
    rw [show unitCube n = Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 by
      ext x; simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc]]
    exact convex_pi fun _ _ ↦ convex_Icc (-1) 1
  have hint : (interior (unitCube n)).Nonempty := by
    refine ⟨0, ?_⟩
    have hsub : (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ⊆ unitCube n := fun y hy ↦ by
      rw [mem_unitCube_iff]
      intro i
      exact Ioo_subset_Icc_self (hy i (Set.mem_univ i))
    have hopen : IsOpen (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    exact interior_maximal hsub hopen fun i _ ↦ by norm_num
  exact uniqueDiffOn_convex hconv hint

/-- Full `k`-th Fréchet boundedness (`IsMultivarMixedSmooth k L f`) implies coordinatewise
unmixed smoothness (`IsMultivarUnmixedSmooth k L f`). -/
theorem isMultivarMixedSmooth_to_unmixed {n k : ℕ} {L : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMultivarMixedSmooth k L f) : IsMultivarUnmixedSmooth k L f := by
  rw [isMultivarMixedSmooth_iff] at hf
  rw [isMultivarUnmixedSmooth_iff]
  refine ⟨hf.1, fun m x hx ↦ ?_⟩
  let e_m : Fin n → ℝ := Pi.single m 1
  let L_m : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e_m
  let g : ℝ →ᴬ[ℝ] (Fin n → ℝ) :=
    { toFun := fun t ↦ Function.update x m 0 + t • e_m
      linear := (LinearMap.id (R := ℝ)).smulRight e_m
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, add_smul]
        abel
      cont := by fun_prop }
  have hg_contLinear : g.contLinear = L_m :=
    ContinuousLinearMap.ext fun t ↦ by simp [g, L_m]
  have hpre : g ⁻¹' (unitCube n) = Set.Icc (-1 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, mem_unitCube_iff, g, ContinuousAffineMap.coe_mk]
    constructor
    · intro h
      simpa [e_m] using h m
    · intro ht i
      rcases eq_or_ne i m with rfl | him
      · simpa [e_m] using ht
      · simpa [e_m, him] using (mem_unitCube_iff.mp hx) i
  have hcomp : coordSlice f x m = f ∘ g := by
    ext t
    simp only [coordSlice_apply, Function.comp_apply]
    congr 1; ext i
    rcases eq_or_ne i m with rfl | him <;> simp [g, e_m, *]
  have htay := (hf.1.ftaylorSeriesWithin (uniqueDiffOn_unitCube n)).comp_continuousAffineMap g
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hxm_mem : x m ∈ Set.Icc (-1 : ℝ) 1 := mem_unitCube_iff.mp hx m
  have hxm_g : g (x m) = x := by
    ext i
    rcases eq_or_ne i m with rfl | him <;> simp [g, e_m, *]
  have heq_fderiv : iteratedFDerivWithin ℝ k (coordSlice f x m) (Set.Icc (-1 : ℝ) 1) (x m) =
      (iteratedFDerivWithin ℝ k f (unitCube n) x).compContinuousLinearMap fun _ ↦ g.contLinear := by
    have h1 := htay.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) le_rfl
      (by rwa [hpre]) (by rwa [hpre] : x m ∈ g ⁻¹' unitCube n)
    rw [hxm_g, hpre] at h1
    rw [hcomp]
    exact h1.symm
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, heq_fderiv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hg_contLinear,
    L_m, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDerivWithin ℝ k f (unitCube n) x).le_opNorm _).trans ?_
  have he_norm : ‖e_m‖ ≤ 1 := by simp [e_m, Pi.norm_single]
  have hprod : (∏ _i : Fin k, ‖e_m‖) ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) he_norm
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by simpa using hf.2 x hx)

/-- **Unconditional Fréchet-Smooth Multivariate Jackson Theorem** on `unitCube n`: requires no
open neighborhood of `unitCube n` and gives an explicit `L`-proportional bound for `d ≥ 2 * n * k`.
-/
theorem multivar_mixed_jacksons_unconditional {n d k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 * n * k ≤ d) {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hf : IsMultivarMixedSmooth k L f) :
    ∃ P ∈ multivarPolySpace n d, ∀ x ∈ unitCube n,
      |f x - MvPolynomial.eval x P| ≤
        2 * (3 : ℝ) ^ n *
          ((Real.pi / 2) ^ k / Polynomial.favardFallingProd (d / (2 * n)) k * L) :=
  multivar_unmixed_jacksons_theorem hn hk hd (isMultivarMixedSmooth_to_unmixed hf)

/-- **Fréchet-Smooth Multivariate Polynomial Approximation** on `unitCube n` (`ε`-tolerance form):
requires no open neighborhood of `unitCube n`. -/
theorem multivar_mixed_smooth_approx {n k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε)
    {f : (Fin n → ℝ) → ℝ} (hf : IsMultivarMixedSmooth k L f) :
    ∃ P ∈ multivarPolySpace n (multivarSmoothDegBound n k L ε),
      ∀ x ∈ unitCube n, |f x - MvPolynomial.eval x P| ≤ ε :=
  multivar_unmixed_smooth_approx hk hε (isMultivarMixedSmooth_to_unmixed hf)

/-- **Full-Rate Multivariate Jackson Theorem (`O(d^{-k})` for all `d ≥ 1`)** via `PaperLib`'s
`MvPolynomial.exists_poly_approx_of_contDiffOn_holder`: for `1 ≤ k` and `f` of class `C^k` on an
open neighborhood `U` of `unitCube n`, there exists `C > 0` such that for every `d ≥ 1` there is
`P ∈ multivarPolySpace n d` with `|f x - MvPolynomial.eval x P| ≤ C * (d : ℝ) ^ (-(k : ℝ))`
uniformly on `unitCube n`. -/
theorem multivar_mixed_jacksons_theorem {n k : ℕ} (hk : 1 ≤ k) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : unitCube n ⊆ U) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ k f U) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∃ P ∈ multivarPolySpace n d,
      ∀ x ∈ unitCube n, |f x - MvPolynomial.eval x P| ≤ C * (d : ℝ) ^ (-(k : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun d _ ↦ ⟨MvPolynomial.C (f 0), ?_, fun x _ ↦ ?_⟩⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]; simp
    · rw [Subsingleton.elim x 0, MvPolynomial.eval_C, sub_self, abs_zero]; positivity
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
    let K : Set (EuclideanSpace ℝ (Fin n)) := e ⁻¹' (unitCube n)
    let U' : Set (EuclideanSpace ℝ (Fin n)) := e ⁻¹' U
    have hK_cpt : IsCompact K := by
      have hcube : IsCompact (unitCube n) := by
        rw [show unitCube n = Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 by
          ext x; simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc]]
        exact isCompact_univ_pi fun _ ↦ isCompact_Icc
      exact e.toHomeomorph.isCompact_preimage.mpr hcube
    have hU'_open : IsOpen U' := hU.preimage e.continuous
    have hKU' : K ⊆ U' := Set.preimage_mono hsub
    obtain ⟨r, hr_pos, hr_sub⟩ := hK_cpt.exists_thickening_subset_open hU'_open hKU'
    let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening (r / 2) K
    have hV_open : IsOpen V := Metric.isOpen_thickening
    have hKV : K ⊆ V := Metric.self_subset_thickening (half_pos hr_pos) K
    have hV_sub_cb : closure V ⊆ U' := by
      refine (Metric.closure_thickening_subset_cthickening (r / 2) K).trans ?_
      exact (Metric.cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) K).trans hr_sub
    have hVU' : V ⊆ U' := subset_closure.trans hV_sub_cb
    have hV_conv : Convex ℝ V := by
      have hK_conv : Convex ℝ K := by
        have hcube_conv : Convex ℝ (unitCube n) := by
          rw [show unitCube n = Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 by
            ext x; simp only [mem_unitCube_iff, Set.mem_univ_pi, Set.mem_Icc]]
          exact convex_pi fun _ _ ↦ convex_Icc (-1) 1
        exact hcube_conv.linear_preimage e.toLinearMap
      exact hK_conv.thickening (r / 2)
    let g : EuclideanSpace ℝ (Fin n) → ℝ := f ∘ e
    have hg : ContDiffOn ℝ k g U' := hf.comp_continuousLinearMap e.toContinuousLinearMap
    let cb : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening (r / 2) K
    have hcb_cpt : IsCompact cb := hK_cpt.cthickening
    have hcb_sub : cb ⊆ U' :=
      (Metric.cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) K).trans hr_sub
    have hV_cb : V ⊆ cb := Metric.thickening_subset_cthickening (r / 2) K
    have hcont1 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ (k - 1) g y‖) cb := by
      refine ContinuousOn.norm ?_
      exact ((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.sub_le k 1)
        hU'_open.uniqueDiffOn).mono hcb_sub).congr fun y hy ↦
        (iteratedFDerivWithin_of_isOpen _ hU'_open (hcb_sub hy)).symm
    have hcont2 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ k g y‖) cb := by
      refine ContinuousOn.norm ?_
      exact ((hg.continuousOn_iteratedFDerivWithin le_rfl hU'_open.uniqueDiffOn).mono
        hcb_sub).congr fun y hy ↦ (iteratedFDerivWithin_of_isOpen _ hU'_open (hcb_sub hy)).symm
    obtain ⟨M₁, hM₁⟩ := hcb_cpt.exists_bound_of_continuousOn hcont1
    obtain ⟨M₂, hM₂⟩ := hcb_cpt.exists_bound_of_continuousOn hcont2
    have hhold : HolderOnWith (M₂.toNNReal + 2 * M₁.toNNReal) (1 : ℝ≥0)
        (iteratedFDeriv ℝ (k - 1) g) V :=
      (hg.mono hVU').holderOnWith_iteratedFDeriv_of_lt hV_open hV_conv (Nat.sub_lt hk zero_lt_one)
        le_rfl
        (fun y hy ↦ by
          simpa [Real.norm_eq_abs] using (hM₁ y (hV_cb hy)).trans (Real.le_coe_toNNReal _))
        (fun y hy ↦ by
          rw [Nat.sub_add_cancel hk]
          simpa [Real.norm_eq_abs] using (hM₂ y (hV_cb hy)).trans (Real.le_coe_toNNReal _))
    obtain ⟨C, hC_pos, hC⟩ := MvPolynomial.exists_poly_approx_of_contDiffOn_holderOnWith
      (a := k - 1) (α := 1) zero_lt_one le_rfl hK_cpt (hg.of_le (by exact_mod_cast Nat.sub_le k 1))
      ⟨V, hV_open, hKV, hVU', M₂.toNNReal + 2 * M₁.toNNReal, hhold⟩
    refine ⟨C, hC_pos, fun d hd ↦ ?_⟩
    obtain ⟨P, hP_deg, hP_err⟩ := hC d hd
    refine ⟨P, (MvPolynomial.mem_restrictTotalDegree (Fin n) d P).mpr hP_deg, fun x hx ↦ ?_⟩
    have hxK : e.symm x ∈ K := by simp [K, hx]
    have herr := hP_err (e.symm x) hxK
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel hk
      exact_mod_cast this
    have hge : g (e.symm x) = f x := by
      dsimp only [g]
      rw [Function.comp_apply, e.apply_symm_apply]
    have hes : (fun i ↦ (e.symm x) i) = x := by
      ext i; simp [e]
    rw [hge, hes, hk_cast] at herr
    exact herr

/-! ### 3. Pointwise Matrix Approximation and Balanced-Tree Arithmetic Circuits -/

/-- **Pointwise Multivariate Matrix Approximation (`lem:pointwise-error-multivar`)**:
for any `1 ≤ k`, `ε > 0`, and coordinatewise `(k, L)`-smooth family `fBar`, there exists a family
`P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ` in `multivarPolySpace (N * D) d` with
`d = multivarSmoothDegBound (N * D) k L ε` approximating `multivarLift fBar` within `ε` in
`matSupNorm` on `matUnitCube N D`. -/
theorem pointwise_error_multivar {N D k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε)
    (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ)
    (hf : ∀ i j, IsMultivarUnmixedSmooth k L (fBar i j)) :
    ∃ P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ,
      (∀ i j, P i j ∈ multivarPolySpace (N * D) (multivarSmoothDegBound (N * D) k L ε)) ∧
      ∀ u ∈ matUnitCube N D,
        matSupNorm (Matrix.of (fun i j ↦ MvPolynomial.eval (flattenMat u) (P i j)) -
          multivarLift fBar u) ≤ ε := by
  choose P hP_mem hP_err using fun i j ↦ multivar_unmixed_smooth_approx hk hε (hf i j)
  refine ⟨P, hP_mem, fun u hu ↦ ?_⟩
  rw [matSupNorm_le_iff _ hε.le]
  intro i j
  rw [Matrix.sub_apply, Matrix.of_apply, multivarLift_apply, abs_sub_comm]
  exact hP_err i j (flattenMat u) (flattenMat_mem_unitCube_iff.mpr hu)

/-- Fréchet-smooth variant of `pointwise_error_multivar` (`lem:pointwise-error-multivar`). -/
theorem pointwise_error_multivar_mixed {N D k : ℕ} (hk : 1 ≤ k) {L ε : ℝ} (hε : 0 < ε)
    (fBar : Fin N → Fin D → (Fin (N * D) → ℝ) → ℝ)
    (hf : ∀ i j, IsMultivarMixedSmooth k L (fBar i j)) :
    ∃ P : Fin N → Fin D → MvPolynomial (Fin (N * D)) ℝ,
      (∀ i j, P i j ∈ multivarPolySpace (N * D) (multivarSmoothDegBound (N * D) k L ε)) ∧
      ∀ u ∈ matUnitCube N D,
        matSupNorm (Matrix.of (fun i j ↦ MvPolynomial.eval (flattenMat u) (P i j)) -
          multivarLift fBar u) ≤ ε :=
  pointwise_error_multivar hk hε fBar fun i j ↦ isMultivarMixedSmooth_to_unmixed (hf i j)

end Papers.arxiv_2503_12295
