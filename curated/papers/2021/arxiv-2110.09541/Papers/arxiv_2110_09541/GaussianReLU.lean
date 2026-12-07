module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Arvinte, Jonathan I. Tamir,
   "Wideband and Entropy-Aware Deep Soft Bit Quantization", arXiv:2110.09541 (v1),
   https://arxiv.org/abs/2110.09541. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance

/-!
# Latent Variance of One-Hidden-Layer ReLU Networks at Initialization

This module formalizes Section III.B of Marius Arvinte and Jonathan I. Tamir,
*Wideband and Entropy-Aware Deep Soft Bit Quantization* (`arXiv:2110.09541v1`), under
standard Lean axioms:

- **Rademacher distribution**: the symmetric `±1` probability measure `rademacherMeasure` on `ℝ`,
  its expectation formula, and its almost-sure unit-square property.
- **Gaussian-Rademacher products (`lemma_one`)**: invariance of centered real Gaussian laws under
  independent Rademacher sign flips (`gaussianReal_zero_mul_rademacher`), and i.i.d. centered
  Gaussianity of `X *ᵥ Y` with component variance `n * v` when `X` has i.i.d. `𝒩(0, v)` entries
  and `Y` has independent i.i.d. Rademacher coordinates (`lemma_one`).
- **Moments of ReLU Gaussians (`lemma_two`)**: square-integrability, first moment `σ / √(2 * π)`,
  second moment `σ ^ 2 / 2`, and variance `(1 / 2 - 1 / (2 * π)) * σ ^ 2` of `relu X` for
  `X ~ 𝒩(0, σ ^ 2)`.
- **Latent output variance (`theorem_main`)**: zero mean and exact variance `2 * K ^ 2 * vv * vw`
  (`theorem_main_general`), specializing under Glorot initialization `vw = 2 / (5 * K)` and
  `vv = 2 / (4 * K + 1)` to `(8 / 5) * (K / (4 * K + 1)) < 2 / 5` (`theorem_main`,
  `theorem_main_variance_lt`), together with joint satisfiability on a concrete product
  probability space (`theorem_main_nonvacuous`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2110_09541

section Rademacher

/-- The symmetric Rademacher probability measure on `ℝ` assigning mass `1 / 2` each to `1`
and `-1`. -/
noncomputable def rademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

/-- Unfolding lemma for `rademacherMeasure`. -/
theorem rademacherMeasure_def :
    rademacherMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) :=
  rfl

/-- `rademacherMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure where
  measure_univ := by
    simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]

scoped[Papers.arxiv_2110_09541] attribute [instance] isProbabilityMeasure_rademacherMeasure

private lemma integral_rademacherMeasure_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f (-1) := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [rademacherMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Expectation of a real-valued function under `rademacherMeasure`. -/
theorem integral_rademacherMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (f 1 + f (-1)) / 2 := by
  rw [integral_rademacherMeasure_normed]
  simp only [smul_eq_mul]
  ring

/-- Almost every sample from `rademacherMeasure` satisfies `x ^ 2 = 1`. -/
theorem ae_rademacherMeasure_sq : ∀ᵐ x ∂rademacherMeasure, x ^ 2 = 1 := by
  have h1 : (∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)), x ^ 2 = 1) := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) measurable_const)]
    norm_num
  have h2 : (∀ᵐ x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)), x ^ 2 = 1) := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) measurable_const)]
    norm_num
  exact ae_add_measure_iff.mpr ⟨h1, h2⟩

end Rademacher

section LemmaOne

/-- Multiplying a centered real Gaussian random variable by an independent Rademacher random
variable preserves the centered Gaussian distribution. -/
theorem gaussianReal_zero_mul_rademacher {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {v : ℝ≥0} {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) P)
    (hY : HasLaw Y rademacherMeasure P) (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω * Y ω) (gaussianReal 0 v) P where
  aemeasurable := hX.aemeasurable.mul hY.aemeasurable
  map_eq := by
    have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (gaussianReal 0 v).prod rademacherMeasure := by
      rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply_real,
      integral_map (φ := fun ω ↦ X ω * Y ω) (hX.aemeasurable.mul hY.aemeasurable) (by fun_prop)]
    change ∫ ω, (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I))
      (X ω, Y ω) ∂P = charFun (gaussianReal 0 v) t
    rw [← integral_map (φ := fun ω ↦ (X ω, Y ω))
      (f := fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I))
      (hX.aemeasurable.prodMk hY.aemeasurable) (by fun_prop), hprod]
    have hint : Integrable
        (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I))
        ((gaussianReal 0 v).prod rademacherMeasure) := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [Complex.norm_exp]
    rw [integral_prod_symm _ hint]
    have hinner : ∀ y : ℝ,
        (∫ x, Complex.exp ((t : ℂ) * ((x * y : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 v) =
          Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 * (y : ℂ) ^ 2 / 2) := by
      intro y
      have heq : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * ((x * y : ℝ) : ℂ) * Complex.I)) =
          fun x : ℝ ↦ Complex.exp (((t * y : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
        ext x
        congr 1
        push_cast
        ring
      rw [heq, ← charFun_apply_real, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    simp_rw [hinner]
    rw [integral_rademacherMeasure_normed, charFun_gaussianReal,
      Complex.real_smul, Complex.real_smul]
    push_cast
    simp only [mul_zero, zero_mul, zero_sub]
    have hexp1 : -(v : ℂ) * (t : ℂ) ^ 2 * (1 : ℂ) ^ 2 / 2 = -(v : ℂ) * (t : ℂ) ^ 2 / 2 := by ring
    have hexp2 : -(v : ℂ) * (t : ℂ) ^ 2 * (-1 : ℂ) ^ 2 / 2 = -(v : ℂ) * (t : ℂ) ^ 2 / 2 := by ring
    have hhalf : (1 / 2 : ℂ) * Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) +
        (1 / 2 : ℂ) * Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) =
          Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) := by ring
    rw [hexp1, hexp2, hhalf]
    congr 1
    ring

private lemma hasLaw_matrix_uncurry {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m n : ℕ} {v : ℝ≥0} {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ X ω p.1 p.2) P)
    (hX_law : ∀ i j, HasLaw (fun ω ↦ X ω i j) (gaussianReal 0 v) P) :
    HasLaw (fun ω (p : Fin m × Fin n) ↦ X ω p.1 p.2)
      (Measure.pi (fun _ : Fin m × Fin n ↦ gaussianReal 0 v)) P :=
  hX_ind.hasLaw_pi (fun p ↦ hX_law p.1 p.2)

private lemma aemeasurable_matrix_of_entries {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m n : ℕ} {X : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P) :
    AEMeasurable X P :=
  AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hX i j

private lemma aemeasurable_vec_of_entries {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {Y : Ω → Fin n → ℝ}
    (hY : ∀ j, AEMeasurable (fun ω ↦ Y ω j) P) :
    AEMeasurable Y P :=
  AEMeasurable.of_eval hY

private lemma strongDual_fin_apply {m : ℕ} (L : StrongDual ℝ (Fin m → ℝ)) (x : Fin m → ℝ) :
    L x = ∑ i : Fin m, x i * L (Pi.single i 1) := by
  have hx : x = ∑ i : Fin m, x i • Pi.single i 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma strongDual_comp_single_apply {m : ℕ} (L : StrongDual ℝ (Fin m → ℝ))
    (i : Fin m) (r : ℝ) :
    L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m ↦ ℝ) i) r = r * L (Pi.single i 1) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  have hs : (Pi.single i r : Fin m → ℝ) = r • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hs, map_smul, smul_eq_mul]

/-- If `X : Ω → Matrix (Fin m) (Fin n) ℝ` has i.i.d. centered Gaussian entries of variance `v`
and `Y : Ω → Fin n → ℝ` has i.i.d. Rademacher entries independent of `X`, then `X *ᵥ Y` has
product Gaussian law with variance `n * v`, each component `(X *ᵥ Y) i` has law
`gaussianReal 0 (n * v)`, and the components of `X *ᵥ Y` are mutually independent. -/
theorem lemma_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m n : ℕ} {v : ℝ≥0}
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} {Y : Ω → Fin n → ℝ}
    (hX_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ X ω p.1 p.2) P)
    (hX_law : ∀ i j, HasLaw (fun ω ↦ X ω i j) (gaussianReal 0 v) P)
    (hY_ind : iIndepFun (fun j ω ↦ Y ω j) P)
    (hY_law : ∀ j, HasLaw (fun ω ↦ Y ω j) rademacherMeasure P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω *ᵥ Y ω) (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (n * v))) P ∧
      (∀ i : Fin m, HasLaw (fun ω ↦ (X ω *ᵥ Y ω) i) (gaussianReal 0 (n * v)) P) ∧
      iIndepFun (fun i ω ↦ (X ω *ᵥ Y ω) i) P := by
  have hP : IsProbabilityMeasure P := hX_ind.isProbabilityMeasure
  have hX_meas : AEMeasurable X P :=
    aemeasurable_matrix_of_entries fun i j ↦ (hX_law i j).aemeasurable
  have hY_meas : AEMeasurable Y P :=
    aemeasurable_vec_of_entries fun j ↦ (hY_law j).aemeasurable
  have hX_uncurry : HasLaw (fun ω (p : Fin m × Fin n) ↦ X ω p.1 p.2)
      (Measure.pi (fun _ : Fin m × Fin n ↦ gaussianReal 0 v)) P :=
    hasLaw_matrix_uncurry hX_ind hX_law
  have hY_pi : HasLaw Y (Measure.pi (fun _ : Fin n ↦ rademacherMeasure)) P :=
    hY_ind.hasLaw_pi hY_law
  have hmulVec_meas :
      Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 *ᵥ p.2) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)
  have hZ_meas : AEMeasurable (fun ω ↦ X ω *ᵥ Y ω) P :=
    hmulVec_meas.comp_aemeasurable (hX_meas.prodMk hY_meas)
  have hZ_pi : HasLaw (fun ω ↦ X ω *ᵥ Y ω)
      (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (n * v))) P := by
    refine ⟨hZ_meas, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
    let c : Fin m → ℝ := fun i ↦ L (Pi.single i 1)
    rw [charFunDual_apply, integral_map hZ_meas (by fun_prop)]
    have hprod_law : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
      hXY.map_prod_eq_prod_map_map hX_meas hY_meas
    have hcomp_meas : Measurable
        (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦
          Complex.exp ((L (p.1 *ᵥ p.2) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp (L.measurable.comp hmulVec_meas)).mul measurable_const)
    change ∫ ω, (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦
      Complex.exp ((L (p.1 *ᵥ p.2) : ℂ) * Complex.I)) (X ω, Y ω) ∂P = _
    rw [← integral_map (φ := fun ω ↦ (X ω, Y ω))
      (hX_meas.prodMk hY_meas) hcomp_meas.aestronglyMeasurable, hprod_law]
    have hint_prod : Integrable
        (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦
          Complex.exp ((L (p.1 *ᵥ p.2) : ℂ) * Complex.I)) ((P.map X).prod (P.map Y)) := by
      refine Integrable.of_bound hcomp_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hre : ((L (p.1 *ᵥ p.2) : ℂ) * Complex.I).re = 0 := by simp
      simp [Complex.norm_exp, hre]
    rw [integral_prod_symm _ hint_prod]
    have hM_int : ∀ y : Fin n → ℝ,
        (∫ M : Matrix (Fin m) (Fin n) ℝ, Complex.exp ((L (M *ᵥ y) : ℂ) * Complex.I) ∂(P.map X)) =
          ∏ p : Fin m × Fin n,
            Complex.exp (-(v : ℂ) * (c p.1 : ℂ) ^ 2 * (y p.2 : ℂ) ^ 2 / 2) := by
      intro y
      have hL_expand : ∀ M : Matrix (Fin m) (Fin n) ℝ,
          Complex.exp ((L (M *ᵥ y) : ℂ) * Complex.I) =
            ∏ p : Fin m × Fin n,
              Complex.exp (((c p.1 * y p.2 : ℝ) : ℂ) * (M p.1 p.2 : ℂ) * Complex.I) := by
        intro M
        rw [← Complex.exp_sum]
        congr 1
        have hsum : L (M *ᵥ y) = ∑ p : Fin m × Fin n, (c p.1 * y p.2) * M p.1 p.2 := by
          rw [strongDual_fin_apply]
          simp only [mulVec, dotProduct, c, Finset.sum_mul]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum]
        push_cast
        rw [Finset.sum_mul]
      simp_rw [hL_expand]
      let uncurryMat : Matrix (Fin m) (Fin n) ℝ → Fin m × Fin n → ℝ := fun M p ↦ M p.1 p.2
      have huncurry_meas : Measurable uncurryMat :=
        Measurable.of_eval fun _ ↦ Matrix.measurable_apply
      have huncurry_law : (P.map X).map uncurryMat =
          Measure.pi (fun _ : Fin m × Fin n ↦ gaussianReal 0 v) := by
        rw [AEMeasurable.map_map_of_aemeasurable huncurry_meas.aemeasurable hX_meas]
        exact hX_uncurry.map_eq
      have hprod_meas : Measurable
          (fun u : Fin m × Fin n → ℝ ↦
            ∏ p : Fin m × Fin n,
              Complex.exp (((c p.1 * y p.2 : ℝ) : ℂ) * (u p : ℂ) * Complex.I)) :=
        Finset.measurable_prod Finset.univ fun p _ ↦
          Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply p))).mul
              measurable_const)
      change ∫ M : Matrix (Fin m) (Fin n) ℝ,
          (fun u : Fin m × Fin n → ℝ ↦
            ∏ p : Fin m × Fin n,
              Complex.exp (((c p.1 * y p.2 : ℝ) : ℂ) * (u p : ℂ) * Complex.I))
            (uncurryMat M) ∂(P.map X) = _
      rw [← integral_map (φ := uncurryMat)
        (f := fun u : Fin m × Fin n → ℝ ↦
          ∏ p : Fin m × Fin n,
            Complex.exp (((c p.1 * y p.2 : ℝ) : ℂ) * (u p : ℂ) * Complex.I))
        huncurry_meas.aemeasurable hprod_meas.aestronglyMeasurable, huncurry_law,
        MeasureTheory.integral_fintype_prod_eq_prod
          (fun (p : Fin m × Fin n) (x : ℝ) ↦
            Complex.exp (((c p.1 * y p.2 : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← charFun_apply_real, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    simp_rw [hM_int]
    have hy_ae : ∀ᵐ y ∂(P.map Y),
        (∏ p : Fin m × Fin n, Complex.exp (-(v : ℂ) * (c p.1 : ℂ) ^ 2 * (y p.2 : ℂ) ^ 2 / 2)) =
          ∏ p : Fin m × Fin n, Complex.exp (-(v : ℂ) * (c p.1 : ℂ) ^ 2 / 2) := by
      rw [hY_pi.map_eq]
      have hcoord : ∀ j : Fin n,
          ∀ᵐ y ∂(Measure.pi (fun _ : Fin n ↦ rademacherMeasure)), y j ^ 2 = 1 := by
        intro j
        exact (measurePreserving_eval (fun _ : Fin n ↦ rademacherMeasure)
          j).quasiMeasurePreserving.ae ae_rademacherMeasure_sq
      filter_upwards [ae_all_iff.mpr hcoord] with y hy
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hyp : (y p.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hy p.2
      rw [hyp, mul_one]
    rw [integral_congr_ae hy_ae, integral_const, hY_pi.map_eq]
    simp only [probReal_univ, one_smul]
    rw [charFunDual_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul,
      charFunDual_apply]
    simp_rw [strongDual_comp_single_apply]
    have h_cf : (∫ x : ℝ, Complex.exp (((x * c i : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (n * v)) =
        charFun (gaussianReal 0 (n * v)) (c i) := by
      rw [charFun_apply_real]
      congr 1
      ext x
      congr 1
      push_cast
      ring
    rw [h_cf, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  refine ⟨hZ_pi, fun i ↦ ?_, ?_⟩
  · exact (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 (n * v)) i).hasLaw.comp hZ_pi
  · have hmeas_coord : ∀ i : Fin m, AEMeasurable (fun ω ↦ (X ω *ᵥ Y ω) i) P := fun i ↦
      (measurable_pi_apply i).comp_aemeasurable hZ_meas
    rw [iIndepFun_iff_map_fun_eq_pi_map hmeas_coord]
    have hfun_eq : (fun ω (i : Fin m) ↦ (X ω *ᵥ Y ω) i) = fun ω ↦ X ω *ᵥ Y ω := rfl
    rw [hfun_eq, hZ_pi.map_eq]
    congr 1
    funext i
    exact ((measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 (n * v)) i).hasLaw.comp
      hZ_pi).map_eq.symm

end LemmaOne

section LemmaTwo

/-- The rectified linear unit `relu x = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- `relu x = x` when `0 ≤ x`. -/
@[simp] theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

/-- `relu x = 0` when `x ≤ 0`. -/
@[simp] theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

/-- `relu x` is always nonnegative. -/
@[simp] theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

private lemma measurable_relu : Measurable relu := measurable_id.max measurable_const

private lemma relu_sq_add_relu_neg_sq (x : ℝ) : relu x ^ 2 + relu (-x) ^ 2 = x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · have hnx : -x ≤ 0 := neg_nonpos.mpr hx
    simp [relu_of_nonneg hx, relu_of_nonpos hnx]
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    simp [relu_of_nonpos hx, relu_of_nonneg hnx]

private lemma relu_le_abs (x : ℝ) : |relu x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · simp [relu_of_nonneg hx, abs_of_nonneg hx]
  · simp [relu_of_nonpos hx]

/-- `relu` belongs to `ℒ²(gaussianReal 0 v)` for any variance `v : ℝ≥0`. -/
theorem memLp_relu_gaussianReal {v : ℝ≥0} : MemLp relu 2 (gaussianReal 0 v) := by
  refine (memLp_id_gaussianReal (μ := 0) (v := v) 2).mono
    measurable_relu.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using relu_le_abs x

/-- First moment of a rectified centered real Gaussian: for `X ~ 𝒩(0, σ ^ 2)` with `0 ≤ σ`,
`𝔼[relu X] = σ / √(2 * π)`. -/
theorem integral_relu_gaussianReal {v : ℝ≥0} {σ : ℝ} (hσ : 0 ≤ σ) (hv : (v : ℝ) = σ ^ 2) :
    ∫ x, relu x ∂gaussianReal 0 v = σ / √(2 * Real.pi) := by
  by_cases hv0 : v = 0
  · have hσ0 : σ = 0 := by
      have hsq : σ ^ 2 = 0 := by simp [← hv, hv0]
      exact sq_eq_zero_iff.mp hsq
    simp [hv0, hσ0]
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ fun h ↦ by
    rw [← h] at hv
    linarith
  rw [integral_gaussianReal_eq_integral_smul hv0]
  simp only [smul_eq_mul]
  have hint_full : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 v x * relu x) volume := by
    have h1 : Integrable relu (gaussianReal 0 v) := memLp_relu_gaussianReal.integrable one_le_two
    rw [gaussianReal_of_var_ne_zero _ hv0,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v)
        (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1
    simpa [smul_eq_mul, mul_comm] using h1
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_full.integrableOn hint_full.integrableOn]
  have hleft : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 v x * relu x = 0 := by
    refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ ?_)
    simp [relu_of_nonpos hx]
  rw [hleft, zero_add]
  have hright_eq : Set.EqOn (fun x : ℝ ↦ gaussianPDFReal 0 v x * relu x)
      (fun x : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        (x * Real.exp (-(2 * (v : ℝ))⁻¹ * x ^ 2))) (Set.Ioi 0) := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    dsimp only
    rw [relu_of_nonneg hx.le, gaussianPDFReal_def]
    simp only [sub_zero, neg_div]
    have hexp : -(x ^ 2 / (2 * (v : ℝ))) = -(2 * (v : ℝ))⁻¹ * x ^ 2 := by ring
    rw [hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hright_eq, integral_const_mul]
  have hb_re : 0 < (((2 * (v : ℝ))⁻¹ : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    positivity
  have hc := integral_mul_cexp_neg_mul_sq hb_re
  have hreal_int : ∫ r : ℝ in Set.Ioi 0, r * Real.exp (-(2 * (v : ℝ))⁻¹ * r ^ 2) = (v : ℝ) := by
    have h_ofReal := integral_ofReal (𝕜 := ℂ)
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (f := fun r : ℝ ↦ r * Real.exp (-(2 * (v : ℝ))⁻¹ * r ^ 2))
    have h_eq_int :
        (∫ r : ℝ in Set.Ioi 0, ((r * Real.exp (-(2 * (v : ℝ))⁻¹ * r ^ 2) : ℝ) : ℂ)) =
          ∫ r : ℝ in Set.Ioi 0,
            (r : ℂ) * Complex.exp (-(((2 * (v : ℝ))⁻¹ : ℝ) : ℂ) * (r : ℂ) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow]
    have h_ofReal2 := h_eq_int.symm.trans h_ofReal
    rw [hc] at h_ofReal2
    have h_val : ((2 * (((2 * (v : ℝ))⁻¹ : ℝ) : ℂ))⁻¹) = ((v : ℝ) : ℂ) := by
      push_cast
      have hv_ne : ((v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      field_simp
    rw [h_val] at h_ofReal2
    exact Complex.ofReal_inj.mp h_ofReal2.symm
  rw [hreal_int, hv, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]
  have hpi_ne : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  field_simp

/-- Second moment of a rectified centered real Gaussian: for `X ~ 𝒩(0, σ ^ 2)`,
`𝔼[relu X ^ 2] = σ ^ 2 / 2`. -/
theorem integral_relu_sq_gaussianReal {v : ℝ≥0} {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) :
    ∫ x, relu x ^ 2 ∂gaussianReal 0 v = σ ^ 2 / 2 := by
  have hmem : MemLp relu 2 (gaussianReal 0 v) := memLp_relu_gaussianReal
  have hint1 : Integrable (fun x ↦ relu x ^ 2) (gaussianReal 0 v) := hmem.integrable_sq
  have hmeas_sq : Measurable (fun x : ℝ ↦ relu x ^ 2) := measurable_relu.pow_const 2
  have hneg_map : (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have hsymm : ∫ x, relu (-x) ^ 2 ∂gaussianReal 0 v = ∫ x, relu x ^ 2 ∂gaussianReal 0 v := by
    change ∫ x, (fun y : ℝ ↦ relu y ^ 2) (-x) ∂gaussianReal 0 v = _
    rw [← integral_map (φ := fun x : ℝ ↦ -x) measurable_neg.aemeasurable
      hmeas_sq.aestronglyMeasurable, hneg_map]
  have hint2 : Integrable (fun x ↦ relu (-x) ^ 2) (gaussianReal 0 v) := by
    have hcomp : (fun x : ℝ ↦ relu (-x) ^ 2) = (fun x : ℝ ↦ relu x ^ 2) ∘ (fun x : ℝ ↦ -x) := rfl
    rw [hcomp]
    refine (integrable_map_measure hmeas_sq.aestronglyMeasurable
      measurable_neg.aemeasurable).mp ?_
    rw [hneg_map]
    exact hint1
  have hsum : (∫ x, relu x ^ 2 ∂gaussianReal 0 v) + (∫ x, relu (-x) ^ 2 ∂gaussianReal 0 v) =
      (v : ℝ) := by
    rw [← integral_add hint1 hint2]
    simp_rw [relu_sq_add_relu_neg_sq]
    have hvar : Var[id; gaussianReal 0 v] = ∫ x, x ^ 2 ∂gaussianReal 0 v :=
      variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal
    rw [← hvar, variance_id_gaussianReal]
  linarith

/-- Variance of a rectified centered real Gaussian: for `X ~ 𝒩(0, σ ^ 2)` with `0 ≤ σ`,
`Var(relu X) = (1 / 2 - 1 / (2 * π)) * σ ^ 2`. -/
theorem variance_relu_gaussianReal {v : ℝ≥0} {σ : ℝ} (hσ : 0 ≤ σ) (hv : (v : ℝ) = σ ^ 2) :
    Var[relu; gaussianReal 0 v] = (1 / 2 - 1 / (2 * Real.pi)) * σ ^ 2 := by
  rw [variance_eq_sub memLp_relu_gaussianReal]
  change (∫ x, relu x ^ 2 ∂gaussianReal 0 v) - (∫ x, relu x ∂gaussianReal 0 v) ^ 2 = _
  rw [integral_relu_sq_gaussianReal hv, integral_relu_gaussianReal hσ hv, div_pow,
    Real.sq_sqrt (by positivity)]
  ring

end LemmaTwo

section TheoremMain

/-- Output of a single-output one-hidden-layer ReLU neural network with input size `K`, hidden
width `4 * K`, hidden weight matrix `W`, and output weight vector `V`. -/
def oneHiddenLayerOutput {K : ℕ} (W : Matrix (Fin (4 * K)) (Fin K) ℝ) (V : Fin (4 * K) → ℝ)
    (Λ : Fin K → ℝ) : ℝ :=
  ∑ i : Fin (4 * K), V i * relu ((W *ᵥ Λ) i)

private lemma lintegral_pi_prod_eq_prod {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → α, ∏ i : ι, f i (x i) ∂(Measure.pi μ)) =
      ∏ i : ι, ∫⁻ u : α, f i u ∂(μ i) := by
  have hind : iIndepFun (fun (i : ι) (x : ι → α) ↦ f i (x i)) (Measure.pi μ) :=
    iIndepFun_pi fun i ↦ (hf i).aemeasurable
  have hmeas : ∀ i : ι, Measurable (fun x : ι → α ↦ f i (x i)) := fun i ↦
    (hf i).comp (measurable_pi_apply i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind hmeas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval μ i).lintegral_comp (hf i)]

private lemma iIndepFun_prod_of_indepFun {Ω ι α β : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → ι → α} {Y : Ω → ι → β}
    (hX_ind : iIndepFun (fun i ω ↦ X ω i) P)
    (hY_ind : iIndepFun (fun i ω ↦ Y ω i) P)
    (hXY : IndepFun X Y P)
    (hX_meas : ∀ i, AEMeasurable (fun ω ↦ X ω i) P)
    (hY_meas : ∀ i, AEMeasurable (fun ω ↦ Y ω i) P) :
    iIndepFun (fun i ω ↦ (X ω i, Y ω i)) P := by
  cases nonempty_fintype ι
  have hP : IsProbabilityMeasure P := hX_ind.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  classical
  let A' : ι → Set (α × β) := fun i ↦ if i ∈ S then A i else Set.univ
  have hA'_meas : ∀ i, MeasurableSet (A' i) := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [A', hi, hA]
  have h_inter : (⋂ i ∈ S, (fun ω ↦ (X ω i, Y ω i)) ⁻¹' A i) =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : (ι → α) × (ι → β) | ∀ i, (p.1 i, p.2 i) ∈ A' i} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, A']
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simp [hi, h i hi]
      · simp [hi]
    · intro h i hi
      simpa [hi] using h i
  have h_set_meas : MeasurableSet
      {p : (ι → α) × (ι → β) | ∀ i, (p.1 i, p.2 i) ∈ A' i} := by
    have : {p : (ι → α) × (ι → β) | ∀ i, (p.1 i, p.2 i) ∈ A' i} =
        ⋂ i : ι, (fun p : (ι → α) × (ι → β) ↦ (p.1 i, p.2 i)) ⁻¹' A' i := by
      ext p
      simp
    rw [this]
    refine MeasurableSet.iInter fun i ↦ (hA'_meas i).preimage ?_
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hX_law : P.map X = Measure.pi (fun i ↦ P.map (fun ω ↦ X ω i)) :=
    hX_ind.map_fun_eq_pi_map hX_meas
  have hY_law : P.map Y = Measure.pi (fun i ↦ P.map (fun ω ↦ Y ω i)) :=
    hY_ind.map_fun_eq_pi_map hY_meas
  have hXY_law : P.map (fun ω ↦ (X ω, Y ω)) =
      (Measure.pi (fun i ↦ P.map (fun ω ↦ X ω i))).prod
        (Measure.pi (fun i ↦ P.map (fun ω ↦ Y ω i))) := by
    rw [hXY.map_prod_eq_prod_map_map (AEMeasurable.of_eval hX_meas)
      (AEMeasurable.of_eval hY_meas), hX_law, hY_law]
  rw [h_inter, ← Measure.map_apply_of_aemeasurable
    ((AEMeasurable.of_eval hX_meas).prodMk (AEMeasurable.of_eval hY_meas)) h_set_meas,
    hXY_law, Measure.prod_apply h_set_meas]
  have h_sec : ∀ x : ι → α,
      (Measure.pi (fun i ↦ P.map (fun ω ↦ Y ω i)))
        (Prod.mk x ⁻¹' {p : (ι → α) × (ι → β) | ∀ i, (p.1 i, p.2 i) ∈ A' i}) =
        ∏ i : ι, ENNReal.ofReal
          ((P.map (fun ω ↦ Y ω i)).real (Prod.mk (x i) ⁻¹' A' i)) := by
    intro x
    have h_pi_set :
        Prod.mk x ⁻¹' {p : (ι → α) × (ι → β) | ∀ i, (p.1 i, p.2 i) ∈ A' i} =
          Set.univ.pi (fun i ↦ Prod.mk (x i) ⁻¹' A' i) := by
      ext y
      simp
    rw [h_pi_set, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h_sec]
  have h_meas_i : ∀ i : ι, Measurable fun u : α ↦
      ENNReal.ofReal ((P.map (fun ω ↦ Y ω i)).real (Prod.mk u ⁻¹' A' i)) := by
    intro i
    refine ENNReal.measurable_ofReal.comp ?_
    exact Measurable.ennreal_toReal
      (measurable_measure_prodMk_left (hA'_meas i))
  have h_prob_i : ∀ i : ι, IsProbabilityMeasure (P.map (fun ω ↦ X ω i)) := fun i ↦
    (hasLaw_map (hX_meas i)).isProbabilityMeasure_iff.mp hP
  rw [lintegral_pi_prod_eq_prod h_meas_i]
  have h_factor : ∀ i : ι,
      (∫⁻ u : α, ENNReal.ofReal ((P.map (fun ω ↦ Y ω i)).real (Prod.mk u ⁻¹' A' i))
        ∂(P.map (fun ω ↦ X ω i))) =
        P ((fun ω ↦ (X ω i, Y ω i)) ⁻¹' A' i) := by
    intro i
    have h_eq_sec : ∀ u : α,
        ENNReal.ofReal ((P.map (fun ω ↦ Y ω i)).real (Prod.mk u ⁻¹' A' i)) =
          (P.map (fun ω ↦ Y ω i)) (Prod.mk u ⁻¹' A' i) := fun u ↦ by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [h_eq_sec]
    rw [← Measure.prod_apply (hA'_meas i)]
    have hXY_i : IndepFun (fun ω ↦ X ω i) (fun ω ↦ Y ω i) P :=
      hXY.comp (measurable_pi_apply i) (measurable_pi_apply i)
    rw [← hXY_i.map_prod_eq_prod_map_map (hX_meas i) (hY_meas i),
      Measure.map_apply_of_aemeasurable ((hX_meas i).prodMk (hY_meas i)) (hA'_meas i)]
  simp_rw [h_factor]
  have h_prod_S : (∏ i : ι, P ((fun ω ↦ (X ω i, Y ω i)) ⁻¹' A' i)) =
      ∏ i ∈ S, P ((fun ω ↦ (X ω i, Y ω i)) ⁻¹' A i) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [A', hi]
    · intro i _ hi
      simp [A', hi]
  exact h_prod_S

/-- Latent output mean and variance under general weight variances: for input dimension `K`,
hidden dimension `4 * K`, i.i.d. Rademacher inputs `Λ`, i.i.d. `𝒩(0, vw)` hidden weights `W`, and
i.i.d. `𝒩(0, vv)` output weights `V` mutually independent of `(W, Λ)`, the scalar network output
`z = ∑ i, V i * relu ((W *ᵥ Λ) i)` has zero mean and variance `2 * K ^ 2 * vv * vw`. -/
theorem theorem_main_general {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    {vw vv : ℝ≥0}
    {Λ : Ω → Fin K → ℝ} {W : Ω → Matrix (Fin (4 * K)) (Fin K) ℝ} {V : Ω → Fin (4 * K) → ℝ}
    (hΛ_ind : iIndepFun (fun j ω ↦ Λ ω j) P)
    (hΛ_law : ∀ j, HasLaw (fun ω ↦ Λ ω j) rademacherMeasure P)
    (hW_ind : iIndepFun (fun p : Fin (4 * K) × Fin K ↦ fun ω ↦ W ω p.1 p.2) P)
    (hW_law : ∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 vw) P)
    (hV_ind : iIndepFun (fun i ω ↦ V ω i) P)
    (hV_law : ∀ i, HasLaw (fun ω ↦ V ω i) (gaussianReal 0 vv) P)
    (hWΛ : IndepFun W Λ P)
    (hVWΛ : IndepFun V (fun ω ↦ (W ω, Λ ω)) P) :
    ∫ ω, oneHiddenLayerOutput (W ω) (V ω) (Λ ω) ∂P = 0 ∧
      Var[fun ω ↦ oneHiddenLayerOutput (W ω) (V ω) (Λ ω); P] =
        2 * (K : ℝ) ^ 2 * (vv : ℝ) * (vw : ℝ) := by
  have hP : IsProbabilityMeasure P := hΛ_ind.isProbabilityMeasure
  obtain ⟨_, hpre_law, hpre_ind⟩ := lemma_one hW_ind hW_law hΛ_ind hΛ_law hWΛ
  let H : Ω → Fin (4 * K) → ℝ := fun ω i ↦ relu ((W ω *ᵥ Λ ω) i)
  let Z : Fin (4 * K) → Ω → ℝ := fun i ω ↦ V ω i * H ω i
  have hH_ind : iIndepFun (fun i ω ↦ H ω i) P :=
    hpre_ind.comp (fun _ ↦ relu) (fun _ ↦ measurable_relu)
  have hH_law : ∀ i, HasLaw (fun ω ↦ H ω i) ((gaussianReal 0 (K * vw)).map relu) P := fun i ↦
    ({ aemeasurable := measurable_relu.aemeasurable, map_eq := rfl } :
      HasLaw relu ((gaussianReal 0 (K * vw)).map relu) (gaussianReal 0 (K * vw))).comp
      (hpre_law i)
  have hmulVec_meas : Measurable (fun p : Matrix (Fin (4 * K)) (Fin K) ℝ × (Fin K → ℝ) ↦
      fun i : Fin (4 * K) ↦ relu ((p.1 *ᵥ p.2) i)) := by
    refine Measurable.of_eval fun i ↦ measurable_relu.comp ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)
  have hVH_ind : IndepFun V H P := hVWΛ.comp measurable_id hmulVec_meas
  have hZ_ind : iIndepFun Z P :=
    (iIndepFun_prod_of_indepFun hV_ind hH_ind hVH_ind
      (fun i ↦ (hV_law i).aemeasurable) (fun i ↦ (hH_law i).aemeasurable)).comp
      (fun _ p ↦ p.1 * p.2) (fun _ ↦ measurable_mul)
  have hH_memLp : ∀ i, MemLp (fun ω ↦ H ω i) 2 P := fun i ↦
    (hpre_law i).memLp_comp memLp_relu_gaussianReal
  have hV_memLp : ∀ i, MemLp (fun ω ↦ V ω i) 2 P := fun i ↦
    (hV_law i).memLp (memLp_id_gaussianReal 2)
  have hVH_i_ind : ∀ i, IndepFun (fun ω ↦ V ω i) (fun ω ↦ H ω i) P := fun i ↦
    hVH_ind.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hZ_memLp : ∀ i, MemLp (Z i) 2 P := by
    intro i
    change MemLp ((fun ω ↦ V ω i) * (fun ω ↦ H ω i)) 2 P
    rw [memLp_two_iff_integrable_sq
      ((hV_memLp i).aestronglyMeasurable.mul (hH_memLp i).aestronglyMeasurable)]
    have hsq_eq : (fun x ↦ ((fun ω ↦ V ω i) * (fun ω ↦ H ω i)) x ^ 2) =
        (fun ω ↦ V ω i ^ 2) * (fun ω ↦ H ω i ^ 2) := by
      ext ω
      simp [mul_pow]
    have hind_sq : (fun ω ↦ V ω i ^ 2) ⟂ᵢ[P] (fun ω ↦ H ω i ^ 2) :=
      (hVH_i_ind i).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hsq_eq]
    exact hind_sq.integrable_mul (hV_memLp i).integrable_sq (hH_memLp i).integrable_sq
  have hV_mean : ∀ i, ∫ ω, V ω i ∂P = 0 := fun i ↦ by
    rw [(hV_law i).integral_eq, integral_id_gaussianReal]
  have hV_sq : ∀ i, ∫ ω, V ω i ^ 2 ∂P = (vv : ℝ) := fun i ↦ by
    have h1 := variance_of_integral_eq_zero (hV_law i).aemeasurable (hV_mean i)
    rw [(hV_law i).variance_eq, variance_id_gaussianReal] at h1
    exact h1.symm
  let σh : ℝ := √((K : ℝ) * (vw : ℝ))
  have hσh_sq : ((K * vw : ℝ≥0) : ℝ) = σh ^ 2 := by
    simp only [σh, NNReal.coe_mul, NNReal.coe_natCast]
    exact (Real.sq_sqrt (by positivity)).symm
  have hH_sq : ∀ i, ∫ ω, H ω i ^ 2 ∂P = σh ^ 2 / 2 := fun i ↦ by
    have hcomp : (fun ω ↦ H ω i ^ 2) = (fun x : ℝ ↦ relu x ^ 2) ∘ (fun ω ↦ (W ω *ᵥ Λ ω) i) := rfl
    rw [hcomp, (hpre_law i).integral_comp (measurable_relu.pow_const 2).aestronglyMeasurable,
      integral_relu_sq_gaussianReal hσh_sq]
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
    rw [(hVH_i_ind i).integral_fun_mul_eq_mul_integral
      (hV_memLp i).aestronglyMeasurable (hH_memLp i).aestronglyMeasurable, hV_mean i, zero_mul]
  have hZ_var : ∀ i, Var[Z i; P] = (vv : ℝ) * (σh ^ 2 / 2) := fun i ↦ by
    rw [variance_of_integral_eq_zero (hZ_memLp i).aemeasurable (hZ_mean i)]
    have hsq_eq : (fun ω ↦ Z i ω ^ 2) = fun ω ↦ V ω i ^ 2 * H ω i ^ 2 := by
      ext ω
      simp [Z, mul_pow]
    have hind_sq : (fun ω ↦ V ω i ^ 2) ⟂ᵢ[P] (fun ω ↦ H ω i ^ 2) :=
      (hVH_i_ind i).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hsq_eq, hind_sq.integral_fun_mul_eq_mul_integral
      (hV_memLp i).integrable_sq.aestronglyMeasurable
      (hH_memLp i).integrable_sq.aestronglyMeasurable, hV_sq i, hH_sq i]
  refine ⟨?_, ?_⟩
  · change ∫ ω, ∑ i : Fin (4 * K), Z i ω ∂P = 0
    rw [integral_finsetSum _ fun i _ ↦ (hZ_memLp i).integrable one_le_two]
    simp [hZ_mean]
  · have hsum_fn : (fun ω ↦ oneHiddenLayerOutput (W ω) (V ω) (Λ ω)) =
        ∑ i ∈ Finset.univ, Z i := by
      ext ω
      simp [oneHiddenLayerOutput, Z, H]
    rw [hsum_fn, IndepFun.variance_sum (fun i _ ↦ hZ_memLp i)
      (fun i _ j _ hij ↦ hZ_ind.indepFun hij)]
    simp_rw [hZ_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← hσh_sq, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast
    ring

/-- Under Glorot initialization `vw = 2 / (5 * K)` and `vv = 2 / (4 * K + 1)`, the
one-hidden-layer ReLU network output `z` satisfies `𝔼[z] = 0` and
`Var(z) = (8 / 5) * (K / (4 * K + 1))` for every `K : ℕ`. -/
theorem theorem_main {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    {vw vv : ℝ≥0}
    (hvw : (vw : ℝ) = 2 / (5 * (K : ℝ)))
    (hvv : (vv : ℝ) = 2 / (4 * (K : ℝ) + 1))
    {Λ : Ω → Fin K → ℝ} {W : Ω → Matrix (Fin (4 * K)) (Fin K) ℝ} {V : Ω → Fin (4 * K) → ℝ}
    (hΛ_ind : iIndepFun (fun j ω ↦ Λ ω j) P)
    (hΛ_law : ∀ j, HasLaw (fun ω ↦ Λ ω j) rademacherMeasure P)
    (hW_ind : iIndepFun (fun p : Fin (4 * K) × Fin K ↦ fun ω ↦ W ω p.1 p.2) P)
    (hW_law : ∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 vw) P)
    (hV_ind : iIndepFun (fun i ω ↦ V ω i) P)
    (hV_law : ∀ i, HasLaw (fun ω ↦ V ω i) (gaussianReal 0 vv) P)
    (hWΛ : IndepFun W Λ P)
    (hVWΛ : IndepFun V (fun ω ↦ (W ω, Λ ω)) P) :
    ∫ ω, oneHiddenLayerOutput (W ω) (V ω) (Λ ω) ∂P = 0 ∧
      Var[fun ω ↦ oneHiddenLayerOutput (W ω) (V ω) (Λ ω); P] =
        (8 / 5 : ℝ) * ((K : ℝ) / (4 * (K : ℝ) + 1)) := by
  obtain ⟨hmean, hvar⟩ := theorem_main_general hΛ_ind hΛ_law hW_ind hW_law hV_ind hV_law hWΛ hVWΛ
  refine ⟨hmean, ?_⟩
  rw [hvar, hvw, hvv]
  by_cases hK : K = 0
  · simp [hK]
  · have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    have h4K_ne : 4 * (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The Glorot-initialized latent variance `(8 / 5) * (K / (4 * K + 1))` is strictly bounded
above by `2 / 5` for every `K : ℕ`. -/
theorem theorem_main_variance_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    {vw vv : ℝ≥0}
    (hvw : (vw : ℝ) = 2 / (5 * (K : ℝ)))
    (hvv : (vv : ℝ) = 2 / (4 * (K : ℝ) + 1))
    {Λ : Ω → Fin K → ℝ} {W : Ω → Matrix (Fin (4 * K)) (Fin K) ℝ} {V : Ω → Fin (4 * K) → ℝ}
    (hΛ_ind : iIndepFun (fun j ω ↦ Λ ω j) P)
    (hΛ_law : ∀ j, HasLaw (fun ω ↦ Λ ω j) rademacherMeasure P)
    (hW_ind : iIndepFun (fun p : Fin (4 * K) × Fin K ↦ fun ω ↦ W ω p.1 p.2) P)
    (hW_law : ∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 vw) P)
    (hV_ind : iIndepFun (fun i ω ↦ V ω i) P)
    (hV_law : ∀ i, HasLaw (fun ω ↦ V ω i) (gaussianReal 0 vv) P)
    (hWΛ : IndepFun W Λ P)
    (hVWΛ : IndepFun V (fun ω ↦ (W ω, Λ ω)) P) :
    Var[fun ω ↦ oneHiddenLayerOutput (W ω) (V ω) (Λ ω); P] < 2 / 5 := by
  rw [(theorem_main hvw hvv hΛ_ind hΛ_law hW_ind hW_law hV_ind hV_law hWΛ hVWΛ).2]
  have hpos : 0 < 4 * (K : ℝ) + 1 := by positivity
  rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 5)]
  linarith

private abbrev SampleIdx (K : ℕ) : Type :=
  Fin K ⊕ (Fin (4 * K) × Fin K) ⊕ Fin (4 * K)

private noncomputable def coordMeasure (K : ℕ) (vw vv : ℝ≥0) : SampleIdx K → Measure ℝ
  | Sum.inl _ => rademacherMeasure
  | Sum.inr (Sum.inl _) => gaussianReal 0 vw
  | Sum.inr (Sum.inr _) => gaussianReal 0 vv

private instance instIsProbabilityMeasureCoordMeasure (K : ℕ) (vw vv : ℝ≥0) (a : SampleIdx K) :
    IsProbabilityMeasure (coordMeasure K vw vv a) := by
  rcases a with j | p | i <;> dsimp [coordMeasure] <;> infer_instance

/-- Joint satisfiability of all hypotheses of `theorem_main` on a concrete `Measure.pi`
probability space for every `K : ℕ`. -/
theorem theorem_main_nonvacuous (K : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (vw vv : ℝ≥0) (Λ : Ω → Fin K → ℝ)
      (W : Ω → Matrix (Fin (4 * K)) (Fin K) ℝ) (V : Ω → Fin (4 * K) → ℝ),
      IsProbabilityMeasure P ∧
      (vw : ℝ) = 2 / (5 * (K : ℝ)) ∧
      (vv : ℝ) = 2 / (4 * (K : ℝ) + 1) ∧
      iIndepFun (fun j ω ↦ Λ ω j) P ∧
      (∀ j, HasLaw (fun ω ↦ Λ ω j) rademacherMeasure P) ∧
      iIndepFun (fun p : Fin (4 * K) × Fin K ↦ fun ω ↦ W ω p.1 p.2) P ∧
      (∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 vw) P) ∧
      iIndepFun (fun i ω ↦ V ω i) P ∧
      (∀ i, HasLaw (fun ω ↦ V ω i) (gaussianReal 0 vv) P) ∧
      IndepFun W Λ P ∧
      IndepFun V (fun ω ↦ (W ω, Λ ω)) P ∧
      Var[fun ω ↦ oneHiddenLayerOutput (W ω) (V ω) (Λ ω); P] =
        (8 / 5 : ℝ) * ((K : ℝ) / (4 * (K : ℝ) + 1)) := by
  let vw : ℝ≥0 := ⟨2 / (5 * (K : ℝ)), by positivity⟩
  let vv : ℝ≥0 := ⟨2 / (4 * (K : ℝ) + 1), by positivity⟩
  let Ω := SampleIdx K → ℝ
  let P : Measure Ω := Measure.pi (coordMeasure K vw vv)
  let Λ : Ω → Fin K → ℝ := fun ω j ↦ ω (Sum.inl j)
  let W : Ω → Matrix (Fin (4 * K)) (Fin K) ℝ := fun ω i j ↦ ω (Sum.inr (Sum.inl (i, j)))
  let V : Ω → Fin (4 * K) → ℝ := fun ω i ↦ ω (Sum.inr (Sum.inr i))
  have hall_ind : iIndepFun (fun a (ω : Ω) ↦ ω a) P :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hΛ_ind : iIndepFun (fun j ω ↦ Λ ω j) P :=
    hall_ind.precomp Sum.inl_injective
  have hW_ind : iIndepFun (fun p : Fin (4 * K) × Fin K ↦ fun ω ↦ W ω p.1 p.2) P :=
    hall_ind.precomp (Sum.inr_injective.comp Sum.inl_injective)
  have hV_ind : iIndepFun (fun i ω ↦ V ω i) P :=
    hall_ind.precomp (Sum.inr_injective.comp Sum.inr_injective)
  have hΛ_law : ∀ j, HasLaw (fun ω ↦ Λ ω j) rademacherMeasure P := fun j ↦
    (measurePreserving_eval (coordMeasure K vw vv) (Sum.inl j)).hasLaw
  have hW_law : ∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 vw) P := fun i j ↦
    (measurePreserving_eval (coordMeasure K vw vv) (Sum.inr (Sum.inl (i, j)))).hasLaw
  have hV_law : ∀ i, HasLaw (fun ω ↦ V ω i) (gaussianReal 0 vv) P := fun i ↦
    (measurePreserving_eval (coordMeasure K vw vv) (Sum.inr (Sum.inr i))).hasLaw
  let S_Λ : Finset (SampleIdx K) := Finset.univ.image Sum.inl
  let S_W : Finset (SampleIdx K) :=
    Finset.univ.image (fun p : Fin (4 * K) × Fin K ↦ Sum.inr (Sum.inl p))
  let S_V : Finset (SampleIdx K) := Finset.univ.image (fun i : Fin (4 * K) ↦ Sum.inr (Sum.inr i))
  have hdisj_WΛ : Disjoint S_W S_Λ := by
    rw [Finset.disjoint_left]
    intro x hxW hxΛ
    rcases Finset.mem_image.mp hxW with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hxΛ with ⟨j, _, h⟩
    cases h
  have hdisj_VWΛ : Disjoint S_V (S_W ∪ S_Λ) := by
    rw [Finset.disjoint_left]
    intro x hxV hxWΛ
    rcases Finset.mem_image.mp hxV with ⟨i, _, rfl⟩
    rcases Finset.mem_union.mp hxWΛ with hxW | hxΛ
    · rcases Finset.mem_image.mp hxW with ⟨p, _, h⟩
      cases h
    · rcases Finset.mem_image.mp hxΛ with ⟨j, _, h⟩
      cases h
  let projW : (S_W → ℝ) → Matrix (Fin (4 * K)) (Fin K) ℝ := fun u i j ↦
    u ⟨Sum.inr (Sum.inl (i, j)), Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))⟩
  let projΛ : (S_Λ → ℝ) → Fin K → ℝ := fun u j ↦
    u ⟨Sum.inl j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let projV : (S_V → ℝ) → Fin (4 * K) → ℝ := fun u i ↦
    u ⟨Sum.inr (Sum.inr i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let projWΛ_left : ((S_W ∪ S_Λ : Finset (SampleIdx K)) → ℝ) →
      Matrix (Fin (4 * K)) (Fin K) ℝ := fun u i j ↦
    u ⟨Sum.inr (Sum.inl (i, j)),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))⟩
  let projWΛ_right : ((S_W ∪ S_Λ : Finset (SampleIdx K)) → ℝ) → Fin K → ℝ := fun u j ↦
    u ⟨Sum.inl j,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  let projWΛ : ((S_W ∪ S_Λ : Finset (SampleIdx K)) → ℝ) →
      Matrix (Fin (4 * K)) (Fin K) ℝ × (Fin K → ℝ) := fun u ↦
    (projWΛ_left u, projWΛ_right u)
  have hprojW_meas : Measurable projW :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply _
  have hprojΛ_meas : Measurable projΛ :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hprojV_meas : Measurable projV :=
    Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hprojWΛ_meas : Measurable projWΛ :=
    (Measurable.of_eval_matrix projWΛ_left fun i j ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  have hWΛ : IndepFun W Λ P :=
    (hall_ind.indepFun_finset S_W S_Λ hdisj_WΛ fun _ ↦ measurable_pi_apply _).comp
      hprojW_meas hprojΛ_meas
  have hVWΛ : IndepFun V (fun ω ↦ (W ω, Λ ω)) P :=
    (hall_ind.indepFun_finset S_V (S_W ∪ S_Λ) hdisj_VWΛ fun _ ↦ measurable_pi_apply _).comp
      hprojV_meas hprojWΛ_meas
  refine ⟨Ω, inferInstance, P, vw, vv, Λ, W, V, inferInstance, rfl, rfl,
    hΛ_ind, hΛ_law, hW_ind, hW_law, hV_ind, hV_law, hWΛ, hVWΛ, ?_⟩
  exact (theorem_main rfl rfl hΛ_ind hΛ_law hW_ind hW_law hV_ind hV_law hWΛ hVWΛ).2

end TheoremMain

end Papers.arxiv_2110_09541
