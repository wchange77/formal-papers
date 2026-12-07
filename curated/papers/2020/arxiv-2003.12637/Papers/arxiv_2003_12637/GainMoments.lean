module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12637.Defs

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2003_12637.WrappedMoments

/-!
# Closed-Form Expectation and Variance of Nominal Beamforming Gain

This module formalizes the closed-form expectation (Equation (9)) and variance (Proposition 3,
Equation (10)) of the nominal random beamforming gain $G(S, \hat{\delta})$, the equivalence
between stochastic Problem 1 and its closed-form discrete formulation, and the 3D Gaussian
unwrapped phase-offset family reduction from `arXiv:2003.12637v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.integral_nominalBeamformingGain_eq_of_gaussian`,
  `Papers.arxiv_2003_12637.variance_nominalBeamformingGain_eq_of_gaussian`,
  `Papers.arxiv_2003_12637.isOptimalStochasticSelection_iff_of_gaussian`:
  closed-form expectation, variance, and Problem 1 equivalence for independent univariate Gaussian
  phase offsets $X_i \sim \mathcal{N}(\varrho_i, \gamma_i)$.
- `Papers.arxiv_2003_12637.hasLaw_unwrappedPhaseOffset_family`:
  independent univariate Gaussian laws and wrapped-phase factorization in the 3D Gaussian
  localization model $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$.
- `Papers.arxiv_2003_12637.integral_nominalBeamformingGain_eq`,
  `Papers.arxiv_2003_12637.variance_nominalBeamformingGain_eq`,
  `Papers.arxiv_2003_12637.isOptimalStochasticSelection_iff_isOptimalGainSelection`:
  closed-form expected value and variance (Proposition 3) of $G(S, \hat{\delta})$ and Problem 1
  equivalence under independent 3D Gaussian agent positions.

## Source correspondence

- `dist_of_phi_conf.tex` (Section IV, Equation (9), Proposition 3, Equation (10)),
  `problem_statement_conf.tex` (Problem 1, Equations (5a)–(5b)), and `appendices.tex`
  (Proof of Proposition 3).
-/

public section

namespace Papers.arxiv_2003_12637

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 3. Closed-Form Expectation (Equation (9)) and Variance (Proposition 3) -/

section ClosedFormGainMoments

private lemma indepFun_three_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : ι → Ω → ℝ} (hind : iIndepFun Φ P) (hm : ∀ i, AEMeasurable (Φ i) P)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    ∫ ω, f₁ (Φ i ω) * f₂ (Φ j ω) * f₃ (Φ k ω) ∂P =
      (∫ ω, f₁ (Φ i ω) ∂P) * (∫ ω, f₂ (Φ j ω) ∂P) * (∫ ω, f₃ (Φ k ω) ∂P) := by
  classical
  let g : ι → ℝ → ℝ := fun a x ↦ if a = i then f₁ x else if a = j then f₂ x else f₃ x
  have hg_meas : ∀ a, Measurable (g a) := fun a ↦ by
    dsimp [g]
    split_ifs <;> assumption
  have hindg : iIndepFun (fun a ω ↦ g a (Φ a ω)) P := hind.comp g hg_meas
  have hmeasg : ∀ a, AEMeasurable (fun ω ↦ g a (Φ a ω)) P :=
    fun a ↦ (hg_meas a).comp_aemeasurable (hm a)
  have h12 : IndepFun (fun ω ↦ g i (Φ i ω)) (fun ω ↦ g j (Φ j ω)) P :=
    hindg.indepFun hij
  have h12_3 :
      IndepFun (fun ω ↦ g i (Φ i ω) * g j (Φ j ω)) (fun ω ↦ g k (Φ k ω)) P :=
    hindg.indepFun_mul_left₀ hmeasg i j k hik hjk
  have h12_eq :
      ∫ ω, f₁ (Φ i ω) * f₂ (Φ j ω) ∂P =
        (∫ ω, f₁ (Φ i ω) ∂P) * (∫ ω, f₂ (Φ j ω) ∂P) := by
    have heq := h12.integral_fun_mul_eq_mul_integral (hmeasg i).aestronglyMeasurable
      (hmeasg j).aestronglyMeasurable
    simpa [g, hij.symm] using heq
  have h123_eq :=
    h12_3.integral_fun_mul_eq_mul_integral
      ((hmeasg i).aestronglyMeasurable.mul (hmeasg j).aestronglyMeasurable)
      (hmeasg k).aestronglyMeasurable
  have h123_simp :
      ∫ ω, f₁ (Φ i ω) * f₂ (Φ j ω) * f₃ (Φ k ω) ∂P =
        (∫ ω, f₁ (Φ i ω) * f₂ (Φ j ω) ∂P) * (∫ ω, f₃ (Φ k ω) ∂P) := by
    simpa [g, hij.symm, hik.symm, hjk.symm] using h123_eq
  rw [h123_simp, h12_eq]

private lemma indepFun_four_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : ι → Ω → ℝ} (hind : iIndepFun Φ P) (hm : ∀ i, AEMeasurable (Φ i) P)
    {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω) ∂P =
      (∫ ω, f (Φ i ω) ∂P) * (∫ ω, f (Φ j ω) ∂P) *
        (∫ ω, f (Φ k ω) ∂P) * (∫ ω, f (Φ l ω) ∂P) := by
  let Y : ι → Ω → ℝ := fun a ω ↦ f (Φ a ω)
  have hindY : iIndepFun Y P := hind.comp (fun _ ↦ f) (fun _ ↦ hf)
  have hmeasY : ∀ a, AEMeasurable (Y a) P := fun a ↦ hf.comp_aemeasurable (hm a)
  have h12 : IndepFun (Y i) (Y j) P := hindY.indepFun hij
  have h34 : IndepFun (Y k) (Y l) P := hindY.indepFun hkl
  have h12_34 : IndepFun (fun ω ↦ Y i ω * Y j ω) (fun ω ↦ Y k ω * Y l ω) P :=
    hindY.indepFun_mul_mul₀ hmeasY i j k l hik hil hjk hjl
  have h1234_eq := h12_34.integral_fun_mul_eq_mul_integral
    ((hmeasY i).aestronglyMeasurable.mul (hmeasY j).aestronglyMeasurable)
    ((hmeasY k).aestronglyMeasurable.mul (hmeasY l).aestronglyMeasurable)
  have h12_eq := h12.integral_fun_mul_eq_mul_integral
    (hmeasY i).aestronglyMeasurable (hmeasY j).aestronglyMeasurable
  have h34_eq := h34.integral_fun_mul_eq_mul_integral
    (hmeasY k).aestronglyMeasurable (hmeasY l).aestronglyMeasurable
  have hcalc :
      ∫ ω, f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω) ∂P =
        ∫ ω, (Y i ω * Y j ω) * (Y k ω * Y l ω) ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [Y]
    ring
  rw [hcalc, h1234_eq]
  change (∫ ω, Y i ω * Y j ω ∂P) * (∫ ω, Y k ω * Y l ω ∂P) = _
  rw [h12_eq, h34_eq]
  change ((∫ ω, Y i ω ∂P) * (∫ ω, Y j ω ∂P)) * ((∫ ω, Y k ω ∂P) * (∫ ω, Y l ω ∂P)) = _
  dsimp [Y]
  ring

private lemma integral_sq_sum_erase_trig {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ : ι → Ω → ℝ}
    (hind : iIndepFun Φ P) (hm : ∀ i, AEMeasurable (Φ i) P)
    (S : Finset ι) {f : ℝ → ℝ} (hf : Measurable f) (hbd : ∀ x, |f x| ≤ 1)
    {c₁ c₂ : ι → ℝ} (hc₁ : ∀ i, ∫ ω, f (Φ i ω) ∂P = c₁ i)
    (hc₂ : ∀ i, ∫ ω, f (Φ i ω) ^ 2 ∂P = c₂ i) :
    ∫ ω, (∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) * f (Φ j ω)) ^ 2 ∂P =
      2 * (∑ i ∈ S, ∑ j ∈ S.erase i, c₂ i * c₂ j) +
        4 * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, c₂ i * c₁ j * c₁ k) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          ∑ l ∈ ((S.erase i).erase j).erase k, c₁ i * c₁ j * c₁ k * c₁ l := by
  have hm₁ : ∀ a, AEStronglyMeasurable (fun ω ↦ f (Φ a ω)) P :=
    fun a ↦ (hf.comp_aemeasurable (hm a)).aestronglyMeasurable
  have hm₂ : ∀ a, AEStronglyMeasurable (fun ω ↦ f (Φ a ω) ^ 2) P :=
    fun a ↦ (hm₁ a).pow 2
  have hb₂ : ∀ a ω, |f (Φ a ω) ^ 2| ≤ 1 := fun a ω ↦ by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbd _)
  have hint2 :
      ∀ i ∈ S, ∀ j ∈ S.erase i, Integrable (fun ω ↦ f (Φ i ω) ^ 2 * f (Φ j ω) ^ 2) P :=
    fun i _ j _ ↦ integrable_of_aestronglyMeasurable_abs_le ((hm₂ i).mul (hm₂ j)) 1 fun ω ↦
      abs_mul_le_one (hb₂ i ω) (hb₂ j ω)
  have hint3 :
      ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ (S.erase i).erase j,
        Integrable (fun ω ↦ f (Φ i ω) ^ 2 * f (Φ j ω) * f (Φ k ω)) P :=
    fun i _ j _ k _ ↦ integrable_of_aestronglyMeasurable_abs_le
      (((hm₂ i).mul (hm₁ j)).mul (hm₁ k)) 1 fun ω ↦
      abs_mul_le_one (abs_mul_le_one (hb₂ i ω) (hbd _)) (hbd _)
  have hint4 :
      ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ (S.erase i).erase j,
        ∀ l ∈ ((S.erase i).erase j).erase k,
          Integrable (fun ω ↦ f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω)) P :=
    fun i _ j _ k _ l _ ↦ integrable_of_aestronglyMeasurable_abs_le
      ((((hm₁ i).mul (hm₁ j)).mul (hm₁ k)).mul (hm₁ l)) 1 fun ω ↦
      abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (hbd _) (hbd _)) (hbd _)) (hbd _)
  have hI2 :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) ^ 2 * f (Φ j ω) ^ 2) P :=
    integrable_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) (hint2 i hi)
  have hI3 :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
        f (Φ i ω) ^ 2 * f (Φ j ω) * f (Φ k ω)) P :=
    integrable_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum ((S.erase i).erase j) (hint3 i hi j hj)
  have hI4 :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
        ∑ l ∈ ((S.erase i).erase j).erase k,
          f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω)) P :=
    integrable_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum ((S.erase i).erase j) fun k hk ↦
        integrable_finsetSum (((S.erase i).erase j).erase k) (hint4 i hi j hj k hk)
  have hI34 :
      Integrable (fun ω ↦
          4 * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            f (Φ i ω) ^ 2 * f (Φ j ω) * f (Φ k ω)) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k,
              f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω)) P :=
    (hI3.const_mul 4).add hI4
  have hexp :
      (fun ω ↦ (∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) * f (Φ j ω)) ^ 2) =
        fun ω ↦ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) ^ 2 * f (Φ j ω) ^ 2) +
          (4 * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            f (Φ i ω) ^ 2 * f (Φ j ω) * f (Φ k ω)) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k,
              f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω)) := by
    ext ω
    rw [sq_sum_erase_eq S (fun i ↦ f (Φ i ω))]
    ring
  rw [hexp, integral_add (hI2.const_mul 2) hI34, integral_add (hI3.const_mul 4) hI4,
    integral_const_mul, integral_const_mul]
  have hT2 :
      ∫ ω, ∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) ^ 2 * f (Φ j ω) ^ 2 ∂P =
        ∑ i ∈ S, ∑ j ∈ S.erase i, c₂ i * c₂ j := by
    rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) (hint2 i hi)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) (hint2 i hi)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hind_eq :
        ∫ ω, f (Φ i ω) ^ 2 * f (Φ j ω) ^ 2 ∂P =
          (∫ ω, f (Φ i ω) ^ 2 ∂P) * (∫ ω, f (Φ j ω) ^ 2 ∂P) :=
      ((hind.indepFun hne).comp (hf.pow_const 2) (hf.pow_const 2)).integral_fun_mul_eq_mul_integral
        (hm₂ i) (hm₂ j)
    rw [hind_eq, hc₂ i, hc₂ j]
  have hT3 :
      ∫ ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          f (Φ i ω) ^ 2 * f (Φ j ω) * f (Φ k ω) ∂P =
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, c₂ i * c₁ j * c₁ k := by
    rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum ((S.erase i).erase j) (hint3 i hi j hj)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum ((S.erase i).erase j) (hint3 i hi j hj)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum ((S.erase i).erase j) (hint3 i hi j hj)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [indepFun_three_comp hind hm hij hik hjk (hf.pow_const 2) hf hf, hc₂ i, hc₁ j, hc₁ k]
  have hT4 :
      ∫ ω, ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          ∑ l ∈ ((S.erase i).erase j).erase k,
            f (Φ i ω) * f (Φ j ω) * f (Φ k ω) * f (Φ l ω) ∂P =
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          ∑ l ∈ ((S.erase i).erase j).erase k, c₁ i * c₁ j * c₁ k * c₁ l := by
    rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum ((S.erase i).erase j) fun k hk ↦
        integrable_finsetSum (((S.erase i).erase j).erase k) (hint4 i hi j hj k hk)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum ((S.erase i).erase j) fun k hk ↦
        integrable_finsetSum (((S.erase i).erase j).erase k) (hint4 i hi j hj k hk)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum ((S.erase i).erase j) fun k hk ↦
      integrable_finsetSum (((S.erase i).erase j).erase k) (hint4 i hi j hj k hk)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum (((S.erase i).erase j).erase k) (hint4 i hi j hj k hk)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    have hil : i ≠ l :=
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))).symm
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hjl : j ≠ l := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm
    have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [indepFun_four_comp hind hm hij hik hil hjk hjl hkl hf, hc₁ i, hc₁ j, hc₁ k, hc₁ l]
  rw [hT2, hT3, hT4]
  ring

private lemma nominalBeamformingGain_eq_card_add {Ω ι : Type*} [DecidableEq ι]
    (S : Finset ι) (ϱ : ι → ℝ) (ζ : ι → Ω → ℝ) (η : ι → ℝ) (ω : Ω) :
    nominalBeamformingGain S ϱ ζ η ω =
      (S.card : ℝ) +
        ((∑ i ∈ S, ∑ j ∈ S.erase i,
            Real.cos (-(ϱ i + η i) + ζ i ω + η i) * Real.cos (-(ϱ j + η j) + ζ j ω + η j)) +
          ∑ i ∈ S, ∑ j ∈ S.erase i,
            Real.sin (-(ϱ i + η i) + ζ i ω + η i) * Real.sin (-(ϱ j + η j) + ζ j ω + η j)) := by
  rw [nominalBeamformingGain_apply, beamformingGain_def]
  have hrow :
      ∀ i ∈ S,
        ∑ j ∈ S, Real.cos (totalPhase (nominalPhase ϱ η) (fun k ↦ ζ k ω) η i -
            totalPhase (nominalPhase ϱ η) (fun k ↦ ζ k ω) η j) =
          1 + ∑ j ∈ S.erase i,
            (Real.cos (-(ϱ i + η i) + ζ i ω + η i) * Real.cos (-(ϱ j + η j) + ζ j ω + η j) +
              Real.sin (-(ϱ i + η i) + ζ i ω + η i) * Real.sin (-(ϱ j + η j) + ζ j ω + η j)) := by
    intro i hi
    rw [← Finset.add_sum_erase S _ hi, sub_self, Real.cos_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [totalPhase_apply, totalPhase_apply, nominalPhase_apply, nominalPhase_apply, Real.cos_sub]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  simp_rw [Finset.sum_add_distrib]

/-- Closed-form expected nominal beamforming gain (Equation (9), `dist_of_phi_conf.tex:32-34`) for
independent unwrapped Gaussian phase offsets $X_i \sim \mathcal{N}(\varrho_i, \gamma_i)$. -/
theorem integral_nominalBeamformingGain_eq_of_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ} (S : Finset ι)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    ∫ ω, nominalBeamformingGain S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω ∂P =
      expectedGainClosedForm γ S := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Φ : ι → Ω → ℝ := fun i ω ↦ -(ϱ i + η i) + wrapTwoPi (X i ω) + η i
  have hΦ_ind : iIndepFun Φ P := iIndepFun_centeredPhase hind ϱ η
  have hcos_meas : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.cos (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_cos.measurable
  have hsin_meas : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.sin (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_sin.measurable
  have hint_cos :
      ∀ i ∈ S, ∀ j ∈ S.erase i, Integrable (fun ω ↦ Real.cos (Φ i ω) * Real.cos (Φ j ω)) P :=
    fun i _ j _ ↦ integrable_of_aestronglyMeasurable_abs_le ((hcos_meas i).mul (hcos_meas j)) 1
      fun ω ↦ abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have hint_sin :
      ∀ i ∈ S, ∀ j ∈ S.erase i, Integrable (fun ω ↦ Real.sin (Φ i ω) * Real.sin (Φ j ω)) P :=
    fun i _ j _ ↦ integrable_of_aestronglyMeasurable_abs_le ((hsin_meas i).mul (hsin_meas j)) 1
      fun ω ↦ abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have hint_A :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, Real.cos (Φ i ω) * Real.cos (Φ j ω)) P :=
    integrable_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) fun j hj ↦
      hint_cos i hi j hj
  have hint_B :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, Real.sin (Φ i ω) * Real.sin (Φ j ω)) P :=
    integrable_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) fun j hj ↦
      hint_sin i hi j hj
  have hint_AB :
      Integrable (fun ω ↦
          (∑ i ∈ S, ∑ j ∈ S.erase i, Real.cos (Φ i ω) * Real.cos (Φ j ω)) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, Real.sin (Φ i ω) * Real.sin (Φ j ω)) P :=
    hint_A.add hint_B
  have hgain (ω : Ω) :
      nominalBeamformingGain S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω =
        (S.card : ℝ) +
          ((∑ i ∈ S, ∑ j ∈ S.erase i, Real.cos (Φ i ω) * Real.cos (Φ j ω)) +
            ∑ i ∈ S, ∑ j ∈ S.erase i, Real.sin (Φ i ω) * Real.sin (Φ j ω)) :=
    nominalBeamformingGain_eq_card_add S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω
  simp_rw [hgain]
  rw [integral_add (integrable_const _) hint_AB, integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, integral_add hint_A hint_B,
    integral_finsetSum S (fun i hi ↦ integrable_finsetSum (S.erase i) (hint_cos i hi)),
    integral_finsetSum S (fun i hi ↦ integrable_finsetSum (S.erase i) (hint_sin i hi)),
    expectedGainClosedForm_def]
  have hA_eq :
      ∑ i ∈ S, ∫ ω, ∑ j ∈ S.erase i, Real.cos (Φ i ω) * Real.cos (Φ j ω) ∂P =
        ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) (hint_cos i hi)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hind_eq :
        ∫ ω, Real.cos (Φ i ω) * Real.cos (Φ j ω) ∂P =
          (∫ ω, Real.cos (Φ i ω) ∂P) * (∫ ω, Real.cos (Φ j ω) ∂P) :=
      ((hΦ_ind.indepFun hne).comp Real.continuous_cos.measurable
        Real.continuous_cos.measurable).integral_fun_mul_eq_mul_integral
        (hcos_meas i) (hcos_meas j)
    rw [hind_eq, integral_cos_centeredWrap_eq (hγ i) (hX i) (η i),
      integral_cos_centeredWrap_eq (hγ j) (hX j) (η j),
      ← Real.sqrt_mul (Real.exp_pos _).le]
  have hB_eq :
      ∑ i ∈ S, ∫ ω, ∑ j ∈ S.erase i, Real.sin (Φ i ω) * Real.sin (Φ j ω) ∂P = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) (hint_sin i hi)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hind_eq :
        ∫ ω, Real.sin (Φ i ω) * Real.sin (Φ j ω) ∂P =
          (∫ ω, Real.sin (Φ i ω) ∂P) * (∫ ω, Real.sin (Φ j ω) ∂P) :=
      ((hΦ_ind.indepFun hne).comp Real.continuous_sin.measurable
        Real.continuous_sin.measurable).integral_fun_mul_eq_mul_integral
        (hsin_meas i) (hsin_meas j)
    rw [hind_eq, integral_sin_centeredWrap_eq (hγ i) (hX i) (η i), zero_mul]
  rw [hA_eq, hB_eq, add_zero]

private lemma integral_sin_mul_three_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) {a b c d : ι}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    ∫ ω, Real.sin (-(ϱ a + η a) + wrapTwoPi (X a ω) + η a) *
        (f₁ (-(ϱ b + η b) + wrapTwoPi (X b ω) + η b) *
          f₂ (-(ϱ c + η c) + wrapTwoPi (X c ω) + η c) *
          f₃ (-(ϱ d + η d) + wrapTwoPi (X d ω) + η d)) ∂P = 0 := by
  classical
  let Φ : ι → Ω → ℝ := fun i ω ↦ -(ϱ i + η i) + wrapTwoPi (X i ω) + η i
  have hΦ_ind : iIndepFun Φ P := iIndepFun_centeredPhase hind ϱ η
  have hΦ_meas : ∀ i, AEMeasurable (Φ i) P :=
    fun i ↦ aemeasurable_centeredWrap (hX i).aemeasurable (ϱ i) (η i)
  let T : Finset ι := {b, c, d}
  have hdisj : Disjoint ({a} : Finset ι) T := by
    simp [T, hab, hac, had]
  have hind_fin := hΦ_ind.indepFun_finset₀ ({a} : Finset ι) T hdisj hΦ_meas
  have hfa : Measurable (fun v : ({a} : Finset ι) → ℝ ↦
      Real.sin (v ⟨a, Finset.mem_singleton_self a⟩)) :=
    Real.continuous_sin.measurable.comp (measurable_pi_apply _)
  have hfT : Measurable (fun w : T → ℝ ↦
      f₁ (w ⟨b, by simp [T]⟩) * f₂ (w ⟨c, by simp [T]⟩) * f₃ (w ⟨d, by simp [T]⟩)) :=
    ((hf₁.comp (measurable_pi_apply _)).mul (hf₂.comp (measurable_pi_apply _))).mul
      (hf₃.comp (measurable_pi_apply _))
  have hm1 : AEStronglyMeasurable (fun ω ↦ Real.sin (Φ a ω)) P :=
    aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_sin.measurable
  have hm2 : AEStronglyMeasurable (fun ω ↦ f₁ (Φ b ω) * f₂ (Φ c ω) * f₃ (Φ d ω)) P :=
    ((aestronglyMeasurable_comp_centeredWrap (hX b).aemeasurable (ϱ b) (η b) hf₁).mul
      (aestronglyMeasurable_comp_centeredWrap (hX c).aemeasurable (ϱ c) (η c) hf₂)).mul
      (aestronglyMeasurable_comp_centeredWrap (hX d).aemeasurable (ϱ d) (η d) hf₃)
  have hprod :
      ∫ ω, Real.sin (Φ a ω) * (f₁ (Φ b ω) * f₂ (Φ c ω) * f₃ (Φ d ω)) ∂P =
        (∫ ω, Real.sin (Φ a ω) ∂P) * (∫ ω, f₁ (Φ b ω) * f₂ (Φ c ω) * f₃ (Φ d ω) ∂P) :=
    (hind_fin.comp hfa hfT).integral_fun_mul_eq_mul_integral hm1 hm2
  change ∫ ω, Real.sin (Φ a ω) * (f₁ (Φ b ω) * f₂ (Φ c ω) * f₃ (Φ d ω)) ∂P = 0
  rw [hprod, integral_sin_centeredWrap_eq (hγ a) (hX a) (η a), zero_mul]

private lemma integral_cos_sin_cross_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    ∫ ω, (Real.cos (-(ϱ i + η i) + wrapTwoPi (X i ω) + η i) *
        Real.cos (-(ϱ j + η j) + wrapTwoPi (X j ω) + η j)) *
        (Real.sin (-(ϱ k + η k) + wrapTwoPi (X k ω) + η k) *
        Real.sin (-(ϱ l + η l) + wrapTwoPi (X l ω) + η l)) ∂P = 0 := by
  let Φ : ι → Ω → ℝ := fun a ω ↦ -(ϱ a + η a) + wrapTwoPi (X a ω) + η a
  have hΦ_ind : iIndepFun Φ P := iIndepFun_centeredPhase hind ϱ η
  have hm_sc : Measurable fun x : ℝ ↦ Real.sin x * Real.cos x :=
    Real.continuous_sin.measurable.mul Real.continuous_cos.measurable
  have hm_pair : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.sin (Φ a ω) * Real.cos (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a) hm_sc
  have hpair_zero :
      ∫ ω, (Real.sin (Φ i ω) * Real.cos (Φ i ω)) *
          (Real.sin (Φ j ω) * Real.cos (Φ j ω)) ∂P = 0 := by
    have hprod :
        ∫ ω, (Real.sin (Φ i ω) * Real.cos (Φ i ω)) *
            (Real.sin (Φ j ω) * Real.cos (Φ j ω)) ∂P =
          (∫ ω, Real.sin (Φ i ω) * Real.cos (Φ i ω) ∂P) *
            (∫ ω, Real.sin (Φ j ω) * Real.cos (Φ j ω) ∂P) :=
      ((hΦ_ind.indepFun hij).comp hm_sc hm_sc).integral_fun_mul_eq_mul_integral
        (hm_pair i) (hm_pair j)
    rw [hprod, integral_sin_mul_cos_centeredWrap_eq (hγ i) (hX i) (η i), zero_mul]
  by_cases hki : k = i
  · by_cases hlj : l = j
    · have hreorder :
          (fun ω ↦ (Real.cos (Φ i ω) * Real.cos (Φ j ω)) * (Real.sin (Φ k ω) * Real.sin (Φ l ω))) =
            fun ω ↦ (Real.sin (Φ i ω) * Real.cos (Φ i ω)) *
              (Real.sin (Φ j ω) * Real.cos (Φ j ω)) := by
        ext ω; rw [hki, hlj]; ring
      change ∫ ω, (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
        (Real.sin (Φ k ω) * Real.sin (Φ l ω)) ∂P = 0
      rw [hreorder]
      exact hpair_zero
    · have hli : l ≠ i := fun h ↦ hkl (hki.trans h.symm)
      have hreorder :
          (fun ω ↦ (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
              (Real.sin (Φ k ω) * Real.sin (Φ l ω))) =
            fun ω ↦ Real.sin (Φ l ω) *
              (Real.cos (Φ i ω) * Real.sin (Φ i ω) * Real.cos (Φ j ω)) := by
        ext ω; rw [hki]; ring
      change ∫ ω, (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
        (Real.sin (Φ k ω) * Real.sin (Φ l ω)) ∂P = 0
      rw [hreorder]
      exact integral_sin_mul_three_zero hX hind hγ hli hli hlj
        Real.continuous_cos.measurable Real.continuous_sin.measurable Real.continuous_cos.measurable
  · by_cases hkj : k = j
    · by_cases hli : l = i
      · have hreorder :
            (fun ω ↦ (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
                (Real.sin (Φ k ω) * Real.sin (Φ l ω))) =
              fun ω ↦ (Real.sin (Φ i ω) * Real.cos (Φ i ω)) *
                (Real.sin (Φ j ω) * Real.cos (Φ j ω)) := by
          ext ω; rw [hkj, hli]; ring
        change ∫ ω, (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
          (Real.sin (Φ k ω) * Real.sin (Φ l ω)) ∂P = 0
        rw [hreorder]
        exact hpair_zero
      · have hlj : l ≠ j := fun h ↦ hkl (hkj.trans h.symm)
        have hreorder :
            (fun ω ↦ (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
                (Real.sin (Φ k ω) * Real.sin (Φ l ω))) =
              fun ω ↦ Real.sin (Φ l ω) *
                (Real.cos (Φ i ω) * Real.cos (Φ j ω) * Real.sin (Φ j ω)) := by
          ext ω; rw [hkj]; ring
        change ∫ ω, (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
          (Real.sin (Φ k ω) * Real.sin (Φ l ω)) ∂P = 0
        rw [hreorder]
        exact integral_sin_mul_three_zero hX hind hγ hli hlj hlj
          Real.continuous_cos.measurable Real.continuous_cos.measurable
          Real.continuous_sin.measurable
    · have hreorder :
          (fun ω ↦ (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
              (Real.sin (Φ k ω) * Real.sin (Φ l ω))) =
            fun ω ↦ Real.sin (Φ k ω) *
              (Real.cos (Φ i ω) * Real.cos (Φ j ω) * Real.sin (Φ l ω)) := by
        ext ω; ring
      change ∫ ω, (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
        (Real.sin (Φ k ω) * Real.sin (Φ l ω)) ∂P = 0
      rw [hreorder]
      exact integral_sin_mul_three_zero hX hind hγ hki hkj hkl
        Real.continuous_cos.measurable Real.continuous_cos.measurable Real.continuous_sin.measurable

/-- Closed-form variance of the nominal beamforming gain (Proposition 3, Equation (10),
`dist_of_phi_conf.tex:37-46`) for independent unwrapped Gaussian phase offsets
$X_i \sim \mathcal{N}(\varrho_i, \gamma_i)$. -/
theorem variance_nominalBeamformingGain_eq_of_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ} (S : Finset ι)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    variance (nominalBeamformingGain S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η) P =
      varianceGainClosedForm γ S := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Φ : ι → Ω → ℝ := fun i ω ↦ -(ϱ i + η i) + wrapTwoPi (X i ω) + η i
  let A : Ω → ℝ := fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, Real.cos (Φ i ω) * Real.cos (Φ j ω)
  let B : Ω → ℝ := fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, Real.sin (Φ i ω) * Real.sin (Φ j ω)
  let v : ι → ℝ := fun i ↦ Real.exp (-γ i)
  have hΦ_ind : iIndepFun Φ P := iIndepFun_centeredPhase hind ϱ η
  have hΦ_meas : ∀ a, AEMeasurable (Φ a) P :=
    fun a ↦ aemeasurable_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
  have hcos_meas : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.cos (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_cos.measurable
  have hsin_meas : ∀ a, AEStronglyMeasurable (fun ω ↦ Real.sin (Φ a ω)) P :=
    fun a ↦ aestronglyMeasurable_comp_centeredWrap (hX a).aemeasurable (ϱ a) (η a)
      Real.continuous_sin.measurable
  have hA_meas : AEStronglyMeasurable A P :=
    Finset.aestronglyMeasurable_fun_sum S fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum (S.erase i) fun j _ ↦ (hcos_meas i).mul (hcos_meas j)
  have hB_meas : AEStronglyMeasurable B P :=
    Finset.aestronglyMeasurable_fun_sum S fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum (S.erase i) fun j _ ↦ (hsin_meas i).mul (hsin_meas j)
  have hsum_bd (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (ω : Ω) :
      |∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) * f (Φ j ω)| ≤ (S.card : ℝ) ^ 2 := by
    calc
      |∑ i ∈ S, ∑ j ∈ S.erase i, f (Φ i ω) * f (Φ j ω)|
        ≤ ∑ i ∈ S, |∑ j ∈ S.erase i, f (Φ i ω) * f (Φ j ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, |f (Φ i ω) * f (Φ j ω)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, ∑ _j ∈ S.erase _i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_mul_le_one (hf _) (hf _)
      _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset i S) (fun _ _ _ ↦ zero_le_one)
      _ = (S.card : ℝ) ^ 2 := by simp [sq]
  have hA_lp : MemLp A 2 P :=
    memLp_two_of_aestronglyMeasurable_abs_le hA_meas _ (hsum_bd Real.cos Real.abs_cos_le_one)
  have hB_lp : MemLp B 2 P :=
    memLp_two_of_aestronglyMeasurable_abs_le hB_meas _ (hsum_bd Real.sin Real.abs_sin_le_one)
  have hAB_lp : MemLp (fun ω ↦ A ω + B ω) 2 P := hA_lp.add hB_lp
  have hAB_meas : AEStronglyMeasurable (fun ω ↦ A ω + B ω) P := hA_meas.add hB_meas
  have hgain_eq :
      nominalBeamformingGain S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η =
        fun ω ↦ (S.card : ℝ) + (A ω + B ω) := by
    ext ω
    exact nominalBeamformingGain_eq_card_add S ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η ω
  rw [hgain_eq, variance_const_add hAB_meas (S.card : ℝ), variance_eq_sub hAB_lp]
  have hA_int_eq : ∫ ω, A ω ∂P = ∑ i ∈ S, ∑ j ∈ S.erase i, √(v i * v j) := by
    dsimp [A, v]
    have hterm :
        ∀ i ∈ S, ∀ j ∈ S.erase i, Integrable (fun ω ↦ Real.cos (Φ i ω) * Real.cos (Φ j ω)) P :=
      fun i _ j _ ↦ integrable_of_aestronglyMeasurable_abs_le ((hcos_meas i).mul (hcos_meas j)) 1
        fun ω ↦ abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) (hterm i hi)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) (hterm i hi)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hind_eq :
        ∫ ω, Real.cos (Φ i ω) * Real.cos (Φ j ω) ∂P =
          (∫ ω, Real.cos (Φ i ω) ∂P) * (∫ ω, Real.cos (Φ j ω) ∂P) :=
      ((hΦ_ind.indepFun hne).comp Real.continuous_cos.measurable
        Real.continuous_cos.measurable).integral_fun_mul_eq_mul_integral
        (hcos_meas i) (hcos_meas j)
    rw [hind_eq, integral_cos_centeredWrap_eq (hγ i) (hX i) (η i),
      integral_cos_centeredWrap_eq (hγ j) (hX j) (η j),
      ← Real.sqrt_mul (Real.exp_pos _).le]
  have hB_int_eq : ∫ ω, B ω ∂P = 0 := by
    dsimp [B]
    have hterm :
        ∀ i ∈ S, ∀ j ∈ S.erase i, Integrable (fun ω ↦ Real.sin (Φ i ω) * Real.sin (Φ j ω)) P :=
      fun i _ j _ ↦ integrable_of_aestronglyMeasurable_abs_le ((hsin_meas i).mul (hsin_meas j)) 1
        fun ω ↦ abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    rw [integral_finsetSum S fun i hi ↦ integrable_finsetSum (S.erase i) (hterm i hi)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) (hterm i hi)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hind_eq :
        ∫ ω, Real.sin (Φ i ω) * Real.sin (Φ j ω) ∂P =
          (∫ ω, Real.sin (Φ i ω) ∂P) * (∫ ω, Real.sin (Φ j ω) ∂P) :=
      ((hΦ_ind.indepFun hne).comp Real.continuous_sin.measurable
        Real.continuous_sin.measurable).integral_fun_mul_eq_mul_integral
        (hsin_meas i) (hsin_meas j)
    rw [hind_eq, integral_sin_centeredWrap_eq (hγ i) (hX i) (η i), zero_mul]
  have hmean_sq :
      (P[fun ω ↦ A ω + B ω]) ^ 2 =
        2 * ∑ i ∈ S, ∑ j ∈ S.erase i, v i * v j +
          4 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            v i * √(v j * v k) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k, √(v i * v j * v k * v l) := by
    have hsum_add : P[fun ω ↦ A ω + B ω] = ∫ ω, A ω ∂P + ∫ ω, B ω ∂P :=
      integral_add (hA_lp.integrable one_le_two) (hB_lp.integrable one_le_two)
    rw [hsum_add, hB_int_eq, add_zero, hA_int_eq]
    have hsqrt_prod :
        ∑ i ∈ S, ∑ j ∈ S.erase i, √(v i * v j) =
          ∑ i ∈ S, ∑ j ∈ S.erase i, √(v i) * √(v j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Real.sqrt_mul (Real.exp_pos _).le (v j)
    rw [hsqrt_prod, sq_sum_erase_eq S (fun i ↦ √(v i))]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (Real.exp_pos _).le]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.sq_sqrt (Real.exp_pos _).le, mul_assoc, Real.sqrt_mul (Real.exp_pos _).le]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Real.sqrt_mul (Real.exp_pos _).le,
        ← Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (Real.exp_pos _).le)]
  have hAB_sq_split :
      P[(fun ω ↦ A ω + B ω) ^ 2] =
        (∫ ω, A ω ^ 2 ∂P) + 2 * (∫ ω, A ω * B ω ∂P) + (∫ ω, B ω ^ 2 ∂P) := by
    have h2 :
        (fun ω ↦ (A ω + B ω) ^ 2) = fun ω ↦ A ω ^ 2 + (2 * (A ω * B ω) + B ω ^ 2) := by
      ext ω; ring
    have hAB2 : Integrable (fun ω ↦ 2 * (A ω * B ω)) P :=
      (hA_lp.integrable_mul hB_lp).const_mul 2
    have h2B : Integrable (fun ω ↦ 2 * (A ω * B ω) + B ω ^ 2) P :=
      hAB2.add hB_lp.integrable_sq
    change ∫ ω, (A ω + B ω) ^ 2 ∂P = _
    rw [h2, integral_add hA_lp.integrable_sq h2B,
      integral_add hAB2 hB_lp.integrable_sq, integral_const_mul]
    ring
  have hAB_cross : ∫ ω, A ω * B ω ∂P = 0 := by
    have hmul :
        (fun ω ↦ A ω * B ω) =
          fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ S, ∑ l ∈ S.erase k,
            (Real.cos (Φ i ω) * Real.cos (Φ j ω)) * (Real.sin (Φ k ω) * Real.sin (Φ l ω)) := by
      ext ω
      dsimp [A, B]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hint_kl :
        ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ k ∈ S, ∀ l ∈ S.erase k,
          Integrable (fun ω ↦ (Real.cos (Φ i ω) * Real.cos (Φ j ω)) *
            (Real.sin (Φ k ω) * Real.sin (Φ l ω))) P :=
      fun i _ j _ k _ l _ ↦ integrable_of_aestronglyMeasurable_abs_le
        (((hcos_meas i).mul (hcos_meas j)).mul ((hsin_meas k).mul (hsin_meas l))) 1 fun ω ↦
        abs_mul_le_one (abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
          (abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
    rw [hmul, integral_finsetSum S fun i hi ↦
      integrable_finsetSum (S.erase i) fun j hj ↦
        integrable_finsetSum S fun k hk ↦
          integrable_finsetSum (S.erase k) fun l hl ↦ hint_kl i hi j hj k hk l hl]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [integral_finsetSum (S.erase i) fun j hj ↦
      integrable_finsetSum S fun k hk ↦
        integrable_finsetSum (S.erase k) fun l hl ↦ hint_kl i hi j hj k hk l hl]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_finsetSum S fun k hk ↦
      integrable_finsetSum (S.erase k) fun l hl ↦ hint_kl i hi j hj k hk l hl]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_finsetSum (S.erase k) fun l hl ↦ hint_kl i hi j hj k hk l hl]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    exact integral_cos_sin_cross_zero hX hind hγ
      (Finset.ne_of_mem_erase hj).symm (Finset.ne_of_mem_erase hl).symm
  have hcos_c1 : ∀ i, ∫ ω, Real.cos (Φ i ω) ∂P = √(v i) :=
    fun i ↦ integral_cos_centeredWrap_eq (hγ i) (hX i) (η i)
  have hcos_c2 : ∀ i, ∫ ω, Real.cos (Φ i ω) ^ 2 ∂P = (1 + v i ^ 2) / 2 := fun i ↦ by
    rw [integral_cos_sq_centeredWrap_eq (hγ i) (hX i) (η i)]
    simp only [v, ← Real.exp_nat_mul]
    norm_num
  have hsin_c1 : ∀ i, ∫ ω, Real.sin (Φ i ω) ∂P = 0 :=
    fun i ↦ integral_sin_centeredWrap_eq (hγ i) (hX i) (η i)
  have hsin_c2 : ∀ i, ∫ ω, Real.sin (Φ i ω) ^ 2 ∂P = (1 - v i ^ 2) / 2 := fun i ↦ by
    rw [integral_sin_sq_centeredWrap_eq (hγ i) (hX i) (η i)]
    simp only [v, ← Real.exp_nat_mul]
    norm_num
  have hA_sq_int :
      ∫ ω, A ω ^ 2 ∂P =
        2⁻¹ * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 + v i ^ 2) * (1 + v j ^ 2)) +
          2 * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            (1 + v i ^ 2) * √(v j * v k)) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k, √(v i * v j * v k * v l) := by
    dsimp [A]
    rw [integral_sq_sum_erase_trig hΦ_ind hΦ_meas S Real.continuous_cos.measurable
      Real.abs_cos_le_one hcos_c1 hcos_c2]
    congr 1
    · congr 1
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc ((1 + v i ^ 2) / 2), ← Real.sqrt_mul (Real.exp_pos _).le]
        ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Real.sqrt_mul (Real.exp_pos _).le,
        ← Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ← Real.sqrt_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (Real.exp_pos _).le)]
  have hB_sq_int :
      ∫ ω, B ω ^ 2 ∂P = 2⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - v i ^ 2) * (1 - v j ^ 2) := by
    dsimp [B]
    rw [integral_sq_sum_erase_trig hΦ_ind hΦ_meas S Real.continuous_sin.measurable
      Real.abs_sin_le_one hsin_c1 hsin_c2]
    have hzero3 :
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ((1 - v i ^ 2) / 2) * 0 * 0 = 0 := by simp
    have hzero4 :
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k, (0 : ℝ) * 0 * 0 * 0 = 0 := by simp
    rw [hzero3, hzero4, mul_zero, add_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hAB_sq_split, hAB_cross, mul_zero, add_zero, hA_sq_int, hB_sq_int, hmean_sq,
    varianceGainClosedForm_def]
  have hdiff2 :
      2⁻¹ * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 + v i ^ 2) * (1 + v j ^ 2)) +
          2⁻¹ * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - v i ^ 2) * (1 - v j ^ 2)) -
          2 * ∑ i ∈ S, ∑ j ∈ S.erase i, v i * v j =
        ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - v i * v j) ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff3 :
      2 * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, (1 + v i ^ 2) * √(v j * v k)) -
          4 * (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, v i * √(v j * v k)) =
        2 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          (1 - v i) ^ 2 * √(v j * v k) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    (2⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 + v i ^ 2) * (1 + v j ^ 2)) +
        2 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, (1 + v i ^ 2) * √(v j * v k) +
        (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          ∑ l ∈ ((S.erase i).erase j).erase k, √(v i * v j * v k * v l)) +
        2⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - v i ^ 2) * (1 - v j ^ 2) -
        (2 * ∑ i ∈ S, ∑ j ∈ S.erase i, v i * v j +
          4 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, v i * √(v j * v k) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            ∑ l ∈ ((S.erase i).erase j).erase k, √(v i * v j * v k * v l))
      = (2⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 + v i ^ 2) * (1 + v j ^ 2) +
            2⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - v i ^ 2) * (1 - v j ^ 2) -
            2 * ∑ i ∈ S, ∑ j ∈ S.erase i, v i * v j) +
          (2 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, (1 + v i ^ 2) * √(v j * v k) -
            4 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, v i * √(v j * v k)) := by
        ring
    _ = (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - v i * v j) ^ 2) +
          2 * ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            (1 - v i) ^ 2 * √(v j * v k) := by
        rw [hdiff2, hdiff3]

/-- Equivalence between the stochastic Problem 1 and its closed-form formulation for independent
unwrapped Gaussian phase offsets $X_i \sim \mathcal{N}(\varrho_i, \gamma_i)$. -/
theorem isOptimalStochasticSelection_iff_of_gaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {ϱ γ η : ι → ℝ} {Γ : ℝ}
    {S_star : Finset ι} (hX : ∀ i, HasLaw (X i) (gaussianReal (ϱ i) (γ i).toNNReal) P)
    (hind : iIndepFun X P) (hγ : ∀ i, 0 ≤ γ i) :
    IsOptimalStochasticSelection P ϱ (fun i ω ↦ wrapTwoPi (X i ω)) η Γ S_star ↔
      IsOptimalGainSelection γ Γ S_star := by
  rw [isOptimalStochasticSelection_iff, isOptimalGainSelection_iff]
  simp_rw [integral_nominalBeamformingGain_eq_of_gaussian _ hX hind hγ,
    variance_nominalBeamformingGain_eq_of_gaussian _ hX hind hγ]

/-- In the 3D Gaussian localization model with independent agent positions
$r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$, positive-semidefinite $\Sigma_i$, $r_c \ne 0$, and
$\lambda_c \ne 0$, the unwrapped phase offsets $\overline{\zeta}_i$ are independent Gaussian
random variables with mean $\varrho_i$ and nonnegative variance $\gamma_i$, and
$\zeta_i = \overline{\zeta}_i \bmod 2\pi$. -/
theorem hasLaw_unwrappedPhaseOffset_family {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ}
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    (∀ i, HasLaw (fun ω ↦ unwrappedPhaseOffset r_c lam_c (r i ω))
      (gaussianReal (unwrappedPhaseMean r_c lam_c (μ i))
        (effectiveError r_c lam_c (covMat i)).toNNReal) P) ∧
    iIndepFun (fun i ω ↦ unwrappedPhaseOffset r_c lam_c (r i ω)) P ∧
    (∀ i, 0 ≤ effectiveError r_c lam_c (covMat i)) ∧
    (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) =
      fun i ω ↦ wrapTwoPi (unwrappedPhaseOffset r_c lam_c (r i ω)) := by
  refine ⟨fun i ↦ hasLaw_unwrappedPhaseOffset (hr i) (hcov i) hrc hlam, ?_,
    fun i ↦ effectiveError_nonneg r_c lam_c (hcov i), ?_⟩
  · have hmeas : Measurable (unwrappedPhaseOffset r_c lam_c) := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ unwrappedPhaseOffset r_c lam_c x) =
          fun x ↦ -(2 * π / lam_c) * ⟪x, ‖r_c‖⁻¹ • r_c⟫_ℝ := by
        ext x; exact unwrappedPhaseOffset_apply r_c lam_c x
      change Measurable (fun x ↦ unwrappedPhaseOffset r_c lam_c x)
      rw [hfun]
      exact (continuous_const.mul (continuous_id.inner continuous_const)).measurable
    exact hind.comp (fun _ ↦ unwrappedPhaseOffset r_c lam_c) (fun _ ↦ hmeas)
  · ext i ω; exact phaseOffset_apply r_c lam_c (r i ω)

/-- Closed-form expected nominal beamforming gain (Equation (9), `dist_of_phi_conf.tex:32-34`) in
the full 3D Gaussian localization model $r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$. -/
theorem integral_nominalBeamformingGain_eq {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) (S : Finset ι)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    ∫ ω, nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P =
      expectedGainClosedForm (fun i ↦ effectiveError r_c lam_c (covMat i)) S := by
  rcases hasLaw_unwrappedPhaseOffset_family hr hind hcov hrc hlam with ⟨hX, hindX, hγ, hphase⟩
  rw [hphase]
  exact integral_nominalBeamformingGain_eq_of_gaussian S hX hindX hγ

/-- Closed-form variance of the nominal beamforming gain (Proposition 3, Equation (10),
`dist_of_phi_conf.tex:37-46`) in the full 3D Gaussian localization model
$r_i \sim \mathcal{N}(\mu_i, \Sigma_i)$. -/
theorem variance_nominalBeamformingGain_eq {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) (S : Finset ι)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    variance (nominalBeamformingGain S (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η) P =
      varianceGainClosedForm (fun i ↦ effectiveError r_c lam_c (covMat i)) S := by
  rcases hasLaw_unwrappedPhaseOffset_family hr hind hcov hrc hlam with ⟨hX, hindX, hγ, hphase⟩
  rw [hphase]
  exact variance_nominalBeamformingGain_eq_of_gaussian S hX hindX hγ

/-- Equivalence between `IsOptimalStochasticSelection` (Problem 1) and `IsOptimalGainSelection`
under independent 3D Gaussian agent positions. -/
theorem isOptimalStochasticSelection_iff_isOptimalGainSelection {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] {P : Measure Ω}
    {r : ι → Ω → EuclideanSpace ℝ (Fin 3)} {μ : ι → EuclideanSpace ℝ (Fin 3)}
    {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ} {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ}
    {η : ι → ℝ} {Γ : ℝ} {S_star : Finset ι}
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0) :
    IsOptimalStochasticSelection P (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
        (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η Γ S_star ↔
      IsOptimalGainSelection (fun i ↦ effectiveError r_c lam_c (covMat i)) Γ S_star := by
  rw [isOptimalStochasticSelection_iff, isOptimalGainSelection_iff]
  simp_rw [integral_nominalBeamformingGain_eq η _ hr hind hcov hrc hlam,
    variance_nominalBeamformingGain_eq η _ hr hind hcov hrc hlam]

end ClosedFormGainMoments

end Papers.arxiv_2003_12637
