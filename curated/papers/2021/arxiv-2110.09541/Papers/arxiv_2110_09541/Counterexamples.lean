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

public import Papers.arxiv_2110_09541.GaussianReLU
public import Papers.arxiv_2110_09541.SoftEntropy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Source Statement Discrepancies

This module provides compiling Lean counterexamples on genuine canonical carriers for the two
statement discrepancies documented in `README.md` (`## Formalization Notes`) for Arvinte and Tamir
(`arXiv:2110.09541v1`), proved under standard Lean axioms:

1. **Nonzero-mean Gaussian entries in Lemma 1 (`lemma_one_nonzero_mean_counterexample`)**:
   In `main.tex` (Lemma 1), the entries of `X` are stated to be i.i.d. Gaussian without specifying
   zero mean (`μ = 0`). When `X ~ 𝒩(1, 1)` and `Y` is an independent Rademacher random variable,
   the characteristic function of `X * Y` vanishes at `t = π / 2`, whereas the characteristic
   function of every real Gaussian distribution `gaussianReal μ' v'` is everywhere nonzero.
2. **Division vs. multiplication by inverse temperature `τ` (`softEntropyDivTemp_counterexample`)**:
   In `main.tex` (Section III.C), `τ` is defined as the inverse temperature annealed via
   `τ_t = 40 * 1.001 ^ t → +∞`, while the soft assignment is written with `-|z_j - Q_i|^2 / τ`.
   With division by `τ`, as `τ → +∞` the soft weights converge to the uniform weights `1 / M`,
   so the soft entropy converges to `-(1 / 2) * (log (3 / 4) + log (1 / 4))` rather than the
   discrete Shannon entropy `discreteEntropy ![3 / 4, 1 / 4]`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2110_09541

section NonzeroMeanCounterexample

/-- On the product probability space `(gaussianReal 1 1).prod rademacherMeasure`, the product
`X * Y` of an `𝒩(1, 1)` random variable `X` and an independent Rademacher random variable `Y`
has characteristic function vanishing at `t = π / 2`, and therefore does not follow any real
Gaussian distribution `gaussianReal μ' v'`. -/
theorem lemma_one_nonzero_mean_counterexample :
    let P : Measure (ℝ × ℝ) := (gaussianReal 1 1).prod rademacherMeasure
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      HasLaw X (gaussianReal 1 1) P ∧
      HasLaw Y rademacherMeasure P ∧
      IndepFun X Y P ∧
      ∀ (μ' : ℝ) (v' : ℝ≥0), P.map (fun ω ↦ X ω * Y ω) ≠ gaussianReal μ' v' := by
  intro P X Y
  have hP_rad : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  have hX : HasLaw X (gaussianReal 1 1) P := measurePreserving_fst.hasLaw
  have hY : HasLaw Y rademacherMeasure P := measurePreserving_snd.hasLaw
  have hXY : IndepFun X Y P := indepFun_prod measurable_id measurable_id
  refine ⟨hP, hX, hY, hXY, fun μ' v' hgauss ↦ ?_⟩
  have hcf_zero : charFun (P.map (fun ω ↦ X ω * Y ω)) (Real.pi / 2) = 0 := by
    rw [charFun_apply_real,
      integral_map (φ := fun ω : ℝ × ℝ ↦ X ω * Y ω) (by fun_prop) (by fun_prop)]
    have hint : Integrable
        (fun p : ℝ × ℝ ↦
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I)) P := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [Complex.norm_exp]
    change ∫ p : ℝ × ℝ,
      Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I) ∂P = 0
    rw [integral_prod_symm _ hint]
    have hinner : ∀ y : ℝ,
        (∫ x : ℝ,
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * ((x * y : ℝ) : ℂ) * Complex.I)
            ∂gaussianReal 1 1) =
          Complex.exp ((((Real.pi / 2) * y : ℝ) : ℂ) * Complex.I -
            (((Real.pi / 2) * y : ℝ) : ℂ) ^ 2 / 2) := by
      intro y
      have heq :
          (fun x : ℝ ↦
            Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * ((x * y : ℝ) : ℂ) * Complex.I)) =
            fun x : ℝ ↦
              Complex.exp ((((Real.pi / 2) * y : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
        ext x
        congr 1
        push_cast
        ring
      rw [heq, ← charFun_apply_real, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    simp_rw [hinner]
    have hdir1 :
        Integrable
          (fun y : ℝ ↦
            Complex.exp ((((Real.pi / 2) * y : ℝ) : ℂ) * Complex.I -
              (((Real.pi / 2) * y : ℝ) : ℂ) ^ 2 / 2))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hdirm1 :
        Integrable
          (fun y : ℝ ↦
            Complex.exp ((((Real.pi / 2) * y : ℝ) : ℂ) * Complex.I -
              (((Real.pi / 2) * y : ℝ) : ℂ) ^ 2 / 2))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [rademacherMeasure_def, integral_add_measure hdir1 hdirm1, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, Complex.real_smul, Complex.real_smul]
    have h1 :
        Complex.exp ((((Real.pi / 2) * (1 : ℝ) : ℝ) : ℂ) * Complex.I -
          (((Real.pi / 2) * (1 : ℝ) : ℝ) : ℂ) ^ 2 / 2) =
          Complex.I * Complex.exp (-((Real.pi / 2 : ℂ) ^ 2 / 2)) := by
      rw [sub_eq_add_neg, Complex.exp_add]
      push_cast
      rw [mul_one, Complex.exp_pi_div_two_mul_I]
    have hm1 :
        Complex.exp ((((Real.pi / 2) * (-1 : ℝ) : ℝ) : ℂ) * Complex.I -
          (((Real.pi / 2) * (-1 : ℝ) : ℝ) : ℂ) ^ 2 / 2) =
          (-Complex.I) * Complex.exp (-((Real.pi / 2 : ℂ) ^ 2 / 2)) := by
      rw [sub_eq_add_neg, Complex.exp_add]
      push_cast
      have harg : (Real.pi : ℂ) / 2 * (-1 : ℂ) * Complex.I =
          -((Real.pi : ℂ) / 2 * Complex.I) := by
        ring
      have hsq : ((Real.pi : ℂ) / 2 * (-1 : ℂ)) ^ 2 / 2 = (Real.pi / 2 : ℂ) ^ 2 / 2 := by
        ring
      rw [harg, hsq, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [h1, hm1]
    ring
  have hcf_ne : charFun (gaussianReal μ' v') (Real.pi / 2) ≠ 0 := by
    rw [charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  rw [hgauss] at hcf_zero
  exact hcf_ne hcf_zero

end NonzeroMeanCounterexample

section DivTemperatureCounterexample

/-- Soft codebook assignment with temperature-style division `- (z - Q i) ^ 2 / τ` instead of
inverse-temperature multiplication `- τ * (z - Q i) ^ 2`. -/
noncomputable def softAssignmentDivTemp {M : ℕ} (Q : Fin M → ℝ) (τ z : ℝ) (i : Fin M) : ℝ :=
  Real.exp (-(z - Q i) ^ 2 / τ) / ∑ m : Fin M, Real.exp (-(z - Q m) ^ 2 / τ)

/-- Soft entropy estimator built from `softAssignmentDivTemp` (literal Eq. 7 with
`-|z_j - Q_i|^2 / τ` in `main.tex`, Section III.C). -/
noncomputable def softEntropyDivTemp {M N : ℕ} (Q : Fin M → ℝ) (p : Fin M → ℝ) (τ : ℝ)
    (z : Fin N → ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ i : Fin M, ∑ j : Fin N, softAssignmentDivTemp Q τ (z j) i * Real.log (p i)

private lemma tendsto_softAssignmentDivTemp_two (Q : Fin 2 → ℝ) (z : ℝ) (i : Fin 2) :
    Tendsto (fun τ ↦ softAssignmentDivTemp Q τ z i) atTop (nhds (1 / 2)) := by
  have hterm : ∀ m : Fin 2,
      Tendsto (fun τ ↦ Real.exp (-(z - Q m) ^ 2 / τ)) atTop (nhds 1) := by
    intro m
    have hdiv : Tendsto (fun τ : ℝ ↦ -(z - Q m) ^ 2 / τ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
  have hden :
      Tendsto (fun τ ↦ ∑ m : Fin 2, Real.exp (-(z - Q m) ^ 2 / τ)) atTop (nhds 2) := by
    simp_rw [Fin.sum_univ_two]
    have hsum := (hterm 0).add (hterm 1)
    norm_num at hsum
    exact hsum
  unfold softAssignmentDivTemp
  exact (hterm i).div hden (by norm_num)

/-- For the two-point codebook `Q = ![0, 1]` and four samples `z = ![0, 0, 0, 1]` with unique
nearest codebook indices `iStar = ![0, 0, 0, 1]` and empirical frequencies
`p = empiricalFrequency iStar = ![3 / 4, 1 / 4]`, the `/ τ` soft entropy converges as `τ → +∞`
to `-(1 / 2) * (log (3 / 4) + log (1 / 4))`, which is strictly greater than `discreteEntropy p`. -/
theorem softEntropyDivTemp_counterexample :
    let Q : Fin 2 → ℝ := ![0, 1]
    let z : Fin 4 → ℝ := ![0, 0, 0, 1]
    let iStar : Fin 4 → Fin 2 := ![0, 0, 0, 1]
    let p : Fin 2 → ℝ := empiricalFrequency iStar
    (∀ j, ∀ i ≠ iStar j, (z j - Q (iStar j)) ^ 2 < (z j - Q i) ^ 2) ∧
      Tendsto (fun τ ↦ softEntropyDivTemp Q p τ z) atTop
        (nhds (-(1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)))) ∧
      discreteEntropy p < -(1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)) := by
  intro Q z iStar p
  have hUnique : ∀ j, ∀ i ≠ iStar j, (z j - Q (iStar j)) ^ 2 < (z j - Q i) ^ 2 := by
    intro j i hi
    fin_cases j <;> fin_cases i <;> simp_all [Q, z, iStar]
  have hp0 : p 0 = 3 / 4 := by
    simp only [p, empiricalFrequency_def]
    have hcard : (Finset.univ.filter (fun j : Fin 4 ↦ iStar j = 0)).card = 3 := by
      decide
    rw [hcard]
    norm_num
  have hp1 : p 1 = 1 / 4 := by
    simp only [p, empiricalFrequency_def]
    have hcard : (Finset.univ.filter (fun j : Fin 4 ↦ iStar j = 1)).card = 1 := by
      decide
    rw [hcard]
    norm_num
  have hlim :
      Tendsto (fun τ ↦ softEntropyDivTemp Q p τ z) atTop
        (nhds (-(1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)))) := by
    have hterm : ∀ i : Fin 2, ∀ j : Fin 4,
        Tendsto (fun τ ↦ softAssignmentDivTemp Q τ (z j) i * Real.log (p i)) atTop
          (nhds ((1 / 2 : ℝ) * Real.log (p i))) := fun i j ↦
      (tendsto_softAssignmentDivTemp_two Q (z j) i).mul_const _
    have hinner : ∀ i : Fin 2,
        Tendsto (fun τ ↦ ∑ j : Fin 4, softAssignmentDivTemp Q τ (z j) i * Real.log (p i)) atTop
          (nhds (2 * Real.log (p i))) := by
      intro i
      simp_rw [Fin.sum_univ_four]
      have h4 := (((hterm i 0).add (hterm i 1)).add (hterm i 2)).add (hterm i 3)
      have heq :
          (1 / 2 : ℝ) * Real.log (p i) + (1 / 2 : ℝ) * Real.log (p i) +
            (1 / 2 : ℝ) * Real.log (p i) + (1 / 2 : ℝ) * Real.log (p i) =
            2 * Real.log (p i) := by
        ring
      rwa [heq] at h4
    have houter :
        Tendsto
          (fun τ ↦ -(1 / (4 : ℝ)) *
            ∑ i : Fin 2, ∑ j : Fin 4, softAssignmentDivTemp Q τ (z j) i * Real.log (p i))
          atTop
          (nhds (-(1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)))) := by
      simp_rw [Fin.sum_univ_two]
      have h2 := ((hinner 0).add (hinner 1)).const_mul (-(1 / (4 : ℝ)))
      have heq :
          -(1 / (4 : ℝ)) * (2 * Real.log (p 0) + 2 * Real.log (p 1)) =
            -(1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)) := by
        rw [hp0, hp1]
        ring
      rwa [heq] at h2
    refine houter.congr' ?_
    exact Filter.Eventually.of_forall fun τ ↦ by simp [softEntropyDivTemp]
  have hlt : discreteEntropy p < -(1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)) := by
    rw [discreteEntropy_def, Fin.sum_univ_two, hp0, hp1]
    have hlog : Real.log (1 / 4) < Real.log (3 / 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨hUnique, hlim, hlt⟩

end DivTemperatureCounterexample

end Papers.arxiv_2110_09541

end
