/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2508_03820.Defs

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Projected Gradient Estimators, Pointwise Descent, and Filtered Conditioning

Core projected-step and conditional-expectation descent machinery shared across all
`Bernoulli-LoRA` methods in `arXiv:2508.03820v1`:

- Projected estimator `projEstimator` and Bernoulli-LoRA step `bernoulliLoraStep`, Bernoulli coin
  laws `bernoulliBoolMeasure`, and norm / measurability / `L²` preservation lemmas.
- Smoothness integrability bridge (`integrable_sub_of_hasLipschitzGrad`) and `L²` stability of
  one projected step (`matMemLpTwo_bernoulliLoraStep`).
- Pointwise expectation bounds for `projEstimator` (`lambdaMinP` inner-product lower bound and
  `lambdaMaxP` second-moment upper bound), and the pointwise PAGE-style three-term descent lemma
  (`integral_descent_lemma_page_pointwise`).
- Filtered almost-sure conditional-expectation and unconditional integral descent lemmas via
  `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`:
  `condExp_bernoulliLora_descent_ae_le`, `integral_bernoulliLora_descent_le`, and automatic `L²`
  lifting (`matMemLpTwo_comp_of_indep_abc`).

## Source correspondence

Corresponds to Sections 6–7 and Appendix C.3 (`\label{eq:general_update_form}`,
`\label{eq:projected_estimator_form}`, `\label{lem:descent_lemma_page}`) of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`).

## Formalization notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section ProjStep

open scoped Matrix.Norms.Frobenius

/-- Projected gradient estimator `\hat{G}^t` (`\label{eq:projected_estimator_form}`):
`leftProj B * G` when `c = true` and `G * rightProj A` when `c = false`. -/
def projEstimator {m n r : ℕ} (c : Bool) (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  if c then leftProj B * G else G * rightProj A

theorem projEstimator_def {m n r : ℕ} (c : Bool) (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    projEstimator c B A G = if c then leftProj B * G else G * rightProj A :=
  rfl

@[simp, grind =]
theorem projEstimator_true {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    projEstimator true B A G = leftProj B * G :=
  rfl

@[simp, grind =]
theorem projEstimator_false {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    projEstimator false B A G = G * rightProj A :=
  rfl

/-- Single projected Bernoulli-LoRA step `W - γ • projEstimator c B A G`
(`\label{eq:general_update_form}`). -/
def bernoulliLoraStep {m n r : ℕ} (γ : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (c : Bool)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  W - γ • projEstimator c B A G

theorem bernoulliLoraStep_def {m n r : ℕ} (γ : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (c : Bool)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    bernoulliLoraStep γ W c B A G = W - γ • projEstimator c B A G :=
  rfl

private lemma measurable_matMul {α : Type*} [MeasurableSpace α] {m k n : ℕ}
    {f : α → Matrix (Fin m) (Fin k) ℝ} {g : α → Matrix (Fin k) (Fin n) ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable (fun x ↦ ∑ t : Fin k, f x i t * g x t j)
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hf_t : Measurable (fun x ↦ f x i t) := (Matrix.measurable_apply (i := i) (j := t)).comp hf
  have hg_t : Measurable (fun x ↦ g x t j) := (Matrix.measurable_apply (i := t) (j := j)).comp hg
  exact hf_t.mul hg_t

private lemma measurable_matSub {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {f g : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x - g x) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hf).sub
    ((Matrix.measurable_apply (i := i) (j := j)).comp hg)

private lemma measurable_matSmul {α : Type*} [MeasurableSpace α] {m n : ℕ} (c : ℝ)
    {f : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ c • f x) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp hf)

@[fun_prop]
theorem measurable_projEstimator {m n r : ℕ} :
    Measurable (fun x : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ ↦ projEstimator x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have h1 : Measurable (fun x : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ ↦ leftProj x.2.1 * x.2.2.2) :=
    measurable_matMul ((measurable_leftProj m r).comp measurable_snd.fst) measurable_snd.snd.snd
  have h2 : Measurable (fun x : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ×
      Matrix (Fin m) (Fin n) ℝ ↦ x.2.2.2 * rightProj x.2.2.1) :=
    measurable_matMul measurable_snd.snd.snd
      ((measurable_rightProj r n).comp measurable_snd.snd.fst)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) h1 h2

@[fun_prop]
theorem measurable_bernoulliLoraStep {m n r : ℕ} (γ : ℝ) :
    Measurable (fun x : Matrix (Fin m) (Fin n) ℝ ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ ↦
      bernoulliLoraStep γ x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2) := by
  have hp : Measurable (fun x : Matrix (Fin m) (Fin n) ℝ ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ ↦
      projEstimator x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2) :=
    measurable_projEstimator.comp
      (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.fst.prodMk
        (measurable_snd.fst.snd.snd.prodMk measurable_snd.snd)))
  exact measurable_matSub measurable_fst (measurable_matSmul γ hp)

theorem norm_projEstimator_le {m n r : ℕ} (c : Bool) (B : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin n) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    ‖projEstimator c B A G‖ ≤ ‖G‖ := by
  cases c
  · simpa only [projEstimator_false] using norm_mul_rightProj_le A G
  · simpa only [projEstimator_true] using norm_leftProj_mul_le B G

theorem norm_bernoulliLoraStep_le {m n r : ℕ} (γ : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) (c : Bool)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    ‖bernoulliLoraStep γ W c B A G‖ ≤ ‖W‖ + |γ| * ‖G‖ := by
  rw [bernoulliLoraStep_def]
  calc
    ‖W - γ • projEstimator c B A G‖ ≤ ‖W‖ + ‖γ • projEstimator c B A G‖ := norm_sub_le _ _
    _ = ‖W‖ + |γ| * ‖projEstimator c B A G‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖W‖ + |γ| * ‖G‖ := by gcongr; exact norm_projEstimator_le c B A G

/-- Bernoulli distribution on `Bool` assigning probability `p ∈ [0, 1]` to `true` and `1 - p` to
`false`. -/
def bernoulliBoolMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

/-- Probability measure instance for `bernoulliBoolMeasure`. -/
instance isProbabilityMeasure_bernoulliBoolMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p hp0 hp1) := by
  rw [bernoulliBoolMeasure]
  infer_instance

@[simp]
theorem integral_bernoulliBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → E) :
    ∫ c, f c ∂(bernoulliBoolMeasure p hp0 hp1) = p • f true + (1 - p) • f false := by
  rw [bernoulliBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]

theorem map_eq_bernoulliBoolMeasure_of_real_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → Bool} (hc : Measurable c)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : P.real {ω | c ω = true} = p) :
    P.map c = bernoulliBoolMeasure p hp0 hp1 := by
  have hm_t : MeasurableSet {ω | c ω = true} := hc (measurableSet_singleton true)
  have hP_t : P {ω | c ω = true} = ENNReal.ofReal p := by
    rw [← hp, ofReal_measureReal]
  have hP_f : P {ω | c ω = false} = ENNReal.ofReal (1 - p) := by
    have hcomp : {ω | c ω = false} = {ω | c ω = true}ᶜ := by
      ext ω; cases c ω <;> simp
    rw [hcomp, measure_compl hm_t (measure_ne_top P _), measure_univ, hP_t,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0]
  let q : unitInterval := ⟨p, hp0, hp1⟩
  refine ProbabilityTheory.eq_bernoulliMeasure (μ := P.map c) (x := true) (y := false)
    (p := q) ?_ ?_ ?_ ?_
  · intro s _ hts hfs
    have huniv : s = Set.univ := by ext b; cases b <;> simp [hts, hfs]
    rw [huniv, Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro s hs hts hfs
    have hsing : s = {true} := by ext b; cases b <;> simp [hts, hfs]
    rw [hsing, Measure.map_apply hc (measurableSet_singleton true)]
    change P {ω | c ω = true} = ((unitInterval.toNNReal q : ℝ≥0) : ℝ≥0∞)
    rw [hP_t, ENNReal.coe_nnreal_eq]
    congr 1
  · intro s hs hts hfs
    have hsing : s = {false} := by ext b; cases b <;> simp [hts, hfs]
    rw [hsing, Measure.map_apply hc (measurableSet_singleton false)]
    change P {ω | c ω = false} = ((unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0) : ℝ≥0∞)
    rw [hP_f, ENNReal.coe_nnreal_eq]
    congr 1
  · intro s _ hts hfs
    have hemp : s = ∅ := by ext b; cases b <;> simp [hts, hfs]
    simp [hemp]

end ProjStep

section SmoothAndIntegrabilityHelpers

open scoped Matrix.Norms.Frobenius

theorem inner_eq_half_norm_sq_add_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U V : E) :
    ⟪U, V⟫_ℝ = (‖U‖ ^ 2 + ‖V‖ ^ 2 - ‖U - V‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real U V
  linarith

theorem abs_sub_le_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {grad : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (W : E) :
    |f W - f 0| ≤ ‖grad 0‖ * ‖W‖ + L / 2 * ‖W‖ ^ 2 := by
  have hs := hsmooth.abs_sub_sub_inner_le 0 W
  rw [sub_zero] at hs
  have htri : |f W - f 0| - |⟪grad 0, W⟫_ℝ| ≤ |f W - f 0 - ⟪grad 0, W⟫_ℝ| := by
    have := abs_sub_abs_le_abs_sub (f W - f 0) ⟪grad 0, W⟫_ℝ
    linarith
  have hcs : |⟪grad 0, W⟫_ℝ| ≤ ‖grad 0‖ * ‖W‖ := abs_real_inner_le_norm (grad 0) W
  linarith

private lemma continuous_eucl_of_hasLipschitzGrad {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) :
    Continuous (f ∘ (matToEucl m n).symm) ∧
      Continuous (matToEucl m n ∘ grad ∘ (matToEucl m n).symm) := by
  let fE : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := f ∘ (matToEucl m n).symm
  let gE : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin n) :=
    matToEucl m n ∘ grad ∘ (matToEucl m n).symm
  have hfE_cont : Continuous fE := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let c := ‖grad ((matToEucl m n).symm x)‖ + (L + 1) / 2
    have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _)
      (div_pos (add_pos_of_nonneg_of_pos hsmooth.nonneg zero_lt_one) zero_lt_two)
    refine ⟨min 1 (ε / (2 * c)), lt_min one_pos (div_pos hε (mul_pos zero_lt_two hc)),
      fun y hy ↦ ?_⟩
    have hxy : ‖(matToEucl m n).symm y - (matToEucl m n).symm x‖ = ‖y - x‖ := by
      rw [← norm_matToEucl, map_sub, (matToEucl m n).apply_symm_apply,
        (matToEucl m n).apply_symm_apply]
    have hlt1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hlt2 : ‖y - x‖ < ε / (2 * c) := lt_of_lt_of_le hy (min_le_right _ _)
    have hs := hsmooth.abs_sub_sub_inner_le ((matToEucl m n).symm x) ((matToEucl m n).symm y)
    have hcs : |⟪grad ((matToEucl m n).symm x),
        (matToEucl m n).symm y - (matToEucl m n).symm x⟫_ℝ| ≤
        ‖grad ((matToEucl m n).symm x)‖ * ‖y - x‖ := by
      simpa only [hxy] using abs_real_inner_le_norm (grad ((matToEucl m n).symm x))
        ((matToEucl m n).symm y - (matToEucl m n).symm x)
    have htri : |f ((matToEucl m n).symm y) - f ((matToEucl m n).symm x)| ≤
        |f ((matToEucl m n).symm y) - f ((matToEucl m n).symm x) -
          ⟪grad ((matToEucl m n).symm x),
            (matToEucl m n).symm y - (matToEucl m n).symm x⟫_ℝ| +
        |⟪grad ((matToEucl m n).symm x),
          (matToEucl m n).symm y - (matToEucl m n).symm x⟫_ℝ| := by
      simpa only [sub_add_cancel] using abs_add_le
        (f ((matToEucl m n).symm y) - f ((matToEucl m n).symm x) -
          ⟪grad ((matToEucl m n).symm x),
            (matToEucl m n).symm y - (matToEucl m n).symm x⟫_ℝ)
        ⟪grad ((matToEucl m n).symm x),
          (matToEucl m n).symm y - (matToEucl m n).symm x⟫_ℝ
    have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by nlinarith [norm_nonneg (y - x), hlt1]
    have hbound : |f ((matToEucl m n).symm y) - f ((matToEucl m n).symm x)| ≤ c * ‖y - x‖ := by
      rw [hxy] at hs
      have hL0 : 0 ≤ L := hsmooth.nonneg
      calc
        |f ((matToEucl m n).symm y) - f ((matToEucl m n).symm x)|
            ≤ L / 2 * ‖y - x‖ ^ 2 + ‖grad ((matToEucl m n).symm x)‖ * ‖y - x‖ := by linarith
        _ ≤ (L + 1) / 2 * ‖y - x‖ + ‖grad ((matToEucl m n).symm x)‖ * ‖y - x‖ := by
              gcongr; linarith
        _ = c * ‖y - x‖ := by simp only [c]; ring
    have hc2 : c * ‖y - x‖ < ε / 2 := by
      calc
        c * ‖y - x‖ < c * (ε / (2 * c)) := mul_lt_mul_of_pos_left hlt2 hc
        _ = ε / 2 := by field_simp [hc.ne']
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hbound (by linarith)
  have hgE_cont : Continuous gE := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith [hsmooth.nonneg]), fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    dsimp only [gE, Function.comp_apply]
    rw [← map_sub, norm_matToEucl]
    have hlip := hsmooth.lipschitz ((matToEucl m n).symm y) ((matToEucl m n).symm x)
    have hxy : ‖(matToEucl m n).symm y - (matToEucl m n).symm x‖ = ‖y - x‖ := by
      rw [← norm_matToEucl, map_sub, (matToEucl m n).apply_symm_apply,
        (matToEucl m n).apply_symm_apply]
    rw [hxy] at hlip
    have hL1 : 0 < L + 1 := by linarith [hsmooth.nonneg]
    calc
      ‖grad ((matToEucl m n).symm y) - grad ((matToEucl m n).symm x)‖
          ≤ L * ‖y - x‖ := hlip
      _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy hL1
      _ = ε := mul_div_cancel₀ _ hL1.ne'
  exact ⟨hfE_cont, hgE_cont⟩

theorem measurable_of_hasLipschitzGrad {m n : ℕ} {L : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) :
    Measurable f ∧ Measurable grad := by
  obtain ⟨hfE, hgE⟩ := continuous_eucl_of_hasLipschitzGrad hsmooth
  have hf : f = (f ∘ (matToEucl m n).symm) ∘ matToEucl m n := by
    funext W; simp
  have hg : grad = (matToEucl m n).symm ∘
      (matToEucl m n ∘ grad ∘ (matToEucl m n).symm) ∘ matToEucl m n := by
    funext W; simp
  refine ⟨?_, ?_⟩
  · rw [hf]; exact hfE.measurable.comp (measurable_matToEucl m n)
  · rw [hg]; exact (measurable_matToEucl_symm m n).comp
      (hgE.measurable.comp (measurable_matToEucl m n))

theorem integrable_sub_of_hasLipschitzGrad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n : ℕ} {L fStar : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hW : MatMemLpTwo W P) :
    Integrable (fun ω ↦ f (W ω) - fStar) P ∧ MatMemLpTwo (fun ω ↦ grad (W ω)) P := by
  let fE : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := f ∘ (matToEucl m n).symm
  let gE : EuclideanSpace ℝ (Fin m × Fin n) → EuclideanSpace ℝ (Fin m × Fin n) :=
    matToEucl m n ∘ grad ∘ (matToEucl m n).symm
  let wE : Ω → EuclideanSpace ℝ (Fin m × Fin n) := fun ω ↦ matToEucl m n (W ω)
  have hwE : MemLp wE 2 P := matMemLpTwo_iff_memLp_matToEucl.mp hW
  obtain ⟨hfE_cont, hgE_cont⟩ := continuous_eucl_of_hasLipschitzGrad hsmooth
  have hf_meas : AEStronglyMeasurable (fun ω ↦ f (W ω) - fStar) P := by
    have hcomp : (fun ω ↦ f (W ω) - fStar) = fun ω ↦ fE (wE ω) - fStar := by
      funext ω; simp [fE, wE]
    rw [hcomp]
    exact (hfE_cont.comp_aestronglyMeasurable hwE.aestronglyMeasurable).sub
      aestronglyMeasurable_const
  have hw_sq_int : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := hW.integrable_norm_sq
  have hf_dom : Integrable (fun ω ↦ (f 0 - fStar + ‖grad 0‖ ^ 2 / 2) +
      ((L + 1) / 2) * ‖W ω‖ ^ 2) P :=
    (integrable_const _).add (hw_sq_int.const_mul _)
  have hf_int : Integrable (fun ω ↦ f (W ω) - fStar) P := by
    refine hf_dom.mono' hf_meas (ae_of_all P fun ω ↦ ?_)
    have h0 := hlow (W ω)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h0)]
    have hs := abs_sub_le_of_hasLipschitzGrad hsmooth (W ω)
    have hcs : ‖grad 0‖ * ‖W ω‖ ≤ ‖grad 0‖ ^ 2 / 2 + 1 / 2 * ‖W ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖grad 0‖ - ‖W ω‖)]
    linarith [(le_abs_self (f (W ω) - f 0))]
  have hg_mem : MatMemLpTwo (fun ω ↦ grad (W ω)) P := by
    rw [matMemLpTwo_iff_memLp_matToEucl]
    have hcomp : (fun ω ↦ matToEucl m n (grad (W ω))) = fun ω ↦ gE (wE ω) := by
      funext ω; simp [gE, wE]
    rw [hcomp]
    have hg_meas : AEStronglyMeasurable (fun ω ↦ gE (wE ω)) P :=
      hgE_cont.comp_aestronglyMeasurable hwE.aestronglyMeasurable
    have hdom : MemLp (fun ω ↦ ‖grad 0‖ + L * ‖wE ω‖) 2 P :=
      (memLp_const ‖grad 0‖).add (hwE.norm.const_mul L)
    refine hdom.mono hg_meas (ae_of_all P fun ω ↦ ?_)
    have hng : ‖gE (wE ω)‖ = ‖grad (W ω)‖ := by
      simp [gE, wE, norm_matToEucl]
    have hL0 : 0 ≤ L := hsmooth.nonneg
    rw [hng, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _)))]
    calc
      ‖grad (W ω)‖ = ‖(grad (W ω) - grad 0) + grad 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖grad (W ω) - grad 0‖ + ‖grad 0‖ := norm_add_le _ _
      _ ≤ L * ‖W ω - 0‖ + ‖grad 0‖ := by gcongr; exact hsmooth.lipschitz (W ω) 0
      _ = ‖grad 0‖ + L * ‖wE ω‖ := by rw [sub_zero, ← norm_matToEucl]; ring
  exact ⟨hf_int, hg_mem⟩

theorem matMemLpTwo_bernoulliLoraStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n r : ℕ} (γ : ℝ)
    {W : Ω → Matrix (Fin m) (Fin n) ℝ} (hW : MatMemLpTwo W P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (hG : MatMemLpTwo G P) :
    MatMemLpTwo (fun ω ↦ bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω)) P := by
  have hWG : MemLp (fun ω ↦ ‖matToEucl m n (W ω)‖ + |γ| * ‖matToEucl m n (G ω)‖) 2 P :=
    (matMemLpTwo_iff_memLp_matToEucl.mp hW).norm.add
      ((matMemLpTwo_iff_memLp_matToEucl.mp hG).norm.const_mul |γ|)
  rw [matMemLpTwo_iff_memLp_matToEucl]
  have hW_ae : AEStronglyMeasurable (fun ω ↦ matToEucl m n (W ω)) P :=
    (matMemLpTwo_iff_memLp_matToEucl.mp hW).aestronglyMeasurable
  have hG_ae : AEStronglyMeasurable (fun ω ↦ matToEucl m n (G ω)) P :=
    (matMemLpTwo_iff_memLp_matToEucl.mp hG).aestronglyMeasurable
  let Φ : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin n) →
      EuclideanSpace ℝ (Fin m × Fin n) :=
    fun x ↦ matToEucl m n (bernoulliLoraStep γ ((matToEucl m n).symm x.2.2.2.1) x.1
      x.2.1 x.2.2.1 ((matToEucl m n).symm x.2.2.2.2))
  have hΦ_meas : Measurable Φ := by
    have hm1 : Measurable (fun x : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin n) ↦
        (matToEucl m n).symm x.2.2.2.1) :=
      (measurable_matToEucl_symm m n).comp measurable_snd.snd.snd.fst
    have hm2 : Measurable (fun x : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ×
        EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m × Fin n) ↦
        (matToEucl m n).symm x.2.2.2.2) :=
      (measurable_matToEucl_symm m n).comp measurable_snd.snd.snd.snd
    have h1 := hm1.prodMk
      ((measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk hm2)
    exact (measurable_matToEucl m n).comp ((measurable_bernoulliLoraStep γ).comp h1)
  have hae : AEStronglyMeasurable
      (fun ω ↦ matToEucl m n (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω))) P := by
    have hcomp :
        (fun ω ↦ matToEucl m n (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω))) =
        fun ω ↦ Φ (c ω, B ω, A ω, matToEucl m n (W ω), matToEucl m n (G ω)) := by
      funext ω
      simp [Φ, (matToEucl m n).symm_apply_apply]
    rw [hcomp]
    exact (hΦ_meas.comp_aemeasurable
      (hc.aemeasurable.prodMk (hB.aemeasurable.prodMk (hA.aemeasurable.prodMk
        (hW_ae.aemeasurable.prodMk hG_ae.aemeasurable))))).aestronglyMeasurable
  refine hWG.mono hae (ae_of_all P fun ω ↦ ?_)
  rw [norm_matToEucl, Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
  calc
    ‖bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω)‖
        ≤ ‖W ω‖ + |γ| * ‖G ω‖ := norm_bernoulliLoraStep_le γ (W ω) (c ω) (B ω) (A ω) (G ω)
    _ = ‖matToEucl m n (W ω)‖ + |γ| * ‖matToEucl m n (G ω)‖ := by
          rw [norm_matToEucl, norm_matToEucl]

end SmoothAndIntegrabilityHelpers

section PointwiseDescent

open scoped Matrix.Norms.Frobenius

private lemma integrable_leftProj_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    MatIntegrable (fun ω ↦ leftProj (B ω) * G) P := fun i j ↦ by
  have hm : Measurable (fun ω ↦ (leftProj (B ω) * G) i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp
      (measurable_matMul ((measurable_leftProj m r).comp hB) measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable ‖G‖ (ae_of_all P fun ω ↦ ?_)
  exact (Matrix.norm_apply_le_frobenius_norm _ i j).trans (norm_leftProj_mul_le (B ω) G)

private lemma integrable_mul_rightProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    MatIntegrable (fun ω ↦ G * rightProj (A ω)) P := fun i j ↦ by
  have hm : Measurable (fun ω ↦ (G * rightProj (A ω)) i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp
      (measurable_matMul measurable_const ((measurable_rightProj r n).comp hA))
  refine Integrable.of_bound hm.aestronglyMeasurable ‖G‖ (ae_of_all P fun ω ↦ ?_)
  exact (Matrix.norm_apply_le_frobenius_norm _ i j).trans (norm_mul_rightProj_le (A ω) G)

theorem matIntegral_leftProj_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    matIntegral (fun ω ↦ leftProj (B ω) * G) P = matIntegral (fun ω ↦ leftProj (B ω)) P * G :=
  matIntegral_mul_const (matIntegrable_leftProj hB) G

theorem matIntegral_mul_rightProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    matIntegral (fun ω ↦ G * rightProj (A ω)) P =
      G * matIntegral (fun ω ↦ rightProj (A ω)) P :=
  matIntegral_const_mul G (matIntegrable_rightProj hA)

theorem integral_inner_leftProj_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ⟪U, leftProj (B ω) * V⟫_ℝ ∂P = ⟪U, matIntegral (fun ω ↦ leftProj (B ω)) P * V⟫_ℝ := by
  rw [integral_inner_left_matIntegral U (integrable_leftProj_mul hB V),
    matIntegral_leftProj_mul hB V]

theorem integral_inner_mul_rightProj_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ⟪U, V * rightProj (A ω)⟫_ℝ ∂P =
      ⟪U, V * matIntegral (fun ω ↦ rightProj (A ω)) P⟫_ℝ := by
  rw [integral_inner_left_matIntegral U (integrable_mul_rightProj hA V),
    matIntegral_mul_rightProj hA V]

theorem integral_norm_sq_leftProj_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖leftProj (B ω) * V‖ ^ 2 ∂P = ⟪V, matIntegral (fun ω ↦ leftProj (B ω)) P * V⟫_ℝ := by
  have heq : (fun ω ↦ ‖leftProj (B ω) * V‖ ^ 2) = fun ω ↦ ⟪V, leftProj (B ω) * V⟫_ℝ :=
    funext fun ω ↦ norm_leftProj_mul_sq (B ω) V
  rw [heq, integral_inner_leftProj_mul_eq hB V V]

theorem integral_norm_sq_mul_rightProj_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖V * rightProj (A ω)‖ ^ 2 ∂P = ⟪V, V * matIntegral (fun ω ↦ rightProj (A ω)) P⟫_ℝ := by
  have heq : (fun ω ↦ ‖V * rightProj (A ω)‖ ^ 2) = fun ω ↦ ⟪V, V * rightProj (A ω)⟫_ℝ :=
    funext fun ω ↦ norm_mul_rightProj_sq (A ω) V
  rw [heq, integral_inner_mul_rightProj_eq hA V V]

private lemma integrable_inner_leftProj_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun ω ↦ ⟪U, leftProj (B ω) * V⟫_ℝ) P := by
  have hmeas_eq : (fun ω ↦ ⟪U, leftProj (B ω) * V⟫_ℝ) =
      fun ω ↦ (innerSL ℝ (matToEucl m n U)) (matToEucl m n (leftProj (B ω) * V)) :=
    funext fun ω ↦ (inner_matToEucl U (leftProj (B ω) * V)).symm
  have hm' : AEStronglyMeasurable (fun ω ↦ ⟪U, leftProj (B ω) * V⟫_ℝ) P := by
    rw [hmeas_eq]
    exact ((innerSL ℝ (matToEucl m n U)).continuous.measurable.comp
      ((measurable_matToEucl m n).comp (measurable_matMul
        ((measurable_leftProj m r).comp hB) measurable_const))).aestronglyMeasurable
  refine Integrable.of_bound hm' (‖U‖ * ‖V‖) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm U (leftProj (B ω) * V)).trans
    (mul_le_mul_of_nonneg_left (norm_leftProj_mul_le (B ω) V) (norm_nonneg U))

private lemma integrable_inner_mul_rightProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun ω ↦ ⟪U, V * rightProj (A ω)⟫_ℝ) P := by
  have hmeas_eq : (fun ω ↦ ⟪U, V * rightProj (A ω)⟫_ℝ) =
      fun ω ↦ (innerSL ℝ (matToEucl m n U)) (matToEucl m n (V * rightProj (A ω))) :=
    funext fun ω ↦ (inner_matToEucl U (V * rightProj (A ω))).symm
  have hm' : AEStronglyMeasurable (fun ω ↦ ⟪U, V * rightProj (A ω)⟫_ℝ) P := by
    rw [hmeas_eq]
    exact ((innerSL ℝ (matToEucl m n U)).continuous.measurable.comp
      ((measurable_matToEucl m n).comp (measurable_matMul measurable_const
        ((measurable_rightProj r n).comp hA)))).aestronglyMeasurable
  refine Integrable.of_bound hm' (‖U‖ * ‖V‖) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm U (V * rightProj (A ω))).trans
    (mul_le_mul_of_nonneg_left (norm_mul_rightProj_le (A ω) V) (norm_nonneg U))

private lemma integral_bernoulli_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mB mA : Type*} [MeasurableSpace mB] [MeasurableSpace mA]
    {c : Ω → Bool} (hc : Measurable c) {B : Ω → mB} (hB : Measurable B)
    {A : Ω → mA} (hA : Measurable A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    {fB : mB → ℝ} (hfB_m : AEStronglyMeasurable fB (P.map B)) (hfB_i : Integrable (fB ∘ B) P)
    {fA : mA → ℝ} (hfA_m : AEStronglyMeasurable fA (P.map A)) (hfA_i : Integrable (fA ∘ A) P) :
    ∫ ω, (if c ω then fB (B ω) else fA (A ω)) ∂P =
      p * (∫ ω, fB (B ω) ∂P) + (1 - p) * (∫ ω, fA (A ω) ∂P) := by
  let iT : Bool → ℝ := fun b ↦ if b then 1 else 0
  let iF : Bool → ℝ := fun b ↦ if b then 0 else 1
  have hiT_meas : Measurable iT :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hiF_meas : Measurable iF :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hsum_fn : (fun ω ↦ if c ω then fB (B ω) else fA (A ω)) =
      fun ω ↦ iT (c ω) * fB (B ω) + iF (c ω) * fA (A ω) := by
    funext ω; cases c ω <;> simp [iT, iF]
  have h1 : Integrable (fun ω ↦ iT (c ω) * fB (B ω)) P := by
    refine hfB_i.norm.mono ((hiT_meas.comp hc).aestronglyMeasurable.mul hfB_i.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    cases c ω <;> simp [iT]
  have h2 : Integrable (fun ω ↦ iF (c ω) * fA (A ω)) P := by
    refine hfA_i.norm.mono ((hiF_meas.comp hc).aestronglyMeasurable.mul hfA_i.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    cases c ω <;> simp [iF]
  have hcT : ∫ ω, iT (c ω) ∂P = p := by
    have hmap := integral_map (μ := P) hc.aemeasurable
      hiT_meas.stronglyMeasurable.aestronglyMeasurable
    change ∫ b, iT b ∂(P.map c) = ∫ ω, iT (c ω) ∂P at hmap
    rw [← hmap, hpc, integral_bernoulliBoolMeasure]
    simp [iT]
  have hcF : ∫ ω, iF (c ω) ∂P = 1 - p := by
    have hmap := integral_map (μ := P) hc.aemeasurable
      hiF_meas.stronglyMeasurable.aestronglyMeasurable
    change ∫ b, iF b ∂(P.map c) = ∫ ω, iF (c ω) ∂P at hmap
    rw [← hmap, hpc, integral_bernoulliBoolMeasure]
    simp [iF]
  have heq1 : ∫ ω, iT (c ω) * fB (B ω) ∂P = (∫ ω, iT (c ω) ∂P) * (∫ ω, fB (B ω) ∂P) := by
    simpa [Function.comp_def] using hcB.integral_fun_comp_mul_comp hc.aemeasurable hB.aemeasurable
      hiT_meas.stronglyMeasurable.aestronglyMeasurable hfB_m
  have heq2 : ∫ ω, iF (c ω) * fA (A ω) ∂P = (∫ ω, iF (c ω) ∂P) * (∫ ω, fA (A ω) ∂P) := by
    simpa [Function.comp_def] using hcA.integral_fun_comp_mul_comp hc.aemeasurable hA.aemeasurable
      hiF_meas.stronglyMeasurable.aestronglyMeasurable hfA_m
  rw [hsum_fn, integral_add h1 h2, heq1, heq2, hcT, hcF]

theorem integral_inner_projEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n r : ℕ} {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ⟪U, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ ∂P =
      p * ⟪U, matIntegral (fun ω ↦ leftProj (B ω)) P * V⟫_ℝ +
        (1 - p) * ⟪U, V * matIntegral (fun ω ↦ rightProj (A ω)) P⟫_ℝ := by
  let fB : Matrix (Fin m) (Fin r) ℝ → ℝ := fun B₀ ↦ ⟪U, leftProj B₀ * V⟫_ℝ
  let fA : Matrix (Fin r) (Fin n) ℝ → ℝ := fun A₀ ↦ ⟪U, V * rightProj A₀⟫_ℝ
  have hfB_m : Measurable fB := by
    have hcomp : fB = fun B₀ ↦ (innerSL ℝ (matToEucl m n U))
        (matToEucl m n (leftProj B₀ * V)) := by
      funext B₀; exact (inner_matToEucl U (leftProj B₀ * V)).symm
    rw [hcomp]
    exact (innerSL ℝ (matToEucl m n U)).continuous.measurable.comp
      ((measurable_matToEucl m n).comp
        (measurable_matMul (measurable_leftProj m r) measurable_const))
  have hfA_m : Measurable fA := by
    have hcomp : fA = fun A₀ ↦ (innerSL ℝ (matToEucl m n U))
        (matToEucl m n (V * rightProj A₀)) := by
      funext A₀; exact (inner_matToEucl U (V * rightProj A₀)).symm
    rw [hcomp]
    exact (innerSL ℝ (matToEucl m n U)).continuous.measurable.comp
      ((measurable_matToEucl m n).comp
        (measurable_matMul measurable_const (measurable_rightProj r n)))
  have hsplit : (fun ω ↦ ⟪U, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ) =
      fun ω ↦ if c ω then fB (B ω) else fA (A ω) := by
    funext ω; cases c ω <;> simp [projEstimator_def, fB, fA]
  rw [hsplit, integral_bernoulli_split hc hB hA hp0 hp1 hpc hcB hcA
    hfB_m.stronglyMeasurable.aestronglyMeasurable (integrable_inner_leftProj_mul hB U V)
    hfA_m.stronglyMeasurable.aestronglyMeasurable (integrable_inner_mul_rightProj hA U V),
    integral_inner_leftProj_mul_eq hB U V, integral_inner_mul_rightProj_eq hA U V]

theorem integral_norm_sq_projEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n r : ℕ} {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2 ∂P =
      p * ⟪V, matIntegral (fun ω ↦ leftProj (B ω)) P * V⟫_ℝ +
        (1 - p) * ⟪V, V * matIntegral (fun ω ↦ rightProj (A ω)) P⟫_ℝ := by
  have heq : (fun ω ↦ ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2) =
      fun ω ↦ ⟪V, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ := by
    funext ω
    cases c ω
    · simp only [projEstimator_false, norm_mul_rightProj_sq]
    · simp only [projEstimator_true, norm_leftProj_mul_sq]
  rw [heq]
  exact integral_inner_projEstimator hc hB hA hp0 hp1 hpc hcB hcA V V

theorem integrable_norm_sq_projEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun ω ↦ ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2) P := by
  have hm : Measurable (fun ω ↦ ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2) := by
    have hcomp : (fun ω ↦ ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2) =
        fun ω ↦ ‖matToEucl m n (projEstimator (c ω) (B ω) (A ω) V)‖ ^ 2 := by
      funext ω; rw [norm_matToEucl]
    rw [hcomp]
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp ?_)
    exact measurable_projEstimator.comp (hc.prodMk (hB.prodMk (hA.prodMk measurable_const)))
  refine Integrable.of_bound hm.aestronglyMeasurable (‖V‖ ^ 2) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_projEstimator_le (c ω) (B ω) (A ω) V) 2

theorem integrable_inner_projEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n r : ℕ} {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun ω ↦ ⟪U, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ) P := by
  have hcomp : (fun ω ↦ ⟪U, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ) =
      fun ω ↦ ⟪matToEucl m n U, matToEucl m n (projEstimator (c ω) (B ω) (A ω) V)⟫_ℝ :=
    funext fun ω ↦ (inner_matToEucl U _).symm
  have hm : Measurable (fun ω ↦ ⟪U, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ) := by
    rw [hcomp]
    exact (innerSL ℝ (matToEucl m n U)).continuous.measurable.comp
      ((measurable_matToEucl m n).comp
        (measurable_projEstimator.comp (hc.prodMk (hB.prodMk (hA.prodMk measurable_const)))))
  refine Integrable.of_bound hm.aestronglyMeasurable (‖U‖ * ‖V‖) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm U _).trans
    (mul_le_mul_of_nonneg_left (norm_projEstimator_le (c ω) (B ω) (A ω) V) (norm_nonneg U))

section SpectralPointwise

variable {m n r : ℕ} [NeZero m] [NeZero n]

theorem lambdaMinP_mul_norm_sq_le_integral_norm_sq_projEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * ‖V‖ ^ 2 ≤
      ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2 ∂P := by
  rw [integral_norm_sq_projEstimator hc hB hA hp0 hp1 hpc hcB hcA V, lambdaMinP_def]
  have h1 := mul_le_mul_of_nonneg_left (matMinEig_mul_norm_sq_le_inner_mul hHB V) hp0
  have h2 := mul_le_mul_of_nonneg_left
    (matMinEig_mul_norm_sq_le_inner_mul_right hHA V) (sub_nonneg.mpr hp1)
  linarith

theorem integral_norm_sq_projEstimator_le_lambdaMaxP_mul_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2 ∂P ≤
      lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * ‖V‖ ^ 2 := by
  rw [integral_norm_sq_projEstimator hc hB hA hp0 hp1 hpc hcB hcA V, lambdaMaxP_def]
  have h1 := mul_le_mul_of_nonneg_left (inner_mul_le_matMaxEig_mul_norm_sq hHB V) hp0
  have h2 := mul_le_mul_of_nonneg_left
    (inner_mul_right_le_matMaxEig_mul_norm_sq hHA V) (sub_nonneg.mpr hp1)
  linarith

theorem lambdaMinP_mul_norm_sq_le_integral_inner_projEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * ‖V‖ ^ 2 ≤
      ∫ ω, ⟪V, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ ∂P := by
  have heq : ∫ ω, ⟪V, projEstimator (c ω) (B ω) (A ω) V⟫_ℝ ∂P =
      ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) V‖ ^ 2 ∂P := by
    rw [integral_inner_projEstimator hc hB hA hp0 hp1 hpc hcB hcA V V,
      integral_norm_sq_projEstimator hc hB hA hp0 hp1 hpc hcB hcA V]
  rw [heq]
  exact lambdaMinP_mul_norm_sq_le_integral_norm_sq_projEstimator
    hc hB hA hp0 hp1 hpc hcB hcA hHB hHA V

/-- Three-point inner product lower bound for projected estimators:
`(λ_min^p / 2) * ‖U‖ ^ 2 + (1 / 2) * ∫ ‖projEstimator G‖ ^ 2 - (λ_max^p / 2) * ‖G - U‖ ^ 2 ≤
∫ ⟪U, projEstimator G⟫_ℝ`. -/
theorem integral_inner_projEstimator_threePoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    (U G : Matrix (Fin m) (Fin n) ℝ) :
    lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2 * ‖U‖ ^ 2 +
        (1 / 2) * ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 ∂P -
        lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2 * ‖G - U‖ ^ 2 ≤
      ∫ ω, ⟪U, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ ∂P := by
  have hpt : ∀ ω : Ω, ⟪U, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ =
      (‖projEstimator (c ω) (B ω) (A ω) U‖ ^ 2 +
        ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 -
        ‖projEstimator (c ω) (B ω) (A ω) (G - U)‖ ^ 2) / 2 := fun ω ↦ by
    cases c ω
    · simp only [projEstimator_false]
      rw [inner_mul_rightProj_eq, Matrix.sub_mul, inner_eq_half_norm_sq_add_sub,
        norm_sub_rev (U * rightProj (A ω)) (G * rightProj (A ω))]
    · simp only [projEstimator_true]
      rw [inner_leftProj_mul_eq, Matrix.mul_sub, inner_eq_half_norm_sq_add_sub,
        norm_sub_rev (leftProj (B ω) * U) (leftProj (B ω) * G)]
  have hiU := integrable_norm_sq_projEstimator hc hB hA U (P := P)
  have hiG := integrable_norm_sq_projEstimator hc hB hA G (P := P)
  have hiD := integrable_norm_sq_projEstimator hc hB hA (G - U) (P := P)
  have hiUG : Integrable (fun ω ↦
      ‖projEstimator (c ω) (B ω) (A ω) U‖ ^ 2 +
        ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2) P := hiU.add hiG
  have hint_eq : ∫ ω, ⟪U, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ ∂P =
      ((∫ ω, ‖projEstimator (c ω) (B ω) (A ω) U‖ ^ 2 ∂P) +
        (∫ ω, ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 ∂P) -
        (∫ ω, ‖projEstimator (c ω) (B ω) (A ω) (G - U)‖ ^ 2 ∂P)) / 2 := by
    have hfun : (fun ω ↦ ⟪U, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ) =
        fun ω ↦ ((‖projEstimator (c ω) (B ω) (A ω) U‖ ^ 2 +
          ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2) -
          ‖projEstimator (c ω) (B ω) (A ω) (G - U)‖ ^ 2) * (1 / 2 : ℝ) := by
      funext ω; rw [hpt ω]; ring
    rw [hfun, integral_mul_const, integral_sub hiUG hiD, integral_add hiU hiG]
    ring
  have hlo := lambdaMinP_mul_norm_sq_le_integral_norm_sq_projEstimator
    hc hB hA hp0 hp1 hpc hcB hcA hHB hHA U
  have hhi := integral_norm_sq_projEstimator_le_lambdaMaxP_mul_norm_sq
    hc hB hA hp0 hp1 hpc hcB hcA hHB hHA (G - U)
  linarith

/-- Pointwise descent lemma (`\label{lem:descent_lemma_page}`) for a single Bernoulli-LoRA step
`W - γ • projEstimator (c ω) (B ω) (A ω) G` under `L`-smoothness. -/
theorem integral_descent_lemma_page_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W) (hγ : 0 < γ)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    (W G : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, (f (bernoulliLoraStep γ W (c ω) (B ω) (A ω) G) - fStar) ∂P ≤
      (f W - fStar) -
        (γ * lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2) * ‖grad W‖ ^ 2 +
        (γ * lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2) * ‖G - grad W‖ ^ 2 -
        (1 / (2 * γ) - L / 2) *
          ∫ ω, ‖bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - W‖ ^ 2 ∂P := by
  have hpt : ∀ ω : Ω,
      f (bernoulliLoraStep γ W (c ω) (B ω) (A ω) G) - fStar ≤
        (f W - fStar) - γ * ⟪grad W, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ +
          (L * γ ^ 2 / 2) * ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 := fun ω ↦ by
    have hs := hsmooth.apply_le_add_inner_add_div_norm_sq W
      (bernoulliLoraStep γ W (c ω) (B ω) (A ω) G)
    have hdiff : bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - W =
        -(γ • projEstimator (c ω) (B ω) (A ω) G) := by
      rw [bernoulliLoraStep_def]; abel
    have hsm : ⟪grad W, γ • projEstimator (c ω) (B ω) (A ω) G⟫_ℝ =
        γ * ⟪grad W, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ := by
      rw [← inner_matToEucl, map_smul, real_inner_smul_right, inner_matToEucl]
    rw [hdiff, inner_neg_right, hsm, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ.le, mul_pow] at hs
    linarith
  have hWstep : MatMemLpTwo (fun ω ↦ bernoulliLoraStep γ W (c ω) (B ω) (A ω) G) P :=
    matMemLpTwo_bernoulliLoraStep γ (W := fun _ ↦ W) (fun i j ↦ memLp_const (W i j))
      hc hB hA (G := fun _ ↦ G) (fun i j ↦ memLp_const (G i j))
  have hf_int : Integrable (fun ω ↦ f (bernoulliLoraStep γ W (c ω) (B ω) (A ω) G) - fStar) P :=
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow hWstep).1
  have hi_inn : Integrable (fun ω ↦ ⟪grad W, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ) P :=
    integrable_inner_projEstimator hc hB hA (grad W) G
  have hi_sq : Integrable (fun ω ↦ ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2) P :=
    integrable_norm_sq_projEstimator hc hB hA G
  have hi1 : Integrable (fun ω ↦
      (f W - fStar) - γ * ⟪grad W, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ) P :=
    (integrable_const _).sub (hi_inn.const_mul γ)
  have hrhs_int : Integrable (fun ω ↦
      (f W - fStar) - γ * ⟪grad W, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ +
        (L * γ ^ 2 / 2) * ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2) P :=
    hi1.add (hi_sq.const_mul (L * γ ^ 2 / 2))
  have hmono := integral_mono hf_int hrhs_int hpt
  rw [integral_add hi1 (hi_sq.const_mul (L * γ ^ 2 / 2)),
    integral_sub (integrable_const _) (hi_inn.const_mul γ),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hmono
  have h3pt := integral_inner_projEstimator_threePoint hc hB hA hp0 hp1 hpc hcB hcA hHB hHA
    (grad W) G
  have hstep_sq : ∫ ω, ‖bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - W‖ ^ 2 ∂P =
      γ ^ 2 * ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 ∂P := by
    have heq : (fun ω ↦ ‖bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - W‖ ^ 2) =
        fun ω ↦ γ ^ 2 * ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 := by
      funext ω
      have hdiff : bernoulliLoraStep γ W (c ω) (B ω) (A ω) G - W =
          -(γ • projEstimator (c ω) (B ω) (A ω) G) := by
        rw [bernoulliLoraStep_def]; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
    rw [heq, integral_const_mul]
  have halg : (1 / (2 * γ) - L / 2) * (γ ^ 2 * ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 ∂P) =
      (γ * (1 / 2) - L * γ ^ 2 / 2) * ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 ∂P := by
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp [hγne]
  have hmul : γ * (lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2 * ‖grad W‖ ^ 2 +
      (1 / 2) * ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) G‖ ^ 2 ∂P -
      lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2 * ‖G - grad W‖ ^ 2) ≤
      γ * ∫ ω, ⟪grad W, projEstimator (c ω) (B ω) (A ω) G⟫_ℝ ∂P :=
    mul_le_mul_of_nonneg_left h3pt hγ.le
  rw [hstep_sq, halg]
  linarith

end SpectralPointwise

end PointwiseDescent

section StochasticPointwiseAndFiltered

open scoped Matrix.Norms.Frobenius

private lemma map_prod_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P) :
    P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
  (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind

private lemma matMinEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMinEig H₁ h₁ = matMinEig H₂ h₂ := by
  subst heq; rfl

private lemma matMaxEig_congr {d : ℕ} [NeZero d] {H₁ H₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (heq : H₁ = H₂) :
    matMaxEig H₁ h₁ = matMaxEig H₂ h₂ := by
  subst heq; rfl

/-- Pointwise inner-product identity for a random gradient estimator `G` independent of the
sketch triple `(c, B, A)` and having expectation `Gbar`. -/
theorem integral_inner_projEstimator_indep_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n r : ℕ}
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (hGm : Measurable G) (hG_lp : MatMemLpTwo G P)
    (hind : IndepFun (fun ω ↦ (c ω, B ω, A ω)) G P)
    (U Gbar : Matrix (Fin m) (Fin n) ℝ) (hGbar : matIntegral G P = Gbar) :
    ∫ ω, ⟪U, projEstimator (c ω) (B ω) (A ω) (G ω)⟫_ℝ ∂P =
      ∫ ω, ⟪U, projEstimator (c ω) (B ω) (A ω) Gbar⟫_ℝ ∂P := by
  let S : Ω → Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
    fun ω ↦ (c ω, B ω, A ω)
  have hS : Measurable S := hc.prodMk (hB.prodMk hA)
  let φ : (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun x ↦ ⟪U, projEstimator x.1.1 x.1.2.1 x.1.2.2 x.2⟫_ℝ
  have hφ_meas : Measurable φ := by
    have hcomp : φ = fun x ↦ (innerSL ℝ (matToEucl m n U))
        (matToEucl m n (projEstimator x.1.1 x.1.2.1 x.1.2.2 x.2)) := by
      funext x; exact (inner_matToEucl U _).symm
    have hpm : Measurable (fun x : (Bool × Matrix (Fin m) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
        projEstimator x.1.1 x.1.2.1 x.1.2.2 x.2) :=
      measurable_projEstimator.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
    rw [hcomp]
    exact (innerSL ℝ (matToEucl m n U)).continuous.measurable.comp
      ((measurable_matToEucl m n).comp hpm)
  have hGint : MatIntegrable G P := hG_lp.matIntegrable
  have hφ_int_P : Integrable (fun ω ↦ φ (S ω, G ω)) P := by
    have hdom : Integrable (fun ω ↦ ‖U‖ * ‖G ω‖) P := by
      have hgn : Integrable (fun ω ↦ ‖G ω‖) P := by
        simpa only [norm_matToEucl] using
          ((matMemLpTwo_iff_memLp_matToEucl.mp hG_lp).integrable one_le_two).norm
      exact hgn.const_mul ‖U‖
    refine hdom.mono ((hφ_meas.comp (hS.prodMk hGm)).stronglyMeasurable.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (abs_real_inner_le_norm U _).trans
      (mul_le_mul_of_nonneg_left (norm_projEstimator_le (c ω) (B ω) (A ω) (G ω)) (norm_nonneg U))
  have hφ_int_prod : Integrable φ ((P.map S).prod (P.map G)) := by
    rw [← map_prod_of_indepFun hS hGm hind]
    exact (integrable_map_measure hφ_meas.stronglyMeasurable.aestronglyMeasurable
      (hS.prodMk hGm).aemeasurable).mpr hφ_int_P
  have hLHS : ∫ ω, ⟪U, projEstimator (c ω) (B ω) (A ω) (G ω)⟫_ℝ ∂P =
      ∫ s, (∫ g, φ (s, g) ∂(P.map G)) ∂(P.map S) := by
    change ∫ ω, φ (S ω, G ω) ∂P = _
    rw [← integral_map (hS.prodMk hGm).aemeasurable
      hφ_meas.stronglyMeasurable.aestronglyMeasurable,
      map_prod_of_indepFun hS hGm hind, integral_prod φ hφ_int_prod]
  have hinner_eq : ∀ s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ,
      ∫ g, φ (s, g) ∂(P.map G) = ⟪U, projEstimator s.1 s.2.1 s.2.2 Gbar⟫_ℝ := fun s ↦ by
    have hmap_eq : ∫ g, φ (s, g) ∂(P.map G) = ∫ ω, φ (s, G ω) ∂P :=
      integral_map hGm.aemeasurable
        ((hφ_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
          |>.aestronglyMeasurable)
    rw [hmap_eq]
    cases hs : s.1
    · simp only [φ, hs, projEstimator_false]
      have hcomm : (fun ω ↦ ⟪U, G ω * rightProj s.2.2⟫_ℝ) =
          fun ω ↦ ⟪U * (rightProj s.2.2)ᵀ, G ω⟫_ℝ :=
        funext fun ω ↦ frobenius_inner_mul_right U (G ω) (rightProj s.2.2)
      rw [hcomm, integral_inner_left_matIntegral _ hGint, hGbar,
        ← frobenius_inner_mul_right U Gbar (rightProj s.2.2)]
    · simp only [φ, hs, projEstimator_true]
      have hcomm : (fun ω ↦ ⟪U, leftProj s.2.1 * G ω⟫_ℝ) =
          fun ω ↦ ⟪(leftProj s.2.1)ᵀ * U, G ω⟫_ℝ :=
        funext fun ω ↦ frobenius_inner_mul_left U (leftProj s.2.1) (G ω)
      rw [hcomm, integral_inner_left_matIntegral _ hGint, hGbar,
        ← frobenius_inner_mul_left U (leftProj s.2.1) Gbar]
  rw [hLHS]
  simp_rw [hinner_eq]
  let ψ : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ → ℝ :=
    fun s ↦ ⟪U, projEstimator s.1 s.2.1 s.2.2 Gbar⟫_ℝ
  have hψ_meas : Measurable ψ :=
    hφ_meas.comp (measurable_id.prodMk measurable_const)
  exact integral_map hS.aemeasurable hψ_meas.stronglyMeasurable.aestronglyMeasurable

/-- Pointwise second-moment upper bound for a random gradient estimator `G` independent of
`(c, B, A)`: `∫ ‖projEstimator G‖ ^ 2 ≤ λ_max^p * ∫ ‖G‖ ^ 2`. -/
theorem integral_norm_sq_projEstimator_indep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n r : ℕ} [NeZero m] [NeZero n]
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian)
    {G : Ω → Matrix (Fin m) (Fin n) ℝ} (hGm : Measurable G) (hG_lp : MatMemLpTwo G P)
    (hind : IndepFun (fun ω ↦ (c ω, B ω, A ω)) G P) :
    ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) (G ω)‖ ^ 2 ∂P ≤
      lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * ∫ ω, ‖G ω‖ ^ 2 ∂P := by
  let S : Ω → Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
    fun ω ↦ (c ω, B ω, A ω)
  have hS : Measurable S := hc.prodMk (hB.prodMk hA)
  let φ : (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ×
      Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun x ↦ ‖projEstimator x.1.1 x.1.2.1 x.1.2.2 x.2‖ ^ 2
  have hφ_meas : Measurable φ := by
    have hcomp : φ = fun x ↦ ‖matToEucl m n (projEstimator x.1.1 x.1.2.1 x.1.2.2 x.2)‖ ^ 2 := by
      funext x; rw [norm_matToEucl]
    have hpm : Measurable (fun x : (Bool × Matrix (Fin m) (Fin r) ℝ ×
        Matrix (Fin r) (Fin n) ℝ) × Matrix (Fin m) (Fin n) ℝ ↦
        projEstimator x.1.1 x.1.2.1 x.1.2.2 x.2) :=
      measurable_projEstimator.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
    rw [hcomp]
    exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp hpm)
  have hGsq_int : Integrable (fun ω ↦ ‖G ω‖ ^ 2) P := hG_lp.integrable_norm_sq
  have hφ_int_P : Integrable (fun ω ↦ φ (S ω, G ω)) P := by
    refine hGsq_int.mono ((hφ_meas.comp (hS.prodMk hGm)).stronglyMeasurable.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_projEstimator_le (c ω) (B ω) (A ω) (G ω)) 2
  have hφ_int_prod : Integrable φ ((P.map S).prod (P.map G)) := by
    rw [← map_prod_of_indepFun hS hGm hind]
    exact (integrable_map_measure hφ_meas.stronglyMeasurable.aestronglyMeasurable
      (hS.prodMk hGm).aemeasurable).mpr hφ_int_P
  have hLHS : ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) (G ω)‖ ^ 2 ∂P =
      ∫ g, (∫ s, φ (s, g) ∂(P.map S)) ∂(P.map G) := by
    change ∫ ω, φ (S ω, G ω) ∂P = _
    rw [← integral_map (hS.prodMk hGm).aemeasurable
      hφ_meas.stronglyMeasurable.aestronglyMeasurable,
      map_prod_of_indepFun hS hGm hind, integral_prod_symm φ hφ_int_prod]
  have hslice_le : ∀ g : Matrix (Fin m) (Fin n) ℝ,
      ∫ s, φ (s, g) ∂(P.map S) ≤
        lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * ‖g‖ ^ 2 := fun g ↦ by
    have hmap_eq : ∫ s, φ (s, g) ∂(P.map S) = ∫ ω, ‖projEstimator (c ω) (B ω) (A ω) g‖ ^ 2 ∂P :=
      integral_map hS.aemeasurable
        ((hφ_meas.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
          |>.aestronglyMeasurable)
    rw [hmap_eq]
    exact integral_norm_sq_projEstimator_le_lambdaMaxP_mul_norm_sq
      hc hB hA hp0 hp1 hpc hcB hcA hHB hHA g
  have hm_norm_sq : Measurable (fun g : Matrix (Fin m) (Fin n) ℝ ↦ ‖g‖ ^ 2) := by
    have hcomp : (fun g : Matrix (Fin m) (Fin n) ℝ ↦ ‖g‖ ^ 2) =
        fun g ↦ ‖matToEucl m n g‖ ^ 2 := by funext g; rw [norm_matToEucl]
    rw [hcomp]
    exact (continuous_norm.pow 2).measurable.comp (measurable_matToEucl m n)
  have hRHS_int : Integrable (fun g : Matrix (Fin m) (Fin n) ℝ ↦
      lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
        (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA * ‖g‖ ^ 2) (P.map G) := by
    refine ((integrable_map_measure hm_norm_sq.stronglyMeasurable.aestronglyMeasurable
      hGm.aemeasurable).mpr hGsq_int).const_mul _
  have hLHS_int : Integrable (fun g ↦ ∫ s, φ (s, g) ∂(P.map S)) (P.map G) :=
    hφ_int_prod.integral_prod_right
  have hmono := integral_mono hLHS_int hRHS_int hslice_le
  rw [integral_const_mul, integral_map hGm.aemeasurable
    hm_norm_sq.stronglyMeasurable.aestronglyMeasurable] at hmono
  exact hLHS ▸ hmono

/-- Conditional-expectation inequality via independence freezing: if `X` is `m`-measurable,
`Y` is independent of `m`, and `∫ y, φ (x, y) ∂(P.map Y) ≤ ψ x` for every `x`, then
`P[fun ω ↦ φ (X ω, Y ω) | m] ≤ᵐ[P] fun ω ↦ ψ (X ω)`. -/
theorem condExp_comp_ae_le_of_indep {Ω α β : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {X : Ω → α} (hX : Measurable[m] X)
    {Y : Ω → β} (hY : Measurable Y) (hindep : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {φ : α × β → ℝ} (hφ : StronglyMeasurable φ) (hint : Integrable (fun ω ↦ φ (X ω, Y ω)) P)
    {ψ : α → ℝ} (hpt : ∀ x, ∫ y, φ (x, y) ∂(P.map Y) ≤ ψ x) :
    P[fun ω ↦ φ (X ω, Y ω) | m] ≤ᵐ[P] fun ω ↦ ψ (X ω) := by
  have hae := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hX hY hindep hφ hint
  filter_upwards [hae] with ω hω
  rw [hω]
  exact hpt (X ω)

/-- Unconditional integral inequality via independence freezing: if `X` is `m`-measurable,
`Y` is independent of `m`, `∫ y, φ (x, y) ∂(P.map Y) ≤ ψ x` for all `x`, and both sides are
integrable, then `∫ ω, φ (X ω, Y ω) ∂P ≤ ∫ ω, ψ (X ω) ∂P`. -/
theorem integral_comp_le_of_indep {Ω α β : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {X : Ω → α} (hX : Measurable[m] X)
    {Y : Ω → β} (hY : Measurable Y) (hindep : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {φ : α × β → ℝ} (hφ : StronglyMeasurable φ) (hint : Integrable (fun ω ↦ φ (X ω, Y ω)) P)
    {ψ : α → ℝ} (hψ_int : Integrable (fun ω ↦ ψ (X ω)) P)
    (hpt : ∀ x, ∫ y, φ (x, y) ∂(P.map Y) ≤ ψ x) :
    ∫ ω, φ (X ω, Y ω) ∂P ≤ ∫ ω, ψ (X ω) ∂P := by
  have hcond_le := condExp_comp_ae_le_of_indep hm hX hY hindep hφ hint hpt
  rw [← integral_condExp (m := m) hm]
  exact integral_mono_ae integrable_condExp hψ_int hcond_le

/-- Automatic `L²` lifting for an SGD/QGD-style random gradient estimator `G (y, W)` satisfying
`ExpectedSmoothnessABC` when `W` has `L²` entries and `(y, W)` are independent. -/
theorem matMemLpTwo_comp_of_indep_abc {Ω β : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {m_nat n : ℕ} {L fStar A₁ B₁ C₁ : ℝ}
    {f : Matrix (Fin m_nat) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m_nat) (Fin n) ℝ → Matrix (Fin m_nat) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W)
    {W : Ω → Matrix (Fin m_nat) (Fin n) ℝ} (hWm : Measurable[m] W) (hm : m ≤ m₀)
    (hW : MatMemLpTwo W P)
    {Y : Ω → β} (hYm : Measurable Y) (hindep : Indep (MeasurableSpace.comap Y inferInstance) m P)
    {g : β → Matrix (Fin m_nat) (Fin n) ℝ → Matrix (Fin m_nat) (Fin n) ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (habc : ExpectedSmoothnessABC (P.map Y) f grad fStar A₁ B₁ C₁ g) :
    MatMemLpTwo (fun ω ↦ g (Y ω) (W ω)) P := by
  have hW_meas : Measurable W := hWm.mono hm le_rfl
  have hind : IndepFun Y W P := indep_of_indep_of_le_right hindep hWm.comap_le
  have hcomp_meas : Measurable (fun ω ↦ matToEucl m_nat n (g (Y ω) (W ω))) :=
    (measurable_matToEucl m_nat n).comp (hg_meas.comp (hYm.prodMk hW_meas))
  rw [matMemLpTwo_iff_memLp_matToEucl, memLp_two_iff_integrable_sq_norm
    hcomp_meas.stronglyMeasurable.aestronglyMeasurable]
  have hfgrad := integrable_sub_of_hasLipschitzGrad hsmooth hlow hW
  have hgrad_sq : Integrable (fun ω ↦ ‖grad (W ω)‖ ^ 2) P := hfgrad.2.integrable_norm_sq
  have hbound_int : Integrable (fun ω ↦
      2 * A₁ * (f (W ω) - fStar) + B₁ * ‖grad (W ω)‖ ^ 2 + C₁) P :=
    ((hfgrad.1.const_mul (2 * A₁)).add (hgrad_sq.const_mul B₁)).add (integrable_const C₁)
  let φ : (Matrix (Fin m_nat) (Fin n) ℝ) × β → ℝ :=
    fun p ↦ ‖matToEucl m_nat n (g p.2 p.1)‖ ^ 2
  have hφ_meas : Measurable φ := by
    refine (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m_nat n).comp ?_)
    exact hg_meas.comp (measurable_snd.prodMk measurable_fst)
  have hφ_nn : ∀ p, 0 ≤ φ p := fun _ ↦ sq_nonneg _
  have hprod_map : P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod (P.map Y) :=
    map_prod_of_indepFun hW_meas hYm hind.symm
  have hLHS_eq : ∫⁻ ω, ENNReal.ofReal (‖matToEucl m_nat n (g (Y ω) (W ω))‖ ^ 2) ∂P =
      ∫⁻ w, ∫⁻ y, ENNReal.ofReal (φ (w, y)) ∂(P.map Y) ∂(P.map W) := by
    have hmap_l : ∫⁻ ω, ENNReal.ofReal (φ (W ω, Y ω)) ∂P =
        ∫⁻ p, ENNReal.ofReal (φ p) ∂(P.map (fun ω ↦ (W ω, Y ω))) :=
      (lintegral_map (hφ_meas.ennreal_ofReal) (hW_meas.prodMk hYm)).symm
    change ∫⁻ ω, ENNReal.ofReal (φ (W ω, Y ω)) ∂P = _
    rw [hmap_l, hprod_map, lintegral_prod _ (hφ_meas.ennreal_ofReal.aemeasurable)]
  have hslice_le : ∀ w : Matrix (Fin m_nat) (Fin n) ℝ,
      ∫⁻ y, ENNReal.ofReal (φ (w, y)) ∂(P.map Y) ≤
        ENNReal.ofReal (2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁) := fun w ↦ by
    have hw_mem : MemLp (fun y ↦ matToEucl m_nat n (g y w)) 2 (P.map Y) :=
      matMemLpTwo_iff_memLp_matToEucl.mp (habc.2.2.2 w).1
    have hw_int : Integrable (fun y ↦ φ (w, y)) (P.map Y) := by
      simpa [φ] using hw_mem.integrable_norm_pow two_ne_zero
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ fun y ↦ hφ_nn (w, y))]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (fun y ↦ φ (w, y)) = fun y ↦ ‖g y w‖ ^ 2 := by
      funext y; simp [φ, norm_matToEucl]
    rw [heq]
    exact (habc.2.2.2 w).2.2
  have hRHS_lt_top : ∫⁻ w, ENNReal.ofReal (2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁)
      ∂(P.map W) < ⊤ := by
    have hm_rhs : Measurable (fun w : Matrix (Fin m_nat) (Fin n) ℝ ↦
        2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁) := by
      obtain ⟨hf_m, hg_m⟩ := measurable_of_hasLipschitzGrad hsmooth
      have hgn_m : Measurable (fun w : Matrix (Fin m_nat) (Fin n) ℝ ↦ ‖grad w‖ ^ 2) := by
        have hcomp : (fun w : Matrix (Fin m_nat) (Fin n) ℝ ↦ ‖grad w‖ ^ 2) =
            fun w ↦ ‖matToEucl m_nat n (grad w)‖ ^ 2 := by funext w; rw [norm_matToEucl]
        rw [hcomp]
        exact (continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m_nat n).comp hg_m)
      exact (((hf_m.sub measurable_const).const_mul _).add (hgn_m.const_mul _)).add
        measurable_const
    have hmap_int : Integrable (fun w : Matrix (Fin m_nat) (Fin n) ℝ ↦
        2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁) (P.map W) :=
      (integrable_map_measure hm_rhs.stronglyMeasurable.aestronglyMeasurable
        hW_meas.aemeasurable).mpr hbound_int
    have hle_top : ∫⁻ w, ENNReal.ofReal (2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁)
        ∂(P.map W) ≤ ∫⁻ w, ‖2 * A₁ * (f w - fStar) + B₁ * ‖grad w‖ ^ 2 + C₁‖ₑ ∂(P.map W) := by
      refine lintegral_mono fun w ↦ ?_
      exact Real.ofReal_le_eNorm _
    exact lt_of_le_of_lt hle_top hmap_int.hasFiniteIntegral
  have hlint_lt_top : ∫⁻ ω, ENNReal.ofReal (‖matToEucl m_nat n (g (Y ω) (W ω))‖ ^ 2) ∂P < ⊤ :=
    hLHS_eq ▸ (lt_of_le_of_lt (lintegral_mono hslice_le) hRHS_lt_top)
  refine ⟨(hcomp_meas.norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle_eq : (fun ω ↦ ‖‖matToEucl m_nat n (g (Y ω) (W ω))‖ ^ 2‖ₑ) =
      fun ω ↦ ENNReal.ofReal (‖matToEucl m_nat n (g (Y ω) (W ω))‖ ^ 2) := by
    funext ω; rw [Real.eNorm_of_nonneg (sq_nonneg _)]
  simpa only [hle_eq] using hlint_lt_top

section FilteredDescent

variable {m n r : ℕ} [NeZero m] [NeZero n]

/-- Conditional-expectation form of Lemma `\label{lem:descent_lemma_page}`: if `(W, G)` is
`mℱ`-measurable and `(c, B, A)` is independent of `mℱ`, then almost surely
`P[f (W') - f* | mℱ] ≤ (f W - f*) - (γ λ_min^p / 2) ‖grad W‖^2 + (γ λ_max^p / 2) ‖G - grad W‖^2
- (1 / (2γ) - L / 2) P[‖W' - W‖^2 | mℱ]`. -/
theorem condExp_bernoulliLora_descent_ae_le {Ω : Type*} {mℱ m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : mℱ ≤ m₀)
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W) (hγ : 0 < γ)
    {W G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : Measurable[mℱ] W) (hGm : Measurable[mℱ] G)
    (hW_lp : MatMemLpTwo W P) (hG_lp : MatMemLpTwo G P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (c ω, B ω, A ω)) inferInstance) mℱ P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian) :
    P[fun ω ↦ f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω)) - fStar | mℱ] ≤ᵐ[P]
      fun ω ↦ (f (W ω) - fStar) -
        (γ * lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
          (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA / 2) * ‖grad (W ω)‖ ^ 2 +
        (γ * lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
          (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA / 2) * ‖G ω - grad (W ω)‖ ^ 2 -
        (1 / (2 * γ) - L / 2) *
          P[fun ω' ↦ ‖bernoulliLoraStep γ (W ω') (c ω') (B ω') (A ω') (G ω') - W ω'‖ ^ 2 | mℱ]
            ω := by
  let X : Ω → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (W ω, G ω)
  let Y : Ω → Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
    fun ω ↦ (c ω, B ω, A ω)
  have hXm : Measurable[mℱ] X := hWm.prodMk hGm
  have hYm : Measurable Y := hc.prodMk (hB.prodMk hA)
  let φ₁ : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) → ℝ :=
    fun z ↦ f (bernoulliLoraStep γ z.1.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2) - fStar
  let φ₂ : (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) → ℝ :=
    fun z ↦ ‖bernoulliLoraStep γ z.1.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2 - z.1.1‖ ^ 2
  have hf_m := (measurable_of_hasLipschitzGrad hsmooth).1
  have hstep_m : Measurable (fun z :
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ×
      (Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) ↦
      bernoulliLoraStep γ z.1.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2) :=
    (measurable_bernoulliLoraStep γ).comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hφ₁_sm : StronglyMeasurable φ₁ :=
    ((hf_m.comp hstep_m).sub measurable_const).stronglyMeasurable
  have hφ₂_sm : StronglyMeasurable φ₂ := by
    have hcomp : φ₂ = fun z ↦ ‖matToEucl m n
        (bernoulliLoraStep γ z.1.1 z.2.1 z.2.2.1 z.2.2.2 z.1.2 - z.1.1)‖ ^ 2 := by
      funext z; rw [norm_matToEucl]
    rw [hcomp]
    exact ((continuous_norm.pow 2).measurable.comp ((measurable_matToEucl m n).comp
      (measurable_matSub hstep_m measurable_fst.fst))).stronglyMeasurable
  have hW_next : MatMemLpTwo (fun ω ↦ bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω)) P :=
    matMemLpTwo_bernoulliLoraStep γ hW_lp hc hB hA hG_lp
  have hint₁ : Integrable (fun ω ↦ φ₁ (X ω, Y ω)) P :=
    (integrable_sub_of_hasLipschitzGrad hsmooth hlow hW_next).1
  have hint₂ : Integrable (fun ω ↦ φ₂ (X ω, Y ω)) P := by
    have hdiff_lp : MatMemLpTwo (fun ω ↦
        bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω) - W ω) P := fun i j ↦
      (hW_next i j).sub (hW_lp i j)
    exact hdiff_lp.integrable_norm_sq
  have hcond₁ := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hXm hYm hind hφ₁_sm hint₁
  have hcond₂ := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hXm hYm hind hφ₂_sm hint₂
  have hmap_c : (P.map Y).map (fun s ↦ s.1) = bernoulliBoolMeasure p hp0 hp1 := by
    rw [Measure.map_map measurable_fst hYm]; exact hpc
  have hmap_B_int : matIntegral (fun s ↦ leftProj s.2.1) (P.map Y) =
      matIntegral (fun ω ↦ leftProj (B ω)) P := by
    ext i j
    have hcomp_m : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        leftProj s.2.1 i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_leftProj m r)).comp
        measurable_snd.fst
    exact integral_map hYm.aemeasurable hcomp_m.stronglyMeasurable.aestronglyMeasurable
  have hmap_A_int : matIntegral (fun s ↦ rightProj s.2.2) (P.map Y) =
      matIntegral (fun ω ↦ rightProj (A ω)) P := by
    ext i j
    have hcomp_m : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        rightProj s.2.2 i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp (measurable_rightProj r n)).comp
        measurable_snd.snd
    exact integral_map hYm.aemeasurable hcomp_m.stronglyMeasurable.aestronglyMeasurable
  have hmap_cB : IndepFun (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      s.1) (fun s ↦ s.2.1) (P.map Y) := by
    have hm1 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        s.1) := measurable_fst
    have hm2 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        s.2.1) := measurable_snd.fst
    have hm12 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        (s.1, s.2.1)) := hm1.prodMk hm2
    rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
      Measure.map_map hm12 hYm, Measure.map_map hm1 hYm, Measure.map_map hm2 hYm]
    exact (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hB.aemeasurable).mp hcB
  have hmap_cA : IndepFun (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
      s.1) (fun s ↦ s.2.2) (P.map Y) := by
    have hm1 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        s.1) := measurable_fst
    have hm2 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        s.2.2) := measurable_snd.snd
    have hm12 : Measurable (fun s : Bool × Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ ↦
        (s.1, s.2.2)) := hm1.prodMk hm2
    rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable,
      Measure.map_map hm12 hYm, Measure.map_map hm1 hYm, Measure.map_map hm2 hYm]
    exact (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hA.aemeasurable).mp hcA
  filter_upwards [hcond₁, hcond₂] with ω h1 h2
  have hpt := integral_descent_lemma_page_pointwise (P := P.map Y) hsmooth hlow hγ
    measurable_fst measurable_snd.fst measurable_snd.snd
    hp0 hp1 hmap_c hmap_cB hmap_cA (hmap_B_int.symm ▸ hHB) (hmap_A_int.symm ▸ hHA) (W ω) (G ω)
  have hlam_min : lambdaMinP p (matIntegral (fun s ↦ leftProj s.2.1) (P.map Y))
        (hmap_B_int.symm ▸ hHB) (matIntegral (fun s ↦ rightProj s.2.2) (P.map Y))
        (hmap_A_int.symm ▸ hHA) =
      lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
        (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA := by
    rw [lambdaMinP_def, lambdaMinP_def, matMinEig_congr _ _ hmap_B_int,
      matMinEig_congr _ _ hmap_A_int]
  have hlam_max : lambdaMaxP p (matIntegral (fun s ↦ leftProj s.2.1) (P.map Y))
        (hmap_B_int.symm ▸ hHB) (matIntegral (fun s ↦ rightProj s.2.2) (P.map Y))
        (hmap_A_int.symm ▸ hHA) =
      lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
        (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA := by
    rw [lambdaMaxP_def, lambdaMaxP_def, matMaxEig_congr _ _ hmap_B_int,
      matMaxEig_congr _ _ hmap_A_int]
  rw [h1, h2]
  rw [hlam_min, hlam_max] at hpt
  exact hpt

/-- Unconditional expectation form of Lemma `\label{lem:descent_lemma_page}`. -/
theorem integral_bernoulliLora_descent_le {Ω : Type*} {mℱ m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (hm : mℱ ≤ m₀)
    {L fStar γ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W) (hγ : 0 < γ)
    {W G : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hWm : Measurable[mℱ] W) (hGm : Measurable[mℱ] G)
    (hW_lp : MatMemLpTwo W P) (hG_lp : MatMemLpTwo G P)
    {c : Ω → Bool} (hc : Measurable c)
    {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B)
    {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpc : P.map c = bernoulliBoolMeasure p hp0 hp1)
    (hcB : IndepFun c B P) (hcA : IndepFun c A P)
    (hind : Indep (MeasurableSpace.comap (fun ω ↦ (c ω, B ω, A ω)) inferInstance) mℱ P)
    (hHB : (matIntegral (fun ω ↦ leftProj (B ω)) P).IsHermitian)
    (hHA : (matIntegral (fun ω ↦ rightProj (A ω)) P).IsHermitian) :
    ∫ ω, (f (bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω)) - fStar) ∂P ≤
      (∫ ω, (f (W ω) - fStar) ∂P) -
        (γ * lambdaMinP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2) *
          (∫ ω, ‖grad (W ω)‖ ^ 2 ∂P) +
        (γ * lambdaMaxP p (matIntegral (fun ω ↦ leftProj (B ω)) P) hHB
          (matIntegral (fun ω ↦ rightProj (A ω)) P) hHA / 2) *
          (∫ ω, ‖G ω - grad (W ω)‖ ^ 2 ∂P) -
        (1 / (2 * γ) - L / 2) *
          ∫ ω, ‖bernoulliLoraStep γ (W ω) (c ω) (B ω) (A ω) (G ω) - W ω‖ ^ 2 ∂P := by
  have hae := condExp_bernoulliLora_descent_ae_le hm hsmooth hlow hγ hWm hGm hW_lp hG_lp
    hc hB hA hp0 hp1 hpc hcB hcA hind hHB hHA
  have hfgrad := integrable_sub_of_hasLipschitzGrad hsmooth hlow hW_lp
  have hgrad_sq : Integrable (fun ω ↦ ‖grad (W ω)‖ ^ 2) P := hfgrad.2.integrable_norm_sq
  have hdiff_lp : MatMemLpTwo (fun ω ↦ G ω - grad (W ω)) P := fun i j ↦
    (hG_lp i j).sub (hfgrad.2 i j)
  have hdiff_sq : Integrable (fun ω ↦ ‖G ω - grad (W ω)‖ ^ 2) P := hdiff_lp.integrable_norm_sq
  have hcond_step : Integrable (fun ω ↦ P[fun ω' ↦
      ‖bernoulliLoraStep γ (W ω') (c ω') (B ω') (A ω') (G ω') - W ω'‖ ^ 2 | mℱ] ω) P :=
    integrable_condExp
  have hi1 : Integrable (fun ω ↦ (f (W ω) - fStar) -
      (γ * lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
        (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA / 2) * ‖grad (W ω)‖ ^ 2) P :=
    hfgrad.1.sub (hgrad_sq.const_mul _)
  have hi2 : Integrable (fun ω ↦ (f (W ω) - fStar) -
      (γ * lambdaMinP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
        (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA / 2) * ‖grad (W ω)‖ ^ 2 +
      (γ * lambdaMaxP p (matIntegral (fun ω' ↦ leftProj (B ω')) P) hHB
        (matIntegral (fun ω' ↦ rightProj (A ω')) P) hHA / 2) * ‖G ω - grad (W ω)‖ ^ 2) P :=
    hi1.add (hdiff_sq.const_mul _)
  have hmono := integral_mono_ae integrable_condExp (hi2.sub (hcond_step.const_mul _)) hae
  simp only [Pi.sub_apply] at hmono
  rw [integral_condExp (m := mℱ) hm, integral_sub hi2 (hcond_step.const_mul _),
    integral_add hi1 (hdiff_sq.const_mul _), integral_sub hfgrad.1 (hgrad_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_condExp (m := mℱ) hm] at hmono
  exact hmono

end FilteredDescent

end StochasticPointwiseAndFiltered

end Papers.arxiv_2508_03820
