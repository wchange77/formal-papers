module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Lee, Kevin Smith, "Privacy Leakage
   over Dependent Attributes in One-Sided Differential Privacy", arXiv:2112.09771 (v1),
   https://arxiv.org/abs/2112.09771. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_09771.Collusion
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Mutual-Information Leakage Closed Forms and Utility-Privacy Parameter Optimization

Formalizes Section IV-C (*Choosing Privacy Parameters*) and Eq.
`\label{def:information}` of `arXiv:2112.09771v1` (`main.tex`,
lines 175–227):

1. **Binary-entropy mutual information closed forms**:
   - Posterior sensitivity probabilities `selfPosteriorZeroProb`,
     `crossPosteriorZeroProbSuppressed`, and `crossPosteriorZeroProbReleased`, together with their
     posterior odds equations `crossPosteriorZeroProbSuppressed_odds` and
     `crossPosteriorZeroProbReleased_odds` (`main.tex` line 220).
   - Abstract random-variable identities `toReal_mutualInfoRV_self_osd`,
     `toReal_mutualInfoRV_self_osd_expanded`, and `toReal_mutualInfoRV_cross_osd`, plus concrete
     `osdprrPiMeasure` specializations `toReal_mutualInfoRV_self_osdprrPiMeasure` (`main.tex`
     lines 196–209) and `toReal_mutualInfoRV_cross_osdprrPiMeasure` (`main.tex` lines 215–221)
     discharging `IsOSDPRRMechanismWeak` and `IsCondIndepGiven`.
2. **Overall leakage & explicit closed-form representation**:
   - `overallLeakage` ($I_i(\epsilon_i) = I(X_i; M_i) + \sum_{j \neq i} I(X_j; M_i)$),
     `overallLeakage_eq_osdprrPiMeasure`, and `overallLeakage_eq_binEntropy` (`Introduction.tex`
     line 15, `main.tex` line 222) expressing `overallLeakage μ P hP i εᵢ` explicitly as a function
     of $\epsilon_i$ and prior quantities of $(\mu, P)$.
3. **Utility-privacy optimization & non-convexity / non-concavity (`main.tex` lines 223–227)**:
   - Feasibility predicate `IsLeakageFeasible`, linear utility objective `utilityObjective`,
     boundary properties `overallLeakage_zero` and `isLeakageFeasible_zero`, and intended-domain
     positive-leakage non-vacuity `exists_positive_leakage_feasible_witness`.
   - Non-convexity and non-concavity of `suppressionLeakageFactor` on $[0, \infty)$:
     `not_convexOn_suppressionLeakageFactor`, `not_concaveOn_suppressionLeakageFactor`, and
     `neither_convexOn_nor_concaveOn_suppressionLeakageFactor`.

## Main declarations

- `Papers.arxiv_2112_09771.selfPosteriorZeroProb`, `crossPosteriorZeroProbSuppressed`,
  `crossPosteriorZeroProbReleased`, `crossPosteriorZeroProbSuppressed_odds`,
  `crossPosteriorZeroProbReleased_odds`.
- `Papers.arxiv_2112_09771.toReal_mutualInfoRV_self_osd`,
  `toReal_mutualInfoRV_self_osd_expanded`, `toReal_mutualInfoRV_self_osdprrPiMeasure`,
  `toReal_mutualInfoRV_cross_osd`, `toReal_mutualInfoRV_cross_osdprrPiMeasure`,
  `mutualInfoRV_self_pos_of_osd`.
- `Papers.arxiv_2112_09771.overallLeakage`, `overallLeakage_eq_osdprrPiMeasure`,
  `overallLeakage_eq_binEntropy`, `overallLeakage_zero`, `IsLeakageFeasible`, `utilityObjective`,
  `isLeakageFeasible_zero`, `exists_positive_leakage_feasible_witness`.
- `Papers.arxiv_2112_09771.not_convexOn_suppressionLeakageFactor`,
  `not_concaveOn_suppressionLeakageFactor`,
  `neither_convexOn_nor_concaveOn_suppressionLeakageFactor`.

## Source correspondence

- `main.tex` (`\label{subsec:choice}`, lines 175–227) and
  `Introduction.tex` (line 15):
  - Overall information leakage (`\label{def:information}`, line 182) and explicit closed form in
    $\epsilon_i$ (line 222): `overallLeakage`, `overallLeakage_eq_osdprrPiMeasure`,
    `overallLeakage_eq_binEntropy`.
  - Binary-entropy mutual information formulas (lines 196–221):
    `toReal_mutualInfoRV_self_osd`, `toReal_mutualInfoRV_self_osd_expanded`,
    `toReal_mutualInfoRV_self_osdprrPiMeasure`, `toReal_mutualInfoRV_cross_osd`,
    `toReal_mutualInfoRV_cross_osdprrPiMeasure`, `crossPosteriorZeroProbSuppressed_odds`,
    `crossPosteriorZeroProbReleased_odds`.
  - Utility-privacy optimization and non-convexity/non-concavity (lines 223–227):
    `IsLeakageFeasible`, `utilityObjective`, `exists_positive_leakage_feasible_witness`,
    `not_convexOn_suppressionLeakageFactor`, `not_concaveOn_suppressionLeakageFactor`,
    `neither_convexOn_nor_concaveOn_suppressionLeakageFactor`.

## Formalization Notes

None in this module. All results rely strictly on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2112_09771

/-! ### Binary-entropy mutual information formulas -/

section MutualInformationFormulas

private lemma fin_two_compl_zero_opt {Ω : Type*} (f : Ω → Fin 2) : (f ⁻¹' {0})ᶜ = f ⁻¹' {1} := by
  ext ω
  have h : f ω = 0 ∨ f ω = 1 := by omega
  rcases h with h | h <;> simp [h]

private lemma prob_real_add_fin_two_opt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {X : Ω → Fin 2} (hX : Measurable X) :
    ν.real (X ⁻¹' {0}) + ν.real (X ⁻¹' {1}) = 1 := by
  have hx0 : MeasurableSet (X ⁻¹' {0}) := hX (measurableSet_singleton 0)
  have hsplit := measure_inter_add_sdiff (Set.univ : Set Ω) hx0 (μ := ν)
  rw [Set.univ_inter, Set.sdiff_eq_compl_inter, Set.inter_univ, fin_two_compl_zero_opt] at hsplit
  have h1 := congrArg ENNReal.toReal hsplit
  rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
    measure_univ, ENNReal.toReal_one, ← Measure.real, ← Measure.real] at h1

/-- Posterior sensitivity probability $\theta_1^{(ii)} =
\frac{\theta_i}{e^{-\epsilon_i}(1 - \theta_i) + \theta_i}$ given $M_i = 0$. -/
noncomputable def selfPosteriorZeroProb (θᵢ εᵢ : ℝ) : ℝ :=
  θᵢ / (Real.exp (-εᵢ) * (1 - θᵢ) + θᵢ)

/-- Definitional unfolding of `selfPosteriorZeroProb`. -/
@[grind =]
lemma selfPosteriorZeroProb_def (θᵢ εᵢ : ℝ) :
    selfPosteriorZeroProb θᵢ εᵢ = θᵢ / (Real.exp (-εᵢ) * (1 - θᵢ) + θᵢ) := by
  rfl

/-- Cross-attribute posterior sensitivity probability under suppression
$\theta_1^{(ij)} =
\frac{f_1^{(ij)}(\epsilon_i)\theta_j}{1 - \theta_j + f_1^{(ij)}(\epsilon_i)\theta_j}$. -/
noncomputable def crossPosteriorZeroProbSuppressed (δ₁ δ₂ θⱼ εᵢ : ℝ) : ℝ :=
  (suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ) /
    (1 - θⱼ + suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ)

/-- Definitional unfolding of `crossPosteriorZeroProbSuppressed`. -/
@[grind =]
lemma crossPosteriorZeroProbSuppressed_def (δ₁ δ₂ θⱼ εᵢ : ℝ) :
    crossPosteriorZeroProbSuppressed δ₁ δ₂ θⱼ εᵢ =
      (suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ) /
        (1 - θⱼ + suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ) := by
  rfl

/-- Cross-attribute posterior sensitivity probability under release
$\theta_2^{(ij)} = \frac{f_2^{(ij)}\theta_j}{1 - \theta_j + f_2^{(ij)}\theta_j}$. -/
noncomputable def crossPosteriorZeroProbReleased (δ₁ δ₂ θⱼ : ℝ) : ℝ :=
  (releaseLeakageFactor δ₁ δ₂ * θⱼ) / (1 - θⱼ + releaseLeakageFactor δ₁ δ₂ * θⱼ)

/-- Definitional unfolding of `crossPosteriorZeroProbReleased`. -/
@[grind =]
lemma crossPosteriorZeroProbReleased_def (δ₁ δ₂ θⱼ : ℝ) :
    crossPosteriorZeroProbReleased δ₁ δ₂ θⱼ =
      (releaseLeakageFactor δ₁ δ₂ * θⱼ) / (1 - θⱼ + releaseLeakageFactor δ₁ δ₂ * θⱼ) := by
  rfl

/-- Posterior odds identity $\frac{\theta_1^{(ij)}}{1 - \theta_1^{(ij)}} =
f_1^{(ij)}(\epsilon_i)\frac{\theta_j}{1 - \theta_j}$ under suppression. -/
theorem crossPosteriorZeroProbSuppressed_odds {δ₁ δ₂ θⱼ εᵢ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hεᵢ : 0 ≤ εᵢ) (hθ₀ : 0 ≤ θⱼ) (hθ₁ : θⱼ < 1) :
    crossPosteriorZeroProbSuppressed δ₁ δ₂ θⱼ εᵢ /
      (1 - crossPosteriorZeroProbSuppressed δ₁ δ₂ θⱼ εᵢ) =
      suppressionLeakageFactor δ₁ δ₂ εᵢ * (θⱼ / (1 - θⱼ)) := by
  have hf1 : 0 < suppressionLeakageFactor δ₁ δ₂ εᵢ := suppressionLeakageFactor_pos hδ₁ hδ₂ hεᵢ
  have h1_sub : 0 < 1 - θⱼ := sub_pos.mpr hθ₁
  have hden_pos : 0 < 1 - θⱼ + suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ := by
    have hmul : 0 ≤ suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ := mul_nonneg hf1.le hθ₀
    linarith
  have hden_ne : 1 - θⱼ + suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ ≠ 0 := hden_pos.ne'
  have h1_ne : 1 - θⱼ ≠ 0 := h1_sub.ne'
  have hcomp : 1 - crossPosteriorZeroProbSuppressed δ₁ δ₂ θⱼ εᵢ =
      (1 - θⱼ) / (1 - θⱼ + suppressionLeakageFactor δ₁ δ₂ εᵢ * θⱼ) := by
    rw [crossPosteriorZeroProbSuppressed_def]
    field_simp
    ring
  rw [hcomp, crossPosteriorZeroProbSuppressed_def]
  field_simp

/-- Posterior odds identity $\frac{\theta_2^{(ij)}}{1 - \theta_2^{(ij)}} =
f_2^{(ij)}\frac{\theta_j}{1 - \theta_j}$ under release. -/
theorem crossPosteriorZeroProbReleased_odds {δ₁ δ₂ θⱼ : ℝ}
    (hδ₁ : δ₁ ≤ 1) (hδ₂ : δ₂ < 1) (hθ₀ : 0 ≤ θⱼ) (hθ₁ : θⱼ < 1) :
    crossPosteriorZeroProbReleased δ₁ δ₂ θⱼ /
      (1 - crossPosteriorZeroProbReleased δ₁ δ₂ θⱼ) =
      releaseLeakageFactor δ₁ δ₂ * (θⱼ / (1 - θⱼ)) := by
  have hf2_nn : 0 ≤ releaseLeakageFactor δ₁ δ₂ := by
    rw [releaseLeakageFactor_def]
    exact div_nonneg (sub_nonneg.mpr hδ₁) (sub_pos.mpr hδ₂).le
  have h1_sub : 0 < 1 - θⱼ := sub_pos.mpr hθ₁
  have hden_pos : 0 < 1 - θⱼ + releaseLeakageFactor δ₁ δ₂ * θⱼ := by
    have hmul : 0 ≤ releaseLeakageFactor δ₁ δ₂ * θⱼ := mul_nonneg hf2_nn hθ₀
    linarith
  have hden_ne : 1 - θⱼ + releaseLeakageFactor δ₁ δ₂ * θⱼ ≠ 0 := hden_pos.ne'
  have h1_ne : 1 - θⱼ ≠ 0 := h1_sub.ne'
  have hcomp : 1 - crossPosteriorZeroProbReleased δ₁ δ₂ θⱼ =
      (1 - θⱼ) / (1 - θⱼ + releaseLeakageFactor δ₁ δ₂ * θⱼ) := by
    rw [crossPosteriorZeroProbReleased_def]
    field_simp
    ring
  rw [hcomp, crossPosteriorZeroProbReleased_def]
  field_simp

private lemma prob_zero_of_odds_eq {p r : ℝ} (hp1 : 1 - p ≠ 0) (hr : 1 + r ≠ 0)
    (hodds : p / (1 - p) = r) : p = r / (1 + r) := by
  have hmul : p = r * (1 - p) := (div_eq_iff hp1).mp hodds
  have hlin : p * (1 + r) = r := by linarith
  exact (eq_div_iff hr).mpr hlin

private lemma condEntropyRVReal_fin_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U V : Ω → Fin 2} (hU : Measurable U) (hV : Measurable V) :
    InformationTheory.condEntropyRVReal U V μ =
      Real.binEntropy ((μ[|V ⁻¹' {0}]).real (U ⁻¹' {0})) * μ.real (V ⁻¹' {0}) +
        Real.binEntropy ((μ[|V ⁻¹' {1}]).real (U ⁻¹' {0})) * μ.real (V ⁻¹' {1}) := by
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
    Measure.snd_map_prodMk₀ hU.aemeasurable hV.aemeasurable, Fin.sum_univ_two]
  have hterm : ∀ m : Fin 2,
      (∑ x : Fin 2, (μ.map fun ω ↦ (U ω, V ω)).real {(x, m)} *
          Real.log ((μ.map V).real {m} / (μ.map fun ω ↦ (U ω, V ω)).real {(x, m)})) =
        Real.binEntropy ((μ[|V ⁻¹' {m}]).real (U ⁻¹' {0})) * μ.real (V ⁻¹' {m}) := fun m ↦ by
    have hmV : MeasurableSet (V ⁻¹' {m}) := hV (measurableSet_singleton m)
    have hmU0 : MeasurableSet (U ⁻¹' {0}) := hU (measurableSet_singleton 0)
    have hmapV : (μ.map V).real {m} = μ.real (V ⁻¹' {m}) := by
      rw [Measure.real, Measure.map_apply hV (measurableSet_singleton m), ← Measure.real]
    have hmapUV : ∀ x : Fin 2,
        (μ.map fun ω ↦ (U ω, V ω)).real {(x, m)} = μ.real (U ⁻¹' {x} ∩ V ⁻¹' {m}) := fun x ↦ by
      rw [Measure.real, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton (x, m)),
        ← Set.singleton_prod_singleton, Set.mk_preimage_prod, ← Measure.real]
    rw [Fin.sum_univ_two, hmapV, hmapUV 0, hmapUV 1]
    by_cases hVm : μ (V ⁻¹' {m}) = 0
    · have hVm_r : μ.real (V ⁻¹' {m}) = 0 := by simp [Measure.real, hVm]
      have h0_r : μ.real (U ⁻¹' {0} ∩ V ⁻¹' {m}) = 0 := by
        simp [Measure.real, measure_mono_null Set.inter_subset_right hVm]
      have h1_r : μ.real (U ⁻¹' {1} ∩ V ⁻¹' {m}) = 0 := by
        simp [Measure.real, measure_mono_null Set.inter_subset_right hVm]
      simp [hVm_r, h0_r, h1_r]
    · have hVm_pos : 0 < μ.real (V ⁻¹' {m}) := ENNReal.toReal_pos hVm (measure_ne_top μ _)
      have hVm_ne : μ.real (V ⁻¹' {m}) ≠ 0 := hVm_pos.ne'
      have hsum_x : μ.real (U ⁻¹' {0} ∩ V ⁻¹' {m}) + μ.real (U ⁻¹' {1} ∩ V ⁻¹' {m}) =
          μ.real (V ⁻¹' {m}) := by
        have hsplit := measure_inter_add_sdiff (V ⁻¹' {m}) hmU0 (μ := μ)
        rw [Set.sdiff_eq_compl_inter, Set.inter_comm (U ⁻¹' {0})ᶜ, fin_two_compl_zero_opt,
          Set.inter_comm (V ⁻¹' {m}), Set.inter_comm (V ⁻¹' {m})] at hsplit
        have h1 := congrArg ENNReal.toReal hsplit
        rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
          ← Measure.real, ← Measure.real, ← Measure.real] at h1
      have hcond0 : (μ[|V ⁻¹' {m}]).real (U ⁻¹' {0}) =
          μ.real (U ⁻¹' {0} ∩ V ⁻¹' {m}) / μ.real (V ⁻¹' {m}) := by
        rw [Measure.real, cond_apply hmV, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ← Measure.real, ← Measure.real, div_eq_inv_mul]
      have h1_sub : 1 - μ.real (U ⁻¹' {0} ∩ V ⁻¹' {m}) / μ.real (V ⁻¹' {m}) =
          μ.real (U ⁻¹' {1} ∩ V ⁻¹' {m}) / μ.real (V ⁻¹' {m}) := by
        field_simp; linarith
      have hlog_piece : ∀ p : ℝ,
          p * Real.log (μ.real (V ⁻¹' {m}) / p) =
            Real.negMulLog (p / μ.real (V ⁻¹' {m})) * μ.real (V ⁻¹' {m}) := fun p ↦ by
        by_cases hp : p = 0
        · simp [hp]
        · rw [Real.negMulLog, Real.log_div hp hVm_ne, Real.log_div hVm_ne hp]
          field_simp; ring
      rw [hlog_piece (μ.real (U ⁻¹' {0} ∩ V ⁻¹' {m})),
        hlog_piece (μ.real (U ⁻¹' {1} ∩ V ⁻¹' {m})),
        hcond0, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1_sub]
      ring
  rw [hterm 0, hterm 1]

/-- Under `IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ`, the self-posterior sensitivity probability
$\mu[\mid M_i = 0](X_i = 0)$ equals `selfPosteriorZeroProb (μ.real (Xᵢ ⁻¹' {0})) εᵢ`. -/
lemma posteriorZeroProb_self_osd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) :
    (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {0}) = selfPosteriorZeroProb (μ.real (Xᵢ ⁻¹' {0})) εᵢ := by
  have hmMi0 : MeasurableSet (Mᵢ ⁻¹' {0}) := hosd.measurable_M (measurableSet_singleton 0)
  have hsum := prob_real_add_fin_two_opt μ hosd.measurable_X
  have hX1 : μ.real (Xᵢ ⁻¹' {1}) = 1 - μ.real (Xᵢ ⁻¹' {0}) := by linarith
  rw [Measure.real, cond_apply hmMi0, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, hosd.measureReal_zero_zero, hosd.measureReal_M_zero, hX1,
    selfPosteriorZeroProb_def, div_eq_inv_mul, add_comm]

/-- Self-attribute binary-entropy mutual information formula under OSDPRR
(`\label{subsec:choice}`, `main.tex` line 207):
$I(X_i; M_i) = H(X_i) - H_2(\theta_1^{(ii)})\,\mathbb{P}(M_i = 0)$. -/
theorem toReal_mutualInfoRV_self_osd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) :
    (InformationTheory.mutualInfoRV Xᵢ Mᵢ μ).toReal =
      InformationTheory.shannonEntropyRVReal Xᵢ μ -
        Real.binEntropy (selfPosteriorZeroProb (μ.real (Xᵢ ⁻¹' {0})) εᵢ) *
          μ.real (Mᵢ ⁻¹' {0}) := by
  rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      hosd.measurable_X.aemeasurable hosd.measurable_M.aemeasurable,
    condEntropyRVReal_fin_two μ hosd.measurable_X hosd.measurable_M,
    posteriorZeroProb_self_osd hosd]
  have hterm1 : Real.binEntropy ((μ[|Mᵢ ⁻¹' {1}]).real (Xᵢ ⁻¹' {0})) * μ.real (Mᵢ ⁻¹' {1}) =
      0 := by
    by_cases hM1 : μ (Mᵢ ⁻¹' {1}) = 0
    · simp [Measure.real, hM1]
    · have hmMi1 : MeasurableSet (Mᵢ ⁻¹' {1}) := hosd.measurable_M (measurableSet_singleton 1)
      have hc0 : (μ[|Mᵢ ⁻¹' {1}]).real (Xᵢ ⁻¹' {0}) = 0 := by
        rw [Measure.real, cond_apply hmMi1, Set.inter_comm, hosd.measure_zero_one, mul_zero,
          ENNReal.toReal_zero]
      rw [hc0, Real.binEntropy_zero, zero_mul]
  rw [hterm1, add_zero]

/-- Expanded self-attribute binary-entropy mutual information formula under OSDPRR
(`main.tex` lines 199–207):
$I(X_i; M_i) = H(X_i) - H_2(\theta_1^{(ii)})(\theta_i + e^{-\epsilon_i}(1 - \theta_i))$. -/
theorem toReal_mutualInfoRV_self_osd_expanded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) :
    (InformationTheory.mutualInfoRV Xᵢ Mᵢ μ).toReal =
      InformationTheory.shannonEntropyRVReal Xᵢ μ -
        Real.binEntropy (selfPosteriorZeroProb (μ.real (Xᵢ ⁻¹' {0})) εᵢ) *
          (μ.real (Xᵢ ⁻¹' {0}) + Real.exp (-εᵢ) * (1 - μ.real (Xᵢ ⁻¹' {0}))) := by
  have hsum := prob_real_add_fin_two_opt μ hosd.measurable_X
  have hX1 : μ.real (Xᵢ ⁻¹' {1}) = 1 - μ.real (Xᵢ ⁻¹' {0}) := by linarith
  rw [toReal_mutualInfoRV_self_osd hosd, hosd.measureReal_M_zero, hX1]

private lemma shannonEntropyRVReal_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : ι → ℝ) (k : ι) :
    InformationTheory.shannonEntropyRVReal (fun ω ↦ P k (ω.1 k)) (osdprrPiMeasure μ P hP ε) =
      InformationTheory.shannonEntropyRVReal (fun r ↦ P k (r k)) μ := by
  have hmPk : Measurable (fun r : ∀ l, R l ↦ P k (r k)) := (hP k).comp (measurable_pi_apply k)
  have hmap : (osdprrPiMeasure μ P hP ε).map (fun ω ↦ P k (ω.1 k)) =
      μ.map (fun r ↦ P k (r k)) := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    change ((osdprrPiMeasure μ P hP ε).map ((fun r ↦ P k (r k)) ∘ Prod.fst)) {b} =
      (μ.map (fun r ↦ P k (r k))) {b}
    rw [Measure.map_apply (hmPk.comp measurable_fst) (measurableSet_singleton b),
      Measure.map_apply hmPk (measurableSet_singleton b)]
    exact osdprrPiMeasure_sens_preimage μ P hP ε k b
  rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def, hmap]

/-- Concrete `osdprrPiMeasure` instantiation of the self-attribute mutual-information closed form
(`main.tex` lines 196–209), expressed entirely in terms of $\epsilon_i$ and prior quantities of
$(\mu, P)$. -/
theorem toReal_mutualInfoRV_self_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι}
    (hε : 0 ≤ ε i) :
    (InformationTheory.mutualInfoRV
        (fun ω ↦ P i (ω.1 i)) (fun ω ↦ releaseIndicator (ω.2 i))
        (osdprrPiMeasure μ P hP ε)).toReal =
      InformationTheory.shannonEntropyRVReal (fun r ↦ P i (r i)) μ -
        Real.binEntropy
          (selfPosteriorZeroProb (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0})) (ε i)) *
          (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) +
            Real.exp (-ε i) * (1 - μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}))) := by
  have hXi0 : (osdprrPiMeasure μ P hP ε).real ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0}) =
      μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) := by
    simp [Measure.real, osdprrPiMeasure_sens_preimage]
  rw [toReal_mutualInfoRV_self_osd_expanded (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hε),
    shannonEntropyRVReal_osdprrPiMeasure, hXi0]

/-- Under `IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ` and `IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ` with
$\mu(X_j = 1) \neq 0$, the suppressed cross-posterior sensitivity probability
$\mu[\mid M_i = 0](X_j = 0)$ equals `crossPosteriorZeroProbSuppressed δ₁ δ₂ θⱼ εᵢ`. -/
lemma posteriorZeroProb_cross_suppressed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) (hcind : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hXⱼ : Measurable Xⱼ) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0) :
    (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) =
      crossPosteriorZeroProbSuppressed
        (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) (μ.real (Xⱼ ⁻¹' {0})) εᵢ := by
  by_cases hXj0 : μ (Xⱼ ⁻¹' {0}) = 0
  · have hθ0 : μ.real (Xⱼ ⁻¹' {0}) = 0 := by simp [Measure.real, hXj0]
    have hc0 : (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) = 0 := by
      simp [Measure.real, cond_absolutelyContinuous hXj0]
    simp [hc0, hθ0, crossPosteriorZeroProbSuppressed_def]
  · have hMi0_ne : μ (Mᵢ ⁻¹' {0}) ≠ 0 := fun h0 ↦ by
      have hpos := hosd.measureReal_M_zero_pos
      simp [Measure.real, h0] at hpos
    have _ : IsProbabilityMeasure (μ[|Mᵢ ⁻¹' {0}]) := cond_isProbabilityMeasure hMi0_ne
    have hsum_cond := prob_real_add_fin_two_opt (μ[|Mᵢ ⁻¹' {0}]) hXⱼ
    have hsum_prior := prob_real_add_fin_two_opt μ hXⱼ
    have hmMi0 : MeasurableSet (Mᵢ ⁻¹' {0}) := hosd.measurable_M (measurableSet_singleton 0)
    have hc1_pos : 0 < (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {1}) :=
      ENNReal.toReal_pos
        (cond_pos_of_inter_ne_zero hmMi0
          (by rw [Set.inter_comm]; exact measure_inter_M_zero_ne_zero hosd hcind hXj1)).ne'
        (measure_ne_top _ _)
    have hX1_pos : 0 < μ.real (Xⱼ ⁻¹' {1}) := ENNReal.toReal_pos hXj1 (measure_ne_top μ _)
    have hf1_pos : 0 < suppressionLeakageFactor
        (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) εᵢ :=
      suppressionLeakageFactor_pos (condSensZeroProb_nonneg μ Xᵢ Xⱼ)
        (condSensOneProb_nonneg μ Xᵢ Xⱼ) hosd.eps_nonneg
    have hratio := dependent_posterior_ratio_suppressed hosd hcind hXj0 hXj1
    rw [show (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {1}) =
          1 - (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) by linarith,
        show μ.real (Xⱼ ⁻¹' {1}) = 1 - μ.real (Xⱼ ⁻¹' {0}) by linarith] at hratio
    have h1_sub_p : 1 - (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) ≠ 0 := by linarith
    have h1_sub_θ : 0 < 1 - μ.real (Xⱼ ⁻¹' {0}) := by linarith
    have hθ_nn : 0 ≤ μ.real (Xⱼ ⁻¹' {0}) := measureReal_nonneg
    have hr_pos : 0 < 1 + suppressionLeakageFactor
        (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) εᵢ *
          (μ.real (Xⱼ ⁻¹' {0}) / (1 - μ.real (Xⱼ ⁻¹' {0}))) := by
      have hmul : 0 ≤ suppressionLeakageFactor
          (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) εᵢ *
            (μ.real (Xⱼ ⁻¹' {0}) / (1 - μ.real (Xⱼ ⁻¹' {0}))) :=
        mul_nonneg hf1_pos.le (div_nonneg hθ_nn h1_sub_θ.le)
      linarith
    rw [prob_zero_of_odds_eq h1_sub_p hr_pos.ne' hratio, crossPosteriorZeroProbSuppressed_def]
    have h1_ne : 1 - μ.real (Xⱼ ⁻¹' {0}) ≠ 0 := h1_sub_θ.ne'
    field_simp

/-- Under `IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ` and `IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ` with
$\mu(X_j = 1) \neq 0$ and $\delta_2^{(ij)} \neq 1$, the released cross-posterior sensitivity
probability $\mu[\mid M_i = 1](X_j = 0)$ equals `crossPosteriorZeroProbReleased δ₁ δ₂ θⱼ`. -/
lemma posteriorZeroProb_cross_released {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ) (hcind : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hXⱼ : Measurable Xⱼ) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ Xᵢ Xⱼ ≠ 1) :
    (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {0}) =
      crossPosteriorZeroProbReleased
        (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) (μ.real (Xⱼ ⁻¹' {0})) := by
  by_cases hXj0 : μ (Xⱼ ⁻¹' {0}) = 0
  · have hθ0 : μ.real (Xⱼ ⁻¹' {0}) = 0 := by simp [Measure.real, hXj0]
    have hc0 : (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {0}) = 0 := by
      simp [Measure.real, cond_absolutelyContinuous hXj0]
    simp [hc0, hθ0, crossPosteriorZeroProbReleased_def]
  · have hinter_ne := measure_inter_M_one_ne_zero hosd hcind hXj1 hδ₂
    have hMi1_ne : μ (Mᵢ ⁻¹' {1}) ≠ 0 :=
      fun h0 ↦ hinter_ne (measure_mono_null Set.inter_subset_right h0)
    have _ : IsProbabilityMeasure (μ[|Mᵢ ⁻¹' {1}]) := cond_isProbabilityMeasure hMi1_ne
    have hsum_cond := prob_real_add_fin_two_opt (μ[|Mᵢ ⁻¹' {1}]) hXⱼ
    have hsum_prior := prob_real_add_fin_two_opt μ hXⱼ
    have hmMi1 : MeasurableSet (Mᵢ ⁻¹' {1}) := hosd.weak.measurable_M (measurableSet_singleton 1)
    have hc1_pos : 0 < (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {1}) :=
      ENNReal.toReal_pos
        (cond_pos_of_inter_ne_zero hmMi1 (by rwa [Set.inter_comm])).ne'
        (measure_ne_top _ _)
    have hX1_pos : 0 < μ.real (Xⱼ ⁻¹' {1}) := ENNReal.toReal_pos hXj1 (measure_ne_top μ _)
    have hf2_nn : 0 ≤ releaseLeakageFactor
        (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) := by
      rw [releaseLeakageFactor_def]
      exact div_nonneg (sub_nonneg.mpr (condSensZeroProb_le_one μ Xᵢ Xⱼ))
        (sub_nonneg.mpr (condSensOneProb_le_one μ Xᵢ Xⱼ))
    have hratio := dependent_posterior_ratio_released hosd hcind hXj0 hXj1 hδ₂
    rw [show (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {1}) =
          1 - (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {0}) by linarith,
        show μ.real (Xⱼ ⁻¹' {1}) = 1 - μ.real (Xⱼ ⁻¹' {0}) by linarith] at hratio
    have h1_sub_p : 1 - (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {0}) ≠ 0 := by linarith
    have h1_sub_θ : 0 < 1 - μ.real (Xⱼ ⁻¹' {0}) := by linarith
    have hθ_nn : 0 ≤ μ.real (Xⱼ ⁻¹' {0}) := measureReal_nonneg
    have hr_pos : 0 < 1 + releaseLeakageFactor
        (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) *
          (μ.real (Xⱼ ⁻¹' {0}) / (1 - μ.real (Xⱼ ⁻¹' {0}))) := by
      have hmul : 0 ≤ releaseLeakageFactor
          (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) *
            (μ.real (Xⱼ ⁻¹' {0}) / (1 - μ.real (Xⱼ ⁻¹' {0}))) :=
        mul_nonneg hf2_nn (div_nonneg hθ_nn h1_sub_θ.le)
      linarith
    rw [prob_zero_of_odds_eq h1_sub_p hr_pos.ne' hratio, crossPosteriorZeroProbReleased_def]
    have h1_ne : 1 - μ.real (Xⱼ ⁻¹' {0}) ≠ 0 := h1_sub_θ.ne'
    field_simp

/-- Cross-attribute binary-entropy mutual information formula under OSDPRR
(`\label{subsec:choice}`, `main.tex` lines 215–216):
$I(X_j; M_i) = H(X_j) - H_2(\theta_1^{(ij)})(\theta_i + e^{-\epsilon_i}(1 - \theta_i))
  - H_2(\theta_2^{(ij)})(1 - e^{-\epsilon_i})(1 - \theta_i)$. -/
theorem toReal_mutualInfoRV_cross_osd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) (hcind : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hXⱼ : Measurable Xⱼ) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ Xᵢ Xⱼ ≠ 1) :
    (InformationTheory.mutualInfoRV Xⱼ Mᵢ μ).toReal =
      InformationTheory.shannonEntropyRVReal Xⱼ μ -
        Real.binEntropy
          (crossPosteriorZeroProbSuppressed
            (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ)
            (μ.real (Xⱼ ⁻¹' {0})) εᵢ) *
          (μ.real (Xᵢ ⁻¹' {0}) + Real.exp (-εᵢ) * (1 - μ.real (Xᵢ ⁻¹' {0}))) -
        Real.binEntropy
          (crossPosteriorZeroProbReleased
            (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ)
            (μ.real (Xⱼ ⁻¹' {0}))) *
          ((1 - Real.exp (-εᵢ)) * (1 - μ.real (Xᵢ ⁻¹' {0}))) := by
  have hsum_Xi := prob_real_add_fin_two_opt μ hosd.measurable_X
  have hXi1 : μ.real (Xᵢ ⁻¹' {1}) = 1 - μ.real (Xᵢ ⁻¹' {0}) := by linarith
  have hMi0 : μ.real (Mᵢ ⁻¹' {0}) =
      μ.real (Xᵢ ⁻¹' {0}) + Real.exp (-εᵢ) * (1 - μ.real (Xᵢ ⁻¹' {0})) := by
    rw [hosd.measureReal_M_zero, hXi1]
  have hMi1 : μ.real (Mᵢ ⁻¹' {1}) = (1 - Real.exp (-εᵢ)) * (1 - μ.real (Xᵢ ⁻¹' {0})) := by
    rw [hosd.measureReal_M_one, hXi1]
  rw [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      hXⱼ.aemeasurable hosd.measurable_M.aemeasurable,
    condEntropyRVReal_fin_two μ hXⱼ hosd.measurable_M,
    posteriorZeroProb_cross_suppressed hosd hcind hXⱼ hXj1, hMi0, hMi1]
  rcases eq_or_lt_of_le hosd.eps_nonneg with rfl | hε_pos
  · simp [Real.exp_zero]
  · have hosd_strict : IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ := by
      rw [isOSDPRRMechanism_def]
      exact ⟨hε_pos, hosd.measurable_X, hosd.measurable_M, hosd.measure_zero_zero,
        hosd.measure_one_zero⟩
    rw [posteriorZeroProb_cross_released hosd_strict hcind hXⱼ hXj1 hδ₂]
    ring

/-- Concrete `osdprrPiMeasure` instantiation of the cross-attribute mutual-information closed form
(`main.tex` lines 215–221), discharging `IsOSDPRRMechanismWeak` and `IsCondIndepGiven`. -/
theorem toReal_mutualInfoRV_cross_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι} (j : ι)
    (hε : 0 ≤ ε i)
    (hXj1 : μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) ≠ 1) :
    (InformationTheory.mutualInfoRV
        (fun ω ↦ P j (ω.1 j)) (fun ω ↦ releaseIndicator (ω.2 i))
        (osdprrPiMeasure μ P hP ε)).toReal =
      InformationTheory.shannonEntropyRVReal (fun r ↦ P j (r j)) μ -
        Real.binEntropy
          (crossPosteriorZeroProbSuppressed
            (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
            (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
            (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0})) (ε i)) *
          (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) +
            Real.exp (-ε i) * (1 - μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}))) -
        Real.binEntropy
          (crossPosteriorZeroProbReleased
            (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
            (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
            (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}))) *
          ((1 - Real.exp (-ε i)) * (1 - μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}))) := by
  have hmXj : Measurable (fun ω : (∀ l, R l) × (∀ l, Suppressed (R l)) ↦ P j (ω.1 j)) :=
    (hP j).comp ((measurable_pi_apply j).comp measurable_fst)
  have h1 := osdprrPiMeasure_sens_preimage μ P hP ε j 1
  have hXi0 : (osdprrPiMeasure μ P hP ε).real ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0}) =
      μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) := by
    simp [Measure.real, osdprrPiMeasure_sens_preimage]
  have hXj0 : (osdprrPiMeasure μ P hP ε).real ((fun ω ↦ P j (ω.1 j)) ⁻¹' {0}) =
      μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}) := by
    simp [Measure.real, osdprrPiMeasure_sens_preimage]
  have hmain := toReal_mutualInfoRV_cross_osd
    (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hε)
    (condIndep_osdprrPiMeasure μ P hP j hε) hmXj (by rwa [h1])
    (by rwa [condSensOneProb_osdprrPiMeasure])
  rw [shannonEntropyRVReal_osdprrPiMeasure, condSensZeroProb_osdprrPiMeasure,
    condSensOneProb_osdprrPiMeasure, hXi0, hXj0] at hmain
  exact hmain

/-- Strict positivity of self mutual information $I(X_i; M_i) > 0$ under OSDPRR whenever
$\epsilon_i > 0$, $\mu(X_i = 0) \neq 0$, and $\mu(X_i = 1) \neq 0$. -/
theorem mutualInfoRV_self_pos_of_osd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Mᵢ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ)
    (hX0 : μ (Xᵢ ⁻¹' {0}) ≠ 0) (hX1 : μ (Xᵢ ⁻¹' {1}) ≠ 0) :
    0 < (InformationTheory.mutualInfoRV Xᵢ Mᵢ μ).toReal := by
  by_contra hle
  push Not at hle
  have hzero_r : (InformationTheory.mutualInfoRV Xᵢ Mᵢ μ).toReal = 0 :=
    le_antisymm hle ENNReal.toReal_nonneg
  have hzero : InformationTheory.mutualInfoRV Xᵢ Mᵢ μ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero_r).resolve_right
      (InformationTheory.mutualInfoRV_ne_top_of_fintype Xᵢ Mᵢ μ)
  have hind : Xᵢ ⟂ᵢ[μ] Mᵢ :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      hosd.weak.measurable_X.aemeasurable hosd.weak.measurable_M.aemeasurable).mp hzero
  have hm := hind.measure_inter_preimage_eq_mul {0} {1}
    (measurableSet_singleton 0) (measurableSet_singleton 1)
  rw [hosd.weak.measure_zero_one, eq_comm, mul_eq_zero] at hm
  have hX1_pos : 0 < μ.real (Xᵢ ⁻¹' {1}) := ENNReal.toReal_pos hX1 (measure_ne_top μ _)
  have hM1_pos : 0 < μ.real (Mᵢ ⁻¹' {1}) := hosd.measureReal_M_one_pos hX1_pos
  have hM1_ne : μ (Mᵢ ⁻¹' {1}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hM1_pos
  exact hm.elim hX0 hM1_ne

end MutualInformationFormulas

/-! ### Overall leakage and utility-privacy optimization -/

section OptimizationProblem

/-- Overall information leakage $I_i(\epsilon_i) = I(X_i; M_i) + \sum_{j \neq i} I(X_j; M_i)$ from
releasing attribute `i` via OSDPRR with parameter `εᵢ` on database prior `μ` and sensitivity
policies `P`. -/
noncomputable def overallLeakage {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) : ℝ :=
  let ν := osdprrPiMeasure μ P hP (fun _ ↦ εᵢ)
  (InformationTheory.mutualInfoRV
      (fun ω ↦ P i (ω.1 i)) (fun ω ↦ releaseIndicator (ω.2 i)) ν).toReal +
    ∑ j ∈ Finset.univ.erase i,
      (InformationTheory.mutualInfoRV
        (fun ω ↦ P j (ω.1 j)) (fun ω ↦ releaseIndicator (ω.2 i)) ν).toReal

/-- Definitional unfolding of `overallLeakage`. -/
lemma overallLeakage_def {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) :
    overallLeakage μ P hP i εᵢ =
      (InformationTheory.mutualInfoRV
          (fun ω ↦ P i (ω.1 i)) (fun ω ↦ releaseIndicator (ω.2 i))
          (osdprrPiMeasure μ P hP (fun _ ↦ εᵢ))).toReal +
        ∑ j ∈ Finset.univ.erase i,
          (InformationTheory.mutualInfoRV
            (fun ω ↦ P j (ω.1 j)) (fun ω ↦ releaseIndicator (ω.2 i))
            (osdprrPiMeasure μ P hP (fun _ ↦ εᵢ))).toReal := by
  rfl

/-- `overallLeakage` equals the full sum $\sum_k I(X_k; M_i)$ over all attributes
$k \in \iota$. -/
lemma overallLeakage_eq_sum_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) :
    overallLeakage μ P hP i εᵢ =
      ∑ k : ι,
        (InformationTheory.mutualInfoRV
          (fun ω ↦ P k (ω.1 k)) (fun ω ↦ releaseIndicator (ω.2 i))
          (osdprrPiMeasure μ P hP (fun _ ↦ εᵢ))).toReal := by
  rw [overallLeakage_def]
  exact Finset.add_sum_erase Finset.univ
    (fun k : ι ↦ (InformationTheory.mutualInfoRV
      (fun ω ↦ P k (ω.1 k)) (fun ω ↦ releaseIndicator (ω.2 i))
      (osdprrPiMeasure μ P hP (fun _ ↦ εᵢ))).toReal)
    (Finset.mem_univ i)

/-- On `osdprrPiMeasure μ P hP ε` for any parameter vector `ε : ι → ℝ`, the mutual information sum
for query `Mᵢ` agrees with `overallLeakage μ P hP i (ε i)`. -/
theorem overallLeakage_eq_osdprrPiMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : ι → ℝ) (i : ι) :
    (InformationTheory.mutualInfoRV
        (fun ω ↦ P i (ω.1 i)) (fun ω ↦ releaseIndicator (ω.2 i))
        (osdprrPiMeasure μ P hP ε)).toReal +
      ∑ j ∈ Finset.univ.erase i,
        (InformationTheory.mutualInfoRV
          (fun ω ↦ P j (ω.1 j)) (fun ω ↦ releaseIndicator (ω.2 i))
          (osdprrPiMeasure μ P hP ε)).toReal =
      overallLeakage μ P hP i (ε i) := by
  have hmap_eq : ∀ k : ι,
      (osdprrPiMeasure μ P hP ε).map
          (fun ω ↦ (P k (ω.1 k), releaseIndicator (ω.2 i))) =
        (osdprrPiMeasure μ P hP (fun _ ↦ ε i)).map
          (fun ω ↦ (P k (ω.1 k), releaseIndicator (ω.2 i))) := fun k ↦ by
    have hmX : Measurable (fun r : ∀ l, R l ↦ P k (r k)) := (hP k).comp (measurable_pi_apply k)
    have hmM : Measurable (fun y : ∀ l, Suppressed (R l) ↦ releaseIndicator (y i)) :=
      measurable_releaseIndicator.comp (measurable_pi_apply i)
    have hmPair : Measurable
        (fun ω : (∀ l, R l) × (∀ l, Suppressed (R l)) ↦
          (P k (ω.1 k), releaseIndicator (ω.2 i))) :=
      (hmX.comp measurable_fst).prodMk (hmM.comp measurable_snd)
    refine Measure.ext_of_singleton fun ⟨x, m⟩ ↦ ?_
    rw [Measure.map_apply hmPair (measurableSet_singleton (x, m)),
      Measure.map_apply hmPair (measurableSet_singleton (x, m)),
      ← Set.singleton_prod_singleton,
      show ((fun ω : (∀ l, R l) × (∀ l, Suppressed (R l)) ↦
          (P k (ω.1 k), releaseIndicator (ω.2 i))) ⁻¹' ({x} ×ˢ {m})) =
        ((fun r ↦ P k (r k)) ⁻¹' {x}) ×ˢ ((fun y ↦ releaseIndicator (y i)) ⁻¹' {m}) by
        ext ⟨r, y⟩; simp,
      osdprrPiMeasure_def, osdprrPiMeasure_def,
      Measure.compProd_apply_prod (hmX (measurableSet_singleton x))
        (hmM (measurableSet_singleton m)),
      Measure.compProd_apply_prod (hmX (measurableSet_singleton x))
        (hmM (measurableSet_singleton m))]
    refine setLIntegral_congr_fun (hmX (measurableSet_singleton x)) fun r _ ↦ ?_
    have heval1 : (Measure.pi fun l ↦ osdprrKernel (P l) (hP l) (ε l) (r l))
        ((fun y ↦ releaseIndicator (y i)) ⁻¹' {m}) =
        (osdprrKernel (P i) (hP i) (ε i) (r i)) (releaseIndicator ⁻¹' {m}) :=
      (measurePreserving_eval (μ := fun l ↦ osdprrKernel (P l) (hP l) (ε l) (r l)) i)
        |>.measure_preimage
          (measurable_releaseIndicator (measurableSet_singleton m)).nullMeasurableSet
    have heval2 : (Measure.pi fun l ↦ osdprrKernel (P l) (hP l) (ε i) (r l))
        ((fun y ↦ releaseIndicator (y i)) ⁻¹' {m}) =
        (osdprrKernel (P i) (hP i) (ε i) (r i)) (releaseIndicator ⁻¹' {m}) :=
      (measurePreserving_eval (μ := fun l ↦ osdprrKernel (P l) (hP l) (ε i) (r l)) i)
        |>.measure_preimage
          (measurable_releaseIndicator (measurableSet_singleton m)).nullMeasurableSet
    rw [osdprrPiKernel_apply, osdprrPiKernel_apply]
    exact heval1.trans heval2.symm
  rw [overallLeakage_def]
  congr 1
  · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, hmap_eq i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, hmap_eq j]

/-- Explicit closed-form binary-entropy representation of `overallLeakage μ P hP i εᵢ` as a
function of $\epsilon_i$ and prior quantities of $(\mu, P)$ (`Introduction.tex` line 15, `main.tex`
lines 206–222). -/
theorem overallLeakage_eq_binEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) {εᵢ : ℝ} (hε : 0 ≤ εᵢ)
    (hXj1 : ∀ j, j ≠ i → μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0)
    (hδ₂ : ∀ j, j ≠ i → condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) ≠ 1) :
    overallLeakage μ P hP i εᵢ =
      (InformationTheory.shannonEntropyRVReal (fun r ↦ P i (r i)) μ -
        Real.binEntropy
          (selfPosteriorZeroProb (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0})) εᵢ) *
          (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) +
            Real.exp (-εᵢ) * (1 - μ.real ((fun r ↦ P i (r i)) ⁻¹' {0})))) +
      ∑ j ∈ Finset.univ.erase i,
        (InformationTheory.shannonEntropyRVReal (fun r ↦ P j (r j)) μ -
          Real.binEntropy
            (crossPosteriorZeroProbSuppressed
              (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
              (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
              (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0})) εᵢ) *
            (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) +
              Real.exp (-εᵢ) * (1 - μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}))) -
          Real.binEntropy
            (crossPosteriorZeroProbReleased
              (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
              (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
              (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}))) *
            ((1 - Real.exp (-εᵢ)) * (1 - μ.real ((fun r ↦ P i (r i)) ⁻¹' {0})))) := by
  rw [overallLeakage_def,
    toReal_mutualInfoRV_self_osdprrPiMeasure μ P hP (ε := fun _ ↦ εᵢ) hε]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : j ≠ i := Finset.ne_of_mem_erase hj
  exact toReal_mutualInfoRV_cross_osdprrPiMeasure μ P hP (ε := fun _ ↦ εᵢ) j hε
    (hXj1 j hij) (hδ₂ j hij)

/-- Nonnegativity of `overallLeakage`. -/
lemma overallLeakage_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) :
    0 ≤ overallLeakage μ P hP i εᵢ := by
  rw [overallLeakage_eq_sum_univ]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound $I_i(\epsilon_i) \le |\iota| \log 2$ for any probability prior `μ`. -/
lemma overallLeakage_le_card_mul_log_two {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) (εᵢ : ℝ) :
    overallLeakage μ P hP i εᵢ ≤ (Fintype.card ι : ℝ) * Real.log 2 := by
  let ν := osdprrPiMeasure μ P hP (fun _ ↦ εᵢ)
  rw [overallLeakage_eq_sum_univ]
  calc ∑ k : ι, (InformationTheory.mutualInfoRV
        (fun ω ↦ P k (ω.1 k)) (fun ω ↦ releaseIndicator (ω.2 i)) ν).toReal
      ≤ ∑ _k : ι, Real.log 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hmX : Measurable (fun ω : (∀ l, R l) × (∀ l, Suppressed (R l)) ↦ P k (ω.1 k)) :=
          (hP k).comp ((measurable_pi_apply k).comp measurable_fst)
        have hmM : Measurable (fun ω : (∀ l, R l) × (∀ l, Suppressed (R l)) ↦
            releaseIndicator (ω.2 i)) :=
          measurable_releaseIndicator.comp ((measurable_pi_apply i).comp measurable_snd)
        have hsub := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
          (P := ν) hmX.aemeasurable hmM.aemeasurable
        have hcond_nn := InformationTheory.condEntropyRVReal_nonneg
          (fun ω ↦ P k (ω.1 k)) (fun ω ↦ releaseIndicator (ω.2 i)) ν
        have _ : IsProbabilityMeasure (ν.map fun ω ↦ P k (ω.1 k)) :=
          (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
        have hle_card := InformationTheory.shannonEntropyReal_le_log_card
          (ν.map fun ω ↦ P k (ω.1 k))
        rw [Fintype.card_fin, Nat.cast_ofNat, ← InformationTheory.shannonEntropyRVReal_def]
          at hle_card
        linarith
    _ = (Fintype.card ι : ℝ) * Real.log 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- At $\epsilon_i = 0$, every record is deterministically suppressed and the overall information
leakage vanishes: $I_i(0) = 0$. -/
@[simp, grind =]
theorem overallLeakage_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (i : ι) :
    overallLeakage μ P hP i 0 = 0 := by
  let ν := osdprrPiMeasure μ P hP (fun _ ↦ 0)
  have hosd := isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP (ε := fun _ ↦ 0) (i := i) le_rfl
  have hM1_r : ν.real ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {1}) = 0 := by
    have h := hosd.measureReal_M_one
    simp only [neg_zero, Real.exp_zero, sub_self, zero_mul] at h
    exact h
  have hM1 : ν ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {1}) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hM1_r).resolve_right (measure_ne_top ν _)
  have hmap_dirac : ν.map (fun ω ↦ releaseIndicator (ω.2 i)) = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun m ↦ ?_
    rw [Measure.map_apply hosd.measurable_M (measurableSet_singleton m),
      Measure.dirac_apply' _ (measurableSet_singleton m)]
    fin_cases m
    · have hsum := prob_real_add_fin_two_opt ν hosd.measurable_M
      rw [hM1_r, add_zero] at hsum
      have h0 : ν ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}) = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real, hsum,
          ENNReal.ofReal_one]
      simp [h0]
    · simp [hM1]
  rw [overallLeakage_eq_sum_univ]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmX : Measurable (fun ω : (∀ l, R l) × (∀ l, Suppressed (R l)) ↦ P k (ω.1 k)) :=
    (hP k).comp ((measurable_pi_apply k).comp measurable_fst)
  rw [InformationTheory.mutualInfoRV_comm hmX.aemeasurable hosd.measurable_M.aemeasurable]
  have hsub := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (P := ν) hosd.measurable_M.aemeasurable hmX.aemeasurable
  have hHM : InformationTheory.shannonEntropyRVReal (fun ω ↦ releaseIndicator (ω.2 i)) ν = 0 := by
    rw [InformationTheory.shannonEntropyRVReal_def, hmap_dirac,
      InformationTheory.shannonEntropyReal_dirac]
  have hcond_nn := InformationTheory.condEntropyRVReal_nonneg
    (fun ω ↦ releaseIndicator (ω.2 i)) (fun ω ↦ P k (ω.1 k)) ν
  have hmi_nn : 0 ≤ (InformationTheory.mutualInfoRV
      (fun ω ↦ releaseIndicator (ω.2 i)) (fun ω ↦ P k (ω.1 k)) ν).toReal :=
    ENNReal.toReal_nonneg
  linarith

/-- Feasibility predicate for the utility-privacy optimization problem:
$\epsilon_i \ge 0$ for all $i$ and $\sum_i I_i(\epsilon_i) \le T$. -/
def IsLeakageFeasible {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (T : ℝ) (ε : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ ε i) ∧ ∑ i : ι, overallLeakage μ P hP i (ε i) ≤ T

/-- Definitional unfolding of `IsLeakageFeasible`. -/
lemma isLeakageFeasible_def {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (T : ℝ) (ε : ι → ℝ) :
    IsLeakageFeasible μ P hP T ε =
      ((∀ i : ι, 0 ≤ ε i) ∧ ∑ i : ι, overallLeakage μ P hP i (ε i) ≤ T) := by
  rfl

/-- Characterization of `IsLeakageFeasible`. -/
@[simp, grind =]
lemma isLeakageFeasible_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (T : ℝ) (ε : ι → ℝ) :
    IsLeakageFeasible μ P hP T ε ↔
      (∀ i : ι, 0 ≤ ε i) ∧ ∑ i : ι, overallLeakage μ P hP i (ε i) ≤ T := by
  rfl

/-- Linear utility objective $\sum_i \epsilon_i$ maximized in the utility-privacy optimization
problem. -/
def utilityObjective {ι : Type*} [Fintype ι] (ε : ι → ℝ) : ℝ :=
  ∑ i : ι, ε i

/-- Definitional unfolding of `utilityObjective`. -/
@[grind =]
lemma utilityObjective_def {ι : Type*} [Fintype ι] (ε : ι → ℝ) :
    utilityObjective ε = ∑ i : ι, ε i := by
  rfl

/-- At $\epsilon = 0$, the utility objective vanishes. -/
@[simp]
lemma utilityObjective_zero {ι : Type*} [Fintype ι] :
    utilityObjective (0 : ι → ℝ) = 0 := by
  simp [utilityObjective_def]

/-- For every threshold $T \ge 0$, the zero privacy-parameter vector $\epsilon = 0$ is
feasible. -/
theorem isLeakageFeasible_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {T : ℝ} (hT : 0 ≤ T) :
    IsLeakageFeasible μ P hP T 0 := by
  rw [isLeakageFeasible_iff]
  exact ⟨fun _ ↦ le_rfl, by simp [overallLeakage_zero, hT]⟩

/-- Intended-domain joint non-vacuity witness for `overallLeakage`, `IsLeakageFeasible`, and
`utilityObjective`: on the correlated 2-attribute probability space `correlatedTwoAttrMeasure`,
there exist strictly positive privacy parameters $\epsilon_0, \epsilon_1 > 0$ and a finite
threshold $T > 0$ such that every attribute incurs strictly positive overall leakage
$I_i(\epsilon_i) > 0$, the utility objective is strictly positive, and `IsLeakageFeasible`
holds. -/
theorem exists_positive_leakage_feasible_witness :
    ∃ (μ : Measure (Fin 2 → Fin 2)) (_ : IsProbabilityMeasure μ)
      (P : ∀ _ : Fin 2, Fin 2 → Fin 2) (hP : ∀ k, Measurable (P k))
      (T : ℝ) (ε : Fin 2 → ℝ),
      0 < T ∧ (∀ i : Fin 2, 0 < ε i) ∧ 0 < utilityObjective ε ∧
      (∀ i : Fin 2, 0 < overallLeakage μ P hP i (ε i)) ∧
      IsLeakageFeasible μ P hP T ε := by
  let P : ∀ _ : Fin 2, Fin 2 → Fin 2 := fun _ x ↦ x
  have hP : ∀ k : Fin 2, Measurable (P k) := fun _ ↦ measurable_id
  let ε : Fin 2 → ℝ := fun _ ↦ Real.log 3
  let T : ℝ := 4 * Real.log 2
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT_pos : 0 < T := by positivity
  have hε_pos : ∀ i : Fin 2, 0 < ε i := fun _ ↦ hlog3
  have hut_pos : 0 < utilityObjective ε := by
    rw [utilityObjective_def, Fin.sum_univ_two]
    dsimp [ε]; linarith
  have hcoord_ne : ∀ (i b : Fin 2),
      correlatedTwoAttrMeasure ((fun r : Fin 2 → Fin 2 ↦ r i) ⁻¹' {b}) ≠ 0 := fun i b ↦ by
    have hmem : (fun _ : Fin 2 ↦ b) ∈ ((fun r : Fin 2 → Fin 2 ↦ r i) ⁻¹' {b}) := rfl
    have hpos : 0 < correlatedTwoAttrMeasure {fun _ : Fin 2 ↦ b} := by
      rw [correlatedTwoAttrMeasure_def,
        correlatedTwoAttrPMF.toMeasure_apply_singleton _ (measurableSet_singleton _),
        correlatedTwoAttrPMF_apply]
      fin_cases b <;> simp
    exact ((hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hmem)))).ne'
  have hleak_pos : ∀ i : Fin 2, 0 < overallLeakage correlatedTwoAttrMeasure P hP i (ε i) :=
    fun i ↦ by
      have hosd := isOSDPRRMechanism_osdprrPiMeasure correlatedTwoAttrMeasure P hP
        (ε := fun _ ↦ ε i) (i := i) (hε_pos i)
      have hXi0 : (osdprrPiMeasure correlatedTwoAttrMeasure P hP (fun _ ↦ ε i))
          ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0}) ≠ 0 := by
        rw [osdprrPiMeasure_sens_preimage]; exact hcoord_ne i 0
      have hXi1 : (osdprrPiMeasure correlatedTwoAttrMeasure P hP (fun _ ↦ ε i))
          ((fun ω ↦ P i (ω.1 i)) ⁻¹' {1}) ≠ 0 := by
        rw [osdprrPiMeasure_sens_preimage]; exact hcoord_ne i 1
      have hself := mutualInfoRV_self_pos_of_osd hosd hXi0 hXi1
      have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i,
          (InformationTheory.mutualInfoRV
            (fun ω ↦ P j (ω.1 j)) (fun ω ↦ releaseIndicator (ω.2 i))
            (osdprrPiMeasure correlatedTwoAttrMeasure P hP (fun _ ↦ ε i))).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      rw [overallLeakage_def]
      linarith
  have hfeas : IsLeakageFeasible correlatedTwoAttrMeasure P hP T ε := by
    rw [isLeakageFeasible_iff]
    refine ⟨fun i ↦ (hε_pos i).le, ?_⟩
    have hb0 := overallLeakage_le_card_mul_log_two correlatedTwoAttrMeasure P hP 0 (ε 0)
    have hb1 := overallLeakage_le_card_mul_log_two correlatedTwoAttrMeasure P hP 1 (ε 1)
    rw [Fintype.card_fin, Nat.cast_ofNat] at hb0 hb1
    rw [Fin.sum_univ_two]
    dsimp [T]
    linarith
  exact ⟨correlatedTwoAttrMeasure, inferInstance, P, hP, T, ε,
    hT_pos, hε_pos, hut_pos, hleak_pos, hfeas⟩

/-! ### Non-convexity and non-concavity of $f_1^{(ij)}(\epsilon_i)$ -/

private lemma exp_nat_mul_log {n : ℕ} {x : ℝ} (hx : 0 < x) :
    Real.exp ((n : ℝ) * Real.log x) = x ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

/-- For $\delta_1 = 3 / 4$ and $\delta_2 = 1 / 4$, `suppressionLeakageFactor (3 / 4) (1 / 4)` is
not convex on $[0, \infty)$. -/
theorem not_convexOn_suppressionLeakageFactor :
    ¬ ConvexOn ℝ (Set.Ici 0) (suppressionLeakageFactor (3 / 4) (1 / 4)) := by
  intro hconv
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hy : (4 : ℝ) * Real.log 3 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hineq := hconv.2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • ((4 : ℝ) * Real.log 3) =
      (2 : ℝ) * Real.log 3 := by rw [smul_eq_mul, smul_eq_mul]; ring
  have hexp2 : Real.exp ((2 : ℝ) * Real.log 3) = 9 := by
    have h := exp_nat_mul_log (n := 2) (x := 3) (by positivity)
    norm_num at h ⊢; exact h
  have hexp4 : Real.exp ((4 : ℝ) * Real.log 3) = 81 := by
    have h := exp_nat_mul_log (n := 4) (x := 3) (by positivity)
    norm_num at h ⊢; exact h
  rw [hmid] at hineq
  simp only [smul_eq_mul, suppressionLeakageFactor_def, Real.exp_zero, hexp2, hexp4] at hineq
  norm_num at hineq

/-- For $\delta_1 = 1 / 4$ and $\delta_2 = 3 / 4$, `suppressionLeakageFactor (1 / 4) (3 / 4)` is
not concave on $[0, \infty)$. -/
theorem not_concaveOn_suppressionLeakageFactor :
    ¬ ConcaveOn ℝ (Set.Ici 0) (suppressionLeakageFactor (1 / 4) (3 / 4)) := by
  intro hconc
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hy : (2 : ℝ) * Real.log 3 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hineq := hconc.2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • ((2 : ℝ) * Real.log 3) = Real.log 3 := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  have hexp1 : Real.exp (Real.log 3) = 3 := Real.exp_log (by positivity)
  have hexp2 : Real.exp ((2 : ℝ) * Real.log 3) = 9 := by
    have h := exp_nat_mul_log (n := 2) (x := 3) (by positivity)
    norm_num at h ⊢; exact h
  rw [hmid] at hineq
  simp only [smul_eq_mul, suppressionLeakageFactor_def, Real.exp_zero, hexp1, hexp2] at hineq
  norm_num at hineq

/-- Even for the single fixed parameter pair $(\delta_1, \delta_2) = (3 / 4, 1 / 4)$,
`suppressionLeakageFactor (3 / 4) (1 / 4)` is neither convex nor concave across $[0, \infty)$. -/
theorem neither_convexOn_nor_concaveOn_suppressionLeakageFactor :
    ¬ ConvexOn ℝ (Set.Ici 0) (suppressionLeakageFactor (3 / 4) (1 / 4)) ∧
      ¬ ConcaveOn ℝ (Set.Ici 0) (suppressionLeakageFactor (3 / 4) (1 / 4)) := by
  refine ⟨not_convexOn_suppressionLeakageFactor, fun hconc ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hy : (2 : ℝ) * Real.log 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity)
  have hineq := hconc.2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • ((2 : ℝ) * Real.log 2) = Real.log 2 := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  have hexp1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by positivity)
  have hexp2 : Real.exp ((2 : ℝ) * Real.log 2) = 4 := by
    have h := exp_nat_mul_log (n := 2) (x := 2) (by positivity)
    norm_num at h ⊢; exact h
  rw [hmid] at hineq
  simp only [smul_eq_mul, suppressionLeakageFactor_def, Real.exp_zero, hexp1, hexp2] at hineq
  norm_num at hineq

end OptimizationProblem

end Papers.arxiv_2112_09771
