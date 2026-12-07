module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "No-Harm Physics-Informed
   Inverse Learning with Residual-Calibrated Uncertainty", arXiv:2606.07153 (v1),
   https://arxiv.org/abs/2606.07153v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07153.NoHarm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Moments.SubGaussian

/-!
# Stochastic Residual Estimation, L²(ν) Bridge, and High-Probability No-Harm Selection

Formalization of Application 3 (Section 5.6.3) and Section 6 of Ronald Katende, *No-Harm
Physics-Informed Inverse Learning with Residual-Calibrated Uncertainty* (`arXiv:2606.07153v1`).
This module defines the empirical and population squared physics residuals, the `L²(ν)` norm
bridge, the bounded residual-envelope assumption, the Hoeffding-calibrated high-probability
physics residual, and the stochastic uncertainty radius, and proves the high-probability residual
bound, stochastic certified containment, high-probability no-harm selection, and the repaired
rejected-baseline guarantee together with a conditional probability counterexample and a
non-degenerate joint intended-domain witness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_07153.empiricalPdeResidualSq`,
  `Papers.arxiv_2606_07153.empiricalPdeResidual`: empirical squared and root-mean-square physics
  residuals on collocation draws `X₁, ..., X_M`.
- `Papers.arxiv_2606_07153.populationPdeResidualSq`,
  `Papers.arxiv_2606_07153.populationPdeResidual`: population squared and `L²(ν)` physics
  residuals, with bridge theorems `populationPdeResidual_eq_lp_norm` and
  `populationPdeResidualSq_eq_lp_norm_sq` to `MeasureTheory.Lp E 2 ν`.
- `Papers.arxiv_2606_07153.HasBoundedResidualEnvelope`: bounded residual-envelope hypothesis
  `0 ≤ B_pde` and `‖N u q x‖ ^ 2 ≤ B_pde` `ν`-almost everywhere.
- `Papers.arxiv_2606_07153.hpPdeResidual`,
  `Papers.arxiv_2606_07153.stochasticUncertaintyRadius`: high-probability physics residual
  and stochastic residual-calibrated uncertainty radius `R_{δ,ζ}^{stoch}`.
- `Papers.arxiv_2606_07153.high_prob_pde_residual_sq`,
  `Papers.arxiv_2606_07153.high_prob_pde_residual`: Hoeffding concentration bounds for the
  population physics residual.
- `Papers.arxiv_2606_07153.stochastic_certified_containment`: high-probability certified
  containment `‖qHat - qExact‖ ≤ R_{δ,ζ}^{stoch}` with probability at least `1 - ζ`.
- `Papers.arxiv_2606_07153.stochastic_no_harm_selection`: high-probability no-harm error
  control `1 - ζ_base - ζ_learn` via union bound over validation collocation draws.
- `Papers.arxiv_2606_07153.stochastic_no_harm_selection_rejected_implication`,
  `Papers.arxiv_2606_07153.stochastic_no_harm_selection_rejected_cond_bound`,
  `Papers.arxiv_2606_07153.stochastic_no_harm_rejected_cond_counterexample`: repaired
  rejected-baseline event-wise implication, sharp conditional lower bound `1 - ζ_base / P(rej)`,
  and genuine-carrier counterexample refuting the unconditioned `1 - ζ_base` conditional reading.

## Source correspondence

From `arxiv_final_copy.tex` (`arXiv:2606.07153v1`):

- Section 5.4.3 (Application 3, `arxiv_final_copy.tex:771–822`):
  `noHarmSelector_stochastic_eq_learn_of_accept`, `noHarmSelector_stochastic_eq_base_of_reject`,
  `noHarmSelector_stochastic_eq_of_decision`, `application3_stochastic_no_harm_selection`.
- Eq. (6.1) (`arxiv_final_copy.tex:844–853`): `empiricalPdeResidualSq`, `empiricalPdeResidual`.
- Eq. (6.2) (`arxiv_final_copy.tex:855–864`): `populationPdeResidualSq`, `populationPdeResidual`,
  `populationPdeResidual_eq_lp_norm`, `populationPdeResidualSq_eq_lp_norm_sq`.
- Assumption 2, Eq. (6.3) (`arxiv_final_copy.tex:867–882`): `HasBoundedResidualEnvelope`.
- Theorem 3, Eq. (6.4) (`arxiv_final_copy.tex:886–900`):
  `high_prob_pde_residual_sq`, `high_prob_pde_residual_sq_toReal`.
- Eqs. (6.5)–(6.6) (`arxiv_final_copy.tex:976–996`): `hpPdeResidual`,
  `high_prob_pde_residual`, `high_prob_pde_residual_toReal`.
- Eq. (6.7) (`arxiv_final_copy.tex:1005–1019`): `stochasticUncertaintyRadius`.
- Corollary 3, Eq. (6.8) (`arxiv_final_copy.tex:1022–1031`):
  `stochastic_certified_containment`, `stochastic_certified_containment_toReal`.
- Corollary 4, Eq. (6.11) (`arxiv_final_copy.tex:1083–1123`):
  `stochastic_no_harm_selection`, `stochastic_no_harm_selection_toReal`.
- Corollary 4, Eq. (6.12) (`arxiv_final_copy.tex:1124–1131`):
  `stochastic_no_harm_selection_rejected_implication`,
  `stochastic_no_harm_selection_rejected_cond_bound`,
  `stochastic_no_harm_rejected_cond_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` regarding Eq. (6.12) (`arxiv_final_copy.tex:1124–1130`) in
Corollary 4: the proof (`arxiv_final_copy.tex:1146–1153`) establishes the event-wise implication
with probability at least `1 - ζ_base`, whereas the conditional probability given rejection can
drop below `1 - ζ_base` (even to `0`), as witnessed by
`stochastic_no_harm_rejected_cond_counterexample`.
-/

public section

namespace Papers.arxiv_2606_07153

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Empirical, Population, L²(ν), and High-Probability Physics Residuals -/

section StochasticDefinitions

variable {Ω X Q Y E B₀ : Type*}

/-- Empirical squared physics residual
`r̂_pde^2(u, q) = (1 / M) * ∑ j : Fin M, ‖N u q (Xpts j)‖ ^ 2`. -/
noncomputable def empiricalPdeResidualSq [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, ‖N u q (Xpts j)‖ ^ 2

/-- Definitional equation for `empiricalPdeResidualSq`. -/
theorem empiricalPdeResidualSq_def [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) :
    empiricalPdeResidualSq N u q Xpts =
      (1 / (M : ℝ)) * ∑ j : Fin M, ‖N u q (Xpts j)‖ ^ 2 := by
  rfl

/-- The empirical squared physics residual is nonnegative. -/
@[simp]
theorem empiricalPdeResidualSq_nonneg [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) :
    0 ≤ empiricalPdeResidualSq N u q Xpts := by
  rw [empiricalPdeResidualSq_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical physics residual `r̂_pde(u, q) = √(r̂_pde^2(u, q))`. -/
noncomputable def empiricalPdeResidual [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) : ℝ :=
  Real.sqrt (empiricalPdeResidualSq N u q Xpts)

/-- Definitional equation for `empiricalPdeResidual`. -/
theorem empiricalPdeResidual_def [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) :
    empiricalPdeResidual N u q Xpts = Real.sqrt (empiricalPdeResidualSq N u q Xpts) := by
  rfl

/-- The empirical physics residual is nonnegative. -/
@[simp]
theorem empiricalPdeResidual_nonneg [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) :
    0 ≤ empiricalPdeResidual N u q Xpts :=
  Real.sqrt_nonneg _

/-- Squaring `empiricalPdeResidual` recovers `empiricalPdeResidualSq`. -/
theorem empiricalPdeResidual_sq [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (u : X) (q : Q) {M : ℕ} (Xpts : Fin M → Ω) :
    empiricalPdeResidual N u q Xpts ^ 2 = empiricalPdeResidualSq N u q Xpts :=
  Real.sq_sqrt (empiricalPdeResidualSq_nonneg N u q Xpts)

/-- Population squared physics residual `r_{pde,ν}^2(u, q) = ∫ x, ‖N u q x‖ ^ 2 ∂ν`. -/
noncomputable def populationPdeResidualSq [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) : ℝ :=
  ∫ x, ‖N u q x‖ ^ 2 ∂ν

/-- Definitional equation for `populationPdeResidualSq`. -/
theorem populationPdeResidualSq_def [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) :
    populationPdeResidualSq N ν u q = ∫ x, ‖N u q x‖ ^ 2 ∂ν := by
  rfl

/-- The population squared physics residual is nonnegative. -/
@[simp]
theorem populationPdeResidualSq_nonneg [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) :
    0 ≤ populationPdeResidualSq N ν u q :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Population `L²(ν)` physics residual `r_{pde,ν}(u, q) = √(r_{pde,ν}^2(u, q))`. -/
noncomputable def populationPdeResidual [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) : ℝ :=
  Real.sqrt (populationPdeResidualSq N ν u q)

/-- Definitional equation for `populationPdeResidual`. -/
theorem populationPdeResidual_def [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) :
    populationPdeResidual N ν u q = Real.sqrt (populationPdeResidualSq N ν u q) := by
  rfl

/-- The population physics residual is nonnegative. -/
@[simp]
theorem populationPdeResidual_nonneg [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) :
    0 ≤ populationPdeResidual N ν u q :=
  Real.sqrt_nonneg _

/-- Squaring `populationPdeResidual` recovers `populationPdeResidualSq`. -/
theorem populationPdeResidual_sq [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) :
    populationPdeResidual N ν u q ^ 2 = populationPdeResidualSq N ν u q :=
  Real.sq_sqrt (populationPdeResidualSq_nonneg N ν u q)

/-- `L²(ν)` norm bridge: if `(f : Lp E 2 ν)` represents `N u q` `ν`-almost everywhere, then the
population physics residual equals `‖f‖` in `MeasureTheory.Lp E 2 ν`. -/
theorem populationPdeResidual_eq_lp_norm [MeasurableSpace Ω] [NormedAddCommGroup E]
    {N : X → Q → Ω → E} {ν : Measure Ω} {u : X} {q : Q}
    {f : MeasureTheory.Lp E 2 ν} (hf : (f : Ω → E) =ᵐ[ν] N u q) :
    populationPdeResidual N ν u q = ‖f‖ := by
  have hint : ∫ x, ‖f x‖ ^ 2 ∂ν = populationPdeResidualSq N ν u q := by
    rw [populationPdeResidualSq_def]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have hnorm : ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) := by
    rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div]
    rw [← Real.sqrt_eq_rpow]
  rw [populationPdeResidual_def, hnorm, hint]

/-- `L²(ν)` squared-norm bridge: if `(f : Lp E 2 ν)` represents `N u q` `ν`-almost everywhere,
then `populationPdeResidualSq N ν u q = ‖f‖ ^ 2`. -/
theorem populationPdeResidualSq_eq_lp_norm_sq [MeasurableSpace Ω] [NormedAddCommGroup E]
    {N : X → Q → Ω → E} {ν : Measure Ω} {u : X} {q : Q}
    {f : MeasureTheory.Lp E 2 ν} (hf : (f : Ω → E) =ᵐ[ν] N u q) :
    populationPdeResidualSq N ν u q = ‖f‖ ^ 2 := by
  rw [← populationPdeResidual_eq_lp_norm hf, populationPdeResidual_sq]

/-- Bounded residual-envelope assumption (`ass:bounded-residual`): `0 ≤ bPde` and
`‖N u q x‖ ^ 2 ≤ bPde` for `ν`-almost every `x`. -/
def HasBoundedResidualEnvelope [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) (bPde : ℝ) : Prop :=
  0 ≤ bPde ∧ ∀ᵐ x ∂ν, ‖N u q x‖ ^ 2 ≤ bPde

/-- Characterization of `HasBoundedResidualEnvelope`. -/
@[simp]
theorem hasBoundedResidualEnvelope_iff [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (ν : Measure Ω) (u : X) (q : Q) (bPde : ℝ) :
    HasBoundedResidualEnvelope N ν u q bPde ↔
      0 ≤ bPde ∧ ∀ᵐ x ∂ν, ‖N u q x‖ ^ 2 ≤ bPde :=
  Iff.rfl

/-- The envelope bound `bPde` is nonnegative. -/
theorem HasBoundedResidualEnvelope.nonneg [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {N : X → Q → Ω → E} {ν : Measure Ω} {u : X} {q : Q} {bPde : ℝ}
    (h : HasBoundedResidualEnvelope N ν u q bPde) : 0 ≤ bPde :=
  h.1

/-- On any finite measure space, a measurable residual with a bounded envelope has `ν`-integrable
squared norm `x ↦ ‖N u q x‖ ^ 2`. -/
theorem HasBoundedResidualEnvelope.integrable_norm_sq [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {N : X → Q → Ω → E} {ν : Measure Ω} [IsFiniteMeasure ν]
    {u : X} {q : Q} {bPde : ℝ} (hN : AEStronglyMeasurable (fun x ↦ N u q x) ν)
    (hb : HasBoundedResidualEnvelope N ν u q bPde) :
    Integrable (fun x ↦ ‖N u q x‖ ^ 2) ν := by
  refine Integrable.of_mem_Icc 0 bPde (hN.norm.aemeasurable.pow_const 2) ?_
  filter_upwards [hb.2] with x hx
  exact ⟨sq_nonneg _, hx⟩

/-- High-probability physics residual
`r̂_{pde,ζ}(u, q) = √(r̂_pde^2(u, q) + B_pde * √(log (1 / ζ) / (2 * M)))`. -/
noncomputable def hpPdeResidual [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (bPde ζ : ℝ) (M : ℕ) (u : X) (q : Q) (Xpts : Fin M → Ω) : ℝ :=
  Real.sqrt
    (empiricalPdeResidualSq N u q Xpts + bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ))))

/-- Definitional equation for `hpPdeResidual`. -/
theorem hpPdeResidual_def [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (bPde ζ : ℝ) (M : ℕ) (u : X) (q : Q) (Xpts : Fin M → Ω) :
    hpPdeResidual N bPde ζ M u q Xpts =
      Real.sqrt
        (empiricalPdeResidualSq N u q Xpts +
          bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ)))) := by
  rfl

/-- The high-probability physics residual is nonnegative. -/
@[simp]
theorem hpPdeResidual_nonneg [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) (bPde ζ : ℝ) (M : ℕ) (u : X) (q : Q) (Xpts : Fin M → Ω) :
    0 ≤ hpPdeResidual N bPde ζ M u q Xpts :=
  Real.sqrt_nonneg _

/-- Squaring `hpPdeResidual` when `0 ≤ bPde`. -/
theorem hpPdeResidual_sq [SeminormedAddCommGroup E]
    (N : X → Q → Ω → E) {bPde : ℝ} (hb : 0 ≤ bPde) (ζ : ℝ) (M : ℕ)
    (u : X) (q : Q) (Xpts : Fin M → Ω) :
    hpPdeResidual N bPde ζ M u q Xpts ^ 2 =
      empiricalPdeResidualSq N u q Xpts +
        bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ))) := by
  rw [hpPdeResidual_def]
  exact Real.sq_sqrt
    (add_nonneg (empiricalPdeResidualSq_nonneg N u q Xpts) (mul_nonneg hb (Real.sqrt_nonneg _)))

/-- Stochastic residual-calibrated uncertainty radius
`R_{δ,ζ}^{stoch}(u, q) = C_stab * (r_data(u) + r̂_{pde,ζ}(u, q) + r_bc(u, q) + δ) ^ p`. -/
noncomputable def stochasticUncertaintyRadius [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Ω → E) (B : X → Q → B₀) (yδ : Y)
    (cStab p δ bPde ζ : ℝ) (M : ℕ) (u : X) (q : Q) (Xpts : Fin M → Ω) : ℝ :=
  cStab *
    (dataResidual H yδ u + hpPdeResidual N bPde ζ M u q Xpts + bcResidual B u q + δ) ^ p

/-- Definitional equation for `stochasticUncertaintyRadius`. -/
theorem stochasticUncertaintyRadius_def [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Ω → E) (B : X → Q → B₀) (yδ : Y)
    (cStab p δ bPde ζ : ℝ) (M : ℕ) (u : X) (q : Q) (Xpts : Fin M → Ω) :
    stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M u q Xpts =
      cStab *
        (dataResidual H yδ u + hpPdeResidual N bPde ζ M u q Xpts +
          bcResidual B u q + δ) ^ p := by
  rfl

/-- The stochastic uncertainty radius is nonnegative when `0 ≤ cStab` and `0 ≤ δ`. -/
theorem stochasticUncertaintyRadius_nonneg [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Ω → E) (B : X → Q → B₀) (yδ : Y)
    {cStab p δ : ℝ} (hc : 0 ≤ cStab) (hδ : 0 ≤ δ) (bPde ζ : ℝ) (M : ℕ)
    (u : X) (q : Q) (Xpts : Fin M → Ω) :
    0 ≤ stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M u q Xpts := by
  rw [stochasticUncertaintyRadius_def]
  have hsum :
      0 ≤ dataResidual H yδ u + hpPdeResidual N bPde ζ M u q Xpts + bcResidual B u q + δ := by
    have h1 := dataResidual_nonneg H yδ u
    have h2 := hpPdeResidual_nonneg N bPde ζ M u q Xpts
    have h3 := bcResidual_nonneg B u q
    linarith
  exact mul_nonneg hc (Real.rpow_nonneg hsum p)

end StochasticDefinitions

/-! ### 2. High-Probability Residual Bound, Certified Containment, and No-Harm Selection -/

section HoeffdingAndContainment

variable {Ω₀ Ω X Q Y E B₀ : Type*}

/-- Complement tail bound for `high_prob_pde_residual_sq`: the failure event where the population
squared residual exceeds the Hoeffding-calibrated empirical bound has measure at most `ζ`. -/
private theorem high_prob_pde_residual_sq_compl_le [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure Ω} {N : X → Q → Ω → E} {u : X} {q : Q}
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N u q x) ν)
    (hb : HasBoundedResidualEnvelope N ν u q bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    P {ω | empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) +
        bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ))) <
        populationPdeResidualSq N ν u q} ≤ ENNReal.ofReal ζ := by
  let g : Ω → ℝ := fun x ↦ ‖N u q x‖ ^ 2
  let rSq : ℝ := populationPdeResidualSq N ν u q
  let t : ℝ := bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ)))
  rcases eq_or_lt_of_le hb.1 with hb0 | hb_pos
  · have h_ae_zero : ∀ᵐ x ∂ν, g x = 0 := by
      filter_upwards [hb.2] with x hx
      have hx0 : ‖N u q x‖ ^ 2 ≤ 0 := hb0 ▸ hx
      exact le_antisymm hx0 (sq_nonneg _)
    have hr0 : rSq = 0 := by
      simpa [rSq, populationPdeResidualSq_def, g] using integral_eq_zero_of_ae h_ae_zero
    have h_empty :
        {ω | empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) + t < rSq} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h_emp := empiricalPdeResidualSq_nonneg N u q (fun j ↦ Xpts j ω)
      have ht0 : t = 0 := by simp [t, ← hb0]
      linarith [hr0, ht0, h_emp]
    change P {ω | empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) + t < rSq} ≤ ENNReal.ofReal ζ
    rw [h_empty, measure_empty]
    exact bot_le
  · have hg_meas : AEStronglyMeasurable g ν :=
      (hN.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    have h_sub : ∀ j : Fin M,
        HasSubgaussianMGF (fun ω ↦ rSq - g (Xpts j ω)) ((‖bPde - 0‖₊ / 2) ^ 2) P := by
      intro j
      have hg_map_ae : AEMeasurable g (Measure.map (Xpts j) P) := by
        rw [h_law j]; exact hg_meas.aemeasurable
      have hg_map_sm : AEStronglyMeasurable g (Measure.map (Xpts j) P) := by
        rw [h_law j]; exact hg_meas
      have hYj_meas : AEMeasurable (fun ω ↦ g (Xpts j ω)) P :=
        hg_map_ae.comp_aemeasurable' (hX_meas j)
      have hYj_mem : ∀ᵐ ω ∂P, g (Xpts j ω) ∈ Set.Icc 0 bPde := by
        have h_map_mem : ∀ᵐ x ∂Measure.map (Xpts j) P, g x ∈ Set.Icc 0 bPde := by
          rw [h_law j]
          filter_upwards [hb.2] with x hx
          exact ⟨sq_nonneg _, hx⟩
        exact ae_of_ae_map (hX_meas j) h_map_mem
      have h_mean : P[fun ω ↦ g (Xpts j ω)] = rSq := by
        rw [← integral_map (hX_meas j) hg_map_sm, h_law j]
        rfl
      have hsg := (hasSubgaussianMGF_of_mem_Icc hYj_meas hYj_mem).neg
      simpa only [Pi.neg_def, neg_sub, h_mean] using hsg
    have h_indepZ : iIndepFun (fun j ω ↦ rSq - g (Xpts j ω)) P := by
      have h_sub_meas : ∀ j : Fin M, AEMeasurable (fun x ↦ rSq - g x) (P.map (Xpts j)) := by
        intro j
        rw [h_law j]
        exact (aestronglyMeasurable_const.sub hg_meas).aemeasurable
      exact h_indep.comp₀ (fun _ x ↦ rSq - g x) hX_meas h_sub_meas
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlog_pos : 0 < Real.log (1 / ζ) := Real.log_pos (one_lt_one_div hζ0 hζ1)
    have ht_nonneg : 0 ≤ t := mul_nonneg hb_pos.le (Real.sqrt_nonneg _)
    have hMt_nonneg : 0 ≤ (M : ℝ) * t := mul_nonneg hM_real.le ht_nonneg
    have h_hoeff :=
      HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indepZ (s := Finset.univ)
        (fun j _ ↦ h_sub j) hMt_nonneg
    have h_subset :
        {ω | empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) + t < rSq} ⊆
          {ω | (M : ℝ) * t ≤ ∑ j : Fin M, (rSq - g (Xpts j ω))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [empiricalPdeResidualSq_def] at hω
      have hmul : (M : ℝ) * ((1 / (M : ℝ)) * ∑ j : Fin M, g (Xpts j ω) + t) < (M : ℝ) * rSq :=
        mul_lt_mul_of_pos_left hω hM_real
      have hsum_eq :
          ∑ j : Fin M, (rSq - g (Xpts j ω)) = (M : ℝ) * rSq - ∑ j : Fin M, g (Xpts j ω) := by
        simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h1 : (M : ℝ) * ((1 / (M : ℝ)) * ∑ j : Fin M, g (Xpts j ω)) =
          ∑ j : Fin M, g (Xpts j ω) := by
        field_simp [hM_real.ne']
      linarith
    have hc_val : ((‖bPde - 0‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 = bPde ^ 2 / 4 := by
      simp only [sub_zero, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_of_nonneg hb_pos.le]
      ring
    have h_exp_eq :
        Real.exp (-((M : ℝ) * t) ^ 2 /
          (2 * ((∑ _j : Fin M, ((‖bPde - 0‖₊ / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ))) = ζ := by
      have h_sqrt_sq : Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ))) ^ 2 =
          Real.log (1 / ζ) / (2 * (M : ℝ)) :=
        Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
      have h_sum_c :
          ((∑ _j : Fin M, ((‖bPde - 0‖₊ / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) =
            (M : ℝ) * (bPde ^ 2 / 4) := by
        rw [NNReal.coe_sum]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_pow, hc_val]
      have ht_sq : t ^ 2 = bPde ^ 2 * (Real.log (1 / ζ) / (2 * (M : ℝ))) := by
        simp only [t, mul_pow, h_sqrt_sq]
      rw [h_sum_c, mul_pow, ht_sq]
      have h_arg :
          -((M : ℝ) ^ 2 * (bPde ^ 2 * (Real.log (1 / ζ) / (2 * (M : ℝ))))) /
            (2 * ((M : ℝ) * (bPde ^ 2 / 4))) = Real.log ζ := by
        have hM_ne : (M : ℝ) ≠ 0 := hM_real.ne'
        have hb_ne : bPde ≠ 0 := hb_pos.ne'
        rw [one_div, Real.log_inv]
        field_simp [hM_ne, hb_ne]
        norm_num
      rw [h_arg, Real.exp_log hζ0]
    have h_real_le :
        P.real {ω | empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) + t < rSq} ≤ ζ :=
      (measureReal_mono h_subset).trans (h_hoeff.trans_eq h_exp_eq)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal h_real_le

/-- Helper converting a complement bound `μ Eᶜ ≤ ENNReal.ofReal ζ` (`0 ≤ ζ`) into a lower bound
`ENNReal.ofReal (1 - ζ) ≤ μ E` without requiring measurability of `E`. -/
private theorem ofReal_one_sub_le_of_compl_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : Set α} {ζ : ℝ}
    (hζ0 : 0 ≤ ζ) (hcompl : μ Eᶜ ≤ ENNReal.ofReal ζ) :
    ENNReal.ofReal (1 - ζ) ≤ μ E := by
  by_cases hζ1 : ζ ≤ 1
  · have h_union : (1 : ℝ≥0∞) ≤ μ E + μ Eᶜ := by
      calc
        (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
    have h1 : (1 : ℝ≥0∞) ≤ μ E + ENNReal.ofReal ζ :=
      h_union.trans (add_le_add le_rfl hcompl)
    have h2 : (1 : ℝ≥0∞) - ENNReal.ofReal ζ ≤ μ E := tsub_le_iff_right.mpr h1
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hζ0] at h2
  · have h_nonpos : 1 - ζ ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos h_nonpos]
    exact bot_le

/-- Helper converting an `ENNReal.ofReal r ≤ μ E` bound into a real probability lower bound
`r ≤ (μ E).toReal` on any probability measure space. -/
private theorem le_toReal_of_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {E : Set α} {r : ℝ}
    (h : ENNReal.ofReal r ≤ μ E) : r ≤ (μ E).toReal := by
  by_cases hr : 0 ≤ r
  · rw [← ENNReal.toReal_ofReal hr]
    exact ENNReal.toReal_mono (measure_ne_top μ E) h
  · exact le_trans (le_of_not_ge hr) ENNReal.toReal_nonneg

/-- Any distribution `ν` realized as the pushforward law `Measure.map (Xpts j) P` of at least one
measurable sample (`0 < M`) on a probability space `P` is automatically a probability measure. -/
theorem isProbabilityMeasure_of_map_eq [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω} {M : ℕ}
    {Xpts : Fin M → Ω₀ → Ω} (hM : 0 < M) (hX : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν) :
    IsProbabilityMeasure ν := by
  refine ⟨?_⟩
  rw [← h_law ⟨0, hM⟩, Measure.map_apply_of_aemeasurable (hX ⟨0, hM⟩) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- **High-probability squared physics-residual certificate** (`thm:high-prob-residual`,
`eq:high-prob-residual`): for a fixed candidate `(u, q)` satisfying the bounded residual envelope
`HasBoundedResidualEnvelope N ν u q bPde` and i.i.d. validation collocation points `X₁, ..., X_M`
with law `ν` (`0 < M`), for any `ζ ∈ (0, 1)`,
`r_{pde,ν}^2(u, q) ≤ r̂_pde^2(u, q) + bPde * √(log (1 / ζ) / (2 * M))` with probability at least
`1 - ζ`. (By `isProbabilityMeasure_of_map_eq`, `ν` is automatically a probability measure.) -/
theorem high_prob_pde_residual_sq [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure Ω} {N : X → Q → Ω → E} {u : X} {q : Q}
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N u q x) ν)
    (hb : HasBoundedResidualEnvelope N ν u q bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ENNReal.ofReal (1 - ζ) ≤
      P {ω | populationPdeResidualSq N ν u q ≤
        empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) +
          bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ)))} := by
  refine ofReal_one_sub_le_of_compl_le hζ0.le ?_
  have hcompl_eq :
      {ω | populationPdeResidualSq N ν u q ≤
          empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) +
            bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ)))}ᶜ =
        {ω | empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) +
            bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ))) <
          populationPdeResidualSq N ν u q} := by
    ext ω; simp [not_le]
  rw [hcompl_eq]
  exact high_prob_pde_residual_sq_compl_le h_indep hX_meas h_law hN hb hM hζ0 hζ1

/-- Real-valued probability version of `high_prob_pde_residual_sq`. -/
theorem high_prob_pde_residual_sq_toReal [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure Ω} {N : X → Q → Ω → E} {u : X} {q : Q}
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N u q x) ν)
    (hb : HasBoundedResidualEnvelope N ν u q bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    1 - ζ ≤
      (P {ω | populationPdeResidualSq N ν u q ≤
        empiricalPdeResidualSq N u q (fun j ↦ Xpts j ω) +
          bPde * Real.sqrt (Real.log (1 / ζ) / (2 * (M : ℝ)))}).toReal :=
  le_toReal_of_ofReal_le (high_prob_pde_residual_sq h_indep hX_meas h_law hN hb hM hζ0 hζ1)

/-- **High-probability physics-residual bound** (`eq:hp-pde-residual-bound`):
`r_{pde,ν}(u, q) ≤ r̂_{pde,ζ}(u, q)` holds with probability at least `1 - ζ`. -/
theorem high_prob_pde_residual [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure Ω} {N : X → Q → Ω → E} {u : X} {q : Q}
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N u q x) ν)
    (hb : HasBoundedResidualEnvelope N ν u q bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ENNReal.ofReal (1 - ζ) ≤
      P {ω | populationPdeResidual N ν u q ≤
        hpPdeResidual N bPde ζ M u q (fun j ↦ Xpts j ω)} := by
  refine (high_prob_pde_residual_sq h_indep hX_meas h_law hN hb hM hζ0 hζ1).trans
    (measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [populationPdeResidual_def, hpPdeResidual_def]
  exact Real.sqrt_le_sqrt hω

/-- Real-valued probability version of `high_prob_pde_residual`. -/
theorem high_prob_pde_residual_toReal [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure Ω} {N : X → Q → Ω → E} {u : X} {q : Q}
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N u q x) ν)
    (hb : HasBoundedResidualEnvelope N ν u q bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    1 - ζ ≤
      (P {ω | populationPdeResidual N ν u q ≤
        hpPdeResidual N bPde ζ M u q (fun j ↦ Xpts j ω)}).toReal :=
  le_toReal_of_ofReal_le (high_prob_pde_residual h_indep hX_meas h_law hN hb hM hζ0 hζ1)

/-- Deterministic containment implication on the high-probability residual event: if
`r_{pde,ν}(uHat, qHat) ≤ r̂_{pde,ζ}(uHat, qHat)`, then `‖qHat - qExact‖ ≤ R_{δ,ζ}^{stoch}`. -/
private theorem norm_sub_le_stochasticUncertaintyRadius_of_residual_le
    [MeasurableSpace Ω] [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀} {ν : Measure Ω}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ bPde ζ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A) {M : ℕ} {Xpts : Fin M → Ω}
    (hres : populationPdeResidual N ν uHat qHat ≤ hpPdeResidual N bPde ζ M uHat qHat Xpts) :
    ‖qHat - qExact‖ ≤
      stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M uHat qHat Xpts := by
  have hdet := residual_a_posteriori_error_bound hobs hstab hadm
  rcases (hasConditionalStability_iff H (fun u q ↦ populationPdeResidual N ν u q) B
    uExact qExact cStab p A).mp hstab with ⟨hc, hp, _, _⟩
  have h_pde_eq :
      pdeResidual (fun u q ↦ populationPdeResidual N ν u q) uHat qHat =
        populationPdeResidual N ν uHat qHat := by
    rw [pdeResidual_def, Real.norm_of_nonneg (populationPdeResidual_nonneg N ν uHat qHat)]
  rw [h_pde_eq] at hdet
  have h_nonneg :
      0 ≤ dataResidual H yδ uHat + populationPdeResidual N ν uHat qHat +
        bcResidual B uHat qHat + δ := by
    have h1 := dataResidual_nonneg H yδ uHat
    have h2 := populationPdeResidual_nonneg N ν uHat qHat
    have h3 := bcResidual_nonneg B uHat qHat
    have h4 := hobs.noise_nonneg
    linarith
  have h_sum_le :
      dataResidual H yδ uHat + populationPdeResidual N ν uHat qHat +
        bcResidual B uHat qHat + δ ≤
      dataResidual H yδ uHat + hpPdeResidual N bPde ζ M uHat qHat Xpts +
        bcResidual B uHat qHat + δ := by linarith
  rw [stochasticUncertaintyRadius_def]
  exact hdet.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_nonneg h_sum_le hp.le) hc.le)

/-- **High-probability certified containment** (`cor:stochastic-containment`,
`eq:stochastic-containment`): under observation noise `yδ = H u† + e` (`‖e‖ ≤ δ`), conditional
stability with `populationPdeResidual`, admissibility `(uHat, qHat) ∈ A`, bounded residual
envelope, and `M > 0` i.i.d. validation draws from `ν`, for `ζ ∈ (0, 1)`,
`‖qHat - q†‖ ≤ R_{δ,ζ}^{stoch}(uHat, qHat)` with probability at least `1 - ζ`. -/
theorem stochastic_certified_containment [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A)
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N uHat qHat x) ν)
    (hb : HasBoundedResidualEnvelope N ν uHat qHat bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ENNReal.ofReal (1 - ζ) ≤
      P {ω | ‖qHat - qExact‖ ≤
        stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M uHat qHat
          (fun j ↦ Xpts j ω)} :=
  (high_prob_pde_residual h_indep hX_meas h_law hN hb hM hζ0 hζ1).trans
    (measure_mono fun _ hω ↦
      norm_sub_le_stochasticUncertaintyRadius_of_residual_le hobs hstab hadm hω)

/-- Real-valued probability version of `stochastic_certified_containment`. -/
theorem stochastic_certified_containment_toReal [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A)
    {uHat : X} {qHat : Q} (hadm : (uHat, qHat) ∈ A)
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hN : AEStronglyMeasurable (fun x ↦ N uHat qHat x) ν)
    (hb : HasBoundedResidualEnvelope N ν uHat qHat bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    1 - ζ ≤
      (P {ω | ‖qHat - qExact‖ ≤
        stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M uHat qHat
          (fun j ↦ Xpts j ω)}).toReal :=
  le_toReal_of_ofReal_le
    (stochastic_certified_containment hobs hstab hadm h_indep hX_meas h_law hN hb hM hζ0 hζ1)

/-- **High-probability no-harm selection** (`cor:stochastic-no-harm-selection`,
`eq:stochastic-no-harm-selection`): using the stochastic uncertainty radii `R_{δ,ζ_base}^{stoch}`
and `R_{δ,ζ_learn}^{stoch}` inside `noHarmSelect` with safety tolerance `0 ≤ εSafe`, the selected
parameter satisfies `‖q_safe(ω) - q†‖ ≤ R_{δ,ζ_base}^{stoch}(u_base, q_base)(ω) + ε_safe` with
probability at least `1 - ζ_base - ζ_learn`. -/
theorem stochastic_no_harm_selection [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A) (hε : 0 ≤ εSafe)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A) (hlearnAdm : aLearn yδ ∈ A)
    {MBase MLearn : ℕ} {XBase : Fin MBase → Ω₀ → Ω} {XLearn : Fin MLearn → Ω₀ → Ω}
    {bPdeBase bPdeLearn ζBase ζLearn : ℝ}
    (h_indepB : iIndepFun XBase P) (hX_measB : ∀ j, AEMeasurable (XBase j) P)
    (h_lawB : ∀ j, Measure.map (XBase j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPdeBase)
    (hMB : 0 < MBase) (hζB0 : 0 < ζBase) (hζB1 : ζBase < 1)
    (h_indepL : iIndepFun XLearn P) (hX_measL : ∀ j, AEMeasurable (XLearn j) P)
    (h_lawL : ∀ j, Measure.map (XLearn j) P = ν)
    (hNL : AEStronglyMeasurable (fun x ↦ N (aLearn yδ).1 (aLearn yδ).2 x) ν)
    (hbL : HasBoundedResidualEnvelope N ν (aLearn yδ).1 (aLearn yδ).2 bPdeLearn)
    (hML : 0 < MLearn) (hζL0 : 0 < ζLearn) (hζL1 : ζLearn < 1) :
    ENNReal.ofReal (1 - ζBase - ζLearn) ≤
      P {ω |
        ‖(noHarmSelect (aBase yδ) (aLearn yδ)
          (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
            (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω))
          (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn MLearn
            (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω))
          εSafe).2 - qExact‖ ≤
        stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
          (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω) + εSafe} := by
  let rBase : Ω₀ → ℝ := fun ω ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
    (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)
  let rLearn : Ω₀ → ℝ := fun ω ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn
    MLearn (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω)
  let badBase : Set Ω₀ :=
    {ω | empiricalPdeResidualSq N (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω) +
        bPdeBase * Real.sqrt (Real.log (1 / ζBase) / (2 * (MBase : ℝ))) <
      populationPdeResidualSq N ν (aBase yδ).1 (aBase yδ).2}
  let badLearn : Set Ω₀ :=
    {ω | empiricalPdeResidualSq N (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω) +
        bPdeLearn * Real.sqrt (Real.log (1 / ζLearn) / (2 * (MLearn : ℝ))) <
      populationPdeResidualSq N ν (aLearn yδ).1 (aLearn yδ).2}
  let good : Set Ω₀ :=
    {ω | ‖(noHarmSelect (aBase yδ) (aLearn yδ) (rBase ω) (rLearn ω) εSafe).2 - qExact‖ ≤
      rBase ω + εSafe}
  have hbadB : P badBase ≤ ENNReal.ofReal ζBase :=
    high_prob_pde_residual_sq_compl_le h_indepB hX_measB h_lawB hNB hbB hMB hζB0 hζB1
  have hbadL : P badLearn ≤ ENNReal.ofReal ζLearn :=
    high_prob_pde_residual_sq_compl_le h_indepL hX_measL h_lawL hNL hbL hML hζL0 hζL1
  have h_sub : goodᶜ ⊆ badBase ∪ badLearn := by
    intro ω hω
    by_contra h_neither
    rw [Set.mem_union, not_or] at h_neither
    have hresB : populationPdeResidual N ν (aBase yδ).1 (aBase yδ).2 ≤
        hpPdeResidual N bPdeBase ζBase MBase (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω) := by
      rw [populationPdeResidual_def, hpPdeResidual_def]
      exact Real.sqrt_le_sqrt (not_lt.mp h_neither.1)
    have hresL : populationPdeResidual N ν (aLearn yδ).1 (aLearn yδ).2 ≤
        hpPdeResidual N bPdeLearn ζLearn MLearn (aLearn yδ).1 (aLearn yδ).2
          (fun j ↦ XLearn j ω) := by
      rw [populationPdeResidual_def, hpPdeResidual_def]
      exact Real.sqrt_le_sqrt (not_lt.mp h_neither.2)
    exact hω (no_harm_select_dominance hε
      (norm_sub_le_stochasticUncertaintyRadius_of_residual_le hobs hstab hbaseAdm hresB)
      (norm_sub_le_stochasticUncertaintyRadius_of_residual_le hobs hstab hlearnAdm hresL)).1
  have hcompl : P goodᶜ ≤ ENNReal.ofReal (ζBase + ζLearn) := by
    calc
      P goodᶜ ≤ P (badBase ∪ badLearn) := measure_mono h_sub
      _ ≤ P badBase + P badLearn := measure_union_le badBase badLearn
      _ ≤ ENNReal.ofReal ζBase + ENNReal.ofReal ζLearn := add_le_add hbadB hbadL
      _ = ENNReal.ofReal (ζBase + ζLearn) := (ENNReal.ofReal_add hζB0.le hζL0.le).symm
  simpa only [sub_sub] using
    ofReal_one_sub_le_of_compl_le (add_nonneg hζB0.le hζL0.le) hcompl

/-- Real-valued probability version of `stochastic_no_harm_selection`. -/
theorem stochastic_no_harm_selection_toReal [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A) (hε : 0 ≤ εSafe)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A) (hlearnAdm : aLearn yδ ∈ A)
    {MBase MLearn : ℕ} {XBase : Fin MBase → Ω₀ → Ω} {XLearn : Fin MLearn → Ω₀ → Ω}
    {bPdeBase bPdeLearn ζBase ζLearn : ℝ}
    (h_indepB : iIndepFun XBase P) (hX_measB : ∀ j, AEMeasurable (XBase j) P)
    (h_lawB : ∀ j, Measure.map (XBase j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPdeBase)
    (hMB : 0 < MBase) (hζB0 : 0 < ζBase) (hζB1 : ζBase < 1)
    (h_indepL : iIndepFun XLearn P) (hX_measL : ∀ j, AEMeasurable (XLearn j) P)
    (h_lawL : ∀ j, Measure.map (XLearn j) P = ν)
    (hNL : AEStronglyMeasurable (fun x ↦ N (aLearn yδ).1 (aLearn yδ).2 x) ν)
    (hbL : HasBoundedResidualEnvelope N ν (aLearn yδ).1 (aLearn yδ).2 bPdeLearn)
    (hML : 0 < MLearn) (hζL0 : 0 < ζLearn) (hζL1 : ζLearn < 1) :
    1 - ζBase - ζLearn ≤
      (P {ω |
        ‖(noHarmSelect (aBase yδ) (aLearn yδ)
          (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
            (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω))
          (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn MLearn
            (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω))
          εSafe).2 - qExact‖ ≤
        stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
          (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω) + εSafe}).toReal :=
  le_toReal_of_ofReal_le
    (stochastic_no_harm_selection hobs hstab hε hbaseAdm hlearnAdm h_indepB hX_measB h_lawB hNB
      hbB hMB hζB0 hζB1 h_indepL hX_measL h_lawL hNL hbL hML hζL0 hζL1)

end HoeffdingAndContainment

/-! ### 3. Application 3: Stochastic Certificate Rule in `noHarmSelector` and `noHarmDecision` -/

section ApplicationThree

variable {Ω₀ Ω X Q Y E B₀ : Type*}

/-- Application 3 (`subsec:no-harm-demonstrative-applications`): when the stochastic radius rule
accepts the learned candidate (`noHarmDecision ... = .accept`), `noHarmSelector` returns
`aLearn yδ`. -/
theorem noHarmSelector_stochastic_eq_learn_of_accept [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Ω → E) (B : X → Q → B₀) (yδ : Y)
    (cStab p δ bPde ζ εSafe : ℝ) (M : ℕ) (Xpts : Fin M → Ω) (aBase aLearn : Y → X × Q)
    (hdec : noHarmDecision
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aBase yδ).1 (aBase yδ).2 Xpts)
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aLearn yδ).1 (aLearn yδ).2 Xpts)
      εSafe = .accept) :
    noHarmSelector aBase aLearn
      (fun c ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M c.1 c.2 Xpts)
      εSafe yδ = aLearn yδ := by
  rw [noHarmSelector_def]
  exact noHarmSelect_of_decision_accept (aBase yδ) (aLearn yδ) hdec

/-- Application 3 (`subsec:no-harm-demonstrative-applications`): when the stochastic radius rule
rejects the learned candidate (`noHarmDecision ... = .reject`), `noHarmSelector` falls back to
`aBase yδ`. -/
theorem noHarmSelector_stochastic_eq_base_of_reject [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Ω → E) (B : X → Q → B₀) (yδ : Y)
    (cStab p δ bPde ζ εSafe : ℝ) (M : ℕ) (Xpts : Fin M → Ω) (aBase aLearn : Y → X × Q)
    (hdec : noHarmDecision
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aBase yδ).1 (aBase yδ).2 Xpts)
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aLearn yδ).1 (aLearn yδ).2 Xpts)
      εSafe = .reject) :
    noHarmSelector aBase aLearn
      (fun c ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M c.1 c.2 Xpts)
      εSafe yδ = aBase yδ := by
  rw [noHarmSelector_def]
  exact noHarmSelect_of_decision_reject (aBase yδ) (aLearn yδ) hdec

/-- Characterization of `noHarmSelector` with the stochastic uncertainty radius certificate rule
in terms of `noHarmDecision`. -/
theorem noHarmSelector_stochastic_eq_of_decision [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup B₀]
    (H : X → Y) (N : X → Q → Ω → E) (B : X → Q → B₀) (yδ : Y)
    (cStab p δ bPde ζ εSafe : ℝ) (M : ℕ) (Xpts : Fin M → Ω) (aBase aLearn : Y → X × Q) :
    noHarmSelector aBase aLearn
      (fun c ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M c.1 c.2 Xpts)
      εSafe yδ =
      match noHarmDecision
        (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aBase yδ).1 (aBase yδ).2 Xpts)
        (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aLearn yδ).1 (aLearn yδ).2 Xpts)
        εSafe with
      | .accept => aLearn yδ
      | .reject => aBase yδ := by
  rw [noHarmSelector_def]
  cases h : noHarmDecision
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aBase yδ).1 (aBase yδ).2 Xpts)
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M (aLearn yδ).1 (aLearn yδ).2 Xpts)
      εSafe
  · exact noHarmSelect_of_decision_accept (aBase yδ) (aLearn yδ) h
  · exact noHarmSelect_of_decision_reject (aBase yδ) (aLearn yδ) h

/-- Application 3 high-probability selection guarantee: using `R_{δ,ζ}^{stoch}` as the shared
certificate rule in `noHarmSelector` on an independent validation collocation sample `X₁, ..., X_M`
guarantees `‖q_safe - q†‖ ≤ R_{δ,ζ}^{stoch}(u_base, q_base) + ε_safe` with probability at least
`1 - 2 * ζ`. -/
theorem application3_stochastic_no_harm_selection [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A) (hε : 0 ≤ εSafe)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A) (hlearnAdm : aLearn yδ ∈ A)
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPde)
    (hNL : AEStronglyMeasurable (fun x ↦ N (aLearn yδ).1 (aLearn yδ).2 x) ν)
    (hbL : HasBoundedResidualEnvelope N ν (aLearn yδ).1 (aLearn yδ).2 bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ENNReal.ofReal (1 - 2 * ζ) ≤
      P {ω |
        ‖(noHarmSelector aBase aLearn
          (fun c ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M c.1 c.2
            (fun j ↦ Xpts j ω))
          εSafe yδ).2 - qExact‖ ≤
        stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M
          (aBase yδ).1 (aBase yδ).2 (fun j ↦ Xpts j ω) + εSafe} := by
  have h := stochastic_no_harm_selection hobs hstab hε hbaseAdm hlearnAdm
    h_indep hX_meas h_law hNB hbB hM hζ0 hζ1 h_indep hX_meas h_law hNL hbL hM hζ0 hζ1
  have h_eq : (1 : ℝ) - ζ - ζ = 1 - 2 * ζ := by ring
  simpa only [h_eq, noHarmSelector_def] using h

/-- Real-valued probability version of `application3_stochastic_no_harm_selection`. -/
theorem application3_stochastic_no_harm_selection_toReal [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A) (hε : 0 ≤ εSafe)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A) (hlearnAdm : aLearn yδ ∈ A)
    {M : ℕ} {Xpts : Fin M → Ω₀ → Ω} {bPde ζ : ℝ}
    (h_indep : iIndepFun Xpts P) (hX_meas : ∀ j, AEMeasurable (Xpts j) P)
    (h_law : ∀ j, Measure.map (Xpts j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPde)
    (hNL : AEStronglyMeasurable (fun x ↦ N (aLearn yδ).1 (aLearn yδ).2 x) ν)
    (hbL : HasBoundedResidualEnvelope N ν (aLearn yδ).1 (aLearn yδ).2 bPde)
    (hM : 0 < M) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    1 - 2 * ζ ≤
      (P {ω |
        ‖(noHarmSelector aBase aLearn
          (fun c ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M c.1 c.2
            (fun j ↦ Xpts j ω))
          εSafe yδ).2 - qExact‖ ≤
        stochasticUncertaintyRadius H N B yδ cStab p δ bPde ζ M
          (aBase yδ).1 (aBase yδ).2 (fun j ↦ Xpts j ω) + εSafe}).toReal :=
  le_toReal_of_ofReal_le
    (application3_stochastic_no_harm_selection hobs hstab hε hbaseAdm hlearnAdm
      h_indep hX_meas h_law hNB hbB hNL hbL hM hζ0 hζ1)

end ApplicationThree

/-! ### 4. Rejected-Baseline Repair, Conditional Bound, Counterexample, and Joint Witness -/

section RejectedBaselineRepairAndCounterexample

variable {Ω₀ Ω X Q Y E B₀ : Type*}

/-- **Repaired rejected-baseline guarantee** (`eq:stochastic-rejected-baseline` in
`cor:stochastic-no-harm-selection`): matching the proof at lines 1146–1153 of the source, the
event-wise implication `¬ NoHarmAccepts rBase rLearn εSafe → ‖q_safe - q†‖ ≤ rBase` holds with
probability at least `1 - ζ_base`. -/
theorem stochastic_no_harm_selection_rejected_implication [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A)
    {MBase MLearn : ℕ} (XBase : Fin MBase → Ω₀ → Ω) (XLearn : Fin MLearn → Ω₀ → Ω)
    (bPdeBase bPdeLearn ζBase ζLearn : ℝ)
    (h_indepB : iIndepFun XBase P) (hX_measB : ∀ j, AEMeasurable (XBase j) P)
    (h_lawB : ∀ j, Measure.map (XBase j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPdeBase)
    (hMB : 0 < MBase) (hζB0 : 0 < ζBase) (hζB1 : ζBase < 1) :
    ENNReal.ofReal (1 - ζBase) ≤
      P {ω |
        let rBaseStoch := stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
          (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)
        let rLearnStoch := stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn MLearn
          (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω)
        let qSafe := (noHarmSelect (aBase yδ) (aLearn yδ) rBaseStoch rLearnStoch εSafe).2
        ¬ NoHarmAccepts rBaseStoch rLearnStoch εSafe → ‖qSafe - qExact‖ ≤ rBaseStoch} := by
  refine (stochastic_certified_containment hobs hstab hbaseAdm h_indepB hX_measB h_lawB hNB hbB
    hMB hζB0 hζB1).trans (measure_mono ?_)
  intro ω hω hrej
  rw [noHarmSelect_of_not_accepts _ _ hrej]
  exact hω

/-- Real-valued probability version of `stochastic_no_harm_selection_rejected_implication`. -/
theorem stochastic_no_harm_selection_rejected_implication_toReal
    [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A)
    {MBase MLearn : ℕ} (XBase : Fin MBase → Ω₀ → Ω) (XLearn : Fin MLearn → Ω₀ → Ω)
    (bPdeBase bPdeLearn ζBase ζLearn : ℝ)
    (h_indepB : iIndepFun XBase P) (hX_measB : ∀ j, AEMeasurable (XBase j) P)
    (h_lawB : ∀ j, Measure.map (XBase j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPdeBase)
    (hMB : 0 < MBase) (hζB0 : 0 < ζBase) (hζB1 : ζBase < 1) :
    1 - ζBase ≤
      (P {ω |
        let rBaseStoch := stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
          (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)
        let rLearnStoch := stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn MLearn
          (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω)
        let qSafe := (noHarmSelect (aBase yδ) (aLearn yδ) rBaseStoch rLearnStoch εSafe).2
        ¬ NoHarmAccepts rBaseStoch rLearnStoch εSafe → ‖qSafe - qExact‖ ≤ rBaseStoch}).toReal :=
  le_toReal_of_ofReal_le
    (stochastic_no_harm_selection_rejected_implication hobs hstab hbaseAdm XBase XLearn
      bPdeBase bPdeLearn ζBase ζLearn h_indepB hX_measB h_lawB hNB hbB hMB hζB0 hζB1)

/-- **Sharp conditional rejected-baseline lower bound**: conditioned on the rejection event
`rejected` with positive probability `0 < (P rejected).toReal`, the conditional probability of the
baseline error bound satisfies
`1 - ζ_base / (P rejected).toReal ≤ (P[| rejected] {ω | ‖q_safe ω - q†‖ ≤ rBaseStoch ω}).toReal`.
-/
theorem stochastic_no_harm_selection_rejected_cond_bound
    [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    [SeminormedAddCommGroup Q] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup B₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Measure Ω}
    {H : X → Y} {N : X → Q → Ω → E} {B : X → Q → B₀}
    {uExact : X} {qExact : Q} {yδ : Y} {cStab p δ εSafe : ℝ} {A : Set (X × Q)}
    (hobs : HasObservationNoise H uExact yδ δ)
    (hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A)
    {aBase aLearn : Y → X × Q} (hbaseAdm : aBase yδ ∈ A)
    {MBase MLearn : ℕ} (XBase : Fin MBase → Ω₀ → Ω) (XLearn : Fin MLearn → Ω₀ → Ω)
    (bPdeBase bPdeLearn ζBase ζLearn : ℝ)
    (h_indepB : iIndepFun XBase P) (hX_measB : ∀ j, AEMeasurable (XBase j) P)
    (h_lawB : ∀ j, Measure.map (XBase j) P = ν)
    (hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν)
    (hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPdeBase)
    (hMB : 0 < MBase) (hζB0 : 0 < ζBase) (hζB1 : ζBase < 1)
    (hpos : 0 < (P {ω | ¬ NoHarmAccepts
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
        (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω))
      (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn MLearn
        (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω))
      εSafe}).toReal) :
    let rBaseStoch := fun ω ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase MBase
      (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)
    let rLearnStoch := fun ω ↦ stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn
      MLearn (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω)
    let rejected := {ω | ¬ NoHarmAccepts (rBaseStoch ω) (rLearnStoch ω) εSafe}
    let qSafe := fun ω ↦ (noHarmSelect (aBase yδ) (aLearn yδ) (rBaseStoch ω)
      (rLearnStoch ω) εSafe).2
    1 - ζBase / (P rejected).toReal ≤
      (P[| rejected] {ω | ‖qSafe ω - qExact‖ ≤ rBaseStoch ω}).toReal := by
  intro rBaseStoch rLearnStoch rejected qSafe
  change 0 < (P rejected).toReal at hpos
  let badBase : Set Ω₀ :=
    {ω | empiricalPdeResidualSq N (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω) +
        bPdeBase * Real.sqrt (Real.log (1 / ζBase) / (2 * (MBase : ℝ))) <
      populationPdeResidualSq N ν (aBase yδ).1 (aBase yδ).2}
  let good : Set Ω₀ := {ω | ‖qSafe ω - qExact‖ ≤ rBaseStoch ω}
  have hbadB : P badBase ≤ ENNReal.ofReal ζBase :=
    high_prob_pde_residual_sq_compl_le h_indepB hX_measB h_lawB hNB hbB hMB hζB0 hζB1
  have hrej_sub : rejected ⊆ (good ∩ rejected) ∪ badBase := by
    intro ω hω
    by_cases hbad : ω ∈ badBase
    · exact Or.inr hbad
    · refine Or.inl ⟨?_, hω⟩
      have hresB : populationPdeResidual N ν (aBase yδ).1 (aBase yδ).2 ≤
          hpPdeResidual N bPdeBase ζBase MBase (aBase yδ).1 (aBase yδ).2
            (fun j ↦ XBase j ω) := by
        rw [populationPdeResidual_def, hpPdeResidual_def]
        exact Real.sqrt_le_sqrt (not_lt.mp hbad)
      have hvalB := norm_sub_le_stochasticUncertaintyRadius_of_residual_le hobs hstab hbaseAdm hresB
      change ‖qSafe ω - qExact‖ ≤ rBaseStoch ω
      dsimp only [qSafe]
      rw [noHarmSelect_of_not_accepts _ _ hω]
      exact hvalB
  have hP_le : P rejected ≤ P (good ∩ rejected) + ENNReal.ofReal ζBase := by
    calc
      P rejected ≤ P ((good ∩ rejected) ∪ badBase) := measure_mono hrej_sub
      _ ≤ P (good ∩ rejected) + P badBase := measure_union_le _ _
      _ ≤ P (good ∩ rejected) + ENNReal.ofReal ζBase := by gcongr
  have hP_real_le : (P rejected).toReal ≤ (P (good ∩ rejected)).toReal + ζBase := by
    have h_ne_top : P (good ∩ rejected) + ENNReal.ofReal ζBase ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, ENNReal.ofReal_ne_top⟩
    have h_toReal := ENNReal.toReal_mono h_ne_top hP_le
    rwa [ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hζB0.le] at h_toReal
  have h_inv_mul : (P rejected)⁻¹ * P (good ∩ rejected) ≤ P[| rejected] good := by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.le_restrict_apply rejected good) bot_le
  have hP_rej_ne_zero : P rejected ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl _ hpos
  have h_cond_ne_top : P[| rejected] good ≠ ∞ := by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hP_rej_ne_zero) (measure_ne_top _ _)
  have h_cond_real :
      (P (good ∩ rejected)).toReal / (P rejected).toReal ≤ (P[| rejected] good).toReal := by
    have h := ENNReal.toReal_mono h_cond_ne_top h_inv_mul
    rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul] at h
  have h_div :
      1 - ζBase / (P rejected).toReal ≤ (P (good ∩ rejected)).toReal / (P rejected).toReal := by
    have h1 : (P rejected).toReal - ζBase ≤ (P (good ∩ rejected)).toReal := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hpos.le
    have h_eq : ((P rejected).toReal - ζBase) / (P rejected).toReal =
        1 - ζBase / (P rejected).toReal := by field_simp [hpos.ne']
    rwa [h_eq] at h2
  exact h_div.trans h_cond_real

private theorem isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private theorem volume_Icc_real_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic a) = a := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Iic]
  have h_inter : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ha1⟩⟩
  rw [h_inter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha0), sub_zero]

private theorem volume_Icc_real_Ioi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ioi a) = 1 - a := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Ioi]
  have h_inter : Set.Ioi a ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ha0.trans h1.le, h3⟩⟩
  rw [h_inter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]

private theorem iIndepFun_fin_one [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (f : Fin 1 → Ω₀ → Ω) :
    iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hS : S = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun i _ ↦ Fin.eq_zero i⟩
    subst hS; simp
  · have hS : S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h0 (Fin.eq_zero i ▸ hi)
    subst hS; simp [measure_univ]

/-- **Counterexample to the unconditioned conditional reading of
`eq:stochastic-rejected-baseline`**: on `Ω = ℝ` with `ν = volume.restrict (Set.Icc (0 : ℝ) 1)`
and `P = ν.prod ν` on `ℝ × ℝ`, with genuinely independent `Fin 1` validation draws
`XBase _ ω = ω.1` and `XLearn _ ω = ω.2` of law `ν`, every standing and local assumption of
`cor:stochastic-no-harm-selection` holds (`M = 1`, `ζ_base = ζ_learn = 1 / 2`, `ε_safe = 0`,
`cStab = 1`, `p = 1`, `A = Set.univ`), yet `(P rejected).toReal = 1 / 4 > 0` and the conditional
probability `(P[| rejected] {ω | ‖q_safe ω - q†‖ ≤ rBaseStoch ω}).toReal = 0 < 1 - ζ_base`. -/
theorem stochastic_no_harm_rejected_cond_counterexample :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure (ℝ × ℝ) := ν.prod ν
    let XBase : Fin 1 → (ℝ × ℝ) → ℝ := fun _ ω ↦ ω.1
    let XLearn : Fin 1 → (ℝ × ℝ) → ℝ := fun _ ω ↦ ω.2
    let H : ℝ → ℝ := fun _ ↦ 0
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let N : ℝ → ℝ → ℝ → ℝ := fun u q x ↦
      q * (if u = 0 then (if x ≤ 1 / 4 then 0 else 2 / Real.sqrt 3) else 1)
    let uExact : ℝ := 0
    let qExact : ℝ := 0
    let yδ : ℝ := 0
    let δ : ℝ := 0
    let cStab : ℝ := 1
    let p : ℝ := 1
    let A : Set (ℝ × ℝ) := Set.univ
    let M : ℕ := 1
    let ζBase : ℝ := 1 / 2
    let ζLearn : ℝ := 1 / 2
    let εSafe : ℝ := 0
    let bPdeBase : ℝ := 4 / 3
    let bPdeLearn : ℝ := 1
    let candBase : ℝ × ℝ := (0, 1)
    let candLearn : ℝ × ℝ := (1, 1)
    let rBaseStoch : (ℝ × ℝ) → ℝ := fun ω ↦
      stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase M
        candBase.1 candBase.2 (fun j ↦ XBase j ω)
    let rLearnStoch : (ℝ × ℝ) → ℝ := fun ω ↦
      stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn M
        candLearn.1 candLearn.2 (fun j ↦ XLearn j ω)
    let rejected : Set (ℝ × ℝ) := {ω | ¬ NoHarmAccepts (rBaseStoch ω) (rLearnStoch ω) εSafe}
    let qSafe : (ℝ × ℝ) → ℝ := fun ω ↦
      (noHarmSelect candBase candLearn (rBaseStoch ω) (rLearnStoch ω) εSafe).2
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure P ∧
      iIndepFun XBase P ∧ iIndepFun XLearn P ∧ IndepFun (XBase 0) (XLearn 0) P ∧
      (∀ j, Measure.map (XBase j) P = ν) ∧ (∀ j, Measure.map (XLearn j) P = ν) ∧
      HasObservationNoise H uExact yδ δ ∧
      HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
        uExact qExact cStab p A ∧
      HasBoundedResidualEnvelope N ν candBase.1 candBase.2 bPdeBase ∧
      HasBoundedResidualEnvelope N ν candLearn.1 candLearn.2 bPdeLearn ∧
      (P rejected).toReal = 1 / 4 ∧ 0 < (P rejected).toReal ∧
      (P[| rejected] {ω | ‖qSafe ω - qExact‖ ≤ rBaseStoch ω}).toReal = 0 ∧
      (P[| rejected] {ω | ‖qSafe ω - qExact‖ ≤ rBaseStoch ω}).toReal < 1 - ζBase := by
  intro ν P XBase XLearn H B N uExact qExact yδ δ cStab p A M ζBase ζLearn εSafe
    bPdeBase bPdeLearn candBase candLearn rBaseStoch rLearnStoch rejected qSafe
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_volume_Icc
  have hP_prob : IsProbabilityMeasure P := by infer_instance
  have h_mapB : ∀ j, Measure.map (XBase j) P = ν := fun _ ↦ by
    change Measure.map Prod.fst (ν.prod ν) = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h_mapL : ∀ j, Measure.map (XLearn j) P = ν := fun _ ↦ by
    change Measure.map Prod.snd (ν.prod ν) = ν
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h_indepB : iIndepFun XBase P := iIndepFun_fin_one XBase
  have h_indepL : iIndepFun XLearn P := iIndepFun_fin_one XLearn
  have h_indepBL : IndepFun (XBase 0) (XLearn 0) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, h_mapB 0, h_mapL 0]
    change Measure.map id P = P
    exact Measure.map_id
  have hobs : HasObservationNoise H uExact yδ δ := by
    rw [hasObservationNoise_iff]; simp [yδ, H, uExact, δ]
  have h_int_piece : ∫ x, (if x ≤ (1 / 4 : ℝ) then (0 : ℝ) else 4 / 3) ∂ν = 1 := by
    have h_ind : (fun x : ℝ ↦ if x ≤ (1 / 4 : ℝ) then (0 : ℝ) else 4 / 3) =
        (Set.Ioi (1 / 4 : ℝ)).indicator (fun _ ↦ (4 / 3 : ℝ)) := by
      ext x
      simp only [Set.indicator_apply, Set.mem_Ioi]
      split_ifs <;> first | rfl | linarith
    rw [h_ind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
      volume_Icc_real_Ioi (by norm_num) (by norm_num)]
    norm_num
  have h_pop : ∀ u q : ℝ, populationPdeResidual N ν u q = |q| := by
    intro u q
    rw [populationPdeResidual_def, populationPdeResidualSq_def]
    by_cases hu : u = 0
    · have h_fn : (fun x ↦ ‖N u q x‖ ^ 2) =
          fun x ↦ q ^ 2 * (if x ≤ (1 / 4 : ℝ) then (0 : ℝ) else 4 / 3) := by
        ext x
        simp only [N, hu, ↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow]
        split_ifs
        · simp
        · rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h_fn, integral_const_mul, h_int_piece, mul_one, Real.sqrt_sq_eq_abs]
    · have h_fn : (fun x ↦ ‖N u q x‖ ^ 2) = fun _ ↦ q ^ 2 := funext fun x ↦ by simp [N, hu]
      rw [h_fn, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul, Real.sqrt_sq_eq_abs]
  have hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A := by
    rw [hasConditionalStability_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun u q _ ↦ ?_⟩
    simp only [H, B, uExact, qExact, cStab, p, sub_zero, norm_zero, zero_add, add_zero,
      Real.rpow_one, one_mul, Real.norm_eq_abs, h_pop u q, abs_abs, le_refl]
  have hbB : HasBoundedResidualEnvelope N ν candBase.1 candBase.2 bPdeBase := by
    refine ⟨by norm_num, Filter.Eventually.of_forall fun x ↦ ?_⟩
    simp only [N, candBase, ↓reduceIte, one_mul, Real.norm_eq_abs, sq_abs, bPdeBase]
    split_ifs
    · norm_num
    · rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hbL : HasBoundedResidualEnvelope N ν candLearn.1 candLearn.2 bPdeLearn := by
    refine ⟨by norm_num, Filter.Eventually.of_forall fun x ↦ ?_⟩
    simp [N, candLearn, bPdeLearn]
  have h_log_bound : (4 / 3 : ℝ) * Real.sqrt (Real.log 2 / 2) < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 :=
      lt_of_eq_of_lt (by norm_num) (Real.add_one_lt_exp one_ne_zero)
    have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    have h_sq : ((4 / 3 : ℝ) * Real.sqrt (Real.log 2 / 2)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))]
      linarith
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (Real.sqrt_nonneg (Real.log 2 / 2))]
  have h_rBase_le : ∀ ω : ℝ × ℝ, ω.1 ≤ 1 / 4 →
      rBaseStoch ω = Real.sqrt ((4 / 3 : ℝ) * Real.sqrt (Real.log 2 / 2)) := fun ω hω ↦ by
    simp only [rBaseStoch, stochasticUncertaintyRadius_def, dataResidual_def, bcResidual_def,
      hpPdeResidual_def, empiricalPdeResidualSq_def, H, B, N, yδ, δ, cStab, p, bPdeBase,
      ζBase, M, candBase, XBase]
    norm_num [hω]
  have h_rBase_gt : ∀ ω : ℝ × ℝ, 1 / 4 < ω.1 →
      rBaseStoch ω = Real.sqrt (4 / 3 + (4 / 3 : ℝ) * Real.sqrt (Real.log 2 / 2)) := by
    intro ω hω
    have hnot : ¬ ω.1 ≤ 1 / 4 := not_le.mpr hω
    simp only [rBaseStoch, stochasticUncertaintyRadius_def, dataResidual_def, bcResidual_def,
      hpPdeResidual_def, empiricalPdeResidualSq_def, H, B, N, yδ, δ, cStab, p, bPdeBase,
      ζBase, M, candBase, XBase, hnot, ↓reduceIte, one_mul]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h_rLearn_eq : ∀ ω : ℝ × ℝ, rLearnStoch ω = Real.sqrt (1 + Real.sqrt (Real.log 2 / 2)) := by
    intro ω
    simp only [rLearnStoch, stochasticUncertaintyRadius_def, dataResidual_def, bcResidual_def,
      hpPdeResidual_def, empiricalPdeResidualSq_def, H, B, N, yδ, δ, cStab, p, bPdeLearn,
      ζLearn, M, candLearn, XLearn]
    norm_num
  have h_rej_eq : rejected = (Set.Iic (1 / 4 : ℝ)) ×ˢ (Set.univ : Set ℝ) := by
    ext ω
    simp only [rejected, Set.mem_ofPred_eq, noHarmAccepts_iff, εSafe, add_zero, not_le,
      Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true]
    rw [h_rLearn_eq ω]
    by_cases hω : ω.1 ≤ 1 / 4
    · rw [h_rBase_le ω hω]
      refine ⟨fun _ ↦ hω, fun _ ↦ Real.sqrt_lt_sqrt (by positivity) ?_⟩
      linarith [h_log_bound, Real.sqrt_nonneg (Real.log 2 / 2)]
    · rw [h_rBase_gt ω (lt_of_not_ge hω)]
      refine ⟨fun hlt ↦ False.elim ((not_le_of_gt hlt) (Real.sqrt_le_sqrt ?_)), fun h ↦ absurd h hω⟩
      linarith [Real.sqrt_nonneg (Real.log 2 / 2)]
  have hP_rej_real : (P rejected).toReal = 1 / 4 := by
    rw [h_rej_eq, Measure.prod_prod, ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one,
      mul_one]
    exact volume_Icc_real_Iic (by norm_num) (by norm_num)
  have h_disj : rejected ∩ {ω | ‖qSafe ω - qExact‖ ≤ rBaseStoch ω} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_le]
    intro hrej
    have hω1 : ω.1 ≤ 1 / 4 := (by rwa [← h_rej_eq] : ω ∈ Set.Iic (1 / 4 : ℝ) ×ˢ Set.univ).1
    have hq : qSafe ω = 1 := by
      dsimp only [qSafe]; rw [noHarmSelect_of_not_accepts _ _ hrej]
    rw [hq, h_rBase_le ω hω1]
    simp only [qExact, sub_zero, norm_one]
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have h_cond_zero : (P[| rejected] {ω | ‖qSafe ω - qExact‖ ≤ rBaseStoch ω}).toReal = 0 := by
    have hm_rej : MeasurableSet rejected := by
      rw [h_rej_eq]; exact measurableSet_Iic.prod MeasurableSet.univ
    rw [ProbabilityTheory.cond_apply hm_rej P, h_disj, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  refine ⟨hν_prob, hP_prob, h_indepB, h_indepL, h_indepBL, h_mapB, h_mapL, hobs, hstab, hbB, hbL,
    hP_rej_real, by rw [hP_rej_real]; norm_num, h_cond_zero, ?_⟩
  rw [h_cond_zero]; norm_num [ζBase]

/-- **Non-degenerate joint intended-domain witness**: exhibits concrete, non-degenerate
inverse-problem data (`δ = 1 / 4 > 0`, `cStab = 2 > 0`, `p = 1`, `ε_safe = 1 / 8 > 0`, strictly
positive data, population PDE, and boundary residuals) satisfying all standing and local
assumptions of `high_prob_pde_residual`, `stochastic_certified_containment`,
`stochastic_no_harm_selection`, and `stochastic_no_harm_selection_rejected_implication`
simultaneously. -/
theorem stochastic_joint_intended_domain_witness :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure (ℝ × ℝ) := ν.prod ν
    let XBase : Fin 1 → (ℝ × ℝ) → ℝ := fun _ ω ↦ ω.1
    let XLearn : Fin 1 → (ℝ × ℝ) → ℝ := fun _ ω ↦ ω.2
    let H : ℝ → ℝ := fun u ↦ u
    let B : ℝ → ℝ → ℝ := fun u q ↦ q - u
    let N : ℝ → ℝ → ℝ → ℝ := fun u q x ↦ (q - u) * (if x ≤ 1 / 2 then 1 else 2)
    let uExact : ℝ := 1; let qExact : ℝ := 1; let yδ : ℝ := 5 / 4; let δ : ℝ := 1 / 4
    let cStab : ℝ := 2; let p : ℝ := 1; let A : Set (ℝ × ℝ) := Set.univ; let M : ℕ := 1
    let ζBase : ℝ := 1 / 4; let ζLearn : ℝ := 1 / 4; let εSafe : ℝ := 1 / 8
    let bPdeBase : ℝ := 4; let bPdeLearn : ℝ := 1
    let aBase : ℝ → ℝ × ℝ := fun _ ↦ (2, 3); let aLearn : ℝ → ℝ × ℝ := fun _ ↦ (3 / 2, 2)
    0 < δ ∧ 0 < cStab ∧ 0 < εSafe ∧
      HasObservationNoise H uExact yδ δ ∧
      HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
        uExact qExact cStab p A ∧
      aBase yδ ∈ A ∧ aLearn yδ ∈ A ∧
      0 < dataResidual H yδ (aBase yδ).1 ∧
      0 < populationPdeResidual N ν (aBase yδ).1 (aBase yδ).2 ∧
      0 < bcResidual B (aBase yδ).1 (aBase yδ).2 ∧
      0 < dataResidual H yδ (aLearn yδ).1 ∧
      0 < populationPdeResidual N ν (aLearn yδ).1 (aLearn yδ).2 ∧
      0 < bcResidual B (aLearn yδ).1 (aLearn yδ).2 ∧
      ENNReal.ofReal (1 - ζBase) ≤
        P {ω | populationPdeResidual N ν (aBase yδ).1 (aBase yδ).2 ≤
          hpPdeResidual N bPdeBase ζBase M (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)} ∧
      ENNReal.ofReal (1 - ζBase) ≤
        P {ω | ‖(aBase yδ).2 - qExact‖ ≤
          stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase M
            (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)} ∧
      ENNReal.ofReal (1 - ζBase - ζLearn) ≤
        P {ω |
          ‖(noHarmSelect (aBase yδ) (aLearn yδ)
            (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase M
              (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω))
            (stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn M
              (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω))
            εSafe).2 - qExact‖ ≤
          stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase M
            (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω) + εSafe} ∧
      ENNReal.ofReal (1 - ζBase) ≤
        P {ω |
          let rBaseStoch := stochasticUncertaintyRadius H N B yδ cStab p δ bPdeBase ζBase M
            (aBase yδ).1 (aBase yδ).2 (fun j ↦ XBase j ω)
          let rLearnStoch := stochasticUncertaintyRadius H N B yδ cStab p δ bPdeLearn ζLearn M
            (aLearn yδ).1 (aLearn yδ).2 (fun j ↦ XLearn j ω)
          let qSafe := (noHarmSelect (aBase yδ) (aLearn yδ) rBaseStoch rLearnStoch εSafe).2
          ¬ NoHarmAccepts rBaseStoch rLearnStoch εSafe → ‖qSafe - qExact‖ ≤ rBaseStoch} := by
  intro ν P XBase XLearn H B N uExact qExact yδ δ cStab p A M ζBase ζLearn εSafe
    bPdeBase bPdeLearn aBase aLearn
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_volume_Icc
  have h_mapB : ∀ j, Measure.map (XBase j) P = ν := fun _ ↦ by
    change Measure.map Prod.fst (ν.prod ν) = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h_mapL : ∀ j, Measure.map (XLearn j) P = ν := fun _ ↦ by
    change Measure.map Prod.snd (ν.prod ν) = ν
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h_indepB : iIndepFun XBase P := iIndepFun_fin_one XBase
  have h_indepL : iIndepFun XLearn P := iIndepFun_fin_one XLearn
  have hX_measB : ∀ j, AEMeasurable (XBase j) P := fun _ ↦ measurable_fst.aemeasurable
  have hX_measL : ∀ j, AEMeasurable (XLearn j) P := fun _ ↦ measurable_snd.aemeasurable
  have hobs : HasObservationNoise H uExact yδ δ := by
    rw [hasObservationNoise_iff]; norm_num [yδ, H, uExact, δ]
  have h_int_w : ∫ x, (if x ≤ (1 / 2 : ℝ) then (1 : ℝ) else 4) ∂ν = 5 / 2 := by
    have h_split : (fun x : ℝ ↦ if x ≤ (1 / 2 : ℝ) then (1 : ℝ) else 4) = fun x ↦
        (Set.Iic (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x +
          (Set.Ioi (1 / 2 : ℝ)).indicator (fun _ ↦ (4 : ℝ)) x := by
      ext x
      simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioi]
      by_cases hx : x ≤ (1 / 2 : ℝ)
      · simp only [hx, ↓reduceIte, not_lt.mpr hx, add_zero]
      · simp only [hx, ↓reduceIte, lt_of_not_ge hx, zero_add]
    rw [h_split, integral_add]
    · rw [integral_indicator_const _ measurableSet_Iic,
        integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, smul_eq_mul,
        volume_Icc_real_Iic (by norm_num) (by norm_num),
        volume_Icc_real_Ioi (by norm_num) (by norm_num)]
      norm_num
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    · exact (integrable_const (4 : ℝ)).indicator measurableSet_Ioi
  have h_pop : ∀ u q : ℝ, populationPdeResidualSq N ν u q = (q - u) ^ 2 * (5 / 2) := by
    intro u q
    rw [populationPdeResidualSq_def]
    have h_fn : (fun x ↦ ‖N u q x‖ ^ 2) =
        fun x ↦ (q - u) ^ 2 * (if x ≤ (1 / 2 : ℝ) then (1 : ℝ) else 4) := by
      ext x; simp only [N, Real.norm_eq_abs, sq_abs, mul_pow]; split_ifs <;> ring
    rw [h_fn, integral_const_mul, h_int_w]
  have hstab : HasConditionalStability H (fun u q ↦ populationPdeResidual N ν u q) B
      uExact qExact cStab p A := by
    rw [hasConditionalStability_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun u q _ ↦ ?_⟩
    simp only [H, B, uExact, qExact, cStab, p, Real.rpow_one, Real.norm_eq_abs]
    have htri : |q - 1| ≤ |u - 1| + |q - u| := by
      calc |q - 1| = |(u - 1) + (q - u)| := by ring_nf
      _ ≤ |u - 1| + |q - u| := abs_add_le _ _
    linarith [abs_nonneg (populationPdeResidual N ν u q), abs_nonneg (u - 1), abs_nonneg (q - u)]
  have hNB : AEStronglyMeasurable (fun x ↦ N (aBase yδ).1 (aBase yδ).2 x) ν :=
    (measurable_const.mul
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable
  have hNL : AEStronglyMeasurable (fun x ↦ N (aLearn yδ).1 (aLearn yδ).2 x) ν :=
    (measurable_const.mul
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable
  have hbB : HasBoundedResidualEnvelope N ν (aBase yδ).1 (aBase yδ).2 bPdeBase := by
    refine ⟨by norm_num, Filter.Eventually.of_forall fun x ↦ ?_⟩
    simp only [N, aBase, Real.norm_eq_abs, sq_abs, bPdeBase]; split_ifs <;> norm_num
  have hbL : HasBoundedResidualEnvelope N ν (aLearn yδ).1 (aLearn yδ).2 bPdeLearn := by
    refine ⟨by norm_num, Filter.Eventually.of_forall fun x ↦ ?_⟩
    simp only [N, aLearn, Real.norm_eq_abs, sq_abs, bPdeLearn]; split_ifs <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hobs, hstab, Set.mem_univ _, Set.mem_univ _,
    by rw [dataResidual_def]; norm_num [H, yδ, aBase],
    by rw [populationPdeResidual_def, h_pop]; norm_num [aBase],
    by rw [bcResidual_def]; norm_num [B, aBase],
    by rw [dataResidual_def]; norm_num [H, yδ, aLearn],
    by rw [populationPdeResidual_def, h_pop]; norm_num [aLearn],
    by rw [bcResidual_def]; norm_num [B, aLearn], ?_, ?_, ?_, ?_⟩
  · exact high_prob_pde_residual h_indepB hX_measB h_mapB hNB hbB (by norm_num) (by norm_num)
      (by norm_num)
  · exact stochastic_certified_containment hobs hstab (Set.mem_univ _) h_indepB hX_measB h_mapB
      hNB hbB (by norm_num) (by norm_num) (by norm_num)
  · exact stochastic_no_harm_selection hobs hstab (by norm_num) (Set.mem_univ _) (Set.mem_univ _)
      h_indepB hX_measB h_mapB hNB hbB (by norm_num) (by norm_num) (by norm_num)
      h_indepL hX_measL h_mapL hNL hbL (by norm_num) (by norm_num) (by norm_num)
  · exact stochastic_no_harm_selection_rejected_implication hobs hstab (Set.mem_univ _)
      XBase XLearn bPdeBase bPdeLearn ζBase ζLearn h_indepB hX_measB h_mapB hNB hbB
      (by norm_num) (by norm_num) (by norm_num)

end RejectedBaselineRepairAndCounterexample

end Papers.arxiv_2606_07153
