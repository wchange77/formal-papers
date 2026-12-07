module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanawat Sornwanee, "Full Conformal
   Prediction under Stochastic Non-Conformity Measure", arXiv:2606.28730,
   https://arxiv.org/abs/2606.28730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2606_28730.ConditionalSymmetry

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.Probability.Independence.InfinitePi

/-!
# Distributional Symmetry Counterexamples, Strict Class Separations, and Stochastic Regression

This module formalizes the counterexamples, strict hierarchy separations, and intended-domain
shared-initialization stochastic regression model under standard Lean axioms on the concrete
algorithmic probability space $(\Omega, P_{\mathrm{alg}}) = ([0, 1]^2, \mathrm{volume})$:

1. **Two independent standard Brownian motions on $[0, 1]^2$**: `wienerPathFromUnitInterval`,
   `brownianPath₁`, `brownianPath₂`, and `brownianUnitCombo` $B_t(\omega) + B'_{1 - t}(\omega)$
   with joint Borel measurability, marginal $\mathcal{N}(0, 1)$ law, increment law
   $\mathcal{N}(0, 2|u - v|)$, and half-space probability $1 / 2$ when $u \ne v$.
2. **Insufficiency of distributional permutation symmetry**: `brownianTrainingAlg` and
   `brownianScoreFamily`, proving $\mathcal{N}(0, 1)$ marginals, `IsRandomizedAlgSymmetric`,
   `IsPermInvariantInDist`, leave-one-out score collapse, conditional conformal $p$-value law
   $\frac{1}{2}\delta_{1/(m+2)} + \frac{1}{2}\delta_1$ ($\frac{1}{2}\delta_{1/3} +
   \frac{1}{2}\delta_1$ at $N = 2$), unconditional sublevel mass $1 / 2$ at $1 / 3$ under i.i.d.
   $\mathrm{Unif}([0, 1]^2)$ data, and failure of `IsValidPValue` and `IsConformalValid` (plus
   `twoSeedScoreFamily`).
3. **Strict separation hierarchy and shared-initialization regression**: separation of `CI&D` from
   `D`, separation of `DT` from `AS ∩ I&D` (`piecewiseSeedScoreFamily`), separation of `AS` and
   `I&D` (`sharedSeedScoreFamily`, `indepFoldScoreFamily`), the shared-initialization plus per-fold
   stochastic regression residual `sharedInitRegressionScore` in `CI&D \ (AS ∪ I&D)` with valid
   $p$-value and coverage $\ge 1 - \alpha$ under i.i.d. $\mathrm{Unif}([0, 1]^2)$ data, and
   `exists_strict_separations_unitSquare` for all $N \ge 2$.

## Main declarations

- `wienerPathFromUnitInterval`, `brownianPath₁`, `brownianPath₂`, `brownianUnitCombo`,
  `hasLaw_brownianPath₁`, `hasLaw_brownianPath₂`, `indepFun_brownianPath₁_brownianPath₂`,
  `hasLaw_brownianUnitCombo`, `hasLaw_sub_brownianUnitCombo`,
  `volume_real_brownianUnitCombo_le_eq_half`, `volume_real_brownianUnitCombo_lt_eq_half`
- `brownianTrainingAlg`, `brownianScoreFamily`, `isRandomizedAlgSymmetric_brownianTrainingAlg`,
  `isPermInvariantInDist_brownianScoreFamily`, `map_stochasticConformalPValue_brownianScoreFamily`,
  `map_stochasticConformalPValue_brownianScoreFamily_one`,
  `measureReal_brownianScoreFamily_le_one_third`,
  `not_isValidPValue_brownianScoreFamily_unitSquare`, `not_isConformalValid_brownianScoreFamily`,
  `twoSeedScoreFamily`, `isPermInvariantInDist_twoSeedScoreFamily`,
  `not_isConformalValid_twoSeedScoreFamily`
- `not_isCondIndepPermInvariantInDist_brownianScoreFamily`, `piecewiseSeedScoreFamily`,
  `isASPermInvariant_piecewiseSeedScoreFamily`,
  `exists_forall_ne_piecewiseSeedScoreFamily_leaveOneOutVec_eq_zero`,
  `isIndepPermInvariantInDist_piecewiseSeedScoreFamily`,
  `not_isDetPermInvariant_piecewiseSeedScoreFamily`
- `indepUniformSeq`, `sharedSeedScoreFamily`, `indepFoldScoreFamily`, `sharedInitRegressionScore`,
  `isCondIndepPermInvariantInDist_sharedInitRegressionScore`,
  `not_isASPermInvariant_sharedInitRegressionScore`,
  `not_isIndepPermInvariantInDist_sharedInitRegressionScore`,
  `isValidPValue_sharedInitRegressionScore_iid_unitSquare`,
  `coverage_sharedInitRegressionScore_iid_unitSquare`, `exists_strict_separations_unitSquare`

## Source correspondence

- `main.tex`, Section 3
  (`\label{section:distributionisnotdufficiebt}`, lines 180–229) and Footnote 9 (line 228): two
  independent standard Brownian motions, randomized algorithm $\mathcal{A}(z_1, z_2; \omega)(z_3) =
  B_{y_2}(\omega) + B'_{1 - y_2}(\omega)$, leave-one-out score collapse, conditional law
  $\frac{1}{2}\delta_{1/3} + \frac{1}{2}\delta_1$, failure of $p$-value validity under i.i.d.
  $\mathrm{Unif}([0, 1]^2)$ data, and the two-seed counterexample $S_1 = S_2 = \omega_1$,
  $S_3 = \omega_2$.
- `main.tex`, Section 5, Figure 1 (`\label{fig:placeholder}`,
  lines 325–333): strict inclusion diagram across `DT`, `AS`, `I&D`, `CI&D`, and `D`, together with
  the shared parameter initialization plus redrawn per-fold stochasticity model conditioned on $C$.
- `main.tex`, Appendix D (lines 557–596): concrete separation space
  $\Omega = [0, 1]^2$ with Lebesgue measure, $\mathcal{Z} = \{0, 1\} \times [0, 1]$,
  $\mathcal{S} = \mathbb{R}$, Subsection D.1 ($\mathrm{CI\&D} \subsetneq \mathrm{D}$), and
  Subsection D.2 ($\mathrm{DT} \subsetneq \mathrm{AS} \cap \mathrm{I\&D}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28730

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "ℙ₁" => (volume : Measure unitInterval)
local notation "ℙ₂" => (volume : Measure (unitInterval × unitInterval))

/-! ### 1. Two Independent Standard Brownian Motions on `unitInterval × unitInterval` -/

/-- Measure-preserving realization of a standard Wiener path in $C([0, 1], \mathbb{R})$ from
`unitInterval`. -/
noncomputable def wienerPathFromUnitInterval : unitInterval → C(unitInterval, ℝ) :=
  (MeasureTheory.Measure.exists_measurePreserving_from_unitInterval
    (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ))).choose
/-- `wienerPathFromUnitInterval` pushes `volume` on `unitInterval` to `stdWienerMeasure`. -/
theorem measurePreserving_wienerPathFromUnitInterval :
    MeasurePreserving wienerPathFromUnitInterval volume ProbabilityTheory.stdWienerMeasure :=
  (MeasureTheory.Measure.exists_measurePreserving_from_unitInterval
    (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ))).choose_spec
attribute [irreducible] wienerPathFromUnitInterval
/-- Borel measurability of `wienerPathFromUnitInterval`. -/
@[fun_prop]
theorem measurable_wienerPathFromUnitInterval : Measurable wienerPathFromUnitInterval :=
  measurePreserving_wienerPathFromUnitInterval.measurable

/-- First coordinate standard Brownian motion $B(\omega) \in C([0, 1], \mathbb{R})$ on $[0, 1]^2$.
-/
noncomputable def brownianPath₁ (ω : unitInterval × unitInterval) : C(unitInterval, ℝ) :=
  wienerPathFromUnitInterval ω.1
/-- Definitional unfolding of `brownianPath₁`. -/
lemma brownianPath₁_def :
    brownianPath₁ = fun ω : unitInterval × unitInterval ↦ wienerPathFromUnitInterval ω.1 := by rfl
/-- Pointwise evaluation of `brownianPath₁`. -/
@[simp, grind =]
lemma brownianPath₁_apply (ω : unitInterval × unitInterval) :
    brownianPath₁ ω = wienerPathFromUnitInterval ω.1 := by rfl
/-- Second coordinate standard Brownian motion $B'(\omega) \in C([0, 1], \mathbb{R})$ on $[0, 1]^2$.
-/
noncomputable def brownianPath₂ (ω : unitInterval × unitInterval) : C(unitInterval, ℝ) :=
  wienerPathFromUnitInterval ω.2
/-- Definitional unfolding of `brownianPath₂`. -/
lemma brownianPath₂_def :
    brownianPath₂ = fun ω : unitInterval × unitInterval ↦ wienerPathFromUnitInterval ω.2 := by rfl
/-- Pointwise evaluation of `brownianPath₂`. -/
@[simp, grind =]
lemma brownianPath₂_apply (ω : unitInterval × unitInterval) :
    brownianPath₂ ω = wienerPathFromUnitInterval ω.2 := by rfl
/-- Unit-variance Gaussian process $B_t(\omega) + B'_{1 - t}(\omega)$ on $[0, 1]^2$. -/
noncomputable def brownianUnitCombo (t : unitInterval) (ω : unitInterval × unitInterval) : ℝ :=
  brownianPath₁ ω t + brownianPath₂ ω (unitInterval.symm t)
/-- Definitional unfolding of `brownianUnitCombo`. -/
lemma brownianUnitCombo_def (t : unitInterval) :
    brownianUnitCombo t = fun ω : unitInterval × unitInterval ↦
      brownianPath₁ ω t + brownianPath₂ ω (unitInterval.symm t) := by rfl
/-- Pointwise evaluation of `brownianUnitCombo`. -/
@[simp, grind =]
lemma brownianUnitCombo_apply (t : unitInterval) (ω : unitInterval × unitInterval) :
    brownianUnitCombo t ω = brownianPath₁ ω t + brownianPath₂ ω (unitInterval.symm t) := by rfl

/-- Borel measurability of `brownianPath₁`. -/
@[fun_prop]
theorem measurable_brownianPath₁ : Measurable brownianPath₁ :=
  measurable_wienerPathFromUnitInterval.comp measurable_fst
/-- Borel measurability of `brownianPath₂`. -/
@[fun_prop]
theorem measurable_brownianPath₂ : Measurable brownianPath₂ :=
  measurable_wienerPathFromUnitInterval.comp measurable_snd
/-- `brownianPath₁` preserves `volume` on `unitInterval × unitInterval` to `stdWienerMeasure`. -/
theorem measurePreserving_brownianPath₁ :
    MeasurePreserving brownianPath₁ volume ProbabilityTheory.stdWienerMeasure := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_wienerPathFromUnitInterval.comp measurePreserving_fst
/-- `brownianPath₂` preserves `volume` on `unitInterval × unitInterval` to `stdWienerMeasure`. -/
theorem measurePreserving_brownianPath₂ :
    MeasurePreserving brownianPath₂ volume ProbabilityTheory.stdWienerMeasure := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_wienerPathFromUnitInterval.comp measurePreserving_snd
/-- Under `volume` on `unitInterval × unitInterval`, `brownianPath₁` has law `stdWienerMeasure`. -/
theorem hasLaw_brownianPath₁ :
    HasLaw brownianPath₁ ProbabilityTheory.stdWienerMeasure volume :=
  measurePreserving_brownianPath₁.hasLaw
/-- Under `volume` on `unitInterval × unitInterval`, `brownianPath₂` has law `stdWienerMeasure`. -/
theorem hasLaw_brownianPath₂ :
    HasLaw brownianPath₂ ProbabilityTheory.stdWienerMeasure volume :=
  measurePreserving_brownianPath₂.hasLaw
/-- Independence of `brownianPath₁` and `brownianPath₂` under `volume` on $[0, 1]^2$. -/
theorem indepFun_brownianPath₁_brownianPath₂ : IndepFun brownianPath₁ brownianPath₂ volume := by
  rw [Measure.volume_eq_prod]
  exact indepFun_prod₀ measurable_wienerPathFromUnitInterval.aemeasurable
    measurable_wienerPathFromUnitInterval.aemeasurable

/-- Joint Borel measurability of `(t, ω) ↦ brownianUnitCombo t ω`. -/
@[fun_prop]
theorem measurable_uncurry_brownianUnitCombo :
    Measurable (Function.uncurry brownianUnitCombo) := by
  have hf : Measurable (Prod.fst : unitInterval × (unitInterval × unitInterval) → unitInterval) :=
    measurable_fst
  exact (continuous_eval.measurable.comp ((measurable_brownianPath₁.comp measurable_snd).prodMk
    hf)).add (continuous_eval.measurable.comp ((measurable_brownianPath₂.comp
      measurable_snd).prodMk (unitInterval.measurable_symm.comp hf)))
/-- Measurability of `ω ↦ brownianUnitCombo t ω` for any fixed $t \in [0, 1]$. -/
@[fun_prop]
theorem measurable_brownianUnitCombo (t : unitInterval) : Measurable (brownianUnitCombo t) :=
  measurable_uncurry_brownianUnitCombo.comp measurable_prodMk_left

/-- For every $t \in [0, 1]$, `brownianUnitCombo t` has law $\mathcal{N}(0, 1)$ under `volume`. -/
theorem hasLaw_brownianUnitCombo (t : unitInterval) :
    HasLaw (brownianUnitCombo t) (gaussianReal 0 1) volume := by
  let X₁ : unitInterval × unitInterval → ℝ := fun ω ↦ brownianPath₁ ω t
  let X₂ : unitInterval × unitInterval → ℝ := fun ω ↦ brownianPath₂ ω (unitInterval.symm t)
  have hX₁ : HasLaw X₁ (gaussianReal 0 (1 * ⟨t.1, t.2.1⟩)) ℙ₂ :=
    (hasLaw_eval_wienerMeasure 1 t).comp hasLaw_brownianPath₁
  have hX₂ : HasLaw X₂ (gaussianReal 0 (1 * ⟨(unitInterval.symm t).1, (unitInterval.symm t).2.1⟩))
      ℙ₂ := (hasLaw_eval_wienerMeasure 1 (unitInterval.symm t)).comp hasLaw_brownianPath₂
  have hind : IndepFun X₁ X₂ ℙ₂ := indepFun_brownianPath₁_brownianPath₂.comp
    (ContinuousMap.measurable_eval t) (ContinuousMap.measurable_eval (unitInterval.symm t))
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind hX₁ hX₂
  have hvar : (1 * ⟨t.1, t.2.1⟩ +
      1 * ⟨(unitInterval.symm t).1, (unitInterval.symm t).2.1⟩ : ℝ≥0) = 1 :=
    Subtype.ext (by
      change (1 : ℝ) * (t : ℝ) + (1 : ℝ) * (unitInterval.symm t : ℝ) = 1
      rw [unitInterval.coe_symm_eq]; ring)
  rw [add_zero, hvar] at hmap; exact ⟨(measurable_brownianUnitCombo t).aemeasurable, hmap⟩

private lemma hasLaw_sub_eval_stdWienerMeasure_nndist (s t : unitInterval) :
    HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ s - γ t) (gaussianReal 0 (nndist s t))
      ProbabilityTheory.stdWienerMeasure := by
  rcases le_total t s with hts | hst
  · have hlaw := hasLaw_sub_eval_wienerMeasure 1 hts
    have hvar : (1 * ⟨(s : ℝ) - (t : ℝ), sub_nonneg.mpr (Subtype.coe_le_coe.mpr hts)⟩ : ℝ≥0) =
        nndist s t := Subtype.ext (by
      have hle : (t : ℝ) ≤ (s : ℝ) := Subtype.coe_le_coe.mpr hts
      change (1 : ℝ) * ((s : ℝ) - (t : ℝ)) = (nndist s t : ℝ)
      simp [coe_nndist, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)])
    rwa [hvar] at hlaw
  · have hlaw := gaussianReal_neg (hasLaw_sub_eval_wienerMeasure 1 hst)
    have hvar : (1 * ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)⟩ : ℝ≥0) =
        nndist s t := Subtype.ext (by
      have hle : (s : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mpr hst
      rw [nndist_comm]; change (1 : ℝ) * ((t : ℝ) - (s : ℝ)) = (nndist t s : ℝ)
      simp [coe_nndist, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)])
    simpa only [neg_zero, hvar, show -(fun γ : C(unitInterval, ℝ) ↦ γ t - γ s) = fun γ ↦ γ s - γ t
      by ext; simp] using hlaw

/-- For all $u, v \in [0, 1]$, `ω ↦ brownianUnitCombo u ω - brownianUnitCombo v ω` has centered
Gaussian law $\mathcal{N}(0, 2|u - v|)$ under `volume`. -/
theorem hasLaw_sub_brownianUnitCombo (u v : unitInterval) :
    HasLaw (fun ω ↦ brownianUnitCombo u ω - brownianUnitCombo v ω)
      (gaussianReal 0 (2 * nndist u v)) volume := by
  let Δ₁ : unitInterval × unitInterval → ℝ := fun ω ↦ brownianPath₁ ω u - brownianPath₁ ω v
  let Δ₂ : unitInterval × unitInterval → ℝ :=
    fun ω ↦ brownianPath₂ ω (unitInterval.symm u) - brownianPath₂ ω (unitInterval.symm v)
  have hΔ₁ : HasLaw Δ₁ (gaussianReal 0 (nndist u v)) ℙ₂ :=
    (hasLaw_sub_eval_stdWienerMeasure_nndist u v).comp hasLaw_brownianPath₁
  have hsymm : nndist (unitInterval.symm u) (unitInterval.symm v) = nndist u v := by
    ext; simp only [coe_nndist, Subtype.dist_eq, Real.dist_eq, unitInterval.coe_symm_eq]
    rw [show (1 - (u : ℝ)) - (1 - (v : ℝ)) = -((u : ℝ) - (v : ℝ)) by ring, abs_neg]
  have hΔ₂ : HasLaw Δ₂ (gaussianReal 0 (nndist u v)) ℙ₂ := by
    have h := (hasLaw_sub_eval_stdWienerMeasure_nndist (unitInterval.symm u)
      (unitInterval.symm v)).comp hasLaw_brownianPath₂; rwa [hsymm] at h
  have hind : IndepFun Δ₁ Δ₂ ℙ₂ := indepFun_brownianPath₁_brownianPath₂.comp
    ((ContinuousMap.measurable_eval u).sub (ContinuousMap.measurable_eval v))
    ((ContinuousMap.measurable_eval (unitInterval.symm u)).sub
      (ContinuousMap.measurable_eval (unitInterval.symm v)))
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind hΔ₁ hΔ₂
  have hfn : Δ₁ + Δ₂ = fun ω ↦ brownianUnitCombo u ω - brownianUnitCombo v ω := by
    ext ω; change (brownianPath₁ ω u - brownianPath₁ ω v) + _ = _
    rw [brownianUnitCombo_apply, brownianUnitCombo_apply]; ring
  rw [add_zero, ← two_mul, hfn] at hmap
  exact ⟨(by fun_prop : Measurable fun ω ↦ brownianUnitCombo u ω - brownianUnitCombo v ω
    ).aemeasurable, hmap⟩

private lemma gaussianReal_zero_real_Ioi_eq_half {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = 1 / 2 ∧ (gaussianReal 0 v).real (Set.Ici 0) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  have hsymm_enn : gaussianReal 0 v (Set.Iio 0) = gaussianReal 0 v (Set.Ioi 0) := by
    have h := congr_arg (fun m : Measure ℝ ↦ m (Set.Ioi 0)) hneg
    rwa [Measure.map_apply measurable_neg measurableSet_Ioi,
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at h
  have h_ici_eq : gaussianReal 0 v (Set.Ici 0) = gaussianReal 0 v (Set.Ioi 0) := by
    rw [show Set.Ici (0 : ℝ) = {(0 : ℝ)} ∪ Set.Ioi 0 by
        ext; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
        exact le_iff_eq_or_lt.trans (or_congr_left eq_comm),
      measure_union (disjoint_singleton_left.mpr (lt_irrefl 0)) measurableSet_Ioi,
      measure_singleton, zero_add]
  have hcompl : (gaussianReal 0 v).real (Set.Iio 0) + (gaussianReal 0 v).real (Set.Ici 0) = 1 := by
    rw [← compl_Ici, measureReal_def, measureReal_def, prob_compl_eq_one_sub measurableSet_Ici,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, sub_add_cancel]
  have h_ioi := congr_arg ENNReal.toReal hsymm_enn; have h_ici := congr_arg ENNReal.toReal h_ici_eq
  simp only [← measureReal_def] at h_ioi h_ici; constructor <;> linarith

/-- Exact half-space probability for `brownianUnitCombo` whenever $u \ne v$ in $[0, 1]$. -/
theorem volume_real_brownianUnitCombo_le_eq_half {u v : unitInterval} (huv : u ≠ v) :
    (volume : Measure (unitInterval × unitInterval)).real
      {ω | brownianUnitCombo v ω ≤ brownianUnitCombo u ω} = 1 / 2 := by
  have hvar : (2 * nndist u v : ℝ≥0) ≠ 0 := mul_ne_zero two_ne_zero (mt nndist_eq_zero.mp huv)
  have hset : {ω : unitInterval × unitInterval | brownianUnitCombo v ω ≤ brownianUnitCombo u ω} =
      (fun ω ↦ brownianUnitCombo u ω - brownianUnitCombo v ω) ⁻¹' Set.Ici (0 : ℝ) := by
    ext ω; simp [sub_nonneg]
  exact (congr_arg _ hset).trans ((congr_arg ENNReal.toReal
    ((hasLaw_sub_brownianUnitCombo u v).measure_eq
      (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ))))).trans
    (gaussianReal_zero_real_Ioi_eq_half hvar).2)

/-- Strict half-space probability for `brownianUnitCombo` whenever $u \ne v$ in $[0, 1]$. -/
theorem volume_real_brownianUnitCombo_lt_eq_half {u v : unitInterval} (huv : u ≠ v) :
    (volume : Measure (unitInterval × unitInterval)).real
      {ω | brownianUnitCombo v ω < brownianUnitCombo u ω} = 1 / 2 := by
  have hvar : (2 * nndist u v : ℝ≥0) ≠ 0 := mul_ne_zero two_ne_zero (mt nndist_eq_zero.mp huv)
  have hset : {ω : unitInterval × unitInterval | brownianUnitCombo v ω < brownianUnitCombo u ω} =
      (fun ω ↦ brownianUnitCombo u ω - brownianUnitCombo v ω) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext ω; simp [sub_pos]
  exact (congr_arg _ hset).trans ((congr_arg ENNReal.toReal
    ((hasLaw_sub_brownianUnitCombo u v).measure_eq
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))).trans
    (gaussianReal_zero_real_Ioi_eq_half hvar).1)

/-! ### 2. Insufficiency of Distributional Symmetry for Full Conformal Prediction -/

/-- Randomized training algorithm returning the constant predictor $z_0 \mapsto B_{y_{m+1}}(\omega)
+ B'_{1 - y_{m+1}}(\omega)$ evaluated at the last training response coordinate. -/
noncomputable def brownianTrainingAlg {m : ℕ} {𝒳 : Type*}
    (u : Fin (m + 1) → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    (𝒳 × unitInterval) → ℝ := fun _ ↦ brownianUnitCombo (u (Fin.last m)).2 ω
/-- Definitional unfolding of `brownianTrainingAlg`. -/
lemma brownianTrainingAlg_def {m : ℕ} {𝒳 : Type*} (u : Fin (m + 1) → 𝒳 × unitInterval)
    (ω : unitInterval × unitInterval) :
    brownianTrainingAlg u ω = fun _ ↦ brownianUnitCombo (u (Fin.last m)).2 ω := by rfl
/-- Pointwise evaluation of `brownianTrainingAlg`. -/
@[simp, grind =]
lemma brownianTrainingAlg_apply {m : ℕ} {𝒳 : Type*} (u : Fin (m + 1) → 𝒳 × unitInterval)
    (ω : unitInterval × unitInterval) (z₀ : 𝒳 × unitInterval) :
    brownianTrainingAlg u ω z₀ = brownianUnitCombo (u (Fin.last m)).2 ω := by rfl

/-- Stochastic non-conformity score family induced by `brownianTrainingAlg`, evaluating at entry
$(m + 1)$ of the training prefix (hence at $z_2$ when $m = 1$, $N = 2$). -/
noncomputable def brownianScoreFamily {m : ℕ} {𝒳 : Type*} :
    StochasticScoreFamily (m + 1) (𝒳 × unitInterval) (unitInterval × unitInterval) ℝ :=
  scoreOfRandomizedAlg brownianTrainingAlg (fun f z₀ ↦ f z₀)
/-- Definitional unfolding of `brownianScoreFamily`. -/
lemma brownianScoreFamily_def {m : ℕ} {𝒳 : Type*} :
    brownianScoreFamily (m := m) (𝒳 := 𝒳) =
      scoreOfRandomizedAlg brownianTrainingAlg (fun f z₀ ↦ f z₀) := by rfl
/-- Pointwise evaluation of `brownianScoreFamily`. -/
@[simp, grind =]
lemma brownianScoreFamily_apply {m : ℕ} {𝒳 : Type*} (i : Fin (m + 2))
    (z : Fin (m + 2) → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    brownianScoreFamily i z ω = brownianUnitCombo (z (Fin.last m).castSucc).2 ω := by
  rw [brownianScoreFamily_def, scoreOfRandomizedAlg_apply, brownianTrainingAlg_apply, Fin.init_def]
/-- Specialization of `brownianScoreFamily` at $m = 1$ ($N = 2$). -/
lemma brownianScoreFamily_one_apply {𝒳 : Type*} (i : Fin 3)
    (z : Fin 3 → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    brownianScoreFamily (m := 1) i z ω = brownianUnitCombo (z 1).2 ω :=
  brownianScoreFamily_apply i z ω

/-- Measurability of `brownianTrainingAlg u` into `(𝒳 × unitInterval) → ℝ`. -/
theorem measurable_brownianTrainingAlg {m : ℕ} {𝒳 : Type*}
    (u : Fin (m + 1) → 𝒳 × unitInterval) : Measurable (brownianTrainingAlg u) :=
  Measurable.of_eval fun _ ↦ measurable_brownianUnitCombo (u (Fin.last m)).2
/-- Measurability of `ω ↦ brownianScoreFamily i z ω` for any fixed data tuple $z$. -/
theorem measurable_brownianScoreFamily_right {m : ℕ} {𝒳 : Type*} (i : Fin (m + 2))
    (z : Fin (m + 2) → 𝒳 × unitInterval) : Measurable (brownianScoreFamily i z) := by
  rw [funext fun ω ↦ brownianScoreFamily_apply i z ω]; fun_prop
/-- Joint measurability of `(z, ω) ↦ brownianScoreFamily i z ω` for measurable $\mathcal{X}$. -/
theorem measurable_uncurry_brownianScoreFamily {m : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (i : Fin (m + 2)) :
    Measurable (Function.uncurry (brownianScoreFamily (m := m) (𝒳 := 𝒳) i)) := by
  rw [show Function.uncurry (brownianScoreFamily (m := m) (𝒳 := 𝒳) i) =
      fun p : (Fin (m + 2) → 𝒳 × unitInterval) × (unitInterval × unitInterval) ↦
        Function.uncurry brownianUnitCombo ((p.1 (Fin.last m).castSucc).2, p.2) from
    funext fun ⟨z, ω⟩ ↦ brownianScoreFamily_apply i z ω]; fun_prop

/-- Every coordinate score `brownianScoreFamily i z` has marginal law $\mathcal{N}(0, 1)$ under
`volume` on `unitInterval × unitInterval`. -/
theorem hasLaw_brownianScoreFamily {m : ℕ} {𝒳 : Type*} (i : Fin (m + 2))
    (z : Fin (m + 2) → 𝒳 × unitInterval) :
    HasLaw (brownianScoreFamily i z) (gaussianReal 0 1) volume := by
  rw [funext fun ω ↦ brownianScoreFamily_apply i z ω]
  exact hasLaw_brownianUnitCombo (z (Fin.last m).castSucc).2

/-- `brownianTrainingAlg` satisfies `IsRandomizedAlgSymmetric` under `volume` on $[0, 1]^2$. -/
theorem isRandomizedAlgSymmetric_brownianTrainingAlg {m : ℕ} {𝒳 : Type*} :
    IsRandomizedAlgSymmetric (brownianTrainingAlg (m := m) (𝒳 := 𝒳)) volume := by
  rw [isRandomizedAlgSymmetric_iff]; intro σ u
  let c : ℝ → (𝒳 × unitInterval) → ℝ := Function.const (𝒳 × unitInterval)
  have hc_meas : Measurable c := Measurable.of_eval fun _ ↦ measurable_id
  have h_law (v : Fin (m + 1) → 𝒳 × unitInterval) :
      Measure.map (brownianTrainingAlg v) ℙ₂ = (gaussianReal 0 1).map c := by
    rw [show brownianTrainingAlg v = c ∘ brownianUnitCombo (v (Fin.last m)).2 from
        funext fun ω ↦ funext fun z₀ ↦ brownianTrainingAlg_apply v ω z₀,
      ← Measure.map_map hc_meas (measurable_brownianUnitCombo _),
      (hasLaw_brownianUnitCombo (v (Fin.last m)).2).map_eq]
  rw [h_law (fun k ↦ u (σ k)), h_law u]

/-- `brownianScoreFamily` satisfies `IsPermInvariantInDist` under `volume` on $[0, 1]^2$. -/
theorem isPermInvariantInDist_brownianScoreFamily {m : ℕ} {𝒳 : Type*} :
    IsPermInvariantInDist (brownianScoreFamily (m := m) (𝒳 := 𝒳)) volume := by
  rw [brownianScoreFamily_def]
  exact isRandomizedAlgSymmetric_brownianTrainingAlg.isPermInvariantInDist_scoreOfRandomizedAlg
    measurable_brownianTrainingAlg (fun z₀ ↦ measurable_pi_apply z₀)

/-- Leave-one-out evaluation of `jointScoreAlg brownianScoreFamily` at `Fin.last (m + 1)`. -/
theorem jointScoreAlg_brownianScoreFamily_last {m : ℕ} {𝒳 : Type*}
    (z : Fin (m + 2) → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    jointScoreAlg brownianScoreFamily z ω (Fin.last (m + 1)) =
      brownianUnitCombo (z (Fin.last m).castSucc).2 ω := by
  rw [jointScoreAlg_apply, leaveOneOutVec_last_index, brownianScoreFamily_apply]
/-- Leave-one-out evaluation of `jointScoreAlg brownianScoreFamily` at `k.castSucc`, collapsing to
the test response coordinate `z (Fin.last (m + 1))`. -/
theorem jointScoreAlg_brownianScoreFamily_castSucc {m : ℕ} {𝒳 : Type*}
    (z : Fin (m + 2) → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) (k : Fin (m + 1)) :
    jointScoreAlg brownianScoreFamily z ω k.castSucc =
      brownianUnitCombo (z (Fin.last (m + 1))).2 ω := by
  rw [jointScoreAlg_apply, brownianScoreFamily_apply, leaveOneOutVec_castSucc,
    show k.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) by
      rw [Fin.succAbove, ite_eq_right]; · rfl
      · simp only [Fin.castSucc_lt_castSucc_iff, not_lt]; exact Fin.le_last k]

/-- Explicit three-coordinate leave-one-out score evaluations at $m = 1$ ($N = 2$). -/
theorem jointScoreAlg_brownianScoreFamily_one_coords {𝒳 : Type*}
    (z : Fin 3 → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    jointScoreAlg (brownianScoreFamily (m := 1)) z ω 0 = brownianUnitCombo (z 2).2 ω ∧
      jointScoreAlg (brownianScoreFamily (m := 1)) z ω 1 = brownianUnitCombo (z 2).2 ω ∧
      jointScoreAlg (brownianScoreFamily (m := 1)) z ω 2 = brownianUnitCombo (z 1).2 ω :=
  ⟨jointScoreAlg_brownianScoreFamily_castSucc z ω 0,
    jointScoreAlg_brownianScoreFamily_castSucc z ω 1,
    jointScoreAlg_brownianScoreFamily_last z ω⟩

/-- Pointwise evaluation of `stochasticConformalPValue brownianScoreFamily z ω`. -/
theorem stochasticConformalPValue_brownianScoreFamily_eq_ite {m : ℕ} {𝒳 : Type*}
    (z : Fin (m + 2) → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    stochasticConformalPValue brownianScoreFamily z ω =
      if brownianUnitCombo (z (Fin.last (m + 1))).2 ω ≤
          brownianUnitCombo (z (Fin.last m).castSucc).2 ω
      then 1 else 1 / ((m : ℝ) + 2) := by
  classical
  rw [stochasticConformalPValue_apply, conformalRankPValue_apply]
  have hflt : (Finset.univ.filter fun k : Fin (m + 1) ↦
      jointScoreAlg brownianScoreFamily z ω k.castSucc ≤
        jointScoreAlg brownianScoreFamily z ω (Fin.last (m + 1))) =
      if brownianUnitCombo (z (Fin.last (m + 1))).2 ω ≤
          brownianUnitCombo (z (Fin.last m).castSucc).2 ω
      then Finset.univ else ∅ := by
    by_cases hle : brownianUnitCombo (z (Fin.last (m + 1))).2 ω ≤
        brownianUnitCombo (z (Fin.last m).castSucc).2 ω
    · rw [ite_eq_left hle]; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        jointScoreAlg_brownianScoreFamily_castSucc, jointScoreAlg_brownianScoreFamily_last]
      exact hle
    · rw [ite_eq_right hle]; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        jointScoreAlg_brownianScoreFamily_castSucc, jointScoreAlg_brownianScoreFamily_last]
      exact hle
  rw [hflt, show (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 by push_cast; ring]
  split_ifs
  · rw [Finset.card_univ, Fintype.card_fin]; push_cast
    rw [show (1 + ((m : ℝ) + 1)) = (m : ℝ) + 2 by ring, div_self (by positivity)]
  · simp
/-- Indicator formula at $m = 1$ ($N = 2$) for the conformal $p$-value of `brownianScoreFamily`. -/
theorem stochasticConformalPValue_brownianScoreFamily_one_eq {𝒳 : Type*}
    (z : Fin 3 → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    stochasticConformalPValue (brownianScoreFamily (m := 1)) z ω = 1 / 3 + (2 / 3) *
      ({ω' : unitInterval × unitInterval |
        brownianUnitCombo (z 2).2 ω' ≤ brownianUnitCombo (z 1).2 ω'}.indicator
        (fun _ ↦ (1 : ℝ)) ω) := by
  rw [stochasticConformalPValue_brownianScoreFamily_eq_ite,
    show (Fin.last (1 + 1) : Fin 3) = 2 from rfl,
    show ((Fin.last 1).castSucc : Fin 3) = 1 from rfl]; push_cast
  by_cases h : brownianUnitCombo (z 2).2 ω ≤ brownianUnitCombo (z 1).2 ω
  · simp only [h, ↓reduceIte, mem_ofPred_eq, indicator_of_mem]; norm_num
  · simp only [h, ↓reduceIte, mem_ofPred_eq, not_false_eq_true, indicator_of_notMem]; norm_num

private lemma ofReal_one_half_eq : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma map_two_point_of_measure_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE_meas : MeasurableSet E) (hE_real : μ.real E = 1 / 2)
    (a b : ℝ) :
    let f : Ω → ℝ := fun ω ↦ by classical exact if ω ∈ E then b else a
    Measure.map f μ = (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b := by
  intro f; have hf_meas : Measurable f := by
    classical exact Measurable.ite hE_meas measurable_const measurable_const
  have hE : μ E = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← measureReal_def, hE_real,
      ofReal_one_half_eq]
  have hEc : μ Eᶜ = 1 / 2 := by rw [prob_compl_eq_one_sub hE_meas, hE]; norm_num
  ext B hB; rw [Measure.map_apply hf_meas hB, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' a hB, Measure.dirac_apply' b hB, smul_eq_mul, smul_eq_mul]
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
  · rw [show f ⁻¹' B = Set.univ by ext ω; dsimp [f]; by_cases hω : ω ∈ E <;> simp [hω, ha, hb],
      measure_univ, indicator_of_mem ha, indicator_of_mem hb]; simp [ENNReal.inv_two_add_inv_two]
  · rw [show f ⁻¹' B = Eᶜ by ext ω; dsimp [f]; by_cases hω : ω ∈ E <;> simp [hω, ha, hb],
      hEc, indicator_of_mem ha, indicator_of_notMem hb]; simp
  · rw [show f ⁻¹' B = E by ext ω; dsimp [f]; by_cases hω : ω ∈ E <;> simp [hω, ha, hb],
      hE, indicator_of_notMem ha, indicator_of_mem hb]; simp
  · rw [show f ⁻¹' B = ∅ by ext ω; dsimp [f]; by_cases hω : ω ∈ E <;> simp [hω, ha, hb],
      measure_empty, indicator_of_notMem ha, indicator_of_notMem hb]; simp

/-- Conditional conformal $p$-value law given fixed $z$ whenever the penultimate and last response
coordinates are distinct: $\frac{1}{2}\delta_{1/(m+2)} + \frac{1}{2}\delta_1$. -/
theorem map_stochasticConformalPValue_brownianScoreFamily {m : ℕ} {𝒳 : Type*}
    {z : Fin (m + 2) → 𝒳 × unitInterval}
    (hne : (z (Fin.last m).castSucc).2 ≠ (z (Fin.last (m + 1))).2) :
    Measure.map (stochasticConformalPValue brownianScoreFamily z) volume =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / ((m : ℝ) + 2)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  let E : Set (unitInterval × unitInterval) :=
    {ω | brownianUnitCombo (z (Fin.last (m + 1))).2 ω ≤
      brownianUnitCombo (z (Fin.last m).castSucc).2 ω}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_brownianUnitCombo _) (measurable_brownianUnitCombo _)
  have hfn : stochasticConformalPValue brownianScoreFamily z =
      fun ω ↦ by classical exact if ω ∈ E then (1 : ℝ) else 1 / ((m : ℝ) + 2) := by
    ext ω; rw [stochasticConformalPValue_brownianScoreFamily_eq_ite]; classical
    by_cases hω : brownianUnitCombo (z (Fin.last (m + 1))).2 ω ≤
        brownianUnitCombo (z (Fin.last m).castSucc).2 ω
    · have hmem : ω ∈ E := hω; rw [ite_eq_left hω, ite_eq_left hmem]
    · have hnot : ω ∉ E := hω; rw [ite_eq_right hω, ite_eq_right hnot]
  rw [hfn]
  exact map_two_point_of_measure_half hE_meas (volume_real_brownianUnitCombo_le_eq_half hne)
    (1 / ((m : ℝ) + 2)) 1

/-- At $m = 1$ ($N = 2$), whenever $(z_2)_2 \ne (z_3)_2$, the conformal $p$-value conditioned on
$z$ has exact law $\frac{1}{2}\delta_{1/3} + \frac{1}{2}\delta_1$. -/
theorem map_stochasticConformalPValue_brownianScoreFamily_one {𝒳 : Type*}
    {z : Fin 3 → 𝒳 × unitInterval} (hne : (z 1).2 ≠ (z 2).2) :
    Measure.map (stochasticConformalPValue (brownianScoreFamily (m := 1)) z) volume =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 3 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  have h := map_stochasticConformalPValue_brownianScoreFamily (m := 1) hne
  norm_num at h ⊢; exact h

/-- Conditional sublevel probability at threshold $1 / (m + 2)$ given fixed $z$ with distinct last
two response coordinates. -/
theorem volume_real_stochasticConformalPValue_brownianScoreFamily_le {m : ℕ} {𝒳 : Type*}
    {z : Fin (m + 2) → 𝒳 × unitInterval}
    (hne : (z (Fin.last m).castSucc).2 ≠ (z (Fin.last (m + 1))).2) :
    (volume : Measure (unitInterval × unitInterval)).real
      {ω | stochasticConformalPValue brownianScoreFamily z ω ≤ 1 / ((m : ℝ) + 2)} = 1 / 2 := by
  have hmeas := measurable_stochasticConformalPValue_right
    (T := brownianScoreFamily (m := m) (𝒳 := 𝒳))
    (fun i u ↦ measurable_brownianScoreFamily_right i u) z
  have hmap := congr_arg (fun μ : Measure ℝ ↦ μ (Set.Iic (1 / ((m : ℝ) + 2))))
    (map_stochasticConformalPValue_brownianScoreFamily hne)
  rw [Measure.map_apply hmeas measurableSet_Iic] at hmap
  have h1_not : (1 : ℝ) ∉ Set.Iic (1 / ((m : ℝ) + 2)) := by
    simp only [mem_Iic, not_le]
    exact (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mpr (by linarith)
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (le_rfl : _ ∈ Set.Iic _),
    indicator_of_notMem h1_not] at hmap
  simp only [Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hmap
  have hpre : stochasticConformalPValue brownianScoreFamily z ⁻¹' Set.Iic (1 / ((m : ℝ) + 2)) =
      {ω | stochasticConformalPValue brownianScoreFamily z ω ≤ 1 / ((m : ℝ) + 2)} := rfl
  rw [measureReal_def, ← hpre, hmap]; norm_num

private lemma isExchangeable_id_pi_const (n : ℕ) {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] :
    IsExchangeable (id : (Fin n → α) → Fin n → α) (Measure.pi fun _ : Fin n ↦ ν) := fun σ ↦ by
  have h_mp := (measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) σ).symm
  rw [show (fun (z : Fin n → α) j ↦ id z (σ j)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) σ).symm from
    funext fun z ↦ funext fun j ↦ (Equiv.piCongrLeft_symm_apply (fun _ : Fin n ↦ α) σ z j).symm,
    Measure.map_id]
  exact h_mp.map_eq

private lemma volume_unitInterval_diag_eq_zero :
    ℙ₂ {p : unitInterval × unitInterval | p.1 = p.2} = 0 := by
  have hdiag : MeasurableSet {p : unitInterval × unitInterval | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.volume_eq_prod, Measure.prod_apply hdiag]
  have hslice (u : unitInterval) : ℙ₁ (Prod.mk u ⁻¹' {p | p.1 = p.2}) = 0 := by
    rw [show Prod.mk u ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} = {u} by
      ext v; simp [eq_comm], measure_singleton]
  simp_rw [hslice]; simp

private lemma ae_snd_ne_pi_prod_unitInterval {m : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X] :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 2) ↦ μ_X.prod ℙ₁),
      (z (Fin.last m).castSucc).2 ≠ (z (Fin.last (m + 1))).2 := by
  let μ_Z := Measure.pi fun _ : Fin (m + 2) ↦ μ_X.prod ℙ₁
  let i₁ : Fin (m + 2) := (Fin.last m).castSucc; let i₂ : Fin (m + 2) := Fin.last (m + 1)
  have hY₁_mp : MeasurePreserving (fun z : Fin (m + 2) → 𝒳 × unitInterval ↦ (z i₁).2) μ_Z ℙ₁ :=
    measurePreserving_snd.comp (measurePreserving_eval _ i₁)
  have hY₂_mp : MeasurePreserving (fun z : Fin (m + 2) → 𝒳 × unitInterval ↦ (z i₂).2) μ_Z ℙ₁ :=
    measurePreserving_snd.comp (measurePreserving_eval _ i₂)
  have hpi : iIndepFun (fun i (z : Fin (m + 2) → 𝒳 × unitInterval) ↦ (z i).2) μ_Z :=
    iIndepFun_pi (μ := fun _ : Fin (m + 2) ↦ μ_X.prod ℙ₁)
      (X := fun _ (p : 𝒳 × unitInterval) ↦ p.2) fun _ ↦ measurable_snd.aemeasurable
  have hpair : HasLaw (fun z : Fin (m + 2) → 𝒳 × unitInterval ↦ ((z i₁).2, (z i₂).2)) ℙ₂ μ_Z := by
    rw [Measure.volume_eq_prod]
    exact (hpi.indepFun (Fin.castSucc_ne_last (Fin.last m))).hasLaw_prod hY₁_mp.hasLaw hY₂_mp.hasLaw
  rw [ae_iff]
  exact (congr_arg _ (show {z : Fin (m + 2) → 𝒳 × unitInterval | ¬ (z i₁).2 ≠ (z i₂).2} =
      (fun z ↦ ((z i₁).2, (z i₂).2)) ⁻¹' {p : unitInterval × unitInterval | p.1 = p.2} by
    ext; simp)).trans ((hpair.measure_eq
      (measurableSet_eq_fun measurable_fst measurable_snd)).trans volume_unitInterval_diag_eq_zero)

private lemma measureReal_brownianScoreFamily_le_eq_half_of_pi_prod {m : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X] :
    let μ_Z := Measure.pi fun _ : Fin (m + 2) ↦ μ_X.prod ℙ₁
    (μ_Z.prod ℙ₂).real
      {p | stochasticConformalPValue (brownianScoreFamily (m := m) (𝒳 := 𝒳)) p.1 p.2 ≤
        1 / ((m : ℝ) + 2)} = 1 / 2 := by
  intro μ_Z
  let S : Set ((Fin (m + 2) → 𝒳 × unitInterval) × (unitInterval × unitInterval)) :=
    {p | stochasticConformalPValue (brownianScoreFamily (m := m) (𝒳 := 𝒳)) p.1 p.2 ≤
      1 / ((m : ℝ) + 2)}
  have hS_meas : MeasurableSet S := measurableSet_Iic.preimage
    (measurable_uncurry_stochasticConformalPValue
      (T := brownianScoreFamily (m := m) (𝒳 := 𝒳)) measurable_uncurry_brownianScoreFamily)
  have h_enn : (μ_Z.prod ℙ₂) S = 1 / 2 := by
    rw [Measure.prod_apply hS_meas]
    have hae : (fun z ↦ ℙ₂ (Prod.mk z ⁻¹' S)) =ᵐ[μ_Z] fun _ ↦ (1 / 2 : ℝ≥0∞) := by
      filter_upwards [ae_snd_ne_pi_prod_unitInterval (m := m) μ_X] with z hz
      have hpre : Prod.mk z ⁻¹' S =
          {ω | stochasticConformalPValue brownianScoreFamily z ω ≤ 1 / ((m : ℝ) + 2)} := rfl
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        volume_real_stochasticConformalPValue_brownianScoreFamily_le hz, ofReal_one_half_eq]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, h_enn]; norm_num

/-- Exchangeability of the i.i.d. uniform data law $\mathrm{Unif}([0, 1]^2)^3$. -/
theorem isExchangeable_id_pi_unitSquare :
    IsExchangeable id
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (unitInterval × unitInterval))) :=
  isExchangeable_id_pi_const 3 ℙ₂
/-- Under i.i.d. $\mathrm{Unif}([0, 1]^2)^3$ data, $(Z_2)_2 \ne (Z_3)_2$ holds almost surely. -/
theorem ae_snd_ne_pi_unitSquare :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure (unitInterval × unitInterval))),
      (z 1).2 ≠ (z 2).2 := by
  have h := ae_snd_ne_pi_prod_unitInterval (m := 1) ℙ₁; rwa [← Measure.volume_eq_prod] at h
/-- Unconditional sublevel probability $1 / 2$ at threshold $1 / 3$ under i.i.d.
$\mathrm{Unif}([0, 1]^2)^3$ data and independent algorithmic randomness on $[0, 1]^2$. -/
theorem measureReal_brownianScoreFamily_le_one_third :
    (((Measure.pi fun _ : Fin 3 ↦ (volume : Measure (unitInterval × unitInterval))).prod
      volume).real
      {p | stochasticConformalPValue (brownianScoreFamily (m := 1) (𝒳 := unitInterval)) p.1 p.2 ≤
        1 / 3}) = 1 / 2 := by
  have h := measureReal_brownianScoreFamily_le_eq_half_of_pi_prod (m := 1) ℙ₁
  rw [← Measure.volume_eq_prod] at h; norm_num at h ⊢; exact h
/-- Failure of $p$-value validity for `brownianScoreFamily (m := 1)` under i.i.d.
$\mathrm{Unif}([0, 1]^2)^3$ data: $\mathbb{P}(P \le 1 / 3) = 1 / 2 > 1 / 3$. -/
theorem not_isValidPValue_brownianScoreFamily_unitSquare :
    ¬ IsValidPValue
      (fun p : (Fin 3 → unitInterval × unitInterval) × (unitInterval × unitInterval) ↦
        stochasticConformalPValue (brownianScoreFamily (m := 1) (𝒳 := unitInterval)) p.1 p.2)
      ((Measure.pi fun _ : Fin 3 ↦ (volume : Measure (unitInterval × unitInterval))).prod
        volume) := by
  rw [isValidPValue_iff]; intro hvalid
  have h13 := hvalid (1 / 3) (by norm_num)
  rw [measureReal_brownianScoreFamily_le_one_third] at h13; norm_num at h13
/-- `brownianScoreFamily (m := 1) (𝒳 := unitInterval)` is not conformally valid under `volume`. -/
theorem not_isConformalValid_brownianScoreFamily_unitSquare :
    ¬ IsConformalValid (brownianScoreFamily (m := 1) (𝒳 := unitInterval)) volume := by
  rw [isConformalValid_iff]; intro hvalid
  exact not_isValidPValue_brownianScoreFamily_unitSquare
    (hvalid _ inferInstance isExchangeable_id_pi_unitSquare)
/-- For every $m \ge 1$ ($N = m + 1 \ge 2$) and nonempty measurable $\mathcal{X}$,
`brownianScoreFamily` is not conformally valid (`¬ IsConformalValid`) under `volume`. -/
theorem not_isConformalValid_brownianScoreFamily {m : ℕ} (hm : 1 ≤ m) {𝒳 : Type*}
    [MeasurableSpace 𝒳] [Nonempty 𝒳] :
    ¬ IsConformalValid (brownianScoreFamily (m := m) (𝒳 := 𝒳)) volume := by
  rw [isConformalValid_iff]; intro hvalid; let x₀ : 𝒳 := Classical.arbitrary 𝒳
  let μ_Z := Measure.pi fun _ : Fin (m + 2) ↦ (Measure.dirac x₀).prod ℙ₁
  have hle := (isValidPValue_iff.mp (hvalid μ_Z inferInstance
    (isExchangeable_id_pi_const (m + 2) ((Measure.dirac x₀).prod ℙ₁))))
    (1 / ((m : ℝ) + 2)) (by positivity)
  rw [measureReal_brownianScoreFamily_le_eq_half_of_pi_prod (m := m) (Measure.dirac x₀)] at hle
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt : 1 / ((m : ℝ) + 2) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- Coordinate-dependent two-seed stochastic score family on $N = 2$ ($\mathrm{Fin}\,3$):
$T_1(z; \omega) = T_2(z; \omega) = \omega_1$ and $T_3(z; \omega) = \omega_2$. -/
def twoSeedScoreFamily {𝒵 : Type*} :
    StochasticScoreFamily 2 𝒵 (unitInterval × unitInterval) ℝ :=
  fun i _ ω ↦ if i = 2 then (ω.2 : ℝ) else (ω.1 : ℝ)
/-- Definitional unfolding of `twoSeedScoreFamily`. -/
lemma twoSeedScoreFamily_def {𝒵 : Type*} :
    twoSeedScoreFamily (𝒵 := 𝒵) = fun i _ ω ↦ if i = 2 then (ω.2 : ℝ) else (ω.1 : ℝ) := by rfl
/-- Pointwise evaluation of `twoSeedScoreFamily`. -/
@[simp, grind =]
lemma twoSeedScoreFamily_apply {𝒵 : Type*} (i : Fin 3) (z : Fin 3 → 𝒵)
    (ω : unitInterval × unitInterval) :
    twoSeedScoreFamily i z ω = if i = 2 then (ω.2 : ℝ) else (ω.1 : ℝ) := by rfl
/-- Joint measurability of `twoSeedScoreFamily i`. -/
theorem measurable_uncurry_twoSeedScoreFamily {𝒵 : Type*} [MeasurableSpace 𝒵] (i : Fin 3) :
    Measurable (Function.uncurry (twoSeedScoreFamily (𝒵 := 𝒵) i)) := by
  by_cases hi : i = 2
  · subst hi; rw [show Function.uncurry (twoSeedScoreFamily (𝒵 := 𝒵) 2) =
      fun p : (Fin 3 → 𝒵) × (unitInterval × unitInterval) ↦ (p.2.2 : ℝ) by ext ⟨_, _⟩; simp]
    fun_prop
  · rw [show Function.uncurry (twoSeedScoreFamily (𝒵 := 𝒵) i) =
      fun p : (Fin 3 → 𝒵) × (unitInterval × unitInterval) ↦ (p.2.1 : ℝ) by ext ⟨_, _⟩; simp [hi]]
    fun_prop

/-- `twoSeedScoreFamily` satisfies `IsPermInvariantInDist` under `volume` on $[0, 1]^2$. -/
theorem isPermInvariantInDist_twoSeedScoreFamily {𝒵 : Type*} :
    IsPermInvariantInDist (twoSeedScoreFamily (𝒵 := 𝒵)) volume := by
  rw [isPermInvariantInDist_iff]; intro i j z σ
  have hswap : Measure.map (fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) ℙ₂ =
      Measure.map (fun ω : unitInterval × unitInterval ↦ (ω.2 : ℝ)) ℙ₂ := by
    have h₁ : (fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) = Subtype.val ∘ Prod.fst := rfl
    have h₂ : (fun ω : unitInterval × unitInterval ↦ (ω.2 : ℝ)) = Subtype.val ∘ Prod.snd := rfl
    rw [Measure.volume_eq_prod, h₁, h₂, ← Measure.map_map measurable_subtype_coe measurable_fst,
      ← Measure.map_map measurable_subtype_coe measurable_snd,
      measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  have hlaw (k : Fin 3) (u : Fin 3 → 𝒵) :
      Measure.map (twoSeedScoreFamily k u) ℙ₂ =
        Measure.map (fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) ℙ₂ := by
    by_cases hk : k = 2
    · subst hk; rw [show twoSeedScoreFamily 2 u = fun ω ↦ (ω.2 : ℝ) by ext; simp]; exact hswap.symm
    · rw [show twoSeedScoreFamily k u = fun ω ↦ (ω.1 : ℝ) by ext; simp [hk]]
  rw [hlaw i z, hlaw j (permuteFirstN σ z)]

private lemma volume_real_unitSquare_snd_lt_fst :
    Measure.real ℙ₂ {ω : unitInterval × unitInterval | ω.2 < ω.1} = 1 / 2 := by
  let L : Set (unitInterval × unitInterval) := {ω | ω.1 < ω.2}
  let R : Set (unitInterval × unitInterval) := {ω | ω.2 < ω.1}
  have hswap : MeasurePreserving Prod.swap ℙ₂ ℙ₂ := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hsymm_enn : ℙ₂ L = ℙ₂ R :=
    hswap.measure_preimage (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet
  have hle_eq : ℙ₂ {ω : unitInterval × unitInterval | ω.1 ≤ ω.2} = ℙ₂ L := by
    rw [show {ω : unitInterval × unitInterval | ω.1 ≤ ω.2} = {ω | ω.1 = ω.2} ∪ L by
        ext ω; exact le_iff_eq_or_lt (a := ω.1) (b := ω.2),
      measure_union (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ ne_of_lt h₂ h₁)
        (measurableSet_lt measurable_fst measurable_snd),
      volume_unitInterval_diag_eq_zero, zero_add]
  have hcompl :
      Measure.real ℙ₂ R + Measure.real ℙ₂ {ω : unitInterval × unitInterval | ω.1 ≤ ω.2} = 1 := by
    rw [← show ({ω : unitInterval × unitInterval | ω.1 ≤ ω.2})ᶜ = R by ext; simp [R, not_le],
      measureReal_def, measureReal_def,
      prob_compl_eq_one_sub (measurableSet_le measurable_fst measurable_snd),
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, sub_add_cancel]
  have h₁ := congr_arg ENNReal.toReal hsymm_enn; have h₂ := congr_arg ENNReal.toReal hle_eq
  simp only [← measureReal_def] at h₁ h₂; linarith

/-- For any nonempty measurable $\mathcal{Z}$, `twoSeedScoreFamily` is not conformally valid. -/
theorem not_isConformalValid_twoSeedScoreFamily {𝒵 : Type*} [MeasurableSpace 𝒵] [Nonempty 𝒵] :
    ¬ IsConformalValid (twoSeedScoreFamily (𝒵 := 𝒵)) volume := by
  rw [isConformalValid_iff]; intro hvalid; let z₀ : Fin 3 → 𝒵 := fun _ ↦ Classical.arbitrary 𝒵
  let μ_Z : Measure (Fin 3 → 𝒵) := Measure.dirac z₀
  have hexch : IsExchangeable id μ_Z := fun π ↦ by
    change Measure.map (fun (z : Fin 3 → 𝒵) j ↦ id z (π j)) (Measure.dirac z₀) =
      Measure.map id (Measure.dirac z₀)
    rw [Measure.map_dirac' (ProbabilityTheory.measurable_comp_perm measurable_id π),
      Measure.map_id]; rfl
  have hpval_ite (z : Fin 3 → 𝒵) (ω : unitInterval × unitInterval) :
      stochasticConformalPValue twoSeedScoreFamily z ω = if ω.1 ≤ ω.2 then 1 else 1 / 3 := by
    classical
    rw [stochasticConformalPValue_apply, conformalRankPValue_apply]
    have hflt : (Finset.univ.filter fun k : Fin 2 ↦
        jointScoreAlg twoSeedScoreFamily z ω k.castSucc ≤
          jointScoreAlg twoSeedScoreFamily z ω (Fin.last 2)) =
        if ω.1 ≤ ω.2 then Finset.univ else ∅ := by
      by_cases hle : ω.1 ≤ ω.2
      · rw [ite_eq_left hle]; ext k
        fin_cases k <;> simp [jointScoreAlg_apply, Subtype.coe_le_coe.mpr hle]
      · rw [ite_eq_right hle]; ext k
        fin_cases k <;> simp [jointScoreAlg_apply, Subtype.coe_le_coe.not.mpr hle]
    rw [hflt]; split_ifs <;> norm_num
  let S : Set ((Fin 3 → 𝒵) × (unitInterval × unitInterval)) :=
    {p | stochasticConformalPValue (twoSeedScoreFamily (𝒵 := 𝒵)) p.1 p.2 ≤ 1 / 3}
  have hS_meas : MeasurableSet S := measurableSet_Iic.preimage
    (measurable_uncurry_stochasticConformalPValue measurable_uncurry_twoSeedScoreFamily)
  have hslice_eq : Prod.mk z₀ ⁻¹' S = {ω : unitInterval × unitInterval | ω.2 < ω.1} := by
    ext ω; change stochasticConformalPValue twoSeedScoreFamily z₀ ω ≤ 1 / 3 ↔ ω.2 < ω.1
    rw [hpval_ite]; by_cases hle : ω.1 ≤ ω.2
    · simp only [hle, ↓reduceIte, not_lt.mpr hle, iff_false]; norm_num
    · simp only [hle, ↓reduceIte, le_rfl, not_le.mp hle]
  have hprod_real : (μ_Z.prod ℙ₂).real S = 1 / 2 := by
    rw [measureReal_def, Measure.prod_apply hS_meas,
      lintegral_dirac' z₀ (measurable_measure_prodMk_left hS_meas), hslice_eq, ← measureReal_def,
      volume_real_unitSquare_snd_lt_fst]
  have h13 := (isValidPValue_iff.mp (hvalid μ_Z inferInstance hexch)) (1 / 3) (by norm_num)
  rw [hprod_real] at h13; norm_num at h13

/-! ### 3. Strict Separations `CI&D ⊊ D` and `DT ⊊ AS ∩ I&D` -/

/-- Strict separation `CI&D ⊊ D`: for every $m \ge 1$ and nonempty measurable $\mathcal{X}$,
`brownianScoreFamily` lies in `D \ CI&D`. -/
theorem not_isCondIndepPermInvariantInDist_brownianScoreFamily {m : ℕ} (hm : 1 ≤ m) {𝒳 : Type*}
    [MeasurableSpace 𝒳] [Nonempty 𝒳] :
    ¬ IsCondIndepPermInvariantInDist (brownianScoreFamily (m := m) (𝒳 := 𝒳)) volume :=
  fun hCID ↦ not_isConformalValid_brownianScoreFamily hm
    (hCID.isConformalValid measurable_uncurry_brownianScoreFamily)

/-- Strict separation `CI&D ⊊ D` for `twoSeedScoreFamily` on any nonempty measurable $\mathcal{Z}$.
-/
theorem not_isCondIndepPermInvariantInDist_twoSeedScoreFamily {𝒵 : Type*} [MeasurableSpace 𝒵]
    [Nonempty 𝒵] :
    ¬ IsCondIndepPermInvariantInDist (twoSeedScoreFamily (𝒵 := 𝒵)) volume :=
  fun hCID ↦ not_isConformalValid_twoSeedScoreFamily
    (hCID.isConformalValid measurable_uncurry_twoSeedScoreFamily)

/-- Piecewise seed stochastic score family on $\mathcal{Z} = \mathrm{Bool} \times \mathcal{Y}$ and
$\Omega = [0, 1]^2$: returns $\omega_1$ if all $N$ training flags are `false` and the test flag is
`true`, $\omega_2$ if all $N$ training flags are `true` and the test flag is `false`, and $0$
otherwise. -/
def piecewiseSeedScoreFamily (N : ℕ) (𝒴 : Type*) :
    StochasticScoreFamily N (Bool × 𝒴) (unitInterval × unitInterval) ℝ :=
  fun _ z ω ↦
    if (∀ k : Fin N, (z k.castSucc).1 = false) ∧ (z (Fin.last N)).1 = true then (ω.1 : ℝ)
    else if (∀ k : Fin N, (z k.castSucc).1 = true) ∧ (z (Fin.last N)).1 = false then (ω.2 : ℝ)
    else 0
/-- Definitional unfolding of `piecewiseSeedScoreFamily`. -/
lemma piecewiseSeedScoreFamily_def (N : ℕ) (𝒴 : Type*) :
    piecewiseSeedScoreFamily N 𝒴 = fun _ z ω ↦
      if (∀ k : Fin N, (z k.castSucc).1 = false) ∧ (z (Fin.last N)).1 = true then (ω.1 : ℝ)
      else if (∀ k : Fin N, (z k.castSucc).1 = true) ∧ (z (Fin.last N)).1 = false then (ω.2 : ℝ)
      else 0 := by rfl
/-- Pointwise evaluation of `piecewiseSeedScoreFamily`. -/
@[simp, grind =]
lemma piecewiseSeedScoreFamily_apply (N : ℕ) (𝒴 : Type*) (i : Fin (N + 1))
    (z : Fin (N + 1) → Bool × 𝒴) (ω : unitInterval × unitInterval) :
    piecewiseSeedScoreFamily N 𝒴 i z ω =
      if (∀ k : Fin N, (z k.castSucc).1 = false) ∧ (z (Fin.last N)).1 = true then (ω.1 : ℝ)
      else if (∀ k : Fin N, (z k.castSucc).1 = true) ∧ (z (Fin.last N)).1 = false then (ω.2 : ℝ)
      else 0 := by rfl

/-- Measurability of `ω ↦ piecewiseSeedScoreFamily N 𝒴 i z ω` for any fixed data tuple $z$. -/
theorem measurable_piecewiseSeedScoreFamily_right (N : ℕ) (𝒴 : Type*) (i : Fin (N + 1))
    (z : Fin (N + 1) → Bool × 𝒴) : Measurable (piecewiseSeedScoreFamily N 𝒴 i z) := by
  by_cases h₁ : (∀ k : Fin N, (z k.castSucc).1 = false) ∧ (z (Fin.last N)).1 = true
  · rw [show piecewiseSeedScoreFamily N 𝒴 i z = fun ω ↦ (ω.1 : ℝ) by ext; simp [h₁]]; fun_prop
  · by_cases h₂ : (∀ k : Fin N, (z k.castSucc).1 = true) ∧ (z (Fin.last N)).1 = false
    · rw [show piecewiseSeedScoreFamily N 𝒴 i z = fun ω ↦ (ω.2 : ℝ) by
        ext; rw [piecewiseSeedScoreFamily_apply, ite_eq_right h₁, ite_eq_left h₂]]; fun_prop
    · rw [show piecewiseSeedScoreFamily N 𝒴 i z = fun _ ↦ 0 by
        ext; rw [piecewiseSeedScoreFamily_apply, ite_eq_right h₁, ite_eq_right h₂]]; fun_prop

/-- Joint measurability of `piecewiseSeedScoreFamily N 𝒴 i` for measurable $\mathcal{Y}$. -/
theorem measurable_uncurry_piecewiseSeedScoreFamily (N : ℕ) (𝒴 : Type*) [MeasurableSpace 𝒴]
    (i : Fin (N + 1)) :
    Measurable (Function.uncurry (piecewiseSeedScoreFamily N 𝒴 i)) := by
  let flagMeas (m : Fin (N + 1)) (b : Bool) :
      MeasurableSet {p : (Fin (N + 1) → Bool × 𝒴) × (unitInterval × unitInterval) |
        (p.1 m).1 = b} :=
    (measurable_fst.comp ((measurable_pi_apply m).comp measurable_fst)) (measurableSet_singleton b)
  let E₁ : Set ((Fin (N + 1) → Bool × 𝒴) × (unitInterval × unitInterval)) :=
    (⋂ k : Fin N, {p | (p.1 k.castSucc).1 = false}) ∩ {p | (p.1 (Fin.last N)).1 = true}
  let E₂ : Set ((Fin (N + 1) → Bool × 𝒴) × (unitInterval × unitInterval)) :=
    (⋂ k : Fin N, {p | (p.1 k.castSucc).1 = true}) ∩ {p | (p.1 (Fin.last N)).1 = false}
  have hE₁ := (MeasurableSet.iInter fun k : Fin N ↦ flagMeas k.castSucc false).inter
    (flagMeas (Fin.last N) true)
  have hE₂ := (MeasurableSet.iInter fun k : Fin N ↦ flagMeas k.castSucc true).inter
    (flagMeas (Fin.last N) false)
  rw [show Function.uncurry (piecewiseSeedScoreFamily N 𝒴 i) =
      fun p ↦ by classical exact if p ∈ E₁ then (p.2.1 : ℝ)
        else if p ∈ E₂ then (p.2.2 : ℝ) else 0 by
    ext ⟨z, ω⟩; simp only [Function.uncurry_apply_pair, piecewiseSeedScoreFamily_apply, E₁, E₂,
      mem_inter_iff, mem_iInter, mem_ofPred_eq]]; classical
  exact Measurable.ite hE₁ (by fun_prop) (Measurable.ite hE₂ (by fun_prop) measurable_const)

/-- `piecewiseSeedScoreFamily` is almost surely (pointwise) permutation invariant for every $N$. -/
theorem isASPermInvariant_piecewiseSeedScoreFamily (N : ℕ) (𝒴 : Type*) :
    IsASPermInvariant (piecewiseSeedScoreFamily N 𝒴) volume := by
  rw [isASPermInvariant_iff]; intro i j z σ; refine Eventually.of_forall fun ω ↦ ?_
  have hforall (b : Bool) :
      (∀ k : Fin N, (permuteFirstN σ z k.castSucc).1 = b) ↔
        (∀ k : Fin N, (z k.castSucc).1 = b) := by
    simp only [permuteFirstN_castSucc]
    exact ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩
  simp only [piecewiseSeedScoreFamily_apply, permuteFirstN_last, hforall]

private lemma exists_ne_pair_fin {N : ℕ} (hN : 2 ≤ N) (i j : Fin (N + 1)) :
    ∃ m : Fin (N + 1), m ≠ i ∧ m ≠ j := by
  by_cases h0 : i.1 ≠ 0 ∧ j.1 ≠ 0
  · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congr_arg Fin.val h).symm,
      fun h ↦ h0.2 (congr_arg Fin.val h).symm⟩
  · by_cases h1 : i.1 ≠ 1 ∧ j.1 ≠ 1
    · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congr_arg Fin.val h).symm,
        fun h ↦ h1.2 (congr_arg Fin.val h).symm⟩
    · simp only [not_and_or, not_ne_iff] at h0 h1; refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h
      · have hv : 2 = i.1 := congr_arg Fin.val h; omega
      · have hv : 2 = j.1 := congr_arg Fin.val h; omega

/-- For $N \ge 2$ and any $z \in (\mathrm{Bool} \times \mathcal{Y})^{N+1}$, at most one coordinate
$i$ has a non-zero leave-one-out score `piecewiseSeedScoreFamily N 𝒴 i (leaveOneOutVec z i)`. -/
theorem exists_forall_ne_piecewiseSeedScoreFamily_leaveOneOutVec_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {𝒴 : Type*} (z : Fin (N + 1) → Bool × 𝒴) :
    ∃ i₀ : Fin (N + 1), ∀ i : Fin (N + 1), i ≠ i₀ → ∀ ω : unitInterval × unitInterval,
      piecewiseSeedScoreFamily N 𝒴 i (leaveOneOutVec z i) ω = 0 := by
  have hall {i : Fin (N + 1)} {b : Bool} (hk : ∀ k : Fin N, (z (i.succAbove k)).1 = b)
      {m : Fin (N + 1)} (hm : m ≠ i) : (z m).1 = b := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hm; exact hk k
  by_cases hex : ∃ i₀ : Fin (N + 1), ∃ ω : unitInterval × unitInterval,
      piecewiseSeedScoreFamily N 𝒴 i₀ (leaveOneOutVec z i₀) ω ≠ 0
  · obtain ⟨i₀, ω₀, hω₀⟩ := hex; refine ⟨i₀, fun i hi ω ↦ ?_⟩
    simp only [piecewiseSeedScoreFamily_apply, leaveOneOutVec_castSucc,
      leaveOneOutVec_last] at hω₀ ⊢
    obtain ⟨m, hmi, hmi₀⟩ := exists_ne_pair_fin hN i i₀
    obtain ⟨km, hkm⟩ := Fin.exists_succAbove_eq hmi
    by_cases hA₀ : (∀ k : Fin N, (z (i₀.succAbove k)).1 = false) ∧ (z i₀).1 = true
    · have hnotA : ¬ ((∀ k : Fin N, (z (i.succAbove k)).1 = false) ∧ (z i).1 = true) :=
        fun h ↦ Bool.false_ne_true ((hall hA₀.1 hi).symm.trans h.2)
      have hnotB : ¬ ((∀ k : Fin N, (z (i.succAbove k)).1 = true) ∧ (z i).1 = false) :=
        fun h ↦ Bool.false_ne_true ((hall hA₀.1 hmi₀).symm.trans (hkm ▸ h.1 km))
      simp [hnotA, hnotB]
    · have hB₀ : (∀ k : Fin N, (z (i₀.succAbove k)).1 = true) ∧ (z i₀).1 = false := by
        by_contra hnotB₀; simp [hA₀, hnotB₀] at hω₀
      have hnotA : ¬ ((∀ k : Fin N, (z (i.succAbove k)).1 = false) ∧ (z i).1 = true) :=
        fun h ↦ Bool.false_ne_true ((hkm ▸ h.1 km).symm.trans (hall hB₀.1 hmi₀))
      have hnotB : ¬ ((∀ k : Fin N, (z (i.succAbove k)).1 = true) ∧ (z i).1 = false) :=
        fun h ↦ Bool.false_ne_true (h.2.symm.trans (hall hB₀.1 hi))
      simp [hnotA, hnotB]
  · push Not at hex; exact ⟨0, fun i _ ω ↦ hex i ω⟩

private lemma iIndepFun_of_forall_ne_const {ι Ω 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → 𝒮}
    (i₀ : ι) (c : ι → 𝒮) (hc : ∀ i, i ≠ i₀ → ∀ ω, X i ω = c i) :
    ProbabilityTheory.iIndepFun X μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  by_cases h_miss : ∃ i ∈ S, i ≠ i₀ ∧ c i ∉ sets i
  · obtain ⟨i, hiS, hine, hci⟩ := h_miss
    rw [show (⋂ j ∈ S, X j ⁻¹' sets j) = ∅ by
        ext ω; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i, hiS, by simpa [hc i hine ω] using hci⟩, measure_empty]
    symm; refine Finset.prod_eq_zero hiS ?_
    rw [show X i ⁻¹' sets i = ∅ by ext ω; simp [hc i hine ω, hci], measure_empty]
  · push Not at h_miss
    have hpre_univ {i : ι} (hiS : i ∈ S) (hine : i ≠ i₀) : X i ⁻¹' sets i = Set.univ := by
      ext ω; simp [hc i hine ω, h_miss i hiS hine]
    by_cases hi₀ : i₀ ∈ S
    · rw [show (⋂ j ∈ S, X j ⁻¹' sets j) = X i₀ ⁻¹' sets i₀ by
        ext ω; simp only [mem_iInter, mem_preimage]; refine ⟨fun h ↦ h i₀ hi₀, fun h j hjS ↦ ?_⟩
        by_cases hj : j = i₀
        · exact hj ▸ h
        · rw [hc j hj ω]; exact h_miss j hjS hj]
      symm; refine Finset.prod_eq_single i₀ (fun j hjS hjne ↦ ?_) (fun h ↦ absurd hi₀ h)
      rw [hpre_univ hjS hjne, measure_univ]
    · rw [show (⋂ j ∈ S, X j ⁻¹' sets j) = Set.univ by
        ext ω; simp only [mem_iInter, mem_preimage, mem_univ, iff_true]
        intro j hjS; rw [hc j (fun h ↦ hi₀ (h ▸ hjS)) ω]
        exact h_miss j hjS (fun h ↦ hi₀ (h ▸ hjS)), measure_univ]
      symm; refine Finset.prod_eq_one fun j hjS ↦ ?_
      rw [hpre_univ hjS (fun h ↦ hi₀ (h ▸ hjS)), measure_univ]

/-- For $N \ge 2$, `piecewiseSeedScoreFamily N 𝒴` satisfies `IsIndepPermInvariantInDist`. -/
theorem isIndepPermInvariantInDist_piecewiseSeedScoreFamily {N : ℕ} (hN : 2 ≤ N) (𝒴 : Type*) :
    IsIndepPermInvariantInDist (piecewiseSeedScoreFamily N 𝒴) volume := by
  rw [isIndepPermInvariantInDist_iff]
  refine ⟨isPermInvariantInDist_iff.mpr fun i j z σ ↦
    Measure.map_congr (isASPermInvariant_piecewiseSeedScoreFamily N 𝒴 i j z σ), fun z ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_forall_ne_piecewiseSeedScoreFamily_leaveOneOutVec_eq_zero hN z
  exact iIndepFun_of_forall_ne_const i₀ (fun _ ↦ 0) hi₀

private lemma volume_unitInterval_Iio_pos {u : unitInterval} (hu : 0 < (u : ℝ)) :
    ℙ₁ (Set.Iio u) ≠ 0 := by rw [unitInterval.volume_Iio]; exact (ENNReal.ofReal_pos.mpr hu).ne'
private lemma volume_unitInterval_Ioi_pos {u : unitInterval} (hu : (u : ℝ) < 1) :
    ℙ₁ (Set.Ioi u) ≠ 0 := by
  rw [unitInterval.volume_Ioi]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)).ne'

private lemma not_ae_prod_fst_coe_eq :
    ¬ (∀ᵐ p ∂(Measure.prod ℙ₂ ℙ₂), (p.1.1 : ℝ) = (p.2.1 : ℝ)) := by
  intro hae; let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsub : (Set.Iio half ×ˢ (Set.univ : Set unitInterval)) ×ˢ
      (Set.Ioi half ×ˢ (Set.univ : Set unitInterval)) ⊆
      {p : (unitInterval × unitInterval) × (unitInterval × unitInterval) |
        (p.1.1 : ℝ) ≠ (p.2.1 : ℝ)} := by
    rintro ⟨ω₁, ω₂⟩ ⟨⟨h₁, -⟩, ⟨h₂, -⟩⟩
    exact ne_of_lt ((show (ω₁.1 : ℝ) < 1 / 2 from h₁).trans (show (1 / 2 : ℝ) < (ω₂.1 : ℝ) from h₂))
  have hzero := measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, mul_one] at hzero
  exact mul_ne_zero (volume_unitInterval_Iio_pos (by change (0 : ℝ) < 1 / 2; norm_num))
    (volume_unitInterval_Ioi_pos (by change (1 / 2 : ℝ) < 1; norm_num)) hzero

/-- Strictness witness `DT ⊊ AS ∩ I&D`: for any $N$ and nonempty $\mathcal{Y}$,
`piecewiseSeedScoreFamily N 𝒴` is not deterministically permutation invariant. -/
theorem not_isDetPermInvariant_piecewiseSeedScoreFamily (N : ℕ) {𝒴 : Type*} [Nonempty 𝒴] :
    ¬ IsDetPermInvariant (piecewiseSeedScoreFamily N 𝒴) volume := by
  rw [isDetPermInvariant_iff]; intro hDT; let y₀ : 𝒴 := Classical.arbitrary 𝒴
  let z : Fin (N + 1) → Bool × 𝒴 := Fin.snoc (fun _ ↦ (false, y₀)) (true, y₀)
  have hz_eval (ω : unitInterval × unitInterval) :
      piecewiseSeedScoreFamily N 𝒴 0 z ω = (ω.1 : ℝ) := by
    have hcond : (∀ k : Fin N, (z k.castSucc).1 = false) ∧ (z (Fin.last N)).1 = true :=
      ⟨fun k ↦ by simp [z], by simp [z]⟩
    simp [piecewiseSeedScoreFamily_apply, hcond]
  have hae := hDT 0 0 z 1; rw [permuteFirstN_one] at hae
  exact not_ae_prod_fst_coe_eq (hae.mono fun p hp ↦ by simpa only [hz_eval] using hp)

/-! ### 4. Per-Fold Uniform Noise, Shared-Initialization Regression, and Figure 1 Hierarchy -/

/-- Measure-preserving realization of a countable sequence of mutually independent standard uniform
variables in `ℕ → unitInterval` from `unitInterval`. -/
noncomputable def indepUniformSeq : unitInterval → ℕ → unitInterval :=
  (MeasureTheory.Measure.exists_measurePreserving_from_unitInterval
    (Measure.infinitePi fun _ : ℕ ↦ ℙ₁)).choose
/-- `indepUniformSeq` pushes `volume` on `unitInterval` to `Measure.infinitePi (fun _ ↦ volume)`. -/
theorem measurePreserving_indepUniformSeq :
    MeasurePreserving indepUniformSeq volume (Measure.infinitePi fun _ : ℕ ↦ ℙ₁) :=
  (MeasureTheory.Measure.exists_measurePreserving_from_unitInterval
    (Measure.infinitePi fun _ : ℕ ↦ ℙ₁)).choose_spec
attribute [irreducible] indepUniformSeq
/-- Borel measurability of `indepUniformSeq`. -/
@[fun_prop]
theorem measurable_indepUniformSeq : Measurable indepUniformSeq :=
  measurePreserving_indepUniformSeq.measurable
/-- Borel measurability of the $k$-th coordinate `u ↦ indepUniformSeq u k`. -/
@[fun_prop]
theorem measurable_indepUniformSeq_eval (k : ℕ) :
    Measurable (fun u : unitInterval ↦ indepUniformSeq u k) :=
  (measurable_pi_apply k).comp measurable_indepUniformSeq
/-- Each coordinate `u ↦ indepUniformSeq u k` preserves Lebesgue `volume` on `unitInterval`. -/
theorem measurePreserving_indepUniformSeq_eval (k : ℕ) :
    MeasurePreserving (fun u : unitInterval ↦ indepUniformSeq u k) volume volume :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ℙ₁) k).comp measurePreserving_indepUniformSeq

private lemma iIndepFun_comp_measurePreserving {ι α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {X : ι → β → unitInterval} (hX_meas : ∀ i, Measurable (X i))
    (hX : ProbabilityTheory.iIndepFun X ν) :
    ProbabilityTheory.iIndepFun (fun i a ↦ X i (f a)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have hE (i : ι) (hi : i ∈ S) : MeasurableSet (X i ⁻¹' sets i) := hX_meas i (hsets i hi)
  rw [show (⋂ i ∈ S, (fun a ↦ X i (f a)) ⁻¹' sets i) = f ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) by
      ext a; simp,
    hf.measure_preimage (Finset.measurableSet_biInter S hE).nullMeasurableSet,
    hX.measure_inter_preimage_eq_mul S hsets]
  exact Finset.prod_congr rfl fun i hi ↦ (hf.measure_preimage (hE i hi).nullMeasurableSet).symm

/-- Mutual independence of `(fun k u ↦ indepUniformSeq u k)` on `unitInterval`. -/
theorem iIndepFun_indepUniformSeq :
    ProbabilityTheory.iIndepFun (fun k (u : unitInterval) ↦ indepUniformSeq u k) volume :=
  iIndepFun_comp_measurePreserving measurePreserving_indepUniformSeq (fun k ↦ measurable_pi_apply k)
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ℙ₁)
/-- Mutual independence of `(fun k ω ↦ indepUniformSeq ω.2 k)` on `unitInterval × unitInterval`. -/
theorem iIndepFun_indepUniformSeq_snd :
    ProbabilityTheory.iIndepFun (fun k (ω : unitInterval × unitInterval) ↦ indepUniformSeq ω.2 k)
      volume := by
  have hsnd : MeasurePreserving Prod.snd ℙ₂ ℙ₁ := by
    rw [Measure.volume_eq_prod]; exact measurePreserving_snd
  exact iIndepFun_comp_measurePreserving hsnd measurable_indepUniformSeq_eval
    iIndepFun_indepUniformSeq

/-- Shared-seed stochastic score family $T_i(z; \omega) = \omega_1$, witnessing `AS \ I&D`. -/
def sharedSeedScoreFamily {N : ℕ} {𝒵 : Type*} :
    StochasticScoreFamily N 𝒵 (unitInterval × unitInterval) ℝ := fun _ _ ω ↦ (ω.1 : ℝ)
/-- Definitional unfolding of `sharedSeedScoreFamily`. -/
lemma sharedSeedScoreFamily_def {N : ℕ} {𝒵 : Type*} :
    sharedSeedScoreFamily (N := N) (𝒵 := 𝒵) = fun _ _ ω ↦ (ω.1 : ℝ) := by rfl
/-- Pointwise evaluation of `sharedSeedScoreFamily`. -/
@[simp, grind =]
lemma sharedSeedScoreFamily_apply {N : ℕ} {𝒵 : Type*} (i : Fin (N + 1)) (z : Fin (N + 1) → 𝒵)
    (ω : unitInterval × unitInterval) : sharedSeedScoreFamily i z ω = (ω.1 : ℝ) := by rfl
/-- Joint measurability of `sharedSeedScoreFamily i`. -/
theorem measurable_uncurry_sharedSeedScoreFamily {N : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (i : Fin (N + 1)) :
    Measurable (Function.uncurry (sharedSeedScoreFamily (N := N) (𝒵 := 𝒵) i)) := by
  rw [show Function.uncurry (sharedSeedScoreFamily (N := N) (𝒵 := 𝒵) i) =
      fun p : (Fin (N + 1) → 𝒵) × (unitInterval × unitInterval) ↦ (p.2.1 : ℝ) from
    funext fun ⟨z, ω⟩ ↦ sharedSeedScoreFamily_apply i z ω]; fun_prop
/-- `sharedSeedScoreFamily` satisfies `IsASPermInvariant`. -/
theorem isASPermInvariant_sharedSeedScoreFamily {N : ℕ} {𝒵 : Type*} :
    IsASPermInvariant (sharedSeedScoreFamily (N := N) (𝒵 := 𝒵)) volume :=
  isASPermInvariant_iff.mpr fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp
/-- `sharedSeedScoreFamily` satisfies `IsCondIndepPermInvariantInDist`. -/
theorem isCondIndepPermInvariantInDist_sharedSeedScoreFamily {N : ℕ} {𝒵 : Type*} :
    IsCondIndepPermInvariantInDist (sharedSeedScoreFamily (N := N) (𝒵 := 𝒵)) volume :=
  isASPermInvariant_sharedSeedScoreFamily.isCondIndepPermInvariantInDist fun i z ↦ by
    rw [funext fun ω ↦ sharedSeedScoreFamily_apply i z ω]; fun_prop

/-- For $N \ge 1$ and nonempty $\mathcal{Z}$, `sharedSeedScoreFamily` violates
`IsIndepPermInvariantInDist` (`AS ⊈ I&D`). -/
theorem not_isIndepPermInvariantInDist_sharedSeedScoreFamily {N : ℕ} (hN : 1 ≤ N) {𝒵 : Type*}
    [Nonempty 𝒵] :
    ¬ IsIndepPermInvariantInDist (sharedSeedScoreFamily (N := N) (𝒵 := 𝒵)) volume := by
  rw [isIndepPermInvariantInDist_iff]; rintro ⟨-, hind⟩
  let z₀ : Fin (N + 1) → 𝒵 := fun _ ↦ Classical.arbitrary 𝒵
  have hi₀₁ : (⟨0, by omega⟩ : Fin (N + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by injection h with hv; omega
  have hmul := ((hind z₀).indepFun hi₀₁).measure_inter_preimage_eq_mul (Set.Iio (1 / 2 : ℝ))
    (Set.Ioi (1 / 2 : ℝ)) measurableSet_Iio measurableSet_Ioi
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hempty : ((fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) ⁻¹' Set.Iio (1 / 2 : ℝ)) ∩
      ((fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ)) = ∅ := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]
    exact fun ⟨h₁, h₂⟩ ↦ lt_asymm h₁ h₂
  simp only [sharedSeedScoreFamily_apply] at hmul
  rw [hempty, measure_empty,
    show (fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) ⁻¹' Set.Iio (1 / 2 : ℝ) =
      Set.Iio half ×ˢ Set.univ by ext ⟨u, _⟩; simp [← Subtype.coe_lt_coe, half],
    show (fun ω : unitInterval × unitInterval ↦ (ω.1 : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ) =
      Set.Ioi half ×ˢ Set.univ by ext ⟨u, _⟩; simp [← Subtype.coe_lt_coe, half],
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_one]
    at hmul
  exact mul_ne_zero (volume_unitInterval_Iio_pos (by change (0 : ℝ) < 1 / 2; norm_num))
    (volume_unitInterval_Ioi_pos (by change (1 / 2 : ℝ) < 1; norm_num)) hmul.symm

/-- Independent per-fold uniform score family $T_i(z; \omega) = U_i(\omega_2)$ (`I&D \ AS`). -/
noncomputable def indepFoldScoreFamily {N : ℕ} {𝒵 : Type*} :
    StochasticScoreFamily N 𝒵 (unitInterval × unitInterval) ℝ :=
  fun i _ ω ↦ (indepUniformSeq ω.2 i.1 : ℝ)
/-- Definitional unfolding of `indepFoldScoreFamily`. -/
lemma indepFoldScoreFamily_def {N : ℕ} {𝒵 : Type*} :
    indepFoldScoreFamily (N := N) (𝒵 := 𝒵) =
      fun (i : Fin (N + 1)) _ ω ↦ (indepUniformSeq ω.2 i.1 : ℝ) := by rfl
/-- Pointwise evaluation of `indepFoldScoreFamily`. -/
@[simp, grind =]
lemma indepFoldScoreFamily_apply {N : ℕ} {𝒵 : Type*} (i : Fin (N + 1)) (z : Fin (N + 1) → 𝒵)
    (ω : unitInterval × unitInterval) :
    indepFoldScoreFamily i z ω = (indepUniformSeq ω.2 i.1 : ℝ) := by rfl

private lemma measurable_indepFoldScoreFamily_right {N : ℕ} {𝒵 : Type*} (i : Fin (N + 1))
    (z : Fin (N + 1) → 𝒵) : Measurable (indepFoldScoreFamily i z) := by
  rw [funext fun ω ↦ indepFoldScoreFamily_apply i z ω]; fun_prop
/-- Joint measurability of `indepFoldScoreFamily i`. -/
theorem measurable_uncurry_indepFoldScoreFamily {N : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (i : Fin (N + 1)) :
    Measurable (Function.uncurry (indepFoldScoreFamily (N := N) (𝒵 := 𝒵) i)) := by
  rw [show Function.uncurry (indepFoldScoreFamily (N := N) (𝒵 := 𝒵) i) =
      fun p : (Fin (N + 1) → 𝒵) × (unitInterval × unitInterval) ↦
        (indepUniformSeq p.2.2 i.1 : ℝ) from funext fun ⟨z, ω⟩ ↦ indepFoldScoreFamily_apply i z ω]
  fun_prop

/-- `indepFoldScoreFamily` satisfies `IsIndepPermInvariantInDist` under `volume`. -/
theorem isIndepPermInvariantInDist_indepFoldScoreFamily {N : ℕ} {𝒵 : Type*} :
    IsIndepPermInvariantInDist (indepFoldScoreFamily (N := N) (𝒵 := 𝒵)) volume := by
  rw [isIndepPermInvariantInDist_iff]; refine ⟨?_, fun z ↦ ?_⟩
  · rw [isPermInvariantInDist_iff]; intro i j z σ
    have hlaw (k : Fin (N + 1)) (u : Fin (N + 1) → 𝒵) :
        Measure.map (indepFoldScoreFamily k u) ℙ₂ = Measure.map Subtype.val ℙ₁ := by
      have hmp : MeasurePreserving (fun ω : unitInterval × unitInterval ↦ indepUniformSeq ω.2 k.1)
          ℙ₂ ℙ₁ := by
        rw [Measure.volume_eq_prod]
        exact (measurePreserving_indepUniformSeq_eval k.1).comp measurePreserving_snd
      rw [show indepFoldScoreFamily k u =
            Subtype.val ∘ fun ω : unitInterval × unitInterval ↦ indepUniformSeq ω.2 k.1 from
          funext fun ω ↦ indepFoldScoreFamily_apply k u ω,
        ← Measure.map_map measurable_subtype_coe hmp.measurable, hmp.map_eq]
    rw [hlaw i z, hlaw j (permuteFirstN σ z)]
  · have hsub := (iIndepFun_indepUniformSeq_snd.precomp Fin.val_injective).comp
      (fun (_ : Fin (N + 1)) (u : unitInterval) ↦ (u : ℝ)) fun _ ↦ measurable_subtype_coe
    exact (iIndepFun_congr fun i ↦ Eventually.of_forall fun ω ↦
      (indepFoldScoreFamily_apply i (leaveOneOutVec z i) ω).symm).mp hsub

/-- `indepFoldScoreFamily` satisfies `IsCondIndepPermInvariantInDist`. -/
theorem isCondIndepPermInvariantInDist_indepFoldScoreFamily {N : ℕ} {𝒵 : Type*} :
    IsCondIndepPermInvariantInDist (indepFoldScoreFamily (N := N) (𝒵 := 𝒵)) volume :=
  isIndepPermInvariantInDist_indepFoldScoreFamily.isCondIndepPermInvariantInDist
    measurable_indepFoldScoreFamily_right

private lemma not_ae_indepUniformSeq_zero_eq_one :
    ¬ (∀ᵐ ω ∂ℙ₂, (indepUniformSeq ω.2 0 : ℝ) = (indepUniformSeq ω.2 1 : ℝ)) := by
  intro hae
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let f₀ : unitInterval × unitInterval → unitInterval := fun ω ↦ indepUniformSeq ω.2 0
  let f₁ : unitInterval × unitInterval → unitInterval := fun ω ↦ indepUniformSeq ω.2 1
  have hind01 := iIndepFun_indepUniformSeq_snd.indepFun (by decide : (0 : ℕ) ≠ 1)
  have hsub : f₀ ⁻¹' Set.Iio half ∩ f₁ ⁻¹' Set.Ioi half ⊆
      {ω | (indepUniformSeq ω.2 0 : ℝ) ≠ (indepUniformSeq ω.2 1 : ℝ)} := by
    rintro ω ⟨h₀, h₁⟩; exact ne_of_lt ((show (indepUniformSeq ω.2 0 : ℝ) < 1 / 2 from h₀).trans
      (show (1 / 2 : ℝ) < (indepUniformSeq ω.2 1 : ℝ) from h₁))
  have hzero := measure_mono_null hsub (ae_iff.mp hae)
  have hf₀_mp : MeasurePreserving f₀ ℙ₂ ℙ₁ := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_indepUniformSeq_eval 0).comp measurePreserving_snd
  have hf₁_mp : MeasurePreserving f₁ ℙ₂ ℙ₁ := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_indepUniformSeq_eval 1).comp measurePreserving_snd
  rw [hind01.measure_inter_preimage_eq_mul (Set.Iio half) (Set.Ioi half)
      measurableSet_Iio measurableSet_Ioi,
    hf₀_mp.measure_preimage measurableSet_Iio.nullMeasurableSet,
    hf₁_mp.measure_preimage measurableSet_Ioi.nullMeasurableSet] at hzero
  exact mul_ne_zero (volume_unitInterval_Iio_pos (by change (0 : ℝ) < 1 / 2; norm_num))
    (volume_unitInterval_Ioi_pos (by change (1 / 2 : ℝ) < 1; norm_num)) hzero

/-- For $N \ge 1$ and nonempty $\mathcal{Z}$, `indepFoldScoreFamily` violates `IsASPermInvariant`.
-/
theorem not_isASPermInvariant_indepFoldScoreFamily {N : ℕ} (hN : 1 ≤ N) {𝒵 : Type*}
    [Nonempty 𝒵] :
    ¬ IsASPermInvariant (indepFoldScoreFamily (N := N) (𝒵 := 𝒵)) volume := by
  rw [isASPermInvariant_iff]; intro hAS
  let z₀ : Fin (N + 1) → 𝒵 := fun _ ↦ Classical.arbitrary 𝒵
  have hae := hAS ⟨0, by omega⟩ ⟨1, by omega⟩ z₀ 1; rw [permuteFirstN_one] at hae
  exact not_ae_indepUniformSeq_zero_eq_one
    (hae.mono fun ω hω ↦ by simpa only [indepFoldScoreFamily_apply] using hω)

/-- Shared-initialization plus independent per-fold noise stochastic regression residual score:
$|y_{N+1} - (\bar{y}_{1:N} + \omega_1)| + U_i(\omega_2)$ on $\mathcal{Z} = \mathcal{X} \times
[0, 1]$ and $\Omega = [0, 1]^2$. -/
noncomputable def sharedInitRegressionScore {N : ℕ} {𝒳 : Type*} :
    StochasticScoreFamily N (𝒳 × unitInterval) (unitInterval × unitInterval) ℝ :=
  fun i z ω ↦ |((z (Fin.last N)).2 : ℝ) -
    ((N : ℝ)⁻¹ * (∑ k : Fin N, ((z k.castSucc).2 : ℝ)) + (ω.1 : ℝ))| +
    (indepUniformSeq ω.2 i.1 : ℝ)
/-- Definitional unfolding of `sharedInitRegressionScore`. -/
lemma sharedInitRegressionScore_def {N : ℕ} {𝒳 : Type*} :
    sharedInitRegressionScore (N := N) (𝒳 := 𝒳) = fun i z ω ↦
      |((z (Fin.last N)).2 : ℝ) -
        ((N : ℝ)⁻¹ * (∑ k : Fin N, ((z k.castSucc).2 : ℝ)) + (ω.1 : ℝ))| +
        (indepUniformSeq ω.2 i.1 : ℝ) := by rfl
/-- Pointwise evaluation of `sharedInitRegressionScore`. -/
@[simp, grind =]
lemma sharedInitRegressionScore_apply {N : ℕ} {𝒳 : Type*} (i : Fin (N + 1))
    (z : Fin (N + 1) → 𝒳 × unitInterval) (ω : unitInterval × unitInterval) :
    sharedInitRegressionScore i z ω = |((z (Fin.last N)).2 : ℝ) -
      ((N : ℝ)⁻¹ * (∑ k : Fin N, ((z k.castSucc).2 : ℝ)) + (ω.1 : ℝ))| +
      (indepUniformSeq ω.2 i.1 : ℝ) := by rfl

/-- Measurability of `ω ↦ sharedInitRegressionScore i z ω` for any fixed data tuple $z$. -/
theorem measurable_sharedInitRegressionScore_right {N : ℕ} {𝒳 : Type*} (i : Fin (N + 1))
    (z : Fin (N + 1) → 𝒳 × unitInterval) : Measurable (sharedInitRegressionScore i z) := by
  rw [funext fun ω ↦ sharedInitRegressionScore_apply i z ω]; fun_prop
/-- Joint measurability of `sharedInitRegressionScore i` for measurable $\mathcal{X}$. -/
theorem measurable_uncurry_sharedInitRegressionScore {N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (i : Fin (N + 1)) :
    Measurable (Function.uncurry (sharedInitRegressionScore (N := N) (𝒳 := 𝒳) i)) := by
  rw [show Function.uncurry (sharedInitRegressionScore (N := N) (𝒳 := 𝒳) i) =
      fun p : (Fin (N + 1) → 𝒳 × unitInterval) × (unitInterval × unitInterval) ↦
        |((p.1 (Fin.last N)).2 : ℝ) -
          ((N : ℝ)⁻¹ * (∑ k : Fin N, ((p.1 k.castSucc).2 : ℝ)) + (p.2.1 : ℝ))| +
          (indepUniformSeq p.2.2 i.1 : ℝ) from
    funext fun ⟨z, ω⟩ ↦ sharedInitRegressionScore_apply i z ω]; fun_prop

private lemma condExp_prod_fst_indicator_ae_eq {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁]
    [mΩ₂ : MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {E : Set (Ω₁ × Ω₂)} (hE : MeasurableSet E) :
    (P₁.prod P₂)⟦E | mΩ₁.comap (Prod.fst : Ω₁ × Ω₂ → Ω₁)⟧ =ᵐ[P₁.prod P₂]
      fun p ↦ P₂.real (Prod.mk p.1 ⁻¹' E) := by
  let fst : Ω₁ × Ω₂ → Ω₁ := Prod.fst
  have hm : mΩ₁.comap fst ≤ MeasurableSpace.prod mΩ₁ mΩ₂ := measurable_fst.comap_le
  let h : Ω₁ → ℝ := fun ω₁ ↦ P₂.real (Prod.mk ω₁ ⁻¹' E); let g : Ω₁ × Ω₂ → ℝ := fun p ↦ h p.1
  have hh_meas : Measurable h := ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hE)
  have hg_m : Measurable[mΩ₁.comap fst] g := by
    rw [measurable_iff_comap_le, show g = h ∘ fst from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hh_meas.comap_le
  have hg_int : Integrable g (P₁.prod P₂) :=
    Integrable.of_bound (hh_meas.comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        dsimp only [g, h]; rw [Real.norm_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hf_int : Integrable (E.indicator fun _ ↦ (1 : ℝ)) (P₁.prod P₂) :=
    (integrable_const (1 : ℝ)).indicator hE
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_m.stronglyMeasurable.aestronglyMeasurable).symm
  rintro S ⟨A, hA, rfl⟩ _; have hS : MeasurableSet (fst ⁻¹' A) := hA.preimage measurable_fst
  rw [← integral_indicator hS, ← integral_indicator hS,
    integral_prod _ (hg_int.indicator hS), integral_prod _ (hf_int.indicator hS)]
  refine integral_congr_ae (Eventually.of_forall fun ω₁ ↦ ?_); dsimp only
  by_cases hω₁ : ω₁ ∈ A
  · have h₁ : (fun ω₂ : Ω₂ ↦ (fst ⁻¹' A).indicator g (ω₁, ω₂)) = fun _ ↦ h ω₁ := by
      ext ω₂; simp [fst, g, hω₁]
    have h₂ : (fun ω₂ : Ω₂ ↦ (fst ⁻¹' A).indicator (E.indicator fun _ ↦ (1 : ℝ)) (ω₁, ω₂)) =
        (Prod.mk ω₁ ⁻¹' E).indicator fun _ ↦ (1 : ℝ) := by
      ext ω₂; by_cases hE' : (ω₁, ω₂) ∈ E <;> simp [fst, hω₁, hE']
    rw [h₁, h₂, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_indicator (hE.preimage measurable_prodMk_left), setIntegral_const, smul_eq_mul,
      mul_one]
  · rw [show (fun ω₂ : Ω₂ ↦ (fst ⁻¹' A).indicator g (ω₁, ω₂)) = fun _ ↦ (0 : ℝ) by
        ext ω₂; simp [fst, g, hω₁],
      show (fun ω₂ : Ω₂ ↦ (fst ⁻¹' A).indicator (E.indicator fun _ ↦ (1 : ℝ)) (ω₁, ω₂)) =
        fun _ ↦ (0 : ℝ) by ext ω₂; simp [fst, hω₁]]

private lemma eventuallyEq_finset_prod_real {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f g : ι → Ω → ℝ} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∏ i ∈ s, f i) =ᵐ[μ] ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- `sharedInitRegressionScore` satisfies `IsCondIndepPermInvariantInDist` under `volume` on
`unitInterval × unitInterval`, witnessed by conditioning on $C(\omega) = \omega_1$. -/
theorem isCondIndepPermInvariantInDist_sharedInitRegressionScore {N : ℕ} {𝒳 : Type*} :
    IsCondIndepPermInvariantInDist (sharedInitRegressionScore (N := N) (𝒳 := 𝒳)) volume := by
  refine IsCondIndepPermInvariantInDist.of_witness
    (Prod.fst : unitInterval × unitInterval → unitInterval) measurable_fst ?_ ?_
  · rw [condSymmGiven_iff_map_prod_eq measurable_fst measurable_sharedInitRegressionScore_right]
    intro i j z σ
    let r (u : Fin (N + 1) → 𝒳 × unitInterval) (ω₁ : unitInterval) : ℝ :=
      |((u (Fin.last N)).2 : ℝ) -
        ((N : ℝ)⁻¹ * (∑ k : Fin N, ((u k.castSucc).2 : ℝ)) + (ω₁ : ℝ))|
    have hr_inv : r (permuteFirstN σ z) = r z := funext fun ω₁ ↦ by
      simp only [r, permuteFirstN_last, permuteFirstN_castSucc]
      rw [Equiv.Perm.sum_comp σ Finset.univ (fun k : Fin N ↦ ((z k.castSucc).2 : ℝ)) (by simp)]
    have hlaw (k : Fin (N + 1)) (u : Fin (N + 1) → 𝒳 × unitInterval) :
        Measure.map (fun ω ↦ (ω.1, sharedInitRegressionScore k u ω)) ℙ₂ =
          Measure.map (fun p ↦ (p.1, r u p.1 + (p.2 : ℝ))) ℙ₂ := by
      let φ : unitInterval × unitInterval → unitInterval × ℝ := fun p ↦ (p.1, r u p.1 + (p.2 : ℝ))
      have hφ_meas : Measurable φ := by dsimp [φ, r]; fun_prop
      have hmp : MeasurePreserving
          (Prod.map id fun ω₂ : unitInterval ↦ indepUniformSeq ω₂ k.1) ℙ₂ ℙ₂ := by
        rw [Measure.volume_eq_prod]
        exact (MeasurePreserving.id _).prod (measurePreserving_indepUniformSeq_eval k.1)
      rw [show (fun ω : unitInterval × unitInterval ↦ (ω.1, sharedInitRegressionScore k u ω)) =
          φ ∘ Prod.map id (fun ω₂ ↦ indepUniformSeq ω₂ k.1) from
        funext fun ⟨ω₁, ω₂⟩ ↦ Prod.ext rfl (sharedInitRegressionScore_apply k u (ω₁, ω₂)),
        ← Measure.map_map hφ_meas hmp.measurable, hmp.map_eq]
    rw [hlaw i z, hlaw j (permuteFirstN σ z), hr_inv]
  · rw [condIndepLeaveOneOutGiven_iff]; intro z s B hB
    have hE (i : Fin (N + 1)) (hi : i ∈ s) :
        MeasurableSet {ω | sharedInitRegressionScore i (leaveOneOutVec z i) ω ∈ B i} :=
      measurable_sharedInitRegressionScore_right i (leaveOneOutVec z i) (hB i hi)
    rw [Measure.volume_eq_prod]
    have h_lhs := condExp_prod_fst_indicator_ae_eq (P₁ := ℙ₁) (P₂ := ℙ₁)
      (Finset.measurableSet_biInter s hE)
    have h_rhs := eventuallyEq_finset_prod_real s fun i hi ↦
      condExp_prod_fst_indicator_ae_eq (P₁ := ℙ₁) (P₂ := ℙ₁) (hE i hi)
    have hmid : (fun p : unitInterval × unitInterval ↦
        Measure.real ℙ₁ (Prod.mk p.1 ⁻¹' ⋂ i ∈ s,
          {ω | sharedInitRegressionScore i (leaveOneOutVec z i) ω ∈ B i})) =ᵐ[Measure.prod ℙ₁ ℙ₁]
        ∏ i ∈ s, fun p : unitInterval × unitInterval ↦
          Measure.real ℙ₁ (Prod.mk p.1 ⁻¹'
            {ω | sharedInitRegressionScore i (leaveOneOutVec z i) ω ∈ B i}) :=
      Eventually.of_forall fun p ↦ by
        dsimp only; rw [Finset.prod_apply]
        let r_i (i : Fin (N + 1)) : ℝ :=
          |(((leaveOneOutVec z i) (Fin.last N)).2 : ℝ) -
            ((N : ℝ)⁻¹ * (∑ k : Fin N, (((leaveOneOutVec z i) k.castSucc).2 : ℝ)) + (p.1 : ℝ))|
        have hind_slice : ProbabilityTheory.iIndepFun
            (fun (i : Fin (N + 1)) (ω₂ : unitInterval) ↦
              sharedInitRegressionScore i (leaveOneOutVec z i) (p.1, ω₂)) ℙ₁ := by
          have hsub := (iIndepFun_indepUniformSeq.precomp Fin.val_injective).comp
            (fun (i : Fin (N + 1)) (u : unitInterval) ↦ r_i i + (u : ℝ))
            fun i ↦ (measurable_const_add (r_i i)).comp measurable_subtype_coe
          exact (iIndepFun_congr fun i ↦ Eventually.of_forall fun ω₂ ↦
            (sharedInitRegressionScore_apply i (leaveOneOutVec z i) (p.1, ω₂)).symm).mp hsub
        rw [show Prod.mk p.1 ⁻¹' (⋂ i ∈ s,
              {ω | sharedInitRegressionScore i (leaveOneOutVec z i) ω ∈ B i}) =
            ⋂ i ∈ s, (fun ω₂ ↦ sharedInitRegressionScore i (leaveOneOutVec z i) (p.1, ω₂)) ⁻¹'
              B i by ext; simp,
          measureReal_def, hind_slice.measure_inter_preimage_eq_mul s hB, ENNReal.toReal_prod]
        rfl
    exact h_lhs.trans (hmid.trans h_rhs.symm)

private lemma sharedInitRegressionScore_const_zero {N : ℕ} {𝒳 : Type*} (x₀ : 𝒳)
    (i : Fin (N + 1)) (ω : unitInterval × unitInterval) :
    sharedInitRegressionScore i (fun _ ↦ (x₀, 0)) ω =
      (ω.1 : ℝ) + (indepUniformSeq ω.2 i.1 : ℝ) := by
  rw [sharedInitRegressionScore_apply]; have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  simp only [h0, Finset.sum_const_zero, mul_zero, zero_add, zero_sub, abs_neg,
    abs_of_nonneg ω.1.2.1]

/-- For $N \ge 1$ and nonempty $\mathcal{X}$, `sharedInitRegressionScore` violates
`IsASPermInvariant`. -/
theorem not_isASPermInvariant_sharedInitRegressionScore {N : ℕ} (hN : 1 ≤ N) {𝒳 : Type*}
    [Nonempty 𝒳] :
    ¬ IsASPermInvariant (sharedInitRegressionScore (N := N) (𝒳 := 𝒳)) volume := by
  rw [isASPermInvariant_iff]; intro hAS; let x₀ : 𝒳 := Classical.arbitrary 𝒳
  have hae := hAS ⟨0, by omega⟩ ⟨1, by omega⟩ (fun _ ↦ (x₀, 0)) 1; rw [permuteFirstN_one] at hae
  refine not_ae_indepUniformSeq_zero_eq_one (hae.mono fun ω hω ↦ ?_)
  rw [sharedInitRegressionScore_const_zero, sharedInitRegressionScore_const_zero] at hω
  exact add_left_cancel hω

/-- For $N \ge 1$ and nonempty $\mathcal{X}$, `sharedInitRegressionScore` violates
`IsIndepPermInvariantInDist`. -/
theorem not_isIndepPermInvariantInDist_sharedInitRegressionScore {N : ℕ} (hN : 1 ≤ N) {𝒳 : Type*}
    [Nonempty 𝒳] :
    ¬ IsIndepPermInvariantInDist (sharedInitRegressionScore (N := N) (𝒳 := 𝒳)) volume := by
  rw [isIndepPermInvariantInDist_iff]; rintro ⟨-, hind⟩; let x₀ : 𝒳 := Classical.arbitrary 𝒳
  let z₀ : Fin (N + 1) → 𝒳 × unitInterval := fun _ ↦ (x₀, 0)
  have hz₀_loo (i : Fin (N + 1)) : leaveOneOutVec z₀ i = z₀ :=
    funext fun m ↦ Fin.lastCases (by simp [z₀]) (fun k ↦ by simp [z₀]) m
  let i₀ : Fin (N + 1) := ⟨0, by omega⟩; let i₁ : Fin (N + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by injection h with hv; omega
  let X₀ := fun ω ↦ sharedInitRegressionScore i₀ (leaveOneOutVec z₀ i₀) ω
  let X₁ := fun ω ↦ sharedInitRegressionScore i₁ (leaveOneOutVec z₀ i₁) ω
  have hX₀ (ω : unitInterval × unitInterval) : X₀ ω = (ω.1 : ℝ) + (indepUniformSeq ω.2 0 : ℝ) := by
    dsimp only [X₀, i₀]; rw [hz₀_loo, sharedInitRegressionScore_const_zero]
  have hX₁ (ω : unitInterval × unitInterval) : X₁ ω = (ω.1 : ℝ) + (indepUniformSeq ω.2 1 : ℝ) := by
    dsimp only [X₁, i₁]; rw [hz₀_loo, sharedInitRegressionScore_const_zero]
  have hempty : X₀ ⁻¹' Set.Iio (1 / 3 : ℝ) ∩ X₁ ⁻¹' Set.Ioi (4 / 3 : ℝ) = ∅ := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, hX₀, hX₁, mem_empty_iff_false,
      iff_false, not_and]
    intro h₀ h₁; linarith [(indepUniformSeq ω.2 0).2.1, (indepUniformSeq ω.2 1).2.2]
  have hmul := ((hind z₀).indepFun hi₀₁).measure_inter_preimage_eq_mul
    (Set.Iio (1 / 3 : ℝ)) (Set.Ioi (4 / 3 : ℝ)) measurableSet_Iio measurableSet_Ioi
  change ℙ₂ (X₀ ⁻¹' Set.Iio (1 / 3 : ℝ) ∩ X₁ ⁻¹' Set.Ioi (4 / 3 : ℝ)) =
    ℙ₂ (X₀ ⁻¹' Set.Iio (1 / 3 : ℝ)) * ℙ₂ (X₁ ⁻¹' Set.Ioi (4 / 3 : ℝ)) at hmul
  rw [hempty, measure_empty] at hmul
  let u16 : unitInterval := ⟨1 / 6, by norm_num, by norm_num⟩
  let u23 : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let R₀ := Set.Iio u16 ×ˢ ((fun u ↦ indepUniformSeq u 0) ⁻¹' Set.Iio u16)
  let R₁ := Set.Ioi u23 ×ˢ ((fun u ↦ indepUniformSeq u 1) ⁻¹' Set.Ioi u23)
  have hsub₀ : R₀ ⊆ X₀ ⁻¹' Set.Iio (1 / 3 : ℝ) := by
    rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩; simp only [mem_preimage, mem_Iio, hX₀]
    linarith [show (ω₁ : ℝ) < 1 / 6 from h₁, show (indepUniformSeq ω₂ 0 : ℝ) < 1 / 6 from h₂]
  have hsub₁ : R₁ ⊆ X₁ ⁻¹' Set.Ioi (4 / 3 : ℝ) := by
    rintro ⟨ω₁, ω₂⟩ ⟨h₁, h₂⟩; simp only [mem_preimage, mem_Ioi, hX₁]
    linarith [show (2 / 3 : ℝ) < (ω₁ : ℝ) from h₁,
      show (2 / 3 : ℝ) < (indepUniformSeq ω₂ 1 : ℝ) from h₂]
  have hR₀_pos : ℙ₂ R₀ ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      (measurePreserving_indepUniformSeq_eval 0).measure_preimage
        measurableSet_Iio.nullMeasurableSet]
    exact mul_ne_zero (volume_unitInterval_Iio_pos (by change (0 : ℝ) < 1 / 6; norm_num))
      (volume_unitInterval_Iio_pos (by change (0 : ℝ) < 1 / 6; norm_num))
  have hR₁_pos : ℙ₂ R₁ ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      (measurePreserving_indepUniformSeq_eval 1).measure_preimage
        measurableSet_Ioi.nullMeasurableSet]
    exact mul_ne_zero (volume_unitInterval_Ioi_pos (by change (2 / 3 : ℝ) < 1; norm_num))
      (volume_unitInterval_Ioi_pos (by change (2 / 3 : ℝ) < 1; norm_num))
  exact mul_ne_zero (fun h ↦ hR₀_pos (measure_mono_null hsub₀ h))
    (fun h ↦ hR₁_pos (measure_mono_null hsub₁ h)) hmul.symm

/-- Universal conformal validity (`IsConformalValid`) of `sharedInitRegressionScore` for any
measurable feature space $\mathcal{X}$. -/
theorem isConformalValid_sharedInitRegressionScore {N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] :
    IsConformalValid (sharedInitRegressionScore (N := N) (𝒳 := 𝒳)) volume :=
  isCondIndepPermInvariantInDist_sharedInitRegressionScore.isConformalValid
    measurable_uncurry_sharedInitRegressionScore

/-- Intended-domain $p$-value validity for `sharedInitRegressionScore` under i.i.d. uniform data
$(X_i, Y_i) \sim \mathrm{Unif}([0, 1]^2)$ on $\mathrm{Fin}\,(N + 1)$. -/
theorem isValidPValue_sharedInitRegressionScore_iid_unitSquare (N : ℕ) :
    IsValidPValue
      (fun p : (Fin (N + 1) → unitInterval × unitInterval) × (unitInterval × unitInterval) ↦
        stochasticConformalPValue
          (sharedInitRegressionScore (N := N) (𝒳 := unitInterval)) p.1 p.2)
      ((Measure.pi fun _ : Fin (N + 1) ↦ (volume : Measure (unitInterval × unitInterval))).prod
        volume) :=
  (isCondIndepPermInvariantInDist_sharedInitRegressionScore (N := N)
    (𝒳 := unitInterval)).isValidPValue_stochasticConformalPValue_prod
    (P_data := Measure.pi fun _ : Fin (N + 1) ↦ ℙ₂) (Z := id)
    measurable_uncurry_sharedInitRegressionScore measurable_id.aemeasurable
    (isExchangeable_id_pi_const (N + 1) ℙ₂)

/-- Intended-domain marginal coverage guarantee $\ge 1 - \alpha$ ($\alpha \ge 0$) for
`stochasticConfidenceSet sharedInitRegressionScore` under i.i.d. $\mathrm{Unif}([0, 1]^2)$ data. -/
theorem coverage_sharedInitRegressionScore_iid_unitSquare (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ ((Measure.pi fun _ : Fin (N + 1) ↦
        (volume : Measure (unitInterval × unitInterval))).prod volume).real
      {p : (Fin (N + 1) → unitInterval × unitInterval) × (unitInterval × unitInterval) |
        (p.1 (Fin.last N)).2 ∈
          stochasticConfidenceSet (sharedInitRegressionScore (N := N) (𝒳 := unitInterval)) α
            (Fin.init p.1) (p.1 (Fin.last N)).1 p.2} :=
  (isCondIndepPermInvariantInDist_sharedInitRegressionScore (N := N)
    (𝒳 := unitInterval)).measureReal_mem_stochasticConfidenceSet_ge_prod
    (P_data := Measure.pi fun _ : Fin (N + 1) ↦ ℙ₂) (Z := id)
    measurable_uncurry_sharedInitRegressionScore measurable_id.aemeasurable
    (isExchangeable_id_pi_const (N + 1) ℙ₂) hα

/-- Complete strict separation hierarchy on $\Omega = [0, 1]^2$ with Lebesgue `volume`,
$\mathcal{Z} = \mathrm{Bool} \times [0, 1]$, and $\mathcal{S} = \mathbb{R}$ for every $N \ge 2$
(in particular for both $N = 2$ and $N = 3$): simultaneously witnesses
`DT ⊊ AS ∩ I&D`, `AS ∩ I&D ⊊ AS`, `AS ∩ I&D ⊊ I&D`, `AS ∪ I&D ⊊ CI&D` (hence `AS ⊊ CI&D` and
`I&D ⊊ CI&D`), and `CI&D ⊊ D`. -/
theorem exists_strict_separations_unitSquare {N : ℕ} (hN : 2 ≤ N) :
    let P_alg : Measure (unitInterval × unitInterval) := volume
    (∃ T : StochasticScoreFamily N (Bool × unitInterval) (unitInterval × unitInterval) ℝ,
      (∀ i, Measurable (Function.uncurry (T i))) ∧
      IsASPermInvariant T P_alg ∧ IsIndepPermInvariantInDist T P_alg ∧
      ¬ IsDetPermInvariant T P_alg) ∧
    (∃ T : StochasticScoreFamily N (Bool × unitInterval) (unitInterval × unitInterval) ℝ,
      (∀ i, Measurable (Function.uncurry (T i))) ∧
      IsASPermInvariant T P_alg ∧ ¬ IsIndepPermInvariantInDist T P_alg) ∧
    (∃ T : StochasticScoreFamily N (Bool × unitInterval) (unitInterval × unitInterval) ℝ,
      (∀ i, Measurable (Function.uncurry (T i))) ∧
      IsIndepPermInvariantInDist T P_alg ∧ ¬ IsASPermInvariant T P_alg) ∧
    (∃ T : StochasticScoreFamily N (Bool × unitInterval) (unitInterval × unitInterval) ℝ,
      (∀ i, Measurable (Function.uncurry (T i))) ∧
      IsCondIndepPermInvariantInDist T P_alg ∧
      ¬ IsASPermInvariant T P_alg ∧ ¬ IsIndepPermInvariantInDist T P_alg) ∧
    (∃ T : StochasticScoreFamily N (Bool × unitInterval) (unitInterval × unitInterval) ℝ,
      (∀ i, Measurable (Function.uncurry (T i))) ∧
      IsPermInvariantInDist T P_alg ∧ ¬ IsCondIndepPermInvariantInDist T P_alg ∧
      ¬ IsConformalValid T P_alg) := by
  intro P_alg
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  have hN1 : 1 ≤ m + 1 := by omega
  refine ⟨⟨piecewiseSeedScoreFamily (m + 1) unitInterval,
      measurable_uncurry_piecewiseSeedScoreFamily (m + 1) unitInterval,
      isASPermInvariant_piecewiseSeedScoreFamily (m + 1) unitInterval,
      isIndepPermInvariantInDist_piecewiseSeedScoreFamily hN unitInterval,
      not_isDetPermInvariant_piecewiseSeedScoreFamily (m + 1)⟩,
    ⟨sharedSeedScoreFamily, measurable_uncurry_sharedSeedScoreFamily,
      isASPermInvariant_sharedSeedScoreFamily,
      not_isIndepPermInvariantInDist_sharedSeedScoreFamily hN1⟩,
    ⟨indepFoldScoreFamily, measurable_uncurry_indepFoldScoreFamily,
      isIndepPermInvariantInDist_indepFoldScoreFamily,
      not_isASPermInvariant_indepFoldScoreFamily hN1⟩,
    ⟨sharedInitRegressionScore, measurable_uncurry_sharedInitRegressionScore,
      isCondIndepPermInvariantInDist_sharedInitRegressionScore,
      not_isASPermInvariant_sharedInitRegressionScore hN1,
      not_isIndepPermInvariantInDist_sharedInitRegressionScore hN1⟩,
    ⟨brownianScoreFamily (m := m) (𝒳 := Bool), measurable_uncurry_brownianScoreFamily,
      isPermInvariantInDist_brownianScoreFamily,
      not_isCondIndepPermInvariantInDist_brownianScoreFamily hm,
      not_isConformalValid_brownianScoreFamily hm⟩⟩

end Papers.arxiv_2606_28730
