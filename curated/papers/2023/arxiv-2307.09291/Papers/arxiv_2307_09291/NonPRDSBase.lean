module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.WeightedPValuesMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Non-PRDS Counterexample Model Setup, Marginals, and Density Reduction

Foundational probability setup, coordinate projections, marginal CDF uniformity, and 4D Lebesgue
density reduction for the `n = 2` non-PRDS counterexample of Proposition 2.4 (`prop:counter_PRDS`)
and Appendix B.3 (`app:subsec_prds`) in Jin and Candès (`arXiv:2307.09291v1`).

## Main declarations

- `Papers.arxiv_2307_09291.nonPRDSBaseX`, `Papers.arxiv_2307_09291.nonPRDSP`,
  `Papers.arxiv_2307_09291.nonPRDSWeight`, `Papers.arxiv_2307_09291.nonPRDSBaseXQ`,
  `Papers.arxiv_2307_09291.nonPRDSQ`, `Papers.arxiv_2307_09291.nonPRDSScore`,
  `Papers.arxiv_2307_09291.nonPRDSMeasure`, `Papers.arxiv_2307_09291.nonPRDSPVal`,
  `Papers.arxiv_2307_09291.nonPRDSCoordPVal`.
- `Papers.arxiv_2307_09291.nonPRDS_prob_le`, `Papers.arxiv_2307_09291.nonPRDS_prob_eq_zero`,
  `Papers.arxiv_2307_09291.nonPRDS_prob_ge`.
- `Papers.arxiv_2307_09291.nonPRDSProd6`, `Papers.arxiv_2307_09291.nonPRDSPairProj`,
  `Papers.arxiv_2307_09291.measurePreserving_nonPRDSPairProj`,
  `Papers.arxiv_2307_09291.nonPRDSProd6_real_inter_eq_lintegral4`.

## Source correspondence

- Section 2.2, Proposition 2.4 (`\label{prop:counter_PRDS}`, `sec2_pval.tex:96-103`) and
  Appendix B.3 (`\label{app:subsec_prds}`, `appendix.tex:350-405`).

## Formalization Notes

None in this foundational model setup; intermediate display typos in Appendix B.3 are recorded
in `Papers.arxiv-2307.09291.NonPRDSIntegrals` and `Papers.arxiv-2307.09291.NonPRDS`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Counterexample setup and basic measure properties -/

section Setup

/-- Calibration covariate distribution `Unif(1/2, 3/2]` on `ℝ`. -/
@[expose] noncomputable def nonPRDSBaseX : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2)

/-- Definitional equality for `nonPRDSBaseX`. -/
theorem nonPRDSBaseX_def :
    nonPRDSBaseX = TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2) := by rfl

instance isProbabilityMeasure_nonPRDSBaseX : IsProbabilityMeasure nonPRDSBaseX :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Calibration distribution `P = Unif(1/2, 3/2] × δ₀` on `ℝ × ℝ`. -/
noncomputable def nonPRDSP : Measure (ℝ × ℝ) :=
  nonPRDSBaseX.prod (Measure.dirac 0)

/-- Definitional equality for `nonPRDSP`. -/
theorem nonPRDSP_def : nonPRDSP = nonPRDSBaseX.prod (Measure.dirac 0) := by rfl

instance isProbabilityMeasure_nonPRDSP : IsProbabilityMeasure nonPRDSP := by
  unfold nonPRDSP
  infer_instance

/-- Covariate-shift weight `w(x) = x` on `[1/2, 3/2]` (and `1` outside). -/
noncomputable def nonPRDSWeight (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) then x else 1

/-- Definitional equality for `nonPRDSWeight`. -/
theorem nonPRDSWeight_def (x : ℝ) :
    nonPRDSWeight x = if x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) then x else 1 := by rfl

/-- Strict positivity of `nonPRDSWeight`. -/
theorem nonPRDSWeight_pos (x : ℝ) : 0 < nonPRDSWeight x := by
  rw [nonPRDSWeight_def]
  split_ifs with hx
  · linarith [hx.1]
  · exact zero_lt_one

/-- Measurability of `nonPRDSWeight`. -/
theorem measurable_nonPRDSWeight : Measurable nonPRDSWeight := by
  unfold nonPRDSWeight
  exact Measurable.ite measurableSet_Icc measurable_id measurable_const

/-- Shifted marginal covariate measure `Q_X` with density `nonPRDSWeight` wrt `nonPRDSBaseX`. -/
@[expose] noncomputable def nonPRDSBaseXQ : Measure ℝ :=
  nonPRDSBaseX.withDensity fun x ↦ ENNReal.ofReal (nonPRDSWeight x)

/-- Definitional equality for `nonPRDSBaseXQ`. -/
theorem nonPRDSBaseXQ_def :
    nonPRDSBaseXQ = nonPRDSBaseX.withDensity fun x ↦ ENNReal.ofReal (nonPRDSWeight x) := by rfl

/-- Target distribution `Q` with covariate likelihood ratio `nonPRDSWeight` wrt `nonPRDSP`. -/
noncomputable def nonPRDSQ : Measure (ℝ × ℝ) :=
  nonPRDSP.withDensity fun z ↦ ENNReal.ofReal (nonPRDSWeight z.1)

/-- Definitional equality for `nonPRDSQ`. -/
theorem nonPRDSQ_def :
    nonPRDSQ = nonPRDSP.withDensity fun z ↦ ENNReal.ofReal (nonPRDSWeight z.1) := by rfl

/-- Monotone nonconformity score `V(x, y) = -x`. -/
def nonPRDSScore (x _y : ℝ) : ℝ := -x

/-- Definitional equality for `nonPRDSScore`. -/
theorem nonPRDSScore_def (x y : ℝ) : nonPRDSScore x y = -x := by rfl

/-- `nonPRDSScore` is monotone in its second argument. -/
theorem nonPRDS_isMonotoneScore : IsMonotoneScore nonPRDSScore :=
  fun _ _ _ _ ↦ le_rfl

/-- Measurability of `Function.uncurry nonPRDSScore`. -/
theorem measurable_nonPRDSScore : Measurable (Function.uncurry nonPRDSScore) :=
  measurable_fst.neg

private lemma nonPRDSWeight_ae_eq_id : nonPRDSWeight =ᵐ[nonPRDSBaseX] id := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [nonPRDSWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.1.le, hx.2⟩ h), id_eq]

private lemma integrable_nonPRDSWeight : Integrable nonPRDSWeight nonPRDSBaseX := by
  refine Integrable.of_bound measurable_nonPRDSWeight.aestronglyMeasurable (3 / 2) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [nonPRDSWeight_def, Real.norm_eq_abs]
  split_ifs with hx
  · rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2
  · norm_num

instance isProbabilityMeasure_nonPRDSBaseXQ : IsProbabilityMeasure nonPRDSBaseXQ := by
  constructor
  rw [nonPRDSBaseXQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_eq : ∫ x, nonPRDSWeight x ∂nonPRDSBaseX = ∫ x, x ∂nonPRDSBaseX :=
    integral_congr_ae nonPRDSWeight_ae_eq_id
  have hint_one : ∫ x, nonPRDSWeight x ∂nonPRDSBaseX = 1 := by
    rw [hint_eq, nonPRDSBaseX_def,
      TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (1 / 2 : ℝ) < 3 / 2)]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_nonPRDSWeight
    (ae_of_all _ fun x ↦ (nonPRDSWeight_pos x).le), hint_one, ENNReal.ofReal_one]

/-- First-coordinate pushforward of `nonPRDSQ` is `nonPRDSBaseXQ`. -/
theorem map_fst_nonPRDSQ : nonPRDSQ.map Prod.fst = nonPRDSBaseXQ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, nonPRDSQ_def,
    withDensity_apply _ (measurable_fst hs), nonPRDSBaseXQ, withDensity_apply _ hs]
  have hpre : (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) = s ×ˢ (Set.univ : Set ℝ) := by ext z; simp
  have hf_meas : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (nonPRDSWeight z.1) :=
    (measurable_nonPRDSWeight.comp measurable_fst).ennreal_ofReal
  rw [hpre, nonPRDSP_def, setLIntegral_prod _ hf_meas.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp

instance isProbabilityMeasure_nonPRDSQ : IsProbabilityMeasure nonPRDSQ := by
  constructor
  have h := congrArg (fun m : Measure ℝ ↦ m Set.univ) map_fst_nonPRDSQ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  exact h.trans measure_univ

/-- The pair `(nonPRDSP, nonPRDSQ)` satisfies `IsCovariateShift` with weight `nonPRDSWeight`. -/
theorem nonPRDS_isCovariateShift : IsCovariateShift nonPRDSP nonPRDSQ nonPRDSWeight :=
  ⟨inferInstance, inferInstance, measurable_nonPRDSWeight, nonPRDSWeight_pos, rfl⟩

/-- Joint product probability space for `n = 2` calibration points, `m` test points, and `m`
uniform tie-breaking variables. -/
@[expose] noncomputable def nonPRDSMeasure (m : ℕ) :
    Measure ((Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) :=
  (Measure.pi fun _ : Fin 2 ↦ nonPRDSP).prod
    ((Measure.pi fun _ : Fin m ↦ nonPRDSQ).prod
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1))

/-- Definitional equality for `nonPRDSMeasure`. -/
theorem nonPRDSMeasure_def (m : ℕ) :
    nonPRDSMeasure m =
      (Measure.pi fun _ : Fin 2 ↦ nonPRDSP).prod
        ((Measure.pi fun _ : Fin m ↦ nonPRDSQ).prod
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1)) := by rfl

instance isProbabilityMeasure_nonPRDSMeasure (m : ℕ) :
    IsProbabilityMeasure (nonPRDSMeasure m) := by
  unfold nonPRDSMeasure
  infer_instance

/-- Weighted conformal p-values for the `n = 2` counterexample with threshold `c = 0`. -/
@[expose] noncomputable def nonPRDSPVal (m : ℕ)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) (j : Fin m) : ℝ :=
  randWeightedConformalPVal nonPRDSWeight nonPRDSScore ω.1 (ω.2.1 j).1 0 (ω.2.2 j)

/-- Definitional equality for `nonPRDSPVal`. -/
theorem nonPRDSPVal_def (m : ℕ)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) (j : Fin m) :
    nonPRDSPVal m ω j =
      randWeightedConformalPVal nonPRDSWeight nonPRDSScore ω.1 (ω.2.1 j).1 0 (ω.2.2 j) := by rfl

/-- Because `nonPRDSScore x y = -x` is independent of `y`, `nonPRDSPVal` coincides everywhere with
the oracle weighted conformal p-value. -/
theorem nonPRDSPVal_eq_oracle (m : ℕ)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) (j : Fin m) :
    nonPRDSPVal m ω j =
      oracleRandWeightedConformalPVal nonPRDSWeight nonPRDSScore ω.1 (ω.2.1 j) (ω.2.2 j) := by
  rfl

/-- Coordinate formula for the `n = 2` counterexample weighted conformal p-value. -/
noncomputable def nonPRDSCoordPVal (w₁ w₂ t u : ℝ) : ℝ :=
  ((if t < w₁ then nonPRDSWeight w₁ else 0) +
    (if t < w₂ then nonPRDSWeight w₂ else 0) +
    (nonPRDSWeight t +
      ((if t = w₁ then nonPRDSWeight w₁ else 0) +
       (if t = w₂ then nonPRDSWeight w₂ else 0))) * u) /
    (nonPRDSWeight w₁ + nonPRDSWeight w₂ + nonPRDSWeight t)

/-- Definitional equality for `nonPRDSCoordPVal`. -/
theorem nonPRDSCoordPVal_def (w₁ w₂ t u : ℝ) :
    nonPRDSCoordPVal w₁ w₂ t u =
      ((if t < w₁ then nonPRDSWeight w₁ else 0) +
        (if t < w₂ then nonPRDSWeight w₂ else 0) +
        (nonPRDSWeight t +
          ((if t = w₁ then nonPRDSWeight w₁ else 0) +
           (if t = w₂ then nonPRDSWeight w₂ else 0))) * u) /
        (nonPRDSWeight w₁ + nonPRDSWeight w₂ + nonPRDSWeight t) := by rfl

/-- Symmetry of `nonPRDSCoordPVal` in the two calibration covariates. -/
theorem nonPRDSCoordPVal_swap (w₁ w₂ t u : ℝ) :
    nonPRDSCoordPVal w₁ w₂ t u = nonPRDSCoordPVal w₂ w₁ t u := by
  simp only [nonPRDSCoordPVal_def]
  ring_nf

/-- Coordinate representation of `nonPRDSPVal`. -/
theorem nonPRDSPVal_eq_coordPVal (m : ℕ)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) (j : Fin m) :
    nonPRDSPVal m ω j =
      nonPRDSCoordPVal (ω.1 0).1 (ω.1 1).1 (ω.2.1 j).1 (ω.2.2 j) := by
  simp only [nonPRDSPVal_def, randWeightedConformalPVal_def, randWeightedPValFromScores_def,
    nonPRDSScore_def, nonPRDSCoordPVal_def, Fin.sum_univ_two]
  have hlt (a b : ℝ) : (-a < -b) ↔ (b < a) := neg_lt_neg_iff
  have heq (a b : ℝ) : (-a = -b) ↔ (b = a) := by
    constructor <;> intro h <;> linarith
  simp_rw [hlt, heq]

/-- Joint measurability of `nonPRDSCoordPVal`. -/
theorem measurable_nonPRDSCoordPVal :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ nonPRDSCoordPVal p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold nonPRDSCoordPVal
  have hw₁ : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ nonPRDSWeight p.1 :=
    measurable_nonPRDSWeight.comp measurable_fst
  have hw₂ : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ nonPRDSWeight p.2.1 :=
    measurable_nonPRDSWeight.comp (measurable_fst.comp measurable_snd)
  have ht : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ nonPRDSWeight p.2.2.1 :=
    measurable_nonPRDSWeight.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hu : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h₁ : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦
      if p.2.2.1 < p.1 then nonPRDSWeight p.1 else 0 :=
    Measurable.ite (measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_snd))
      measurable_fst) hw₁ measurable_const
  have h₂ : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦
      if p.2.2.1 < p.2.1 then nonPRDSWeight p.2.1 else 0 :=
    Measurable.ite (measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp measurable_snd)) hw₂ measurable_const
  have h₃ : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦
      if p.2.2.1 = p.1 then nonPRDSWeight p.1 else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd))
      measurable_fst) hw₁ measurable_const
  have h₄ : Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦
      if p.2.2.1 = p.2.1 then nonPRDSWeight p.2.1 else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp measurable_snd)) hw₂ measurable_const
  exact ((h₁.add h₂).add ((ht.add (h₃.add h₄)).mul hu)).div ((hw₁.add hw₂).add ht)

/-- Coordinatewise measurability of `nonPRDSPVal`. -/
theorem measurable_nonPRDSPVal_coord (m : ℕ) (j : Fin m) :
    Measurable fun ω ↦ nonPRDSPVal m ω j := by
  have h_eq : (fun ω ↦ nonPRDSPVal m ω j) =
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ nonPRDSCoordPVal p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
          ((ω.1 0).1, (ω.1 1).1, (ω.2.1 j).1, ω.2.2 j) :=
    funext fun ω ↦ nonPRDSPVal_eq_coordPVal m ω j
  rw [h_eq]
  refine measurable_nonPRDSCoordPVal.comp ?_
  have h0 : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦ (ω.1 0).1 :=
    measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)
  have h1 : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦ (ω.1 1).1 :=
    measurable_fst.comp ((measurable_pi_apply 1).comp measurable_fst)
  have ht : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦
      (ω.2.1 j).1 :=
    measurable_fst.comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have hu : Measurable fun ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ) ↦ ω.2.2 j :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  exact h0.prodMk (h1.prodMk (ht.prodMk hu))

/-- Joint measurability of `nonPRDSPVal`. -/
theorem measurable_nonPRDSPVal (m : ℕ) : Measurable (nonPRDSPVal m) :=
  measurable_pi_iff.mpr (measurable_nonPRDSPVal_coord m)

end Setup

/-! ### Section 2: Coordinate projections, marginals, and 4D density reduction -/

section MeasureReductions

/-- Standard uniform probability measure on `(0, 1]` used for counterexample tie-breaking. -/
noncomputable abbrev nonPRDSUnif01 : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 1

/-- Lebesgue restriction form of `nonPRDSBaseX`. -/
theorem nonPRDSBaseX_eq_volume_restrict :
    nonPRDSBaseX = volume.restrict (Set.Ioc (1 / 2 : ℝ) (3 / 2)) := by
  rw [nonPRDSBaseX_def, TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num

/-- Lebesgue restriction form of `nonPRDSUnif01`. -/
theorem nonPRDSUnif01_eq_volume_restrict :
    nonPRDSUnif01 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [nonPRDSUnif01, TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num

private lemma ae_Ioc_eq_Icc_zero_one :
    (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) 1 := by
  have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton 0
  filter_upwards [compl_mem_ae_iff.mpr h0] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩⟩

private lemma nonPRDSUnif01_eq_volume_restrict_Icc :
    nonPRDSUnif01 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [nonPRDSUnif01_eq_volume_restrict, Measure.restrict_congr_set ae_Ioc_eq_Icc_zero_one]

private lemma volume_restrict_Ioc_singleton_eq_zero (a b x : ℝ) :
    (volume.restrict (Set.Ioc a b)) {x} = 0 := by
  rw [Measure.restrict_apply (MeasurableSet.singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private lemma ae_ne_volume_restrict_Ioc (a b c : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), x ≠ c := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ x ≠ c} ⊆ {c} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    exact not_not.mp hx
  exact measure_mono_null hsub (volume_restrict_Ioc_singleton_eq_zero a b c)

/-- Real measure of `Set.Iic c` under `nonPRDSUnif01`. -/
theorem nonPRDSUnif01_real_Iic (c : ℝ) :
    nonPRDSUnif01.real (Set.Iic c) = max 0 (min 1 c) := by
  rw [Measure.real, nonPRDSUnif01_eq_volume_restrict, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic c ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (min 1 c) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    exact ⟨fun ⟨hc, h0, h1⟩ ↦ ⟨h0, h1, hc⟩, fun ⟨h0, h1, hc⟩ ↦ ⟨hc, h0, h1⟩⟩
  rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal', max_comm]

/-- Real measure of `Set.Ici c` under `nonPRDSUnif01`. -/
theorem nonPRDSUnif01_real_Ici (c : ℝ) :
    nonPRDSUnif01.real (Set.Ici c) = max 0 (min 1 (1 - c)) := by
  rw [Measure.real, nonPRDSUnif01_eq_volume_restrict, Measure.restrict_apply measurableSet_Ici]
  have hsub₁ : Set.Ioo (max 0 c) 1 ⊆ Set.Ici c ∩ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    simp only [Set.mem_Ioo, max_lt_iff] at hx
    exact ⟨hx.1.2.le, hx.1.1, hx.2.le⟩
  have hsub₂ : Set.Ici c ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (max 0 c) 1 := fun _ hx ↦
    ⟨max_le hx.2.1.le hx.1, hx.2.2⟩
  have hvol_eq : volume (Set.Ici c ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (1 - max 0 c) :=
    le_antisymm ((measure_mono hsub₂).trans_eq Real.volume_Icc)
      ((Real.volume_Ioo.symm).trans_le (measure_mono hsub₁))
  have hmin : (1 : ℝ) - max 0 c = min 1 (1 - c) := by
    rcases le_total 0 c with hc | hc <;> simp [hc]
  rw [hvol_eq, hmin, ENNReal.toReal_ofReal', max_comm]

private def nonPRDSOneProj (m : ℕ) (j : Fin m)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) :
    ((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ :=
  ((ω.1, ω.2.1 j), ω.2.2 j)

private lemma measurePreserving_nonPRDSOneProj (m : ℕ) (j : Fin m) :
    MeasurePreserving (nonPRDSOneProj m j) (nonPRDSMeasure m)
      (((Measure.pi fun _ : Fin 2 ↦ nonPRDSP).prod nonPRDSQ).prod nonPRDSUnif01) := by
  have h₁ := MeasurePreserving.id (Measure.pi fun _ : Fin 2 ↦ nonPRDSP)
  have h₂ := (measurePreserving_eval (fun _ : Fin m ↦ nonPRDSQ) j).prod
    (measurePreserving_eval (fun _ : Fin m ↦ nonPRDSUnif01) j)
  have hassoc := (measurePreserving_prodAssoc
    (Measure.pi fun _ : Fin 2 ↦ nonPRDSP) nonPRDSQ nonPRDSUnif01).symm
  exact hassoc.comp (h₁.prod h₂)

private lemma measurable_oracleNonPRDSCoord :
    Measurable fun p : ((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
      oracleRandWeightedConformalPVal nonPRDSWeight nonPRDSScore p.1.1 p.1.2 p.2 := by
  have h_eq : (fun p : ((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
      oracleRandWeightedConformalPVal nonPRDSWeight nonPRDSScore p.1.1 p.1.2 p.2) =
      fun p ↦ nonPRDSCoordPVal (p.1.1 0).1 (p.1.1 1).1 p.1.2.1 p.2 := by
    ext p
    have h := nonPRDSPVal_eq_coordPVal 1 (p.1.1, fun _ ↦ p.1.2, fun _ ↦ p.2) 0
    simpa [nonPRDSPVal_eq_oracle] using h
  rw [h_eq]
  have h0 : Measurable fun p : ((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ (p.1.1 0).1 :=
    measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst))
  have h1 : Measurable fun p : ((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ (p.1.1 1).1 :=
    measurable_fst.comp ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_fst))
  have h2 : Measurable fun p : ((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  exact measurable_nonPRDSCoordPVal.comp (h0.prodMk (h1.prodMk (h2.prodMk measurable_snd)))

/-- Exact marginal CDF of `nonPRDSPVal m · j` on `[0, 1]`. -/
theorem nonPRDS_prob_le (m : ℕ) (j : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j ≤ t} = t := by
  let S : Set (((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :=
    {p | oracleRandWeightedConformalPVal nonPRDSWeight nonPRDSScore p.1.1 p.1.2 p.2 ≤ t}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_oracleNonPRDSCoord measurable_const
  have hpre : {ω | nonPRDSPVal m ω j ≤ t} = nonPRDSOneProj m j ⁻¹' S := by
    ext ω
    simp [nonPRDSOneProj, S, nonPRDSPVal_eq_oracle]
  rw [hpre, (measurePreserving_nonPRDSOneProj m j).measureReal_preimage hS_meas.nullMeasurableSet,
    nonPRDSUnif01_eq_volume_restrict_Icc]
  exact measureReal_oracleRandWeightedConformalPVal_eq
    nonPRDS_isCovariateShift measurable_nonPRDSScore ht

/-- Each `nonPRDSPVal m · j` is atomless, so `{nonPRDSPVal m ω j = t}` has measure zero. -/
theorem nonPRDS_prob_eq_zero (m : ℕ) (j : Fin m) (t : ℝ) :
    (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j = t} = 0 := by
  let S : Set (((Fin 2 → ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :=
    {p | oracleRandWeightedConformalPVal nonPRDSWeight nonPRDSScore p.1.1 p.1.2 p.2 = t}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun measurable_oracleNonPRDSCoord measurable_const
  have hpre : {ω | nonPRDSPVal m ω j = t} = nonPRDSOneProj m j ⁻¹' S := by
    ext ω
    simp [nonPRDSOneProj, S, nonPRDSPVal_eq_oracle]
  rw [hpre, (measurePreserving_nonPRDSOneProj m j).measureReal_preimage hS_meas.nullMeasurableSet,
    Measure.real]
  have h_zero : (((Measure.pi fun _ : Fin 2 ↦ nonPRDSP).prod nonPRDSQ).prod nonPRDSUnif01) S =
      0 := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun d ↦ ?_)
    let a : ℝ := ∑ i : Fin 2, if nonPRDSScore (d.1 i).1 (d.1 i).2 <
        nonPRDSScore d.2.1 d.2.2 then nonPRDSWeight (d.1 i).1 else 0
    let b : ℝ := nonPRDSWeight d.2.1 + ∑ i : Fin 2,
      if nonPRDSScore (d.1 i).1 (d.1 i).2 = nonPRDSScore d.2.1 d.2.2
      then nonPRDSWeight (d.1 i).1 else 0
    let den : ℝ := (∑ i : Fin 2, nonPRDSWeight (d.1 i).1) + nonPRDSWeight d.2.1
    have hb_pos : 0 < b := by
      have h1 := nonPRDSWeight_pos d.2.1
      have h2 : 0 ≤ ∑ i : Fin 2, if nonPRDSScore (d.1 i).1 (d.1 i).2 =
          nonPRDSScore d.2.1 d.2.2 then nonPRDSWeight (d.1 i).1 else 0 :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(nonPRDSWeight_pos _).le, le_rfl]
      linarith
    have hden_pos : 0 < den := by
      have h1 : 0 ≤ ∑ i : Fin 2, nonPRDSWeight (d.1 i).1 :=
        Finset.sum_nonneg fun i _ ↦ (nonPRDSWeight_pos _).le
      linarith [nonPRDSWeight_pos d.2.1]
    have hsub : Prod.mk d ⁻¹' S ⊆ {(t * den - a) / b} := by
      intro u hu
      rw [Set.mem_preimage] at hu
      dsimp only [S] at hu
      rw [Set.mem_ofPred_eq] at hu
      rw [oracleRandWeightedConformalPVal_def, randWeightedConformalPVal_def,
        randWeightedPValFromScores_def] at hu
      change (a + b * u) / den = t at hu
      rw [div_eq_iff hden_pos.ne'] at hu
      rw [Set.mem_singleton_iff]
      field_simp [hb_pos.ne']
      linarith
    exact measure_mono_null hsub (volume_restrict_Ioc_singleton_eq_zero 0 1 ((t * den - a) / b) |>
      fun h ↦ by rwa [nonPRDSUnif01_eq_volume_restrict])
  simp [h_zero]

/-- Exact upper-tail probability `ℙ(p_j ≥ t) = 1 - t` for `t ∈ [0, 1]`. -/
theorem nonPRDS_prob_ge (m : ℕ) (j : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (nonPRDSMeasure m).real {ω | t ≤ nonPRDSPVal m ω j} = 1 - t := by
  have hmeas_lt : MeasurableSet {ω | nonPRDSPVal m ω j < t} :=
    measurableSet_lt (measurable_nonPRDSPVal_coord m j) measurable_const
  have hmeas_eq : MeasurableSet {ω | nonPRDSPVal m ω j = t} :=
    measurableSet_eq_fun (measurable_nonPRDSPVal_coord m j) measurable_const
  have hdisj : Disjoint {ω | nonPRDSPVal m ω j < t} {ω | nonPRDSPVal m ω j = t} :=
    Set.disjoint_left.mpr fun _ hlt heq ↦ by
      rw [Set.mem_ofPred_eq] at hlt heq
      exact hlt.ne heq
  have hunion : {ω | nonPRDSPVal m ω j ≤ t} =
      {ω | nonPRDSPVal m ω j < t} ∪ {ω | nonPRDSPVal m ω j = t} := by
    ext ω
    simp [le_iff_lt_or_eq]
  have hlt_prob : (nonPRDSMeasure m).real {ω | nonPRDSPVal m ω j < t} = t := by
    have hadd := measureReal_union (μ := nonPRDSMeasure m) hdisj hmeas_eq
    rw [← hunion, nonPRDS_prob_le m j ht, nonPRDS_prob_eq_zero m j t, add_zero] at hadd
    exact hadd.symm
  have hcompl : {ω | t ≤ nonPRDSPVal m ω j} = {ω | nonPRDSPVal m ω j < t}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, measureReal_compl hmeas_lt, probReal_univ, hlt_prob]

/-- Reduced 6-dimensional product measure `(W₁, W₂, T₁, T₂, U₁, U₂)` for two distinct test indices
in the `n = 2` counterexample. -/
@[expose] noncomputable def nonPRDSProd6 : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  nonPRDSBaseX.prod
    (nonPRDSBaseX.prod
      (nonPRDSBaseXQ.prod (nonPRDSBaseXQ.prod (nonPRDSUnif01.prod nonPRDSUnif01))))

/-- Definitional equality for `nonPRDSProd6`. -/
theorem nonPRDSProd6_def :
    nonPRDSProd6 = nonPRDSBaseX.prod
      (nonPRDSBaseX.prod
        (nonPRDSBaseXQ.prod (nonPRDSBaseXQ.prod (nonPRDSUnif01.prod nonPRDSUnif01)))) := by rfl

/-- Projection from the full counterexample probability space onto `(W₁, W₂, T_{j₁}, T_{j₂}, U_{j₁},
U_{j₂})`. -/
@[expose] def nonPRDSPairProj (m : ℕ) (j₁ j₂ : Fin m)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((ω.1 0).1, (ω.1 1).1, (ω.2.1 j₁).1, (ω.2.1 j₂).1, ω.2.2 j₁, ω.2.2 j₂)

/-- Definitional equality for `nonPRDSPairProj`. -/
theorem nonPRDSPairProj_def (m : ℕ) (j₁ j₂ : Fin m)
    (ω : (Fin 2 → ℝ × ℝ) × (Fin m → ℝ × ℝ) × (Fin m → ℝ)) :
    nonPRDSPairProj m j₁ j₂ ω =
      ((ω.1 0).1, (ω.1 1).1, (ω.2.1 j₁).1, (ω.2.1 j₂).1, ω.2.2 j₁, ω.2.2 j₂) := by rfl

/-- `nonPRDSPairProj m j₁ j₂` is measure-preserving onto `nonPRDSProd6` whenever `j₁ ≠ j₂`. -/
theorem measurePreserving_nonPRDSPairProj (m : ℕ) {j₁ j₂ : Fin m} (hjne : j₁ ≠ j₂) :
    MeasurePreserving (nonPRDSPairProj m j₁ j₂) (nonPRDSMeasure m) nonPRDSProd6 := by
  have hfstP : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) nonPRDSP nonPRDSBaseX :=
    measurePreserving_fst
  have hcal : MeasurePreserving (fun ω₁ : Fin 2 → ℝ × ℝ ↦ ((ω₁ 0).1, (ω₁ 1).1))
      (Measure.pi fun _ : Fin 2 ↦ nonPRDSP) (nonPRDSBaseX.prod nonPRDSBaseX) :=
    (hfstP.prod hfstP).comp (measurePreserving_finTwoArrow nonPRDSP)
  have hfstQ : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) nonPRDSQ nonPRDSBaseXQ :=
    ⟨measurable_fst, map_fst_nonPRDSQ⟩
  have htestX : MeasurePreserving (fun ω₂₁ : Fin m → ℝ × ℝ ↦ ((ω₂₁ j₁).1, (ω₂₁ j₂).1))
      (Measure.pi fun _ : Fin m ↦ nonPRDSQ) (nonPRDSBaseXQ.prod nonPRDSBaseXQ) :=
    (hfstQ.prod hfstQ).comp (TauCeti.measurePreserving_eval_pair (fun _ : Fin m ↦ nonPRDSQ) hjne)
  have htestU : MeasurePreserving (fun ω₂₂ : Fin m → ℝ ↦ (ω₂₂ j₁, ω₂₂ j₂))
      (Measure.pi fun _ : Fin m ↦ nonPRDSUnif01) (nonPRDSUnif01.prod nonPRDSUnif01) :=
    TauCeti.measurePreserving_eval_pair _ hjne
  have hnested := hcal.prod (htestX.prod htestU)
  have hassoc1 := measurePreserving_prodAssoc nonPRDSBaseX nonPRDSBaseX
    ((nonPRDSBaseXQ.prod nonPRDSBaseXQ).prod (nonPRDSUnif01.prod nonPRDSUnif01))
  have hassoc2 := (MeasurePreserving.id nonPRDSBaseX).prod
    ((MeasurePreserving.id nonPRDSBaseX).prod
      (measurePreserving_prodAssoc nonPRDSBaseXQ nonPRDSBaseXQ
        (nonPRDSUnif01.prod nonPRDSUnif01)))
  exact (hassoc2.comp hassoc1).comp hnested

/-- Reduction of `nonPRDSProd6.real {Q₁ ∧ Q₂}` to a 4-dimensional Lebesgue `lintegral` over
`(t₁, t₂, w₂, w₁) ∈ (1/2, 3/2]^4`. -/
theorem nonPRDSProd6_real_inter_eq_lintegral4
    {Q₁ Q₂ : ℝ → ℝ → ℝ → ℝ → Prop}
    (hQ₁ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2})
    (hQ₂ : MeasurableSet {p : ℝ × ℝ × ℝ × ℝ | Q₂ p.1 p.2.1 p.2.2.1 p.2.2.2})
    {g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hg_eq : ∀ w₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2), ∀ w₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
      ∀ t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2), ∀ t₂ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2),
      w₁ ≠ w₂ → t₁ ≠ w₁ → t₁ ≠ w₂ → t₂ ≠ w₁ → t₂ ≠ w₂ → t₁ ≠ t₂ →
      t₁ * t₂ *
        (nonPRDSUnif01.real {u₁ | Q₁ w₁ w₂ t₁ u₁} * nonPRDSUnif01.real {u₂ | Q₂ w₁ w₂ t₂ u₂}) =
        g t₁ t₂ w₂ w₁) :
    nonPRDSProd6.real
        {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
          Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2} =
      (∫⁻ t₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
            ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
              ENNReal.ofReal (g t₁ t₂ w₂ w₁)).toReal := by
  let F₁ : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ∫⁻ u₁, ({q : ℝ × ℝ × ℝ × ℝ | Q₁ q.1 q.2.1 q.2.2.1 q.2.2.2}).indicator 1
      (p.1, p.2.1, p.2.2, u₁) ∂nonPRDSUnif01
  let F₂ : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ∫⁻ u₂, ({q : ℝ × ℝ × ℝ × ℝ | Q₂ q.1 q.2.1 q.2.2.1 q.2.2.2}).indicator 1
      (p.1, p.2.1, p.2.2, u₂) ∂nonPRDSUnif01
  have hF₁_meas : Measurable F₁ := by
    have hmap : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    exact ((measurable_const.indicator hQ₁).comp hmap).lintegral_prod_right'
  have hF₂_meas : Measurable F₂ := by
    have hmap : Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    exact ((measurable_const.indicator hQ₂).comp hmap).lintegral_prod_right'
  have hF₁_val (w₁ w₂ t₁ : ℝ) : F₁ (w₁, w₂, t₁) = nonPRDSUnif01 {u₁ | Q₁ w₁ w₂ t₁ u₁} := by
    have hs : MeasurableSet {u₁ | Q₁ w₁ w₂ t₁ u₁} :=
      hQ₁.preimage (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        measurable_id)))
    have h_eq : (fun u₁ ↦ ({q : ℝ × ℝ × ℝ × ℝ | Q₁ q.1 q.2.1 q.2.2.1 q.2.2.2}).indicator
        (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (w₁, w₂, t₁, u₁)) =
        {u₁ | Q₁ w₁ w₂ t₁ u₁}.indicator 1 := by
      ext u₁
      simp [Set.indicator]
    change (∫⁻ u₁, ({q : ℝ × ℝ × ℝ × ℝ | Q₁ q.1 q.2.1 q.2.2.1 q.2.2.2}).indicator 1
      (w₁, w₂, t₁, u₁) ∂nonPRDSUnif01) = nonPRDSUnif01 {u₁ | Q₁ w₁ w₂ t₁ u₁}
    rw [h_eq, lintegral_indicator_one hs]
  have hF₂_val (w₁ w₂ t₂ : ℝ) : F₂ (w₁, w₂, t₂) = nonPRDSUnif01 {u₂ | Q₂ w₁ w₂ t₂ u₂} := by
    have hs : MeasurableSet {u₂ | Q₂ w₁ w₂ t₂ u₂} :=
      hQ₂.preimage (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        measurable_id)))
    have h_eq : (fun u₂ ↦ ({q : ℝ × ℝ × ℝ × ℝ | Q₂ q.1 q.2.1 q.2.2.1 q.2.2.2}).indicator
        (1 : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞) (w₁, w₂, t₂, u₂)) =
        {u₂ | Q₂ w₁ w₂ t₂ u₂}.indicator 1 := by
      ext u₂
      simp [Set.indicator]
    change (∫⁻ u₂, ({q : ℝ × ℝ × ℝ × ℝ | Q₂ q.1 q.2.1 q.2.2.1 q.2.2.2}).indicator 1
      (w₁, w₂, t₂, u₂) ∂nonPRDSUnif01) = nonPRDSUnif01 {u₂ | Q₂ w₁ w₂ t₂ u₂}
    rw [h_eq, lintegral_indicator_one hs]
  let E : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {p | Q₁ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 ∧ Q₂ p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2}
  have hE_meas : MeasurableSet E := by
    have h1 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.2) := by fun_prop
    exact (hQ₁.preimage h1).inter (hQ₂.preimage h2)
  let K : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (nonPRDSWeight q.2.2.1) * ENNReal.ofReal (nonPRDSWeight q.2.2.2) *
      (F₁ (q.1, q.2.1, q.2.2.1) * F₂ (q.1, q.2.1, q.2.2.2))
  have hK_meas : Measurable K := by
    have hw₁ : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal (nonPRDSWeight q.2.2.1) :=
      (measurable_nonPRDSWeight.comp (measurable_fst.comp (measurable_snd.comp
        measurable_snd))).ennreal_ofReal
    have hw₂ : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal (nonPRDSWeight q.2.2.2) :=
      (measurable_nonPRDSWeight.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd))).ennreal_ofReal
    have hf₁ : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ F₁ (q.1, q.2.1, q.2.2.1) :=
      hF₁_meas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have hf₂ : Measurable fun q : ℝ × ℝ × ℝ × ℝ ↦ F₂ (q.1, q.2.1, q.2.2.2) :=
      hF₂_meas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    exact (hw₁.mul hw₂).mul (hf₁.mul hf₂)
  have hprod6_eq : nonPRDSProd6 E =
      ∫⁻ w₁, ∫⁻ w₂, ∫⁻ t₁, ∫⁻ t₂, K (w₁, w₂, t₁, t₂)
        ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX := by
    have hE_1 : nonPRDSProd6 E =
        ∫⁻ w₁, ∫⁻ w₂, ∫⁻ t₁, ∫⁻ t₂, F₁ (w₁, w₂, t₁) * F₂ (w₁, w₂, t₂)
          ∂nonPRDSBaseXQ ∂nonPRDSBaseXQ ∂nonPRDSBaseX ∂nonPRDSBaseX := by
      rw [nonPRDSProd6, Measure.prod_apply hE_meas]
      refine lintegral_congr fun w₁ ↦ ?_
      have hE_w₁ : MeasurableSet (Prod.mk w₁ ⁻¹' E) :=
        hE_meas.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply hE_w₁]
      refine lintegral_congr fun w₂ ↦ ?_
      have hE_w₂ : MeasurableSet (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' E)) :=
        hE_w₁.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply hE_w₂]
      refine lintegral_congr fun t₁ ↦ ?_
      have hE_t₁ : MeasurableSet (Prod.mk t₁ ⁻¹' (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' E))) :=
        hE_w₂.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply hE_t₁]
      refine lintegral_congr fun t₂ ↦ ?_
      have hbox : Prod.mk t₂ ⁻¹' (Prod.mk t₁ ⁻¹' (Prod.mk w₂ ⁻¹' (Prod.mk w₁ ⁻¹' E))) =
          {u₁ | Q₁ w₁ w₂ t₁ u₁} ×ˢ {u₂ | Q₂ w₁ w₂ t₂ u₂} := by
        ext ⟨u₁, u₂⟩
        simp [E]
      rw [hbox, Measure.prod_prod, hF₁_val, hF₂_val]
    rw [hE_1]
    refine lintegral_congr fun w₁ ↦ lintegral_congr fun w₂ ↦ ?_
    have h_in1 (t₁ : ℝ) :
        (∫⁻ t₂, F₁ (w₁, w₂, t₁) * F₂ (w₁, w₂, t₂) ∂nonPRDSBaseXQ) =
        ∫⁻ t₂, ENNReal.ofReal (nonPRDSWeight t₂) * (F₁ (w₁, w₂, t₁) * F₂ (w₁, w₂, t₂))
          ∂nonPRDSBaseX := by
      rw [nonPRDSBaseXQ]
      refine lintegral_withDensity_eq_lintegral_mul nonPRDSBaseX
        (measurable_nonPRDSWeight.ennreal_ofReal) ?_
      exact measurable_const.mul (hF₂_meas.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    simp_rw [h_in1]
    have h_meas_out : Measurable fun t₁ : ℝ ↦
        ∫⁻ t₂, ENNReal.ofReal (nonPRDSWeight t₂) * (F₁ (w₁, w₂, t₁) * F₂ (w₁, w₂, t₂))
          ∂nonPRDSBaseX := by
      have hm : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (nonPRDSWeight p.2) * (F₁ (w₁, w₂, p.1) * F₂ (w₁, w₂, p.2)) :=
        (measurable_nonPRDSWeight.comp measurable_snd).ennreal_ofReal.mul
          ((hF₁_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
            (hF₂_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
      exact hm.lintegral_prod_right'
    rw [nonPRDSBaseXQ, lintegral_withDensity_eq_lintegral_mul nonPRDSBaseX
      (measurable_nonPRDSWeight.ennreal_ofReal) h_meas_out]
    refine lintegral_congr fun t₁ ↦ ?_
    dsimp only [Pi.mul_apply]
    have h_in2 : Measurable fun t₂ : ℝ ↦
        ENNReal.ofReal (nonPRDSWeight t₂) * (F₁ (w₁, w₂, t₁) * F₂ (w₁, w₂, t₂)) :=
      (measurable_nonPRDSWeight.ennreal_ofReal).mul (measurable_const.mul
        (hF₂_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    rw [← lintegral_const_mul _ h_in2]
    refine lintegral_congr fun t₂ ↦ ?_
    simp only [K]
    ring
  have hswap1 :
      (∫⁻ w₁, ∫⁻ w₂, ∫⁻ t₁, ∫⁻ t₂, K (w₁, w₂, t₁, t₂)
        ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX) =
      ∫⁻ t₁, ∫⁻ t₂, ∫⁻ w₂, ∫⁻ w₁, K (w₁, w₂, t₁, t₂)
        ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX := by
    have h_w2_t1 (w₁ : ℝ) :
        (∫⁻ w₂, ∫⁻ t₁, ∫⁻ t₂, K (w₁, w₂, t₁, t₂)
          ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX) =
        ∫⁻ t₁, ∫⁻ w₂, ∫⁻ t₂, K (w₁, w₂, t₁, t₂)
          ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX := by
      refine lintegral_lintegral_swap ?_
      have hm : Measurable fun p : (ℝ × ℝ) × ℝ ↦ K (w₁, p.1.1, p.1.2, p.2) :=
        hK_meas.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact hm.lintegral_prod_right'.aemeasurable
    simp_rw [h_w2_t1]
    have h_w1_t1 :
        (∫⁻ w₁, ∫⁻ t₁, ∫⁻ w₂, ∫⁻ t₂, K (w₁, w₂, t₁, t₂)
          ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX) =
        ∫⁻ t₁, ∫⁻ w₁, ∫⁻ w₂, ∫⁻ t₂, K (w₁, w₂, t₁, t₂)
          ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX := by
      refine lintegral_lintegral_swap ?_
      have hm1 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ K (p.1.1.1, p.1.2, p.1.1.2, p.2) :=
        hK_meas.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
      exact hm1.lintegral_prod_right'.lintegral_prod_right'.aemeasurable
    rw [h_w1_t1]
    refine lintegral_congr fun t₁ ↦ ?_
    have h_w2_t2 (w₁ : ℝ) :
        (∫⁻ w₂, ∫⁻ t₂, K (w₁, w₂, t₁, t₂) ∂nonPRDSBaseX ∂nonPRDSBaseX) =
        ∫⁻ t₂, ∫⁻ w₂, K (w₁, w₂, t₁, t₂) ∂nonPRDSBaseX ∂nonPRDSBaseX := by
      refine lintegral_lintegral_swap ?_
      exact (hK_meas.comp (measurable_const.prodMk (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd)))).aemeasurable
    simp_rw [h_w2_t2]
    have h_w1_t2 :
        (∫⁻ w₁, ∫⁻ t₂, ∫⁻ w₂, K (w₁, w₂, t₁, t₂)
          ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX) =
        ∫⁻ t₂, ∫⁻ w₁, ∫⁻ w₂, K (w₁, w₂, t₁, t₂)
          ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX := by
      refine lintegral_lintegral_swap ?_
      have hm2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ K (p.1.1, p.2, t₁, p.1.2) :=
        hK_meas.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk
          (measurable_const.prodMk (measurable_snd.comp measurable_fst))))
      exact hm2.lintegral_prod_right'.aemeasurable
    rw [h_w1_t2]
    refine lintegral_congr fun t₂ ↦ lintegral_lintegral_swap ?_
    exact (hK_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk
      (measurable_const.prodMk measurable_const)))).aemeasurable
  have hae_K :
      (∫⁻ t₁, ∫⁻ t₂, ∫⁻ w₂, ∫⁻ w₁, K (w₁, w₂, t₁, t₂)
        ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX ∂nonPRDSBaseX) =
      ∫⁻ t₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
        ∫⁻ t₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
          ∫⁻ w₂ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
            ∫⁻ w₁ in Set.Ioc (1 / 2 : ℝ) (3 / 2),
              ENNReal.ofReal (g t₁ t₂ w₂ w₁) := by
    rw [nonPRDSBaseX_eq_volume_restrict]
    have hm_t1 : ∀ᵐ t₁ ∂(volume.restrict (Set.Ioc (1 / 2 : ℝ) (3 / 2))),
        t₁ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) :=
      ae_restrict_mem measurableSet_Ioc
    refine lintegral_congr_ae ?_
    filter_upwards [hm_t1] with t₁ ht₁
    have hm_t2 := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1 / 2 : ℝ)) (b := 3 / 2))
    have hne_t2_t1 := ae_ne_volume_restrict_Ioc (1 / 2 : ℝ) (3 / 2) t₁
    refine lintegral_congr_ae ?_
    filter_upwards [hm_t2, hne_t2_t1] with t₂ ht₂ ht21
    have hm_w2 := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1 / 2 : ℝ)) (b := 3 / 2))
    have hne_w2_t1 := ae_ne_volume_restrict_Ioc (1 / 2 : ℝ) (3 / 2) t₁
    have hne_w2_t2 := ae_ne_volume_restrict_Ioc (1 / 2 : ℝ) (3 / 2) t₂
    refine lintegral_congr_ae ?_
    filter_upwards [hm_w2, hne_w2_t1, hne_w2_t2] with w₂ hw₂ hw2t1 hw2t2
    have hm_w1 := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1 / 2 : ℝ)) (b := 3 / 2))
    have hne_w1_w2 := ae_ne_volume_restrict_Ioc (1 / 2 : ℝ) (3 / 2) w₂
    have hne_w1_t1 := ae_ne_volume_restrict_Ioc (1 / 2 : ℝ) (3 / 2) t₁
    have hne_w1_t2 := ae_ne_volume_restrict_Ioc (1 / 2 : ℝ) (3 / 2) t₂
    refine lintegral_congr_ae ?_
    filter_upwards [hm_w1, hne_w1_w2, hne_w1_t1, hne_w1_t2] with w₁ hw₁ hw12 hw1t1 hw1t2
    have hw_t1 : nonPRDSWeight t₁ = t₁ := by
      rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht₁.1.le, ht₁.2⟩ h]
    have hw_t2 : nonPRDSWeight t₂ = t₂ := by
      rw [nonPRDSWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht₂.1.le, ht₂.2⟩ h]
    have ht1_pos : (0 : ℝ) ≤ t₁ := by linarith [ht₁.1]
    have ht2_pos : (0 : ℝ) ≤ t₂ := by linarith [ht₂.1]
    have hF1 : F₁ (w₁, w₂, t₁) =
        ENNReal.ofReal (nonPRDSUnif01.real {u₁ | Q₁ w₁ w₂ t₁ u₁}) := by
      rw [hF₁_val, Measure.real, ENNReal.ofReal_toReal (measure_ne_top nonPRDSUnif01 _)]
    have hF2 : F₂ (w₁, w₂, t₂) =
        ENNReal.ofReal (nonPRDSUnif01.real {u₂ | Q₂ w₁ w₂ t₂ u₂}) := by
      rw [hF₂_val, Measure.real, ENNReal.ofReal_toReal (measure_ne_top nonPRDSUnif01 _)]
    simp only [K, hw_t1, hw_t2, hF1, hF2]
    rw [← ENNReal.ofReal_mul ht1_pos,
      ← ENNReal.ofReal_mul measureReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ht1_pos ht2_pos),
      hg_eq w₁ hw₁ w₂ hw₂ t₁ ht₁ t₂ ht₂ hw12 hw1t1.symm hw2t1.symm hw1t2.symm hw2t2.symm
        ht21.symm]
  rw [Measure.real, hprod6_eq, hswap1, hae_K]

end MeasureReductions

end Papers.arxiv_2307_09291
