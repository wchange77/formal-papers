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

public import Papers.arxiv_2112_09771.ExclusionAttack
public import Papers.arxiv_2112_09771.ConditionalIndependence

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.ConditionalProbability

/-!
# Single-Application Privacy Leakage over Dependent Attributes in OSDPRR

Formalizes the single-application posterior probability ratio results from `arXiv:2112.09771v1`
(`main.tex`, lines 24–135):

1. **Single-attribute OSDPRR posterior ratio**:
   `osdprr_posterior_ratio_weak`, `osdprr_posterior_ratio`,
   `osdprr_posterior_ratio_osdprrSingleMeasure`, `osdprr_posterior_ratio_osdprrPiMeasure`,
   `IsOSDPRRRepeated.allSuppressed_weak`, `osdprr_repeated_posterior_ratio`,
   `osdprr_repeated_posterior_ratio_osdprrRepeatedMeasure`, and
   `osdprr_release_prob_sign_counterexample`.
2. **Cross-attribute posterior ratio under suppression**:
   `condSensZeroProb`, `condSensOneProb`, `suppressionLeakageFactor`, `releaseLeakageFactor`,
   `dependent_posterior_ratio_suppressed`, `dependent_posterior_ratio_suppressed_osdprrPiMeasure`,
   `suppressionLeakageFactor_zero`, `suppressionLeakageFactor_of_eq`,
   `suppressionLeakageFactor_of_indepFun`, and `tendsto_suppressionLeakageFactor_atTop`.
3. **Multi-query composition under suppression**:
   `dependent_repeated_posterior_ratio_suppressed` and
   `dependent_repeated_posterior_ratio_suppressed_osdprrPiRepeatedMeasure`.
4. **Cross-attribute posterior ratio under release**:
   `dependent_posterior_ratio_released` and `dependent_posterior_ratio_released_osdprrPiMeasure`.

## Main declarations

- `Papers.arxiv_2112_09771.osdprr_posterior_ratio_weak`, `osdprr_posterior_ratio`,
  `osdprr_posterior_ratio_osdprrSingleMeasure`, `osdprr_posterior_ratio_osdprrPiMeasure`,
  `IsOSDPRRRepeated.allSuppressed_weak`, `osdprr_repeated_posterior_ratio`,
  `osdprr_repeated_posterior_ratio_osdprrRepeatedMeasure`,
  `osdprr_release_prob_sign_counterexample`.
- `Papers.arxiv_2112_09771.condSensZeroProb`, `condSensOneProb`, `suppressionLeakageFactor`,
  `releaseLeakageFactor`, `dependent_posterior_ratio_suppressed`,
  `dependent_posterior_ratio_suppressed_osdprrPiMeasure`, `suppressionLeakageFactor_zero`,
  `suppressionLeakageFactor_of_eq`, `suppressionLeakageFactor_of_indepFun`,
  `tendsto_suppressionLeakageFactor_atTop`.
- `Papers.arxiv_2112_09771.dependent_repeated_posterior_ratio_suppressed`,
  `dependent_repeated_posterior_ratio_suppressed_osdprrPiRepeatedMeasure`.
- `Papers.arxiv_2112_09771.dependent_posterior_ratio_released`,
  `dependent_posterior_ratio_released_osdprrPiMeasure`.

## Source correspondence

- `main.tex` (`\label{sec:main}`, lines 24–135):
  - Theorem 1 (`\label{eq:poterior}`, lines 24–35):
    `osdprr_posterior_ratio_weak`, `osdprr_posterior_ratio`,
    `osdprr_posterior_ratio_osdprrSingleMeasure`, `osdprr_posterior_ratio_osdprrPiMeasure`,
    `osdprr_repeated_posterior_ratio`, `osdprr_repeated_posterior_ratio_osdprrRepeatedMeasure`.
  - Theorem 2 & observations (`\label{thm:main}`,
    lines 63–97): `condSensZeroProb`, `condSensOneProb`, `suppressionLeakageFactor`,
    `dependent_posterior_ratio_suppressed`, `dependent_posterior_ratio_suppressed_osdprrPiMeasure`,
    `suppressionLeakageFactor_zero`, `suppressionLeakageFactor_of_eq`,
    `suppressionLeakageFactor_of_indepFun`, `tendsto_suppressionLeakageFactor_atTop`.
  - Corollary 1 (`\label{cor:composition}`, lines 101–109):
    `dependent_repeated_posterior_ratio_suppressed`,
    `dependent_repeated_posterior_ratio_suppressed_osdprrPiRepeatedMeasure`.
  - Theorem 3 (`\label{thm:released}`, lines 112–131): `releaseLeakageFactor`,
    `dependent_posterior_ratio_released`, `dependent_posterior_ratio_released_osdprrPiMeasure`.

## Formalization Notes

- `main.tex` line 34 states in prose that a non-sensitive record $r_i$ is released with
  probability $1 - e^{\epsilon_i}$; for every $\epsilon_i > 0$, $1 - e^{\epsilon_i} < 0$, whereas
  the OSDPRR non-sensitive release probability is $1 - e^{-\epsilon_i} > 0$
  (`osdprr_release_prob_sign_counterexample`).

All results in this module rely strictly on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2112_09771

/-! ### Single-attribute OSDPRR posterior ratio -/

section SingleAttributeOSDPRR

/-- Single-query OSDPRR posterior probability ratio for $\epsilon \ge 0$ under
`IsOSDPRRMechanismWeak`: when $\mu(X = 1) \neq 0$,
$\frac{\mu[\mid M = 0](X = 0)}{\mu[\mid M = 0](X = 1)} = e^\epsilon \frac{\mu(X = 0)}{\mu(X = 1)}$.
-/
theorem osdprr_posterior_ratio_weak {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X M : Ω → Fin 2} {ε : ℝ}
    (h : IsOSDPRRMechanismWeak μ X M ε) (hX1 : μ (X ⁻¹' {1}) ≠ 0) :
    (μ[|M ⁻¹' {0}]).real (X ⁻¹' {0}) / (μ[|M ⁻¹' {0}]).real (X ⁻¹' {1}) =
      Real.exp ε * (μ.real (X ⁻¹' {0}) / μ.real (X ⁻¹' {1})) := by
  have hmM0 : MeasurableSet (M ⁻¹' {0}) := h.measurable_M (measurableSet_singleton 0)
  have hX1_pos : 0 < μ.real (X ⁻¹' {1}) := ENNReal.toReal_pos hX1 (measure_ne_top μ _)
  have hM0_pos : 0 < μ.real (M ⁻¹' {0}) := by
    rw [h.measureReal_M_zero]
    have hX0_nn : 0 ≤ μ.real (X ⁻¹' {0}) := measureReal_nonneg
    have hexp_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    positivity
  have hc0 : (μ[|M ⁻¹' {0}]).real (X ⁻¹' {0}) = (μ.real (M ⁻¹' {0}))⁻¹ * μ.real (X ⁻¹' {0}) := by
    rw [Measure.real, cond_apply hmM0, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← Measure.real, ← Measure.real, h.measureReal_zero_zero]
  have hc1 : (μ[|M ⁻¹' {0}]).real (X ⁻¹' {1}) =
      (μ.real (M ⁻¹' {0}))⁻¹ * (Real.exp (-ε) * μ.real (X ⁻¹' {1})) := by
    rw [Measure.real, cond_apply hmM0, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← Measure.real, ← Measure.real, h.measureReal_one_zero]
  rw [hc0, hc1, Real.exp_neg]
  have hM0_ne : μ.real (M ⁻¹' {0}) ≠ 0 := hM0_pos.ne'
  have hX1_ne : μ.real (X ⁻¹' {1}) ≠ 0 := hX1_pos.ne'
  have hexp_ne : Real.exp ε ≠ 0 := (Real.exp_pos ε).ne'
  field_simp

/-- Single-query OSDPRR posterior probability ratio under `IsOSDPRRMechanism`. -/
theorem osdprr_posterior_ratio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X M : Ω → Fin 2} {ε : ℝ}
    (h : IsOSDPRRMechanism μ X M ε) (hX1 : μ (X ⁻¹' {1}) ≠ 0) :
    (μ[|M ⁻¹' {0}]).real (X ⁻¹' {0}) / (μ[|M ⁻¹' {0}]).real (X ⁻¹' {1}) =
      Real.exp ε * (μ.real (X ⁻¹' {0}) / μ.real (X ⁻¹' {1})) :=
  osdprr_posterior_ratio_weak h.weak hX1

/-- If `Mseq` consists of `n` conditionally mutually independent OSDPRR($\epsilon$) queries given
`X`, then `fun ω ↦ allSuppressedIndicator (Mseq ω)` satisfies `IsOSDPRRMechanismWeak` with
parameter `n * ε`. -/
theorem IsOSDPRRRepeated.allSuppressed_weak {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {X : Ω → Fin 2} {Mseq : Ω → Fin n → Fin 2} {ε : ℝ}
    (h : IsOSDPRRRepeated μ X Mseq ε) :
    IsOSDPRRMechanismWeak μ X (fun ω ↦ allSuppressedIndicator (Mseq ω)) ((n : ℝ) * ε) := by
  rw [isOSDPRRRepeated_def] at h
  rcases h with ⟨hε, hX, hM, hcind⟩
  rw [isCondMutIndepGiven_def] at hcind
  rw [isOSDPRRMechanismWeak_def]
  have hall_meas : Measurable (fun ω ↦ allSuppressedIndicator (Mseq ω)) :=
    (measurable_allSuppressedIndicator n).comp
      (measurable_pi_iff.mpr fun k ↦ (hM k).weak.measurable_M)
  have hall_pre : ((fun ω ↦ allSuppressedIndicator (Mseq ω)) ⁻¹' {0}) =
      ⋂ k : Fin n, (fun ω ↦ Mseq ω k) ⁻¹' {0} := by ext ω; simp
  refine ⟨mul_nonneg (Nat.cast_nonneg n) hε.le, hX, hall_meas, ?_, ?_⟩
  · by_cases hX0 : μ (X ⁻¹' {0}) = 0
    · exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hX0) bot_le |>.trans hX0.symm
    · have hmX0 : MeasurableSet (X ⁻¹' {0}) := hX (measurableSet_singleton 0)
      rw [hall_pre, ← cond_mul_eq_inter hmX0, hcind 0 (fun _ ↦ 0) hX0]
      have h1 : ∀ k : Fin n, μ[|X ⁻¹' {0}] ((fun ω ↦ Mseq ω k) ⁻¹' {0}) = 1 := fun k ↦ by
        rw [cond_apply hmX0, (hM k).weak.measure_zero_zero,
          ENNReal.inv_mul_cancel hX0 (measure_ne_top μ _)]
      simp [h1]
  · by_cases hX1 : μ (X ⁻¹' {1}) = 0
    · simp [measure_mono_null Set.inter_subset_left hX1, hX1]
    · have hmX1 : MeasurableSet (X ⁻¹' {1}) := hX (measurableSet_singleton 1)
      rw [hall_pre, ← cond_mul_eq_inter hmX1, hcind 1 (fun _ ↦ 0) hX1]
      have h1 : ∀ k : Fin n,
          μ[|X ⁻¹' {1}] ((fun ω ↦ Mseq ω k) ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-ε)) := fun k ↦ by
        rw [cond_apply hmX1, (hM k).weak.measure_one_zero, mul_comm (ENNReal.ofReal _),
          ← mul_assoc, ENNReal.inv_mul_cancel hX1 (measure_ne_top μ _), one_mul]
      rw [Finset.prod_congr rfl fun k _ ↦ h1 k, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_neg]

/-- Multi-query OSDPRR posterior probability ratio after `n` consecutive suppressed queries. -/
theorem osdprr_repeated_posterior_ratio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {X : Ω → Fin 2} {Mseq : Ω → Fin n → Fin 2} {ε : ℝ}
    (h : IsOSDPRRRepeated μ X Mseq ε) (hX1 : μ (X ⁻¹' {1}) ≠ 0) :
    (μ[|(fun ω ↦ allSuppressedIndicator (Mseq ω)) ⁻¹' {0}]).real (X ⁻¹' {0}) /
      (μ[|(fun ω ↦ allSuppressedIndicator (Mseq ω)) ⁻¹' {0}]).real (X ⁻¹' {1}) =
      Real.exp ((n : ℝ) * ε) * (μ.real (X ⁻¹' {0}) / μ.real (X ⁻¹' {1})) :=
  osdprr_posterior_ratio_weak h.allSuppressed_weak hX1

/-- Concrete single-record instantiation of Theorem 1 on
`osdprrSingleMeasure μ P hP ε`. -/
theorem osdprr_posterior_ratio_osdprrSingleMeasure {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P)
    {ε : ℝ} (hε : 0 ≤ ε) (hP1 : μ (P ⁻¹' {1}) ≠ 0) :
    ((osdprrSingleMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator ω.2) ⁻¹' {0}]).real
        ((fun ω ↦ P ω.1) ⁻¹' {0}) /
      ((osdprrSingleMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator ω.2) ⁻¹' {0}]).real
        ((fun ω ↦ P ω.1) ⁻¹' {1}) =
      Real.exp ε * (μ.real (P ⁻¹' {0}) / μ.real (P ⁻¹' {1})) := by
  have hfst : ∀ b : Fin 2,
      osdprrSingleMeasure μ P hP ε ((fun ω ↦ P ω.1) ⁻¹' {b}) = μ (P ⁻¹' {b}) := fun b ↦ by
    have hb : MeasurableSet (P ⁻¹' {b}) := hP (measurableSet_singleton b)
    rw [osdprrSingleMeasure_def, show ((fun ω : R × Suppressed R ↦ P ω.1) ⁻¹' {b}) =
      (P ⁻¹' {b}) ×ˢ Set.univ by ext ⟨r, y⟩; simp,
      Measure.compProd_apply_prod hb MeasurableSet.univ]
    simp [measure_univ]
  have hmain := osdprr_posterior_ratio_weak
    (isOSDPRRMechanismWeak_single μ P hP hε) (by rwa [hfst 1])
  simpa only [Measure.real, hfst 0, hfst 1] using hmain

/-- Concrete multi-attribute instantiation of Theorem 1 on
`osdprrPiMeasure μ P hP ε` for coordinate `i`. -/
theorem osdprr_posterior_ratio_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {ε : ι → ℝ} {i : ι}
    (hε : 0 ≤ ε i) (hXi1 : μ ((fun r ↦ P i (r i)) ⁻¹' {1}) ≠ 0) :
    ((osdprrPiMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}]).real
        ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0}) /
      ((osdprrPiMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}]).real
        ((fun ω ↦ P i (ω.1 i)) ⁻¹' {1}) =
      Real.exp (ε i) *
        (μ.real ((fun r ↦ P i (r i)) ⁻¹' {0}) / μ.real ((fun r ↦ P i (r i)) ⁻¹' {1})) := by
  have h0 := osdprrPiMeasure_sens_preimage μ P hP ε i 0
  have h1 := osdprrPiMeasure_sens_preimage μ P hP ε i 1
  have hmain := osdprr_posterior_ratio_weak
    (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hε) (by rwa [h1])
  simpa only [Measure.real, h0, h1] using hmain

/-- Concrete instantiation of Theorem 1 on
`osdprrRepeatedMeasure μ P hP ε n`. -/
theorem osdprr_repeated_posterior_ratio_osdprrRepeatedMeasure {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hP1 : μ (P ⁻¹' {1}) ≠ 0) :
    ((osdprrRepeatedMeasure μ P hP ε n)[|
        (fun ω ↦ allSuppressedIndicator (fun k ↦ releaseIndicator (ω.2 k))) ⁻¹' {0}]).real
        ((fun ω ↦ P ω.1) ⁻¹' {0}) /
      ((osdprrRepeatedMeasure μ P hP ε n)[|
        (fun ω ↦ allSuppressedIndicator (fun k ↦ releaseIndicator (ω.2 k))) ⁻¹' {0}]).real
        ((fun ω ↦ P ω.1) ⁻¹' {1}) =
      Real.exp ((n : ℝ) * ε) * (μ.real (P ⁻¹' {0}) / μ.real (P ⁻¹' {1})) := by
  have hfst : ∀ b : Fin 2,
      osdprrRepeatedMeasure μ P hP ε n ((fun ω ↦ P ω.1) ⁻¹' {b}) = μ (P ⁻¹' {b}) := fun b ↦ by
    have hb : MeasurableSet (P ⁻¹' {b}) := hP (measurableSet_singleton b)
    rw [osdprrRepeatedMeasure_def, show ((fun ω : R × (Fin n → Suppressed R) ↦ P ω.1) ⁻¹' {b}) =
      (P ⁻¹' {b}) ×ˢ Set.univ by ext ⟨r, y⟩; simp,
      Measure.compProd_apply_prod hb MeasurableSet.univ]
    simp [measure_univ]
  have hmain := osdprr_repeated_posterior_ratio
    (isOSDPRRRepeated_osdprrRepeatedMeasure μ P hP hε n) (by rwa [hfst 1])
  simpa only [Measure.real, hfst 0, hfst 1] using hmain

/-- Counterexample to the non-sensitive release-probability expression $1 - e^\epsilon$: for every
$\epsilon > 0$, $1 - e^\epsilon < 0$, whereas the OSDPRR non-sensitive release probability
`osdprrDiscreteKernel P ε r (released r)` equals $1 - e^{-\epsilon} > 0$. -/
theorem osdprr_release_prob_sign_counterexample {ε : ℝ} (hε : 0 < ε) :
    1 - Real.exp ε < 0 ∧ 0 < 1 - Real.exp (-ε) ∧
      ∀ {R : Type*} {P : R → Fin 2} {r : R}, P r = 1 →
        osdprrDiscreteKernel P ε r (released r) = 1 - Real.exp (-ε) := by
  have hlt : 1 - Real.exp ε < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hε)
  have hgt : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  refine ⟨hlt, hgt, fun hr ↦ ?_⟩
  rw [osdprrDiscreteKernel_def, osdprrPMF_apply_released_self_of_one hε.le hr,
    ENNReal.toReal_ofReal hgt.le]

end SingleAttributeOSDPRR

/-! ### Cross-attribute posterior ratio under suppression -/

section SuppressionPosteriorRatio

/-- Conditional sensitivity probability $\delta_1^{(ij)} = \mathbb{P}(X_i = 0 \mid X_j = 0)$. -/
noncomputable def condSensZeroProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) : ℝ :=
  (μ[|Xⱼ ⁻¹' {0}]).real (Xᵢ ⁻¹' {0})

/-- Definitional unfolding of `condSensZeroProb`. -/
@[grind =]
lemma condSensZeroProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) :
    condSensZeroProb μ Xᵢ Xⱼ = (μ[|Xⱼ ⁻¹' {0}]).real (Xᵢ ⁻¹' {0}) := by
  rfl

/-- Conditional sensitivity probability $\delta_2^{(ij)} = \mathbb{P}(X_i = 0 \mid X_j = 1)$. -/
noncomputable def condSensOneProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) : ℝ :=
  (μ[|Xⱼ ⁻¹' {1}]).real (Xᵢ ⁻¹' {0})

/-- Definitional unfolding of `condSensOneProb`. -/
@[grind =]
lemma condSensOneProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) :
    condSensOneProb μ Xᵢ Xⱼ = (μ[|Xⱼ ⁻¹' {1}]).real (Xᵢ ⁻¹' {0}) := by
  rfl

/-- Suppression leakage factor $f_1^{(ij)}(\epsilon) = \frac{\delta_1(e^\epsilon - 1) + 1}
{\delta_2(e^\epsilon - 1) + 1}$. -/
noncomputable def suppressionLeakageFactor (δ₁ δ₂ ε : ℝ) : ℝ :=
  (δ₁ * (Real.exp ε - 1) + 1) / (δ₂ * (Real.exp ε - 1) + 1)

/-- Definitional unfolding of `suppressionLeakageFactor`. -/
@[grind =]
lemma suppressionLeakageFactor_def (δ₁ δ₂ ε : ℝ) :
    suppressionLeakageFactor δ₁ δ₂ ε =
      (δ₁ * (Real.exp ε - 1) + 1) / (δ₂ * (Real.exp ε - 1) + 1) := by
  rfl

/-- Function-level unfolding of `suppressionLeakageFactor δ₁ δ₂`. -/
lemma suppressionLeakageFactor_eq_fun (δ₁ δ₂ : ℝ) :
    suppressionLeakageFactor δ₁ δ₂ =
      fun ε ↦ (δ₁ * (Real.exp ε - 1) + 1) / (δ₂ * (Real.exp ε - 1) + 1) := by
  rfl

/-- Release leakage factor $f_2^{(ij)} = \frac{1 - \delta_1}{1 - \delta_2}$. -/
noncomputable def releaseLeakageFactor (δ₁ δ₂ : ℝ) : ℝ :=
  (1 - δ₁) / (1 - δ₂)

/-- Definitional unfolding of `releaseLeakageFactor`. -/
@[grind =]
lemma releaseLeakageFactor_def (δ₁ δ₂ : ℝ) :
    releaseLeakageFactor δ₁ δ₂ = (1 - δ₁) / (1 - δ₂) := by
  rfl

/-- Nonnegativity of `condSensZeroProb`. -/
lemma condSensZeroProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) : 0 ≤ condSensZeroProb μ Xᵢ Xⱼ := by
  rw [condSensZeroProb_def]
  exact measureReal_nonneg

/-- Nonnegativity of `condSensOneProb`. -/
lemma condSensOneProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) : 0 ≤ condSensOneProb μ Xᵢ Xⱼ := by
  rw [condSensOneProb_def]
  exact measureReal_nonneg

/-- Upper bound `condSensZeroProb μ Xᵢ Xⱼ ≤ 1`. -/
lemma condSensZeroProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) : condSensZeroProb μ Xᵢ Xⱼ ≤ 1 := by
  rw [condSensZeroProb_def]
  refine (measureReal_mono (Set.subset_univ _)).trans ?_
  rcases eq_zero_or_isProbabilityMeasure (μ[|Xⱼ ⁻¹' {0}]) with h0 | _ <;> simp [Measure.real, *]

/-- Upper bound `condSensOneProb μ Xᵢ Xⱼ ≤ 1`. -/
lemma condSensOneProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Xᵢ Xⱼ : Ω → Fin 2) : condSensOneProb μ Xᵢ Xⱼ ≤ 1 := by
  rw [condSensOneProb_def]
  refine (measureReal_mono (Set.subset_univ _)).trans ?_
  rcases eq_zero_or_isProbabilityMeasure (μ[|Xⱼ ⁻¹' {1}]) with h0 | _ <;> simp [Measure.real, *]

private lemma fin_two_compl_zero {Ω : Type*} (f : Ω → Fin 2) : (f ⁻¹' {0})ᶜ = f ⁻¹' {1} := by
  ext ω
  have h : f ω = 0 ∨ f ω = 1 := by omega
  rcases h with h | h <;> simp [h]

private lemma prob_real_add_fin_two {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {X : Ω → Fin 2} (hX : Measurable X) :
    ν.real (X ⁻¹' {0}) + ν.real (X ⁻¹' {1}) = 1 := by
  have hx0 : MeasurableSet (X ⁻¹' {0}) := hX (measurableSet_singleton 0)
  have hsplit := measure_inter_add_sdiff (Set.univ : Set Ω) hx0 (μ := ν)
  rw [Set.univ_inter, Set.sdiff_eq_compl_inter, Set.inter_univ, fin_two_compl_zero] at hsplit
  have h1 := congrArg ENNReal.toReal hsplit
  rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
    measure_univ, ENNReal.toReal_one, ← Measure.real, ← Measure.real] at h1

/-- Complement formula $\mathbb{P}(X_i = 1 \mid X_j = 0) = 1 - \delta_1^{(ij)}$ when
$\mu(X_j = 0) \neq 0$. -/
lemma one_sub_condSensZeroProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Xᵢ Xⱼ : Ω → Fin 2} (hXᵢ : Measurable Xᵢ) (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) :
    1 - condSensZeroProb μ Xᵢ Xⱼ = (μ[|Xⱼ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) := by
  have _ : IsProbabilityMeasure (μ[|Xⱼ ⁻¹' {0}]) := cond_isProbabilityMeasure hXj0
  have hsum := prob_real_add_fin_two (μ[|Xⱼ ⁻¹' {0}]) hXᵢ
  rw [condSensZeroProb_def]; linarith

/-- Complement formula $\mathbb{P}(X_i = 1 \mid X_j = 1) = 1 - \delta_2^{(ij)}$ when
$\mu(X_j = 1) \neq 0$. -/
lemma one_sub_condSensOneProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Xᵢ Xⱼ : Ω → Fin 2} (hXᵢ : Measurable Xᵢ) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0) :
    1 - condSensOneProb μ Xᵢ Xⱼ = (μ[|Xⱼ ⁻¹' {1}]).real (Xᵢ ⁻¹' {1}) := by
  have _ : IsProbabilityMeasure (μ[|Xⱼ ⁻¹' {1}]) := cond_isProbabilityMeasure hXj1
  have hsum := prob_real_add_fin_two (μ[|Xⱼ ⁻¹' {1}]) hXᵢ
  rw [condSensOneProb_def]; linarith

/-- On `osdprrPiMeasure`, `condSensZeroProb` depends only on the database prior `μ`. -/
@[simp]
lemma condSensZeroProb_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : ι → ℝ) (i j : ι) :
    condSensZeroProb (osdprrPiMeasure μ P hP ε)
        (fun ω ↦ P i (ω.1 i)) (fun ω ↦ P j (ω.1 j)) =
      condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) := by
  have hmPi : MeasurableSet ((fun r : ∀ k, R k ↦ P i (r i)) ⁻¹' {0}) :=
    ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton 0)
  have hmPj : MeasurableSet ((fun r : ∀ k, R k ↦ P j (r j)) ⁻¹' {0}) :=
    ((hP j).comp (measurable_pi_apply j)) (measurableSet_singleton 0)
  have hmPi' : MeasurableSet
      ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P i (ω.1 i)) ⁻¹' {0}) :=
    ((hP i).comp ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton 0)
  rw [condSensZeroProb_def, condSensZeroProb_def, Measure.real, Measure.real,
    cond_apply' hmPi', cond_apply' hmPi,
    show (((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P j (ω.1 j)) ⁻¹' {0}) ∩
      ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0})) =
      Prod.fst ⁻¹' (((fun r ↦ P j (r j)) ⁻¹' {0}) ∩ ((fun r ↦ P i (r i)) ⁻¹' {0})) from rfl,
    osdprrPiMeasure_sens_preimage μ P hP ε j 0,
    osdprrPiMeasure_fst_preimage μ P hP ε (hmPj.inter hmPi)]

/-- On `osdprrPiMeasure`, `condSensOneProb` depends only on the database prior `μ`. -/
@[simp]
lemma condSensOneProb_osdprrPiMeasure {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k)) [SFinite μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : ι → ℝ) (i j : ι) :
    condSensOneProb (osdprrPiMeasure μ P hP ε)
        (fun ω ↦ P i (ω.1 i)) (fun ω ↦ P j (ω.1 j)) =
      condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) := by
  have hmPi : MeasurableSet ((fun r : ∀ k, R k ↦ P i (r i)) ⁻¹' {0}) :=
    ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton 0)
  have hmPj : MeasurableSet ((fun r : ∀ k, R k ↦ P j (r j)) ⁻¹' {1}) :=
    ((hP j).comp (measurable_pi_apply j)) (measurableSet_singleton 1)
  have hmPi' : MeasurableSet
      ((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P i (ω.1 i)) ⁻¹' {0}) :=
    ((hP i).comp ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton 0)
  rw [condSensOneProb_def, condSensOneProb_def, Measure.real, Measure.real,
    cond_apply' hmPi', cond_apply' hmPi,
    show (((fun ω : (∀ k, R k) × (∀ k, Suppressed (R k)) ↦ P j (ω.1 j)) ⁻¹' {1}) ∩
      ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0})) =
      Prod.fst ⁻¹' (((fun r ↦ P j (r j)) ⁻¹' {1}) ∩ ((fun r ↦ P i (r i)) ⁻¹' {0})) from rfl,
    osdprrPiMeasure_sens_preimage μ P hP ε j 1,
    osdprrPiMeasure_fst_preimage μ P hP ε (hmPj.inter hmPi)]

private lemma suppressionLeakageFactor_denom_pos {δ : ℝ} (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < δ * (Real.exp ε - 1) + 1 := by
  have hmul : 0 ≤ δ * (Real.exp ε - 1) := mul_nonneg hδ (sub_nonneg.mpr (Real.one_le_exp hε))
  linarith

/-- Positivity of `suppressionLeakageFactor δ₁ δ₂ ε` for `0 ≤ δ₁`, `0 ≤ δ₂`, and `0 ≤ ε`. -/
lemma suppressionLeakageFactor_pos {δ₁ δ₂ ε : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hε : 0 ≤ ε) :
    0 < suppressionLeakageFactor δ₁ δ₂ ε := by
  rw [suppressionLeakageFactor_def]
  exact div_pos (suppressionLeakageFactor_denom_pos hδ₁ hε)
    (suppressionLeakageFactor_denom_pos hδ₂ hε)

/-- Cross-attribute posterior probability ratio of $X_j$ given that $r_i$ is suppressed
($M_i = 0$). -/
theorem dependent_posterior_ratio_suppressed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) (hcind : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0) :
    (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) / (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {1}) =
      suppressionLeakageFactor (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) εᵢ *
        (μ.real (Xⱼ ⁻¹' {0}) / μ.real (Xⱼ ⁻¹' {1})) := by
  have hmXi0 : MeasurableSet (Xᵢ ⁻¹' {0}) := hosd.measurable_X (measurableSet_singleton 0)
  have hmXi1 : MeasurableSet (Xᵢ ⁻¹' {1}) := hosd.measurable_X (measurableSet_singleton 1)
  have hmMi0 : MeasurableSet (Mᵢ ⁻¹' {0}) := hosd.measurable_M (measurableSet_singleton 0)
  have hXj1_pos : 0 < μ.real (Xⱼ ⁻¹' {1}) := ENNReal.toReal_pos hXj1 (measure_ne_top μ _)
  by_cases hXi1 : μ (Xᵢ ⁻¹' {1}) = 0
  · have hinter_Xi0 : ∀ s : Set Ω, μ (s ∩ Xᵢ ⁻¹' {0}) = μ s := fun s ↦ by
      have hsplit := measure_inter_add_sdiff s hmXi0 (μ := μ)
      rwa [Set.sdiff_eq_compl_inter, Set.inter_comm (Xᵢ ⁻¹' {0})ᶜ, fin_two_compl_zero,
        measure_mono_null Set.inter_subset_right hXi1, add_zero] at hsplit
    have hMi1 : μ (Mᵢ ⁻¹' {1}) = 0 := by
      have hsplit := measure_inter_add_sdiff (Mᵢ ⁻¹' {1}) hmXi0 (μ := μ)
      rw [Set.inter_comm, hosd.measure_zero_one, zero_add, Set.sdiff_eq_compl_inter,
        Set.inter_comm (Xᵢ ⁻¹' {0})ᶜ, fin_two_compl_zero,
        measure_mono_null Set.inter_subset_right hXi1] at hsplit
      exact hsplit.symm
    have hinter_Mi0 : ∀ s : Set Ω, μ (Mᵢ ⁻¹' {0} ∩ s) = μ s := fun s ↦ by
      have hsplit := measure_inter_add_sdiff s hmMi0 (μ := μ)
      rwa [Set.sdiff_eq_compl_inter, Set.inter_comm (Mᵢ ⁻¹' {0})ᶜ, fin_two_compl_zero,
        measure_mono_null Set.inter_subset_right hMi1, add_zero, Set.inter_comm] at hsplit
    have hδ₁ : condSensZeroProb μ Xᵢ Xⱼ = 1 := by
      rw [condSensZeroProb_def, Measure.real, cond_apply' hmXi0, hinter_Xi0,
        ENNReal.inv_mul_cancel hXj0 (measure_ne_top μ _), ENNReal.toReal_one]
    have hδ₂ : condSensOneProb μ Xᵢ Xⱼ = 1 := by
      rw [condSensOneProb_def, Measure.real, cond_apply' hmXi0, hinter_Xi0,
        ENNReal.inv_mul_cancel hXj1 (measure_ne_top μ _), ENNReal.toReal_one]
    have hMi0_ne : μ (Mᵢ ⁻¹' {0}) ≠ 0 := fun h0 ↦ hXj1 <| by
      rw [← hinter_Mi0 (Xⱼ ⁻¹' {1})]; exact measure_mono_null Set.inter_subset_left h0
    have hc : ∀ b : Fin 2,
        (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) = (μ.real (Mᵢ ⁻¹' {0}))⁻¹ * μ.real (Xⱼ ⁻¹' {b}) :=
      fun b ↦ by
        rw [Measure.real, cond_apply hmMi0, hinter_Mi0, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ← Measure.real, ← Measure.real]
    rw [hc 0, hc 1, hδ₁, hδ₂, suppressionLeakageFactor_def]
    have hexp_ne : Real.exp εᵢ ≠ 0 := (Real.exp_pos εᵢ).ne'
    have hMi0_ne_r : μ.real (Mᵢ ⁻¹' {0}) ≠ 0 :=
      (ENNReal.toReal_pos hMi0_ne (measure_ne_top μ _)).ne'
    have hXj1_ne_r : μ.real (Xⱼ ⁻¹' {1}) ≠ 0 := hXj1_pos.ne'
    field_simp
  · have hXi1_pos : 0 < μ.real (Xᵢ ⁻¹' {1}) := ENNReal.toReal_pos hXi1 (measure_ne_top μ _)
    have hXi1_Mi0_ne : μ (Xᵢ ⁻¹' {1} ∩ Mᵢ ⁻¹' {0}) ≠ 0 := by
      rw [hosd.measure_one_zero]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos (-εᵢ))).ne' hXi1
    -- Step 1: law of total probability + conditional independence.
    have heq4 : ∀ b : Fin 2,
        (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) =
          (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {0}) * (μ[|Xᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) +
            (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) * (μ[|Xᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {b}) := fun b ↦ by
      let ρ := μ[|Mᵢ ⁻¹' {0}]
      have hsplit := measure_inter_add_sdiff (Xⱼ ⁻¹' {b}) hmXi0 (μ := ρ)
      rw [Set.sdiff_eq_compl_inter, Set.inter_comm (Xᵢ ⁻¹' {0})ᶜ, fin_two_compl_zero] at hsplit
      have hterm0 : ρ.real (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) =
          ρ.real (Xᵢ ⁻¹' {0}) * (μ[|Xᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) := by
        by_cases hXi0 : μ (Xᵢ ⁻¹' {0}) = 0
        · have h0 : ρ (Xᵢ ⁻¹' {0}) = 0 := cond_absolutelyContinuous hXi0
          simp [Measure.real, h0, measure_mono_null Set.inter_subset_right h0]
        · have hXi0_Mi0 : μ (Xᵢ ⁻¹' {0} ∩ Mᵢ ⁻¹' {0}) ≠ 0 := by rwa [hosd.measure_zero_zero]
          have hmul := cond_mul_eq_inter hmXi0 (Xⱼ ⁻¹' {b}) ρ
          rw [cond_cond_eq_cond_inter hmMi0 hmXi0 μ, Set.inter_comm (Mᵢ ⁻¹' {0}),
            hcind.condProb_eq hmMi0 hmXi0 hXi0_Mi0, Set.inter_comm (Xᵢ ⁻¹' {0})] at hmul
          have hmul_r := congrArg ENNReal.toReal hmul
          rw [ENNReal.toReal_mul, mul_comm] at hmul_r; exact hmul_r.symm
      have hterm1 : ρ.real (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {1}) =
          ρ.real (Xᵢ ⁻¹' {1}) * (μ[|Xᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {b}) := by
        have hmul := cond_mul_eq_inter hmXi1 (Xⱼ ⁻¹' {b}) ρ
        rw [cond_cond_eq_cond_inter hmMi0 hmXi1 μ, Set.inter_comm (Mᵢ ⁻¹' {0}),
          hcind.condProb_eq hmMi0 hmXi1 hXi1_Mi0_ne, Set.inter_comm (Xᵢ ⁻¹' {1})] at hmul
        have hmul_r := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_mul, mul_comm] at hmul_r; exact hmul_r.symm
      have hsplit_r := congrArg ENNReal.toReal hsplit
      rw [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at hsplit_r
      rw [Measure.real, ← hsplit_r]; exact congrArg₂ (· + ·) hterm0 hterm1
    -- Step 2: apply `osdprr_posterior_ratio_weak`.
    have hcXi1_pos : 0 < (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) :=
      ENNReal.toReal_pos (cond_pos_of_inter_ne_zero hmMi0 (by rwa [Set.inter_comm])).ne'
        (measure_ne_top _ _)
    have hmul_i : (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {0}) =
        (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) *
          (Real.exp εᵢ * (μ.real (Xᵢ ⁻¹' {0}) / μ.real (Xᵢ ⁻¹' {1}))) := by
      rw [← osdprr_posterior_ratio_weak hosd hXi1, mul_div_cancel₀ _ hcXi1_pos.ne']
    -- Step 3: Bayes rewrite on each fiber `b`.
    have hc_b : ∀ b : Fin 2, μ (Xⱼ ⁻¹' {b}) ≠ 0 →
        (μ[|Mᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) =
          ((μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) / μ.real (Xᵢ ⁻¹' {1})) *
            (((μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {0}) * (Real.exp εᵢ - 1) + 1) *
              μ.real (Xⱼ ⁻¹' {b})) := fun b hXjb ↦ by
      have hXjb_ne : μ.real (Xⱼ ⁻¹' {b}) ≠ 0 :=
        (ENNReal.toReal_pos hXjb (measure_ne_top μ _)).ne'
      have hb0 : μ.real (Xᵢ ⁻¹' {0}) * (μ[|Xᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) =
          (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {0}) * μ.real (Xⱼ ⁻¹' {b}) := by
        have h1 := congrArg ENNReal.toReal (cond_mul_eq_inter hmXi0 (Xⱼ ⁻¹' {b}) μ)
        rw [ENNReal.toReal_mul, mul_comm] at h1
        have h2 : (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {0}) * μ.real (Xⱼ ⁻¹' {b}) =
            μ.real (Xᵢ ⁻¹' {0} ∩ Xⱼ ⁻¹' {b}) := by
          rw [Measure.real, cond_apply' hmXi0, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← Measure.real, ← Measure.real, Set.inter_comm]; field_simp
        exact h1.trans h2.symm
      have hb1 : (μ[|Xᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {b}) =
          ((μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {1}) * μ.real (Xⱼ ⁻¹' {b})) / μ.real (Xᵢ ⁻¹' {1}) := by
        have h1 := congrArg ENNReal.toReal (cond_mul_eq_inter hmXi1 (Xⱼ ⁻¹' {b}) μ)
        rw [ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ← Measure.real] at h1
        have h2 : (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {1}) * μ.real (Xⱼ ⁻¹' {b}) =
            μ.real (Xᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {b}) := by
          rw [Measure.real, cond_apply' hmXi1, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← Measure.real, ← Measure.real, Set.inter_comm]; field_simp
        have hXi1_ne : μ.real (Xᵢ ⁻¹' {1}) ≠ 0 := hXi1_pos.ne'
        rw [h2, ← h1, mul_div_cancel_right₀ _ hXi1_ne]
      have _ : IsProbabilityMeasure (μ[|Xⱼ ⁻¹' {b}]) := cond_isProbabilityMeasure hXjb
      have hcomp : (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {1}) =
          1 - (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {0}) := by
        linarith [prob_real_add_fin_two (μ[|Xⱼ ⁻¹' {b}]) hosd.measurable_X]
      rw [heq4 b, hmul_i,
        show (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) *
            (Real.exp εᵢ * (μ.real (Xᵢ ⁻¹' {0}) / μ.real (Xᵢ ⁻¹' {1}))) *
            (μ[|Xᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}) =
          ((μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) / μ.real (Xᵢ ⁻¹' {1})) *
            (Real.exp εᵢ * (μ.real (Xᵢ ⁻¹' {0}) * (μ[|Xᵢ ⁻¹' {0}]).real (Xⱼ ⁻¹' {b}))) by ring,
        hb0, hb1, hcomp]
      ring
    have hc_ne : (μ[|Mᵢ ⁻¹' {0}]).real (Xᵢ ⁻¹' {1}) / μ.real (Xᵢ ⁻¹' {1}) ≠ 0 :=
      (div_pos hcXi1_pos hXi1_pos).ne'
    rw [hc_b 0 hXj0, hc_b 1 hXj1, mul_div_mul_left _ _ hc_ne, mul_div_mul_comm,
      ← condSensZeroProb_def, ← condSensOneProb_def, ← suppressionLeakageFactor_def]

/-- Concrete multi-attribute instantiation of `dependent_posterior_ratio_suppressed` on
`osdprrPiMeasure μ P hP ε`. -/
theorem dependent_posterior_ratio_suppressed_osdprrPiMeasure {ι : Type*} [Fintype ι]
    {R : ι → Type*} [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    [IsProbabilityMeasure μ] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    {ε : ι → ℝ} {i : ι} (j : ι) (hε : 0 ≤ ε i)
    (hXj0 : μ ((fun r ↦ P j (r j)) ⁻¹' {0}) ≠ 0)
    (hXj1 : μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0) :
    ((osdprrPiMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {0}) /
      ((osdprrPiMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {1}) =
      suppressionLeakageFactor
        (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
        (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j))) (ε i) *
        (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}) / μ.real ((fun r ↦ P j (r j)) ⁻¹' {1})) := by
  have h0 := osdprrPiMeasure_sens_preimage μ P hP ε j 0
  have h1 := osdprrPiMeasure_sens_preimage μ P hP ε j 1
  have hmain := dependent_posterior_ratio_suppressed
    (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hε)
    (condIndep_osdprrPiMeasure μ P hP j hε) (by rwa [h0]) (by rwa [h1])
  rw [condSensZeroProb_osdprrPiMeasure, condSensOneProb_osdprrPiMeasure] at hmain
  rw [hmain]; simp only [Measure.real, h0, h1]

/-- At $\epsilon = 0$, the suppression leakage factor equals $1$: $f_1^{(ij)}(0) = 1$. -/
@[simp, grind =]
lemma suppressionLeakageFactor_zero (δ₁ δ₂ : ℝ) :
    suppressionLeakageFactor δ₁ δ₂ 0 = 1 := by simp [suppressionLeakageFactor_def]

/-- Whenever $\delta_1 = \delta_2$ with $\delta_2 \ge 0$ and $\epsilon \ge 0$, the suppression
leakage factor equals $1$: $f_1^{(ij)}(\epsilon) = 1$. -/
lemma suppressionLeakageFactor_of_eq {δ₁ δ₂ ε : ℝ} (h : δ₁ = δ₂) (hδ₂ : 0 ≤ δ₂) (hε : 0 ≤ ε) :
    suppressionLeakageFactor δ₁ δ₂ ε = 1 := by
  rw [suppressionLeakageFactor_def, h]
  exact div_self (suppressionLeakageFactor_denom_pos hδ₂ hε).ne'

/-- If $X_i$ and $X_j$ are independent with positive-measure fibers and $\epsilon \ge 0$, then
$f_1^{(ij)}(\epsilon) = 1$. -/
theorem suppressionLeakageFactor_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Xᵢ Xⱼ : Ω → Fin 2} (hind : IndepFun Xᵢ Xⱼ μ)
    (hXᵢ : Measurable Xᵢ) (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    suppressionLeakageFactor (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) ε = 1 := by
  have hmXi0 : MeasurableSet (Xᵢ ⁻¹' {0}) := hXᵢ (measurableSet_singleton 0)
  have hδ : ∀ b : Fin 2, μ (Xⱼ ⁻¹' {b}) ≠ 0 →
      (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {0}) = μ.real (Xᵢ ⁻¹' {0}) := fun b hb ↦ by
    have hind_set : μ (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) = μ (Xⱼ ⁻¹' {b}) * μ (Xᵢ ⁻¹' {0}) := by
      rw [Set.inter_comm, hind.measure_inter_preimage_eq_mul {0} {b}
        (measurableSet_singleton 0) (measurableSet_singleton b), mul_comm]
    rw [Measure.real, cond_apply' hmXi0, hind_set, ← mul_assoc,
      ENNReal.inv_mul_cancel hb (measure_ne_top μ _), one_mul, ← Measure.real]
  exact suppressionLeakageFactor_of_eq
    (by rw [condSensZeroProb_def, condSensOneProb_def, hδ 0 hXj0, hδ 1 hXj1])
    (condSensOneProb_nonneg μ Xᵢ Xⱼ) hε

/-- As $\epsilon \to \infty$, $f_1^{(ij)}(\epsilon) \to \frac{\delta_1}{\delta_2}$ whenever
$\delta_2 \neq 0$. -/
theorem tendsto_suppressionLeakageFactor_atTop (δ₁ : ℝ) {δ₂ : ℝ} (hδ₂ : δ₂ ≠ 0) :
    Tendsto (suppressionLeakageFactor δ₁ δ₂) atTop (nhds (δ₁ / δ₂)) := by
  have hrew : suppressionLeakageFactor δ₁ δ₂ =
      fun ε ↦ (δ₁ + (1 - δ₁) * Real.exp (-ε)) / (δ₂ + (1 - δ₂) * Real.exp (-ε)) := by
    ext ε; rw [suppressionLeakageFactor_def]
    have hmul_exp : Real.exp ε * Real.exp (-ε) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (δ₁ * (Real.exp ε - 1) + 1) / (δ₂ * (Real.exp ε - 1) + 1)
        = ((δ₁ * (Real.exp ε - 1) + 1) * Real.exp (-ε)) /
            ((δ₂ * (Real.exp ε - 1) + 1) * Real.exp (-ε)) :=
          (mul_div_mul_right _ _ (Real.exp_pos (-ε)).ne').symm
      _ = (δ₁ * (Real.exp ε * Real.exp (-ε)) + (1 - δ₁) * Real.exp (-ε)) /
            (δ₂ * (Real.exp ε * Real.exp (-ε)) + (1 - δ₂) * Real.exp (-ε)) := by ring
      _ = (δ₁ + (1 - δ₁) * Real.exp (-ε)) / (δ₂ + (1 - δ₂) * Real.exp (-ε)) := by
          rw [hmul_exp, mul_one, mul_one]
  rw [hrew]
  have hnum : Tendsto (fun ε ↦ δ₁ + (1 - δ₁) * Real.exp (-ε)) atTop (nhds δ₁) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
  have hden : Tendsto (fun ε ↦ δ₂ + (1 - δ₂) * Real.exp (-ε)) atTop (nhds δ₂) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
  exact hnum.div hden hδ₂

end SuppressionPosteriorRatio

/-! ### Multi-query composition under suppression -/

section CompositionCorollary

/-- Multi-query cross-attribute posterior probability ratio of $X_j$ given that $r_i$ is suppressed
across all $n$ consecutive OSDPRR($\epsilon_i$) queries. -/
theorem dependent_repeated_posterior_ratio_suppressed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {Xᵢ Xⱼ : Ω → Fin 2}
    {Mseq : Ω → Fin n → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRRepeated μ Xᵢ Mseq εᵢ) (hcind : IsCondIndepGiven μ Xⱼ Mseq Xᵢ)
    (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0) :
    (μ[|(fun ω ↦ allSuppressedIndicator (Mseq ω)) ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) /
      (μ[|(fun ω ↦ allSuppressedIndicator (Mseq ω)) ⁻¹' {0}]).real (Xⱼ ⁻¹' {1}) =
      suppressionLeakageFactor (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ)
        ((n : ℝ) * εᵢ) * (μ.real (Xⱼ ⁻¹' {0}) / μ.real (Xⱼ ⁻¹' {1})) := by
  have hMseq : Measurable Mseq := by
    rw [isOSDPRRRepeated_def] at hosd
    exact measurable_pi_iff.mpr fun k ↦ (hosd.2.2.1 k).weak.measurable_M
  exact dependent_posterior_ratio_suppressed hosd.allSuppressed_weak
    (hcind.comp_right hMseq allSuppressedIndicator) hXj0 hXj1

/-- Concrete multi-attribute instantiation of Corollary 1 on
`osdprrPiRepeatedMeasure μ P hP i εᵢ n`, with zero `IsOSDPRRRepeated` or `IsCondIndepGiven`
binders. -/
theorem dependent_repeated_posterior_ratio_suppressed_osdprrPiRepeatedMeasure
    {ι : Type*} {R : ι → Type*} [∀ k, MeasurableSpace (R k)]
    (μ : Measure (∀ k, R k)) [IsProbabilityMeasure μ]
    (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k)) {i : ι} (j : ι)
    {εᵢ : ℝ} (hε : 0 < εᵢ) (n : ℕ)
    (hXj0 : μ ((fun r ↦ P j (r j)) ⁻¹' {0}) ≠ 0)
    (hXj1 : μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0) :
    ((osdprrPiRepeatedMeasure μ P hP i εᵢ n)[|
        (fun ω ↦ allSuppressedIndicator (fun k ↦ releaseIndicator (ω.2 k))) ⁻¹' {0}]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {0}) /
      ((osdprrPiRepeatedMeasure μ P hP i εᵢ n)[|
        (fun ω ↦ allSuppressedIndicator (fun k ↦ releaseIndicator (ω.2 k))) ⁻¹' {0}]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {1}) =
      suppressionLeakageFactor
        (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
        (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
        ((n : ℝ) * εᵢ) *
        (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}) / μ.real ((fun r ↦ P j (r j)) ⁻¹' {1})) := by
  have hmPi : MeasurableSet ((fun r : ∀ k, R k ↦ P i (r i)) ⁻¹' {0}) :=
    ((hP i).comp (measurable_pi_apply i)) (measurableSet_singleton 0)
  have hmPi' : MeasurableSet
      ((fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P i (ω.1 i)) ⁻¹' {0}) :=
    ((hP i).comp ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton 0)
  have hPj : ∀ b : Fin 2,
      osdprrPiRepeatedMeasure μ P hP i εᵢ n ((fun ω ↦ P j (ω.1 j)) ⁻¹' {b}) =
        μ ((fun r ↦ P j (r j)) ⁻¹' {b}) := fun b ↦
    osdprrPiRepeatedMeasure_fst_preimage μ P hP i εᵢ n
      (((hP j).comp (measurable_pi_apply j)) (measurableSet_singleton b))
  have hcond : ∀ b : Fin 2,
      ((osdprrPiRepeatedMeasure μ P hP i εᵢ n)[|(fun ω ↦ P j (ω.1 j)) ⁻¹' {b}]).real
          ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0}) =
        (μ[|(fun r ↦ P j (r j)) ⁻¹' {b}]).real ((fun r ↦ P i (r i)) ⁻¹' {0}) := fun b ↦ by
    have hmPjb : MeasurableSet ((fun r : ∀ k, R k ↦ P j (r j)) ⁻¹' {b}) :=
      ((hP j).comp (measurable_pi_apply j)) (measurableSet_singleton b)
    rw [Measure.real, Measure.real, cond_apply' hmPi', cond_apply' hmPi, hPj b,
      show (((fun ω : (∀ k, R k) × (Fin n → Suppressed (R i)) ↦ P j (ω.1 j)) ⁻¹' {b}) ∩
          ((fun ω ↦ P i (ω.1 i)) ⁻¹' {0})) =
        Prod.fst ⁻¹' (((fun r ↦ P j (r j)) ⁻¹' {b}) ∩ ((fun r ↦ P i (r i)) ⁻¹' {0})) from rfl,
      osdprrPiRepeatedMeasure_fst_preimage μ P hP i εᵢ n (hmPjb.inter hmPi)]
  have hδ₀ : condSensZeroProb (osdprrPiRepeatedMeasure μ P hP i εᵢ n)
      (fun ω ↦ P i (ω.1 i)) (fun ω ↦ P j (ω.1 j)) =
      condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) := by
    rw [condSensZeroProb_def, condSensZeroProb_def, hcond 0]
  have hδ₁ : condSensOneProb (osdprrPiRepeatedMeasure μ P hP i εᵢ n)
      (fun ω ↦ P i (ω.1 i)) (fun ω ↦ P j (ω.1 j)) =
      condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) := by
    rw [condSensOneProb_def, condSensOneProb_def, hcond 1]
  have hmain := dependent_repeated_posterior_ratio_suppressed
    (isOSDPRRRepeated_osdprrPiRepeatedMeasure μ P hP i hε n)
    (condIndep_osdprrPiRepeatedMeasure μ P hP j hε.le n)
    (by rwa [hPj 0]) (by rwa [hPj 1])
  rw [hδ₀, hδ₁] at hmain
  rw [hmain]; simp only [Measure.real, hPj 0, hPj 1]

end CompositionCorollary

/-! ### Cross-attribute posterior ratio under release -/

section ReleasePosteriorRatio

/-- Cross-attribute posterior probability ratio of $X_j$ given that $r_i$ is released ($M_i = 1$)
under `IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ`, `IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ`, $\mu(X_j = 0) \neq 0$,
$\mu(X_j = 1) \neq 0$, and $\delta_2^{(ij)} \neq 1$. -/
theorem dependent_posterior_ratio_released {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd : IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ) (hcind : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ Xᵢ Xⱼ ≠ 1) :
    (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {0}) / (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {1}) =
      releaseLeakageFactor (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) *
        (μ.real (Xⱼ ⁻¹' {0}) / μ.real (Xⱼ ⁻¹' {1})) := by
  have hmXi0 : MeasurableSet (Xᵢ ⁻¹' {0}) := hosd.weak.measurable_X (measurableSet_singleton 0)
  have hmXi1 : MeasurableSet (Xᵢ ⁻¹' {1}) := hosd.weak.measurable_X (measurableSet_singleton 1)
  have hmMi1 : MeasurableSet (Mᵢ ⁻¹' {1}) := hosd.weak.measurable_M (measurableSet_singleton 1)
  have hXj1_pos : 0 < μ.real (Xⱼ ⁻¹' {1}) := ENNReal.toReal_pos hXj1 (measure_ne_top μ _)
  have h1_sub_δ₂_pos : 0 < 1 - condSensOneProb μ Xᵢ Xⱼ :=
    sub_pos.mpr (lt_of_le_of_ne (condSensOneProb_le_one μ Xᵢ Xⱼ) hδ₂)
  have hjoint_red : ∀ b : Fin 2,
      μ (Mᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {b}) = μ (Xᵢ ⁻¹' {1} ∩ (Xⱼ ⁻¹' {b} ∩ Mᵢ ⁻¹' {1})) := fun b ↦ by
    have hsplit := measure_inter_add_sdiff (Mᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {b}) hmXi0 (μ := μ)
    have hzero : μ ((Mᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {b}) ∩ Xᵢ ⁻¹' {0}) = 0 :=
      measure_mono_null (t := Xᵢ ⁻¹' {0} ∩ Mᵢ ⁻¹' {1})
        (fun _ hω ↦ ⟨hω.2, hω.1.1⟩) hosd.weak.measure_zero_one
    rw [hzero, zero_add, Set.sdiff_eq_compl_inter, Set.inter_comm (Xᵢ ⁻¹' {0})ᶜ,
      fin_two_compl_zero] at hsplit
    exact hsplit.symm.trans (congrArg μ (by ext ω; simp; tauto))
  have hXi1_pos : 0 < μ.real (Xᵢ ⁻¹' {1}) := by
    have hm : (μ[|Xⱼ ⁻¹' {1}]).real (Xᵢ ⁻¹' {1}) * μ.real (Xⱼ ⁻¹' {1}) =
        μ.real (Xⱼ ⁻¹' {1} ∩ Xᵢ ⁻¹' {1}) := by
      rw [Measure.real, cond_apply' hmXi1, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← Measure.real, ← Measure.real]
      have hne : μ.real (Xⱼ ⁻¹' {1}) ≠ 0 := hXj1_pos.ne'
      field_simp
    have hinter_pos : 0 < μ.real (Xⱼ ⁻¹' {1} ∩ Xᵢ ⁻¹' {1}) := by
      rw [← hm, ← one_sub_condSensOneProb hosd.weak.measurable_X hXj1]
      exact mul_pos h1_sub_δ₂_pos hXj1_pos
    exact hinter_pos.trans_le (measureReal_mono Set.inter_subset_right)
  have hXi1_ne : μ (Xᵢ ⁻¹' {1}) ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hXi1_pos
  have hMi1_pos : 0 < μ.real (Mᵢ ⁻¹' {1}) := hosd.measureReal_M_one_pos hXi1_pos
  have hrel_prob : (μ[|Xᵢ ⁻¹' {1}]).real (Mᵢ ⁻¹' {1}) = 1 - Real.exp (-εᵢ) := by
    have h1_nn : 0 ≤ 1 - Real.exp (-εᵢ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hosd.eps_pos.le))
    rw [Measure.real, cond_apply hmXi1, hosd.weak.measure_one_one, mul_comm (ENNReal.ofReal _),
      ← mul_assoc, ENNReal.inv_mul_cancel hXi1_ne (measure_ne_top μ _), one_mul,
      ENNReal.toReal_ofReal h1_nn]
  have hc_formula : ∀ b : Fin 2, μ (Xⱼ ⁻¹' {b}) ≠ 0 →
      (μ[|Mᵢ ⁻¹' {1}]).real (Xⱼ ⁻¹' {b}) =
        (μ.real (Mᵢ ⁻¹' {1}))⁻¹ * ((1 - Real.exp (-εᵢ)) *
          ((μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {1}) * μ.real (Xⱼ ⁻¹' {b}))) := fun b hXjb ↦ by
    have hXjb_ne : μ.real (Xⱼ ⁻¹' {b}) ≠ 0 :=
      (ENNReal.toReal_pos hXjb (measure_ne_top μ _)).ne'
    have hbayes : (μ[|Xⱼ ⁻¹' {b}]).real (Xᵢ ⁻¹' {1}) * μ.real (Xⱼ ⁻¹' {b}) =
        μ.real (Xᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {b}) := by
      rw [Measure.real, cond_apply' hmXi1, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← Measure.real, ← Measure.real, Set.inter_comm]; field_simp
    rw [Measure.real, cond_apply hmMi1, hjoint_red b, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← Measure.real, ← Measure.real, hcind.measureReal_inter_eq b 1 hmXi1, hrel_prob,
      ← hbayes]; ring
  rw [hc_formula 0 hXj0, hc_formula 1 hXj1,
    ← one_sub_condSensZeroProb hosd.weak.measurable_X hXj0,
    ← one_sub_condSensOneProb hosd.weak.measurable_X hXj1, releaseLeakageFactor_def]
  have hMi1_ne : μ.real (Mᵢ ⁻¹' {1}) ≠ 0 := hMi1_pos.ne'
  have hrel_ne : 1 - Real.exp (-εᵢ) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hosd.eps_pos))).ne'
  have h1_sub_δ₂_ne : 1 - condSensOneProb μ Xᵢ Xⱼ ≠ 0 := h1_sub_δ₂_pos.ne'
  have hXj1_ne : μ.real (Xⱼ ⁻¹' {1}) ≠ 0 := hXj1_pos.ne'
  field_simp

/-- Concrete multi-attribute instantiation of `dependent_posterior_ratio_released` on
`osdprrPiMeasure μ P hP ε`. -/
theorem dependent_posterior_ratio_released_osdprrPiMeasure {ι : Type*} [Fintype ι]
    {R : ι → Type*} [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    [IsProbabilityMeasure μ] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    {ε : ι → ℝ} {i : ι} (j : ι) (hε : 0 < ε i)
    (hXj0 : μ ((fun r ↦ P j (r j)) ⁻¹' {0}) ≠ 0)
    (hXj1 : μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) ≠ 1) :
    ((osdprrPiMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {1}]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {0}) /
      ((osdprrPiMeasure μ P hP ε)[|(fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {1}]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {1}) =
      releaseLeakageFactor
        (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
        (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j))) *
        (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}) / μ.real ((fun r ↦ P j (r j)) ⁻¹' {1})) := by
  have h0 := osdprrPiMeasure_sens_preimage μ P hP ε j 0
  have h1 := osdprrPiMeasure_sens_preimage μ P hP ε j 1
  have hmain := dependent_posterior_ratio_released
    (isOSDPRRMechanism_osdprrPiMeasure μ P hP hε)
    (condIndep_osdprrPiMeasure μ P hP j hε.le) (by rwa [h0]) (by rwa [h1])
    (by rwa [condSensOneProb_osdprrPiMeasure])
  rw [condSensZeroProb_osdprrPiMeasure, condSensOneProb_osdprrPiMeasure] at hmain
  rw [hmain]; simp only [Measure.real, h0, h1]

end ReleasePosteriorRatio

end Papers.arxiv_2112_09771
