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

public import Papers.arxiv_2112_09771.Model

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Exclusion-Attack Freedom, Dependent-Attribute Failure, and OSDPRR Mechanism Satisfaction

Formalizes the exclusion-attack analysis from `Model.tex`
(`\label{sec:model}`, lines 6–35) together with canonical mechanism satisfaction theorems
connecting the Markov-kernel measures of `Papers.arxiv_2112_09771.Model` to the binary
release/sensitivity predicates of `main.tex` (`\label{sec:main}`,
lines 3–22):

1. **Bayes likelihood-ratio criterion (`isExclusionFree_of_cond_le`)**: general sufficient
   condition proving `IsExclusionFree` on a probability space from the conditional output
   likelihood-ratio bound.
2. **Exclusion-attack freedom under independence (`osdprr_isExclusionFree_single`,
   `osdprr_isExclusionFree_pi`)**: OSDPRR satisfies $\epsilon$-freedom from exclusion attacks for
   any single-record prior and for any finite product of independent attribute priors
   (`Model.tex` line 34).
3. **Failure on correlated attributes (`not_isExclusionFree_of_correlated`)**: explicit
   2-attribute correlated probability distribution on `Fin 2 → Fin 2` under which independent
   per-attribute OSDPRR fails $\epsilon_0$-freedom from exclusion attacks (`Model.tex` line 34).
4. **Failure of deterministic suppression (`not_isExclusionFree_deterministic_suppression`)**:
   releasing non-sensitive records and suppressing sensitive records violates `IsExclusionFree`
   for every $\epsilon \in \mathbb{R}$ whenever both a sensitive value and a non-sensitive value
   have positive prior probability (`Model.tex` lines 6–9).
5. **Single-record canonical mechanism satisfaction (`isOSDPRRMechanismWeak_single`,
   `isOSDPRRMechanism_single`)**: the joint measure `osdprrSingleMeasure` satisfies
   `IsOSDPRRMechanismWeak` and `IsOSDPRRMechanism` under standard Lean axioms (multi-attribute and
   repeated-query mechanism satisfaction theorems live in `SingleQuery`).

## Main declarations

- `Papers.arxiv_2112_09771.isExclusionFree_of_cond_le`
- `Papers.arxiv_2112_09771.osdprr_isExclusionFree_single`, `osdprr_isExclusionFree_pi`
- `Papers.arxiv_2112_09771.correlatedTwoAttrPMF`, `correlatedTwoAttrMeasure`,
  `not_isExclusionFree_of_correlated`
- `Papers.arxiv_2112_09771.deterministicSuppression`,
  `not_isExclusionFree_deterministic_suppression`
- `Papers.arxiv_2112_09771.isOSDPRRMechanismWeak_single`, `isOSDPRRMechanism_single`

## Source correspondence

- `Model.tex`:
  - Deterministic suppression vulnerability (lines 6–9): `deterministicSuppression`,
    `not_isExclusionFree_deterministic_suppression`.
  - Exclusion-attack freedom of OSDPRR for independent records and breakdown under dependence
    (line 34): `isExclusionFree_of_cond_le`,
    `osdprr_isExclusionFree_single`, `osdprr_isExclusionFree_pi`,
    `not_isExclusionFree_of_correlated`.
- `main.tex` (`\label{sec:main}`, lines 3–22):
  - Instantiation of `IsOSDPRRMechanismWeak` and `IsOSDPRRMechanism` on `osdprrSingleMeasure`:
    `isOSDPRRMechanismWeak_single`, `isOSDPRRMechanism_single`.

## Formalization Notes

None in this module. All results rely strictly on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2112_09771

/-! ### Bayes criterion for exclusion-attack freedom -/

section CondCriterion

/-- General sufficient condition for $\epsilon$-freedom from exclusion attacks on a probability
space `(Ω, μ)`: if for every sensitive value `x` (`P x = 0`), every measurable output event
`O ⊆ Set.range M`, and every `y` such that both `r = x` and `r = y` have nonzero prior measure,
the conditional output probability satisfies
`(μ[|r ⁻¹' {x}]).real (M ⁻¹' O) ≤ Real.exp ε * (μ[|r ⁻¹' {y}]).real (M ⁻¹' O)`, then
`IsExclusionFree μ r M P ε` holds. -/
theorem isExclusionFree_of_cond_le {Ω R Out : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [MeasurableSingletonClass R] [MeasurableSpace Out]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {r : Ω → R} {M : Ω → Out}
    (hr : Measurable r) (hM : Measurable M) (P : R → Fin 2) (ε : ℝ)
    (hcond : ∀ x : R, P x = 0 →
      ∀ O : Set Out, O ⊆ Set.range M → MeasurableSet O →
        ∀ y : R, μ (r ⁻¹' {x}) ≠ 0 → μ (r ⁻¹' {y}) ≠ 0 →
          (μ[|r ⁻¹' {x}]).real (M ⁻¹' O) ≤
            Real.exp ε * (μ[|r ⁻¹' {y}]).real (M ⁻¹' O)) :
    IsExclusionFree μ r M P ε := by
  rw [isExclusionFree_iff]
  intro x hx O hO hmO y
  by_cases hx0 : μ (r ⁻¹' {x}) = 0
  · simp [Measure.real, hx0, cond_absolutelyContinuous hx0]
  by_cases hy0 : μ (r ⁻¹' {y}) = 0
  · simp [Measure.real, hy0, cond_absolutelyContinuous hy0]
  have hbx :=
    ProbabilityTheory.cond_eq_inv_mul_cond_mul (hM hmO) (hr (measurableSet_singleton x)) μ
  have hby :=
    ProbabilityTheory.cond_eq_inv_mul_cond_mul (hM hmO) (hr (measurableSet_singleton y)) μ
  have hbx_r : (μ[|M ⁻¹' O]).real (r ⁻¹' {x}) =
      ((μ (M ⁻¹' O))⁻¹).toReal * (μ[|r ⁻¹' {x}]).real (M ⁻¹' O) * μ.real (r ⁻¹' {x}) := by
    simp only [Measure.real, hbx, ENNReal.toReal_mul]
  have hby_r : (μ[|M ⁻¹' O]).real (r ⁻¹' {y}) =
      ((μ (M ⁻¹' O))⁻¹).toReal * (μ[|r ⁻¹' {y}]).real (M ⁻¹' O) * μ.real (r ⁻¹' {y}) := by
    simp only [Measure.real, hby, ENNReal.toReal_mul]
  rw [hbx_r, hby_r]
  have hfac : 0 ≤ ((μ (M ⁻¹' O))⁻¹).toReal * μ.real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y}) :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg) measureReal_nonneg
  calc (((μ (M ⁻¹' O))⁻¹).toReal * (μ[|r ⁻¹' {x}]).real (M ⁻¹' O) * μ.real (r ⁻¹' {x})) *
        μ.real (r ⁻¹' {y})
      = (((μ (M ⁻¹' O))⁻¹).toReal * μ.real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y})) *
          (μ[|r ⁻¹' {x}]).real (M ⁻¹' O) := by ring
    _ ≤ (((μ (M ⁻¹' O))⁻¹).toReal * μ.real (r ⁻¹' {x}) * μ.real (r ⁻¹' {y})) *
          (Real.exp ε * (μ[|r ⁻¹' {y}]).real (M ⁻¹' O)) :=
        mul_le_mul_of_nonneg_left (hcond x hx O hO hmO y hx0 hy0) hfac
    _ = Real.exp ε *
          ((((μ (M ⁻¹' O))⁻¹).toReal * (μ[|r ⁻¹' {y}]).real (M ⁻¹' O) * μ.real (r ⁻¹' {y})) *
            μ.real (r ⁻¹' {x})) := by ring

end CondCriterion

/-! ### Shared composition-product helpers -/

section CompProdHelpers

private lemma compProd_prod_eq_mul_of_eq_on {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {S : Set α} (hS : MeasurableSet S) {T : Set β} (hT : MeasurableSet T) {q : ℝ≥0∞}
    (hq : ∀ a ∈ S, κ a T = q) :
    (μ.compProd κ) (S ×ˢ T) = q * μ S := by
  have hcongr : ∫⁻ a in S, κ a T ∂μ = ∫⁻ _ in S, q ∂μ := setLIntegral_congr_fun hS hq
  rw [Measure.compProd_apply_prod hS hT, hcongr, setLIntegral_const]

private lemma compProd_fst_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {S : Set α} (hS : MeasurableSet S) :
    (μ.compProd κ) (Prod.fst ⁻¹' S) = μ S := by
  have hpre : (Prod.fst : α × β → α) ⁻¹' S = S ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  rw [hpre, compProd_prod_eq_mul_of_eq_on μ κ hS MeasurableSet.univ (fun _ _ ↦ measure_univ),
    one_mul]

end CompProdHelpers

/-! ### Exclusion-attack freedom for single-record and independent multi-attribute OSDPRR -/

section IndependentOSDPRR

private lemma osdprrSingleMeasure_cond_snd {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] (μ : Measure R) [IsProbabilityMeasure μ]
    (P : R → Fin 2) (hP : Measurable P) (ε : ℝ) {z : R}
    (hz : osdprrSingleMeasure μ P hP ε (Prod.fst ⁻¹' {z}) ≠ 0)
    {O : Set (Suppressed R)} (hmO : MeasurableSet O) :
    ((osdprrSingleMeasure μ P hP ε)[|Prod.fst ⁻¹' {z}]) (Prod.snd ⁻¹' O) =
      osdprrKernel P hP ε z O := by
  have hfst : osdprrSingleMeasure μ P hP ε (Prod.fst ⁻¹' {z}) = μ {z} := by
    rw [osdprrSingleMeasure_def]
    exact compProd_fst_preimage μ (osdprrKernel P hP ε) (measurableSet_singleton z)
  have hμz : μ {z} ≠ 0 := by rwa [← hfst]
  have hinter : osdprrSingleMeasure μ P hP ε ((Prod.fst ⁻¹' {z}) ∩ (Prod.snd ⁻¹' O)) =
      osdprrKernel P hP ε z O * μ {z} := by
    have hset : (Prod.fst ⁻¹' ({z} : Set R)) ∩ (Prod.snd ⁻¹' O) = {z} ×ˢ O := by
      ext ⟨a, b⟩; simp
    rw [hset, osdprrSingleMeasure_def]
    exact compProd_prod_eq_mul_of_eq_on μ (osdprrKernel P hP ε) (measurableSet_singleton z) hmO
      fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]
  rw [ProbabilityTheory.cond_apply (measurable_fst (measurableSet_singleton z)), hfst, hinter,
    mul_comm (osdprrKernel P hP ε z O), ← mul_assoc,
    ENNReal.inv_mul_cancel hμz (measure_ne_top μ {z}), one_mul]

/-- Single-record OSDPRR satisfies $\epsilon$-freedom from exclusion attacks for any probability
measure `μ` on a measurable space with measurable singletons, measurable policy `P : R → Fin 2`,
and privacy parameter `0 ≤ ε`. -/
theorem osdprr_isExclusionFree_single {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] (μ : Measure R) [IsProbabilityMeasure μ]
    (P : R → Fin 2) (hP : Measurable P) {ε : ℝ} (hε : 0 ≤ ε) :
    IsExclusionFree (osdprrSingleMeasure μ P hP ε) Prod.fst Prod.snd P ε := by
  refine isExclusionFree_of_cond_le _ measurable_fst measurable_snd P ε ?_
  intro x hx O _ hmO y hx0 hy0
  rw [Measure.real, Measure.real, osdprrSingleMeasure_cond_snd μ P hP ε hx0 hmO,
    osdprrSingleMeasure_cond_snd μ P hP ε hy0 hmO]
  have hfin : ENNReal.ofReal (Real.exp ε) * osdprrKernel P hP ε y O ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  calc (osdprrKernel P hP ε x O).toReal
      ≤ (ENNReal.ofReal (Real.exp ε) * osdprrKernel P hP ε y O).toReal :=
        ENNReal.toReal_mono hfin (osdprrKernel_apply_le_exp_mul P hP hε hx y O)
    _ = Real.exp ε * (osdprrKernel P hP ε y O).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)]

private noncomputable def piSplit {ι : Type*} [DecidableEq ι] (α : ι → Type*)
    [∀ j, MeasurableSpace (α j)] (i : ι) :
    (∀ j, α j) ≃ᵐ (∀ j : {j : ι // j ≠ i}, α j.1) × α i where
  toFun f := (fun j ↦ f j.1, f i)
  invFun p j := if h : j = i then h ▸ p.2 else p.1 ⟨j, h⟩
  left_inv f := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro ⟨g, a⟩
    refine Prod.ext ?_ (by simp)
    ext j; simp [j.2]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply i)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun p : (∀ k : {k : ι // k ≠ i}, α k.1) × α i ↦
      if h : j = i then h ▸ p.2 else p.1 ⟨j, h⟩
    by_cases h : j = i
    · subst h
      convert measurable_snd using 1
      ext p; simp
    · convert (measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ i})).comp measurable_fst using 1
      ext p; simp [h]

private lemma measurePreserving_piSplit_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (ν : ∀ j, Measure (α j))
    [∀ j, IsProbabilityMeasure (ν j)] (i : ι) :
    MeasurePreserving (piSplit α i).symm
      ((Measure.pi fun j : {j : ι // j ≠ i} ↦ ν j.1).prod (ν i)) (Measure.pi ν) where
  measurable := (piSplit α i).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [(piSplit α i).symm.map_apply]
    have hpre : (piSplit α i).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : {j : ι // j ≠ i} ↦ s j.1) ×ˢ s i := by
      ext ⟨g, a⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, piSplit]
      refine ⟨fun h ↦ ⟨fun j ↦ by simpa [j.2] using h j.1, by simpa using h i⟩, ?_⟩
      rintro ⟨hrest, hi⟩ j
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simpa [hj] using hrest ⟨j, hj⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, mul_comm,
      ← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ j = i) (fun j ↦ ν j (s j))]
    congr 1
    rw [Subsingleton.elim (Subtype.fintype fun j ↦ j = i) (Fintype.subtypeEq i),
      Fintype.prod_unique]
    rfl

private lemma setLIntegral_pi_eval_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ j, MeasurableSpace (R j)] (μ : ∀ j, Measure (R j))
    [∀ j, IsProbabilityMeasure (μ j)] (i : ι) [MeasurableSingletonClass (R i)]
    (z : R i) {f : (∀ j, R j) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d in Function.eval i ⁻¹' {z}, f d ∂(Measure.pi μ) =
      μ i {z} * ∫⁻ dRest, f ((piSplit R i).symm (dRest, z))
        ∂(Measure.pi fun j : {j : ι // j ≠ i} ↦ μ j.1) := by
  let eR := piSplit R i
  let μRest := Measure.pi fun j : {j : ι // j ≠ i} ↦ μ j.1
  have hS : MeasurableSet (Function.eval i ⁻¹' ({z} : Set (R i))) :=
    (measurable_pi_apply i) (measurableSet_singleton z)
  rw [← lintegral_indicator hS, ← (measurePreserving_piSplit_symm μ i).map_eq,
    lintegral_map (hf.indicator hS) eR.symm.measurable]
  have hind : (fun p : (∀ j : {j : ι // j ≠ i}, R j.1) × R i ↦
      (Function.eval i ⁻¹' ({z} : Set (R i))).indicator f (eR.symm p)) =
      (Set.univ ×ˢ ({z} : Set (R i))).indicator (fun p ↦ f (eR.symm p)) := by
    ext ⟨g, a⟩
    have hmem : eR.symm (g, a) ∈ Function.eval i ⁻¹' ({z} : Set (R i)) ↔
        (g, a) ∈ (Set.univ : Set (∀ j : {j : ι // j ≠ i}, R j.1)) ×ˢ ({z} : Set (R i)) := by
      simp [eR, piSplit]
    by_cases ha : (g, a) ∈ (Set.univ : Set _) ×ˢ ({z} : Set (R i))
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hmem.mpr ha)]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt hmem.mp ha)]
  rw [hind, lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton z)),
    ← Measure.compProd_const,
    Measure.setLIntegral_compProd (f := fun p ↦ f (eR.symm p)) (hf.comp eR.symm.measurable)
      MeasurableSet.univ (measurableSet_singleton z)]
  simp only [Kernel.const_apply, setLIntegral_univ]
  have hinner : ∀ dRest : ∀ j : {j : ι // j ≠ i}, R j.1,
      ∫⁻ a in ({z} : Set (R i)), f (eR.symm (dRest, a)) ∂(μ i) =
        μ i {z} * f (eR.symm (dRest, z)) := by
    intro dRest
    have hc : ∫⁻ a in ({z} : Set (R i)), f (eR.symm (dRest, a)) ∂(μ i) =
        ∫⁻ _ in ({z} : Set (R i)), f (eR.symm (dRest, z)) ∂(μ i) :=
      setLIntegral_congr_fun (measurableSet_singleton z) fun a ha ↦ by
        rw [Set.mem_singleton_iff.mp ha]
    rw [hc, setLIntegral_const, mul_comm]
  simp_rw [hinner]
  exact lintegral_const_mul _
    (hf.comp (eR.symm.measurable.comp (measurable_id.prodMk measurable_const)))

private lemma osdprrPiKernel_split_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ j, MeasurableSpace (R j)] (P : ∀ j, R j → Fin 2)
    (hP : ∀ j, Measurable (P j)) (ε : ι → ℝ) (i : ι) (z : R i)
    (dRest : ∀ j : {j : ι // j ≠ i}, R j.1)
    {O : Set (∀ j, Suppressed (R j))} (hmO : MeasurableSet O) :
    osdprrPiKernel P hP ε ((piSplit R i).symm (dRest, z)) O =
      ∫⁻ oRest, osdprrKernel (P i) (hP i) (ε i) z
        (Prod.mk oRest ⁻¹' ((piSplit (fun j ↦ Suppressed (R j)) i).symm ⁻¹' O))
        ∂(Measure.pi fun j : {j : ι // j ≠ i} ↦
            osdprrKernel (P j.1) (hP j.1) (ε j.1) (dRest j)) := by
  let eOut := piSplit (fun j ↦ Suppressed (R j)) i
  let d := (piSplit R i).symm (dRest, z)
  have hmp := measurePreserving_piSplit_symm (fun j ↦ osdprrKernel (P j) (hP j) (ε j) (d j)) i
  rw [osdprrPiKernel_apply, ← hmp.map_eq, eOut.symm.map_apply]
  have hdi : d i = z := by simp [d, piSplit]
  have hdrest : (fun j : {j : ι // j ≠ i} ↦ osdprrKernel (P j.1) (hP j.1) (ε j.1) (d j.1)) =
      fun j : {j : ι // j ≠ i} ↦ osdprrKernel (P j.1) (hP j.1) (ε j.1) (dRest j) := by
    ext j s _
    have hdj : d j.1 = dRest j := by simp [d, piSplit, j.2]
    rw [hdj]
  rw [hdi, hdrest, ← Measure.compProd_const, Measure.compProd_apply (eOut.symm.measurable hmO)]
  rfl

/-- Multi-attribute OSDPRR satisfies $\epsilon_i$-freedom from exclusion attacks on attribute `i`
whenever the database attributes are drawn from an independent product measure `Measure.pi μ` and
`0 ≤ ε i`. -/
theorem osdprr_isExclusionFree_pi {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, MeasurableSpace (R i)] (μ : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (μ i)] (P : ∀ i, R i → Fin 2)
    (hP : ∀ i, Measurable (P i)) (ε : ι → ℝ) (i : ι)
    [MeasurableSingletonClass (R i)] (hε : 0 ≤ ε i) :
    IsExclusionFree (osdprrPiMeasure (Measure.pi μ) P hP ε)
      (fun p ↦ p.1 i) Prod.snd (P i) (ε i) := by
  classical
  let ν := osdprrPiMeasure (Measure.pi μ) P hP ε
  let r_i : (∀ j, R j) × (∀ j, Suppressed (R j)) → R i := fun p ↦ p.1 i
  have hr_i : Measurable r_i := (measurable_pi_apply i).comp measurable_fst
  refine isExclusionFree_of_cond_le ν hr_i measurable_snd (P i) (ε i) ?_
  intro x hx O _ hmO y hx0 hy0
  let μRest := Measure.pi fun j : {j : ι // j ≠ i} ↦ μ j.1
  let g : R i → (∀ j : {j : ι // j ≠ i}, R j.1) → ℝ≥0∞ :=
    fun z dRest ↦ osdprrPiKernel P hP ε ((piSplit R i).symm (dRest, z)) O
  have hcond_eq : ∀ z : R i, ν (r_i ⁻¹' {z}) ≠ 0 →
      (ν[|r_i ⁻¹' {z}]) (Prod.snd ⁻¹' O) = ∫⁻ dRest, g z dRest ∂μRest := by
    intro z hz
    have hm_eval : MeasurableSet (Function.eval i ⁻¹' ({z} : Set (R i))) :=
      (measurable_pi_apply i) (measurableSet_singleton z)
    have hνz : ν (r_i ⁻¹' {z}) = μ i {z} := by
      have hpre : r_i ⁻¹' ({z} : Set (R i)) =
          Prod.fst ⁻¹' (Function.eval i ⁻¹' ({z} : Set (R i))) := rfl
      rw [hpre, show ν = (Measure.pi μ).compProd (osdprrPiKernel P hP ε) from
        osdprrPiMeasure_def (Measure.pi μ) P hP ε, compProd_fst_preimage _ _ hm_eval]
      exact (measurePreserving_eval μ i).measure_preimage
        (measurableSet_singleton z).nullMeasurableSet
    have hμz0 : μ i {z} ≠ 0 := by rwa [← hνz]
    have hνinter : ν ((r_i ⁻¹' {z}) ∩ (Prod.snd ⁻¹' O)) =
        μ i {z} * ∫⁻ dRest, g z dRest ∂μRest := by
      have hpre : (r_i ⁻¹' ({z} : Set (R i))) ∩ (Prod.snd ⁻¹' O) =
          (Function.eval i ⁻¹' ({z} : Set (R i))) ×ˢ O := by ext ⟨d, o⟩; simp [r_i]
      rw [hpre, show ν = (Measure.pi μ).compProd (osdprrPiKernel P hP ε) from
        osdprrPiMeasure_def (Measure.pi μ) P hP ε, Measure.compProd_apply_prod hm_eval hmO]
      exact setLIntegral_pi_eval_singleton μ i z ((osdprrPiKernel P hP ε).measurable_coe hmO)
    rw [ProbabilityTheory.cond_apply (hr_i (measurableSet_singleton z)), hνz, hνinter,
      ← mul_assoc, ENNReal.inv_mul_cancel hμz0 (measure_ne_top (μ i) {z}), one_mul]
  rw [Measure.real, Measure.real, hcond_eq x hx0, hcond_eq y hy0]
  have hg_le : ∀ dRest, g x dRest ≤ ENNReal.ofReal (Real.exp (ε i)) * g y dRest := by
    intro dRest
    dsimp only [g]
    rw [osdprrPiKernel_split_apply P hP ε i x dRest hmO,
      osdprrPiKernel_split_apply P hP ε i y dRest hmO]
    let S := (piSplit (fun j ↦ Suppressed (R j)) i).symm ⁻¹' O
    have hS : MeasurableSet S := (piSplit (fun j ↦ Suppressed (R j)) i).symm.measurable hmO
    have hmeas_y : Measurable (fun oRest : ∀ j : {j : ι // j ≠ i}, Suppressed (R j.1) ↦
        osdprrKernel (P i) (hP i) (ε i) y (Prod.mk oRest ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left
        (κ := Kernel.const _ (osdprrKernel (P i) (hP i) (ε i) y)) hS
    rw [← lintegral_const_mul _ hmeas_y]
    exact lintegral_mono fun oRest ↦
      osdprrKernel_apply_le_exp_mul (P i) (hP i) hε hx y (Prod.mk oRest ⁻¹' S)
  have hg_meas_y : Measurable (g y) :=
    ((osdprrPiKernel P hP ε).measurable_coe hmO).comp
      ((piSplit R i).symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hint_le : ∫⁻ dRest, g x dRest ∂μRest ≤
      ENNReal.ofReal (Real.exp (ε i)) * ∫⁻ dRest, g y dRest ∂μRest := by
    rw [← lintegral_const_mul _ hg_meas_y]
    exact lintegral_mono hg_le
  have hgy_le_one : ∫⁻ dRest, g y dRest ∂μRest ≤ 1 :=
    (lintegral_mono fun _ ↦ prob_le_one).trans (by simp [μRest])
  have hfin : ENNReal.ofReal (Real.exp (ε i)) * ∫⁻ dRest, g y dRest ∂μRest ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hgy_le_one)
  calc (∫⁻ dRest, g x dRest ∂μRest).toReal
      ≤ (ENNReal.ofReal (Real.exp (ε i)) * ∫⁻ dRest, g y dRest ∂μRest).toReal :=
        ENNReal.toReal_mono hfin hint_le
    _ = Real.exp (ε i) * (∫⁻ dRest, g y dRest ∂μRest).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg (ε i))]

end IndependentOSDPRR

/-! ### Failure of exclusion-attack freedom on correlated attributes -/

section CorrelatedCounterexample

private noncomputable def correlatedWeight (d : Fin 2 → Fin 2) : ℝ≥0 :=
  if d 0 = 0 then if d 1 = 0 then 3 / 10 else 2 / 10
  else if d 1 = 0 then 4 / 10 else 1 / 10

private def twoAttrPair (a b : Fin 2) : Fin 2 → Fin 2 :=
  fun i ↦ if i = 0 then a else b

private lemma sum_fin2_arrow {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ d : Fin 2 → Fin 2, f d =
      f (twoAttrPair 0 0) + f (twoAttrPair 0 1) +
        (f (twoAttrPair 1 0) + f (twoAttrPair 1 1)) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Fin 2).toEquiv
  rw [Fintype.sum_equiv e f (fun p ↦ f (twoAttrPair p.1 p.2)) (fun d ↦
      congrArg f (funext fun i ↦ by
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> rfl)),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

/-- Concrete correlated 2-attribute probability mass function on `Fin 2 → Fin 2` assigning
`(0, 0) ↦ 3/10`, `(0, 1) ↦ 2/10`, `(1, 0) ↦ 4/10`, and `(1, 1) ↦ 1/10`. -/
noncomputable def correlatedTwoAttrPMF : PMF (Fin 2 → Fin 2) :=
  PMF.ofFintype (fun d ↦ (correlatedWeight d : ℝ≥0∞)) (by
    rw [sum_fin2_arrow]
    simp only [twoAttrPair, correlatedWeight, ↓reduceIte, one_ne_zero]
    norm_cast; norm_num)

/-- Pointwise evaluation formula for `correlatedTwoAttrPMF`. -/
@[simp]
lemma correlatedTwoAttrPMF_apply (d : Fin 2 → Fin 2) :
    correlatedTwoAttrPMF d =
      if d 0 = 0 then if d 1 = 0 then (3 / 10 : ℝ≥0∞) else 2 / 10
      else if d 1 = 0 then 4 / 10 else 1 / 10 := by
  simp only [correlatedTwoAttrPMF, PMF.ofFintype_apply, correlatedWeight]
  split_ifs <;> simp [ENNReal.coe_div]

/-- Probability measure on `Fin 2 → Fin 2` induced by `correlatedTwoAttrPMF`. -/
noncomputable def correlatedTwoAttrMeasure : Measure (Fin 2 → Fin 2) :=
  correlatedTwoAttrPMF.toMeasure

/-- Unfolding formula for `correlatedTwoAttrMeasure`. -/
lemma correlatedTwoAttrMeasure_def :
    correlatedTwoAttrMeasure = correlatedTwoAttrPMF.toMeasure := by
  rfl

/-- `correlatedTwoAttrMeasure` is a probability measure on `Fin 2 → Fin 2`. -/
instance isProbabilityMeasure_correlatedTwoAttrMeasure :
    IsProbabilityMeasure correlatedTwoAttrMeasure := by
  rw [correlatedTwoAttrMeasure_def]; infer_instance

/-- On the correlated 2-attribute distribution `correlatedTwoAttrMeasure` (`(0,0) ↦ 3/10`,
`(0,1) ↦ 2/10`, `(1,0) ↦ 4/10`, `(1,1) ↦ 1/10`) with identity policies `P _ r = r` and budgets
`ε 0 = Real.log (3 / 2)`, `ε 1 = 1`, independent per-attribute OSDPRR violates
$\epsilon_0$-freedom from exclusion attacks on attribute `0`. -/
theorem not_isExclusionFree_of_correlated :
    ¬ IsExclusionFree
        (osdprrPiMeasure correlatedTwoAttrMeasure (fun _ r ↦ r) (fun _ ↦ measurable_id)
          ![Real.log (3 / 2), 1])
        (fun p ↦ p.1 0) Prod.snd (fun r ↦ r) (Real.log (3 / 2)) := by
  intro hexcl
  classical
  rw [isExclusionFree_iff] at hexcl
  let P : Fin 2 → Fin 2 → Fin 2 := fun _ r ↦ r
  let hP : ∀ i : Fin 2, Measurable (P i) := fun _ ↦ measurable_id
  let ε : Fin 2 → ℝ := ![Real.log (3 / 2), 1]
  let ν := osdprrPiMeasure correlatedTwoAttrMeasure P hP ε
  let r₀ : (Fin 2 → Fin 2) × (Fin 2 → Suppressed (Fin 2)) → Fin 2 := fun p ↦ p.1 0
  let O : Set (Fin 2 → Suppressed (Fin 2)) :=
    Set.univ.pi fun j : Fin 2 ↦ if j = 0 then Set.univ else {released 1}
  have hmO : MeasurableSet O := by
    refine MeasurableSet.univ_pi fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_singleton_released 1
  have hineq := hexcl 0 rfl O (fun o _ ↦ ⟨(0, o), rfl⟩) hmO 1
  change (ν[|Prod.snd ⁻¹' O]).real (r₀ ⁻¹' {0}) * ν.real (r₀ ⁻¹' {1}) ≤
      Real.exp (Real.log (3 / 2)) *
        ((ν[|Prod.snd ⁻¹' O]).real (r₀ ⁻¹' {1}) * ν.real (r₀ ⁻¹' {0})) at hineq
  have hkern_O : ∀ d : Fin 2 → Fin 2, osdprrPiKernel P hP ε d O =
      if d 1 = 0 then 0 else ENNReal.ofReal (1 - Real.exp (-1)) := by
    intro d
    dsimp only [O]
    rw [osdprrPiKernel_apply, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, one_ne_zero, measure_univ, one_mul, osdprrKernel_apply]
    rw [(osdprrPMF (P 1) (ε 1) (d 1)).toMeasure_apply_singleton (released 1)
      (measurableSet_singleton_released 1)]
    have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
    rcases hd1 with h0 | h1
    · simp [h0, P, ε]
    · simp only [h1, one_ne_zero, ↓reduceIte]
      exact osdprrPMF_apply_released_self_of_one (by norm_num : (0 : ℝ) ≤ 1) rfl
  have hm_ev₀ : ∀ b : Fin 2, MeasurableSet ((fun d : Fin 2 → Fin 2 ↦ d 0) ⁻¹' {b}) :=
    fun b ↦ (measurable_pi_apply 0) (measurableSet_singleton b)
  have hpmf_wt : ∀ d : Fin 2 → Fin 2, correlatedTwoAttrPMF d = (correlatedWeight d : ℝ≥0∞) :=
    fun _ ↦ by simp only [correlatedTwoAttrPMF, PMF.ofFintype_apply]
  have hprior : ∀ b : Fin 2, ν (r₀ ⁻¹' {b}) = (1 / 2 : ℝ≥0) := by
    intro b
    have hpre : r₀ ⁻¹' {b} = Prod.fst ⁻¹' ((fun d : Fin 2 → Fin 2 ↦ d 0) ⁻¹' {b}) := rfl
    rw [hpre, show ν = correlatedTwoAttrMeasure.compProd (osdprrPiKernel P hP ε) from
      osdprrPiMeasure_def _ P hP ε, compProd_fst_preimage _ _ (hm_ev₀ b),
      correlatedTwoAttrMeasure_def, PMF.toMeasure_apply_fintype, sum_fin2_arrow]
    repeat rw [Set.indicator_apply]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;>
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, twoAttrPair, hpmf_wt,
          correlatedWeight, ↓reduceIte, one_ne_zero, zero_ne_one, zero_add, add_zero]
        norm_cast; norm_num
  have hjoint : ∀ b : Fin 2, ν (Prod.snd ⁻¹' O ∩ r₀ ⁻¹' {b}) =
      ((if b = 0 then (2 / 10 : ℝ≥0) else (1 / 10 : ℝ≥0)) : ℝ≥0∞) *
        ENNReal.ofReal (1 - Real.exp (-1)) := by
    intro b
    have hpre : Prod.snd ⁻¹' O ∩ r₀ ⁻¹' {b} = ((fun d : Fin 2 → Fin 2 ↦ d 0) ⁻¹' {b}) ×ˢ O := by
      ext ⟨d, o⟩; simp [r₀, and_comm]
    rw [hpre, show ν = correlatedTwoAttrMeasure.compProd (osdprrPiKernel P hP ε) from
      osdprrPiMeasure_def _ P hP ε, Measure.compProd_apply_prod (hm_ev₀ b) hmO,
      ← lintegral_indicator (hm_ev₀ b), correlatedTwoAttrMeasure_def,
      lintegral_fintype (μ := correlatedTwoAttrPMF.toMeasure)]
    simp_rw [correlatedTwoAttrPMF.toMeasure_apply_singleton _ (measurableSet_singleton _),
      hpmf_wt]
    rw [sum_fin2_arrow]
    repeat rw [Set.indicator_apply]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;>
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, twoAttrPair, hkern_O,
          correlatedWeight, ↓reduceIte, one_ne_zero, zero_ne_one, zero_mul, add_zero, zero_add]
        rw [mul_comm]
  have hMO : ν (Prod.snd ⁻¹' O) = (3 / 10 : ℝ≥0) * ENNReal.ofReal (1 - Real.exp (-1)) := by
    have hr0_meas : MeasurableSet (r₀ ⁻¹' ({0} : Set (Fin 2))) :=
      ((measurable_pi_apply 0).comp measurable_fst) (measurableSet_singleton 0)
    have hsplit := measure_inter_add_sdiff (Prod.snd ⁻¹' O) hr0_meas (μ := ν)
    have hcompl : (r₀ ⁻¹' ({0} : Set (Fin 2)))ᶜ = r₀ ⁻¹' {1} := by
      ext ω
      have h : r₀ ω = 0 ∨ r₀ ω = 1 := by omega
      rcases h with h | h <;> simp [h]
    rw [Set.sdiff_eq_compl_inter, Set.inter_comm (r₀ ⁻¹' {0})ᶜ, hcompl,
      hjoint 0, hjoint 1] at hsplit
    simp only [↓reduceIte, one_ne_zero] at hsplit
    rw [← hsplit, ← add_mul]
    congr 1; norm_cast; norm_num
  have hq_ne0 : ENNReal.ofReal (1 - Real.exp (-1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
  have h310_ne0 : ((3 / 10 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_cast; norm_num
  have hcond_val : ∀ b : Fin 2, (ν[|Prod.snd ⁻¹' O]).real (r₀ ⁻¹' {b}) =
      if b = 0 then 2 / 3 else 1 / 3 := by
    intro b
    rw [Measure.real, ProbabilityTheory.cond_apply (measurable_snd hmO), hMO, hjoint b,
      ENNReal.mul_inv (Or.inl h310_ne0) (Or.inl ENNReal.coe_ne_top)]
    have hc : ∀ a : ℝ≥0∞,
        (((3 / 10 : ℝ≥0) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹) *
          (a * ENNReal.ofReal (1 - Real.exp (-1))) = ((3 / 10 : ℝ≥0) : ℝ≥0∞)⁻¹ * a := fun a ↦ by
      calc (((3 / 10 : ℝ≥0) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (1 - Real.exp (-1)))⁻¹) *
            (a * ENNReal.ofReal (1 - Real.exp (-1)))
          = ((3 / 10 : ℝ≥0) : ℝ≥0∞)⁻¹ * a *
              ((ENNReal.ofReal (1 - Real.exp (-1)))⁻¹ *
                ENNReal.ofReal (1 - Real.exp (-1))) := by ac_rfl
        _ = ((3 / 10 : ℝ≥0) : ℝ≥0∞)⁻¹ * a := by
              rw [ENNReal.inv_mul_cancel hq_ne0 ENNReal.ofReal_ne_top, mul_one]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;>
      · simp only [↓reduceIte, one_ne_zero, hc, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.coe_toReal]
        norm_num
  have hprior_real : ∀ b : Fin 2, ν.real (r₀ ⁻¹' {b}) = 1 / 2 := fun b ↦ by
    rw [Measure.real, hprior b, ENNReal.coe_toReal]; norm_num
  rw [hcond_val 0, hcond_val 1, hprior_real 0, hprior_real 1,
    Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hineq
  simp only [↓reduceIte, one_ne_zero] at hineq
  norm_num at hineq

end CorrelatedCounterexample

/-! ### Failure of deterministic suppression -/

section DeterministicSuppression

/-- Deterministic suppression policy: outputs `suppressed` when `P r = 0` (sensitive) and
releases `released r` when `P r = 1` (non-sensitive). -/
def deterministicSuppression {R : Type*} (P : R → Fin 2) (r : R) : Suppressed R :=
  if P r = 0 then suppressed else released r

/-- Unfolding formula for `deterministicSuppression`. -/
lemma deterministicSuppression_def {R : Type*} (P : R → Fin 2) (r : R) :
    deterministicSuppression P r = if P r = 0 then suppressed else released r := by
  rfl

/-- `deterministicSuppression` outputs `suppressed` on sensitive records (`P r = 0`). -/
@[simp, grind =]
lemma deterministicSuppression_of_zero {R : Type*} {P : R → Fin 2} {r : R} (hr : P r = 0) :
    deterministicSuppression P r = suppressed := by
  simp [deterministicSuppression, hr]

/-- `deterministicSuppression` outputs `released r` on non-sensitive records (`P r = 1`). -/
@[simp, grind =]
lemma deterministicSuppression_of_one {R : Type*} {P : R → Fin 2} {r : R} (hr : P r = 1) :
    deterministicSuppression P r = released r := by
  simp [deterministicSuppression, hr]

/-- `deterministicSuppression P r = suppressed` if and only if `P r = 0`. -/
@[simp]
lemma deterministicSuppression_eq_suppressed_iff {R : Type*} (P : R → Fin 2) (r : R) :
    deterministicSuppression P r = suppressed ↔ P r = 0 := by
  rw [← releaseIndicator_eq_zero_iff, deterministicSuppression_def]
  split_ifs with h <;> simp [h]

/-- `deterministicSuppression P` is measurable whenever `P` is measurable. -/
lemma measurable_deterministicSuppression {R : Type*} [MeasurableSpace R] {P : R → Fin 2}
    (hP : Measurable P) : Measurable (deterministicSuppression P) :=
  Measurable.ite (hP (measurableSet_singleton 0)) measurable_const measurable_inl

/-- Deterministic suppression violates $\epsilon$-freedom from exclusion attacks for every
$\epsilon \in \mathbb{R}$ whenever both a sensitive value `x` (`P x = 0`) and a non-sensitive
value `y` (`P y = 1`) have positive prior measure. -/
theorem not_isExclusionFree_deterministic_suppression {Ω R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace R] (μ : Measure Ω) [IsFiniteMeasure μ]
    {r : Ω → R} (hr : Measurable r) {P : R → Fin 2} (hP : Measurable P)
    {x y : R} (hx : P x = 0) (hy : P y = 1)
    (hμx : μ (r ⁻¹' {x}) ≠ 0) (hμy : μ (r ⁻¹' {y}) ≠ 0) (ε : ℝ) :
    ¬ IsExclusionFree μ r (fun ω ↦ deterministicSuppression P (r ω)) P ε := by
  intro hexcl
  rw [isExclusionFree_iff] at hexcl
  let M : Ω → Suppressed R := fun ω ↦ deterministicSuppression P (r ω)
  have hm_sup : MeasurableSet (M ⁻¹' ({suppressed} : Set (Suppressed R))) := by
    rw [show M ⁻¹' ({suppressed} : Set (Suppressed R)) = (P ∘ r) ⁻¹' {0} by ext ω; simp [M]]
    exact (hP.comp hr) (measurableSet_singleton 0)
  have hne : (r ⁻¹' {x}).Nonempty := by
    by_contra hemp
    exact hμx (by simp [Set.not_nonempty_iff_eq_empty.mp hemp])
  obtain ⟨ω₀, hω₀⟩ := hne
  have hrange : ({suppressed} : Set (Suppressed R)) ⊆ Set.range M := by
    rw [Set.singleton_subset_iff]
    exact ⟨ω₀, by dsimp [M]; rw [Set.mem_preimage.mp hω₀, deterministicSuppression_of_zero hx]⟩
  have hineq := hexcl x hx {suppressed} hrange (measurableSet_singleton_suppressed R) y
  have hinter_y : M ⁻¹' {suppressed} ∩ r ⁻¹' {y} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      deterministicSuppression_eq_suppressed_iff, Set.mem_empty_iff_false, iff_false, not_and, M]
    intro hPr hryw
    rw [hryw, hy] at hPr
    exact absurd hPr (by decide)
  have hcy0 : (μ[|M ⁻¹' {suppressed}]).real (r ⁻¹' {y}) = 0 := by
    rw [Measure.real, ProbabilityTheory.cond_apply hm_sup, hinter_y, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  have hsub_x : r ⁻¹' {x} ⊆ M ⁻¹' {suppressed} := fun ω hω ↦ by
    change deterministicSuppression P (r ω) = suppressed
    rw [Set.mem_preimage.mp hω, deterministicSuppression_of_zero hx]
  have hM0 : μ (M ⁻¹' {suppressed}) ≠ 0 := fun h0 ↦ hμx (measure_mono_null hsub_x h0)
  have hcx_pos : 0 < (μ[|M ⁻¹' {suppressed}]).real (r ⁻¹' {x}) := by
    rw [Measure.real, ProbabilityTheory.cond_apply hm_sup, Set.inter_eq_right.mpr hsub_x]
    exact ENNReal.toReal_pos
      (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)) hμx)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hM0) (measure_ne_top μ _))
  have hy_pos : 0 < μ.real (r ⁻¹' {y}) := ENNReal.toReal_pos hμy (measure_ne_top μ _)
  rw [hcy0, zero_mul, mul_zero] at hineq
  linarith [mul_pos hcx_pos hy_pos]

end DeterministicSuppression

/-! ### Canonical OSDPRR mechanism satisfaction theorems -/

section CanonicalSatisfaction

/-- `osdprrSingleMeasure μ P hP ε` satisfies `IsOSDPRRMechanismWeak` for every `0 ≤ ε`. -/
theorem isOSDPRRMechanismWeak_single {R : Type*} [MeasurableSpace R] (μ : Measure R)
    [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P) {ε : ℝ} (hε : 0 ≤ ε) :
    IsOSDPRRMechanismWeak (osdprrSingleMeasure μ P hP ε)
      (fun p ↦ P p.1) (fun p ↦ releaseIndicator p.2) ε := by
  rw [isOSDPRRMechanismWeak_def]
  let X : R × Suppressed R → Fin 2 := fun p ↦ P p.1
  let M : R × Suppressed R → Fin 2 := fun p ↦ releaseIndicator p.2
  have hX_meas : ∀ b : Fin 2, osdprrSingleMeasure μ P hP ε (X ⁻¹' {b}) = μ (P ⁻¹' {b}) := by
    intro b
    rw [osdprrSingleMeasure_def]
    exact compProd_fst_preimage μ (osdprrKernel P hP ε) (hP (measurableSet_singleton b))
  have hXM_inter : ∀ b : Fin 2,
      X ⁻¹' {b} ∩ M ⁻¹' {0} = (P ⁻¹' {b}) ×ˢ ({suppressed} : Set (Suppressed R)) := by
    intro b; ext ⟨r, o⟩; simp [X, M]
  refine ⟨hε, hP.comp measurable_fst, measurable_releaseIndicator.comp measurable_snd, ?_, ?_⟩
  · rw [hXM_inter 0, hX_meas 0, osdprrSingleMeasure_def,
      compProd_prod_eq_mul_of_eq_on μ (osdprrKernel P hP ε) (hP (measurableSet_singleton 0))
        (measurableSet_singleton_suppressed R) fun r hr ↦ ?_, one_mul]
    rw [osdprrKernel_apply,
      (osdprrPMF P ε r).toMeasure_apply_singleton suppressed
        (measurableSet_singleton_suppressed R),
      osdprrPMF_apply_suppressed_of_zero ε hr]
  · rw [hXM_inter 1, hX_meas 1, osdprrSingleMeasure_def]
    exact compProd_prod_eq_mul_of_eq_on μ (osdprrKernel P hP ε) (hP (measurableSet_singleton 1))
      (measurableSet_singleton_suppressed R) fun r hr ↦ by
        rw [osdprrKernel_apply,
          (osdprrPMF P ε r).toMeasure_apply_singleton suppressed
            (measurableSet_singleton_suppressed R),
          osdprrPMF_apply_suppressed_of_one hε hr]

/-- `osdprrSingleMeasure μ P hP ε` satisfies `IsOSDPRRMechanism` whenever `0 < ε`. -/
theorem isOSDPRRMechanism_single {R : Type*} [MeasurableSpace R] (μ : Measure R)
    [IsProbabilityMeasure μ] (P : R → Fin 2) (hP : Measurable P) {ε : ℝ} (hε : 0 < ε) :
    IsOSDPRRMechanism (osdprrSingleMeasure μ P hP ε)
      (fun p ↦ P p.1) (fun p ↦ releaseIndicator p.2) ε := by
  have hw := isOSDPRRMechanismWeak_single μ P hP hε.le
  rw [isOSDPRRMechanismWeak_def] at hw
  rw [isOSDPRRMechanism_def]
  exact ⟨hε, hw.2⟩

end CanonicalSatisfaction

end Papers.arxiv_2112_09771
