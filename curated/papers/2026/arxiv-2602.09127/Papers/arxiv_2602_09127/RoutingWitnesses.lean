module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09127.ChannelEnrichment
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools

/-!
# Multi-Decoder Routing Risk Optimality and Joint Haystack Witnesses

Multi-decoder inspected-record transcript APIs and population risk lower bound (`eq:risk-pop`) on
`DecoderRouting`, together with joint non-vacuity witnesses inhabiting `DecoderRouting`,
`IsGlobalTargetChannel`, `IsDecoupledClaimChannel`, `IsHaystackChannel`, and `IsBudgetPolicy` for
`arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.DecoderRouting.inspectedRecords`,
  `DecoderRouting.decoderObs`, `DecoderRouting.sum_card_inspectedSet_le`,
  `DecoderRouting.populationLogLossRisk_ge`: inspected public record transcripts, decoder
  observations $(U^m, I_j)$, capacity bound, and multi-decoder population risk optimality.
- `Papers.arxiv_2602_09127.exists_nontrivial_decoderRouting`: non-degenerate `DecoderRouting`
  instantiation with $m = 3$, $N = 2$, `totalCapacity = 2 < 3`, and positive Bayes log-loss.
- `Papers.arxiv_2602_09127.exists_nontrivial_haystack_witnesses`: joint non-degenerate binary
  channel and policy witness ($K = 2$, $B = 1$, $p = 1/2$, $J = 1$, $I_{\mathrm{ver}} = 1$)
  achieving positive information gain $\mathrm{H}(\Theta) - D(2, 1) \ge 1/2$.

## Source correspondence

- `sections/system_model.tex`: multi-decoder routing and population risk `\label{eq:risk-pop}`
  (`lines 29–60`), channel specializations (`lines 99–106`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

private lemma indepFun_zero_measure {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (f : Ω → α) (g : Ω → β) : IndepFun f g (0 : Measure Ω) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _; simp

section RoutingAndWitnesses

/-- Inspected public record transcript $I_j = \{X_i : i \in S_j\}$ for decoder $j$, represented as
`Option 𝓧` coordinates on `Fin m` (`some (X i ω)` for $i \in S_j(\omega)$, `none` otherwise). -/
def DecoderRouting.inspectedRecords {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ} (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N)
    (X : Fin m → Ω → 𝓧) (j : Fin N) (ω : Ω) : Fin m → Option 𝓧 :=
  fun i ↦ if i ∈ R.inspectedSet j ω then some (X i ω) else none

lemma DecoderRouting.inspectedRecords_def {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ}
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N) (X : Fin m → Ω → 𝓧) (j : Fin N) (ω : Ω) :
    R.inspectedRecords X j ω =
      fun i ↦ if i ∈ R.inspectedSet j ω then some (X i ω) else none := by rfl

@[simp]
theorem DecoderRouting.inspectedRecords_apply {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ}
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N) (X : Fin m → Ω → 𝓧) (j : Fin N) (ω : Ω) (i : Fin m) :
    R.inspectedRecords X j ω i =
      if i ∈ R.inspectedSet j ω then some (X i ω) else none := by rfl

/-- Full observation $(U^m, I_j)$ available to decoder $j$ under `DecoderRouting`. -/
def DecoderRouting.decoderObs {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ} (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N)
    (X : Fin m → Ω → 𝓧) (j : Fin N) (ω : Ω) : (Fin m → 𝓤) × (Fin m → Option 𝓧) :=
  (R.publicSignal ω, R.inspectedRecords X j ω)

lemma DecoderRouting.decoderObs_def {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ} (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N)
    (X : Fin m → Ω → 𝓧) (j : Fin N) (ω : Ω) :
    R.decoderObs X j ω = (R.publicSignal ω, R.inspectedRecords X j ω) := by rfl

@[simp]
theorem DecoderRouting.decoderObs_apply {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ}
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N) (X : Fin m → Ω → 𝓧) (j : Fin N) (ω : Ω) :
    R.decoderObs X j ω = (R.publicSignal ω, R.inspectedRecords X j ω) := by rfl

/-- Aggregate inspected cardinality across all $N$ decoders is bounded by `R.totalCapacity`. -/
theorem DecoderRouting.sum_card_inspectedSet_le {Ω 𝓣 𝓤 𝓠 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ}
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N) (ω : Ω) :
    ∑ j : Fin N, (R.inspectedSet j ω).card ≤ R.totalCapacity := by
  rw [R.totalCapacity_apply]
  exact Finset.sum_le_sum fun j _ ↦ R.card_inspectedSet_le j ω

/-- Population-average log-loss risk (`eq:risk-pop`) across $N > 0$ decoders under any
`DecoderRouting` is bounded below by the average of per-decoder Bayes log-losses, with equality at
the Bayesian posterior profile `fun j ↦ bayesPosterior P Θ (R.decoderObs X j)`. -/
theorem DecoderRouting.populationLogLossRisk_ge {Ω 𝓣 𝓤 𝓠 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] [MeasurableSpace 𝓧]
    {m N : ℕ} (hN : 0 < N) (P : Measure Ω) (Θ : Ω → 𝓣) (X : Fin m → Ω → 𝓧)
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N)
    {q : Fin N → ((Fin m → 𝓤) × (Fin m → Option 𝓧)) → PMF 𝓣}
    (hq : ∀ j : Fin N, IsMeasurablePredictor (q j))
    (hfin : populationLogLossRiskENNReal P Θ (R.decoderObs X) q ≠ ⊤) :
    (∑ j : Fin N, bayesLogLoss P Θ (R.decoderObs X j)) / (N : ℝ) ≤
      populationLogLossRisk P Θ (R.decoderObs X) q :=
  sum_bayesLogLoss_div_le_populationLogLossRisk hN P Θ (R.decoderObs X) hq hfin

/-- Concrete non-degenerate `DecoderRouting` witness with $m = 3$ records, $N = 2$ decoders, and
`R.totalCapacity = 2 < 3`, achieving non-trivial strict budget inequality and positive risk lower
bound. -/
theorem exists_nontrivial_decoderRouting :
    ∃ (R : DecoderRouting (Bool × (Fin 3 → Bool)) Bool Bool Unit 3 2)
      (P : Measure (Bool × (Fin 3 → Bool))) (_ : IsProbabilityMeasure P)
      (Θ : Bool × (Fin 3 → Bool) → Bool) (X : Fin 3 → Bool × (Fin 3 → Bool) → Bool),
      R.totalCapacity = 2 ∧
      (∀ ω, (∑ j : Fin 2, (R.inspectedSet j ω).card) ≤ R.totalCapacity) ∧
      0 < (∑ j : Fin 2, bayesLogLoss P Θ (R.decoderObs X j)) / 2 := by
  let P : Measure (Bool × (Fin 3 → Bool)) :=
    uniformBoolMeasure.prod (Measure.pi fun _ : Fin 3 ↦ uniformBoolMeasure)
  have _ : IsProbabilityMeasure P := inferInstance
  let Θ : Bool × (Fin 3 → Bool) → Bool := Prod.fst
  let X : Fin 3 → Bool × (Fin 3 → Bool) → Bool := fun i ω ↦ ω.2 i
  let R : DecoderRouting (Bool × (Fin 3 → Bool)) Bool Bool Unit 3 2 :=
    { budget := fun _ ↦ 1
      publicSignal := fun ω i ↦ ω.2 i
      privRand := fun _ _ ↦ ()
      inspectedSet := fun j ω ↦ if ω.2 ⟨j.1, by omega⟩ then {⟨j.1, by omega⟩} else ∅
      card_inspectedSet_le := fun j ω ↦ by split_ifs <;> simp }
  refine ⟨R, P, inferInstance, Θ, X, by simp [R], R.sum_card_inspectedSet_le, ?_⟩
  have hind : ∀ j : Fin 2, IndepFun Θ (R.decoderObs X j) P := fun j ↦ by
    have hobs : R.decoderObs X j =
        (fun x : Fin 3 → Bool ↦ (x, fun i : Fin 3 ↦
          if i ∈ (if x ⟨j.1, by omega⟩ then ({⟨j.1, by omega⟩} : Finset (Fin 3)) else ∅)
          then some (x i) else none)) ∘ Prod.snd := rfl
    rw [hobs]
    exact (indepFun_prod (measurable_id : Measurable (fun b : Bool ↦ b))
      measurable_id).comp measurable_id Measurable.of_discrete
  have hm_obs : ∀ j : Fin 2, Measurable (R.decoderObs X j) := fun _ ↦ Measurable.of_discrete
  have hloss : ∀ j : Fin 2, bayesLogLoss P Θ (R.decoderObs X j) = 1 := fun j ↦ by
    rw [bayesLogLoss_eq_entropyBits_of_indepFun P measurable_fst (hm_obs j) (hind j),
      entropyBits_def, shannonEntropyRVReal_def]
    have hmap : P.map Θ = uniformBoolMeasure := by
      change P.map Prod.fst = _; simp [P, Measure.map_fst_prod]
    rw [hmap, shannonEntropyReal_def, Fintype.sum_bool]
    simp [measureReal_def, uniformBoolMeasure_singleton, Real.negMulLog]
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp; ring
  simp [hloss]

/-- Concrete non-degenerate joint channel and policy instantiation ($K = 2$, $B = 1$, $p = 1/2$,
$J = 1$, $I_{\mathrm{ver}} = 1$): simultaneously witnesses `IsGlobalTargetChannel`,
`IsDecoupledClaimChannel`, `IsHaystackChannel`, and `IsBudgetPolicy` with strictly positive
information gain $\mathrm{H}(\Theta) - D(2, 1) \ge 1/2 > 0$. -/
theorem exists_nontrivial_haystack_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Θ : Fin 2 → Ω → Bool) (T : Fin 2 → Ω → Bool) (Z : Fin 2 → Ω → Bool)
      (V : Fin 2 → Ω → Bool) (S : Ω → Fin 2 → Bool),
      IsGlobalTargetChannel P (fun ω i ↦ Θ i ω) T Z V (1 / 2) 1 1 ∧
      IsDecoupledClaimChannel P Θ T Z V (1 / 2) 1 1 ∧
      IsHaystackChannel P (fun ω i ↦ Θ i ω) T Z V (1 / 2) 1 1 ∧
      IsBudgetPolicy 1 P (fun ω i ↦ Θ i ω) T Z V (fun _ ↦ ()) S ∧
      1 / 2 ≤ entropyBits (fun ω i ↦ Θ i ω) P -
        policyBayesRisk P (fun ω i ↦ Θ i ω) T Z V S := by
  let Ω := Fin 2 → Bool × Bool
  let μ0 : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have _ : IsProbabilityMeasure μ0 := inferInstance
  let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ μ0
  have _ : IsProbabilityMeasure P := inferInstance
  let Θ₀ : Fin 2 → Ω → Bool := fun i ω ↦ (ω i).1
  let T : Fin 2 → Ω → Bool := fun i ω ↦ (ω i).2
  let Z : Fin 2 → Ω → Bool := T
  let V : Fin 2 → Ω → Bool := fun i ω ↦ if (ω i).2 then (ω i).1 else false
  let S : Ω → Fin 2 → Bool := fun _ i ↦ i = 0
  have hp0 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hmΘ₀ : ∀ i, Measurable (Θ₀ i) := fun _ ↦ Measurable.of_discrete
  have hmT : ∀ i, Measurable (T i) := fun _ ↦ Measurable.of_discrete
  have hmV : ∀ i, Measurable (V i) := fun _ ↦ Measurable.of_discrete
  have hm_eval : ∀ i : Fin 2, P.map (fun ω : Ω ↦ ω i) = μ0 :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ μ0) i).map_eq
  have hm_T_law : ∀ i : Fin 2, P.map (T i) = uniformBoolMeasure := fun i ↦ by
    change P.map (Prod.snd ∘ fun ω : Ω ↦ ω i) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply i), hm_eval i,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hp_true : ∀ i : Fin 2, P.real {ω | T i ω = true} = 1 / 2 := fun i ↦ by
    rw [measureReal_def, show {ω : Ω | T i ω = true} = T i ⁻¹' {true} from rfl,
      ← Measure.map_apply (hmT i) (measurableSet_singleton true), hm_T_law i,
      uniformBoolMeasure_singleton]
    norm_num
  have hind_full : iIndepFun (fun i ω ↦ (Θ₀ i ω, T i ω, Z i ω, V i ω)) P :=
    iIndepFun_pi (X := fun (_ : Fin 2) (x : Bool × Bool) ↦
      (x.1, x.2, x.2, if x.2 then x.1 else false))
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hind_claims : iIndepFun Θ₀ P := hind_full.comp (fun _ x ↦ x.1) fun _ ↦ Measurable.of_discrete
  have hind_tz : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P :=
    hind_full.comp (fun _ x ↦ (x.2.1, x.2.2.1)) fun _ ↦ Measurable.of_discrete
  have hscr_j : ∀ i : Fin 2, screeningQuality (T i) (Z i) P = 1 := fun i ↦ by
    rw [screeningQuality_def, mutualInfoBits_def, mutualInfoRV_def]
    change (mutualInfo (P.map ((fun b : Bool ↦ (b, b)) ∘ T i))).toReal / Real.log 2 = 1
    rw [← Measure.map_map Measurable.of_discrete (hmT i), hm_T_law i, ← diagonalBoolMeasure_def,
      mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_pos (by norm_num)).le,
      div_self (Real.log_pos (by norm_num)).ne']
  have hclaims_indep_tz : IndepFun (fun ω i ↦ Θ₀ i ω) (fun ω i ↦ (T i ω, Z i ω)) P := by
    let ψ : Ω ≃ᵐ (Fin 2 → Bool) × (Fin 2 → Bool) :=
      { toFun := fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)
        invFun := fun xy i ↦ (xy.1 i, xy.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    let μB : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ uniformBoolMeasure
    have _ : IsProbabilityMeasure μB := inferInstance
    have hmap_ψ : P.map ψ = μB.prod μB := by
      refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
      rw [Measure.map_apply ψ.measurable (measurableSet_singleton _),
        show ψ ⁻¹' {(x, y)} = {ψ.symm (x, y)} by ext ω; simp [ψ.eq_symm_apply],
        Measure.pi_singleton, show ({(x, y)} : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) =
          {x} ×ˢ {y} by ext; simp [Prod.ext_iff],
        Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change μ0 {(x i, y i)} = uniformBoolMeasure {x i} * uniformBoolMeasure {y i}
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have hind_xy : IndepFun (fun ω : Ω ↦ (ψ ω).1) (fun ω : Ω ↦ (ψ ω).2) P := by
      change IndepFun (Prod.fst ∘ ψ) (Prod.snd ∘ ψ) P
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp ψ.measurable).aemeasurable
        (measurable_snd.comp ψ.measurable).aemeasurable]
      change P.map ψ = (P.map (Prod.fst ∘ ψ)).prod (P.map (Prod.snd ∘ ψ))
      rw [← Measure.map_map measurable_fst ψ.measurable,
        ← Measure.map_map measurable_snd ψ.measurable, hmap_ψ,
        Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
    exact (hind_xy.comp measurable_id (measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply i).prodMk (measurable_pi_apply i)))
  have hver_ch : ∀ i : Fin 2,
      IsVerificationChannel P (Θ₀ i) (T i) (Z i) (V i) ∧ verifInfo P (Θ₀ i) (T i) (V i) = 1 :=
    fun i ↦ by
      have hcond_vz : ∀ (θ₀ b : Bool),
          IndepFun (V i) (Z i) (ProbabilityTheory.cond P {ω | Θ₀ i ω = θ₀ ∧ T i ω = b}) :=
        fun θ₀ b ↦ by
          by_cases h0 : P {ω | Θ₀ i ω = θ₀ ∧ T i ω = b} = 0
          · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
          · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
            have hm_ev : MeasurableSet {ω : Ω | Θ₀ i ω = θ₀ ∧ T i ω = b} :=
              ((hmΘ₀ i) (measurableSet_singleton θ₀)).inter ((hmT i) (measurableSet_singleton b))
            have hae : Z i =ᵐ[ProbabilityTheory.cond P {ω | Θ₀ i ω = θ₀ ∧ T i ω = b}]
                fun _ ↦ b := by
              rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond_apply hm_ev,
                show {ω : Ω | Θ₀ i ω = θ₀ ∧ T i ω = b} ∩ {ω | ¬Z i ω = b} = ∅ by
                  ext ω; simp [T, Z], measure_empty, mul_zero]
            exact (indepFun_const_right (V i) b).congr Filter.EventuallyEq.rfl hae.symm
      have hcond_false : IndepFun (V i) (Θ₀ i) (ProbabilityTheory.cond P {ω | T i ω = false}) := by
        have hp_f0 : P {ω | T i ω = false} ≠ 0 := by
          rw [show {ω : Ω | T i ω = false} = T i ⁻¹' {false} from rfl,
            ← Measure.map_apply (hmT i) (measurableSet_singleton false), hm_T_law i,
            uniformBoolMeasure_singleton]
          norm_num
        have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hp_f0
        have hm_ev : MeasurableSet {ω : Ω | T i ω = false} :=
          (hmT i) (measurableSet_singleton false)
        have hae : V i =ᵐ[ProbabilityTheory.cond P {ω | T i ω = false}] fun _ ↦ false := by
          rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond_apply hm_ev,
            show {ω : Ω | T i ω = false} ∩ {ω | ¬V i ω = false} = ∅ by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_and]; intro hF; simp [V, T, hF],
            measure_empty, mul_zero]
        exact (indepFun_const_left false (Θ₀ i)).congr hae.symm Filter.EventuallyEq.rfl
      have hver_i : verifInfo P (Θ₀ i) (T i) (V i) = 1 := by
        have hp_t0 : P {ω | T i ω = true} ≠ 0 := fun h0 ↦ by
          have := hp_true i; simp [measureReal_def, h0] at this
        have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hp_t0
        have hm_ev : MeasurableSet {ω | T i ω = true} := (hmT i) (measurableSet_singleton true)
        have hmap_pt : (ProbabilityTheory.cond P {ω | T i ω = true}).map
            (fun ω ↦ (Θ₀ i ω, V i ω)) = diagonalBoolMeasure := by
          refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
          rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
            ProbabilityTheory.cond_apply hm_ev,
            show {ω : Ω | T i ω = true} ∩ (fun ω ↦ (Θ₀ i ω, V i ω)) ⁻¹' {(a, b)} =
              if a = b then (fun ω : Ω ↦ ω i) ⁻¹' ({(a, true)} : Set (Bool × Bool)) else ∅ by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
                Set.mem_singleton_iff, Prod.mk.injEq, Θ₀, T, V]
              by_cases hbt : (ω i).2 = true
              · simp only [hbt, ↓reduceIte, true_and]
                by_cases hab : a = b
                · subst hab; simp [Prod.ext_iff, hbt, eq_comm]
                · simp only [hab, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
                  rintro ⟨h1, h2⟩; exact hab (h1.symm.trans h2)
              · by_cases hab : a = b
                · have hbf : (ω i).2 = false := Bool.eq_false_iff.2 hbt
                  simp only [hab, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, hbf,
                    Bool.false_eq_true, false_and, false_iff]
                  exact fun h ↦ hbt (congrArg Prod.snd h)
                · simp [hbt, hab]]
          split_ifs with hab
          · subst hab
            rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _), hm_eval i,
              ← Set.singleton_prod_singleton, Measure.prod_prod]
            simp_rw [uniformBoolMeasure_singleton]
            rw [diagonalBoolMeasure_singleton, ite_eq_left (rfl : a = a),
              show P {ω | T i ω = true} = (2 : ℝ≥0∞)⁻¹ by
                rw [show {ω : Ω | T i ω = true} = T i ⁻¹' {true} from rfl,
                  ← Measure.map_apply (hmT i) (measurableSet_singleton true), hm_T_law i,
                  uniformBoolMeasure_singleton],
              inv_inv, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          · simp [diagonalBoolMeasure_singleton, hab]
        rw [verifInfo_def, mutualInfoBits_def, mutualInfoRV_def, hmap_pt,
          mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal (Real.log_pos (by norm_num)).le,
          div_self (Real.log_pos (by norm_num)).ne']
      exact ⟨isVerificationChannel_iff.2 ⟨hmV i, hcond_vz, hcond_false⟩, hver_i⟩
  have hdec : IsDecoupledClaimChannel P Θ₀ T Z V (1 / 2) 1 1 :=
    { hp := hp0, measurable_claim := hmΘ₀, measurable_type := hmT, measurable_screen := hmT,
      measurable_verif := hmV, indep_claims := hind_claims,
      ident_claims := fun i j ↦ ⟨(hmΘ₀ i).aemeasurable, (hmΘ₀ j).aemeasurable, by
        change P.map (Prod.fst ∘ fun ω : Ω ↦ ω i) = P.map (Prod.fst ∘ fun ω : Ω ↦ ω j)
        rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
          ← Measure.map_map measurable_fst (measurable_pi_apply j), hm_eval i, hm_eval j]⟩,
      indep_screen := hind_tz,
      ident_screen := fun i j ↦ ⟨((hmT i).prodMk (hmT i)).aemeasurable,
        ((hmT j).prodMk (hmT j)).aemeasurable, by
        change P.map ((fun x : Bool × Bool ↦ (x.2, x.2)) ∘ fun ω : Ω ↦ ω i) =
          P.map ((fun x : Bool × Bool ↦ (x.2, x.2)) ∘ fun ω : Ω ↦ ω j)
        rw [← Measure.map_map (Measurable.of_discrete : Measurable fun x : Bool × Bool ↦ (x.2, x.2))
            (measurable_pi_apply i),
          ← Measure.map_map (Measurable.of_discrete : Measurable fun x : Bool × Bool ↦ (x.2, x.2))
            (measurable_pi_apply j),
          hm_eval i, hm_eval j]⟩,
      prob_type_true := hp_true, screen_quality := hscr_j,
      claims_indep_screen := hclaims_indep_tz, indep_full_records := hind_full,
      record_verif_channel := hver_ch }
  have hhay : IsHaystackChannel P (fun ω i ↦ Θ₀ i ω) T Z V (1 / 2) 1 1 :=
    hdec.toIsHaystackChannel
  have hglob : IsGlobalTargetChannel P (fun ω i ↦ Θ₀ i ω) T Z V (1 / 2) 1 1 :=
    { hp := hp0
      measurable_theta := measurable_pi_iff.2 hmΘ₀
      screening := fun i ↦ ⟨isScreeningRecord_iff.2 ⟨hp0, measurable_pi_iff.2 hmΘ₀, hmT i,
        hmT i, hp_true i, (hclaims_indep_tz.symm).comp (measurable_pi_apply i) measurable_id⟩,
        hscr_j i⟩
      verification := fun i ↦ ⟨isVerificationChannel_iff.2 ⟨hmV i, fun θ b ↦ by
        by_cases h0 : P {ω | (fun k ↦ Θ₀ k ω) = θ ∧ T i ω = b} = 0
        · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0)]; exact indepFun_zero_measure _ _
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
          have hm_ev : MeasurableSet {ω : Ω | (fun k ↦ Θ₀ k ω) = θ ∧ T i ω = b} :=
            ((measurable_pi_iff.2 hmΘ₀) (measurableSet_singleton θ)).inter
              ((hmT i) (measurableSet_singleton b))
          have hae : Z i =ᵐ[ProbabilityTheory.cond P {ω | (fun k ↦ Θ₀ k ω) = θ ∧ T i ω = b}]
              fun _ ↦ b := by
            rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond_apply hm_ev,
              show {ω : Ω | (fun k ↦ Θ₀ k ω) = θ ∧ T i ω = b} ∩ {ω | ¬Z i ω = b} = ∅ by
                ext ω; simp [T, Z], measure_empty, mul_zero]
          exact (indepFun_const_right (V i) b).congr Filter.EventuallyEq.rfl hae.symm,
        hhay.verif_uninformative i⟩, hhay.verif_informative i⟩
      indep_screen := hind_tz
      screen_indep_theta := hclaims_indep_tz.symm
      cond_iIndep_given_theta := fun θ ↦ by
        have hm_ev : MeasurableSet {ω | (fun k ↦ Θ₀ k ω) = θ} :=
          (measurable_pi_iff.2 hmΘ₀) (measurableSet_singleton θ)
        have hpre_ev : {ω | (fun k ↦ Θ₀ k ω) = θ} =
            Set.univ.pi fun i ↦ {x : Bool × Bool | x.1 = θ i} := by
          ext ω
          exact ⟨fun h i _ ↦ by simpa [Θ₀] using congrFun h i,
            fun h ↦ funext fun i ↦ by simpa [Θ₀] using h i (Set.mem_univ i)⟩
        have hθ0 : P {ω | (fun k ↦ Θ₀ k ω) = θ} ≠ 0 := by
          rw [hpre_ev, Measure.pi_pi]
          refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
          rw [show {x : Bool × Bool | x.1 = θ i} = {θ i} ×ˢ Set.univ by ext; simp,
            Measure.prod_prod, uniformBoolMeasure_singleton, measure_univ, mul_one]
          norm_num
        have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hθ0
        have hcond_eq : ProbabilityTheory.cond P {ω | (fun k ↦ Θ₀ k ω) = θ} =
            Measure.pi fun i : Fin 2 ↦ (Measure.dirac (θ i)).prod uniformBoolMeasure := by
          refine (Measure.pi_eq fun s hs ↦ ?_).symm
          have hinv_prod : (∏ i : Fin 2, μ0 {x : Bool × Bool | x.1 = θ i})⁻¹ =
              ∏ i : Fin 2, (μ0 {x : Bool × Bool | x.1 = θ i})⁻¹ := by
            rw [Fin.prod_univ_two, Fin.prod_univ_two,
              ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inl (measure_ne_top _ _))]
          rw [ProbabilityTheory.cond_apply hm_ev, hpre_ev,
            show (Set.univ.pi fun i ↦ {x : Bool × Bool | x.1 = θ i}) ∩ Set.univ.pi s =
              Set.univ.pi fun i ↦ {x : Bool × Bool | x.1 = θ i} ∩ s i by
                ext ω; simp [Set.mem_pi]; tauto,
            Measure.pi_pi, Measure.pi_pi, hinv_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [show ({x : Bool × Bool | x.1 = θ i} ∩ s i) =
              {θ i} ×ˢ {b : Bool | (θ i, b) ∈ s i} by
              ext ⟨a, b⟩
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
                Set.mem_singleton_iff]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩,
            show {x : Bool × Bool | x.1 = θ i} = {θ i} ×ˢ Set.univ by ext; simp,
            Measure.prod_prod, Measure.prod_prod, uniformBoolMeasure_singleton, measure_univ,
            mul_one, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
            Measure.prod_apply (hs i), lintegral_dirac]
          simp [Set.preimage]
        rw [hcond_eq]
        exact iIndepFun_pi (X := fun (i : Fin 2) (x : Bool × Bool) ↦
          (x.2, x.2, if x.2 then x.1 else false))
          fun _ ↦ Measurable.of_discrete.aemeasurable }
  have hpol : IsBudgetPolicy 1 P (fun ω i ↦ Θ₀ i ω) T Z V (fun _ ↦ ()) S :=
    ⟨measurable_const, indepFun_const_left _ _,
      ⟨fun _ i ↦ i = 0, measurable_const, fun _ ↦ rfl⟩,
      Filter.Eventually.of_forall fun _ ↦ by simp [S]⟩
  refine ⟨Ω, inferInstance, P, inferInstance, Θ₀, T, Z, V, S, hglob, hdec, hhay, hpol, ?_⟩
  have hrisk_le : policyBayesRisk P (fun ω i ↦ Θ₀ i ω) T Z V S ≤
      entropyBits (fun ω i ↦ Θ₀ i ω) P - 1 / 2 := by
    have hcomp : bayesLogLoss P (fun ω i ↦ Θ₀ i ω)
          (fun ω ↦ (fun i ↦ Z i ω, policyTranscript (S ω) (T · ω) (V · ω))) ≤
        bayesLogLoss P (fun ω i ↦ Θ₀ i ω) (fun ω ↦ (V 0 ω, T 0 ω)) := by
      let proj : (Fin 2 → Bool) × (Fin 2 → Option (Bool × Bool)) → Bool × Bool :=
        fun q ↦ (Option.elim (q.2 0) false Prod.snd, Option.elim (q.2 0) false Prod.fst)
      have hcomp_eq : proj ∘ (fun ω ↦ (fun i ↦ Z i ω, policyTranscript (S ω) (T · ω) (V · ω))) =
          fun ω ↦ (V 0 ω, T 0 ω) := funext fun ω ↦ by simp [proj, S]
      have hm_proj : Measurable proj :=
        (Option.measurable_elim false measurable_snd).comp
            ((measurable_pi_apply 0).comp measurable_snd) |>.prodMk
          ((Option.measurable_elim false measurable_fst).comp
            ((measurable_pi_apply 0).comp measurable_snd))
      rw [← hcomp_eq]
      exact bayesLogLoss_le_comp P _ _ hm_proj
    have hent_sum : entropyBits (fun ω i ↦ Θ₀ i ω) P = 2 := by
      rw [entropyBits_pi_eq_sum P hmΘ₀ hind_claims, Fin.sum_univ_two]
      have h1 : ∀ i : Fin 2, entropyBits (Θ₀ i) P = 1 := fun i ↦ by
        have hmap : P.map (Θ₀ i) = uniformBoolMeasure := by
          change P.map (Prod.fst ∘ fun ω : Ω ↦ ω i) = _
          rw [← Measure.map_map measurable_fst (measurable_pi_apply i), hm_eval i,
            Measure.map_fst_prod, measure_univ, one_smul]
        rw [entropyBits_def, shannonEntropyRVReal_def, hmap, shannonEntropyReal_def,
          Fintype.sum_bool]
        simp [measureReal_def, uniformBoolMeasure_singleton, Real.negMulLog]
        have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        field_simp; ring
      rw [h1 0, h1 1]; norm_num
    have hloss_v0 : bayesLogLoss P (fun ω i ↦ Θ₀ i ω) (fun ω ↦ (V 0 ω, T 0 ω)) = 3 / 2 := by
      have hm_vt : Measurable (fun ω ↦ (V 0 ω, T 0 ω)) := (hmV 0).prodMk (hmT 0)
      have hind_01 : IndepFun (Θ₀ 1) (fun ω ↦ (Θ₀ 0 ω, V 0 ω, T 0 ω)) P := by
        have hbase := indepFun_coord_compl_of_iIndepFun hind_full
          (fun i ↦ (hmΘ₀ i).prodMk ((hmT i).prodMk ((hmT i).prodMk (hmV i)))) 1
        let fL : Bool × Bool × Bool × Bool → Bool := fun u ↦ u.1
        let fR : ({j : Fin 2 // j ≠ 1} → Bool × Bool × Bool × Bool) → Bool × Bool × Bool :=
          fun g ↦ ((g ⟨0, by decide⟩).1, (g ⟨0, by decide⟩).2.2.2, (g ⟨0, by decide⟩).2.1)
        exact hbase.comp (measurable_fst : Measurable fL) (Measurable.of_discrete : Measurable fR)
      have hmi_v0 : mutualInfoBits (fun ω i ↦ Θ₀ i ω) (fun ω ↦ (V 0 ω, T 0 ω)) P = 1 / 2 := by
        have hmi_prod : mutualInfoRV (fun ω i ↦ Θ₀ i ω) (fun ω ↦ (V 0 ω, T 0 ω)) P =
            mutualInfoRV (Θ₀ 0) (fun ω ↦ (V 0 ω, T 0 ω)) P := by
          let hm01 : MeasurableEquiv (Fin 2 → Bool) (Bool × Bool) :=
            { toFun := fun f ↦ (f 0, f 1)
              invFun := fun p i ↦ if i = 0 then p.1 else p.2
              left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl
              measurable_toFun := Measurable.of_discrete
              measurable_invFun := Measurable.of_discrete }
          calc mutualInfoRV (fun ω i ↦ Θ₀ i ω) (fun ω ↦ (V 0 ω, T 0 ω)) P
              = mutualInfoRV (fun ω ↦ (Θ₀ 0 ω, Θ₀ 1 ω)) (fun ω ↦ (V 0 ω, T 0 ω)) P := by
                  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def]
                  have he1 : P.map (fun ω ↦ ((Θ₀ 0 ω, Θ₀ 1 ω), (V 0 ω, T 0 ω))) =
                      (P.map (fun ω ↦ (fun i ↦ Θ₀ i ω, (V 0 ω, T 0 ω)))).map
                        (MeasurableEquiv.prodCongr hm01 (MeasurableEquiv.refl (Bool × Bool))) := by
                    rw [Measure.map_map (MeasurableEquiv.prodCongr hm01
                      (MeasurableEquiv.refl (Bool × Bool))).measurable
                      ((measurable_pi_iff.2 hmΘ₀).prodMk hm_vt)]
                    rfl
                  have hfst_map : P.map (fun ω ↦ (Θ₀ 0 ω, Θ₀ 1 ω)) =
                      (P.map fun ω i ↦ Θ₀ i ω).map hm01 := by
                    rw [Measure.map_map hm01.measurable (measurable_pi_iff.2 hmΘ₀)]
                    rfl
                  have he_prod : ((P.map fun ω i ↦ Θ₀ i ω).map hm01).prod
                        (P.map fun ω ↦ (V 0 ω, T 0 ω)) =
                      ((P.map fun ω i ↦ Θ₀ i ω).prod (P.map fun ω ↦ (V 0 ω, T 0 ω))).map
                        (MeasurableEquiv.prodCongr hm01 (MeasurableEquiv.refl (Bool × Bool))) := by
                    exact (MeasurePreserving.prod
                      (⟨hm01.measurable, rfl⟩ : MeasurePreserving hm01 _ _)
                      (MeasurePreserving.id _)).map_eq.symm
                  rw [Measure.fst_map_prodMk₀ ((hmΘ₀ 0).prodMk (hmΘ₀ 1)).aemeasurable
                      hm_vt.aemeasurable,
                    Measure.snd_map_prodMk₀ ((hmΘ₀ 0).prodMk (hmΘ₀ 1)).aemeasurable
                      hm_vt.aemeasurable,
                    Measure.fst_map_prodMk₀ (measurable_pi_iff.2 hmΘ₀).aemeasurable
                      hm_vt.aemeasurable,
                    Measure.snd_map_prodMk₀ (measurable_pi_iff.2 hmΘ₀).aemeasurable
                      hm_vt.aemeasurable,
                    hfst_map, he1, he_prod,
                    klDiv_map_measurableEquiv _ _ (MeasurableEquiv.prodCongr hm01
                      (MeasurableEquiv.refl (Bool × Bool)))]
            _ = mutualInfoRV (fun ω ↦ (V 0 ω, T 0 ω)) (fun ω ↦ (Θ₀ 0 ω, Θ₀ 1 ω)) P :=
                mutualInfoRV_comm ((hmΘ₀ 0).prodMk (hmΘ₀ 1)).aemeasurable hm_vt.aemeasurable
            _ = mutualInfoRV (fun ω ↦ (V 0 ω, T 0 ω)) (Θ₀ 0) P :=
                mutualInfoRV_prod_right_of_indepFun hm_vt (hmΘ₀ 0) (hmΘ₀ 1)
                  ((hind_01.symm.comp (measurable_snd.prodMk measurable_fst) measurable_id))
            _ = mutualInfoRV (Θ₀ 0) (fun ω ↦ (V 0 ω, T 0 ω)) P :=
                mutualInfoRV_comm hm_vt.aemeasurable (hmΘ₀ 0).aemeasurable
        have hmi_t0 : mutualInfoBits (Θ₀ 0) (fun ω ↦ (V 0 ω, T 0 ω)) P =
            P.real {ω | T 0 ω = true} * verifInfo P (Θ₀ 0) (T 0) (V 0) := by
          have hcond_eq := condMutualInfoBits_eq_mutualInfoBits_sub P (hmΘ₀ 0) (hmV 0) (hmT 0)
          have hmi_t : mutualInfoBits (Θ₀ 0) (T 0) P = 0 :=
            mutualInfoBits_eq_zero_of_indepFun (hmΘ₀ 0).aemeasurable (hmT 0).aemeasurable
              ((hclaims_indep_tz.comp (measurable_pi_apply 0)
                (measurable_fst.comp (measurable_pi_apply 0))))
          have hswap : mutualInfoBits (Θ₀ 0) (fun ω ↦ (V 0 ω, T 0 ω)) P =
              condMutualInfoBits (Θ₀ 0) (V 0) (T 0) P := by
            rw [hcond_eq, hmi_t, sub_zero, mutualInfoBits_def, mutualInfoBits_def]; congr 2
            rw [mutualInfoRV_comm (hmΘ₀ 0).aemeasurable ((hmV 0).prodMk (hmT 0)).aemeasurable,
              mutualInfoRV_comm (hmΘ₀ 0).aemeasurable ((hmT 0).prodMk (hmV 0)).aemeasurable,
              mutualInfoRV_def, mutualInfoRV_def]
            let e_sw : (Bool × Bool) × Bool ≃ᵐ (Bool × Bool) × Bool :=
              MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Bool)
            have he2 : P.map (fun ω ↦ ((V 0 ω, T 0 ω), Θ₀ 0 ω)) =
                (P.map (fun ω ↦ ((T 0 ω, V 0 ω), Θ₀ 0 ω))).map e_sw := by
              rw [Measure.map_map e_sw.measurable (((hmT 0).prodMk (hmV 0)).prodMk (hmΘ₀ 0))]; rfl
            have hfst_sw : P.map (fun ω ↦ (V 0 ω, T 0 ω)) =
                (P.map fun ω ↦ (T 0 ω, V 0 ω)).map MeasurableEquiv.prodComm := by
              rw [Measure.map_map MeasurableEquiv.prodComm.measurable
                ((hmT 0).prodMk (hmV 0))]; rfl
            have he_prod : ((P.map fun ω ↦ (T 0 ω, V 0 ω)).map MeasurableEquiv.prodComm).prod
                  (P.map (Θ₀ 0)) =
                ((P.map fun ω ↦ (T 0 ω, V 0 ω)).prod (P.map (Θ₀ 0))).map e_sw :=
              (MeasurePreserving.prod
                (⟨MeasurableEquiv.prodComm.measurable, rfl⟩ :
                  MeasurePreserving MeasurableEquiv.prodComm _ _)
                (MeasurePreserving.id _)).map_eq.symm
            rw [mutualInfo_def, mutualInfo_def,
              Measure.fst_map_prodMk₀ ((hmV 0).prodMk (hmT 0)).aemeasurable
                (hmΘ₀ 0).aemeasurable,
              Measure.snd_map_prodMk₀ ((hmV 0).prodMk (hmT 0)).aemeasurable
                (hmΘ₀ 0).aemeasurable,
              Measure.fst_map_prodMk₀ ((hmT 0).prodMk (hmV 0)).aemeasurable
                (hmΘ₀ 0).aemeasurable,
              Measure.snd_map_prodMk₀ ((hmT 0).prodMk (hmV 0)).aemeasurable
                (hmΘ₀ 0).aemeasurable,
              he2, hfst_sw, he_prod, klDiv_map_measurableEquiv]
          rw [hswap, condMutualInfoBits_def,
            bayesLogLoss_eq_entropyBits_of_indepFun P (hmΘ₀ 0) (hmT 0)
              (hclaims_indep_tz.comp (measurable_pi_apply 0)
                (measurable_fst.comp (measurable_pi_apply 0))),
            bayesLogLoss_prod_fintype_eq_sum (B := T 0) P (hmΘ₀ 0) (hmT 0) (hmV 0),
            Fintype.sum_bool]
          have hp_f0 : P {ω | T 0 ω = false} ≠ 0 := by
            rw [show {ω : Ω | T 0 ω = false} = T 0 ⁻¹' {false} from rfl,
              ← Measure.map_apply (hmT 0) (measurableSet_singleton false), hm_T_law 0,
              uniformBoolMeasure_singleton]; norm_num
          have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hp_f0
          have hfalse_loss : bayesLogLoss (ProbabilityTheory.cond P {ω | T 0 ω = false})
              (Θ₀ 0) (V 0) = entropyBits (Θ₀ 0) (ProbabilityTheory.cond P {ω | T 0 ω = false}) :=
            bayesLogLoss_eq_entropyBits_of_indepFun _ (hmΘ₀ 0) (hmV 0)
              (isVerificationChannel_iff.1 (hver_ch 0).1).2.2.symm
          have hprob_f : P.real {ω | T 0 ω = false} = 1 / 2 := by
            rw [measureReal_def, show {ω : Ω | T 0 ω = false} = T 0 ⁻¹' {false} from rfl,
              ← Measure.map_apply (hmT 0) (measurableSet_singleton false), hm_T_law 0,
              uniformBoolMeasure_singleton]; norm_num
          have h_cond_ent : ∀ b : Bool,
              entropyBits (Θ₀ 0) (ProbabilityTheory.cond P {ω | T 0 ω = b}) =
                entropyBits (Θ₀ 0) P := fun b ↦ by
            have hb0 : P {ω | T 0 ω = b} ≠ 0 := by
              rw [show {ω : Ω | T 0 ω = b} = T 0 ⁻¹' {b} from rfl,
                ← Measure.map_apply (hmT 0) (measurableSet_singleton b), hm_T_law 0,
                uniformBoolMeasure_singleton]; norm_num
            have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hb0
            have hind_tb : IndepFun (Θ₀ 0) (T 0) P := hclaims_indep_tz.comp (measurable_pi_apply 0)
              (measurable_fst.comp (measurable_pi_apply 0))
            have hmap_θ : (ProbabilityTheory.cond P {ω | T 0 ω = b}).map (Θ₀ 0) = P.map (Θ₀ 0) := by
              ext s hs
              rw [Measure.map_apply (hmΘ₀ 0) hs, Measure.map_apply (hmΘ₀ 0) hs,
                show {ω | T 0 ω = b} = T 0 ⁻¹' {b} from rfl,
                ProbabilityTheory.cond_apply ((hmT 0) (measurableSet_singleton b)), Set.inter_comm,
                hind_tb.measure_inter_preimage_eq_mul s {b} hs (measurableSet_singleton b),
                mul_comm (P (Θ₀ 0 ⁻¹' s)) _, ← mul_assoc,
                ENNReal.inv_mul_cancel (by simpa [Set.preimage] using hb0) (measure_ne_top P _),
                one_mul]
            rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_def,
              shannonEntropyRVReal_def, hmap_θ]
          have htrue_loss : entropyBits (Θ₀ 0) (ProbabilityTheory.cond P {ω | T 0 ω = true}) -
              bayesLogLoss (ProbabilityTheory.cond P {ω | T 0 ω = true}) (Θ₀ 0) (V 0) =
              verifInfo P (Θ₀ 0) (T 0) (V 0) := by
            have ht0 : P {ω | T 0 ω = true} ≠ 0 := by
              rw [show {ω : Ω | T 0 ω = true} = T 0 ⁻¹' {true} from rfl,
                ← Measure.map_apply (hmT 0) (measurableSet_singleton true), hm_T_law 0,
                uniformBoolMeasure_singleton]; norm_num
            have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) ht0
            rw [verifInfo_def, entropyBits_sub_bayesLogLoss_eq_mutualInfoBits _ (hmΘ₀ 0) (hmV 0)]
          rw [hfalse_loss, h_cond_ent false]
          have hsum_1 : P.real {ω | T 0 ω = false} + P.real {ω | T 0 ω = true} = 1 := by
            rw [hprob_f, hp_true 0]; norm_num
          calc entropyBits (Θ₀ 0) P -
                (P.real {ω | T 0 ω = true} *
                  bayesLogLoss (ProbabilityTheory.cond P {ω | T 0 ω = true}) (Θ₀ 0) (V 0) +
                P.real {ω | T 0 ω = false} * entropyBits (Θ₀ 0) P)
              = (P.real {ω | T 0 ω = false} + P.real {ω | T 0 ω = true}) *
                  entropyBits (Θ₀ 0) (ProbabilityTheory.cond P {ω | T 0 ω = true}) -
                (P.real {ω | T 0 ω = true} *
                  bayesLogLoss (ProbabilityTheory.cond P {ω | T 0 ω = true}) (Θ₀ 0) (V 0) +
                P.real {ω | T 0 ω = false} *
                  entropyBits (Θ₀ 0) (ProbabilityTheory.cond P {ω | T 0 ω = true})) := by
                rw [hsum_1, one_mul, h_cond_ent true]
            _ = P.real {ω | T 0 ω = true} *
                  (entropyBits (Θ₀ 0) (ProbabilityTheory.cond P {ω | T 0 ω = true}) -
                    bayesLogLoss (ProbabilityTheory.cond P {ω | T 0 ω = true}) (Θ₀ 0) (V 0)) := by
                ring
            _ = P.real {ω | T 0 ω = true} * verifInfo P (Θ₀ 0) (T 0) (V 0) := by
                rw [htrue_loss]
        rw [mutualInfoBits_def, hmi_prod, ← mutualInfoBits_def, hmi_t0, hp_true 0, (hver_ch 0).2]
        norm_num
      have hgap := entropyBits_sub_bayesLogLoss_eq_mutualInfoBits P
        (measurable_pi_iff.2 hmΘ₀) hm_vt
      linarith
    rw [policyBayesRisk_def]; linarith
  linarith

end RoutingAndWitnesses

end Papers.arxiv_2602_09127
