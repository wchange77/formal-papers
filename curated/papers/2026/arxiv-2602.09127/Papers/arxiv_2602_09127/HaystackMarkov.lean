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

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Markov Data Processing and Conditional Independence on Haystack Channels

Auxiliary Markov log-loss invariance, conditional mutual information upper bounds under conditional
independence, and coordinate-complement screening independence on `IsHaystackChannel` for
`arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.bayesLogLoss_cond_eq_of_indepFun`: conditional Markov invariance of
  `bayesLogLoss` when `(A, B)` is independent of `(Θ, D)` and `B` is recoverable from `φ (B, D)`.
- `Papers.arxiv_2602_09127.condMutualInfoBits_le_mutualInfoBits_of_cond_indep`: conditional
  independence $V \perp W \mid \Theta$ implies $\mathrm{I}(\Theta; V \mid W) \le
  \mathrm{I}(\Theta; V)$.
- `Papers.arxiv_2602_09127.indepFun_screen_i_other_of_haystack`: on any `IsHaystackChannel`, the
  $i$-th screening pair $(T_i, Z_i)$ is independent of $(\Theta, (T_j, Z_j, V_j)_{j \ne i})$.

## Source correspondence

- `sections/appendices.tex`: Markov conditional-independence and chain-rule steps in the proof of
  `\label{thm:ver-tradeoff}` (`lines 50–174`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

private lemma bayesLogLoss_zero {Ω 𝓣 𝓦 : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    [Finite 𝓣] [MeasurableSpace 𝓦] (Θ : Ω → 𝓣) (W : Ω → 𝓦) :
    bayesLogLoss (0 : Measure Ω) Θ W = 0 := by
  let _ := Fintype.ofFinite 𝓣
  let ⟨ω₀⟩ := ‹Nonempty Ω›
  rw [bayesLogLoss_def]
  have hle : (⨅ (q : 𝓦 → PMF 𝓣) (_ : IsMeasurablePredictor q),
      expectedLogLossENNReal (0 : Measure Ω) Θ W q) ≤ 0 :=
    (iInf₂_le (fun _ ↦ PMF.pure (Θ ω₀)) (isMeasurablePredictor_const _)).trans_eq
      (by simp [expectedLogLossENNReal_def])
  rw [nonpos_iff_eq_zero.1 hle, ENNReal.toReal_zero]

/-- Conditional Markov invariance of `bayesLogLoss`: if `(A, B)` is independent of `(Θ, D)` and
`B` is recoverable from `φ (B, D)` via `πB`, then conditioned on `φ (B, D) ∈ S₀`, observing `A` in
addition to `φ (B, D)` does not reduce `bayesLogLoss` for `Θ`. -/
theorem bayesLogLoss_cond_eq_of_indepFun {Ω 𝓣 α β γ δ : Type*} [MeasurableSpace Ω]
    [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {A : Ω → α} {B : Ω → β} {D : Ω → δ}
    {φ : β × δ → γ} {πB : γ → β} (hΘ : Measurable Θ) (hA : Measurable A) (hB : Measurable B)
    (hD : Measurable D) (hφ : Measurable φ) (hπB : Measurable πB)
    (hret : ∀ b d, πB (φ (b, d)) = b)
    (hind : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (Θ ω, D ω)) P)
    {S₀ : Set γ} (hS₀ : MeasurableSet S₀) :
    bayesLogLoss (ProbabilityTheory.cond P ((fun ω ↦ φ (B ω, D ω)) ⁻¹' S₀)) Θ
      (fun ω ↦ φ (B ω, D ω)) =
    bayesLogLoss (ProbabilityTheory.cond P ((fun ω ↦ φ (B ω, D ω)) ⁻¹' S₀)) Θ
      (fun ω ↦ (φ (B ω, D ω), A ω)) := by
  classical
  let _ := Fintype.ofFinite 𝓣
  let _ := Fintype.ofFinite α
  let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty Ω := ⟨ω₀⟩
  let W : Ω → γ := fun ω ↦ φ (B ω, D ω)
  have hmBD : Measurable (fun ω ↦ (B ω, D ω)) := hB.prodMk hD
  have hmW : Measurable W := hφ.comp hmBD
  have hmWA : Measurable (fun ω ↦ (W ω, A ω)) := hmW.prodMk hA
  let E : Set Ω := W ⁻¹' S₀
  have hmE : MeasurableSet E := hmW hS₀
  by_cases hE0 : P E = 0
  · have hc0 : ProbabilityTheory.cond P E = 0 := ProbabilityTheory.cond_eq_zero.2 (Or.inr hE0)
    change bayesLogLoss (ProbabilityTheory.cond P E) Θ W =
      bayesLogLoss (ProbabilityTheory.cond P E) Θ (fun ω ↦ (W ω, A ω))
    rw [hc0, bayesLogLoss_zero, bayesLogLoss_zero]
  · let P_E := ProbabilityTheory.cond P E
    have _ : IsProbabilityMeasure P_E := ProbabilityTheory.cond_isProbabilityMeasure hE0
    have _ : Nonempty 𝓣 := ⟨Θ ω₀⟩
    have _ : Nonempty α := ⟨A ω₀⟩
    refine le_antisymm ?_ (bayesLogLoss_le_comp P_E Θ _ measurable_fst)
    let qW : γ → PMF 𝓣 := bayesPosterior P_E Θ W
    let qAB : β → PMF α := bayesPosterior P A B
    have hm_qW : ∀ θ, Measurable (fun w ↦ qW w θ) :=
      fun θ ↦ isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P_E Θ W) θ
    have hm_qAB : ∀ a, Measurable (fun b ↦ qAB b a) :=
      fun a ↦ isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P A B) a
    have hcell : ∀ (θ : 𝓣) (a : α) {U : Set γ}, MeasurableSet U →
        P_E ({ω | Θ ω = θ} ∩ (W ⁻¹' U ∩ A ⁻¹' {a})) =
          ∫⁻ w in U, qW w θ * qAB (πB w) a ∂(P_E.map W) := fun θ a {U} hU ↦ by
      have hB_ΘD : IndepFun B (fun ω ↦ (Θ ω, D ω)) P := hind.comp measurable_snd measurable_id
      have hmap_BD : (P.restrict {ω | Θ ω = θ}).map (fun ω ↦ (B ω, D ω)) =
          (P.map B).prod ((P.restrict {ω | Θ ω = θ}).map D) := by
        have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map (fun ω ↦ (B ω, D ω))) :=
          Measure.isFiniteMeasure_map _ _
        have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map D) :=
          Measure.isFiniteMeasure_map _ _
        refine Measure.ext_prod fun {U₁ U₂} hU₁ hU₂ ↦ ?_
        rw [Measure.map_apply hmBD (hU₁.prod hU₂), Measure.restrict_apply (hmBD (hU₁.prod hU₂)),
          Measure.prod_prod, Measure.map_apply hB hU₁, Measure.map_apply hD hU₂,
          Measure.restrict_apply (hD hU₂),
          show (fun ω ↦ (B ω, D ω)) ⁻¹' (U₁ ×ˢ U₂) ∩ {ω | Θ ω = θ} =
            B ⁻¹' U₁ ∩ (fun ω ↦ (Θ ω, D ω)) ⁻¹' ({θ} ×ˢ U₂) by ext ω; simp; tauto,
          hB_ΘD.measure_inter_preimage_eq_mul U₁ ({θ} ×ˢ U₂) hU₁
            ((measurableSet_singleton θ).prod hU₂),
          show (fun ω ↦ (Θ ω, D ω)) ⁻¹' ({θ} ×ˢ U₂) = D ⁻¹' U₂ ∩ {ω | Θ ω = θ} by
            ext ω; simp [and_comm]]
      let ν₁ := ((P.restrict {ω | Θ ω = θ}).map (fun ω ↦ (B ω, D ω))).withDensity
        (fun bd ↦ qAB bd.1 a)
      let ν₂ := (P.restrict {ω | A ω = a ∧ Θ ω = θ}).map (fun ω ↦ (B ω, D ω))
      have heq_ν : ν₁ = ν₂ := by
        have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map (fun ω ↦ (B ω, D ω))) :=
          Measure.isFiniteMeasure_map _ _
        have _ : IsFiniteMeasure ν₁ := ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          exact lt_of_le_of_lt (lintegral_mono fun bd ↦ (qAB bd.1).coe_le_one a) (by simp)⟩
        have _ : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
        refine Measure.ext_prod fun {U₁ U₂} hU₁ hU₂ ↦ ?_
        have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map D) :=
          Measure.isFiniteMeasure_map _ _
        dsimp only [ν₁, ν₂]
        rw [hmap_BD, withDensity_apply _ (hU₁.prod hU₂), ← lintegral_indicator (hU₁.prod hU₂),
          lintegral_prod (f := fun bd : β × δ ↦
            (U₁ ×ˢ U₂).indicator (fun bd' : β × δ ↦ qAB bd'.1 a) bd)
            (((hm_qAB a).comp measurable_fst).indicator (hU₁.prod hU₂)).aemeasurable]
        have hinner : ∀ b' : β, (∫⁻ d, (U₁ ×ˢ U₂).indicator (fun bd : β × δ ↦ qAB bd.1 a)
            (b', d) ∂((P.restrict {ω | Θ ω = θ}).map D)) =
            U₁.indicator (fun b'' ↦ qAB b'' a * ((P.restrict {ω | Θ ω = θ}).map D) U₂) b' :=
          fun b' ↦ by
            by_cases hb' : b' ∈ U₁
            · simp only [hb', Set.indicator_of_mem]
              simp_rw [show ∀ d, (U₁ ×ˢ U₂).indicator (fun bd : β × δ ↦ qAB bd.1 a) (b', d) =
                  U₂.indicator (fun _ ↦ qAB b' a) d from fun d ↦ by
                by_cases hd : d ∈ U₂ <;> simp [hb', hd]]
              rw [lintegral_indicator hU₂, setLIntegral_const]
            · simp [hb']
        simp_rw [hinner]
        rw [lintegral_indicator hU₁, lintegral_mul_const _ (hm_qAB a),
          lintegral_bayesPosterior_eq P hA hB hU₁ a]
        rw [Measure.map_apply hD hU₂, Measure.restrict_apply (hD hU₂),
          Measure.map_apply hmBD (hU₁.prod hU₂), Measure.restrict_apply (hmBD (hU₁.prod hU₂)),
          show (fun ω ↦ (B ω, D ω)) ⁻¹' (U₁ ×ˢ U₂) ∩ {ω | A ω = a ∧ Θ ω = θ} =
            (fun ω ↦ (A ω, B ω)) ⁻¹' ({a} ×ˢ U₁) ∩ (fun ω ↦ (Θ ω, D ω)) ⁻¹' ({θ} ×ˢ U₂) by
            ext ω; simp; tauto,
          hind.measure_inter_preimage_eq_mul ({a} ×ˢ U₁) ({θ} ×ˢ U₂)
            ((measurableSet_singleton a).prod hU₁) ((measurableSet_singleton θ).prod hU₂)]
        congr 1; rw [Set.inter_comm]; rfl
      let V : Set (β × δ) := φ ⁻¹' (S₀ ∩ U)
      have hV : MeasurableSet V := hφ (hS₀.inter hU)
      have hc := congrArg (fun ν ↦ (P E)⁻¹ * ν V) heq_ν
      have hlhs : (P E)⁻¹ * ν₂ V = P_E ({ω | Θ ω = θ} ∩ (W ⁻¹' U ∩ A ⁻¹' {a})) := by
        dsimp only [ν₂, P_E]
        rw [Measure.map_apply hmBD hV, Measure.restrict_apply (hmBD hV),
          ProbabilityTheory.cond_apply hmE]
        congr 2; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, E, V, W]; tauto
      have hrhs : (P E)⁻¹ * ν₁ V = ∫⁻ w in U, qW w θ * qAB (πB w) a ∂(P_E.map W) := by
        dsimp only [ν₁]
        have hm_g : Measurable (fun w ↦ qAB (πB w) a) := (hm_qAB a).comp hπB
        rw [withDensity_apply _ hV, setLIntegral_map (f := fun bd : β × δ ↦ qAB bd.1 a) hV
            ((hm_qAB a).comp measurable_fst) hmBD, ← smul_eq_mul, ← lintegral_smul_measure]
        have hmeas : (P E)⁻¹ • (P.restrict {ω | Θ ω = θ}).restrict
              ((fun ω ↦ (B ω, D ω)) ⁻¹' V) =
            (P_E.restrict {ω | Θ ω = θ}).restrict (W ⁻¹' U) := by
          have hP_E : P_E = (P E)⁻¹ • P.restrict E := rfl
          have hmUθ : MeasurableSet (W ⁻¹' U ∩ {ω | Θ ω = θ}) :=
            (hmW hU).inter (hΘ (measurableSet_singleton θ))
          rw [hP_E, Measure.restrict_smul, Measure.restrict_smul,
            Measure.restrict_restrict (hmBD hV), Measure.restrict_restrict (hmW hU),
            Measure.restrict_restrict hmUθ]
          congr 2; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            E, V, W]; tauto
        have hrew : ∫⁻ ω in W ⁻¹' U, qAB (B ω) a ∂(P_E.restrict {ω | Θ ω = θ}) =
            ∫⁻ ω in W ⁻¹' U, qAB (πB (W ω)) a ∂(P_E.restrict {ω | Θ ω = θ}) :=
          lintegral_congr fun ω ↦ by dsimp [W]; rw [hret]
        have hac : (P_E.restrict {ω | Θ ω = θ}).map W ≪ P_E.map W :=
          Measure.AbsolutelyContinuous.mk fun S _ h0 ↦
            nonpos_iff_eq_zero.1 (h0 ▸ (Measure.map_mono Measure.restrict_le_self hmW) S)
        have _ : IsFiniteMeasure ((P_E.restrict {ω | Θ ω = θ}).map W) :=
          Measure.isFiniteMeasure_map _ _
        rw [hmeas, hrew, ← setLIntegral_map hU hm_g hmW, ← lintegral_indicator hU,
          ← Measure.withDensity_rnDeriv_eq _ _ hac,
          lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
            (hm_g.indicator hU), ← lintegral_indicator hU]
        refine lintegral_congr_ae ?_
        filter_upwards [bayesPosterior_ae_eq_rnDeriv P_E hΘ hmW θ] with w hw
        by_cases hwU : w ∈ U <;> simp [hwU, qW, hw]
      exact hlhs.symm.trans (hc.symm.trans hrhs)
    have hsum_θ : ∀ (a : α) {U : Set γ}, MeasurableSet U →
        P_E (W ⁻¹' U ∩ A ⁻¹' {a}) = ∫⁻ w in U, qAB (πB w) a ∂(P_E.map W) := fun a {U} hU ↦ by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset 𝓣))
          (fun θ : 𝓣 ↦ {ω | Θ ω = θ} ∩ (W ⁻¹' U ∩ A ⁻¹' {a})) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
      have hlhs_sum : ∑ θ : 𝓣, P_E ({ω | Θ ω = θ} ∩ (W ⁻¹' U ∩ A ⁻¹' {a})) =
          P_E (W ⁻¹' U ∩ A ⁻¹' {a}) := by
        rw [← measure_biUnion_finset hdisj fun θ _ ↦
          (hΘ (measurableSet_singleton θ)).inter ((hmW hU).inter (hA (measurableSet_singleton a)))]
        congr 1; ext ω; simp
      rw [← hlhs_sum]; simp_rw [hcell _ a hU]
      rw [← lintegral_finsetSum (f := fun θ w ↦ qW w θ * qAB (πB w) a) Finset.univ
        fun θ _ ↦ (hm_qW θ).mul ((hm_qAB a).comp hπB)]
      exact lintegral_congr fun w ↦ by
        have hsum1 : ∑ θ : 𝓣, qW w θ = 1 := by simpa using (qW w).tsum_coe
        rw [← Finset.sum_mul, hsum1, one_mul]
    have hae_θ : ∀ θ : 𝓣,
        (fun wa : γ × α ↦ bayesPosterior P_E Θ (fun ω ↦ (W ω, A ω)) wa θ) =ᵐ[
          P_E.map (fun ω ↦ (W ω, A ω))] (fun wa ↦ qW wa.1 θ) := fun θ ↦ by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P_E Θ _) θ)
        ((hm_qW θ).comp measurable_fst) fun M hM _ ↦ ?_
      rw [lintegral_bayesPosterior_eq P_E hΘ hmWA hM θ]
      let μ₁ := (P_E.map (fun ω ↦ (W ω, A ω))).withDensity (fun wa : γ × α ↦ qW wa.1 θ)
      let μ₂ := (P_E.restrict {ω | Θ ω = θ}).map (fun ω ↦ (W ω, A ω))
      have heq_μ : μ₁ = μ₂ := by
        have _ : IsFiniteMeasure μ₁ := ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          exact lt_of_le_of_lt (lintegral_mono fun wa ↦ (qW wa.1).coe_le_one θ) (by simp)⟩
        have _ : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
        refine Measure.ext_prod fun {U C} hU hC ↦ ?_
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∈ C)))
            (fun a : α ↦ U ×ˢ ({a} : Set α)) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
        have hun : (⋃ a ∈ Finset.univ.filter (· ∈ C), U ×ˢ ({a} : Set α)) = U ×ˢ C := by
          ext ⟨w, a⟩; simp
        rw [← hun, measure_biUnion_finset hdisj fun a _ ↦ hU.prod (measurableSet_singleton a),
          measure_biUnion_finset hdisj fun a _ ↦ hU.prod (measurableSet_singleton a)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hmap_a : (P_E.restrict (A ⁻¹' {a})).map W =
            (P_E.map W).withDensity (fun w ↦ qAB (πB w) a) := by
          ext S hS
          rw [Measure.map_apply hmW hS, Measure.restrict_apply (hmW hS),
            withDensity_apply _ hS, hsum_θ a hS]
        have hlhs_a : μ₁ (U ×ˢ {a}) = ∫⁻ w in U, qW w θ * qAB (πB w) a ∂(P_E.map W) := by
          dsimp only [μ₁]
          rw [withDensity_apply _ (hU.prod (measurableSet_singleton a)),
            setLIntegral_map (f := fun wa : γ × α ↦ qW wa.1 θ)
              (hU.prod (measurableSet_singleton a)) ((hm_qW θ).comp measurable_fst) hmWA,
            show (fun ω ↦ (W ω, A ω)) ⁻¹' (U ×ˢ {a}) = W ⁻¹' U ∩ A ⁻¹' {a} from rfl,
            ← Measure.restrict_restrict (hmW hU), ← setLIntegral_map hU (hm_qW θ) hmW, hmap_a,
            ← lintegral_indicator hU,
            lintegral_withDensity_eq_lintegral_mul (f := fun w : γ ↦ qAB (πB w) a) _
              ((hm_qAB a).comp hπB) ((hm_qW θ).indicator hU), ← lintegral_indicator hU]
          exact lintegral_congr fun w ↦ by by_cases hw : w ∈ U <;> simp [hw, mul_comm]
        have hrhs_a : μ₂ (U ×ˢ {a}) = ∫⁻ w in U, qW w θ * qAB (πB w) a ∂(P_E.map W) := by
          dsimp only [μ₂]
          rw [Measure.map_apply hmWA (hU.prod (measurableSet_singleton a)),
            Measure.restrict_apply (hmWA (hU.prod (measurableSet_singleton a))), Set.inter_comm]
          exact hcell θ a hU
        exact hlhs_a.trans hrhs_a.symm
      have hc := congrArg (fun ν ↦ ν M) heq_μ
      dsimp only [μ₁, μ₂] at hc
      rw [withDensity_apply _ hM, Measure.map_apply hmWA hM,
        Measure.restrict_apply (hmWA hM), Set.inter_comm] at hc
      exact hc.symm
    have hae_pmf : (fun wa : γ × α ↦ bayesPosterior P_E Θ (fun ω ↦ (W ω, A ω)) wa)
        =ᵐ[P_E.map (fun ω ↦ (W ω, A ω))] (fun wa ↦ qW wa.1) :=
      (ae_all_iff.2 hae_θ).mono fun _ hwa ↦ PMF.ext hwa
    have hofReal : ENNReal.ofReal (bayesLogLoss P_E Θ (fun ω ↦ (W ω, A ω))) =
        ENNReal.ofReal (bayesLogLoss P_E Θ W) := by
      rw [← expectedLogLossENNReal_bayesPosterior_eq_ofReal P_E hΘ hmWA,
        ← expectedLogLossENNReal_bayesPosterior_eq_ofReal P_E hΘ hmW,
        expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P_E hΘ hmWA
          (isMeasurablePredictor_bayesPosterior _ _ _),
        expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P_E hΘ hmW
          (isMeasurablePredictor_bayesPosterior _ _ _)]
      congr 1
      have hm_ce : Measurable (fun w : γ ↦ pmfCrossEntropy (qW w) (qW w)) := by
        simp_rw [pmfCrossEntropy_self, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
          pmfShannonEntropyReal_def]
        exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun θ _ ↦
          Real.continuous_negMulLog.measurable.comp (hm_qW θ).ennreal_toReal)
      have hcg : (∫⁻ wa, pmfCrossEntropy (bayesPosterior P_E Θ (fun ω ↦ (W ω, A ω)) wa)
            (bayesPosterior P_E Θ (fun ω ↦ (W ω, A ω)) wa) ∂(P_E.map (fun ω ↦ (W ω, A ω)))) =
          ∫⁻ wa, pmfCrossEntropy (qW wa.1) (qW wa.1) ∂(P_E.map (fun ω ↦ (W ω, A ω))) :=
        lintegral_congr_ae (hae_pmf.mono fun wa hwa ↦ by dsimp only at hwa ⊢; rw [hwa])
      rw [hcg, show P_E.map W = (P_E.map (fun ω ↦ (W ω, A ω))).map Prod.fst by
        rw [Measure.map_map measurable_fst hmWA]; rfl, lintegral_map hm_ce measurable_fst]
    have htr := congrArg ENNReal.toReal hofReal
    rw [ENNReal.toReal_ofReal (bayesLogLoss_nonneg _ _ _),
      ENNReal.toReal_ofReal (bayesLogLoss_nonneg _ _ _)] at htr
    exact htr.symm.le

private lemma compProd_map_eq_of_cond {Ω 𝓣 𝒳 : Type*} [MeasurableSpace Ω]
    [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Ω → 𝓣} {X : Ω → 𝒳}
    (hΘ : Measurable Θ) (hX : Measurable X) (κ : Kernel 𝓣 𝒳) [IsMarkovKernel κ]
    (hκ : ∀ θ, μ {ω | Θ ω = θ} ≠ 0 → κ θ = (ProbabilityTheory.cond μ {ω | Θ ω = θ}).map X) :
    (μ.map Θ) ⊗ₘ κ = μ.map (fun ω ↦ (Θ ω, X ω)) := by
  classical
  let _ := Fintype.ofFinite 𝓣
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA, lintegral_fintype,
    Measure.map_apply (hΘ.prodMk hX) (hA.prod hB)]
  have hpart : μ ((fun ω ↦ (Θ ω, X ω)) ⁻¹' (A ×ˢ B)) =
      ∑ θ : 𝓣, if θ ∈ A then μ ({ω | Θ ω = θ} ∩ X ⁻¹' B) else 0 := by
    have hmθ : ∀ θ : 𝓣, MeasurableSet {ω | Θ ω = θ} := fun θ ↦ hΘ (measurableSet_singleton θ)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset 𝓣))
        (fun θ : 𝓣 ↦ {ω | Θ ω = θ} ∩ ((fun ω ↦ (Θ ω, X ω)) ⁻¹' (A ×ˢ B))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hunion : (⋃ θ ∈ (Finset.univ : Finset 𝓣),
        {ω | Θ ω = θ} ∩ ((fun ω ↦ (Θ ω, X ω)) ⁻¹' (A ×ˢ B))) =
        (fun ω ↦ (Θ ω, X ω)) ⁻¹' (A ×ˢ B) := by ext ω; simp
    conv_lhs => rw [← hunion]
    rw [measure_biUnion_finset hdisj fun θ _ ↦ (hmθ θ).inter ((hΘ.prodMk hX) (hA.prod hB))]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases hθA : θ ∈ A
    · simp only [hθA, ↓reduceIte]; congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h1.symm ▸ hθA, h3⟩⟩
    · simp only [hθA, ↓reduceIte]
      convert measure_empty (μ := μ)
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl hA' _; exact hθA hA'
  rw [hpart]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθA : θ ∈ A
  · simp only [hθA, Set.indicator_of_mem, ↓reduceIte,
      Measure.map_apply hΘ (measurableSet_singleton θ),
      show Θ ⁻¹' {θ} = {ω | Θ ω = θ} from rfl]
    by_cases h0 : μ {ω | Θ ω = θ} = 0
    · rw [h0, mul_zero, measure_mono_null Set.inter_subset_left h0]
    · have hmθ : MeasurableSet {ω | Θ ω = θ} := hΘ (measurableSet_singleton θ)
      rw [hκ θ h0, Measure.map_apply hX hB, ProbabilityTheory.cond_apply hmθ μ (X ⁻¹' B),
        mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top μ _), one_mul]
  · simp [hθA]

/-- If $V$ and $W$ are conditionally independent given $\Theta$, then
$\mathrm{I}(\Theta; V \mid W) \le \mathrm{I}(\Theta; V)$. -/
theorem condMutualInfoBits_le_mutualInfoBits_of_cond_indep {Ω 𝓣 𝓦 𝓥 : Type*}
    [MeasurableSpace Ω] [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓦] [MeasurableSpace 𝓥] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} {V : Ω → 𝓥}
    (hΘ : Measurable Θ) (hW : Measurable W) (hV : Measurable V)
    (hcind : ∀ θ : 𝓣, IndepFun V W (ProbabilityTheory.cond μ {ω | Θ ω = θ})) :
    condMutualInfoBits Θ V W μ ≤ mutualInfoBits Θ V μ := by
  classical
  let _ := Fintype.ofFinite 𝓣
  let κW : Kernel 𝓣 𝓦 :=
    ⟨fun θ ↦ if μ {ω | Θ ω = θ} = 0 then μ.map W
      else (ProbabilityTheory.cond μ {ω | Θ ω = θ}).map W, Measurable.of_discrete⟩
  let κV : Kernel 𝓣 𝓥 :=
    ⟨fun θ ↦ if μ {ω | Θ ω = θ} = 0 then μ.map V
      else (ProbabilityTheory.cond μ {ω | Θ ω = θ}).map V, Measurable.of_discrete⟩
  have _ : IsMarkovKernel κW := ⟨fun θ ↦ by
    dsimp [κW]; split_ifs with h0
    · exact ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) h0
      exact ⟨by rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have _ : IsMarkovKernel κV := ⟨fun θ ↦ by
    dsimp [κV]; split_ifs with h0
    · exact ⟨by rw [Measure.map_apply hV MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) h0
      exact ⟨by rw [Measure.map_apply hV MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hcW : (μ.map Θ) ⊗ₘ κW = μ.map (fun ω ↦ (Θ ω, W ω)) :=
    compProd_map_eq_of_cond hΘ hW κW fun θ h0 ↦ by change (if _ then _ else _) = _; simp [h0]
  have hcV : (μ.map Θ) ⊗ₘ κV = μ.map (fun ω ↦ (Θ ω, V ω)) :=
    compProd_map_eq_of_cond hΘ hV κV fun θ h0 ↦ by change (if _ then _ else _) = _; simp [h0]
  have hcWV : (μ.map Θ) ⊗ₘ (κW.prod κV) = μ.map (fun ω ↦ (Θ ω, (W ω, V ω))) :=
    compProd_map_eq_of_cond hΘ (hW.prodMk hV) (κW.prod κV) fun θ h0 ↦ by
      have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) h0
      rw [Kernel.prod_apply]
      have h1 : κW θ = (ProbabilityTheory.cond μ {ω | Θ ω = θ}).map W := by
        change (if _ then _ else _) = _; simp [h0]
      have h2 : κV θ = (ProbabilityTheory.cond μ {ω | Θ ω = θ}).map V := by
        change (if _ then _ else _) = _; simp [h0]
      rw [h1, h2]
      exact ((indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hV.aemeasurable).1
        (hcind θ).symm).symm
  have hmi_le : mutualInfoRV Θ (fun ω ↦ (W ω, V ω)) μ ≤
      mutualInfoRV Θ W μ + mutualInfoRV Θ V μ := by
    let ρ := μ.map (fun ω ↦ (Θ ω, (W ω, V ω)))
    calc mutualInfoRV Θ (fun ω ↦ (W ω, V ω)) μ
        = mutualInfo ρ := mutualInfoRV_def Θ (fun ω ↦ (W ω, V ω)) μ
      _ ≤ klDiv ρ (ρ.fst.prod ((μ.map W).prod (μ.map V))) :=
          mutualInfo_le_klDiv_fst_prod ρ ((μ.map W).prod (μ.map V))
      _ = klDiv ((μ.map Θ) ⊗ₘ (κW.prod κV))
            ((μ.map Θ) ⊗ₘ Kernel.const 𝓣 ((μ.map W).prod (μ.map V))) := by
          rw [hcWV, Measure.fst_map_prodMk₀ hΘ.aemeasurable (hW.prodMk hV).aemeasurable,
            Measure.compProd_const]
      _ = ∫⁻ θ, klDiv ((κW θ).prod (κV θ)) ((μ.map W).prod (μ.map V)) ∂(μ.map Θ) := by
          rw [TauCeti.klDiv_compProd_right]
          exact lintegral_congr fun θ ↦ by rw [Kernel.prod_apply, Kernel.const_apply]
      _ = (∫⁻ θ, klDiv (κW θ) (μ.map W) ∂(μ.map Θ)) +
            (∫⁻ θ, klDiv (κV θ) (μ.map V) ∂(μ.map Θ)) := by
          simp_rw [TauCeti.klDiv_prod_prod]
          exact lintegral_add_left Measurable.of_discrete _
      _ = klDiv ((μ.map Θ) ⊗ₘ κW) ((μ.map Θ) ⊗ₘ Kernel.const 𝓣 (μ.map W)) +
            klDiv ((μ.map Θ) ⊗ₘ κV) ((μ.map Θ) ⊗ₘ Kernel.const 𝓣 (μ.map V)) := by
          rw [TauCeti.klDiv_compProd_right, TauCeti.klDiv_compProd_right]; rfl
      _ = mutualInfoRV Θ W μ + mutualInfoRV Θ V μ := by
          rw [hcW, hcV, Measure.compProd_const, Measure.compProd_const, mutualInfoRV_def,
            mutualInfo_def, Measure.fst_map_prodMk₀ hΘ.aemeasurable hW.aemeasurable,
            Measure.snd_map_prodMk₀ hΘ.aemeasurable hW.aemeasurable, mutualInfoRV_def,
            mutualInfo_def, Measure.fst_map_prodMk₀ hΘ.aemeasurable hV.aemeasurable,
            Measure.snd_map_prodMk₀ hΘ.aemeasurable hV.aemeasurable]
  rw [condMutualInfoBits_eq_mutualInfoBits_sub μ hΘ hV hW, mutualInfoBits_def, mutualInfoBits_def,
    mutualInfoBits_def]
  have hfinW := mutualInfoRV_ne_top_left μ hΘ hW
  have hfinV := mutualInfoRV_ne_top_left μ hΘ hV
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinW, hfinV⟩) hmi_le
  rw [ENNReal.toReal_add hfinW hfinV] at hreal
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [sub_le_iff_le_add, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

private lemma sum_fiber_eq_of_measurable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure Ω) {X : Ω → α}
    (hX : Measurable X) {Q : Set Ω} (hQ : MeasurableSet Q) :
    ν Q = ∑ a : α, ν ({ω | X ω = a} ∩ Q) := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) (fun a : α ↦ {ω | X ω = a} ∩ Q) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hun : (⋃ a ∈ (Finset.univ : Finset α), {ω | X ω = a} ∩ Q) = Q := by ext ω; simp
  conv_lhs => rw [← hun]
  exact measure_biUnion_finset hdisj fun a _ ↦ (hX (measurableSet_singleton a)).inter hQ

/-- On any `IsHaystackChannel`, the $i$-th screening pair $(T_i, Z_i)$ is independent of
$(\Theta, (T_j, Z_j, V_j)_{j \ne i})$. -/
theorem indepFun_screen_i_other_of_haystack {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥}
    {p J Iver : ℝ} (hchan : IsHaystackChannel P Θ T Z V p J Iver) (i : Fin K) :
    IndepFun (fun ω ↦ (T i ω, Z i ω))
      (fun ω ↦ (Θ ω, fun j : {j : Fin K // j ≠ i} ↦ (T j.1 ω, Z j.1 ω, V j.1 ω))) P := by
  classical
  let _ := Fintype.ofFinite 𝓣
  let J_idx := {j : Fin K // j ≠ i}
  have hmTZ_i : Measurable (fun ω ↦ (T i ω, Z i ω)) :=
    (hchan.measurable_type i).prodMk (hchan.measurable_screen i)
  have hmTZ_rest : Measurable (fun ω (k : J_idx) ↦ (T k.1 ω, Z k.1 ω)) :=
    measurable_pi_iff.2 fun k ↦ (hchan.measurable_type k.1).prodMk (hchan.measurable_screen k.1)
  have hstep : ∀ F : Finset J_idx,
      IndepFun (fun ω ↦ (T i ω, Z i ω))
        (fun ω ↦ (Θ ω, fun k : J_idx ↦ (T k.1 ω, Z k.1 ω), fun k : ↥F ↦ V k.1.1 ω)) P := by
    intro F; induction F using Finset.induction with
    | empty =>
      have h1 := indepFun_coord_compl_of_iIndepFun hchan.indep_records
        (fun k ↦ (hchan.measurable_type k).prodMk (hchan.measurable_screen k)) i
      have hcomb : Measurable (fun x : Fin K → Bool × 𝓩 ↦ (x i, fun k : J_idx ↦ x k.1)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1)
      have h3 := indepFun_prod_right_of_indepFun hmTZ_i hmTZ_rest hchan.measurable_theta
        (hchan.screen_indep_theta.comp hcomb measurable_id) h1
      let φ₀ : (J_idx → Bool × 𝓩) × 𝓣 → 𝓣 × (J_idx → Bool × 𝓩) × (↥(∅ : Finset J_idx) → 𝓥) :=
        fun p ↦ (p.2, p.1, fun k ↦ (Finset.notMem_empty k.1 k.2).elim)
      have hm_φ₀ : Measurable φ₀ := measurable_snd.prodMk (measurable_fst.prodMk
        (measurable_pi_iff.2 fun k ↦ (Finset.notMem_empty k.1 k.2).elim))
      refine (h3.comp measurable_id hm_φ₀).congr Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, id_eq, φ₀]
      congr 2; ext k; exact (Finset.notMem_empty k.1 k.2).elim
    | @insert j F hjF ih =>
      let RestF : Ω → 𝓣 × (J_idx → Bool × 𝓩) × (↥F → 𝓥) :=
        fun ω ↦ (Θ ω, fun k : J_idx ↦ (T k.1 ω, Z k.1 ω), fun k : ↥F ↦ V k.1.1 ω)
      have hmRestF : Measurable RestF := hchan.measurable_theta.prodMk (hmTZ_rest.prodMk
        (measurable_pi_iff.2 fun k ↦ hchan.measurable_verif k.1.1))
      have hind_pair : IndepFun (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (RestF ω, V j.1 ω)) P := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A D hA hD
        let μ₁ := (P.restrict ((fun ω ↦ (T i ω, Z i ω)) ⁻¹' A)).map (fun ω ↦ (RestF ω, V j.1 ω))
        let μ₀ := P.map (fun ω ↦ (RestF ω, V j.1 ω))
        let _ : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map _ _
        let μ₂ := P ((fun ω ↦ (T i ω, Z i ω)) ⁻¹' A) • μ₀
        have heq_μ : μ₁ = μ₂ := by
          have _ : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
          have _ : IsFiniteMeasure μ₂ := ⟨by
            rw [smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top (measure_lt_top P _) (measure_lt_top μ₀ _)⟩
          refine Measure.ext_prod fun {B C} hB hC ↦ ?_
          have hmRV := hmRestF.prodMk (hchan.measurable_verif j.1)
          have hlhs_eq : μ₁ (B ×ˢ C) =
              P (((fun ω ↦ (T i ω, Z i ω)) ⁻¹' A ∩ RestF ⁻¹' B) ∩ V j.1 ⁻¹' C) := by
            dsimp [μ₁]; rw [Measure.map_apply hmRV (hB.prod hC),
              Measure.restrict_apply (hmRV (hB.prod hC))]
            congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
          have hrhs_eq : μ₂ (B ×ˢ C) =
              P ((fun ω ↦ (T i ω, Z i ω)) ⁻¹' A) * P (RestF ⁻¹' B ∩ V j.1 ⁻¹' C) := by
            dsimp [μ₂, μ₀]; rw [smul_apply, smul_eq_mul, Measure.map_apply hmRV (hB.prod hC)]; rfl
          have hmΘT := hchan.measurable_theta.prodMk (hchan.measurable_type j.1)
          rw [hlhs_eq, hrhs_eq, sum_fiber_eq_of_measurable P hmΘT
              (((hmTZ_i hA).inter (hmRestF hB)).inter (hchan.measurable_verif j.1 hC)),
            sum_fiber_eq_of_measurable P hmΘT ((hmRestF hB).inter (hchan.measurable_verif j.1 hC)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun ⟨θ, b⟩ _ ↦ ?_
          let Ev := {ω | Θ ω = θ ∧ T j.1 ω = b}
          have hmEv : MeasurableSet Ev :=
            (hchan.measurable_theta (measurableSet_singleton θ)).inter
              (hchan.measurable_type j.1 (measurableSet_singleton b))
          have hEv_eq : {ω | (Θ ω, T j.1 ω) = (θ, b)} = Ev := by ext ω; simp [Ev]
          rw [hEv_eq]
          by_cases hEv0 : P Ev = 0
          · rw [measure_mono_null Set.inter_subset_left hEv0,
              measure_mono_null Set.inter_subset_left hEv0, mul_zero]
          · have _ : IsProbabilityMeasure (ProbabilityTheory.cond P Ev) :=
              ProbabilityTheory.cond_isProbabilityMeasure hEv0
            let ψ : (Fin K → 𝓩) × ({k : Fin K // k ≠ j.1} → Bool × 𝓥) →
                (Bool × 𝓩) × (𝓣 × (J_idx → Bool × 𝓩) × (↥F → 𝓥)) := fun q ↦
              (((q.2 ⟨i, j.2.symm⟩).1, q.1 i),
               (θ, fun k : J_idx ↦ (if hk : k.1 = j.1 then b else (q.2 ⟨k.1, hk⟩).1, q.1 k.1),
                 fun k : ↥F ↦ (q.2 ⟨k.1.1, fun heq ↦ hjF (Subtype.ext heq ▸ k.2)⟩).2))
            have hm_ψ : Measurable ψ := by
              have hm1 : Measurable (fun q : (Fin K → 𝓩) × ({k : Fin K // k ≠ j.1} → Bool × 𝓥) ↦
                  ((q.2 ⟨i, j.2.symm⟩).1, q.1 i)) :=
                (measurable_fst.comp ((measurable_pi_apply
                  (⟨i, j.2.symm⟩ : {k : Fin K // k ≠ j.1})).comp measurable_snd)).prodMk
                  ((measurable_pi_apply i).comp measurable_fst)
              have hm2 : Measurable (fun q : (Fin K → 𝓩) × ({k : Fin K // k ≠ j.1} → Bool × 𝓥) ↦
                  fun k : J_idx ↦
                    (if hk : k.1 = j.1 then b else (q.2 ⟨k.1, hk⟩).1, q.1 k.1)) :=
                measurable_pi_iff.2 fun k ↦ if hk : k.1 = j.1 then by
                    simp only [hk, ↓reduceDIte]
                    exact measurable_const.prodMk ((measurable_pi_apply j.1).comp measurable_fst)
                  else by
                    simp only [hk, ↓reduceDIte]
                    exact (measurable_fst.comp ((measurable_pi_apply
                      (⟨k.1, hk⟩ : {r : Fin K // r ≠ j.1})).comp measurable_snd)).prodMk
                      ((measurable_pi_apply k.1).comp measurable_fst)
              exact hm1.prodMk (measurable_const.prodMk (hm2.prodMk (measurable_pi_iff.2 fun k ↦
                measurable_snd.comp ((measurable_pi_apply
                  (⟨k.1.1, fun heq ↦ hjF (Subtype.ext heq ▸ k.2)⟩ :
                    {r : Fin K // r ≠ j.1})).comp measurable_snd))))
            have hae_ψ : (ψ ∘ fun ω ↦
                (fun r ↦ Z r ω, fun r : {r : Fin K // r ≠ j.1} ↦ (T r.1 ω, V r.1 ω)))
                =ᵐ[ProbabilityTheory.cond P Ev] fun ω ↦ ((T i ω, Z i ω), RestF ω) := by
              have hae_Ev : ∀ᵐ ω ∂(ProbabilityTheory.cond P Ev), ω ∈ Ev := by
                rw [ae_iff, ProbabilityTheory.cond_apply hmEv,
                  show Ev ∩ {a | a ∉ Ev} = ∅ by ext a; simp, measure_empty, mul_zero]
              filter_upwards [hae_Ev] with ω ⟨hθ, hb⟩
              dsimp only [Function.comp_apply, ψ, RestF]
              refine Prod.ext rfl (Prod.ext hθ.symm (Prod.ext (funext fun k ↦ ?_) rfl))
              by_cases hk : k.1 = j.1 <;> simp [hk, hb]
            have hind_ev := ((hchan.verif_condIndep j.1 θ b).symm.comp hm_ψ measurable_id).congr
              hae_ψ Filter.EventuallyEq.rfl
            have hsplit : ∀ U : Set ((Bool × 𝓩) × (𝓣 × (J_idx → Bool × 𝓩) × (↥F → 𝓥))),
                MeasurableSet U →
                P (Ev ∩ ((fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' U ∩ V j.1 ⁻¹' C)) =
                  P (Ev ∩ (fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' U) *
                    (ProbabilityTheory.cond P Ev) (V j.1 ⁻¹' C) := fun U hU ↦ by
              have hm := hind_ev.measure_inter_preimage_eq_mul U C hU hC
              rw [ProbabilityTheory.cond_apply hmEv, ProbabilityTheory.cond_apply hmEv] at hm
              have hm2 := congrArg ((P Ev) * ·) hm
              change P Ev * ((P Ev)⁻¹ * P (Ev ∩ ((fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' U ∩
                  (id ∘ V j.1) ⁻¹' C))) =
                P Ev * ((P Ev)⁻¹ * P (Ev ∩ (fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' U) *
                  (ProbabilityTheory.cond P Ev) (V j.1 ⁻¹' C)) at hm2
              rwa [← mul_assoc, ENNReal.mul_inv_cancel hEv0 (measure_ne_top P _), one_mul,
                ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hEv0 (measure_ne_top P _),
                one_mul] at hm2
            let S_Ev : Set (𝓣 × (J_idx → Bool × 𝓩) × (↥F → 𝓥)) :=
              {θ} ×ˢ ((Set.pi {j} fun _ ↦ {b} ×ˢ Set.univ) ×ˢ Set.univ)
            have hmS_Ev : MeasurableSet S_Ev := (measurableSet_singleton θ).prod
              ((MeasurableSet.pi (Set.countable_singleton j) fun _ _ ↦
                (measurableSet_singleton b).prod MeasurableSet.univ).prod MeasurableSet.univ)
            have hev_pre : Ev ∩ (fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' (A ×ˢ B) =
                (fun ω ↦ (T i ω, Z i ω)) ⁻¹' A ∩ RestF ⁻¹' (S_Ev ∩ B) := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
                Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, and_true,
                forall_eq, Ev, S_Ev, RestF]; tauto
            have hev_pre2 : Ev ∩ (fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' (Set.univ ×ˢ B) =
                RestF ⁻¹' (S_Ev ∩ B) := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
                Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, and_true, true_and,
                forall_eq, Ev, S_Ev, RestF]
            rw [show Ev ∩ (((fun ω ↦ (T i ω, Z i ω)) ⁻¹' A ∩ RestF ⁻¹' B) ∩ V j.1 ⁻¹' C) =
                Ev ∩ ((fun ω ↦ ((T i ω, Z i ω), RestF ω)) ⁻¹' (A ×ˢ B) ∩ V j.1 ⁻¹' C) by
                ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, and_assoc],
              hsplit (A ×ˢ B) (hA.prod hB), hev_pre,
              ih.measure_inter_preimage_eq_mul A (S_Ev ∩ B) hA (hmS_Ev.inter hB), mul_assoc,
              ← hev_pre2, ← hsplit (Set.univ ×ˢ B) (MeasurableSet.univ.prod hB)]
            congr 2; ext ω; simp [Ev]
        have hc := congrArg (fun ν ↦ ν D) heq_μ
        dsimp [μ₁, μ₂, μ₀] at hc
        rwa [Measure.map_apply (hmRestF.prodMk (hchan.measurable_verif j.1)) hD,
          Measure.restrict_apply ((hmRestF.prodMk (hchan.measurable_verif j.1)) hD),
          Set.inter_comm, smul_apply, smul_eq_mul,
          Measure.map_apply (hmRestF.prodMk (hchan.measurable_verif j.1)) hD] at hc
      let glue : (𝓣 × (J_idx → Bool × 𝓩) × (↥F → 𝓥)) × 𝓥 →
          𝓣 × (J_idx → Bool × 𝓩) × (↥(insert j F) → 𝓥) := fun q ↦ (q.1.1, q.1.2.1, fun k ↦
        if hk : k.1 = j then q.2 else q.1.2.2 ⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 hk⟩)
      have hm_glue : Measurable glue :=
        measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_pi_iff.2 fun k ↦
          if hk : k.1 = j then by simp only [hk, ↓reduceDIte]; exact measurable_snd
          else by
            simp only [hk, ↓reduceDIte]
            exact (measurable_pi_apply
              (⟨k.1, Finset.mem_of_mem_insert_of_ne k.2 hk⟩ : ↥F)).comp measurable_fst.snd.snd))
      refine (hind_pair.comp measurable_id hm_glue).congr Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, glue, RestF]
      congr 2; ext k; by_cases hk : k.1 = j <;> simp [hk]
  let reassemble : 𝓣 × (J_idx → Bool × 𝓩) × (↥(Finset.univ : Finset J_idx) → 𝓥) →
      𝓣 × (J_idx → Bool × 𝓩 × 𝓥) :=
    fun q ↦ (q.1, fun k ↦ ((q.2.1 k).1, (q.2.1 k).2, q.2.2 ⟨k, Finset.mem_univ k⟩))
  have hm_reassemble : Measurable reassemble :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun k ↦
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd.fst)).prodMk
        ((measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd.fst)).prodMk
          ((measurable_pi_apply (⟨k, Finset.mem_univ k⟩ : ↥(Finset.univ : Finset J_idx))).comp
            measurable_snd.snd)))
  exact (hstep Finset.univ).comp measurable_id hm_reassemble

end Papers.arxiv_2602_09127
