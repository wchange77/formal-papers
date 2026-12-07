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

public import Papers.arxiv_2602_09127.ConverseTradeoff
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Randomized Kernel Converse and Verification Budget Lower Bound

Extension of the inspection–verification converse tradeoff (`thm:ver-tradeoff`) to arbitrary
randomized $(K, B)$-budget Markov kernels $\pi$ and their infimum $D^\star(K, B)$, together with
the verification budget lower bound (`cor:ver-budget`, `eq:ver-budget`) for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.kernelBayesRisk_ver_tradeoff`,
  `Papers.arxiv_2602_09127.minBayesRisk_ver_tradeoff`: converse tradeoff for any measurable
  randomized $(K, B)$-budget kernel and for `minBayesRisk` (`cor:tight-sqrt` outer bound
  `eq:outer-sqrt`).
- `Papers.arxiv_2602_09127.ver_budget_lower_bound`,
  `Papers.arxiv_2602_09127.minBayesRisk_ver_budget_lower_bound`: minimum verification budget $B$
  required to achieve target information gain $\Delta \in (0, \mathrm{H}(\Theta))$.

## Source correspondence

- `sections/theory.tex`: Theorem `\label{thm:ver-tradeoff}`, Corollary `\label{cor:tight-sqrt}`,
  and Corollary `\label{cor:ver-budget}`.
- `sections/appendices.tex`: proof of `cor:ver-budget` (`lines 176–210`).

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

section RandomizedKernelConverse

private lemma bayesLogLoss_map_measurePreserving {Ω Ω' 𝓣 𝓦 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓦] {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ μ ν) {Θ : Ω' → 𝓣} {W : Ω' → 𝓦}
    (hΘ : Measurable Θ) (hW : Measurable W) :
    bayesLogLoss μ (Θ ∘ φ) (W ∘ φ) = bayesLogLoss ν Θ W := by
  classical
  let _ := Fintype.ofFinite 𝓣
  rw [bayesLogLoss_def, bayesLogLoss_def]; congr 1
  refine iInf_congr fun q ↦ iInf_congr fun hq ↦ ?_
  rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
  have hm_nl : Measurable (fun x : ℝ≥0∞ ↦ (-ENNReal.log x).toENNReal) := by fun_prop
  have hsum : (fun x : Ω' ↦ (-ENNReal.log (q (W x) (Θ x))).toENNReal) =
      fun x ↦ ∑ θ : 𝓣, (Θ ⁻¹' {θ}).indicator (fun x' ↦ (-ENNReal.log (q (W x') θ)).toENNReal) x :=
    funext fun x ↦ by
      symm; rw [Finset.sum_eq_single (Θ x)]
      · simp
      · intro θ _ hne; exact Set.indicator_of_notMem (by simpa using hne.symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
  have hm_fn : Measurable fun x : Ω' ↦ (-ENNReal.log (q (W x) (Θ x))).toENNReal := by
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun θ _ ↦
      ((hm_nl.comp (isMeasurablePredictor_iff.1 hq θ)).comp hW).indicator
        (hΘ (measurableSet_singleton θ))
  exact hφ.lintegral_comp hm_fn

private lemma cond_prod_eq_of_fst {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (ν : Measure α) [IsProbabilityMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) :
    ProbabilityTheory.cond (P.prod ν) {p : Ω × α | p.1 ∈ E} =
      (ProbabilityTheory.cond P E).prod ν := by
  have hfst : MeasurePreserving (Prod.fst : Ω × α → Ω) (P.prod ν) P := measurePreserving_fst
  by_cases h0 : P E = 0
  · have h0' : (P.prod ν) {p : Ω × α | p.1 ∈ E} = 0 := by
      rw [show {p : Ω × α | p.1 ∈ E} = Prod.fst ⁻¹' E from rfl,
        hfst.measure_preimage hE.nullMeasurableSet, h0]
    rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0'), ProbabilityTheory.cond_eq_zero.2 (Or.inr h0),
      Measure.zero_prod]
  · refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    rw [Measure.prod_prod, show {p : Ω × α | p.1 ∈ E} = Prod.fst ⁻¹' E from rfl,
      ProbabilityTheory.cond_apply (measurable_fst hE), ProbabilityTheory.cond_apply hE,
      hfst.measure_preimage hE.nullMeasurableSet,
      show Prod.fst ⁻¹' E ∩ A ×ˢ C = (E ∩ A) ×ˢ C by ext; simp [and_assoc],
      Measure.prod_prod, mul_assoc]

private lemma indepFun_fst_of_prod {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : Ω → β} {g : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P) :
    IndepFun (fun p : Ω × α ↦ f p.1) (fun p : Ω × α ↦ g p.1) (P.prod ν) := by
  have hfst : MeasurePreserving (Prod.fst : Ω × α → Ω) (P.prod ν) P := measurePreserving_fst
  change IndepFun (f ∘ Prod.fst) (g ∘ Prod.fst) (P.prod ν)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp measurable_fst).aemeasurable
    (hg.comp measurable_fst).aemeasurable]
  change (P.prod ν).map ((fun ω ↦ (f ω, g ω)) ∘ Prod.fst) =
    ((P.prod ν).map (f ∘ Prod.fst)).prod ((P.prod ν).map (g ∘ Prod.fst))
  rw [← Measure.map_map (hf.prodMk hg) measurable_fst, ← Measure.map_map hf measurable_fst,
    ← Measure.map_map hg measurable_fst, hfst.map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 hfg

private noncomputable def pmfCumMass {K : ℕ} {𝓩 : Type*}
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool)))
    (z : Fin K → 𝓩) (m : ℕ) : ℝ :=
  ∑ j : Fin (Fintype.card (Fin K → Bool)), if j.1 < m then (π z (e.symm j)).toReal else 0

private noncomputable def pmfInverseTransform {K : ℕ} {𝓩 : Type*}
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool)))
    (zw : (Fin K → 𝓩) × ℝ) : Fin K → Bool := by
  classical
  exact if _ : zw.2 ∈ Set.Ico (0 : ℝ) 1 then
    if h : ∃ j : Fin (Fintype.card (Fin K → Bool)),
        zw.2 ∈ Set.Ico (pmfCumMass π e zw.1 j.1) (pmfCumMass π e zw.1 (j.1 + 1))
      then e.symm (Classical.choose h) else (fun _ ↦ false)
  else (fun _ ↦ false)

private lemma isHaystackChannel_prod_fst {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {T : Fin K → Ω → Bool}
    {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver) (νU : Measure ℝ) [IsProbabilityMeasure νU] :
    IsHaystackChannel (P.prod νU) (fun q ↦ Θ q.1) (fun i q ↦ T i q.1)
      (fun i q ↦ Z i q.1) (fun i q ↦ V i q.1) p J Iver := by
  have hfst : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod νU) P := measurePreserving_fst
  refine
    { hp := hchan.hp
      measurable_theta := hchan.measurable_theta.comp measurable_fst
      measurable_type := fun i ↦ (hchan.measurable_type i).comp measurable_fst
      measurable_screen := fun i ↦ (hchan.measurable_screen i).comp measurable_fst
      measurable_verif := fun i ↦ (hchan.measurable_verif i).comp measurable_fst
      indep_records := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro s sets hmsets
        have hpre_i : (⋂ i ∈ s, (fun q : Ω × ℝ ↦ (T i q.1, Z i q.1)) ⁻¹' sets i) =
            Prod.fst ⁻¹' (⋂ i ∈ s, (fun ω ↦ (T i ω, Z i ω)) ⁻¹' sets i) := by
          ext q; simp
        have hpre_single : ∀ i, (fun q : Ω × ℝ ↦ (T i q.1, Z i q.1)) ⁻¹' sets i =
            Prod.fst ⁻¹' ((fun ω ↦ (T i ω, Z i ω)) ⁻¹' sets i) := fun _ ↦ rfl
        have hm_bi : MeasurableSet (⋂ i ∈ s, (fun ω ↦ (T i ω, Z i ω)) ⁻¹' sets i) :=
          MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
            ((hchan.measurable_type i).prodMk (hchan.measurable_screen i)) (hmsets i hi)
        rw [hpre_i, hfst.measure_preimage hm_bi.nullMeasurableSet,
          (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hchan.indep_records) s hmsets]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [hpre_single i]
        exact (hfst.measure_preimage (((hchan.measurable_type i).prodMk
          (hchan.measurable_screen i)) (hmsets i hi)).nullMeasurableSet).symm
      prob_type_true := fun i ↦ by
        have hm_ev : MeasurableSet {ω | T i ω = true} :=
          (hchan.measurable_type i) (measurableSet_singleton true)
        rw [show {x : Ω × ℝ | T i x.1 = true} = Prod.fst ⁻¹' {ω | T i ω = true} from rfl,
          hfst.measureReal_preimage hm_ev.nullMeasurableSet]
        exact hchan.prob_type_true i
      screen_quality := fun i ↦ by
        rw [screeningQuality_def, mutualInfoBits_def, mutualInfoRV_def]
        have hm : (P.prod νU).map (fun x ↦ (T i x.1, Z i x.1)) =
            P.map (fun ω ↦ (T i ω, Z i ω)) := by
          change (P.prod νU).map ((fun ω ↦ (T i ω, Z i ω)) ∘ Prod.fst) = _
          rw [← Measure.map_map ((hchan.measurable_type i).prodMk (hchan.measurable_screen i))
            measurable_fst, hfst.map_eq]
        rw [hm, ← hchan.screen_quality i, screeningQuality_def, mutualInfoBits_def,
          mutualInfoRV_def]
      screen_indep_theta := indepFun_fst_of_prod
        (measurable_pi_iff.2 fun i ↦ (hchan.measurable_type i).prodMk (hchan.measurable_screen i))
        hchan.measurable_theta hchan.screen_indep_theta
      verif_condIndep := fun i θ b ↦ by
        have hm_ev : MeasurableSet {ω | Θ ω = θ ∧ T i ω = b} :=
          (hchan.measurable_theta (measurableSet_singleton θ)).inter
            ((hchan.measurable_type i) (measurableSet_singleton b))
        rw [show (P.prod νU)[|{q | Θ q.1 = θ ∧ T i q.1 = b}] =
            (P.prod νU)[|{q : Ω × ℝ | q.1 ∈ {ω | Θ ω = θ ∧ T i ω = b}}] from rfl,
          cond_prod_eq_of_fst P νU hm_ev]
        by_cases h0 : P {ω | Θ ω = θ ∧ T i ω = b} = 0
        · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0), Measure.zero_prod]
          exact indepFun_zero_measure _ _
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
          exact indepFun_fst_of_prod (hchan.measurable_verif i)
            ((measurable_pi_iff.2 hchan.measurable_screen).prodMk
              (measurable_pi_iff.2 fun j : {j : Fin K // j ≠ i} ↦
                (hchan.measurable_type j.1).prodMk (hchan.measurable_verif j.1)))
            (hchan.verif_condIndep i θ b)
      verif_uninformative := fun i ↦ by
        have hm_ev : MeasurableSet {ω | T i ω = false} :=
          (hchan.measurable_type i) (measurableSet_singleton false)
        rw [show (P.prod νU)[|{q | T i q.1 = false}] =
            (P.prod νU)[|{q : Ω × ℝ | q.1 ∈ {ω | T i ω = false}}] from rfl,
          cond_prod_eq_of_fst P νU hm_ev]
        by_cases h0 : P {ω | T i ω = false} = 0
        · rw [ProbabilityTheory.cond_eq_zero.2 (Or.inr h0), Measure.zero_prod]
          exact indepFun_zero_measure _ _
        · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
          exact indepFun_fst_of_prod (hchan.measurable_verif i) hchan.measurable_theta
            (hchan.verif_uninformative i)
      verif_informative := fun i ↦ by
        have hm_ev : MeasurableSet {ω | T i ω = true} :=
          (hchan.measurable_type i) (measurableSet_singleton true)
        rw [verifInfo_def, show (P.prod νU)[|{q | T i q.1 = true}] =
            (P.prod νU)[|{q : Ω × ℝ | q.1 ∈ {ω | T i ω = true}}] from rfl,
          cond_prod_eq_of_fst P νU hm_ev, mutualInfoBits_def, mutualInfoRV_def]
        have hf_fst : MeasurePreserving (Prod.fst : Ω × ℝ → Ω)
            ((ProbabilityTheory.cond P {ω | T i ω = true}).prod νU)
            (ProbabilityTheory.cond P {ω | T i ω = true}) := measurePreserving_fst
        have hm : ((ProbabilityTheory.cond P {ω | T i ω = true}).prod νU).map
              (fun x ↦ (Θ x.1, V i x.1)) =
            (ProbabilityTheory.cond P {ω | T i ω = true}).map (fun ω ↦ (Θ ω, V i ω)) := by
          change ((ProbabilityTheory.cond P {ω | T i ω = true}).prod νU).map
              ((fun ω ↦ (Θ ω, V i ω)) ∘ Prod.fst) = _
          rw [← Measure.map_map (hchan.measurable_theta.prodMk (hchan.measurable_verif i))
            measurable_fst, hf_fst.map_eq]
        rw [hm, ← hchan.verif_informative i, verifInfo_def, mutualInfoBits_def, mutualInfoRV_def] }

private lemma pmfCumMass_zero {K : ℕ} {𝓩 : Type*} (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (z : Fin K → 𝓩) :
    pmfCumMass π e z 0 = 0 := by
  simp [pmfCumMass]

private lemma pmfCumMass_succ {K : ℕ} {𝓩 : Type*} (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (z : Fin K → 𝓩)
    (j : Fin (Fintype.card (Fin K → Bool))) :
    pmfCumMass π e z (j.1 + 1) = pmfCumMass π e z j.1 + (π z (e.symm j)).toReal := by
  dsimp only [pmfCumMass]
  rw [← Finset.sum_ite_eq_of_mem Finset.univ j (fun k ↦ (π z (e.symm k)).toReal)
    (Finset.mem_univ j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : k.1 < j.1
  · have hne : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ h1
    simp [h1, Nat.lt_succ_of_lt h1, hne]
  · by_cases hEq : j = k
    · subst hEq; simp
    · have h2 : ¬k.1 < j.1 + 1 := fun hlt ↦
        h1 (lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt) (fun heq ↦ hEq (Fin.ext heq.symm)))
      simp [h1, h2, hEq]

private lemma pmfCumMass_mono {K : ℕ} {𝓩 : Type*} (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (z : Fin K → 𝓩) {a b : ℕ}
    (hab : a ≤ b) : pmfCumMass π e z a ≤ pmfCumMass π e z b :=
  Finset.sum_le_sum fun j _ ↦ by
    split_ifs with h1 h2
    · rfl
    · exact absurd (lt_of_lt_of_le h1 hab) h2
    · exact ENNReal.toReal_nonneg
    · rfl

private lemma pmfCumMass_card {K : ℕ} {𝓩 : Type*} (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (z : Fin K → 𝓩) :
    pmfCumMass π e z (Fintype.card (Fin K → Bool)) = 1 := by
  let M : ℕ := Fintype.card (Fin K → Bool)
  have heq : (∑ j : Fin M, if j.1 < M then (π z (e.symm j)).toReal else 0) =
      ∑ j : Fin M, (π z (e.symm j)).toReal := Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  change (∑ j : Fin M, if j.1 < M then (π z (e.symm j)).toReal else 0) = 1
  rw [heq, Equiv.sum_comp e.symm (fun s ↦ (π z s).toReal),
    ← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
    ← tsum_fintype (L := SummationFilter.unconditional _), (π z).tsum_coe, ENNReal.toReal_one]

private lemma measurable_pmfCumMass {K : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool)) (hπ : ∀ s, Measurable fun z ↦ π z s)
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (m : ℕ) :
    Measurable fun z ↦ pmfCumMass π e z m :=
  Finset.measurable_sum Finset.univ fun j _ ↦ by
    by_cases h : j.1 < m
    · simp only [h, ↓reduceIte]; exact (hπ (e.symm j)).ennreal_toReal
    · simp only [h, ↓reduceIte]; exact measurable_const

private lemma disjoint_Ico_pmfCumMass {K : ℕ} {𝓩 : Type*} (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (z : Fin K → 𝓩)
    {j₁ j₂ : Fin (Fintype.card (Fin K → Bool))} (hne : j₁ ≠ j₂) :
    Disjoint (Set.Ico (pmfCumMass π e z j₁.1) (pmfCumMass π e z (j₁.1 + 1)))
      (Set.Ico (pmfCumMass π e z j₂.1) (pmfCumMass π e z (j₂.1 + 1))) := by
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact Set.disjoint_left.2 fun u ⟨_, hu1⟩ ⟨hu2, _⟩ ↦
      not_le_of_gt hu1 ((pmfCumMass_mono π e z (Nat.succ_le_of_lt hlt)).trans hu2)
  · exact absurd (Fin.ext heq) hne
  · exact Set.disjoint_left.2 fun u ⟨hu1, _⟩ ⟨_, hu2⟩ ↦
      not_le_of_gt hu2 ((pmfCumMass_mono π e z (Nat.succ_le_of_lt hgt)).trans hu1)

private lemma pmfInverseTransform_eq_iff {K : ℕ} {𝓩 : Type*} (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) (z : Fin K → 𝓩) {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (s : Fin K → Bool) :
    pmfInverseTransform π e (z, u) = s ↔
      u ∈ Set.Ico (pmfCumMass π e z (e s).1) (pmfCumMass π e z ((e s).1 + 1)) := by
  classical
  let M : ℕ := Fintype.card (Fin K → Bool)
  let S := Finset.univ.filter fun j : Fin M ↦ u < pmfCumMass π e z (j.1 + 1)
  have hMpos : 0 < M := Fintype.card_pos_iff.2 ⟨fun _ ↦ false⟩
  have hSne : S.Nonempty := ⟨⟨M - 1, Nat.sub_lt hMpos zero_lt_one⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      change u < pmfCumMass π e z ((M - 1) + 1)
      rw [Nat.sub_add_cancel hMpos, pmfCumMass_card]; exact hu.2⟩⟩
  let j := S.min' hSne
  have hlt : u < pmfCumMass π e z (j.1 + 1) := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
  have hge : pmfCumMass π e z j.1 ≤ u := by
    rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
    · rw [h0, pmfCumMass_zero]; exact hu.1
    · have hj_prev : (⟨j.1 - 1, lt_trans (Nat.sub_lt hpos zero_lt_one) j.2⟩ : Fin M) ∉ S :=
        fun hm ↦ not_lt_of_ge (Finset.min'_le S _ hm)
          (Fin.mk_lt_mk.2 (Nat.sub_lt hpos zero_lt_one))
      rw [Finset.mem_filter, not_and, not_lt] at hj_prev
      have hprev := hj_prev (Finset.mem_univ _)
      have hsub_eq : (⟨j.1 - 1, lt_trans (Nat.sub_lt hpos zero_lt_one) j.2⟩ : Fin M).1 + 1 =
          j.1 := Nat.sub_add_cancel hpos
      rwa [hsub_eq] at hprev
  have hj_uniq : ∀ j' : Fin M,
      u ∈ Set.Ico (pmfCumMass π e z j'.1) (pmfCumMass π e z (j'.1 + 1)) → j' = j := fun j' hj' ↦ by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_Ico_pmfCumMass π e z hne) hj' ⟨hge, hlt⟩
  have hex : ∃ j' : Fin M, u ∈ Set.Ico (pmfCumMass π e z j'.1) (pmfCumMass π e z (j'.1 + 1)) :=
    ⟨j, hge, hlt⟩
  have hchoose : Classical.choose hex = j := hj_uniq _ (Classical.choose_spec hex)
  dsimp only [pmfInverseTransform]
  rw [dite_eq_left hu, dite_eq_left hex, hchoose]
  constructor
  · intro hs; rw [← hs, e.apply_symm_apply]; exact ⟨hge, hlt⟩
  · intro hs; rw [← hj_uniq (e s) hs, e.symm_apply_apply]

private lemma measurable_pmfInverseTransform {K : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool)) (hπ : ∀ s, Measurable fun z ↦ π z s)
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) :
    Measurable (pmfInverseTransform π e) := by
  let s₀ : Fin K → Bool := fun _ ↦ false
  refine measurable_to_countable fun zw ↦ ?_
  set s := pmfInverseTransform π e zw
  have hpre : pmfInverseTransform π e ⁻¹' {s} =
      ({q : (Fin K → 𝓩) × ℝ | q.2 ∈ Set.Ico (0 : ℝ) 1 ∧
        pmfCumMass π e q.1 (e s).1 ≤ q.2 ∧ q.2 < pmfCumMass π e q.1 ((e s).1 + 1)}) ∪
      (if s = s₀ then {q : (Fin K → 𝓩) × ℝ | q.2 ∉ Set.Ico (0 : ℝ) 1} else ∅) := by
    ext ⟨z, u⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
    · have hnot : ((z, u) : (Fin K → 𝓩) × ℝ) ∉
          (if s = s₀ then {q : (Fin K → 𝓩) × ℝ | q.2 ∉ Set.Ico (0 : ℝ) 1} else ∅) := by
        split_ifs <;> [simpa using hu; simp]
      rw [pmfInverseTransform_eq_iff π e z hu s]
      exact ⟨fun h ↦ Or.inl ⟨hu, h⟩,
        fun h ↦ h.elim (fun h' ↦ h'.2) fun h' ↦ False.elim (hnot h')⟩
    · have h0 : pmfInverseTransform π e (z, u) = s₀ := by
        dsimp only [pmfInverseTransform]; exact dite_eq_right hu
      rw [h0]
      by_cases hs : s = s₀
      · rw [hs]; simp only [↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨fun _ ↦ Or.inr hu, fun _ ↦ trivial⟩
      · exact ⟨fun h ↦ False.elim (hs h.symm),
          fun h ↦ h.elim (fun h' ↦ False.elim (hu h'.1)) (by simp [hs])⟩
  rw [hpre]
  refine MeasurableSet.union
    ((measurable_snd (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))).inter
      ((measurableSet_le ((measurable_pmfCumMass π hπ e (e s).1).comp measurable_fst)
        measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_pmfCumMass π hπ e ((e s).1 + 1)).comp measurable_fst)))) ?_
  split_ifs
  · exact (measurable_snd measurableSet_Ico).compl
  · exact MeasurableSet.empty

private lemma measurePreserving_pmfInverseTransform {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓩] {K B : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin K → Ω → 𝓩)
    (hZ : ∀ i, Measurable (Z i)) {π : (Fin K → 𝓩) → PMF (Fin K → Bool)}
    (hπ : IsRandomizedBudgetKernel B π)
    (e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool))) :
    let νU : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
    let g := pmfInverseTransform π e
    Measurable g ∧
      MeasurePreserving (fun q : Ω × ℝ ↦ (q.1, g (fun i ↦ Z i q.1, q.2))) (P.prod νU)
        (P ⊗ₘ selectionMarkovKernel Z hZ π hπ.measurable_pmf) ∧
      ∀ᵐ q : Ω × ℝ ∂(P.prod νU),
        (∑ i : Fin K, if g (fun i ↦ Z i q.1, q.2) i then (1 : ℕ) else 0) ≤ B := by
  classical
  let νU : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure νU :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  have hm_g : Measurable (pmfInverseTransform π e) :=
    measurable_pmfInverseTransform π hπ.measurable_pmf e
  have hmZ_vec : Measurable (fun q : Ω × ℝ ↦ fun i ↦ Z i q.1) :=
    (measurable_pi_iff.2 hZ).comp measurable_fst
  let φ : Ω × ℝ → Ω × (Fin K → Bool) :=
    fun q ↦ (q.1, pmfInverseTransform π e (fun i ↦ Z i q.1, q.2))
  have hm_φ : Measurable φ := measurable_fst.prodMk (hm_g.comp (hmZ_vec.prodMk measurable_snd))
  refine ⟨hm_g, ⟨hm_φ, Measure.ext_prod fun {A B} hA hB ↦ ?_⟩, ?_⟩
  · rw [Measure.map_apply hm_φ (hA.prod hB), Measure.compProd_apply_prod hA hB,
      show φ ⁻¹' (A ×ˢ B) =
          {q : Ω × ℝ | q.1 ∈ A ∧ pmfInverseTransform π e (fun i ↦ Z i q.1, q.2) ∈ B} by
        ext; simp [φ]]
    have hmeas_int : MeasurableSet
        {q : Ω × ℝ | q.1 ∈ A ∧ pmfInverseTransform π e (fun i ↦ Z i q.1, q.2) ∈ B} :=
      (measurable_fst hA).inter ((hm_g.comp (hmZ_vec.prodMk measurable_snd))
        (MeasurableSet.of_discrete : MeasurableSet B))
    rw [Measure.prod_apply hmeas_int, ← lintegral_indicator hA]
    have hlhs : ∫⁻ x, νU (Prod.mk x ⁻¹'
          {q : Ω × ℝ | q.1 ∈ A ∧ pmfInverseTransform π e (fun i ↦ Z i q.1, q.2) ∈ B}) ∂P =
        ∫⁻ x, A.indicator (fun ω ↦
          νU {u : ℝ | pmfInverseTransform π e (fun i ↦ Z i ω, u) ∈ B}) x ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      by_cases hωA : ω ∈ A <;> simp [hωA, Set.preimage]
    rw [hlhs]; refine lintegral_congr fun ω ↦ ?_
    by_cases hωA : ω ∈ A
    · simp only [hωA, Set.indicator_of_mem]
      have heq_pre : {u : ℝ | pmfInverseTransform π e (fun i ↦ Z i ω, u) ∈ B} ∩ Set.Ico 0 1 =
          ⋃ s ∈ Finset.univ.filter (· ∈ B),
            Set.Ico (pmfCumMass π e (fun i ↦ Z i ω) (e s).1)
              (pmfCumMass π e (fun i ↦ Z i ω) ((e s).1 + 1)) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
        constructor
        · rintro ⟨hB', hu⟩
          exact ⟨pmfInverseTransform π e (fun i ↦ Z i ω, u), hB',
            (pmfInverseTransform_eq_iff π e _ hu _).1 rfl⟩
        · rintro ⟨s, hsB, hmem⟩
          have hu : u ∈ Set.Ico (0 : ℝ) 1 := by
            have h0 : (0 : ℝ) ≤ pmfCumMass π e (fun i ↦ Z i ω) (e s).1 := by
              rw [← pmfCumMass_zero π e (fun i ↦ Z i ω)]
              exact pmfCumMass_mono π e _ (Nat.zero_le _)
            have h1 : pmfCumMass π e (fun i ↦ Z i ω) ((e s).1 + 1) ≤ 1 := by
              rw [← pmfCumMass_card π e (fun i ↦ Z i ω)]
              exact pmfCumMass_mono π e _ (e s).2
            exact ⟨h0.trans hmem.1, lt_of_lt_of_le hmem.2 h1⟩
          exact ⟨by rw [(pmfInverseTransform_eq_iff π e _ hu s).2 hmem]; exact hsB, hu⟩
      have hm_Su : MeasurableSet {u : ℝ | pmfInverseTransform π e (fun i ↦ Z i ω, u) ∈ B} :=
        (hm_g.comp ((measurable_const (a := fun i ↦ Z i ω)).prodMk measurable_id))
          (MeasurableSet.of_discrete : MeasurableSet B)
      have hνU : νU {u : ℝ | pmfInverseTransform π e (fun i ↦ Z i ω, u) ∈ B} =
          volume ({u : ℝ | pmfInverseTransform π e (fun i ↦ Z i ω, u) ∈ B} ∩ Set.Ico 0 1) :=
        Measure.restrict_apply hm_Su
      rw [hνU, heq_pre, measure_biUnion_finset]
      · rw [Finset.sum_filter, selectionMarkovKernel_apply, PMF.toMeasure_apply_fintype]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s ∈ B
        · simp [hs, Real.volume_Ico, pmfCumMass_succ, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        · simp [hs]
      · intro s₁ _ s₂ _ hne
        exact disjoint_Ico_pmfCumMass π e _ (fun h ↦ hne (e.injective h))
      · intro s _; exact measurableSet_Ico
    · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]
  · have hae : ∀ᵐ q : Ω × ℝ ∂(P.prod νU), q.2 ∈ Set.Ico (0 : ℝ) 1 := by
      rw [ae_iff, show {q : Ω × ℝ | ¬q.2 ∈ Set.Ico (0 : ℝ) 1} =
        Prod.snd ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ from rfl,
        (measurePreserving_snd : MeasurePreserving Prod.snd (P.prod νU) νU).measure_preimage
          measurableSet_Ico.compl.nullMeasurableSet]
      rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]
    filter_upwards [hae] with ⟨ω, u⟩ hu
    have hpos : π (fun i ↦ Z i ω) (pmfInverseTransform π e (fun i ↦ Z i ω, u)) ≠ 0 := by
      intro h0
      have hmem := (pmfInverseTransform_eq_iff π e (fun i ↦ Z i ω) hu _).1 rfl
      have heq_cum : pmfCumMass π e (fun i ↦ Z i ω)
            ((e (pmfInverseTransform π e (fun i ↦ Z i ω, u))).1 + 1) =
          pmfCumMass π e (fun i ↦ Z i ω)
            (e (pmfInverseTransform π e (fun i ↦ Z i ω, u))).1 := by
        rw [pmfCumMass_succ, e.symm_apply_apply, h0, ENNReal.toReal_zero, add_zero]
      exact absurd (lt_of_le_of_lt hmem.1 (heq_cum ▸ hmem.2)) (lt_irrefl _)
    exact hπ.card_le _ _ hpos

/-- **Theorem 6 (randomized Markov kernel form)**: inspection–verification converse tradeoff for
any measurable randomized $(K, B)$-budget kernel $\pi$. -/
theorem kernelBayesRisk_ver_tradeoff {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω] [Fintype 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K B : ℕ} (hK : 0 < K) {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    {π : (Fin K → 𝓩) → PMF (Fin K → Bool)} (hπ : IsRandomizedBudgetKernel B π) :
    entropyBits Θ P - kernelBayesRisk P Θ T Z hchan.measurable_screen V π hπ.measurable_pmf ≤
      (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
  classical
  let e : (Fin K → Bool) ≃ Fin (Fintype.card (Fin K → Bool)) := Fintype.equivFin (Fin K → Bool)
  let νU : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure νU :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
  let P' : Measure (Ω × ℝ) := P.prod νU
  have _ : IsProbabilityMeasure P' := inferInstance
  let g := pmfInverseTransform π e
  obtain ⟨hm_g, hφ_mp, hbudget_ae⟩ :=
    measurePreserving_pmfInverseTransform P Z hchan.measurable_screen hπ e
  let Θ' : Ω × ℝ → 𝓣 := fun q ↦ Θ q.1
  let T' : Fin K → Ω × ℝ → Bool := fun i q ↦ T i q.1
  let Z' : Fin K → Ω × ℝ → 𝓩 := fun i q ↦ Z i q.1
  let V' : Fin K → Ω × ℝ → 𝓥 := fun i q ↦ V i q.1
  let S' : Ω × ℝ → Fin K → Bool := fun q ↦ g (fun i ↦ Z i q.1, q.2)
  have hchan' : IsHaystackChannel P' Θ' T' Z' V' p J Iver :=
    isHaystackChannel_prod_fst hchan νU
  have hpol' : IsBudgetPolicy B P' Θ' T' Z' V' Prod.snd S' :=
    { measurable_priv := measurable_snd
      priv_indep := (indepFun_prod
        (hchan.measurable_theta.prodMk (measurable_pi_iff.2 fun i ↦
          (hchan.measurable_type i).prodMk ((hchan.measurable_screen i).prodMk
            (hchan.measurable_verif i)))) measurable_id).symm
      exists_rule := ⟨g, hm_g, fun _ ↦ rfl⟩
      budget_ae := hbudget_ae }
  have hrisk_eq : kernelBayesRisk P Θ T Z hchan.measurable_screen V π hπ.measurable_pmf =
      policyBayesRisk P' Θ' T' Z' V' S' := by
    rw [kernelBayesRisk_def, policyBayesRisk_def, policyBayesRisk_def]
    have hmW : Measurable (fun q : Ω × (Fin K → Bool) ↦
        (fun i ↦ Z i q.1, policyTranscript q.2 (T · q.1) (V · q.1))) :=
      (measurable_pi_iff.2 fun i ↦ (hchan.measurable_screen i).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun i ↦ by
          have heq : (fun q : Ω × (Fin K → Bool) ↦
              policyTranscript q.2 (T · q.1) (V · q.1) i) =
              fun q ↦ if q.2 i = true then some (T i q.1, V i q.1) else none := funext fun q ↦ by
            simp [policyTranscript_apply, verifTranscript_def]
          rw [heq]
          have hcond_meas : MeasurableSet {q : Ω × (Fin K → Bool) | q.2 i = true} :=
            show MeasurableSet ((fun q : Ω × (Fin K → Bool) ↦ q.2 i) ⁻¹' {true}) from
              ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton true)
          exact Measurable.ite hcond_meas
            (Option.measurable_some.comp (((hchan.measurable_type i).comp measurable_fst).prodMk
              ((hchan.measurable_verif i).comp measurable_fst)))
            measurable_const)
    exact (bayesLogLoss_map_measurePreserving hφ_mp (hchan.measurable_theta.comp measurable_fst)
      hmW).symm
  have hent_eq : entropyBits Θ' P' = entropyBits Θ P := by
    rw [entropyBits_def, entropyBits_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def]
    change shannonEntropyReal (P'.map (Θ ∘ Prod.fst)) / Real.log 2 = _
    rw [← Measure.map_map hchan.measurable_theta measurable_fst,
      (measurePreserving_fst : MeasurePreserving Prod.fst P' P).map_eq]
  rw [hrisk_eq, ← hent_eq]
  exact ver_tradeoff hK hchan' hpol'

/-- **Theorem 6 (infimum over all randomized $(K, B)$-budget kernels)**: minimum Bayes log-loss
converse tradeoff (`cor:tight-sqrt` outer bound `eq:outer-sqrt`):
$\mathrm{H}(\Theta) - D^\star(K, B) \le B \cdot I_{\mathrm{ver}}
\left( p + \sqrt{\frac{\ln 2}{2}} \sqrt{\frac{J K}{B}} \right)$. -/
theorem minBayesRisk_ver_tradeoff {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω] [Fintype 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K B : ℕ} (hK : 0 < K) {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {p J Iver : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver) :
    entropyBits Θ P - minBayesRisk B P Θ T Z hchan.measurable_screen V ≤
      (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
  let π₀ : (Fin K → 𝓩) → PMF (Fin K → Bool) := fun _ ↦ PMF.pure (fun _ ↦ false)
  have hπ₀ : IsRandomizedBudgetKernel B π₀ :=
    ⟨fun _ ↦ measurable_const, fun _ s hs ↦ by
      have hsf : s = fun _ ↦ false := by
        by_contra hne; exact hs (by simp [π₀, PMF.pure_apply, hne])
      subst hsf; simp⟩
  have hne : {r : ℝ | ∃ (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
      (h : IsRandomizedBudgetKernel B π),
      r = kernelBayesRisk P Θ T Z hchan.measurable_screen V π h.measurable_pmf}.Nonempty :=
    ⟨_, ⟨π₀, hπ₀, rfl⟩⟩
  have hbdd : ∀ r ∈ {r : ℝ | ∃ (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
      (h : IsRandomizedBudgetKernel B π),
      r = kernelBayesRisk P Θ T Z hchan.measurable_screen V π h.measurable_pmf},
      entropyBits Θ P - (B : ℝ) * Iver *
        (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) ≤ r := by
    rintro r ⟨π, hπ, rfl⟩
    linarith [kernelBayesRisk_ver_tradeoff hK hchan hπ]
  have hmin := le_csInf hne hbdd
  rw [← minBayesRisk_def] at hmin
  linarith


end RandomizedKernelConverse

/-! ### 5. Verification budget lower bound (`cor:ver-budget`, `eq:ver-budget`) -/

section VerificationBudget

private lemma ver_budget_alg_of_tradeoff {p J Iver Δ : ℝ} {K B : ℕ}
    (hp : 0 < p) (hJ : 0 ≤ J) (hIver : 0 ≤ Iver) (hΔ : 0 < Δ)
    (h_tradeoff : Δ ≤ (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ)))) :
    (1 / (4 * p ^ 2)) *
        (√((Real.log 2 / 2) * J * (K : ℝ) + 4 * p * Δ / Iver) -
          √((Real.log 2 / 2) * J * (K : ℝ))) ^ 2 ≤ (B : ℝ) := by
  have hIver_pos : 0 < Iver := by
    rcases eq_or_lt_of_le hIver with h0 | hpos
    · rw [← h0, mul_zero, zero_mul] at h_tradeoff; linarith
    · exact hpos
  have hBpos : (0 : ℝ) < B := by
    by_contra hle
    have hB0 : B = 0 := Nat.eq_zero_of_le_zero (not_lt.1 fun hgt ↦ hle (Nat.cast_pos.2 hgt))
    rw [hB0, Nat.cast_zero, zero_mul, zero_mul] at h_tradeoff; linarith
  set a : ℝ := √((Real.log 2 / 2) * J * (K : ℝ))
  set g : ℝ := Δ / Iver
  set x : ℝ := √(B : ℝ)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hg_pos : 0 < g := div_pos hΔ hIver_pos
  have hx_pos : 0 < x := Real.sqrt_pos.2 hBpos
  have hx_sq : x ^ 2 = (B : ℝ) := Real.sq_sqrt hBpos.le
  have hrew : (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) =
      Iver * (p * x ^ 2 + a * x) := by
    have hax : a * x = (B : ℝ) * (√(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
      calc a * x = √((Real.log 2 / 2) * J * (K : ℝ)) * √(B : ℝ) := rfl
        _ = √((Real.log 2 / 2) * J * (K : ℝ) * (B : ℝ)) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = √((B : ℝ) ^ 2 * ((Real.log 2 / 2) * (J * (K : ℝ) / (B : ℝ)))) := by
            congr 1; field_simp
        _ = √((B : ℝ) ^ 2) * (√(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
            rw [Real.sqrt_mul (sq_nonneg (B : ℝ)), Real.sqrt_mul (by positivity)]
        _ = (B : ℝ) * (√(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ))) := by
            rw [Real.sqrt_sq hBpos.le]
    calc (B : ℝ) * Iver * (p + √(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ)))
        = Iver * (p * (B : ℝ) + (B : ℝ) * (√(Real.log 2 / 2) * √(J * (K : ℝ) / (B : ℝ)))) := by
          ring
      _ = Iver * (p * x ^ 2 + a * x) := by rw [← hax, ← hx_sq]
  rw [hrew] at h_tradeoff
  have hquad : g ≤ p * x ^ 2 + a * x := (div_le_iff₀' hIver_pos).2 h_tradeoff
  have hdisc : (2 * p * x + a) ^ 2 ≥ a ^ 2 + 4 * p * g := by
    nlinarith [mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 4 * p)]
  have hroot_le : √(a ^ 2 + 4 * p * g) ≤ 2 * p * x + a :=
    (Real.sqrt_le_sqrt hdisc).trans_eq (Real.sqrt_sq (by positivity))
  have hx_ge : (√(a ^ 2 + 4 * p * g) - a) / (2 * p) ≤ x :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  have ha_sq : a ^ 2 = (Real.log 2 / 2) * J * (K : ℝ) := Real.sq_sqrt (by positivity)
  have hnum_nn : 0 ≤ (√(a ^ 2 + 4 * p * g) - a) / (2 * p) := by
    refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
    calc a = √(a ^ 2) := (Real.sqrt_sq ha_nn).symm
      _ ≤ √(a ^ 2 + 4 * p * g) := Real.sqrt_le_sqrt (by linarith [mul_pos hp hg_pos])
  have hsq_le : ((√(a ^ 2 + 4 * p * g) - a) / (2 * p)) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ hnum_nn hx_ge 2
  have hrhs_eq : (1 / (4 * p ^ 2)) *
      (√((Real.log 2 / 2) * J * (K : ℝ) + 4 * p * Δ / Iver) -
        √((Real.log 2 / 2) * J * (K : ℝ))) ^ 2 =
      ((√(a ^ 2 + 4 * p * g) - a) / (2 * p)) ^ 2 := by
    rw [ha_sq, div_pow, show 4 * p * Δ / Iver = 4 * p * g from by simp [g]; ring]
    ring
  rw [hrhs_eq]
  exact hsq_le.trans_eq hx_sq

/-- **Corollary 7 (`cor:ver-budget`, `eq:ver-budget`)**: Any $(K, B)$-budget policy achieving
information gain $\mathrm{H}(\Theta) - D(K, B) \ge \Delta \in (0, \mathrm{H}(\Theta))$ must have
verification budget
$B \ge \frac{1}{4p^2} \bigl(\sqrt{\frac{\ln 2}{2} J K + \frac{4 p \Delta}{I_{\mathrm{ver}}}}
- \sqrt{\frac{\ln 2}{2} J K}\bigr)^2$. -/
theorem ver_budget_lower_bound {Ω 𝓣 𝓩 𝓥 𝓦 : Type*} [MeasurableSpace Ω] [Fintype 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [MeasurableSpace 𝓦] {K B : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {Wpriv : Ω → 𝓦}
    {S : Ω → Fin K → Bool} {p J Iver Δ : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hpol : IsBudgetPolicy B P Θ T Z V Wpriv S)
    (hΔ_mem : Δ ∈ Set.Ioo 0 (entropyBits Θ P))
    (hgain : Δ ≤ entropyBits Θ P - policyBayesRisk P Θ T Z V S) :
    (1 / (4 * p ^ 2)) *
        (√((Real.log 2 / 2) * J * (K : ℝ) + 4 * p * Δ / Iver) -
          √((Real.log 2 / 2) * J * (K : ℝ))) ^ 2 ≤ (B : ℝ) := by
  by_cases hK0 : K = 0
  · subst hK0
    exfalso
    have heq_const : (fun ω : Ω ↦ (fun i : Fin 0 ↦ Z i ω,
        policyTranscript (S ω) (T · ω) (V · ω))) = fun _ ↦ (Fin.elim0, Fin.elim0) := by
      ext ω : 1
      exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have hind : IndepFun Θ (fun ω : Ω ↦ (fun i : Fin 0 ↦ Z i ω,
        policyTranscript (S ω) (T · ω) (V · ω))) P := by
      rw [heq_const]; exact indepFun_const_right _ _
    have hm0 : Measurable (fun ω : Ω ↦ (fun i : Fin 0 ↦ Z i ω,
        policyTranscript (S ω) (T · ω) (V · ω))) := by
      rw [heq_const]; exact measurable_const
    have hrisk : policyBayesRisk P Θ T Z V S = entropyBits Θ P := by
      rw [policyBayesRisk_def]
      exact bayesLogLoss_eq_entropyBits_of_indepFun P hchan.measurable_theta hm0 hind
    linarith [hΔ_mem.1]
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    have hJ : 0 ≤ J := by
      rw [← hchan.screen_quality ⟨0, hK⟩, screeningQuality_def]; exact mutualInfoBits_nonneg _ _ _
    have hIver : 0 ≤ Iver := by
      rw [← hchan.verif_informative ⟨0, hK⟩, verifInfo_def]; exact mutualInfoBits_nonneg _ _ _
    exact ver_budget_alg_of_tradeoff hchan.hp.1 hJ hIver hΔ_mem.1
      (hgain.trans (ver_tradeoff hK hchan hpol))

/-- **Corollary 7 (infimum budget lower bound)**: minimum-risk version of `cor:ver-budget`. -/
theorem minBayesRisk_ver_budget_lower_bound {Ω 𝓣 𝓩 𝓥 : Type*} [MeasurableSpace Ω] [Fintype 𝓣]
    [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K B : ℕ} (hK : 0 < K) {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {T : Fin K → Ω → Bool} {Z : Fin K → Ω → 𝓩} {V : Fin K → Ω → 𝓥} {p J Iver Δ : ℝ}
    (hchan : IsHaystackChannel P Θ T Z V p J Iver)
    (hΔ_mem : Δ ∈ Set.Ioo 0 (entropyBits Θ P))
    (hgain : Δ ≤ entropyBits Θ P - minBayesRisk B P Θ T Z hchan.measurable_screen V) :
    (1 / (4 * p ^ 2)) *
        (√((Real.log 2 / 2) * J * (K : ℝ) + 4 * p * Δ / Iver) -
          √((Real.log 2 / 2) * J * (K : ℝ))) ^ 2 ≤ (B : ℝ) := by
  have hJ : 0 ≤ J := by
    rw [← hchan.screen_quality ⟨0, hK⟩, screeningQuality_def]; exact mutualInfoBits_nonneg _ _ _
  have hIver : 0 ≤ Iver := by
    rw [← hchan.verif_informative ⟨0, hK⟩, verifInfo_def]; exact mutualInfoBits_nonneg _ _ _
  exact ver_budget_alg_of_tradeoff hchan.hp.1 hJ hIver hΔ_mem.1
    (hgain.trans (minBayesRisk_ver_tradeoff hK hchan))

end VerificationBudget

end Papers.arxiv_2602_09127
