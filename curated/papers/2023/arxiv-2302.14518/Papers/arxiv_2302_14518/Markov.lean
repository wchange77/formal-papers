module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14518.Defs

/-!
# Markov Property of Noisy Iterative Algorithms

This module derives the conditional independence and regular conditional distribution Markov
property (Eq. (15), `main.tex:206-215`) for `NoisyIterativeAlgorithm` from causal
noise independence (`noise_indep`) and parameter-agnostic batch sampling (`Assumption1Sampling`):

* `NoisyIterativeAlgorithm.indepFun_noise_prefixBatches` and
  `NoisyIterativeAlgorithm.indepFun_noise_fullHistory`: inductive extension of noise
  independence $\xi_t \perp (W^t, Z^{t+1}, S)$ across future mini-batches $Z_{t+1}, \ldots, Z_{T-1}$
  using Assumption 1 ($Z_{k+1} \perp W^k \mid (Z^k, S)$).
* `NoisyIterativeAlgorithm.condDistrib_full_ae_eq` and
  `NoisyIterativeAlgorithm.markov_condDistrib_ae_eq`: almost-sure equality of the regular
  conditional distributions
  $P(W_{t+1} \mid W^t, Z^T, S) = \mathrm{stepKernel}_t(W_t, Z_t) = P(W_{t+1} \mid W_t, Z_t)$.
* `NoisyIterativeAlgorithm.markov_condIndepFun`: conditional independence
  $W_{t+1} \perp (W^t, Z^T, S) \mid (W_t, Z_t)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_14518

/-! ### 1. Measure-Theoretic Conditioning and Independence Helpers -/

private lemma isProbabilityMeasure_map_of_measurable {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] {f : A → B}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by simp [Measure.map_apply hf .univ]⟩

private lemma condDistrib_prod_self_ae_eq {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → β} (hY : Measurable Y) {U : Ω → γ} (hU : Measurable U) :
    condDistrib (fun ω => (Y ω, U ω)) U P =ᵐ[P.map U]
      (condDistrib Y U P) ×ₖ ProbabilityTheory.Kernel.id := by
  let κ_Y : ProbabilityTheory.Kernel γ β := condDistrib Y U P
  let κ_YU : ProbabilityTheory.Kernel γ (β × γ) := κ_Y ×ₖ ProbabilityTheory.Kernel.id
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hU (hY.prodMk hU) ?_
  have h_rect : ∀ (A : Set γ) (B : Set β) (C : Set γ),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      P.map (fun ω => (U ω, (Y ω, U ω))) (A ×ˢ (B ×ˢ C)) =
        ((P.map U) ⊗ₘ κ_YU) (A ×ˢ (B ×ˢ C)) := by
    intro A B C hA hB hC
    have hpre : (fun ω => (U ω, (Y ω, U ω))) ⁻¹' (A ×ˢ (B ×ˢ C)) =
        (fun ω => (U ω, Y ω)) ⁻¹' ((A ∩ C) ×ˢ B) := by
      ext ω
      simp [and_left_comm, and_comm]
    rw [Measure.map_apply (hU.prodMk (hY.prodMk hU)) (hA.prod (hB.prod hC)), hpre,
      ← Measure.map_apply (hU.prodMk hY) ((hA.inter hC).prod hB),
      ← compProd_map_condDistrib hU.aemeasurable hY.aemeasurable,
      Measure.compProd_apply_prod (hA.inter hC) hB,
      Measure.compProd_apply_prod hA (hB.prod hC)]
    have h_inter : ∀ u : γ,
        (A ∩ C).indicator (fun u => κ_Y u B) u =
          A.indicator (fun u => κ_YU u (B ×ˢ C)) u := by
      intro u
      by_cases huA : u ∈ A
      · by_cases huC : u ∈ C
        · rw [Set.indicator_of_mem (Set.mem_inter huA huC), Set.indicator_of_mem huA,
            ProbabilityTheory.Kernel.prod_apply_prod, ProbabilityTheory.Kernel.id_apply,
            Measure.dirac_apply' _ hC, Set.indicator_of_mem huC, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem (by simp [huA, huC]), Set.indicator_of_mem huA,
            ProbabilityTheory.Kernel.prod_apply_prod, ProbabilityTheory.Kernel.id_apply,
            Measure.dirac_apply' _ hC, Set.indicator_of_notMem huC, mul_zero]
      · rw [Set.indicator_of_notMem (by simp [huA]), Set.indicator_of_notMem huA]
    rw [← lintegral_indicator (hA.inter hC), ← lintegral_indicator hA]
    exact lintegral_congr fun u => h_inter u
  exact Measure.ext_prod₃_iff.mpr fun {A B C} hA hB hC => h_rect A B C hA hB hC

private lemma condIndepFun_prod_right_self {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y)
    {U : Ω → γ} (hU : Measurable U)
    (hXY : CondIndepFun (MeasurableSpace.comap U inferInstance) hU.comap_le X Y P) :
    CondIndepFun (MeasurableSpace.comap U inferInstance) hU.comap_le X (fun ω => (Y ω, U ω)) P := by
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX (hY.prodMk hU) hU]
  have hXY_eq :=
    (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hU).mp hXY
  refine Measure.ext_prod₃_iff.mpr fun {E_U E_X E_YU} hEU hEX hEYU => ?_
  let θ : γ × (α × β) → γ × (α × (β × γ)) := fun p => (p.1, (p.2.1, (p.2.2, p.1)))
  have hθ : Measurable θ :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have h_lhs : P.map (fun ω => (U ω, (X ω, (Y ω, U ω)))) (E_U ×ˢ (E_X ×ˢ E_YU)) =
      (P.map (fun ω => (U ω, (X ω, Y ω)))) (θ ⁻¹' (E_U ×ˢ (E_X ×ˢ E_YU))) := by
    have hcomp_eq : (fun ω => (U ω, (X ω, (Y ω, U ω)))) =
        θ ∘ (fun ω => (U ω, (X ω, Y ω))) := rfl
    rw [hcomp_eq, ← Measure.map_map hθ (hU.prodMk (hX.prodMk hY)),
      Measure.map_apply hθ (hEU.prod (hEX.prod hEYU))]
  rw [h_lhs, hXY_eq]
  have h_cd_ae := condDistrib_prod_self_ae_eq (P := P) hY hU
  rw [Measure.bind_apply (hθ (hEU.prod (hEX.prod hEYU))) (by fun_prop),
    Measure.bind_apply (hEU.prod (hEX.prod hEYU)) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [h_cd_ae] with u hu
  conv_rhs =>
    rw [ProbabilityTheory.Kernel.prod_apply_prod, ProbabilityTheory.Kernel.prod_apply_prod, hu,
      ProbabilityTheory.Kernel.prod_apply]
  rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.prod_apply]
  by_cases hu_mem : u ∈ E_U
  · rw [ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hEU,
      Set.indicator_of_mem hu_mem, Pi.one_apply, one_mul]
    rw [Measure.prod_apply hEYU]
    let sec_u : Set β := (fun b : β => (b, u)) ⁻¹' E_YU
    have hsec_u : MeasurableSet sec_u := (measurable_id.prodMk measurable_const) hEYU
    have h_sec : ∀ b : β,
        Measure.dirac u (Prod.mk b ⁻¹' E_YU) = sec_u.indicator (fun _ => (1 : ℝ≥0∞)) b := by
      intro b
      by_cases hbu : (b, u) ∈ E_YU
      · have h1 : u ∈ Prod.mk b ⁻¹' E_YU := hbu
        have h2 : b ∈ sec_u := hbu
        simp [Measure.dirac_apply' _ (measurable_prodMk_left hEYU), h1, h2]
      · have h1 : u ∉ Prod.mk b ⁻¹' E_YU := hbu
        have h2 : b ∉ sec_u := hbu
        simp [Measure.dirac_apply' _ (measurable_prodMk_left hEYU), h1, h2]
    simp_rw [h_sec]
    rw [lintegral_indicator hsec_u]
    simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
    have hpre_all : Prod.mk u ⁻¹' (θ ⁻¹' (E_U ×ˢ (E_X ×ˢ E_YU))) = E_X ×ˢ sec_u := by
      ext ⟨x, b⟩; simp [θ, hu_mem, sec_u]
    have h_meas_sec : Measurable (fun x : γ =>
        (((condDistrib X U P) u).prod ((condDistrib Y U P) u))
          (Prod.mk x ⁻¹' (θ ⁻¹' (E_U ×ˢ (E_X ×ˢ E_YU))))) := by
      convert Measurable.lintegral_prod_right'
        (ν := ((condDistrib X U P) u).prod ((condDistrib Y U P) u))
        (measurable_one.indicator (hθ (hEU.prod (hEX.prod hEYU)))) using 1
      ext x
      exact (lintegral_indicator_one (measurable_prodMk_left (hθ (hEU.prod (hEX.prod hEYU))))).symm
    rw [Measure.prod_apply (hθ (hEU.prod (hEX.prod hEYU))), lintegral_dirac' _ h_meas_sec,
      hpre_all, Measure.prod_prod]
  · rw [ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hEU,
      Set.indicator_of_notMem hu_mem, zero_mul]
    have hempty : Prod.mk u ⁻¹' (θ ⁻¹' (E_U ×ˢ (E_X ×ˢ E_YU))) = ∅ := by
      ext ⟨x, b⟩; simp [θ, hu_mem]
    rw [Measure.prod_apply (hθ (hEU.prod (hEX.prod hEYU)))]
    simp [hempty]

private lemma condDistrib_prod_indep_ae_eq {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {W : Ω → β} (hW : Measurable W) {U : Ω → γ} (hU : Measurable U)
    (h1 : IndepFun X (fun ω => (W ω, U ω)) P) :
    condDistrib (fun ω => (W ω, X ω)) U P =ᵐ[P.map U]
      (condDistrib W U P) ×ₖ ProbabilityTheory.Kernel.const γ (P.map X) := by
  let κ_W : ProbabilityTheory.Kernel γ β := condDistrib W U P
  let κ_prod : ProbabilityTheory.Kernel γ (β × α) :=
    κ_W ×ₖ ProbabilityTheory.Kernel.const γ (P.map X)
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_measurable P hX
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hU (hW.prodMk hX) ?_
  refine Measure.ext_prod₃_iff.mpr fun {E_U E_W E_X} hEU hEW hEX => ?_
  have hpre : (fun ω => (U ω, (W ω, X ω))) ⁻¹' (E_U ×ˢ (E_W ×ˢ E_X)) =
      (X ⁻¹' E_X) ∩ ((fun ω => (W ω, U ω)) ⁻¹' (E_W ×ˢ E_U)) := by
    ext ω
    simp only [Set.mem_prod, Set.mem_preimage, Set.mem_inter_iff]
    tauto
  rw [Measure.map_apply (hU.prodMk (hW.prodMk hX)) (hEU.prod (hEW.prod hEX)), hpre,
    h1.measure_inter_preimage_eq_mul E_X (E_W ×ˢ E_U) hEX (hEW.prod hEU),
    ← Measure.map_apply hX hEX,
    ← Measure.map_apply (hW.prodMk hU) (hEW.prod hEU)]
  have h_swap : P.map (fun ω => (W ω, U ω)) (E_W ×ˢ E_U) =
      P.map (fun ω => (U ω, W ω)) (E_U ×ˢ E_W) := by
    have hpre2 : (fun ω => (W ω, U ω)) ⁻¹' (E_W ×ˢ E_U) =
        (fun ω => (U ω, W ω)) ⁻¹' (E_U ×ˢ E_W) := by ext ω; simp [and_comm]
    rw [Measure.map_apply (hW.prodMk hU) (hEW.prod hEU), hpre2,
      ← Measure.map_apply (hU.prodMk hW) (hEU.prod hEW)]
  rw [h_swap, ← compProd_map_condDistrib hU.aemeasurable hW.aemeasurable,
    Measure.compProd_apply_prod hEU hEW, Measure.compProd_apply_prod hEU (hEW.prod hEX),
    mul_comm, ← lintegral_mul_const _ (ProbabilityTheory.Kernel.measurable_coe κ_W hEW)]
  refine setLIntegral_congr_fun hEU fun u _ => ?_
  dsimp [κ_W]
  simp [ProbabilityTheory.Kernel.prod_apply_prod]

private lemma indepFun_of_indepFun_of_condIndepFun {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) {W : Ω → β} (hW : Measurable W)
    {U : Ω → γ} (hU : Measurable U) {Z : Ω → δ} (hZ : Measurable Z)
    (h1 : IndepFun X (fun ω => (W ω, U ω)) P)
    (h2 : CondIndepFun (MeasurableSpace.comap U inferInstance) hU.comap_le Z
      (fun ω => (W ω, X ω)) P) :
    IndepFun X (fun ω => ((W ω, U ω), Z ω)) P := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_measurable P hX
  have : IsProbabilityMeasure (P.map U) := isProbabilityMeasure_map_of_measurable P hU
  let κ_Z : ProbabilityTheory.Kernel γ δ := condDistrib Z U P
  let κ_W : ProbabilityTheory.Kernel γ β := condDistrib W U P
  have h2_eq :=
    (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hZ (hW.prodMk hX) hU).mp h2
  have h_wx_ae := condDistrib_prod_indep_ae_eq hX hW hU h1
  have h_rect : ∀ (E_X : Set α) (E_W : Set β) (E_U : Set γ) (E_Z : Set δ),
      MeasurableSet E_X → MeasurableSet E_W → MeasurableSet E_U → MeasurableSet E_Z →
      P.map (fun ω => (X ω, ((W ω, U ω), Z ω))) (E_X ×ˢ ((E_W ×ˢ E_U) ×ˢ E_Z)) =
        (P.map X E_X) *
          ∫⁻ u in E_U, κ_Z u E_Z * κ_W u E_W ∂(P.map U) := by
    intro E_X E_W E_U E_Z hEX hEW hEU hEZ
    have hpre : (fun ω => (X ω, ((W ω, U ω), Z ω))) ⁻¹' (E_X ×ˢ ((E_W ×ˢ E_U) ×ˢ E_Z)) =
        (fun ω => (U ω, (Z ω, (W ω, X ω)))) ⁻¹' (E_U ×ˢ (E_Z ×ˢ (E_W ×ˢ E_X))) := by
      ext ω
      simp only [Set.mem_prod, Set.mem_preimage]
      tauto
    rw [Measure.map_apply (hX.prodMk ((hW.prodMk hU).prodMk hZ))
          (hEX.prod ((hEW.prod hEU).prod hEZ)), hpre,
      ← Measure.map_apply (hU.prodMk (hZ.prodMk (hW.prodMk hX)))
          (hEU.prod (hEZ.prod (hEW.prod hEX))),
      h2_eq, Measure.bind_apply (hEU.prod (hEZ.prod (hEW.prod hEX))) (by fun_prop),
      ← lintegral_indicator hEU]
    have h_cm :
        (P.map X E_X) * ∫⁻ u, E_U.indicator (fun u => κ_Z u E_Z * κ_W u E_W) u ∂(P.map U) =
          ∫⁻ u, E_U.indicator (fun u => P.map X E_X * (κ_Z u E_Z * κ_W u E_W)) u ∂(P.map U) := by
      have hm_ind : Measurable (E_U.indicator (fun u => κ_Z u E_Z * κ_W u E_W)) :=
        ((ProbabilityTheory.Kernel.measurable_coe κ_Z hEZ).mul
          (ProbabilityTheory.Kernel.measurable_coe κ_W hEW)).indicator hEU
      rw [← lintegral_const_mul _ hm_ind]
      refine lintegral_congr fun u => ?_
      by_cases huU : u ∈ E_U <;> simp [huU]
    rw [h_cm]
    refine lintegral_congr_ae ?_
    filter_upwards [h_wx_ae] with u hu
    rw [ProbabilityTheory.Kernel.prod_apply_prod, ProbabilityTheory.Kernel.prod_apply_prod,
      ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hEU, hu,
      ProbabilityTheory.Kernel.prod_apply_prod, ProbabilityTheory.Kernel.const_apply]
    by_cases huU : u ∈ E_U
    · simp only [Set.indicator_of_mem huU]
      dsimp [κ_Z, κ_W]
      ring
    · simp [huU]
  have h_marg : ∀ (E_W : Set β) (E_U : Set γ) (E_Z : Set δ),
      MeasurableSet E_W → MeasurableSet E_U → MeasurableSet E_Z →
      P.map (fun ω => ((W ω, U ω), Z ω)) ((E_W ×ˢ E_U) ×ˢ E_Z) =
        ∫⁻ u in E_U, κ_Z u E_Z * κ_W u E_W ∂(P.map U) := by
    intro E_W E_U E_Z hEW hEU hEZ
    have h_univ := h_rect Set.univ E_W E_U E_Z MeasurableSet.univ hEW hEU hEZ
    have hpre_u : (fun ω => (X ω, ((W ω, U ω), Z ω))) ⁻¹' (Set.univ ×ˢ ((E_W ×ˢ E_U) ×ˢ E_Z)) =
        (fun ω => ((W ω, U ω), Z ω)) ⁻¹' ((E_W ×ˢ E_U) ×ˢ E_Z) := by
      ext ω; simp
    rw [Measure.map_apply (hX.prodMk ((hW.prodMk hU).prodMk hZ))
          (MeasurableSet.univ.prod ((hEW.prod hEU).prod hEZ)), hpre_u,
      ← Measure.map_apply ((hW.prodMk hU).prodMk hZ) ((hEW.prod hEU).prod hEZ),
      measure_univ, one_mul] at h_univ
    exact h_univ
  refine indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
    (((hW.prodMk hU).prodMk hZ).aemeasurable) |>.mpr ?_
  have : IsProbabilityMeasure (P.map (fun ω => (X ω, ((W ω, U ω), Z ω)))) :=
    isProbabilityMeasure_map_of_measurable P (hX.prodMk ((hW.prodMk hU).prodMk hZ))
  have : IsProbabilityMeasure (P.map (fun ω => ((W ω, U ω), Z ω))) :=
    isProbabilityMeasure_map_of_measurable P ((hW.prodMk hU).prodMk hZ)
  refine Measure.ext_prod fun {E_X E_WUZ} hEX hEWUZ => ?_
  rw [Measure.prod_prod]
  let ν_lhs : Measure ((β × γ) × δ) :=
    ((P.map (fun ω => (X ω, ((W ω, U ω), Z ω)))).restrict (E_X ×ˢ Set.univ)).map Prod.snd
  let ν_rhs : Measure ((β × γ) × δ) :=
    (P.map X E_X) • P.map (fun ω => ((W ω, U ω), Z ω))
  have h_lhs_eval : ∀ S : Set ((β × γ) × δ), MeasurableSet S →
      ν_lhs S = P.map (fun ω => (X ω, ((W ω, U ω), Z ω))) (E_X ×ˢ S) := by
    intro S hS
    have hpre : Prod.snd ⁻¹' S ∩ (E_X ×ˢ Set.univ) = E_X ×ˢ S := by
      ext ⟨x, y⟩; simp [and_comm]
    rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS), hpre]
  have h_rhs_eval : ∀ S : Set ((β × γ) × δ),
      ν_rhs S = (P.map X E_X) * P.map (fun ω => ((W ω, U ω), Z ω)) S := by
    intro S
    simp [ν_rhs, _root_.smul_apply, smul_eq_mul]
  rw [← h_lhs_eval E_WUZ hEWUZ, ← h_rhs_eval E_WUZ]
  have h_fin_lhs : IsFiniteMeasure ν_lhs := by
    refine ⟨?_⟩
    rw [h_lhs_eval Set.univ MeasurableSet.univ]
    exact measure_lt_top _ _
  have h_fin_rhs : IsFiniteMeasure ν_rhs := by
    refine ⟨?_⟩
    rw [h_rhs_eval Set.univ]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  have h_nu_eq : ν_lhs = ν_rhs := by
    refine Measure.ext_prod fun {E_WU E_Z} hEWU hEZ => ?_
    let η_lhs : Measure (β × γ) := (ν_lhs.restrict (Set.univ ×ˢ E_Z)).map Prod.fst
    let η_rhs : Measure (β × γ) := (ν_rhs.restrict (Set.univ ×ˢ E_Z)).map Prod.fst
    have h_eta_lhs : ∀ T : Set (β × γ), MeasurableSet T →
        η_lhs T = ν_lhs (T ×ˢ E_Z) := by
      intro T hT
      have hpre : Prod.fst ⁻¹' T ∩ (Set.univ ×ˢ E_Z) = T ×ˢ E_Z := by
        ext ⟨a, b⟩; simp
      rw [Measure.map_apply measurable_fst hT, Measure.restrict_apply (measurable_fst hT), hpre]
    have h_eta_rhs : ∀ T : Set (β × γ), MeasurableSet T →
        η_rhs T = ν_rhs (T ×ˢ E_Z) := by
      intro T hT
      have hpre : Prod.fst ⁻¹' T ∩ (Set.univ ×ˢ E_Z) = T ×ˢ E_Z := by
        ext ⟨a, b⟩; simp
      rw [Measure.map_apply measurable_fst hT, Measure.restrict_apply (measurable_fst hT), hpre]
    have h_fin_el : IsFiniteMeasure η_lhs := ⟨by rw [h_eta_lhs _ .univ]; exact measure_lt_top _ _⟩
    have h_fin_er : IsFiniteMeasure η_rhs := ⟨by rw [h_eta_rhs _ .univ]; exact measure_lt_top _ _⟩
    have h_eta_eq : η_lhs = η_rhs := by
      refine Measure.ext_prod fun {E_W E_U} hEW hEU => ?_
      rw [h_eta_lhs _ (hEW.prod hEU), h_eta_rhs _ (hEW.prod hEU),
        h_lhs_eval _ ((hEW.prod hEU).prod hEZ), h_rhs_eval _,
        h_rect E_X E_W E_U E_Z hEX hEW hEU hEZ, h_marg E_W E_U E_Z hEW hEU hEZ]
    rw [← h_eta_lhs E_WU hEWU, ← h_eta_rhs E_WU hEWU, h_eta_eq]
  rw [h_nu_eq]

/-! ### 2. Markov Property of `NoisyIterativeAlgorithm` -/

namespace NoisyIterativeAlgorithm

variable {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]

/-- Inductive extension of `alg.noise_indep` from $(W^t, Z^{t+1}, S)$ to $(W^t, Z^m, S)$ for all
$t + 1 \le m \le T$ via Assumption 1 (`alg.assumption1`). -/
theorem indepFun_noise_prefixBatches (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (m : ℕ) (ht_le : t.1 + 1 ≤ m) (hm_bound : m ≤ T) :
    IndepFun (alg.ξ t)
      (fun ω => (prefixIterates alg.W t.castSucc ω,
        prefixBatches alg.Z ⟨m, Nat.lt_succ_of_le hm_bound⟩ ω, alg.S ω)) P := by
  induction m, ht_le using Nat.le_induction with
  | base =>
    exact alg.noise_indep t
  | succ m ht_le ih =>
    have hm_le : m ≤ T := Nat.le_of_succ_le hm_bound
    have hm_lt : m < T := Nat.lt_of_succ_le hm_bound
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : k + 1 < T := hm_lt
    let U : Ω → (Fin (k + 1) → ℬ) × (Fin n → 𝒵) :=
      fun ω => (prefixBatches alg.Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩ ω, alg.S ω)
    have hU : Measurable U :=
      (measurable_prefixBatches alg.measurable_Z ⟨k + 1, Nat.lt_succ_of_lt hk⟩).prodMk
        alg.measurable_S
    let W_t : Ω → (Fin (t.1 + 1) → (Fin d → ℝ)) := prefixIterates alg.W t.castSucc
    have hW_t : Measurable W_t := measurable_prefixIterates alg.measurable_W t.castSucc
    let W_k1 : Ω → (Fin (k + 2) → (Fin d → ℝ)) :=
      prefixIterates alg.W ⟨k + 1, Nat.lt_succ_of_lt hk⟩
    have hW_k1 : Measurable W_k1 :=
      measurable_prefixIterates alg.measurable_W ⟨k + 1, Nat.lt_succ_of_lt hk⟩
    have h_ih : IndepFun (alg.ξ t) (fun ω => (W_t ω, U ω)) P := ih hm_le
    have h_a1 :
        CondIndepFun (MeasurableSpace.comap U inferInstance) hU.comap_le
          (alg.Z ⟨k + 1, hk⟩) W_k1 P :=
      alg.assumption1 k hk hU.comap_le
    have h_a1_U :
        CondIndepFun (MeasurableSpace.comap U inferInstance) hU.comap_le
          (alg.Z ⟨k + 1, hk⟩) (fun ω => (W_k1 ω, U ω)) P :=
      condIndepFun_prod_right_self (alg.measurable_Z ⟨k + 1, hk⟩) hW_k1 hU h_a1
    let extract :
        (Fin (k + 2) → (Fin d → ℝ)) × ((Fin (k + 1) → ℬ) × (Fin n → 𝒵)) →
          (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin d → ℝ) :=
      fun q =>
        ((fun i : Fin (t.1 + 1) => q.1 ⟨i.1, by omega⟩),
          q.1 ⟨t.1 + 1, by omega⟩ -
            (alg.g (q.1 ⟨t.1, by omega⟩) -
              alg.η t • alg.F (q.1 ⟨t.1, by omega⟩) (q.2.1 ⟨t.1, by omega⟩)))
    have hextract : Measurable extract := by
      refine (Measurable.of_eval fun i : Fin (t.1 + 1) =>
        (measurable_pi_apply _).comp measurable_fst).prodMk ?_
      have h1 : Measurable (fun q : (Fin (k + 2) → (Fin d → ℝ)) ×
          ((Fin (k + 1) → ℬ) × (Fin n → 𝒵)) => q.1 ⟨t.1 + 1, by omega⟩) :=
        (measurable_pi_apply _).comp measurable_fst
      have h2 : Measurable (fun q : (Fin (k + 2) → (Fin d → ℝ)) ×
          ((Fin (k + 1) → ℬ) × (Fin n → 𝒵)) => alg.g (q.1 ⟨t.1, by omega⟩)) :=
        alg.measurable_g.comp ((measurable_pi_apply _).comp measurable_fst)
      have h3 : Measurable (fun q : (Fin (k + 2) → (Fin d → ℝ)) ×
          ((Fin (k + 1) → ℬ) × (Fin n → 𝒵)) =>
          alg.η t • alg.F (q.1 ⟨t.1, by omega⟩) (q.2.1 ⟨t.1, by omega⟩)) := by
        change Measurable fun q : (Fin (k + 2) → (Fin d → ℝ)) ×
            ((Fin (k + 1) → ℬ) × (Fin n → 𝒵)) =>
          alg.η t • Function.uncurry alg.F (q.1 ⟨t.1, by omega⟩, q.2.1 ⟨t.1, by omega⟩)
        exact (alg.measurable_F.comp
          (((measurable_pi_apply _).comp measurable_fst).prodMk
            ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)))).const_smul
          (alg.η t)
      exact h1.sub (h2.sub h3)
    have h_extract_eq : (fun ω => extract (W_k1 ω, U ω)) = fun ω => (W_t ω, alg.ξ t ω) := by
      ext ω : 1
      refine Prod.ext rfl ?_
      dsimp [extract, W_k1, U]
      have h_upd := alg.update_eq t ω
      have h_wsucc : alg.W t.succ ω = alg.W ⟨t.1 + 1, by omega⟩ ω := rfl
      have h_wcast : alg.W t.castSucc ω = alg.W ⟨t.1, by omega⟩ ω := rfl
      have h_zt : alg.Z t ω = alg.Z ⟨t.1, by omega⟩ ω := rfl
      rw [← h_wsucc, ← h_wcast, ← h_zt, h_upd]
      abel
    have h_cond_pair :
        CondIndepFun (MeasurableSpace.comap U inferInstance) hU.comap_le
          (alg.Z ⟨k + 1, hk⟩) (fun ω => (W_t ω, alg.ξ t ω)) P := by
      rw [← h_extract_eq]
      exact h_a1_U.comp measurable_id hextract
    have h_joint :=
      indepFun_of_indepFun_of_condIndepFun (alg.measurable_ξ t) hW_t hU
        (alg.measurable_Z ⟨k + 1, hk⟩) h_ih h_cond_pair
    let snoc_proj :
        ((Fin (t.1 + 1) → (Fin d → ℝ)) × ((Fin (k + 1) → ℬ) × (Fin n → 𝒵))) × ℬ →
          (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin (k + 2) → ℬ) × (Fin n → 𝒵) :=
      fun p => (p.1.1, Fin.snoc (α := fun _ : Fin (k + 2) => ℬ) p.1.2.1 p.2, p.1.2.2)
    have hsnoc_proj : Measurable snoc_proj := by
      have h_snoc_z : Measurable (fun p :
          ((Fin (t.1 + 1) → (Fin d → ℝ)) × ((Fin (k + 1) → ℬ) × (Fin n → 𝒵))) × ℬ =>
          Fin.snoc (α := fun _ : Fin (k + 2) => ℬ) p.1.2.1 p.2) := by
        refine Measurable.of_eval fun j => ?_
        refine Fin.lastCases ?_ ?_ j
        · simpa using measurable_snd
        · intro i
          have hc : (fun p :
              ((Fin (t.1 + 1) → (Fin d → ℝ)) × ((Fin (k + 1) → ℬ) × (Fin n → 𝒵))) × ℬ =>
              Fin.snoc (α := fun _ : Fin (k + 2) => ℬ) p.1.2.1 p.2 i.castSucc) =
              fun p => p.1.2.1 i := by
            ext p; simp [Fin.snoc_castSucc]
          rw [hc]
          exact (measurable_pi_apply i).comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst))
      exact (measurable_fst.comp measurable_fst).prodMk
        (h_snoc_z.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    have h_snoc_eq : (fun ω => snoc_proj ((W_t ω, U ω), alg.Z ⟨k + 1, hk⟩ ω)) =
        fun ω => (W_t ω, prefixBatches alg.Z ⟨k + 2, Nat.lt_succ_of_le hm_bound⟩ ω, alg.S ω) := by
      ext ω : 1
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext j : 1
      refine Fin.lastCases ?_ ?_ j
      · dsimp [snoc_proj]
        rw [Fin.snoc_last]
      · intro i
        dsimp [snoc_proj, U]
        rw [Fin.snoc_castSucc]
        rfl
    rw [← h_snoc_eq]
    exact h_joint.comp measurable_id hsnoc_proj

/-- Full history independence $\xi_t \perp (W^t, Z^T, S)$ derived from `noise_indep` and
`assumption1`. -/
theorem indepFun_noise_fullHistory (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    IndepFun (alg.ξ t)
      (fun ω => (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω)) P := by
  have hT := alg.indepFun_noise_prefixBatches t T t.2 le_rfl
  let projT : (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) →
      (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) :=
    fun p => (p.1, (fun s : Fin T => p.2.1 s), p.2.2)
  have hprojT : Measurable projT :=
    measurable_fst.prodMk
      ((Measurable.of_eval fun s : Fin T =>
        (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  exact hT.comp measurable_id hprojT

private def fullHistory (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) (ω : Ω) :
    (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) :=
  (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω)

private lemma measurable_fullHistory (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    Measurable (alg.fullHistory t) :=
  (measurable_prefixIterates alg.measurable_W t.castSucc).prodMk
    ((Measurable.of_eval alg.measurable_Z).prodMk alg.measurable_S)

/-- Full history regular conditional distribution $P(W_{t+1} \mid W^t, Z^T, S)$ equals the
one-step transition kernel pulled back along `(W^t, Z^T, S) ↦ (W_t, Z_t)`. -/
theorem condDistrib_full_ae_eq (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    condDistrib (alg.W t.succ)
      (fun ω => (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω)) P =ᵐ[
      P.map (fun ω =>
        (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω))]
      (alg.stepKernel t).comap (historyStepProj t) (measurable_historyStepProj t) := by
  let ψ : (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) → (Fin d → ℝ) :=
    fun h => alg.g (historyStepProj t h).1 - alg.η t • alg.F (historyStepProj t h).1
      (historyStepProj t h).2
  have hψ : Measurable ψ :=
    (alg.measurable_g.comp (measurable_fst.comp (measurable_historyStepProj t))).sub
      ((alg.measurable_F.comp (measurable_historyStepProj t)).const_smul (alg.η t))
  have hW_eq : alg.W t.succ = fun ω => ψ (alg.fullHistory t ω) + alg.ξ t ω := by
    ext ω : 1
    have hproj1 : (historyStepProj t (alg.fullHistory t ω)).1 = alg.W t.castSucc ω := by
      change prefixIterates alg.W t.castSucc ω ⟨t.1, Nat.lt_succ_self t.1⟩ = alg.W t.castSucc ω
      rw [prefixIterates_apply]
      rfl
    have hproj2 : (historyStepProj t (alg.fullHistory t ω)).2 = alg.Z t ω := rfl
    dsimp [ψ]
    rw [hproj1, hproj2]
    exact alg.update_eq t ω
  change condDistrib (alg.W t.succ) (alg.fullHistory t) P =ᵐ[P.map (alg.fullHistory t)] _
  rw [hW_eq]
  exact condDistrib_additive_noise (alg.measurable_fullHistory t) (alg.measurable_ξ t)
    (alg.indepFun_noise_fullHistory t) hψ
    (fun h => alg.stepMeasure_eq_map t (historyStepProj t h))

/-- **Markov property (Eq. (15), `main.tex:215`)** in terms of regular conditional
distributions: $P(W_{t+1} \mid W^t, Z^T, S) = P(W_{t+1} \mid W_t, Z_t)$ almost surely. -/
theorem markov_condDistrib_ae_eq (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T) :
    condDistrib (alg.W t.succ)
      (fun ω => (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω)) P =ᵐ[
      P.map (fun ω =>
        (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω))]
      (condDistrib (alg.W t.succ) (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) P).comap
        (historyStepProj t) (measurable_historyStepProj t) := by
  change condDistrib (alg.W t.succ) (alg.fullHistory t) P =ᵐ[P.map (alg.fullHistory t)] _
  have h_map : (P.map (alg.fullHistory t)).map (historyStepProj t) =
      P.map (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) := by
    rw [Measure.map_map (measurable_historyStepProj t) (alg.measurable_fullHistory t)]
    rfl
  have h_pull :
      ((condDistrib (alg.W t.succ) (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) P).comap
          (historyStepProj t) (measurable_historyStepProj t)) =ᵐ[P.map (alg.fullHistory t)]
        ((alg.stepKernel t).comap (historyStepProj t) (measurable_historyStepProj t)) := by
    have h_ae : ∀ᵐ wz ∂((P.map (alg.fullHistory t)).map (historyStepProj t)),
        condDistrib (alg.W t.succ) (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) P wz =
          alg.stepKernel t wz := by
      rw [h_map]
      exact alg.condDistrib_step_ae_eq t
    have h_comp := ae_of_ae_map (measurable_historyStepProj t).aemeasurable h_ae
    filter_upwards [h_comp] with h hh
    simp only [ProbabilityTheory.Kernel.comap_apply, hh]
  exact (alg.condDistrib_full_ae_eq t).trans h_pull.symm

/-- **Markov property (Eq. (15), `main.tex:215`)** as conditional independence:
$W_{t+1} \perp (W^t, Z^T, S) \mid (W_t, Z_t)$. -/
theorem markov_condIndepFun (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P) (t : Fin T)
    (hm : MeasurableSpace.comap (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) inferInstance ≤
      ‹MeasurableSpace Ω›) :
    CondIndepFun
      (MeasurableSpace.comap (fun ω => (alg.W t.castSucc ω, alg.Z t ω)) inferInstance) hm
      (alg.W t.succ)
      (fun ω => (prefixIterates alg.W t.castSucc ω, (fun s : Fin T => alg.Z s ω), alg.S ω)) P := by
  let X : Ω → (Fin d → ℝ) × ℬ := fun ω => (alg.W t.castSucc ω, alg.Z t ω)
  have hX : Measurable X := (alg.measurable_W t.castSucc).prodMk (alg.measurable_Z t)
  let lift : (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) →
      ((Fin d → ℝ) × ℬ) × (Fin (t.1 + 1) → (Fin d → ℝ)) × (Fin T → ℬ) × (Fin n → 𝒵) :=
    fun h => (historyStepProj t h, h)
  have hlift : Measurable lift :=
    (measurable_historyStepProj t).prodMk measurable_id
  have h_eq : (fun ω => (X ω, alg.fullHistory t ω)) = lift ∘ alg.fullHistory t := rfl
  have h_ae_XH :
      condDistrib (alg.W t.succ) (fun ω => (X ω, alg.fullHistory t ω)) P =ᵐ[
        P.map (fun ω => (X ω, alg.fullHistory t ω))]
        (condDistrib (alg.W t.succ) X P).prodMkRight _ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (hX.prodMk (alg.measurable_fullHistory t)) (alg.measurable_W t.succ) ?_
    refine Measure.ext_prod fun {A B} hA hB => ?_
    have hpre : (fun ω => ((X ω, alg.fullHistory t ω), alg.W t.succ ω)) ⁻¹' (A ×ˢ B) =
        (fun ω => (alg.fullHistory t ω, alg.W t.succ ω)) ⁻¹' ((lift ⁻¹' A) ×ˢ B) := by
      ext ω; rfl
    rw [Measure.map_apply
        ((hX.prodMk (alg.measurable_fullHistory t)).prodMk (alg.measurable_W t.succ)) (hA.prod hB),
      hpre,
      ← Measure.map_apply ((alg.measurable_fullHistory t).prodMk (alg.measurable_W t.succ))
        ((hlift hA).prod hB),
      ← compProd_map_condDistrib (alg.measurable_fullHistory t).aemeasurable
        (alg.measurable_W t.succ).aemeasurable,
      Measure.compProd_apply_prod (hlift hA) hB, Measure.compProd_apply_prod hA hB,
      h_eq, ← Measure.map_map hlift (alg.measurable_fullHistory t),
      setLIntegral_map hA (ProbabilityTheory.Kernel.measurable_coe _ hB) hlift,
      ← lintegral_indicator (hlift hA), ← lintegral_indicator (hlift hA)]
    refine lintegral_congr_ae ?_
    filter_upwards [alg.markov_condDistrib_ae_eq t] with h hh
    by_cases hhA : h ∈ lift ⁻¹' A
    · simp only [Set.indicator_of_mem hhA, ProbabilityTheory.Kernel.prodMkRight_apply]
      have hh' : condDistrib (alg.W t.succ) (alg.fullHistory t) P h =
          (condDistrib (alg.W t.succ) X P).comap (historyStepProj t)
            (measurable_historyStepProj t) h := hh
      rw [hh', ProbabilityTheory.Kernel.comap_apply]
    · simp [hhA]
  exact ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    (alg.measurable_W t.succ) (alg.measurable_fullHistory t) hX).mpr h_ae_XH).symm

end NoisyIterativeAlgorithm

end Papers.arxiv_2302_14518
