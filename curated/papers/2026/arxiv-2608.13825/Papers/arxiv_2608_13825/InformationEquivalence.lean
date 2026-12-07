module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2608_13825.TrajectoryDisintegration

/-!
# Equivalence of the POMDP and the Information-State MDP

This module completes the formalization of the equivalence between the partially observable
stochastic control problem under finite partition-based observations and the completely observable
Markov decision process on the information space $\mathcal{I}$, proved under standard Lean axioms:

- Verification of exogenous noise independence (`exogenousNoiseIndependence_pomdpTrajMeasure`) and
  instantiation of `BasicModelAssumptions` (`pomdpBasicModelAssumptions`) on the canonical
  Ionescu–Tulcea POMDP sample-path space `PomdpSampleSpace` driven by any admissible Borel
  observation-history feedback policy.
- Equivalence of induced joint observation–belief–action trajectory laws
  $(Y_t, \pi_t, U_t)_{t \ge 0}$ in both policy directions
  (`pomdp_information_equivalence_law_obsToInfo`, `pomdp_information_equivalence_law_infoToObs`).
- Stage-wise, finite-horizon, and infinite-horizon $\alpha$-discounted expected cost equivalence
  (`integral_stageCost_pomdpTrajMeasure_eq_infoMdpTrajMeasure`,
  `pomdpFiniteHorizonCost_eq_infoMdpFiniteHorizonCost`,
  `pomdpDiscountedCost_eq_infoMdpDiscountedCost_of_summable_norm`,
  `pomdpDiscountedCost_eq_infoMdpDiscountedCost_bdd`,
  `pomdpDiscountedLIntegral_eq_infoMdpDiscountedLIntegral_nonneg`,
  `pomdpDiscountedCost_eq_infoMdpDiscountedCost_nonneg`).
- Equality of optimal finite-horizon and $\alpha$-discounted value functions across admissible
  policy classes (`optimalPomdpFiniteHorizonValue_eq_optimalInfoMdpFiniteHorizonValue`,
  `optimalPomdpDiscountedValue_eq_optimalInfoMdpDiscountedValue`) and the consolidated main
  equivalence theorem (`pomdp_information_equivalence`).

## Main declarations

* `Papers.arxiv_2608_13825.exogenousNoiseIndependence_pomdpTrajMeasure`,
  `Papers.arxiv_2608_13825.detObsPolicy`, `Papers.arxiv_2608_13825.pomdpClosedLoopTraj`,
  `Papers.arxiv_2608_13825.pomdpBasicModelAssumptions`: closed-loop dynamics and verification of
  `BasicModelAssumptions` on `PomdpSampleSpace`.
* `Papers.arxiv_2608_13825.constAdmissibleInfoPolicy`,
  `Papers.arxiv_2608_13825.instNonemptyAdmissibleInfoPolicyUniv`: canonical admissible baseline
  information-history policies.
* `Papers.arxiv_2608_13825.pomdpObsBeliefActionSeq`,
  `Papers.arxiv_2608_13825.infoMdpObsBeliefActionSeq`,
  `Papers.arxiv_2608_13825.pomdp_information_equivalence_law_obsToInfo`,
  `Papers.arxiv_2608_13825.pomdp_information_equivalence_law_infoToObs`: joint trajectory law
  equivalence of $(Y_t, \pi_t, U_t)_{t \ge 0}$.
* `Papers.arxiv_2608_13825.integral_stageCost_pomdpTrajMeasure_eq_infoMdpTrajMeasure`,
  `Papers.arxiv_2608_13825.pomdpFiniteHorizonCost`,
  `Papers.arxiv_2608_13825.infoMdpFiniteHorizonCost`,
  `Papers.arxiv_2608_13825.pomdpFiniteHorizonCost_eq_infoMdpFiniteHorizonCost`,
  `Papers.arxiv_2608_13825.pomdpDiscountedCost`,
  `Papers.arxiv_2608_13825.infoMdpDiscountedCost`,
  `Papers.arxiv_2608_13825.pomdpDiscountedCost_eq_infoMdpDiscountedCost_bdd`,
  `Papers.arxiv_2608_13825.pomdpDiscountedLIntegral_eq_infoMdpDiscountedLIntegral_nonneg`,
  `Papers.arxiv_2608_13825.pomdpDiscountedCost_eq_infoMdpDiscountedCost_nonneg`: stage, finite-
  horizon, and infinite-horizon discounted expected cost equivalence.
* `Papers.arxiv_2608_13825.optimalPomdpFiniteHorizonValue`,
  `Papers.arxiv_2608_13825.optimalInfoMdpFiniteHorizonValue`,
  `Papers.arxiv_2608_13825.optimalPomdpFiniteHorizonValue_eq_optimalInfoMdpFiniteHorizonValue`,
  `Papers.arxiv_2608_13825.optimalPomdpDiscountedValue`,
  `Papers.arxiv_2608_13825.optimalInfoMdpDiscountedValue`,
  `Papers.arxiv_2608_13825.optimalPomdpDiscountedValue_eq_optimalInfoMdpDiscountedValue`,
  `Papers.arxiv_2608_13825.pomdp_information_equivalence`: optimal value equality and Theorem 5
  POMDP–information-MDP equivalence.

## Source correspondence

* Section 5.6 (, Theorem 5
  , ,
  , Remarks 8–9 ,
  , `arXiv:2608.13825v1`).
* Appendix B (, `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Verification of `BasicModelAssumptions` on the canonical POMDP trajectory space -/

section PomdpBasicModel

variable {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E]
  [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)

private theorem isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

private def piIicZeroEquiv (α : Type*) [MeasurableSpace α] : (Π _ : Finset.Iic 0, α) ≃ᵐ α where
  toFun f := f ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  invFun a _ := a
  left_inv f := funext fun ⟨i, hi⟩ ↦ by cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id

private def pomdpNoiseSeq (ω : PomdpSampleSpace 𝒳 𝒰 E V) : 𝒳 × (ℕ → E) × (ℕ → V) :=
  ((ω 0).1, fun t ↦ pomdpEta t ω, fun t ↦ pomdpEps t ω)

private theorem measurable_pomdpNoiseSeq :
    Measurable (pomdpNoiseSeq (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V)) :=
  (measurable_fst.comp (measurable_pi_apply 0)).prodMk
    ((measurable_pi_iff.mpr measurable_pomdpEta).prodMk (measurable_pi_iff.mpr measurable_pomdpEps))

private def prefixNoise (n : ℕ) (w : Π _ : Finset.Iic n, 𝒳 × 𝒰 × E × V) :
    𝒳 × (Π _ : Finset.Iic n, E) × (Π _ : Finset.Iic n, V) :=
  ((w ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).1, fun i ↦ (w i).2.2.1, fun i ↦ (w i).2.2.2)

private theorem measurable_prefixNoise (n : ℕ) :
    Measurable (prefixNoise (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) n) :=
  (measurable_fst.comp
    (measurable_pi_apply (X := fun _ : Finset.Iic n ↦ 𝒳 × 𝒰 × E × V)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)).prodMk
    ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))))

private theorem map_prefixNoise_zero
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) :
    ((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map (Preorder.frestrictLe 0)).map
        (prefixNoise 0) =
      (μ₀ : Measure 𝒳).prod
        ((Measure.pi fun _ : Finset.Iic 0 ↦ ν_η).prod
          (Measure.pi fun _ : Finset.Iic 0 ↦ ν_ε)) := by
  let eE := piIicZeroEquiv E
  let eV := piIicZeroEquiv V
  let proj0 : 𝒳 × 𝒰 × E × V → 𝒳 × E × V := fun q ↦ (q.1, q.2.2)
  have hm_proj0 : Measurable proj0 := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hcomp0 : prefixNoise 0 ∘ Preorder.frestrictLe 0 =
      (Prod.map id (Prod.map eE.symm eV.symm) ∘ proj0) ∘
        (fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦ ω 0) := by
    funext ω
    refine Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_))
    · cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); rfl
    · cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); rfl
  rw [Measure.map_map (measurable_prefixNoise 0) (Preorder.measurable_frestrictLe 0), hcomp0,
    ← Measure.map_map ((measurable_id.prodMap (eE.symm.measurable.prodMap eV.symm.measurable)).comp
      hm_proj0) (measurable_pi_apply 0), map_eval_zero_pomdpTrajMeasure,
    ← Measure.map_map (measurable_id.prodMap (eE.symm.measurable.prodMap eV.symm.measurable))
      hm_proj0]
  have : IsProbabilityMeasure (pomdpInitMeasure Part ν_η ν_ε μ₀ π_o) := by
    rw [pomdpInitMeasure_def]; infer_instance
  have : IsProbabilityMeasure ((pomdpInitMeasure Part ν_η ν_ε μ₀ π_o).map proj0) :=
    isProbMap _ hm_proj0
  have hinit0 : (pomdpInitMeasure Part ν_η ν_ε μ₀ π_o).map proj0 =
      (μ₀ : Measure 𝒳).prod (ν_η.prod ν_ε) := by
    refine Measure.ext_prod fun {A} {BC} hA hBC ↦ ?_
    rw [Measure.map_apply hm_proj0 (hA.prod hBC), pomdpInitMeasure_def,
      Measure.compProd_apply (hm_proj0 (hA.prod hBC)), Measure.prod_prod]
    have hcongr : ∀ x₀ : 𝒳,
        (((π_o.kernel 0).comap
          (fun x ↦ (NonemptyObsClass.ofPoint Part x, fun s ↦ Fin.elim0 s))
          ((measurable_nonemptyObsClass_ofPoint Part).prodMk
            (measurable_pi_iff.mpr fun s ↦ Fin.elim0 s)) ×ₖ
          Kernel.const 𝒳 (ν_η.prod ν_ε)) x₀) (Prod.mk x₀ ⁻¹' (proj0 ⁻¹' (A ×ˢ BC))) =
        A.indicator (fun _ ↦ (ν_η.prod ν_ε) BC) x₀ := fun x₀ ↦ by
      by_cases hx : x₀ ∈ A
      · have hpre : Prod.mk x₀ ⁻¹' (proj0 ⁻¹' (A ×ˢ BC)) = Set.univ ×ˢ BC := by
          ext ⟨_, _⟩; simp [proj0, hx]
        rw [hpre, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul,
          Kernel.const_apply, indicator_of_mem hx]
      · have hpre : Prod.mk x₀ ⁻¹' (proj0 ⁻¹' (A ×ˢ BC)) = ∅ := by
          ext ⟨_, _⟩; simp [proj0, hx]
        simp [hx, hpre]
    simp_rw [hcongr]
    rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [hinit0, ← Measure.map_prod_map _ _ measurable_id
    (eE.symm.measurable.prodMap eV.symm.measurable), Measure.map_id,
    ← Measure.map_prod_map _ _ eE.symm.measurable eV.symm.measurable]
  refine congrArg₂ Measure.prod rfl (congrArg₂ Measure.prod ?_ ?_)
  · refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Fintype.prod_subsingleton _ ⟨0, Finset.mem_Iic.mpr le_rfl⟩,
      Measure.map_apply eE.symm.measurable (.univ_pi hs)]
    congr 1; ext e
    simp only [eE, piIicZeroEquiv, mem_preimage, mem_univ_pi]
    exact ⟨fun h ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩, fun h ⟨i, hi⟩ ↦ by
      cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); exact h⟩
  · refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Fintype.prod_subsingleton _ ⟨0, Finset.mem_Iic.mpr le_rfl⟩,
      Measure.map_apply eV.symm.measurable (.univ_pi hs)]
    congr 1; ext v
    simp only [eV, piIicZeroEquiv, mem_preimage, mem_univ_pi]
    exact ⟨fun h ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩, fun h ⟨i, hi⟩ ↦ by
      cases Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); exact h⟩

private theorem map_prodAssoc_right {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μα : Measure α) [IsProbabilityMeasure μα]
    (μβ : Measure β) [IsProbabilityMeasure μβ] (μγ : Measure γ) [IsProbabilityMeasure μγ] :
    ((μα.prod μβ).prod μγ).map (fun q : (α × β) × γ ↦ (q.1.1, (q.1.2, q.2))) =
      μα.prod (μβ.prod μγ) := by
  let f : (α × β) × γ → α × (β × γ) := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hf : Measurable f :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have : IsProbabilityMeasure (((μα.prod μβ).prod μγ).map f) := isProbMap _ hf
  refine Measure.ext_prod fun {A} {BC} hA hBC ↦ ?_
  rw [Measure.map_apply hf (hA.prod hBC), Measure.prod_prod,
    Measure.prod_apply (hf (hA.prod hBC)),
    lintegral_prod _ (measurable_measure_prodMk_left (hf (hA.prod hBC))).aemeasurable]
  have hcongr : ∀ a : α,
      (∫⁻ b : β, μγ (Prod.mk (a, b) ⁻¹' (f ⁻¹' (A ×ˢ BC))) ∂μβ) =
        A.indicator (fun _ ↦ (μβ.prod μγ) BC) a := fun a ↦ by
    by_cases ha : a ∈ A
    · rw [indicator_of_mem ha, Measure.prod_apply hBC]
      exact lintegral_congr fun b ↦ by congr 1; ext c; simp [f, ha]
    · have hemp : ∀ b : β, Prod.mk (a, b) ⁻¹' (f ⁻¹' (A ×ˢ BC)) = ∅ := fun b ↦ by
        ext c; simp [f, ha]
      simp [ha, hemp]
  simp_rw [hcongr]
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm]

private theorem map_prod_swap_pair {β γ β' γ' δ₁ δ₂ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace β'] [MeasurableSpace γ'] [MeasurableSpace δ₁]
    [MeasurableSpace δ₂] (μ₁ : Measure β) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure γ) [IsProbabilityMeasure μ₂] (ν₁ : Measure β') [IsProbabilityMeasure ν₁]
    (ν₂ : Measure γ') [IsProbabilityMeasure ν₂] {g₁ : β × β' → δ₁} (hg₁ : Measurable g₁)
    {g₂ : γ × γ' → δ₂} (hg₂ : Measurable g₂) :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun p : (β × γ) × (β' × γ') ↦ (g₁ (p.1.1, p.2.1), g₂ (p.1.2, p.2.2))) =
      ((μ₁.prod ν₁).map g₁).prod ((μ₂.prod ν₂).map g₂) := by
  let Gp : (β × γ) × (β' × γ') → δ₁ × δ₂ := fun p ↦ (g₁ (p.1.1, p.2.1), g₂ (p.1.2, p.2.2))
  have hGp : Measurable Gp :=
    (hg₁.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk
      (hg₂.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd)))
  have : IsProbabilityMeasure (((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map Gp) := isProbMap _ hGp
  have : IsProbabilityMeasure ((μ₁.prod ν₁).map g₁) := isProbMap _ hg₁
  have : IsProbabilityMeasure ((μ₂.prod ν₂).map g₂) := isProbMap _ hg₂
  refine Measure.ext_prod fun {S} {T} hS hT ↦ ?_
  rw [Measure.map_apply hGp (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hg₁ hS, Measure.map_apply hg₂ hT,
    Measure.prod_apply (hGp (hS.prod hT)),
    lintegral_prod _ (measurable_measure_prodMk_left (hGp (hS.prod hT))).aemeasurable]
  have hinner : ∀ b : β,
      (∫⁻ c : γ, (ν₁.prod ν₂) (Prod.mk (b, c) ⁻¹' (Gp ⁻¹' (S ×ˢ T))) ∂μ₂) =
        ν₁ (Prod.mk b ⁻¹' (g₁ ⁻¹' S)) * (μ₂.prod ν₂) (g₂ ⁻¹' T) := fun b ↦ by
    have hrect : ∀ c : γ, Prod.mk (b, c) ⁻¹' (Gp ⁻¹' (S ×ˢ T)) =
        (Prod.mk b ⁻¹' (g₁ ⁻¹' S)) ×ˢ (Prod.mk c ⁻¹' (g₂ ⁻¹' T)) := fun c ↦ by
      ext ⟨_, _⟩; simp [Gp]
    simp_rw [hrect, Measure.prod_prod]
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left (hg₂ hT)),
      ← Measure.prod_apply (hg₂ hT)]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left (hg₁ hS)),
    ← Measure.prod_apply (hg₁ hS)]

private theorem map_prefixNoise_pomdpTrajMeasure
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) (n : ℕ) :
    ((pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map (Preorder.frestrictLe n)).map
        (prefixNoise n) =
      (μ₀ : Measure 𝒳).prod
        ((Measure.pi fun _ : Finset.Iic n ↦ ν_η).prod
          (Measure.pi fun _ : Finset.Iic n ↦ ν_ε)) := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  induction n with
  | zero => exact map_prefixNoise_zero Part G hG ν_η ν_ε μ₀ π_o
  | succ n ih =>
    let glueE : (Π _ : Finset.Iic n, E) × E → Π _ : Finset.Iic (n + 1), E :=
      IicProdIoc (X := fun _ ↦ E) n (n + 1) ∘
        Prod.map id (MeasurableEquiv.piSingleton (X := fun _ ↦ E) n)
    let glueV : (Π _ : Finset.Iic n, V) × V → Π _ : Finset.Iic (n + 1), V :=
      IicProdIoc (X := fun _ ↦ V) n (n + 1) ∘
        Prod.map id (MeasurableEquiv.piSingleton (X := fun _ ↦ V) n)
    have hm_glueE : Measurable glueE := (measurable_IicProdIoc (X := fun _ ↦ E)).comp
      (measurable_id.prodMap (MeasurableEquiv.piSingleton (X := fun _ ↦ E) n).measurable)
    have hm_glueV : Measurable glueV := (measurable_IicProdIoc (X := fun _ ↦ V)).comp
      (measurable_id.prodMap (MeasurableEquiv.piSingleton (X := fun _ ↦ V) n).measurable)
    let glueEV : (𝒳 × (Π _ : Finset.Iic n, E) × (Π _ : Finset.Iic n, V)) × (E × V) →
        𝒳 × (Π _ : Finset.Iic (n + 1), E) × (Π _ : Finset.Iic (n + 1), V) := fun q ↦
      (q.1.1, glueE (q.1.2.1, q.2.1), glueV (q.1.2.2, q.2.2))
    have hm_glueEV : Measurable glueEV :=
      (measurable_fst.comp measurable_fst).prodMk
        ((hm_glueE.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_fst.comp measurable_snd))).prodMk
          (hm_glueV.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_snd))))
    let stepMap :=
      Prod.map (prefixNoise (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) n)
        (fun q : 𝒳 × 𝒰 × E × V ↦ q.2.2)
    have hm_stepMap : Measurable stepMap :=
      (measurable_prefixNoise n).prodMap (measurable_snd.comp measurable_snd)
    have hcomm : prefixNoise (n + 1) ∘ Preorder.frestrictLe (n + 1) =
        (glueEV ∘ stepMap) ∘
          fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦ (Preorder.frestrictLe n ω, ω (n + 1)) := by
      funext ω
      refine Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_))
      · simp only [Function.comp_apply, prefixNoise, Preorder.frestrictLe_apply, glueEV, glueE,
          IicProdIoc, stepMap, Prod.map_apply, id_eq]
        split_ifs with hle
        · rfl
        · have hi_eq : i = n + 1 :=
            le_antisymm (Finset.mem_Iic.mp hi) (Nat.succ_le_of_lt (not_le.mp hle))
          subst hi_eq; rfl
      · simp only [Function.comp_apply, prefixNoise, Preorder.frestrictLe_apply, glueEV, glueV,
          IicProdIoc, stepMap, Prod.map_apply, id_eq]
        split_ifs with hle
        · rfl
        · have hi_eq : i = n + 1 :=
            le_antisymm (Finset.mem_Iic.mp hi) (Nat.succ_le_of_lt (not_le.mp hle))
          subst hi_eq; rfl
    have : IsProbabilityMeasure (P.map (Preorder.frestrictLe n)) :=
      isProbMap P (Preorder.measurable_frestrictLe n)
    have : IsMarkovKernel (pomdpStepKernel Part G hG ν_η ν_ε π_o n) := by
      rw [pomdpStepKernel_def]; infer_instance
    have hstep_push :
        ((P.map (Preorder.frestrictLe n)) ⊗ₘ pomdpStepKernel Part G hG ν_η ν_ε π_o n).map
          stepMap =
          ((P.map (Preorder.frestrictLe n)).map (prefixNoise n)).prod (ν_η.prod ν_ε) := by
      have : IsProbabilityMeasure
          (((P.map (Preorder.frestrictLe n)) ⊗ₘ pomdpStepKernel Part G hG ν_η ν_ε π_o n).map
            stepMap) := isProbMap _ hm_stepMap
      have : IsProbabilityMeasure ((P.map (Preorder.frestrictLe n)).map (prefixNoise n)) :=
        isProbMap _ (measurable_prefixNoise n)
      refine Measure.ext_prod fun {A} {BC} hA hBC ↦ ?_
      rw [Measure.map_apply hm_stepMap (hA.prod hBC),
        Measure.compProd_apply (hm_stepMap (hA.prod hBC)),
        Measure.prod_prod, Measure.map_apply (measurable_prefixNoise n) hA]
      have hcongr : ∀ w : Π _ : Finset.Iic n, 𝒳 × 𝒰 × E × V,
          (pomdpStepKernel Part G hG ν_η ν_ε π_o n w)
            (Prod.mk w ⁻¹' (stepMap ⁻¹' (A ×ˢ BC))) =
            (prefixNoise n ⁻¹' A).indicator (fun _ ↦ (ν_η.prod ν_ε) BC) w := fun w ↦ by
        by_cases hw : prefixNoise n w ∈ A
        · have hpre : Prod.mk w ⁻¹' (stepMap ⁻¹' (A ×ˢ BC)) =
              Set.univ ×ˢ (Set.univ ×ˢ BC) := by
            ext ⟨_, _, _⟩; simp [stepMap, hw]
          rw [hpre, pomdpStepKernel_def, Kernel.prod_apply, Measure.prod_prod, measure_univ,
            one_mul, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul,
            Kernel.const_apply, indicator_of_mem (Set.mem_preimage.mpr hw)]
        · have hpre : Prod.mk w ⁻¹' (stepMap ⁻¹' (A ×ˢ BC)) = ∅ := by
            ext ⟨_, _, _⟩; simp [stepMap, hw]
          simp [hw, hpre]
      simp_rw [hcongr]
      rw [lintegral_indicator (measurable_prefixNoise n hA), lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    rw [Measure.map_map (measurable_prefixNoise (n + 1)) (Preorder.measurable_frestrictLe (n + 1)),
      hcomm, ← Measure.map_map (hm_glueEV.comp hm_stepMap)
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))),
      map_frestrictLe_prod_succ_pomdpTrajMeasure,
      ← Measure.map_map hm_glueEV hm_stepMap, hstep_push, ih]
    let pairGlue : ((Π _ : Finset.Iic n, E) × (Π _ : Finset.Iic n, V)) × (E × V) →
        (Π _ : Finset.Iic (n + 1), E) × (Π _ : Finset.Iic (n + 1), V) :=
      fun p ↦ (glueE (p.1.1, p.2.1), glueV (p.1.2, p.2.2))
    have hm_pairGlue : Measurable pairGlue :=
      (hm_glueE.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
        (hm_glueV.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))
    have hm_assoc : Measurable
        fun q : (𝒳 × (Π _ : Finset.Iic n, E) × (Π _ : Finset.Iic n, V)) × (E × V) ↦
          (q.1.1, (q.1.2, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hglueEV_eq : glueEV = Prod.map id pairGlue ∘
        fun q : (𝒳 × (Π _ : Finset.Iic n, E) × (Π _ : Finset.Iic n, V)) × (E × V) ↦
          (q.1.1, (q.1.2, q.2)) := rfl
    rw [hglueEV_eq, ← Measure.map_map (measurable_id.prodMap hm_pairGlue) hm_assoc,
      map_prodAssoc_right, ← Measure.map_prod_map _ _ measurable_id hm_pairGlue,
      Measure.map_id, map_prod_swap_pair _ _ _ _ hm_glueE hm_glueV]
    refine congrArg₂ Measure.prod rfl (congrArg₂ Measure.prod ?_ ?_)
    · dsimp only [glueE]
      rw [← Measure.map_map (measurable_IicProdIoc (X := fun _ ↦ E))
          (measurable_id.prodMap (MeasurableEquiv.piSingleton (X := fun _ ↦ E) n).measurable),
        ← Measure.map_prod_map _ _ measurable_id
          (MeasurableEquiv.piSingleton (X := fun _ ↦ E) n).measurable,
        Measure.map_id, Measure.map_piSingleton (fun _ ↦ ν_η) n]
      exact Measure.pi_prod_map_IicProdIoc (μ := fun _ : ℕ ↦ ν_η)
    · dsimp only [glueV]
      rw [← Measure.map_map (measurable_IicProdIoc (X := fun _ ↦ V))
          (measurable_id.prodMap (MeasurableEquiv.piSingleton (X := fun _ ↦ V) n).measurable),
        ← Measure.map_prod_map _ _ measurable_id
          (MeasurableEquiv.piSingleton (X := fun _ ↦ V) n).measurable,
        Measure.map_id, Measure.map_piSingleton (fun _ ↦ ν_ε) n]
      exact Measure.pi_prod_map_IicProdIoc (μ := fun _ : ℕ ↦ ν_ε)

private theorem map_pomdpNoiseSeq_pomdpTrajMeasure
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map pomdpNoiseSeq =
      (μ₀ : Measure 𝒳).prod
        ((Measure.infinitePi fun _ : ℕ ↦ ν_η).prod (Measure.infinitePi fun _ : ℕ ↦ ν_ε)) := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  have hprefix := map_prefixNoise_pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  have : IsProbabilityMeasure (P.map pomdpNoiseSeq) := isProbMap P measurable_pomdpNoiseSeq
  refine Measure.ext_prod fun {A} {BC} hA hBC ↦ ?_
  have hcyl : ∀ {C_η : Set (ℕ → E)} {C_ε : Set (ℕ → V)},
      C_η ∈ measurableCylinders (fun _ : ℕ ↦ E) → C_ε ∈ measurableCylinders (fun _ : ℕ ↦ V) →
      P.map pomdpNoiseSeq (A ×ˢ (C_η ×ˢ C_ε)) =
        (μ₀ : Measure 𝒳) A * ((Measure.infinitePi fun _ : ℕ ↦ ν_η) C_η *
          (Measure.infinitePi fun _ : ℕ ↦ ν_ε) C_ε) := by
    intro C_η C_ε hCη hCε
    obtain ⟨s₁, S₁, hS₁, rfl⟩ :
        ∃ s₁ S₁, MeasurableSet S₁ ∧ C_η = cylinder (Finset.Iic s₁) S₁ := by
      simpa [measurableCylinders_nat] using hCη
    obtain ⟨s₂, S₂, hS₂, rfl⟩ :
        ∃ s₂ S₂, MeasurableSet S₂ ∧ C_ε = cylinder (Finset.Iic s₂) S₂ := by
      simpa [measurableCylinders_nat] using hCε
    let N := max s₁ s₂
    have hs₁N : Finset.Iic s₁ ⊆ Finset.Iic N := Finset.Iic_subset_Iic.mpr (le_max_left s₁ s₂)
    have hs₂N : Finset.Iic s₂ ⊆ Finset.Iic N := Finset.Iic_subset_Iic.mpr (le_max_right s₁ s₂)
    have hC₁ : MeasurableSet (cylinder (α := fun _ : ℕ ↦ E) (Finset.Iic s₁) S₁) := by
      rw [cylinder]; exact hS₁.preimage (Finset.measurable_restrict _)
    have hC₂ : MeasurableSet (cylinder (α := fun _ : ℕ ↦ V) (Finset.Iic s₂) S₂) := by
      rw [cylinder]; exact hS₂.preimage (Finset.measurable_restrict _)
    let S₁' : Set (Π _ : Finset.Iic N, E) := Finset.restrict₂ (π := fun _ : ℕ ↦ E) hs₁N ⁻¹' S₁
    let S₂' : Set (Π _ : Finset.Iic N, V) := Finset.restrict₂ (π := fun _ : ℕ ↦ V) hs₂N ⁻¹' S₂
    have hS₁' : MeasurableSet S₁' :=
      hS₁.preimage (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ E) hs₁N)
    have hS₂' : MeasurableSet S₂' :=
      hS₂.preimage (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ V) hs₂N)
    rw [Measure.map_apply measurable_pomdpNoiseSeq (hA.prod (hC₁.prod hC₂)),
      show pomdpNoiseSeq (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) ⁻¹'
          (A ×ˢ (cylinder (α := fun _ : ℕ ↦ E) (Finset.Iic s₁) S₁ ×ˢ
            cylinder (α := fun _ : ℕ ↦ V) (Finset.Iic s₂) S₂)) =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ 𝒳 × 𝒰 × E × V) N ⁻¹'
          (prefixNoise (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) N ⁻¹' (A ×ˢ (S₁' ×ˢ S₂'))) from rfl,
      ← Measure.map_apply (Preorder.measurable_frestrictLe N)
        ((hA.prod (hS₁'.prod hS₂')).preimage (measurable_prefixNoise N)),
      ← Measure.map_apply (measurable_prefixNoise N) (hA.prod (hS₁'.prod hS₂')),
      hprefix N, Measure.prod_prod, Measure.prod_prod]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ ?_)
    · dsimp only [S₁']
      rw [← Measure.map_apply (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ E) hs₁N) hS₁,
        show (Measure.pi fun _ : Finset.Iic N ↦ ν_η) =
          (Measure.infinitePi fun _ : ℕ ↦ ν_η).map (Finset.Iic N).restrict from
            (Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ ν_η)).symm,
        Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ E) hs₁N)
          (Finset.measurable_restrict _),
        Finset.restrict₂_comp_restrict, Measure.map_apply (Finset.measurable_restrict _) hS₁,
        cylinder]
    · dsimp only [S₂']
      rw [← Measure.map_apply (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ V) hs₂N) hS₂,
        show (Measure.pi fun _ : Finset.Iic N ↦ ν_ε) =
          (Measure.infinitePi fun _ : ℕ ↦ ν_ε).map (Finset.Iic N).restrict from
            (Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ ν_ε)).symm,
        Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ V) hs₂N)
          (Finset.measurable_restrict _),
        Finset.restrict₂_comp_restrict, Measure.map_apply (Finset.measurable_restrict _) hS₂,
        cylinder]
  let ν₁ : Measure ((ℕ → E) × (ℕ → V)) :=
    ((P.map pomdpNoiseSeq).restrict (A ×ˢ Set.univ)).map Prod.snd
  let ν₂ : Measure ((ℕ → E) × (ℕ → V)) :=
    (μ₀ : Measure 𝒳) A • ((Measure.infinitePi fun _ : ℕ ↦ ν_η).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν_ε))
  have hν₁ : ∀ T : Set ((ℕ → E) × (ℕ → V)), MeasurableSet T →
      ν₁ T = P.map pomdpNoiseSeq (A ×ˢ T) := fun T hT ↦ by
    rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (hT.preimage measurable_snd)]
    congr 1; ext ⟨_, _, _⟩; simp [and_comm]
  have huniv12 : ν₁ Set.univ = ν₂ Set.univ := by
    rw [hν₁ _ MeasurableSet.univ, ← Set.univ_prod_univ,
      hcyl ((mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩)
        ((mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩)]
    simp [ν₂]
  have : IsFiniteMeasure ν₁ := ⟨by rw [hν₁ _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have h12 : ν₁ = ν₂ := by
    refine ext_of_generate_finite
      (Set.image2 (· ×ˢ ·) (measurableCylinders fun _ : ℕ ↦ E)
        (measurableCylinders fun _ : ℕ ↦ V))
      ?_ (isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders) ?_ huniv12
    · rw [← generateFrom_prod_eq
        ⟨fun _ : ℕ ↦ Set.univ,
          fun _ ↦ (mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩,
          Set.iUnion_const _⟩
        ⟨fun _ : ℕ ↦ Set.univ,
          fun _ ↦ (mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩,
          Set.iUnion_const _⟩]
      exact congrArg₂ (@Prod.instMeasurableSpace (ℕ → E) (ℕ → V))
        generateFrom_measurableCylinders.symm generateFrom_measurableCylinders.symm
    · rintro _ ⟨C_η, hCη, C_ε, hCε, rfl⟩
      rw [hν₁ _ ((MeasurableSet.of_mem_measurableCylinders hCη).prod
        (.of_mem_measurableCylinders hCε)), hcyl hCη hCε]
      simp [ν₂, Measure.prod_prod, smul_eq_mul]
  change P.map pomdpNoiseSeq (A ×ˢ BC) = _
  rw [Measure.prod_prod, ← hν₁ BC hBC, h12]; simp [ν₂, smul_eq_mul]

private theorem iIndep_fin3_of_map_prod {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    {X₀ : Ω → α} {X₁ : Ω → β} {X₂ : Ω → γ} (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hX₂ : Measurable X₂) {μ₀ : Measure α} {μ₁ : Measure β} {μ₂ : Measure γ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmap : P.map (fun ω ↦ (X₀ ω, X₁ ω, X₂ ω)) = μ₀.prod (μ₁.prod μ₂)) :
    iIndep ![MeasurableSpace.comap X₀ inferInstance,
      MeasurableSpace.comap X₁ inferInstance,
      MeasurableSpace.comap X₂ inferInstance] P := by
  classical
  change iIndep (![MeasurableSpace.comap X₀ inferInstance,
    MeasurableSpace.comap X₁ inferInstance,
    MeasurableSpace.comap X₂ inferInstance] : Fin 3 → MeasurableSpace Ω) P
  rw [iIndep_iff]; intro S f hf
  have hf0_ex : ∀ h : (0 : Fin 3) ∈ S, ∃ s, MeasurableSet s ∧ X₀ ⁻¹' s = f 0 := hf 0
  have hf1_ex : ∀ h : (1 : Fin 3) ∈ S, ∃ s, MeasurableSet s ∧ X₁ ⁻¹' s = f 1 := hf 1
  have hf2_ex : ∀ h : (2 : Fin 3) ∈ S, ∃ s, MeasurableSet s ∧ X₂ ⁻¹' s = f 2 := hf 2
  let A₀ : Set α := if h : (0 : Fin 3) ∈ S then (hf0_ex h).choose else Set.univ
  let B₁ : Set β := if h : (1 : Fin 3) ∈ S then (hf1_ex h).choose else Set.univ
  let C₂ : Set γ := if h : (2 : Fin 3) ∈ S then (hf2_ex h).choose else Set.univ
  have hA₀ : MeasurableSet A₀ := by
    by_cases h : (0 : Fin 3) ∈ S <;> simp only [A₀, h, ↓reduceDIte]
    exacts [(hf0_ex h).choose_spec.1, MeasurableSet.univ]
  have hB₁ : MeasurableSet B₁ := by
    by_cases h : (1 : Fin 3) ∈ S <;> simp only [B₁, h, ↓reduceDIte]
    exacts [(hf1_ex h).choose_spec.1, MeasurableSet.univ]
  have hC₂ : MeasurableSet C₂ := by
    by_cases h : (2 : Fin 3) ∈ S <;> simp only [C₂, h, ↓reduceDIte]
    exacts [(hf2_ex h).choose_spec.1, MeasurableSet.univ]
  have hf0 : ∀ h : (0 : Fin 3) ∈ S, f 0 = X₀ ⁻¹' A₀ := fun h ↦ by
    simp only [A₀, h, ↓reduceDIte]; exact (hf0_ex h).choose_spec.2.symm
  have hf1 : ∀ h : (1 : Fin 3) ∈ S, f 1 = X₁ ⁻¹' B₁ := fun h ↦ by
    simp only [B₁, h, ↓reduceDIte]; exact (hf1_ex h).choose_spec.2.symm
  have hf2 : ∀ h : (2 : Fin 3) ∈ S, f 2 = X₂ ⁻¹' C₂ := fun h ↦ by
    simp only [C₂, h, ↓reduceDIte]; exact (hf2_ex h).choose_spec.2.symm
  have hbi : (⋂ i ∈ S, f i) = (fun ω ↦ (X₀ ω, X₁ ω, X₂ ω)) ⁻¹' (A₀ ×ˢ (B₁ ×ˢ C₂)) := by
    ext ω; simp only [mem_iInter, mem_preimage, mem_prod]
    refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ i hi ↦ ?_⟩
    · by_cases h0 : (0 : Fin 3) ∈ S
      · exact Set.mem_preimage.mp (hf0 h0 ▸ h 0 h0)
      · simp only [A₀, h0, ↓reduceDIte, mem_univ]
    · by_cases h1 : (1 : Fin 3) ∈ S
      · exact Set.mem_preimage.mp (hf1 h1 ▸ h 1 h1)
      · simp only [B₁, h1, ↓reduceDIte, mem_univ]
    · by_cases h2 : (2 : Fin 3) ∈ S
      · exact Set.mem_preimage.mp (hf2 h2 ▸ h 2 h2)
      · simp only [C₂, h2, ↓reduceDIte, mem_univ]
    · match i with
      | 0 => rw [hf0 hi]; exact h0
      | 1 => rw [hf1 hi]; exact h1
      | 2 => rw [hf2 hi]; exact h2
  have hm0 : P.map X₀ = μ₀ := by
    have h := congrArg (Measure.map Prod.fst) hmap
    rwa [Measure.map_map measurable_fst (hX₀.prodMk (hX₁.prodMk hX₂)),
      ← Measure.fst, Measure.fst_prod] at h
  have hm1 : P.map X₁ = μ₁ := by
    have h := congrArg (Measure.map (Prod.fst ∘ Prod.snd)) hmap
    rw [Measure.map_map (measurable_fst.comp measurable_snd) (hX₀.prodMk (hX₁.prodMk hX₂)),
      ← Measure.map_map measurable_fst measurable_snd] at h
    change P.map X₁ = ((μ₀.prod (μ₁.prod μ₂)).snd).fst at h
    rwa [Measure.snd_prod, Measure.fst_prod] at h
  have hm2 : P.map X₂ = μ₂ := by
    have h := congrArg (Measure.map (Prod.snd ∘ Prod.snd)) hmap
    rw [Measure.map_map (measurable_snd.comp measurable_snd) (hX₀.prodMk (hX₁.prodMk hX₂)),
      ← Measure.map_map measurable_snd measurable_snd] at h
    change P.map X₂ = ((μ₀.prod (μ₁.prod μ₂)).snd).snd at h
    rwa [Measure.snd_prod, Measure.snd_prod] at h
  rw [hbi, ← Measure.map_apply (hX₀.prodMk (hX₁.prodMk hX₂)) (hA₀.prod (hB₁.prod hC₂)), hmap,
    Measure.prod_prod, Measure.prod_prod, ← mul_assoc,
    show S = Finset.univ ∩ S from (Finset.univ_inter S).symm,
    ← Finset.prod_ite_mem Finset.univ S, Fin.prod_univ_three]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · by_cases h0 : (0 : Fin 3) ∈ S
    · simp only [h0, ↓reduceIte]; rw [hf0 h0, ← Measure.map_apply hX₀ hA₀, hm0]
    · simp only [h0, ↓reduceIte, A₀, ↓reduceDIte, measure_univ]
  · by_cases h1 : (1 : Fin 3) ∈ S
    · simp only [h1, ↓reduceIte]; rw [hf1 h1, ← Measure.map_apply hX₁ hB₁, hm1]
    · simp only [h1, ↓reduceIte, B₁, ↓reduceDIte, measure_univ]
  · by_cases h2 : (2 : Fin 3) ∈ S
    · simp only [h2, ↓reduceIte]; rw [hf2 h2, ← Measure.map_apply hX₂ hC₂, hm2]
    · simp only [h2, ↓reduceIte, C₂, ↓reduceDIte, measure_univ]

/-- Exogenous noise independence holds on the canonical POMDP trajectory space under
`pomdpTrajMeasure`. -/
theorem exogenousNoiseIndependence_pomdpTrajMeasure
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (μ₀ : ProbabilityMeasure 𝒳)
    (π_o : ObsPolicy Part 𝒰) :
    ExogenousNoiseIndependence (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)
      (pomdpState G 0) pomdpEta pomdpEps ν_η ν_ε := by
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  have hnoise := map_pomdpNoiseSeq_pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  have hlaw_seq_η : P.map (fun ω t ↦ pomdpEta t ω) = Measure.infinitePi fun _ : ℕ ↦ ν_η := by
    rw [show (fun ω t ↦ pomdpEta t ω) = (Prod.fst ∘ Prod.snd) ∘ pomdpNoiseSeq from rfl,
      ← Measure.map_map (measurable_fst.comp measurable_snd) measurable_pomdpNoiseSeq, hnoise,
      ← Measure.map_map measurable_fst measurable_snd]
    change (((μ₀ : Measure 𝒳).prod
      ((Measure.infinitePi fun _ : ℕ ↦ ν_η).prod (Measure.infinitePi fun _ : ℕ ↦ ν_ε))).snd).fst = _
    rw [Measure.snd_prod, Measure.fst_prod]
  have hlaw_seq_ε : P.map (fun ω t ↦ pomdpEps t ω) = Measure.infinitePi fun _ : ℕ ↦ ν_ε := by
    rw [show (fun ω t ↦ pomdpEps t ω) = (Prod.snd ∘ Prod.snd) ∘ pomdpNoiseSeq from rfl,
      ← Measure.map_map (measurable_snd.comp measurable_snd) measurable_pomdpNoiseSeq, hnoise,
      ← Measure.map_map measurable_snd measurable_snd]
    change (((μ₀ : Measure 𝒳).prod
      ((Measure.infinitePi fun _ : ℕ ↦ ν_η).prod (Measure.infinitePi fun _ : ℕ ↦ ν_ε))).snd).snd = _
    rw [Measure.snd_prod, Measure.snd_prod]
  have hlaw_η : ∀ t, P.map (pomdpEta t) = ν_η := fun t ↦ by
    rw [show pomdpEta (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) t =
        (fun f : ℕ → E ↦ f t) ∘ (fun ω s ↦ pomdpEta s ω) from rfl,
      ← Measure.map_map (measurable_pi_apply t) (measurable_pi_iff.mpr measurable_pomdpEta),
      hlaw_seq_η, Measure.infinitePi_map_eval]
  have hlaw_ε : ∀ t, P.map (pomdpEps t) = ν_ε := fun t ↦ by
    rw [show pomdpEps (𝒳 := 𝒳) (𝒰 := 𝒰) (E := E) (V := V) t =
        (fun f : ℕ → V ↦ f t) ∘ (fun ω s ↦ pomdpEps s ω) from rfl,
      ← Measure.map_map (measurable_pi_apply t) (measurable_pi_iff.mpr measurable_pomdpEps),
      hlaw_seq_ε, Measure.infinitePi_map_eval]
  exact
    { indep_η := (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pomdpEta).mpr
        (by simp_rw [show pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o = P from rfl, hlaw_η]
            exact hlaw_seq_η)
      hasLaw_η := fun t ↦ ⟨(measurable_pomdpEta t).aemeasurable, hlaw_η t⟩
      indep_ε := (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pomdpEps).mpr
        (by simp_rw [show pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o = P from rfl, hlaw_ε]
            exact hlaw_seq_ε)
      hasLaw_ε := fun t ↦ ⟨(measurable_pomdpEps t).aemeasurable, hlaw_ε t⟩
      indep_η_ε := (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_iff.mpr measurable_pomdpEta).aemeasurable
        (measurable_pi_iff.mpr measurable_pomdpEps).aemeasurable).mpr (by
          rw [show pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o = P from rfl,
            show (fun ω ↦ (fun t ↦ pomdpEta t ω, fun t ↦ pomdpEps t ω)) =
              Prod.snd ∘ pomdpNoiseSeq from rfl,
            ← Measure.map_map measurable_snd measurable_pomdpNoiseSeq, hnoise, ← Measure.snd,
            Measure.snd_prod, hlaw_seq_η, hlaw_seq_ε])
      indep_init := iIndep_fin3_of_map_prod (measurable_pomdpState hG 0)
        (measurable_pi_iff.mpr measurable_pomdpEta) (measurable_pi_iff.mpr measurable_pomdpEps)
        hnoise }

/-- Deterministic Markov observation-history policy generated by a sequence of Borel maps
$f_t : \mathsf{H}_t^{\mathrm{o}} \to \mathcal{U}$. -/
noncomputable def detObsPolicy (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰)
    (hf_o : ∀ t : ℕ, Measurable (f_o t)) : ObsPolicy Part 𝒰 where
  kernel t := Kernel.deterministic (f_o t) (hf_o t)
  isMarkov _ := inferInstance

@[simp]
theorem detObsPolicy_kernel (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰)
    (hf_o : ∀ t : ℕ, Measurable (f_o t)) (t : ℕ) :
    (detObsPolicy Part f_o hf_o).kernel t = Kernel.deterministic (f_o t) (hf_o t) := rfl

/-- Pointwise closed-loop state and observation-history pair
$(X_t^{\mathrm{cl}}(\omega), H_t^{\mathrm{o,cl}}(\omega))$ generated recursively on
`PomdpSampleSpace` by a deterministic observation-history policy $f_o = \{f_t\}_{t \ge 0}$. -/
noncomputable def pomdpClosedLoopTraj (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) :
    ∀ t : ℕ, PomdpSampleSpace 𝒳 𝒰 E V → 𝒳 × ObsHistorySpace Part 𝒰 t
  | 0, ω => ((ω 0).1, (NonemptyObsClass.ofPoint Part (ω 0).1, fun s ↦ Fin.elim0 s))
  | t + 1, ω =>
    let prev := pomdpClosedLoopTraj G f_o t ω
    let u_t := f_o t prev.2
    let x_next := G (prev.1, u_t, pomdpEta t ω, pomdpEps t ω)
    (x_next, obsHistoryAppend Part t ((prev.2, u_t), NonemptyObsClass.ofPoint Part x_next))

/-- Closed-loop hidden state process $X_t^{\mathrm{cl}}$ on `PomdpSampleSpace`. -/
noncomputable def pomdpClosedLoopState (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) : 𝒳 :=
  (pomdpClosedLoopTraj Part G f_o t ω).1

/-- Closed-loop nonanticipative control process $U_t^{\mathrm{cl}}$ on `PomdpSampleSpace`. -/
noncomputable def pomdpClosedLoopAction (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) : 𝒰 :=
  f_o t (pomdpClosedLoopTraj Part G f_o t ω).2

omit [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] in
/-- The recursively defined closed-loop state and control processes satisfy
`IsControlledStateDynamics` on `PomdpSampleSpace`. -/
theorem isControlledStateDynamics_pomdpClosedLoopState (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) :
    IsControlledStateDynamics G (pomdpClosedLoopState Part G f_o)
      (pomdpClosedLoopAction Part G f_o) pomdpEta pomdpEps := fun _ _ ↦ rfl

omit [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] in
private theorem pomdpClosedLoopTraj_snd_eq (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    (pomdpClosedLoopTraj Part G f_o t ω).2 =
      sampleObsHistory Part (pomdpClosedLoopState Part G f_o)
        (pomdpClosedLoopAction Part G f_o) t ω := by
  induction t with
  | zero => exact Prod.ext rfl (funext fun s ↦ Fin.elim0 s)
  | succ t ih =>
    dsimp only [pomdpClosedLoopTraj]
    refine Prod.ext (by rw [ih]; rfl) (funext fun i ↦ Fin.lastCases ?_ (fun s ↦ ?_) i)
    · simp [sampleObsHistory_apply, obsHistoryAppend_apply, pomdpClosedLoopState,
        pomdpClosedLoopAction, pomdpClosedLoopTraj]
    · simp [sampleObsHistory_apply, obsHistoryAppend_apply, ih]

omit [MeasurableSpace 𝒰] [MeasurableSpace E] [MeasurableSpace V] in
/-- At every stage $t$, `pomdpClosedLoopAction` applies $f_t$ to the sample observation history
generated by `pomdpClosedLoopState` and `pomdpClosedLoopAction`. -/
theorem pomdpClosedLoopAction_eq (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) (t : ℕ) (ω : PomdpSampleSpace 𝒳 𝒰 E V) :
    pomdpClosedLoopAction Part G f_o t ω =
      f_o t (sampleObsHistory Part (pomdpClosedLoopState Part G f_o)
        (pomdpClosedLoopAction Part G f_o) t ω) :=
  congrArg (f_o t) (pomdpClosedLoopTraj_snd_eq Part G f_o t ω)

omit [MeasurableSpace E] [MeasurableSpace V] in
/-- Any Borel observation-history feedback law generates a nonanticipative control process with
respect to the observable control filtration `ctrlFiltration`. -/
theorem isNonanticipativeControl_pomdpClosedLoopAction (G : 𝒳 × 𝒰 × E × V → 𝒳)
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) (hf_o : ∀ t, Measurable (f_o t)) :
    IsNonanticipativeControl (obsProcess Part (pomdpClosedLoopState Part G f_o))
      (pomdpClosedLoopAction Part G f_o) := by
  intro t
  let Y := obsProcess Part (pomdpClosedLoopState Part G f_o)
  let U := pomdpClosedLoopAction Part G f_o
  have hk_step : ∀ s ≤ t, Measurable[ctrlFiltration Y U t]
      (fun ω ↦ NonemptyObsClass.ofPoint Part (pomdpClosedLoopState Part G f_o s ω)) := fun s hs ↦
    @Measurable.subtype_mk _ (Fin (r + 1)) (ctrlFiltration Y U t) _
      (fun j ↦ (Part.obsClass j).Nonempty) (Y s) (measurable_Y_ctrlFiltration Y U hs)
      (fun ω ↦ ⟨pomdpClosedLoopState Part G f_o s ω,
        Part.mem_obsClass_obsClassMap (pomdpClosedLoopState Part G f_o s ω)⟩)
  have hraw : Measurable[ctrlFiltration Y U t]
      (sampleObsHistory Part (pomdpClosedLoopState Part G f_o) U t) :=
    (hk_step 0 (Nat.zero_le t)).prodMk
      ((@measurable_pi_iff (PomdpSampleSpace 𝒳 𝒰 E V) (Fin t)
        (fun _ ↦ 𝒰 × NonemptyObsClass Part) (ctrlFiltration Y U t) _).mpr fun s ↦
          (measurable_U_ctrlFiltration Y U s.isLt).prodMk (hk_step (s.1 + 1) s.isLt))
  rw [funext (pomdpClosedLoopAction_eq Part G f_o t)]
  exact (hf_o t).comp hraw

/-- Verification of `BasicModelAssumptions` on the canonical Ionescu–Tulcea POMDP sample-path
space `PomdpSampleSpace 𝒳 𝒰 E V` driven by any admissible Borel feedback policy. -/
noncomputable def pomdpBasicModelAssumptions [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝒰] [StandardBorelSpace E] [StandardBorelSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (admissibleActions : 𝒳 → Set 𝒰)
    (hadm_ne : ∀ x, (admissibleActions x).Nonempty)
    (hadm_meas : MeasurableSet {p : 𝒳 × 𝒰 | p.2 ∈ admissibleActions p.1})
    (f_o : ∀ t : ℕ, ObsHistorySpace Part 𝒰 t → 𝒰) (hf_o : ∀ t, Measurable (f_o t))
    (hf_adm : ∀ t h_o, f_o t h_o ∈ infoAdmissibleActions admissibleActions
      (obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t h_o)) :
    BasicModelAssumptions (PomdpSampleSpace 𝒳 𝒰 E V) 𝒳 𝒰 E V m r := by
  let π_o := detObsPolicy Part f_o hf_o
  let P := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let X := pomdpClosedLoopState Part G f_o
  let U := pomdpClosedLoopAction Part G f_o
  let Y := obsProcess Part X
  have hdyn := isControlledStateDynamics_pomdpClosedLoopState Part G f_o
  have hnonant := isNonanticipativeControl_pomdpClosedLoopAction Part G f_o hf_o
  have hX0_m : Measurable (X 0) := by
    change Measurable fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦ (ω 0).1
    exact measurable_fst.comp (measurable_pi_apply 0)
  have hmeas_all := measurable_state_and_ctrlFiltration_le_of_nonanticipative hG Part hdyn
    hX0_m measurable_pomdpEta measurable_pomdpEps hnonant
  have hdet_ae : ∀ t : ℕ, ∀ᵐ hu ∂((P.map (sampleObsHistory Part (pomdpState G) pomdpAction t)) ⊗ₘ
      π_o.kernel t), hu.2 = f_o t hu.1 := fun t ↦ by
    have : IsProbabilityMeasure (P.map (sampleObsHistory Part (pomdpState G) pomdpAction t)) :=
      ⟨by rw [Measure.map_apply (measurable_sampleObsHistory Part (measurable_pomdpState hG)
            measurable_pomdpAction t) MeasurableSet.univ]; simp⟩
    have hdiag : MeasurableSet {p : ObsHistorySpace Part 𝒰 t × 𝒰 | p.2 = f_o t p.1} :=
      measurableSet_eq_fun measurable_snd ((hf_o t).comp measurable_fst)
    rw [ae_iff,
      show {a : ObsHistorySpace Part 𝒰 t × 𝒰 | ¬ a.2 = f_o t a.1} =
        {p | p.2 = f_o t p.1}ᶜ from rfl,
      Measure.compProd_apply hdiag.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hdiag.compl)]
    refine ae_of_all _ fun h_o ↦ ?_
    dsimp only [π_o]
    rw [detObsPolicy_kernel,
      Kernel.deterministic_apply' _ _ (hdiag.compl.preimage measurable_prodMk_left)]
    simp
  have hae_act : ∀ t : ℕ, ∀ᵐ ω ∂P,
      pomdpAction t ω = f_o t (sampleObsHistory Part (pomdpState G) pomdpAction t ω) := fun t ↦ by
    have hm_H := measurable_sampleObsHistory Part (measurable_pomdpState hG)
      measurable_pomdpAction t
    have hdiag : MeasurableSet {hu : ObsHistorySpace Part 𝒰 t × 𝒰 | hu.2 = f_o t hu.1} :=
      measurableSet_eq_fun measurable_snd ((hf_o t).comp measurable_fst)
    have hdis := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).1
    have hae := hdet_ae t
    rwa [← hdis, ae_map_iff (hm_H.prodMk (measurable_pomdpAction t)).aemeasurable hdiag] at hae
  have hae_all : ∀ t : ℕ, (∀ s ≤ t, X s =ᵐ[P] pomdpState G s) ∧
      (∀ s ≤ t, U s =ᵐ[P] pomdpAction s) := by
    intro t; induction t with
    | zero =>
      refine ⟨fun s hs ↦ by cases Nat.eq_zero_of_le_zero hs; exact EventuallyEq.rfl,
        fun s hs ↦ ?_⟩
      cases Nat.eq_zero_of_le_zero hs
      refine (hae_act 0).mono fun ω hω ↦ ?_
      dsimp only [U]
      rw [hω, pomdpClosedLoopAction_eq]
      exact congrArg (f_o 0) (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
    | succ t ih =>
      obtain ⟨ihX, ihU⟩ := ih
      have hXsucc : X (t + 1) =ᵐ[P] pomdpState G (t + 1) :=
        ((ihX t le_rfl).and (ihU t le_rfl)).mono fun ω ⟨hx, hu⟩ ↦ by
          change G (X t ω, U t ω, pomdpEta t ω, pomdpEps t ω) =
            G (pomdpState G t ω, pomdpAction t ω, pomdpEta t ω, pomdpEps t ω)
          rw [hx, hu]
      have hXle : ∀ s ≤ t + 1, X s =ᵐ[P] pomdpState G s := fun s hs ↦
        (Nat.of_le_succ hs).elim (ihX s) fun h ↦ h ▸ hXsucc
      have hUsucc : U (t + 1) =ᵐ[P] pomdpAction (t + 1) :=
        ((ae_all_iff.mpr fun s : Fin (t + 1) ↦ (ihU s.1 (Nat.le_of_lt_succ s.isLt)).and
          (hXle (s.1 + 1) s.isLt)).and (hae_act (t + 1))).mono fun ω ⟨hsteps, hact⟩ ↦ by
          have hH_eq : sampleObsHistory Part X U (t + 1) ω =
              sampleObsHistory Part (pomdpState G) pomdpAction (t + 1) ω :=
            Prod.ext rfl (funext fun s ↦ Prod.ext (hsteps s).1
              (congrArg (NonemptyObsClass.ofPoint Part) (hsteps s).2))
          dsimp only [U]; rw [pomdpClosedLoopAction_eq, hH_eq, ← hact]
      exact ⟨hXle, fun s hs ↦ (Nat.of_le_succ hs).elim (ihU s) fun h ↦ h ▸ hUsucc⟩
  have hadm_raw : ∀ t : ℕ, ∀ᵐ ω ∂P, pomdpAction t ω ∈ admissibleActions (pomdpState G t ω) := by
    intro t
    have hdis2 := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).2.1
    have hm_H := measurable_sampleObsHistory Part (measurable_pomdpState hG)
      measurable_pomdpAction t
    have : IsProbabilityMeasure (P.map (sampleObsHistory Part (pomdpState G) pomdpAction t)) :=
      ⟨by rw [Measure.map_apply hm_H MeasurableSet.univ]; simp⟩
    let S_bad : Set ((ObsHistorySpace Part 𝒰 t × 𝒰) × 𝒳) :=
      {q | q.1.2 ∈ admissibleActions q.2}ᶜ
    have hS_bad : MeasurableSet S_bad :=
      (hadm_meas.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).compl
    rw [ae_iff,
      show {ω | ¬ pomdpAction t ω ∈ admissibleActions (pomdpState G t ω)} =
        (fun ω ↦ ((sampleObsHistory Part (pomdpState G) pomdpAction t ω, pomdpAction t ω),
          pomdpState G t ω)) ⁻¹' S_bad from rfl,
      ← Measure.map_apply ((hm_H.prodMk (measurable_pomdpAction t)).prodMk
        (measurable_pomdpState hG t)) hS_bad,
      show P = pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o from rfl,
      hdis2, Measure.compProd_apply hS_bad,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS_bad)]
    refine (hdet_ae t).mono fun hu hhu ↦ ?_
    have hadm_u := mem_infoAdmissibleActions_iff.mp (hhu ▸ hf_adm t hu.1)
    have hm_sec : MeasurableSet {x : 𝒳 | hu.2 ∈ admissibleActions x} :=
      hadm_meas.preimage (measurable_id.prodMk measurable_const)
    dsimp only; rw [Kernel.comap_apply, obsBeliefKernel_apply]
    change ((obsToInfoHistoryCurrent Part (stateKernel G hG ν_η ν_ε) Z μ₀ t hu.1).belief :
      Measure 𝒳) {x : 𝒳 | hu.2 ∈ admissibleActions x}ᶜ = 0
    rw [prob_compl_eq_one_sub hm_sec, hadm_u, tsub_self]
  have hpi_ex : ∀ t : ℕ, ∃ π_t : PomdpSampleSpace 𝒳 𝒰 E V → ProbabilityMeasure 𝒳,
      IsRegularCondProbVersion (ctrlFiltration Y U t) P (hmeas_all t).2 (X t) π_t := fun t ↦
    exists_isRegularCondProbVersion (ctrlFiltration Y U t) P (hmeas_all t).2 (hmeas_all t).1
  have hpi_pred_ex : ∀ t : ℕ, ∃ π_t : PomdpSampleSpace 𝒳 𝒰 E V → ProbabilityMeasure 𝒳,
      IsRegularCondProbVersion (ctrlFiltration Y U t) P (hmeas_all t).2 (X (t + 1)) π_t :=
    fun t ↦ exists_isRegularCondProbVersion (ctrlFiltration Y U t) P (hmeas_all t).2
      (hmeas_all (t + 1)).1
  exact
    { P := P, isProbabilityMeasure_P := inferInstance, ν_η := ν_η,
      isProbabilityMeasure_η := inferInstance, ν_ε := ν_ε, isProbabilityMeasure_ε := inferInstance,
      standardBorel_𝒳 := inferInstance, standardBorel_𝒰 := inferInstance,
      standardBorel_E := inferInstance, standardBorel_V := inferInstance,
      G := G, measurable_G := hG, admissibleActions := admissibleActions,
      admissibleActions_nonempty := hadm_ne, part := Part, X := X, U := U,
      η := pomdpEta, ε := pomdpEps, measurable_X₀ := hX0_m,
      measurable_η := measurable_pomdpEta, measurable_ε := measurable_pomdpEps,
      dynamics := hdyn,
      independence := exogenousNoiseIndependence_pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o,
      admissible :=
        { nonanticipative := hnonant
          mem_admissible_ae := fun t ↦
            ((hae_all t).1 t le_rfl |>.and ((hae_all t).2 t le_rfl |>.and (hadm_raw t))).mono
              fun ω ⟨hx, hu, hadm⟩ ↦ by rwa [hx, hu] },
      ctrlFiltration_le := fun t ↦ (hmeas_all t).2,
      π := fun t ↦ Classical.choose (hpi_ex t), π_pred := fun t ↦ Classical.choose (hpi_pred_ex t),
      isRegular_π := fun t ↦ Classical.choose_spec (hpi_ex t),
      isRegular_π_pred := fun t ↦ Classical.choose_spec (hpi_pred_ex t) }

/-- Constant admissible information-history policy concentrating on a universally admissible
control action $u_0 \in \bigcap_{x \in \mathcal{X}} \mathcal{U}(x)$ (including state-independent
action sets $\mathcal{U}(x) \equiv U_0$). -/
noncomputable def constAdmissibleInfoPolicy {admissibleActions : 𝒳 → Set 𝒰} (u₀ : 𝒰)
    (hu₀ : ∀ x, u₀ ∈ admissibleActions x) :
    AdmissibleInfoPolicy Part 𝒰 admissibleActions where
  kernel _ := Kernel.const _ (Measure.dirac u₀)
  isMarkov _ := inferInstance
  admissible _ h_I := by
    have hmem : u₀ ∈ infoAdmissibleActions admissibleActions (infoHistoryCurrent h_I) := by
      rw [mem_infoAdmissibleActions_iff,
        show {x : 𝒳 | u₀ ∈ admissibleActions x} = Set.univ from Set.eq_univ_of_forall hu₀,
        measure_univ]
    rw [Kernel.const_apply]
    exact Measure.dirac_apply_of_mem hmem

/-- Unconstrained action correspondences $\mathcal{U}(x) \equiv \mathcal{U}$ on any nonempty
control space admit a canonical baseline admissible information-history policy. -/
instance instNonemptyAdmissibleInfoPolicyUniv [Nonempty 𝒰] :
    Nonempty (AdmissibleInfoPolicy Part 𝒰 (fun _ ↦ Set.univ)) :=
  ⟨constAdmissibleInfoPolicy Part (Classical.arbitrary 𝒰) (fun _ ↦ trivial)⟩

end PomdpBasicModel

/-! ### Equivalence between the POMDP and the information-state MDP -/

section PomdpInformationEquivalence

variable {𝒳 𝒰 E V : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace E]
  [MeasurableSpace V] {m r : ℕ} (Part : ObservablePartition 𝒳 m r)

/-- Joint observation–belief–action trajectory sequence $t \mapsto (Y_t, \pi_t, U_t)$ on
`PomdpSampleSpace`. -/
noncomputable def pomdpObsBeliefActionSeq (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (ω : PomdpSampleSpace 𝒳 𝒰 E V) (t : ℕ) : Fin (r + 1) × ProbabilityMeasure 𝒳 × 𝒰 :=
  let I_t := (pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ ω t).1
  (I_t.obsIndex, I_t.belief, pomdpAction t ω)

/-- Joint observation–belief–action trajectory sequence $t \mapsto (Y_t, \pi_t, U_t)$ on
`InfoMdpSampleSpace`. -/
def infoMdpObsBeliefActionSeq (ω : InfoMdpSampleSpace Part 𝒰) (t : ℕ) :
    Fin (r + 1) × ProbabilityMeasure 𝒳 × 𝒰 :=
  ((ω t).1.obsIndex, (ω t).1.belief, (ω t).2)

/-- `infoMdpObsBeliefActionSeq` is Borel measurable on `InfoMdpSampleSpace`. -/
theorem measurable_infoMdpObsBeliefActionSeq :
    Measurable (infoMdpObsBeliefActionSeq (𝒰 := 𝒰) Part) :=
  measurable_pi_iff.mpr fun t ↦
    (InfoSpace.measurable_obsIndex.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      ((InfoSpace.measurable_belief.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_snd.comp (measurable_pi_apply t)))

/-- `pomdpObsBeliefActionSeq` is Borel measurable on `PomdpSampleSpace`. -/
theorem measurable_pomdpObsBeliefActionSeq (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) :
    Measurable (pomdpObsBeliefActionSeq (𝒰 := 𝒰) Part G hG ν_η ν_ε Z μ₀) :=
  (measurable_infoMdpObsBeliefActionSeq Part).comp
    (measurable_pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀)

/-- Forward policy trajectory-law equivalence: under $\pi_o$ and $\boldsymbol{\gamma} =
\pi_o \circ \boldsymbol{\Lambda}$, the induced joint laws of $(Y_t, \pi_t, U_t)_{t \ge 0}$
coincide. -/
theorem pomdp_information_equivalence_law_obsToInfo
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
      (pomdpObsBeliefActionSeq Part G hG ν_η ν_ε Z μ₀) =
      (infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o)).map (infoMdpObsBeliefActionSeq Part) := by
  have hcomp : pomdpObsBeliefActionSeq (𝒰 := 𝒰) Part G hG ν_η ν_ε Z μ₀ =
      infoMdpObsBeliefActionSeq Part ∘ pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀ := rfl
  rw [hcomp, ← Measure.map_map (measurable_infoMdpObsBeliefActionSeq Part)
      (measurable_pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀),
    map_pomdpToInfoMdpTraj_eq_infoMdpTrajMeasure]

/-- Reverse policy trajectory-law equivalence: under $\boldsymbol{\gamma}$ and $\pi_o =
\boldsymbol{\gamma} \circ \boldsymbol{\Gamma}$, the induced joint laws of
$(Y_t, \pi_t, U_t)_{t \ge 0}$ coincide. -/
theorem pomdp_information_equivalence_law_infoToObs
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰) :
    (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀
      (infoToObsPolicyRaw Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ)).map
        (pomdpObsBeliefActionSeq Part G hG ν_η ν_ε Z μ₀) =
      (infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ).map
        (infoMdpObsBeliefActionSeq Part) := by
  rw [pomdp_information_equivalence_law_obsToInfo,
    infoMdpTrajMeasure_obsToInfoPolicyRaw_infoToObsPolicyRaw]

/-- Stage-$t$ expected cost equality between `pomdpTrajMeasure` and `infoMdpTrajMeasure`. -/
theorem integral_stageCost_pomdpTrajMeasure_eq_infoMdpTrajMeasure
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (t : ℕ)
    (hc_int : Integrable (fun ω ↦ c (pomdpState G t ω, pomdpAction t ω))
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)) :
    Integrable (fun ω ↦ filteredCost c (infoMdpState t ω) (infoMdpAction t ω))
      (infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ (obsToInfoPolicyRaw π_o)) ∧
    ∫ ω, c (pomdpState G t ω, pomdpAction t ω)
      ∂(pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o) =
      ∫ ω, filteredCost c (infoMdpState t ω) (infoMdpAction t ω)
        ∂(infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ (obsToInfoPolicyRaw π_o)) := by
  let P_o := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  let H := sampleObsHistory Part (pomdpState G) pomdpAction t
  have hm_H := measurable_sampleObsHistory Part (measurable_pomdpState hG)
    measurable_pomdpAction t
  have hm_hu : Measurable fun ω ↦ (H ω, pomdpAction t ω) := hm_H.prodMk (measurable_pomdpAction t)
  have hm_pair : Measurable fun ω ↦ ((H ω, pomdpAction t ω), pomdpState G t ω) :=
    hm_hu.prodMk (measurable_pomdpState hG t)
  have : IsProbabilityMeasure (P_o.map fun ω ↦ (H ω, pomdpAction t ω)) :=
    ⟨by rw [Measure.map_apply hm_hu MeasurableSet.univ]; simp⟩
  let κ_bel : Kernel (ObsHistorySpace Part 𝒰 t × 𝒰) 𝒳 :=
    (obsBeliefKernel Part Q Z μ₀ t).comap Prod.fst measurable_fst
  have hdis1 := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).1
  have hdis2 := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).2.1
  rw [← hdis1] at hdis2
  let Ψ : (ObsHistorySpace Part 𝒰 t × 𝒰) × 𝒳 → ℝ := fun q ↦ c (q.2, q.1.2)
  have hΨ : Measurable Ψ := hc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hProdInt : Integrable Ψ ((P_o.map fun ω ↦ (H ω, pomdpAction t ω)) ⊗ₘ κ_bel) := by
    rw [show κ_bel = _ from rfl, ← hdis2]
    exact (integrable_map_measure hΨ.aestronglyMeasurable hm_pair.aemeasurable).mpr hc_int
  have hNormInt := (Measure.integrable_compProd_iff hΨ.aestronglyMeasurable).mp hProdInt |>.2
  have hg_meas : Measurable fun hu : ObsHistorySpace Part 𝒰 t × 𝒰 ↦
      filteredCost c (obsToInfoHistoryCurrent Part Q Z μ₀ t hu.1) hu.2 :=
    (measurable_uncurry_filteredCost hc).comp
      (((measurable_obsToInfoHistoryCurrent Part Q Z μ₀ t).comp measurable_fst).prodMk
        measurable_snd)
  have hm_traj := measurable_pomdpToInfoMdpTraj (𝒰 := 𝒰) Part G hG ν_η ν_ε Z μ₀
  have hpush := map_pomdpToInfoMdpTraj_eq_infoMdpTrajMeasure Part G hG ν_η ν_ε Z μ₀ π_o
  have hm_IA : Measurable fun ω : InfoMdpSampleSpace Part 𝒰 ↦
      filteredCost c (infoMdpState t ω) (infoMdpAction t ω) :=
    (measurable_uncurry_filteredCost hc).comp
      ((measurable_infoMdpState Part t).prodMk (measurable_infoMdpAction Part t))
  have hg_int_hu : Integrable (fun hu : ObsHistorySpace Part 𝒰 t × 𝒰 ↦
      filteredCost c (obsToInfoHistoryCurrent Part Q Z μ₀ t hu.1) hu.2)
      (P_o.map fun ω ↦ (H ω, pomdpAction t ω)) :=
    ⟨hg_meas.aestronglyMeasurable, hNormInt.hasFiniteIntegral.mono' (ae_of_all _ fun hu ↦ by
      rw [filteredCost_apply]; exact norm_integral_le_integral_norm _)⟩
  refine ⟨?_, ?_⟩
  · rw [← hpush, integrable_map_measure hm_IA.aestronglyMeasurable hm_traj.aemeasurable]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hm_hu.aemeasurable).mp hg_int_hu
  · rw [← integral_map hm_pair.aemeasurable hΨ.aestronglyMeasurable, hdis2,
      Measure.integral_compProd hProdInt,
      show (fun hu : ObsHistorySpace Part 𝒰 t × 𝒰 ↦ ∫ x, Ψ (hu, x) ∂κ_bel hu) =
        fun hu ↦ filteredCost c (obsToInfoHistoryCurrent Part Q Z μ₀ t hu.1) hu.2 from
          funext fun _ ↦ rfl,
      integral_map hm_hu.aemeasurable hg_meas.aestronglyMeasurable, ← hpush,
      integral_map hm_traj.aemeasurable hm_IA.aestronglyMeasurable]
    rfl

private theorem integral_finset_sum_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ t ∈ s, Integrable (f t) P) :
    Integrable (fun ω ↦ ∑ t ∈ s, f t ω) P ∧
      ∫ ω, (∑ t ∈ s, f t ω) ∂P = ∑ t ∈ s, ∫ ω, f t ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)
    simp_rw [Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add ih_int,
      by rw [integral_add (hf a (Finset.mem_insert_self a s)) ih_int, ih_eq]⟩

/-- Finite-horizon total expected cost $J_N(\pi_o) = \mathbb{E}_{\mu_0}^{\pi_o}[\sum_{t=0}^{N-1}
c(X_t, U_t)]$ for the POMDP. -/
noncomputable def pomdpFiniteHorizonCost (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) (c : 𝒳 × 𝒰 → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range N, c (pomdpState G t ω, pomdpAction t ω))
    ∂(pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)

/-- Finite-horizon total expected cost $\tilde{J}_N(\boldsymbol{\gamma}) =
\mathbb{E}_{I_0}^{\boldsymbol{\gamma}}[\sum_{t=0}^{N-1} g(I_t, U_t)]$ for the information-state
MDP. -/
noncomputable def infoMdpFiniteHorizonCost (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰)
    (c : 𝒳 × 𝒰 → ℝ) (N : ℕ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.range N, filteredCost c (infoMdpState t ω) (infoMdpAction t ω))
    ∂(infoMdpTrajMeasure Part Q Z μ₀ γ)

/-- Finite-horizon expected cost equivalence $J_N(\pi_o) = \tilde{J}_N(\pi_o \circ
\boldsymbol{\Lambda})$ for stage-wise integrable Borel stage costs. -/
theorem pomdpFiniteHorizonCost_eq_infoMdpFiniteHorizonCost
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (N : ℕ)
    (hc_int : ∀ t < N, Integrable (fun ω ↦ c (pomdpState G t ω, pomdpAction t ω))
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)) :
    pomdpFiniteHorizonCost Part G hG ν_η ν_ε μ₀ π_o c N =
      infoMdpFiniteHorizonCost Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o) c N := by
  have hst := fun t (ht : t ∈ Finset.range N) ↦
    integral_stageCost_pomdpTrajMeasure_eq_infoMdpTrajMeasure Part G hG ν_η ν_ε Z μ₀ π_o hc t
      (hc_int t (Finset.mem_range.mp ht))
  dsimp only [pomdpFiniteHorizonCost, infoMdpFiniteHorizonCost]
  rw [(integral_finset_sum_real _ (Finset.range N) _ fun t ht ↦
      hc_int t (Finset.mem_range.mp ht)).2,
    (integral_finset_sum_real _ (Finset.range N) _ fun t ht ↦ (hst t ht).1).2]
  exact Finset.sum_congr rfl fun t ht ↦ (hst t ht).2

/-- Infinite-horizon $\alpha$-discounted expected cost $V_\alpha(\pi_o) =
\mathbb{E}_{\mu_0}^{\pi_o}[\sum_{t=0}^\infty \alpha^t c(X_t, U_t)]$ for the POMDP. -/
noncomputable def pomdpDiscountedCost (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) (c : 𝒳 × 𝒰 → ℝ) (α : ℝ) : ℝ :=
  ∫ ω, (∑' t : ℕ, α ^ t * c (pomdpState G t ω, pomdpAction t ω))
    ∂(pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)

/-- Infinite-horizon $\alpha$-discounted expected cost $\tilde{V}_\alpha(\boldsymbol{\gamma}) =
\mathbb{E}_{I_0}^{\boldsymbol{\gamma}}[\sum_{t=0}^\infty \alpha^t g(I_t, U_t)]$ for the
information-state MDP. -/
noncomputable def infoMdpDiscountedCost (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰)
    (c : 𝒳 × 𝒰 → ℝ) (α : ℝ) : ℝ :=
  ∫ ω, (∑' t : ℕ, α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω))
    ∂(infoMdpTrajMeasure Part Q Z μ₀ γ)

/-- Extended-nonnegative $\alpha$-discounted expected cost for nonnegative stage costs in the
POMDP. -/
noncomputable def pomdpDiscountedLIntegral (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) (c : 𝒳 × 𝒰 → ℝ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (∑' t : ℕ, ENNReal.ofReal (α ^ t * c (pomdpState G t ω, pomdpAction t ω)))
    ∂(pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)

/-- Extended-nonnegative $\alpha$-discounted expected cost for the information-state MDP. -/
noncomputable def infoMdpDiscountedLIntegral (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (γ : InfoPolicy Part 𝒰)
    (c : 𝒳 × 𝒰 → ℝ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (∑' t : ℕ, ENNReal.ofReal (α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω)))
    ∂(infoMdpTrajMeasure Part Q Z μ₀ γ)

/-- Infinite-horizon $\alpha$-discounted expected cost equivalence
$V_\alpha(\pi_o) = \tilde{V}_\alpha(\pi_o \circ \boldsymbol{\Lambda})$ under summable stage-wise
$L^1$ norms. -/
theorem pomdpDiscountedCost_eq_infoMdpDiscountedCost_of_summable_norm
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    {α : ℝ} (hα : 0 ≤ α)
    (hc_int : ∀ t : ℕ, Integrable (fun ω ↦ c (pomdpState G t ω, pomdpAction t ω))
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o))
    (h_summ : Summable fun t : ℕ ↦
      ∫ ω, ‖α ^ t * c (pomdpState G t ω, pomdpAction t ω)‖
        ∂(pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)) :
    pomdpDiscountedCost Part G hG ν_η ν_ε μ₀ π_o c α =
      infoMdpDiscountedCost Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o) c α := by
  let P_o := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let P_I := infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ (obsToInfoPolicyRaw π_o)
  have hstep : ∀ t : ℕ,
      Integrable (fun ω ↦ α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω)) P_I ∧
      ∫ ω, α ^ t * c (pomdpState G t ω, pomdpAction t ω) ∂P_o =
        ∫ ω, α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω) ∂P_I := fun t ↦ by
    have h1 := integral_stageCost_pomdpTrajMeasure_eq_infoMdpTrajMeasure
      Part G hG ν_η ν_ε Z μ₀ π_o hc t (hc_int t)
    exact ⟨h1.1.const_mul (α ^ t), by rw [integral_const_mul, integral_const_mul, h1.2]⟩
  have h_summ_I : Summable fun t : ℕ ↦
      ∫ ω, ‖α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω)‖ ∂P_I := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      h_summ
    have h2 := integral_stageCost_pomdpTrajMeasure_eq_infoMdpTrajMeasure
      Part G hG ν_η ν_ε Z μ₀ π_o (c := fun p ↦ α ^ t * |c p|) (measurable_const.mul hc.norm) t
      ((hc_int t).norm.const_mul (α ^ t))
    have hpt : ∀ ω : InfoMdpSampleSpace Part 𝒰,
        ‖α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω)‖ ≤
          filteredCost (fun p ↦ α ^ t * |c p|) (infoMdpState t ω) (infoMdpAction t ω) :=
      fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα t), filteredCost_apply,
          filteredCost_apply, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα t)
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := ((infoMdpState t ω).belief : Measure 𝒳)) (fun x ↦ c (x, infoMdpAction t ω))
    exact (integral_mono (hstep t).1.norm h2.1 hpt).trans_eq
      (by rw [← h2.2]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα t)])
  dsimp only [pomdpDiscountedCost, infoMdpDiscountedCost]
  rw [← integral_tsum_of_summable_integral_norm (fun t ↦ (hc_int t).const_mul (α ^ t)) h_summ,
    ← integral_tsum_of_summable_integral_norm (fun t ↦ (hstep t).1) h_summ_I]
  exact tsum_congr fun t ↦ (hstep t).2

/-- Infinite-horizon $\alpha$-discounted expected cost equivalence for bounded Borel stage costs
and discount factor $\alpha \in (0, 1)$. -/
theorem pomdpDiscountedCost_eq_infoMdpDiscountedCost_bdd
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_bdd : ∃ C_c : ℝ, ∀ x u, |c (x, u)| ≤ C_c) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    pomdpDiscountedCost Part G hG ν_η ν_ε μ₀ π_o c α =
      infoMdpDiscountedCost Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o) c α := by
  obtain ⟨C_c, hC⟩ := hc_bdd
  let P_o := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  have hc_int : ∀ t : ℕ, Integrable (fun ω ↦ c (pomdpState G t ω, pomdpAction t ω)) P_o := fun t ↦
    Integrable.of_bound
      (hc.comp ((measurable_pomdpState hG t).prodMk
        (measurable_pomdpAction t))).aestronglyMeasurable
      (max C_c 0) (ae_of_all _ fun _ ↦ (hC _ _).trans (le_max_left C_c 0))
  refine pomdpDiscountedCost_eq_infoMdpDiscountedCost_of_summable_norm
    Part G hG ν_η ν_ε Z μ₀ π_o hc hα0.le hc_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      ((summable_geometric_of_lt_one hα0.le hα1).mul_left (max C_c 0)))
  calc ∫ ω, ‖α ^ t * c (pomdpState G t ω, pomdpAction t ω)‖ ∂P_o
      ≤ ∫ _ : PomdpSampleSpace 𝒳 𝒰 E V, max C_c 0 * α ^ t ∂P_o :=
        integral_mono ((hc_int t).const_mul (α ^ t)).norm (integrable_const _) fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα0.le t), mul_comm]
          exact mul_le_mul_of_nonneg_right ((hC _ _).trans (le_max_left C_c 0))
            (pow_nonneg hα0.le t)
    _ = max C_c 0 * α ^ t := by simp

/-- Monotone convergence equivalence of extended-nonnegative $\alpha$-discounted expected costs
for nonnegative stage-wise integrable Borel stage costs. -/
theorem pomdpDiscountedLIntegral_eq_infoMdpDiscountedLIntegral_nonneg
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_nonneg : ∀ x u, 0 ≤ c (x, u)) {α : ℝ} (hα : 0 ≤ α)
    (hc_int : ∀ t : ℕ, Integrable (fun ω ↦ c (pomdpState G t ω, pomdpAction t ω))
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o)) :
    pomdpDiscountedLIntegral Part G hG ν_η ν_ε μ₀ π_o c α =
      infoMdpDiscountedLIntegral Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o) c α := by
  let P_o := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  let Q := stateKernel G hG ν_η ν_ε
  have hm_o : ∀ t : ℕ, Measurable fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦
      ENNReal.ofReal (α ^ t * c (pomdpState G t ω, pomdpAction t ω)) := fun t ↦
    (measurable_const.mul (hc.comp ((measurable_pomdpState hG t).prodMk
      (measurable_pomdpAction t)))).ennreal_ofReal
  have hm_I : ∀ t : ℕ, Measurable fun ω : InfoMdpSampleSpace Part 𝒰 ↦
      ENNReal.ofReal (α ^ t * filteredCost c (infoMdpState t ω) (infoMdpAction t ω)) := fun t ↦
    (measurable_const.mul ((measurable_uncurry_filteredCost hc).comp
      ((measurable_infoMdpState Part t).prodMk (measurable_infoMdpAction Part t)))).ennreal_ofReal
  dsimp only [pomdpDiscountedLIntegral, infoMdpDiscountedLIntegral]
  rw [lintegral_tsum (fun t ↦ (hm_o t).aemeasurable),
    lintegral_tsum (fun t ↦ (hm_I t).aemeasurable)]
  refine tsum_congr fun t ↦ ?_
  let H := sampleObsHistory Part (pomdpState G) pomdpAction t
  have hm_H := measurable_sampleObsHistory Part (measurable_pomdpState hG) measurable_pomdpAction t
  have hm_hu : Measurable fun ω ↦ (H ω, pomdpAction t ω) := hm_H.prodMk (measurable_pomdpAction t)
  have hm_pair : Measurable fun ω ↦ ((H ω, pomdpAction t ω), pomdpState G t ω) :=
    hm_hu.prodMk (measurable_pomdpState hG t)
  have : IsProbabilityMeasure (P_o.map fun ω ↦ (H ω, pomdpAction t ω)) := isProbMap _ hm_hu
  let κ_bel : Kernel (ObsHistorySpace Part 𝒰 t × 𝒰) 𝒳 :=
    (obsBeliefKernel Part Q Z μ₀ t).comap Prod.fst measurable_fst
  have hdis1 := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).1
  have hdis2 := (pomdpTrajMeasure_disintegration Part G hG ν_η ν_ε Z μ₀ π_o t).2.1
  rw [← hdis1] at hdis2
  let Ψ : (ObsHistorySpace Part 𝒰 t × 𝒰) × 𝒳 → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (α ^ t * c (q.2, q.1.2))
  have hΨ : Measurable Ψ :=
    (measurable_const.mul (hc.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst)))).ennreal_ofReal
  let Ψ_real : (ObsHistorySpace Part 𝒰 t × 𝒰) × 𝒳 → ℝ := fun q ↦ c (q.2, q.1.2)
  have hΨ_real : Measurable Ψ_real :=
    hc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hProdInt : Integrable Ψ_real ((P_o.map fun ω ↦ (H ω, pomdpAction t ω)) ⊗ₘ κ_bel) := by
    rw [show κ_bel = _ from rfl, ← hdis2]
    exact (integrable_map_measure hΨ_real.aestronglyMeasurable hm_pair.aemeasurable).mpr (hc_int t)
  have hae_int_x := (Measure.integrable_compProd_iff hΨ_real.aestronglyMeasurable).mp hProdInt |>.1
  have hinner_ae : (fun hu : ObsHistorySpace Part 𝒰 t × 𝒰 ↦ ∫⁻ x, Ψ (hu, x) ∂κ_bel hu)
      =ᵐ[P_o.map fun ω ↦ (H ω, pomdpAction t ω)] fun hu ↦ ENNReal.ofReal
        (α ^ t * filteredCost c (obsToInfoHistoryCurrent Part Q Z μ₀ t hu.1) hu.2) := by
    refine hae_int_x.mono fun hu hhu ↦ ?_
    have h1 := ofReal_integral_eq_lintegral_ofReal (hhu.const_mul (α ^ t))
      (ae_of_all _ fun x ↦ mul_nonneg (pow_nonneg hα t) (hc_nonneg x hu.2))
    rw [integral_const_mul] at h1; exact h1.symm
  have hm_g_hu : Measurable fun hu : ObsHistorySpace Part 𝒰 t × 𝒰 ↦
      ENNReal.ofReal (α ^ t * filteredCost c (obsToInfoHistoryCurrent Part Q Z μ₀ t hu.1) hu.2) :=
    (measurable_const.mul ((measurable_uncurry_filteredCost hc).comp
      (((measurable_obsToInfoHistoryCurrent Part Q Z μ₀ t).comp measurable_fst).prodMk
        measurable_snd))).ennreal_ofReal
  rw [← lintegral_map hΨ hm_pair, hdis2, Measure.lintegral_compProd hΨ,
    lintegral_congr_ae hinner_ae, lintegral_map hm_g_hu hm_hu,
    ← map_pomdpToInfoMdpTraj_eq_infoMdpTrajMeasure Part G hG ν_η ν_ε Z μ₀ π_o,
    lintegral_map (hm_I t) (measurable_pomdpToInfoMdpTraj Part G hG ν_η ν_ε Z μ₀)]; rfl

/-- Real-valued infinite-horizon $\alpha$-discounted expected cost equivalence for nonnegative
stage costs with finite extended-nonnegative discounted expectation. -/
theorem pomdpDiscountedCost_eq_infoMdpDiscountedCost_nonneg
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (π_o : ObsPolicy Part 𝒰) {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c)
    (hc_nonneg : ∀ x u, 0 ≤ c (x, u)) {α : ℝ} (hα : 0 ≤ α)
    (hc_int : ∀ t : ℕ, Integrable (fun ω ↦ c (pomdpState G t ω, pomdpAction t ω))
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o))
    (hfin : pomdpDiscountedLIntegral Part G hG ν_η ν_ε μ₀ π_o c α ≠ ⊤) :
    pomdpDiscountedCost Part G hG ν_η ν_ε μ₀ π_o c α =
      infoMdpDiscountedCost Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o) c α := by
  let P_o := pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o
  have hm_o : ∀ t : ℕ, Measurable fun ω : PomdpSampleSpace 𝒳 𝒰 E V ↦
      ENNReal.ofReal (α ^ t * c (pomdpState G t ω, pomdpAction t ω)) := fun t ↦
    (measurable_const.mul (hc.comp ((measurable_pomdpState hG t).prodMk
      (measurable_pomdpAction t)))).ennreal_ofReal
  have htsum_ne : (∑' t : ℕ, ENNReal.ofReal
      (∫ ω, ‖α ^ t * c (pomdpState G t ω, pomdpAction t ω)‖ ∂P_o)) ≠ ⊤ := by
    have hterm : ∀ t : ℕ, ENNReal.ofReal
        (∫ ω, ‖α ^ t * c (pomdpState G t ω, pomdpAction t ω)‖ ∂P_o) =
        ∫⁻ ω, ENNReal.ofReal (α ^ t * c (pomdpState G t ω, pomdpAction t ω)) ∂P_o := fun t ↦ by
      have hnn : ∀ ω, 0 ≤ α ^ t * c (pomdpState G t ω, pomdpAction t ω) :=
        fun _ ↦ mul_nonneg (pow_nonneg hα t) (hc_nonneg _ _)
      simp_rw [Real.norm_of_nonneg (hnn _)]
      exact ofReal_integral_eq_lintegral_ofReal ((hc_int t).const_mul (α ^ t)) (ae_of_all _ hnn)
    simp_rw [hterm, ← lintegral_tsum fun t ↦ (hm_o t).aemeasurable]
    exact hfin
  exact pomdpDiscountedCost_eq_infoMdpDiscountedCost_of_summable_norm Part G hG ν_η ν_ε Z μ₀ π_o
    hc hα hc_int (ENNReal.summable_toReal htsum_ne |>.congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _))

private theorem sInf_range_eq_of_policy_equiv [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) [IsProbabilityMeasure ν_η]
    (ν_ε : Measure V) [IsProbabilityMeasure ν_ε] (Z : ZeroMassBranchReference Part)
    (μ₀ : ProbabilityMeasure 𝒳) (admissibleActions : 𝒳 → Set 𝒰)
    [hγ₀ : Nonempty (AdmissibleInfoPolicy Part 𝒰 admissibleActions)]
    (J_o : ObsPolicy Part 𝒰 → ℝ) (J_I : InfoPolicy Part 𝒰 → ℝ)
    (heq : ∀ π_o : ObsPolicy Part 𝒰, J_o π_o = J_I (obsToInfoPolicyRaw π_o))
    (hinv : ∀ γ : InfoPolicy Part 𝒰,
      J_I (obsToInfoPolicyRaw (infoToObsPolicyRaw Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ)) = J_I γ)
    (hext : ∀ (π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀ (stateKernel G hG ν_η ν_ε) Z)
      (γ₀ : AdmissibleInfoPolicy Part 𝒰 admissibleActions),
      J_I (obsToInfoPolicy Part (stateKernel G hG ν_η ν_ε) Z μ₀ π_o γ₀).toInfoPolicy =
        J_I (obsToInfoPolicyRaw π_o.toObsPolicy)) :
    sInf (Set.range fun π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀
        (stateKernel G hG ν_η ν_ε) Z ↦ J_o π_o.toObsPolicy) =
      sInf (Set.range fun γ : AdmissibleInfoPolicy Part 𝒰 admissibleActions ↦
        J_I γ.toInfoPolicy) := by
  obtain ⟨γ₀⟩ := hγ₀
  let Q := stateKernel G hG ν_η ν_ε
  refine congrArg sInf (Set.ext fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨π_o, rfl⟩
    exact ⟨obsToInfoPolicy Part Q Z μ₀ π_o γ₀, by dsimp only; rw [heq, hext]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨infoToObsPolicy Part Q Z μ₀ γ, by dsimp only; rw [heq]; exact hinv γ.toInfoPolicy⟩

/-- Optimal finite-horizon value $J_N^*(\mu_0) = \inf_{\pi_o \in \Pi^{\mathrm{o}}} J_N(\pi_o)$
for the POMDP. -/
noncomputable def optimalPomdpFiniteHorizonValue (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (admissibleActions : 𝒳 → Set 𝒰) (c : 𝒳 × 𝒰 → ℝ) (N : ℕ) : ℝ :=
  sInf (Set.range fun π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀
      (stateKernel G hG ν_η ν_ε) Z ↦
    pomdpFiniteHorizonCost Part G hG ν_η ν_ε μ₀ π_o.toObsPolicy c N)

/-- Optimal finite-horizon value $\tilde{J}_N^*(\mu_0) = \inf_{\boldsymbol{\gamma} \in
\Pi^{\mathrm{I}}} \tilde{J}_N(\boldsymbol{\gamma})$ for the information-state MDP. -/
noncomputable def optimalInfoMdpFiniteHorizonValue (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (admissibleActions : 𝒳 → Set 𝒰) (c : 𝒳 × 𝒰 → ℝ) (N : ℕ) : ℝ :=
  sInf (Set.range fun γ : AdmissibleInfoPolicy Part 𝒰 admissibleActions ↦
    infoMdpFiniteHorizonCost Part Q Z μ₀ γ.toInfoPolicy c N)

/-- Optimal finite-horizon value equivalence $J_N^*(\mu_0) = \tilde{J}_N^*(\mu_0)$ across
admissible policy classes. -/
theorem optimalPomdpFiniteHorizonValue_eq_optimalInfoMdpFiniteHorizonValue
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰] (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (admissibleActions : 𝒳 → Set 𝒰)
    [Nonempty (AdmissibleInfoPolicy Part 𝒰 admissibleActions)]
    {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c) (hc_bdd : ∃ C_c : ℝ, ∀ x u, |c (x, u)| ≤ C_c) (N : ℕ) :
    optimalPomdpFiniteHorizonValue Part G hG ν_η ν_ε Z μ₀ admissibleActions c N =
      optimalInfoMdpFiniteHorizonValue Part (stateKernel G hG ν_η ν_ε) Z μ₀
        admissibleActions c N := by
  obtain ⟨C_c, hC⟩ := hc_bdd
  exact sInf_range_eq_of_policy_equiv Part G hG ν_η ν_ε Z μ₀ admissibleActions
    (fun π_o ↦ pomdpFiniteHorizonCost Part G hG ν_η ν_ε μ₀ π_o c N)
    (fun γ ↦ infoMdpFiniteHorizonCost Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ c N)
    (fun π_o ↦ pomdpFiniteHorizonCost_eq_infoMdpFiniteHorizonCost Part G hG ν_η ν_ε Z μ₀ π_o hc N
      fun t _ ↦ Integrable.of_bound
        (hc.comp ((measurable_pomdpState hG t).prodMk
          (measurable_pomdpAction t))).aestronglyMeasurable
        (max C_c 0) (ae_of_all _ fun _ ↦ (hC _ _).trans (le_max_left C_c 0)))
    (fun γ ↦ by
      dsimp only [infoMdpFiniteHorizonCost]
      rw [infoMdpTrajMeasure_obsToInfoPolicyRaw_infoToObsPolicyRaw])
    (fun π_o γ₀ ↦ by
      dsimp only [infoMdpFiniteHorizonCost]; rw [infoMdpTrajMeasure_obsToInfoPolicy_eq])

/-- Optimal $\alpha$-discounted value $V_\alpha^*(\mu_0) = \inf_{\pi_o \in \Pi^{\mathrm{o}}}
V_\alpha(\pi_o)$ for the POMDP. -/
noncomputable def optimalPomdpDiscountedValue (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (admissibleActions : 𝒳 → Set 𝒰) (c : 𝒳 × 𝒰 → ℝ) (α : ℝ) : ℝ :=
  sInf (Set.range fun π_o : AdmissibleObsPolicy Part 𝒰 admissibleActions μ₀
      (stateKernel G hG ν_η ν_ε) Z ↦
    pomdpDiscountedCost Part G hG ν_η ν_ε μ₀ π_o.toObsPolicy c α)

/-- Optimal $\alpha$-discounted value $\tilde{V}_\alpha^*(\mu_0) = \inf_{\boldsymbol{\gamma} \in
\Pi^{\mathrm{I}}} \tilde{V}_\alpha(\boldsymbol{\gamma})$ for the information-state MDP. -/
noncomputable def optimalInfoMdpDiscountedValue (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳)
    (admissibleActions : 𝒳 → Set 𝒰) (c : 𝒳 × 𝒰 → ℝ) (α : ℝ) : ℝ :=
  sInf (Set.range fun γ : AdmissibleInfoPolicy Part 𝒰 admissibleActions ↦
    infoMdpDiscountedCost Part Q Z μ₀ γ.toInfoPolicy c α)

/-- Optimal infinite-horizon $\alpha$-discounted value equivalence
$V_\alpha^*(\mu_0) = \tilde{V}_\alpha^*(\mu_0)$ across admissible policy classes. -/
theorem optimalPomdpDiscountedValue_eq_optimalInfoMdpDiscountedValue
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰] (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (admissibleActions : 𝒳 → Set 𝒰)
    [Nonempty (AdmissibleInfoPolicy Part 𝒰 admissibleActions)]
    {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c) (hc_bdd : ∃ C_c : ℝ, ∀ x u, |c (x, u)| ≤ C_c)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    optimalPomdpDiscountedValue Part G hG ν_η ν_ε Z μ₀ admissibleActions c α =
      optimalInfoMdpDiscountedValue Part (stateKernel G hG ν_η ν_ε) Z μ₀ admissibleActions c α :=
  sInf_range_eq_of_policy_equiv Part G hG ν_η ν_ε Z μ₀ admissibleActions
    (fun π_o ↦ pomdpDiscountedCost Part G hG ν_η ν_ε μ₀ π_o c α)
    (fun γ ↦ infoMdpDiscountedCost Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ c α)
    (fun π_o ↦ pomdpDiscountedCost_eq_infoMdpDiscountedCost_bdd Part G hG ν_η ν_ε Z μ₀ π_o hc
      hc_bdd hα0 hα1)
    (fun γ ↦ by
      dsimp only [infoMdpDiscountedCost]
      rw [infoMdpTrajMeasure_obsToInfoPolicyRaw_infoToObsPolicyRaw])
    (fun π_o γ₀ ↦ by
      dsimp only [infoMdpDiscountedCost]; rw [infoMdpTrajMeasure_obsToInfoPolicy_eq])

/-- Consolidated equivalence between the partially observable Markov decision process and the
completely observable information-state MDP across (i) joint observation–belief–action trajectory
laws, (ii) finite-horizon expected costs, (iii) infinite-horizon $\alpha$-discounted expected
costs, and (iv) optimal finite-horizon and discounted values. -/
theorem pomdp_information_equivalence
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒰] (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) [IsProbabilityMeasure ν_η] (ν_ε : Measure V) [IsProbabilityMeasure ν_ε]
    (Z : ZeroMassBranchReference Part) (μ₀ : ProbabilityMeasure 𝒳) (admissibleActions : 𝒳 → Set 𝒰)
    [Nonempty (AdmissibleInfoPolicy Part 𝒰 admissibleActions)]
    {c : 𝒳 × 𝒰 → ℝ} (hc : Measurable c) (hc_bdd : ∃ C_c : ℝ, ∀ x u, |c (x, u)| ≤ C_c) :
    (∀ π_o : ObsPolicy Part 𝒰,
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀ π_o).map
        (pomdpObsBeliefActionSeq Part G hG ν_η ν_ε Z μ₀) =
        (infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ (obsToInfoPolicyRaw π_o)).map
          (infoMdpObsBeliefActionSeq Part)) ∧
    (∀ γ : InfoPolicy Part 𝒰,
      (pomdpTrajMeasure Part G hG ν_η ν_ε μ₀
        (infoToObsPolicyRaw Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ)).map
          (pomdpObsBeliefActionSeq Part G hG ν_η ν_ε Z μ₀) =
        (infoMdpTrajMeasure Part (stateKernel G hG ν_η ν_ε) Z μ₀ γ).map
          (infoMdpObsBeliefActionSeq Part)) ∧
    (∀ (π_o : ObsPolicy Part 𝒰) (N : ℕ), pomdpFiniteHorizonCost Part G hG ν_η ν_ε μ₀ π_o c N =
      infoMdpFiniteHorizonCost Part (stateKernel G hG ν_η ν_ε) Z μ₀
        (obsToInfoPolicyRaw π_o) c N) ∧
    (∀ (π_o : ObsPolicy Part 𝒰) {α : ℝ}, 0 < α → α < 1 →
      pomdpDiscountedCost Part G hG ν_η ν_ε μ₀ π_o c α =
        infoMdpDiscountedCost Part (stateKernel G hG ν_η ν_ε) Z μ₀
          (obsToInfoPolicyRaw π_o) c α) ∧
    (∀ N : ℕ, optimalPomdpFiniteHorizonValue Part G hG ν_η ν_ε Z μ₀ admissibleActions c N =
      optimalInfoMdpFiniteHorizonValue Part (stateKernel G hG ν_η ν_ε) Z μ₀
        admissibleActions c N) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 →
      optimalPomdpDiscountedValue Part G hG ν_η ν_ε Z μ₀ admissibleActions c α =
        optimalInfoMdpDiscountedValue Part (stateKernel G hG ν_η ν_ε) Z μ₀
          admissibleActions c α) := by
  have ⟨C_c, hC⟩ := hc_bdd
  exact ⟨pomdp_information_equivalence_law_obsToInfo Part G hG ν_η ν_ε Z μ₀,
    pomdp_information_equivalence_law_infoToObs Part G hG ν_η ν_ε Z μ₀,
    fun π_o N ↦ pomdpFiniteHorizonCost_eq_infoMdpFiniteHorizonCost Part G hG ν_η ν_ε Z μ₀ π_o hc N
      fun t _ ↦ Integrable.of_bound
        (hc.comp ((measurable_pomdpState hG t).prodMk
          (measurable_pomdpAction t))).aestronglyMeasurable
        (max C_c 0) (ae_of_all _ fun _ ↦ (hC _ _).trans (le_max_left C_c 0)),
    fun π_o {α} hα0 hα1 ↦ pomdpDiscountedCost_eq_infoMdpDiscountedCost_bdd Part G hG ν_η ν_ε Z μ₀
      π_o hc hc_bdd hα0 hα1,
    optimalPomdpFiniteHorizonValue_eq_optimalInfoMdpFiniteHorizonValue Part G hG ν_η ν_ε Z μ₀
      admissibleActions hc hc_bdd,
    fun {α} hα0 hα1 ↦ optimalPomdpDiscountedValue_eq_optimalInfoMdpDiscountedValue Part G hG ν_η
      ν_ε Z μ₀ admissibleActions hc hc_bdd hα0 hα1⟩

end PomdpInformationEquivalence

end Papers.arxiv_2608_13825
