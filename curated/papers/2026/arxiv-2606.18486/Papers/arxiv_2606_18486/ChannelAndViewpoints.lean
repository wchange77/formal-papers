module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Rendering
   Separoid Information: Rate-Distortion Reconstruction of Convex Apartness Scenes",
   arXiv:2606.18486 (v1), https://arxiv.org/abs/2606.18486v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18486.Separoid
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import PaperLib.Geometry.Convex.PlanarSupport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Visual Channel Bounds, Submodular Viewpoint Selection, and Circle-Arc Stabbing

Formalizes Sections 4, 8, and 9 (`sec:channel`, `sec:viewpoint`, `sec:experiments`) of
*Rendering Separoid Information: Rate--Distortion Reconstruction of Convex Apartness Scenes*
(`arXiv:2606.18486v1`) under standard Lean axioms:

1. **Variational mutual-information lower bound (`eq:mibound`) and normalized information score
   (`eq:infoscore`)**: Barber--Agakov decoder cross-entropy lower bound on `mutualInfoRV Z Y P`
   and `[0, 1]` normalization `normalizedInfoScore`.
2. **Pipeline data-processing inequality (`eq:dpi`) and binary Fano error floor
   (`sec:experiments`)**: Markov-chain contraction
   `I(S_rv; S_hat) ≤ I(S_rv; Y) ≤ I(S_rv; V) ≤ H(S_rv)` along `S_rv → V → Y → S_hat`, and Fano's
   binary entropy upper bound on `condEntropyRVReal σ Y_rv P`.
3. **Submodular viewpoint coverage and `(1 - 1/e)` greedy guarantee (`sec:viewpoint`,
   `sec:experiments`)**: geometric shadow-separation soundness (`IsViewCertified`), submodularity
   of `viewCoverageCount`, and the Nemhauser--Wolsey--Fisher `(1 - exp(-1))` approximation
   guarantee for `greedyPoolSet`.
4. **Planar circle-arc stabbing bound on `S^1` (`sec:experiments`)**: `⌈1 / γ⌉` equispaced
   viewing angles `equispacedViewAngle` (and directions `equispacedPlanarDir`) stab every
   separating arc of angular width at least `γ * (2 * π)`.

## Main declarations

* `Papers.arxiv_2606_18486.variational_mutualInfoRV_le`,
  `Papers.arxiv_2606_18486.normalizedInfoScore`,
  `Papers.arxiv_2606_18486.normalizedInfoScore_mem_Icc`.
* `Papers.arxiv_2606_18486.pipeline_data_processing`,
  `Papers.arxiv_2606_18486.binary_apartness_bit_fano`.
* `Papers.arxiv_2606_18486.IsViewCertified`,
  `Papers.arxiv_2606_18486.sceneApartnessTable_bit_of_isViewCertified`,
  `Papers.arxiv_2606_18486.viewCoverage`, `Papers.arxiv_2606_18486.viewCoverageCount`,
  `Papers.arxiv_2606_18486.isSubmodular_viewCoverageCount`,
  `Papers.arxiv_2606_18486.greedy_viewCoverage_approx`.
* `Papers.arxiv_2606_18486.equispacedViewAngle`, `Papers.arxiv_2606_18486.equispacedPlanarDir`,
  `Papers.arxiv_2606_18486.equispaced_views_cover_arcs`,
  `Papers.arxiv_2606_18486.equispaced_planarDirs_cover_arcs`.

## Source correspondence

* `main.tex` (`arXiv:2606.18486v1`), Section 4, Section 8, and Section 9.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18486

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section VisualChannel

private lemma map_prod_singleton_real {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω}
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) (z : α) (y : β) :
    (P.map fun ω ↦ (Z ω, Y ω)).real {(z, y)} = P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) := by
  rw [Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable (hZ.prodMk hY) (measurableSet_singleton (z, y))]
  congr 2
  ext ω
  simp

private lemma snd_singleton_real_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (y : β) :
    ρ.snd.real {y} = ∑ z : α, ρ.real {(z, y)} := by
  have hsnd : ρ.snd {y} = ∑ z : α, ρ {(z, y)} := by
    rw [Measure.snd_apply (measurableSet_singleton y),
      show Prod.snd ⁻¹' ({y} : Set β) =
        ((Finset.univ ×ˢ ({y} : Finset β) : Finset (α × β)) : Set (α × β)) by
          ext ⟨z', y'⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]
  rw [Measure.real, hsnd, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

/-- **Variational mutual-information lower bound (`eq:mibound`)**: for discrete random variables
`(Z, Y)` under a probability measure `P` and any conditional decoder distribution `q : β → α → ℝ`
(`0 ≤ q y z`, `∑ z, q y z = 1`) whose support covers the joint support of `(Z, Y)`,
`H(Z) + E_{Z, Y}[log q(Z | Y)] ≤ I(Z; Y)`. -/
theorem variational_mutualInfoRV_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P)
    {q : β → α → ℝ} (hq_nonneg : ∀ y z, 0 ≤ q y z) (hq_sum : ∀ y, ∑ z : α, q y z = 1)
    (hsupp : ∀ y z, q y z = 0 → P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) = 0) :
    InformationTheory.shannonEntropyRVReal Z P +
        ∑ z : α, ∑ y : β, P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) * Real.log (q y z) ≤
      (InformationTheory.mutualInfoRV Z Y P).toReal := by
  set ρ : Measure (α × β) := P.map fun ω ↦ (Z ω, Y ω)
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hY) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hmi := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hY
  have hcond : InformationTheory.condEntropyRVReal Z Y P =
      ∑ y : β, ∑ z : α, ρ.real {(z, y)} * Real.log (ρ.snd.real {y} / ρ.real {(z, y)}) := rfl
  have hcross :
      (∑ z : α, ∑ y : β, P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) * Real.log (q y z)) =
        ∑ y : β, ∑ z : α, ρ.real {(z, y)} * Real.log (q y z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_prod_singleton_real hZ hY z y]
  have hsum_nonpos :
      InformationTheory.condEntropyRVReal Z Y P +
        ∑ z : α, ∑ y : β, P.real (Z ⁻¹' {z} ∩ Y ⁻¹' {y}) * Real.log (q y z) ≤ 0 := by
    rw [hcond, hcross, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun y _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    set c : ℝ := ρ.snd.real {y}
    have hc_sum : ∑ z : α, ρ.real {(z, y)} = c := (snd_singleton_real_eq_sum ρ y).symm
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := ρ.snd) (s := {y})) with hc0 | hc_pos
    · have hzero : ∀ z : α, ρ.real {(z, y)} = 0 := fun z ↦ by
        have hle : ρ.real {(z, y)} ≤ ∑ z' : α, ρ.real {(z', y)} :=
          Finset.single_le_sum (f := fun z' ↦ ρ.real {(z', y)})
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ z)
        exact le_antisymm (hle.trans (hc_sum.trans hc0.symm).le) measureReal_nonneg
      exact Finset.sum_nonpos fun z _ ↦ by simp [hzero z]
    · let p_y : α → ℝ := fun z ↦ ρ.real {(z, y)} / c
      have hp_nonneg : ∀ z : α, 0 ≤ p_y z := fun z ↦ div_nonneg measureReal_nonneg hc_pos.le
      have hp_sum : ∑ z : α, p_y z = 1 := by
        simp only [p_y, ← Finset.sum_div, hc_sum]
        exact div_self hc_pos.ne'
      have hp_supp : ∀ z : α, q y z = 0 → p_y z = 0 := fun z hq0 ↦ by
        have hP0 := hsupp y z hq0
        rw [← map_prod_singleton_real hZ hY z y] at hP0
        dsimp only [p_y]
        rw [hP0, zero_div]
      have hkl_nonneg : 0 ≤ InformationTheory.discreteKLDiv p_y (q y) :=
        InformationTheory.discreteKLDiv_nonneg hp_nonneg (hq_nonneg y) hp_sum (hq_sum y) hp_supp
      rw [InformationTheory.discreteKLDiv_eq_sum] at hkl_nonneg
      have hmul_kl : 0 ≤ c * ∑ z : α, p_y z * Real.log (p_y z / q y z) :=
        mul_nonneg hc_pos.le hkl_nonneg
      rw [Finset.mul_sum] at hmul_kl
      have hterm_eq : ∀ z : α,
          ρ.real {(z, y)} * Real.log (c / ρ.real {(z, y)}) + ρ.real {(z, y)} * Real.log (q y z) =
            -(c * (p_y z * Real.log (p_y z / q y z))) := fun z ↦ by
        by_cases ha0 : ρ.real {(z, y)} = 0
        · simp [p_y, ha0]
        · have ha_pos : 0 < ρ.real {(z, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha0)
          have hq_ne : q y z ≠ 0 := fun hq0 ↦ ha0 (by
            have hP0 := hsupp y z hq0
            rwa [← map_prod_singleton_real hZ hY z y] at hP0)
          have hq_pos : 0 < q y z := lt_of_le_of_ne (hq_nonneg y z) (Ne.symm hq_ne)
          have hca_pos : 0 < c / ρ.real {(z, y)} := div_pos hc_pos ha_pos
          have hinv_eq : ((ρ.real {(z, y)} / c) / q y z)⁻¹ = (c / ρ.real {(z, y)}) * q y z := by
            field_simp [hc_pos.ne', ha_pos.ne', hq_pos.ne']
          have hlog_eq : Real.log ((ρ.real {(z, y)} / c) / q y z) =
              -(Real.log (c / ρ.real {(z, y)}) + Real.log (q y z)) := by
            rw [← inv_inv ((ρ.real {(z, y)} / c) / q y z), Real.log_inv, hinv_eq,
              Real.log_mul hca_pos.ne' hq_pos.ne']
          have hmul_cancel : c * p_y z = ρ.real {(z, y)} :=
            mul_div_cancel₀ _ hc_pos.ne'
          calc
            ρ.real {(z, y)} * Real.log (c / ρ.real {(z, y)}) +
                ρ.real {(z, y)} * Real.log (q y z)
              = ρ.real {(z, y)} * (Real.log (c / ρ.real {(z, y)}) + Real.log (q y z)) := by ring
            _ = -(ρ.real {(z, y)} * Real.log ((ρ.real {(z, y)} / c) / q y z)) := by
              rw [hlog_eq]; ring
            _ = -((c * p_y z) * Real.log (p_y z / q y z)) := by
              rw [hmul_cancel]
            _ = -(c * (p_y z * Real.log (p_y z / q y z))) := by ring
      simp_rw [hterm_eq, Finset.sum_neg_distrib]
      linarith
  linarith

/-- **Normalized information score (`eq:infoscore`)**: the fraction `(h_sig - h_cond) / h_sig`
of source entropy delivered by the rendered channel. -/
@[expose] noncomputable def normalizedInfoScore (h_sig h_cond : ℝ) : ℝ :=
  (h_sig - h_cond) / h_sig

/-- Definitional unfolding of `normalizedInfoScore`. -/
theorem normalizedInfoScore_def (h_sig h_cond : ℝ) :
    normalizedInfoScore h_sig h_cond = (h_sig - h_cond) / h_sig := rfl

/-- Nonnegativity of `normalizedInfoScore` when `0 < h_sig` and `h_cond ≤ h_sig`. -/
theorem normalizedInfoScore_nonneg {h_sig h_cond : ℝ} (hsig : 0 < h_sig) (hle : h_cond ≤ h_sig) :
    0 ≤ normalizedInfoScore h_sig h_cond :=
  div_nonneg (sub_nonneg.mpr hle) hsig.le

/-- Upper bound `normalizedInfoScore h_sig h_cond ≤ 1` when `0 < h_sig` and `0 ≤ h_cond`. -/
theorem normalizedInfoScore_le_one {h_sig h_cond : ℝ} (hsig : 0 < h_sig) (hcond : 0 ≤ h_cond) :
    normalizedInfoScore h_sig h_cond ≤ 1 :=
  (div_le_one hsig).mpr (by linarith)

/-- The normalized information score lies in `[0, 1]` whenever `0 < h_sig` and
`0 ≤ h_cond ≤ h_sig`. -/
theorem normalizedInfoScore_mem_Icc {h_sig h_cond : ℝ} (hsig : 0 < h_sig)
    (hcond : 0 ≤ h_cond) (hle : h_cond ≤ h_sig) :
    normalizedInfoScore h_sig h_cond ∈ Icc 0 1 :=
  ⟨normalizedInfoScore_nonneg hsig hle, normalizedInfoScore_le_one hsig hcond⟩

/-- For discrete random variables `(S_rv, Y_rv)` with `0 < H(S_rv)`, the normalized information
score `normalizedInfoScore (H(S_rv)) (H(S_rv | Y_rv))` equals `I(S_rv; Y_rv) / H(S_rv)` and lies
in `[0, 1]`. -/
theorem normalizedInfoScore_rv_mem_Icc {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {S_rv : Ω → α} {Y_rv : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S_rv P) (hY : AEMeasurable Y_rv P)
    (hpos : 0 < InformationTheory.shannonEntropyRVReal S_rv P) :
    normalizedInfoScore (InformationTheory.shannonEntropyRVReal S_rv P)
        (InformationTheory.condEntropyRVReal S_rv Y_rv P) =
      (InformationTheory.mutualInfoRV S_rv Y_rv P).toReal /
        InformationTheory.shannonEntropyRVReal S_rv P ∧
      normalizedInfoScore (InformationTheory.shannonEntropyRVReal S_rv P)
        (InformationTheory.condEntropyRVReal S_rv Y_rv P) ∈ Icc 0 1 := by
  refine ⟨?_, normalizedInfoScore_mem_Icc hpos
    (InformationTheory.condEntropyRVReal_nonneg S_rv Y_rv P)
    (InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hS hY)⟩
  rw [normalizedInfoScore_def, InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS hY]

end VisualChannel

section DataProcessingAndFano

private lemma mutualInfoRV_const_right_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    InformationTheory.mutualInfoRV X (fun _ : Ω ↦ ()) P = 0 :=
  (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const).2
    (indepFun_const_right X ())

/-- **Pipeline data-processing inequality (`eq:dpi`)**: along the Markov chain
`S_rv → V_rv → Y_rv → S_hat`, encoded by `I(S_rv; Y_rv | V_rv) = 0` and
`I((S_rv, V_rv); S_hat | Y_rv) = 0`, mutual information contracts across every stage:
`I(S_rv; S_hat) ≤ I(S_rv; Y_rv) ≤ I(S_rv; V_rv) ≤ H(S_rv)`. -/
theorem pipeline_data_processing {Ω S V Y S_hat : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [Finite S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace S_hat] [StandardBorelSpace S_hat] [Nonempty S_hat]
    {S_rv : Ω → S} {V_rv : Ω → V} {Y_rv : Ω → Y} {S_hat : Ω → S_hat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S_rv P) (hV : AEMeasurable V_rv P)
    (hY : AEMeasurable Y_rv P) (hS_hat : AEMeasurable S_hat P)
    (h_markov₁ : InformationTheory.condMutualInfoRV S_rv Y_rv V_rv P = 0)
    (h_markov₂ :
      InformationTheory.condMutualInfoRV (fun ω ↦ (S_rv ω, V_rv ω)) S_hat Y_rv P = 0) :
    InformationTheory.mutualInfoRV S_rv S_hat P ≤
        InformationTheory.mutualInfoRV S_rv Y_rv P ∧
      InformationTheory.mutualInfoRV S_rv Y_rv P ≤
        InformationTheory.mutualInfoRV S_rv V_rv P ∧
      InformationTheory.mutualInfoRV S_rv V_rv P ≤
        InformationTheory.shannonEntropyRV S_rv P := by
  let _ : Fintype S := Fintype.ofFinite S
  have h_markov₂' : InformationTheory.condMutualInfoRV S_rv S_hat Y_rv P = 0 := by
    have hle := InformationTheory.condMutualInfoRV_comp_left_le
      (hS.prodMk hV) hS_hat hY (f := fun p : (S × V) × Y ↦ p.1.1) measurable_fst.fst
    rw [h_markov₂] at hle
    exact le_antisymm hle zero_le
  have h_stage1 :
      InformationTheory.mutualInfoRV S_rv S_hat P ≤
        InformationTheory.mutualInfoRV S_rv Y_rv P := by
    have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hS hS_hat hY
    rw [h_markov₂', add_zero] at hchain
    rw [← hchain]
    exact InformationTheory.mutualInfoRV_comp_le
      hS (hS_hat.prodMk hY) measurable_id measurable_fst
  have h_stage2 :
      InformationTheory.mutualInfoRV S_rv Y_rv P ≤
        InformationTheory.mutualInfoRV S_rv V_rv P := by
    have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hS hY hV
    rw [h_markov₁, add_zero] at hchain
    rw [← hchain]
    exact InformationTheory.mutualInfoRV_comp_le
      hS (hY.prodMk hV) measurable_id measurable_fst
  have h_stage3 :
      InformationTheory.mutualInfoRV S_rv V_rv P ≤
        InformationTheory.shannonEntropyRV S_rv P := by
    let Z₀ : Ω → Unit := fun _ ↦ ()
    have hZ₀ : AEMeasurable Z₀ P := aemeasurable_const
    have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hS hV hZ₀
    have hcomp :
        InformationTheory.mutualInfoRV S_rv V_rv P ≤
          InformationTheory.mutualInfoRV S_rv (fun ω ↦ (V_rv ω, Z₀ ω)) P :=
      InformationTheory.mutualInfoRV_comp_le hS (hV.prodMk hZ₀)
        measurable_id measurable_fst
    rw [hchain, mutualInfoRV_const_right_eq_zero hS, zero_add] at hcomp
    have hbound := InformationTheory.condMutualInfoRV_le_ofReal_shannonEntropyRVReal
      hS hV hZ₀
    have : IsProbabilityMeasure (P.map S_rv) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hS MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    have hsh :
        ENNReal.ofReal (InformationTheory.shannonEntropyRVReal S_rv P) =
          InformationTheory.shannonEntropyRV S_rv P := by
      rw [InformationTheory.shannonEntropyRV_def, InformationTheory.shannonEntropyRVReal_def,
        InformationTheory.shannonEntropy_eq_ofReal_shannonEntropyReal]
    exact hcomp.trans (hbound.trans_eq hsh)
  exact ⟨h_stage1, h_stage2, h_stage3⟩

/-- **Binary apartness-bit Fano error bound (`sec:experiments`)**: for any binary apartness
bit `σ : Ω → Bool` and any decoder `σ_hat : Y → Bool` reading rendered observations `Y_rv`,
the conditional entropy `H(σ | Y_rv)` is bounded above by the binary entropy of the bit-error
rate `P(σ_hat(Y_rv) ≠ σ)`. -/
theorem binary_apartness_bit_fano {Ω Y : Type*} [MeasurableSpace Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {σ : Ω → Bool} {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hσ : AEMeasurable σ P) (hY : AEMeasurable Y_rv P)
    {σ_hat : Y → Bool} (hσ_hat : Measurable σ_hat) :
    InformationTheory.condEntropyRVReal σ Y_rv P ≤
      Real.binEntropy (P.real {ω | σ_hat (Y_rv ω) ≠ σ ω}) :=
  InformationTheory.condEntropyRVReal_le_binEntropy_of_card_two
    Fintype.card_bool hσ hY hσ_hat

end DataProcessingAndFano

section ViewpointSelection

/-- **Orthographic shadow separation (`sec:viewpoint`)**: direction `u` certifies `(A, B)` for
convex bodies `C : E → Set V` in a real inner product space `V` when a threshold `t : ℝ`
strictly separates the projected shadows of `⋃ a ∈ A, C a` and `⋃ b ∈ B, C b` along `u`. -/
@[expose] def IsViewCertified {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : E → Set V) (u : V) (p : Finset E × Finset E) : Prop :=
  ∃ t : ℝ, (∀ a ∈ p.1, ∀ x ∈ C a, inner ℝ u x < t) ∧
    (∀ b ∈ p.2, ∀ y ∈ C b, t < inner ℝ u y)

/-- Definitional unfolding of `IsViewCertified`. -/
theorem isViewCertified_def {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : E → Set V) (u : V) (p : Finset E × Finset E) :
    IsViewCertified C u p =
      (∃ t : ℝ, (∀ a ∈ p.1, ∀ x ∈ C a, inner ℝ u x < t) ∧
        (∀ b ∈ p.2, ∀ y ∈ C b, t < inner ℝ u y)) := rfl

/-- **No false separations (`sec:viewpoint`)**: any disjoint non-empty pair `(A, B) ∈ D(E)`
certified by an orthographic view direction `u` is genuinely separated in
`sceneApartnessTable C`. -/
theorem sceneApartnessTable_bit_of_isViewCertified {E V : Type*} [Fintype E] [DecidableEq E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : E → Set V) (u : V)
    {A B : Finset E} (hAB : (A, B) ∈ disjointPairs E)
    (hcert : IsViewCertified C u (A, B)) :
    (sceneApartnessTable C).bit A B = true := by
  rw [sceneApartnessTable_bit_eq_true_iff C hAB, Set.disjoint_left]
  obtain ⟨t, hlt, hgt⟩ := hcert
  let L : V →ₗ[ℝ] ℝ := innerSL ℝ u
  have hA_sub : convexHull ℝ (⋃ a ∈ A, C a) ⊆ {x : V | inner ℝ u x < t} := by
    have hhalf : Convex ℝ {x : V | inner ℝ u x < t} :=
      (convex_Iio t).linear_preimage L
    refine convexHull_min (fun x hx ↦ ?_) hhalf
    rw [mem_iUnion] at hx
    obtain ⟨a, ha⟩ := hx
    rw [mem_iUnion] at ha
    obtain ⟨haA, hxa⟩ := ha
    exact hlt a haA x hxa
  have hB_sub : convexHull ℝ (⋃ b ∈ B, C b) ⊆ {y : V | t < inner ℝ u y} := by
    have hhalf : Convex ℝ {y : V | t < inner ℝ u y} :=
      (convex_Ioi t).linear_preimage L
    refine convexHull_min (fun y hy ↦ ?_) hhalf
    rw [mem_iUnion] at hy
    obtain ⟨b, hb⟩ := hy
    rw [mem_iUnion] at hb
    obtain ⟨hbB, hyb⟩ := hb
    exact hgt b hbB y hyb
  intro x hxA hxB
  linarith [show inner ℝ u x < t from hA_sub hxA, show t < inner ℝ u x from hB_sub hxB]

/-- The finset of disjoint non-empty pairs in `disjointPairs E` certified by at least one view
in `Ω` (`cov(Ω)` in Section 9). -/
@[expose] def viewCoverage {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) : Finset (Finset E × Finset E) :=
  Ω.biUnion fun i ↦ (disjointPairs E).filter (certified i)

/-- Definitional unfolding of `viewCoverage`. -/
theorem viewCoverage_def {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) :
    viewCoverage certified Ω = Ω.biUnion fun i ↦ (disjointPairs E).filter (certified i) := rfl

/-- Membership characterization for `viewCoverage`. -/
@[simp, grind =]
theorem mem_viewCoverage_iff {E ι : Type*} [Fintype E] [DecidableEq E]
    {certified : ι → Finset E × Finset E → Prop} [DecidableRel certified]
    {Ω : Finset ι} {p : Finset E × Finset E} :
    p ∈ viewCoverage certified Ω ↔ ∃ i ∈ Ω, p ∈ disjointPairs E ∧ certified i p := by
  simp [viewCoverage]

/-- Real-valued cardinality `|cov(Ω)|` of separations certified by a view set `Ω`. -/
@[expose] noncomputable def viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) : ℝ :=
  ((viewCoverage certified Ω).card : ℝ)

/-- Definitional unfolding of `viewCoverageCount`. -/
theorem viewCoverageCount_def {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    (Ω : Finset ι) :
    viewCoverageCount certified Ω = ((viewCoverage certified Ω).card : ℝ) := rfl

/-- The empty view set certifies zero pairs. -/
@[simp, grind =]
theorem viewCoverageCount_empty {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    viewCoverageCount certified ∅ = 0 := by
  simp [viewCoverageCount, viewCoverage]

/-- Adding viewpoints can only increase `viewCoverageCount`. -/
theorem monotone_viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    Monotone (viewCoverageCount certified) := by
  intro Ω₁ Ω₂ hsub
  simp only [viewCoverageCount]
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
  rw [mem_viewCoverage_iff] at hp ⊢
  rcases hp with ⟨i, hi, hp_mem, hp_cert⟩
  exact ⟨i, hsub hi, hp_mem, hp_cert⟩

/-- **Submodularity of viewpoint coverage (`sec:experiments`)**: the coverage cardinality
`Ω ↦ |cov(Ω)|` is submodular on `Finset ι`. -/
theorem isSubmodular_viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    TauCeti.IsSubmodular (viewCoverageCount certified) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hunion : viewCoverage certified (A ⊔ B) =
      viewCoverage certified A ∪ viewCoverage certified B := by
    ext p
    simp only [mem_viewCoverage_iff, Finset.mem_union]
    constructor
    · rintro ⟨i, hiA | hiB, hp_mem, hp_cert⟩
      · exact Or.inl ⟨i, hiA, hp_mem, hp_cert⟩
      · exact Or.inr ⟨i, hiB, hp_mem, hp_cert⟩
    · rintro (⟨i, hiA, hp_mem, hp_cert⟩ | ⟨i, hiB, hp_mem, hp_cert⟩)
      · exact ⟨i, Or.inl hiA, hp_mem, hp_cert⟩
      · exact ⟨i, Or.inr hiB, hp_mem, hp_cert⟩
  have hinter : viewCoverage certified (A ⊓ B) ⊆
      viewCoverage certified A ∩ viewCoverage certified B := by
    intro p hp
    rw [mem_viewCoverage_iff] at hp
    rcases hp with ⟨i, hiAB, hp_mem, hp_cert⟩
    rw [Finset.mem_inter] at hiAB
    exact Finset.mem_inter.mpr
      ⟨mem_viewCoverage_iff.mpr ⟨i, hiAB.1, hp_mem, hp_cert⟩,
        mem_viewCoverage_iff.mpr ⟨i, hiAB.2, hp_mem, hp_cert⟩⟩
  have hcard :
      (viewCoverage certified (A ⊔ B)).card + (viewCoverage certified (A ⊓ B)).card ≤
        (viewCoverage certified A).card + (viewCoverage certified B).card := by
    rw [hunion, ← Finset.card_union_add_card_inter (viewCoverage certified A)
      (viewCoverage certified B)]
    exact Nat.add_le_add_left (Finset.card_le_card hinter) _
  simpa only [viewCoverageCount, ← Nat.cast_add] using (Nat.cast_le.mpr hcard :
    (((viewCoverage certified (A ⊔ B)).card + (viewCoverage certified (A ⊓ B)).card : ℕ) : ℝ) ≤
      (((viewCoverage certified A).card + (viewCoverage certified B).card : ℕ) : ℝ))

/-- `viewCoverageCount certified` is a polymatroid rank function (`∅ ↦ 0`, monotone, and
submodular). -/
theorem isPolymatroidFn_viewCoverageCount {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified] :
    IsPolymatroidFn (viewCoverageCount certified) :=
  ⟨viewCoverageCount_empty certified, monotone_viewCoverageCount certified,
    isSubmodular_viewCoverageCount certified⟩

/-- **Nemhauser--Wolsey--Fisher `(1 - 1/e)` greedy viewpoint guarantee (`sec:experiments`)**:
for any budget `k ≥ 1` and any subset `Ω_opt` of at most `k` candidate views, `k` steps of greedy
marginal-coverage maximization certify at least `(1 - exp(-1))` of the pairs certified by
`Ω_opt`. -/
theorem greedy_viewCoverage_approx {E ι : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι] [DecidableEq ι]
    (certified : ι → Finset E × Finset E → Prop) [DecidableRel certified]
    {k : ℕ} (hk : 1 ≤ k) {Ω_opt : Finset ι} (hΩ_opt : Ω_opt.card ≤ k) :
    (1 - Real.exp (-1)) * viewCoverageCount certified Ω_opt ≤
      viewCoverageCount certified
        (greedyPoolSet (fun i S ↦ viewCoverageCount certified (insert i S)) Finset.univ k) := by
  have hbound := noisy_greedy_approx_of_submodular (isPolymatroidFn_viewCoverageCount certified)
    Finset.univ hk (p := 1) (γ := 1) zero_le_one zero_lt_one (by norm_num)
    (fun S _ ↦ ⟨by linarith, by linarith⟩) (Finset.subset_univ Ω_opt) hΩ_opt
  have hfactor :
      viewCoverageCount certified Ω_opt *
          ((1 - Real.exp (-(1 * 1))) / ((k : ℝ) - (k : ℝ) * 1 * 1 + 1)) =
        (1 - Real.exp (-1)) * viewCoverageCount certified Ω_opt := by
    have hdenom : (k : ℝ) - (k : ℝ) * 1 * 1 + 1 = 1 := by ring
    rw [hdenom, div_one, show -(1 * 1 : ℝ) = -1 by norm_num, mul_comm]
  rwa [hfactor] at hbound

end ViewpointSelection

section CircleArcStabbing

/-- The `k`-th equispaced viewing angle `2 * π * k / N` on `S^1` for `k : Fin N`. -/
@[expose] noncomputable def equispacedViewAngle (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.pi * (k : ℝ) / (N : ℝ)

/-- Definitional unfolding of `equispacedViewAngle`. -/
theorem equispacedViewAngle_def (N : ℕ) (k : Fin N) :
    equispacedViewAngle N k = 2 * Real.pi * (k : ℝ) / (N : ℝ) := rfl

/-- The `k`-th equispaced planar unit viewing direction `(cos(2πk/N), sin(2πk/N))` in `ℝ^2`. -/
@[expose] noncomputable def equispacedPlanarDir (N : ℕ) (k : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  ConvexBody.planarUnitVec (equispacedViewAngle N k)

/-- Definitional unfolding of `equispacedPlanarDir`. -/
theorem equispacedPlanarDir_def (N : ℕ) (k : Fin N) :
    equispacedPlanarDir N k = ConvexBody.planarUnitVec (equispacedViewAngle N k) := rfl

/-- Every equispaced planar viewing direction has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_equispacedPlanarDir (N : ℕ) (k : Fin N) :
    ‖equispacedPlanarDir N k‖ = 1 :=
  ConvexBody.norm_planarUnitVec (equispacedViewAngle N k)

private lemma exists_equispacedViewAngle_shift_mem_Icc {γ a b : ℝ}
    (hγ_pos : 0 < γ) (hlen : γ * (2 * Real.pi) ≤ b - a) :
    ∃ (k : Fin (Nat.ceil (1 / γ))) (m : ℤ),
      equispacedViewAngle (Nat.ceil (1 / γ)) k + (m : ℝ) * (2 * Real.pi) ∈ Icc a b := by
  set N : ℕ := Nat.ceil (1 / γ)
  have hN_ge_one : 1 ≤ N := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr hγ_pos)
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hceil : 1 / γ ≤ (N : ℝ) := Nat.le_ceil (1 / γ)
  have hγN : 1 ≤ γ * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hγ_pos.le
    rwa [mul_one_div_cancel hγ_pos.ne'] at hmul
  set δ : ℝ := 2 * Real.pi / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.two_pi_pos hN_pos
  have hδ_le_gamma : δ ≤ γ * (2 * Real.pi) := by
    rw [div_le_iff₀ hN_pos]
    calc
      2 * Real.pi = 2 * Real.pi * 1 := by ring
      _ ≤ 2 * Real.pi * (γ * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hγN Real.two_pi_pos.le
      _ = γ * (2 * Real.pi) * (N : ℝ) := by ring
  let j : ℤ := ⌈a / δ⌉
  have hj_lo : a ≤ (j : ℝ) * δ :=
    (div_le_iff₀ hδ_pos).mp (Int.le_ceil (a / δ))
  have hj_hi : (j : ℝ) * δ ≤ b := by
    have hlt : (j : ℝ) * δ < a + δ := by
      have hmul := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (a / δ)) hδ_pos
      rwa [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hmul
    linarith [hδ_le_gamma.trans hlen]
  have hN_int_pos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN_pos_nat
  have hN_int_ne : (N : ℤ) ≠ 0 := hN_int_pos.ne'
  let m : ℤ := j / (N : ℤ)
  let r : ℤ := j % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg j hN_int_ne
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos j hN_int_pos
  have hr_toNat_lt : r.toNat < N := by omega
  let k : Fin N := ⟨r.toNat, hr_toNat_lt⟩
  have hk_cast : (k : ℝ) = (r : ℝ) := by
    change ((r.toNat : ℕ) : ℝ) = (r : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr_nonneg]
  have hj_decomp : (j : ℝ) = (N : ℝ) * (m : ℝ) + (k : ℝ) := by
    have hdiv : (N : ℤ) * m + r = j := Int.mul_ediv_add_emod j (N : ℤ)
    have hdiv_real : ((N : ℤ) * m + r : ℤ) = (j : ℝ) := congrArg Int.cast hdiv
    push_cast at hdiv_real
    linarith
  have hgrid_eq : (j : ℝ) * δ = equispacedViewAngle N k + (m : ℝ) * (2 * Real.pi) := by
    rw [hj_decomp, equispacedViewAngle_def]
    dsimp only [δ]
    field_simp [hN_ne]
    ring
  exact ⟨k, m, hgrid_eq ▸ ⟨hj_lo, hj_hi⟩⟩

/-- **Planar circle-arc stabbing bound on `S^1` (`sec:experiments`)**: if every separated pair
`(A, B)` of a planar scene admits a closed witnessing angle arc `[a, b]` of angular width
`b - a ≥ γ * (2 * π)` (`0 < γ ≤ 1`) on which a `2π`-periodic predicate `certifiedArc` holds,
then `N = ⌈1 / γ⌉` equispaced viewing angles `equispacedViewAngle N k` (`k : Fin N`) certify
every separated pair. -/
theorem equispaced_views_cover_arcs {E : Type*} [Fintype E] [DecidableEq E]
    (tbl : ApartnessTable E) (certifiedArc : ℝ → Finset E × Finset E → Prop)
    (hper : ∀ p : Finset E × Finset E, Function.Periodic (fun θ ↦ certifiedArc θ p) (2 * Real.pi))
    {γ : ℝ} (hγ_pos : 0 < γ) (_hγ_le : γ ≤ 1)
    (harcs : ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ a b : ℝ, γ * (2 * Real.pi) ≤ b - a ∧ ∀ θ ∈ Icc a b, certifiedArc θ (A, B)) :
    ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ k : Fin (Nat.ceil (1 / γ)),
        certifiedArc (equispacedViewAngle (Nat.ceil (1 / γ)) k) (A, B) := by
  intro A B hAB hbit
  obtain ⟨a, b, hlen, hcert⟩ := harcs hAB hbit
  obtain ⟨k, m, hmem⟩ := exists_equispacedViewAngle_shift_mem_Icc hγ_pos hlen
  refine ⟨k, ?_⟩
  have hθ := hcert _ hmem
  have hshift := (hper (A, B)).int_mul m (equispacedViewAngle (Nat.ceil (1 / γ)) k)
  exact hshift ▸ hθ

/-- Corollary of `equispaced_views_cover_arcs` stated directly in terms of unit viewing
directions `equispacedPlanarDir N k` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem equispaced_planarDirs_cover_arcs {E : Type*} [Fintype E] [DecidableEq E]
    (tbl : ApartnessTable E)
    (certifiedDir : EuclideanSpace ℝ (Fin 2) → Finset E × Finset E → Prop)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (harcs : ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ a b : ℝ, γ * (2 * Real.pi) ≤ b - a ∧
        ∀ θ ∈ Icc a b, certifiedDir (ConvexBody.planarUnitVec θ) (A, B)) :
    ∀ {A B : Finset E}, (A, B) ∈ disjointPairs E → tbl.bit A B = true →
      ∃ k : Fin (Nat.ceil (1 / γ)),
        certifiedDir (equispacedPlanarDir (Nat.ceil (1 / γ)) k) (A, B) :=
  equispaced_views_cover_arcs tbl (fun θ p ↦ certifiedDir (ConvexBody.planarUnitVec θ) p)
    (fun p θ ↦ by dsimp only; rw [ConvexBody.planarUnitVec_add_two_pi]) hγ_pos hγ_le harcs

end CircleArcStabbing

end Papers.arxiv_2606_18486
