module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linara Adilova, Henning Petzka, Asja
   Fischer, Bernhard C. Geiger, "Geometric and Information Compression of Representations in
   Deep Learning", arXiv:2606.21593 (v1), https://arxiv.org/abs/2606.21593. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21593.Defs
public import PaperLib.InformationTheory.Entropy.ConditionalDifferential
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# CEB Variational Decomposition, Markov Bounds, and DoE Estimators

Formalization of the variational mutual-information bounds and Difference-of-Entropies (DoE)
identities from Linara Adilova, Henning Petzka, Asja Fischer, and Bernhard C. Geiger,
*Geometric and Information Compression of Representations in Deep Learning*
(`arXiv:2606.21593v1`), proved using standard Lean axioms on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main results

- `Papers.arxiv_2606_21593.cebExpectedVariationalKL_eq_condMutualInfoRV_add`,
  `Papers.arxiv_2606_21593.condMutualInfoRV_le_cebExpectedVariationalKL`,
  `Papers.arxiv_2606_21593.cebExpectedVariationalKL_eq_condMutualInfoRV_iff`:
  exact CEB variational KL decomposition, upper bound on $I(X; Z \mid Y)$, and tightness
  (`methodology.tex`, eq. `\eqref{eq:ceb:variational}`).
- `Papers.arxiv_2606_21593.markov_mutualInfoRV_eq_add`,
  `Papers.arxiv_2606_21593.mutualInfoRV_le_log_card`,
  `Papers.arxiv_2606_21593.condMutualInfoRV_le_mutualInfoRV_of_markov`,
  `Papers.arxiv_2606_21593.mutualInfoRV_le_condMutualInfoRV_add_log_card`:
  Markov-chain decomposition $I(X; Z) = I(Z; Y) + I(X; Z \mid Y)$ and class-cardinality bound
  $I(Z; Y) \le \log c$ (`methodology.tex`).
- `Papers.arxiv_2606_21593.doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv`,
  `Papers.arxiv_2606_21593.relDiffEntropy_le_doeMarginalEntropyEst`,
  `Papers.arxiv_2606_21593.relDiffEntropy_eq_doeMarginalEntropyEst_iff`,
  `Papers.arxiv_2606_21593.doeCondEntropyEst_eq_condDiffEntropyReal_add_klDiv`,
  `Papers.arxiv_2606_21593.doeCondEntropyEst_ge`,
  `Papers.arxiv_2606_21593.doeMutualInfoEst_decomp`,
  `Papers.arxiv_2606_21593.doeMutualInfoEst_le_toReal_mutualInfo_euclidean`,
  `Papers.arxiv_2606_21593.doeMutualInfoEst_le_of_kl_le`:
  DoE negative cross-entropy decompositions, entropy upper bounds, and MI lower-bound conditions
  (`appendix.tex`).
- `Papers.arxiv_2606_21593.neg_log_logisticPDF`,
  `Papers.arxiv_2606_21593.neg_log_factorizedLogisticPDF`,
  `Papers.arxiv_2606_21593.logisticBatchNLL_eq_mean_neg_log_factorizedLogisticPDF`,
  `Papers.arxiv_2606_21593.integral_logisticPDF_eq_one`:
  diagonal factorized Logistic negative log-likelihood and normalization (`appendix.tex`).
- `Papers.arxiv_2606_21593.doeContrastiveObj`,
  `Papers.arxiv_2606_21593.doeContrastiveObj_nonpos`:
  multi-sample contrastive conditional DoE objective (`appendix.tex`).

## Source correspondence

- `methodology.tex` (Section `sec:methodology:MI`, eq. `\eqref{eq:ceb:variational}`):
  CEB variational KL decomposition, Markov chain decomposition, and $\log c$ bound.
- `appendix.tex` (Section `Why DoE?`, eq. (10)): DoE entropy/MI bounds, Logistic NLL,
  and contrastive DoE objective.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2606_21593

private lemma kernel_comap_fst_apply {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : Kernel X Z) (p : X × Y) (u : Set Z) :
    (κ.comap (mγ := inferInstance) Prod.fst measurable_fst) p u = κ p.1 u := by
  rw [Kernel.comap_apply]

private lemma kernel_comap_snd_apply {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : Kernel Y Z) (p : X × Y) (u : Set Z) :
    (κ.comap (mγ := inferInstance) Prod.snd measurable_snd) p u = κ p.2 u := by
  rw [Kernel.comap_apply]

section CEBVariational

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace Ω]

omit [StandardBorelSpace γ] [Nonempty γ] in
private lemma ceb_joint_law_eq
    (PXY : Measure (α × β)) [IsProbabilityMeasure PXY]
    (eZGivenX : Kernel α γ) [IsMarkovKernel eZGivenX]
    (qZGivenY : Kernel β γ) [IsMarkovKernel qZGivenY] :
    let PYX := PXY.map Prod.swap
    let κXGivenY : Kernel β α := PYX.condKernel
    let κXZGivenY : Kernel β (α × γ) :=
      κXGivenY ⊗ₖ (eZGivenX.comap (mγ := inferInstance) (Prod.snd : β × α → α) measurable_snd)
    let ηXZGivenY : Kernel β (α × γ) :=
      κXGivenY ⊗ₖ (qZGivenY.comap (mγ := inferInstance) (Prod.fst : β × α → β) measurable_fst)
    ((PXY ⊗ₘ (eZGivenX.comap (mγ := inferInstance) (Prod.fst : α × β → α) measurable_fst)).map
      (fun p : (α × β) × γ ↦ (p.1.2, (p.1.1, p.2))) = PYX.fst ⊗ₘ κXZGivenY) ∧
    ((PXY ⊗ₘ (qZGivenY.comap (mγ := inferInstance) (Prod.snd : α × β → β) measurable_snd)).map
      (fun p : (α × β) × γ ↦ (p.1.2, (p.1.1, p.2))) = PYX.fst ⊗ₘ ηXZGivenY) := by
  intro PYX κXGivenY κXZGivenY ηXZGivenY
  have hdis : PYX.fst ⊗ₘ κXGivenY = PYX := PYX.disintegrate κXGivenY
  have hPXY : PXY = (PYX.fst ⊗ₘ κXGivenY).map Prod.swap := by
    rw [hdis, Measure.map_map measurable_swap measurable_swap]
    simp
  let e : ((α × β) × γ) ≃ᵐ (β × (α × γ)) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
      measurable_invFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd }
  have h1 : (PXY ⊗ₘ (eZGivenX.comap (mγ := inferInstance)
      (Prod.fst : α × β → α) measurable_fst)).map e = PYX.fst ⊗ₘ κXZGivenY := by
    refine (Measure.ext_prod₃ (fun {s} {t} {u} hs ht hu ↦ ?_)).symm
    rw [Measure.map_apply e.measurable (hs.prod (ht.prod hu))]
    have hpre : (⇑e) ⁻¹' (s ×ˢ (t ×ˢ u)) = (t ×ˢ s) ×ˢ u := by
      ext ⟨⟨x, y⟩, z⟩
      simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_prod]
      tauto
    rw [hpre, Measure.compProd_apply_prod (ht.prod hs) hu,
      Measure.compProd_apply_prod hs (ht.prod hu)]
    have hlint1 :
        ∫⁻ p in t ×ˢ s, (eZGivenX.comap (mγ := inferInstance)
          (Prod.fst : α × β → α) measurable_fst) p u ∂PXY =
        ∫⁻ y in s, ∫⁻ x in t, eZGivenX x u ∂(κXGivenY y) ∂PYX.fst := by
      simp_rw [kernel_comap_fst_apply]
      rw [hPXY, setLIntegral_map (ht.prod hs)
        (f := fun p : α × β ↦ eZGivenX p.1 u)
        ((Kernel.measurable_coe _ hu).comp measurable_fst) measurable_swap]
      have hset : Prod.swap ⁻¹' (t ×ˢ s) = s ×ˢ t := by
        ext ⟨y, x⟩; simp [and_comm]
      rw [hset]
      exact Measure.setLIntegral_compProd (f := fun p : β × α ↦ eZGivenX p.2 u)
        ((Kernel.measurable_coe _ hu).comp measurable_snd) hs ht
    have hlint2 : ∫⁻ y in s, κXZGivenY y (t ×ˢ u) ∂PYX.fst =
        ∫⁻ y in s, ∫⁻ x in t, eZGivenX x u ∂(κXGivenY y) ∂PYX.fst := by
      refine setLIntegral_congr_fun hs fun y _ ↦ ?_
      rw [Kernel.compProd_apply_prod ht hu]
      simp_rw [kernel_comap_snd_apply]
    exact hlint2.trans hlint1.symm
  have h2 : (PXY ⊗ₘ (qZGivenY.comap (mγ := inferInstance)
      (Prod.snd : α × β → β) measurable_snd)).map e = PYX.fst ⊗ₘ ηXZGivenY := by
    refine (Measure.ext_prod₃ (fun {s} {t} {u} hs ht hu ↦ ?_)).symm
    rw [Measure.map_apply e.measurable (hs.prod (ht.prod hu))]
    have hpre : (⇑e) ⁻¹' (s ×ˢ (t ×ˢ u)) = (t ×ˢ s) ×ˢ u := by
      ext ⟨⟨x, y⟩, z⟩
      simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_prod]
      tauto
    rw [hpre, Measure.compProd_apply_prod (ht.prod hs) hu,
      Measure.compProd_apply_prod hs (ht.prod hu)]
    have hlint1 :
        ∫⁻ p in t ×ˢ s, (qZGivenY.comap (mγ := inferInstance)
          (Prod.snd : α × β → β) measurable_snd) p u ∂PXY =
        ∫⁻ y in s, ∫⁻ _x in t, qZGivenY y u ∂(κXGivenY y) ∂PYX.fst := by
      simp_rw [kernel_comap_snd_apply]
      rw [hPXY, setLIntegral_map (ht.prod hs)
        (f := fun p : α × β ↦ qZGivenY p.2 u)
        ((Kernel.measurable_coe _ hu).comp measurable_snd) measurable_swap]
      have hset : Prod.swap ⁻¹' (t ×ˢ s) = s ×ˢ t := by
        ext ⟨y, x⟩; simp [and_comm]
      rw [hset]
      exact Measure.setLIntegral_compProd (f := fun p : β × α ↦ qZGivenY p.1 u)
        ((Kernel.measurable_coe _ hu).comp measurable_fst) hs ht
    have hlint2 : ∫⁻ y in s, ηXZGivenY y (t ×ˢ u) ∂PYX.fst =
        ∫⁻ y in s, ∫⁻ _x in t, qZGivenY y u ∂(κXGivenY y) ∂PYX.fst := by
      refine setLIntegral_congr_fun hs fun y _ ↦ ?_
      rw [Kernel.compProd_apply_prod ht hu]
      simp_rw [kernel_comap_fst_apply]
    exact hlint2.trans hlint1.symm
  exact ⟨h1, h2⟩

private lemma klDiv_map_measurableEquiv_local {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **CEB variational KL decomposition** (`methodology.tex`, eq. `\eqref{eq:ceb:variational}`):
for a probability space $(\Omega, P)$ with random variables $X, Y, Z$ generated by a forward
Markov encoder kernel $e_{Z \mid X}$ (so that $(X, Y, Z)$ has law
$P_{X,Y} \otimes_m e_{Z \mid X}$) and any variational backward Markov kernel $q_{Z \mid Y}$,
$$\mathbb{E}_{(X,Y)}[D_{\mathrm{KL}}(e_{Z \mid X}(\cdot \mid X) \Vert q_{Z \mid Y}(\cdot \mid Y))]
  = I(X; Z \mid Y) + \mathbb{E}_Y[D_{\mathrm{KL}}(p_{Z \mid Y}(\cdot \mid Y) \Vert
    q_{Z \mid Y}(\cdot \mid Y))].$$ -/
theorem cebExpectedVariationalKL_eq_condMutualInfoRV_add
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (eZGivenX : Kernel α γ) [IsMarkovKernel eZGivenX]
    (qZGivenY : Kernel β γ) [IsMarkovKernel qZGivenY]
    (hEnc : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst)) :
    cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
        (P.map fun ω ↦ (X ω, Y ω)) =
      condMutualInfoRV X Z Y P +
        ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel y) (qZGivenY y) ∂(P.map Y) := by
  let PXY := P.map fun ω ↦ (X ω, Y ω)
  have hmXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.prodMk hY
  have : IsProbabilityMeasure PXY :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmXY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let e : ((α × β) × γ) ≃ᵐ (β × (α × γ)) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
          invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
      measurable_invFun := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd }
  have hKL_comp : cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y) PXY =
      klDiv (PXY ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst))
        (PXY ⊗ₘ (qZGivenY.comap Prod.snd measurable_snd)) := by
    rw [cebExpectedVariationalKL_def, TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun p ↦ ?_
    simp [Kernel.comap_apply]
  rw [hKL_comp, ← klDiv_map_measurableEquiv_local _ _ e]
  obtain ⟨h1, h2⟩ := ceb_joint_law_eq PXY eZGivenX qZGivenY
  change klDiv ((PXY ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst)).map
      (fun p : (α × β) × γ ↦ (p.1.2, (p.1.1, p.2))))
    ((PXY ⊗ₘ (qZGivenY.comap Prod.snd measurable_snd)).map
      (fun p : (α × β) × γ ↦ (p.1.2, (p.1.1, p.2)))) = _
  rw [h1, h2, TauCeti.klDiv_compProd_right]
  let PYX := PXY.map Prod.swap
  have hPYX_eq : PYX = P.map fun ω ↦ (Y ω, X ω) := by
    dsimp [PYX, PXY]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hmXY]
    rfl
  have hPYX_fst : PYX.fst = P.map Y := by
    rw [hPYX_eq, Measure.fst_map_prodMk₀ hY hX]
  let ρ := P.map fun ω ↦ (Y ω, (X ω, Z ω))
  have hmρ : AEMeasurable (fun ω ↦ (Y ω, (X ω, Z ω))) P := hY.prodMk (hX.prodMk hZ)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ_eq : ρ = (P.map fun ω ↦ ((X ω, Y ω), Z ω)).map e := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hmXY.prodMk hZ)]
    rfl
  have hρ_comp : ρ = PYX.fst ⊗ₘ (PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) := by
    rw [hρ_eq, hEnc]
    exact h1
  have hρ_fst : ρ.fst = PYX.fst := by
    rw [hρ_eq, Measure.fst, Measure.map_map measurable_fst e.measurable]
    change (P.map fun ω ↦ ((X ω, Y ω), Z ω)).map (Prod.snd ∘ Prod.fst) = PYX.fst
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_snd.comp measurable_fst).aemeasurable (hmXY.prodMk hZ), hPYX_fst]
    rfl
  have hae_cond : (PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) =ᵐ[PYX.fst]
      ρ.condKernel := by
    rw [← hρ_fst]
    exact eq_condKernel_of_measure_eq_compProd _ (hρ_fst ▸ hρ_comp)
  have hYZ_eq : (P.map fun ω ↦ (Y ω, Z ω)) = ρ.map (Prod.map id Prod.snd) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap measurable_snd).aemeasurable hmρ]
    rfl
  have hYZ_fst : (P.map fun ω ↦ (Y ω, Z ω)).fst = PYX.fst := by
    rw [Measure.fst_map_prodMk₀ hY hZ, hPYX_fst]
  have hYZ_comp : (P.map fun ω ↦ (Y ω, Z ω)) =
      (P.map fun ω ↦ (Y ω, Z ω)).fst ⊗ₘ
        ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)).map Prod.snd) := by
    rw [hYZ_fst, hYZ_eq]
    conv_lhs => rw [hρ_comp]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
      Measure.compProd_apply hs, Measure.compProd_apply
        ((measurable_id.prodMap measurable_snd) hs)]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.map_apply _ measurable_snd,
      Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
    rfl
  have hae_YZ :
      ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)).map Prod.snd) =ᵐ[PYX.fst]
      (P.map fun ω ↦ (Y ω, Z ω)).condKernel := by
    rw [← hYZ_fst]
    exact eq_condKernel_of_measure_eq_compProd _ hYZ_comp
  have hfiber : ∀ y : β,
      klDiv ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) y)
        ((PYX.condKernel ⊗ₖ (qZGivenY.comap Prod.fst measurable_fst)) y) =
      mutualInfo ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) y) +
        klDiv (((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)).map Prod.snd) y)
          (qZGivenY y) := fun y ↦ by
    have hprod_eq : (PYX.condKernel ⊗ₖ (qZGivenY.comap Prod.fst measurable_fst)) y =
        ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) y).fst.prod
          (qZGivenY y) := by
      have hfst_y : ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) y).fst =
          PYX.condKernel y := by
        ext t ht
        rw [Measure.fst_apply ht, ← Set.prod_univ,
          Kernel.compProd_apply_prod ht MeasurableSet.univ]
        simp
      rw [hfst_y]
      refine (Measure.prod_eq fun t u ht hu ↦ ?_).symm
      rw [Kernel.compProd_apply_prod ht hu]
      have hconst : ∀ x : α,
          (qZGivenY.comap (mγ := inferInstance) (Prod.fst : β × α → β) measurable_fst)
            (y, x) u = qZGivenY y u :=
        fun x ↦ by rw [Kernel.comap_apply]
      simp_rw [hconst, setLIntegral_const, mul_comm]
    rw [hprod_eq, klDiv_fst_prod_eq_mutualInfo_add]
    have hsnd : ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) y).snd =
        ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)).map Prod.snd) y := by
      ext u hu
      rw [Measure.snd_apply hu]
      exact (Kernel.map_apply' _ measurable_snd y hu).symm
    rw [hsnd]
  rw [lintegral_congr fun y ↦ hfiber y]
  have hmeas_mi : Measurable fun y : β ↦
      mutualInfo ((PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)) y) := by
    let κ := PYX.condKernel ⊗ₖ (eZGivenX.comap Prod.snd measurable_snd)
    have heq : (fun y ↦ mutualInfo (κ y)) =
        fun y ↦ klDiv (κ y) (Kernel.prod (Kernel.fst κ) (Kernel.snd κ) y) := by
      ext y; rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]; rfl
    rw [heq]
    exact Kernel.measurable_klDiv κ _
  rw [lintegral_add_left hmeas_mi]
  congr 1
  · rw [condMutualInfoRV_def]
    dsimp only
    rw [hρ_fst]
    exact lintegral_congr_ae (hae_cond.mono fun y hy ↦ by dsimp only; rw [hy])
  · rw [← hPYX_fst]
    exact lintegral_congr_ae (hae_YZ.mono fun y hy ↦ by dsimp only; rw [hy])

/-- **CEB variational upper bound**: the expected CEB KL divergence upper-bounds the conditional
mutual information $I(X; Z \mid Y)$. -/
theorem condMutualInfoRV_le_cebExpectedVariationalKL
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (eZGivenX : Kernel α γ) [IsMarkovKernel eZGivenX]
    (qZGivenY : Kernel β γ) [IsMarkovKernel qZGivenY]
    (hEnc : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst)) :
    condMutualInfoRV X Z Y P ≤
      cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
        (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [cebExpectedVariationalKL_eq_condMutualInfoRV_add hX hY hZ eZGivenX qZGivenY hEnc]
  exact le_self_add

/-- **CEB variational tightness**: when $q_{Z \mid Y}(\cdot \mid y) = p_{Z \mid Y}(\cdot \mid y)$
for $P_Y$-almost every $y$, the CEB variational upper bound is tight. -/
theorem cebExpectedVariationalKL_eq_condMutualInfoRV_of_ae_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (eZGivenX : Kernel α γ) [IsMarkovKernel eZGivenX]
    (qZGivenY : Kernel β γ) [IsMarkovKernel qZGivenY]
    (hEnc : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst))
    (htight : ∀ᵐ y ∂(P.map Y),
      qZGivenY y = (P.map fun ω ↦ (Y ω, Z ω)).condKernel y) :
    cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
        (P.map fun ω ↦ (X ω, Y ω)) =
      condMutualInfoRV X Z Y P := by
  rw [cebExpectedVariationalKL_eq_condMutualInfoRV_add hX hY hZ eZGivenX qZGivenY hEnc]
  have hzero : ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel y) (qZGivenY y)
      ∂(P.map Y) = 0 := by
    refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
    · exact (Kernel.measurable_klDiv _ qZGivenY).aemeasurable
    · filter_upwards [htight] with y hy
      simp [hy]
  rw [hzero, add_zero]

/-- **CEB variational tightness equivalence**: when $I(X; Z \mid Y) < \infty$, the CEB
variational bound is tight if and only if $q_{Z \mid Y}(\cdot \mid y) = p_{Z \mid Y}(\cdot \mid y)$
for $P_Y$-almost every $y$. -/
theorem cebExpectedVariationalKL_eq_condMutualInfoRV_iff
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (eZGivenX : Kernel α γ) [IsMarkovKernel eZGivenX]
    (qZGivenY : Kernel β γ) [IsMarkovKernel qZGivenY]
    (hEnc : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst))
    (hfin : condMutualInfoRV X Z Y P ≠ ∞) :
    cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
        (P.map fun ω ↦ (X ω, Y ω)) =
      condMutualInfoRV X Z Y P ↔
      ∀ᵐ y ∂(P.map Y), qZGivenY y = (P.map fun ω ↦ (Y ω, Z ω)).condKernel y := by
  constructor
  · intro heq
    rw [cebExpectedVariationalKL_eq_condMutualInfoRV_add hX hY hZ eZGivenX qZGivenY hEnc] at heq
    have hzero : ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel y) (qZGivenY y)
        ∂(P.map Y) = 0 := by
      have h' : condMutualInfoRV X Z Y P +
          ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel y) (qZGivenY y) ∂(P.map Y) =
          condMutualInfoRV X Z Y P + 0 := by simpa using heq
      exact (ENNReal.add_right_inj hfin).mp h'
    have hae := (lintegral_eq_zero_iff (Kernel.measurable_klDiv _ qZGivenY)).mp hzero
    filter_upwards [hae] with y hy
    simp only [Pi.zero_apply] at hy
    exact (klDiv_eq_zero_iff.mp hy).symm
  · exact cebExpectedVariationalKL_eq_condMutualInfoRV_of_ae_eq hX hY hZ eZGivenX qZGivenY hEnc

end CEBVariational

section MarkovAndCardinality

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace Ω]

/-- **Markov chain mutual information decomposition** (`methodology.tex`,
Section `sec:methodology:MI`): if $Y \to X \to Z$ is a Markov chain (i.e., $I(Y; Z \mid X) = 0$),
then $I(X; Z) = I(Z; Y) + I(X; Z \mid Y)$. -/
theorem markov_mutualInfoRV_eq_add
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hMarkov : condMutualInfoRV Y Z X P = 0) :
    mutualInfoRV X Z P = mutualInfoRV Z Y P + condMutualInfoRV X Z Y P := by
  have h1 := mutualInfoRV_prod_right_eq_add hZ hX hY
  have h2 := mutualInfoRV_prod_right_eq_add hZ hY hX
  have hswap : mutualInfoRV Z (fun ω ↦ (X ω, Y ω)) P =
      mutualInfoRV Z (fun ω ↦ (Y ω, X ω)) P := by
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le hZ (hY.prodMk hX) measurable_id measurable_swap
      exact hle
    · have hle := mutualInfoRV_comp_le hZ (hX.prodMk hY) measurable_id measurable_swap
      exact hle
  rw [hswap, h2, condMutualInfoRV_comm hZ hY hX, hMarkov, add_zero,
    mutualInfoRV_comm hZ hX, condMutualInfoRV_comm hZ hX hY] at h1
  exact h1

end MarkovAndCardinality

section CardinalityBounds

/-- **Class-cardinality mutual information bound** (`methodology.tex`,
Section `sec:methodology:MI`): for a discrete class label $Y : \Omega \to \mathrm{Fin}\, c$ with
$c > 0$, $I(Z; Y) \le \log c$. -/
theorem mutualInfoRV_le_log_card
    {γ Ω : Type*} [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace Ω] {c : ℕ} (hc : 0 < c) {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin c} {Z : Ω → γ}
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    mutualInfoRV Z Y P ≤ ENNReal.ofReal (Real.log c) := by
  have hne : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hunit : mutualInfoRV Y (fun _ : Ω ↦ ()) P = 0 := by
    rw [mutualInfoRV_eq_zero_iff_indepFun hY aemeasurable_const]
    exact indepFun_const_right Y ()
  have heq : mutualInfoRV Z Y P = condMutualInfoRV Y Z (fun _ : Ω ↦ ()) P := by
    have hprod := mutualInfoRV_prod_right_eq_add hY hZ (aemeasurable_const (b := ()))
    rw [hunit, zero_add] at hprod
    have hproj : mutualInfoRV Y (fun ω ↦ (Z ω, ())) P = mutualInfoRV Y Z P := by
      refine le_antisymm ?_ ?_
      · exact mutualInfoRV_comp_le hY hZ measurable_id
          (measurable_id.prodMk measurable_const)
      · exact mutualInfoRV_comp_le hY (hZ.prodMk aemeasurable_const)
          measurable_id measurable_fst
    rw [mutualInfoRV_comm hZ hY, ← hproj, hprod]
  rw [heq]
  refine (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hY hZ aemeasurable_const).trans ?_
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rw [shannonEntropyRVReal_def]
  simpa using shannonEntropyReal_le_log_card (P.map Y)

/-- Under the Markov chain $Y \to X \to Z$, $I(X; Z \mid Y) \le I(X; Z)$. -/
theorem condMutualInfoRV_le_mutualInfoRV_of_markov
    {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hMarkov : condMutualInfoRV Y Z X P = 0) :
    condMutualInfoRV X Z Y P ≤ mutualInfoRV X Z P := by
  rw [markov_mutualInfoRV_eq_add hX hY hZ hMarkov]
  exact le_add_self

/-- Under the Markov chain $Y \to X \to Z$ with $c > 0$ classes,
$I(X; Z) \le I(X; Z \mid Y) + \log c$. -/
theorem mutualInfoRV_le_condMutualInfoRV_add_log_card
    {α γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    [MeasurableSpace Ω] {c : ℕ} [NeZero c] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → Fin c} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hMarkov : condMutualInfoRV Y Z X P = 0) :
    mutualInfoRV X Z P ≤ condMutualInfoRV X Z Y P + ENNReal.ofReal (Real.log c) := by
  have h1 : mutualInfoRV X Z P = mutualInfoRV Z Y P + condMutualInfoRV X Z Y P :=
    markov_mutualInfoRV_eq_add hX hY hZ hMarkov
  have h2 : mutualInfoRV Z Y P ≤ ENNReal.ofReal (Real.log c) :=
    mutualInfoRV_le_log_card (NeZero.pos c) hY hZ
  rw [h1, add_comm]
  exact add_le_add_right h2 _

end CardinalityBounds

section DoEBounds

private lemma rnDeriv_mul_log_integrable_to_llr {γ : Type*} [MeasurableSpace γ]
    (m pZ : Measure γ) [SigmaFinite m] [IsProbabilityMeasure pZ]
    (hpm : pZ ≪ m)
    (hp_int : Integrable (fun z ↦ (pZ.rnDeriv m z).toReal * Real.log (pZ.rnDeriv m z).toReal) m) :
    Integrable (fun z ↦ Real.log (pZ.rnDeriv m z).toReal) pZ ∧
      relDiffEntropy m pZ = ((-∫ z, Real.log (pZ.rnDeriv m z).toReal ∂pZ : ℝ) : EReal) ∧
      relDiffEntropy m pZ ≠ ⊥ ∧ relDiffEntropy m pZ ≠ ⊤ := by
  have hp_llr : Integrable (llr pZ m) pZ := (integrable_rnDeriv_mul_log_iff hpm).mp hp_int
  have hlog_p : Integrable (fun z ↦ Real.log (pZ.rnDeriv m z).toReal) pZ := by
    simpa [llr_def] using hp_llr
  have hrel : relDiffEntropy m pZ =
      ((-∫ z, Real.log (pZ.rnDeriv m z).toReal ∂pZ : ℝ) : EReal) := by
    rw [relDiffEntropy_eq_neg_integral_llr hpm hp_int]
    simp only [llr_def]
  refine ⟨hlog_p, hrel, ?_, ?_⟩ <;> rw [hrel]
  · exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_top _

/-- **Cross-entropy / KL decomposition of the DoE marginal estimator** (`appendix.tex`,
Section `Why DoE?`): under absolute continuity (`pZ ≪ m`, `qZ ≪ m`, `pZ ≪ qZ`) and
log-density integrability,
$$\hat{H}(Z) = -\mathbb{E}_{p_Z}[\log(\mathrm{d}q_Z/\mathrm{d}m)]
  = H_m(p_Z) + D_{\mathrm{KL}}(p_Z \Vert q_Z),$$
with finite KL divergence $D_{\mathrm{KL}}(p_Z \Vert q_Z) \ne \infty$ and finite differential
entropy $H_m(p_Z) \ne \perp, \top$. -/
theorem doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv {γ : Type*} [MeasurableSpace γ]
    (m pZ qZ : Measure γ) [SigmaFinite m] [IsProbabilityMeasure pZ] [IsProbabilityMeasure qZ]
    (hpm : pZ ≪ m) (hqm : qZ ≪ m) (hpq : pZ ≪ qZ)
    (hp_int : Integrable (fun z ↦ (pZ.rnDeriv m z).toReal * Real.log (pZ.rnDeriv m z).toReal) m)
    (hq_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv m z).toReal) pZ) :
    klDiv pZ qZ ≠ ∞ ∧
      (doeMarginalEntropyEst m pZ qZ : EReal) = relDiffEntropy m pZ + (klDiv pZ qZ : EReal) := by
  obtain ⟨hlog_p, hrel, _, _⟩ := rnDeriv_mul_log_integrable_to_llr m pZ hpm hp_int
  have hllr_pq : llr pZ qZ =ᵐ[pZ] fun z ↦
      Real.log (pZ.rnDeriv m z).toReal - Real.log (qZ.rnDeriv m z).toReal := by
    have hmul := hpq.ae_le (Measure.rnDeriv_mul_rnDeriv' (μ := pZ) (ν := qZ) (κ := m) hqm)
    have hpos_q : ∀ᵐ z ∂pZ, (qZ.rnDeriv m z).toReal ≠ 0 := by
      filter_upwards [hpq.ae_le (Measure.rnDeriv_pos hqm),
        hpm.ae_le (Measure.rnDeriv_ne_top qZ m)] with z hz htop
      exact ENNReal.toReal_ne_zero.mpr ⟨hz.ne', htop⟩
    have hpos_pq : ∀ᵐ z ∂pZ, (pZ.rnDeriv qZ z).toReal ≠ 0 := by
      filter_upwards [Measure.rnDeriv_pos hpq,
        hpq.ae_le (Measure.rnDeriv_ne_top pZ qZ)] with z hz htop
      exact ENNReal.toReal_ne_zero.mpr ⟨hz.ne', htop⟩
    filter_upwards [hmul, hpos_q, hpos_pq] with z hmul_z hqz hpqz
    simp only [llr_def]
    have htoReal : (pZ.rnDeriv qZ z).toReal * (qZ.rnDeriv m z).toReal =
        (pZ.rnDeriv m z).toReal := by
      have hmul_z' : (pZ.rnDeriv qZ z) * (qZ.rnDeriv m z) = (pZ.rnDeriv m z) := hmul_z
      rw [← ENNReal.toReal_mul, hmul_z']
    rw [← htoReal, Real.log_mul hpqz hqz]
    ring
  have hint_pq : Integrable (llr pZ qZ) pZ :=
    (integrable_congr hllr_pq).mpr (hlog_p.sub hq_int)
  have hkl_ne_top : klDiv pZ qZ ≠ ∞ := by
    rw [ne_eq, klDiv_eq_top_iff]
    exact fun h ↦ h hpq hint_pq
  have hkl : klDiv pZ qZ =
      ENNReal.ofReal (∫ z, (Real.log (pZ.rnDeriv m z).toReal -
        Real.log (qZ.rnDeriv m z).toReal) ∂pZ) := by
    rw [klDiv_of_ac_of_integrable hpq hint_pq, probReal_univ, probReal_univ, add_sub_cancel_right]
    congr 1
    exact integral_congr_ae hllr_pq
  have hint_sub : ∫ z, (Real.log (pZ.rnDeriv m z).toReal -
      Real.log (qZ.rnDeriv m z).toReal) ∂pZ =
      (∫ z, Real.log (pZ.rnDeriv m z).toReal ∂pZ) -
        ∫ z, Real.log (qZ.rnDeriv m z).toReal ∂pZ :=
    integral_sub hlog_p hq_int
  have hkl_nn : 0 ≤ ∫ z, (Real.log (pZ.rnDeriv m z).toReal -
      Real.log (qZ.rnDeriv m z).toReal) ∂pZ := by
    rw [← integral_congr_ae hllr_pq]
    have h' := toReal_klDiv_of_measure_eq hpq (by simp)
    linarith [ENNReal.toReal_nonneg (a := klDiv pZ qZ)]
  refine ⟨hkl_ne_top, ?_⟩
  rw [doeMarginalEntropyEst_def, hrel, hkl, EReal.coe_ennreal_ofReal, max_eq_left hkl_nn,
    hint_sub, ← EReal.coe_add]
  congr 1
  ring

/-- **Real-valued DoE marginal decomposition**: under absolute continuity and log-density
integrability, $\hat{H}(Z) = H_m(p_Z) + D_{\mathrm{KL}}(p_Z \Vert q_Z)$ in $\mathbb{R}$, with
guaranteed finiteness of both `relDiffEntropy m pZ` and `klDiv pZ qZ`. -/
theorem doeMarginalEntropyEst_eq_toReal_add_toReal {γ : Type*} [MeasurableSpace γ]
    (m pZ qZ : Measure γ) [SigmaFinite m] [IsProbabilityMeasure pZ] [IsProbabilityMeasure qZ]
    (hpm : pZ ≪ m) (hqm : qZ ≪ m) (hpq : pZ ≪ qZ)
    (hp_int : Integrable (fun z ↦ (pZ.rnDeriv m z).toReal * Real.log (pZ.rnDeriv m z).toReal) m)
    (hq_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv m z).toReal) pZ) :
    doeMarginalEntropyEst m pZ qZ = (relDiffEntropy m pZ).toReal + (klDiv pZ qZ).toReal := by
  obtain ⟨_, _, hbot, htop⟩ := rnDeriv_mul_log_integrable_to_llr m pZ hpm hp_int
  obtain ⟨hkl_ne_top, hdecomp⟩ :=
    doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv m pZ qZ hpm hqm hpq hp_int hq_int
  have hrel_coe : relDiffEntropy m pZ = ((relDiffEntropy m pZ).toReal : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  have hkl_coe : (klDiv pZ qZ : EReal) = ((klDiv pZ qZ).toReal : EReal) :=
    (EReal.coe_ennreal_toReal hkl_ne_top).symm
  rw [hrel_coe, hkl_coe, ← EReal.coe_add] at hdecomp
  exact EReal.coe_eq_coe_iff.mp hdecomp

/-- **DoE marginal entropy upper bound** (`appendix.tex`, Section `Why DoE?`):
$\hat{H}(Z) = -\mathbb{E}_{p_Z}[\log(\mathrm{d}q_Z/\mathrm{d}m)] \ge H_m(p_Z)$. -/
theorem relDiffEntropy_le_doeMarginalEntropyEst {γ : Type*} [MeasurableSpace γ]
    (m pZ qZ : Measure γ) [SigmaFinite m] [IsProbabilityMeasure pZ] [IsProbabilityMeasure qZ]
    (hpm : pZ ≪ m) (hqm : qZ ≪ m) (hpq : pZ ≪ qZ)
    (hp_int : Integrable (fun z ↦ (pZ.rnDeriv m z).toReal * Real.log (pZ.rnDeriv m z).toReal) m)
    (hq_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv m z).toReal) pZ) :
    relDiffEntropy m pZ ≤ (doeMarginalEntropyEst m pZ qZ : EReal) := by
  rw [(doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv m pZ qZ hpm hqm hpq hp_int hq_int).2]
  conv_lhs => rw [← add_zero (relDiffEntropy m pZ)]
  exact add_le_add_right (EReal.coe_ennreal_nonneg _) _

/-- **DoE marginal entropy tightness**: under absolute continuity and log-density
integrability, $\hat{H}(Z) = H_m(p_Z)$ if and only if $p_Z = q_Z$. -/
theorem relDiffEntropy_eq_doeMarginalEntropyEst_iff {γ : Type*} [MeasurableSpace γ]
    (m pZ qZ : Measure γ) [SigmaFinite m] [IsProbabilityMeasure pZ] [IsProbabilityMeasure qZ]
    (hpm : pZ ≪ m) (hqm : qZ ≪ m) (hpq : pZ ≪ qZ)
    (hp_int : Integrable (fun z ↦ (pZ.rnDeriv m z).toReal * Real.log (pZ.rnDeriv m z).toReal) m)
    (hq_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv m z).toReal) pZ) :
    relDiffEntropy m pZ = (doeMarginalEntropyEst m pZ qZ : EReal) ↔ pZ = qZ := by
  obtain ⟨_, _, hbot, htop⟩ := rnDeriv_mul_log_integrable_to_llr m pZ hpm hp_int
  obtain ⟨hkl_ne_top, hdecomp⟩ :=
    doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv m pZ qZ hpm hqm hpq hp_int hq_int
  rw [hdecomp]
  set h : ℝ := (relDiffEntropy m pZ).toReal
  have hh : relDiffEntropy m pZ = (h : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hh]
  constructor
  · intro heq
    have hkl_coe : (klDiv pZ qZ : EReal) = ((klDiv pZ qZ).toReal : EReal) :=
      (EReal.coe_ennreal_toReal hkl_ne_top).symm
    rw [hkl_coe, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    have h0 : (klDiv pZ qZ).toReal = 0 := by linarith
    have hkl0 : klDiv pZ qZ = 0 := by
      rw [← ENNReal.ofReal_toReal hkl_ne_top, h0, ENNReal.ofReal_zero]
    exact klDiv_eq_zero_iff.mp hkl0
  · intro hp_eq
    subst hp_eq
    simp

/-- **Cross-entropy / KL decomposition of the DoE conditional entropy estimator** (`appendix.tex`,
Section `Why DoE?`): under fiberwise absolute continuity, log-density integrability, and $L^1(p_X)$
integrability of the fiber conditional differential entropies and variational cross-entropies,
$$\widehat{H}(Z \mid X)
  = -\mathbb{E}_{p_X \otimes p_{Z \mid X}}[\log(\mathrm{d}q_{Z \mid X}(\cdot \mid X)/\mathrm{d}m)]
  = H_m(Z \mid X) + \mathbb{E}_{p_X}[D_{\mathrm{KL}}(p_{Z \mid X} \Vert q_{Z \mid X})],$$
with finite expected conditional KL divergence. -/
theorem doeCondEntropyEst_eq_condDiffEntropyReal_add_klDiv {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ]
    (m : Measure γ) [SigmaFinite m] (pX : Measure α)
    (pZGivenX qZGivenX : Kernel α γ) [IsMarkovKernel pZGivenX] [IsMarkovKernel qZGivenX]
    (hp_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ m)
    (hq_ac : ∀ᵐ x ∂pX, qZGivenX x ≪ m)
    (hpq_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ qZGivenX x)
    (hp_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ ((pZGivenX x).rnDeriv m z).toReal *
        Real.log ((pZGivenX x).rnDeriv m z).toReal) m)
    (hq_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ Real.log ((qZGivenX x).rnDeriv m z).toReal) (pZGivenX x))
    (hEnt_int : Integrable (fun x ↦ (relDiffEntropy m (pZGivenX x)).toReal) pX)
    (hCross_int : Integrable
      (fun x ↦ ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) pX) :
    (∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX) ≠ ∞ ∧
      doeCondEntropyEst m pX pZGivenX qZGivenX =
        condDiffEntropyReal m pX pZGivenX +
          (∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX).toReal := by
  have hfiber : ∀ᵐ x ∂pX,
      klDiv (pZGivenX x) (qZGivenX x) ≠ ∞ ∧
      -(∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) =
        (relDiffEntropy m (pZGivenX x)).toReal +
          (klDiv (pZGivenX x) (qZGivenX x)).toReal := by
    filter_upwards [hp_ac, hq_ac, hpq_ac, hp_int, hq_int] with x hx_p hx_q hx_pq hx_pi hx_qi
    refine ⟨?_, ?_⟩
    · exact (doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv m (pZGivenX x) (qZGivenX x)
        hx_p hx_q hx_pq hx_pi hx_qi).1
    · rw [← doeMarginalEntropyEst_def]
      exact doeMarginalEntropyEst_eq_toReal_add_toReal m (pZGivenX x) (qZGivenX x)
        hx_p hx_q hx_pq hx_pi hx_qi
  have hkl_int : Integrable (fun x ↦ (klDiv (pZGivenX x) (qZGivenX x)).toReal) pX := by
    have hdiff_int : Integrable
        (fun x ↦ -(∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) -
          (relDiffEntropy m (pZGivenX x)).toReal) pX := hCross_int.neg.sub hEnt_int
    refine hdiff_int.congr (hfiber.mono fun x hx ↦ ?_)
    linarith [hx.2]
  have hlint_eq : ∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX =
      ENNReal.ofReal (∫ x, (klDiv (pZGivenX x) (qZGivenX x)).toReal ∂pX) := by
    rw [ofReal_integral_eq_lintegral_ofReal hkl_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hfiber.mono fun x hx ↦ (ENNReal.ofReal_toReal hx.1).symm)
  have hlint_ne_top : (∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX) ≠ ∞ := by
    rw [hlint_eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨hlint_ne_top, ?_⟩
  have hnn : 0 ≤ ∫ x, (klDiv (pZGivenX x) (qZGivenX x)).toReal ∂pX :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  rw [hlint_eq, ENNReal.toReal_ofReal hnn, doeCondEntropyEst_def, condDiffEntropyReal_def,
    ← integral_add hEnt_int hkl_int]
  rw [← integral_neg]
  exact integral_congr_ae (hfiber.mono fun x hx ↦ hx.2)

/-- **DoE conditional entropy upper bound** (`appendix.tex`, Section `Why DoE?`):
under absolute continuity and integrability, the conditional cross-entropy estimator upper-bounds
the true conditional differential entropy: $\widehat{H}(Z \mid X) \ge H_m(Z \mid X)$. -/
theorem doeCondEntropyEst_ge {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m : Measure γ) [SigmaFinite m] (pX : Measure α)
    (pZGivenX qZGivenX : Kernel α γ) [IsMarkovKernel pZGivenX] [IsMarkovKernel qZGivenX]
    (hp_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ m)
    (hq_ac : ∀ᵐ x ∂pX, qZGivenX x ≪ m)
    (hpq_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ qZGivenX x)
    (hp_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ ((pZGivenX x).rnDeriv m z).toReal *
        Real.log ((pZGivenX x).rnDeriv m z).toReal) m)
    (hq_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ Real.log ((qZGivenX x).rnDeriv m z).toReal) (pZGivenX x))
    (hEnt_int : Integrable (fun x ↦ (relDiffEntropy m (pZGivenX x)).toReal) pX)
    (hCross_int : Integrable
      (fun x ↦ ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) pX) :
    condDiffEntropyReal m pX pZGivenX ≤ doeCondEntropyEst m pX pZGivenX qZGivenX := by
  rw [(doeCondEntropyEst_eq_condDiffEntropyReal_add_klDiv m pX pZGivenX qZGivenX
    hp_ac hq_ac hpq_ac hp_int hq_int hEnt_int hCross_int).2]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **Kernel-level DoE conditional entropy upper bound in `EReal`** (`appendix.tex`, Section
`Why DoE?`). -/
theorem doeCondEntropy_le_add_expected_klDiv {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m : Measure γ) [SigmaFinite m] (pX : Measure α)
    (pZGivenX qZGivenX : Kernel α γ) [IsMarkovKernel pZGivenX] [IsMarkovKernel qZGivenX]
    (hp_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ m)
    (hq_ac : ∀ᵐ x ∂pX, qZGivenX x ≪ m)
    (hpq_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ qZGivenX x)
    (hp_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ ((pZGivenX x).rnDeriv m z).toReal *
        Real.log ((pZGivenX x).rnDeriv m z).toReal) m)
    (hq_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ Real.log ((qZGivenX x).rnDeriv m z).toReal) (pZGivenX x))
    (hEnt_int : Integrable (fun x ↦ (relDiffEntropy m (pZGivenX x)).toReal) pX)
    (hCross_int : Integrable
      (fun x ↦ ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) pX) :
    (condDiffEntropyReal m pX pZGivenX : EReal) ≤
      (doeCondEntropyEst m pX pZGivenX qZGivenX : EReal) :=
  EReal.coe_le_coe_iff.mpr (doeCondEntropyEst_ge m pX pZGivenX qZGivenX
    hp_ac hq_ac hpq_ac hp_int hq_int hEnt_int hCross_int)

/-- **DoE mutual information bias decomposition** (`appendix.tex`, Section `Why DoE?`):
for true marginal law $p_Z = p_{Z \mid X} \circ_m p_X$, variational marginal $q_Z$, and
conditional kernels $p_{Z \mid X}, q_{Z \mid X}$ satisfying absolute continuity and log-density
integrability,
$$\hat{I}_{\mathrm{DoE}}
  = \bigl(H_m(p_Z) - H_m(Z \mid X)\bigr) -
    \Bigl(\mathbb{E}_{p_X}[D_{\mathrm{KL}}(p_{Z \mid X} \Vert q_{Z \mid X})] -
      D_{\mathrm{KL}}(p_Z \Vert q_Z)\Bigr),$$
with finite expected conditional KL and finite marginal KL divergences. -/
theorem doeMutualInfoEst_decomp {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (m qZ : Measure γ) [SigmaFinite m] [IsProbabilityMeasure qZ]
    (pX : Measure α) [IsProbabilityMeasure pX]
    (pZGivenX qZGivenX : Kernel α γ) [IsMarkovKernel pZGivenX] [IsMarkovKernel qZGivenX]
    (hm_ac : (pZGivenX ∘ₘ pX) ≪ m)
    (hqm : qZ ≪ m)
    (hmq_ac : (pZGivenX ∘ₘ pX) ≪ qZ)
    (hm_int : Integrable (fun z ↦ ((pZGivenX ∘ₘ pX).rnDeriv m z).toReal *
      Real.log ((pZGivenX ∘ₘ pX).rnDeriv m z).toReal) m)
    (hqm_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv m z).toReal) (pZGivenX ∘ₘ pX))
    (hp_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ m)
    (hq_ac : ∀ᵐ x ∂pX, qZGivenX x ≪ m)
    (hpq_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ qZGivenX x)
    (hp_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ ((pZGivenX x).rnDeriv m z).toReal *
        Real.log ((pZGivenX x).rnDeriv m z).toReal) m)
    (hq_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ Real.log ((qZGivenX x).rnDeriv m z).toReal) (pZGivenX x))
    (hEnt_int : Integrable (fun x ↦ (relDiffEntropy m (pZGivenX x)).toReal) pX)
    (hCross_int : Integrable
      (fun x ↦ ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) pX) :
    klDiv (pZGivenX ∘ₘ pX) qZ ≠ ∞ ∧
      (∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX) ≠ ∞ ∧
      doeMutualInfoEst m qZ pX pZGivenX qZGivenX =
        ((relDiffEntropy m (pZGivenX ∘ₘ pX)).toReal - condDiffEntropyReal m pX pZGivenX) -
          ((∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX).toReal -
            (klDiv (pZGivenX ∘ₘ pX) qZ).toReal) := by
  have hm_fin :=
    (doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv m (pZGivenX ∘ₘ pX) qZ
      hm_ac hqm hmq_ac hm_int hqm_int).1
  have hm_real :=
    doeMarginalEntropyEst_eq_toReal_add_toReal m (pZGivenX ∘ₘ pX) qZ
      hm_ac hqm hmq_ac hm_int hqm_int
  obtain ⟨hc_fin, hc_real⟩ :=
    doeCondEntropyEst_eq_condDiffEntropyReal_add_klDiv m pX pZGivenX qZGivenX
      hp_ac hq_ac hpq_ac hp_int hq_int hEnt_int hCross_int
  refine ⟨hm_fin, hc_fin, ?_⟩
  rw [doeMutualInfoEst_def, hm_real, hc_real]
  ring

/-- **Euclidean-space DoE mutual information identity with exact `mutualInfo (pX ⊗ₘ pZGivenX)`**:
on `EuclideanSpace ℝ ι` relative to Lebesgue measure `volume` (with square-integrable marginal
`pZGivenX ∘ₘ pX`),
$$\hat{I}_{\mathrm{DoE}} = I(X; Z) -
  \Bigl(\mathbb{E}_{p_X}[D_{\mathrm{KL}}(p_{Z \mid X} \Vert q_{Z \mid X})] -
    D_{\mathrm{KL}}(p_Z \Vert q_Z)\Bigr),$$
and whenever the marginal KL gap does not exceed the expected conditional KL gap,
$\hat{I}_{\mathrm{DoE}} \le I(X; Z)$. -/
theorem doeMutualInfoEst_le_toReal_mutualInfo_euclidean {α ι : Type*}
    [MeasurableSpace α] [Fintype ι]
    (qZ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure qZ]
    (pX : Measure α) [IsProbabilityMeasure pX]
    (pZGivenX qZGivenX : Kernel α (EuclideanSpace ℝ ι))
    [IsMarkovKernel pZGivenX] [IsMarkovKernel qZGivenX]
    (h2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (pZGivenX ∘ₘ pX))
    (hm_ac : (pZGivenX ∘ₘ pX) ≪ volume)
    (hqm : qZ ≪ volume)
    (hmq_ac : (pZGivenX ∘ₘ pX) ≪ qZ)
    (hm_int : Integrable (fun z ↦ ((pZGivenX ∘ₘ pX).rnDeriv volume z).toReal *
      Real.log ((pZGivenX ∘ₘ pX).rnDeriv volume z).toReal) volume)
    (hqm_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv volume z).toReal) (pZGivenX ∘ₘ pX))
    (hp_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ volume)
    (hq_ac : ∀ᵐ x ∂pX, qZGivenX x ≪ volume)
    (hpq_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ qZGivenX x)
    (hp_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ ((pZGivenX x).rnDeriv volume z).toReal *
        Real.log ((pZGivenX x).rnDeriv volume z).toReal) volume)
    (hq_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ Real.log ((qZGivenX x).rnDeriv volume z).toReal) (pZGivenX x))
    (hEnt_int : Integrable (fun x ↦ (relDiffEntropy volume (pZGivenX x)).toReal) pX)
    (hCross_int : Integrable
      (fun x ↦ ∫ z, Real.log ((qZGivenX x).rnDeriv volume z).toReal ∂(pZGivenX x)) pX)
    (hkl : klDiv (pZGivenX ∘ₘ pX) qZ ≤ ∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX) :
    doeMutualInfoEst volume qZ pX pZGivenX qZGivenX ≤ (mutualInfo (pX ⊗ₘ pZGivenX)).toReal := by
  have hae_bot : ∀ᵐ x ∂pX, relDiffEntropy volume (pZGivenX x) ≠ ⊥ := by
    filter_upwards [hp_ac, hp_int] with x hxp hxi
    exact (rnDeriv_mul_log_integrable_to_llr volume (pZGivenX x) hxp hxi).2.2.1
  have hmi_eq := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2 hae_bot hEnt_int
  obtain ⟨_, hc_fin, hdecomp⟩ :=
    doeMutualInfoEst_decomp volume qZ pX pZGivenX qZGivenX hm_ac hqm hmq_ac hm_int hqm_int
      hp_ac hq_ac hpq_ac hp_int hq_int hEnt_int hCross_int
  have hkl_real : (klDiv (pZGivenX ∘ₘ pX) qZ).toReal ≤
      (∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX).toReal :=
    ENNReal.toReal_mono hc_fin hkl
  linarith

/-- **DoE mutual information lower-bound condition** (`appendix.tex`, Section `Why DoE?`):
whenever the marginal KL divergence does not exceed the expected conditional KL divergence (with
guarded finiteness `≠ ∞` in `ℝ≥0∞` via absolute continuity and log-density integrability),
$\hat{I}_{\mathrm{DoE}} \le H_m(p_Z) - H_m(Z \mid X)$. -/
theorem doeMutualInfoEst_le_of_kl_le {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {m qZ : Measure γ} [SigmaFinite m] [IsProbabilityMeasure qZ]
    {pX : Measure α} [IsProbabilityMeasure pX]
    {pZGivenX qZGivenX : Kernel α γ} [IsMarkovKernel pZGivenX] [IsMarkovKernel qZGivenX]
    (hm_ac : (pZGivenX ∘ₘ pX) ≪ m)
    (hqm : qZ ≪ m)
    (hmq_ac : (pZGivenX ∘ₘ pX) ≪ qZ)
    (hm_int : Integrable (fun z ↦ ((pZGivenX ∘ₘ pX).rnDeriv m z).toReal *
      Real.log ((pZGivenX ∘ₘ pX).rnDeriv m z).toReal) m)
    (hqm_int : Integrable (fun z ↦ Real.log (qZ.rnDeriv m z).toReal) (pZGivenX ∘ₘ pX))
    (hp_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ m)
    (hq_ac : ∀ᵐ x ∂pX, qZGivenX x ≪ m)
    (hpq_ac : ∀ᵐ x ∂pX, pZGivenX x ≪ qZGivenX x)
    (hp_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ ((pZGivenX x).rnDeriv m z).toReal *
        Real.log ((pZGivenX x).rnDeriv m z).toReal) m)
    (hq_int : ∀ᵐ x ∂pX,
      Integrable (fun z ↦ Real.log ((qZGivenX x).rnDeriv m z).toReal) (pZGivenX x))
    (hEnt_int : Integrable (fun x ↦ (relDiffEntropy m (pZGivenX x)).toReal) pX)
    (hCross_int : Integrable
      (fun x ↦ ∫ z, Real.log ((qZGivenX x).rnDeriv m z).toReal ∂(pZGivenX x)) pX)
    (hkl : klDiv (pZGivenX ∘ₘ pX) qZ ≤ ∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX) :
    doeMutualInfoEst m qZ pX pZGivenX qZGivenX ≤
      (relDiffEntropy m (pZGivenX ∘ₘ pX)).toReal - condDiffEntropyReal m pX pZGivenX := by
  obtain ⟨_, hc_fin, hdecomp⟩ :=
    doeMutualInfoEst_decomp m qZ pX pZGivenX qZGivenX hm_ac hqm hmq_ac hm_int hqm_int
      hp_ac hq_ac hpq_ac hp_int hq_int hEnt_int hCross_int
  have hkl_real : (klDiv (pZGivenX ∘ₘ pX) qZ).toReal ≤
      (∫⁻ x, klDiv (pZGivenX x) (qZGivenX x) ∂pX).toReal :=
    ENNReal.toReal_mono hc_fin hkl
  linarith

end DoEBounds

section LogisticDensity

/-- **Logistic negative log-density** (`appendix.tex`, Section `Why DoE?`):
for scale $s > 0$ and $w = (y - \mu) / s$,
$-\log p(y \mid \mu, s) = w + 2\,\mathrm{softplus}(-w) + \log s$. -/
theorem neg_log_logisticPDF (mu : ℝ) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    -Real.log (logisticPDF mu s y) =
      (y - mu) / s + 2 * softplus (-((y - mu) / s)) + Real.log s := by
  rw [logisticPDF_def mu hs y, softplus_def]
  set w := (y - mu) / s
  have h2 : 0 < (1 + Real.exp (-w)) ^ 2 := by positivity
  rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hs h2).ne',
    Real.log_exp, Real.log_mul hs.ne' h2.ne', Real.log_pow]
  ring

/-- **Factorized Logistic negative log-density** (`appendix.tex`, Section `Why DoE?`):
for coordinate scales $s_i > 0$,
$-\log p(y \mid \mu, s) = \sum_{i=1}^d (w_i + 2\,\mathrm{softplus}(-w_i) + \log s_i)$. -/
theorem neg_log_factorizedLogisticPDF {d : ℕ} (mu : Fin d → ℝ) {s : Fin d → ℝ}
    (hs : ∀ i, 0 < s i) (y : Fin d → ℝ) :
    -Real.log (factorizedLogisticPDF mu s y) =
      ∑ i : Fin d,
        ((y i - mu i) / s i + 2 * softplus (-((y i - mu i) / s i)) + Real.log (s i)) := by
  rw [factorizedLogisticPDF_def,
    Real.log_prod fun i _ ↦ (logisticPDF_pos (mu i) (hs i) (y i)).ne', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact neg_log_logisticPDF (mu i) (hs i) (y i)

/-- **Batch NLL identity for factorized Logistic DoE** (`appendix.tex`, Section `Why DoE?`):
the softplus-based batch loss $\mathcal{L}(Y)$ equals the batch-averaged negative log-likelihood
of the diagonal factorized Logistic density. -/
theorem logisticBatchNLL_eq_mean_neg_log_factorizedLogisticPDF {B d : ℕ}
    (mu : Fin d → ℝ) {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) (Y : Fin B → Fin d → ℝ) :
    logisticBatchNLL mu s Y =
      ((B : ℝ)⁻¹) * ∑ b : Fin B, -Real.log (factorizedLogisticPDF mu s (Y b)) := by
  rw [logisticBatchNLL_def]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact (neg_log_factorizedLogisticPDF mu hs (Y b)).symm

/-- **Normalization of the Logistic density**: for any location $\mu \in \mathbb{R}$ and scale
$s > 0$, $\int_{-\infty}^{\infty} p(y \mid \mu, s)\,\mathrm{d}y = 1$. -/
theorem integral_logisticPDF_eq_one (mu : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ y : ℝ, logisticPDF mu s y = 1 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure mu s) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure hs mu
  have hw := TauCeti.Probability.logisticMeasure_eq_withDensity mu s
  have huniv :
      ((volume : Measure ℝ).withDensity (TauCeti.Probability.logisticPDF mu s)) Set.univ = 1 := by
    rw [← hw]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  have heq : (fun y : ℝ ↦ TauCeti.Probability.logisticPDF mu s y) =
      fun y : ℝ ↦ ENNReal.ofReal (logisticPDF mu s y) :=
    funext (TauCeti.Probability.logisticPDF_eq_ofReal mu s)
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal
    (TauCeti.Probability.integrable_logisticPDFReal mu s)
    (ae_of_all _ (TauCeti.Probability.logisticPDFReal_nonneg mu s))] at huniv
  have hnn : 0 ≤ ∫ y : ℝ, logisticPDF mu s y :=
    integral_nonneg (TauCeti.Probability.logisticPDFReal_nonneg mu s)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one] at huniv
  exact huniv

end LogisticDensity

section ContrastiveDoE

/-- **Multi-sample contrastive conditional DoE objective** (`appendix.tex`, eq. (10)):
$$\mathcal{L}_{\mathrm{cond}} = \sum_{i=1}^B \sum_{k=1}^K \left[
  \log q_\theta(z_i^{(k)} \mid x_i) - \log\!\left(
    \sum_{k'=1}^K q_\theta(z_i^{(k')} \mid x_i) + \sum_{m=1}^M q_\theta(z_{i,m}^{-} \mid x_i)
  \right)\right].$$ -/
noncomputable def doeContrastiveObj {α γ : Type*} {B K M : ℕ}
    (q : α → γ → ℝ) (x : Fin B → α)
    (zPos : Fin B → Fin K → γ) (zNeg : Fin B → Fin M → γ) : ℝ :=
  ∑ i : Fin B, ∑ k : Fin K,
    (Real.log (q (x i) (zPos i k)) -
      Real.log ((∑ k' : Fin K, q (x i) (zPos i k')) + ∑ m : Fin M, q (x i) (zNeg i m)))

theorem doeContrastiveObj_def {α γ : Type*} {B K M : ℕ}
    (q : α → γ → ℝ) (x : Fin B → α)
    (zPos : Fin B → Fin K → γ) (zNeg : Fin B → Fin M → γ) :
    doeContrastiveObj q x zPos zNeg =
      ∑ i : Fin B, ∑ k : Fin K,
        (Real.log (q (x i) (zPos i k)) -
          Real.log ((∑ k' : Fin K, q (x i) (zPos i k')) + ∑ m : Fin M, q (x i) (zNeg i m))) := by
  rfl

/-- **Non-positivity of the contrastive DoE objective**: whenever the density model $q$ is
strictly positive on all positive and negative samples, $\mathcal{L}_{\mathrm{cond}} \le 0$. -/
theorem doeContrastiveObj_nonpos {α γ : Type*} {B K M : ℕ}
    (q : α → γ → ℝ) (x : Fin B → α)
    (zPos : Fin B → Fin K → γ) (zNeg : Fin B → Fin M → γ)
    (hPos : ∀ i k, 0 < q (x i) (zPos i k))
    (hNeg : ∀ i m, 0 ≤ q (x i) (zNeg i m)) :
    doeContrastiveObj q x zPos zNeg ≤ 0 := by
  rw [doeContrastiveObj_def]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun k _ ↦ ?_
  have hle_pos : q (x i) (zPos i k) ≤ ∑ k' : Fin K, q (x i) (zPos i k') :=
    Finset.single_le_sum (fun k' _ ↦ (hPos i k').le) (Finset.mem_univ k)
  have hneg_nn : 0 ≤ ∑ m : Fin M, q (x i) (zNeg i m) :=
    Finset.sum_nonneg fun m _ ↦ hNeg i m
  have hle : q (x i) (zPos i k) ≤
      (∑ k' : Fin K, q (x i) (zPos i k')) + ∑ m : Fin M, q (x i) (zNeg i m) := by linarith
  exact sub_nonpos.mpr (Real.log_le_log (hPos i k) hle)

end ContrastiveDoE

section Witnesses

private lemma gaussianReal_Ioo_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal m v (Set.Ioo a b) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hvol : volume (Set.Ioo a b) = 0 := gaussianReal_absolutelyContinuous' m hv h0
  rw [Real.volume_Ioo] at hvol
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma gaussianReal_Iic_strictMono (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono fun a : ℝ ↦ gaussianReal m v (Set.Iic a) := by
  intro a b hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioo a b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
  have hunion : Set.Iic a ∪ Set.Ioo a b ⊆ Set.Iic b :=
    Set.union_subset (Set.Iic_subset_Iic.mpr hab.le) fun _ hx ↦ hx.2.le
  have hpos : 0 < gaussianReal m v (Set.Ioo a b) := gaussianReal_Ioo_pos m hv hab
  have hadd : gaussianReal m v (Set.Iic a) + gaussianReal m v (Set.Ioo a b) ≤
      gaussianReal m v (Set.Iic b) := by
    rw [← measure_union hdisj measurableSet_Ioo]
    exact measure_mono hunion
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne') hadd

private lemma gaussianReal_Iic_zero_eq (x : ℝ) :
    gaussianReal x 1 (Set.Iic 0) = gaussianReal 0 1 (Set.Iic (-x)) := by
  have hmap : gaussianReal x 1 = (gaussianReal 0 1).map (· + x) := by
    simpa [zero_add] using (gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) x).symm
  have hm : Measurable fun z : ℝ ↦ z + x := measurable_id.add_const x
  rw [hmap, Measure.map_apply hm measurableSet_Iic]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Non-degenerate joint-hypothesis witness for the CEB variational decomposition and
Markov chain class-cardinality bound: binary label $Y \in \mathrm{Fin}\, 2$, continuous feature
$X \in \mathbb{R}$, and representation $Z \in \mathbb{R}$ forming a non-trivial Markov chain
$Y \to X \to Z$. -/
theorem exists_ceb_and_markov_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → Fin 2) (X Z : Ω → ℝ)
      (eZGivenX : Kernel ℝ ℝ) (qZGivenY : Kernel (Fin 2) ℝ),
      IsMarkovKernel eZGivenX ∧ IsMarkovKernel qZGivenY ∧
      AEMeasurable X P ∧ AEMeasurable Y P ∧ AEMeasurable Z P ∧
      (P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
        (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst)) ∧
      cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
          (P.map fun ω ↦ (X ω, Y ω)) =
        condMutualInfoRV X Z Y P +
          ∫⁻ y, klDiv ((P.map fun ω ↦ (Y ω, Z ω)).condKernel y) (qZGivenY y) ∂(P.map Y) ∧
      cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
          (P.map fun ω ↦ (X ω, Y ω)) ≠ ∞ ∧
      condMutualInfoRV X Z Y P ≠ ∞ ∧
      0 < condMutualInfoRV X Z Y P ∧
      condMutualInfoRV Y Z X P = 0 ∧
      0 < mutualInfoRV Z Y P ∧
      mutualInfoRV Z Y P ≤ ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV X Z P = mutualInfoRV Z Y P + condMutualInfoRV X Z Y P := by
  let eZGivenX : Kernel ℝ ℝ :=
    Kernel.mk (fun x : ℝ ↦ gaussianReal x 1)
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
  have heZ : IsMarkovKernel eZGivenX :=
    ⟨fun x ↦ show IsProbabilityMeasure (gaussianReal x 1) by infer_instance⟩
  let qZGivenY : Kernel (Fin 2) ℝ :=
    Kernel.mk (fun y : Fin 2 ↦ gaussianReal (y.val : ℝ) 2) Measurable.of_discrete
  have hqZ : IsMarkovKernel qZGivenY :=
    ⟨fun y ↦ show IsProbabilityMeasure (gaussianReal (y.val : ℝ) 2) by infer_instance⟩
  let μX : Measure ℝ := gaussianReal 0 1
  have hμX : IsProbabilityMeasure μX := inferInstance
  let P : Measure (ℝ × ℝ) := μX ⊗ₘ eZGivenX
  have hP : IsProbabilityMeasure P := inferInstance
  let f : ℝ → Fin 2 := fun x ↦ if x < 0 then 0 else 1
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Z : ℝ × ℝ → ℝ := Prod.snd
  let Y : ℝ × ℝ → Fin 2 := f ∘ X
  have hX : Measurable X := measurable_fst
  have hZ : Measurable Z := measurable_snd
  have hY : Measurable Y := hf.comp hX
  have hEnc : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ (eZGivenX.comap Prod.fst measurable_fst) := by
    let κ : Kernel (ℝ × Fin 2) ℝ :=
      eZGivenX.comap (mγ := (inferInstance : MeasurableSpace (ℝ × Fin 2))) Prod.fst measurable_fst
    change P.map (fun ω ↦ ((X ω, Y ω), Z ω)) = (P.map fun ω ↦ (X ω, Y ω)) ⊗ₘ κ
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply ((hX.prodMk hY).prodMk hZ) hS, Measure.compProd_apply hS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hS) (hX.prodMk hY)]
    rw [Measure.compProd_apply (((hX.prodMk hY).prodMk hZ) hS)]
    have hm_int : Measurable fun ω : ℝ × ℝ ↦ κ (X ω, Y ω) (Prod.mk (X ω, Y ω) ⁻¹' S) :=
      (Kernel.measurable_kernel_prodMk_left hS).comp (hX.prodMk hY)
    rw [Measure.lintegral_compProd hm_int]
    refine lintegral_congr fun x ↦ ?_
    have hconst : (fun z : ℝ ↦ κ (X (x, z), Y (x, z)) (Prod.mk (X (x, z), Y (x, z)) ⁻¹' S)) =
        fun _ ↦ eZGivenX x (Prod.mk (x, f x) ⁻¹' S) := by
      ext z
      dsimp only [κ, X, Y]
      rw [Kernel.comap_apply]
      rfl
    rw [hconst, lintegral_const, measure_univ, mul_one]
    rfl
  have hCEB := cebExpectedVariationalKL_eq_condMutualInfoRV_add
    hX.aemeasurable hY.aemeasurable hZ.aemeasurable eZGivenX qZGivenY hEnc
  have hCEB_ne_top : cebExpectedVariationalKL (fun x ↦ eZGivenX x) (fun y ↦ qZGivenY y)
      (P.map fun ω ↦ (X ω, Y ω)) ≠ ∞ := by
    rw [cebExpectedVariationalKL_def]
    have hkl_eq : (fun p : ℝ × Fin 2 ↦ klDiv (eZGivenX p.1) (qZGivenY p.2)) =
        fun p ↦ ENNReal.ofReal
          (2⁻¹ * (Real.log ((2 : ℝ) / 1) + ((1 : ℝ) + (p.1 - (p.2.val : ℝ)) ^ 2) / 2 - 1)) := by
      ext p
      exact klDiv_gaussianReal p.1 (p.2.val : ℝ) one_ne_zero (by norm_num)
    have hcast : Measurable fun y : Fin 2 ↦ (y.val : ℝ) := Measurable.of_discrete
    have hsub : Measurable fun p : ℝ × Fin 2 ↦ p.1 - (p.2.val : ℝ) :=
      measurable_fst.sub (hcast.comp measurable_snd)
    have hm_rhs : Measurable fun p : ℝ × Fin 2 ↦ ENNReal.ofReal
        (2⁻¹ * (Real.log ((2 : ℝ) / 1) + ((1 : ℝ) + (p.1 - (p.2.val : ℝ)) ^ 2) / 2 - 1)) :=
      Measurable.ennreal_ofReal (measurable_const.mul
        ((measurable_const.add ((measurable_const.add (hsub.pow_const 2)).div_const 2)).sub
          measurable_const))
    rw [hkl_eq, lintegral_map hm_rhs (hX.prodMk hY)]
    dsimp only [P]
    have hm_comp : Measurable fun ω : ℝ × ℝ ↦ ENNReal.ofReal
        (2⁻¹ * (Real.log ((2 : ℝ) / 1) +
          ((1 : ℝ) + ((X ω, Y ω).1 - ((X ω, Y ω).2.val : ℝ)) ^ 2) / 2 - 1)) :=
      hm_rhs.comp (hX.prodMk hY)
    rw [Measure.lintegral_compProd hm_comp]
    have h_inner : (fun x : ℝ ↦ ∫⁻ _z : ℝ, ENNReal.ofReal
        (2⁻¹ * (Real.log ((2 : ℝ) / 1) +
          ((1 : ℝ) + (x - ((f x).val : ℝ)) ^ 2) / 2 - 1)) ∂(eZGivenX x)) =
        fun x : ℝ ↦ ENNReal.ofReal (2⁻¹ * (Real.log ((2 : ℝ) / 1) +
          ((1 : ℝ) + (x - ((f x).val : ℝ)) ^ 2) / 2 - 1)) := by
      ext x
      rw [lintegral_const, measure_univ, mul_one]
    change (∫⁻ x : ℝ, ∫⁻ _z : ℝ, ENNReal.ofReal
        (2⁻¹ * (Real.log ((2 : ℝ) / 1) +
          ((1 : ℝ) + (x - ((f x).val : ℝ)) ^ 2) / 2 - 1)) ∂(eZGivenX x) ∂μX) ≠ ∞
    rw [h_inner]
    have hle_pt : ∀ x : ℝ,
        ENNReal.ofReal (2⁻¹ * (Real.log ((2 : ℝ) / 1) +
          ((1 : ℝ) + (x - ((f x).val : ℝ)) ^ 2) / 2 - 1)) ≤
        ENNReal.ofReal (Real.log 2 + 1) + ENNReal.ofReal (x ^ 2) := fun x ↦ by
      have hsq : (x - ((f x).val : ℝ)) ^ 2 ≤ 2 * x ^ 2 + 2 := by
        dsimp [f]
        split_ifs <;> simp <;> nlinarith
      have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hbd : 2⁻¹ * (Real.log ((2 : ℝ) / 1) +
          ((1 : ℝ) + (x - ((f x).val : ℝ)) ^ 2) / 2 - 1) ≤ Real.log 2 + 1 + x ^ 2 := by
        rw [div_one]
        linarith [hlog, hsq, sq_nonneg x]
      exact (ENNReal.ofReal_le_ofReal hbd).trans ENNReal.ofReal_add_le
    have hlt_top : ∫⁻ x : ℝ, (ENNReal.ofReal (Real.log 2 + 1) + ENNReal.ofReal (x ^ 2)) ∂μX <
        ⊤ := by
      rw [lintegral_add_left measurable_const _, lintegral_const, measure_univ, mul_one]
      have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μX := (memLp_id_gaussianReal 2).integrable_sq
      have hlint_sq : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂μX = ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂μX) :=
        (ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ sq_nonneg)).symm
      rw [hlint_sq]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    exact ((lintegral_mono hle_pt).trans_lt hlt_top).ne
  have hcmi_ne_top : condMutualInfoRV X Z Y P ≠ ∞ :=
    ne_top_of_le_ne_top hCEB_ne_top
      (condMutualInfoRV_le_cebExpectedVariationalKL hX.aemeasurable hY.aemeasurable hZ.aemeasurable
        eZGivenX qZGivenY hEnc)
  have hMarkov : condMutualInfoRV Y Z X P = 0 :=
    condMutualInfoRV_comp_eq_zero hX.aemeasurable hf hZ.aemeasurable
  have hP_prod : ∀ {B C : Set ℝ}, MeasurableSet B → MeasurableSet C →
      P (B ×ˢ C) = ∫⁻ x in B, gaussianReal x 1 C ∂μX := fun hB hC ↦ by
    rw [Measure.compProd_apply_prod hB hC]
    rfl
  have hP_fst : ∀ {B : Set ℝ}, MeasurableSet B → P (B ×ˢ Set.univ) = μX B := fun hB ↦ by
    rw [hP_prod hB MeasurableSet.univ]
    simp [measure_univ]
  have hY0_set : Y ⁻¹' ({0} : Set (Fin 2)) = Set.Iio 0 ×ˢ Set.univ := by
    ext ⟨x, z⟩
    by_cases hx : x < 0 <;> simp [Y, X, f, hx]
  have hY1_set : Y ⁻¹' ({1} : Set (Fin 2)) = Set.Ici 0 ×ˢ Set.univ := by
    ext ⟨x, z⟩
    by_cases hx : x < 0
    · simp [Y, X, f, hx, not_le.mpr hx]
    · simp [Y, X, f, hx, not_lt.mp hx]
  have hPY0 : P (Y ⁻¹' ({0} : Set (Fin 2))) = μX (Set.Iio 0) := by
    rw [hY0_set, hP_fst measurableSet_Iio]
  have hPY1 : P (Y ⁻¹' ({1} : Set (Fin 2))) = μX (Set.Ici 0) := by
    rw [hY1_set, hP_fst measurableSet_Ici]
  have hμX_Iio_pos : 0 < μX (Set.Iio 0) :=
    lt_of_lt_of_le (gaussianReal_Ioo_pos 0 one_ne_zero (by norm_num : (-2 : ℝ) < -1))
      (measure_mono fun x hx ↦ hx.2.trans (by norm_num : (-1 : ℝ) < 0))
  have hμX_Ici_pos : 0 < μX (Set.Ici 0) :=
    lt_of_lt_of_le (gaussianReal_Ioo_pos 0 one_ne_zero (by norm_num : (0 : ℝ) < 1))
      (measure_mono fun _ hx ↦ hx.1.le)
  have hMI_ZY_pos : 0 < mutualInfoRV Z Y P := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    have hind : Z ⟂ᵢ[P] Y :=
      (mutualInfoRV_eq_zero_iff_indepFun hZ.aemeasurable hY.aemeasurable).mp h0
    let S : Set ℝ := Set.Iic 0
    have hS : MeasurableSet S := measurableSet_Iic
    have hZY0 : P (Z ⁻¹' S ∩ Y ⁻¹' ({0} : Set (Fin 2))) =
        ∫⁻ x in Set.Iio 0, gaussianReal x 1 S ∂μX := by
      have hset : Z ⁻¹' S ∩ Y ⁻¹' ({0} : Set (Fin 2)) = Set.Iio 0 ×ˢ S := by
        ext ⟨x, z⟩
        by_cases hx : x < 0 <;> simp [Y, X, Z, f, hx]
      rw [hset, hP_prod measurableSet_Iio hS]
    have hZY1 : P (Z ⁻¹' S ∩ Y ⁻¹' ({1} : Set (Fin 2))) =
        ∫⁻ x in Set.Ici 0, gaussianReal x 1 S ∂μX := by
      have hset : Z ⁻¹' S ∩ Y ⁻¹' ({1} : Set (Fin 2)) = Set.Ici 0 ×ˢ S := by
        ext ⟨x, z⟩
        by_cases hx : x < 0
        · simp [Y, X, Z, f, hx, not_le.mpr hx]
        · simp [Y, X, Z, f, hx, not_lt.mp hx]
      rw [hset, hP_prod measurableSet_Ici hS]
    have hIio_split : Set.Iio (0 : ℝ) = Set.Iio (-1) ∪ Set.Ico (-1) 0 := by
      ext x
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hx
        rcases lt_or_ge x (-1) with hx1 | hx1
        · exact Or.inl hx1
        · exact Or.inr ⟨hx1, hx⟩
      · rintro (hx1 | ⟨_, hx2⟩)
        · exact hx1.trans (by norm_num)
        · exact hx2
    have hdisj : Disjoint (Set.Iio (-1 : ℝ)) (Set.Ico (-1) 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1
    have hIio1_pos : 0 < μX (Set.Iio (-1 : ℝ)) :=
      lt_of_lt_of_le (gaussianReal_Ioo_pos 0 one_ne_zero (by norm_num : (-2 : ℝ) < -1))
        (measure_mono fun _ hx ↦ hx.2)
    have hstrict_Iio1 : μX S * μX (Set.Iio (-1 : ℝ)) <
        ∫⁻ x in Set.Iio (-1), gaussianReal x 1 S ∂μX := by
      have hlt_pt : μX S < μX (Set.Iic 1) :=
        gaussianReal_Iic_strictMono 0 one_ne_zero zero_lt_one
      have hlt_mul : μX S * μX (Set.Iio (-1 : ℝ)) < μX (Set.Iic 1) * μX (Set.Iio (-1 : ℝ)) :=
        (ENNReal.mul_lt_mul_iff_left hIio1_pos.ne' (measure_ne_top _ _)).mpr hlt_pt
      have hle_int : μX (Set.Iic 1) * μX (Set.Iio (-1 : ℝ)) ≤
          ∫⁻ x in Set.Iio (-1), gaussianReal x 1 S ∂μX := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_Iio fun x hx ↦ ?_
        rw [gaussianReal_Iic_zero_eq]
        exact measure_mono (Set.Iic_subset_Iic.mpr (by linarith [Set.mem_Iio.mp hx]))
      exact lt_of_lt_of_le hlt_mul hle_int
    have hle_Ico : μX S * μX (Set.Ico (-1 : ℝ) 0) ≤
        ∫⁻ x in Set.Ico (-1) 0, gaussianReal x 1 S ∂μX := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_
      rw [gaussianReal_Iic_zero_eq x]
      dsimp only [S]
      exact measure_mono (Set.Iic_subset_Iic.mpr (by linarith [(Set.mem_Ico.mp hx).2]))
    have hlt_ZY0 : μX S * P (Y ⁻¹' ({0} : Set (Fin 2))) <
        P (Z ⁻¹' S ∩ Y ⁻¹' ({0} : Set (Fin 2))) := by
      rw [hPY0, hZY0, hIio_split, measure_union hdisj measurableSet_Ico, mul_add,
        lintegral_union measurableSet_Ico hdisj]
      exact ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top (measure_ne_top _ _)
        (measure_ne_top _ _)) hstrict_Iio1 hle_Ico
    have hle_ZY1 : P (Z ⁻¹' S ∩ Y ⁻¹' ({1} : Set (Fin 2))) ≤
        μX S * P (Y ⁻¹' ({1} : Set (Fin 2))) := by
      rw [hPY1, hZY1, ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun x hx ↦ ?_
      rw [gaussianReal_Iic_zero_eq]
      dsimp only [S]
      exact measure_mono (Set.Iic_subset_Iic.mpr (by linarith [Set.mem_Ici.mp hx]))
    have hind0 := hind.measure_inter_preimage_eq_mul S {0} hS (measurableSet_singleton 0)
    have hind1 := hind.measure_inter_preimage_eq_mul S {1} hS (measurableSet_singleton 1)
    rw [hind0] at hlt_ZY0
    rw [hind1] at hle_ZY1
    have hlt_Z : μX S < P (Z ⁻¹' S) :=
      (ENNReal.mul_lt_mul_iff_left (hPY0 ▸ hμX_Iio_pos.ne') (measure_ne_top _ _)).mp hlt_ZY0
    have hle_Z : P (Z ⁻¹' S) ≤ μX S :=
      (ENNReal.mul_le_mul_iff_left (hPY1 ▸ hμX_Ici_pos.ne') (measure_ne_top _ _)).mp hle_ZY1
    exact not_le_of_gt hlt_Z hle_Z
  have hCMI_pos : 0 < condMutualInfoRV X Z Y P := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    rw [condMutualInfoRV_def] at h0
    let ρ : Measure (Fin 2 × (ℝ × ℝ)) := P.map fun ω ↦ (Y ω, (X ω, Z ω))
    have hρ_meas : Measurable fun ω : ℝ × ℝ ↦ (Y ω, (X ω, Z ω)) :=
      hY.prodMk (hX.prodMk hZ)
    have : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    change ∫⁻ y : Fin 2, mutualInfo (ρ.condKernel y) ∂ρ.fst = 0 at h0
    rw [lintegral_fintype, Fin.sum_univ_two, add_eq_zero] at h0
    have hρ_fst : ρ.fst = P.map Y :=
      Measure.fst_map_prodMk₀ hY.aemeasurable (hX.prodMk hZ).aemeasurable
    have hρ_fst_1 : ρ.fst {1} = μX (Set.Ici 0) := by
      rw [hρ_fst, Measure.map_apply hY (measurableSet_singleton 1), hPY1]
    have hmi1 : mutualInfo (ρ.condKernel 1) = 0 := by
      rcases mul_eq_zero.mp h0.2 with hmi | h1
      · exact hmi
      · exact absurd (hρ_fst_1 ▸ h1) hμX_Ici_pos.ne'
    have hprod1 : ρ.condKernel 1 = (ρ.condKernel 1).fst.prod (ρ.condKernel 1).snd :=
      mutualInfo_eq_zero_iff.mp hmi1
    have hdisj : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
    have hρ_rect : ∀ {B C : Set ℝ}, MeasurableSet B → MeasurableSet C →
        B ⊆ Set.Ici 0 →
        ∫⁻ x in B, gaussianReal x 1 C ∂μX = μX B * (ρ.condKernel 1).snd C := by
      intro B C hB hC hB_sub
      have hsetBC : (fun ω : ℝ × ℝ ↦ (Y ω, (X ω, Z ω))) ⁻¹' ({1} ×ˢ (B ×ˢ C)) = B ×ˢ C := by
        ext ⟨x, z⟩
        constructor
        · rintro ⟨_, hx, hz⟩
          exact ⟨hx, hz⟩
        · rintro ⟨hx, hz⟩
          have hx_ge : 0 ≤ x := hB_sub hx
          have hYx : Y (x, z) = 1 := by simp [Y, X, f, not_lt.mpr hx_ge]
          exact ⟨hYx, hx, hz⟩
      have hsetB : (fun ω : ℝ × ℝ ↦ (Y ω, (X ω, Z ω))) ⁻¹' ({1} ×ˢ (B ×ˢ Set.univ)) =
          B ×ˢ Set.univ := by
        ext ⟨x, z⟩
        constructor
        · rintro ⟨_, hx, _⟩
          exact ⟨hx, trivial⟩
        · rintro ⟨hx, _⟩
          have hx_ge : 0 ≤ x := hB_sub hx
          have hYx : Y (x, z) = 1 := by simp [Y, X, f, not_lt.mpr hx_ge]
          exact ⟨hYx, hx, trivial⟩
      have hLHS : ρ ({1} ×ˢ (B ×ˢ C)) = ∫⁻ x in B, gaussianReal x 1 C ∂μX := by
        rw [Measure.map_apply hρ_meas ((measurableSet_singleton 1).prod (hB.prod hC)),
          hsetBC, hP_prod hB hC]
      have hLHS_univ : ρ ({1} ×ˢ (B ×ˢ Set.univ)) = μX B := by
        rw [Measure.map_apply hρ_meas
            ((measurableSet_singleton 1).prod (hB.prod MeasurableSet.univ)),
          hsetB, hP_fst hB]
      have hcomp_BC : ρ ({1} ×ˢ (B ×ˢ C)) = ρ.condKernel 1 (B ×ˢ C) * ρ.fst {1} := by
        conv_lhs => rw [← hdisj]
        rw [Measure.compProd_apply_prod (measurableSet_singleton 1) (hB.prod hC),
          lintegral_singleton]
      have hcomp_B : ρ ({1} ×ˢ (B ×ˢ Set.univ)) =
          ρ.condKernel 1 (B ×ˢ Set.univ) * ρ.fst {1} := by
        conv_lhs => rw [← hdisj]
        rw [Measure.compProd_apply_prod (measurableSet_singleton 1) (hB.prod MeasurableSet.univ),
          lintegral_singleton]
      have hfst_eq : (ρ.condKernel 1).fst B = ρ.condKernel 1 (B ×ˢ Set.univ) := by
        rw [Measure.fst_apply hB, Set.prod_univ]
      rw [← hLHS, hcomp_BC]
      conv_lhs => rw [hprod1, Measure.prod_prod]
      rw [hfst_eq, mul_right_comm, ← hcomp_B, hLHS_univ]
    let q₁ : ℝ≥0∞ := (ρ.condKernel 1).snd (Set.Iic 0)
    let B₁ : Set ℝ := Set.Icc 0 1
    let B₂ : Set ℝ := Set.Icc 10 11
    have hB₁_pos : 0 < μX B₁ :=
      lt_of_lt_of_le (gaussianReal_Ioo_pos 0 one_ne_zero (by norm_num : (0 : ℝ) < 1))
        (measure_mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hB₂_pos : 0 < μX B₂ :=
      lt_of_lt_of_le (gaussianReal_Ioo_pos 0 one_ne_zero (by norm_num : (10 : ℝ) < 11))
        (measure_mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have h1_le_q : μX (Set.Iic (-1)) ≤ q₁ := by
      have hle_int : μX (Set.Iic (-1)) * μX B₁ ≤ ∫⁻ x in B₁, gaussianReal x 1 (Set.Iic 0) ∂μX := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [gaussianReal_Iic_zero_eq]
        exact measure_mono (Set.Iic_subset_Iic.mpr (by linarith [hx.2]))
      rw [hρ_rect measurableSet_Icc measurableSet_Iic (fun _ hx ↦ hx.1)] at hle_int
      rw [mul_comm (μX B₁) q₁] at hle_int
      exact (ENNReal.mul_le_mul_iff_left hB₁_pos.ne' (measure_ne_top _ _)).mp hle_int
    have hq_le_10 : q₁ ≤ μX (Set.Iic (-10)) := by
      have hle_int : ∫⁻ x in B₂, gaussianReal x 1 (Set.Iic 0) ∂μX ≤
          μX (Set.Iic (-10)) * μX B₂ := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono measurable_const fun x hx ↦ ?_
        rw [gaussianReal_Iic_zero_eq]
        exact measure_mono (Set.Iic_subset_Iic.mpr (by linarith [hx.1]))
      rw [hρ_rect measurableSet_Icc measurableSet_Iic
        (fun _ hx ↦ le_trans (by norm_num) hx.1)] at hle_int
      rw [mul_comm (μX B₂) q₁] at hle_int
      exact (ENNReal.mul_le_mul_iff_left hB₂_pos.ne' (measure_ne_top _ _)).mp hle_int
    have hstrict : μX (Set.Iic (-10 : ℝ)) < μX (Set.Iic (-1 : ℝ)) :=
      gaussianReal_Iic_strictMono 0 one_ne_zero (by norm_num)
    exact not_le_of_gt hstrict (h1_le_q.trans hq_le_10)
  have hMI_le : mutualInfoRV Z Y P ≤ ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_le_log_card (by norm_num) hY.aemeasurable hZ.aemeasurable
  have hMI_eq : mutualInfoRV X Z P = mutualInfoRV Z Y P + condMutualInfoRV X Z Y P :=
    markov_mutualInfoRV_eq_add hX.aemeasurable hY.aemeasurable hZ.aemeasurable hMarkov
  exact ⟨ℝ × ℝ, inferInstance, P, hP, Y, X, Z, eZGivenX, qZGivenY, heZ, hqZ,
    hX.aemeasurable, hY.aemeasurable, hZ.aemeasurable, hEnc, hCEB, hCEB_ne_top, hcmi_ne_top,
    hCMI_pos, hMarkov, hMI_ZY_pos, hMI_le, hMI_eq⟩

end Witnesses

end Papers.arxiv_2606_21593
