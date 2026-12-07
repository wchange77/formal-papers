/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floor van Maarschalkerwaart, Subhadip
   Mukherjee, Christoph Brune, Marcello Carioni, "A Distributionally Robust Framework for
   Learned Reconstructions in Inverse Problems", arXiv:2606.30230,
   https://arxiv.org/abs/2606.30230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30230.StrongDuality

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod

/-!
# Explicit Finite-Dimensional Dual Representations for Structured W-DRO

This module formalizes the explicit finite-dimensional dual representations from Section 3.1
(`Sections/Strong_duality.tex`, lines 82–175), Appendix B.2
(`Sections/Proofs_sec3.tex`, lines 1–73), Section 4.3
(`Sections/Regularization.tex`, lines 154–155), and the remark on
joint-law reconstruction (`Sections/Model.tex`, line 65) of
Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, and Marcello Carioni,
*A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
(`arXiv:2606.30230`).

## Main declarations

- **Explicit dual for $P(S)$ perturbations (`\label{th:k=p(s)}`)**:
  - `OptimalTransport.structuredWdroPrimalReal_univ_eq_sInf`,
    `OptimalTransport.structuredWdroPrimalReal_univ_eq_sInf_of_diag_zero`.
- **Explicit dual for $P(Y|X)$ and $P(X|Y)$ perturbations (`\label{th:k=Y|X}` and Section 4.3)**:
  - `OptimalTransport.mem_condYGivenXFamily_iff_exists_markovKernel`,
    `OptimalTransport.structuredWdroPrimalReal_condYGivenX_eq_sInf`,
    `OptimalTransport.structuredWdroPrimalReal_condXGivenY_eq_sInf`.
- **Explicit dual for $P(X)$ perturbations (`\label{th:k=x}`)**:
  - `OptimalTransport.continuous_kernel_of_isClosed_xPerturbFamily`,
    `OptimalTransport.structuredWdroPrimalReal_xPerturb_eq_sInf`,
    `OptimalTransport.structuredWdroPrimalReal_xPerturb_eq_sInf_of_continuous`.
- **Dirac convex-hull saturation and $P(Y|X)$-pushforward marginal remarks**:
  - `OptimalTransport.eq_univ_of_isClosed_convex_dirac_mem`,
    `OptimalTransport.exists_condYGivenXKernel_kernelPushforward_eq`.
- **Intended-domain joint non-vacuity witnesses**:
  - `OptimalTransport.nondegenerate_condYGivenX_dual_witness`,
    `OptimalTransport.nondegenerate_xPerturb_dual_witness`.

## Source correspondence

- `Sections/Strong_duality.tex` (`lines 82–175`) and
  `Sections/Proofs_sec3.tex` (`lines 1–73`):
  - Theorem `\label{th:k=p(s)}`: `OptimalTransport.structuredWdroPrimalReal_univ_eq_sInf`,
    `OptimalTransport.structuredWdroPrimalReal_univ_eq_sInf_of_diag_zero`.
  - Theorem `\label{th:k=Y|X}`:
    `OptimalTransport.mem_condYGivenXFamily_iff_exists_markovKernel`,
    `OptimalTransport.structuredWdroPrimalReal_condYGivenX_eq_sInf`.
  - Theorem `\label{th:k=x}`: `OptimalTransport.continuous_kernel_of_isClosed_xPerturbFamily`,
    `OptimalTransport.structuredWdroPrimalReal_xPerturb_eq_sInf`,
    `OptimalTransport.structuredWdroPrimalReal_xPerturb_eq_sInf_of_continuous`.
  - Section 3.1 final-paragraph remark on Dirac convex hulls (`line 174`):
    `OptimalTransport.eq_univ_of_isClosed_convex_dirac_mem`.
- `Sections/Regularization.tex` (`lines 154–155`):
  - $P(X|Y)$ explicit dual potential:
    `OptimalTransport.structuredWdroPrimalReal_condXGivenY_eq_sInf`.
- `Sections/Model.tex` (`line 65`):
  - Full $P(Y|X)$ ambiguity set equivalence:
    `OptimalTransport.exists_condYGivenXKernel_kernelPushforward_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2606_30230

namespace OptimalTransport

/-! ### Private integration, weak*-topology, and shared dual-reduction helpers -/

section PrivateHelpers

private lemma isContinuousCorrespondence_const_univ {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace B] [Nonempty B] :
    IsContinuousCorrespondence (fun _ : A ↦ (Set.univ : Set B)) :=
  ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ isCompact_univ,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hU ↦ Filter.Eventually.of_forall fun _ ↦ hU,
    lowerHemicontinuous_iff.mpr fun _ ↦
      lowerHemicontinuousAt_iff.mpr fun _ _ ⟨b, _, hbU⟩ ↦
        Filter.Eventually.of_forall fun _ ↦ ⟨b, Set.mem_univ b, hbU⟩⟩

private lemma continuous_diracProba {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : Continuous (diracProba : E → ProbabilityMeasure E) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have heq : (fun x : E ↦ ∫ y, f y ∂(diracProba x : Measure E)) = fun x ↦ f x := by
    ext x
    change ∫ y, f y ∂(Measure.dirac x) = f x
    exact integral_dirac' _ _ f.continuous.stronglyMeasurable
  simpa only [heq] using f.continuous

private lemma continuous_integral_kernel_continuousMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μYX : Kernel X Y) [IsMarkovKernel μYX]
    (hμ : Continuous (fun x ↦ (μYX x).toProbabilityMeasure))
    {f : X × Y → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ ∫ y, f (x, y) ∂(μYX x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let fMap : C(X × Y, ℝ) := ⟨f, hf⟩
  let Fc : C(X, C(Y, ℝ)) := fMap.curry
  have hU := Metric.tendsto_nhds.1 (Fc.continuous.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  let f₀ : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (Fc x₀)
  have hcont₀ : Continuous (fun x ↦ ∫ y, f₀ y ∂(μYX x)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀).comp hμ
  have hV := Metric.tendsto_nhds.1 (hcont₀.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  filter_upwards [hU, hV] with x hxU hxV
  have hfx_int : Integrable (fun y ↦ f (x, y)) (μYX x) :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
  have hf₀_int : Integrable f₀ (μYX x) := f₀.integrable _
  have hdiff : dist (∫ y, f (x, y) ∂(μYX x)) (∫ y, f₀ y ∂(μYX x)) < ε / 2 := by
    rw [Real.dist_eq, ← integral_sub hfx_int hf₀_int]
    calc |∫ y, f (x, y) - f₀ y ∂(μYX x)|
      _ ≤ ∫ y, |f (x, y) - f₀ y| ∂(μYX x) := abs_integral_le_integral_abs
      _ ≤ ∫ _, dist (Fc x) (Fc x₀) ∂(μYX x) := by
        refine integral_mono (hfx_int.sub hf₀_int).abs (integrable_const _) fun y ↦ ?_
        simpa [Fc, f₀, fMap, Real.dist_eq] using (Fc x).dist_apply_le_dist (g := Fc x₀) y
      _ = dist (Fc x) (Fc x₀) := by simp
      _ < ε / 2 := hxU
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hdiff hxV |>.trans_eq (add_halves ε))

private lemma continuous_prod_integral_kernel {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μYX : Kernel X Y) [IsMarkovKernel μYX]
    (hμ : Continuous (fun x ↦ (μYX x).toProbabilityMeasure))
    {c : (X × Y) × (X × Y) → ℝ} (hc : Continuous c)
    {loss : X × Y → ℝ} (hloss : Continuous loss) (lam : ℝ) :
    Continuous (fun p : (X × Y) × X ↦
      ∫ v, (loss (p.2, v) - lam * c (p.1, (p.2, v))) ∂(μYX p.2)) := by
  let g : ((X × Y) × X) × Y → ℝ :=
    fun q ↦ loss (q.1.2, q.2) - lam * c (q.1.1, (q.1.2, q.2))
  have hg : Continuous g :=
    (hloss.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_const.mul (hc.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  let K' : Kernel ((X × Y) × X) Y := μYX.comap Prod.snd measurable_snd
  have hcont_K' : Continuous (fun p : (X × Y) × X ↦ (K' p).toProbabilityMeasure) := by
    have heq : (fun p : (X × Y) × X ↦ (K' p).toProbabilityMeasure) =
        fun p ↦ (μYX p.2).toProbabilityMeasure := by
      ext p
      simp [K']
    rw [heq]
    exact hμ.comp continuous_snd
  have hcont := continuous_integral_kernel_continuousMap K' hcont_K' hg
  simpa [K', g] using hcont

private lemma outer_integrable_of_continuous_sub_mul_cost {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (π : Kernel S S) [IsMarkovKernel π] {μ₀ : Measure S} [IsFiniteMeasure μ₀]
    {c : S × S → ℝ} (hc : Continuous c) {loss : S → ℝ} (hloss : Continuous loss) (lam : ℝ) :
    Integrable (fun s ↦ ∫ r, (loss r - lam * c (s, r)) ∂(π s)) μ₀ := by
  let g : S × S → ℝ := fun p ↦ loss p.2 - lam * c p
  have hg : Continuous g := (hloss.comp continuous_snd).sub (continuous_const.mul hc)
  let gMap : C(S × S, ℝ) := ⟨g, hg⟩
  have hsm : StronglyMeasurable (fun s ↦ ∫ r, g (s, r) ∂(π s)) :=
    hg.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable.integral_kernel_prod_right'
  refine (integrable_const ‖gMap‖).mono' hsm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  have h_inner : Integrable (fun r ↦ g (s, r)) (π s) :=
    (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
  calc ‖∫ r, g (s, r) ∂(π s)‖
    _ ≤ ∫ r, ‖g (s, r)‖ ∂(π s) := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖gMap‖ ∂(π s) :=
      integral_mono h_inner.norm (integrable_const _) fun r ↦ gMap.norm_coe_le_norm (s, r)
    _ = ‖gMap‖ := by simp

private lemma structuredWdroPrimalReal_eq_sInf_dualPotential {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty)
    (φ : ℝ → S → ℝ)
    (hφ_cont : ∀ lam : ℝ, 0 ≤ lam → Continuous (φ lam))
    (hφ_ae : ∀ lam : ℝ, 0 ≤ lam → ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
      ∀ᵐ s ∂μ₀, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ≤ φ lam s)
    (hφ_att : ∀ lam : ℝ, 0 ≤ lam → ∃ π : Kernel S S, IsKernelInFamily K μ₀ π ∧
      ∫ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ∂μ₀ = ∫ s, φ lam s ∂μ₀) :
    structuredWdroPrimalReal K c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε + ∫ s, φ lam s ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  have hstrong := structuredWdroPrimalReal_eq_structuredWdroDualReal hc ε hloss
    hK_closed hK_convex hΩ
  rw [hstrong]
  obtain ⟨π₀, hπ₀⟩ := hΩ
  have hK₀ : IsKernelInFamily K μ₀ π₀ := (mem_structuredWdroBall_iff.1 hπ₀).1
  have hne_K : {π : Kernel S S | IsKernelInFamily K μ₀ π}.Nonempty := ⟨π₀, hK₀⟩
  have hne_Δ : (dualFeasibleSet K c μ₀ loss).Nonempty :=
    ⟨_, zero_snd_mem_dualFeasibleSet K c μ₀ hloss⟩
  have hbdd_dual := bddBelow_structuredWdroDualObj_of_nonempty hloss ⟨π₀, hπ₀⟩
  have hφ_ub : ∀ lam : ℝ, 0 ≤ lam → ∀ π : Kernel S S, IsKernelInFamily K μ₀ π →
      ∫ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ∂μ₀ ≤ ∫ s, φ lam s ∂μ₀ := by
    intro lam hlam π hπ
    have hmk : IsMarkovKernel π := hπ.isMarkovKernel
    exact integral_mono_ae (outer_integrable_of_continuous_sub_mul_cost π hc hloss lam)
      (hφ_cont lam hlam).integrable_of_compactSpace (hφ_ae lam hlam π hπ)
  have hfeas_obj : ∀ (lam : ℝ) (hlam : 0 ≤ lam),
      structuredWdroDualReal K c ε μ₀ loss ≤ lam * ε + ∫ s, φ lam s ∂μ₀ := by
    intro lam hlam
    let hφ : C(S × S, ℝ) := ⟨fun p ↦ φ lam p.1, (hφ_cont lam hlam).comp continuous_fst⟩
    have hfeas : (lam, hφ) ∈ dualFeasibleSet K c μ₀ loss := by
      refine (mem_dualFeasibleSet_iff).2 ⟨hlam, fun π hπ ↦ ?_⟩
      have hmk : IsMarkovKernel π := hπ.isMarkovKernel
      have hinner : ∀ s, ∫ r, hφ (s, r) ∂(π s) = φ lam s := fun s ↦ by
        change ∫ _, φ lam s ∂(π s) = φ lam s
        simp
      simp_rw [hinner]
      exact hφ_ub lam hlam π hπ
    have hobj_le : structuredWdroDualObj K ε μ₀ lam hφ ≤ lam * ε + ∫ s, φ lam s ∂μ₀ := by
      refine structuredWdroDualObj_le ε lam hφ hne_K fun π hπ ↦ ?_
      have hmk : IsMarkovKernel π := hπ.isMarkovKernel
      have hinner : ∀ s, ∫ r, hφ (s, r) ∂(π s) = φ lam s := fun s ↦ by
        change ∫ _, φ lam s ∂(π s) = φ lam s
        simp
      simp_rw [hinner]
      exact le_rfl
    exact (structuredWdroDualReal_le hbdd_dual hfeas).trans hobj_le
  have hbdd_phi : BddBelow ((fun lam : ℝ ↦ lam * ε + ∫ s, φ lam s ∂μ₀) '' Set.Ici (0 : ℝ)) := by
    refine ⟨structuredWdroDualReal K c ε μ₀ loss, ?_⟩
    rintro - ⟨lam, hlam, rfl⟩
    exact hfeas_obj lam (Set.mem_Ici.1 hlam)
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.Nonempty.image _ Set.nonempty_Ici) ?_
    rintro - ⟨lam, hlam, rfl⟩
    exact hfeas_obj lam (Set.mem_Ici.1 hlam)
  · refine le_structuredWdroDualReal hne_Δ fun p hp ↦ ?_
    obtain ⟨hlam, hfeas⟩ := (mem_dualFeasibleSet_iff).1 hp
    obtain ⟨π, hπ, hπ_eq⟩ := hφ_att p.1 hlam
    have hmk : IsMarkovKernel π := hπ.isMarkovKernel
    have hinf_le : sInf ((fun lam : ℝ ↦ lam * ε + ∫ s, φ lam s ∂μ₀) '' Set.Ici (0 : ℝ)) ≤
        p.1 * ε + ∫ s, φ p.1 s ∂μ₀ :=
      csInf_le hbdd_phi ⟨p.1, hlam, rfl⟩
    have hpi_le : p.1 * ε + ∫ s, φ p.1 s ∂μ₀ ≤ structuredWdroDualObj K ε μ₀ p.1 p.2 := by
      rw [← hπ_eq]
      exact (add_le_add_right (hfeas π hπ) _).trans (le_structuredWdroDualObj ε p.1 p.2 hπ)
    exact hinf_le.trans hpi_le

end PrivateHelpers

/-! ### Explicit dual for $P(S)$ perturbations (`\label{th:k=p(s)}`) -/

section UnivDual

/-- **Strong duality for perturbations in $P(S)$** (`\label{th:k=p(s)}`): on a compact Polish
Borel space $S$ with continuous cost $c : S \times S \to \mathbb{R}$, continuous loss
$\ell : S \to \mathbb{R}$, reference probability measure $\mu_0$, and nonempty ambiguity ball
$\Omega_{P(S), c, \varepsilon}$, the structured W-DRO primal equals
$\inf_{\lambda \ge 0} \left(\lambda \varepsilon +
\int_S \sup_{r \in S} (\ell(r) - \lambda c(s, r))\, d\mu_0(s)\right)$. -/
theorem structuredWdroPrimalReal_univ_eq_sInf {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall (fun _ ↦ Set.univ) c ε μ₀).Nonempty) :
    structuredWdroPrimalReal (fun _ ↦ Set.univ) c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε +
        ∫ s, sSup (Set.range fun r : S ↦ loss r - lam * c (s, r)) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  have hne : Nonempty S := μ₀.nonempty_of_neZero
  let φ : ℝ → S → ℝ := fun lam s ↦ sSup (Set.range fun r : S ↦ loss r - lam * c (s, r))
  have hφ_eq : ∀ lam : ℝ, φ lam =
      correspondenceSup (fun _ : S ↦ Set.univ) (fun s r ↦ loss r - lam * c (s, r)) := by
    intro lam
    ext s
    simp [φ, correspondenceSup_apply]
  have hφ_cont : ∀ lam : ℝ, 0 ≤ lam → Continuous (φ lam) := by
    intro lam _
    rw [hφ_eq lam]
    refine continuous_correspondenceSup isContinuousCorrespondence_const_univ ?_
    exact (hloss.comp continuous_snd).sub (continuous_const.mul hc)
  have hφ_ae : ∀ lam : ℝ, 0 ≤ lam → ∀ π : Kernel S S,
      IsKernelInFamily (fun _ ↦ Set.univ) μ₀ π →
      ∀ᵐ s ∂μ₀, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ≤ φ lam s := by
    intro lam _ π hπ
    have hmk : IsMarkovKernel π := hπ.isMarkovKernel
    refine .of_forall fun s ↦ ?_
    have h_inner : Integrable (fun r ↦ loss r - lam * c (s, r)) (π s) :=
      (hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))))
        |>.integrable_of_compactSpace
    have hbdd : BddAbove (Set.range fun r : S ↦ loss r - lam * c (s, r)) := by
      have hcont_s : Continuous (fun r : S ↦ loss r - lam * c (s, r)) :=
        hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id)))
      simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hcont_s.continuousOn
    calc ∫ r, (loss r - lam * c (s, r)) ∂(π s)
      _ ≤ ∫ _, φ lam s ∂(π s) :=
        integral_mono h_inner (integrable_const _) fun r ↦ le_csSup hbdd ⟨r, rfl⟩
      _ = φ lam s := by simp
  have hφ_att : ∀ lam : ℝ, 0 ≤ lam → ∃ π : Kernel S S,
      IsKernelInFamily (fun _ ↦ Set.univ) μ₀ π ∧
      ∫ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ∂μ₀ = ∫ s, φ lam s ∂μ₀ := by
    intro lam _
    have hF_cont : Continuous (Function.uncurry fun s r : S ↦ loss r - lam * c (s, r)) :=
      (hloss.comp continuous_snd).sub (continuous_const.mul hc)
    obtain ⟨σ, hσ_meas, -, -, hσ_sup⟩ :=
      exists_measurable_mem_argmaxCorrespondence isContinuousCorrespondence_const_univ hF_cont
    let π : Kernel S S := Kernel.deterministic σ hσ_meas
    refine ⟨π, ⟨inferInstance, .of_forall fun _ ↦ Set.mem_univ _⟩, ?_⟩
    have hinner : ∀ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) = φ lam s := fun s ↦ by
      have hsm : StronglyMeasurable (fun r : S ↦ loss r - lam * c (s, r)) :=
        (hloss.sub (continuous_const.mul
          (hc.comp (continuous_const.prodMk continuous_id)))).stronglyMeasurable
      change ∫ r, (loss r - lam * c (s, r)) ∂(Kernel.deterministic σ hσ_meas s) = φ lam s
      rw [Kernel.deterministic_apply, integral_dirac' _ _ hsm]
      simpa [φ, correspondenceSup_apply] using hσ_sup s
    simp_rw [hinner]
  have hK_closed : ∀ᵐ s ∂μ₀, IsClosed (Set.univ : Set (ProbabilityMeasure S)) :=
    .of_forall fun _ ↦ isClosed_univ
  have hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ (Set.univ : Set (ProbabilityMeasure S)) →
      Q ∈ (Set.univ : Set (ProbabilityMeasure S)) →
      ProbabilityMeasure.convexComb hab P Q ∈ (Set.univ : Set (ProbabilityMeasure S)) :=
    .of_forall fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _
  exact structuredWdroPrimalReal_eq_sInf_dualPotential hc ε hloss hK_closed hK_convex hΩ φ
    hφ_cont hφ_ae hφ_att

/-- Diagonal-zero specialization of `OptimalTransport.structuredWdroPrimalReal_univ_eq_sInf`:
when $c(s, s) = 0$ and $\varepsilon \ge 0$, the ambiguity ball is automatically nonempty via
`Kernel.id`, yielding the explicit finite-dimensional dual without a separate ball-nonemptiness
hypothesis. -/
theorem structuredWdroPrimalReal_univ_eq_sInf_of_diag_zero {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {c : S × S → ℝ} (hc : Continuous c) (hc_diag : ∀ s, c (s, s) = 0)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {loss : S → ℝ} (hloss : Continuous loss) :
    structuredWdroPrimalReal (fun _ ↦ Set.univ) c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε +
        ∫ s, sSup (Set.range fun r : S ↦ loss r - lam * c (s, r)) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  have hΩ : (structuredWdroBall (fun _ ↦ Set.univ) c ε μ₀).Nonempty := by
    refine ⟨Kernel.id, (mem_structuredWdroBall_iff_of_continuous hc).2
      ⟨⟨inferInstance, .of_forall fun _ ↦ Set.mem_univ _⟩, ?_⟩⟩
    have hinner : ∀ s, ∫ r, c (s, r) ∂(Kernel.id s) = 0 := fun s ↦ by
      have hsm : StronglyMeasurable (fun r : S ↦ c (s, r)) :=
        (hc.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
      rw [Kernel.id_apply, integral_dirac' _ _ hsm, hc_diag s]
    simp_rw [hinner]
    simpa using hε
  exact structuredWdroPrimalReal_univ_eq_sInf hc ε hloss hΩ

end UnivDual

/-! ### Explicit duals for $P(Y|X)$ (`\label{th:k=Y|X}`) and $P(X|Y)$ (Section 4.3) -/

section CondDual

/-- Equivalence between `OptimalTransport.condYGivenXFamily` and the source characterization
$K_{(x,y)} = \{\delta_x \otimes \mu_{Y|X=x} \mid \mu_{Y|X} : X \leadsto Y
\text{ Markov kernel}\}$. -/
theorem mem_condYGivenXFamily_iff_exists_markovKernel {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {s : X × Y} {P : ProbabilityMeasure (X × Y)} :
    P ∈ condYGivenXFamily s ↔
      ∃ (μYX : Kernel X Y), IsMarkovKernel μYX ∧
        (P : Measure (X × Y)) = (Measure.dirac s.1).prod (μYX s.1) := by
  rw [mem_condYGivenXFamily_iff]
  constructor
  · rintro ⟨ν, hν⟩
    exact ⟨Kernel.const X (ν : Measure Y), inferInstance, hν⟩
  · rintro ⟨μYX, hmk, hP⟩
    exact ⟨⟨μYX s.1, hmk.isProbabilityMeasure s.1⟩, hP⟩

/-- **Strong duality for perturbations in $P(Y|X)$** (`\label{th:k=Y|X}`): on compact Polish Borel
spaces $X$ and $Y$ with continuous cost $c$ and continuous loss $\ell$, when the $P(Y|X)$ ambiguity
ball is nonempty, the structured W-DRO primal equals
$\inf_{\lambda \ge 0} \left(\lambda \varepsilon +
\int_{X \times Y} \sup_{v \in Y} (\ell(x, v) - \lambda c((x, y), (x, v)))\,
d\mu_0(x, y)\right)$. -/
theorem structuredWdroPrimalReal_condYGivenX_eq_sInf {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : (X × Y) × (X × Y) → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure (X × Y)} [IsProbabilityMeasure μ₀]
    {loss : X × Y → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall condYGivenXFamily c ε μ₀).Nonempty) :
    structuredWdroPrimalReal condYGivenXFamily c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε +
        ∫ s : X × Y, sSup (Set.range fun v : Y ↦
          loss (s.1, v) - lam * c (s, (s.1, v))) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  have hne_XY : Nonempty (X × Y) := μ₀.nonempty_of_neZero
  have hne_Y : Nonempty Y := ⟨hne_XY.some.2⟩
  let φ : ℝ → X × Y → ℝ :=
    fun lam s ↦ sSup (Set.range fun v : Y ↦ loss (s.1, v) - lam * c (s, (s.1, v)))
  have hφ_eq : ∀ lam : ℝ, φ lam =
      correspondenceSup (fun _ : X × Y ↦ (Set.univ : Set Y))
        (fun s v ↦ loss (s.1, v) - lam * c (s, (s.1, v))) := by
    intro lam
    ext s
    simp [φ, correspondenceSup_apply]
  have hF_cont : ∀ lam : ℝ, Continuous
      (Function.uncurry fun (s : X × Y) (v : Y) ↦ loss (s.1, v) - lam * c (s, (s.1, v))) := by
    intro lam
    exact (hloss.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
      (continuous_const.mul (hc.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
  have hφ_cont : ∀ lam : ℝ, 0 ≤ lam → Continuous (φ lam) := by
    intro lam _
    rw [hφ_eq lam]
    exact continuous_correspondenceSup isContinuousCorrespondence_const_univ (hF_cont lam)
  have hφ_ae : ∀ lam : ℝ, 0 ≤ lam → ∀ π : Kernel (X × Y) (X × Y),
      IsKernelInFamily condYGivenXFamily μ₀ π →
      ∀ᵐ s ∂μ₀, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ≤ φ lam s := by
    intro lam _ π hπ
    filter_upwards [hπ.ae_mem] with s hs
    obtain ⟨ν, hν⟩ := (mem_condYGivenXFamily_iff).1 hs
    have hπs : π s = (Measure.dirac s.1).prod (ν : Measure Y) := hν
    have hbdd : BddAbove (Set.range fun v : Y ↦ loss (s.1, v) - lam * c (s, (s.1, v))) := by
      have hcont_s : Continuous (fun v : Y ↦ loss (s.1, v) - lam * c (s, (s.1, v))) :=
        (hF_cont lam).comp (continuous_const.prodMk continuous_id)
      simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hcont_s.continuousOn
    have hprod_int :
        Integrable (fun r : X × Y ↦ loss r - lam * c (s, r))
          ((Measure.dirac s.1).prod (ν : Measure Y)) :=
      (hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))))
        |>.integrable_of_compactSpace
    have hsm_outer :
        StronglyMeasurable (fun x : X ↦
          ∫ v : Y, (loss (x, v) - lam * c (s, (x, v))) ∂(ν : Measure Y)) := by
      have hg : Continuous (fun q : X × Y ↦ loss q - lam * c (s, q)) :=
        hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id)))
      exact hg.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable.integral_prod_right'
    have hfiber_int :
        Integrable (fun v : Y ↦ loss (s.1, v) - lam * c (s, (s.1, v))) (ν : Measure Y) :=
      ((hF_cont lam).comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
    rw [hπs, integral_prod _ hprod_int, integral_dirac' _ _ hsm_outer]
    calc ∫ v : Y, (loss (s.1, v) - lam * c (s, (s.1, v))) ∂(ν : Measure Y)
      _ ≤ ∫ _, φ lam s ∂(ν : Measure Y) :=
        integral_mono hfiber_int (integrable_const _) fun v ↦ le_csSup hbdd ⟨v, rfl⟩
      _ = φ lam s := by simp
  have hφ_att : ∀ lam : ℝ, 0 ≤ lam → ∃ π : Kernel (X × Y) (X × Y),
      IsKernelInFamily condYGivenXFamily μ₀ π ∧
      ∫ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ∂μ₀ = ∫ s, φ lam s ∂μ₀ := by
    intro lam _
    obtain ⟨σ, hσ_meas, -, -, hσ_sup⟩ :=
      exists_measurable_mem_argmaxCorrespondence isContinuousCorrespondence_const_univ
        (hF_cont lam)
    let T : X × Y → X × Y := fun s ↦ (s.1, σ s)
    have hT_meas : Measurable T := measurable_fst.prodMk hσ_meas
    let π : Kernel (X × Y) (X × Y) := Kernel.deterministic T hT_meas
    refine ⟨π, ⟨inferInstance, .of_forall fun s ↦ ?_⟩, ?_⟩
    · refine (mem_condYGivenXFamily_iff).2 ⟨diracProba (σ s), ?_⟩
      change Kernel.deterministic T hT_meas s =
        (Measure.dirac s.1).prod (diracProba (σ s) : Measure Y)
      have hdir : (diracProba (σ s) : Measure Y) = Measure.dirac (σ s) := rfl
      rw [Kernel.deterministic_apply, hdir, Measure.dirac_prod_dirac]
    · have hinner : ∀ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) = φ lam s := fun s ↦ by
        have hsm : StronglyMeasurable (fun r : X × Y ↦ loss r - lam * c (s, r)) :=
          (hloss.sub (continuous_const.mul
            (hc.comp (continuous_const.prodMk continuous_id)))).stronglyMeasurable
        change ∫ r, (loss r - lam * c (s, r)) ∂(Kernel.deterministic T hT_meas s) = φ lam s
        rw [Kernel.deterministic_apply, integral_dirac' _ _ hsm]
        simpa [T, φ, correspondenceSup_apply] using hσ_sup s
      simp_rw [hinner]
  have hK_closed : ∀ᵐ s ∂μ₀, IsClosed (condYGivenXFamily s) :=
    .of_forall fun s ↦ isClosed_condYGivenXFamily_of_compact s
  have hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1)
      (P Q : ProbabilityMeasure (X × Y)),
      P ∈ condYGivenXFamily s → Q ∈ condYGivenXFamily s →
      ProbabilityMeasure.convexComb hab P Q ∈ condYGivenXFamily s :=
    .of_forall fun _ _ _ hab _ _ hP hQ ↦ convexComb_mem_condYGivenXFamily hab hP hQ
  exact structuredWdroPrimalReal_eq_sInf_dualPotential hc ε hloss hK_closed hK_convex hΩ φ
    hφ_cont hφ_ae hφ_att

/-- **Strong duality for perturbations in $P(X|Y)$** (Section 4.3): on compact Polish Borel spaces
$X$ and $Y$ with continuous cost $c$ and continuous loss $\ell$, when the $P(X|Y)$ ambiguity ball
is nonempty, the structured W-DRO primal equals
$\inf_{\lambda \ge 0} \left(\lambda \varepsilon +
\int_{X \times Y} \sup_{u \in X} (\ell(u, y) - \lambda c((x, y), (u, y)))\,
d\mu_0(x, y)\right)$. -/
theorem structuredWdroPrimalReal_condXGivenY_eq_sInf {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : (X × Y) × (X × Y) → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure (X × Y)} [IsProbabilityMeasure μ₀]
    {loss : X × Y → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall condXGivenYFamily c ε μ₀).Nonempty) :
    structuredWdroPrimalReal condXGivenYFamily c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε +
        ∫ s : X × Y, sSup (Set.range fun u : X ↦
          loss (u, s.2) - lam * c (s, (u, s.2))) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  have hne_XY : Nonempty (X × Y) := μ₀.nonempty_of_neZero
  have hne_X : Nonempty X := ⟨hne_XY.some.1⟩
  let φ : ℝ → X × Y → ℝ :=
    fun lam s ↦ sSup (Set.range fun u : X ↦ loss (u, s.2) - lam * c (s, (u, s.2)))
  have hφ_eq : ∀ lam : ℝ, φ lam =
      correspondenceSup (fun _ : X × Y ↦ (Set.univ : Set X))
        (fun s u ↦ loss (u, s.2) - lam * c (s, (u, s.2))) := by
    intro lam
    ext s
    simp [φ, correspondenceSup_apply]
  have hF_cont : ∀ lam : ℝ, Continuous
      (Function.uncurry fun (s : X × Y) (u : X) ↦ loss (u, s.2) - lam * c (s, (u, s.2))) := by
    intro lam
    exact (hloss.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).sub
      (continuous_const.mul (hc.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))
  have hφ_cont : ∀ lam : ℝ, 0 ≤ lam → Continuous (φ lam) := by
    intro lam _
    rw [hφ_eq lam]
    exact continuous_correspondenceSup isContinuousCorrespondence_const_univ (hF_cont lam)
  have hφ_ae : ∀ lam : ℝ, 0 ≤ lam → ∀ π : Kernel (X × Y) (X × Y),
      IsKernelInFamily condXGivenYFamily μ₀ π →
      ∀ᵐ s ∂μ₀, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ≤ φ lam s := by
    intro lam _ π hπ
    filter_upwards [hπ.ae_mem] with s hs
    obtain ⟨ν, hν⟩ := (mem_condXGivenYFamily_iff).1 hs
    have hπs : π s = (ν : Measure X).prod (Measure.dirac s.2) := hν
    have hbdd : BddAbove (Set.range fun u : X ↦ loss (u, s.2) - lam * c (s, (u, s.2))) := by
      have hcont_s : Continuous (fun u : X ↦ loss (u, s.2) - lam * c (s, (u, s.2))) :=
        (hF_cont lam).comp (continuous_const.prodMk continuous_id)
      simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hcont_s.continuousOn
    have hprod_int :
        Integrable (fun r : X × Y ↦ loss r - lam * c (s, r))
          ((ν : Measure X).prod (Measure.dirac s.2)) :=
      (hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))))
        |>.integrable_of_compactSpace
    have hsm_outer :
        StronglyMeasurable (fun y : Y ↦
          ∫ u : X, (loss (u, y) - lam * c (s, (u, y))) ∂(ν : Measure X)) := by
      have hg : Continuous (fun q : X × Y ↦ loss q - lam * c (s, q)) :=
        hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id)))
      exact hg.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable.integral_prod_left'
    have hfiber_int :
        Integrable (fun u : X ↦ loss (u, s.2) - lam * c (s, (u, s.2))) (ν : Measure X) :=
      ((hF_cont lam).comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
    rw [hπs, integral_prod_symm _ hprod_int, integral_dirac' _ _ hsm_outer]
    calc ∫ u : X, (loss (u, s.2) - lam * c (s, (u, s.2))) ∂(ν : Measure X)
      _ ≤ ∫ _, φ lam s ∂(ν : Measure X) :=
        integral_mono hfiber_int (integrable_const _) fun u ↦ le_csSup hbdd ⟨u, rfl⟩
      _ = φ lam s := by simp
  have hφ_att : ∀ lam : ℝ, 0 ≤ lam → ∃ π : Kernel (X × Y) (X × Y),
      IsKernelInFamily condXGivenYFamily μ₀ π ∧
      ∫ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ∂μ₀ = ∫ s, φ lam s ∂μ₀ := by
    intro lam _
    obtain ⟨σ, hσ_meas, -, -, hσ_sup⟩ :=
      exists_measurable_mem_argmaxCorrespondence isContinuousCorrespondence_const_univ
        (hF_cont lam)
    let T : X × Y → X × Y := fun s ↦ (σ s, s.2)
    have hT_meas : Measurable T := hσ_meas.prodMk measurable_snd
    let π : Kernel (X × Y) (X × Y) := Kernel.deterministic T hT_meas
    refine ⟨π, ⟨inferInstance, .of_forall fun s ↦ ?_⟩, ?_⟩
    · refine (mem_condXGivenYFamily_iff).2 ⟨diracProba (σ s), ?_⟩
      change Kernel.deterministic T hT_meas s =
        (diracProba (σ s) : Measure X).prod (Measure.dirac s.2)
      have hdir : (diracProba (σ s) : Measure X) = Measure.dirac (σ s) := rfl
      rw [Kernel.deterministic_apply, hdir, Measure.dirac_prod_dirac]
    · have hinner : ∀ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) = φ lam s := fun s ↦ by
        have hsm : StronglyMeasurable (fun r : X × Y ↦ loss r - lam * c (s, r)) :=
          (hloss.sub (continuous_const.mul
            (hc.comp (continuous_const.prodMk continuous_id)))).stronglyMeasurable
        change ∫ r, (loss r - lam * c (s, r)) ∂(Kernel.deterministic T hT_meas s) = φ lam s
        rw [Kernel.deterministic_apply, integral_dirac' _ _ hsm]
        simpa [T, φ, correspondenceSup_apply] using hσ_sup s
      simp_rw [hinner]
  have hK_closed : ∀ᵐ s ∂μ₀, IsClosed (condXGivenYFamily s) :=
    .of_forall fun s ↦ isClosed_condXGivenYFamily_of_compact s
  have hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1)
      (P Q : ProbabilityMeasure (X × Y)),
      P ∈ condXGivenYFamily s → Q ∈ condXGivenYFamily s →
      ProbabilityMeasure.convexComb hab P Q ∈ condXGivenYFamily s :=
    .of_forall fun _ _ _ hab _ _ hP hQ ↦ convexComb_mem_condXGivenYFamily hab hP hQ
  exact structuredWdroPrimalReal_eq_sInf_dualPotential hc ε hloss hK_closed hK_convex hΩ φ
    hφ_cont hφ_ae hφ_att

end CondDual

/-! ### Explicit dual for $P(X)$ perturbations (`\label{th:k=x}`) -/

section XPerturbDual

/-- On compact Polish Borel spaces $X$ and $Y$, weak* closedness of `xPerturbFamily μYX s` at a
point $s \in X \times Y$ implies weak* continuity of the conditional Markov kernel
$x \mapsto \mu_{Y|X=x} \in P(Y)$ on $X$. -/
theorem continuous_kernel_of_isClosed_xPerturbFamily {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μYX : Kernel X Y) [IsMarkovKernel μYX] {s : X × Y}
    (hclosed : IsClosed (xPerturbFamily μYX s)) :
    Continuous (fun x ↦ (μYX x).toProbabilityMeasure) := by
  rw [continuous_iff_seqContinuous]
  intro xseq x hxtend
  let Pseq : ℕ → ProbabilityMeasure (X × Y) := fun n ↦
    (((diracProba (xseq n) : ProbabilityMeasure X) : Measure X) ⊗ₘ μYX).toProbabilityMeasure
  have hPseq_mem : ∀ n, Pseq n ∈ xPerturbFamily μYX s := fun n ↦
    (mem_xPerturbFamily_iff).2 ⟨diracProba (xseq n), rfl⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨P, -, φ, hφ_mono, hP_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k ↦ Pseq (ns k)) fun k ↦ Set.mem_univ _
  have hP_mem : P ∈ xPerturbFamily μYX s :=
    hclosed.mem_of_tendsto hP_tend (.of_forall fun k ↦ hPseq_mem (ns (φ k)))
  obtain ⟨νX, hP_eq⟩ := (mem_xPerturbFamily_iff).1 hP_mem
  have hfst_tend : Tendsto (fun k ↦ (Pseq (ns (φ k))).map Prod.fst) atTop (𝓝 (P.map Prod.fst)) :=
    ((ProbabilityMeasure.continuous_map continuous_fst).tendsto P).comp hP_tend
  have hfst_seq : ∀ k, (Pseq (ns (φ k))).map Prod.fst = diracProba (xseq (ns (φ k))) := by
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (((((diracProba (xseq (ns (φ k))) : ProbabilityMeasure X) : Measure X) ⊗ₘ
      μYX).toProbabilityMeasure : Measure (X × Y))).map Prod.fst = _
    rw [Measure.coe_toProbabilityMeasure, ← Measure.fst]
    exact Measure.fst_compProd _ μYX
  have hfst_P : P.map Prod.fst = νX := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hP_eq, ← Measure.fst]
    exact Measure.fst_compProd _ μYX
  have hdir_tend : Tendsto (fun k ↦ diracProba (xseq (ns (φ k)))) atTop (𝓝 (diracProba x)) :=
    (continuous_diracProba.continuousAt.tendsto).comp (hxtend.comp (hns.comp hφ_mono.tendsto_atTop))
  have hfst_tend' : Tendsto (fun k ↦ diracProba (xseq (ns (φ k)))) atTop (𝓝 νX) := by
    simpa only [hfst_seq, hfst_P] using hfst_tend
  have hνX_eq : νX = diracProba x := tendsto_nhds_unique hfst_tend' hdir_tend
  have hsnd_tend : Tendsto (fun k ↦ (Pseq (ns (φ k))).map Prod.snd) atTop (𝓝 (P.map Prod.snd)) :=
    ((ProbabilityMeasure.continuous_map continuous_snd).tendsto P).comp hP_tend
  have hsnd_seq : ∀ n, (Pseq n).map Prod.snd = (μYX (xseq n)).toProbabilityMeasure := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    change ((((diracProba (xseq n) : ProbabilityMeasure X) : Measure X) ⊗ₘ
      μYX).toProbabilityMeasure : Measure (X × Y)).map Prod.snd = μYX (xseq n)
    have hdir : (diracProba (xseq n) : Measure X) = Measure.dirac (xseq n) := rfl
    rw [Measure.coe_toProbabilityMeasure, ← Measure.snd, Measure.snd_compProd, hdir]
    exact Measure.dirac_bind μYX.measurable _
  have hsnd_P : P.map Prod.snd = (μYX x).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    have hdir : (diracProba x : Measure X) = Measure.dirac x := rfl
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure, hP_eq, hνX_eq,
      ← Measure.snd, Measure.snd_compProd, hdir]
    exact Measure.dirac_bind μYX.measurable _
  refine ⟨φ, ?_⟩
  rw [hsnd_P] at hsnd_tend
  simpa only [Function.comp_apply, hsnd_seq] using hsnd_tend

/-- **Strong duality for perturbations in $P(X)$** (`\label{th:k=x}`): on compact Polish Borel
spaces $X$ and $Y$ with a fixed Markov conditional kernel $\mu_{Y|X} : X \leadsto Y$,
continuous cost $c$, and continuous loss $\ell$, under the weak*-closedness hypothesis of
`OptimalTransport.structuredWdroPrimalReal_eq_structuredWdroDualReal` and nonemptiness of the
$P(X)$ ambiguity ball, the structured W-DRO primal equals
$\inf_{\lambda \ge 0} \left(\lambda \varepsilon +
\int_{X \times Y} \sup_{u \in X} \int_Y (\ell(u, v) - \lambda c((x, y), (u, v)))\,
d\mu_{Y|X=u}(v)\, d\mu_0(x, y)\right)$. -/
theorem structuredWdroPrimalReal_xPerturb_eq_sInf {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μYX : Kernel X Y) [IsMarkovKernel μYX]
    {c : (X × Y) × (X × Y) → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure (X × Y)} [IsProbabilityMeasure μ₀]
    {loss : X × Y → ℝ} (hloss : Continuous loss)
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (xPerturbFamily μYX s))
    (hΩ : (structuredWdroBall (xPerturbFamily μYX) c ε μ₀).Nonempty) :
    structuredWdroPrimalReal (xPerturbFamily μYX) c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε +
        ∫ s : X × Y, sSup (Set.range fun u : X ↦
          ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  have hne_XY : Nonempty (X × Y) := μ₀.nonempty_of_neZero
  have hne_X : Nonempty X := ⟨hne_XY.some.1⟩
  have hclosed_s : ∃ s : X × Y, IsClosed (xPerturbFamily μYX s) := hK_closed.exists
  have hμ_cont : Continuous (fun x ↦ (μYX x).toProbabilityMeasure) :=
    continuous_kernel_of_isClosed_xPerturbFamily μYX hclosed_s.choose_spec
  let φ : ℝ → X × Y → ℝ := fun lam s ↦
    sSup (Set.range fun u : X ↦ ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u))
  have hφ_eq : ∀ lam : ℝ, φ lam =
      correspondenceSup (fun _ : X × Y ↦ (Set.univ : Set X))
        (fun s u ↦ ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) := by
    intro lam
    ext s
    simp [φ, correspondenceSup_apply]
  have hF_cont : ∀ lam : ℝ, Continuous (Function.uncurry fun (s : X × Y) (u : X) ↦
      ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) := fun lam ↦
    continuous_prod_integral_kernel μYX hμ_cont hc hloss lam
  have hφ_cont : ∀ lam : ℝ, 0 ≤ lam → Continuous (φ lam) := by
    intro lam _
    rw [hφ_eq lam]
    exact continuous_correspondenceSup isContinuousCorrespondence_const_univ (hF_cont lam)
  have hφ_ae : ∀ lam : ℝ, 0 ≤ lam → ∀ π : Kernel (X × Y) (X × Y),
      IsKernelInFamily (xPerturbFamily μYX) μ₀ π →
      ∀ᵐ s ∂μ₀, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ≤ φ lam s := by
    intro lam _ π hπ
    filter_upwards [hπ.ae_mem] with s hs
    obtain ⟨νX, hνX⟩ := (mem_xPerturbFamily_iff).1 hs
    have hπs : π s = (νX : Measure X) ⊗ₘ μYX := hνX
    have hbdd : BddAbove (Set.range fun u : X ↦
        ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) := by
      have hcont_s : Continuous (fun u : X ↦
          ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) :=
        (hF_cont lam).comp (continuous_const.prodMk continuous_id)
      simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hcont_s.continuousOn
    have hcomp_int :
        Integrable (fun r : X × Y ↦ loss r - lam * c (s, r)) ((νX : Measure X) ⊗ₘ μYX) :=
      (hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))))
        |>.integrable_of_compactSpace
    have houter_int :
        Integrable (fun u : X ↦
          ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) (νX : Measure X) :=
      ((hF_cont lam).comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
    rw [hπs, Measure.integral_compProd hcomp_int]
    calc ∫ u : X, ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u) ∂(νX : Measure X)
      _ ≤ ∫ _, φ lam s ∂(νX : Measure X) :=
        integral_mono houter_int (integrable_const _) fun u ↦ le_csSup hbdd ⟨u, rfl⟩
      _ = φ lam s := by simp
  have hφ_att : ∀ lam : ℝ, 0 ≤ lam → ∃ π : Kernel (X × Y) (X × Y),
      IsKernelInFamily (xPerturbFamily μYX) μ₀ π ∧
      ∫ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) ∂μ₀ = ∫ s, φ lam s ∂μ₀ := by
    intro lam _
    obtain ⟨σ, hσ_meas, -, -, hσ_sup⟩ :=
      exists_measurable_mem_argmaxCorrespondence isContinuousCorrespondence_const_univ
        (hF_cont lam)
    let π : Kernel (X × Y) (X × Y) := (Kernel.id ×ₖ μYX).comap σ hσ_meas
    refine ⟨π, ⟨inferInstance, .of_forall fun s ↦ ?_⟩, ?_⟩
    · refine (mem_xPerturbFamily_iff).2 ⟨diracProba (σ s), ?_⟩
      have hcomp_dirac : ((diracProba (σ s) : ProbabilityMeasure X) : Measure X) ⊗ₘ μYX =
          (Measure.dirac (σ s)).prod (μYX (σ s)) := by
        have hdir : (diracProba (σ s) : Measure X) = Measure.dirac (σ s) := rfl
        rw [hdir, Measure.compProd_eq_comp_prod]
        ext A hA
        rw [Measure.bind_apply hA (Kernel.id ×ₖ μYX).aemeasurable,
          lintegral_dirac' _ (Kernel.measurable_coe _ hA), Kernel.prod_apply, Kernel.id_apply]
      rw [hcomp_dirac]
      change Kernel.comap (Kernel.id ×ₖ μYX) σ hσ_meas s = (Measure.dirac (σ s)).prod (μYX (σ s))
      rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply]
    · have hinner : ∀ s, ∫ r, (loss r - lam * c (s, r)) ∂(π s) = φ lam s := fun s ↦ by
        have hg_cont : Continuous (fun q : X × Y ↦ loss q - lam * c (s, q)) :=
          hloss.sub (continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id)))
        have hg_int : Integrable (fun q : X × Y ↦ loss q - lam * c (s, q))
            ((Measure.dirac (σ s)).prod (μYX (σ s))) :=
          hg_cont.integrable_of_compactSpace
        have hsm_outer :
            StronglyMeasurable (fun u : X ↦
              ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX (σ s))) :=
          hg_cont.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable.integral_prod_right'
        have hπs : π s = (Measure.dirac (σ s)).prod (μYX (σ s)) := by
          change Kernel.comap (Kernel.id ×ₖ μYX) σ hσ_meas s = _
          rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply]
        rw [hπs, integral_prod _ hg_int, integral_dirac' _ _ hsm_outer]
        simpa [φ, correspondenceSup_apply] using hσ_sup s
      simp_rw [hinner]
  have hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1)
      (P Q : ProbabilityMeasure (X × Y)),
      P ∈ xPerturbFamily μYX s → Q ∈ xPerturbFamily μYX s →
      ProbabilityMeasure.convexComb hab P Q ∈ xPerturbFamily μYX s :=
    .of_forall fun _ _ _ hab _ _ hP hQ ↦ convexComb_mem_xPerturbFamily hab hP hQ
  exact structuredWdroPrimalReal_eq_sInf_dualPotential hc ε hloss hK_closed hK_convex hΩ φ
    hφ_cont hφ_ae hφ_att

/-- Weak*-continuous kernel corollary of
`OptimalTransport.structuredWdroPrimalReal_xPerturb_eq_sInf`: derives weak* closedness of
`OptimalTransport.xPerturbFamily μYX s` directly from weak* continuity of $x \mapsto \mu_{Y|X=x}$.
-/
theorem structuredWdroPrimalReal_xPerturb_eq_sInf_of_continuous {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μYX : Kernel X Y) [IsMarkovKernel μYX]
    (hμ : Continuous (fun x ↦ (μYX x).toProbabilityMeasure))
    {c : (X × Y) × (X × Y) → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure (X × Y)} [IsProbabilityMeasure μ₀]
    {loss : X × Y → ℝ} (hloss : Continuous loss)
    (hΩ : (structuredWdroBall (xPerturbFamily μYX) c ε μ₀).Nonempty) :
    structuredWdroPrimalReal (xPerturbFamily μYX) c ε μ₀ loss =
      sInf ((fun lam : ℝ ↦ lam * ε +
        ∫ s : X × Y, sSup (Set.range fun u : X ↦
          ∫ v : Y, (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) ∂μ₀) '' Set.Ici (0 : ℝ)) :=
  structuredWdroPrimalReal_xPerturb_eq_sInf μYX hc ε hloss
    (.of_forall fun s ↦ isClosed_xPerturbFamily μYX hμ s) hΩ

end XPerturbDual

/-! ### Dirac convex-hull saturation and $P(Y|X)$-pushforward marginal remarks -/

section Remarks

/-- **Dirac convex-hull saturation** (Section 3.1): on a compact Polish Borel space $S$, any
weakly* closed subset $C \subseteq P(S)$ closed under convex combinations and containing all Dirac
masses $\delta_s$ equals all of $P(S)$. -/
theorem eq_univ_of_isClosed_convex_dirac_mem {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {C : Set (ProbabilityMeasure S)} (hC_closed : IsClosed C)
    (hC_conv : ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ C → Q ∈ C → ProbabilityMeasure.convexComb hab P Q ∈ C)
    (hdirac : ∀ s : S, diracProba s ∈ C) :
    C = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro P₀
  by_contra hP₀
  let toWD : ProbabilityMeasure S → WeakDual ℝ C(S, ℝ) := fun P ↦
    StrongDual.toWeakDual
      (LinearMap.mkContinuous
        { toFun := fun f ↦ ∫ x, f x ∂(P : Measure S)
          map_add' := fun f g ↦
            integral_add f.continuous.integrable_of_compactSpace
              g.continuous.integrable_of_compactSpace
          map_smul' := fun r f ↦ integral_smul r f }
        1
        fun f ↦ by
          rw [one_mul, Real.norm_eq_abs]
          calc |∫ x, f x ∂(P : Measure S)|
            _ ≤ ∫ x, |f x| ∂(P : Measure S) := abs_integral_le_integral_abs
            _ ≤ ∫ _, ‖f‖ ∂(P : Measure S) :=
              integral_mono f.continuous.integrable_of_compactSpace.abs (integrable_const _)
                fun x ↦ f.norm_coe_le_norm x
            _ = ‖f‖ := by simp)
  have htoWD_cont : Continuous toWD := by
    refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
    let fb : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
    have heq : (fun P : ProbabilityMeasure S ↦ toWD P f) =
        fun P : ProbabilityMeasure S ↦ ∫ x, fb x ∂(P : Measure S) := funext fun _ ↦ rfl
    rw [heq]
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fb
  have htoWD_inj : Function.Injective toWD := by
    intro P Q hPQ
    have htend : Tendsto (fun _ : ℕ ↦ P) atTop (𝓝 Q) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro fb
      have hval := congrArg (fun φ : WeakDual ℝ C(S, ℝ) ↦ φ fb.toContinuousMap) hPQ
      change ∫ x, fb x ∂(P : Measure S) = ∫ x, fb x ∂(Q : Measure S) at hval
      rw [hval]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds htend
  let SC : Set (WeakDual ℝ C(S, ℝ)) := toWD '' C
  have hSC_closed : IsClosed SC := (hC_closed.isCompact.image htoWD_cont).isClosed
  have hSC_conv : Convex ℝ SC := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
    let a' : ℝ≥0∞ := ENNReal.ofReal a
    let b' : ℝ≥0∞ := ENNReal.ofReal b
    have hab' : a' + b' = 1 := by
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    refine ⟨ProbabilityMeasure.convexComb hab' P Q, hC_conv a' b' hab' P Q hP hQ, ?_⟩
    apply DFunLike.ext
    intro f
    have hfP : Integrable f (a' • (P : Measure S)) :=
      f.continuous.integrable_of_compactSpace.smul_measure ENNReal.ofReal_ne_top
    have hfQ : Integrable f (b' • (Q : Measure S)) :=
      f.continuous.integrable_of_compactSpace.smul_measure ENNReal.ofReal_ne_top
    have hlhs : (a • toWD P + b • toWD Q) f =
        a * ∫ x, f x ∂(P : Measure S) + b * ∫ x, f x ∂(Q : Measure S) := rfl
    have hrhs : toWD (ProbabilityMeasure.convexComb hab' P Q) f =
        ∫ x, f x ∂(ProbabilityMeasure.convexComb hab' P Q : Measure S) := rfl
    rw [hlhs, hrhs, ProbabilityMeasure.toMeasure_convexComb, integral_add_measure hfP hfQ,
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  have hP₀_not : toWD P₀ ∉ SC := by
    rintro ⟨P, hP, hPQ⟩
    exact hP₀ (htoWD_inj hPQ ▸ hP)
  obtain ⟨l, u, hlS, hlP₀⟩ := geometric_hahn_banach_closed_point hSC_conv hSC_closed hP₀_not
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply l
  have hf_dirac : ∀ s : S, f s < u := fun s ↦ by
    have hlt := hlS _ ⟨diracProba s, hdirac s, rfl⟩
    rw [hf] at hlt
    simpa [toWD, diracProba] using hlt
  have hf_P₀ : u < ∫ x, f x ∂(P₀ : Measure S) := by
    rw [hf] at hlP₀
    exact hlP₀
  have hle_u : ∫ x, f x ∂(P₀ : Measure S) ≤ u := by
    calc ∫ x, f x ∂(P₀ : Measure S)
      _ ≤ ∫ _, u ∂(P₀ : Measure S) :=
        integral_mono f.continuous.integrable_of_compactSpace (integrable_const _)
          fun s ↦ (hf_dirac s).le
      _ = u := by simp
  linarith

/-- **Full $P(Y|X)$ ambiguity set characterization** (`Model.tex` line 65): on standard Borel
spaces with nonempty target $Y$, a probability measure $\nu \in P(X \times Y)$ arises as a
$P(Y|X)$-kernel pushforward `kernelPushforward (condYGivenXKernel Hκ) μ₀` if and only if
$\nu$ has the same $X$-marginal as $\mu_0$. -/
theorem exists_condYGivenXKernel_kernelPushforward_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ₀ ν : Measure (X × Y)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] :
    (∃ (Hκ : Kernel X Y), IsMarkovKernel Hκ ∧ kernelPushforward (condYGivenXKernel Hκ) μ₀ = ν) ↔
      μ₀.map Prod.fst = ν.map Prod.fst := by
  constructor
  · rintro ⟨Hκ, hmk, hν⟩
    rw [← hν, kernelPushforward_condYGivenXKernel Hκ μ₀]
    exact (Measure.fst_compProd (μ₀.map Prod.fst) Hκ).symm
  · intro hmarg
    refine ⟨ν.condKernel, inferInstance, ?_⟩
    rw [kernelPushforward_condYGivenXKernel ν.condKernel μ₀]
    have hfst : μ₀.map Prod.fst = ν.fst := hmarg
    rw [hfst]
    exact ν.disintegrate ν.condKernel

end Remarks

/-! ### Intended-domain joint non-vacuity witnesses -/

section NonVacuity

/-- **Intended-domain joint non-vacuity witness** for `condYGivenXFamily` explicit dual
(`OptimalTransport.structuredWdroPrimalReal_condYGivenX_eq_sInf`) on `[0, 1] × [0, 1]`: exhibits
a non-Dirac probability measure $\mu_0$, continuous definite squared-Euclidean cost $c$, continuous
nonconstant loss $\ell$, and $\varepsilon = 1 / 4 > 0$ jointly satisfying every hypothesis and the
explicit finite-dimensional dual conclusion. -/
theorem nondegenerate_condYGivenX_dual_witness :
    ∃ (c : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ×
        (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) → ℝ)
      (ε : ℝ)
      (μ₀ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))
      (loss : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ),
      IsProbabilityMeasure μ₀ ∧
      (∀ s, μ₀ ≠ Measure.dirac s) ∧
      0 < ε ∧
      Continuous c ∧
      (∀ p, 0 ≤ c p) ∧
      (∀ s r, c (s, r) = 0 ↔ s = r) ∧
      Continuous loss ∧
      (structuredWdroBall condYGivenXFamily c ε μ₀).Nonempty ∧
      structuredWdroPrimalReal condYGivenXFamily c ε μ₀ loss =
        sInf ((fun lam : ℝ ↦ lam * ε +
          ∫ s : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
            sSup (Set.range fun v : Set.Icc (0 : ℝ) 1 ↦
              loss (s.1, v) - lam * c (s, (s.1, v))) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  let I := Set.Icc (0 : ℝ) 1
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have : PolishSpace I := isClosed_Icc.polishSpace
  let a₀ : I := ⟨0, by norm_num, by norm_num⟩
  let a₁ : I := ⟨1, by norm_num, by norm_num⟩
  let s₀ : I × I := (a₀, a₀)
  let s₁ : I × I := (a₁, a₁)
  let μ₀ : Measure (I × I) := (2⁻¹ : ℝ≥0∞) • Measure.dirac s₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac s₁
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hs01 : s₀ ≠ s₁ := fun h ↦ by
    have := congrArg (fun p : I × I ↦ (p.1 : ℝ)) h
    norm_num [s₀, s₁, a₀, a₁] at this
  have hμ₀_nonDirac : ∀ s : I × I, μ₀ ≠ Measure.dirac s := by
    intro s hs
    have hval := congrArg (fun ν : Measure (I × I) ↦ ν {s₀}) hs
    have hlhs : μ₀ {s₀} = 2⁻¹ := by simp [μ₀, hs01.symm]
    rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton s₀)] at hval
    by_cases hss : s = s₀
    · rw [hss, Set.indicator_of_mem (Set.mem_singleton s₀), Pi.one_apply] at hval
      norm_num at hval
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hss)] at hval
      norm_num at hval
  let c : (I × I) × (I × I) → ℝ := fun p ↦
    ((p.1.1 : ℝ) - (p.2.1 : ℝ)) ^ 2 + ((p.1.2 : ℝ) - (p.2.2 : ℝ)) ^ 2
  let ε : ℝ := 1 / 4
  let loss : I × I → ℝ := fun s ↦ ((s.1 : ℝ) - (s.2 : ℝ)) ^ 2
  have hc_cont : Continuous c :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).pow 2).add
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).pow 2)
  have hc_nn : ∀ p, 0 ≤ c p := fun p ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc_def : ∀ s r, c (s, r) = 0 ↔ s = r := fun s r ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [c]⟩
    have h1 : ((s.1 : ℝ) - (r.1 : ℝ)) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((s.2 : ℝ) - (r.2 : ℝ))]) (sq_nonneg _)
    have h2 : ((s.2 : ℝ) - (r.2 : ℝ)) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((s.1 : ℝ) - (r.1 : ℝ))]) (sq_nonneg _)
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 h1)))
      (Subtype.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 h2)))
  have hloss_cont : Continuous loss :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).pow 2
  have hΩ : (structuredWdroBall condYGivenXFamily c ε μ₀).Nonempty := by
    refine ⟨Kernel.id,
      (mem_structuredWdroBall_iff_of_continuous hc_cont).2 ⟨⟨inferInstance, ?_⟩, ?_⟩⟩
    · refine .of_forall fun s ↦ ?_
      let Ps : ProbabilityMeasure (I × I) := ⟨Kernel.id s, IsMarkovKernel.isProbabilityMeasure s⟩
      change Ps ∈ condYGivenXFamily s
      rw [mem_condYGivenXFamily_iff_map_fst]
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (Kernel.id s).map Prod.fst = (diracProba s.1 : Measure I)
      rw [Kernel.id_apply, Measure.map_dirac' measurable_fst]
      rfl
    · have hinner : ∀ s, ∫ r, c (s, r) ∂(Kernel.id s) = 0 := fun s ↦ by
        have hsm : StronglyMeasurable (fun r ↦ c (s, r)) :=
          (hc_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
        rw [Kernel.id_apply, integral_dirac' _ _ hsm]
        simp [c]
      simp_rw [hinner]
      norm_num [ε]
  exact ⟨c, ε, μ₀, loss, hμ₀_prob, hμ₀_nonDirac, by norm_num [ε], hc_cont, hc_nn, hc_def,
    hloss_cont, hΩ, structuredWdroPrimalReal_condYGivenX_eq_sInf hc_cont ε hloss_cont hΩ⟩

/-- **Intended-domain joint non-vacuity witness** for `xPerturbFamily` explicit dual
(`OptimalTransport.structuredWdroPrimalReal_xPerturb_eq_sInf`) on `[0, 1] × [0, 1]`: exhibits an
$x$-dependent, non-Dirac, weakly* continuous Markov kernel
$\mu_{Y|X=x} = (1 - x)\delta_0 + x\delta_1$, a non-Dirac probability measure $\mu_0$, continuous
definite cost $c$, continuous loss $\ell$, and $\varepsilon = 1 / 4 > 0$ jointly satisfying every
hypothesis (including weak* closedness `hK_closed` and ball nonemptiness `hΩ`) and the explicit
$P(X)$ dual representation. -/
theorem nondegenerate_xPerturb_dual_witness :
    ∃ (μYX : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
      (_ : IsMarkovKernel μYX)
      (c : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ×
        (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) → ℝ)
      (ε : ℝ)
      (μ₀ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1))
      (loss : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ),
      (∀ x : Set.Icc (0 : ℝ) 1, ∀ y : Set.Icc (0 : ℝ) 1,
        x ≠ ⟨0, by norm_num, by norm_num⟩ → x ≠ ⟨1, by norm_num, by norm_num⟩ →
          μYX x ≠ Measure.dirac y) ∧
      μYX ⟨0, by norm_num, by norm_num⟩ ≠ μYX ⟨1, by norm_num, by norm_num⟩ ∧
      IsProbabilityMeasure μ₀ ∧
      (∀ s, μ₀ ≠ Measure.dirac s) ∧
      0 < ε ∧
      Continuous c ∧
      (∀ p, 0 ≤ c p) ∧
      (∀ s r, c (s, r) = 0 ↔ s = r) ∧
      Continuous loss ∧
      (∀ᵐ s ∂μ₀, IsClosed (xPerturbFamily μYX s)) ∧
      (structuredWdroBall (xPerturbFamily μYX) c ε μ₀).Nonempty ∧
      structuredWdroPrimalReal (xPerturbFamily μYX) c ε μ₀ loss =
        sInf ((fun lam : ℝ ↦ lam * ε +
          ∫ s : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
            sSup (Set.range fun u : Set.Icc (0 : ℝ) 1 ↦
              ∫ v : Set.Icc (0 : ℝ) 1,
                (loss (u, v) - lam * c (s, (u, v))) ∂(μYX u)) ∂μ₀) '' Set.Ici (0 : ℝ)) := by
  let I := Set.Icc (0 : ℝ) 1
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have : PolishSpace I := isClosed_Icc.polishSpace
  let a₀ : I := ⟨0, by norm_num, by norm_num⟩
  let a₁ : I := ⟨1, by norm_num, by norm_num⟩
  have ha01 : a₀ ≠ a₁ := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [a₀, a₁] at this
  have hμ_meas : Measurable (fun x : I ↦
      ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
        ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hfun : (fun x : I ↦ (ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
          ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) A) =
        fun x : I ↦ ENNReal.ofReal (1 - (x : ℝ)) * Measure.dirac a₀ A +
          ENNReal.ofReal (x : ℝ) * Measure.dirac a₁ A := by
      ext x
      simp [add_apply, smul_apply, smul_eq_mul]
    rw [hfun]
    have h1 : Measurable (fun x : I ↦ ENNReal.ofReal (1 - (x : ℝ))) :=
      ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_subtype_val).measurable
    have h2 : Measurable (fun x : I ↦ ENNReal.ofReal (x : ℝ)) :=
      ENNReal.measurable_ofReal.comp continuous_subtype_val.measurable
    exact (h1.mul_const _).add (h2.mul_const _)
  let μYX : Kernel I I :=
    ⟨fun x ↦ ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
      ENNReal.ofReal (x : ℝ) • Measure.dirac a₁, hμ_meas⟩
  have hmk : IsMarkovKernel μYX := ⟨fun x ↦ ⟨by
    change (ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
      ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 x.2.2) x.2.1]
    simp⟩⟩
  have hμ_cont : Continuous (fun x : I ↦ (μYX x).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have heq : (fun x : I ↦ ∫ ω : I, f ω ∂((μYX x).toProbabilityMeasure : Measure I)) =
        fun x : I ↦ (1 - (x : ℝ)) * f a₀ + (x : ℝ) * f a₁ := by
      ext x
      rw [Measure.coe_toProbabilityMeasure]
      change ∫ y : I, f y ∂(ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
        ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) = _
      have hint1 : Integrable f (ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀) :=
        (f.integrable _).smul_measure ENNReal.ofReal_ne_top
      have hint2 : Integrable f (ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) :=
        (f.integrable _).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ f.continuous.stronglyMeasurable,
        integral_dirac' _ _ f.continuous.stronglyMeasurable,
        ENNReal.toReal_ofReal (sub_nonneg.2 x.2.2), ENNReal.toReal_ofReal x.2.1,
        smul_eq_mul, smul_eq_mul]
    rw [heq]
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hμ_nonDirac : ∀ x y : I, x ≠ a₀ → x ≠ a₁ → μYX x ≠ Measure.dirac y := by
    intro x y hx0 hx1 hxy
    have hx_pos : (0 : ℝ) < (x : ℝ) :=
      lt_of_le_of_ne x.2.1 (fun h ↦ hx0 (Subtype.ext h.symm))
    have h1x_pos : (0 : ℝ) < 1 - (x : ℝ) :=
      sub_pos.2 (lt_of_le_of_ne x.2.2 (fun h ↦ hx1 (Subtype.ext h)))
    have ha : 0 < μYX x {a₀} := by
      change 0 < (ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
        ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) {a₀}
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton a₀),
        Set.indicator_of_mem (Set.mem_singleton a₀), Pi.one_apply, mul_one,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 ha01.symm), mul_zero, add_zero]
      exact ENNReal.ofReal_pos.2 h1x_pos
    have hb : 0 < μYX x {a₁} := by
      change 0 < (ENNReal.ofReal (1 - (x : ℝ)) • Measure.dirac a₀ +
        ENNReal.ofReal (x : ℝ) • Measure.dirac a₁) {a₁}
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton a₁),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 ha01), mul_zero, zero_add,
        Set.indicator_of_mem (Set.mem_singleton a₁), Pi.one_apply, mul_one]
      exact ENNReal.ofReal_pos.2 hx_pos
    rw [hxy, Measure.dirac_apply' _ (measurableSet_singleton a₀)] at ha
    rw [hxy, Measure.dirac_apply' _ (measurableSet_singleton a₁)] at hb
    by_cases hya : y = a₀
    · subst hya
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 ha01)] at hb
      exact lt_irrefl _ hb
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hya)] at ha
      exact lt_irrefl _ ha
  have hμ_diff : μYX a₀ ≠ μYX a₁ := by
    intro h
    have h0 := congrArg (fun ν : Measure I ↦ ν {a₀}) h
    have hlhs : μYX a₀ {a₀} = 1 := by
      change (ENNReal.ofReal (1 - (0 : ℝ)) • Measure.dirac a₀ +
        ENNReal.ofReal (0 : ℝ) • Measure.dirac a₁) {a₀} = 1
      simp [Measure.dirac_apply' _ (measurableSet_singleton a₀)]
    have hrhs : μYX a₁ {a₀} = 0 := by
      change (ENNReal.ofReal (1 - (1 : ℝ)) • Measure.dirac a₀ +
        ENNReal.ofReal (1 : ℝ) • Measure.dirac a₁) {a₀} = 0
      simp [Measure.dirac_apply' _ (measurableSet_singleton a₀), ha01.symm]
    rw [hlhs, hrhs] at h0
    exact one_ne_zero h0
  let s₀ : I × I := (a₀, a₀)
  let s₁ : I × I := (a₁, a₁)
  have hs01 : s₀ ≠ s₁ := fun h ↦ ha01 (congrArg Prod.fst h)
  let μ₀ : Measure (I × I) := (2⁻¹ : ℝ≥0∞) • Measure.dirac s₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac s₁
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hμ₀_nonDirac : ∀ s : I × I, μ₀ ≠ Measure.dirac s := by
    intro s hs
    have hval := congrArg (fun ν : Measure (I × I) ↦ ν {s₀}) hs
    have hlhs : μ₀ {s₀} = 2⁻¹ := by simp [μ₀, hs01.symm]
    rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton s₀)] at hval
    by_cases hss : s = s₀
    · rw [hss, Set.indicator_of_mem (Set.mem_singleton s₀), Pi.one_apply] at hval
      norm_num at hval
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hss)] at hval
      norm_num at hval
  let c : (I × I) × (I × I) → ℝ := fun p ↦
    ((p.1.1 : ℝ) - (p.2.1 : ℝ)) ^ 2 + ((p.1.2 : ℝ) - (p.2.2 : ℝ)) ^ 2
  let ε : ℝ := 1 / 4
  let loss : I × I → ℝ := fun s ↦ ((s.1 : ℝ) - (s.2 : ℝ)) ^ 2
  have hc_cont : Continuous c :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).pow 2).add
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).pow 2)
  have hc_nn : ∀ p, 0 ≤ c p := fun p ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc_def : ∀ s r, c (s, r) = 0 ↔ s = r := fun s r ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [c]⟩
    have h1 : ((s.1 : ℝ) - (r.1 : ℝ)) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((s.2 : ℝ) - (r.2 : ℝ))]) (sq_nonneg _)
    have h2 : ((s.2 : ℝ) - (r.2 : ℝ)) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ((s.1 : ℝ) - (r.1 : ℝ))]) (sq_nonneg _)
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 h1)))
      (Subtype.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 h2)))
  have hloss_cont : Continuous loss :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).pow 2
  have hK_closed : ∀ᵐ s ∂μ₀, IsClosed (xPerturbFamily μYX s) :=
    .of_forall fun s ↦ isClosed_xPerturbFamily μYX hμ_cont s
  have hΩ : (structuredWdroBall (xPerturbFamily μYX) c ε μ₀).Nonempty := by
    let π₀ : Kernel (I × I) (I × I) := (Kernel.id ×ₖ μYX).comap Prod.fst measurable_fst
    refine ⟨π₀, (mem_structuredWdroBall_iff_of_continuous hc_cont).2 ⟨⟨inferInstance, ?_⟩, ?_⟩⟩
    · refine .of_forall fun s ↦ (mem_xPerturbFamily_iff).2 ⟨diracProba s.1, ?_⟩
      change Kernel.comap (Kernel.id ×ₖ μYX) Prod.fst measurable_fst s =
        (diracProba s.1 : Measure I) ⊗ₘ μYX
      have hdir : (diracProba s.1 : Measure I) = Measure.dirac s.1 := rfl
      rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply, hdir,
        Measure.compProd_eq_comp_prod]
      ext A hA
      rw [Measure.bind_apply hA (Kernel.id ×ₖ μYX).aemeasurable,
        lintegral_dirac' _ (Kernel.measurable_coe _ hA), Kernel.prod_apply, Kernel.id_apply]
    · have hinner_s₀ : ∫ r, c (s₀, r) ∂(π₀ s₀) = 0 := by
        have hπ₀ : π₀ s₀ = (Measure.dirac a₀).prod (μYX a₀) := by
          change Kernel.comap (Kernel.id ×ₖ μYX) Prod.fst measurable_fst s₀ = _
          rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply]
        have hc_int : Integrable (fun r ↦ c (s₀, r)) ((Measure.dirac a₀).prod (μYX a₀)) :=
          (hc_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
        have hsm_outer : StronglyMeasurable (fun x : I ↦ ∫ y : I, c (s₀, (x, y)) ∂(μYX a₀)) :=
          (hc_cont.comp (continuous_const.prodMk continuous_id))
            |>.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable.integral_prod_right'
        have hμ_dirac : μYX a₀ = Measure.dirac a₀ := by
          change ENNReal.ofReal (1 - (0 : ℝ)) • Measure.dirac a₀ +
            ENNReal.ofReal (0 : ℝ) • Measure.dirac a₁ = Measure.dirac a₀
          simp
        have hsm_y : StronglyMeasurable (fun y : I ↦ c (s₀, (a₀, y))) :=
          (hc_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).stronglyMeasurable
        rw [hπ₀, integral_prod _ hc_int, integral_dirac' _ _ hsm_outer, hμ_dirac,
          integral_dirac' _ _ hsm_y]
        simp [c, s₀]
      have hinner_s₁ : ∫ r, c (s₁, r) ∂(π₀ s₁) = 0 := by
        have hπ₁ : π₀ s₁ = (Measure.dirac a₁).prod (μYX a₁) := by
          change Kernel.comap (Kernel.id ×ₖ μYX) Prod.fst measurable_fst s₁ = _
          rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply]
        have hc_int : Integrable (fun r ↦ c (s₁, r)) ((Measure.dirac a₁).prod (μYX a₁)) :=
          (hc_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
        have hsm_outer : StronglyMeasurable (fun x : I ↦ ∫ y : I, c (s₁, (x, y)) ∂(μYX a₁)) :=
          (hc_cont.comp (continuous_const.prodMk continuous_id))
            |>.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable.integral_prod_right'
        have hμ_dirac : μYX a₁ = Measure.dirac a₁ := by
          change ENNReal.ofReal (1 - (1 : ℝ)) • Measure.dirac a₀ +
            ENNReal.ofReal (1 : ℝ) • Measure.dirac a₁ = Measure.dirac a₁
          simp
        have hsm_y : StronglyMeasurable (fun y : I ↦ c (s₁, (a₁, y))) :=
          (hc_cont.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))).stronglyMeasurable
        rw [hπ₁, integral_prod _ hc_int, integral_dirac' _ _ hsm_outer, hμ_dirac,
          integral_dirac' _ _ hsm_y]
        simp [c, s₁]
      have hsm_c : StronglyMeasurable (fun s ↦ ∫ r, c (s, r) ∂(π₀ s)) :=
        hc_cont.measurable_prod_of_sigmaCompact_of_compact.stronglyMeasurable
          |>.integral_kernel_prod_right'
      have hint1 : Integrable (fun s ↦ ∫ r, c (s, r) ∂(π₀ s)) ((2⁻¹ : ℝ≥0∞) • Measure.dirac s₀) :=
        ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num)))
      have hint2 : Integrable (fun s ↦ ∫ r, c (s, r) ∂(π₀ s)) ((2⁻¹ : ℝ≥0∞) • Measure.dirac s₁) :=
        ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num)))
      dsimp only [μ₀]
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hsm_c, integral_dirac' _ _ hsm_c, hinner_s₀, hinner_s₁]
      norm_num [ε]
  exact ⟨μYX, hmk, c, ε, μ₀, loss, hμ_nonDirac, hμ_diff, hμ₀_prob, hμ₀_nonDirac,
    by norm_num [ε], hc_cont, hc_nn, hc_def, hloss_cont, hK_closed, hΩ,
    structuredWdroPrimalReal_xPerturb_eq_sInf μYX hc_cont ε hloss_cont hK_closed hΩ⟩

end NonVacuity

end OptimalTransport

end Papers.arxiv_2606_30230
