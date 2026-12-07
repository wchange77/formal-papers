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

public import Papers.arxiv_2606_30230.WeakDuality

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# General Strong Duality for Structured Distributionally Robust Optimization

This module formalizes weak* closedness and compactness of the structured joint measure family
$\Omega_K$ (`lem:close`), strong duality (`thm:w-padro-strong-duality`), primal attainment, and
an intended-domain non-vacuity witness from Section 3
(`Sections/Strong_duality.tex`, lines 66–71) and Appendix B
(`Sections/Duality_proof.tex`, lines 145–187, 238–321) of
Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, and Marcello Carioni,
*A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
(`arXiv:2606.30230`).

## Main declarations

- **Joint measure family $\Omega_K$ and weak* closedness / compactness**:
  - `OptimalTransport.kernelCompProdSet`, `OptimalTransport.kernelCompProdSet_def`,
    `OptimalTransport.mem_kernelCompProdSet_iff`.
  - `OptimalTransport.convexComb_mem_kernelCompProdSet`.
  - `OptimalTransport.isClosed_kernelCompProdSet`,
    `OptimalTransport.isCompact_kernelCompProdSet`.
- **General strong duality and primal attainment**:
  - `OptimalTransport.exists_mem_structuredWdroBall_expectedKernelLoss_eq`.
  - `OptimalTransport.structuredWdroPrimalReal_eq_structuredWdroDualReal`.
  - `OptimalTransport.structuredWdroPrimal_eq_structuredWdroDual`.
- **Intended-domain joint non-vacuity**:
  - `OptimalTransport.nondegenerate_strongDuality_witness`.

## Source correspondence

- `Sections/Duality_proof.tex` (`lines 145–187`):
  - Weak* closedness Lemma `\label{lem:close}`: `OptimalTransport.kernelCompProdSet`,
    `OptimalTransport.convexComb_mem_kernelCompProdSet`,
    `OptimalTransport.isClosed_kernelCompProdSet`,
    `OptimalTransport.isCompact_kernelCompProdSet`.
- `Sections/Strong_duality.tex` (`lines 66–71`) and
  `Sections/Duality_proof.tex` (`lines 238–321`):
  - Strong duality Theorem `\label{thm:w-padro-strong-duality}` and primal attainment:
    `OptimalTransport.exists_mem_structuredWdroBall_expectedKernelLoss_eq`,
    `OptimalTransport.structuredWdroPrimalReal_eq_structuredWdroDualReal`,
    `OptimalTransport.structuredWdroPrimal_eq_structuredWdroDual`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2606_30230

namespace OptimalTransport

/-! ### Joint composition-product set $\Omega_K$, convexity, and weak* compactness -/

section KernelCompProdSet

/-- The set $\Omega_K \subseteq P(S \times S)$ of joint probability distributions of the form
$\mu_0 \otimes_m \pi$ where $\pi : S \leadsto S$ belongs to
`OptimalTransport.IsKernelInFamily K μ₀`. -/
def kernelCompProdSet {S : Type*} [MeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S) :
    Set (ProbabilityMeasure (S × S)) :=
  {P : ProbabilityMeasure (S × S) |
    ∃ π : Kernel S S, IsKernelInFamily K μ₀ π ∧ (P : Measure (S × S)) = μ₀ ⊗ₘ π}

/-- Defining equality for `OptimalTransport.kernelCompProdSet`. -/
theorem kernelCompProdSet_def {S : Type*} [MeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S) :
    kernelCompProdSet K μ₀ =
      {P : ProbabilityMeasure (S × S) |
        ∃ π : Kernel S S, IsKernelInFamily K μ₀ π ∧ (P : Measure (S × S)) = μ₀ ⊗ₘ π} :=
  rfl

/-- Membership characterization for `OptimalTransport.kernelCompProdSet`. -/
@[simp]
theorem mem_kernelCompProdSet_iff {S : Type*} [MeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S} {P : ProbabilityMeasure (S × S)} :
    P ∈ kernelCompProdSet K μ₀ ↔
      ∃ π : Kernel S S, IsKernelInFamily K μ₀ π ∧ (P : Measure (S × S)) = μ₀ ⊗ₘ π :=
  Iff.rfl

/-- When `K s` is closed under `ProbabilityMeasure.convexComb` for $\mu_0$-almost every $s \in S$,
`OptimalTransport.kernelCompProdSet K μ₀` is closed under `ProbabilityMeasure.convexComb`. -/
theorem convexComb_mem_kernelCompProdSet {S : Type*} [MeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S} [SFinite μ₀]
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    {a b : ℝ≥0∞} (hab : a + b = 1) {P Q : ProbabilityMeasure (S × S)}
    (hP : P ∈ kernelCompProdSet K μ₀) (hQ : Q ∈ kernelCompProdSet K μ₀) :
    ProbabilityMeasure.convexComb hab P Q ∈ kernelCompProdSet K μ₀ := by
  obtain ⟨π₁, hπ₁, hP_eq⟩ := (mem_kernelCompProdSet_iff).1 hP
  obtain ⟨π₂, hπ₂, hQ_eq⟩ := (mem_kernelCompProdSet_iff).1 hQ
  have hmk₁ : IsMarkovKernel π₁ := hπ₁.isMarkovKernel
  have hmk₂ : IsMarkovKernel π₂ := hπ₂.isMarkovKernel
  have hπ_meas : Measurable (fun s ↦ a • π₁ s + b • π₂ s) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hfun : (fun s ↦ (a • π₁ s + b • π₂ s) A) = fun s ↦ a * π₁ s A + b * π₂ s A := by
      ext s
      simp [add_apply, smul_apply, smul_eq_mul]
    rw [hfun]
    exact ((Kernel.measurable_coe π₁ hA).const_mul a).add
      ((Kernel.measurable_coe π₂ hA).const_mul b)
  let π : Kernel S S := ⟨fun s ↦ a • π₁ s + b • π₂ s, hπ_meas⟩
  have hmk : IsMarkovKernel π := ⟨fun s ↦ ⟨by
    change (a • π₁ s + b • π₂ s) Set.univ = 1
    simp [hab]⟩⟩
  have hK : IsKernelInFamily K μ₀ π := by
    refine (isKernelInFamily_iff_of_isMarkovKernel).2 ?_
    filter_upwards [hK_convex, hπ₁.ae_mem, hπ₂.ae_mem] with s hs_conv hs₁ hs₂
    let Ps : ProbabilityMeasure S := ⟨π s, hmk.isProbabilityMeasure s⟩
    let P₁s : ProbabilityMeasure S := ⟨π₁ s, hmk₁.isProbabilityMeasure s⟩
    let P₂s : ProbabilityMeasure S := ⟨π₂ s, hmk₂.isProbabilityMeasure s⟩
    have hcomb := hs_conv a b hab P₁s P₂s hs₁ hs₂
    have heq : Ps = ProbabilityMeasure.convexComb hab P₁s P₂s := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_convexComb]
      rfl
    change Ps ∈ K s
    exact heq.symm ▸ hcomb
  refine (mem_kernelCompProdSet_iff).2 ⟨π, hK, ?_⟩
  rw [ProbabilityMeasure.toMeasure_convexComb, hP_eq, hQ_eq]
  ext A hA
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.compProd_apply hA, Measure.compProd_apply hA, Measure.compProd_apply hA]
  have hπ_apply : ∀ s, π s (Prod.mk s ⁻¹' A) =
      a * π₁ s (Prod.mk s ⁻¹' A) + b * π₂ s (Prod.mk s ⁻¹' A) := fun s ↦ rfl
  simp_rw [hπ_apply]
  have hm₁ : Measurable (fun s ↦ a * π₁ s (Prod.mk s ⁻¹' A)) :=
    (Kernel.measurable_kernel_prodMk_left hA).const_mul a
  have hm₂ : Measurable (fun s ↦ b * π₂ s (Prod.mk s ⁻¹' A)) :=
    (Kernel.measurable_kernel_prodMk_left hA).const_mul b
  rw [lintegral_add_left hm₁, lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hA),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hA)]

end KernelCompProdSet

/-! ### Private separation, measurability, and domination helpers -/

section PrivateHelpers

private lemma abs_integral_continuousMap_le_norm {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (f : C(E, ℝ)) :
    |∫ x, f x ∂ν| ≤ ‖f‖ := by
  calc |∫ x, f x ∂ν|
    _ ≤ ∫ x, |f x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _, ‖f‖ ∂ν :=
      integral_mono f.continuous.integrable_of_compactSpace.abs (integrable_const _)
        fun x ↦ f.norm_coe_le_norm x
    _ = ‖f‖ := by simp

private lemma kernel_integral_continuousMap_measurable {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (f : C(S, ℝ)) :
    Measurable (fun s ↦ ∫ r, f r ∂(κ s)) := by
  have hf_meas : Measurable (fun p : S × S ↦ f p.2) :=
    (f.continuous.comp continuous_snd).measurable_prod_of_sigmaCompact_of_compact
  exact hf_meas.stronglyMeasurable.integral_kernel_prod_right'.measurable

private def probToWeakDual {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (P : ProbabilityMeasure E) :
    WeakDual ℝ C(E, ℝ) :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x, f x ∂(P : Measure E)
        map_add' := fun f g ↦
          integral_add f.continuous.integrable_of_compactSpace
            g.continuous.integrable_of_compactSpace
        map_smul' := fun c f ↦ integral_smul c f }
      1
      fun f ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact abs_integral_continuousMap_le_norm (P : Measure E) f)

private lemma probToWeakDual_apply {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (P : ProbabilityMeasure E) (f : C(E, ℝ)) :
    probToWeakDual P f = ∫ x, f x ∂(P : Measure E) :=
  rfl

private lemma continuous_probToWeakDual {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Continuous (probToWeakDual (E := E)) := by
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  let fb : E →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  have heq : (fun P : ProbabilityMeasure E ↦ probToWeakDual P f) =
      fun P : ProbabilityMeasure E ↦ ∫ x, fb x ∂(P : Measure E) := by
    ext P
    rfl
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fb

private lemma probToWeakDual_injective {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    Function.Injective (probToWeakDual (E := E)) := by
  intro P Q hPQ
  apply ProbabilityMeasure.toMeasure_injective
  have hregP : (P : Measure E).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (P : Measure E)
  have hregQ : (Q : Measure E).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (Q : Measure E)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h := congrArg (fun φ : WeakDual ℝ C(E, ℝ) ↦ φ f.toContinuousMap) hPQ
  simpa only [probToWeakDual_apply, CompactlySupportedContinuousMap.coe_toContinuousMap] using h

private lemma exists_continuousMap_separating_of_isClosed_convex
    {E : Type*} [TopologicalSpace E] [CompactSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {C : Set (ProbabilityMeasure E)} (hC_closed : IsClosed C)
    (hC_conv : ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure E),
      P ∈ C → Q ∈ C → ProbabilityMeasure.convexComb hab P Q ∈ C)
    {P₀ : ProbabilityMeasure E} (hP₀ : P₀ ∉ C) :
    ∃ (f : C(E, ℝ)) (u : ℝ),
      (∀ P ∈ C, ∫ x, f x ∂(P : Measure E) < u) ∧ u < ∫ x, f x ∂(P₀ : Measure E) := by
  let S_wd : Set (WeakDual ℝ C(E, ℝ)) := probToWeakDual '' C
  have hS_closed : IsClosed S_wd :=
    (hC_closed.isCompact.image continuous_probToWeakDual).isClosed
  have hS_conv : Convex ℝ S_wd := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ a b ha hb hab
    let a' : ℝ≥0∞ := ENNReal.ofReal a
    let b' : ℝ≥0∞ := ENNReal.ofReal b
    have hab' : a' + b' = 1 := by
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    refine ⟨ProbabilityMeasure.convexComb hab' P Q, hC_conv a' b' hab' P Q hP hQ, ?_⟩
    apply DFunLike.ext
    intro f
    have hfP : Integrable f (a' • (P : Measure E)) :=
      f.continuous.integrable_of_compactSpace.smul_measure ENNReal.ofReal_ne_top
    have hfQ : Integrable f (b' • (Q : Measure E)) :=
      f.continuous.integrable_of_compactSpace.smul_measure ENNReal.ofReal_ne_top
    have hlhs : (a • probToWeakDual P + b • probToWeakDual Q) f =
        a * ∫ x, f x ∂(P : Measure E) + b * ∫ x, f x ∂(Q : Measure E) := rfl
    rw [hlhs, probToWeakDual_apply, ProbabilityMeasure.toMeasure_convexComb,
      integral_add_measure hfP hfQ, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  have hP₀_not : probToWeakDual P₀ ∉ S_wd := by
    rintro ⟨P, hP, hPQ⟩
    exact hP₀ (probToWeakDual_injective hPQ ▸ hP)
  obtain ⟨l, u, hlS, hlP₀⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hP₀_not
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply l
  refine ⟨f, u, fun P hP ↦ ?_, ?_⟩
  · simpa only [hf, probToWeakDual_apply] using hlS _ ⟨P, hP, rfl⟩
  · simpa only [hf, probToWeakDual_apply] using hlP₀

private lemma measurable_iSup_nat_bounded {S : Type*} [MeasurableSpace S]
    (g : ℕ → S → ℝ) (hg_meas : ∀ n, Measurable (g n)) (B : ℝ) (hg_le : ∀ n s, g n s ≤ B) :
    Measurable (fun s ↦ ⨆ n : ℕ, g n s) := by
  let G : ℕ → S → ℝ := Nat.rec (g 0) fun n prev s ↦ max (prev s) (g (n + 1) s)
  have hG_meas : ∀ N, Measurable (G N) := by
    intro N
    induction N with
    | zero => exact hg_meas 0
    | succ n ih => exact ih.max (hg_meas (n + 1))
  have hG_mono : ∀ s, Monotone (fun N ↦ G N s) := fun s ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hg_le_G : ∀ n s, g n s ≤ G n s := fun n s ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hG_le_iSup : ∀ N s, G N s ≤ ⨆ n : ℕ, g n s := by
    intro N s
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ g n s) :=
      ⟨B, Set.forall_mem_range.2 fun n ↦ hg_le n s⟩
    induction N with
    | zero => exact le_ciSup hbdd 0
    | succ n ih => exact max_le ih (le_ciSup hbdd (n + 1))
  have htend : ∀ s, Tendsto (fun N ↦ G N s) atTop (𝓝 (⨆ n : ℕ, g n s)) := by
    intro s
    refine tendsto_atTop_isLUB (hG_mono s) ⟨fun _ ⟨N, hN⟩ ↦ hN ▸ hG_le_iSup N s, fun y hy ↦ ?_⟩
    refine ciSup_le fun n ↦ ?_
    exact (hg_le_G n s).trans (hy ⟨n, rfl⟩)
  exact measurable_of_tendsto_metrizable hG_meas (tendsto_pi_nhds.2 htend)

private lemma ae_nonpos_of_forall_continuous_nonneg_integral_mul_le_zero
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {h : S → ℝ} (hm : Measurable h) (M : ℝ) (hM_pos : 0 < M) (hbd : ∀ s, |h s| ≤ M)
    (hint : ∀ η : C(S, ℝ), (∀ s, 0 ≤ η s) → ∫ s, η s * h s ∂μ₀ ≤ 0) :
    ∀ᵐ s ∂μ₀, h s ≤ 0 := by
  have hreg : μ₀.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₀
  let u : S → ℝ := fun s ↦ if 0 < h s then 1 else 0
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have hu_bd : ∀ s, 0 ≤ u s ∧ u s ≤ 1 := fun s ↦ by
    dsimp only [u]
    split_ifs <;> constructor <;> norm_num
  have hu_int : Integrable u μ₀ := by
    refine (integrable_const (1 : ℝ)).mono' hu_meas.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hu_bd s).1]
    exact (hu_bd s).2
  have huh_nonneg : ∀ s, 0 ≤ u s * h s := fun s ↦ by
    dsimp only [u]
    split_ifs with hs
    · exact (one_mul (h s)).symm ▸ hs.le
    · simp
  have huh_int : Integrable (fun s ↦ u s * h s) μ₀ := by
    refine (integrable_const M).mono' (hu_meas.mul hm).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_bd s).1]
    exact (mul_le_mul (hu_bd s).2 (hbd s) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hint_pos_zero : ∫ s, u s * h s ∂μ₀ = 0 := by
    by_contra hne
    have hpos : 0 < ∫ s, u s * h s ∂μ₀ := lt_of_le_of_ne (integral_nonneg huh_nonneg) (Ne.symm hne)
    set δ := ∫ s, u s * h s ∂μ₀
    obtain ⟨g, hg_sub, -⟩ := hu_int.exists_boundedContinuous_integral_sub_le (ε := δ / (2 * M))
      (by positivity)
    let η : C(S, ℝ) := ⟨fun s ↦ max 0 (min 1 (g s)),
      continuous_const.max (continuous_const.min g.continuous)⟩
    have hη_nonneg : ∀ s, 0 ≤ η s := fun s ↦ le_max_left _ _
    have hη_le_one : ∀ s, η s ≤ 1 := fun s ↦ max_le zero_le_one (min_le_left _ _)
    have hclamp : ∀ s, |η s - u s| ≤ |u s - g s| := fun s ↦ by
      have hu0 := (hu_bd s).1
      have hu1 := (hu_bd s).2
      rcases lt_or_ge (g s) 0 with hg0 | hg0
      · have hη0 : η s = 0 := max_eq_left ((min_le_right _ _).trans hg0.le)
        rw [hη0, zero_sub, abs_neg, abs_of_nonneg hu0, abs_of_nonneg (by linarith)]
        linarith
      · rcases le_or_gt (g s) 1 with hg1 | hg1
        · have hηg : η s = g s := (max_eq_right (le_min zero_le_one hg0)).trans (min_eq_right hg1)
          rw [hηg, abs_sub_comm]
        · have hη1 : η s = 1 :=
            (max_eq_right (le_min zero_le_one hg0)).trans (min_eq_left hg1.le)
          rw [hη1, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
          linarith
    have hηh_int : Integrable (fun s ↦ η s * h s) μ₀ := by
      refine (integrable_const M).mono'
        (η.continuous.measurable.mul hm).aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nonneg s)]
      exact (mul_le_mul (hη_le_one s) (hbd s) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    have hdiff : |∫ s, η s * h s ∂μ₀ - δ| ≤ δ / 2 := by
      have hsub_eq : ∫ s, η s * h s ∂μ₀ - δ = ∫ s, (η s - u s) * h s ∂μ₀ := by
        dsimp only [δ]
        rw [← integral_sub hηh_int huh_int]
        exact integral_congr_ae (.of_forall fun s ↦ by ring)
      rw [hsub_eq]
      have hnorm_int : Integrable (fun s ↦ ‖(η s - u s) * h s‖) μ₀ :=
        (hηh_int.sub huh_int).congr (.of_forall fun s ↦ by
          simp only [Pi.sub_apply]
          ring) |>.norm
      have hug_int : Integrable (fun s ↦ M * ‖u s - g s‖) μ₀ :=
        (hu_int.sub (g.integrable μ₀)).norm.const_mul M
      calc |∫ s, (η s - u s) * h s ∂μ₀|
        _ = ‖∫ s, (η s - u s) * h s ∂μ₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s, ‖(η s - u s) * h s‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ s, M * ‖u s - g s‖ ∂μ₀ := by
          refine integral_mono hnorm_int hug_int fun s ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
          exact mul_le_mul (hclamp s) (hbd s) (abs_nonneg _) (abs_nonneg _)
        _ = M * ∫ s, ‖u s - g s‖ ∂μ₀ := integral_const_mul M _
        _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hg_sub hM_pos.le
        _ = δ / 2 := by field_simp [hM_pos.ne']
    exact (hint η hη_nonneg).not_gt (by linarith [(abs_le.1 hdiff).1])
  have hae : (fun s ↦ u s * h s) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall huh_nonneg) huh_int).1 hint_pos_zero
  filter_upwards [hae] with s hs
  by_contra hpos
  push Not at hpos
  have hu1 : u s = 1 := ite_eq_left hpos
  dsimp only [Pi.zero_apply] at hs
  rw [hu1, one_mul] at hs
  linarith

private lemma mem_of_forall_dense_integral_le_iSup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {C : Set (ProbabilityMeasure S)} (hC_closed : IsClosed C)
    (hC_conv : ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ C → Q ∈ C → ProbabilityMeasure.convexComb hab P Q ∈ C)
    {Pseq : ℕ → ProbabilityMeasure S} (hPseq : ∀ n, Pseq n ∈ C)
    {Q : ProbabilityMeasure S} {φ : ℕ → C(S, ℝ)} (hφ_dense : DenseRange φ)
    (hφ_le : ∀ i : ℕ, ∫ r, φ i r ∂(Q : Measure S) ≤ ⨆ n : ℕ, ∫ r, φ i r ∂(Pseq n : Measure S)) :
    Q ∈ C := by
  by_contra hnot
  obtain ⟨f, u, hCu, huQ⟩ := exists_continuousMap_separating_of_isClosed_convex
    hC_closed hC_conv hnot
  have hsup_le : ∀ g : C(S, ℝ), ∀ n : ℕ,
      ∫ r, g r ∂(Pseq n : Measure S) ≤ ⨆ m : ℕ, ∫ r, g r ∂(Pseq m : Measure S) := by
    intro g n
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ ∫ r, g r ∂(Pseq m : Measure S)) :=
      ⟨‖g‖, Set.forall_mem_range.2 fun m ↦
        (le_abs_self _).trans (abs_integral_continuousMap_le_norm (Pseq m : Measure S) g)⟩
    exact le_ciSup hbdd n
  have hall : ∫ r, f r ∂(Q : Measure S) ≤ ⨆ n : ℕ, ∫ r, f r ∂(Pseq n : Measure S) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.1 (hφ_dense f) (δ / 2) (half_pos hδ)
    rw [dist_eq_norm] at hi
    have h1 : ∫ r, f r ∂(Q : Measure S) ≤ ∫ r, φ i r ∂(Q : Measure S) + δ / 2 := by
      have hle_pt : ∀ r, f r ≤ φ i r + δ / 2 := fun r ↦ by
        have := (abs_lt.1 ((ContinuousMap.norm_coe_le_norm (f - φ i) r).trans_lt hi)).2
        simp only [ContinuousMap.coe_sub, Pi.sub_apply] at this
        linarith
      calc ∫ r, f r ∂(Q : Measure S)
        _ ≤ ∫ r, (φ i r + δ / 2) ∂(Q : Measure S) :=
          integral_mono f.continuous.integrable_of_compactSpace
            ((φ i).continuous.integrable_of_compactSpace.add (integrable_const _)) hle_pt
        _ = ∫ r, φ i r ∂(Q : Measure S) + δ / 2 := by
          rw [integral_add (φ i).continuous.integrable_of_compactSpace (integrable_const _)]
          simp
    have h2 : (⨆ n : ℕ, ∫ r, φ i r ∂(Pseq n : Measure S)) ≤
        (⨆ n : ℕ, ∫ r, f r ∂(Pseq n : Measure S)) + δ / 2 := by
      refine ciSup_le fun n ↦ ?_
      have hle_pt : ∀ r, φ i r ≤ f r + δ / 2 := fun r ↦ by
        have := (abs_lt.1 ((ContinuousMap.norm_coe_le_norm (f - φ i) r).trans_lt hi)).1
        simp only [ContinuousMap.coe_sub, Pi.sub_apply] at this
        linarith
      have hstep : ∫ r, φ i r ∂(Pseq n : Measure S) ≤ ∫ r, f r ∂(Pseq n : Measure S) + δ / 2 := by
        calc ∫ r, φ i r ∂(Pseq n : Measure S)
          _ ≤ ∫ r, (f r + δ / 2) ∂(Pseq n : Measure S) :=
            integral_mono (φ i).continuous.integrable_of_compactSpace
              (f.continuous.integrable_of_compactSpace.add (integrable_const _)) hle_pt
          _ = ∫ r, f r ∂(Pseq n : Measure S) + δ / 2 := by
            rw [integral_add f.continuous.integrable_of_compactSpace (integrable_const _)]
            simp
      exact hstep.trans (add_le_add (hsup_le f n) le_rfl)
    linarith [hφ_le i]
  have hsup_le_u : (⨆ n : ℕ, ∫ r, f r ∂(Pseq n : Measure S)) ≤ u :=
    ciSup_le fun n ↦ (hCu _ (hPseq n)).le
  exact (hall.trans hsup_le_u).not_gt huQ

end PrivateHelpers

/-! ### Weak* closedness and compactness of $\Omega_K$ (`lem:close`) -/

section ClosednessCompactness

/-- **Weak* closedness of $\Omega_K$**: on a compact Polish Borel space $S$ with a probability
measure $\mu_0$, if $K(s) \subseteq P(S)$ is weakly* closed and closed under
`ProbabilityMeasure.convexComb` for $\mu_0$-almost every $s$, then
`OptimalTransport.kernelCompProdSet K μ₀` is weakly* closed in `ProbabilityMeasure (S × S)`. -/
theorem isClosed_kernelCompProdSet {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s) :
    IsClosed (kernelCompProdSet K μ₀) := by
  have : Nonempty S := μ₀.nonempty_of_neZero
  rw [← isSeqClosed_iff_isClosed]
  intro Pseq P hPseq_mem htend
  choose πseq hπseq_fam hPseq_eq using fun n ↦ (mem_kernelCompProdSet_iff).1 (hPseq_mem n)
  have hmk_seq : ∀ n, IsMarkovKernel (πseq n) := fun n ↦ (hπseq_fam n).isMarkovKernel
  have hfst_tend : Tendsto (fun n ↦ (Pseq n).map Prod.fst) atTop (𝓝 (P.map Prod.fst)) :=
    ((ProbabilityMeasure.continuous_map continuous_fst).tendsto P).comp htend
  have hfst_const : ∀ n, (Pseq n).map Prod.fst = μ₀.toProbabilityMeasure := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure, hPseq_eq n]
    exact Measure.fst_compProd μ₀ (πseq n)
  have hfst_eq : P.map Prod.fst = μ₀.toProbabilityMeasure := by
    have hfst_tend' : Tendsto (fun _ : ℕ ↦ μ₀.toProbabilityMeasure) atTop (𝓝 (P.map Prod.fst)) := by
      simpa only [hfst_const] using hfst_tend
    exact tendsto_nhds_unique hfst_tend' tendsto_const_nhds
  have hP_fst : (P : Measure (S × S)).fst = μ₀ := by
    have := congrArg (fun Q : ProbabilityMeasure S ↦ (Q : Measure S)) hfst_eq
    simpa only [Measure.fst, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure] using this
  let π : Kernel S S := (P : Measure (S × S)).condKernel
  have hP_disint : (P : Measure (S × S)) = μ₀ ⊗ₘ π := by
    rw [← hP_fst]
    exact ((P : Measure (S × S)).disintegrate π).symm
  let σseq : C(S, ℝ) → S → ℝ := fun f s ↦ ⨆ n : ℕ, ∫ r, f r ∂(πseq n s)
  have hσ_le : ∀ f : C(S, ℝ), ∀ n s, ∫ r, f r ∂(πseq n s) ≤ σseq f s := by
    intro f n s
    have hbdd : BddAbove (Set.range fun m : ℕ ↦ ∫ r, f r ∂(πseq m s)) :=
      ⟨‖f‖, Set.forall_mem_range.2 fun m ↦
        (le_abs_self _).trans (abs_integral_continuousMap_le_norm (πseq m s) f)⟩
    exact le_ciSup hbdd n
  have hσ_abs : ∀ f : C(S, ℝ), ∀ s, |σseq f s| ≤ ‖f‖ := fun f s ↦
    abs_le.2 ⟨(abs_le.1 (abs_integral_continuousMap_le_norm (πseq 0 s) f)).1.trans (hσ_le f 0 s),
      ciSup_le fun n ↦ (le_abs_self _).trans (abs_integral_continuousMap_le_norm (πseq n s) f)⟩
  have hσ_meas : ∀ f : C(S, ℝ), Measurable (σseq f) := fun f ↦
    measurable_iSup_nat_bounded (fun n s ↦ ∫ r, f r ∂(πseq n s))
      (fun n ↦ kernel_integral_continuousMap_measurable (πseq n) f) ‖f‖
      fun n s ↦ (le_abs_self _).trans (abs_integral_continuousMap_le_norm (πseq n s) f)
  have hint_sub : ∀ (η f : C(S, ℝ)), (∀ s, 0 ≤ η s) →
      ∫ s, η s * (∫ r, f r ∂(π s) - σseq f s) ∂μ₀ ≤ 0 := by
    intro η f hη
    let F : C(S × S, ℝ) :=
      ⟨fun p ↦ η p.1 * f p.2,
        (η.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)⟩
    let Fb : (S × S) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact F
    have hF_tend : Tendsto (fun n ↦ ∫ p, Fb p ∂(Pseq n : Measure (S × S))) atTop
        (𝓝 (∫ p, Fb p ∂(P : Measure (S × S)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 htend) Fb
    have hF_eq : ∀ (κ : Kernel S S) [IsMarkovKernel κ],
        ∫ p, Fb p ∂(μ₀ ⊗ₘ κ) = ∫ s, η s * ∫ r, f r ∂(κ s) ∂μ₀ := by
      intro κ _
      have hFb_eq : (fun p : S × S ↦ Fb p) = fun p ↦ η p.1 * f p.2 := rfl
      simp_rw [hFb_eq]
      rw [Measure.integral_compProd (f := fun p : S × S ↦ η p.1 * f p.2)
        F.continuous.integrable_of_compactSpace]
      exact integral_congr_ae (.of_forall fun s ↦ integral_const_mul (η s) _)
    have hσ_int : Integrable (fun s ↦ η s * σseq f s) μ₀ := by
      refine (integrable_const (‖η‖ * ‖f‖)).mono'
        (η.continuous.measurable.mul (hσ_meas f)).aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (η.norm_coe_le_norm s) (hσ_abs f s) (abs_nonneg _) (norm_nonneg _)
    have hπ_int : Integrable (fun s ↦ η s * ∫ r, f r ∂(π s)) μ₀ := by
      refine (integrable_const (‖η‖ * ‖f‖)).mono'
        (η.continuous.measurable.mul
          (kernel_integral_continuousMap_measurable π f)).aestronglyMeasurable
        (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (η.norm_coe_le_norm s) (abs_integral_continuousMap_le_norm (π s) f)
        (abs_nonneg _) (norm_nonneg _)
    have hseq_le : ∀ n, ∫ p, Fb p ∂(Pseq n : Measure (S × S)) ≤ ∫ s, η s * σseq f s ∂μ₀ := by
      intro n
      rw [hPseq_eq n, hF_eq (πseq n)]
      have hκ_int : Integrable (fun s ↦ η s * ∫ r, f r ∂(πseq n s)) μ₀ := by
        refine (integrable_const (‖η‖ * ‖f‖)).mono'
          (η.continuous.measurable.mul
            (kernel_integral_continuousMap_measurable (πseq n) f)).aestronglyMeasurable
          (.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (η.norm_coe_le_norm s)
          (abs_integral_continuousMap_le_norm (πseq n s) f) (abs_nonneg _) (norm_nonneg _)
      exact integral_mono hκ_int hσ_int fun s ↦ mul_le_mul_of_nonneg_left (hσ_le f n s) (hη s)
    have hlim_le : ∫ s, η s * ∫ r, f r ∂(π s) ∂μ₀ ≤ ∫ s, η s * σseq f s ∂μ₀ := by
      rw [← hF_eq π, ← hP_disint]
      exact le_of_tendsto hF_tend (.of_forall hseq_le)
    have hsub : (fun s ↦ η s * (∫ r, f r ∂(π s) - σseq f s)) =
        fun s ↦ η s * ∫ r, f r ∂(π s) - η s * σseq f s := by
      ext s
      ring
    rw [hsub, integral_sub hπ_int hσ_int]
    linarith
  have hae_le : ∀ f : C(S, ℝ), ∀ᵐ s ∂μ₀, ∫ r, f r ∂(π s) ≤ σseq f s := by
    intro f
    have hdiff_meas : Measurable (fun s ↦ ∫ r, f r ∂(π s) - σseq f s) :=
      (kernel_integral_continuousMap_measurable π f).sub (hσ_meas f)
    have hdiff_bd : ∀ s, |∫ r, f r ∂(π s) - σseq f s| ≤ 2 * ‖f‖ + 1 := fun s ↦
      (abs_sub _ _).trans (by
        linarith [abs_integral_continuousMap_le_norm (π s) f, hσ_abs f s])
    have hae := ae_nonpos_of_forall_continuous_nonneg_integral_mul_le_zero
      hdiff_meas (2 * ‖f‖ + 1) (by positivity) hdiff_bd (fun η hη ↦ hint_sub η f hη)
    filter_upwards [hae] with s hs
    linarith
  obtain ⟨φ, hφ_dense⟩ := TopologicalSpace.exists_dense_seq C(S, ℝ)
  have hae_φ : ∀ᵐ s ∂μ₀, ∀ i : ℕ, ∫ r, φ i r ∂(π s) ≤ σseq (φ i) s :=
    ae_all_iff.2 fun i ↦ hae_le (φ i)
  have hae_seq : ∀ᵐ s ∂μ₀, ∀ n : ℕ,
      (⟨πseq n s, (hmk_seq n).isProbabilityMeasure s⟩ : ProbabilityMeasure S) ∈ K s :=
    ae_all_iff.2 fun n ↦ (hπseq_fam n).ae_mem
  have hK_ae : ∀ᵐ s ∂μ₀, (⟨π s, inferInstance⟩ : ProbabilityMeasure S) ∈ K s := by
    filter_upwards [hK_closed, hK_convex, hae_φ, hae_seq] with s hs_closed hs_conv hs_φ hs_seq
    exact mem_of_forall_dense_integral_le_iSup hs_closed hs_conv hs_seq hφ_dense hs_φ
  exact (mem_kernelCompProdSet_iff).2 ⟨π, ⟨inferInstance, hK_ae⟩, hP_disint⟩

/-- **Weak* compactness of $\Omega_K$**: under the hypotheses of
`OptimalTransport.isClosed_kernelCompProdSet`, `OptimalTransport.kernelCompProdSet K μ₀` is
weakly* compact in `ProbabilityMeasure (S × S)`. -/
theorem isCompact_kernelCompProdSet {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s) :
    IsCompact (kernelCompProdSet K μ₀) :=
  (isClosed_kernelCompProdSet hK_closed hK_convex).isCompact

end ClosednessCompactness

/-! ### Private strong-duality Fenchel conjugate and attainment helpers -/

section StrongDualityHelpers

private lemma fenchelConjugate_erealIndicator_strongDualityDomainB_neg
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    (loss : S → ℝ) (ψ : StrongDual ℝ C(S × S, ℝ)) :
    TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip
        (TauCeti.erealIndicator (strongDualityDomainB K μ₀ loss)) (-ψ) =
      -(⨅ g ∈ strongDualityDomainB K μ₀ loss, (ψ g : EReal)) := by
  let g_ind : C(S × S, ℝ) → EReal := TauCeti.erealIndicator (strongDualityDomainB K μ₀ loss)
  have heq : TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip g_ind (-ψ) =
      ⨆ g ∈ strongDualityDomainB K μ₀ loss, -(ψ g : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm (iSup_le fun g ↦ ?_) (iSup₂_le fun g hg ↦ ?_)
    · by_cases hg : g ∈ strongDualityDomainB K μ₀ loss
      · simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply, g_ind,
          TauCeti.erealIndicator_of_mem hg, sub_zero, EReal.coe_neg]
        exact le_iSup₂ (f := fun g _ ↦ -(ψ g : EReal)) g hg
      · simp only [g_ind, TauCeti.erealIndicator_of_notMem hg, EReal.sub_top]
        exact bot_le
    · refine le_iSup_of_le g ?_
      simp [LinearMap.flip_apply, topDualPairing_apply, g_ind, TauCeti.erealIndicator_of_mem hg]
  have hneg : -(⨆ g ∈ strongDualityDomainB K μ₀ loss, -(ψ g : EReal)) =
      ⨅ g ∈ strongDualityDomainB K μ₀ loss, (ψ g : EReal) := by
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun g hg ↦ EReal.neg_le_neg_iff.1 ?_
      rw [neg_neg]
      exact le_iSup₂ (f := fun g _ ↦ -(ψ g : EReal)) g hg
    · refine EReal.neg_le_neg_iff.1 ?_
      rw [neg_neg]
      exact iSup₂_le fun g hg ↦ EReal.neg_le_neg_iff.2
        (iInf₂_le (f := fun g _ ↦ (ψ g : EReal)) g hg)
  rw [heq, ← hneg, neg_neg]

private lemma dualObj_zero_eq_sSup_kernelCompProdSet {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (K : S → Set (ProbabilityMeasure S)) (ε : ℝ) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (g : C(S × S, ℝ)) :
    structuredWdroDualObj K ε μ₀ 0 g =
      sSup ((fun P : ProbabilityMeasure (S × S) ↦ ∫ p, g p ∂(P : Measure (S × S))) ''
        kernelCompProdSet K μ₀) := by
  rw [structuredWdroDualObj_def, zero_mul, zero_add]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_kernelCompProdSet_iff]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    have hmk : IsMarkovKernel π := hπ.isMarkovKernel
    refine ⟨⟨μ₀ ⊗ₘ π, inferInstance⟩, ⟨π, hπ, rfl⟩, ?_⟩
    change ∫ p, g p ∂(μ₀ ⊗ₘ π) = ∫ s, ∫ r, g (s, r) ∂(π s) ∂μ₀
    exact Measure.integral_compProd (f := fun p : S × S ↦ g p)
      g.continuous.integrable_of_compactSpace
  · rintro ⟨P, ⟨π, hπ, hP_eq⟩, rfl⟩
    have hmk : IsMarkovKernel π := hπ.isMarkovKernel
    refine ⟨π, hπ, ?_⟩
    have hcomp := Measure.integral_compProd (μ := μ₀) (κ := π) (f := fun p : S × S ↦ g p)
      g.continuous.integrable_of_compactSpace
    rw [hP_eq, hcomp]

private lemma isProbabilityMeasure_and_mem_kernelCompProdSet_of_bound {S : Type*}
    [TopologicalSpace S] [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} (ε : ℝ) {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    {P₀ : ProbabilityMeasure (S × S)} (hP₀_mem : P₀ ∈ kernelCompProdSet K μ₀)
    {μ : Measure (S × S)} [IsFiniteMeasure μ] {C₀ : ℝ}
    (hC₀_bound : ∀ g : C(S × S, ℝ), ∫ p, g p ∂μ - structuredWdroDualObj K ε μ₀ 0 g ≤ C₀) :
    ∃ hμ : IsProbabilityMeasure μ,
      (⟨μ, hμ⟩ : ProbabilityMeasure (S × S)) ∈ kernelCompProdSet K μ₀ := by
  have hμ_mass : μ.real Set.univ = 1 := by
    by_contra hne
    have hne0 : μ.real Set.univ - 1 ≠ 0 := sub_ne_zero.2 hne
    let t : ℝ := (|C₀| + 1) / (μ.real Set.univ - 1)
    let g : C(S × S, ℝ) := ContinuousMap.const (S × S) t
    have hJ : structuredWdroDualObj K ε μ₀ 0 g = t := by
      rw [dualObj_zero_eq_sSup_kernelCompProdSet]
      have himg : (fun P : ProbabilityMeasure (S × S) ↦ ∫ p, g p ∂(P : Measure (S × S))) ''
          kernelCompProdSet K μ₀ = {t} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff, g, ContinuousMap.const_apply,
          integral_const, probReal_univ, one_smul]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨P₀, hP₀_mem, h.symm⟩⟩
      rw [himg, csSup_singleton]
    have hbd := hC₀_bound g
    have hμg : ∫ p, g p ∂μ = t * μ.real Set.univ := by
      simp [g, smul_eq_mul, mul_comm]
    rw [hJ, hμg] at hbd
    have hcalc : t * μ.real Set.univ - t = |C₀| + 1 := by
      dsimp only [t]
      calc ((|C₀| + 1) / (μ.real Set.univ - 1)) * μ.real Set.univ -
            (|C₀| + 1) / (μ.real Set.univ - 1)
        _ = (|C₀| + 1) * ((μ.real Set.univ - 1) / (μ.real Set.univ - 1)) := by ring
        _ = |C₀| + 1 := by rw [div_self hne0, mul_one]
    linarith [le_abs_self C₀]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    have h1 := congrArg ENNReal.ofReal hμ_mass
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
      ENNReal.ofReal_one] at h1⟩
  refine ⟨hμ_prob, ?_⟩
  let P_μ : ProbabilityMeasure (S × S) := ⟨μ, hμ_prob⟩
  by_contra hnot
  obtain ⟨f₀, u, hKu, huμ⟩ := exists_continuousMap_separating_of_isClosed_convex
    (isClosed_kernelCompProdSet hK_closed hK_convex)
    (fun a b ↦ convexComb_mem_kernelCompProdSet hK_convex (a := a) (b := b)) hnot
  set δ := ∫ p, f₀ p ∂μ - u
  have hδ_pos : 0 < δ := sub_pos.2 huμ
  let t : ℝ := (|C₀| + 1) / δ
  have ht_pos : 0 < t := by positivity
  let g : C(S × S, ℝ) := t • f₀
  have hJ_le : structuredWdroDualObj K ε μ₀ 0 g ≤ t * u := by
    rw [dualObj_zero_eq_sSup_kernelCompProdSet]
    refine csSup_le (Set.Nonempty.image _ ⟨P₀, hP₀_mem⟩) ?_
    rintro - ⟨P, hP, rfl⟩
    dsimp only
    have hlin : ∫ p, g p ∂(P : Measure (S × S)) = t * ∫ p, f₀ p ∂(P : Measure (S × S)) := by
      simpa [g] using integral_smul t (fun p ↦ f₀ p) (μ := (P : Measure (S × S)))
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (hKu P hP).le ht_pos.le
  have hμg : ∫ p, g p ∂μ = t * ∫ p, f₀ p ∂μ := by
    simpa [g] using integral_smul t (fun p ↦ f₀ p) (μ := μ)
  have hbd := hC₀_bound g
  have hcalc : t * ∫ p, f₀ p ∂μ - t * u = |C₀| + 1 := by
    dsimp only [t, δ]
    rw [← mul_sub, div_mul_cancel₀ _ hδ_pos.ne']
  linarith [le_abs_self C₀]

private lemma cost_le_of_conjugate_bound {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {π₀ : Kernel S S} (hK₀ : IsKernelInFamily K μ₀ π₀)
    {μ : Measure (S × S)} {π_opt : Kernel S S} (hmk_opt : IsMarkovKernel π_opt)
    (hμ_eq : μ = μ₀ ⊗ₘ π_opt) {C₀ : ℝ}
    (hC₀_bound : ∀ (g : C(S × S, ℝ)) (lam : ℝ) (h : C(S × S, ℝ)),
      (lam, h) ∈ dualDecompSet K c μ₀ g →
      ∫ p, g p ∂μ - structuredWdroDualObj K ε μ₀ lam h ≤ C₀) :
    ∫ s, ∫ r, c (s, r) ∂(π_opt s) ∂μ₀ ≤ ε := by
  have hcomp_c : ∫ s, ∫ r, c (s, r) ∂(π_opt s) ∂μ₀ = ∫ p, c p ∂μ := by
    rw [hμ_eq]
    exact (Measure.integral_compProd hc.integrable_of_compactSpace).symm
  rw [hcomp_c]
  by_contra hgt
  push Not at hgt
  have hδ_pos : 0 < ∫ p, c p ∂μ - ε := sub_pos.2 hgt
  let t : ℝ := (|C₀| + 1) / (∫ p, c p ∂μ - ε)
  have ht_pos : 0 < t := by positivity
  let cMap : C(S × S, ℝ) := ⟨c, hc⟩
  let g : C(S × S, ℝ) := t • cMap
  have hmem_D : (t, (0 : C(S × S, ℝ))) ∈ dualDecompSet K c μ₀ g := by
    refine (mem_dualDecompSet_iff).2 ⟨ht_pos.le, fun π _ ↦ ?_⟩
    simp [g, cMap]
  have hJ_eq : structuredWdroDualObj K ε μ₀ t 0 = t * ε := by
    rw [structuredWdroDualObj_def]
    have himg : (fun π : Kernel S S ↦ ∫ s, ∫ r, (0 : C(S × S, ℝ)) (s, r) ∂(π s) ∂μ₀) ''
        {π | IsKernelInFamily K μ₀ π} = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, ContinuousMap.zero_apply, integral_zero,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨π₀, hK₀, h.symm⟩⟩
    rw [himg, csSup_singleton, add_zero]
  have hμg : ∫ p, g p ∂μ = t * ∫ p, c p ∂μ := by
    simpa [g, cMap] using integral_smul t (fun p ↦ c p) (μ := μ)
  have hbd := hC₀_bound g t 0 hmem_D
  rw [hJ_eq, hμg] at hbd
  have hcalc : t * ∫ p, c p ∂μ - t * ε = |C₀| + 1 := by
    dsimp only [t]
    rw [← mul_sub, div_mul_cancel₀ _ hδ_pos.ne']
  linarith [le_abs_self C₀]

end StrongDualityHelpers

/-! ### General strong duality (`thm:w-padro-strong-duality`) and primal attainment -/

section StrongDuality

private lemma exists_optimal_kernel_strongDuality {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    ∃ π ∈ structuredWdroBall K c ε μ₀,
      structuredWdroDualReal K c ε μ₀ loss ≤ expectedKernelLoss π μ₀ loss := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hΩ
  have hK₀ : IsKernelInFamily K μ₀ π₀ := (mem_structuredWdroBall_iff.1 hπ₀).1
  have hmk₀ : IsMarkovKernel π₀ := hK₀.isMarkovKernel
  let P₀ : ProbabilityMeasure (S × S) := ⟨μ₀ ⊗ₘ π₀, inferInstance⟩
  have hP₀_mem : P₀ ∈ kernelCompProdSet K μ₀ :=
    (mem_kernelCompProdSet_iff).2 ⟨π₀, hK₀, rfl⟩
  let f : C(S × S, ℝ) → EReal := fun g ↦ (dualValueTheta K c ε μ₀ g : EReal)
  let g_ind : C(S × S, ℝ) → EReal := TauCeti.erealIndicator (strongDualityDomainB K μ₀ loss)
  have hf_conv : Convex ℝ {p : C(S × S, ℝ) × ℝ | f p.1 ≤ p.2} :=
    convex_epigraph_dualValueTheta hc ⟨π₀, hπ₀⟩
  have hg_conv : Convex ℝ {q : C(S × S, ℝ) × ℝ | g_ind q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_strongDualityDomainB K μ₀ loss)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ w, g_ind w ≠ ⊥ := TauCeti.erealIndicator_ne_bot _
  have hqual : ∃ g₀ : C(S × S, ℝ), f g₀ ≠ ⊤ ∧ g_ind g₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 g₀, g_ind w ≤ M := by
    obtain ⟨g₀, hg₀⟩ := exists_mem_interior_strongDualityDomainB K μ₀ hloss
    refine ⟨g₀, EReal.coe_ne_top _, ?_, 0, ?_⟩
    · simp [g_ind, interior_subset hg₀]
    · filter_upwards [mem_interior_iff_mem_nhds.1 hg₀] with w hw
      simp [g_ind, hw]
  have hJ_le_inf : (structuredWdroDualReal K c ε μ₀ loss : EReal) ≤
      ⨅ g : C(S × S, ℝ), (f g + g_ind g) := by
    refine le_iInf fun g ↦ ?_
    by_cases hg : g ∈ strongDualityDomainB K μ₀ loss
    · simp only [g_ind, TauCeti.erealIndicator_of_mem hg, add_zero, f, EReal.coe_le_coe_iff]
      exact structuredWdroDualReal_le_dualValueTheta hc hloss ⟨π₀, hπ₀⟩ hg
    · simp only [g_ind, TauCeti.erealIndicator_of_notMem hg,
        EReal.add_top_of_ne_bot (hf_bot g)]
      exact le_top
  have hμ_bot : (⨅ g : C(S × S, ℝ), (f g + g_ind g)) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hJ_le_inf
    exact (EReal.bot_lt_coe (structuredWdroDualReal K c ε μ₀ loss)).not_ge hJ_le_inf
  obtain ⟨_, ⟨ψ, hψ_f, hψ_g, hgap⟩, -⟩ :=
    TauCeti.fenchel_rockafellar_duality_id hf_conv hg_conv hf_bot hg_bot hqual hμ_bot
  have hconj_g := fenchelConjugate_erealIndicator_strongDualityDomainB_neg K μ₀ loss ψ
  have hψ_nonneg : ∀ h : C(S × S, ℝ), 0 ≤ h → 0 ≤ ψ h := by
    intro h hh
    by_contra hlt
    push Not at hlt
    have hbot := iInf_coe_strongDual_apply_strongDualityDomainB_eq_bot K μ₀ hloss ⟨h, hh, hlt⟩
    rw [hconj_g, hbot, EReal.neg_bot] at hψ_g
    exact hψ_g rfl
  obtain ⟨μ, hμ_reg, hμ_int⟩ :=
    LinearMap.exists_regular_integral_eq (ψ : C(S × S, ℝ) →ₗ[ℝ] ℝ) hψ_nonneg
  have hμ_fin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  set C₀ := (TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f ψ).toReal
  have hC₀_bound : ∀ (g : C(S × S, ℝ)) (lam : ℝ) (h : C(S × S, ℝ)),
      (lam, h) ∈ dualDecompSet K c μ₀ g →
      ∫ p, g p ∂μ - structuredWdroDualObj K ε μ₀ lam h ≤ C₀ := by
    intro g lam h hp
    have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f g ψ
    have hpsi : (topDualPairing ℝ C(S × S, ℝ)).flip g ψ = ∫ p, g p ∂μ := by
      simp [LinearMap.flip_apply, topDualPairing_apply, hμ_int]
    rw [hpsi] at hsub
    dsimp only [f] at hsub
    rw [← EReal.coe_sub] at hsub
    have hle_real : ∫ p, g p ∂μ - dualValueTheta K c ε μ₀ g ≤ C₀ := by
      have h1 := EReal.toReal_le_toReal hsub (EReal.coe_ne_bot _) hψ_f
      simpa only [EReal.toReal_coe] using h1
    linarith [dualValueTheta_le ⟨π₀, hπ₀⟩ hp]
  obtain ⟨hμ_prob, hP_μ_mem⟩ :=
    isProbabilityMeasure_and_mem_kernelCompProdSet_of_bound ε hK_closed hK_convex hP₀_mem
      fun g ↦ hC₀_bound g 0 g (zero_mem_dualDecompSet K c μ₀ g)
  obtain ⟨π_opt, hπ_opt_fam, hμ_eq⟩ := (mem_kernelCompProdSet_iff).1 hP_μ_mem
  have hmk_opt : IsMarkovKernel π_opt := hπ_opt_fam.isMarkovKernel
  have hcost_le : ∫ s, ∫ r, c (s, r) ∂(π_opt s) ∂μ₀ ≤ ε :=
    cost_le_of_conjugate_bound hc ε hK₀ hmk_opt hμ_eq hC₀_bound
  have hπ_opt_ball : π_opt ∈ structuredWdroBall K c ε μ₀ :=
    (mem_structuredWdroBall_iff_of_continuous hc).2 ⟨hπ_opt_fam, hcost_le⟩
  refine ⟨π_opt, hπ_opt_ball, ?_⟩
  have hθ0_le : dualValueTheta K c ε μ₀ 0 ≤ 0 := by
    have hJ0 : structuredWdroDualObj K ε μ₀ 0 0 = 0 := by
      rw [structuredWdroDualObj_def, zero_mul, zero_add]
      have himg : (fun π : Kernel S S ↦ ∫ s, ∫ r, (0 : C(S × S, ℝ)) (s, r) ∂(π s) ∂μ₀) ''
          {π | IsKernelInFamily K μ₀ π} = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, ContinuousMap.zero_apply, integral_zero,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨π₀, hK₀, h.symm⟩⟩
      rw [himg, csSup_singleton]
    exact hJ0 ▸ dualValueTheta_le ⟨π₀, hπ₀⟩ (zero_mem_dualDecompSet K c μ₀ 0)
  have hconj_f_nonneg : 0 ≤ TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f ψ := by
    have h0 := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f 0 ψ
    have h0' : (0 : EReal) ≤ ((0 : ℝ) : EReal) - (dualValueTheta K c ε μ₀ 0 : EReal) := by
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith
    have h0'' : ((0 : ℝ) : EReal) - (dualValueTheta K c ε μ₀ 0 : EReal) ≤
        TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f ψ := by
      simpa [LinearMap.flip_apply, topDualPairing_apply, f] using h0
    exact h0'.trans h0''
  let g_loss : C(S × S, ℝ) := ⟨fun p ↦ loss p.2, hloss.comp continuous_snd⟩
  have hg_loss_B : g_loss ∈ strongDualityDomainB K μ₀ loss :=
    (mem_strongDualityDomainB_iff).2 fun _ _ ↦ le_rfl
  have hinf_le_loss :
      (⨅ g ∈ strongDualityDomainB K μ₀ loss, (ψ g : EReal)) ≤
        (expectedKernelLoss π_opt μ₀ loss : EReal) := by
    have hle := iInf₂_le (f := fun g _ ↦ (ψ g : EReal)) g_loss hg_loss_B
    have hloss_eq : ψ g_loss = expectedKernelLoss π_opt μ₀ loss := by
      change (ψ : C(S × S, ℝ) →ₗ[ℝ] ℝ) g_loss = _
      rw [← hμ_int g_loss]
      have hμ_eq' : μ = μ₀ ⊗ₘ π_opt := hμ_eq
      change ∫ p, loss p.2 ∂μ = expectedKernelLoss π_opt μ₀ loss
      have hcomp_loss := Measure.integral_compProd (μ := μ₀) (κ := π_opt)
        (f := fun p : S × S ↦ loss p.2) (hloss.comp continuous_snd).integrable_of_compactSpace
      rw [hμ_eq', hcomp_loss, expectedKernelLoss_def]
    rwa [hloss_eq] at hle
  have hneg_f : -TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f ψ ≤ 0 := by
    refine EReal.neg_le_neg_iff.1 ?_
    rw [neg_neg, neg_zero]
    exact hconj_f_nonneg
  have hdual_le_loss :
      (structuredWdroDualReal K c ε μ₀ loss : EReal) ≤
        (expectedKernelLoss π_opt μ₀ loss : EReal) := by
    calc (structuredWdroDualReal K c ε μ₀ loss : EReal)
      _ ≤ ⨅ g : C(S × S, ℝ), (f g + g_ind g) := hJ_le_inf
      _ = -TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f ψ -
            TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip g_ind (-ψ) := hgap
      _ = -TauCeti.fenchelConjugate (topDualPairing ℝ C(S × S, ℝ)).flip f ψ +
            ⨅ g ∈ strongDualityDomainB K μ₀ loss, (ψ g : EReal) := by
        rw [hconj_g, sub_eq_add_neg, neg_neg]
      _ ≤ 0 + (expectedKernelLoss π_opt μ₀ loss : EReal) := add_le_add hneg_f hinf_le_loss
      _ = (expectedKernelLoss π_opt μ₀ loss : EReal) := zero_add _
  exact EReal.coe_le_coe_iff.1 hdual_le_loss

/-- **Primal attainment** for structured W-DRO on a compact Polish Borel space: when $c$ and
$\ell$ are continuous, $K(s)$ is $\mu_0$-a.e. weakly* closed and convex, and
`OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty, there exists an admissible kernel
$\pi \in \Omega_{K,c,\varepsilon}$ attaining the primal supremum
`OptimalTransport.structuredWdroPrimalReal`. -/
theorem exists_mem_structuredWdroBall_expectedKernelLoss_eq {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    ∃ π ∈ structuredWdroBall K c ε μ₀,
      expectedKernelLoss π μ₀ loss = structuredWdroPrimalReal K c ε μ₀ loss := by
  obtain ⟨π, hπ, hle⟩ :=
    exists_optimal_kernel_strongDuality hc ε hloss hK_closed hK_convex hΩ
  have hprimal_le := structuredWdroPrimalReal_le_structuredWdroDualReal hc hloss hΩ
  have hle_primal := le_structuredWdroPrimalReal
    (bddAbove_expectedKernelLoss_of_continuous K c ε μ₀ hloss) hπ
  exact ⟨π, hπ, le_antisymm hle_primal (hprimal_le.trans hle)⟩

/-- **General strong duality in $\mathbb{R}$** for structured W-DRO on a compact Polish Borel
space: when $c$ and $\ell$ are continuous, $K(s)$ is $\mu_0$-a.e. weakly* closed and convex, and
`OptimalTransport.structuredWdroBall K c ε μ₀` is nonempty,
`OptimalTransport.structuredWdroPrimalReal` equals `OptimalTransport.structuredWdroDualReal`. -/
theorem structuredWdroPrimalReal_eq_structuredWdroDualReal {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    structuredWdroPrimalReal K c ε μ₀ loss = structuredWdroDualReal K c ε μ₀ loss := by
  obtain ⟨π, hπ, hle⟩ :=
    exists_optimal_kernel_strongDuality hc ε hloss hK_closed hK_convex hΩ
  refine le_antisymm (structuredWdroPrimalReal_le_structuredWdroDualReal hc hloss hΩ) ?_
  exact hle.trans (le_structuredWdroPrimalReal
    (bddAbove_expectedKernelLoss_of_continuous K c ε μ₀ hloss) hπ)

/-- **General strong duality in $\overline{\mathbb{R}}$** for structured W-DRO on a compact Polish
Borel space. -/
theorem structuredWdroPrimal_eq_structuredWdroDual {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} (hc : Continuous c) (ε : ℝ)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss)
    (hK_closed : ∀ᵐ s ∂μ₀, IsClosed (K s))
    (hK_convex : ∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s)
    (hΩ : (structuredWdroBall K c ε μ₀).Nonempty) :
    structuredWdroPrimal K c ε μ₀ loss = structuredWdroDual K c ε μ₀ loss := by
  rw [structuredWdroPrimal_eq_coe_structuredWdroPrimalReal hΩ
      (bddAbove_expectedKernelLoss_of_continuous K c ε μ₀ hloss),
    structuredWdroDual_eq_coe_structuredWdroDualReal hloss hΩ,
    structuredWdroPrimalReal_eq_structuredWdroDualReal hc ε hloss hK_closed hK_convex hΩ]

end StrongDuality

/-! ### Intended-domain joint non-vacuity check -/

section NonVacuity

/-- **Intended-domain joint non-vacuity witness** on the compact nontrivial Polish space $[0, 1]$:
exhibits a non-Dirac probability measure $\mu_0$, a nontrivial $s$-dependent weakly* closed convex
family $K(s)$, a continuous nonnegative definite cost $c$, a continuous nonconstant loss $\ell$, and
$\varepsilon > 0$ jointly satisfying every hypothesis of
`OptimalTransport.structuredWdroPrimalReal_eq_structuredWdroDualReal` and strong duality. -/
theorem nondegenerate_strongDuality_witness :
    ∃ (K : Set.Icc (0 : ℝ) 1 → Set (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)))
      (c : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ)
      (ε : ℝ)
      (μ₀ : Measure (Set.Icc (0 : ℝ) 1))
      (loss : Set.Icc (0 : ℝ) 1 → ℝ),
      IsProbabilityMeasure μ₀ ∧
      (∀ x : Set.Icc (0 : ℝ) 1, μ₀ ≠ Measure.dirac x) ∧
      (∀ s, ∃ P Q : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), P ∈ K s ∧ Q ∈ K s ∧ P ≠ Q) ∧
      (∀ s, ∃ R : ProbabilityMeasure (Set.Icc (0 : ℝ) 1), R ∉ K s) ∧
      0 < ε ∧
      Continuous c ∧
      (∀ p, 0 ≤ c p) ∧
      (∀ s r, c (s, r) = 0 ↔ s = r) ∧
      Continuous loss ∧
      (∀ᵐ s ∂μ₀, IsClosed (K s)) ∧
      (∀ᵐ s ∂μ₀, ∀ (a b : ℝ≥0∞) (hab : a + b = 1)
        (P Q : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
        P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s) ∧
      (structuredWdroBall K c ε μ₀).Nonempty ∧
      structuredWdroPrimalReal K c ε μ₀ loss = structuredWdroDualReal K c ε μ₀ loss := by
  let S := Set.Icc (0 : ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have : PolishSpace S := isClosed_Icc.polishSpace
  let s₀ : S := ⟨0, by norm_num, by norm_num⟩
  let s₁ : S := ⟨1, by norm_num, by norm_num⟩
  let μ₀ : Measure S := (2⁻¹ : ℝ≥0∞) • Measure.dirac s₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac s₁
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hμ₀_nonDirac : ∀ x : S, μ₀ ≠ Measure.dirac x := by
    intro x hx
    have hs01 : s₀ ≠ s₁ := fun h ↦ by
      have := congrArg Subtype.val h
      norm_num [s₀, s₁] at this
    have hval := congrArg (fun ν : Measure S ↦ ν {s₀}) hx
    have hlhs : μ₀ {s₀} = 2⁻¹ := by simp [μ₀, hs01.symm]
    rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton s₀)] at hval
    by_cases hxs : x = s₀
    · rw [hxs, Set.indicator_of_mem (Set.mem_singleton s₀), Pi.one_apply] at hval
      norm_num at hval
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hxs)] at hval
      norm_num at hval
  let K : S → Set (ProbabilityMeasure S) := fun s ↦
    {P : ProbabilityMeasure S |
      (s : ℝ) / 2 ≤ ∫ r, (r : ℝ) ∂(P : Measure S) ∧
        ∫ r, (r : ℝ) ∂(P : Measure S) ≤ ((s : ℝ) + 1) / 2}
  let c : S × S → ℝ := fun p ↦ ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2
  let ε : ℝ := 1 / 4
  let loss : S → ℝ := fun r ↦ (r : ℝ)
  have hc_cont : Continuous c :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).pow 2
  have hc_nonneg : ∀ p, 0 ≤ c p := fun p ↦ sq_nonneg _
  have hc_def : ∀ s r, c (s, r) = 0 ↔ s = r := fun s r ↦ by
    simp only [c, sq_eq_zero_iff, sub_eq_zero, Subtype.ext_iff]
  have hloss_cont : Continuous loss := continuous_subtype_val
  have hK_closed : ∀ s : S, IsClosed (K s) := fun s ↦ by
    let fb : S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
    let Φ : ProbabilityMeasure S → ℝ := fun P ↦ ∫ r, fb r ∂(P : Measure S)
    have hΦ : Continuous Φ := ProbabilityMeasure.continuous_integral_boundedContinuousFunction fb
    have heq : K s = Φ ⁻¹' Set.Icc ((s : ℝ) / 2) (((s : ℝ) + 1) / 2) := rfl
    rw [heq]
    exact isClosed_Icc.preimage hΦ
  have hK_convex : ∀ s (a b : ℝ≥0∞) (hab : a + b = 1) (P Q : ProbabilityMeasure S),
      P ∈ K s → Q ∈ K s → ProbabilityMeasure.convexComb hab P Q ∈ K s := by
    intro s a b hab P Q hP hQ
    have ha_top : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
    have hb_top : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
    have hsum_real : a.toReal + b.toReal = 1 := by
      rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
    have hintP : Integrable (fun r : S ↦ (r : ℝ)) (a • (P : Measure S)) :=
      continuous_subtype_val.integrable_of_compactSpace.smul_measure ha_top
    have hintQ : Integrable (fun r : S ↦ (r : ℝ)) (b • (Q : Measure S)) :=
      continuous_subtype_val.integrable_of_compactSpace.smul_measure hb_top
    have hlin : ∫ r, (r : ℝ) ∂(ProbabilityMeasure.convexComb hab P Q : Measure S) =
        a.toReal * ∫ r, (r : ℝ) ∂(P : Measure S) +
          b.toReal * ∫ r, (r : ℝ) ∂(Q : Measure S) := by
      rw [ProbabilityMeasure.toMeasure_convexComb, integral_add_measure hintP hintQ,
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
    rw [Set.mem_ofPred_eq, hlin]
    refine ⟨?_, ?_⟩
    · calc (s : ℝ) / 2
        _ = a.toReal * ((s : ℝ) / 2) + b.toReal * ((s : ℝ) / 2) := by
          rw [← add_mul, hsum_real, one_mul]
        _ ≤ a.toReal * ∫ r, (r : ℝ) ∂(P : Measure S) +
              b.toReal * ∫ r, (r : ℝ) ∂(Q : Measure S) :=
          add_le_add (mul_le_mul_of_nonneg_left hP.1 ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left hQ.1 ENNReal.toReal_nonneg)
    · calc a.toReal * ∫ r, (r : ℝ) ∂(P : Measure S) +
            b.toReal * ∫ r, (r : ℝ) ∂(Q : Measure S)
        _ ≤ a.toReal * (((s : ℝ) + 1) / 2) + b.toReal * (((s : ℝ) + 1) / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hP.2 ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left hQ.2 ENNReal.toReal_nonneg)
        _ = ((s : ℝ) + 1) / 2 := by rw [← add_mul, hsum_real, one_mul]
  have hK_two : ∀ s : S, ∃ P Q : ProbabilityMeasure S, P ∈ K s ∧ Q ∈ K s ∧ P ≠ Q := by
    intro s
    let mid : S := ⟨((s : ℝ) + 1 / 2) / 2, by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩
    let sm : S := ⟨(s : ℝ) / 2, by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩
    let P := diracProba mid
    let Q := diracProba sm
    have hP_int : ∫ r, (r : ℝ) ∂(P : Measure S) = ((s : ℝ) + 1 / 2) / 2 := by
      simp [P, diracProba, mid]
    have hQ_int : ∫ r, (r : ℝ) ∂(Q : Measure S) = (s : ℝ) / 2 := by
      simp [Q, diracProba, sm]
    have hPQ_ne : P ≠ Q := fun h ↦ by
      have h' := congrArg (fun R : ProbabilityMeasure S ↦ ∫ r, (r : ℝ) ∂(R : Measure S)) h
      rw [hP_int, hQ_int] at h'
      linarith
    exact ⟨P, Q, ⟨by linarith [s.2.1, s.2.2, hP_int], by linarith [s.2.1, s.2.2, hP_int]⟩,
      ⟨by linarith [s.2.1, s.2.2, hQ_int], by linarith [s.2.1, s.2.2, hQ_int]⟩, hPQ_ne⟩
  have hK_out : ∀ s : S, ∃ R : ProbabilityMeasure S, R ∉ K s := by
    intro s
    by_cases hs : (s : ℝ) < 1 / 2
    · refine ⟨diracProba s₁, fun hmem ↦ ?_⟩
      have h1 : (1 : ℝ) ≤ ((s : ℝ) + 1) / 2 := by simpa [diracProba, s₁] using hmem.2
      linarith
    · refine ⟨diracProba s₀, fun hmem ↦ ?_⟩
      have h1 : (s : ℝ) / 2 ≤ 0 := by simpa [diracProba, s₀] using hmem.1
      linarith
  have hΩ : (structuredWdroBall K c ε μ₀).Nonempty := by
    refine ⟨Kernel.id,
      (mem_structuredWdroBall_iff_of_continuous hc_cont).2 ⟨⟨inferInstance, ?_⟩, ?_⟩⟩
    · refine .of_forall fun s ↦ ?_
      let P_id : ProbabilityMeasure S := ⟨Kernel.id s, IsMarkovKernel.isProbabilityMeasure s⟩
      have heq : P_id = diracProba s := by
        apply ProbabilityMeasure.toMeasure_injective
        change Kernel.id s = Measure.dirac s
        exact Kernel.id_apply s
      have hdir_mem : diracProba s ∈ K s := by
        change (s : ℝ) / 2 ≤ ∫ r, (r : ℝ) ∂(Measure.dirac s) ∧
          ∫ r, (r : ℝ) ∂(Measure.dirac s) ≤ ((s : ℝ) + 1) / 2
        rw [integral_dirac' _ _ continuous_subtype_val.stronglyMeasurable]
        constructor <;> linarith [s.2.1, s.2.2]
      change P_id ∈ K s
      exact heq.symm ▸ hdir_mem
    · have hinner : ∀ s : S, ∫ r, c (s, r) ∂(Kernel.id s) = 0 := fun s ↦ by
        have hsm : StronglyMeasurable (fun r : S ↦ c (s, r)) :=
          (hc_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
        rw [Kernel.id_apply, integral_dirac' _ _ hsm]
        simp [c]
      simp_rw [hinner]
      norm_num [ε]
  exact ⟨K, c, ε, μ₀, loss, hμ₀_prob, hμ₀_nonDirac, hK_two, hK_out, by norm_num [ε],
    hc_cont, hc_nonneg, hc_def, hloss_cont, .of_forall hK_closed, .of_forall hK_convex, hΩ,
    structuredWdroPrimalReal_eq_structuredWdroDualReal hc_cont ε hloss_cont (.of_forall hK_closed)
      (.of_forall hK_convex) hΩ⟩

end NonVacuity

end OptimalTransport

end Papers.arxiv_2606_30230
