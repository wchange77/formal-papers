module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.HessianTaylor
public import Papers.arxiv_2406_04068.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Bregman Calibration-Sharpness Decomposition, Resolution, and $L^2$ ECE Characterization

This module formalizes Section 4 (`sec:maintheory`) and Appendix A (`sec:backgroundproofs`) of
Chidambaram and Ge (2024), *"Reassessing How to Compare and Improve the Calibration of Machine
Learning Models"* (`arXiv:2406.04068v1`):

1. Bregman divergence covariance-matching pull-out (`bregmanDivergence_condExp_pullout`),
   conditional and unconditional Bregman calibration-sharpness decomposition
   (`bregmanDivergence_decomp`, `bregmanDivergence_decomp_simplex`, Lemma `bregmandecomp` /
   `\eqref{decompdef}`), and conditional Jensen bound (`bregmanDivergence_condExp_le`,
   `bregmanDivergence_condExp_le_simplex`).
2. Sharpness monotonicity under finer $\sigma$-algebras (`resolution`, Proposition `resolution` /
   `\eqref{resbound}`) and upper bound by the constant marginal predictor (`lossub`,
   Proposition `lossub` / `\eqref{lossbound}`).
3. Characterization of symmetric $C^2$ Bregman divergences via constant Hessians
   (`symmetric_bregmanDivergence_iff_const_hessian`, Lemma 2 of Boissonnat et al. 2010), and the
   $L^q$ ECE characterization showing that among integers $q \ge 1$ (for $k \ge 2$), only $L^2$ ECE
   is induced by a Bregman divergence (`not_bregmanDivergence_lq_of_ne_two`, `lpece_of_contDiff`,
   `not_exists_bregmanDivergence_eq_fullLqECE`, Proposition `lpece`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section BregmanDecomposition

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma fderiv_apply_sub (φ : E → ℝ) (w z : E) :
    fderiv ℝ φ w (z - w) = fderiv ℝ φ w z - fderiv ℝ φ w w :=
  map_sub (fderiv ℝ φ w) z w

omit [CompleteSpace E] in
private lemma integrable_bregmanDivergence_of_parts [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : E → ℝ} {Z W : Ω → E}
    (hφZ : Integrable (fun ω ↦ φ (Z ω)) μ) (hφW : Integrable (fun ω ↦ φ (W ω)) μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ)
    (hfWW : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ) :
    Integrable (fun ω ↦ bregmanDivergence φ (Z ω) (W ω)) μ := by
  have heq : (fun ω ↦ bregmanDivergence φ (Z ω) (W ω)) =
      fun ω ↦ φ (Z ω) - φ (W ω) - (fderiv ℝ φ (W ω) (Z ω) - fderiv ℝ φ (W ω) (W ω)) := by
    ext ω
    rw [bregmanDivergence_def, fderiv_apply_sub]
  rw [heq]
  exact (hφZ.sub hφW).sub (hfWZ.sub hfWW)

/-- Conditional expectation pull-out for the Fréchet gradient inner pairing
`ω ↦ fderiv ℝ φ (W ω) (Z ω)` when `fderiv ℝ φ ∘ W` is `m`-a.e. strongly measurable. -/
lemma bregmanDivergence_condExp_pullout {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : E → ℝ} {W Z : Ω → E}
    (hfW : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω)) μ)
    (hZ : Integrable Z μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ) :
    μ[fun ω ↦ fderiv ℝ φ (W ω) (Z ω) | m] =ᵐ[μ]
      fun ω ↦ fderiv ℝ φ (W ω) (μ[Z | m] ω) := by
  let B : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  have hWZ_int : Integrable (fun ω ↦ B (fderiv ℝ φ (W ω)) (Z ω)) μ := by
    simpa [B] using hfWZ
  simpa [B] using condExp_bilin_of_aestronglyMeasurable_left B hfW hWZ_int hZ

/-- Covariance-matching expectation identity for `fderiv ℝ φ (W ω)`:
`∫ ω, fderiv ℝ φ (W ω) (Z ω) ∂μ = ∫ ω, fderiv ℝ φ (W ω) (μ[Z | m] ω) ∂μ`. -/
lemma integral_fderiv_condExp_eq {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (hm : m ≤ ‹MeasurableSpace Ω›) [SigmaFinite (μ.trim hm)] {φ : E → ℝ} {W Z : Ω → E}
    (hfW : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω)) μ)
    (hZ : Integrable Z μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ) :
    ∫ ω, fderiv ℝ φ (W ω) (Z ω) ∂μ = ∫ ω, fderiv ℝ φ (W ω) (μ[Z | m] ω) ∂μ := by
  have hpull := bregmanDivergence_condExp_pullout hfW hZ hfWZ
  rw [← integral_condExp hm]
  exact integral_congr_ae hpull

/-- Conditional Bregman calibration-sharpness decomposition with respect to a sub-$\sigma$-algebra
`m ≤ mΩ` for which `φ ∘ W`, `fderiv ℝ φ ∘ W`, and `ω ↦ fderiv ℝ φ (W ω) (W ω)` are `m`-a.e.
strongly measurable. -/
lemma bregmanDivergence_condExp_decomp {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (hm : m ≤ ‹MeasurableSpace Ω›) [SigmaFinite (μ.trim hm)] {φ : E → ℝ} {Z W : Ω → E}
    (hφW_meas : AEStronglyMeasurable[m] (fun ω ↦ φ (W ω)) μ)
    (hfW_meas : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω)) μ)
    (hfWW_meas : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ)
    (hZ : Integrable Z μ)
    (hφZ : Integrable (fun ω ↦ φ (Z ω)) μ)
    (hφW : Integrable (fun ω ↦ φ (W ω)) μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ)
    (hfWW : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ) :
    μ[fun ω ↦ bregmanDivergence φ (Z ω) (W ω) | m] =ᵐ[μ]
      fun ω ↦ (μ[fun ω' ↦ φ (Z ω') | m] ω - φ (μ[Z | m] ω)) +
        bregmanDivergence φ (μ[Z | m] ω) (W ω) := by
  have hpull := bregmanDivergence_condExp_pullout hfW_meas hZ hfWZ
  have heq : (fun ω ↦ bregmanDivergence φ (Z ω) (W ω)) =
      (fun ω ↦ φ (Z ω) - φ (W ω)) -
        fun ω ↦ fderiv ℝ φ (W ω) (Z ω) - fderiv ℝ φ (W ω) (W ω) := by
    ext ω
    simp only [Pi.sub_apply]
    rw [bregmanDivergence_def, fderiv_apply_sub]
  have hce_sub : μ[fun ω ↦ bregmanDivergence φ (Z ω) (W ω) | m] =ᵐ[μ]
      μ[fun ω ↦ φ (Z ω) - φ (W ω) | m] -
        μ[fun ω ↦ fderiv ℝ φ (W ω) (Z ω) - fderiv ℝ φ (W ω) (W ω) | m] := by
    rw [heq]
    exact condExp_sub (hφZ.sub hφW) (hfWZ.sub hfWW) m
  have hce1 : μ[fun ω ↦ φ (Z ω) - φ (W ω) | m] =ᵐ[μ]
      μ[fun ω ↦ φ (Z ω) | m] - μ[fun ω ↦ φ (W ω) | m] :=
    condExp_sub hφZ hφW m
  have hce2 : μ[fun ω ↦ fderiv ℝ φ (W ω) (Z ω) - fderiv ℝ φ (W ω) (W ω) | m] =ᵐ[μ]
      μ[fun ω ↦ fderiv ℝ φ (W ω) (Z ω) | m] - μ[fun ω ↦ fderiv ℝ φ (W ω) (W ω) | m] :=
    condExp_sub hfWZ hfWW m
  have hceW := condExp_of_aestronglyMeasurable' hm hφW_meas hφW
  have hceWW := condExp_of_aestronglyMeasurable' hm hfWW_meas hfWW
  filter_upwards [hce_sub, hce1, hce2, hceW, hceWW, hpull] with ω hsub h1 h2 hW hWW hp
  simp only [Pi.sub_apply] at hsub h1 h2
  rw [hsub, h1, h2, hW, hWW, hp, bregmanDivergence_def, fderiv_apply_sub]
  ring

/-- **Bregman divergence decomposition (`\eqref{decompdef}`, Lemma `bregmandecomp`)** with respect
to a general sub-$\sigma$-algebra `m ≤ mΩ` for which `fderiv ℝ φ ∘ W` is `m`-a.e. strongly
measurable. -/
theorem bregmanDivergence_decomp_of_le {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (hm : m ≤ ‹MeasurableSpace Ω›) [SigmaFinite (μ.trim hm)] {φ : E → ℝ} {Z W : Ω → E}
    (hfW_meas : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω)) μ)
    (hZ : Integrable Z μ)
    (hφZ : Integrable (fun ω ↦ φ (Z ω)) μ)
    (hφW : Integrable (fun ω ↦ φ (W ω)) μ)
    (hφEZ : Integrable (fun ω ↦ φ (μ[Z | m] ω)) μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ)
    (hfWW : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ) :
    ∫ ω, bregmanDivergence φ (Z ω) (W ω) ∂μ =
      (∫ ω, φ (Z ω) ∂μ - ∫ ω, φ (μ[Z | m] ω) ∂μ) +
        ∫ ω, bregmanDivergence φ (μ[Z | m] ω) (W ω) ∂μ := by
  have hint_eq := integral_fderiv_condExp_eq hm hfW_meas hZ hfWZ
  have hpull := bregmanDivergence_condExp_pullout hfW_meas hZ hfWZ
  have hfWEZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (μ[Z | m] ω)) μ :=
    integrable_condExp.congr hpull
  have hsub1 : ∫ ω, (φ (Z ω) - φ (W ω)) -
      (fderiv ℝ φ (W ω) (Z ω) - fderiv ℝ φ (W ω) (W ω)) ∂μ =
      (∫ ω, φ (Z ω) ∂μ - ∫ ω, φ (W ω) ∂μ) -
        (∫ ω, fderiv ℝ φ (W ω) (Z ω) ∂μ - ∫ ω, fderiv ℝ φ (W ω) (W ω) ∂μ) := by
    have ha := integral_sub (hφZ.sub hφW) (hfWZ.sub hfWW)
    have hb := integral_sub hφZ hφW
    have hc := integral_sub hfWZ hfWW
    simp only [Pi.sub_apply] at ha hb hc
    rw [ha, hb, hc]
  have hsub2 : ∫ ω, (φ (μ[Z | m] ω) - φ (W ω)) -
      (fderiv ℝ φ (W ω) (μ[Z | m] ω) - fderiv ℝ φ (W ω) (W ω)) ∂μ =
      (∫ ω, φ (μ[Z | m] ω) ∂μ - ∫ ω, φ (W ω) ∂μ) -
        (∫ ω, fderiv ℝ φ (W ω) (μ[Z | m] ω) ∂μ - ∫ ω, fderiv ℝ φ (W ω) (W ω) ∂μ) := by
    have ha := integral_sub (hφEZ.sub hφW) (hfWEZ.sub hfWW)
    have hb := integral_sub hφEZ hφW
    have hc := integral_sub hfWEZ hfWW
    simp only [Pi.sub_apply] at ha hb hc
    rw [ha, hb, hc]
  have hLHS : ∫ ω, bregmanDivergence φ (Z ω) (W ω) ∂μ =
      (∫ ω, φ (Z ω) ∂μ - ∫ ω, φ (W ω) ∂μ) -
        (∫ ω, fderiv ℝ φ (W ω) (Z ω) ∂μ - ∫ ω, fderiv ℝ φ (W ω) (W ω) ∂μ) := by
    rw [← hsub1]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [bregmanDivergence_def, fderiv_apply_sub]
  have hRHS_breg : ∫ ω, bregmanDivergence φ (μ[Z | m] ω) (W ω) ∂μ =
      (∫ ω, φ (μ[Z | m] ω) ∂μ - ∫ ω, φ (W ω) ∂μ) -
        (∫ ω, fderiv ℝ φ (W ω) (μ[Z | m] ω) ∂μ - ∫ ω, fderiv ℝ φ (W ω) (W ω) ∂μ) := by
    rw [← hsub2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [bregmanDivergence_def, fderiv_apply_sub]
  rw [hLHS, hRHS_breg, hint_eq]
  ring

/-- **Lemma `bregmandecomp` (`\eqref{decompdef}`, Bregman Divergence Decomposition)**:
for random variables `Z` and `W` on the same probability space,
$$\mathbb{E}[d_\phi(Z, W)] = \bigl(\mathbb{E}[\phi(Z)]
  - \mathbb{E}[\phi(\mathbb{E}[Z \mid W])]\bigr)
+ \mathbb{E}[d_\phi(\mathbb{E}[Z \mid W], W)].$$ -/
theorem bregmanDivergence_decomp [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : E → ℝ} {Z W : Ω → E} (hW : Measurable W)
    (hfW_meas : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ fderiv ℝ φ (W ω)) μ)
    (hZ : Integrable Z μ)
    (hφZ : Integrable (fun ω ↦ φ (Z ω)) μ)
    (hφW : Integrable (fun ω ↦ φ (W ω)) μ)
    (hφEZ : Integrable (fun ω ↦ φ (μ[Z | MeasurableSpace.comap W inferInstance] ω)) μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ)
    (hfWW : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ) :
    ∫ ω, bregmanDivergence φ (Z ω) (W ω) ∂μ =
      (∫ ω, φ (Z ω) ∂μ -
          ∫ ω, φ (μ[Z | MeasurableSpace.comap W inferInstance] ω) ∂μ) +
        ∫ ω, bregmanDivergence φ
          (μ[Z | MeasurableSpace.comap W inferInstance] ω) (W ω) ∂μ :=
  bregmanDivergence_decomp_of_le hW.comap_le hfW_meas hZ hφZ hφW hφEZ hfWZ hfWW

/-- Conditional Jensen lower bound (`\eqref{conditionlb}`) for Bregman divergences: if
`m₁ ≤ m ≤ mΩ`, `φ` is convex and lower semicontinuous on a closed convex set `s`, `Z ω ∈ s` a.e.,
and `φ ∘ W`, `fderiv ℝ φ ∘ W` are `m`-a.e. strongly measurable, then
$$\mathbb{E}[d_\phi(\mathbb{E}[Z \mid m], W) \mid m_1] \le
  \mathbb{E}[d_\phi(Z, W) \mid m_1] \quad \text{a.e.}$$ -/
lemma bregmanDivergence_condExp_le {m₁ m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    (hm₁ : m₁ ≤ m) (hm : m ≤ ‹MeasurableSpace Ω›) [IsFiniteMeasure μ]
    {φ : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hconv : ConvexOn ℝ s φ) (hlsc : LowerSemicontinuousOn φ s)
    {Z W : Ω → E} (hZs : ∀ᵐ ω ∂μ, Z ω ∈ s)
    (hφW_meas : AEStronglyMeasurable[m] (fun ω ↦ φ (W ω)) μ)
    (hfW_meas : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω)) μ)
    (hfWW_meas : AEStronglyMeasurable[m] (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ)
    (hZ : Integrable Z μ)
    (hφZ : Integrable (fun ω ↦ φ (Z ω)) μ)
    (hφW : Integrable (fun ω ↦ φ (W ω)) μ)
    (hφEZ : Integrable (fun ω ↦ φ (μ[Z | m] ω)) μ)
    (hfWZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ)
    (hfWW : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ) :
    μ[fun ω ↦ bregmanDivergence φ (μ[Z | m] ω) (W ω) | m₁] ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence φ (Z ω) (W ω) | m₁] := by
  have hdecomp := bregmanDivergence_condExp_decomp hm hφW_meas hfW_meas hfWW_meas
    hZ hφZ hφW hfWZ hfWW
  have hjensen := hconv.map_condExp_le hm hlsc hZs hs hZ hφZ
  have hpull := bregmanDivergence_condExp_pullout hfW_meas hZ hfWZ
  have hfWEZ : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (μ[Z | m] ω)) μ :=
    integrable_condExp.congr hpull
  have hint_breg_m : Integrable (fun ω ↦ bregmanDivergence φ (μ[Z | m] ω) (W ω)) μ :=
    integrable_bregmanDivergence_of_parts hφEZ hφW hfWEZ hfWW
  have hle_m : (fun ω ↦ bregmanDivergence φ (μ[Z | m] ω) (W ω)) ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence φ (Z ω) (W ω) | m] := by
    filter_upwards [hdecomp, hjensen] with ω hdec hj
    change φ (μ[Z | m] ω) ≤ μ[fun ω' ↦ φ (Z ω') | m] ω at hj
    linarith
  have hmono := condExp_mono (m := m₁) hint_breg_m integrable_condExp hle_m
  exact hmono.trans_eq
    (condExp_condExp_of_le (μ := μ) hm₁ hm
      (f := fun ω ↦ bregmanDivergence φ (Z ω) (W ω)))

end BregmanDecomposition

section SimplexSpecializations

variable {Ω : Type*}

private lemma continuous_clm_eval_simplex {k : ℕ} :
    Continuous (fun p : (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin k) ↦
      p.1 p.2) :=
  isBoundedBilinearMap_apply.continuous

lemma contDiffOn_continuousOn_fderiv {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (fderiv ℝ φ) U :=
  (hφ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun _ hx ↦
    (((hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).fderivWithin
      (hU.uniqueDiffWithinAt hx)).symm

lemma aestronglyMeasurable_of_continuousOn_simplex {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {k : ℕ} {ψ : EuclideanSpace ℝ (Fin k) → F} (hψ : ContinuousOn ψ (simplexSet k))
    {W : Ω → EuclideanSpace ℝ (Fin k)} (hW : AEStronglyMeasurable[m] W μ)
    (hW_mem : ∀ᵐ ω ∂μ, W ω ∈ simplexSet k) :
    AEStronglyMeasurable[m] (fun ω ↦ ψ (W ω)) μ := by
  classical
  have hpiece : Measurable ((simplexSet k).piecewise ψ (fun _ ↦ (0 : F))) :=
    ContinuousOn.measurable_piecewise hψ continuousOn_const (measurableSet_simplexSet k)
  have hsm : StronglyMeasurable[m] (fun ω ↦ (simplexSet k).piecewise ψ (fun _ ↦ (0 : F))
      (hW.mk W ω)) :=
    (hpiece.comp hW.stronglyMeasurable_mk.measurable).stronglyMeasurable
  refine ⟨_, hsm, ?_⟩
  filter_upwards [hW_mem, hW.ae_eq_mk] with ω hmem hmk
  rw [← hmk, Set.piecewise_eq_of_mem _ _ _ hmem]

lemma integrable_of_continuousOn_simplex [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {k : ℕ} {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContinuousOn ψ (simplexSet k))
    {Z : Ω → EuclideanSpace ℝ (Fin k)} (hZ : AEStronglyMeasurable Z μ)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k) :
    Integrable (fun ω ↦ ψ (Z ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_simplexSet k).exists_bound_of_continuousOn hψ
  refine Integrable.of_bound
    (aestronglyMeasurable_of_continuousOn_simplex hψ hZ hZ_mem) C ?_
  filter_upwards [hZ_mem] with ω hω
  exact hC (Z ω) hω

private lemma integrable_fderiv_eval_simplex [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hsU : simplexSet k ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) {W Z : Ω → EuclideanSpace ℝ (Fin k)}
    (hW : AEStronglyMeasurable W μ) (hZ : AEStronglyMeasurable Z μ)
    (hW_mem : ∀ᵐ ω ∂μ, W ω ∈ simplexSet k) (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k) :
    Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ := by
  have hf_cont : ContinuousOn (fderiv ℝ φ) (simplexSet k) :=
    (contDiffOn_continuousOn_fderiv hU hφ).mono hsU
  obtain ⟨C, hC⟩ := (isCompact_simplexSet k).exists_bound_of_continuousOn hf_cont
  have hfW_meas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ φ (W ω)) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hf_cont hW hW_mem
  refine Integrable.of_bound (continuous_clm_eval_simplex.comp_aestronglyMeasurable
    (hfW_meas.prodMk hZ)) (C * √(k : ℝ)) ?_
  filter_upwards [hW_mem, hZ_mem] with ω hWω hZω
  calc ‖fderiv ℝ φ (W ω) (Z ω)‖
      ≤ ‖fderiv ℝ φ (W ω)‖ * ‖Z ω‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * √(k : ℝ) := mul_le_mul (hC (W ω) hWω) (norm_le_sqrt_of_mem_simplexSet hZω)
        (norm_nonneg _) ((norm_nonneg _).trans (hC (W ω) hWω))

/-- Clean simplex-valued specialization of `bregmanDivergence_decomp` (`\eqref{decompdef}`) for
any `C^1` potential `φ` on an open neighborhood `U ⊇ simplexSet k` and measurable simplex-valued
random vectors `Z, W : Ω → EuclideanSpace ℝ (Fin k)`. -/
theorem bregmanDivergence_decomp_simplex [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hsU : simplexSet k ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) {Z W : Ω → EuclideanSpace ℝ (Fin k)}
    (hZ : Measurable Z) (hW : Measurable W)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k) (hW_mem : ∀ᵐ ω ∂μ, W ω ∈ simplexSet k) :
    ∫ ω, bregmanDivergence φ (Z ω) (W ω) ∂μ =
      (∫ ω, φ (Z ω) ∂μ -
          ∫ ω, φ (μ[Z | MeasurableSpace.comap W inferInstance] ω) ∂μ) +
        ∫ ω, bregmanDivergence φ
          (μ[Z | MeasurableSpace.comap W inferInstance] ω) (W ω) ∂μ := by
  have hφ_cont : ContinuousOn φ (simplexSet k) := (hφ.continuousOn).mono hsU
  have hf_cont : ContinuousOn (fderiv ℝ φ) (simplexSet k) :=
    (contDiffOn_continuousOn_fderiv hU hφ).mono hsU
  have hW_m : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance] W μ :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hfW_m : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ fderiv ℝ φ (W ω)) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hf_cont hW_m hW_mem
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable √(k : ℝ)
    (hZ_mem.mono fun ω hω ↦ norm_le_sqrt_of_mem_simplexSet hω)
  have hEZ_mem : ∀ᵐ ω ∂μ, μ[Z | MeasurableSpace.comap W inferInstance] ω ∈ simplexSet k :=
    (convex_simplexSet k).condExp_mem hW.comap_le hZ_int (isClosed_simplexSet k) hZ_mem
  have hφZ_int : Integrable (fun ω ↦ φ (Z ω)) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont hZ.aestronglyMeasurable hZ_mem
  have hφW_int : Integrable (fun ω ↦ φ (W ω)) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont hW.aestronglyMeasurable hW_mem
  have hφEZ_int : Integrable (fun ω ↦
      φ (μ[Z | MeasurableSpace.comap W inferInstance] ω)) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont
      (stronglyMeasurable_condExp.mono hW.comap_le).aestronglyMeasurable hEZ_mem
  have hfWZ_int : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ :=
    integrable_fderiv_eval_simplex μ hU hsU hφ hW.aestronglyMeasurable hZ.aestronglyMeasurable
      hW_mem hZ_mem
  have hfWW_int : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ :=
    integrable_fderiv_eval_simplex μ hU hsU hφ hW.aestronglyMeasurable hW.aestronglyMeasurable
      hW_mem hW_mem
  exact bregmanDivergence_decomp hW hfW_m hZ_int hφZ_int hφW_int hφEZ_int hfWZ_int hfWW_int

/-- Simplex-valued specialization of `bregmanDivergence_condExp_le` (`\eqref{conditionlb}`) for
any convex `C^1` potential `φ` on an open neighborhood `U ⊇ simplexSet k`. -/
lemma bregmanDivergence_condExp_le_simplex {m₁ : MeasurableSpace Ω} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {k : ℕ} {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hsU : simplexSet k ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (hconv : ConvexOn ℝ (simplexSet k) φ)
    {Z W : Ω → EuclideanSpace ℝ (Fin k)} (hZ : Measurable Z) (hW : Measurable W)
    (hm₁ : m₁ ≤ MeasurableSpace.comap W inferInstance)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k) (hW_mem : ∀ᵐ ω ∂μ, W ω ∈ simplexSet k) :
    μ[fun ω ↦ bregmanDivergence φ
        (μ[Z | MeasurableSpace.comap W inferInstance] ω) (W ω) | m₁] ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence φ (Z ω) (W ω) | m₁] := by
  have hφ_cont : ContinuousOn φ (simplexSet k) := (hφ.continuousOn).mono hsU
  have hf_cont : ContinuousOn (fderiv ℝ φ) (simplexSet k) :=
    (contDiffOn_continuousOn_fderiv hU hφ).mono hsU
  have hfWW_cont : ContinuousOn (fun z ↦ fderiv ℝ φ z z) (simplexSet k) :=
    continuous_clm_eval_simplex.comp_continuousOn (hf_cont.prodMk continuousOn_id)
  have hW_m : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance] W μ :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hφW_m : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ φ (W ω)) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hφ_cont hW_m hW_mem
  have hfW_m : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ fderiv ℝ φ (W ω)) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hf_cont hW_m hW_mem
  have hfWW_m : AEStronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hfWW_cont hW_m hW_mem
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable √(k : ℝ)
    (hZ_mem.mono fun ω hω ↦ norm_le_sqrt_of_mem_simplexSet hω)
  have hEZ_mem : ∀ᵐ ω ∂μ, μ[Z | MeasurableSpace.comap W inferInstance] ω ∈ simplexSet k :=
    (convex_simplexSet k).condExp_mem hW.comap_le hZ_int (isClosed_simplexSet k) hZ_mem
  have hφZ_int : Integrable (fun ω ↦ φ (Z ω)) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont hZ.aestronglyMeasurable hZ_mem
  have hφW_int : Integrable (fun ω ↦ φ (W ω)) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont hW.aestronglyMeasurable hW_mem
  have hφEZ_int : Integrable (fun ω ↦
      φ (μ[Z | MeasurableSpace.comap W inferInstance] ω)) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont
      (stronglyMeasurable_condExp.mono hW.comap_le).aestronglyMeasurable hEZ_mem
  have hfWZ_int : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (Z ω)) μ :=
    integrable_fderiv_eval_simplex μ hU hsU hφ hW.aestronglyMeasurable hZ.aestronglyMeasurable
      hW_mem hZ_mem
  have hfWW_int : Integrable (fun ω ↦ fderiv ℝ φ (W ω) (W ω)) μ :=
    integrable_fderiv_eval_simplex μ hU hsU hφ hW.aestronglyMeasurable hW.aestronglyMeasurable
      hW_mem hW_mem
  exact bregmanDivergence_condExp_le hm₁ hW.comap_le (isClosed_simplexSet k) hconv
    hφ_cont.lowerSemicontinuousOn hZ_mem hφW_m hfW_m hfWW_m hZ_int hφZ_int hφW_int hφEZ_int
    hfWZ_int hfWW_int

end SimplexSpecializations

section ResolutionAndLossBound

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Proposition `resolution` (`\eqref{resbound}`)**: if $\sigma(g_1(X)) \subseteq \sigma(g_2(X))$
and $\phi$ is convex and lower semicontinuous on $\Delta^{k - 1}$, then
$$\mathbb{E}\bigl[\phi(\mathbb{E}[\pi_{Y \mid X} \mid g_1(X)])\bigr] \le
  \mathbb{E}\bigl[\phi(\mathbb{E}[\pi_{Y \mid X} \mid g_2(X)])\bigr].$$ -/
theorem resolution {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (_hY : AEMeasurable Y μ)
    {g₁ : α → β₁} (hg₁ : Measurable g₁) {g₂ : α → β₂} (hg₂ : Measurable g₂)
    (hsub : MeasurableSpace.comap (fun ω ↦ g₁ (X ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ g₂ (X ω)) inferInstance)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hconv : ConvexOn ℝ (simplexSet k) φ) (hlsc : LowerSemicontinuousOn φ (simplexSet k))
    (hint₁ : Integrable (fun ω ↦ φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
      MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω)) μ)
    (hint₂ : Integrable (fun ω ↦ φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
      MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω)) μ) :
    ∫ ω, φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω) ∂μ ≤
      ∫ ω, φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω) ∂μ := by
  let Z : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hm₁ : MeasurableSpace.comap (fun ω ↦ g₁ (X ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hg₁.comp hX).comap_le
  have hm₂ : MeasurableSpace.comap (fun ω ↦ g₂ (X ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hg₂.comp hX).comap_le
  have hZ_int : Integrable Z μ := integrable_condProbVec μ X Y hX.aemeasurable
  have hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hEZ₂_mem : ∀ᵐ ω ∂μ,
      μ[Z | MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω ∈ simplexSet k :=
    (convex_simplexSet k).condExp_mem hm₂ hZ_int (isClosed_simplexSet k) hZ_mem
  have hjensen := hconv.map_condExp_le hm₁ hlsc hEZ₂_mem (isClosed_simplexSet k)
    integrable_condExp hint₂
  have htower : μ[μ[Z | MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] |
      MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] =ᵐ[μ]
      μ[Z | MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] :=
    condExp_condExp_of_le hsub hm₂
  have hle_ae : (fun ω ↦ φ (μ[Z | MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω))
      ≤ᵐ[μ] μ[fun ω' ↦ φ
        (μ[Z | MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω') |
        MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] := by
    filter_upwards [hjensen, htower] with ω hj ht
    rw [← ht]
    exact hj
  calc ∫ ω, φ (μ[Z | MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω) ∂μ
      ≤ ∫ ω, μ[fun ω' ↦ φ
          (μ[Z | MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω') |
          MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω ∂μ :=
        integral_mono_ae hint₁ integrable_condExp hle_ae
    _ = ∫ ω, φ (μ[Z | MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω) ∂μ :=
        integral_condExp hm₁

/-- Continuous-on-simplex variant of `resolution`, automatically discharging integrability from
compactness of `simplexSet k`. -/
theorem resolution_of_continuousOn {β₁ β₂ : Type*} [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ)
    {g₁ : α → β₁} (hg₁ : Measurable g₁) {g₂ : α → β₂} (hg₂ : Measurable g₂)
    (hsub : MeasurableSpace.comap (fun ω ↦ g₁ (X ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ g₂ (X ω)) inferInstance)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hconv : ConvexOn ℝ (simplexSet k) φ) (hcont : ContinuousOn φ (simplexSet k)) :
    ∫ ω, φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω) ∂μ ≤
      ∫ ω, φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω) ∂μ := by
  let Z : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hZ_int : Integrable Z μ := integrable_condProbVec μ X Y hX.aemeasurable
  have hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hm₁ : MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hg₁.comp hX).comap_le
  have hm₂ : MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hg₂.comp hX).comap_le
  have hint₁ : Integrable (fun ω ↦ φ (μ[Z |
      MeasurableSpace.comap (fun ω' ↦ g₁ (X ω')) inferInstance] ω)) μ :=
    integrable_of_continuousOn_simplex μ hcont
      (stronglyMeasurable_condExp.mono hm₁).aestronglyMeasurable
      ((convex_simplexSet k).condExp_mem hm₁ hZ_int (isClosed_simplexSet k) hZ_mem)
  have hint₂ : Integrable (fun ω ↦ φ (μ[Z |
      MeasurableSpace.comap (fun ω' ↦ g₂ (X ω')) inferInstance] ω)) μ :=
    integrable_of_continuousOn_simplex μ hcont
      (stronglyMeasurable_condExp.mono hm₂).aestronglyMeasurable
      ((convex_simplexSet k).condExp_mem hm₂ hZ_int (isClosed_simplexSet k) hZ_mem)
  exact resolution μ hX hY hg₁ hg₂ hsub hconv hcont.lowerSemicontinuousOn hint₁ hint₂

private lemma condExp_condProbVec_bot_ae_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : Measurable X) {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ) :
    μ[fun ω ↦ condProbVec μ X Y (X ω) | ⊥] =ᵐ[μ] fun _ ↦ marginalVec μ Y := by
  have h1 := condExp_condProbVec_ae_eq μ hX hY bot_le
  have h2 : μ[fun ω ↦ oneHotSimplex (Y ω) | ⊥] =ᵐ[μ] fun _ ↦ marginalVec μ Y := by
    rw [condExp_bot, integral_oneHotSimplex_eq_marginalVec μ hY]
  exact h1.trans h2

/-- **Proposition `lossub` (`\eqref{lossbound}`)**: every fully calibrated predictor `g` achieves
expected Bregman divergence at most that of the constant marginal predictor $\pi_Y$:
$$\mathbb{E}\bigl[d_\phi(\pi_{Y \mid X}, g(X))\bigr] \le
  \mathbb{E}\bigl[d_\phi(\pi_{Y \mid X}, \pi_Y)\bigr].$$ -/
theorem lossub (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hcal : IsFullCalibrated μ X Y g)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hsU : simplexSet k ⊆ U)
    (hφ : ContDiffOn ℝ 1 φ U) (hconv : ConvexOn ℝ (simplexSet k) φ) :
    ∫ ω, bregmanDivergence φ (condProbVec μ X Y (X ω)) (g (X ω)) ∂μ ≤
      ∫ ω, bregmanDivergence φ (condProbVec μ X Y (X ω)) (marginalVec μ Y) ∂μ := by
  let Z : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hm0_bot : MeasurableSpace.comap (fun _ : Ω ↦ marginalVec μ Y) inferInstance = ⊥ :=
    MeasurableSpace.comap_const (marginalVec μ Y)
  have hZ_meas : Measurable Z := (measurable_condProbVec μ X Y).comp hX
  have hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hpi_mem : marginalVec μ Y ∈ simplexSet k := marginalVec_mem_simplexSet μ hY
  have hdecomp_g := bregmanDivergence_decomp_simplex μ hU hsU hφ hZ_meas
    (show Measurable (fun ω ↦ g (X ω)) from hg.comp hX) hZ_mem hg_mem
  have hdecomp_pi := bregmanDivergence_decomp_simplex μ hU hsU hφ hZ_meas
    (measurable_const : Measurable (fun _ : Ω ↦ marginalVec μ Y))
    hZ_mem (ae_of_all _ fun _ ↦ hpi_mem)
  have hcal_cond :
      μ[Z | MeasurableSpace.comap (fun ω ↦ g (X ω)) inferInstance] =ᵐ[μ] fun ω ↦ g (X ω) := by
    have hm_le : MeasurableSpace.comap (fun ω ↦ g (X ω)) inferInstance ≤
        MeasurableSpace.comap X inferInstance :=
      (hg.comp (measurable_iff_comap_le (f := X).mpr le_rfl)).comap_le
    have h1 := condExp_condProbVec_ae_eq μ hX hY hm_le
    have h2 := (isFullCalibrated_iff_condExp μ hY (hg.comp hX)).mp hcal
    exact h1.trans h2
  have hcal_zero : ∫ ω, bregmanDivergence φ
      (μ[Z | MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω) (g (X ω)) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcal_cond] with ω hω
    rw [hω, bregmanDivergence_self]
    rfl
  have hbot_cond :
      μ[Z | MeasurableSpace.comap (fun _ : Ω ↦ marginalVec μ Y) inferInstance] =ᵐ[μ]
        fun _ ↦ marginalVec μ Y := by
    rw [hm0_bot]
    exact condExp_condProbVec_bot_ae_eq μ hX hY
  have hbot_zero : ∫ ω, bregmanDivergence φ
      (μ[Z | MeasurableSpace.comap (fun _ : Ω ↦ marginalVec μ Y) inferInstance] ω)
      (marginalVec μ Y) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hbot_cond] with ω hω
    rw [hω, bregmanDivergence_self]
    rfl
  have hres := resolution_of_continuousOn μ hX hY
    (measurable_const : Measurable (fun _ : α ↦ marginalVec μ Y)) hg
    (by
      rw [show MeasurableSpace.comap (fun _ : Ω ↦ marginalVec μ Y) inferInstance = ⊥ from
        MeasurableSpace.comap_const (marginalVec μ Y)]
      exact bot_le)
    hconv ((hφ.continuousOn).mono hsU)
  dsimp only [Z] at hdecomp_g hdecomp_pi hcal_zero hbot_zero hres
  rw [hdecomp_g, hcal_zero, add_zero, hdecomp_pi, hbot_zero, add_zero]
  linarith

end ResolutionAndLossBound

section BoissonnatCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Fréchet derivative of the Bregman divergence `z ↦ bregmanDivergence φ x z` in its
second argument when `φ` is `C²` on an open set `U`. -/
lemma hasFDerivAt_bregmanDivergence_right {φ : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) (x : E) {y : E} (hy : y ∈ U) :
    HasFDerivAt (fun z ↦ bregmanDivergence φ x z)
      (-(fderiv ℝ (fderiv ℝ φ) y (x - y))) y := by
  have hφ_at : ContDiffAt ℝ 2 φ y := hφ.contDiffAt (hU.mem_nhds hy)
  have h1 : HasFDerivAt φ (fderiv ℝ φ y) y :=
    (hφ_at.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hlin : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
    rw [show (fun z : E ↦ x - z) = fun z ↦ -z + x by ext z; abel]
    exact (hasFDerivAt_id y).neg.add_const x
  have happly : HasFDerivAt (fun z ↦ fderiv ℝ φ z (x - z))
      ((fderiv ℝ φ y).comp (-ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ (fderiv ℝ φ) y).flip (x - y)) y :=
    h2.clm_apply hlin
  have hsymm : (fderiv ℝ (fderiv ℝ φ) y).flip (x - y) = fderiv ℝ (fderiv ℝ φ) y (x - y) := by
    ext v
    exact (hφ_at.isSymmSndFDerivAt (by simp)).eq v (x - y)
  have hcomb : HasFDerivAt (fun z ↦ φ x - φ z - fderiv ℝ φ z (x - z))
      (-(fderiv ℝ φ y) - ((fderiv ℝ φ y).comp (-ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ (fderiv ℝ φ) y).flip (x - y))) y := by
    convert ((hasFDerivAt_const (φ x) y).sub h1).sub happly using 1
    rw [zero_sub]
  have heq : (fun z ↦ bregmanDivergence φ x z) =
      fun z ↦ φ x - φ z - fderiv ℝ φ z (x - z) := by
    ext z
    exact bregmanDivergence_def φ x z
  have hderiv_eq : -(fderiv ℝ φ y) - ((fderiv ℝ φ y).comp (-ContinuousLinearMap.id ℝ E) +
      (fderiv ℝ (fderiv ℝ φ) y).flip (x - y)) = -(fderiv ℝ (fderiv ℝ φ) y (x - y)) := by
    ext v
    simp [hsymm]
  rw [heq, ← hderiv_eq]
  exact hcomb

/-- **Boissonnat et al. (2010), Lemma 2 ($\Leftarrow$)**: if a $C^2$ potential $\phi$ on an open
convex set $U$ has constant Hessian across $U$, then $d_\phi(x, y) = d_\phi(y, x)$ for all
$x, y \in U$. -/
theorem symmetric_bregmanDivergence_of_const_hessian {φ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hconst : ∀ x ∈ U, ∀ y ∈ U, fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ (fderiv ℝ φ) y) :
    ∀ x ∈ U, ∀ y ∈ U, bregmanDivergence φ x y = bregmanDivergence φ y x := by
  intro x hx y hy
  have h1 := Convex.taylorRemainder_eq_integral_fderiv_fderiv hU hφ (hUconv.segment_subset hy hx)
  have h2 := Convex.taylorRemainder_eq_integral_fderiv_fderiv hU hφ (hUconv.segment_subset hx hy)
  have hb1 : bregmanDivergence φ x y = Convex.taylorRemainder φ x y := by
    rw [bregmanDivergence_def, Convex.taylorRemainder_def]
  have hb2 : bregmanDivergence φ y x = Convex.taylorRemainder φ y x := by
    rw [bregmanDivergence_def, Convex.taylorRemainder_def]
  rw [hb1, hb2, h1, h2]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hs_mem : y + s • (x - y) ∈ U := by
    have hseg : y + s • (x - y) ∈ segment ℝ y x :=
      ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by module⟩
    exact hUconv.segment_subset hy hx hseg
  have hs_mem' : x + s • (y - x) ∈ U := by
    have hseg : x + s • (y - x) ∈ segment ℝ x y :=
      ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by module⟩
    exact hUconv.segment_subset hx hy hseg
  rw [hconst _ hs_mem _ hs_mem']
  have hyx : y - x = -(x - y) := by abel
  simp only [hyx, map_neg, neg_apply, neg_neg]

/-- **Boissonnat et al. (2010), Lemma 2 ($\Rightarrow$)**: if a $C^2$ potential $\phi$ on an open
convex set $U$ induces a symmetric Bregman divergence $d_\phi(x, y) = d_\phi(y, x)$ on $U$, then
its second Fréchet derivative `fderiv ℝ (fderiv ℝ φ)` is constant on $U$. -/
theorem const_hessian_of_symmetric_bregmanDivergence {φ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, bregmanDivergence φ x y = bregmanDivergence φ y x) :
    ∀ x ∈ U, ∀ y ∈ U, fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ (fderiv ℝ φ) y := by
  have hgrad : ∀ x ∈ U, ∀ y ∈ U,
      fderiv ℝ φ x - fderiv ℝ φ y = fderiv ℝ (fderiv ℝ φ) y (x - y) := by
    intro x hx y hy
    let F : E → ℝ := fun z ↦ bregmanDivergence φ x z - bregmanDivergence φ z x
    have hF_zero : ∀ z ∈ U, F z = 0 := fun z hz ↦ sub_eq_zero.mpr (hsym x hx z hz)
    have hF_right := hasFDerivAt_bregmanDivergence_right hU hφ x hy
    have hφ_y : ContDiffAt ℝ 2 φ y := hφ.contDiffAt (hU.mem_nhds hy)
    have hF_left : HasFDerivAt (fun z ↦ bregmanDivergence φ z x)
        (fderiv ℝ φ y - fderiv ℝ φ x) y := by
      have heq : (fun z ↦ bregmanDivergence φ z x) =
          fun z ↦ φ z - φ x - fderiv ℝ φ x (z - x) := by
        ext z
        exact bregmanDivergence_def φ z x
      rw [heq]
      have h1 : HasFDerivAt (fun z ↦ φ z - φ x) (fderiv ℝ φ y) y :=
        (hφ_y.differentiableAt two_ne_zero).hasFDerivAt.sub_const (φ x)
      have h2 : HasFDerivAt (fun z ↦ fderiv ℝ φ x (z - x)) (fderiv ℝ φ x) y := by
        have heq2 : (fun z ↦ fderiv ℝ φ x (z - x)) =
            fun z ↦ fderiv ℝ φ x z - fderiv ℝ φ x x := by
          ext z
          exact map_sub (fderiv ℝ φ x) z x
        rw [heq2]
        exact (fderiv ℝ φ x).hasFDerivAt.sub_const _
      exact h1.sub h2
    have hF_deriv : HasFDerivAt F
        (-(fderiv ℝ (fderiv ℝ φ) y (x - y)) - (fderiv ℝ φ y - fderiv ℝ φ x)) y :=
      hF_right.sub hF_left
    have hF_const : HasFDerivAt F (0 : E →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hy) hF_zero)
    have hzero := hF_deriv.unique hF_const
    ext v
    have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hzero
    simp only [sub_apply, neg_apply, zero_apply] at hv
    rw [sub_apply]
    linarith
  intro x hx y hy
  let G : E → (E →L[ℝ] ℝ) := fun z ↦ fderiv ℝ φ z - fderiv ℝ φ y - fderiv ℝ (fderiv ℝ φ) y (z - y)
  have hG_zero : ∀ z ∈ U, G z = 0 := fun z hz ↦ sub_eq_zero.mpr (hgrad z hz y hy)
  have hφ_x : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hU.mem_nhds hx)
  have hG1 : HasFDerivAt (fun z ↦ fderiv ℝ φ z - fderiv ℝ φ y)
      (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ_x.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.sub_const
      (fderiv ℝ φ y)
  have hG2 : HasFDerivAt (fun z ↦ fderiv ℝ (fderiv ℝ φ) y (z - y))
      (fderiv ℝ (fderiv ℝ φ) y) x := by
    have heq : (fun z ↦ fderiv ℝ (fderiv ℝ φ) y (z - y)) =
        fun z ↦ fderiv ℝ (fderiv ℝ φ) y z - fderiv ℝ (fderiv ℝ φ) y y := by
      funext z
      exact map_sub (fderiv ℝ (fderiv ℝ φ) y) z y
    rw [heq]
    exact (fderiv ℝ (fderiv ℝ φ) y).hasFDerivAt.sub_const _
  have hG_deriv : HasFDerivAt G (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y) x :=
    hG1.sub hG2
  have hG_const : HasFDerivAt G (0 : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) hG_zero)
  exact sub_eq_zero.mp (hG_deriv.unique hG_const)

/-- **Boissonnat et al. (2010), Lemma 2**: a $C^2$ potential $\phi$ on an open convex set $U$
induces a symmetric Bregman divergence $d_\phi(x, y) = d_\phi(y, x)$ on $U$ if and only if its
second Fréchet derivative is constant on $U$. -/
theorem symmetric_bregmanDivergence_iff_const_hessian {φ : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hUconv : Convex ℝ U) (hφ : ContDiffOn ℝ 2 φ U) :
    (∀ x ∈ U, ∀ y ∈ U, bregmanDivergence φ x y = bregmanDivergence φ y x) ↔
      ∀ x ∈ U, ∀ y ∈ U, fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ (fderiv ℝ φ) y :=
  ⟨const_hessian_of_symmetric_bregmanDivergence hU hφ,
    symmetric_bregmanDivergence_of_const_hessian hU hUconv hφ⟩

end BoissonnatCharacterization

section LpECECharacterization

/-- For `q = 2`, the Brier potential `z ↦ ‖z‖ ^ 2` induces the squared $\ell^2$ distance on
`EuclideanSpace ℝ (Fin k)`. -/
lemma bregmanDivergence_sq_norm_eq_lq_two {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    bregmanDivergence (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) x y =
      ∑ i : Fin k, |x i - y i| ^ 2 := by
  rw [show (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) =
      fun z ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) by ext z; ring,
    bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp_rw [PiLp.sub_apply, sq_abs]
  rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]

private lemma bregmanDivergence_midpoint_identity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E → ℝ) (a b : E) :
    let m : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    bregmanDivergence φ b m + bregmanDivergence φ a m =
      bregmanDivergence φ b a - 2 * bregmanDivergence φ m a := by
  intro m
  have hm_sum : (b - m) + (a - m) = 0 := by
    simp only [m]
    module
  have hm_half : m - a = (1 / 2 : ℝ) • (b - a) := by
    simp only [m]
    module
  have hf_m : fderiv ℝ φ m (b - m) + fderiv ℝ φ m (a - m) = 0 := by
    rw [← map_add, hm_sum, map_zero]
  have hf_a : fderiv ℝ φ a (m - a) = (1 / 2 : ℝ) * fderiv ℝ φ a (b - a) := by
    rw [hm_half, map_smul, smul_eq_mul]
  rw [bregmanDivergence_def, bregmanDivergence_def, bregmanDivergence_def, bregmanDivergence_def]
  linarith [hf_m, hf_a]

private lemma lq_sum_oneHot_pair {k : ℕ} (hk : 2 ≤ k) (q : ℕ) (hq : 1 ≤ q) :
    let e0 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨0, by omega⟩
    let e1 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨1, by omega⟩
    let m : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
    (∑ i : Fin k, |e1 i - e0 i| ^ q = 2) ∧
      (∑ i : Fin k, |m i - e0 i| ^ q = 2 * (1 / 2 : ℝ) ^ q) ∧
      (∑ i : Fin k, |e1 i - m i| ^ q = 2 * (1 / 2 : ℝ) ^ q) ∧
      (∑ i : Fin k, |e0 i - m i| ^ q = 2 * (1 / 2 : ℝ) ^ q) := by
  intro e0 e1 m
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have he0_i0 : e0 i0 = 1 := by simp [e0, i0]
  have he0_i1 : e0 i1 = 0 := by simp [e0, i1]
  have he1_i0 : e1 i0 = 0 := by simp [e1, i0]
  have he1_i1 : e1 i1 = 1 := by simp [e1, i1]
  have he0_other : ∀ i : Fin k, i ≠ i0 → i ≠ i1 → e0 i = 0 := fun i hi0 _ ↦ by
    have h0 : i ≠ ⟨0, by omega⟩ := hi0
    simp [e0, h0]
  have he1_other : ∀ i : Fin k, i ≠ i0 → i ≠ i1 → e1 i = 0 := fun i _ hi1 ↦ by
    have h1 : i ≠ ⟨1, by omega⟩ := hi1
    simp [e1, h1]
  have hsum_two : ∀ (f : Fin k → ℝ),
      (∀ i, i ≠ i0 → i ≠ i1 → f i = 0) → ∑ i : Fin k, f i = f i0 + f i1 := by
    intro f hf
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_erase] at hx
      exact hf x (Finset.mem_erase.mp hx.2).1 hx.1
    rw [hrest, add_zero]
  have hq0 : q ≠ 0 := by omega
  have h1 : ∑ i : Fin k, |e1 i - e0 i| ^ q = 2 := by
    rw [hsum_two _ fun i hi0 hi1 ↦ by
      rw [he1_other i hi0 hi1, he0_other i hi0 hi1, sub_self, abs_zero, zero_pow hq0]]
    rw [he1_i0, he0_i0, he1_i1, he0_i1]
    norm_num
  have hm_i0 : m i0 = 1 / 2 := by
    simp [m, he0_i0, he1_i0]
  have hm_i1 : m i1 = 1 / 2 := by
    simp [m, he0_i1, he1_i1]
  have hm_other : ∀ i, i ≠ i0 → i ≠ i1 → m i = 0 := fun i hi0 hi1 ↦ by
    simp [m, he0_other i hi0 hi1, he1_other i hi0 hi1]
  have h2 : ∑ i : Fin k, |m i - e0 i| ^ q = 2 * (1 / 2 : ℝ) ^ q := by
    rw [hsum_two _ fun i hi0 hi1 ↦ by
      rw [hm_other i hi0 hi1, he0_other i hi0 hi1, sub_self, abs_zero, zero_pow hq0]]
    rw [hm_i0, he0_i0, hm_i1, he0_i1]
    have hhalf1 : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
    have hhalf0 : |(1 / 2 : ℝ) - 0| = 1 / 2 := by norm_num
    rw [hhalf1, hhalf0]
    ring
  have h3 : ∑ i : Fin k, |e1 i - m i| ^ q = 2 * (1 / 2 : ℝ) ^ q := by
    rw [hsum_two _ fun i hi0 hi1 ↦ by
      rw [he1_other i hi0 hi1, hm_other i hi0 hi1, sub_self, abs_zero, zero_pow hq0]]
    rw [he1_i0, hm_i0, he1_i1, hm_i1]
    have hhalf1 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    have hhalf0 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hhalf1, hhalf0]
    ring
  have h4 : ∑ i : Fin k, |e0 i - m i| ^ q = 2 * (1 / 2 : ℝ) ^ q := by
    rw [hsum_two _ fun i hi0 hi1 ↦ by
      rw [he0_other i hi0 hi1, hm_other i hi0 hi1, sub_self, abs_zero, zero_pow hq0]]
    rw [he0_i0, hm_i0, he0_i1, hm_i1]
    have hhalf1 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    have hhalf0 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hhalf1, hhalf0]
    ring
  exact ⟨h1, h2, h3, h4⟩

/-- Unconditional (differentiability-free) impossibility of representing the $L^q$ calibration
error (`q ≠ 2`) by any Bregman divergence on `simplexSet k` when `k ≥ 2`. -/
theorem not_bregmanDivergence_lq_of_ne_two {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : q ≠ 2) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin k) → ℝ, ∀ x ∈ simplexSet k, ∀ y ∈ simplexSet k,
      bregmanDivergence φ x y = ∑ i : Fin k, |x i - y i| ^ q := by
  rintro ⟨φ, hφ⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · let e0 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨0, by omega⟩
    have h0 := hφ e0 (oneHotSimplex_mem_simplexSet _) e0 (oneHotSimplex_mem_simplexSet _)
    simp only [bregmanDivergence_self, pow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
    have hk0 : (k : ℝ) = 0 := h0.symm
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    linarith
  · let e0 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨0, by omega⟩
    let e1 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨1, by omega⟩
    let m : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
    have he0 : e0 ∈ simplexSet k := oneHotSimplex_mem_simplexSet _
    have he1 : e1 ∈ simplexSet k := oneHotSimplex_mem_simplexSet _
    have hm : m ∈ simplexSet k :=
      (convex_simplexSet k) he0 he1 (by norm_num) (by norm_num) (by norm_num)
    have hid := bregmanDivergence_midpoint_identity φ e0 e1
    dsimp only at hid
    rw [hφ e1 he1 m hm, hφ e0 he0 m hm, hφ e1 he1 e0 he0, hφ m hm e0 he0] at hid
    obtain ⟨h1, h2, h3, h4⟩ := lq_sum_oneHot_pair hk q hq1
    dsimp only at h1 h2 h3 h4
    rw [h1, h2, h3, h4] at hid
    have hpow : (1 / 2 : ℝ) ^ q = (1 / 2 : ℝ) ^ 2 := by linarith
    have hinj : Function.Injective (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by
      intro a b hab
      have hpow2 : (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
        have ha : ((2 : ℝ) ^ a)⁻¹ = (1 / 2 : ℝ) ^ a := by simp
        have hb : ((2 : ℝ) ^ b)⁻¹ = (1 / 2 : ℝ) ^ b := by simp
        exact inv_injective (ha.trans (hab.trans hb.symm))
      exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpow2
    exact hq (hinj hpow)

/-- For $q = 1$ and $k \ge 1$, the $\ell^1$ error $x \mapsto \sum_i |x_i - y_i|$ is not
differentiable at $y$, whereas any potential `φ` differentiable at `y` yields a Bregman divergence
`x ↦ bregmanDivergence φ x y` differentiable at `y`. -/
lemma not_differentiableAt_l1_dist {k : ℕ} (hk : 1 ≤ k) (y : EuclideanSpace ℝ (Fin k)) :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k, |x i - y i|) y := by
  intro hdiff
  let e0 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨0, hk⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ y + t • e0
  have hγ : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const y).add ((differentiableAt_id).smul_const e0)
  have hy0 : γ 0 = y := by simp [γ]
  have hdiff' : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k, |x i - y i|) (γ 0) := by
    rwa [hy0]
  have hcomp : DifferentiableAt ℝ
      ((fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k, |x i - y i|) ∘ γ) 0 :=
    hdiff'.comp 0 hγ
  have heq : ((fun x : EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k, |x i - y i|) ∘ γ) = abs := by
    ext t
    simp only [Function.comp_apply]
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [γ, e0]
    · intro i _ hi
      simp [γ, e0, hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [heq] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Paper proof via **Boissonnat et al. (2010) Lemma 2**: if `φ` is $C^2$ on an open convex set
`U` containing `simplexSet k` (`k ≥ 2`) and induces `∑ i, |x i - y i| ^ q` (`q ≥ 1`) on `U`,
then `q = 2`. -/
theorem lpece_of_contDiff {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 1 ≤ q)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    (hsU : simplexSet k ⊆ U) {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (heq : ∀ x ∈ U, ∀ y ∈ U, bregmanDivergence φ x y = ∑ i : Fin k, |x i - y i| ^ q) :
    q = 2 := by
  have hsym : ∀ x ∈ U, ∀ y ∈ U, bregmanDivergence φ x y = bregmanDivergence φ y x := by
    intro x hx y hy
    rw [heq x hx y hy, heq y hy x hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_sub_comm]
  have hconst := (symmetric_bregmanDivergence_iff_const_hessian hU hUconv hφ).mp hsym
  let e0 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨0, by omega⟩
  let e1 : EuclideanSpace ℝ (Fin k) := oneHotSimplex ⟨1, by omega⟩
  let m : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
  have he0 : e0 ∈ U := hsU (oneHotSimplex_mem_simplexSet _)
  have he1 : e1 ∈ U := hsU (oneHotSimplex_mem_simplexSet _)
  have hm : m ∈ U := hsU ((convex_simplexSet k) (oneHotSimplex_mem_simplexSet _)
    (oneHotSimplex_mem_simplexSet _) (by norm_num) (by norm_num) (by norm_num))
  have hquad : ∀ x ∈ U, ∀ y ∈ U, bregmanDivergence φ x y =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) e0 (x - y) (x - y) := by
    intro x hx y hy
    rw [bregmanDivergence_def, ← Convex.taylorRemainder_def,
      Convex.taylorRemainder_eq_integral_fderiv_fderiv hU hφ (hUconv.segment_subset hy hx)]
    have hcongr : ∫ s in (0 : ℝ)..1,
        (1 - s) • fderiv ℝ (fderiv ℝ φ) (y + s • (x - y)) (x - y) (x - y) =
        ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ φ) e0 (x - y) (x - y) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hseg : y + s • (x - y) ∈ U := hUconv.segment_subset hy hx
        ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by module⟩
      rw [hconst _ hseg _ he0, smul_eq_mul]
    rw [hcongr, intervalIntegral.integral_mul_const]
    have hint : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
      have hsub : ∫ s in (0 : ℝ)..1, (1 - s) =
          (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
        intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ s)
          intervalIntegrable_const continuousOn_id.intervalIntegrable
      rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]
      norm_num
    rw [hint]
  have hm_e0 : m - e0 = (1 / 2 : ℝ) • (e1 - e0) := by
    simp only [m]
    module
  have h_scale : bregmanDivergence φ m e0 = (1 / 4 : ℝ) * bregmanDivergence φ e1 e0 := by
    rw [hquad m hm e0 he0, hquad e1 he1 e0 he0, hm_e0]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [heq m hm e0 he0, heq e1 he1 e0 he0] at h_scale
  obtain ⟨h1, h2, _, _⟩ := lq_sum_oneHot_pair hk q hq
  dsimp only at h1 h2
  rw [h1, h2] at h_scale
  have hpow : (1 / 2 : ℝ) ^ q = (1 / 2 : ℝ) ^ 2 := by linarith
  have hinj : Function.Injective (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by
    intro a b hab
    have hpow2 : (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
      have ha : ((2 : ℝ) ^ a)⁻¹ = (1 / 2 : ℝ) ^ a := by simp
      have hb : ((2 : ℝ) ^ b)⁻¹ = (1 / 2 : ℝ) ^ b := by simp
      exact inv_injective (ha.trans (hab.trans hb.symm))
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hpow2
  exact hinj hpow

/-- Distributional impossibility (`\ref{lpece}`) on fixed Euclidean covariates
`EuclideanSpace ℝ (Fin d)`: for `k ≥ 2` and any integer `q ≠ 2`, no potential `φ` induces
`fullLqECE q` across all probability distributions on `Fin k` and simplex predictors
`EuclideanSpace ℝ (Fin d) → Δ^{k - 1}`. -/
theorem not_exists_bregmanDivergence_eq_fullLqECE_euclidean (d : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {q : ℕ} (hq : q ≠ 2) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin k) → ℝ,
      ∀ (μ : Measure (Fin k)) [IsProbabilityMeasure μ]
        (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : Fin k → Fin k)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)),
        Measurable X → Measurable Y → Measurable g → (∀ x, g x ∈ simplexSet k) →
        fullLqECE q μ X Y g =
          ∫ ω, bregmanDivergence φ
            (μ[fun ω' ↦ oneHotSimplex (Y ω') |
              MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
            (g (X ω)) ∂μ := by
  rintro ⟨φ, hφ⟩
  refine not_bregmanDivergence_lq_of_ne_two hk hq ⟨φ, fun x hx y hy ↦ ?_⟩
  let P : PMF (Fin k) := (mem_simplexSet_iff.mp hx).toPMF
  let μ : Measure (Fin k) := P.toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure P
  have hfull := hφ μ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) id (fun _ ↦ y)
    measurable_const measurable_id measurable_const (fun _ ↦ hy)
  have hm_const : MeasurableSpace.comap (fun _ : Fin k ↦ y) inferInstance = ⊥ :=
    MeasurableSpace.comap_const y
  have hcond : μ[fun ω' ↦ oneHotSimplex ω' | ⊥] = fun _ ↦ x := by
    rw [condExp_bot]
    have hint : ∫ ω', oneHotSimplex ω' ∂μ = marginalVec μ id :=
      integral_oneHotSimplex_eq_marginalVec μ aemeasurable_id
    have hmarg : marginalVec μ id = x := by
      ext i
      rw [marginalVec_apply, Measure.map_id]
      change (P.toMeasure).real {i} = x i
      rw [Measure.real_def, PMF.toMeasure_apply_singleton P i (measurableSet_singleton i)]
      simpa [P] using (mem_simplexSet_iff.mp hx).toReal_toPMF_apply i
    rw [hint, hmarg]
  rw [fullLqECE_def] at hfull
  simp only [id_eq] at hfull
  rw [hm_const, hcond] at hfull
  simpa [integral_const, probReal_univ, one_smul] using hfull.symm

/-- Distributional impossibility (`\ref{lpece}`): for `k ≥ 2` and any integer `q ≠ 2`, no
potential `φ` has `fullLqECE q μ X Y g` equal to `E[d_φ(E[e_Y | g(X)], g(X))]` across all
probability spaces `(Ω, μ)`, covariates `X`, labels `Y`, and simplex predictors `g`. -/
theorem not_exists_bregmanDivergence_eq_fullLqECE {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : q ≠ 2) :
    ¬ ∃ φ : EuclideanSpace ℝ (Fin k) → ℝ,
      ∀ {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → α) (Y : Ω → Fin k) (g : α → EuclideanSpace ℝ (Fin k)),
        Measurable X → Measurable Y → Measurable g → (∀ x, g x ∈ simplexSet k) →
        fullLqECE q μ X Y g =
          ∫ ω, bregmanDivergence φ
            (μ[fun ω' ↦ oneHotSimplex (Y ω') |
              MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
            (g (X ω)) ∂μ := by
  rintro ⟨φ, hφ⟩
  exact not_exists_bregmanDivergence_eq_fullLqECE_euclidean 0 hk hq
    ⟨φ, fun μ _ X Y g hX hY hg hmem ↦ hφ μ X Y g hX hY hg hmem⟩

/-- **Proposition `lpece`**: among integers $q \ge 1$ (for $k \ge 2$), the full $L^q$ ECE equals
the expected Bregman calibration term $\mathbb{E}[d_\phi(\mathbb{E}[e_Y \mid g(X)], g(X))]$
for some potential $\phi$ across all distributions and simplex predictors if and only if
$q = 2$. -/
theorem lpece {k : ℕ} (hk : 2 ≤ k) {q : ℕ} :
    (∃ φ : EuclideanSpace ℝ (Fin k) → ℝ,
      ∀ {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → α) (Y : Ω → Fin k) (g : α → EuclideanSpace ℝ (Fin k)),
        Measurable X → Measurable Y → Measurable g → (∀ x, g x ∈ simplexSet k) →
        fullLqECE q μ X Y g =
          ∫ ω, bregmanDivergence φ
            (μ[fun ω' ↦ oneHotSimplex (Y ω') |
              MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
            (g (X ω)) ∂μ) ↔ q = 2 := by
  constructor
  · intro hex
    by_contra hne
    exact not_exists_bregmanDivergence_eq_fullLqECE hk hne hex
  · rintro rfl
    refine ⟨fun z ↦ ‖z‖ ^ 2, fun μ _ X Y g _ _ _ _ ↦ ?_⟩
    exact fullLqECE_two_eq_bregmanDivergence μ X Y g

/-- Euclidean covariate specialization (`X : Ω → ℝ^d`, `g : ℝ^d → Δ^{k-1}`) of
**Proposition `lpece`**. -/
theorem lpece_euclidean (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {q : ℕ} :
    (∃ φ : EuclideanSpace ℝ (Fin k) → ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → Fin k)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)),
        Measurable X → Measurable Y → Measurable g → (∀ x, g x ∈ simplexSet k) →
        fullLqECE q μ X Y g =
          ∫ ω, bregmanDivergence φ
            (μ[fun ω' ↦ oneHotSimplex (Y ω') |
              MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
            (g (X ω)) ∂μ) ↔ q = 2 := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hne
    exact not_exists_bregmanDivergence_eq_fullLqECE_euclidean d hk hne
      ⟨φ, fun μ _ X Y g hX hY hg hmem ↦ hφ μ X Y g hX hY hg hmem⟩
  · rintro rfl
    refine ⟨fun z ↦ ‖z‖ ^ 2, fun μ _ X Y g _ _ _ _ ↦ ?_⟩
    exact fullLqECE_two_eq_bregmanDivergence μ X Y g

/-- Boundary case $k = 1$: `simplexSet 1` is a singleton, so `fullLqECE q` vanishes for all
$q \ge 1$ and trivially agrees with `bregmanDivergence (fun z ↦ ‖z‖ ^ 2)` (Brier score). -/
lemma lpece_singleton_trivial {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α) (Y : Ω → Fin 1)
    (g : α → EuclideanSpace ℝ (Fin 1)) (hgX : Measurable (fun ω ↦ g (X ω)))
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet 1) {q : ℕ} (_hq : 1 ≤ q) :
    fullLqECE q μ X Y g = 0 ∧
      fullLqECE q μ X Y g =
        ∫ ω, bregmanDivergence (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
          (μ[fun ω' ↦ oneHotSimplex (Y ω') |
            MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
          (g (X ω)) ∂μ := by
  have heq_simplex : ∀ u ∈ simplexSet 1, ∀ v ∈ simplexSet 1, u = v := by
    intro u hu v hv
    ext i
    rw [Fin.eq_zero i]
    have hu_sum := (mem_simplexSet_iff.mp hu).sum_eq_one
    have hv_sum := (mem_simplexSet_iff.mp hv).sum_eq_one
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hu_sum hv_sum
    exact hu_sum.trans hv_sum.symm
  have hY_const : (fun ω' ↦ oneHotSimplex (Y ω')) = fun _ ↦ oneHotSimplex (0 : Fin 1) := by
    ext ω'
    rw [Fin.eq_zero (Y ω')]
  have hY_int : Integrable (fun ω' ↦ oneHotSimplex (Y ω')) μ := by
    rw [hY_const]
    exact integrable_const _
  have hY_mem : ∀ᵐ ω ∂μ, oneHotSimplex (Y ω) ∈ simplexSet 1 :=
    ae_of_all _ fun ω ↦ oneHotSimplex_mem_simplexSet (Y ω)
  have hcond_mem :=
    (convex_simplexSet 1).condExp_mem hgX.comap_le hY_int (isClosed_simplexSet 1) hY_mem
  have hcond_eq :
      μ[fun ω' ↦ oneHotSimplex (Y ω') |
        MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] =ᵐ[μ]
        fun ω ↦ g (X ω) := by
    filter_upwards [hcond_mem, hg_mem] with ω h1 h2
    exact heq_simplex _ h1 _ h2
  have hq0 : q ≠ 0 := by omega
  have hzero : fullLqECE q μ X Y g = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcond_eq] with ω hω
    simp [hω, hq0]
  have hbreg : ∫ ω, bregmanDivergence (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
      (μ[fun ω' ↦ oneHotSimplex (Y ω') |
        MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
      (g (X ω)) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcond_eq] with ω hω
    rw [hω, bregmanDivergence_self]
    rfl
  exact ⟨hzero, hzero.trans hbreg.symm⟩

end LpECECharacterization

end Papers.arxiv_2406_04068
