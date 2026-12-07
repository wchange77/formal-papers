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

public import Papers.arxiv_2406_04068.BregmanCalibration

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Confidence Calibration Lower Bound and Pointwise Sharpness Gap (`sec:confcal`, `sec:calsharp`)

This module formalizes Section 4.1 (`sec:confcal`), Section 4.2 (`sec:calsharp` pointwise sharpness
gap), Appendix B (`confbreglb`), and Appendix C (`rhononneg`) of Chidambaram and Ge (2024)
(`arXiv:2406.04068v1`):

1. `condExp_accuracyIndicator_eq_condExp_condProbVec` (`\eqref{condsimp}`): conditional accuracy
   given `g(X)` equals the `c(g(X))`-coordinate of `E[π_{Y | X} | g(X)]`.
2. `confbreglb`, `confbreglb_of_contDiff`, and `confbreglb_standard` (**Lemma `confbreglb`**,
   `\eqref{conflb}`): confidence calibration error is a lower bound for expected full Bregman
   calibration error conditioned on confidence `h(g(X))`.
3. `pointwiseSharpnessGap` (`\eqref{sharpgap}`), `rhononneg_ae`, `rhononneg`, and
   `rhononneg_of_contDiff` (**Proposition `rhononneg`**): nonnegativity of the pointwise
   sharpness gap `ρ(p) ≥ 0` a.e. under the distribution of `h(g(X))`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section CondExpAccuracy

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private lemma inner_oneHotSimplex_right {k : ℕ} (i : Fin k) (v : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (oneHotSimplex i) v = v i := by
  rw [PiLp.inner_apply]
  have hsum : ∑ j : Fin k, inner ℝ (oneHotSimplex i j) (v j) = v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  exact hsum

private lemma inner_oneHotSimplex_oneHotSimplex {k : ℕ} (i j : Fin k) :
    inner ℝ (oneHotSimplex i) (oneHotSimplex j) = if j = i then (1 : ℝ) else 0 := by
  rw [inner_oneHotSimplex_right i (oneHotSimplex j), oneHotSimplex_apply]
  simp only [eq_comm]

/-- **Equation `\eqref{condsimp}`**:
$$\mathbb{E}[\mathbf{1}_{Y = c(g(X))} \mid g(X)]
  = \bigl(\mathbb{E}[\pi_{Y \mid X} \mid g(X)]\bigr)_{c(g(X))}$$
almost surely. -/
theorem condExp_accuracyIndicator_eq_condExp_condProbVec (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c) :
    μ[accuracyIndicator X Y g c | MeasurableSpace.comap (fun ω ↦ g (X ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω) (c (g (X ω))) := by
  let fG : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ g (X ω)
  have hmGX : MeasurableSpace.comap fG inferInstance ≤ MeasurableSpace.comap X inferInstance := by
    rw [show fG = g ∘ X from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  let E := EuclideanSpace ℝ (Fin k)
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let L : Ω → E := fun ω ↦ oneHotSimplex (c (g (X ω)))
  let R : Ω → E := fun ω ↦ oneHotSimplex (Y ω)
  have hL_meas : Measurable[MeasurableSpace.comap fG inferInstance] L := by
    have hcomp : Measurable[MeasurableSpace.comap fG inferInstance] fG :=
      measurable_iff_comap_le.mpr le_rfl
    exact (measurable_oneHotSimplex.comp hc).comp hcomp
  have hR_int : Integrable R μ := integrable_oneHotSimplex μ hY.aemeasurable
  have hBR_eq : (fun ω ↦ B (L ω) (R ω)) = accuracyIndicator X Y g c := by
    ext ω
    change inner ℝ (oneHotSimplex (c (g (X ω)))) (oneHotSimplex (Y ω)) =
      accuracyIndicator X Y g c ω
    rw [inner_oneHotSimplex_oneHotSimplex, accuracyIndicator_def]
  have hBR_int : Integrable (fun ω ↦ B (L ω) (R ω)) μ := by
    rw [hBR_eq]
    exact integrable_accuracyIndicator hY ((hc.comp hg).comp hX)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left
    (m := MeasurableSpace.comap fG inferInstance) B
    hL_meas.stronglyMeasurable.aestronglyMeasurable hBR_int hR_int
  have hcongr : μ[fun ω' ↦ condProbVec μ X Y (X ω') |
      MeasurableSpace.comap fG inferInstance] =ᵐ[μ]
      μ[R | MeasurableSpace.comap fG inferInstance] :=
    condExp_condProbVec_ae_eq μ hX hY.aemeasurable hmGX
  filter_upwards [hpull, hcongr] with ω hωp hωc
  rw [hBR_eq] at hωp
  rw [hωp]
  change inner ℝ (oneHotSimplex (c (g (X ω))))
      (μ[R | MeasurableSpace.comap fG inferInstance] ω) =
    (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
      MeasurableSpace.comap fG inferInstance] ω) (c (g (X ω)))
  rw [inner_oneHotSimplex_right, hωc]

end CondExpAccuracy

section Helpers

lemma bregmanDivergence_real_eq (ψ : ℝ → ℝ) (p q : ℝ) :
    bregmanDivergence ψ p q = ψ p - ψ q - deriv ψ q * (p - q) := by
  rw [bregmanDivergence_def, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

private lemma integrable_comp_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc (0 : ℝ) 1)) {W : Ω → ℝ}
    (hW : AEStronglyMeasurable W μ) (hW_mem : ∀ᵐ ω ∂μ, W ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ ψ (W ω)) μ := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hpiece : Measurable ((Set.Icc (0 : ℝ) 1).piecewise ψ (fun _ ↦ (0 : ℝ))) :=
    ContinuousOn.measurable_piecewise hψ continuousOn_const measurableSet_Icc
  have hsm : AEStronglyMeasurable (fun ω ↦ ψ (W ω)) μ := by
    refine ⟨_, (hpiece.comp hW.stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
    filter_upwards [hW_mem, hW.ae_eq_mk] with ω hmem hmk
    dsimp only [Function.comp_apply]
    rw [← hmk, Set.piecewise_eq_of_mem _ _ _ hmem]
  refine Integrable.of_bound hsm C ?_
  filter_upwards [hW_mem] with ω hω
  exact hC (W ω) hω

private lemma integrable_condExp_comap {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → β} (hf : Measurable f) {k : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : ContinuousOn φ (simplexSet k))
    {Z : Ω → EuclideanSpace ℝ (Fin k)} (hZ : Integrable Z μ)
    (hZ_mem : ∀ᵐ ω ∂μ, Z ω ∈ simplexSet k) :
    Integrable (fun ω ↦ φ (μ[Z | MeasurableSpace.comap f inferInstance] ω)) μ :=
  integrable_of_continuousOn_simplex μ hφ
    (stronglyMeasurable_condExp.mono hf.comap_le).aestronglyMeasurable
    ((convex_simplexSet k).condExp_mem hf.comap_le hZ (isClosed_simplexSet k) hZ_mem)

end Helpers

section ConfidenceLowerBound

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Lemma `confbreglb` (`\eqref{conflb}`)**: if $d_\varphi(x_i, y_i) \le d_\phi(x, y)$ for
$x \in \Delta^{k - 1}$ and $y \in s_Y \subseteq \Delta^{k - 1}$ where $g(X) \in s_Y$ a.s.,
$\varphi$ is convex and continuous on $[0, 1]$, $h(z) = z_{c(z)}$ on $\Delta^{k - 1}$, and the
associated expectations exist, then
$$\mathbb{E}\bigl[d_\phi(\mathbb{E}[\pi_{Y \mid X} \mid g(X)],\, g(X)) \mid h(g(X))\bigr]
  \ge d_\varphi\bigl(\mathbb{E}[\mathbf{1}_{Y = c(g(X))} \mid h(g(X))],\, h(g(X))\bigr)$$
almost surely. -/
theorem confbreglb (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ)
    (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    {sY : Set (EuclideanSpace ℝ (Fin k))} (hsY : sY ⊆ simplexSet k)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ sY)
    (hdom : ∀ x ∈ simplexSet k, ∀ y ∈ sY,
      bregmanDivergence ψ (x (c y)) (y (c y)) ≤ bregmanDivergence φ x y)
    (hderiv_int : Integrable (fun ω ↦ deriv ψ (h (g (X ω)))) μ)
    (hbreg_int : Integrable (fun ω ↦
      bregmanDivergence φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω) (g (X ω))) μ) :
    (fun ω ↦ bregmanDivergence ψ
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω)
        (h (g (X ω)))) ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence φ
        (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
        (g (X ω)) |
        MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] := by
  let fG : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ g (X ω)
  let fH : Ω → ℝ := fun ω ↦ h (g (X ω))
  have hmG : MeasurableSpace.comap fG inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hg.comp hX).comap_le
  have hmHG : MeasurableSpace.comap fH inferInstance ≤
      MeasurableSpace.comap fG inferInstance := by
    rw [show fH = h ∘ fG from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hh.comap_le
  have hmH : MeasurableSpace.comap fH inferInstance ≤ ‹MeasurableSpace Ω› := hmHG.trans hmG
  let PVec : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hPVec_int : Integrable PVec μ := integrable_condProbVec μ X Y hX.aemeasurable
  have hPVec_mem : ∀ᵐ ω ∂μ, PVec ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hEP_mem : ∀ᵐ ω ∂μ, μ[PVec | MeasurableSpace.comap fG inferInstance] ω ∈ simplexSet k :=
    (convex_simplexSet k).condExp_mem hmG hPVec_int (isClosed_simplexSet k) hPVec_mem
  have hacc_int : Integrable (accuracyIndicator X Y g c) μ :=
    integrable_accuracyIndicator hY ((hc.comp hg).comp hX)
  have hacc_mem : ∀ᵐ ω ∂μ, accuracyIndicator X Y g c ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun ω ↦ by
      rw [accuracyIndicator_def]
      split_ifs <;> simp
  let Z₁ : Ω → ℝ := μ[accuracyIndicator X Y g c | MeasurableSpace.comap fG inferInstance]
  have hZ₁_int : Integrable Z₁ μ := integrable_condExp
  have hZ₁_mem : ∀ᵐ ω ∂μ, Z₁ ω ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).condExp_mem hmG hacc_int isClosed_Icc hacc_mem
  have hZ₁_eq := condExp_accuracyIndicator_eq_condExp_condProbVec μ hX hY hg hc
  have hW_mH_meas : Measurable[MeasurableSpace.comap fH inferInstance] fH :=
    measurable_iff_comap_le.mpr le_rfl
  have hW_m : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance] fH μ :=
    hW_mH_meas.stronglyMeasurable.aestronglyMeasurable
  have hW_mem : ∀ᵐ ω ∂μ, fH ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hg_mem] with ω hω
    have hgs : g (X ω) ∈ simplexSet k := hsY hω
    rw [show fH ω = (g (X ω)) (c (g (X ω))) from hh_eq _ hgs]
    exact (mem_simplexSet_iff.mp hgs).mem_Icc (c (g (X ω)))
  have h1d_le : (fun ω ↦ bregmanDivergence ψ (Z₁ ω) (fH ω)) ≤ᵐ[μ]
      fun ω ↦ bregmanDivergence φ
        (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) (g (X ω)) := by
    filter_upwards [hEP_mem, hg_mem, hZ₁_eq] with ω hEP hω hacc
    have hω_s : g (X ω) ∈ simplexSet k := hsY hω
    have hhW : fH ω = (g (X ω)) (c (g (X ω))) := hh_eq _ hω_s
    have hZeq : Z₁ ω = (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) (c (g (X ω))) := hacc
    rw [hZeq, hhW]
    exact hdom _ hEP _ hω
  have hfW_m : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
      (fun ω ↦ fderiv ℝ ψ (fH ω)) μ := by
    have hf_meas : Measurable (fun w : ℝ ↦ fderiv ℝ ψ w) := by
      have heq : (fun w : ℝ ↦ fderiv ℝ ψ w) =
          fun w ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv ψ w) := by
        funext w
        refine ContinuousLinearMap.ext fun u ↦ ?_
        simp [fderiv_eq_smul_deriv, smul_eq_mul]
      rw [heq]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.measurable.comp
        (measurable_deriv ψ)
    exact (hf_meas.comp hW_mH_meas).stronglyMeasurable.aestronglyMeasurable
  have hψW_m : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
      (fun ω ↦ ψ (fH ω)) μ := by
    classical
    have hpiece : Measurable ((Set.Icc (0 : ℝ) 1).piecewise ψ (fun _ ↦ (0 : ℝ))) :=
      ContinuousOn.measurable_piecewise hψ_cont continuousOn_const measurableSet_Icc
    refine ⟨_, (hpiece.comp hW_mH_meas).stronglyMeasurable, ?_⟩
    filter_upwards [hW_mem] with ω hω
    exact (Set.piecewise_eq_of_mem _ _ _ hω).symm
  have hfWW_m : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
      (fun ω ↦ fderiv ℝ ψ (fH ω) (fH ω)) μ := by
    have heq : (fun ω ↦ fderiv ℝ ψ (fH ω) (fH ω)) = fun ω ↦ deriv ψ (fH ω) * fH ω := by
      ext ω
      rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    rw [heq]
    exact (((measurable_deriv ψ).comp hW_mH_meas).mul
      hW_mH_meas).stronglyMeasurable.aestronglyMeasurable
  have hψZ₁_int : Integrable (fun ω ↦ ψ (Z₁ ω)) μ :=
    integrable_comp_Icc μ hψ_cont hZ₁_int.aestronglyMeasurable hZ₁_mem
  have hψW_int : Integrable (fun ω ↦ ψ (fH ω)) μ :=
    integrable_comp_Icc μ hψ_cont (hW_m.mono hmH) hW_mem
  have hEZ₁_mem : ∀ᵐ ω ∂μ,
      μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1).condExp_mem hmH hZ₁_int isClosed_Icc hZ₁_mem
  have hψEZ₁_int : Integrable
      (fun ω ↦ ψ (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω)) μ :=
    integrable_comp_Icc μ hψ_cont
      (stronglyMeasurable_condExp.mono hmH).aestronglyMeasurable hEZ₁_mem
  have hfWZ₁_int : Integrable (fun ω ↦ fderiv ℝ ψ (fH ω) (Z₁ ω)) μ := by
    have heq : (fun ω ↦ fderiv ℝ ψ (fH ω) (Z₁ ω)) = fun ω ↦ Z₁ ω * deriv ψ (fH ω) := by
      ext ω
      rw [fderiv_eq_smul_deriv, smul_eq_mul]
    rw [heq]
    refine hderiv_int.bdd_mul (c := 1) hZ₁_int.aestronglyMeasurable ?_
    filter_upwards [hZ₁_mem] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hfWW_int : Integrable (fun ω ↦ fderiv ℝ ψ (fH ω) (fH ω)) μ := by
    have heq : (fun ω ↦ fderiv ℝ ψ (fH ω) (fH ω)) = fun ω ↦ fH ω * deriv ψ (fH ω) := by
      ext ω
      rw [fderiv_eq_smul_deriv, smul_eq_mul]
    rw [heq]
    refine hderiv_int.bdd_mul (c := 1) (hW_m.mono hmH) ?_
    filter_upwards [hW_mem] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  have hjensen := bregmanDivergence_condExp_le
    (m₁ := MeasurableSpace.comap fH inferInstance)
    (m := MeasurableSpace.comap fH inferInstance) le_rfl hmH
    isClosed_Icc hψ_conv hψ_cont.lowerSemicontinuousOn hZ₁_mem hψW_m hfW_m hfWW_m
    hZ₁_int hψZ₁_int hψW_int hψEZ₁_int hfWZ₁_int hfWW_int
  have hce_Z₁ : μ[Z₁ | MeasurableSpace.comap fH inferInstance] =ᵐ[μ]
      μ[accuracyIndicator X Y g c | MeasurableSpace.comap fH inferInstance] :=
    condExp_condExp_of_le hmHG hmG
  have hfWEZ₁_int : Integrable
      (fun ω ↦ fderiv ℝ ψ (fH ω) (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω)) μ := by
    have hpull := bregmanDivergence_condExp_pullout hfW_m hZ₁_int hfWZ₁_int
    exact integrable_condExp.congr hpull
  have hbreg_ez_mH : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
      (fun ω ↦ bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω)) μ := by
    have heq : (fun ω ↦ bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω)) =
        fun ω ↦ ψ (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) - ψ (fH ω) -
          (deriv ψ (fH ω) * μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω -
            deriv ψ (fH ω) * fH ω) := by
      ext ω
      rw [bregmanDivergence_real_eq]
      ring
    rw [heq]
    have hEZ₁_mH : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance]) μ :=
      stronglyMeasurable_condExp.aestronglyMeasurable
    have hEZ₁_meas : Measurable[MeasurableSpace.comap fH inferInstance]
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance]) :=
      stronglyMeasurable_condExp.measurable
    have h1 : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
        (fun ω ↦ ψ (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω)) μ := by
      classical
      have hpiece : Measurable ((Set.Icc (0 : ℝ) 1).piecewise ψ (fun _ ↦ (0 : ℝ))) :=
        ContinuousOn.measurable_piecewise hψ_cont continuousOn_const measurableSet_Icc
      refine ⟨_, (hpiece.comp hEZ₁_meas).stronglyMeasurable, ?_⟩
      filter_upwards [hEZ₁_mem] with ω hω
      exact (Set.piecewise_eq_of_mem _ _ _ hω).symm
    have hderiv_mH : AEStronglyMeasurable[MeasurableSpace.comap fH inferInstance]
        (fun ω ↦ deriv ψ (fH ω)) μ :=
      ((measurable_deriv ψ).comp hW_mH_meas).stronglyMeasurable.aestronglyMeasurable
    exact (h1.sub hψW_m).sub ((hderiv_mH.mul hEZ₁_mH).sub (hderiv_mH.mul hW_m))
  have hbreg_ez_int : Integrable (fun ω ↦ bregmanDivergence ψ
      (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω)) μ := by
    have heq : (fun ω ↦ bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω)) =
        fun ω ↦ ψ (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) - ψ (fH ω) -
          (fderiv ℝ ψ (fH ω) (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) -
            fderiv ℝ ψ (fH ω) (fH ω)) := by
      ext ω
      rw [bregmanDivergence_def, map_sub]
    rw [heq]
    exact (hψEZ₁_int.sub hψW_int).sub (hfWEZ₁_int.sub hfWW_int)
  have hself_mH : μ[fun ω ↦ bregmanDivergence ψ
      (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω) |
      MeasurableSpace.comap fH inferInstance] =ᵐ[μ]
      fun ω ↦ bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω) :=
    condExp_of_aestronglyMeasurable' hmH hbreg_ez_mH hbreg_ez_int
  have h1d_int : Integrable (fun ω ↦ bregmanDivergence ψ (Z₁ ω) (fH ω)) μ := by
    have heq : (fun ω ↦ bregmanDivergence ψ (Z₁ ω) (fH ω)) =
        fun ω ↦ ψ (Z₁ ω) - ψ (fH ω) -
          (fderiv ℝ ψ (fH ω) (Z₁ ω) - fderiv ℝ ψ (fH ω) (fH ω)) := by
      ext ω
      rw [bregmanDivergence_def, map_sub]
    rw [heq]
    exact (hψZ₁_int.sub hψW_int).sub (hfWZ₁_int.sub hfWW_int)
  have hmono := condExp_mono (m := MeasurableSpace.comap fH inferInstance) h1d_int hbreg_int h1d_le
  filter_upwards [hce_Z₁, hself_mH, hjensen, hmono] with ω h1 h2 h3 h4
  have h1' : bregmanDivergence ψ
      (μ[accuracyIndicator X Y g c | MeasurableSpace.comap fH inferInstance] ω) (fH ω) =
      bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω) := by rw [h1]
  change bregmanDivergence ψ
      (μ[accuracyIndicator X Y g c | MeasurableSpace.comap fH inferInstance] ω) (fH ω) ≤
    μ[fun ω' ↦ bregmanDivergence φ
      (μ[PVec | MeasurableSpace.comap fG inferInstance] ω') (g (X ω')) |
      MeasurableSpace.comap fH inferInstance] ω
  linarith [
    show μ[fun ω' ↦ bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω') (fH ω') |
        MeasurableSpace.comap fH inferInstance] ω =
      bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω) (fH ω) from h2,
    show μ[fun ω' ↦ bregmanDivergence ψ
        (μ[Z₁ | MeasurableSpace.comap fH inferInstance] ω') (fH ω') |
        MeasurableSpace.comap fH inferInstance] ω ≤
      μ[fun ω' ↦ bregmanDivergence ψ (Z₁ ω') (fH ω') |
        MeasurableSpace.comap fH inferInstance] ω from h3,
    show μ[fun ω' ↦ bregmanDivergence ψ (Z₁ ω') (fH ω') |
        MeasurableSpace.comap fH inferInstance] ω ≤
      μ[fun ω' ↦ bregmanDivergence φ
        (μ[PVec | MeasurableSpace.comap fG inferInstance] ω') (g (X ω')) |
        MeasurableSpace.comap fH inferInstance] ω from h4]

private lemma integrable_deriv_comp_of_contDiff (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α}
    (hX : Measurable X) {k : ℕ} {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z)) {ψ : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hsV : Set.Icc (0 : ℝ) 1 ⊆ V) (hψ_diff : ContDiffOn ℝ 1 ψ V)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k) :
    Integrable (fun ω ↦ deriv ψ (h (g (X ω)))) μ := by
  have hderiv_cont : ContinuousOn (deriv ψ) (Set.Icc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun t ↦ fderiv ℝ ψ t 1) V := by
      have hfd := (hψ_diff.continuousOn_fderivWithin hV.uniqueDiffOn le_rfl).congr fun t ht ↦
        (((hψ_diff.contDiffAt (hV.mem_nhds ht)).differentiableAt one_ne_zero).fderivWithin
          (hV.uniqueDiffWithinAt ht)).symm
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd
    refine (hcont.mono hsV).congr fun t _ ↦ ?_
    dsimp only
    rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  have hW_mem : ∀ᵐ ω ∂μ, h (g (X ω)) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hg_mem] with ω hω
    rw [hh_eq _ hω]
    exact (mem_simplexSet_iff.mp hω).mem_Icc (c (g (X ω)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  refine Integrable.of_bound
    (((measurable_deriv ψ).comp ((hh.comp hg).comp hX)).aestronglyMeasurable) C ?_
  filter_upwards [hW_mem] with ω hω
  exact hC (h (g (X ω))) hω

private lemma integrable_bregman_condExp_of_contDiff (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) {k : ℕ} [NeZero k] (Y : Ω → Fin k)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))} (hU : IsOpen U)
    (hsU : simplexSet k ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k) :
    Integrable (fun ω ↦
      bregmanDivergence φ (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
        MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω) (g (X ω))) μ := by
  let fG : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ g (X ω)
  have hfG : Measurable fG := hg.comp hX
  let PVec : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hPVec_int : Integrable PVec μ := integrable_condProbVec μ X Y hX.aemeasurable
  have hPVec_mem : ∀ᵐ ω ∂μ, PVec ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hEP_mem : ∀ᵐ ω ∂μ, μ[PVec | MeasurableSpace.comap fG inferInstance] ω ∈ simplexSet k :=
    (convex_simplexSet k).condExp_mem hfG.comap_le hPVec_int (isClosed_simplexSet k) hPVec_mem
  have hfφ_cont : ContinuousOn (fderiv ℝ φ) (simplexSet k) :=
    (contDiffOn_continuousOn_fderiv hU hφ).mono hsU
  have hφ_cont : ContinuousOn φ (simplexSet k) := hφ.continuousOn.mono hsU
  have h1 : Integrable (fun ω ↦ φ (μ[PVec | MeasurableSpace.comap fG inferInstance] ω)) μ :=
    integrable_condExp_comap μ hfG hφ_cont hPVec_int hPVec_mem
  have h2 : Integrable (fun ω ↦ φ (g (X ω))) μ :=
    integrable_of_continuousOn_simplex μ hφ_cont hfG.aestronglyMeasurable hg_mem
  obtain ⟨C, hC⟩ := (isCompact_simplexSet k).exists_bound_of_continuousOn hfφ_cont
  have hf_ae : AEStronglyMeasurable (fun ω ↦ fderiv ℝ φ (g (X ω))) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hfφ_cont hfG.aestronglyMeasurable hg_mem
  have h3 : Integrable (fun ω ↦
      fderiv ℝ φ (g (X ω)) (μ[PVec | MeasurableSpace.comap fG inferInstance] ω)) μ := by
    refine Integrable.of_bound
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hf_ae.prodMk (stronglyMeasurable_condExp.mono hfG.comap_le).aestronglyMeasurable))
      (C * √(k : ℝ)) ?_
    filter_upwards [hg_mem, hEP_mem] with ω hgω heω
    calc ‖fderiv ℝ φ (g (X ω)) (μ[PVec | MeasurableSpace.comap fG inferInstance] ω)‖
        ≤ ‖fderiv ℝ φ (g (X ω))‖ * ‖μ[PVec | MeasurableSpace.comap fG inferInstance] ω‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * √(k : ℝ) := mul_le_mul (hC _ hgω) (norm_le_sqrt_of_mem_simplexSet heω)
          (norm_nonneg _) ((norm_nonneg _).trans (hC _ hgω))
  have h4 : Integrable (fun ω ↦ fderiv ℝ φ (g (X ω)) (g (X ω))) μ := by
    refine Integrable.of_bound
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hf_ae.prodMk hfG.aestronglyMeasurable)) (C * √(k : ℝ)) ?_
    filter_upwards [hg_mem] with ω hgω
    calc ‖fderiv ℝ φ (g (X ω)) (g (X ω))‖
        ≤ ‖fderiv ℝ φ (g (X ω))‖ * ‖g (X ω)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * √(k : ℝ) := mul_le_mul (hC _ hgω) (norm_le_sqrt_of_mem_simplexSet hgω)
          (norm_nonneg _) ((norm_nonneg _).trans (hC _ hgω))
  have heq : (fun ω ↦
      bregmanDivergence φ (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) (g (X ω))) =
      fun ω ↦ φ (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) - φ (g (X ω)) -
        (fderiv ℝ φ (g (X ω)) (μ[PVec | MeasurableSpace.comap fG inferInstance] ω) -
          fderiv ℝ φ (g (X ω)) (g (X ω))) := by
    ext ω
    rw [bregmanDivergence_def, map_sub]
  rw [heq]
  exact (h1.sub h2).sub (h3.sub h4)

/-- Smooth (`C¹` on open neighborhoods of `simplexSet k` and `[0, 1]`) specialization of
**Lemma `confbreglb` (`\eqref{conflb}`)**: discharges all integrability conditions automatically.
-/
theorem confbreglb_of_contDiff (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hsU : simplexSet k ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    {ψ : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hsV : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hψ_diff : ContDiffOn ℝ 1 ψ V) (hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hdom : ∀ x ∈ simplexSet k, ∀ y ∈ simplexSet k,
      bregmanDivergence ψ (x (c y)) (y (c y)) ≤ bregmanDivergence φ x y) :
    (fun ω ↦ bregmanDivergence ψ
        (μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω)
        (h (g (X ω)))) ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence φ
        (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
        (g (X ω)) |
        MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] := by
  have hderiv_int :=
    integrable_deriv_comp_of_contDiff μ hX hg hh hh_eq hV hsV hψ_diff hg_mem
  have hbreg_int :=
    integrable_bregman_condExp_of_contDiff μ hX Y hg hU hsU hφ hg_mem
  exact confbreglb μ hX hY hg hc hh hh_eq hψ_conv (hψ_diff.continuousOn.mono hsV) Subset.rfl
    hg_mem hdom hderiv_int hbreg_int

/-- Standard confidence calibration specialization (`c = standardClassifier`,
`h = standardConfidence`) of `confbreglb_of_contDiff`. -/
theorem confbreglb_standard (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hsU : simplexSet k ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    {ψ : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hsV : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hψ_diff : ContDiffOn ℝ 1 ψ V) (hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hdom : ∀ x ∈ simplexSet k, ∀ y ∈ simplexSet k,
      bregmanDivergence ψ (x (standardClassifier y)) (y (standardClassifier y)) ≤
        bregmanDivergence φ x y) :
    (fun ω ↦ bregmanDivergence ψ
        (μ[accuracyIndicator X Y g standardClassifier |
          MeasurableSpace.comap (fun ω' ↦ standardConfidence (g (X ω'))) inferInstance] ω)
        (standardConfidence (g (X ω)))) ≤ᵐ[μ]
      μ[fun ω ↦ bregmanDivergence φ
        (μ[fun ω' ↦ condProbVec μ X Y (X ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
        (g (X ω)) |
        MeasurableSpace.comap (fun ω' ↦ standardConfidence (g (X ω'))) inferInstance] :=
  confbreglb_of_contDiff μ hX hY hg measurable_standardClassifier measurable_standardConfidence
    (fun z _ ↦ (standardConfidence_apply_standardClassifier z).symm) hU hsU hφ hV hsV hψ_diff
    hψ_conv hg_mem hdom

end ConfidenceLowerBound

section PointwiseSharpnessGap

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **Pointwise sharpness gap (`\eqref{sharpgap}`)**:
$$\rho(p) = \mathbb{E}[d_\phi(\pi_{Y \mid X}, g(X)) \mid h(g(X)) = p]
  - d_\varphi\bigl(\mathbb{E}[\mathbf{1}_{Y = c(g(X))} \mid h(g(X)) = p],\, p\bigr).$$ -/
noncomputable def pointwiseSharpnessGap (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (g : α → EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k) → Fin k) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (φ : EuclideanSpace ℝ (Fin k) → ℝ) (ψ : ℝ → ℝ) (p : ℝ) : ℝ :=
  (∫ z, bregmanDivergence φ z.1 z.2 ∂condDistrib
      (fun ω ↦ (condProbVec μ X Y (X ω), g (X ω))) (fun ω ↦ h (g (X ω))) μ p) -
    bregmanDivergence ψ
      ((condDistrib (fun ω ↦ decide (Y ω = c (g (X ω)))) (fun ω ↦ h (g (X ω))) μ p).real
        {true}) p

lemma measurable_pointwiseSharpnessGap (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (g : α → EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k) → Fin k) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : Measurable φ)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (pointwiseSharpnessGap μ X Y g c h φ ψ) := by
  let hb : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun z ↦ bregmanDivergence φ z.1 z.2
  have hbm : StronglyMeasurable hb := by
    have h1 : Measurable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ φ z.1) :=
      hφ.comp measurable_fst
    have h2 : Measurable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ φ z.2) :=
      hφ.comp measurable_snd
    have h3 : Measurable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        fderiv ℝ φ z.2 (z.1 - z.2)) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        (((measurable_fderiv ℝ φ).comp measurable_snd).prodMk (measurable_fst.sub measurable_snd))
    have heq : hb = fun z ↦ φ z.1 - φ z.2 - fderiv ℝ φ z.2 (z.1 - z.2) := by
      ext z
      exact bregmanDivergence_def φ z.1 z.2
    rw [heq]
    exact ((h1.sub h2).sub h3).stronglyMeasurable
  let hb' : ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) → ℝ := fun q ↦ hb q.2
  have hbm' : StronglyMeasurable hb' := hbm.comp_measurable measurable_snd
  have hm1 : Measurable (fun p : ℝ ↦ ∫ z, hb z ∂condDistrib
      (fun ω ↦ (condProbVec μ X Y (X ω), g (X ω))) (fun ω ↦ h (g (X ω))) μ p) :=
    hbm'.integral_condDistrib.measurable
  have hm2 : Measurable (fun p : ℝ ↦ (condDistrib (fun ω ↦ decide (Y ω = c (g (X ω))))
      (fun ω ↦ h (g (X ω))) μ p).real {true}) :=
    (Kernel.measurable_coe _ (measurableSet_singleton true)).ennreal_toReal
  have hm3 : Measurable (fun p : ℝ ↦
      bregmanDivergence ψ ((condDistrib (fun ω ↦ decide (Y ω = c (g (X ω))))
        (fun ω ↦ h (g (X ω))) μ p).real {true}) p) := by
    have heq : (fun p : ℝ ↦ bregmanDivergence ψ ((condDistrib
        (fun ω ↦ decide (Y ω = c (g (X ω)))) (fun ω ↦ h (g (X ω))) μ p).real {true}) p) =
        fun p ↦ ψ ((condDistrib (fun ω ↦ decide (Y ω = c (g (X ω))))
          (fun ω ↦ h (g (X ω))) μ p).real {true}) - ψ p -
          deriv ψ p * ((condDistrib (fun ω ↦ decide (Y ω = c (g (X ω))))
            (fun ω ↦ h (g (X ω))) μ p).real {true} - p) := by
      ext p
      exact bregmanDivergence_real_eq ψ _ p
    rw [heq]
    exact ((hψ.comp hm2).sub hψ).sub ((measurable_deriv ψ).mul (hm2.sub measurable_id))
  exact hm1.sub hm3

lemma pointwiseSharpnessGap_comp_ae_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : Measurable φ) (ψ : ℝ → ℝ)
    (hbreg_int : Integrable
      (fun ω ↦ bregmanDivergence φ (condProbVec μ X Y (X ω)) (g (X ω))) μ) :
    (fun ω ↦ pointwiseSharpnessGap μ X Y g c h φ ψ (h (g (X ω)))) =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ bregmanDivergence φ (condProbVec μ X Y (X ω')) (g (X ω')) |
          MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω -
        bregmanDivergence ψ
          (μ[accuracyIndicator X Y g c |
            MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω)
          (h (g (X ω))) := by
  let H : Ω → ℝ := fun ω ↦ h (g (X ω))
  have hH : Measurable H := hh.comp (hg.comp hX)
  let Z : Ω → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
    fun ω ↦ (condProbVec μ X Y (X ω), g (X ω))
  have hZ : Measurable Z := ((measurable_condProbVec μ X Y).comp hX).prodMk (hg.comp hX)
  let f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun z ↦ bregmanDivergence φ z.1 z.2
  have hf_sm : StronglyMeasurable f := by
    have heq : f = fun z ↦ φ z.1 - φ z.2 - fderiv ℝ φ z.2 (z.1 - z.2) := by
      ext z
      exact bregmanDivergence_def φ z.1 z.2
    rw [heq]
    exact (((hφ.comp measurable_fst).sub (hφ.comp measurable_snd)).sub
      (isBoundedBilinearMap_apply.continuous.measurable.comp
        (((measurable_fderiv ℝ φ).comp measurable_snd).prodMk
          (measurable_fst.sub measurable_snd)))).stronglyMeasurable
  have hcond1 := condExp_ae_eq_integral_condDistrib (μ := μ) hH hZ.aemeasurable hf_sm hbreg_int
  have hcond2 := condDistrib_accuracy_ae_eq_condExp μ hY ((hc.comp hg).comp hX) hH
  filter_upwards [hcond1, hcond2] with ω hω1 hω2
  change (∫ z, f z ∂condDistrib Z H μ (H ω)) -
      bregmanDivergence ψ ((condDistrib (fun ω' ↦ decide (Y ω' = c (g (X ω')))) H μ (H ω)).real
        {true}) (H ω) =
    μ[fun ω' ↦ f (Z ω') | MeasurableSpace.comap H inferInstance] ω -
      bregmanDivergence ψ (μ[accuracyIndicator X Y g c | MeasurableSpace.comap H inferInstance] ω)
        (H ω)
  rw [← hω1, hω2]

/-- A.e. nonnegativity on `Ω` of `pointwiseSharpnessGap` (**Proposition `rhononneg`**). -/
theorem rhononneg_ae (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hsU : simplexSet k ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hφ_meas : Measurable φ) (hφ_conv : ConvexOn ℝ (simplexSet k) φ)
    {ψ : ℝ → ℝ} (_ : Measurable ψ)
    (hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ)
    (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hdom : ∀ x ∈ simplexSet k, ∀ y ∈ simplexSet k,
      bregmanDivergence ψ (x (c y)) (y (c y)) ≤ bregmanDivergence φ x y)
    (hderiv_int : Integrable (fun ω ↦ deriv ψ (h (g (X ω)))) μ) :
    ∀ᵐ ω ∂μ, 0 ≤ pointwiseSharpnessGap μ X Y g c h φ ψ (h (g (X ω))) := by
  let fG : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ g (X ω)
  let fH : Ω → ℝ := fun ω ↦ h (g (X ω))
  have hmHG : MeasurableSpace.comap fH inferInstance ≤
      MeasurableSpace.comap fG inferInstance := by
    rw [show fH = h ∘ fG from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hh.comap_le
  let PVec : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ condProbVec μ X Y (X ω)
  have hPVec_meas : Measurable PVec := (measurable_condProbVec μ X Y).comp hX
  have hPVec_mem : ∀ᵐ ω ∂μ, PVec ω ∈ simplexSet k :=
    ae_of_all _ fun ω ↦ condProbVec_mem_simplexSet μ X Y (X ω)
  have hf_cont : ContinuousOn (fderiv ℝ φ) (simplexSet k) :=
    (contDiffOn_continuousOn_fderiv hU hφ).mono hsU
  have hφ_cont : ContinuousOn φ (simplexSet k) := hφ.continuousOn.mono hsU
  obtain ⟨C, hC⟩ := (isCompact_simplexSet k).exists_bound_of_continuousOn hf_cont
  have hf_ae : AEStronglyMeasurable (fun ω ↦ fderiv ℝ φ (g (X ω))) μ :=
    aestronglyMeasurable_of_continuousOn_simplex hf_cont (hg.comp hX).aestronglyMeasurable hg_mem
  have hbreg_full_int : Integrable (fun ω ↦ bregmanDivergence φ (PVec ω) (g (X ω))) μ := by
    have h1 : Integrable (fun ω ↦ φ (PVec ω)) μ :=
      integrable_of_continuousOn_simplex μ hφ_cont hPVec_meas.aestronglyMeasurable hPVec_mem
    have h2 : Integrable (fun ω ↦ φ (g (X ω))) μ :=
      integrable_of_continuousOn_simplex μ hφ_cont (hg.comp hX).aestronglyMeasurable hg_mem
    have h3 : Integrable (fun ω ↦ fderiv ℝ φ (g (X ω)) (PVec ω)) μ := by
      refine Integrable.of_bound
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hf_ae.prodMk hPVec_meas.aestronglyMeasurable)) (C * √(k : ℝ)) ?_
      filter_upwards [hg_mem, hPVec_mem] with ω hgω hpω
      calc ‖fderiv ℝ φ (g (X ω)) (PVec ω)‖
          ≤ ‖fderiv ℝ φ (g (X ω))‖ * ‖PVec ω‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * √(k : ℝ) := mul_le_mul (hC _ hgω) (norm_le_sqrt_of_mem_simplexSet hpω)
            (norm_nonneg _) ((norm_nonneg _).trans (hC _ hgω))
    have h4 : Integrable (fun ω ↦ fderiv ℝ φ (g (X ω)) (g (X ω))) μ := by
      refine Integrable.of_bound
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hf_ae.prodMk (hg.comp hX).aestronglyMeasurable)) (C * √(k : ℝ)) ?_
      filter_upwards [hg_mem] with ω hgω
      calc ‖fderiv ℝ φ (g (X ω)) (g (X ω))‖
          ≤ ‖fderiv ℝ φ (g (X ω))‖ * ‖g (X ω)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * √(k : ℝ) := mul_le_mul (hC _ hgω) (norm_le_sqrt_of_mem_simplexSet hgω)
            (norm_nonneg _) ((norm_nonneg _).trans (hC _ hgω))
    have heq : (fun ω ↦ bregmanDivergence φ (PVec ω) (g (X ω))) =
        fun ω ↦ φ (PVec ω) - φ (g (X ω)) -
          (fderiv ℝ φ (g (X ω)) (PVec ω) - fderiv ℝ φ (g (X ω)) (g (X ω))) := by
      ext ω
      rw [bregmanDivergence_def, map_sub]
    rw [heq]
    exact (h1.sub h2).sub (h3.sub h4)
  have hbreg_mG_int := integrable_bregman_condExp_of_contDiff μ hX Y hg hU hsU hφ hg_mem
  have hfG : Measurable fG := hg.comp hX
  have hcond_lb := bregmanDivergence_condExp_le_simplex
    (m₁ := MeasurableSpace.comap fH inferInstance) μ hU hsU hφ hφ_conv
    hPVec_meas hfG hmHG hPVec_mem hg_mem
  have hconf := confbreglb μ hX hY hg hc hh hh_eq hψ_conv hψ_cont Subset.rfl hg_mem hdom
    hderiv_int hbreg_mG_int
  have hgap := pointwiseSharpnessGap_comp_ae_eq μ hX hY hg hc hh hφ_meas ψ hbreg_full_int
  filter_upwards [hcond_lb, hconf, hgap] with ω h1 h2 h3
  rw [h3]
  linarith

/-- **Proposition `rhononneg`**: the pointwise sharpness gap $\rho(p)$ is nonnegative almost
everywhere under the law of $h(g(X))$. -/
theorem rhononneg (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hsU : simplexSet k ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hφ_meas : Measurable φ) (hφ_conv : ConvexOn ℝ (simplexSet k) φ)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ)
    (hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hdom : ∀ x ∈ simplexSet k, ∀ y ∈ simplexSet k,
      bregmanDivergence ψ (x (c y)) (y (c y)) ≤ bregmanDivergence φ x y)
    (hderiv_int : Integrable (fun ω ↦ deriv ψ (h (g (X ω)))) μ) :
    ∀ᵐ p ∂(μ.map fun ω ↦ h (g (X ω))),
      0 ≤ pointwiseSharpnessGap μ X Y g c h φ ψ p := by
  have hmeas := measurable_pointwiseSharpnessGap μ X Y g c h hφ_meas hψ_meas
  have hset : MeasurableSet {p : ℝ | 0 ≤ pointwiseSharpnessGap μ X Y g c h φ ψ p} :=
    measurableSet_le measurable_const hmeas
  have hH : Measurable (fun ω ↦ h (g (X ω))) := hh.comp (hg.comp hX)
  rw [ae_map_iff hH.aemeasurable hset]
  exact rhononneg_ae μ hX hY hg hc hh hh_eq hU hsU hφ hφ_meas hφ_conv hψ_meas hψ_conv hψ_cont
    hg_mem hdom hderiv_int

/-- Smooth (`C¹` on open neighborhoods of `simplexSet k` and `[0, 1]`) specialization of
**Proposition `rhononneg`**. -/
theorem rhononneg_of_contDiff (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} (hg : Measurable g)
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hc : Measurable c)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : Measurable h)
    (hh_eq : ∀ z ∈ simplexSet k, h z = z (c z))
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : IsOpen U) (hsU : simplexSet k ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hφ_meas : Measurable φ) (hφ_conv : ConvexOn ℝ (simplexSet k) φ)
    {ψ : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hsV : Set.Icc (0 : ℝ) 1 ⊆ V)
    (hψ_diff : ContDiffOn ℝ 1 ψ V) (hψ_meas : Measurable ψ)
    (hψ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ)
    (hg_mem : ∀ᵐ ω ∂μ, g (X ω) ∈ simplexSet k)
    (hdom : ∀ x ∈ simplexSet k, ∀ y ∈ simplexSet k,
      bregmanDivergence ψ (x (c y)) (y (c y)) ≤ bregmanDivergence φ x y) :
    ∀ᵐ p ∂(μ.map fun ω ↦ h (g (X ω))),
      0 ≤ pointwiseSharpnessGap μ X Y g c h φ ψ p := by
  have hderiv_int :=
    integrable_deriv_comp_of_contDiff μ hX hg hh hh_eq hV hsV hψ_diff hg_mem
  exact rhononneg μ hX hY hg hc hh hh_eq hU hsU hφ hφ_meas hφ_conv hψ_meas hψ_conv
    (hψ_diff.continuousOn.mono hsV) hg_mem hdom hderiv_int

end PointwiseSharpnessGap

end Papers.arxiv_2406_04068
