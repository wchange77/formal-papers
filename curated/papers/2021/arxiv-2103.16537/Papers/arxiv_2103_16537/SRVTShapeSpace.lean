module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.SRVTPreShape
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orientation-Preserving Diffeomorphisms and Shape Space

Group properties of $\mathrm{Diff}_+(I)$, reparametrisation equivariance of the scaled SRVT,
simultaneous reparametrisation invariance of `srvDist`, single-diffeomorphism reduction of
`shapeDistCurves`, the pseudometric space `ShapeSpace d`, and explicit shape geodesics when an
optimal smooth reparametrisation exists.

## Main declarations

* `Papers.arxiv_2103_16537.isPosDiffeo01_id`, `IsPosDiffeo01.strictMonoOn`,
  `IsPosDiffeo01.bijOn_unitInterval01`, `IsPosDiffeo01.comp`, `IsPosDiffeo01.exists_inv`:
  group properties of orientation-preserving diffeomorphisms $\mathrm{Diff}_+(I)$.
* `Papers.arxiv_2103_16537.IsC1Immersion.comp_posDiffeo01`, `srvt_comp_posDiffeo01`,
  `srvDist_comp_posDiffeo01`, `shapeDistCurves_eq_sInf_single`: SRVT chain rule, simultaneous
  reparametrisation invariance, and single-diffeomorphism shape distance formula.
* `Papers.arxiv_2103_16537.ShapeEquiv`, `shapeSetoid`, `ShapeSpace`, `shapeDist`,
  `instPseudoMetricSpaceShapeSpace`, `shapeGeodesicCurve`,
  `isC1Immersion_and_shapeDist_shapeGeodesicCurve`: quotient shape space, pseudometric structure,
  and explicit shape geodesics.

## Source correspondence

* `chapters/preliminaries.tex` (`arXiv:2103.16537`): `\label{eq:distS1}` (lines 80–93),
  simultaneous reparametrisation invariance (lines 95–101), `\label{eq:distS}` (lines 102–105),
  and shape space geodesics (lines 106–122).

## Formalization notes

None in this module (see `SRVTPreShape.lean` for the non-negative non-collinearity hypothesis
inherited by `isC1Immersion_and_shapeDist_shapeGeodesicCurve`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology

private lemma zero_mem_unitInterval01 : (0 : ℝ) ∈ unitInterval01 := by simp

private lemma one_mem_unitInterval01 : (1 : ℝ) ∈ unitInterval01 := by simp

private lemma uIcc_zero_one : uIcc (0 : ℝ) 1 = unitInterval01 := by
  rw [unitInterval01_def, uIcc_of_le zero_le_one]

/-- Congruence of `IsC1Immersion` for curves agreeing on $[0, 1]$. -/
theorem IsC1Immersion.congr {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (h : EqOn c₁ c₂ unitInterval01) :
    IsC1Immersion d c₂ := by
  rcases isC1Immersion_iff.mp hc₁ with ⟨hc1, hnz⟩
  refine isC1Immersion_iff.mpr ⟨hc1.congr h.symm, fun t ht ↦ ?_⟩
  rw [derivWithin_congr h.symm (h ht).symm]
  exact hnz t ht

/-! ### Part 1: Group Properties of Orientation-Preserving Diffeomorphisms -/

/-- The identity map belongs to $\mathrm{Diff}_+(I)$. -/
theorem isPosDiffeo01_id : IsPosDiffeo01 id := by
  refine isPosDiffeo01_iff.mpr ⟨contDiffOn_id, rfl, rfl, fun t ht ↦ ?_⟩
  rw [(hasDerivWithinAt_id t unitInterval01).derivWithin (uniqueDiffOn_unitInterval01 t ht)]
  exact zero_lt_one

/-- Every $\varphi \in \mathrm{Diff}_+(I)$ is strictly increasing on $[0, 1]$. -/
theorem IsPosDiffeo01.strictMonoOn {φ : ℝ → ℝ} (hφ : IsPosDiffeo01 φ) :
    StrictMonoOn φ unitInterval01 := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨hcd, _, _, hpos⟩
  rw [unitInterval01_def]
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · rw [← unitInterval01_def]; exact hcd.continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hnhds : unitInterval01 ∈ 𝓝 t := by
      rw [unitInterval01_def]; exact Icc_mem_nhds ht.1 ht.2
    rw [← derivWithin_of_mem_nhds hnhds]
    exact hpos t (mem_of_mem_nhds hnhds)

/-- Every $\varphi \in \mathrm{Diff}_+(I)$ maps $[0, 1]$ into $[0, 1]$. -/
theorem IsPosDiffeo01.mapsTo {φ : ℝ → ℝ} (hφ : IsPosDiffeo01 φ) :
    MapsTo φ unitInterval01 unitInterval01 := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨_, h0, h1, _⟩
  intro t ht
  have ht' := mem_unitInterval01_iff.mp ht
  have hmono := hφ.strictMonoOn.monotoneOn
  rw [mem_unitInterval01_iff]
  exact ⟨h0 ▸ hmono zero_mem_unitInterval01 ht ht'.1,
    h1 ▸ hmono ht one_mem_unitInterval01 ht'.2⟩

/-- Every $\varphi \in \mathrm{Diff}_+(I)$ maps $[0, 1]$ bijectively onto $[0, 1]$. -/
theorem IsPosDiffeo01.bijOn_unitInterval01 {φ : ℝ → ℝ} (hφ : IsPosDiffeo01 φ) :
    BijOn φ unitInterval01 unitInterval01 := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨hcd, h0, h1, _⟩
  refine ⟨hφ.mapsTo, hφ.strictMonoOn.injOn, ?_⟩
  intro y hy
  have hcont : ContinuousOn φ (Icc 0 1) := by
    rw [← unitInterval01_def]; exact hcd.continuousOn
  have hy' : y ∈ Icc (φ 0) (φ 1) := by
    rw [h0, h1, ← unitInterval01_def]; exact hy
  simpa only [unitInterval01_def] using intermediate_value_Icc zero_le_one hcont hy'

/-- Closure of $\mathrm{Diff}_+(I)$ under composition. -/
theorem IsPosDiffeo01.comp {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsPosDiffeo01 φ₁) (hφ₂ : IsPosDiffeo01 φ₂) :
    IsPosDiffeo01 (φ₁ ∘ φ₂) := by
  rcases isPosDiffeo01_iff.mp hφ₁ with ⟨hcd₁, h0₁, h1₁, hpos₁⟩
  rcases isPosDiffeo01_iff.mp hφ₂ with ⟨hcd₂, h0₂, h1₂, hpos₂⟩
  refine isPosDiffeo01_iff.mpr ⟨hcd₁.comp hcd₂ hφ₂.mapsTo, by simp [h0₂, h0₁],
    by simp [h1₂, h1₁], fun t ht ↦ ?_⟩
  have hd₂ : DifferentiableWithinAt ℝ φ₂ unitInterval01 t :=
    (hcd₂.of_le (by simp)).differentiableOn one_ne_zero t ht
  have hd₁ : DifferentiableWithinAt ℝ φ₁ unitInterval01 (φ₂ t) :=
    (hcd₁.of_le (by simp)).differentiableOn one_ne_zero (φ₂ t) (hφ₂.mapsTo ht)
  have hcomp : HasDerivWithinAt (φ₁ ∘ φ₂)
      (derivWithin φ₁ unitInterval01 (φ₂ t) * derivWithin φ₂ unitInterval01 t)
      unitInterval01 t := by
    simpa [mul_comm] using hd₁.hasDerivWithinAt.scomp t hd₂.hasDerivWithinAt hφ₂.mapsTo
  rw [hcomp.derivWithin (uniqueDiffOn_unitInterval01 t ht)]
  exact mul_pos (hpos₁ (φ₂ t) (hφ₂.mapsTo ht)) (hpos₂ t ht)

/-- Closure of $\mathrm{Diff}_+(I)$ under inversion on $[0, 1]$. -/
theorem IsPosDiffeo01.exists_inv {φ : ℝ → ℝ} (hφ : IsPosDiffeo01 φ) :
    ∃ ψ : ℝ → ℝ, IsPosDiffeo01 ψ ∧
      (∀ t ∈ unitInterval01, ψ (φ t) = t) ∧
      (∀ s ∈ unitInterval01, φ (ψ s) = s) := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨hcd, h0, h1, hpos⟩
  have hbij := hφ.bijOn_unitInterval01
  let e_equiv : unitInterval01 ≃ unitInterval01 := hbij.equiv
  have he_cont : Continuous e_equiv :=
    hcd.continuousOn.mapsToRestrict hφ.mapsTo
  let : CompactSpace unitInterval01 := isCompact_iff_compactSpace.mp
    (by rw [unitInterval01_def]; exact isCompact_Icc)
  let e_homeo : unitInterval01 ≃ₜ unitInterval01 := he_cont.homeoOfEquivCompactToT2
  let ψ : ℝ → ℝ := fun s ↦ (e_homeo.symm ⟨clamp01 s, clamp01_mem_unitInterval01 s⟩ : ℝ)
  have hψ_mem : ∀ s, ψ s ∈ unitInterval01 := fun s ↦ (e_homeo.symm _).2
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (e_homeo.symm.continuous.comp
      (continuous_clamp01.subtype_mk clamp01_mem_unitInterval01))
  have hright : ∀ s ∈ unitInterval01, φ (ψ s) = s := by
    intro s hs
    have hsub : (⟨clamp01 s, clamp01_mem_unitInterval01 s⟩ : unitInterval01) = ⟨s, hs⟩ :=
      Subtype.ext (clamp01_eq_self hs)
    have h := congrArg Subtype.val (e_homeo.apply_symm_apply ⟨s, hs⟩)
    change (e_equiv (e_homeo.symm ⟨clamp01 s, clamp01_mem_unitInterval01 s⟩) : ℝ) = s
    rw [hsub]
    exact h
  have hleft : ∀ t ∈ unitInterval01, ψ (φ t) = t := by
    intro t ht
    exact hbij.injOn (hψ_mem (φ t)) ht (by rw [hright (φ t) (hφ.mapsTo ht)])
  have hψ0 : ψ 0 = 0 := by have h := hleft 0 zero_mem_unitInterval01; rwa [h0] at h
  have hψ1 : ψ 1 = 1 := by have h := hleft 1 one_mem_unitInterval01; rwa [h1] at h
  have hψ_hasDeriv : ∀ s₀ ∈ unitInterval01,
      HasDerivWithinAt ψ (derivWithin φ unitInterval01 (ψ s₀))⁻¹ unitInterval01 s₀ := by
    intro s₀ hs₀
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdφ : HasDerivWithinAt φ (derivWithin φ unitInterval01 (ψ s₀))
        unitInterval01 (ψ s₀) :=
      ((hcd.of_le (by simp)).differentiableOn one_ne_zero (ψ s₀)
        (hψ_mem s₀)).hasDerivWithinAt
    have hslope_φ : Tendsto (slope φ (ψ s₀))
        (𝓝[unitInterval01 \ {ψ s₀}] (ψ s₀))
        (𝓝 (derivWithin φ unitInterval01 (ψ s₀))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdφ
    have hψ_tendsto : Tendsto ψ (𝓝[unitInterval01 \ {s₀}] s₀)
        (𝓝[unitInterval01 \ {ψ s₀}] (ψ s₀)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hψ_cont.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ⟨hψ_mem s, fun h_eq ↦ hs.2 ?_⟩
      calc s = φ (ψ s) := (hright s hs.1).symm
        _ = φ (ψ s₀) := by rw [h_eq]
        _ = s₀ := hright s₀ hs₀
    have hcomp_slope : Tendsto (fun s ↦ (slope φ (ψ s₀) (ψ s))⁻¹)
        (𝓝[unitInterval01 \ {s₀}] s₀)
        (𝓝 (derivWithin φ unitInterval01 (ψ s₀))⁻¹) :=
      (hslope_φ.comp hψ_tendsto).inv₀ (hpos (ψ s₀) (hψ_mem s₀)).ne'
    refine hcomp_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field, hright s hs.1, hright s₀ hs₀, inv_div]
  have hψ_deriv : ∀ s₀ ∈ unitInterval01,
      derivWithin ψ unitInterval01 s₀ = (derivWithin φ unitInterval01 (ψ s₀))⁻¹ :=
    fun s₀ hs₀ ↦ (hψ_hasDeriv s₀ hs₀).derivWithin (uniqueDiffOn_unitInterval01 s₀ hs₀)
  have hψ_pos : ∀ s₀ ∈ unitInterval01, 0 < derivWithin ψ unitInterval01 s₀ := by
    intro s₀ hs₀
    rw [hψ_deriv s₀ hs₀]
    exact inv_pos.mpr (hpos (ψ s₀) (hψ_mem s₀))
  have hcd_dφ : ContDiffOn ℝ (⊤ : ℕ∞) (derivWithin φ unitInterval01) unitInterval01 :=
    ContDiffOn.derivWithin hcd uniqueDiffOn_unitInterval01 (by simp)
  have hψ_cd_nat : ∀ n : ℕ, ContDiffOn ℝ n ψ unitInterval01 := by
    intro n
    induction n with
    | zero => simpa using hψ_cont.continuousOn
    | succ n ih =>
      have hsucc : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) ψ unitInterval01 := by
        rw [contDiffOn_succ_iff_derivWithin uniqueDiffOn_unitInterval01]
        refine ⟨fun s hs ↦ (hψ_hasDeriv s hs).differentiableWithinAt, fun htop ↦ ?_, ?_⟩
        · simp at htop
        · have hd_cd : ContDiffOn ℝ n (fun s ↦ (derivWithin φ unitInterval01 (ψ s))⁻¹)
              unitInterval01 :=
            ((hcd_dφ.of_le (by simp)).comp ih (fun s _ ↦ hψ_mem s)).inv
              (fun s _ ↦ (hpos (ψ s) (hψ_mem s)).ne')
          exact hd_cd.congr (fun s hs ↦ hψ_deriv s hs)
      simpa using hsucc
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ unitInterval01 := contDiffOn_infty.mpr hψ_cd_nat
  exact ⟨ψ, isPosDiffeo01_iff.mpr ⟨hψ_cd, hψ0, hψ1, hψ_pos⟩, hleft, hright⟩

/-! ### Part 2: Reparametrisation Action on Immersions and SRVTs -/

/-- Velocity chain rule on $[0, 1]$ for $c \circ \varphi$ with $\varphi \in \mathrm{Diff}_+(I)$. -/
theorem derivWithin_comp_posDiffeo01 {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc : IsC1Immersion d c) (hφ : IsPosDiffeo01 φ)
    {t : ℝ} (ht : t ∈ unitInterval01) :
    derivWithin (c ∘ φ) unitInterval01 t =
      derivWithin φ unitInterval01 t • derivWithin c unitInterval01 (φ t) := by
  have hdφ : DifferentiableWithinAt ℝ φ unitInterval01 t :=
    ((isPosDiffeo01_iff.mp hφ).1.of_le (by simp)).differentiableOn one_ne_zero t ht
  have hdc : DifferentiableWithinAt ℝ c unitInterval01 (φ t) :=
    (isC1Immersion_iff.mp hc).1.differentiableOn one_ne_zero (φ t) (hφ.mapsTo ht)
  exact (hdc.hasDerivWithinAt.scomp t hdφ.hasDerivWithinAt hφ.mapsTo).derivWithin
    (uniqueDiffOn_unitInterval01 t ht)

/-- Reparametrisation by $\varphi \in \mathrm{Diff}_+(I)$ preserves $C^1$ immersions. -/
theorem IsC1Immersion.comp_posDiffeo01 {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc : IsC1Immersion d c) (hφ : IsPosDiffeo01 φ) :
    IsC1Immersion d (c ∘ φ) := by
  rcases isC1Immersion_iff.mp hc with ⟨hc1, hcnz⟩
  rcases isPosDiffeo01_iff.mp hφ with ⟨hφcd, _, _, hφpos⟩
  refine isC1Immersion_iff.mpr ⟨hc1.comp (hφcd.of_le (by simp)) hφ.mapsTo, fun t ht ↦ ?_⟩
  rw [derivWithin_comp_posDiffeo01 hc hφ ht]
  exact smul_ne_zero (hφpos t ht).ne' (hcnz (φ t) (hφ.mapsTo ht))

/-- Change of variables $\int_0^1 g(\varphi(t))\,\varphi'(t)\,dt = \int_0^1 g(u)\,du$ for
continuous $g$ on $[0, 1]$ and $\varphi \in \mathrm{Diff}_+(I)$. -/
private lemma integral_comp_posDiffeo01_mul_derivWithin {g : ℝ → ℝ}
    (hg : ContinuousOn g unitInterval01) {φ : ℝ → ℝ} (hφ : IsPosDiffeo01 φ) :
    (∫ t in (0 : ℝ)..1, g (φ t) * derivWithin φ unitInterval01 t) = ∫ u in (0 : ℝ)..1, g u := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨hφcd, h0, h1, _⟩
  let G : ℝ → ℝ := fun u ↦ g (clamp01 u)
  have hG_cont : Continuous G := hg.comp_continuous continuous_clamp01 clamp01_mem_unitInterval01
  let F : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, G s
  have hF_deriv : ∀ u, HasDerivAt F (G u) u := fun u ↦
    (hG_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hF_deriv u).differentiableAt,
      by rw [show deriv F = G from funext fun u ↦ (hF_deriv u).deriv]; exact hG_cont⟩
  have hcomp_c1 : ContDiffOn ℝ 1 (F ∘ φ) unitInterval01 :=
    hF_c1.contDiffOn.comp (hφcd.of_le (by simp)) (mapsTo_univ _ _)
  have hcomp_deriv : ∀ t ∈ unitInterval01,
      derivWithin (F ∘ φ) unitInterval01 t = g (φ t) * derivWithin φ unitInterval01 t := by
    intro t ht
    have hdφ : DifferentiableWithinAt ℝ φ unitInterval01 t :=
      (hφcd.of_le (by simp)).differentiableOn one_ne_zero t ht
    have hcomp := (hF_deriv (φ t)).comp_hasDerivWithinAt t hdφ.hasDerivWithinAt
    rw [hcomp.derivWithin (uniqueDiffOn_unitInterval01 t ht)]
    simp [G, clamp01_eq_self (hφ.mapsTo ht)]
  have h1_int : (∫ t in (0 : ℝ)..1, g (φ t) * derivWithin φ unitInterval01 t) =
      ∫ t in (0 : ℝ)..1, derivWithin (F ∘ φ) unitInterval01 t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_zero_one]
    exact fun t ht ↦ (hcomp_deriv t ht).symm
  rw [h1_int, integral_derivWithin_unitInterval01_eq_sub hcomp_c1 one_mem_unitInterval01]
  simp only [Function.comp_apply, h0, h1, F, intervalIntegral.integral_same, sub_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_zero_one]
  intro u hu
  simp [G, clamp01_eq_self hu]

/-- Arc length is invariant under reparametrisation by $\varphi \in \mathrm{Diff}_+(I)$. -/
theorem curveLength_comp_posDiffeo01 {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc : IsC1Immersion d c) (hφ : IsPosDiffeo01 φ) :
    curveLength (c ∘ φ) = curveLength c := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨_, _, _, hφpos⟩
  rw [curveLength_def, curveLength_def]
  have hcongr : (∫ t in (0 : ℝ)..1, ‖derivWithin (c ∘ φ) unitInterval01 t‖) =
      ∫ t in (0 : ℝ)..1,
        ‖derivWithin c unitInterval01 (φ t)‖ * derivWithin φ unitInterval01 t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_zero_one]
    intro t ht
    dsimp only
    rw [derivWithin_comp_posDiffeo01 hc hφ ht, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hφpos t ht), mul_comm]
  rw [hcongr]
  exact integral_comp_posDiffeo01_mul_derivWithin
    (continuous_norm.comp_continuousOn (continuousOn_derivWithin_of_isC1Immersion hc)) hφ

/-- Chain rule $Q(c \circ \varphi)(t) = \sqrt{\varphi'(t)}\,Q(c)(\varphi(t))$ on $[0, 1]$ for
$\varphi \in \mathrm{Diff}_+(I)$. -/
theorem srvt_comp_posDiffeo01 {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc : IsC1Immersion d c) (hφ : IsPosDiffeo01 φ)
    {t : ℝ} (ht : t ∈ unitInterval01) :
    srvt (c ∘ φ) t = Real.sqrt (derivWithin φ unitInterval01 t) • srvt c (φ t) := by
  have hpos : 0 < derivWithin φ unitInterval01 t := (isPosDiffeo01_iff.mp hφ).2.2.2 t ht
  rw [srvt_def, srvt_def, curveLength_comp_posDiffeo01 hc hφ,
    derivWithin_comp_posDiffeo01 hc hφ ht, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    Real.sqrt_mul hpos.le, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hsφ : Real.sqrt (derivWithin φ unitInterval01 t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  calc (Real.sqrt (curveLength c))⁻¹ *
        (Real.sqrt (derivWithin φ unitInterval01 t) *
          Real.sqrt ‖derivWithin c unitInterval01 (φ t)‖)⁻¹ *
          derivWithin φ unitInterval01 t
    _ = ((Real.sqrt (derivWithin φ unitInterval01 t)) ^ 2 *
          (Real.sqrt (derivWithin φ unitInterval01 t))⁻¹) *
          ((Real.sqrt (curveLength c))⁻¹ *
            (Real.sqrt ‖derivWithin c unitInterval01 (φ t)‖)⁻¹) := by
          rw [Real.sq_sqrt hpos.le]; ring
    _ = Real.sqrt (derivWithin φ unitInterval01 t) *
          (Real.sqrt (curveLength c))⁻¹ *
            (Real.sqrt ‖derivWithin c unitInterval01 (φ t)‖)⁻¹ := by
          field_simp [hsφ]

/-- Simultaneous reparametrisation by $\varphi \in \mathrm{Diff}_+(I)$ preserves `srvInner`. -/
theorem srvInner_comp_posDiffeo01 {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) (hφ : IsPosDiffeo01 φ) :
    srvInner (c₁ ∘ φ) (c₂ ∘ φ) = srvInner c₁ c₂ := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨_, _, _, hφpos⟩
  rw [srvInner_def, srvInner_def]
  have hcongr : (∫ t in (0 : ℝ)..1, ⟪srvt (c₁ ∘ φ) t, srvt (c₂ ∘ φ) t⟫_ℝ) =
      ∫ t in (0 : ℝ)..1, ⟪srvt c₁ (φ t), srvt c₂ (φ t)⟫_ℝ * derivWithin φ unitInterval01 t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_zero_one]
    intro t ht
    dsimp only
    rw [srvt_comp_posDiffeo01 hc₁ hφ ht, srvt_comp_posDiffeo01 hc₂ hφ ht,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (hφpos t ht).le, mul_comm]
  rw [hcongr]
  exact integral_comp_posDiffeo01_mul_derivWithin
    ((continuousOn_srvt hc₁).inner (continuousOn_srvt hc₂)) hφ

/-- Simultaneous reparametrisation invariance
$\mathrm{dist}(c_1 \circ \varphi, c_2 \circ \varphi) = \mathrm{dist}(c_1, c_2)$ for
$\varphi \in \mathrm{Diff}_+(I)$. -/
theorem srvDist_comp_posDiffeo01 {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) (hφ : IsPosDiffeo01 φ) :
    srvDist (c₁ ∘ φ) (c₂ ∘ φ) = srvDist c₁ c₂ := by
  rw [srvDist_def, srvDist_def, srvInner_comp_posDiffeo01 hc₁ hc₂ hφ]

/-! ### Part 3: Shape Space Pseudometric and Shape Geodesics -/

/-- Single-diffeomorphism reduction of the shape distance over $\mathrm{Diff}_+(I)$. -/
theorem shapeDistCurves_eq_sInf_single {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    shapeDistCurves c₁ c₂ =
      sInf {r : ℝ | ∃ φ : ℝ → ℝ, IsPosDiffeo01 φ ∧ r = srvDist (c₁ ∘ φ) c₂} := by
  rw [shapeDistCurves_def]
  congr 1
  ext r
  constructor
  · rintro ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    rcases hφ₂.exists_inv with ⟨ψ, hψ, hleft, _⟩
    refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, ?_⟩
    rw [← srvDist_comp_posDiffeo01 (hc₁.comp_posDiffeo01 (hφ₁.comp hψ)) hc₂ hφ₂]
    apply srvDist_congr _ (fun _ _ ↦ rfl)
    intro t ht
    simp [Function.comp_apply, hleft t ht]
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, id, hφ, isPosDiffeo01_id, rfl⟩

/-- Non-negativity of `shapeDistCurves`. -/
theorem shapeDistCurves_nonneg {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ shapeDistCurves c₁ c₂ := by
  rw [shapeDistCurves_def]
  apply Real.sInf_nonneg
  rintro r ⟨φ₁, φ₂, _, _, rfl⟩
  exact srvDist_nonneg _ _

/-- Upper bound `shapeDistCurves c₁ c₂ ≤ srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)` for
$\varphi_1, \varphi_2 \in \mathrm{Diff}_+(I)$. -/
theorem shapeDistCurves_le_srvDist {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsPosDiffeo01 φ₁) (hφ₂ : IsPosDiffeo01 φ₂) :
    shapeDistCurves c₁ c₂ ≤ srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂) := by
  rw [shapeDistCurves_def]
  apply csInf_le ⟨0, fun r hr ↦ by rcases hr with ⟨_, _, _, _, rfl⟩; exact srvDist_nonneg _ _⟩
  exact ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩

/-- Upper bound $\mathrm{dist}^{\mathcal{S}}(c_1, c_2) \le \pi$. -/
theorem shapeDistCurves_le_pi {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    shapeDistCurves c₁ c₂ ≤ Real.pi :=
  (shapeDistCurves_le_srvDist c₁ c₂ isPosDiffeo01_id isPosDiffeo01_id).trans (srvDist_le_pi _ _)

/-- Self shape distance of a $C^1$ immersion vanishes. -/
theorem shapeDistCurves_self {d : ℕ} {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsC1Immersion d c) : shapeDistCurves c c = 0 :=
  le_antisymm
    ((shapeDistCurves_le_srvDist c c isPosDiffeo01_id isPosDiffeo01_id).trans (srvDist_self hc).le)
    (shapeDistCurves_nonneg c c)

/-- Symmetry of `shapeDistCurves`. -/
theorem shapeDistCurves_comm {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    shapeDistCurves c₁ c₂ = shapeDistCurves c₂ c₁ := by
  rw [shapeDistCurves_def, shapeDistCurves_def]
  congr 1
  ext r
  constructor <;> (rintro ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩; exact ⟨φ₂, φ₁, hφ₂, hφ₁, srvDist_comm _ _⟩)

/-- Triangle inequality for `shapeDistCurves` on $C^1$ immersions. -/
theorem shapeDistCurves_triangle {d : ℕ} {c₁ c₂ c₃ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) (hc₃ : IsC1Immersion d c₃) :
    shapeDistCurves c₁ c₃ ≤ shapeDistCurves c₁ c₂ + shapeDistCurves c₂ c₃ := by
  rw [shapeDistCurves_eq_sInf_single hc₁ hc₂, shapeDistCurves_eq_sInf_single hc₂ hc₃]
  let S₁₂ := {r : ℝ | ∃ φ : ℝ → ℝ, IsPosDiffeo01 φ ∧ r = srvDist (c₁ ∘ φ) c₂}
  let S₂₃ := {r : ℝ | ∃ φ : ℝ → ℝ, IsPosDiffeo01 φ ∧ r = srvDist (c₂ ∘ φ) c₃}
  have hne₁₂ : S₁₂.Nonempty := ⟨srvDist (c₁ ∘ id) c₂, id, isPosDiffeo01_id, rfl⟩
  have hne₂₃ : S₂₃.Nonempty := ⟨srvDist (c₂ ∘ id) c₃, id, isPosDiffeo01_id, rfl⟩
  have h1 : ∀ r₁₂ ∈ S₁₂, shapeDistCurves c₁ c₃ - r₁₂ ≤ sInf S₂₃ := by
    rintro r₁₂ ⟨φ₁, hφ₁, rfl⟩
    refine le_csInf hne₂₃ ?_
    rintro r₂₃ ⟨φ₂, hφ₂, rfl⟩
    rw [sub_le_iff_le_add']
    calc shapeDistCurves c₁ c₃
      _ ≤ srvDist (c₁ ∘ (φ₁ ∘ φ₂)) (c₃ ∘ id) :=
          shapeDistCurves_le_srvDist c₁ c₃ (hφ₁.comp hφ₂) isPosDiffeo01_id
      _ = srvDist ((c₁ ∘ φ₁) ∘ φ₂) c₃ := rfl
      _ ≤ srvDist ((c₁ ∘ φ₁) ∘ φ₂) (c₂ ∘ φ₂) + srvDist (c₂ ∘ φ₂) c₃ :=
          srvDist_triangle ((hc₁.comp_posDiffeo01 hφ₁).comp_posDiffeo01 hφ₂)
            (hc₂.comp_posDiffeo01 hφ₂) hc₃
      _ = srvDist (c₁ ∘ φ₁) c₂ + srvDist (c₂ ∘ φ₂) c₃ := by
          rw [srvDist_comp_posDiffeo01 (hc₁.comp_posDiffeo01 hφ₁) hc₂ hφ₂]
  have h2 : shapeDistCurves c₁ c₃ - sInf S₂₃ ≤ sInf S₁₂ :=
    le_csInf hne₁₂ fun r₁₂ hr₁₂ ↦ by linarith [h1 r₁₂ hr₁₂]
  linarith

/-- Equivalence of curves on $[0, 1]$ up to orientation-preserving diffeomorphisms
$\mathrm{Diff}_+(I)$, positive scalings, and translations. -/
def ShapeEquiv {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ φ : ℝ → ℝ, IsPosDiffeo01 φ ∧ PreShapeEquiv (c₁ ∘ φ) c₂

/-- Definitional unfolding of `ShapeEquiv`. -/
theorem shapeEquiv_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    ShapeEquiv c₁ c₂ = (∃ φ : ℝ → ℝ, IsPosDiffeo01 φ ∧ PreShapeEquiv (c₁ ∘ φ) c₂) := by rfl

@[simp]
theorem shapeEquiv_iff {d : ℕ} {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} :
    ShapeEquiv c₁ c₂ ↔ ∃ φ : ℝ → ℝ, IsPosDiffeo01 φ ∧ PreShapeEquiv (c₁ ∘ φ) c₂ := by rfl

/-- Setoid on `ImmersionCurve d` induced by $\mathrm{Diff}_+(I) \times G$. -/
def shapeSetoid (d : ℕ) : Setoid (ImmersionCurve d) where
  r c₁ c₂ := ShapeEquiv c₁.1 c₂.1
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      exact ⟨id, isPosDiffeo01_id, preShapeEquiv_iff.mpr ⟨1, 0, one_pos, fun t _ ↦ by simp⟩⟩
    · rintro c₁ c₂ ⟨φ, hφ, hpre⟩
      rcases preShapeEquiv_iff.mp hpre with ⟨lam, b, hlam, h⟩
      rcases hφ.exists_inv with ⟨ψ, hψ, _, hright⟩
      refine ⟨ψ, hψ, preShapeEquiv_iff.mpr ⟨lam⁻¹, -(lam⁻¹ • b), inv_pos.mpr hlam, fun s hs ↦ ?_⟩⟩
      have h1 := h (ψ s) (hψ.mapsTo hs)
      simp only [Function.comp_apply, hright s hs] at h1
      rw [Function.comp_apply, h1, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
        add_neg_cancel_right]
    · rintro c₁ c₂ c₃ ⟨φ₁, hφ₁, hpre₁⟩ ⟨φ₂, hφ₂, hpre₂⟩
      rcases preShapeEquiv_iff.mp hpre₁ with ⟨lam₁, b₁, hlam₁, h₁⟩
      rcases preShapeEquiv_iff.mp hpre₂ with ⟨lam₂, b₂, hlam₂, h₂⟩
      refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂,
        preShapeEquiv_iff.mpr ⟨lam₂ * lam₁, lam₂ • b₁ + b₂, mul_pos hlam₂ hlam₁, fun t ht ↦ ?_⟩⟩
      rw [h₂ t ht, Function.comp_apply, h₁ (φ₂ t) (hφ₂.mapsTo ht), Function.comp_apply,
        Function.comp_apply, smul_add, smul_smul, add_assoc]
      rfl

@[simp]
theorem shapeSetoid_rel_iff {d : ℕ} {c₁ c₂ : ImmersionCurve d} :
    @HasEquiv.Equiv (ImmersionCurve d) (@instHasEquivOfSetoid _ (shapeSetoid d)) c₁ c₂ ↔
      ShapeEquiv c₁.1 c₂.1 := by
  rfl

/-- The shape space
$\mathcal{S}(I; \mathbb{R}^d) = \mathrm{Imm}(I; \mathbb{R}^d) / (\mathrm{Diff}_+(I) \times G)$. -/
abbrev ShapeSpace (d : ℕ) : Type :=
  Quotient (shapeSetoid d)

/-- Invariance of `shapeDistCurves` under `ShapeEquiv` on both arguments. -/
theorem shapeDistCurves_congr_shapeEquiv {d : ℕ} {c₁ c₁' c₂ c₂' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (heq₁ : ShapeEquiv c₁ c₁') (heq₂ : ShapeEquiv c₂ c₂') :
    shapeDistCurves c₁' c₂' = shapeDistCurves c₁ c₂ := by
  rcases shapeEquiv_iff.mp heq₁ with ⟨ψ₁, hψ₁, hpre₁⟩
  rcases shapeEquiv_iff.mp heq₂ with ⟨ψ₂, hψ₂, hpre₂⟩
  rcases hψ₁.exists_inv with ⟨ψ₁_inv, hψ₁_inv, _, hright₁⟩
  rcases hψ₂.exists_inv with ⟨ψ₂_inv, hψ₂_inv, _, hright₂⟩
  rw [shapeDistCurves_def, shapeDistCurves_def]
  congr 1
  ext r
  have hcomp_pre : ∀ {γ γ' : ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ},
      PreShapeEquiv γ γ' → IsPosDiffeo01 φ → PreShapeEquiv (γ ∘ φ) (γ' ∘ φ) := by
    intro γ γ' φ hpre hφ
    rcases preShapeEquiv_iff.mp hpre with ⟨lam, b, hlam, h⟩
    exact preShapeEquiv_iff.mpr ⟨lam, b, hlam, fun t ht ↦ h (φ t) (hφ.mapsTo ht)⟩
  constructor
  · rintro ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    refine ⟨ψ₁ ∘ φ₁, ψ₂ ∘ φ₂, hψ₁.comp hφ₁, hψ₂.comp hφ₂, ?_⟩
    exact srvDist_congr_preShapeEquiv (hc₁.comp_posDiffeo01 (hψ₁.comp hφ₁))
      (hc₂.comp_posDiffeo01 (hψ₂.comp hφ₂)) (hcomp_pre hpre₁ hφ₁) (hcomp_pre hpre₂ hφ₂)
  · rintro ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    refine ⟨ψ₁_inv ∘ φ₁, ψ₂_inv ∘ φ₂, hψ₁_inv.comp hφ₁, hψ₂_inv.comp hφ₂, ?_⟩
    have h1 := srvDist_congr_preShapeEquiv
      ((hc₁.comp_posDiffeo01 hψ₁).comp_posDiffeo01 (hψ₁_inv.comp hφ₁))
      ((hc₂.comp_posDiffeo01 hψ₂).comp_posDiffeo01 (hψ₂_inv.comp hφ₂))
      (hcomp_pre hpre₁ (hψ₁_inv.comp hφ₁))
      (hcomp_pre hpre₂ (hψ₂_inv.comp hφ₂))
    refine (srvDist_congr ?_ ?_).trans h1.symm
    · intro t ht
      simp [Function.comp_apply, hright₁ (φ₁ t) (hφ₁.mapsTo ht)]
    · intro t ht
      simp [Function.comp_apply, hright₂ (φ₂ t) (hφ₂.mapsTo ht)]

/-- Quotient shape distance $\mathrm{dist}^{\mathcal{S}}$ on `ShapeSpace d`. -/
def shapeDist {d : ℕ} : ShapeSpace d → ShapeSpace d → ℝ :=
  Quotient.lift₂ (fun c₁ c₂ : ImmersionCurve d ↦ shapeDistCurves c₁.1 c₂.1)
    fun c₁ c₂ _ _ h₁ h₂ ↦ (shapeDistCurves_congr_shapeEquiv c₁.2 c₂.2
      (shapeSetoid_rel_iff.mp h₁) (shapeSetoid_rel_iff.mp h₂)).symm

@[simp]
theorem shapeDist_mk {d : ℕ} (c₁ c₂ : ImmersionCurve d) :
    shapeDist (⟦c₁⟧ : ShapeSpace d) ⟦c₂⟧ = shapeDistCurves c₁.1 c₂.1 := by
  rfl

/-- Pseudometric space structure on the shape space
$\mathcal{S}(I; \mathbb{R}^d) = \mathrm{Imm}(I; \mathbb{R}^d) / (\mathrm{Diff}_+(I) \times G)$. -/
scoped instance instPseudoMetricSpaceShapeSpace (d : ℕ) : PseudoMetricSpace (ShapeSpace d) where
  dist := shapeDist
  dist_self := Quotient.ind fun c ↦ by rw [shapeDist_mk]; exact shapeDistCurves_self c.2
  dist_comm := Quotient.ind₂ fun c₁ c₂ ↦ by
    rw [shapeDist_mk, shapeDist_mk]
    exact shapeDistCurves_comm _ _
  dist_triangle := Quotient.ind₂ fun c₁ c₂ ↦ Quotient.ind fun c₃ ↦ by
    rw [shapeDist_mk, shapeDist_mk, shapeDist_mk]
    exact shapeDistCurves_triangle c₁.2 c₂.2 c₃.2

open scoped Papers.arxiv_2103_16537 in
@[simp]
theorem dist_shapeSpace_mk {d : ℕ} (c₁ c₂ : ImmersionCurve d) :
    dist (⟦c₁⟧ : ShapeSpace d) ⟦c₂⟧ = shapeDistCurves c₁.1 c₂.1 := by
  rfl

/-- Explicit shape geodesic curve representative when an optimal smooth reparametrisation
$\varphi_{\mathrm{opt}} \in \mathrm{Diff}_+(I)$ attains `shapeDistCurves c₁ c₂`. -/
def shapeGeodesicCurve {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ_opt : ℝ → ℝ) (τ : ℝ) : ℝ → EuclideanSpace ℝ (Fin d) :=
  invSrvt (fun t ↦
    slerpWeight (shapeDistCurves c₁ c₂) (1 - τ) •
      (Real.sqrt (derivWithin φ_opt unitInterval01 t) • srvt c₁ (φ_opt t)) +
    slerpWeight (shapeDistCurves c₁ c₂) τ • srvt c₂ t)

/-- Definitional unfolding of `shapeGeodesicCurve`. -/
theorem shapeGeodesicCurve_def {d : ℕ} (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (φ_opt : ℝ → ℝ) (τ : ℝ) :
    shapeGeodesicCurve c₁ c₂ φ_opt τ =
      invSrvt (fun t ↦
        slerpWeight (shapeDistCurves c₁ c₂) (1 - τ) •
          (Real.sqrt (derivWithin φ_opt unitInterval01 t) • srvt c₁ (φ_opt t)) +
        slerpWeight (shapeDistCurves c₁ c₂) τ • srvt c₂ t) := by rfl

/-- When $\varphi_{\mathrm{opt}} \in \mathrm{Diff}_+(I)$ attains `shapeDistCurves c₁ c₂`,
`shapeGeodesicCurve c₁ c₂ φ_opt τ` coincides on $[0, 1]$ with the pre-shape geodesic between
$c_1 \circ \varphi_{\mathrm{opt}}$ and $c_2$. -/
theorem shapeGeodesicCurve_eq_preShapeGeodesicCurve {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ_opt : ℝ → ℝ}
    (hc₁ : IsC1Immersion d c₁) (hφ : IsPosDiffeo01 φ_opt)
    (hopt : srvDist (c₁ ∘ φ_opt) c₂ = shapeDistCurves c₁ c₂) (τ : ℝ) :
    EqOn (shapeGeodesicCurve c₁ c₂ φ_opt τ)
      (preShapeGeodesicCurve (c₁ ∘ φ_opt) c₂ τ) unitInterval01 := by
  intro t ht
  have ht' := mem_unitInterval01_iff.mp ht
  rw [shapeGeodesicCurve_def, preShapeGeodesicCurve_def, invSrvt_def, invSrvt_def, hopt]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht'.1]
  intro s hs
  dsimp only
  have hsu : s ∈ unitInterval01 := mem_unitInterval01_iff.mpr ⟨hs.1, hs.2.trans ht'.2⟩
  rw [srvt_comp_posDiffeo01 hc₁ hφ hsu]

/-- When $\varphi_{\mathrm{opt}} \in \mathrm{Diff}_+(I)$ attains
$\mathrm{dist}^{\mathcal{S}}(c_1, c_2) < \pi$ and $Q(c_1) \circ \varphi_{\mathrm{opt}}$ is nowhere
negatively collinear with $Q(c_2)$ on $[0, 1]$, `shapeGeodesicCurve c₁ c₂ φ_opt` is a metric
geodesic of immersions in shape space. -/
theorem isC1Immersion_and_shapeDist_shapeGeodesicCurve {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ_opt : ℝ → ℝ}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hφ : IsPosDiffeo01 φ_opt)
    (hopt : srvDist (c₁ ∘ φ_opt) c₂ = shapeDistCurves c₁ c₂)
    (hdist : shapeDistCurves c₁ c₂ < Real.pi)
    (hncol : NonnegNoncollinearOn01 (fun t ↦ srvt c₁ (φ_opt t)) (srvt c₂))
    {τ : ℝ} (hτ : τ ∈ unitInterval01) :
    IsC1Immersion d (shapeGeodesicCurve c₁ c₂ φ_opt τ) ∧
      shapeDistCurves c₁ (shapeGeodesicCurve c₁ c₂ φ_opt τ) =
        τ * shapeDistCurves c₁ c₂ ∧
      shapeDistCurves (shapeGeodesicCurve c₁ c₂ φ_opt τ) c₂ =
        (1 - τ) * shapeDistCurves c₁ c₂ := by
  have hc₁φ : IsC1Immersion d (c₁ ∘ φ_opt) := hc₁.comp_posDiffeo01 hφ
  have hdist' : srvDist (c₁ ∘ φ_opt) c₂ < Real.pi := hopt.symm ▸ hdist
  have hncol' : NonnegNoncollinearOn01 (srvt (c₁ ∘ φ_opt)) (srvt c₂) := by
    rw [nonnegNoncollinearOn01_iff]
    intro t ht a ha b hb hab
    rw [srvt_comp_posDiffeo01 hc₁ hφ ht, smul_smul]
    have hspos : 0 < Real.sqrt (derivWithin φ_opt unitInterval01 t) :=
      Real.sqrt_pos.mpr ((isPosDiffeo01_iff.mp hφ).2.2.2 t ht)
    have hsum_pos : 0 < a * Real.sqrt (derivWithin φ_opt unitInterval01 t) + b := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hapos hspos) hb
    exact nonnegNoncollinearOn01_iff.mp hncol t ht _ (mul_nonneg ha hspos.le) b hb hsum_pos
  have heq := shapeGeodesicCurve_eq_preShapeGeodesicCurve hc₁ hφ hopt τ
  have himm_pre := (isC1Immersion_preShapeGeodesicCurve hc₁φ hc₂ hdist' hncol' hτ).1
  have himm : IsC1Immersion d (shapeGeodesicCurve c₁ c₂ φ_opt τ) := himm_pre.congr heq.symm
  have hleft_le : shapeDistCurves c₁ (shapeGeodesicCurve c₁ c₂ φ_opt τ) ≤
      τ * shapeDistCurves c₁ c₂ := by
    calc shapeDistCurves c₁ (shapeGeodesicCurve c₁ c₂ φ_opt τ)
      _ ≤ srvDist (c₁ ∘ φ_opt) (shapeGeodesicCurve c₁ c₂ φ_opt τ ∘ id) :=
          shapeDistCurves_le_srvDist c₁ _ hφ isPosDiffeo01_id
      _ = srvDist (c₁ ∘ φ_opt) (preShapeGeodesicCurve (c₁ ∘ φ_opt) c₂ τ) :=
          srvDist_congr (fun _ _ ↦ rfl) heq
      _ = τ * srvDist (c₁ ∘ φ_opt) c₂ :=
          srvDist_left_preShapeGeodesicCurve hc₁φ hc₂ hdist' hncol' hτ
      _ = τ * shapeDistCurves c₁ c₂ := by rw [hopt]
  have hright_le : shapeDistCurves (shapeGeodesicCurve c₁ c₂ φ_opt τ) c₂ ≤
      (1 - τ) * shapeDistCurves c₁ c₂ := by
    calc shapeDistCurves (shapeGeodesicCurve c₁ c₂ φ_opt τ) c₂
      _ ≤ srvDist (shapeGeodesicCurve c₁ c₂ φ_opt τ ∘ id) (c₂ ∘ id) :=
          shapeDistCurves_le_srvDist _ c₂ isPosDiffeo01_id isPosDiffeo01_id
      _ = srvDist (preShapeGeodesicCurve (c₁ ∘ φ_opt) c₂ τ) c₂ :=
          srvDist_congr heq (fun _ _ ↦ rfl)
      _ = (1 - τ) * srvDist (c₁ ∘ φ_opt) c₂ :=
          srvDist_right_preShapeGeodesicCurve hc₁φ hc₂ hdist' hncol' hτ
      _ = (1 - τ) * shapeDistCurves c₁ c₂ := by rw [hopt]
  have htri := shapeDistCurves_triangle hc₁ himm hc₂
  exact ⟨himm, by linarith, by linarith⟩

end Papers.arxiv_2103_16537
