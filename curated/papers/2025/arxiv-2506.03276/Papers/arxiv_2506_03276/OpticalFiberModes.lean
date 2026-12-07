module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Gopalakrishnan, Michael Neunteufel,
   "Guided modes of helical waveguides", arXiv:2506.03276 (v1),
   https://arxiv.org/abs/2506.03276v1, DOI: https://doi.org/10.1016/j.wavemoti.2025.103621.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03276.DimensionReduction
public import Papers.arxiv_2506_03276.LimitingCases
public import Papers.arxiv_2506_03276.StraightenedEigenproblem

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.PDE.Spectrum.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Full 3D-to-2D Reduction, Optical Fiber Model, and Coiled Eigenmode Non-Vacuity

This module completes the dimension-reduction theorem (`Theorem 4.2`) and formalizes the
step-index optical fiber model and coiled waveguide eigenmode existence results (Sections 4.2, 5.3,
5.4, 5.6, and the $V$-number discrepancy in Section 5.7) of Jay Gopalakrishnan and Michael
Neunteufel, *"Guided modes of helical waveguides"*, `arXiv:2506.03276v1`, under standard Lean
axioms:

1. **Full 3D-to-2D equivalence (Theorem 4.2)**: `cweakGrad_congr_ae`,
   `solvesStraightenedWeakEigenproblem_congr_ae`, `lift2DToHelix_comp_unbendingMap_ae`,
   `thm_2D_reduction` connecting `Solves2DWeakEigenproblem` directly to
   `SolvesHelicalWeakEigenproblem` via `lift2DToHelix`, and `thm_2D_reduction_of_index2D`.
2. **Step-index optical fiber and benchmark parameters** (Sections 5.3, 5.4, 5.7):
   `stepIndex2D`, `coiledCoreSet`, `coiledCladdingSet`, `coiledStepIndex`, `fiberVNumber`,
   `coiledStepIndex_2D_reduction_iff`, benchmark parameter identities, and the counterexample
   `fiberVNumber_pitch_sweep_ne` documenting the Section 5.7 $V$-number discrepancy.
3. **Coiled helical waveguide Dirichlet eigenmode non-vacuity**:
   `lift2DToHelix_not_ae_zero_of_ne_zero` and `exists_nonzero_coiled_waveguide_eigenmode`,
   yielding for every $a_{\mathrm{H}}, b_{\mathrm{H}} > 0$ a valid tubular waveguide, positive
   bounded $\hat z$-independent refractive index, and nonzero $\hat U \in H_0^1(\hat D)$
   simultaneously solving `Solves2DWeakEigenproblem` and (via `lift2DToHelix`)
   `SolvesHelicalWeakEigenproblem` with non-a.e.-zero 3D lift.

## Main declarations

- `Papers.arxiv_2506_03276.cweakGrad_congr_ae`,
  `Papers.arxiv_2506_03276.solvesStraightenedWeakEigenproblem_congr_ae`,
  `Papers.arxiv_2506_03276.lift2DToHelix_comp_unbendingMap_ae`,
  `Papers.arxiv_2506_03276.thm_2D_reduction`,
  `Papers.arxiv_2506_03276.thm_2D_reduction_of_index2D`.
- `Papers.arxiv_2506_03276.stepIndex2D`, `Papers.arxiv_2506_03276.coiledCoreSet`,
  `Papers.arxiv_2506_03276.coiledCladdingSet`, `Papers.arxiv_2506_03276.coiledStepIndex`,
  `Papers.arxiv_2506_03276.coiledStepIndex_2D_reduction_iff`,
  `Papers.arxiv_2506_03276.fiberVNumber`,
  `Papers.arxiv_2506_03276.fiberVNumber_pitch_sweep_ne`,
  `Papers.arxiv_2506_03276.toroidal_benchmark_eigenproblem_iff`.
- `Papers.arxiv_2506_03276.lift2DToHelix_not_ae_zero_of_ne_zero`,
  `Papers.arxiv_2506_03276.exists_nonzero_coiled_waveguide_eigenmode`.

## Source correspondence

- `the_text.tex` (`arXiv:2506.03276v1`):
  - Theorem 4.2 (`\label{thm:2D-reduction}`, lines 939–957):
    `cweakGrad_congr_ae`, `solvesStraightenedWeakEigenproblem_congr_ae`,
    `lift2DToHelix_comp_unbendingMap_ae`, `thm_2D_reduction`, `thm_2D_reduction_of_index2D`.
  - Sections 5.3, 5.4, 5.6 (`\label{ssec:optical-fiber}`,
    lines 1347–1416, 1646–1658): `stepIndex2D`, `coiledCoreSet`, `coiledCladdingSet`,
    `coiledStepIndex`, `coiledStepIndex_eq_core`, `coiledStepIndex_eq_cladding`,
    `isZIndependentOnCylinder_coiledStepIndex`, `coiledStepIndex_2D_reduction_iff`,
    `memLp_stepIndex2D_top`, `fiberVNumber`, `fiberVNumber_benchmark`,
    `cladding_radius_lt_inv_helixCurvature_benchmark`, `toroidal_benchmark_eigenproblem_iff`,
    `exists_nonzero_coiled_waveguide_eigenmode`.
  - Section 5.7 (`\label{ssec:pitch}`, lines 1731–1735): `fiberVNumber_pitch_sweep_ne`.

## Formalization Notes

- Section 5.7 (`the_text.tex`, line 1734, `arXiv:2506.03276v1`): states $V = 0.1 k r_0$ for
  $n_0 = \sqrt{0.1^2 + n_1^2}$, conflicting with `\eqref{eq:V-number}` (`V = r_0 k (n_0^2 - n_1^2)`,
  which evaluates to $0.01 k r_0$); see `fiberVNumber_pitch_sweep_ne`.
-/

public section

namespace Papers.arxiv_2506_03276

open Filter MeasureTheory Set TopologicalSpace Topology WithLp
open scoped Distributions ENNReal InnerProductSpace Matrix

/-! ### 1. Full 3D-to-2D Equivalence (Theorem 4.2) -/

/-- Almost-everywhere congruence of `cweakGrad` on `Ω`. -/
theorem cweakGrad_congr_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℂ} (h : u₁ =ᵐ[volume.restrict Ω] u₂) :
    cweakGrad Ω u₁ =ᵐ[volume.restrict Ω] cweakGrad Ω u₂ := by
  have hre : MeasureTheory.weakGradRe volume Ω u₁ =ᵐ[volume.restrict Ω]
      MeasureTheory.weakGradRe volume Ω u₂ := by
    rw [MeasureTheory.weakGradRe_def, MeasureTheory.weakGradRe_def]
    exact MeasureTheory.weakGrad_congr_ae (h.mono fun _ hx ↦ congrArg Complex.re hx)
  have him : MeasureTheory.weakGradIm volume Ω u₁ =ᵐ[volume.restrict Ω]
      MeasureTheory.weakGradIm volume Ω u₂ := by
    rw [MeasureTheory.weakGradIm_def, MeasureTheory.weakGradIm_def]
    exact MeasureTheory.weakGrad_congr_ae (h.mono fun _ hx ↦ congrArg Complex.im hx)
  filter_upwards [hre, him] with x hxre hxim
  ext i
  simp only [cweakGrad_apply, hxre, hxim]

/-- Almost-everywhere invariance of `SolvesStraightenedWeakEigenproblem` on
`straightCylinder R`. -/
theorem solvesStraightenedWeakEigenproblem_congr_ae {aH bH R k : ℝ} {nhat : Vec3 → ℝ} {β : ℝ}
    {Uhat₁ Uhat₂ : Vec3 → ℂ} (h : Uhat₁ =ᵐ[volume.restrict (straightCylinder R)] Uhat₂) :
    SolvesStraightenedWeakEigenproblem aH bH R k nhat β Uhat₁ ↔
      SolvesStraightenedWeakEigenproblem aH bH R k nhat β Uhat₂ := by
  have hg : cweakGrad (straightCylinder R) Uhat₁ =ᵐ[volume.restrict (straightCylinder R)]
      cweakGrad (straightCylinder R) Uhat₂ := cweakGrad_congr_ae h
  have hr : Uhat₁ =ᵐ[volume.restrict (straightCylinderSet R)] Uhat₂ :=
    coe_straightCylinder R ▸ h
  have hgr : cweakGrad (straightCylinder R) Uhat₁ =ᵐ[volume.restrict (straightCylinderSet R)]
      cweakGrad (straightCylinder R) Uhat₂ := coe_straightCylinder R ▸ hg
  have hsesq : ∀ Vhat : 𝓓(straightCylinder R, ℂ),
      straightenedSesqA aH bH R k nhat Uhat₁ Vhat =
        straightenedSesqA aH bH R k nhat Uhat₂ Vhat ∧
      straightenedSesqB aH bH R Uhat₁ Vhat = straightenedSesqB aH bH R Uhat₂ Vhat ∧
      straightenedSesqC aH bH R Uhat₁ Vhat = straightenedSesqC aH bH R Uhat₂ Vhat := by
    intro Vhat
    refine ⟨?_, ?_, ?_⟩
    · rw [straightenedSesqA_def, straightenedSesqA_def]
      congr 1
      · exact l2Inner_congr_ae (hgr.mono fun q hq ↦ by simp only [hq]) EventuallyEq.rfl
      · exact l2Inner_congr_ae (hr.mono fun q hq ↦ by simp only [hq]) EventuallyEq.rfl
    · rw [straightenedSesqB_def, straightenedSesqB_def]
      congr 1
      · congr 1
        exact l2Inner_congr_ae (hr.mono fun q hq ↦ by simp only [hq]) EventuallyEq.rfl
      · congr 1
        exact l2Inner_congr_ae (hgr.mono fun q hq ↦ by simp only [hq]) EventuallyEq.rfl
    · rw [straightenedSesqC_def, straightenedSesqC_def]
      exact l2Inner_congr_ae (hr.mono fun q hq ↦ by simp only [hq]) EventuallyEq.rfl
  rw [solvesStraightenedWeakEigenproblem_iff, solvesStraightenedWeakEigenproblem_iff]
  refine ⟨fun ⟨hm, heq⟩ ↦ ⟨hm.congr_ae h, fun Vhat ↦ ?_⟩,
      fun ⟨hm, heq⟩ ↦ ⟨hm.congr_ae h.symm, fun Vhat ↦ ?_⟩⟩
  · obtain ⟨hA, hB, hC⟩ := hsesq Vhat
    rw [← hA, ← hB, ← hC]; exact heq Vhat
  · obtain ⟨hA, hB, hC⟩ := hsesq Vhat
    rw [hA, hB, hC]; exact heq Vhat

/-- On `straightCylinder R`, pulling back `lift2DToHelix aH bH R Uhat` along `unbendingMap`
recovers `lift2DToCylinder Uhat` almost everywhere. -/
theorem lift2DToHelix_comp_unbendingMap_ae {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)) :
    (lift2DToHelix aH bH R Uhat) ∘ unbendingMap aH bH =ᵐ[volume.restrict (straightCylinder R)]
      lift2DToCylinder Uhat := by
  filter_upwards [ae_restrict_mem (straightCylinder R).isOpen.measurableSet] with q hq
  rw [Function.comp_apply, lift2DToHelix_apply,
    leftInvOn_unbendingInv ha hR hd (coe_straightCylinder R ▸ hq), lift2DToCylinder_apply]

/-- **Theorem 4.2 (2D eigenproblem for helical transverse modes)**: under longitudinal
$\hat z$-independence of $\hat n = n \circ \Phi$ and essential boundedness on $\hat D$,
$\hat U \in H_0^1(\hat D)$ and $\beta \in \mathbb{R}$ solve `Solves2DWeakEigenproblem` if and
only if $U = \hat U \circ \Phi^{-1}$ and $\beta$ solve `SolvesHelicalWeakEigenproblem` on $\Omega$.
-/
theorem thm_2D_reduction {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (k : ℝ) {n : Vec3 → ℝ} (hn_indep : IsZIndependentOnCylinder R (straightenedIndex aH bH n))
    (hn_bdd : MemLp (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) ∞
      (volume.restrict (crossSectionDisk R)))
    (β : ℝ) {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem aH bH R k
        (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) β Uhat ↔
      SolvesHelicalWeakEigenproblem (helicalWaveguide aH bH R ha hR hRκ) k n
        (arclengthPhase aH bH R) β (lift2DToHelix aH bH R Uhat) := by
  have hn_bdd' : MemLp (fun x ↦ straightenedIndex aH bH n (crossSectionEmbed x 0)) ∞
      (volume.restrict (crossSectionDisk R)) := by
    simpa only [straightenedIndex_apply] using hn_bdd
  have h2d_eq : Solves2DWeakEigenproblem aH bH R k
        (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) β Uhat ↔
      Solves2DWeakEigenproblem aH bH R k
        (fun x ↦ straightenedIndex aH bH n (crossSectionEmbed x 0)) β Uhat := by
    simp only [straightenedIndex_apply]
  rw [h2d_eq, solves2DWeakEigenproblem_iff_straightened ha hR hRκ k hn_indep hn_bdd' β hUhat,
    prop_straight_cyl_ewp ha hb hR hRκ hd k n β (lift2DToHelix aH bH R Uhat)]
  exact (solvesStraightenedWeakEigenproblem_congr_ae
    (lift2DToHelix_comp_unbendingMap_ae ha hR hd Uhat)).symm

/-- Variant of Theorem 4.2 for an essentially bounded 2D index profile $\hat n_{2\mathrm{D}} \in
L^\infty(\hat D)$ lifted via $n(p) = \hat n_{2\mathrm{D}}(\pi_{\hat D}(\Phi^{-1}(p)))$. -/
theorem thm_2D_reduction_of_index2D {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (k : ℝ) {n2D : Vec2 → ℝ} (hn_bdd : MemLp n2D ∞ (volume.restrict (crossSectionDisk R)))
    (β : ℝ) {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem aH bH R k n2D β Uhat ↔
      SolvesHelicalWeakEigenproblem (helicalWaveguide aH bH R ha hR hRκ) k
        (fun p ↦ n2D (crossSectionProj (unbendingInv aH bH R p)))
        (arclengthPhase aH bH R) β (lift2DToHelix aH bH R Uhat) := by
  let n : Vec3 → ℝ := fun p ↦ n2D (crossSectionProj (unbendingInv aH bH R p))
  have hn_indep : IsZIndependentOnCylinder R (straightenedIndex aH bH n) := by
    rw [isZIndependentOnCylinder_iff]
    intro q₁ q₂ hq₁ hq₂ h0 h1
    simp only [straightenedIndex_apply, n, leftInvOn_unbendingInv ha hR hd hq₁,
      leftInvOn_unbendingInv ha hR hd hq₂]
    have hproj : crossSectionProj q₁ = crossSectionProj q₂ := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hproj]
  have heq_on : ∀ x ∈ crossSectionDiskSet R,
      n (unbendingMap aH bH (crossSectionEmbed x 0)) = n2D x := fun x hx ↦ by
    simp only [n, leftInvOn_unbendingInv ha hR hd
      (crossSectionEmbed_mem_straightCylinderSet_iff.mpr hx), crossSectionProj_embed]
  have h2d_ae : (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) =ᵐ[
      volume.restrict (crossSectionDisk R)] n2D :=
    (ae_restrict_mem (crossSectionDisk R).isOpen.measurableSet).mono fun x hx ↦
      heq_on x (coe_crossSectionDisk R ▸ hx)
  have hn_bdd' : MemLp (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) ∞
      (volume.restrict (crossSectionDisk R)) := hn_bdd.ae_eq h2d_ae.symm
  have hcongr : Solves2DWeakEigenproblem aH bH R k n2D β Uhat ↔
      Solves2DWeakEigenproblem aH bH R k
        (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) β Uhat := by
    rw [solves2DWeakEigenproblem_iff, solves2DWeakEigenproblem_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun Vhat _ ↦ ?_
    have hA : sesqA2D aH bH R k n2D Uhat Vhat =
        sesqA2D aH bH R k (fun x ↦ n (unbendingMap aH bH (crossSectionEmbed x 0))) Uhat Vhat := by
      rw [sesqA2D_def, sesqA2D_def]; congr 1
      exact l2Inner_congr_ae ((ae_restrict_mem (isOpen_crossSectionDiskSet R).measurableSet).mono
        fun x hx ↦ by dsimp only; rw [heq_on x hx]) EventuallyEq.rfl
    rw [hA]
  exact hcongr.trans (thm_2D_reduction ha hb hR hRκ hd k hn_indep hn_bdd' β hUhat)

/-! ### 2. Step-Index Optical Fiber Model and Benchmarks (Sections 5.3, 5.4, 5.6, 5.7) -/

/-- Piecewise constant 2D step-index profile on `Vec2`: $n_0$ on $\hat x^2 + \hat y^2 < r_0^2$
and $n_1$ outside. -/
noncomputable def stepIndex2D (r0 n0 n1 : ℝ) (x : Vec2) : ℝ :=
  if x 0 ^ 2 + x 1 ^ 2 < r0 ^ 2 then n0 else n1

theorem stepIndex2D_def (r0 n0 n1 : ℝ) (x : Vec2) :
    stepIndex2D r0 n0 n1 x = if x 0 ^ 2 + x 1 ^ 2 < r0 ^ 2 then n0 else n1 := by rfl

/-- Evaluation of `stepIndex2D` inside `crossSectionDiskSet r0`. -/
theorem stepIndex2D_of_mem {r0 : ℝ} (n0 n1 : ℝ) {x : Vec2} (hx : x ∈ crossSectionDiskSet r0) :
    stepIndex2D r0 n0 n1 x = n0 := by
  rw [stepIndex2D_def]; split_ifs with h
  · rfl
  · exact False.elim (h (mem_crossSectionDiskSet_iff.mp hx))

/-- Evaluation of `stepIndex2D` outside `crossSectionDiskSet r0`. -/
theorem stepIndex2D_of_not_mem {r0 : ℝ} (n0 n1 : ℝ) {x : Vec2} (hx : x ∉ crossSectionDiskSet r0) :
    stepIndex2D r0 n0 n1 x = n1 := by
  rw [stepIndex2D_def]; split_ifs with h
  · exact False.elim (hx (mem_crossSectionDiskSet_iff.mpr h))
  · rfl

/-- `stepIndex2D` belongs to $L^\infty(\hat D)$ for all step-index parameters and radii $R$. -/
theorem memLp_stepIndex2D_top (r0 n0 n1 R : ℝ) :
    MemLp (stepIndex2D r0 n0 n1) ∞ (volume.restrict (crossSectionDisk R)) := by
  classical
  have hpw : stepIndex2D r0 n0 n1 = (crossSectionDiskSet r0).piecewise (fun _ ↦ n0) (fun _ ↦ n1) :=
    funext fun x ↦ by
      by_cases hx : x ∈ crossSectionDiskSet r0
      · rw [Set.piecewise_eq_of_mem _ _ _ hx, stepIndex2D_of_mem n0 n1 hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx, stepIndex2D_of_not_mem n0 n1 hx]
  have hmeas : Measurable (stepIndex2D r0 n0 n1) := hpw ▸
    Measurable.piecewise (isOpen_crossSectionDiskSet r0).measurableSet
      measurable_const measurable_const
  refine memLp_top_of_bound hmeas.aestronglyMeasurable (max |n0| |n1|)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [stepIndex2D_def, Real.norm_eq_abs]
  split_ifs; exacts [le_max_left |n0| |n1|, le_max_right |n0| |n1|]

/-- Intrinsic 3D core region $D_0$ of a coiled step-index optical fiber. -/
noncomputable def coiledCoreSet (aH bH r0 : ℝ) : Set Vec3 := helicalWaveguideSet aH bH r0

theorem coiledCoreSet_def (aH bH r0 : ℝ) :
    coiledCoreSet aH bH r0 = helicalWaveguideSet aH bH r0 := by rfl

/-- Intrinsic 3D cladding region $D_1 = \Omega \setminus D_0$ of a coiled step-index fiber. -/
noncomputable def coiledCladdingSet (aH bH R r0 : ℝ) : Set Vec3 :=
  helicalWaveguideSet aH bH R \ coiledCoreSet aH bH r0

theorem coiledCladdingSet_def (aH bH R r0 : ℝ) :
    coiledCladdingSet aH bH R r0 = helicalWaveguideSet aH bH R \ coiledCoreSet aH bH r0 := by rfl

private lemma helicalWaveguideSet_mono {r0 R : ℝ} (hr0R : r0 ≤ R) (aH bH : ℝ) :
    helicalWaveguideSet aH bH r0 ⊆ helicalWaveguideSet aH bH R := fun _ hp ↦ by
  rcases mem_helicalWaveguideSet_iff.mp hp with ⟨s, hs⟩
  obtain ⟨horth, hlt⟩ := mem_transverseDisk_iff.mp hs
  exact mem_helicalWaveguideSet_iff.mpr ⟨s, mem_transverseDisk_iff.mpr ⟨horth, hlt.trans_le hr0R⟩⟩

/-- For $r_0 \le R$, `coiledCoreSet` and `coiledCladdingSet` partition `helicalWaveguideSet`. -/
theorem coiledCoreSet_union_coiledCladdingSet {r0 R : ℝ} (hr0R : r0 ≤ R) (aH bH : ℝ) :
    coiledCoreSet aH bH r0 ∪ coiledCladdingSet aH bH R r0 = helicalWaveguideSet aH bH R :=
  Set.union_sdiff_cancel (helicalWaveguideSet_mono hr0R aH bH)

/-- `coiledCoreSet` and `coiledCladdingSet` are disjoint. -/
theorem disjoint_coiledCoreSet_coiledCladdingSet (aH bH R r0 : ℝ) :
    Disjoint (coiledCoreSet aH bH r0) (coiledCladdingSet aH bH R r0) :=
  disjoint_sdiff_self_right

/-- Physical refractive index $n = \hat n_{\mathrm{step}} \circ \pi_{\hat D} \circ \Phi^{-1}$. -/
noncomputable def coiledStepIndex (aH bH R r0 n0 n1 : ℝ) (p : Vec3) : ℝ :=
  stepIndex2D r0 n0 n1 (crossSectionProj (unbendingInv aH bH R p))

theorem coiledStepIndex_def (aH bH R r0 n0 n1 : ℝ) (p : Vec3) :
    coiledStepIndex aH bH R r0 n0 n1 p =
      stepIndex2D r0 n0 n1 (crossSectionProj (unbendingInv aH bH R p)) := by rfl

/-- On `coiledCoreSet` ($a_{\mathrm{H}} > 0$, $0 < r_0 \le R$, `PairwiseDisjointDisks`),
`coiledStepIndex` evaluates to $n_0$. -/
theorem coiledStepIndex_eq_core {aH bH R r0 : ℝ} (ha : 0 < aH) (hr0 : 0 < r0) (hr0R : r0 ≤ R)
    (hd : PairwiseDisjointDisks aH bH R) (n0 n1 : ℝ) {p : Vec3} (hp : p ∈ coiledCoreSet aH bH r0) :
    coiledStepIndex aH bH R r0 n0 n1 p = n0 := by
  rw [coiledCoreSet_def] at hp
  have hpR := helicalWaveguideSet_mono hr0R aH bH hp
  rcases mem_helicalWaveguideSet_iff.mp hp with ⟨s, hs⟩
  obtain ⟨horth, hlt⟩ := mem_transverseDisk_iff.mp hs
  have hS := arclengthPhase_eq_of_mem hd (mem_transverseDisk_iff.mpr ⟨horth, hlt.trans_le hr0R⟩)
  rw [coiledStepIndex_def]
  refine stepIndex2D_of_mem n0 n1 ?_
  rw [mem_crossSectionDiskSet_iff, crossSectionProj_zero, crossSectionProj_one,
    unbendingInv_norm_sq_eq ha hpR, hS]
  exact (sq_lt_sq₀ (norm_nonneg _) hr0.le).mpr hlt

/-- On `coiledCladdingSet` ($a_{\mathrm{H}} > 0$, $r_0 \ge 0$), `coiledStepIndex` evaluates to
$n_1$. -/
theorem coiledStepIndex_eq_cladding {aH bH R r0 : ℝ} (ha : 0 < aH) (hr0 : 0 ≤ r0) (n0 n1 : ℝ)
    {p : Vec3} (hp : p ∈ coiledCladdingSet aH bH R r0) :
    coiledStepIndex aH bH R r0 n0 n1 p = n1 := by
  rcases hp with ⟨hpR, hp_not_core⟩
  rw [coiledStepIndex_def]
  refine stepIndex2D_of_not_mem n0 n1 fun hmem ↦ hp_not_core ?_
  rw [mem_crossSectionDiskSet_iff, crossSectionProj_zero, crossSectionProj_one,
    unbendingInv_norm_sq_eq ha hpR] at hmem
  obtain ⟨horth, _⟩ := mem_transverseDisk_iff.mp (mem_transverseDisk_arclengthPhase hpR)
  exact mem_helicalWaveguideSet_iff.mpr ⟨arclengthPhase aH bH R p,
    mem_transverseDisk_iff.mpr ⟨horth, (sq_lt_sq₀ (norm_nonneg _) hr0).mp hmem⟩⟩

/-- On `straightCylinderSet R`, `straightenedIndex` of `coiledStepIndex` equals
`stepIndex2D ∘ crossSectionProj`. -/
theorem straightenedIndex_coiledStepIndex_eq {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) (r0 n0 n1 : ℝ) {q : Vec3}
    (hq : q ∈ straightCylinderSet R) :
    straightenedIndex aH bH (coiledStepIndex aH bH R r0 n0 n1) q =
      stepIndex2D r0 n0 n1 (crossSectionProj q) := by
  rw [straightenedIndex_apply, coiledStepIndex_def, leftInvOn_unbendingInv ha hR hd hq]

/-- Under $a_{\mathrm{H}} > 0$, $R > 0$, and `PairwiseDisjointDisks`, `straightenedIndex` of
`coiledStepIndex` is $\hat z$-independent on `straightCylinderSet R`. -/
theorem isZIndependentOnCylinder_coiledStepIndex {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hd : PairwiseDisjointDisks aH bH R) (r0 n0 n1 : ℝ) :
    IsZIndependentOnCylinder R (straightenedIndex aH bH (coiledStepIndex aH bH R r0 n0 n1)) := by
  rw [isZIndependentOnCylinder_iff]
  intro q₁ q₂ hq₁ hq₂ h0 h1
  rw [straightenedIndex_coiledStepIndex_eq ha hR hd r0 n0 n1 hq₁,
    straightenedIndex_coiledStepIndex_eq ha hR hd r0 n0 n1 hq₂]
  have hproj : crossSectionProj q₁ = crossSectionProj q₂ := by
    ext i; fin_cases i <;> simp [h0, h1]
  rw [hproj]

/-- Application of Theorem 4.2 to the step-index optical fiber `coiledStepIndex`. -/
theorem coiledStepIndex_2D_reduction_iff {aH bH R : ℝ} (ha : 0 < aH) (hb : 0 < bH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    (r0 n0 n1 k β : ℝ) {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)}
    (hUhat : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R)) :
    Solves2DWeakEigenproblem aH bH R k (stepIndex2D r0 n0 n1) β Uhat ↔
      SolvesHelicalWeakEigenproblem (helicalWaveguide aH bH R ha hR hRκ) k
        (coiledStepIndex aH bH R r0 n0 n1) (arclengthPhase aH bH R) β
        (lift2DToHelix aH bH R Uhat) :=
  thm_2D_reduction_of_index2D ha hb hR hRκ hd k (memLp_stepIndex2D_top r0 n0 n1 R) β hUhat

/-- Normalized frequency ($V$-number) $V = r_0 k (n_0^2 - n_1^2)$ of a step-index optical fiber. -/
def fiberVNumber (r0 k n0 n1 : ℝ) : ℝ := r0 * k * (n0 ^ 2 - n1 ^ 2)

theorem fiberVNumber_def (r0 k n0 n1 : ℝ) :
    fiberVNumber r0 k n0 n1 = r0 * k * (n0 ^ 2 - n1 ^ 2) := by rfl

/-- Benchmark $V$-number identity $V(1, 1, 4, 1) = 15$. -/
theorem fiberVNumber_benchmark : fiberVNumber 1 1 4 1 = 15 := by rw [fiberVNumber_def]; norm_num

/-- Unique determination of $n_0 = 4$ ($n_0 > 0$) from $V(1, 1, n_0, 1) = 15$. -/
theorem core_index_of_fiberVNumber_benchmark {n0 : ℝ} (hn0 : 0 < n0) :
    fiberVNumber 1 1 n0 1 = 15 ↔ n0 = 4 := by
  rw [fiberVNumber_def]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by subst h; norm_num⟩

/-- Erratum witness for Section 5.7 (`the_text.tex`, line 1734): with $r_0 = 12.5$, $n_1 = 1.52$,
$n_0 = \sqrt{0.1^2 + n_1^2}$, and $k = 2\pi / 1.064$, the paper's formula `fiberVNumber` gives
$0.01 k r_0 \neq 0.1 k r_0$. -/
theorem fiberVNumber_pitch_sweep_ne :
    let r0 : ℝ := 12.5
    let n1 : ℝ := 1.52
    let n0 : ℝ := √(0.1 ^ 2 + n1 ^ 2)
    let k : ℝ := 2 * Real.pi / 1.064
    fiberVNumber r0 k n0 n1 = 0.01 * k * r0 ∧ fiberVNumber r0 k n0 n1 ≠ 0.1 * k * r0 := by
  dsimp only
  have hsq : √(0.1 ^ 2 + (1.52 : ℝ) ^ 2) ^ 2 = 0.1 ^ 2 + 1.52 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hval : fiberVNumber 12.5 (2 * Real.pi / 1.064) √(0.1 ^ 2 + 1.52 ^ 2) 1.52 =
      0.01 * (2 * Real.pi / 1.064) * 12.5 := by
    rw [fiberVNumber_def, hsq]
    ring
  refine ⟨hval, fun hne ↦ ?_⟩
  rw [hval] at hne
  have hkpos : 0 < (2 * Real.pi / 1.064) * 12.5 := by positivity [Real.pi_pos]
  nlinarith

/-- Benchmark axial pitch $2\pi b_{\mathrm{H}} = 5$ at $b_{\mathrm{H}} = 5 / (2\pi)$. -/
theorem helixPitch_benchmark : helixPitch (5 / (2 * Real.pi)) = 5 := by
  rw [helixPitch_def]; field_simp [Real.pi_ne_zero]

/-- Curvature-radius admissibility $2.2 < \kappa(3, 5 / (2\pi))^{-1}$ for the coiled fiber. -/
theorem cladding_radius_lt_inv_helixCurvature_benchmark :
    (2.2 : ℝ) < (helixCurvature 3 (5 / (2 * Real.pi)))⁻¹ := by
  rw [helixCurvature_def, inv_div]; linarith [sq_nonneg (5 / (2 * Real.pi))]

/-- Curvature-radius admissibility $2.2 < \kappa(3, 0)^{-1} = 3$ for the toroidal fiber. -/
theorem cladding_radius_lt_inv_toroidal_curvature_benchmark :
    (2.2 : ℝ) < (helixCurvature 3 0)⁻¹ := by rw [helixCurvature_zero_right, inv_inv]; norm_num

/-- Equivalence of `Solves2DWeakEigenproblem` and `SolvesToroidalLinearEigenproblem` at the
toroidal benchmark fiber parameters ($r_0 = 1$, $r_1 = 2.2$, $a_{\mathrm{H}} = 3$,
$b_{\mathrm{H}} = 0$, $n_0 = 4$, $n_1 = 1$, $k = 1$). -/
theorem toroidal_benchmark_eigenproblem_iff (β : ℝ)
    (Uhat : TauCeti.W12Complex volume (crossSectionDisk 2.2)) :
    Solves2DWeakEigenproblem 3 0 2.2 1 (stepIndex2D 1 4 1) β Uhat ↔
      SolvesToroidalLinearEigenproblem 3 2.2 1 (stepIndex2D 1 4 1) β Uhat :=
  solves2DWeakEigenproblem_toroidal_iff (by norm_num) (by norm_num) 1 (stepIndex2D 1 4 1) β Uhat

/-! ### 3. Coiled Helical Waveguide Dirichlet Eigenmode Non-Vacuity -/

private noncomputable def crossSectionEmbedEquiv : WithLp 2 (Vec2 × ℝ) ≃ₗ[ℝ] Vec3 where
  toFun p := crossSectionEmbed p.fst p.snd
  map_add' p₁ p₂ := by ext i; fin_cases i <;> simp [crossSectionEmbed_def]
  map_smul' c p := by ext i; fin_cases i <;> simp [crossSectionEmbed_def]
  invFun q := toLp 2 (crossSectionProj q, q 2)
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext (by ext i; fin_cases i <;> simp) (by simp))
  right_inv q := by ext i; fin_cases i <;> simp

private noncomputable def crossSectionEmbedLIE : WithLp 2 (Vec2 × ℝ) ≃ₗᵢ[ℝ] Vec3 :=
  { crossSectionEmbedEquiv with
    norm_map' := fun p ↦ by
      change ‖crossSectionEmbed p.fst p.snd‖ = ‖p‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [crossSectionEmbed_def, norm_sq_vec3, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs] }

private noncomputable def cylinderMeasEquiv : (Vec2 × ℝ) ≃ᵐ Vec3 :=
  (MeasurableEquiv.toLp 2 (Vec2 × ℝ)).trans crossSectionEmbedLIE.toHomeomorph.toMeasurableEquiv

private lemma cylinderMeasEquiv_apply (p : Vec2 × ℝ) :
    cylinderMeasEquiv p = crossSectionEmbed p.1 p.2 := rfl

private lemma measurePreserving_cylinderMeasEquiv :
    MeasurePreserving cylinderMeasEquiv (volume.prod volume) volume :=
  crossSectionEmbedLIE.measurePreserving.comp (WithLp.volume_preserving_toLp Vec2 ℝ)

/-- Any nonzero 2D Sobolev mode $\hat U \in H^1(\hat D)$ lifts via `lift2DToHelix` to a 3D field
on $\Omega$ that is not almost everywhere zero ($a_{\mathrm{H}} > 0$, $0 < R < \kappa^{-1}$,
`PairwiseDisjointDisks aH bH R`). -/
theorem lift2DToHelix_not_ae_zero_of_ne_zero {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) (hd : PairwiseDisjointDisks aH bH R)
    {Uhat : TauCeti.W12Complex volume (crossSectionDisk R)} (hUhat : Uhat ≠ 0) :
    ¬ (lift2DToHelix aH bH R Uhat =ᵐ[volume.restrict (helicalWaveguideSet aH bH R)] 0) := by
  intro hae
  let valL := TauCeti.W12Complex.valueL (mu := volume) (Omega := crossSectionDisk R)
  have hval_ne : TauCeti.W12Complex.value Uhat ≠ 0 := fun hv ↦
    hUhat (TauCeti.W12Complex.ext_value (hv.trans (map_zero valL).symm))
  have hnot_ae_disk :
      ¬ (⇑(TauCeti.W12Complex.value Uhat) =ᵐ[volume.restrict (crossSectionDisk R)] 0) :=
    fun h0 ↦ hval_ne (Lp.ext (h0.trans (Lp.coeFn_zero ℂ 2 _).symm))
  have hdisk_lint_ne :
      (∫⁻ x in crossSectionDiskSet R, ‖TauCeti.W12Complex.value Uhat x‖ₑ) ≠ 0 := by
    rw [← coe_crossSectionDisk R]
    intro hlint
    exact hnot_ae_disk (((lintegral_eq_zero_iff'
      (Lp.aestronglyMeasurable (TauCeti.W12Complex.value Uhat)).eNorm).mp hlint).mono
      fun x hx ↦ eNorm_eq_zero.mp hx)
  let S : Set (Vec2 × ℝ) := crossSectionDiskSet R ×ˢ Ioo (0 : ℝ) 1
  let C₁ : Set Vec3 := cylinderMeasEquiv '' S
  have hC₁_sub : C₁ ⊆ straightCylinderSet R := by
    rintro _ ⟨⟨x, z⟩, ⟨hx, _⟩, rfl⟩
    rw [cylinderMeasEquiv_apply, mem_straightCylinderSet_iff, crossSectionEmbed_zero,
      crossSectionEmbed_one]
    exact mem_crossSectionDiskSet_iff.mp hx
  have hslab_pos : (∫⁻ q in C₁, ‖lift2DToCylinder Uhat q‖ₑ) ≠ 0 := by
    rw [← measurePreserving_cylinderMeasEquiv.setLIntegral_comp_emb
      cylinderMeasEquiv.measurableEmbedding (fun q ↦ ‖lift2DToCylinder Uhat q‖ₑ) S]
    have heq_fn : (fun p : Vec2 × ℝ ↦ ‖lift2DToCylinder Uhat (cylinderMeasEquiv p)‖ₑ) =
        fun p ↦ ‖TauCeti.W12Complex.value Uhat p.1‖ₑ * (1 : ℝ≥0∞) := by
      ext ⟨x, z⟩; rw [cylinderMeasEquiv_apply]; simp
    have hmeas_u : AEMeasurable (fun x ↦ ‖TauCeti.W12Complex.value Uhat x‖ₑ)
        (volume.restrict (crossSectionDiskSet R)) := by
      rw [← coe_crossSectionDisk R]
      exact (Lp.aestronglyMeasurable (TauCeti.W12Complex.value Uhat)).eNorm
    rw [heq_fn, ← Measure.prod_restrict, lintegral_prod_mul hmeas_u aemeasurable_const,
      setLIntegral_one, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    exact hdisk_lint_ne
  have hhelix_zero :
      (∫⁻ p in helicalWaveguideSet aH bH R, ‖lift2DToHelix aH bH R Uhat p‖ₑ) = 0 := by
    have h0 : (fun p ↦ ‖lift2DToHelix aH bH R Uhat p‖ₑ)
        =ᵐ[volume.restrict (helicalWaveguideSet aH bH R)] 0 :=
      hae.mono fun p hp ↦ by
        change ‖lift2DToHelix aH bH R Uhat p‖ₑ = 0
        have hp' : lift2DToHelix aH bH R Uhat p = 0 := hp
        rw [hp', eNorm_zero]
    simpa using lintegral_congr_ae h0
  have hκ := helixCurvature_pos ha bH
  have hc_pos : 0 < 1 - R * helixCurvature aH bH := by
    have hm := mul_lt_mul_of_pos_right hRκ hκ
    rw [inv_mul_cancel₀ hκ.ne'] at hm; linarith
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_straightCylinderSet R).measurableSet
    (fun q _ ↦
      (((contDiff_unbendingMap aH bH).differentiable (by simp)) q).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_unbendingMap_iff ha bH hR).mpr hd)
    (fun p ↦ ‖lift2DToHelix aH bH R Uhat p‖ₑ)
  rw [unbendingMap_straightCylinderSet ha bH hR, hhelix_zero] at hjac
  have hle : ENNReal.ofReal (1 - R * helixCurvature aH bH) *
      (∫⁻ q in C₁, ‖lift2DToCylinder Uhat q‖ₑ) ≤ 0 := by
    calc
      ENNReal.ofReal (1 - R * helixCurvature aH bH) *
          (∫⁻ q in C₁, ‖lift2DToCylinder Uhat q‖ₑ)
          = ∫⁻ q in C₁, ENNReal.ofReal (1 - R * helixCurvature aH bH) *
              ‖lift2DToCylinder Uhat q‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ q in straightCylinderSet R, ENNReal.ofReal (1 - R * helixCurvature aH bH) *
            ‖lift2DToCylinder Uhat q‖ₑ := lintegral_mono_set hC₁_sub
      _ ≤ ∫⁻ q in straightCylinderSet R,
            ENNReal.ofReal |(fderiv ℝ (unbendingMap aH bH) q).det| *
              ‖lift2DToHelix aH bH R Uhat (unbendingMap aH bH q)‖ₑ := by
        refine lintegral_mono_ae
          ((ae_restrict_mem (isOpen_straightCylinderSet R).measurableSet).mono fun q hq ↦ ?_)
        have hdet : 1 - R * helixCurvature aH bH ≤ |(fderiv ℝ (unbendingMap aH bH) q).det| := by
          rw [← jacobianFactor_eq_abs_fderiv_det]
          exact (jacobianFactor_lower_bound ha hR hRκ hq).le
        have hval : lift2DToHelix aH bH R Uhat (unbendingMap aH bH q) =
            lift2DToCylinder Uhat q := by
          rw [lift2DToHelix_apply, leftInvOn_unbendingInv ha hR hd hq, lift2DToCylinder_apply]
        rw [hval]; gcongr
      _ = 0 := hjac.symm
  rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle) with hc0 | hs0
  · exact (not_le_of_gt hc_pos) (ENNReal.ofReal_eq_zero.mp hc0)
  · exact hslab_pos hs0

private noncomputable def coiledPrincipalMatrix (aH bH : ℝ) (x : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobianFactor2D aH bH x • reducedMetricMatrix2D aH bH x

private lemma isSymm_coiledPrincipalMatrix (aH bH : ℝ) (x : Vec2) :
    (coiledPrincipalMatrix aH bH x).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [coiledPrincipalMatrix, reducedMetricMatrix2D_def]

private lemma jacobianFactor2D_bounds_on_disk {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) {x : Vec2} (hx : x ∈ crossSectionDiskSet R) :
    1 - R * helixCurvature aH bH < jacobianFactor2D aH bH x ∧
      jacobianFactor2D aH bH x < 1 + R * helixCurvature aH bH := by
  have hκ := helixCurvature_pos ha bH
  have hmul := mul_lt_mul_of_pos_right (abs_zero_lt_of_mem_crossSectionDiskSet hR hx) hκ
  have hpos : 0 < 1 - x 0 * helixCurvature aH bH := by
    have hRκ_lt : R * helixCurvature aH bH < 1 := by
      simpa [inv_mul_cancel₀ hκ.ne'] using mul_lt_mul_of_pos_right hRκ hκ
    have hle := mul_le_mul_of_nonneg_right (le_abs_self (x 0)) hκ.le
    linarith
  have hneg := mul_le_mul_of_nonneg_right (neg_abs_le (x 0)) hκ.le
  have hle := mul_le_mul_of_nonneg_right (le_abs_self (x 0)) hκ.le
  rw [jacobianFactor2D_def, abs_of_pos hpos]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_jacobianFactor2D (aH bH : ℝ) : Continuous (jacobianFactor2D aH bH) := by
  rw [funext (jacobianFactor2D_def aH bH)]
  exact (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).mul continuous_const)).abs

private lemma coiledPrincipalMatrix_eq {aH bH : ℝ} {x : Vec2}
    (hJ : jacobianFactor2D aH bH x ≠ 0) :
    coiledPrincipalMatrix aH bH x =
      let J := jacobianFactor2D aH bH x
      let τ := helixTorsion aH bH
      Matrix.of ![![J + J⁻¹ * τ ^ 2 * x 1 ^ 2, -(J⁻¹ * τ ^ 2 * x 0 * x 1)],
        ![-(J⁻¹ * τ ^ 2 * x 0 * x 1), J + J⁻¹ * τ ^ 2 * x 0 ^ 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coiledPrincipalMatrix, reducedMetricMatrix2D_def] <;> field_simp [hJ]

private lemma aestronglyMeasurable_coiledPrincipalMatrix {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) :
    AEStronglyMeasurable (coiledPrincipalMatrix aH bH) (volume.restrict (crossSectionDisk R)) := by
  have hκ := helixCurvature_pos ha bH
  have hc_pos : 0 < 1 - R * helixCurvature aH bH := by
    have hm := mul_lt_mul_of_pos_right hRκ hκ
    rw [inv_mul_cancel₀ hκ.ne'] at hm; linarith
  have hJ := (continuous_jacobianFactor2D aH bH).continuousOn (s := (crossSectionDisk R : Set Vec2))
  have hinv := hJ.inv₀ fun x hx ↦
    (hc_pos.trans (jacobianFactor2D_bounds_on_disk ha hR hRκ (coe_crossSectionDisk R ▸ hx)).1).ne'
  have hc0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    (s := (crossSectionDisk R : Set Vec2))
  have hc1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn
    (s := (crossSectionDisk R : Set Vec2))
  have hcont : ContinuousOn (coiledPrincipalMatrix aH bH) (crossSectionDisk R : Set Vec2) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      coiledPrincipalMatrix, reducedMetricMatrix2D_def, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    · exact hJ.mul ((hinv.pow 2).mul ((hJ.pow 2).add (continuousOn_const.mul (hc1.pow 2))))
    · exact hJ.mul ((hinv.pow 2).mul (((continuousOn_const.mul hc0).mul hc1).neg))
    · exact hJ.mul ((hinv.pow 2).mul (((continuousOn_const.mul hc0).mul hc1).neg))
    · exact hJ.mul ((hinv.pow 2).mul ((hJ.pow 2).add (continuousOn_const.mul (hc0.pow 2))))
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
  exact hcont.aestronglyMeasurable (crossSectionDisk R).isOpen.measurableSet

private lemma uniformlyEllipticOn_coiledPrincipalMatrix {aH bH R : ℝ} (ha : 0 < aH) (hR : 0 < R)
    (hRκ : R < (helixCurvature aH bH)⁻¹) :
    ∃ Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (crossSectionDisk R : Set Vec2)
      (coiledPrincipalMatrix aH bH) (1 - R * helixCurvature aH bH) Lam := by
  let κ := helixCurvature aH bH
  let τ := helixTorsion aH bH
  let c_lo := 1 - R * κ
  let M := (1 + R * κ) + c_lo⁻¹ * τ ^ 2 * R ^ 2
  have hκ := helixCurvature_pos ha bH
  have hc_lo : 0 < c_lo := by
    have hm := mul_lt_mul_of_pos_right hRκ hκ
    rw [inv_mul_cancel₀ hκ.ne'] at hm; dsimp [c_lo]; linarith
  refine ⟨max c_lo (4 * M), TauCeti.PDE.UniformlyEllipticOn.of_bounds hc_lo (le_max_left _ _)
    (fun {x} hx ξ ↦ ?_) (fun {x} hx η ξ ↦ ?_)⟩
  · obtain ⟨hlo, _⟩ := jacobianFactor2D_bounds_on_disk ha hR hRκ (coe_crossSectionDisk R ▸ hx)
    have hJ_pos := hc_lo.trans hlo
    rw [Matrix.toQuadraticForm'_apply, coiledPrincipalMatrix_eq hJ_pos.ne']
    have hquad : ξ ⬝ᵥ (Matrix.of
          ![![jacobianFactor2D aH bH x + (jacobianFactor2D aH bH x)⁻¹ * τ ^ 2 * x 1 ^ 2,
              -((jacobianFactor2D aH bH x)⁻¹ * τ ^ 2 * x 0 * x 1)],
            ![-((jacobianFactor2D aH bH x)⁻¹ * τ ^ 2 * x 0 * x 1),
              jacobianFactor2D aH bH x + (jacobianFactor2D aH bH x)⁻¹ * τ ^ 2 * x 0 ^ 2]] *ᵥ ξ) =
        jacobianFactor2D aH bH x * (ξ 0 ^ 2 + ξ 1 ^ 2) +
          (jacobianFactor2D aH bH x)⁻¹ * (τ * (x 1 * ξ 0 - x 0 * ξ 1)) ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, τ]; ring
    have hnorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hnonneg : 0 ≤ (jacobianFactor2D aH bH x)⁻¹ * (τ * (x 1 * ξ 0 - x 0 * ξ 1)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hJ_pos.le) (sq_nonneg _)
    rw [hquad, hnorm]; nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  · have hx' : x ∈ crossSectionDiskSet R := coe_crossSectionDisk R ▸ hx
    obtain ⟨hlo, hhi⟩ := jacobianFactor2D_bounds_on_disk ha hR hRκ hx'
    have hJ_pos := hc_lo.trans hlo
    have hinv_le := (inv_le_inv₀ hJ_pos hc_lo).mpr hlo.le
    have hx0 := (abs_zero_lt_of_mem_crossSectionDiskSet hR hx').le
    have hx1 := (abs_one_lt_of_mem_crossSectionDiskSet hR hx').le
    have hx0_sq : x 0 ^ 2 ≤ R ^ 2 := by rw [← sq_abs (x 0)]; nlinarith [abs_nonneg (x 0)]
    have hx1_sq : x 1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs (x 1)]; nlinarith [abs_nonneg (x 1)]
    have hx01 : |x 0| * |x 1| ≤ R ^ 2 := by nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    have hdiag : ∀ y : ℝ, y ^ 2 ≤ R ^ 2 →
        |jacobianFactor2D aH bH x + (jacobianFactor2D aH bH x)⁻¹ * τ ^ 2 * y ^ 2| ≤ M :=
      fun y hy ↦ by
        rw [abs_of_nonneg (by positivity)]
        have hp := mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg τ)) hy (sq_nonneg _)
          (by positivity)
        dsimp [M, κ, τ]; linarith
    have hoff : |-((jacobianFactor2D aH bH x)⁻¹ * τ ^ 2 * x 0 * x 1)| ≤ M := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hJ_pos),
        abs_of_nonneg (sq_nonneg _), mul_assoc ((jacobianFactor2D aH bH x)⁻¹ * _)]
      have hp := mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg τ)) hx01 (by positivity)
        (by positivity)
      dsimp [M, κ, τ]; linarith
    have hentry : ∀ i j : Fin 2, |coiledPrincipalMatrix aH bH x i j| ≤ M := fun i j ↦ by
      rw [coiledPrincipalMatrix_eq hJ_pos.ne']
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      · exact hdiag (x 1) hx1_sq
      · exact hoff
      · exact hoff
      · exact hdiag (x 0) hx0_sq
    have hsum : ∑ i, ∑ j, |coiledPrincipalMatrix aH bH x i j| ≤ 4 * M := by
      simp only [Fin.sum_univ_two]
      linarith [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
    have hop :
        ‖TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)‖ ≤ max c_lo (4 * M) :=
      ((TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _).trans hsum).trans (le_max_right _ _)
    have hbl := (TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)).le_opNorm₂ η ξ
    rw [TauCeti.PDE.matrixBilinearForm_apply, Real.norm_eq_abs] at hbl
    exact hbl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hop (norm_nonneg η)) (norm_nonneg ξ))

private lemma crossSectionDisk_subset_ball {R : ℝ} (hR : 0 < R) :
    (crossSectionDisk R : Set Vec2) ⊆ Metric.ball (0 : Vec2) R := fun x hx ↦ by
  rw [Metric.mem_ball, dist_zero_right]
  have hx' : x 0 ^ 2 + x 1 ^ 2 < R ^ 2 := mem_crossSectionDisk_iff.mp hx
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact (sq_lt_sq₀ (norm_nonneg x) hR.le).mp (hnorm ▸ hx')

private lemma inner_smul_realMatMulCVec (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (gU gVRe gVIm : Vec2) :
    ⟪realVecToCVec gVRe + Complex.I • realVecToCVec gVIm,
      (c : ℂ) • realMatMulCVec A (realVecToCVec gU)⟫_ℂ =
      ((TauCeti.PDE.matrixBilinearForm (c • A) gVRe gU : ℝ) : ℂ) -
        Complex.I * ((TauCeti.PDE.matrixBilinearForm (c • A) gVIm gU : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.matrixBilinearForm_apply]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, realVecToCVec_apply,
    realMatMulCVec_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma solves2DWeakEigenproblem_of_dirichletEigenmode {aH bH R lam1 : ℝ} (ha : 0 < aH)
    (hR : 0 < R) (hRκ : R < (helixCurvature aH bH)⁻¹) (hc_lo : 0 < 1 - R * helixCurvature aH bH)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (coiledPrincipalMatrix aH bH x)
      ((0 : Vec2 → Vec2) x) ((0 : Vec2 → ℝ) x)) ∞ (volume.restrict (crossSectionDisk R)))
    (hlam1_pos : 0 < lam1) (u₀ : TauCeti.W1p0 volume (crossSectionDisk R) 2)
    (heig : ∀ v : TauCeti.W1p0 volume (crossSectionDisk R) 2,
      TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0
        (u₀ : TauCeti.W1p volume (crossSectionDisk R) 2)
        (v : TauCeti.W1p volume (crossSectionDisk R) 2) =
      lam1 * ∫ x in crossSectionDisk R,
        TauCeti.W1p.value (u₀ : TauCeti.W1p volume (crossSectionDisk R) 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume (crossSectionDisk R) 2) x) :
    Solves2DWeakEigenproblem aH bH R (√lam1)
      (fun x ↦ (√(max (jacobianFactor2D aH bH x) (1 - R * helixCurvature aH bH)))⁻¹) 0
      (TauCeti.W12Complex.mk (u₀ : TauCeti.W1p volume (crossSectionDisk R) 2) 0) := by
  let U0 : TauCeti.W1p volume (crossSectionDisk R) 2 := u₀
  let Uhat := TauCeti.W12Complex.mk U0 0
  let n2D : Vec2 → ℝ := fun x ↦ (√(max (jacobianFactor2D aH bH x) (1 - R * helixCurvature aH bH)))⁻¹
  rw [solves2DWeakEigenproblem_iff]
  refine ⟨(TauCeti.mem_w12ZeroSubmodule_iff Uhat).mpr ⟨u₀.2, Submodule.zero_mem _⟩,
    fun Vhat hVhat ↦ ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, zero_pow two_ne_zero, add_zero]
  obtain ⟨hvRe, hvIm⟩ := (TauCeti.mem_w12ZeroSubmodule_iff Vhat).mp hVhat
  let vRe : TauCeti.W1p0 volume (crossSectionDisk R) 2 := ⟨Vhat.re, hvRe⟩
  let vIm : TauCeti.W1p0 volume (crossSectionDisk R) 2 := ⟨Vhat.im, hvIm⟩
  have hgradIm0 : ⇑(TauCeti.W12Complex.gradIm Uhat) =ᵐ[volume.restrict (crossSectionDisk R)] 0 := by
    have hg0 : TauCeti.W12Complex.gradIm Uhat = 0 := by
      rw [TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.im_mk,
        ← TauCeti.W1p.gradientL_apply, map_zero]
    exact hg0 ▸ Lp.coeFn_zero _ 2 _
  have hvalIm0 : ⇑(TauCeti.W1p.value Uhat.im) =ᵐ[volume.restrict (crossSectionDisk R)] 0 := by
    have hv0 : TauCeti.W1p.value Uhat.im = 0 := by
      rw [TauCeti.W12Complex.im_mk, ← TauCeti.W1p.valueL_apply, map_zero]
    exact hv0 ▸ Lp.coeFn_zero _ 2 _
  have hstiff_int_r : ∀ v : TauCeti.W1p volume (crossSectionDisk R) 2,
      Integrable (fun x ↦ TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)
        (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient U0 x))
        (volume.restrict (crossSectionDisk R)) := fun v ↦ by
    simpa using TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff U0 v
  have hmass_int_r : ∀ v : TauCeti.W1p volume (crossSectionDisk R) 2,
      Integrable (fun x ↦ lam1 * (TauCeti.W1p.value U0 x * TauCeti.W1p.value v x))
        (volume.restrict (crossSectionDisk R)) := fun v ↦ by
    have hi : Integrable (fun x ↦ TauCeti.W1p.value U0 x * TauCeti.W1p.value v x)
        (volume.restrict (crossSectionDisk R)) := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.value U0) (TauCeti.W1p.value v)
    exact hi.const_mul lam1
  have hstiff : l2Inner (crossSectionDiskSet R)
        (fun x ↦ (jacobianFactor2D aH bH x : ℂ) •
          realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x))
        (w12ComplexGrad Vhat) =
      (TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0 U0 Vhat.re : ℂ) -
        Complex.I *
          (TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0 U0 Vhat.im : ℂ) := by
    rw [l2Inner_def, ← coe_crossSectionDisk R]
    have hae_stiff : (fun x ↦ ⟪w12ComplexGrad Vhat x, (jacobianFactor2D aH bH x : ℂ) •
          realMatMulCVec (reducedMetricMatrix2D aH bH x) (w12ComplexGrad Uhat x)⟫_ℂ)
        =ᵐ[volume.restrict (crossSectionDisk R)] fun x ↦
          ((TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)
            (TauCeti.W1p.gradient Vhat.re x) (TauCeti.W1p.gradient U0 x) : ℝ) : ℂ) -
          Complex.I * ((TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)
            (TauCeti.W1p.gradient Vhat.im x) (TauCeti.W1p.gradient U0 x) : ℝ) : ℂ) := by
      filter_upwards [hgradIm0] with x hx0
      have hx0' : TauCeti.W12Complex.gradIm Uhat x = 0 := hx0
      have hreU : TauCeti.W12Complex.gradRe Uhat x = TauCeti.W1p.gradient U0 x := by
        rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.re_mk]
      have hreV : TauCeti.W12Complex.gradRe Vhat x = TauCeti.W1p.gradient Vhat.re x := by
        rw [TauCeti.W12Complex.gradRe_def]
      have himV : TauCeti.W12Complex.gradIm Vhat x = TauCeti.W1p.gradient Vhat.im x := by
        rw [TauCeti.W12Complex.gradIm_def]
      rw [w12ComplexGrad_def Vhat, w12ComplexGrad_def Uhat]
      dsimp only
      rw [hx0', hreU, hreV, himV, realVecToCVec_zero, smul_zero, add_zero]
      exact inner_smul_realMatMulCVec (jacobianFactor2D aH bH x) (reducedMetricMatrix2D aH bH x)
        (TauCeti.W1p.gradient U0 x) (TauCeti.W1p.gradient Vhat.re x)
        (TauCeti.W1p.gradient Vhat.im x)
    have hr_stiff : ∀ v : TauCeti.W1p volume (crossSectionDisk R) 2,
        (∫ x in crossSectionDisk R, ((TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)
          (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient U0 x) : ℝ) : ℂ)) =
        (TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0 U0 v : ℂ) := fun v ↦ by
      simpa only [Complex.ofRealCLM_apply, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] using
        Complex.ofRealCLM.integral_comp_comm (hstiff_int_r v)
    have hi_stiff : ∀ v : TauCeti.W1p volume (crossSectionDisk R) 2,
        Integrable (fun x ↦ ((TauCeti.PDE.matrixBilinearForm (coiledPrincipalMatrix aH bH x)
          (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient U0 x) : ℝ) : ℂ))
          (volume.restrict (crossSectionDisk R)) := fun v ↦
      by simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integrable_comp (hstiff_int_r v)
    rw [integral_congr_ae hae_stiff,
      integral_sub (hi_stiff Vhat.re) ((hi_stiff Vhat.im).const_mul Complex.I),
      integral_const_mul, hr_stiff Vhat.re, hr_stiff Vhat.im]
  have hmass : l2Inner (crossSectionDiskSet R)
        (fun x ↦ ((jacobianFactor2D aH bH x * (√lam1) ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
          TauCeti.W12Complex.value Uhat x) (TauCeti.W12Complex.value Vhat) =
      ((lam1 * ∫ x in crossSectionDisk R, TauCeti.W1p.value U0 x * TauCeti.W1p.value Vhat.re x :
        ℝ) : ℂ) -
        Complex.I * ((lam1 * ∫ x in crossSectionDisk R,
          TauCeti.W1p.value U0 x * TauCeti.W1p.value Vhat.im x : ℝ) : ℂ) := by
    rw [l2Inner_def, ← coe_crossSectionDisk R]
    have hae_mass : (fun x ↦ ⟪TauCeti.W12Complex.value Vhat x,
          ((jacobianFactor2D aH bH x * (√lam1) ^ 2 * n2D x ^ 2 : ℝ) : ℂ) *
            TauCeti.W12Complex.value Uhat x⟫_ℂ)
        =ᵐ[volume.restrict (crossSectionDisk R)] fun x ↦
          ((lam1 * (TauCeti.W1p.value U0 x * TauCeti.W1p.value Vhat.re x) : ℝ) : ℂ) -
          Complex.I *
            ((lam1 * (TauCeti.W1p.value U0 x * TauCeti.W1p.value Vhat.im x) : ℝ) : ℂ) := by
      filter_upwards [ae_restrict_mem (crossSectionDisk R).isOpen.measurableSet,
        TauCeti.W12Complex.value_apply_ae Uhat, TauCeti.W12Complex.value_apply_ae Vhat,
        hvalIm0] with x hx hU hV hv0
      obtain ⟨hlo, _⟩ := jacobianFactor2D_bounds_on_disk ha hR hRκ (coe_crossSectionDisk R ▸ hx)
      have hJ_pos := hc_lo.trans hlo
      have hcoef : jacobianFactor2D aH bH x * (√lam1) ^ 2 * n2D x ^ 2 = lam1 := by
        dsimp [n2D]
        rw [max_eq_left hlo.le, Real.sq_sqrt hlam1_pos.le, inv_pow, Real.sq_sqrt hJ_pos.le,
          mul_right_comm, mul_inv_cancel₀ hJ_pos.ne', one_mul]
      have hv0' : TauCeti.W1p.value Uhat.im x = 0 := hv0
      rw [hcoef, hU, hV, hv0', TauCeti.W12Complex.re_mk]
      simp only [Complex.ofReal_zero, mul_zero, add_zero, RCLike.inner_apply,
        Complex.ofReal_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hr_mass : ∀ v : TauCeti.W1p volume (crossSectionDisk R) 2,
        (∫ x in crossSectionDisk R,
          ((lam1 * (TauCeti.W1p.value U0 x * TauCeti.W1p.value v x) : ℝ) : ℂ)) =
        ((lam1 * ∫ x in crossSectionDisk R, TauCeti.W1p.value U0 x * TauCeti.W1p.value v x : ℝ) :
          ℂ) := fun v ↦ by
      simpa only [Complex.ofRealCLM_apply, integral_const_mul] using
        Complex.ofRealCLM.integral_comp_comm (hmass_int_r v)
    have hi_mass : ∀ v : TauCeti.W1p volume (crossSectionDisk R) 2,
        Integrable (fun x ↦ ((lam1 * (TauCeti.W1p.value U0 x * TauCeti.W1p.value v x) : ℝ) : ℂ))
          (volume.restrict (crossSectionDisk R)) := fun v ↦
      by simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integrable_comp (hmass_int_r v)
    rw [integral_congr_ae hae_mass,
      integral_sub (hi_mass Vhat.re) ((hi_mass Vhat.im).const_mul Complex.I),
      integral_const_mul, hr_mass Vhat.re, hr_mass Vhat.im]
  have heRe : TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0 U0 Vhat.re =
      lam1 * ∫ x in crossSectionDisk R, TauCeti.W1p.value U0 x * TauCeti.W1p.value Vhat.re x :=
    heig vRe
  have heIm : TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0 U0 Vhat.im =
      lam1 * ∫ x in crossSectionDisk R, TauCeti.W1p.value U0 x * TauCeti.W1p.value Vhat.im x :=
    heig vIm
  rw [sesqA2D_def, hstiff, hmass, heRe, heIm]
  simp [Complex.ofReal_mul]

/-- Joint non-vacuity of coiled helical waveguide Dirichlet eigenmodes: for all $a_{\mathrm{H}},
b_{\mathrm{H}} > 0$, there exist $R > 0$ (`PairwiseDisjointDisks aH bH R`, $R < \kappa^{-1}$),
$k > 0$, $\hat n \in L^\infty(\hat D)$ inducing a bounded positive $\hat z$-independent physical
index $n$ on $\Omega$, and a nonzero mode $\hat U \in H_0^1(\hat D)$ simultaneously solving
`Solves2DWeakEigenproblem` and (via `lift2DToHelix` and Theorem 4.2)
`SolvesHelicalWeakEigenproblem` with non-a.e.-zero 3D lift on $\Omega$. -/
theorem exists_nonzero_coiled_waveguide_eigenmode {aH bH : ℝ} (ha : 0 < aH) (hb : 0 < bH) :
    ∃ (R k : ℝ) (hR : 0 < R) (hRκ : R < (helixCurvature aH bH)⁻¹)
      (n2D : Vec2 → ℝ) (n : Vec3 → ℝ)
      (Uhat : TauCeti.W12Complex volume (crossSectionDisk R)),
      PairwiseDisjointDisks aH bH R ∧ 0 < k ∧
      MemLp n2D ∞ (volume.restrict (crossSectionDisk R)) ∧
      (∀ p, n p = n2D (crossSectionProj (unbendingInv aH bH R p))) ∧
      (∃ n_lo n_hi : ℝ, 0 < n_lo ∧ ∀ p ∈ helicalWaveguideSet aH bH R, n_lo ≤ n p ∧ n p ≤ n_hi) ∧
      IsZIndependentOnCylinder R (straightenedIndex aH bH n) ∧
      Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) ∧ Uhat ≠ 0 ∧
      Solves2DWeakEigenproblem aH bH R k n2D 0 Uhat ∧
      SolvesHelicalWeakEigenproblem (helicalWaveguide aH bH R ha hR hRκ) k n
        (arclengthPhase aH bH R) 0 (lift2DToHelix aH bH R Uhat) ∧
      ¬ (lift2DToHelix aH bH R Uhat =ᵐ[volume.restrict (helicalWaveguideSet aH bH R)] 0) := by
  obtain ⟨R, hR, hd, hRκ, _⟩ := exists_pos_radius_pairwiseDisjointDisks ha hb
  have hκ := helixCurvature_pos ha bH
  let c_lo := 1 - R * helixCurvature aH bH
  have hc_lo : 0 < c_lo := by
    have hm := mul_lt_mul_of_pos_right hRκ hκ
    rw [inv_mul_cancel₀ hκ.ne'] at hm; dsimp [c_lo]; linarith
  obtain ⟨Lam, helliptic⟩ := uniformlyEllipticOn_coiledPrincipalMatrix ha hR hRκ
  have ha_meas := aestronglyMeasurable_coiledPrincipalMatrix ha hR hRκ
  have hball := crossSectionDisk_subset_ball hR
  have hbounded : Bornology.IsBounded (crossSectionDisk R : Set Vec2) :=
    Metric.isBounded_ball.subset hball
  have hnonempty : (crossSectionDisk R : Set Vec2).Nonempty :=
    ⟨0, mem_crossSectionDisk_iff.mpr (by simpa using sq_pos_of_pos hR)⟩
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds helliptic.upper_nonneg ha_meas
    (b := (0 : Vec2 → Vec2)) aestronglyMeasurable_const
    (c := (0 : Vec2 → ℝ)) aestronglyMeasurable_const
    (fun _ hx η ξ ↦ helliptic.upper_bound hx η ξ)
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
  have hcoercive := helliptic.isCoercive_energyFormH1L0_of_subset_ball ha_meas
    aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    hball (by simpa using helliptic.pos) hcoeff
  have hsymm : ∀ u v : TauCeti.W1p0 volume (crossSectionDisk R) 2,
      TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0
        (u : TauCeti.W1p volume (crossSectionDisk R) 2)
        (v : TauCeti.W1p volume (crossSectionDisk R) 2) =
      TauCeti.PDE.energyFormH1 (coiledPrincipalMatrix aH bH) 0 0
        (v : TauCeti.W1p volume (crossSectionDisk R) 2)
        (u : TauCeti.W1p volume (crossSectionDisk R) 2) := fun u v ↦
    TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
      (Eventually.of_forall (isSymm_coiledPrincipalMatrix aH bH)) _ _
  let lam1 := TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive
  have hlam1_pos :=
    TauCeti.PDE.firstDirichletEigenvalue_pos hcoeff hcoercive hbounded hsymm hnonempty
  obtain ⟨u₀, hu₀_ne, heig⟩ := (TauCeti.PDE.isDirichletEigenvalue_iff_setIntegral lam1).mp
    (TauCeti.PDE.isDirichletEigenvalue_first hcoeff hcoercive hbounded hsymm hnonempty)
  let n2D : Vec2 → ℝ := fun x ↦ (√(max (jacobianFactor2D aH bH x) c_lo))⁻¹
  let n : Vec3 → ℝ := fun p ↦ n2D (crossSectionProj (unbendingInv aH bH R p))
  let Uhat := TauCeti.W12Complex.mk (u₀ : TauCeti.W1p volume (crossSectionDisk R) 2) 0
  have hn2D_cont : Continuous n2D :=
    (Real.continuous_sqrt.comp ((continuous_jacobianFactor2D aH bH).max continuous_const)).inv₀
      fun x ↦ (Real.sqrt_pos.mpr (hc_lo.trans_le (le_max_right _ _))).ne'
  have hn2D_memLp : MemLp n2D ∞ (volume.restrict (crossSectionDisk R)) := by
    refine memLp_top_of_bound hn2D_cont.aestronglyMeasurable (√c_lo)⁻¹ (Eventually.of_forall ?_)
    intro x
    have hsqrt_le := Real.sqrt_le_sqrt (le_max_right (jacobianFactor2D aH bH x) c_lo)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr
      (hc_lo.trans_le (le_max_right _ _))))]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr (hc_lo.trans_le (le_max_right _ _)))
      (Real.sqrt_pos.mpr hc_lo)).mpr hsqrt_le
  have hUhat_mem : Uhat ∈ TauCeti.w12ZeroSubmodule volume (crossSectionDisk R) :=
    (TauCeti.mem_w12ZeroSubmodule_iff Uhat).mpr ⟨u₀.2, Submodule.zero_mem _⟩
  have hUhat_ne : Uhat ≠ 0 := fun h0 ↦ hu₀_ne (Subtype.ext (congrArg TauCeti.W12Complex.re h0))
  have h2D : Solves2DWeakEigenproblem aH bH R (√lam1) n2D 0 Uhat :=
    solves2DWeakEigenproblem_of_dirichletEigenmode ha hR hRκ hc_lo hcoeff hlam1_pos u₀ heig
  have h3D : SolvesHelicalWeakEigenproblem (helicalWaveguide aH bH R ha hR hRκ) (√lam1) n
      (arclengthPhase aH bH R) 0 (lift2DToHelix aH bH R Uhat) :=
    (thm_2D_reduction_of_index2D ha hb hR hRκ hd (√lam1) hn2D_memLp 0 hUhat_mem).mp h2D
  refine ⟨R, √lam1, hR, hRκ, n2D, n, Uhat, hd, Real.sqrt_pos.mpr hlam1_pos, hn2D_memLp,
    fun _ ↦ rfl, ⟨(√(1 + R * helixCurvature aH bH))⁻¹, (√c_lo)⁻¹, by positivity, fun p hp ↦ ?_⟩,
    ?_, hUhat_mem, hUhat_ne, h2D, h3D, lift2DToHelix_not_ae_zero_of_ne_zero ha hR hRκ hd hUhat_ne⟩
  · have hq := unbendingInv_mem_straightCylinderSet_of_mem ha hR hp
    have hx : crossSectionProj (unbendingInv aH bH R p) ∈ crossSectionDiskSet R := by
      simpa [mem_crossSectionDiskSet_iff] using mem_straightCylinderSet_iff.mp hq
    obtain ⟨hlo, hhi⟩ := jacobianFactor2D_bounds_on_disk ha hR hRκ hx
    have hmax : max (jacobianFactor2D aH bH (crossSectionProj (unbendingInv aH bH R p))) c_lo =
        jacobianFactor2D aH bH (crossSectionProj (unbendingInv aH bH R p)) := max_eq_left hlo.le
    dsimp [n, n2D]; rw [hmax]
    exact ⟨(inv_le_inv₀ (by positivity) (Real.sqrt_pos.mpr (hc_lo.trans hlo))).mpr
        (Real.sqrt_le_sqrt hhi.le),
      (inv_le_inv₀ (Real.sqrt_pos.mpr (hc_lo.trans hlo)) (Real.sqrt_pos.mpr hc_lo)).mpr
        (Real.sqrt_le_sqrt hlo.le)⟩
  · rw [isZIndependentOnCylinder_iff]
    intro q₁ q₂ hq₁ hq₂ h0 h1
    simp only [straightenedIndex_apply, n, leftInvOn_unbendingInv ha hR hd hq₁,
      leftInvOn_unbendingInv ha hR hd hq₂]
    have hproj : crossSectionProj q₁ = crossSectionProj q₂ := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hproj]

end Papers.arxiv_2506_03276
