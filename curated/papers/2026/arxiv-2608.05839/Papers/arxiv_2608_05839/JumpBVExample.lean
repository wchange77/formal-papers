module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Geometry.MeasureTheory.EssentialBoundary
public import Papers.arxiv_2608_05839.DifferentialLayer
public import TauCeti.Analysis.BoundedVariation.Ball
public import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Feature Extraction Perspective, Bounded Variation, and Jump Discontinuities

Formalization of Subsection 4.1 ("Feature extraction perspective", lines 549–596) and
Example `aa_ex:jumpexample` of Auras, Burger, Kabri, Moeller, and Schopf-Kuester, *A neural
operator view on U-Nets for inverse imaging problems* (`arXiv:2608.05839v1`):

1. **`BV(Ω)` characterization and weakly differentiable functions** (lines 551–556):
   `memBV_of_hasWeakFDerivOn`, `bvOfWeakFDerivOn`, and the distributional divergence identity
   `integral_divergenceCLM_mul_eq_neg_integral_of_hasWeakFDerivOn` (and its $C^1(\Omega)$
   specialization `memBV_of_contDiffOn`).
2. **Jump function $u = c \, \mathbf{1}_{\overline{B_{1/4}(0)}}$ on $\Omega = (-0.5, 0.5)^2$**
   (Example `aa_ex:jumpexample`, lines 568–580): `jumpDiskSet`, `jumpIndicatorFun`,
   `jumpDiskSet_subset_omegaSet`, `memBV_jumpIndicatorFun`, `jumpBV`, the Gauss--Green
   distributional derivative formula `integral_jumpIndicatorFun_fderivDivergence`, its test
   function form `integral_jumpIndicatorFun_divergenceCLM`, reduced-boundary and outward-normal
   identifications (`reducedBoundary_jumpDiskSet`, `outerNormal_jumpDisk_eq_of_mem_sphere`), and
   vanishing interior gradients on $B_{1/4}(0)$ and $\Omega \setminus \overline{B_{1/4}(0)}$.
3. **Differential layer vs. unscaled convolution at jumps** (lines 581–596):
   `jumpDiffKernelVert` and `jumpDiffKernelHoriz`, interior constancy away from
   $\partial B_{1/4}(0)$, boundary jump divergence of $\|\mathrm{Diff}^n(\kappa, u^n)\|_\infty$
   as $n \to \infty$, unscaled convolution jump height $\pm c$ and sign compression, vanishing
   interior limit of unscaled convolution for smooth radial functions with non-zero gradient
   (`smoothRadialFun`), and concrete $n = 5, c = 2$ numerical witnesses.

## Formalization Notes

* In Example `\label{aa_ex:jumpexample}` (`main.tex` lines
  584–585), the condition for `lim_{l → ∞} Diff^{l·n}(κ, u^{l·n})_{l·i} = ∂₁u(i/n)` omits
  the case $\|i/n\| = 1/4$ where $i_1 > 0$ (stating "as long as $i > 0$ or $\|i/n\| \neq 1/4$.
  However, if $i \leq 0$ and $\|i/n\| = 4$..."), writing `= 4` instead of `= 1/4` as well as
  applying componentwise inequality notation to $i \in [n]^2$. Whenever $\|i/n\| \neq 1/4$ (no
  sign restriction on $i$), `tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_ne` and
  `tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_ne` prove convergence to $0 = \partial_1 u$,
  while `norm_gridPoint_lt_four_of_mem` shows $\|i/n\| < 1 < 4$ for every $i \in [n]^2$ (so no
  grid index satisfies $\|i/n\| = 4$).
-/

public section

open scoped BigOperators Distributions ENNReal InnerProductSpace MeasureTheory Topology

namespace Papers.arxiv_2608_05839

/-! ### 1. Bounded Variation and Weakly Differentiable Functions on $\Omega$ -/

section WeakDerivAndBV

private lemma testFunction_eq_zero_of_notMem_omegaSet
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ omegaSet) :
    φ x = 0 := by
  have htsupp : tsupport (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⊆ omegaSet := by
    simpa [coe_omegaOpen] using φ.tsupport_subset
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (htsupp hmem)

private lemma testFunction_divergenceCLM_eq_zero_of_notMem_omegaSet
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ omegaSet) :
    TestFunction.divergenceCLM φ x = 0 := by
  have htsupp :
      tsupport (TestFunction.divergenceCLM φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ omegaSet := by
    simpa [coe_omegaOpen] using (TestFunction.divergenceCLM φ).tsupport_subset
  exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (htsupp hmem)

/-- Every integrable function on $\Omega = (-0.5, 0.5)^2$ whose weak Fréchet derivative $U$ is
integrable on $\Omega$ belongs to `TauCeti.MemBV MeasureTheory.volume omegaOpen`. -/
theorem memBV_of_hasWeakFDerivOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hU_int : MeasureTheory.IntegrableOn U omegaOpen MeasureTheory.volume) :
    TauCeti.MemBV MeasureTheory.volume omegaOpen u :=
  TauCeti.memBV_iff.mpr ⟨hu_int, hu.totalVariationOn_lt_top_iff_integrableOn.mpr hU_int⟩

/-- Canonical `TauCeti.BV` element associated with a weakly differentiable function on $\Omega$
with integrable value and weak derivative. -/
noncomputable def bvOfWeakFDerivOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hU_int : MeasureTheory.IntegrableOn U omegaOpen MeasureTheory.volume) :
    TauCeti.BV MeasureTheory.volume omegaOpen :=
  TauCeti.BV.ofFunction u (memBV_of_hasWeakFDerivOn hu hu_int hU_int)

theorem bvOfWeakFDerivOn_def {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hU_int : MeasureTheory.IntegrableOn U omegaOpen MeasureTheory.volume) :
    bvOfWeakFDerivOn hu hu_int hU_int =
      TauCeti.BV.ofFunction u (memBV_of_hasWeakFDerivOn hu hu_int hU_int) := by
  rfl

/-- Integration by parts on $\Omega = (-0.5, 0.5)^2$ for weakly differentiable functions:
$\int_\Omega u\,\mathrm{div}\,\phi\,dx = -\int_\Omega U(x)(\phi(x))\,dx$ for every test vector
field $\phi \in \mathcal{D}(\Omega, \mathbb{R}^2)$. -/
theorem integral_divergenceCLM_mul_eq_neg_integral_of_hasWeakFDerivOn
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hu : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u U)
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in omegaSet, TestFunction.divergenceCLM φ x * u x =
      - ∫ x in omegaSet, U x (φ x) := by
  have h1 :
      omegaSet.indicator (fun x ↦ TestFunction.divergenceCLM φ x * u x) =
        fun x ↦ TestFunction.divergenceCLM φ x * u x := by
    ext x
    by_cases hx : x ∈ omegaSet
    · simp [hx]
    · simp [hx, testFunction_divergenceCLM_eq_zero_of_notMem_omegaSet φ hx]
  have h2 : omegaSet.indicator (fun x ↦ U x (φ x)) = fun x ↦ U x (φ x) := by
    ext x
    by_cases hx : x ∈ omegaSet
    · simp [hx]
    · simp [hx, testFunction_eq_zero_of_notMem_omegaSet φ hx]
  rw [← MeasureTheory.integral_indicator isOpen_omegaSet.measurableSet, h1,
    ← MeasureTheory.integral_indicator isOpen_omegaSet.measurableSet, h2]
  simpa only [smul_eq_mul] using hu.integral_divergenceCLM_smul_eq_neg_integral φ

/-- Every $C^1(\Omega)$ function with integrable value and gradient on $\Omega$ belongs to
`TauCeti.MemBV MeasureTheory.volume omegaOpen`. -/
theorem memBV_of_contDiffOn {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffOn ℝ 1 u omegaOpen)
    (hu_int : MeasureTheory.IntegrableOn u omegaOpen MeasureTheory.volume)
    (hgrad_int : MeasureTheory.IntegrableOn (gradient u) omegaOpen MeasureTheory.volume) :
    TauCeti.MemBV MeasureTheory.volume omegaOpen u := by
  have hw : TauCeti.HasWeakFDerivOn MeasureTheory.volume omegaOpen u
      (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient u x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ
  have hU_int : MeasureTheory.IntegrableOn
      (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient u x))
      omegaOpen MeasureTheory.volume :=
    L.integrable_comp hgrad_int
  exact memBV_of_hasWeakFDerivOn hw hu_int hU_int

end WeakDerivAndBV

/-! ### 2. Jump Indicator Function on $\overline{B_{1/4}(0)} \subseteq \Omega$ -/

section JumpDiskFunction

/-- The closed disk $\overline{B_{1/4}(0)} \subseteq \mathbb{R}^2$ from Example
`aa_ex:jumpexample`. -/
noncomputable def jumpDiskSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)

theorem jumpDiskSet_def :
    jumpDiskSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
  rfl

@[simp, grind =] theorem mem_jumpDiskSet {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ jumpDiskSet ↔ ‖x‖ ≤ 1 / 4 := by
  simp [jumpDiskSet]

theorem isCompact_jumpDiskSet : IsCompact jumpDiskSet :=
  isCompact_closedBall _ _

theorem isClosed_jumpDiskSet : IsClosed jumpDiskSet :=
  Metric.isClosed_closedBall

theorem measurableSet_jumpDiskSet : MeasurableSet jumpDiskSet :=
  Metric.isClosed_closedBall.measurableSet

/-- The piecewise constant jump function $u(x) = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}(x)$ from
Example `aa_ex:jumpexample`. -/
noncomputable def jumpIndicatorFun (c : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  jumpDiskSet.indicator (fun _ ↦ c)

theorem jumpIndicatorFun_def (c : ℝ) :
    jumpIndicatorFun c = jumpDiskSet.indicator (fun _ ↦ c) := by
  rfl

@[simp, grind =] theorem jumpIndicatorFun_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jumpIndicatorFun c x = jumpDiskSet.indicator (fun _ ↦ c) x := by
  rfl

theorem jumpIndicatorFun_of_mem (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ jumpDiskSet) :
    jumpIndicatorFun c x = c :=
  Set.indicator_of_mem hx _

theorem jumpIndicatorFun_of_notMem (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ jumpDiskSet) :
    jumpIndicatorFun c x = 0 :=
  Set.indicator_of_notMem hx _

theorem jumpIndicatorFun_smul_one (c : ℝ) :
    jumpIndicatorFun c = c • jumpDiskSet.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  ext x
  by_cases hx : x ∈ jumpDiskSet <;> simp [hx]

/-- The closed disk $\overline{B_{1/4}(0)}$ lies strictly inside $\Omega = (-0.5, 0.5)^2$. -/
theorem jumpDiskSet_subset_omegaSet :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ omegaSet := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [mem_omegaSet]
  refine ⟨?_, ?_⟩
  · have h0 : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    rw [Set.mem_Ioo]
    exact ⟨by linarith [abs_le.mp (h0.trans hx)], by linarith [abs_le.mp (h0.trans hx)]⟩
  · have h1 : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
    rw [Set.mem_Ioo]
    exact ⟨by linarith [abs_le.mp (h1.trans hx)], by linarith [abs_le.mp (h1.trans hx)]⟩

/-- `jumpIndicatorFun c` is Lebesgue-integrable on $\Omega = (-0.5, 0.5)^2$. -/
theorem integrableOn_jumpIndicatorFun (c : ℝ) :
    MeasureTheory.IntegrableOn (jumpIndicatorFun c) omegaOpen MeasureTheory.volume := by
  have hcomp : MeasureTheory.IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
      jumpDiskSet (MeasureTheory.volume.restrict Set.univ) := by
    rw [MeasureTheory.Measure.restrict_univ]
    exact MeasureTheory.integrableOn_const (hs := isCompact_jumpDiskSet.measure_lt_top.ne)
  have huniv : MeasureTheory.Integrable (jumpIndicatorFun c) MeasureTheory.volume :=
    MeasureTheory.integrableOn_univ.mp
      ((MeasureTheory.integrable_indicator_iff measurableSet_jumpDiskSet).mpr hcomp)
  exact huniv.integrableOn

/-- The perimeter of $\overline{B_{1/4}(0)}$ in $\Omega = (-0.5, 0.5)^2$ is finite. -/
theorem perimeter_omegaOpen_jumpDiskSet_lt_top :
    TauCeti.perimeter MeasureTheory.volume omegaOpen jumpDiskSet < ∞ := by
  have hle : TauCeti.perimeter MeasureTheory.volume omegaOpen jumpDiskSet ≤
      TauCeti.perimeter MeasureTheory.volume ⊤ jumpDiskSet :=
    TauCeti.perimeter_mono le_top
  refine lt_of_le_of_lt hle ?_
  rw [jumpDiskSet_def, TauCeti.perimeter_closedBall (by norm_num : (0 : ℝ) < 1 / 4)]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top) ?_
  · exact (ENNReal.natCast_ne_top _).lt_top
  · exact lt_of_le_of_lt (MeasureTheory.measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top

/-- **Example `aa_ex:jumpexample` (`BV(Ω)` membership)**: for every $c \in \mathbb{R}$,
$u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ belongs to
`TauCeti.MemBV MeasureTheory.volume omegaOpen`. -/
theorem memBV_jumpIndicatorFun (c : ℝ) :
    TauCeti.MemBV MeasureTheory.volume omegaOpen (jumpIndicatorFun c) := by
  refine TauCeti.memBV_iff.mpr ⟨integrableOn_jumpIndicatorFun c, ?_⟩
  rw [jumpIndicatorFun_smul_one, TauCeti.totalVariationOn_smul, ← TauCeti.perimeter_def]
  exact ENNReal.mul_lt_top eNorm_lt_top perimeter_omegaOpen_jumpDiskSet_lt_top

/-- Canonical `TauCeti.BV` element for $u = c\,\mathbf{1}_{\overline{B_{1/4}(0)}}$ on $\Omega$. -/
noncomputable def jumpBV (c : ℝ) : TauCeti.BV MeasureTheory.volume omegaOpen :=
  TauCeti.BV.ofFunction (jumpIndicatorFun c) (memBV_jumpIndicatorFun c)

theorem jumpBV_def (c : ℝ) :
    jumpBV c = TauCeti.BV.ofFunction (jumpIndicatorFun c) (memBV_jumpIndicatorFun c) := by
  rfl

/-- On $B_{1/4}(0)$, `jumpIndicatorFun c` has zero Fréchet derivative. -/
theorem fderiv_jumpIndicatorFun_eq_zero_of_mem_ball (c : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    fderiv ℝ (jumpIndicatorFun c) x = 0 := by
  have hev : jumpIndicatorFun c =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact jumpIndicatorFun_of_mem c (Metric.ball_subset_closedBall hy)
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- On $\Omega \setminus \overline{B_{1/4}(0)}$, `jumpIndicatorFun c` has zero Fréchet derivative.
-/
theorem fderiv_jumpIndicatorFun_eq_zero_of_notMem_closedBall (c : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    fderiv ℝ (jumpIndicatorFun c) x = 0 := by
  have hev : jumpIndicatorFun c =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact jumpIndicatorFun_of_notMem c hy
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Reduced-boundary identification for Example `aa_ex:jumpexample`: the reduced boundary of
$\overline{B_{1/4}(0)}$ is the circle $\partial B_{1/4}(0) = \mathrm{sphere}(0, 1/4)$. -/
theorem reducedBoundary_jumpDiskSet :
    TauCeti.reducedBoundary MeasureTheory.volume
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) jumpDiskSet =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [jumpDiskSet_def]
  exact TauCeti.reducedBoundary_closedBall (by omega) 0 (by norm_num)

/-- Outward unit normal identification on $\partial B_{1/4}(0)$: at $x \in \mathrm{sphere}(0, 1/4)$,
the geometric measure-theoretic outward normal equals $(1/4)^{-1} x = x / \|x\|$. -/
theorem outerNormal_jumpDisk_eq_of_mem_sphere
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    TauCeti.outerNormal MeasureTheory.volume
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) x =
      (1 / 4 : ℝ)⁻¹ • x := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [TauCeti.outerNormal_ball_eq_of_mem_sphere (by omega) (by norm_num) hx, sub_zero]

private lemma volume_sphere_two_eq_zero (r : ℝ) :
    MeasureTheory.volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) = 0 :=
  MeasureTheory.volume.addHaar_sphere 0 r

/-- **Example `aa_ex:jumpexample` (Gauss--Green distributional derivative on $\Omega$)**:
for any $c \in \mathbb{R}$ and any $C^1$ vector field $F : \mathbb{R}^2 \to \mathbb{R}^2$,
$\int_\Omega u\,\mathrm{div}\,F\,dx = c \int_{\partial B_{1/4}(0)} \langle F(x), (1/4)^{-1} x
\rangle\,d\mathcal{H}^1(x)$. -/
theorem integral_jumpIndicatorFun_fderivDivergence (c : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiff ℝ 1 F) :
    ∫ x in omegaSet, jumpIndicatorFun c x * MeasureTheory.fderivDivergence F x =
      c * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ⟪F x, (1 / 4 : ℝ)⁻¹ • x⟫_ℝ
          ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hprod :
      (fun x ↦ jumpIndicatorFun c x * MeasureTheory.fderivDivergence F x) =
        jumpDiskSet.indicator (fun x ↦ c * MeasureTheory.fderivDivergence F x) := by
    ext x
    by_cases hx : x ∈ jumpDiskSet <;> simp [jumpIndicatorFun_apply, hx]
  have hinter : omegaSet ∩ jumpDiskSet = jumpDiskSet :=
    Set.inter_eq_right.mpr jumpDiskSet_subset_omegaSet
  rw [hprod, MeasureTheory.setIntegral_indicator measurableSet_jumpDiskSet, hinter,
    MeasureTheory.integral_const_mul]
  congr 1
  have hae : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) :
      Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[MeasureTheory.volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
    rw [← Metric.ball_union_sphere]
    exact MeasureTheory.union_ae_eq_left_of_ae_eq_empty
      (MeasureTheory.ae_eq_empty.mpr (volume_sphere_two_eq_zero (1 / 4)))
  rw [jumpDiskSet_def, MeasureTheory.setIntegral_congr_set hae]
  have hdiv_cont : Continuous (MeasureTheory.fderivDivergence F) := by
    rw [MeasureTheory.fderivDivergence_def]
    simp only [Fin.sum_univ_two]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hcomp0 : ContDiff ℝ 1 (fun y ↦ p0 (F y)) := p0.contDiff.comp hF
    have hcomp1 : ContDiff ℝ 1 (fun y ↦ p1 (F y)) := p1.contDiff.comp hF
    exact ((hcomp0.continuous_fderiv (by decide)).clm_apply continuous_const).add
      ((hcomp1.continuous_fderiv (by decide)).clm_apply continuous_const)
  have hdiv_int :
      MeasureTheory.IntegrableOn (MeasureTheory.fderivDivergence F)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) MeasureTheory.volume :=
    (hdiv_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))).mono_set
      Metric.ball_subset_closedBall
  have hgg := PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere
    (n := 2) (by omega) 0 (by norm_num : (0 : ℝ) < 1 / 4)
    hF.continuous.continuousOn hF.contDiffOn hdiv_int
  rw [hgg]
  refine MeasureTheory.setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
  have hxnorm : ‖x - 0‖ = 1 / 4 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  rw [hxnorm, sub_zero]

private lemma testFunction_divergenceCLM_eq_fderivDivergence
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    TestFunction.divergenceCLM φ x =
      MeasureTheory.fderivDivergence
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [TestFunction.divergenceCLM_apply_eq_sum b, MeasureTheory.fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd : DifferentiableAt ℝ (fun y ↦ pj (φ y)) x :=
    pj.differentiableAt.comp x ((φ.contDiff.differentiable (by simp)) x)
  have hbrepr : (fun y ↦ b.repr (φ y) j) = fun y ↦ pj (φ y) := by
    ext y
    simp [b, pj]
  have hbj : b j = EuclideanSpace.single j 1 := by
    simp [b]
  rw [hbrepr, hbj, hd.lineDeriv_eq_fderiv]
  rfl

/-- Test-function form of `integral_jumpIndicatorFun_fderivDivergence`: for any test vector field
$\phi \in \mathcal{D}(\Omega, \mathbb{R}^2)$,
$\int_\Omega u\,\mathrm{div}\,\phi\,dx = c \int_{\partial B_{1/4}(0)} \langle \phi(x), (1/4)^{-1} x
\rangle\,d\mathcal{H}^1(x)$. -/
theorem integral_jumpIndicatorFun_divergenceCLM (c : ℝ)
    (φ : 𝓓(omegaOpen, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in omegaSet, jumpIndicatorFun c x * TestFunction.divergenceCLM φ x =
      c * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        ⟪φ x, (1 / 4 : ℝ)⁻¹ • x⟫_ℝ
          ∂(μHE[1] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hcongr :
      Set.EqOn
        (fun x ↦ jumpIndicatorFun c x * TestFunction.divergenceCLM φ x)
        (fun x ↦ jumpIndicatorFun c x *
          MeasureTheory.fderivDivergence
            (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        omegaSet := fun x _ ↦ by
    dsimp only
    rw [testFunction_divergenceCLM_eq_fderivDivergence]
  rw [MeasureTheory.setIntegral_congr_fun isOpen_omegaSet.measurableSet hcongr]
  exact integral_jumpIndicatorFun_fderivDivergence c (φ.contDiff.of_le (by simp))

end JumpDiskFunction

/-! ### 3. Differential Layer vs. Unscaled Convolution at Jumps -/

section JumpConvolutionAnalysis

/-- Vertical finite-difference kernel from Example `aa_ex:jumpexample` (line 589):
`(0, 1) ↦ 1`, `(0, 0) ↦ -1`, and `0` elsewhere, corresponding to the column `(0, 1, -1)^T`. -/
def jumpDiffKernelVert (j : ℤ × ℤ) : ℝ :=
  if j = (0, 1) then 1 else if j = (0, 0) then -1 else 0

theorem jumpDiffKernelVert_def :
    jumpDiffKernelVert = fun j ↦ if j = (0, 1) then 1 else if j = (0, 0) then -1 else 0 := by
  rfl

@[simp, grind =] theorem jumpDiffKernelVert_apply (j : ℤ × ℤ) :
    jumpDiffKernelVert j = if j = (0, 1) then 1 else if j = (0, 0) then -1 else 0 := by
  rfl

theorem jumpDiffKernelVert_eq_dirDerivKernel :
    jumpDiffKernelVert = dirDerivKernel (-1) 0 0 := by
  ext j
  by_cases h0 : j = (0, 0)
  · simp [h0]
  · by_cases h1 : j = (0, 1)
    · simp [h1]
    · by_cases h2 : j = (1, 0) <;> simp [h0, h1, h2]

theorem kernelSum_jumpDiffKernelVert : kernelSum 3 jumpDiffKernelVert = 0 := by
  rw [jumpDiffKernelVert_eq_dirDerivKernel, kernelSum_dirDerivKernel]

theorem kernelMoment_jumpDiffKernelVert :
    kernelMoment 3 jumpDiffKernelVert = WithLp.toLp 2 ![(0 : ℝ), -1] := by
  rw [jumpDiffKernelVert_eq_dirDerivKernel, kernelMoment_dirDerivKernel]

/-- Horizontal finite-difference kernel `dirDerivKernel 0 1 0` (`(0, 0) ↦ 1`, `(1, 0) ↦ -1`)
corresponding to $\partial_1 u$ in Example `aa_ex:jumpexample` (line 581). -/
def jumpDiffKernelHoriz (j : ℤ × ℤ) : ℝ :=
  dirDerivKernel 0 1 0 j

theorem jumpDiffKernelHoriz_def :
    jumpDiffKernelHoriz = dirDerivKernel 0 1 0 := by
  rfl

@[simp, grind =] theorem jumpDiffKernelHoriz_apply (j : ℤ × ℤ) :
    jumpDiffKernelHoriz j = dirDerivKernel 0 1 0 j := by
  rfl

theorem kernelSum_jumpDiffKernelHoriz : kernelSum 3 jumpDiffKernelHoriz = 0 :=
  kernelSum_dirDerivKernel 0 1 0

theorem kernelMoment_jumpDiffKernelHoriz :
    kernelMoment 3 jumpDiffKernelHoriz = WithLp.toLp 2 ![(1 : ℝ), 0] :=
  kernelMoment_dirDerivKernel 0 1 0

private lemma sum_three_int (f : ℤ → ℝ) :
    ∑ a ∈ ({-1, 0, 1} : Finset ℤ), f a = f (-1) + f 0 + f 1 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Closed-form evaluation of `discConvZero 3 n jumpDiffKernelVert u i` for `i ∈ [n]^2`:
`zeroPadGrid n u (i.1, i.2 - 1) - zeroPadGrid n u i`. -/
theorem discConvZero_jumpDiffKernelVert_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero 3 n jumpDiffKernelVert u i =
      zeroPadGrid n u (i.1, i.2 - 1) - zeroPadGrid n u i := by
  rw [discConvZero_of_mem _ _ _ _ hi, centeredBoxFinset_def, centeredIndexFinset_three,
    Finset.sum_product]
  simp only [sum_three_int, jumpDiffKernelVert_apply, Prod.mk.injEq]
  norm_num [show i - (0, 1) = (i.1, i.2 - 1) from Prod.ext (sub_zero _) rfl,
    show i - (0, 0) = i from Prod.ext (sub_zero _) (sub_zero _)]
  split_ifs <;> ring

/-- Closed-form evaluation of `diffConvLayer n 3 jumpDiffKernelVert u i` for `i ∈ [n]^2`. -/
theorem diffConvLayer_jumpDiffKernelVert_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    diffConvLayer n 3 jumpDiffKernelVert u i =
      (n : ℝ) * (zeroPadGrid n u (i.1, i.2 - 1) - zeroPadGrid n u i) := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelVert,
    discConvZero_jumpDiffKernelVert_of_mem u hi]

/-- Closed-form evaluation of `discConvZero 3 n jumpDiffKernelHoriz u i` for `i ∈ [n]^2`:
`zeroPadGrid n u i - zeroPadGrid n u (i.1 - 1, i.2)`. -/
theorem discConvZero_jumpDiffKernelHoriz_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    discConvZero 3 n jumpDiffKernelHoriz u i =
      zeroPadGrid n u i - zeroPadGrid n u (i.1 - 1, i.2) := by
  rw [discConvZero_of_mem _ _ _ _ hi, centeredBoxFinset_def, centeredIndexFinset_three,
    Finset.sum_product]
  simp only [sum_three_int, jumpDiffKernelHoriz_apply, dirDerivKernel_apply, Prod.mk.injEq,
    sub_eq_add_neg]
  norm_num [show i + (-1, 0) = (-1 + i.1, i.2) from Prod.ext (add_comm _ _) (add_zero _),
    show i + (0, 0) = i from Prod.ext (add_zero _) (add_zero _)]
  split_ifs with h1 h2
  · rw [add_comm (-1 : ℤ) i.1]
  · exfalso; omega
  · exfalso; omega
  · ring

/-- Closed-form evaluation of `diffConvLayer n 3 jumpDiffKernelHoriz u i` for `i ∈ [n]^2`. -/
theorem diffConvLayer_jumpDiffKernelHoriz_of_mem {n : ℕ} (u : (ℤ × ℤ) → ℝ)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    diffConvLayer n 3 jumpDiffKernelHoriz u i =
      (n : ℝ) * (zeroPadGrid n u i - zeroPadGrid n u (i.1 - 1, i.2)) := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelHoriz,
    discConvZero_jumpDiffKernelHoriz_of_mem u hi]

private lemma mul_mem_centeredBoxFinset_jump {l n : ℕ} (hl : 0 < l) (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    ((l : ℤ) * i.1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
  have h := (mem_centeredBoxFinset n i).mp hi
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  refine (mem_centeredBoxFinset (l * n) _).mpr ⟨?_, ?_⟩
  · have h1 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp h.1
    have hdiv : (((l : ℤ) * i.1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.1 : ℝ) / n := by
      push_cast; field_simp
    exact (mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl hn)).mpr (by rwa [hdiv])
  · have h2 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp h.2
    have hdiv : (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.2 : ℝ) / n := by
      push_cast; field_simp
    exact (mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl hn)).mpr (by rwa [hdiv])

private lemma norm_gridPoint_sub_unit_le {l n : ℕ} (hl : 0 < l) (hn : 0 < n)
    (i d : ℤ × ℤ) (hd : ‖WithLp.toLp 2 ![(d.1 : ℝ), (d.2 : ℝ)]‖ ≤ 1) :
    ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) - gridPoint n i‖ ≤
      1 / ((l * n : ℕ) : ℝ) := by
  have hln_pos : (0 : ℝ) < ((l * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hl hn)
  have hdiff :
      gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) - gridPoint n i =
        (-(((l * n : ℕ) : ℝ)⁻¹)) • WithLp.toLp 2 ![(d.1 : ℝ), (d.2 : ℝ)] := by
    rw [gridPoint_sub, gridPoint_mul_left hl.ne' i, sub_sub_cancel_left]
    ext k; fin_cases k <;> simp [div_eq_inv_mul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hln_pos), one_div]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hln_pos.le) hd

private lemma eventually_sampleGrid_jumpIndicatorFun_eq_const {c : ℝ} {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hnorm : ‖gridPoint n i‖ ≠ 1 / 4)
    (d : ℤ × ℤ) (hd : ‖WithLp.toLp 2 ![(d.1 : ℝ), (d.2 : ℝ)]‖ ≤ 1) :
    ∀ᶠ l : ℕ in Filter.atTop,
      sampleGrid (jumpIndicatorFun c) (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) =
        jumpIndicatorFun c (gridPoint n i) := by
  have hpos : 0 < |‖gridPoint n i‖ - 1 / 4| := abs_pos.mpr (sub_ne_zero.mpr hnorm)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|))
  refine Filter.eventually_atTop.mpr ⟨max 1 L, fun l hl ↦ ?_⟩
  have hl1 : 0 < l := lt_of_lt_of_le Nat.zero_lt_one ((max_le_iff.mp hl).1)
  have hlL : (L : ℝ) ≤ l := Nat.cast_le.mpr ((max_le_iff.mp hl).2)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
  have hstep_lt : 1 / ((l * n : ℕ) : ℝ) < |‖gridPoint n i‖ - 1 / 4| := by
    rw [Nat.cast_mul, div_lt_iff₀ (mul_pos hlR hnR)]
    have h1 : 1 < (L : ℝ) * ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|) :=
      (div_lt_iff₀ (mul_pos hnR hpos)).mp hL
    have h2 : (L : ℝ) * ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|) ≤
        (l : ℝ) * ((n : ℝ) * |‖gridPoint n i‖ - 1 / 4|) :=
      mul_le_mul_of_nonneg_right hlL (mul_nonneg hnR.le hpos.le)
    linarith
  have hdist := (norm_gridPoint_sub_unit_le hl1 hn i d hd).trans_lt hstep_lt
  simp only [sampleGrid_apply]
  rcases lt_or_gt_of_ne hnorm with hlt | hgt
  · have hmem0 : gridPoint n i ∈ jumpDiskSet := mem_jumpDiskSet.mpr hlt.le
    have hmem1 : gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) ∈ jumpDiskSet := by
      rw [mem_jumpDiskSet]
      have htri : ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d)‖ ≤
          ‖gridPoint n i‖ +
            ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) - gridPoint n i‖ :=
        norm_le_insert' _ _
      have habs : |‖gridPoint n i‖ - 1 / 4| = 1 / 4 - ‖gridPoint n i‖ := by
        linarith [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    rw [jumpIndicatorFun_of_mem c hmem1, jumpIndicatorFun_of_mem c hmem0]
  · have hnmem0 : gridPoint n i ∉ jumpDiskSet := by
      rw [mem_jumpDiskSet, not_le]
      exact hgt
    have hnmem1 : gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d) ∉ jumpDiskSet := by
      rw [mem_jumpDiskSet, not_le]
      have htri : ‖gridPoint n i‖ ≤
          ‖gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d)‖ +
            ‖gridPoint n i - gridPoint (l * n) (((l : ℤ) * i.1, (l : ℤ) * i.2) - d)‖ :=
        norm_le_insert' _ _
      rw [norm_sub_rev] at htri
      have habs : |‖gridPoint n i‖ - 1 / 4| = ‖gridPoint n i‖ - 1 / 4 :=
        abs_of_pos (sub_pos.mpr hgt)
      linarith
    rw [jumpIndicatorFun_of_notMem c hnmem1, jumpIndicatorFun_of_notMem c hnmem0]

private lemma norm_zero_pair_le_one :
    ‖WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]‖ ≤ 1 := by
  have h0 : WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext k; fin_cases k <;> simp
  rw [h0, norm_zero]
  exact zero_le_one

/-- **Interior constancy of `diffConvLayer` with `jumpDiffKernelVert`** (lines 581–585):
for any $n > 0$ and $i \in [n]^2$ with $\|i/n\| \neq 1/4$,
$\mathrm{Diff}^{l \cdot n}(\kappa_{\mathrm{vert}}, u^{l \cdot n})_{l \cdot i} = 0$ for all
sufficiently large $l$, and hence converges to $0$ as $l \to \infty$. -/
theorem eventually_diffConvLayer_jumpDiffKernelVert_eq_zero (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    ∀ᶠ l : ℕ in Filter.atTop,
      diffConvLayer (l * n) 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) (l * n))
        ((l : ℤ) * i.1, (l : ℤ) * i.2) = 0 := by
  have hd1 : ‖WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hev0 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (0, 0)
    norm_zero_pair_le_one
  have hev1 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (0, 1) hd1
  filter_upwards [Filter.eventually_ge_atTop 4, hev0, hev1] with l hl h0 h1
  have hl1 : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  rw [diffConvLayer_jumpDiffKernelVert_of_mem _ hli]
  have hsub0 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 0)) = ((l : ℤ) * i.1, (l : ℤ) * i.2) :=
    Prod.ext (sub_zero _) (sub_zero _)
  have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 1)) =
      ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) :=
    Prod.ext (sub_zero _) rfl
  rw [hsub0] at h0
  rw [hsub1] at h1
  rw [zeroPadGrid_of_mem _ _ hli, h0]
  by_cases hmem1 : ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n)
  · rw [zeroPadGrid_of_mem _ _ hmem1, h1, sub_self, mul_zero]
  · have hnmem_disk : gridPoint n i ∉ jumpDiskSet := by
      intro hmem
      have h0le := mem_jumpDiskSet.mp hmem
      have hgrid_eq : gridPoint n i ∈ omegaSet := jumpDiskSet_subset_omegaSet hmem
      have h1_ioo := (mem_omegaSet.mp hgrid_eq).2
      simp only [gridPoint_apply_one, Set.mem_Ioo] at h1_ioo
      have hmem_box : ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n) := by
        rw [mem_centeredBoxFinset,
          mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        dsimp only
        rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        have hdiv0 : (((l : ℤ) * i.1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.1 : ℝ) / n := by
          push_cast; field_simp
        have hdiv1 : (((l : ℤ) * i.2 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
            (i.2 : ℝ) / n - 1 / ((l * n : ℕ) : ℝ) := by
          push_cast; field_simp
        have hbase := (mem_centeredBoxFinset n i).mp hi
        have hbase0 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp hbase.1
        refine ⟨by rwa [hdiv0], ?_⟩
        rw [hdiv1]
        have h1_ge : -(1 / 4 : ℝ) ≤ (i.2 : ℝ) / n := by
          have hcoord : |(i.2 : ℝ) / n| ≤ ‖gridPoint n i‖ := by
            simpa [abs_div, Real.norm_eq_abs, gridPoint_apply_one] using
              PiLp.norm_apply_le (gridPoint n i) (1 : Fin 2)
          exact (abs_le.mp (hcoord.trans h0le)).1
        have hln4R : (4 : ℝ) ≤ ((l * n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul hl hn)
        have hstep4 : 1 / ((l * n : ℕ) : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) hln4R
        have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, by linarith [h1_ioo.2]⟩
      exact hmem1 hmem_box
    rw [zeroPadGrid_of_notMem _ _ hmem1, jumpIndicatorFun_of_notMem c hnmem_disk, sub_self,
      mul_zero]

/-- Every grid point $i/n$ with $i \in [n]^2$ satisfies $\|i/n\| < 1 < 4$ (so the threshold
$\|i/n\| = 4$ written at `main.tex` line 585 is vacuous on $[n]^2$, whereas the true circle is
$\|i/n\| = 1/4$). -/
theorem norm_gridPoint_lt_four_of_mem {n : ℕ} {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) :
    ‖gridPoint n i‖ < 1 ∧ ‖gridPoint n i‖ ≠ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hi
  · have hmem := (mem_centeredBoxFinset n i).mp hi
    have h0 := abs_div_le_half_of_mem_centeredIndexFinset (n := n) hmem.1
    have h1 := abs_div_le_half_of_mem_centeredIndexFinset (n := n) hmem.2
    have hsq : ‖gridPoint n i‖ ^ 2 ≤ 1 / 2 := by
      rw [norm_sq_gridPoint]
      have ha : ((i.1 : ℝ) / n) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs ((i.1 : ℝ) / n)]
        nlinarith [abs_nonneg ((i.1 : ℝ) / n)]
      have hb : ((i.2 : ℝ) / n) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs ((i.2 : ℝ) / n)]
        nlinarith [abs_nonneg ((i.2 : ℝ) / n)]
      linarith
    have hlt1 : ‖gridPoint n i‖ < 1 := by
      nlinarith [norm_nonneg (gridPoint n i)]
    exact ⟨hlt1, ne_of_lt (by linarith)⟩

theorem tendsto_diffConvLayer_jumpDiffKernelVert_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.congr'
    ((eventually_diffConvLayer_jumpDiffKernelVert_eq_zero c hn hi hnorm).mono fun _ h ↦ h.symm)

theorem tendsto_discConvZero_jumpDiffKernelVert_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelVert
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_diffConvLayer_jumpDiffKernelVert_eq_zero c hn hi hnorm] with l hl hdiff
  rw [diffConvLayer_eq_of_kernelSum_zero (l * n) 3 kernelSum_jumpDiffKernelVert] at hdiff
  have hln_ne : ((l * n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_le_iff.mp hl) hn).ne'
  exact ((mul_eq_zero.mp hdiff).resolve_left hln_ne).symm

/-- **Interior constancy with `jumpDiffKernelHoriz`** (lines 581–585):
for any $n > 0$ and $i \in [n]^2$ with $\|i/n\| \neq 1/4$,
$\mathrm{Diff}^{l \cdot n}(\kappa_{\mathrm{horiz}}, u^{l \cdot n})_{l \cdot i} \to 0$ as
$l \to \infty$. -/
theorem tendsto_diffConvLayer_jumpDiffKernelHoriz_of_norm_ne (c : ℝ) {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hnorm : ‖gridPoint n i‖ ≠ 1 / 4) :
    Filter.Tendsto
      (fun l : ℕ ↦ diffConvLayer (l * n) 3 jumpDiffKernelHoriz
        (sampleGrid (jumpIndicatorFun c) (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  have hd1 : ‖WithLp.toLp 2 ![((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hev0 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (0, 0)
    norm_zero_pair_le_one
  have hev1 := eventually_sampleGrid_jumpIndicatorFun_eq_const (c := c) hn hnorm (1, 0) hd1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4, hev0, hev1] with l hl h0 h1
  have hl1 : 0 < l := by omega
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  rw [diffConvLayer_jumpDiffKernelHoriz_of_mem _ hli]
  have hsub0 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 0)) = ((l : ℤ) * i.1, (l : ℤ) * i.2) :=
    Prod.ext (sub_zero _) (sub_zero _)
  have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (1, 0)) =
      ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) :=
    Prod.ext rfl (sub_zero _)
  rw [hsub0] at h0
  rw [hsub1] at h1
  rw [zeroPadGrid_of_mem _ _ hli, h0]
  by_cases hmem1 : ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n)
  · rw [zeroPadGrid_of_mem _ _ hmem1, h1, sub_self, mul_zero]
  · have hnmem_disk : gridPoint n i ∉ jumpDiskSet := by
      intro hmem
      have h0le := mem_jumpDiskSet.mp hmem
      have hgrid_eq : gridPoint n i ∈ omegaSet := jumpDiskSet_subset_omegaSet hmem
      have h0_ioo := (mem_omegaSet.mp hgrid_eq).1
      simp only [gridPoint_apply_zero, Set.mem_Ioo] at h0_ioo
      have hmem_box : ((l : ℤ) * i.1 - 1, (l : ℤ) * i.2) ∈ centeredBoxFinset (l * n) := by
        rw [mem_centeredBoxFinset,
          mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        dsimp only
        rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
        have hdiv0 : (((l : ℤ) * i.1 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
            (i.1 : ℝ) / n - 1 / ((l * n : ℕ) : ℝ) := by
          push_cast; field_simp
        have hdiv1 : (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.2 : ℝ) / n := by
          push_cast; field_simp
        have hbase := (mem_centeredBoxFinset n i).mp hi
        have hbase1 := (mem_centeredIndexFinset_iff_div_mem_Ico hn).mp hbase.2
        refine ⟨?_, by rwa [hdiv1]⟩
        rw [hdiv0]
        have h0_ge : -(1 / 4 : ℝ) ≤ (i.1 : ℝ) / n := by
          have hcoord : |(i.1 : ℝ) / n| ≤ ‖gridPoint n i‖ := by
            simpa [abs_div, Real.norm_eq_abs, gridPoint_apply_zero] using
              PiLp.norm_apply_le (gridPoint n i) (0 : Fin 2)
          exact (abs_le.mp (hcoord.trans h0le)).1
        have hln4R : (4 : ℝ) ≤ ((l * n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul hl hn)
        have hstep4 : 1 / ((l * n : ℕ) : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) hln4R
        have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, by linarith [h0_ioo.2]⟩
      exact hmem1 hmem_box
    rw [zeroPadGrid_of_notMem _ _ hmem1, jumpIndicatorFun_of_notMem c hnmem_disk, sub_self,
      mul_zero]

/-- **Positive-jump evaluation for unscaled convolution** (line 595):
at any $i \in [n]^2$ with $(i_1, i_2 - 1) \in [n]^2$, $\|i/n\| > 1/4$, and
$\|(i_1, i_2 - 1)/n\| \le 1/4$, $(\kappa_{\mathrm{vert}} * u^n)_i = c$. -/
theorem discConvZero_jumpDiffKernelVert_eq_of_pos_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n)
    (hgt : 1 / 4 < ‖gridPoint n i‖)
    (hle_prev : ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4) :
    discConvZero 3 n jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = c := by
  rw [discConvZero_jumpDiffKernelVert_of_mem _ hi, zeroPadGrid_of_mem _ _ hi_prev,
    zeroPadGrid_of_mem _ _ hi, sampleGrid_apply, sampleGrid_apply]
  have hmem_prev : gridPoint n (i.1, i.2 - 1) ∈ jumpDiskSet := mem_jumpDiskSet.mpr hle_prev
  have hnmem : gridPoint n i ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    exact hgt
  rw [jumpIndicatorFun_of_mem c hmem_prev, jumpIndicatorFun_of_notMem c hnmem, sub_zero]

/-- **Positive-jump evaluation for `diffConvLayer`** (line 589):
at any positive jump $i \in [n]^2$, $\mathrm{Diff}^n(\kappa_{\mathrm{vert}}, u^n)_i = n\,c$. -/
theorem diffConvLayer_jumpDiffKernelVert_eq_of_pos_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n)
    (hgt : 1 / 4 < ‖gridPoint n i‖)
    (hle_prev : ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4) :
    diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = (n : ℝ) * c := by
  rw [diffConvLayer_eq_of_kernelSum_zero n 3 kernelSum_jumpDiffKernelVert,
    discConvZero_jumpDiffKernelVert_eq_of_pos_jump c hi hi_prev hgt hle_prev]

/-- **Negative-jump evaluation for unscaled convolution** (line 595):
at any $i \in [n]^2$ with $(i_1, i_2 - 1) \in [n]^2$, $\|i/n\| \le 1/4$, and
$\|(i_1, i_2 - 1)/n\| > 1/4$, $(\kappa_{\mathrm{vert}} * u^n)_i = -c$. -/
theorem discConvZero_jumpDiffKernelVert_eq_of_neg_jump (c : ℝ) {n : ℕ}
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n)
    (hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n)
    (hle : ‖gridPoint n i‖ ≤ 1 / 4)
    (hgt : 1 / 4 < ‖gridPoint n (i.1, i.2 - 1)‖) :
    discConvZero 3 n jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = -c := by
  rw [discConvZero_jumpDiffKernelVert_of_mem _ hi, zeroPadGrid_of_mem _ _ hi_prev,
    zeroPadGrid_of_mem _ _ hi, sampleGrid_apply, sampleGrid_apply]
  have hnmem_prev : gridPoint n (i.1, i.2 - 1) ∉ jumpDiskSet := by
    rw [mem_jumpDiskSet, not_le]
    exact hgt
  have hmem : gridPoint n i ∈ jumpDiskSet := mem_jumpDiskSet.mpr hle
  rw [jumpIndicatorFun_of_notMem c hnmem_prev, jumpIndicatorFun_of_mem c hmem, zero_sub]

/-- **Existence of a boundary jump grid index for every $n \ge 5$** (line 589):
for every $n \ge 5$, $i_n = (0, \lfloor n/4 \rfloor + 1) \in [n]^2$ satisfies
$(i_{n,1}, i_{n,2} - 1) \in [n]^2$, $\|i_n / n\| > 1/4$, and $\|(i_{n,1}, i_{n,2} - 1)/n\| \le 1/4$,
so $\mathrm{Diff}^n(\kappa_{\mathrm{vert}}, u^n)_{i_n} = n\,c$. -/
theorem exists_pos_jump_gridPoint (c : ℝ) {n : ℕ} (hn : 5 ≤ n) :
    ∃ i ∈ centeredBoxFinset n,
      (i.1, i.2 - 1) ∈ centeredBoxFinset n ∧
      1 / 4 < ‖gridPoint n i‖ ∧
      ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4 ∧
      diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n) i = (n : ℝ) * c := by
  let k : ℕ := n / 4
  let i : ℤ × ℤ := ((0 : ℤ), ((k + 1 : ℕ) : ℤ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : i ∈ centeredBoxFinset n := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    dsimp only [i, k]
    omega
  have hi_prev : (i.1, i.2 - 1) ∈ centeredBoxFinset n := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]
    dsimp only [i, k]
    omega
  have hgt : 1 / 4 < ‖gridPoint n i‖ := by
    have hnorm : ‖gridPoint n i‖ = ((k + 1 : ℕ) : ℝ) / n := by
      rw [EuclideanSpace.norm_eq]
      simp only [i, gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
        Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0), Fin.sum_univ_two,
        Fin.isValue, zero_add]
      exact Real.sqrt_sq (by positivity)
    rw [hnorm, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hn_pos]
    have hnat : 1 * n < (k + 1) * 4 := by dsimp only [k]; omega
    exact_mod_cast hnat
  have hle_prev : ‖gridPoint n (i.1, i.2 - 1)‖ ≤ 1 / 4 := by
    have hnorm : ‖gridPoint n (i.1, i.2 - 1)‖ = (k : ℝ) / n := by
      have heq : (i.1, i.2 - 1) = ((0 : ℤ), (k : ℤ)) := by
        dsimp only [i]; push_cast; ext <;> simp
      rw [heq, EuclideanSpace.norm_eq]
      simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
        Int.cast_natCast, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0),
        Fin.sum_univ_two, Fin.isValue, zero_add]
      exact Real.sqrt_sq (by positivity)
    rw [hnorm, div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    have hnat : k * 4 ≤ 1 * n := by dsimp only [k]; omega
    exact_mod_cast hnat
  exact ⟨i, hi, hi_prev, hgt, hle_prev,
    diffConvLayer_jumpDiffKernelVert_eq_of_pos_jump c hi hi_prev hgt hle_prev⟩

/-- **Boundary sup-norm divergence** (line 587): for every $c > 0$,
$\|\mathrm{Diff}^n(\kappa_{\mathrm{vert}}, u^n)\|_\infty \to \infty$ as $n \to \infty$. -/
theorem tendsto_supNorm_diffConvLayer_jumpIndicatorFun {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦
        supNorm n (diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n)))
      Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * c) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  refine Filter.eventually_atTop.mpr ⟨5, fun n hn ↦ ?_⟩
  obtain ⟨i, hi, _, _, _, hval⟩ := exists_pos_jump_gridPoint c hn
  have habs := abs_le_supNorm
    (diffConvLayer n 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun c) n)) hi
  rw [hval, abs_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hc)] at habs
  exact habs

/-- Smooth radial function $f(x) = 1 - \|x\|^2$ on $\mathbb{R}^2$, which is non-constant with
non-vanishing gradient on $\overline{B_{1/4}(0)} \setminus \{0\}$, yet whose unscaled discrete
convolution $(\kappa_{\mathrm{vert}} * f^{l \cdot n})_{l \cdot i} \to 0$ as $l \to \infty$
(lines 593–595). -/
noncomputable def smoothRadialFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ‖x‖ ^ 2

theorem smoothRadialFun_def :
    smoothRadialFun = fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2 := by
  rfl

@[simp, grind =] theorem smoothRadialFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    smoothRadialFun x = 1 - ‖x‖ ^ 2 := by
  rfl

theorem contDiff_smoothRadialFun : ContDiff ℝ (⊤ : WithTop ℕ∞) smoothRadialFun := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hfun : smoothRadialFun =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (p0 y * p0 y + p1 y * p1 y) := by
    ext y
    rw [smoothRadialFun_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p0, p1, Real.norm_eq_abs, sq]
  rw [hfun]
  exact contDiff_const.sub ((p0.contDiff.mul p0.contDiff).add (p1.contDiff.mul p1.contDiff))

theorem gradient_smoothRadialFun (x : EuclideanSpace ℝ (Fin 2)) :
    gradient smoothRadialFun x = (-2 : ℝ) • x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p0 y)
      (p0 x • p0 + p0 x • p0) x :=
    p0.hasFDerivAt.mul p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p1 y * p1 y)
      (p1 x • p1 + p1 x • p1) x :=
    p1.hasFDerivAt.mul p1.hasFDerivAt
  have hfun : smoothRadialFun =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (p0 y * p0 y + p1 y * p1 y) := by
    ext y
    rw [smoothRadialFun_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p0, p1, Real.norm_eq_abs, sq]
  have hsub : HasGradientAt smoothRadialFun ((-2 : ℝ) • x) x := by
    rw [HasGradientAt, hfun]
    refine ((hasFDerivAt_const (1 : ℝ) x).sub (h0.add h1)).congr_fderiv ?_
    ext v
    simp [p0, p1, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  exact hsub.gradient

theorem gradient_smoothRadialFun_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient smoothRadialFun x ≠ 0 := by
  rw [gradient_smoothRadialFun]
  exact smul_ne_zero (by norm_num) hx

/-- Unscaled convolution vanishes in the interior limit even for `smoothRadialFun` (line 594):
for any $n > 0$ and $i \in [n]^2$ with $i/n \in \Omega = (-0.5, 0.5)^2$,
$(\kappa_{\mathrm{vert}} * f^{l \cdot n})_{l \cdot i} \to 0$ as $l \to \infty$. -/
theorem tendsto_discConvZero_jumpDiffKernelVert_smoothRadialFun {n : ℕ} (hn : 0 < n)
    {i : ℤ × ℤ} (hi : i ∈ centeredBoxFinset n) (hi_omega : gridPoint n i ∈ omegaSet) :
    Filter.Tendsto
      (fun l : ℕ ↦ discConvZero 3 (l * n) jumpDiffKernelVert
        (sampleGrid smoothRadialFun (l * n)) ((l : ℤ) * i.1, (l : ℤ) * i.2))
      Filter.atTop (𝓝 0) := by
  have hd1 : ‖WithLp.toLp 2 ![((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)]‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have h1_mem : (i.2 : ℝ) / n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    have h := (mem_omegaSet.mp hi_omega).2
    simpa [gridPoint_apply_one] using h
  let gap : ℝ := min ((i.2 : ℝ) / n - (-1 / 2)) (1 / 2 - (i.2 : ℝ) / n)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr h1_mem.1) (sub_pos.mpr h1_mem.2)
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ((n : ℝ) * gap))
  have hcont : Continuous smoothRadialFun :=
    continuous_const.sub (continuous_norm.pow 2)
  have hlim_sub : Filter.Tendsto
      (fun l : ℕ ↦ smoothRadialFun (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1)) -
        smoothRadialFun (gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2)))
      Filter.atTop (𝓝 0) := by
    have hpt1 : Filter.Tendsto
        (fun l : ℕ ↦ gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1))
        Filter.atTop (𝓝 (gridPoint n i)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero_norm' (a := fun l : ℕ ↦ 1 / ((l * n : ℕ) : ℝ)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with l hl
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsub1 : (((l : ℤ) * i.1, (l : ℤ) * i.2) - (0, 1)) =
            ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) := Prod.ext (sub_zero _) rfl
        simpa [hsub1] using norm_gridPoint_sub_unit_le (Nat.succ_le_iff.mp hl) hn i (0, 1) hd1
      · have hmul : Filter.Tendsto (fun l : ℕ ↦ ((l * n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          simpa [Nat.cast_mul] using
            Filter.Tendsto.atTop_mul_const (Nat.cast_pos.mpr hn) tendsto_natCast_atTop_atTop
        exact (tendsto_inv_atTop_zero.comp hmul).congr fun l ↦ by simp [one_div]
    have hpt0 : Filter.Tendsto
        (fun l : ℕ ↦ gridPoint (l * n) ((l : ℤ) * i.1, (l : ℤ) * i.2))
        Filter.atTop (𝓝 (gridPoint n i)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with l hl
      exact (gridPoint_mul_left (Nat.succ_le_iff.mp hl).ne' i).symm
    have hsub := ((hcont.tendsto (gridPoint n i)).comp hpt1).sub
      ((hcont.tendsto (gridPoint n i)).comp hpt0)
    simpa [sub_self] using hsub
  refine hlim_sub.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨max 1 L, fun l hl ↦ ?_⟩
  have hl1 : 0 < l := lt_of_lt_of_le Nat.zero_lt_one ((max_le_iff.mp hl).1)
  have hlL : (L : ℝ) ≤ l := Nat.cast_le.mpr ((max_le_iff.mp hl).2)
  have hli := mul_mem_centeredBoxFinset_jump hl1 hn hi
  have hli_prev : ((l : ℤ) * i.1, (l : ℤ) * i.2 - 1) ∈ centeredBoxFinset (l * n) := by
    have h := (mem_centeredBoxFinset (l * n) _).mp hli
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl1
    refine (mem_centeredBoxFinset (l * n) _).mpr ⟨h.1, ?_⟩
    rw [mem_centeredIndexFinset_iff_div_mem_Ico (Nat.mul_pos hl1 hn)]
    have hdiv : (((l : ℤ) * i.2 - 1 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) =
        (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) - 1 / ((l * n : ℕ) : ℝ) := by
      push_cast; ring
    have hdiv_base : (((l : ℤ) * i.2 : ℤ) : ℝ) / ((l * n : ℕ) : ℝ) = (i.2 : ℝ) / n := by
      push_cast; field_simp
    have hstep_lt : 1 / ((l * n : ℕ) : ℝ) < gap := by
      rw [Nat.cast_mul, div_lt_iff₀ (mul_pos hlR hnR)]
      have h1 : 1 < (L : ℝ) * ((n : ℝ) * gap) :=
        (div_lt_iff₀ (mul_pos hnR hgap_pos)).mp hL
      have h2' : (L : ℝ) * ((n : ℝ) * gap) ≤ (l : ℝ) * ((n : ℝ) * gap) :=
        mul_le_mul_of_nonneg_right hlL (mul_nonneg hnR.le hgap_pos.le)
      linarith
    have hgap_lo : gap ≤ (i.2 : ℝ) / n - (-1 / 2) := min_le_left _ _
    have hgap_hi : gap ≤ 1 / 2 - (i.2 : ℝ) / n := min_le_right _ _
    have hstep_pos : (0 : ℝ) < 1 / ((l * n : ℕ) : ℝ) := by positivity
    rw [hdiv, hdiv_base]
    exact ⟨by linarith, by linarith⟩
  dsimp only
  rw [discConvZero_jumpDiffKernelVert_of_mem _ hli, zeroPadGrid_of_mem _ _ hli_prev,
    zeroPadGrid_of_mem _ _ hli, sampleGrid_apply, sampleGrid_apply]

end JumpConvolutionAnalysis

/-! ### 4. Concrete Numerical Witnesses (`n = 5`, `c = 2`) -/

section ConcreteWitnesses

private lemma norm_gridPoint_five_zero_two : ‖gridPoint 5 (0, 2)‖ = 2 / 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
    Int.cast_ofNat, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0),
    Fin.sum_univ_two, Fin.isValue, zero_add]
  exact Real.sqrt_sq (show (0 : ℝ) ≤ 2 / 5 by norm_num)

private lemma norm_gridPoint_five_zero_one : ‖gridPoint 5 (0, 1)‖ = 1 / 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
    Int.cast_one, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs, zero_pow (by decide : 2 ≠ 0),
    Fin.sum_univ_two, Fin.isValue, zero_add]
  exact Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 5 by norm_num)

private lemma norm_gridPoint_five_zero_neg_one : ‖gridPoint 5 (0, -1)‖ = 1 / 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
    Int.cast_neg, Int.cast_one, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs,
    zero_pow (by decide : 2 ≠ 0), Fin.sum_univ_two, Fin.isValue, zero_add]
  rw [neg_div, neg_sq]
  exact Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 5 by norm_num)

private lemma norm_gridPoint_five_zero_neg_two : ‖gridPoint 5 (0, -2)‖ = 2 / 5 := by
  rw [EuclideanSpace.norm_eq]
  simp only [gridPoint_apply_zero, gridPoint_apply_one, Int.cast_zero, zero_div,
    Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs,
    zero_pow (by decide : 2 ≠ 0), Fin.sum_univ_two, Fin.isValue, zero_add]
  rw [neg_div, neg_sq]
  exact Real.sqrt_sq (show (0 : ℝ) ≤ 2 / 5 by norm_num)

/-- Concrete $n = 5, c = 2$ differential layer witness at the positive jump index $i = (0, 2)$:
$\mathrm{Diff}^5(\kappa_{\mathrm{vert}}, u^5)_{(0, 2)} = 5 \cdot 2 = 10$. -/
theorem diffConvLayer_five_two_witness :
    diffConvLayer 5 3 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun 2) 5) (0, 2) = 10 := by
  have hi : ((0 : ℤ), (2 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((0 : ℤ), (1 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hgt : 1 / 4 < ‖gridPoint 5 (0, 2)‖ := by linarith [norm_gridPoint_five_zero_two]
  have hle_prev : ‖gridPoint 5 (0, 1)‖ ≤ 1 / 4 := by linarith [norm_gridPoint_five_zero_one]
  rw [diffConvLayer_jumpDiffKernelVert_eq_of_pos_jump 2 hi hi_prev hgt hle_prev]
  norm_num

/-- Concrete $n = 5, c = 2$ unscaled convolution witness at the positive jump index $i = (0, 2)$:
$(\kappa_{\mathrm{vert}} * u^5)_{(0, 2)} = 2$. -/
theorem discConvZero_five_two_witness :
    discConvZero 3 5 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun 2) 5) (0, 2) = 2 := by
  have hi : ((0 : ℤ), (2 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((0 : ℤ), (1 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hgt : 1 / 4 < ‖gridPoint 5 (0, 2)‖ := by linarith [norm_gridPoint_five_zero_two]
  have hle_prev : ‖gridPoint 5 (0, 1)‖ ≤ 1 / 4 := by linarith [norm_gridPoint_five_zero_one]
  exact discConvZero_jumpDiffKernelVert_eq_of_pos_jump 2 hi hi_prev hgt hle_prev

/-- Concrete $n = 5, c = 2$ unscaled convolution witness at the negative jump index $i = (0, -1)$:
$(\kappa_{\mathrm{vert}} * u^5)_{(0, -1)} = -2$. -/
theorem discConvZero_five_neg_two_witness :
    discConvZero 3 5 jumpDiffKernelVert (sampleGrid (jumpIndicatorFun 2) 5) (0, -1) = -2 := by
  have hi : ((0 : ℤ), (-1 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hi_prev : ((0 : ℤ), (-2 : ℤ)) ∈ centeredBoxFinset 5 := by
    rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset]; omega
  have hle : ‖gridPoint 5 (0, -1)‖ ≤ 1 / 4 := by linarith [norm_gridPoint_five_zero_neg_one]
  have hgt : 1 / 4 < ‖gridPoint 5 (0, -2)‖ := by linarith [norm_gridPoint_five_zero_neg_two]
  exact discConvZero_jumpDiffKernelVert_eq_of_neg_jump 2 hi hi_prev hle hgt

end ConcreteWitnesses

end Papers.arxiv_2608_05839
