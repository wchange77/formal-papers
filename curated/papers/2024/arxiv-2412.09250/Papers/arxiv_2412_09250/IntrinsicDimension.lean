module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessalam Ed-dib, Zhanibek Datbayev, Amine
   Mohamed Aboussalah, "GeLoRA: Geometric Adaptive Ranks For Efficient LoRA Fine-tuning",
   arXiv:2412.09250 (v1), https://arxiv.org/abs/2412.09250v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Intrinsic Dimensionality, Helical Curve Example, and Two-Nearest-Neighbors Pareto Estimator

This module formalizes Appendix A.1 (`Project/Appendix/mathematical_formalism.tex`, lines 4–109)
and Section 3.3 (`Project/Approach/methodology.tex`, lines 3–8) of *GeLoRA: Geometric Adaptive
Ranks For Efficient LoRA Fine-tuning* by Abdessalam Ed-dib, Zhanibek Datbayev, and Amine Mohamed
Aboussalah (`arXiv:2412.09250v1`).

We define local $C^\infty$ Euclidean chart parameterizations (`HasLocalSmoothChart`) and intrinsic
dimensionality (`intrinsicDim`), prove that every nonempty $d$-dimensional $C^\infty$ embedded
submanifold (`Manifold.IsEmbeddedSubmanifold`) has `intrinsicDim M = d`, prove that the helical
curve $\mathbf{x}(t) = (r \cos t, r \sin t, c t)$ in $\mathbb{R}^3$ ($c \ne 0$) is a $1$-dimensional
smooth embedded submanifold with intrinsic dimension $1$, and formalize the Two-Nearest-Neighbors
(TwoNN) Pareto distribution laws and log-log linear regression estimator on
`ProbabilityTheory.paretoMeasure`.

## Main declarations

* `Papers.arxiv_2412_09250.HasLocalSmoothChart`: local $d$-dimensional $C^\infty$ Euclidean
  parameterization of a subset $\mathcal{M} \subseteq \mathbb{R}^D$.
* `Papers.arxiv_2412_09250.intrinsicDim`: minimal local smooth chart dimension of $\mathcal{M}$.
* `Papers.arxiv_2412_09250.hasLocalSmoothChart_of_isEmbeddedSubmanifold`,
  `Papers.arxiv_2412_09250.not_hasLocalSmoothChart_of_lt_of_isEmbeddedSubmanifold`,
  `Papers.arxiv_2412_09250.intrinsicDim_eq_of_isEmbeddedSubmanifold`: equivalence between
  `intrinsicDim` and canonical `Manifold.IsEmbeddedSubmanifold` dimension.
* `Papers.arxiv_2412_09250.helixMap`, `Papers.arxiv_2412_09250.helixSet`,
  `Papers.arxiv_2412_09250.isEmbeddedSubmanifold_helixSet`,
  `Papers.arxiv_2412_09250.intrinsicDim_helixSet_eq_one`: helical curve example in $\mathbb{R}^3$.
* `Papers.arxiv_2412_09250.twoNNParetoPDF_eq`, `Papers.arxiv_2412_09250.twoNNParetoCDF_eq`,
  `Papers.arxiv_2412_09250.twoNN_log_log_identity`, `Papers.arxiv_2412_09250.twoNN_slope_eq`,
  `Papers.arxiv_2412_09250.twoNNLeastSquaresEst`,
  `Papers.arxiv_2412_09250.twoNNLeastSquaresEst_exact`: TwoNN Pareto PDF/CDF, log-log identity,
  and through-the-origin least-squares slope recovery.

## Source correspondence

* Formalized version: `arXiv:2412.09250v1` (`template.tex`).
* Definition A.1 (`Project/Appendix/mathematical_formalism.tex`, line 6): `HasLocalSmoothChart`,
  `intrinsicDim`, `hasLocalSmoothChart_of_isEmbeddedSubmanifold`,
  `intrinsicDim_eq_of_isEmbeddedSubmanifold`.
* Example A.1 & Figure 3 (`\label{fig:helical}`,
  `Project/Appendix/mathematical_formalism.tex`, line 12): `helixMap`, `helixSet`,
  `contDiff_helixMap`, `injective_helixMap`, `isEmbeddedSubmanifold_helixSet`,
  `intrinsicDim_helixSet_eq_one`.
* TwoNN Pareto PDF/CDF & log-log estimator (`Project/Approach/methodology.tex`, line 4;
  `Project/Appendix/mathematical_formalism.tex`, lines 44–98): `twoNNRatio_ge_one`,
  `twoNNParetoPDF_eq`, `twoNNParetoCDF_eq`, `twoNN_ccdf_eq`, `twoNN_log_log_identity`,
  `twoNN_slope_eq`, `twoNNLeastSquaresEst`, `twoNNLeastSquaresEst_exact`,
  `twoNN_empiricalCDF_mem_Ioo`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Manifold Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2412_09250

section IntrinsicDimensionality

/-- A subset `M ⊆ EuclideanSpace ℝ (Fin D)` admits a local `d`-dimensional smooth Euclidean chart
if every point `x ∈ M` has an open neighborhood `U` and a smooth (`C^∞`) map
`φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)` such that `Set.range φ ∩ U = M ∩ U`. -/
def HasLocalSmoothChart {D : ℕ} (M : Set (EuclideanSpace ℝ (Fin D))) (d : ℕ) : Prop :=
  ∀ x ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin D)))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)),
    IsOpen U ∧ x ∈ U ∧ ContDiff ℝ ∞ φ ∧ Set.range φ ∩ U = M ∩ U

lemma hasLocalSmoothChart_def {D : ℕ} (M : Set (EuclideanSpace ℝ (Fin D))) (d : ℕ) :
    HasLocalSmoothChart M d =
      (∀ x ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin D)))
        (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)),
        IsOpen U ∧ x ∈ U ∧ ContDiff ℝ ∞ φ ∧ Set.range φ ∩ U = M ∩ U) := by
  rfl

@[simp]
lemma hasLocalSmoothChart_iff {D : ℕ} {M : Set (EuclideanSpace ℝ (Fin D))} {d : ℕ} :
    HasLocalSmoothChart M d ↔
      ∀ x ∈ M, ∃ (U : Set (EuclideanSpace ℝ (Fin D)))
        (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)),
        IsOpen U ∧ x ∈ U ∧ ContDiff ℝ ∞ φ ∧ Set.range φ ∩ U = M ∩ U := by
  rfl

/-- The full ambient space `Set.univ ⊆ ℝ^D` admits a global `D`-dimensional smooth Euclidean
parameterization via the identity map. -/
theorem hasLocalSmoothChart_univ (D : ℕ) :
    HasLocalSmoothChart (Set.univ : Set (EuclideanSpace ℝ (Fin D))) D := by
  intro x _
  refine ⟨Set.univ, id, isOpen_univ, Set.mem_univ x, contDiff_id, ?_⟩
  simp

/-- Intrinsic dimensionality of a subset `M ⊆ EuclideanSpace ℝ (Fin D)`, defined as the smallest
coordinate dimension `d : ℕ` for which `M` admits a local `d`-dimensional smooth Euclidean
parameterization. -/
noncomputable def intrinsicDim {D : ℕ} (M : Set (EuclideanSpace ℝ (Fin D))) : ℕ :=
  sInf {d : ℕ | HasLocalSmoothChart M d}

lemma intrinsicDim_def {D : ℕ} (M : Set (EuclideanSpace ℝ (Fin D))) :
    intrinsicDim M = sInf {d : ℕ | HasLocalSmoothChart M d} := by
  rfl

/-- If `M` admits a local `d`-dimensional smooth chart, then `intrinsicDim M ≤ d`. -/
theorem intrinsicDim_le_of_hasLocalSmoothChart {D d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))} (h : HasLocalSmoothChart M d) :
    intrinsicDim M ≤ d := by
  exact Nat.sInf_le h

/-- Whenever `M` admits at least one smooth local chart dimension, `M` admits a smooth local chart
of dimension `intrinsicDim M`. -/
theorem hasLocalSmoothChart_intrinsicDim {D : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))} (hex : ∃ d, HasLocalSmoothChart M d) :
    HasLocalSmoothChart M (intrinsicDim M) := by
  obtain ⟨d, hd⟩ := hex
  exact Nat.sInf_mem (s := {k : ℕ | HasLocalSmoothChart M k}) ⟨d, hd⟩

private noncomputable def unitIntervalDiffeo (t : ℝ) : ℝ :=
  t / Real.sqrt (1 + t ^ 2)

private lemma contDiff_unitIntervalDiffeo : ContDiff ℝ ∞ unitIntervalDiffeo := by
  refine contDiff_id.div ?_ fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity

private lemma abs_unitIntervalDiffeo_lt_one (t : ℝ) : |unitIntervalDiffeo t| < 1 := by
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [unitIntervalDiffeo, abs_div, abs_of_pos hpos, div_lt_one hpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

private lemma range_unitIntervalDiffeo : Set.range unitIntervalDiffeo = Set.Ioo (-1) 1 := by
  ext y
  simp only [Set.mem_range, Set.mem_Ioo]
  constructor
  · rintro ⟨t, rfl⟩
    exact abs_lt.mp (abs_unitIntervalDiffeo_lt_one t)
  · rintro ⟨hneg, hpos⟩
    have hy2 : y ^ 2 < 1 := by nlinarith
    have h1my2 : 0 < 1 - y ^ 2 := by linarith
    refine ⟨y / Real.sqrt (1 - y ^ 2), ?_⟩
    have hsqrt_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1my2
    have hsum : 1 + (y / Real.sqrt (1 - y ^ 2)) ^ 2 = 1 / (1 - y ^ 2) := by
      rw [div_pow, Real.sq_sqrt h1my2.le]
      field_simp [h1my2.ne']
      ring
    rw [unitIntervalDiffeo, hsum, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hsqrt_pos.ne']

private noncomputable def ballParam {d : ℕ} (z₀ : Fin d → ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i ↦ z₀ i + δ * unitIntervalDiffeo (u i)

private lemma contDiff_ballParam {d : ℕ} (z₀ : Fin d → ℝ) (δ : ℝ) :
    ContDiff ℝ ∞ (ballParam z₀ δ) := by
  rw [contDiff_pi]
  intro i
  have hcoord : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap).contDiff
  exact contDiff_const.add (contDiff_const.mul (contDiff_unitIntervalDiffeo.comp hcoord))

private lemma range_ballParam {d : ℕ} (z₀ : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Set.range (ballParam z₀ δ) = Metric.ball z₀ δ := by
  ext z
  simp only [Set.mem_range, Metric.mem_ball, dist_pi_lt_iff hδ]
  constructor
  · rintro ⟨u, rfl⟩ i
    simp only [ballParam, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_unitIntervalDiffeo_lt_one (u i))
  · intro hz
    have hex : ∀ i : Fin d, ∃ t : ℝ, z₀ i + δ * unitIntervalDiffeo t = z i := by
      intro i
      have hi : |(z i - z₀ i) / δ| < 1 := by
        rw [abs_div, abs_of_pos hδ, div_lt_one hδ]
        simpa [Real.dist_eq] using hz i
      have hmem : (z i - z₀ i) / δ ∈ Set.range unitIntervalDiffeo := by
        rw [range_unitIntervalDiffeo]
        exact abs_lt.mp hi
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, ?_⟩
      rw [ht]
      field_simp [hδ.ne']
      ring
    choose t ht using hex
    refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm t, funext fun i ↦ ?_⟩
    exact ht i

/-- Every `d`-dimensional `C^∞` embedded submanifold `M ⊆ ℝ^D` admits a local `d`-dimensional
`C^∞` Euclidean chart parameterization. -/
theorem hasLocalSmoothChart_of_isEmbeddedSubmanifold {D d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ d M) :
    HasLocalSmoothChart M d := by
  intro x hxM
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff _ _ _ _).mp hM
  obtain ⟨e, hx_src, hslice, _, hesymm_mdiff⟩ := hcharts x hxM
  have hesymm_diff : ContDiffOn ℝ ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.mp hesymm_mdiff
  let z₀ : Fin d → ℝ := (e x).1
  have hex2 : (e x).2 = 0 := (hslice x hx_src).mp hxM
  have hz₀_tgt : (z₀, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈
      e.target := by
    have hex_eq : (z₀, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) = e x :=
      Prod.ext rfl hex2.symm
    rw [hex_eq]
    exact e.map_source hx_src
  have hW_open : IsOpen {z : Fin d → ℝ |
      (z, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈ e.target} :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball_tgt⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀_tgt
  let U : Set (EuclideanSpace ℝ (Fin D)) :=
    e.source ∩ e ⁻¹' (Metric.ball z₀ δ ×ˢ Set.univ)
  have hU_open : IsOpen U :=
    e.continuousOn.isOpen_inter_preimage e.open_source (Metric.isOpen_ball.prod isOpen_univ)
  have hxU : x ∈ U := ⟨hx_src, Metric.mem_ball_self hδ, Set.mem_univ _⟩
  let pairMap : EuclideanSpace ℝ (Fin d) →
      (Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ) :=
    fun u ↦ (ballParam z₀ δ u, 0)
  have hpair_smooth : ContDiff ℝ ∞ pairMap :=
    (contDiff_ballParam z₀ δ).prodMk contDiff_const
  have hpair_mem : ∀ u, pairMap u ∈ e.target := by
    intro u
    apply hball_tgt
    rw [← range_ballParam z₀ hδ]
    exact ⟨u, rfl⟩
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D) := fun u ↦ e.symm (pairMap u)
  have hφ_smooth : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    exact (hesymm_diff.contDiffAt (e.open_target.mem_nhds (hpair_mem u))).comp u
      hpair_smooth.contDiffAt
  refine ⟨U, φ, hU_open, hxU, hφ_smooth, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨u, rfl⟩, hyU⟩
    refine ⟨?_, hyU⟩
    have hy_src : φ u ∈ e.source := e.map_target (hpair_mem u)
    rw [hslice (φ u) hy_src]
    have heφ : e (φ u) = pairMap u := e.right_inv (hpair_mem u)
    rw [heφ]
  · rintro ⟨hyM, hyU⟩
    refine ⟨?_, hyU⟩
    have hy_src : y ∈ e.source := hyU.1
    have hy_ball : (e y).1 ∈ Metric.ball z₀ δ := hyU.2.1
    have hy2 : (e y).2 = 0 := (hslice y hy_src).mp hyM
    rw [← range_ballParam z₀ hδ] at hy_ball
    obtain ⟨u, hu⟩ := hy_ball
    refine ⟨u, ?_⟩
    have hpair_eq : pairMap u = e y := Prod.ext hu hy2.symm
    change e.symm (pairMap u) = y
    rw [hpair_eq]
    exact e.left_inv hy_src

/-- A nonempty `d`-dimensional `C^∞` embedded submanifold `M ⊆ ℝ^D` cannot admit a `k`-dimensional
smooth local chart for any `k < d`. -/
theorem not_hasLocalSmoothChart_of_lt_of_isEmbeddedSubmanifold {D d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ d M)
    (hne : M.Nonempty) (hkd : k < d) :
    ¬ HasLocalSmoothChart M k := by
  intro hchart
  obtain ⟨x, hxM⟩ := hne
  obtain ⟨_, hcharts⟩ := (Manifold.isEmbeddedSubmanifold_iff _ _ _ _).mp hM
  obtain ⟨e, hx_src, hslice, he_mdiff, _⟩ := hcharts x hxM
  have he_diff : ContDiffOn ℝ ∞ e e.source := contMDiffOn_iff_contDiffOn.mp he_mdiff
  obtain ⟨U₁, φ, hU₁_open, hxU₁, hφ_smooth, hrange⟩ := hchart x hxM
  let U₂ : Set (EuclideanSpace ℝ (Fin D)) := e.source ∩ U₁
  have hU₂_open : IsOpen U₂ := e.open_source.inter hU₁_open
  have hxU₂ : x ∈ U₂ := ⟨hx_src, hxU₁⟩
  let O : Set (EuclideanSpace ℝ (Fin k)) := φ ⁻¹' U₂
  have hO_open : IsOpen O := hφ_smooth.continuous.isOpen_preimage _ hU₂_open
  let g : EuclideanSpace ℝ (Fin k) → (Fin d → ℝ) := fun u ↦ (e (φ u)).1
  have hg_diff : DifferentiableOn ℝ g O := by
    intro u hu
    have hφu_src : φ u ∈ e.source := hu.1
    have he_at : DifferentiableAt ℝ e (φ u) :=
      (he_diff.contDiffAt (e.open_source.mem_nhds hφu_src)).differentiableAt (by simp)
    have hfst : DifferentiableAt ℝ
        (Prod.fst : (Fin d → ℝ) ×
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ) → (Fin d → ℝ))
        (e (φ u)) := differentiable_fst.differentiableAt
    exact (hfst.comp u
      (he_at.comp u (hφ_smooth.differentiable (by simp) u))).differentiableWithinAt
  have hdim_lt : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) < Module.finrank ℝ (Fin d → ℝ) := by
    simpa [finrank_euclideanSpace_fin, Module.finrank_fin_fun] using hkd
  have hnull : MeasureTheory.volume (g '' O) = 0 :=
    hg_diff.addHaar_image_eq_zero_of_finrank_lt_finrank MeasureTheory.volume hdim_lt
  let V₂ := e.target ∩ e.symm ⁻¹' U₂
  have hV₂_open : IsOpen V₂ :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU₂_open
  have hex2 : (e x).2 = 0 := (hslice x hx_src).mp hxM
  have hex_V₂ : ((e x).1, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈
      V₂ := by
    have hex_eq : ((e x).1, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) =
        e x := Prod.ext rfl hex2.symm
    rw [hex_eq]
    refine ⟨e.map_source hx_src, ?_⟩
    simp only [Set.mem_preimage, e.left_inv hx_src]
    exact hxU₂
  have hslice_open : IsOpen {z : Fin d → ℝ |
      (z, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈ V₂} :=
    hV₂_open.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball_V₂⟩ := Metric.isOpen_iff.mp hslice_open (e x).1 hex_V₂
  have hball_sub : Metric.ball (e x).1 δ ⊆ g '' O := by
    intro z hz
    have hzV₂ := hball_V₂ hz
    let y := e.symm (z, 0)
    have hy_tgt : (z, (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - d) → ℝ)) ∈
        e.target := hzV₂.1
    have hyU₂ : y ∈ U₂ := hzV₂.2
    have hy_src : y ∈ e.source := hyU₂.1
    have hey : e y = (z, 0) := e.right_inv hy_tgt
    have hyM : y ∈ M := by
      rw [hslice y hy_src, hey]
    have hy_mem : y ∈ Set.range φ ∩ U₁ := by
      rw [hrange]
      exact ⟨hyM, hyU₂.2⟩
    obtain ⟨u, hu⟩ := hy_mem.1
    have huO : u ∈ O := by
      change φ u ∈ U₂
      rw [hu]
      exact hyU₂
    refine ⟨u, huO, ?_⟩
    change (e (φ u)).1 = z
    rw [hu, hey]
  have hball_zero : MeasureTheory.volume (Metric.ball (e x).1 δ) = 0 :=
    MeasureTheory.measure_mono_null hball_sub hnull
  exact (Metric.measure_ball_pos MeasureTheory.volume (e x).1 hδ).ne' hball_zero

/-- For any nonempty `d`-dimensional `C^∞` embedded submanifold `M ⊆ ℝ^D`, its intrinsic
dimensionality equals `d`. -/
theorem intrinsicDim_eq_of_isEmbeddedSubmanifold {D d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin D))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ d M)
    (hne : M.Nonempty) :
    intrinsicDim M = d := by
  have hchart_d : HasLocalSmoothChart M d := hasLocalSmoothChart_of_isEmbeddedSubmanifold hM
  have hle : intrinsicDim M ≤ d := intrinsicDim_le_of_hasLocalSmoothChart hchart_d
  have hmem : HasLocalSmoothChart M (intrinsicDim M) :=
    hasLocalSmoothChart_intrinsicDim ⟨d, hchart_d⟩
  by_contra hne_d
  have hlt : intrinsicDim M < d := lt_of_le_of_ne hle hne_d
  exact not_hasLocalSmoothChart_of_lt_of_isEmbeddedSubmanifold hM hne hlt hmem

end IntrinsicDimensionality

section HelixExample

/-- Parametric helical curve `x(t) = (r cos t, r sin t, c t)` in `EuclideanSpace ℝ (Fin 3)` with
radius `r` and vertical pitch `c`. -/
noncomputable def helixMap (r c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos t, r * Real.sin t, c * t]

/-- The helical curve subset `Set.range (helixMap r c) ⊆ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def helixSet (r c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range (helixMap r c)

lemma helixSet_def (r c : ℝ) : helixSet r c = Set.range (helixMap r c) := by rfl

@[simp]
lemma helixMap_apply_zero (r c t : ℝ) : helixMap r c t 0 = r * Real.cos t := by rfl

@[simp]
lemma helixMap_apply_one (r c t : ℝ) : helixMap r c t 1 = r * Real.sin t := by rfl

@[simp]
lemma helixMap_apply_two (r c t : ℝ) : helixMap r c t 2 = c * t := by rfl

/-- The helical curve `helixSet r c` is nonempty. -/
theorem helixSet_nonempty (r c : ℝ) : (helixSet r c).Nonempty := by
  exact ⟨helixMap r c 0, 0, rfl⟩

/-- For `c ≠ 0`, the helical parameterization `helixMap r c : ℝ → ℝ³` is globally injective. -/
theorem injective_helixMap {r c : ℝ} (hc : c ≠ 0) :
    Function.Injective (helixMap r c) := by
  intro t₁ t₂ h
  have h2 : helixMap r c t₁ 2 = helixMap r c t₂ 2 := congrFun (congrArg WithLp.ofLp h) 2
  simp only [helixMap_apply_two] at h2
  exact mul_left_cancel₀ hc h2

private noncomputable def helixCoords (r c t : ℝ) : Fin 3 → ℝ :=
  ![r * Real.cos t, r * Real.sin t, c * t]

private lemma helixMap_eq_equiv_symm (r c t : ℝ) :
    helixMap r c t = (EuclideanSpace.equiv (Fin 3) ℝ).symm (helixCoords r c t) := by
  ext i
  fin_cases i <;> rfl

/-- The helical parameterization `helixMap r c` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_helixMap (r c : ℝ) :
    ContDiff ℝ ∞ (helixMap r c) := by
  have hfn : helixMap r c = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ helixCoords r c :=
    funext (helixMap_eq_equiv_symm r c)
  rw [hfn]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const.mul contDiff_id

/-- The derivative vector of `helixMap r c` at `t` is `(-r sin t, r cos t, c)`. -/
theorem hasDerivAt_helixMap (r c t : ℝ) :
    HasDerivAt (helixMap r c) !₂[-r * Real.sin t, r * Real.cos t, c] t := by
  have hfn : helixMap r c = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ helixCoords r c :=
    funext (helixMap_eq_equiv_symm r c)
  rw [hfn]
  have hfderiv : HasFDerivAt (helixCoords r c)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | ⟨0, _⟩ => ContinuousLinearMap.toSpanSingleton ℝ (-r * Real.sin t)
        | ⟨1, _⟩ => ContinuousLinearMap.toSpanSingleton ℝ (r * Real.cos t)
        | ⟨2, _⟩ => ContinuousLinearMap.toSpanSingleton ℝ c) t := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [helixCoords, neg_mul] using ((Real.hasDerivAt_cos t).const_mul r).hasFDerivAt
    · simpa [helixCoords] using ((Real.hasDerivAt_sin t).const_mul r).hasFDerivAt
    · simpa [helixCoords] using ((hasDerivAt_id t).const_mul c).hasFDerivAt
  have hcoord : HasDerivAt (helixCoords r c) ![-r * Real.sin t, r * Real.cos t, c] t := by
    convert hfderiv.hasDerivAt using 1
    ext i
    fin_cases i <;> simp
  have hvec : (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-r * Real.sin t, r * Real.cos t, c] =
      !₂[-r * Real.sin t, r * Real.cos t, c] := by
    ext i
    fin_cases i <;> rfl
  rw [← hvec]
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    t hcoord

/-- For `r ^ 2 + c ^ 2 ≠ 0`, the velocity vector `(-r sin t, r cos t, c)` is nonzero at every
`t : ℝ`, so `helixMap r c` is a smooth immersion. -/
theorem helixMap_deriv_ne_zero {r c : ℝ} (hrc : r ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    !₂[-r * Real.sin t, r * Real.cos t, c] ≠ (0 : EuclideanSpace ℝ (Fin 3)) := by
  intro h0
  have c0 : -r * Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
  have c1 : r * Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
  have c2 : c = 0 := congrFun (congrArg WithLp.ofLp h0) 2
  have hsum : (-r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 + c ^ 2 = r ^ 2 + c ^ 2 := by
    calc
      (-r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 + c ^ 2
        = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + c ^ 2 := by ring
      _ = r ^ 2 * 1 + c ^ 2 := by rw [Real.sin_sq_add_cos_sq]
      _ = r ^ 2 + c ^ 2 := by ring
  conv_lhs at hsum => rw [c0, c1, c2]
  norm_num at hsum
  exact hrc hsum.symm

/-- For nonzero vertical pitch `c ≠ 0`, the helical curve `helixSet r c ⊆ ℝ³` is a `1`-dimensional
`C^∞` embedded submanifold of `ℝ³`. -/
theorem isEmbeddedSubmanifold_helixSet {r c : ℝ} (hc : c ≠ 0) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ 1 (helixSet r c) := by
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin 1 → ℝ) (G := Fin 2 → ℝ)
    (by simp) (by simp [hfin3]) fun y _ ↦ ?_
  let fwd : EuclideanSpace ℝ (Fin 3) → (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
    fun x ↦ (fun _ ↦ x 2 / c, ![x 0 - r * Real.cos (x 2 / c), x 1 - r * Real.sin (x 2 / c)])
  let bwd : (Fin 1 → ℝ) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ !₂[p.2 0 + r * Real.cos (p.1 0), p.2 1 + r * Real.sin (p.1 0), c * p.1 0]
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    ext i
    fin_cases i
    · simp [fwd, bwd]
    · simp [fwd, bwd]
    · simp [fwd, bwd, mul_div_cancel₀ _ hc]
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨u, w⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · fin_cases i
      simp [fwd, bwd, mul_div_cancel_left₀ _ hc]
    · fin_cases j <;> simp [fwd, bwd, mul_div_cancel_left₀ _ hc]
  have hfwd_smooth : ContDiff ℝ ∞ fwd := by
    have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) :=
      fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff
    have ht : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 / c) :=
      (hcoord 2).div_const c
    refine (contDiff_pi.mpr fun _ ↦ ht).prodMk (contDiff_pi.mpr fun j ↦ ?_)
    fin_cases j
    · exact (hcoord 0).sub (contDiff_const.mul (Real.contDiff_cos.comp ht))
    · exact (hcoord 1).sub (contDiff_const.mul (Real.contDiff_sin.comp ht))
  have hbwd_smooth : ContDiff ℝ ∞ bwd := by
    have hu0 : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
    have hw0 : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd
    have hw1 : ContDiff ℝ ∞ (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_snd
    have hfn : bwd = (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
          ![p.2 0 + r * Real.cos (p.1 0), p.2 1 + r * Real.sin (p.1 0), c * p.1 0] := by
      ext p i
      fin_cases i <;> rfl
    rw [hfn]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact hw0.add (contDiff_const.mul (Real.contDiff_cos.comp hu0))
    · exact hw1.add (contDiff_const.mul (Real.contDiff_sin.comp hu0))
    · exact contDiff_const.mul hu0
  let eHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfwd_smooth.continuous
      continuous_invFun := hbwd_smooth.continuous }
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    eHomeo.toOpenPartialHomeomorph
  refine ⟨e, Set.mem_univ y, ?_, contMDiffOn_iff_contDiffOn.mpr hfwd_smooth.contDiffOn,
    contMDiffOn_iff_contDiffOn.mpr hbwd_smooth.contDiffOn⟩
  rw [TauCeti.isSliceChart_iff]
  intro z _
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, helixSet, Set.mem_range]
  change (∃ t : ℝ, helixMap r c t = z) ↔ (fwd z).2 = 0
  constructor
  · rintro ⟨t, rfl⟩
    ext j
    fin_cases j <;> simp [fwd, helixMap, mul_div_cancel_left₀ _ hc]
  · intro hz
    have hz0 : z 0 - r * Real.cos (z 2 / c) = 0 := congrFun hz 0
    have hz1 : z 1 - r * Real.sin (z 2 / c) = 0 := congrFun hz 1
    refine ⟨z 2 / c, ?_⟩
    ext i
    fin_cases i
    · simp [helixMap, sub_eq_zero.mp hz0]
    · simp [helixMap, sub_eq_zero.mp hz1]
    · simp [helixMap, mul_div_cancel₀ _ hc]

/-- For nonzero vertical pitch `c ≠ 0` (in particular for `r > 0, c > 0`), the helical curve
`helixSet r c` in `ℝ³` has intrinsic dimensionality equal to `1`. -/
theorem intrinsicDim_helixSet_eq_one {r c : ℝ} (hc : c ≠ 0) :
    intrinsicDim (helixSet r c) = 1 :=
  intrinsicDim_eq_of_isEmbeddedSubmanifold (isEmbeddedSubmanifold_helixSet hc)
    (helixSet_nonempty r c)

end HelixExample

section TwoNNPareto

/-- Given positive first-nearest-neighbor distance `0 < r₁` and second-nearest-neighbor distance
`r₁ ≤ r₂`, the TwoNN distance ratio `μ = r₂ / r₁` satisfies `1 ≤ μ`. -/
theorem twoNNRatio_ge_one {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    1 ≤ r₂ / r₁ :=
  (one_le_div hr₁).mpr hle

/-- For intrinsic dimension parameter `d` and distance ratio `1 ≤ μ`, the Pareto probability
density `ProbabilityTheory.paretoPDFReal 1 d μ` equals `d * μ ^ (-d - 1)`. -/
theorem twoNNParetoPDF_eq {d μ : ℝ} (hμ : 1 ≤ μ) :
    ProbabilityTheory.paretoPDFReal 1 d μ = d * μ ^ (-d - 1) := by
  rw [ProbabilityTheory.paretoPDFReal, ite_eq_left hμ, Real.one_rpow, mul_one]
  have hexp : -(d + 1) = -d - 1 := by ring
  rw [hexp]

/-- For intrinsic dimension `0 < d` and distance ratio `1 ≤ μ`, the cumulative distribution
function of `ProbabilityTheory.paretoMeasure 1 d` equals `1 - μ ^ (-d)`. -/
theorem twoNNParetoCDF_eq {d μ : ℝ} (hd : 0 < d) (hμ : 1 ≤ μ) :
    ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 d) μ = 1 - μ ^ (-d) := by
  rw [ProbabilityTheory.cdf_paretoMeasure_eq_integral zero_lt_one hd]
  have hunion : Iic (1 : ℝ) ∪ Ioc 1 μ = Iic μ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (h | ⟨_, h⟩) <;> linarith
    · intro h
      by_cases h1 : x ≤ 1
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.mp h1, h⟩
  have hdisj : Disjoint (Iic (1 : ℝ)) (Ioc 1 μ) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
  have h1 : IntegrableOn (ProbabilityTheory.paretoPDFReal 1 d) (Iic 1) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine (integrableOn_zero (μ := volume) (s := Iio (1 : ℝ))).congr_fun ?_ measurableSet_Iio
    intro x hx
    rw [ProbabilityTheory.paretoPDFReal, ite_eq_right (not_le.mpr hx)]
  have h2 : IntegrableOn (ProbabilityTheory.paretoPDFReal 1 d) (Ioc 1 μ) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ d * x ^ (-(d + 1))) (Icc 1 μ) := by
      refine continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_)
      dsimp
      linarith [hx.1]
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun x hx ↦ by
        rw [ProbabilityTheory.paretoPDFReal, ite_eq_left hx.1.le, Real.one_rpow, mul_one])
      measurableSet_Ioc
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc h1 h2]
  have hleft : (∫ x in Iic (1 : ℝ), ProbabilityTheory.paretoPDFReal 1 d x) = 0 := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [ProbabilityTheory.paretoPDFReal, ite_eq_right (not_le.mpr hx)]
  have hright : (∫ x in Ioc 1 μ, ProbabilityTheory.paretoPDFReal 1 d x) = 1 - μ ^ (-d) := by
    rw [← intervalIntegral.integral_of_le hμ]
    have hcongr : ∀ x ∈ Set.uIcc 1 μ,
        ProbabilityTheory.paretoPDFReal 1 d x = d * x ^ (-(d + 1)) := by
      intro x hx
      rw [Set.uIcc_of_le hμ] at hx
      rw [ProbabilityTheory.paretoPDFReal, ite_eq_left hx.1, Real.one_rpow, mul_one]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_rpow]
    · have hexp : -(d + 1) + 1 = -d := by ring
      rw [hexp, Real.one_rpow]
      have hd_ne : -d ≠ 0 := neg_ne_zero.mpr hd.ne'
      field_simp [hd_ne]
      ring
    · right
      refine ⟨by linarith, fun h0 ↦ ?_⟩
      rw [Set.uIcc_of_le hμ] at h0
      linarith [h0.1]
  rw [hleft, hright, zero_add]

/-- Complementary Pareto CDF identity: for `0 < d` and `1 ≤ μ`,
`1 - cdf (paretoMeasure 1 d) μ = μ ^ (-d)`. -/
theorem twoNN_ccdf_eq {d μ : ℝ} (hd : 0 < d) (hμ : 1 ≤ μ) :
    1 - ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 d) μ = μ ^ (-d) := by
  rw [twoNNParetoCDF_eq hd hμ]
  ring

/-- Log-log linear regression identity for the TwoNN Pareto law: for `0 < d` and `1 ≤ μ`,
`-log (1 - cdf (paretoMeasure 1 d) μ) = d * log μ`. -/
theorem twoNN_log_log_identity {d μ : ℝ} (hd : 0 < d) (hμ : 1 ≤ μ) :
    -Real.log (1 - ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 d) μ) =
      d * Real.log μ := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  rw [twoNN_ccdf_eq hd hμ, Real.log_rpow hμ_pos]
  ring

/-- Single-point TwoNN slope recovery: for `0 < d` and `1 < μ`,
`-log (1 - cdf (paretoMeasure 1 d) μ) / log μ = d`. -/
theorem twoNN_slope_eq {d μ : ℝ} (hd : 0 < d) (hμ : 1 < μ) :
    -Real.log (1 - ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 d) μ) /
      Real.log μ = d := by
  have hlog_ne : Real.log μ ≠ 0 := (Real.log_pos hμ).ne'
  rw [twoNN_log_log_identity hd hμ.le]
  exact mul_div_cancel_right₀ d hlog_ne

/-- Through-the-origin ordinary least-squares slope estimator fitting log-ratios `x i = log (μ i)`
against transformed complementary CDF values `y i = -log (1 - F i)`. -/
noncomputable def twoNNLeastSquaresEst {m : ℕ} (μ y : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, Real.log (μ i) * y i) / ∑ i : Fin m, (Real.log (μ i)) ^ 2

lemma twoNNLeastSquaresEst_def {m : ℕ} (μ y : Fin m → ℝ) :
    twoNNLeastSquaresEst μ y =
      (∑ i : Fin m, Real.log (μ i) * y i) / ∑ i : Fin m, (Real.log (μ i)) ^ 2 := by
  rfl

/-- Exact consistency of the through-the-origin least-squares TwoNN estimator on exact Pareto
complementary CDF evaluations whenever at least one ratio satisfies `1 < μ i₀`. -/
theorem twoNNLeastSquaresEst_exact {m : ℕ} {d : ℝ} (hd : 0 < d)
    {μ : Fin m → ℝ} (hμ : ∀ i, 1 ≤ μ i) {i₀ : Fin m} (hi₀ : 1 < μ i₀) :
    twoNNLeastSquaresEst μ
        (fun i ↦ -Real.log (1 - ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 d) (μ i)))
      = d := by
  rw [twoNNLeastSquaresEst_def]
  have hnum : (∑ i : Fin m, Real.log (μ i) *
      (-Real.log (1 - ProbabilityTheory.cdf (ProbabilityTheory.paretoMeasure 1 d) (μ i)))) =
      d * ∑ i : Fin m, (Real.log (μ i)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [twoNN_log_log_identity hd (hμ i)]
    ring
  have hden_pos : 0 < ∑ i : Fin m, (Real.log (μ i)) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (Real.log_pos hi₀)⟩
  rw [hnum, mul_div_cancel_right₀ d hden_pos.ne']

/-- Empirical CDF interiority: for sample rank `1 ≤ i` and `i < N`, the empirical CDF `i / N` and
its complement `1 - i / N` both lie strictly inside `(0, 1)`. -/
theorem twoNN_empiricalCDF_mem_Ioo {i N : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < N) :
    (i : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 - (i : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hiltR : (i : ℝ) < N := Nat.cast_lt.mpr hi_lt
  have hdiv_lt : (i : ℝ) / (N : ℝ) < 1 := (div_lt_one hNR).mpr hiltR
  have hdiv_pos : 0 < (i : ℝ) / (N : ℝ) := div_pos hiR hNR
  exact ⟨⟨hdiv_pos, hdiv_lt⟩, ⟨by linarith, by linarith⟩⟩

end TwoNNPareto

end Papers.arxiv_2412_09250
