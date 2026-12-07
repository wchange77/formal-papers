module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Dynamics.Interval.LogisticErgodic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poincaré–SWRF Equivalence, Coarse-Grained L¹ Convergence, and Dirac TV-Norm Erratum

Formalization under standard Lean axioms of the Poincaré–SWRF equivalence argument,
coarse-grained finite-partition $L^1$ convergence, and a formal refutation of the
Radon–Nikodym / total-variation convergence claim in Moriya (`arXiv:2506.16847v1`):

1. **Empirical Poincaré Measures**: `PhaseSpace3D`, `PhasePoint3D`, `poincareEmpiricalMeasure`,
   `poincareEmpiricalProbMeasure`, `poincareEmpiricalMeasure_apply_real`, and
   `integral_poincareEmpiricalMeasure`.
2. **SWRF Surface Density and Pushforward Measure**: `swrfOutwardFlux`, `swrfUnnormalizedFlux`,
   `swrfPartitionZ`, `swrfSurfaceDensity`, `swrfDensityMeasure`,
   `isProbabilityMeasure_swrfDensityMeasure`, `nullSingletonClass_swrfDensityMeasure`,
   `swrfPushforwardMeasure`, `integral_swrfPushforwardMeasure`, and
   `integral_swrfPushforwardMeasure_withDensity`.
3. **Ergodic Birkhoff and Weak-* Convergence**: `ae_tendsto_poincare_weak`,
   `ae_tendsto_poincare_forall_testFun`, `ae_tendsto_poincare_testFun`,
   `ae_tendsto_poincare_indicator`, `ae_tendsto_poincare_weak_phaseSpace`, and
   `ae_tendsto_poincare_weak_phasePoint`.
4. **Coarse-Grained Finite-Partition $L^1$ Equivalence**: `poincareBinProb`, `swrfBinProb`,
   `tendsto_poincare_partition_l1_of_tendsto_weak`, `ae_tendsto_poincare_partition_l1`,
   `ae_tendsto_poincare_partition_l1_unshifted`, `sum_finpartition_abs_measureReal_sub_le_tvDist`,
   and `sum_partition_abs_poincare_sub_le_tvDist`.
5. **Erratum Refutations**: `erratum_poincare_not_ac`, `erratum_poincare_dirac_tv_dist`,
   `erratum_poincare_not_tendsto_tvDist_zero`, `nullSingletonClass_arcsineMeasure`, and
   `erratum_poincare_logistic_witness`.

## Source correspondence

* `ACH_16.tex` (`arXiv:2506.16847v1`):
  Section 3.4 (`\label{sec:EquivalenceDynamicalSystemsTheory}`, `\ref{eq:poincare_density}`–
  `\ref{eq:equivalence_condition}`) and Appendix G (`\label{sec:equivalence_proof}`,
  `\ref{eq:empirical_measure}`, `\ref{eq:equivalence_condition_repeat}`, Steps (i)–(v)).

## Formalization Notes

* Appendix G (`\ref{sec:equivalence_proof}`, Steps (i) and (iv)) asserts that
  $\mu_{\mathrm{P}}^{(N)} = \frac{1}{N} \sum_{n=1}^N \delta_{(\mathbf{r}_n, \hat{\mathbf{k}}_n)}$
  admits a Lebesgue Radon–Nikodym density and converges in total variation ($L^1$ density norm) to
  $\rho_{\mathrm{SWRF}}$.
  For every atomless probability measure $\nu$ and $N \ge 1$, `erratum_poincare_not_ac` and
  `erratum_poincare_dirac_tv_dist` prove $\mu_{\mathrm{P}}^{(N)} \not\ll \nu$ and
  $d_{\mathrm{TV}}(\mu_{\mathrm{P}}^{(N)}, \nu) = 2$; valid convergence is weak-*
  (`ae_tendsto_poincare_weak`) and coarse-grained finite-partition $L^1$ convergence on
  $\mu_{\mathrm{SWRF}}$-null-boundary cells (`ae_tendsto_poincare_partition_l1`).
* In Appendix G Step (ii), the normalization denominator omits restriction to outward directions
  $\hat{\mathbf{n}}(\mathbf{r}') \cdot \hat{\mathbf{k}}' > 0$; `swrfOutwardFlux` takes
  `max 0 ⟪normalVec r, k⟫`.
-/

public section

namespace Papers.arxiv_2506_16847

open Filter Function MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Section 1: 3D Optical Phase Space and Empirical Poincaré Measures -/

section PhaseSpaceAndEmpirical

/-- Unconstrained 3D position–direction optical phase space $\mathbb{R}^3 \times \mathbb{R}^3$. -/
abbrev PhaseSpace3D : Type := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Unit-direction 3D optical phase space $\mathbb{R}^3 \times S^2$. -/
abbrev PhasePoint3D : Type :=
  EuclideanSpace ℝ (Fin 3) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Compactness of bounded position–direction boxes in `PhaseSpace3D`. -/
theorem isCompact_phaseSpace3D_closedBall (R : ℝ) :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 1)

/-- Compactness of bounded position–sphere cylinders in `PhasePoint3D`. -/
theorem isCompact_phasePoint3D_closedBall (R : ℝ) :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (isCompact_closedBall 0 R).prod isCompact_univ

variable {Y : Type*} [MeasurableSpace Y]

/-- Finite-horizon empirical Poincaré measure $\frac{1}{N} \sum_{n=0}^{N-1} \delta_{r(n)}$. -/
noncomputable def poincareEmpiricalMeasure (r : ℕ → Y) (N : ℕ) : Measure Y :=
  MeasureTheory.occupationMeasure r N

lemma poincareEmpiricalMeasure_def (r : ℕ → Y) (N : ℕ) :
    poincareEmpiricalMeasure r N = MeasureTheory.occupationMeasure r N := (rfl)

@[simp, grind =] lemma poincareEmpiricalMeasure_zero (r : ℕ → Y) :
    poincareEmpiricalMeasure r 0 = 0 := by
  rw [poincareEmpiricalMeasure_def, MeasureTheory.occupationMeasure_zero]

@[simp, grind =] lemma poincareEmpiricalMeasure_one (r : ℕ → Y) :
    poincareEmpiricalMeasure r 1 = Measure.dirac (r 0) := by
  rw [poincareEmpiricalMeasure_def, MeasureTheory.occupationMeasure_one]

lemma poincareEmpiricalMeasure_apply (r : ℕ → Y) (N : ℕ) {s : Set Y} (hs : MeasurableSet s) :
    poincareEmpiricalMeasure r N s =
      (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.range N, s.indicator 1 (r n) := by
  rw [poincareEmpiricalMeasure_def, MeasureTheory.occupationMeasure_apply r N hs]

/-- For $N \ge 1$, `poincareEmpiricalMeasure r N` has total mass $1$. -/
lemma poincareEmpiricalMeasure_univ (r : ℕ → Y) {N : ℕ} (hN : 1 ≤ N) :
    poincareEmpiricalMeasure r N Set.univ = 1 := by
  rw [poincareEmpiricalMeasure_def]
  exact MeasureTheory.occupationMeasure_univ r (Nat.one_le_iff_ne_zero.mp hN)

/-- For $N \ge 1$, `poincareEmpiricalMeasure r N` is a probability measure. -/
lemma isProbabilityMeasure_poincareEmpiricalMeasure (r : ℕ → Y) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (poincareEmpiricalMeasure r N) := ⟨poincareEmpiricalMeasure_univ r hN⟩

/-- Empirical visit frequency formula for `(poincareEmpiricalMeasure r N).real s` ($N \ge 1$). -/
lemma poincareEmpiricalMeasure_apply_real (r : ℕ → Y) {N : ℕ} (hN : 1 ≤ N) {s : Set Y}
    (hs : MeasurableSet s) :
    (poincareEmpiricalMeasure r N).real s =
      (N : ℝ)⁻¹ * by classical exact (((Finset.range N).filter fun n ↦ r n ∈ s).card : ℝ) := by
  classical
  have _ := isProbabilityMeasure_poincareEmpiricalMeasure r hN
  have hcard : ∑ n ∈ Finset.range N, s.indicator (1 : Y → ℝ≥0∞) (r n) =
      (((Finset.range N).filter fun n ↦ r n ∈ s).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : r n ∈ s <;> simp [hn]
  rw [Measure.real, poincareEmpiricalMeasure_apply r N hs, hcard, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Bochner integral of a strongly measurable observable against `poincareEmpiricalMeasure`. -/
lemma integral_poincareEmpiricalMeasure_real_of_stronglyMeasurable (r : ℕ → Y) (N : ℕ)
    {f : Y → ℝ} (hf : StronglyMeasurable f) :
    ∫ z, f z ∂(poincareEmpiricalMeasure r N) = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (r n) := by
  rw [poincareEmpiricalMeasure_def]
  exact MeasureTheory.integral_occupationMeasure_real_of_stronglyMeasurable r N hf

/-- Bochner integral of any real observable against `poincareEmpiricalMeasure` under
`[MeasurableSingletonClass Y]`. -/
lemma integral_poincareEmpiricalMeasure [MeasurableSingletonClass Y] (r : ℕ → Y) (N : ℕ)
    (f : Y → ℝ) :
    ∫ z, f z ∂(poincareEmpiricalMeasure r N) = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (r n) := by
  rw [poincareEmpiricalMeasure_def]
  simpa only [smul_eq_mul] using MeasureTheory.integral_occupationMeasure r N f

/-- Bundled `ProbabilityMeasure Y` given by `poincareEmpiricalMeasure r (N + 1)`. -/
noncomputable def poincareEmpiricalProbMeasure (r : ℕ → Y) (N : ℕ) : ProbabilityMeasure Y :=
  MeasureTheory.occupationProbMeasure r N

lemma poincareEmpiricalProbMeasure_def (r : ℕ → Y) (N : ℕ) :
    poincareEmpiricalProbMeasure r N = MeasureTheory.occupationProbMeasure r N := (rfl)

@[simp, grind =] lemma coe_poincareEmpiricalProbMeasure (r : ℕ → Y) (N : ℕ) :
    (poincareEmpiricalProbMeasure r N : Measure Y) = poincareEmpiricalMeasure r (N + 1) := by
  rw [poincareEmpiricalProbMeasure_def, poincareEmpiricalMeasure_def,
    MeasureTheory.coe_occupationProbMeasure]

@[simp, grind =] lemma poincareEmpiricalProbMeasure_apply (r : ℕ → Y) (N : ℕ) (s : Set Y) :
    poincareEmpiricalProbMeasure r N s = (poincareEmpiricalMeasure r (N + 1) s).toNNReal := by
  rw [poincareEmpiricalProbMeasure_def, poincareEmpiricalMeasure_def,
    MeasureTheory.occupationProbMeasure_apply]

end PhaseSpaceAndEmpirical

/-! ### Section 2: SWRF Invariant Surface Density and Pushforward Measure -/

section SWRFDensityAndPushforward

section SurfaceFlux
variable (surf : Set (EuclideanSpace ℝ (Fin 3)))
  (normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Outward surface-flux weight $\max(0, \hat{\mathbf{n}}(\mathbf{r}) \cdot \mathbf{k})$ on
`PhaseSpace3D`. -/
noncomputable def swrfOutwardFlux (p : PhaseSpace3D) : ℝ := max 0 (inner ℝ (normalVec p.1) p.2)

lemma swrfOutwardFlux_def :
    swrfOutwardFlux normalVec = fun p ↦ max 0 (inner ℝ (normalVec p.1) p.2) := (rfl)

@[simp, grind =] lemma swrfOutwardFlux_apply (p : PhaseSpace3D) :
    swrfOutwardFlux normalVec p = max 0 (inner ℝ (normalVec p.1) p.2) := (rfl)

/-- Nonnegativity of `swrfOutwardFlux`. -/
lemma swrfOutwardFlux_nonneg (p : PhaseSpace3D) : 0 ≤ swrfOutwardFlux normalVec p := by
  rw [swrfOutwardFlux_apply]; exact le_max_left 0 _

/-- Measurability of `swrfOutwardFlux` for measurable `normalVec`. -/
lemma measurable_swrfOutwardFlux {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hn : Measurable normalVec) : Measurable (swrfOutwardFlux normalVec) := by
  rw [swrfOutwardFlux_def]
  exact measurable_const.max
    ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))).measurable.comp
      ((hn.comp measurable_fst).prodMk measurable_snd))

/-- Unnormalized outward flux $\mathbf{1}_\Sigma(\mathbf{r})
\max(0, \hat{\mathbf{n}}(\mathbf{r}) \cdot \mathbf{k})$ on `PhaseSpace3D`. -/
noncomputable def swrfUnnormalizedFlux (p : PhaseSpace3D) : ℝ :=
  surf.indicator (fun _ ↦ (1 : ℝ)) p.1 * swrfOutwardFlux normalVec p

lemma swrfUnnormalizedFlux_def (p : PhaseSpace3D) :
    swrfUnnormalizedFlux surf normalVec p =
      surf.indicator (fun _ ↦ (1 : ℝ)) p.1 * swrfOutwardFlux normalVec p := (rfl)

/-- Nonnegativity of `swrfUnnormalizedFlux`. -/
lemma swrfUnnormalizedFlux_nonneg (p : PhaseSpace3D) :
    0 ≤ swrfUnnormalizedFlux surf normalVec p := by
  rw [swrfUnnormalizedFlux_def]
  exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (swrfOutwardFlux_nonneg normalVec p)

/-- Measurability of `swrfUnnormalizedFlux` for measurable `surf` and `normalVec`. -/
lemma measurable_swrfUnnormalizedFlux {surf : Set (EuclideanSpace ℝ (Fin 3))}
    (hsurf : MeasurableSet surf) {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hn : Measurable normalVec) : Measurable (swrfUnnormalizedFlux surf normalVec) := by
  have hfun : swrfUnnormalizedFlux surf normalVec =
      fun p ↦ surf.indicator (fun _ ↦ (1 : ℝ)) p.1 * swrfOutwardFlux normalVec p :=
    funext (swrfUnnormalizedFlux_def surf normalVec)
  rw [hfun]
  exact ((measurable_const.indicator hsurf).comp measurable_fst).mul (measurable_swrfOutwardFlux hn)

variable (μ_ref : Measure PhaseSpace3D)

/-- Partition normalization constant $Z = \int \mathbf{1}_\Sigma(\mathbf{r})
\max(0, \hat{\mathbf{n}}(\mathbf{r}) \cdot \mathbf{k}) \, d\mu_{\mathrm{ref}}$. -/
noncomputable def swrfPartitionZ : ℝ := ∫ p, swrfUnnormalizedFlux surf normalVec p ∂μ_ref

lemma swrfPartitionZ_def :
    swrfPartitionZ surf normalVec μ_ref = ∫ p, swrfUnnormalizedFlux surf normalVec p ∂μ_ref := (rfl)

/-- Nonnegativity of `swrfPartitionZ`. -/
lemma swrfPartitionZ_nonneg : 0 ≤ swrfPartitionZ surf normalVec μ_ref := by
  rw [swrfPartitionZ_def]; exact integral_nonneg (swrfUnnormalizedFlux_nonneg surf normalVec)

/-- Normalized invariant SWRF surface density on `PhaseSpace3D`. -/
noncomputable def swrfSurfaceDensity (p : PhaseSpace3D) : ℝ :=
  swrfUnnormalizedFlux surf normalVec p / swrfPartitionZ surf normalVec μ_ref

lemma swrfSurfaceDensity_def : swrfSurfaceDensity surf normalVec μ_ref = fun p ↦
    swrfUnnormalizedFlux surf normalVec p / swrfPartitionZ surf normalVec μ_ref := (rfl)

@[simp, grind =] lemma swrfSurfaceDensity_apply (p : PhaseSpace3D) :
    swrfSurfaceDensity surf normalVec μ_ref p =
      swrfUnnormalizedFlux surf normalVec p / swrfPartitionZ surf normalVec μ_ref := (rfl)

/-- Piecewise outward-cone representation of `swrfSurfaceDensity`. -/
lemma swrfSurfaceDensity_eq_ite (p : PhaseSpace3D) :
    swrfSurfaceDensity surf normalVec μ_ref p = by
      classical
      exact if p.1 ∈ surf ∧ 0 < inner ℝ (normalVec p.1) p.2 then
        inner ℝ (normalVec p.1) p.2 / swrfPartitionZ surf normalVec μ_ref else 0 := by
  classical
  rw [swrfSurfaceDensity_apply, swrfUnnormalizedFlux_def, swrfOutwardFlux_apply]
  by_cases hp : p.1 ∈ surf
  · by_cases hk : 0 < inner ℝ (normalVec p.1) p.2
    · simp [hp, hk, max_eq_right hk.le]
    · simp [hp, hk, max_eq_left (not_lt.mp hk)]
  · simp [hp]

/-- Nonnegativity of `swrfSurfaceDensity`. -/
lemma swrfSurfaceDensity_nonneg (p : PhaseSpace3D) :
    0 ≤ swrfSurfaceDensity surf normalVec μ_ref p := by
  rw [swrfSurfaceDensity_apply]
  exact div_nonneg (swrfUnnormalizedFlux_nonneg surf normalVec p)
    (swrfPartitionZ_nonneg surf normalVec μ_ref)

/-- Measurability of `swrfSurfaceDensity` for measurable `surf` and `normalVec`. -/
lemma measurable_swrfSurfaceDensity {surf : Set (EuclideanSpace ℝ (Fin 3))}
    (hsurf : MeasurableSet surf) {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hn : Measurable normalVec) (μ_ref : Measure PhaseSpace3D) :
    Measurable (swrfSurfaceDensity surf normalVec μ_ref) := by
  rw [swrfSurfaceDensity_def]; exact (measurable_swrfUnnormalizedFlux hsurf hn).div_const _

/-- Total integral of `swrfSurfaceDensity` equals $1$ whenever $Z > 0$. -/
theorem integral_swrfSurfaceDensity_eq_one {surf : Set (EuclideanSpace ℝ (Fin 3))}
    {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {μ_ref : Measure PhaseSpace3D} (hZ : 0 < swrfPartitionZ surf normalVec μ_ref) :
    ∫ p, swrfSurfaceDensity surf normalVec μ_ref p ∂μ_ref = 1 := by
  simp_rw [swrfSurfaceDensity_apply]; rw [integral_div, ← swrfPartitionZ_def, div_self hZ.ne']

/-- Measure induced by `swrfSurfaceDensity` with respect to reference measure `μ_ref`. -/
noncomputable def swrfDensityMeasure : Measure PhaseSpace3D :=
  μ_ref.withDensity (fun p ↦ ENNReal.ofReal (swrfSurfaceDensity surf normalVec μ_ref p))

lemma swrfDensityMeasure_def : swrfDensityMeasure surf normalVec μ_ref =
    μ_ref.withDensity (fun p ↦ ENNReal.ofReal (swrfSurfaceDensity surf normalVec μ_ref p)) := (rfl)

lemma swrfDensityMeasure_apply {s : Set PhaseSpace3D} (hs : MeasurableSet s) :
    swrfDensityMeasure surf normalVec μ_ref s =
      ∫⁻ p in s, ENNReal.ofReal (swrfSurfaceDensity surf normalVec μ_ref p) ∂μ_ref := by
  rw [swrfDensityMeasure_def, withDensity_apply _ hs]

/-- Total mass of `swrfDensityMeasure` equals $1$ when integrable with $Z > 0$. -/
theorem swrfDensityMeasure_univ {surf : Set (EuclideanSpace ℝ (Fin 3))}
    {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {μ_ref : Measure PhaseSpace3D} (hint : Integrable (swrfUnnormalizedFlux surf normalVec) μ_ref)
    (hZ : 0 < swrfPartitionZ surf normalVec μ_ref) :
    swrfDensityMeasure surf normalVec μ_ref Set.univ = 1 := by
  have hint_dens : Integrable (swrfSurfaceDensity surf normalVec μ_ref) μ_ref := by
    rw [swrfSurfaceDensity_def]; exact hint.div_const (swrfPartitionZ surf normalVec μ_ref)
  rw [swrfDensityMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_dens
      (Eventually.of_forall (swrfSurfaceDensity_nonneg surf normalVec μ_ref)),
    integral_swrfSurfaceDensity_eq_one hZ, ENNReal.ofReal_one]

/-- `swrfDensityMeasure` is a probability measure whenever integrable with $Z > 0$. -/
theorem isProbabilityMeasure_swrfDensityMeasure {surf : Set (EuclideanSpace ℝ (Fin 3))}
    {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {μ_ref : Measure PhaseSpace3D} (hint : Integrable (swrfUnnormalizedFlux surf normalVec) μ_ref)
    (hZ : 0 < swrfPartitionZ surf normalVec μ_ref) :
    IsProbabilityMeasure (swrfDensityMeasure surf normalVec μ_ref) :=
  ⟨swrfDensityMeasure_univ hint hZ⟩

/-- `swrfDensityMeasure` inherits `NullSingletonClass` from `μ_ref`. -/
theorem nullSingletonClass_swrfDensityMeasure [NullSingletonClass μ_ref] :
    NullSingletonClass (swrfDensityMeasure surf normalVec μ_ref) := by
  rw [swrfDensityMeasure_def]; infer_instance

/-- Bochner integral characterization of `swrfDensityMeasure`. -/
theorem integral_swrfDensityMeasure {surf : Set (EuclideanSpace ℝ (Fin 3))}
    (hsurf : MeasurableSet surf) {normalVec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hn : Measurable normalVec) (μ_ref : Measure PhaseSpace3D) (f : PhaseSpace3D → ℝ) :
    ∫ p, f p ∂(swrfDensityMeasure surf normalVec μ_ref) =
      ∫ p, swrfSurfaceDensity surf normalVec μ_ref p * f p ∂μ_ref := by
  have hmeas := (measurable_swrfSurfaceDensity hsurf hn μ_ref).ennreal_ofReal
  have htop : ∀ᵐ p ∂μ_ref, ENNReal.ofReal (swrfSurfaceDensity surf normalVec μ_ref p) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [swrfDensityMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas htop]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (swrfSurfaceDensity_nonneg surf normalVec μ_ref p),
    smul_eq_mul]

end SurfaceFlux

section Pushforward
variable {X₀ Y : Type*} [MeasurableSpace X₀] [MeasurableSpace Y]

/-- Theoretical SWRF pushforward measure $(\varphi_{\mathrm{SWRF}})_* \mu_0$ on phase space $Y$. -/
noncomputable def swrfPushforwardMeasure (μ₀ : Measure X₀) (φ_swrf : X₀ → Y) : Measure Y :=
  μ₀.map φ_swrf

lemma swrfPushforwardMeasure_def (μ₀ : Measure X₀) (φ_swrf : X₀ → Y) :
    swrfPushforwardMeasure μ₀ φ_swrf = μ₀.map φ_swrf := (rfl)

lemma swrfPushforwardMeasure_apply (μ₀ : Measure X₀) {φ_swrf : X₀ → Y}
    (hφ : AEMeasurable φ_swrf μ₀) {s : Set Y} (hs : MeasurableSet s) :
    swrfPushforwardMeasure μ₀ φ_swrf s = μ₀ (φ_swrf ⁻¹' s) := by
  rw [swrfPushforwardMeasure_def, Measure.map_apply_of_aemeasurable hφ hs]

/-- Pushforward of a probability measure under an a.e.-measurable deflection map is a probability
measure. -/
theorem isProbabilityMeasure_swrfPushforwardMeasure {μ₀ : Measure X₀} [IsProbabilityMeasure μ₀]
    {φ_swrf : X₀ → Y} (hφ : AEMeasurable φ_swrf μ₀) :
    IsProbabilityMeasure (swrfPushforwardMeasure μ₀ φ_swrf) := by
  rw [swrfPushforwardMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff hφ).mpr inferInstance

/-- Bochner integral characterization of `swrfPushforwardMeasure`. -/
theorem integral_swrfPushforwardMeasure {μ₀ : Measure X₀} {φ_swrf : X₀ → Y}
    (hφ : AEMeasurable φ_swrf μ₀) {f : Y → ℝ}
    (hf : AEStronglyMeasurable f (swrfPushforwardMeasure μ₀ φ_swrf)) :
    ∫ y, f y ∂(swrfPushforwardMeasure μ₀ φ_swrf) = ∫ x₀, f (φ_swrf x₀) ∂μ₀ := by
  rw [swrfPushforwardMeasure_def] at hf ⊢; exact integral_map hφ hf

/-- Bochner integral against `swrfPushforwardMeasure` for an incident density $p_0 \,
d\mu_{\mathrm{init}}$. -/
theorem integral_swrfPushforwardMeasure_withDensity {μ_init : Measure X₀} {p₀ : X₀ → ℝ}
    (hp₀_nonneg : ∀ x₀, 0 ≤ p₀ x₀) (hp₀_meas : Measurable p₀) {φ_swrf : X₀ → Y}
    (hφ : AEMeasurable φ_swrf (μ_init.withDensity (fun x₀ ↦ ENNReal.ofReal (p₀ x₀))))
    {f : Y → ℝ}
    (hf : AEStronglyMeasurable f
      (swrfPushforwardMeasure (μ_init.withDensity (fun x₀ ↦ ENNReal.ofReal (p₀ x₀))) φ_swrf)) :
    ∫ y, f y ∂(swrfPushforwardMeasure
        (μ_init.withDensity (fun x₀ ↦ ENNReal.ofReal (p₀ x₀))) φ_swrf) =
      ∫ x₀, p₀ x₀ * f (φ_swrf x₀) ∂μ_init := by
  have hp_enn := hp₀_meas.ennreal_ofReal
  have hp_top : ∀ᵐ x₀ ∂μ_init, ENNReal.ofReal (p₀ x₀) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_swrfPushforwardMeasure hφ hf,
    integral_withDensity_eq_integral_toReal_smul hp_enn hp_top]
  refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hp₀_nonneg x₀), smul_eq_mul]

/-- An injective measurable deflection map preserves `NullSingletonClass`. -/
theorem nullSingletonClass_swrfPushforwardMeasure_of_injective [MeasurableSingletonClass Y]
    {μ₀ : Measure X₀} [NullSingletonClass μ₀] {φ_swrf : X₀ → Y}
    (hφ : Measurable φ_swrf) (hinj : Injective φ_swrf) :
    NullSingletonClass (swrfPushforwardMeasure μ₀ φ_swrf) := by
  refine ⟨fun y ↦ ?_⟩
  rw [swrfPushforwardMeasure_apply μ₀ hφ.aemeasurable (measurableSet_singleton y)]
  exact ((Set.subsingleton_singleton).preimage hinj).measure_zero μ₀

end Pushforward

end SWRFDensityAndPushforward

/-! ### Section 3: Ergodic Birkhoff and Weak-* Convergence -/

section ErgodicWeakConvergence

/-- **Birkhoff indicator convergence** on any measurable cell $A \subseteq Y$. -/
theorem ae_tendsto_poincare_indicator {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MeasurableSpace Y]
    {φ : X → Y} (hφ : Measurable φ) {A : Set Y} (hA : MeasurableSet A) :
    ∀ᵐ x₀ ∂μ,
      Tendsto (fun N : ℕ ↦ (poincareEmpiricalMeasure (fun t ↦ φ (T^[t] x₀)) N).real A) atTop
        (𝓝 ((swrfPushforwardMeasure μ φ).real A)) := by
  have hmap_real : μ.real (φ ⁻¹' A) = (swrfPushforwardMeasure μ φ).real A := by
    rw [Measure.real, Measure.real, swrfPushforwardMeasure_apply μ hφ.aemeasurable hA]
  filter_upwards [hErg.ae_tendsto_birkhoffAverage_indicator_prob (hφ hA)] with x₀ hx₀
  rw [hmap_real] at hx₀
  refine hx₀.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  classical
  have hsum : birkhoffAverage ℝ T ((φ ⁻¹' A).indicator 1) N x₀ =
      (N : ℝ)⁻¹ * (((Finset.range N).filter fun n ↦ φ (T^[n] x₀) ∈ A).card : ℝ) := by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.card_filter, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : φ (T^[n] x₀) ∈ A <;> simp [hn]
  rw [hsum, poincareEmpiricalMeasure_apply_real _ hN hA]

/-- Explicit counting-frequency form of `ae_tendsto_poincare_indicator`. -/
theorem ae_tendsto_poincare_indicator_freq {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MeasurableSpace Y]
    {φ : X → Y} (hφ : Measurable φ) {A : Set Y} (hA : MeasurableSet A) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        by classical exact (((Finset.range N).filter fun n ↦ φ (T^[n] x₀) ∈ A).card : ℝ))
      atTop (𝓝 ((swrfPushforwardMeasure μ φ).real A)) := by
  classical
  filter_upwards [ae_tendsto_poincare_indicator hErg hφ hA] with x₀ hx₀
  refine hx₀.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact poincareEmpiricalMeasure_apply_real (fun t ↦ φ (T^[t] x₀)) hN hA

/-- **Weak-* convergence of empirical Poincaré probability measures** under ergodic dynamics. -/
theorem ae_tendsto_poincare_weak {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K) {φ : X → Y}
    (hφ : Measurable φ) (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ poincareEmpiricalProbMeasure (fun t ↦ φ (T^[t] x₀)) N) atTop
      (𝓝 ⟨swrfPushforwardMeasure μ φ,
        isProbabilityMeasure_swrfPushforwardMeasure hφ.aemeasurable⟩) := by
  have heq : (μ.map φ).toProbabilityMeasure =
      ⟨swrfPushforwardMeasure μ φ, isProbabilityMeasure_swrfPushforwardMeasure hφ.aemeasurable⟩ :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.coe_mk, swrfPushforwardMeasure_def])
  rw [← heq]
  filter_upwards [MeasureTheory.ae_tendsto_occupationMeasure_map_of_ergodic hErg hK hφ hφK]
    with x₀ hx₀
  simpa only [poincareEmpiricalProbMeasure_def] using hx₀.1

/-- **Uniform weak-* test-function convergence**: on a single full-measure set of $x_0$, time
averages converge simultaneously for all $f : Y \to_b \mathbb{R}$. -/
theorem ae_tendsto_poincare_forall_testFun {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K) {φ : X → Y}
    (hφ : Measurable φ) (hφK : ∀ᵐ x ∂μ, φ x ∈ K) :
    ∀ᵐ x₀ ∂μ, ∀ f : Y →ᵇ ℝ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (φ (T^[n] x₀))) atTop
        (𝓝 (∫ y, f y ∂(swrfPushforwardMeasure μ φ))) := by
  filter_upwards [MeasureTheory.ae_tendsto_occupationMeasure_map_of_ergodic hErg hK hφ hφK]
    with x₀ hx₀ f
  rw [swrfPushforwardMeasure_def]
  exact (hx₀.2 f).congr fun N ↦ MeasureTheory.integral_occupationMeasure_real_of_stronglyMeasurable
    _ N f.continuous.stronglyMeasurable

/-- Pointwise convergence of empirical averages for a fixed $f : Y \to_b \mathbb{R}$. -/
theorem ae_tendsto_poincare_testFun {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K) {φ : X → Y}
    (hφ : Measurable φ) (hφK : ∀ᵐ x ∂μ, φ x ∈ K) (f : Y →ᵇ ℝ) :
    ∀ᵐ x₀ ∂μ,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (φ (T^[n] x₀))) atTop
        (𝓝 (∫ y, f y ∂(swrfPushforwardMeasure μ φ))) := by
  filter_upwards [ae_tendsto_poincare_forall_testFun hErg hK hφ hφK] with x₀ hx₀; exact hx₀ f

/-- Specialization of `ae_tendsto_poincare_weak` to bounded trajectories in `PhaseSpace3D`. -/
theorem ae_tendsto_poincare_weak_phaseSpace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) {φ : X → PhaseSpace3D}
    (hφ : Measurable φ) (R : ℝ)
    (hφK : ∀ᵐ x ∂μ, φ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ poincareEmpiricalProbMeasure (fun t ↦ φ (T^[t] x₀)) N) atTop
      (𝓝 ⟨swrfPushforwardMeasure μ φ,
        isProbabilityMeasure_swrfPushforwardMeasure hφ.aemeasurable⟩) :=
  ae_tendsto_poincare_weak hErg (isCompact_phaseSpace3D_closedBall R) hφ hφK

/-- Specialization of `ae_tendsto_poincare_weak` to bounded trajectories in `PhasePoint3D`. -/
theorem ae_tendsto_poincare_weak_phasePoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) {φ : X → PhasePoint3D}
    (hφ : Measurable φ) (R : ℝ)
    (hφK : ∀ᵐ x ∂μ, (φ x).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ poincareEmpiricalProbMeasure (fun t ↦ φ (T^[t] x₀)) N) atTop
      (𝓝 ⟨swrfPushforwardMeasure μ φ,
        isProbabilityMeasure_swrfPushforwardMeasure hφ.aemeasurable⟩) :=
  ae_tendsto_poincare_weak hErg (isCompact_phasePoint3D_closedBall R) hφ
    (hφK.mono fun _ hx ↦ ⟨hx, Set.mem_univ _⟩)

end ErgodicWeakConvergence

/-! ### Section 4: Coarse-Grained Finite-Partition L¹ Equivalence -/

section CoarseGrainedL1

/-- Empirical Poincaré bin probability $\hat{p}_A^{(N+1)} = \mu_{\mathrm{P}}^{(N+1)}(A)$. -/
noncomputable def poincareBinProb {Y : Type*} [MeasurableSpace Y] (r : ℕ → Y) (N : ℕ)
    (A : Set Y) : ℝ :=
  (poincareEmpiricalMeasure r (N + 1)).real A

lemma poincareBinProb_def {Y : Type*} [MeasurableSpace Y] (r : ℕ → Y) (N : ℕ) :
    poincareBinProb r N = fun A ↦ (poincareEmpiricalMeasure r (N + 1)).real A := (rfl)

@[simp, grind =] lemma poincareBinProb_apply {Y : Type*} [MeasurableSpace Y] (r : ℕ → Y)
    (N : ℕ) (A : Set Y) : poincareBinProb r N A = (poincareEmpiricalMeasure r (N + 1)).real A :=
  (rfl)

lemma poincareBinProb_eq_card_div {Y : Type*} [MeasurableSpace Y] (r : ℕ → Y) (N : ℕ)
    {A : Set Y} (hA : MeasurableSet A) :
    poincareBinProb r N A = ((N + 1 : ℕ) : ℝ)⁻¹ *
      by classical exact (((Finset.range (N + 1)).filter fun n ↦ r n ∈ A).card : ℝ) := by
  classical rw [poincareBinProb_apply]
  exact poincareEmpiricalMeasure_apply_real r (Nat.succ_pos N) hA

/-- Theoretical SWRF bin probability $p_A = \nu(A)$ for a measure $\nu$ on $Y$. -/
noncomputable def swrfBinProb {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (A : Set Y) : ℝ :=
  ν.real A

lemma swrfBinProb_def {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :
    swrfBinProb ν = fun A ↦ ν.real A := (rfl)

@[simp, grind =] lemma swrfBinProb_apply {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (A : Set Y) : swrfBinProb ν A = ν.real A := (rfl)

/-- Portmanteau cell convergence on $\nu$-continuity sets ($\nu(\partial A) = 0$). -/
theorem tendsto_poincareBinProb_of_tendsto_weak {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {r : ℕ → Y} {ν : ProbabilityMeasure Y}
    (hweak : Tendsto (fun N ↦ poincareEmpiricalProbMeasure r N) atTop (𝓝 ν))
    {A : Set Y} (hfront : (ν : Measure Y) (frontier A) = 0) :
    Tendsto (fun N ↦ poincareBinProb r N A) atTop (𝓝 (swrfBinProb (ν : Measure Y) A)) := by
  have h_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront
  have h_real : Tendsto (fun N ↦ ((poincareEmpiricalProbMeasure r N : Measure Y) A).toReal)
      atTop (𝓝 (((ν : Measure Y) A).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure Y) A)).comp h_enn
  simpa only [coe_poincareEmpiricalProbMeasure, poincareBinProb_apply, swrfBinProb_apply,
    Measure.real] using h_real

/-- Deterministic finite-partition $L^1$ convergence from weak convergence over null-frontier
cells. -/
theorem tendsto_poincare_partition_l1_of_tendsto_weak {Y ι : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {r : ℕ → Y} {ν : ProbabilityMeasure Y}
    (hweak : Tendsto (fun N ↦ poincareEmpiricalProbMeasure r N) atTop (𝓝 ν))
    (s : Finset ι) (A : ι → Set Y) (hfront : ∀ i ∈ s, (ν : Measure Y) (frontier (A i)) = 0) :
    Tendsto (fun N ↦ ∑ i ∈ s, |poincareBinProb r N (A i) - swrfBinProb (ν : Measure Y) (A i)|)
      atTop (𝓝 0) := by
  have hterm : ∀ i ∈ s,
      Tendsto (fun N ↦ |poincareBinProb r N (A i) - swrfBinProb (ν : Measure Y) (A i)|)
        atTop (𝓝 0) := fun i hi ↦ by
    have hbin := tendsto_poincareBinProb_of_tendsto_weak hweak (hfront i hi)
    simpa only [sub_self, abs_zero] using (hbin.sub_const (swrfBinProb (ν : Measure Y) (A i))).abs
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hterm

/-- **Coarse-grained finite-partition $L^1$ equivalence**: under ergodic dynamics, empirical bin
probabilities converge almost everywhere in $L^1$ over any finite null-frontier family. -/
theorem ae_tendsto_poincare_partition_l1 {X Y ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K) {φ : X → Y}
    (hφ : Measurable φ) (hφK : ∀ᵐ x ∂μ, φ x ∈ K) (s : Finset ι) (A : ι → Set Y)
    (hfront : ∀ i ∈ s, (swrfPushforwardMeasure μ φ) (frontier (A i)) = 0) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N ↦ ∑ i ∈ s,
        |poincareBinProb (fun t ↦ φ (T^[t] x₀)) N (A i) -
          swrfBinProb (swrfPushforwardMeasure μ φ) (A i)|) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_poincare_weak hErg hK hφ hφK] with x₀ hx₀
  exact tendsto_poincare_partition_l1_of_tendsto_weak hx₀ s A hfront

/-- Unshifted-horizon version of `ae_tendsto_poincare_partition_l1`. -/
theorem ae_tendsto_poincare_partition_l1_unshifted {X Y ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hErg : Ergodic T μ) [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set Y} (hK : IsCompact K) {φ : X → Y}
    (hφ : Measurable φ) (hφK : ∀ᵐ x ∂μ, φ x ∈ K) (s : Finset ι) (A : ι → Set Y)
    (hfront : ∀ i ∈ s, (swrfPushforwardMeasure μ φ) (frontier (A i)) = 0) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun N : ℕ ↦ ∑ i ∈ s,
        |(poincareEmpiricalMeasure (fun t ↦ φ (T^[t] x₀)) N).real (A i) -
          swrfBinProb (swrfPushforwardMeasure μ φ) (A i)|) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_poincare_partition_l1 hErg hK hφ hφK s A hfront] with x₀ hx₀
  exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [poincareBinProb_apply] using hx₀)

private lemma sum_finpartition_measureReal_le {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure Y) [IsFiniteMeasure ρ]
    (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := Y)))) :
    ∑ p ∈ P.parts, ρ.real (p : Set Y) ≤ ρ.real Set.univ := by
  have hdisj : (P.parts : Set (Subtype (MeasurableSet (α := Y)))).PairwiseDisjoint
      (fun p ↦ (p : Set Y)) := fun p hp q hq hpq ↦ by
    have hdpq : Disjoint p q := P.disjoint hp hq hpq
    change Disjoint (p : Set Y) (q : Set Y); rw [disjoint_iff] at hdpq ⊢
    exact congrArg Subtype.val hdpq
  have h_enn : ∑ p ∈ P.parts, ρ (p : Set Y) ≤ ρ Set.univ := by
    rw [← measure_biUnion_finset hdisj fun p _ ↦ p.2]; exact measure_mono (Set.subset_univ _)
  have hsum : ∑ p ∈ P.parts, ρ.real (p : Set Y) = (∑ p ∈ P.parts, ρ (p : Set Y)).toReal := by
    simp_rw [Measure.real]; exact (ENNReal.toReal_sum fun p _ ↦ measure_ne_top ρ _).symm
  rw [hsum, Measure.real]; exact ENNReal.toReal_mono (measure_ne_top ρ Set.univ) h_enn

/-- Total-variation upper bound on $L^1$ cell discrepancy over any measurable `Finpartition` of
`Set.univ`. -/
theorem sum_finpartition_abs_measureReal_sub_le_tvDist {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := Y)))) :
    ∑ p ∈ P.parts, |μ.real (p : Set Y) - ν.real (p : Set Y)| ≤ tvDist μ ν := by
  rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
  refine le_ciSup (f := fun Q :
      Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := Y))) ↦
      ∑ q ∈ Q.parts, |μ.real (q : Set Y) - ν.real (q : Set Y)|) ?_ P
  refine ⟨μ.real Set.univ + ν.real Set.univ, ?_⟩; rintro _ ⟨Q, rfl⟩
  calc ∑ q ∈ Q.parts, |μ.real (q : Set Y) - ν.real (q : Set Y)|
      ≤ ∑ q ∈ Q.parts, (μ.real (q : Set Y) + ν.real (q : Set Y)) :=
        Finset.sum_le_sum fun q _ ↦ (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
    _ = (∑ q ∈ Q.parts, μ.real (q : Set Y)) + (∑ q ∈ Q.parts, ν.real (q : Set Y)) :=
        Finset.sum_add_distrib
    _ ≤ μ.real Set.univ + ν.real Set.univ :=
        add_le_add (sum_finpartition_measureReal_le μ Q) (sum_finpartition_measureReal_le ν Q)

/-- Any finite measurable pairwise-disjoint covering $\{A_i\}_{i \in s}$ of `Set.univ` has
empirical Poincaré $L^1$ discrepancy bounded above by `tvDist`. -/
theorem sum_partition_abs_poincare_sub_le_tvDist {Y ι : Type*} [MeasurableSpace Y]
    (r : ℕ → Y) (N : ℕ) (ν : Measure Y) [IsFiniteMeasure ν] (s : Finset ι)
    (A : ι → Set Y) (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (hAd : (s : Set ι).PairwiseDisjoint A) (hAu : ⋃ i ∈ s, A i = Set.univ) :
    ∑ i ∈ s, |(poincareEmpiricalMeasure r N).real (A i) - ν.real (A i)| ≤
      tvDist (poincareEmpiricalMeasure r N) ν := by
  classical
  have : IsFiniteMeasure (poincareEmpiricalMeasure r N) := by
    rcases eq_or_ne N 0 with rfl | hN
    · rw [poincareEmpiricalMeasure_zero]; infer_instance
    · have := isProbabilityMeasure_poincareEmpiricalMeasure r (Nat.one_le_iff_ne_zero.mpr hN)
      infer_instance
  let f : ι → Subtype (MeasurableSet (α := Y)) :=
    fun i ↦ if hi : i ∈ s then ⟨A i, hAm i hi⟩ else ⟨∅, MeasurableSet.empty⟩
  have hsup_eq : (s.image f).sup id = ⟨Set.univ, MeasurableSet.univ⟩ := by
    refine le_antisymm (Finset.sup_le fun _ _ ↦ Set.subset_univ _) fun y _ ↦ ?_
    have hy : y ∈ ⋃ i ∈ s, A i := hAu.symm ▸ Set.mem_univ y
    rw [Set.mem_iUnion₂] at hy; obtain ⟨i, hi, hyi⟩ := hy
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem f hi)) (by simpa [f, hi] using hyi)
  have hindep : (s.image f).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    rintro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hdisj : Disjoint (A i) (A j) := hAd hi hj fun h ↦ hpq (by subst h; rfl)
    change Disjoint (f i) (f j); rw [disjoint_iff]; apply Subtype.ext
    change (f i : Set Y) ∩ (f j : Set Y) = ∅; simpa [f, hi, hj, disjoint_iff] using hdisj
  let P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := Y))) :=
    Finpartition.ofErase (s.image f) hindep hsup_eq
  let g : Subtype (MeasurableSet (α := Y)) → ℝ :=
    fun p ↦ |(poincareEmpiricalMeasure r N).real (p : Set Y) - ν.real (p : Set Y)|
  have hsum_parts : ∑ i ∈ s, |(poincareEmpiricalMeasure r N).real (A i) - ν.real (A i)| =
      ∑ p ∈ P.parts, g p := by
    rw [show ∑ p ∈ P.parts, g p = ∑ p ∈ s.image f, g p from
      Finset.sum_erase _ (by simp [g]), Finset.sum_image']
    intro i hi
    by_cases hAi : A i = ∅
    · have h0 : ∀ j ∈ s, f j = f i →
          |(poincareEmpiricalMeasure r N).real (A j) - ν.real (A j)| = 0 := fun j hj hfj ↦ by
        have hAj : A j = A i := by simpa [f, hi, hj] using congrArg Subtype.val hfj
        rw [hAj, hAi]; simp
      rw [Finset.sum_eq_zero fun j hj ↦ h0 j (Finset.mem_filter.mp hj).1
        (Finset.mem_filter.mp hj).2]; simp [g, f, hi, hAi]
    · have huniq : s.filter (fun j ↦ f j = f i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hj, hfj⟩ ↦ by_contra fun hji ↦ ?_, by rintro rfl; exact ⟨hi, rfl⟩⟩
        have hdisj : Disjoint (A j) (A i) := hAd hj hi hji
        have hAj : A j = A i := by simpa [f, hi, hj] using congrArg Subtype.val hfj
        exact hAi (disjoint_self.mp (hAj ▸ hdisj))
      rw [huniq, Finset.sum_singleton]; simp [g, f, hi]
  rw [hsum_parts]; exact sum_finpartition_abs_measureReal_sub_le_tvDist _ ν P

end CoarseGrainedL1

/-! ### Section 5: Erratum Counterexample on Radon–Nikodym Density and TV Convergence -/

section ErratumCounterexample

private lemma poincareEmpiricalMeasure_image_range_eq_one {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (y : ℕ → Y) {N : ℕ} (hN : 1 ≤ N) :
    poincareEmpiricalMeasure y N (y '' (Finset.range N : Set ℕ)) = 1 := by
  let S : Set Y := y '' (Finset.range N : Set ℕ)
  rw [poincareEmpiricalMeasure_apply y N ((Finset.range N).finite_toSet.image y).measurableSet]
  have hsum : ∑ n ∈ Finset.range N, S.indicator (1 : Y → ℝ≥0∞) (y n) = N := by
    have h1 : ∀ n ∈ Finset.range N, S.indicator (1 : Y → ℝ≥0∞) (y n) = 1 := fun n hn ↦ by
      simp [show y n ∈ S from ⟨n, hn, rfl⟩]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN))
    (ENNReal.natCast_ne_top N)

/-- **Erratum refutation (no Radon–Nikodym density)**: `poincareEmpiricalMeasure y N` is not
absolutely continuous with respect to any atomless measure $\nu$ ($N \ge 1$). -/
theorem erratum_poincare_not_ac {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y : ℕ → Y) {N : ℕ} (hN : 1 ≤ N) (ν : Measure Y) [NullSingletonClass ν] :
    ¬ (poincareEmpiricalMeasure y N ≪ ν) := by
  intro hac
  have hνS : ν (y '' (Finset.range N : Set ℕ)) = 0 :=
    ((Finset.range N).finite_toSet.image y).measure_zero ν
  have hμS := poincareEmpiricalMeasure_image_range_eq_one y hN
  rw [hac hνS] at hμS; exact zero_ne_one hμS

/-- **Erratum refutation (total-variation distance equals $2$)**: for every trajectory $y$,
$N \ge 1$, and atomless probability measure $\nu$,
$d_{\mathrm{TV}}(\mu_{\mathrm{P}}^{(N)}, \nu) = 2$. -/
theorem erratum_poincare_dirac_tv_dist {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y : ℕ → Y) {N : ℕ} (hN : 1 ≤ N) (ν : Measure Y) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : MeasureTheory.tvDist (poincareEmpiricalMeasure y N) ν = 2 := by
  have := isProbabilityMeasure_poincareEmpiricalMeasure y hN
  let S : Set Y := y '' (Finset.range N : Set ℕ)
  have hS_fin : S.Finite := (Finset.range N).finite_toSet.image y
  have hS : MeasurableSet S := hS_fin.measurableSet
  have hνS : ν S = 0 := hS_fin.measure_zero ν
  have hμSc : poincareEmpiricalMeasure y N Sᶜ = 0 := by
    rw [poincareEmpiricalMeasure_apply y N hS.compl]
    have hsum : ∑ n ∈ Finset.range N, Sᶜ.indicator (1 : Y → ℝ≥0∞) (y n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show y n ∈ S from ⟨n, hn, rfl⟩)) _
    rw [hsum, mul_zero]
  have hμS := poincareEmpiricalMeasure_image_range_eq_one y hN
  have hνSc : ν Sᶜ = 1 := by
    rw [measure_compl hS (measure_ne_top ν S), measure_univ, hνS, tsub_zero]
  rw [← tvDist_restrict_add_compl hS, Measure.restrict_eq_zero.mpr hνS,
    Measure.restrict_eq_zero.mpr hμSc, tvDist_zero_right, tvDist_zero_left, Measure.real,
    Measure.real, Measure.restrict_apply MeasurableSet.univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.univ_inter, hμS, hνSc]
  norm_num

/-- **Erratum refutation (non-convergence in total variation)**: for any trajectory $y$ and atomless
probability measure $\nu$, `tvDist (poincareEmpiricalMeasure y N) ν` does not tend to $0$. -/
theorem erratum_poincare_not_tendsto_tvDist_zero {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (y : ℕ → Y) (ν : Measure Y) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ¬ Tendsto (fun N ↦ MeasureTheory.tvDist (poincareEmpiricalMeasure y N) ν) atTop (𝓝 0) := by
  intro hlim
  have h2 : Tendsto (fun N ↦ MeasureTheory.tvDist (poincareEmpiricalMeasure y N) ν) atTop (𝓝 2) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦
      (erratum_poincare_dirac_tv_dist y hN ν).symm)
  have heq : (2 : ℝ) = 0 := tendsto_nhds_unique h2 hlim
  norm_num at heq

/-- `Dynamics.arcsineMeasure` has `NullSingletonClass`. -/
theorem nullSingletonClass_arcsineMeasure : NullSingletonClass Dynamics.arcsineMeasure := by
  rw [Dynamics.arcsineMeasure_eq_withDensity]; infer_instance

/-- **Concrete ergodic atomless witness**: for `Dynamics.fullLogisticMap` with
`Dynamics.arcsineMeasure`, almost every orbit converges weakly (and in $L^1$ over any finite
null-boundary collection), yet `tvDist` equals $2$ for every $x_0$ and $N \ge 1$. -/
theorem erratum_poincare_logistic_witness :
    (∀ᵐ x₀ ∂Dynamics.arcsineMeasure, Tendsto (fun N ↦ poincareEmpiricalProbMeasure
        (fun t ↦ Dynamics.fullLogisticMap^[t] x₀) N)
      atTop (𝓝 Dynamics.arcsineMeasure.toProbabilityMeasure)) ∧
    (∀ (ι : Type) (s : Finset ι) (A : ι → Set ℝ),
      (∀ i ∈ s, Dynamics.arcsineMeasure (frontier (A i)) = 0) →
      ∀ᵐ x₀ ∂Dynamics.arcsineMeasure, Tendsto (fun N ↦ ∑ i ∈ s,
        |poincareBinProb (fun t ↦ Dynamics.fullLogisticMap^[t] x₀) N (A i) -
          swrfBinProb Dynamics.arcsineMeasure (A i)|) atTop (𝓝 0)) ∧
    (∀ (x₀ : ℝ) (N : ℕ), 1 ≤ N → MeasureTheory.tvDist
      (poincareEmpiricalMeasure (fun t ↦ Dynamics.fullLogisticMap^[t] x₀) N)
      Dynamics.arcsineMeasure = 2) := by
  have : NullSingletonClass Dynamics.arcsineMeasure := nullSingletonClass_arcsineMeasure
  have hIcc_ae : ∀ᵐ x ∂Dynamics.arcsineMeasure, (id : ℝ → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := by
    have hcomp := measure_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (measure_ne_top Dynamics.arcsineMeasure _)
    rw [Dynamics.arcsineMeasure_Icc, measure_univ, tsub_self] at hcomp
    rw [ae_iff]; exact hcomp
  have hmap_id : swrfPushforwardMeasure Dynamics.arcsineMeasure (id : ℝ → ℝ) =
      Dynamics.arcsineMeasure := by rw [swrfPushforwardMeasure_def, Measure.map_id]
  have hprob_eq :
      (⟨swrfPushforwardMeasure Dynamics.arcsineMeasure (id : ℝ → ℝ),
          isProbabilityMeasure_swrfPushforwardMeasure measurable_id.aemeasurable⟩ :
        ProbabilityMeasure ℝ) = Dynamics.arcsineMeasure.toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.coe_mk, hmap_id, Measure.coe_toProbabilityMeasure])
  refine ⟨?_, ?_, fun x₀ N hN ↦ erratum_poincare_dirac_tv_dist _ hN Dynamics.arcsineMeasure⟩
  · simpa only [hprob_eq, id_eq] using
      ae_tendsto_poincare_weak Dynamics.ergodic_fullLogisticMap_arcsineMeasure
        isCompact_Icc measurable_id hIcc_ae
  · intro ι s A hfront
    simpa only [hmap_id, id_eq] using
      ae_tendsto_poincare_partition_l1 Dynamics.ergodic_fullLogisticMap_arcsineMeasure
        isCompact_Icc measurable_id hIcc_ae s A (by simpa only [hmap_id] using hfront)

end ErratumCounterexample

end Papers.arxiv_2506_16847
