module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Convergence to consensus results for Hegselmann-Krause type models with attractive-lacking
   interaction", arXiv:2306.07658v1, https://arxiv.org/abs/2306.07658, DOI:
   https://doi.org/10.3934/mcrf.2024029. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2306_07658.Delayed
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Mean-Field Continuum Setup and Velocity Regularity for Hegselmann-Krause Models

Foundational mean-field definitions, `1`-Wasserstein transport characterizations, support diameters,
weak continuum solution predicates, and velocity regularity for Section 4 of Continelli and
Pignotti, *Convergence to consensus results for Hegselmann-Krause type models with
attractive-lacking interaction* (`arXiv:2306.07658v1`).

## Main declarations

* Continuum velocity field (`\eqref{F}`): `Papers.«arxiv-2306.07658».hkVelocity`,
  `Papers.«arxiv-2306.07658».hkVelocity_def`, `Papers.«arxiv-2306.07658».hkVelocity_norm_le`.
* `1`-Wasserstein transport formulation (`\mathcal{P}_1(\mathbb{R}^d)`, `d_1`):
  `Papers.«arxiv-2306.07658».IsCbCoupling`, `Papers.«arxiv-2306.07658».isCbCoupling_iff_isCoupling`,
  `Papers.«arxiv-2306.07658».wassersteinOneEDist_eq_iInf_cbCoupling`,
  `Papers.«arxiv-2306.07658».wassersteinOneDist_eq_sInf_integral`,
  `Papers.«arxiv-2306.07658».wassersteinOne_completeSpace`.
* Support diameters: `Papers.«arxiv-2306.07658».supportDiameter`,
  `Papers.«arxiv-2306.07658».historySupportDiameter`,
  `Papers.«arxiv-2306.07658».HasBoundedHistorySupport`,
  `Papers.«arxiv-2306.07658».initHistorySupportRadius`.
* Weak solutions and asymptotic consensus (`\eqref{kinetic}`, `\eqref{weak_solution}`):
  `Papers.«arxiv-2306.07658».WeakContinuumSolOn`, `Papers.«arxiv-2306.07658».IsContinuumHKSol`,
  `Papers.«arxiv-2306.07658».ConvergesToContinuumConsensus`,
  `Papers.«arxiv-2306.07658».convergesToContinuumConsensus_of_exp_decay`.
* Velocity regularity: `Papers.«arxiv-2306.07658».hkVelocity_continuous`,
  `Papers.«arxiv-2306.07658».hkVelocity_lipschitzOn_closedBall`.

## Source correspondence

* Section 4 (`\eqref{kinetic}`, `\eqref{F}`, `\eqref{weak_solution}`, `d_1`, `(\mathcal{P}_1, d_1)`
  completeness, and `d_X[g]`) in `main.tex` (`arXiv:2306.07658v1`).

## Implementation notes

* In `\eqref{weak_solution}`, `\tau(t)` is a notational slip for the constant delay `\tau`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_07658

section ContinuumSetup

/-- Mean-field Hegselmann-Krause velocity field
`F[ν](t, x) = ∫ (α(t) ψ(x, y)) • (y - x) dν(y)` (`\eqref{F}`). -/
noncomputable def hkVelocity {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, (α t * ψ x y) • (y - x) ∂ν

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».hkVelocity`. -/
lemma hkVelocity_def {d : ℕ}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hkVelocity ψ α ν t x = ∫ y, (α t * ψ x y) • (y - x) ∂ν := rfl

private lemma integrable_norm_of_wasserstein {d : ℕ}
    (μ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) μ.toProbabilityMeasure.toMeasure := by
  have h := μ.integrable_dist_rpow 0
  simp_rw [dist_zero_right, ENNReal.toReal_one, Real.rpow_one] at h
  exact h

private lemma integral_const_mul_norm_add_const {d : ℕ}
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) (a r b : ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin d), (a * (‖y‖ + r) + b) ∂ν.toProbabilityMeasure.toMeasure =
      a * ((∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ∂ν.toProbabilityMeasure.toMeasure) + r) + b := by
  let νm := ν.toProbabilityMeasure.toMeasure
  have hint := integrable_norm_of_wasserstein ν
  have hadd1 : Integrable (fun y ↦ a * (‖y‖ + r)) νm :=
    (hint.add (integrable_const r)).const_mul a
  have h1 : ∫ y, (a * (‖y‖ + r) + b) ∂νm = (∫ y, a * (‖y‖ + r) ∂νm) + b := by
    simpa only [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul] using
      integral_add hadd1 (integrable_const b)
  have h2 : ∫ y, (‖y‖ + r) ∂νm = (∫ y, ‖y‖ ∂νm) + r := by
    simpa only [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul] using
      integral_add hint (integrable_const r)
  rw [h1, integral_const_mul, h2]

/-- Pointwise norm bound on `hkVelocity` for a `1`-Wasserstein probability measure `ν`. -/
theorem hkVelocity_norm_le {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (t : ℝ) (hα : α t ∈ Icc 0 1)
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hkVelocity ψ α ν.toProbabilityMeasure.toMeasure t x‖ ≤
      influenceSupNorm ψ * ((∫ y, ‖y‖ ∂ν.toProbabilityMeasure.toMeasure) + ‖x‖) := by
  let K := influenceSupNorm ψ
  have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
  have hint_bnd : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ K * (‖y‖ + ‖x‖))
      ν.toProbabilityMeasure.toMeasure :=
    ((integrable_norm_of_wasserstein ν).add (integrable_const ‖x‖)).const_mul K
  have hle : ∀ y, ‖(α t * ψ x y) • (y - x)‖ ≤ K * (‖y‖ + ‖x‖) := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hα.1 (hψ_pos x y).le)]
    have hcoef : α t * ψ x y ≤ K :=
      (mul_le_of_le_one_left (hψ_pos x y).le hα.2).trans (psi_le_influenceSupNorm hψ_bdd x y)
    exact mul_le_mul hcoef (norm_sub_le y x) (norm_nonneg _) hK
  calc ‖hkVelocity ψ α ν.toProbabilityMeasure.toMeasure t x‖
    _ ≤ ∫ y, K * (‖y‖ + ‖x‖) ∂ν.toProbabilityMeasure.toMeasure :=
        norm_integral_le_of_norm_le hint_bnd (ae_of_all _ hle)
    _ = K * ((∫ y, ‖y‖ ∂ν.toProbabilityMeasure.toMeasure) + ‖x‖) := by
        simpa only [add_zero] using integral_const_mul_norm_add_const ν K ‖x‖ 0

/-- Coupling condition phrased via bounded continuous test functions `φ ∈ C_b(E)` as in
Section 4 (`\Pi(\mu, \nu)`). -/
def IsCbCoupling {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (π : Measure (E × E)) (μ ν : Measure E) : Prop :=
  IsProbabilityMeasure π ∧
    (∀ φ : E →ᵇ ℝ, ∫ p, φ p.1 ∂π = ∫ x, φ x ∂μ) ∧
    (∀ φ : E →ᵇ ℝ, ∫ p, φ p.2 ∂π = ∫ y, φ y ∂ν)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».IsCbCoupling`. -/
lemma isCbCoupling_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (π : Measure (E × E)) (μ ν : Measure E) :
    IsCbCoupling π μ ν = (IsProbabilityMeasure π ∧
      (∀ φ : E →ᵇ ℝ, ∫ p, φ p.1 ∂π = ∫ x, φ x ∂μ) ∧
      (∀ φ : E →ᵇ ℝ, ∫ p, φ p.2 ∂π = ∫ y, φ y ∂ν)) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».IsCbCoupling`. -/
@[grind =] lemma isCbCoupling_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (π : Measure (E × E)) (μ ν : Measure E) :
    IsCbCoupling π μ ν ↔ IsProbabilityMeasure π ∧
      (∀ φ : E →ᵇ ℝ, ∫ p, φ p.1 ∂π = ∫ x, φ x ∂μ) ∧
      (∀ φ : E →ᵇ ℝ, ∫ p, φ p.2 ∂π = ∫ y, φ y ∂ν) := Iff.rfl

/-- On Borel spaces with outer closed approximation, `IsCbCoupling` of probability measures agrees
with `TauCeti.IsCoupling`. -/
theorem isCbCoupling_iff_isCoupling {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [HasOuterApproxClosed E] [BorelSpace E] {π : Measure (E × E)} {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCbCoupling π μ ν ↔ TauCeti.IsCoupling π μ ν := by
  constructor
  · rintro ⟨hπ, h1, h2⟩
    refine ⟨?_, ?_⟩
    · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      rw [Measure.fst, integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
      exact h1 φ
    · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      rw [Measure.snd, integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable]
      exact h2 φ
  · intro hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    refine ⟨inferInstance,
      fun φ ↦ hπ.integral_comp_fst φ.continuous.aestronglyMeasurable,
      fun φ ↦ hπ.integral_comp_snd φ.continuous.aestronglyMeasurable⟩

/-- Extended `1`-Wasserstein distance on `P_1(\mathbb{R}^d)` coincides with the infimum over
`C_b`-couplings. -/
theorem wassersteinOneEDist_eq_iInf_cbCoupling {d : ℕ}
    (μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    edist μ ν = ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (_ : IsCbCoupling π μ.toProbabilityMeasure.toMeasure ν.toProbabilityMeasure.toMeasure),
      ∫⁻ z, edist z.1 z.2 ∂π := by
  rw [TauCeti.WassersteinSpace.edist_def,
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    TauCeti.transportCost_def]
  exact iInf_congr fun π ↦ by
    simp only [isCbCoupling_iff_isCoupling]

private lemma integrable_prod_norm_sub {d : ℕ}
    (μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let μm : Measure E := μ.toProbabilityMeasure.toMeasure
    let νm : Measure E := ν.toProbabilityMeasure.toMeasure
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) (μm.prod νm) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μm : Measure E := μ.toProbabilityMeasure.toMeasure
  let νm : Measure E := ν.toProbabilityMeasure.toMeasure
  have hπ₀ : TauCeti.IsCoupling (μm.prod νm) μm νm := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hm1 := hπ₀.measurePreserving_fst.integrable_comp_of_integrable
    (integrable_norm_of_wasserstein μ)
  have hm2 := hπ₀.measurePreserving_snd.integrable_comp_of_integrable
    (integrable_norm_of_wasserstein ν)
  exact (hm1.add hm2).mono' (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ (norm_norm _).trans_le (norm_sub_le z.1 z.2))

/-- Real `1`-Wasserstein distance `d_1(\mu, \nu)` on `P_1(\mathbb{R}^d)` equals the infimum of
`∫ ‖x - y‖ dπ(x, y)` over all `C_b`-couplings with finite transport cost. -/
theorem wassersteinOneDist_eq_sInf_integral {d : ℕ}
    (μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    dist μ ν = sInf ((fun π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        ∫ z, ‖z.1 - z.2‖ ∂π) ''
      {π | IsCbCoupling π μ.toProbabilityMeasure.toMeasure ν.toProbabilityMeasure.toMeasure ∧
        Integrable (fun z ↦ ‖z.1 - z.2‖) π}) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μm : Measure E := μ.toProbabilityMeasure.toMeasure
  let νm : Measure E := ν.toProbabilityMeasure.toMeasure
  let S : Set ℝ := (fun π : Measure (E × E) ↦ ∫ z, ‖z.1 - z.2‖ ∂π) ''
    {π | IsCbCoupling π μm νm ∧ Integrable (fun z ↦ ‖z.1 - z.2‖) π}
  have hne : S.Nonempty := by
    let π₀ : Measure (E × E) := μm.prod νm
    have hπ₀ : TauCeti.IsCoupling π₀ μm νm := ⟨Measure.fst_prod, Measure.snd_prod⟩
    exact ⟨_, π₀, ⟨(isCbCoupling_iff_isCoupling).2 hπ₀, integrable_prod_norm_sub μ ν⟩, rfl⟩
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨π, _, rfl⟩; exact integral_nonneg fun _ ↦ norm_nonneg _⟩
  have hed_eq (π : Measure (E × E)) (hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π) :
      ∫⁻ z, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ∂π) := by
    have heq : (fun z : E × E ↦ edist z.1 z.2) = fun z ↦ ENNReal.ofReal ‖z.1 - z.2‖ := by
      ext z; rw [edist_dist, dist_eq_norm]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
  refine le_antisymm ?_ ?_
  · rw [le_csInf_iff hbdd hne]
    rintro _ ⟨π, ⟨hπ, hint⟩, rfl⟩
    have hle : edist μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂π := by
      rw [wassersteinOneEDist_eq_iInf_cbCoupling]
      exact iInf₂_le π hπ
    rw [edist_dist, hed_eq π hint] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).1 hle
  · by_contra hlt
    push Not at hlt
    have hsInf_pos : 0 < sInf S := dist_nonneg.trans_lt hlt
    have hlt_ed : edist μ ν < ENNReal.ofReal (sInf S) := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hsInf_pos).2 hlt
    rw [wassersteinOneEDist_eq_iInf_cbCoupling, iInf_lt_iff] at hlt_ed
    obtain ⟨π, hlt_pi⟩ := hlt_ed
    rw [iInf_lt_iff] at hlt_pi
    obtain ⟨hπ, hlt_int⟩ := hlt_pi
    have hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π := by
      refine ⟨(continuous_fst.sub continuous_snd).norm.aestronglyMeasurable, ?_⟩
      change ∫⁻ z, ‖‖z.1 - z.2‖‖ₑ ∂π < ∞
      simp_rw [eNorm_norm, ← ofReal_norm, ← dist_eq_norm, ← edist_dist]
      exact hlt_int.trans ENNReal.ofReal_lt_top
    rw [hed_eq π hint] at hlt_int
    have hmem : ∫ z, ‖z.1 - z.2‖ ∂π ∈ S := ⟨π, ⟨hπ, hint⟩, rfl⟩
    exact (csInf_le hbdd hmem).not_gt <|
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hlt_int

/-- Completeness of the `1`-Wasserstein space `(\mathcal{P}_1(\mathbb{R}^d), d_1)`. -/
theorem wassersteinOne_completeSpace (d : ℕ) :
    CompleteSpace (TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) := inferInstance

/-- Support diameter `d_X[\mu] = \mathrm{diam}(\mathrm{supp}\,\mu)` of a probability measure. -/
noncomputable def supportDiameter {d : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Metric.diam ((μ : Measure (EuclideanSpace ℝ (Fin d))).support)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».supportDiameter`. -/
lemma supportDiameter_def {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    supportDiameter μ = Metric.diam ((μ : Measure (EuclideanSpace ℝ (Fin d))).support) := rfl

/-- Nonnegativity of `Papers.«arxiv-2306.07658».supportDiameter`. -/
theorem supportDiameter_nonneg {d : ℕ} (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ supportDiameter μ :=
  Metric.diam_nonneg

/-- Distance between two points in `supp μ` is bounded by `supportDiameter μ` when bounded. -/
theorem dist_le_supportDiameter {d : ℕ} {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded ((μ : Measure (EuclideanSpace ℝ (Fin d))).support))
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (μ : Measure (EuclideanSpace ℝ (Fin d))).support)
    (hy : y ∈ (μ : Measure (EuclideanSpace ℝ (Fin d))).support) :
    dist x y ≤ supportDiameter μ :=
  Metric.dist_le_diam_of_mem hb hx hy

/-- Upper bound `supportDiameter μ ≤ M` from pairwise bounds on `supp μ` when `0 ≤ M`. -/
theorem supportDiameter_le {d : ℕ} {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ (μ : Measure (EuclideanSpace ℝ (Fin d))).support,
      ∀ y ∈ (μ : Measure (EuclideanSpace ℝ (Fin d))).support, dist x y ≤ M) :
    supportDiameter μ ≤ M :=
  Metric.diam_le_of_forall_dist_le hM h

/-- Support diameter of a homeomorphic pushforward `e # μ`. -/
theorem supportDiameter_map_homeomorph {d : ℕ}
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)) :
    supportDiameter (μ.map e) =
      Metric.diam (e '' (μ : Measure (EuclideanSpace ℝ (Fin d))).support) := by
  rw [supportDiameter_def, ProbabilityMeasure.toMeasure_map, Measure.support_map_homeomorph]

/-- History support diameter over `[-\tau, 0]`:
`\mathrm{diam}(\bigcup_{s \in [-\tau, 0]} \mathrm{supp}\, g_s)`. -/
noncomputable def historySupportDiameter {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ :=
  Metric.diam (⋃ s ∈ Icc (-τ) 0, ((g s : Measure (EuclideanSpace ℝ (Fin d))).support))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».historySupportDiameter`. -/
lemma historySupportDiameter_def {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    historySupportDiameter g τ =
      Metric.diam (⋃ s ∈ Icc (-τ) 0, ((g s : Measure (EuclideanSpace ℝ (Fin d))).support)) := rfl

/-- Nonnegativity of `Papers.«arxiv-2306.07658».historySupportDiameter`. -/
theorem historySupportDiameter_nonneg {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    0 ≤ historySupportDiameter g τ :=
  Metric.diam_nonneg

/-- At zero delay `\tau = 0`, `historySupportDiameter g 0` equals `supportDiameter (g 0)`. -/
@[simp, grind =] theorem historySupportDiameter_zero_delay {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    historySupportDiameter g 0 = supportDiameter (g 0) := by
  simp [historySupportDiameter, supportDiameter]

/-- Uniform boundedness of the history support union
`\bigcup_{s \in [-\tau, 0]} \mathrm{supp}\, g_s`. -/
def HasBoundedHistorySupport {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : Prop :=
  Bornology.IsBounded (⋃ s ∈ Icc (-τ) 0, (g s : Measure (EuclideanSpace ℝ (Fin d))).support)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».HasBoundedHistorySupport`. -/
lemma hasBoundedHistorySupport_def {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    HasBoundedHistorySupport g τ =
      Bornology.IsBounded (⋃ s ∈ Icc (-τ) 0, (g s : Measure (EuclideanSpace ℝ (Fin d))).support) :=
  rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».HasBoundedHistorySupport`. -/
@[grind =] lemma hasBoundedHistorySupport_iff {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    HasBoundedHistorySupport g τ ↔
      Bornology.IsBounded (⋃ s ∈ Icc (-τ) 0, (g s : Measure (EuclideanSpace ℝ (Fin d))).support) :=
  Iff.rfl

/-- Uniform boundedness of initial history supports is equivalent to a uniform closed ball
enclosure on `[-\tau, 0]`. -/
theorem hasBoundedHistorySupport_iff_subset_closedBall {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    HasBoundedHistorySupport g τ ↔
      ∃ R : ℝ, ∀ s ∈ Icc (-τ) 0,
        (g s : Measure (EuclideanSpace ℝ (Fin d))).support ⊆ closedBall 0 R := by
  rw [hasBoundedHistorySupport_iff, isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
  simp only [iUnion_subset_iff]

/-- Initial history support radius
`\sup \{‖x‖ : x \in \bigcup_{s \in [-\tau, 0]} \mathrm{supp}\, g_s\}`. -/
noncomputable def initHistorySupportRadius {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ :=
  sSup (norm '' (⋃ s ∈ Icc (-τ) 0, (g s : Measure (EuclideanSpace ℝ (Fin d))).support))

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».initHistorySupportRadius`. -/
lemma initHistorySupportRadius_def {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    initHistorySupportRadius g τ =
      sSup (norm '' (⋃ s ∈ Icc (-τ) 0, (g s : Measure (EuclideanSpace ℝ (Fin d))).support)) := rfl

/-- Nonnegativity of `Papers.«arxiv-2306.07658».initHistorySupportRadius`. -/
theorem initHistorySupportRadius_nonneg {d : ℕ}
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    0 ≤ initHistorySupportRadius g τ :=
  Real.sSup_nonneg <| forall_mem_image.2 fun _ _ ↦ norm_nonneg _

/-- Pointwise norm bound on initial history supports under `HasBoundedHistorySupport`. -/
theorem norm_le_initHistorySupportRadius {d : ℕ}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    (hg : HasBoundedHistorySupport g τ) {s : ℝ} (hs : s ∈ Icc (-τ) 0)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (g s : Measure (EuclideanSpace ℝ (Fin d))).support) :
    ‖x‖ ≤ initHistorySupportRadius g τ := by
  obtain ⟨R, hR⟩ := (hasBoundedHistorySupport_iff_subset_closedBall g τ).1 hg
  have hbdd : BddAbove
      (norm '' (⋃ r ∈ Icc (-τ) 0, (g r : Measure (EuclideanSpace ℝ (Fin d))).support)) := by
    refine ⟨max R 0, forall_mem_image.2 ?_⟩
    rintro y hy
    rcases mem_iUnion₂.1 hy with ⟨r, hr, hyr⟩
    exact (mem_closedBall_zero_iff.1 (hR r hr hyr)).trans (le_max_left R 0)
  exact le_csSup hbdd ⟨x, mem_iUnion₂.2 ⟨s, hs, hx⟩, rfl⟩

/-- Weak measure-valued solution predicate `\eqref{weak_solution}` on `[0, T₀)`. -/
def WeakContinuumSolOn {d : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (g μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T₀ : ℝ) : Prop :=
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Iio T₀ ×ˢ univ →
      (∫ t in Ioo 0 T₀,
          ∫ x, fderiv ℝ φ (t, x) (1, hkVelocity ψ α (μ (t - τ) : Measure _) t x)
            ∂(μ t : Measure _)) +
        ∫ x, φ (0, x) ∂(g 0 : Measure _) = 0

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».WeakContinuumSolOn`. -/
lemma weakContinuumSolOn_def {d : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (g μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T₀ : ℝ) :
    WeakContinuumSolOn τ ψ α g μ T₀ = (∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Iio T₀ ×ˢ univ →
        (∫ t in Ioo 0 T₀,
            ∫ x, fderiv ℝ φ (t, x) (1, hkVelocity ψ α (μ (t - τ) : Measure _) t x)
              ∂(μ t : Measure _)) +
          ∫ x, φ (0, x) ∂(g 0 : Measure _) = 0) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».WeakContinuumSolOn`. -/
@[grind =] lemma weakContinuumSolOn_iff {d : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (g μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T₀ : ℝ) :
    WeakContinuumSolOn τ ψ α g μ T₀ ↔ ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Iio T₀ ×ˢ univ →
        (∫ t in Ioo 0 T₀,
            ∫ x, fderiv ℝ φ (t, x) (1, hkVelocity ψ α (μ (t - τ) : Measure _) t x)
              ∂(μ t : Measure _)) +
          ∫ x, φ (0, x) ∂(g 0 : Measure _) = 0 := Iff.rfl

/-- Global `1`-Wasserstein measure-valued solution `\eqref{kinetic}` with initial datum `g` on
`[-\tau, 0]`. -/
def IsContinuumHKSol {d : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ)
    (g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ s ∈ Icc (-τ) 0, μ s = g s) ∧ ContinuousOn μ (Ici 0) ∧
    ∀ T₀ > 0, WeakContinuumSolOn τ ψ α (fun s ↦ (g s).toProbabilityMeasure)
      (fun s ↦ (μ s).toProbabilityMeasure) T₀

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».IsContinuumHKSol`. -/
lemma isContinuumHKSol_def {d : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ)
    (g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    IsContinuumHKSol τ ψ α g μ = ((∀ s ∈ Icc (-τ) 0, μ s = g s) ∧ ContinuousOn μ (Ici 0) ∧
      ∀ T₀ > 0, WeakContinuumSolOn τ ψ α (fun s ↦ (g s).toProbabilityMeasure)
        (fun s ↦ (μ s).toProbabilityMeasure) T₀) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».IsContinuumHKSol`. -/
@[grind =] lemma isContinuumHKSol_iff {d : ℕ} (τ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ)
    (g μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    IsContinuumHKSol τ ψ α g μ ↔ (∀ s ∈ Icc (-τ) 0, μ s = g s) ∧ ContinuousOn μ (Ici 0) ∧
      ∀ T₀ > 0, WeakContinuumSolOn τ ψ α (fun s ↦ (g s).toProbabilityMeasure)
        (fun s ↦ (μ s).toProbabilityMeasure) T₀ := Iff.rfl

/-- Asymptotic continuum consensus: `supportDiameter (μ t) → 0` as `t → ∞`. -/
def ConvergesToContinuumConsensus {d : ℕ}
    (μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) : Prop :=
  Tendsto (fun t ↦ supportDiameter (μ t).toProbabilityMeasure) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-2306.07658».ConvergesToContinuumConsensus`. -/
lemma convergesToContinuumConsensus_def {d : ℕ}
    (μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    ConvergesToContinuumConsensus μ =
      Tendsto (fun t ↦ supportDiameter (μ t).toProbabilityMeasure) atTop (𝓝 0) := rfl

/-- Equivalent characterization of `Papers.«arxiv-2306.07658».ConvergesToContinuumConsensus`. -/
@[grind =] lemma convergesToContinuumConsensus_iff {d : ℕ}
    (μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    ConvergesToContinuumConsensus μ ↔
      Tendsto (fun t ↦ supportDiameter (μ t).toProbabilityMeasure) atTop (𝓝 0) := Iff.rfl

/-- Exponential decay of `supportDiameter (μ t)` implies `ConvergesToContinuumConsensus μ`. -/
theorem convergesToContinuumConsensus_of_exp_decay {d : ℕ}
    {μ : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {A γ s : ℝ} (hγ : 0 < γ)
    (hdec : ∀ t ≥ 0, supportDiameter (μ t).toProbabilityMeasure ≤
      A * Real.exp (-(γ * (t - s)))) :
    ConvergesToContinuumConsensus μ := by
  rw [convergesToContinuumConsensus_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun t ↦ supportDiameter_nonneg _)
    ((eventually_ge_atTop 0).mono hdec)
  have hexp : Tendsto (fun t : ℝ ↦ -(γ * (t - s))) atTop atBot :=
    tendsto_neg_atBot_iff.mpr
      ((tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop hγ)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hexp).const_mul A

end ContinuumSetup

section VelocityRegularity

private lemma continuous_of_psi_lipschitz {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖)) :
    Continuous (Function.uncurry ψ) := by
  obtain ⟨L, hL⟩ := hψ_lip
  let L' : ℝ := max L 0
  have hL'_pos : 0 < L' + 1 := by linarith [le_max_right L 0]
  rw [Metric.continuous_iff]
  rintro ⟨x₀, y₀⟩ ε hε
  refine ⟨ε / (2 * (L' + 1)), div_pos hε (by positivity), fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Real.dist_eq, Function.uncurry_apply_pair]
  have hdx : ‖x - x₀‖ < ε / (2 * (L' + 1)) := (le_max_left _ _).trans_lt hxy
  have hdy : ‖y - y₀‖ < ε / (2 * (L' + 1)) := (le_max_right _ _).trans_lt hxy
  have hsum : ‖y - y₀‖ + ‖x - x₀‖ < 2 * (ε / (2 * (L' + 1))) := by linarith
  calc |ψ x y - ψ x₀ y₀|
    _ ≤ L * (‖y - y₀‖ + ‖x - x₀‖) := hL x y x₀ y₀
    _ ≤ L' * (‖y - y₀‖ + ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right (le_max_left L 0) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (L' + 1) * (‖y - y₀‖ + ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ < (L' + 1) * (2 * (ε / (2 * (L' + 1)))) := mul_lt_mul_of_pos_left hsum hL'_pos
    _ = ε := by field_simp

private lemma lipschitzWith_of_forall_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {φ : E → F} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ C * ‖x - y‖) :
    LipschitzWith ⟨C, hC⟩ φ :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hφ x y

private lemma wasserstein_integrable_of_lipschitz {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {φ : EuclideanSpace ℝ (Fin d) → F} {C : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ y y', ‖φ y - φ y'‖ ≤ C * ‖y - y'‖)
    (μ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    Integrable φ μ.toProbabilityMeasure.toMeasure := by
  have hcont : Continuous φ := (lipschitzWith_of_forall_norm_sub_le hC hφ).continuous
  have hint_y := integrable_norm_of_wasserstein μ
  refine ((integrable_const ‖φ 0‖).add (hint_y.const_mul C)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  have hdiff := hφ y 0
  rw [sub_zero] at hdiff
  linarith [norm_le_norm_add_norm_sub' (φ y) (φ 0)]

private lemma norm_integral_sub_le_of_lipschitz {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {φ : EuclideanSpace ℝ (Fin d) → F}
    {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ y y', ‖φ y - φ y'‖ ≤ C * ‖y - y'‖)
    (μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    ‖(∫ y, φ y ∂μ.toProbabilityMeasure.toMeasure) -
      ∫ y, φ y ∂ν.toProbabilityMeasure.toMeasure‖ ≤ C * dist μ ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let μm : Measure E := μ.toProbabilityMeasure.toMeasure
  let νm : Measure E := ν.toProbabilityMeasure.toMeasure
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hconst : ∀ y, φ y = φ 0 := fun y ↦
      sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hφ y 0))
    simp_rw [hconst, integral_const, MeasureTheory.probReal_univ, one_smul, sub_self, norm_zero,
      zero_mul]
    rfl
  have hcont : Continuous φ := (lipschitzWith_of_forall_norm_sub_le hC hφ).continuous
  have hint_μ : Integrable φ μm := wasserstein_integrable_of_lipschitz hC hφ μ
  have hint_ν : Integrable φ νm := wasserstein_integrable_of_lipschitz hC hφ ν
  rw [wassersteinOneDist_eq_sInf_integral]
  refine (div_le_iff₀' hC_pos).1 ?_
  let S : Set ℝ := (fun π : Measure (E × E) ↦ ∫ z, ‖z.1 - z.2‖ ∂π) ''
    {π | IsCbCoupling π μm νm ∧ Integrable (fun z ↦ ‖z.1 - z.2‖) π}
  have hne : S.Nonempty := by
    let π₀ : Measure (E × E) := μm.prod νm
    have hπ₀ : TauCeti.IsCoupling π₀ μm νm := ⟨Measure.fst_prod, Measure.snd_prod⟩
    exact ⟨_, π₀, ⟨(isCbCoupling_iff_isCoupling).2 hπ₀, integrable_prod_norm_sub μ ν⟩, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨π, ⟨hπ, hint_d⟩, rfl⟩
  have hπc : TauCeti.IsCoupling π μm νm := (isCbCoupling_iff_isCoupling).1 hπ
  have hi1 : Integrable (fun z : E × E ↦ φ z.1) π :=
    hπc.measurePreserving_fst.integrable_comp_of_integrable hint_μ
  have hi2 : Integrable (fun z : E × E ↦ φ z.2) π :=
    hπc.measurePreserving_snd.integrable_comp_of_integrable hint_ν
  have heq : (∫ y, φ y ∂μm) - ∫ y, φ y ∂νm = ∫ z, φ z.1 - φ z.2 ∂π := by
    rw [← hπc.integral_comp_fst hcont.aestronglyMeasurable,
      ← hπc.integral_comp_snd hcont.aestronglyMeasurable, integral_sub hi1 hi2]
  rw [div_le_iff₀' hC_pos, heq]
  calc ‖∫ z, φ z.1 - φ z.2 ∂π‖
    _ ≤ ∫ z, C * ‖z.1 - z.2‖ ∂π :=
        norm_integral_le_of_norm_le (hint_d.const_mul C) (ae_of_all _ fun z ↦ hφ z.1 z.2)
    _ = C * ∫ z, ‖z.1 - z.2‖ ∂π := integral_const_mul C _

private lemma abs_cutoff_sub_cutoff_le {E : Type*} [NormedAddCommGroup E] (R : ℝ) (a b : E) :
    |max 0 (min 1 (R + 1 - ‖a‖)) - max 0 (min 1 (R + 1 - ‖b‖))| ≤ ‖a - b‖ := by
  have hmin (u v : ℝ) : |min (1 : ℝ) u - min 1 v| ≤ |u - v| := by
    have hsub (x y : ℝ) : min (1 : ℝ) x - min 1 y ≤ |x - y| := by
      rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
      · simp [min_eq_left hx, min_eq_left hy, abs_nonneg]
      · rw [min_eq_left hx, min_eq_right hy]
        exact (by linarith : 1 - y ≤ x - y).trans (le_abs_self _)
      · rw [min_eq_right hx, min_eq_left hy]; exact (by linarith : x - 1 ≤ 0).trans (abs_nonneg _)
      · rw [min_eq_right hx, min_eq_right hy]; exact le_abs_self _
    exact abs_le.2 ⟨by linarith [hsub v u, abs_sub_comm v u], hsub u v⟩
  have hmax (u v : ℝ) : |max (0 : ℝ) u - max 0 v| ≤ |u - v| := by
    have h1 : max (0 : ℝ) u - max 0 v ≤ |u - v| :=
      (max_sub_max_le_max _ _ _ _).trans (max_le (by simp [abs_nonneg]) (le_abs_self _))
    have h2 : max (0 : ℝ) v - max 0 u ≤ |u - v| := ((max_sub_max_le_max _ _ _ _).trans
      (max_le (by simp [abs_nonneg]) (le_abs_self _))).trans_eq (abs_sub_comm v u)
    exact abs_le.2 ⟨by linarith, h1⟩
  have hnorm : |(R + 1 - ‖a‖) - (R + 1 - ‖b‖)| ≤ ‖a - b‖ := by
    rw [show (R + 1 - ‖a‖) - (R + 1 - ‖b‖) = ‖b‖ - ‖a‖ by ring]
    exact (abs_norm_sub_norm_le b a).trans_eq (norm_sub_rev b a)
  exact (hmax _ _).trans ((hmin _ _).trans hnorm)

private lemma hkVelocity_cut_lipschitz {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {L : ℝ} (hL : ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    (α : ℝ → ℝ) (t₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let K := influenceSupNorm ψ
    let L' := max L 0
    let χ : E → ℝ := fun y ↦ max 0 (min 1 (R + 1 - ‖y‖))
    let f_cut : E → E := fun y ↦ χ y • ((α t₀ * ψ x₀ y) • (y - x₀))
    let C_cut := |α t₀| * K * (R + 1 + ‖x₀‖) + |α t₀| * (L' * (R + 1 + ‖x₀‖) + K)
    ∀ y y' : E, ‖f_cut y - f_cut y'‖ ≤ C_cut * ‖y - y'‖ := by
  intro E K L' χ f_cut C_cut y y'
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hL'_nn : 0 ≤ L' := le_max_right L 0
  have hR1 : 0 ≤ R + 1 + ‖x₀‖ := by linarith [norm_nonneg x₀]
  have hC_cut_nn : 0 ≤ C_cut := by dsimp only [C_cut]; positivity
  have hχ_zero (z : E) (hz : R + 1 ≤ ‖z‖) : χ z = 0 := by
    simp only [χ, min_eq_right (by linarith : R + 1 - ‖z‖ ≤ 1),
      max_eq_left (by linarith : R + 1 - ‖z‖ ≤ 0)]
  let f : E → E := fun z ↦ (α t₀ * ψ x₀ z) • (z - x₀)
  have hsplit (a b : E) (ha : ‖a‖ ≤ R + 1) : ‖f_cut a - f_cut b‖ ≤ C_cut * ‖a - b‖ := by
    have ha_bdd : ‖f a‖ ≤ |α t₀| * K * (R + 1 + ‖x₀‖) := by
      dsimp only [f]
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_pos x₀ a).le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (psi_le_influenceSupNorm hψ_bdd x₀ a)
        (abs_nonneg _)) ((norm_sub_le a x₀).trans (by linarith)) (norm_nonneg _) (by positivity)
    have hχ_ab : |χ a - χ b| ≤ ‖a - b‖ := abs_cutoff_sub_cutoff_le R a b
    by_cases hb : ‖b‖ ≤ R + 1
    · have heq : f_cut a - f_cut b = (χ a - χ b) • f a + χ b • (f a - f b) := by
        dsimp only [f_cut, f]; rw [sub_smul (χ a) (χ b), smul_sub (χ b)]; abel
      have hdiff : ‖f a - f b‖ ≤ |α t₀| * (L' * (R + 1 + ‖x₀‖) + K) * ‖a - b‖ := by
        have h1 : f a - f b = α t₀ • ((ψ x₀ a - ψ x₀ b) • (a - x₀) + ψ x₀ b • (a - b)) := by
          dsimp only [f]; rw [mul_smul, mul_smul, ← smul_sub (α t₀)]
          congr 1; simp only [sub_smul, smul_sub]; abel
        rw [h1, norm_smul, Real.norm_eq_abs]
        have hψab : |ψ x₀ a - ψ x₀ b| ≤ L' * ‖a - b‖ := by
          have h0 := hL x₀ a x₀ b; rw [sub_self, norm_zero, add_zero] at h0
          exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
        have hax : ‖a - x₀‖ ≤ R + 1 + ‖x₀‖ := (norm_sub_le a x₀).trans (by linarith)
        have hp1 : ‖(ψ x₀ a - ψ x₀ b) • (a - x₀)‖ ≤ L' * (R + 1 + ‖x₀‖) * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul hψab hax (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hp2 : ‖ψ x₀ b • (a - b)‖ ≤ K * ‖a - b‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hψ_pos x₀ b).le]
          exact mul_le_mul_of_nonneg_right (psi_le_influenceSupNorm hψ_bdd x₀ b) (norm_nonneg _)
        have hsum : ‖(ψ x₀ a - ψ x₀ b) • (a - x₀) + ψ x₀ b • (a - b)‖ ≤
            (L' * (R + 1 + ‖x₀‖) + K) * ‖a - b‖ := (norm_add_le _ _).trans (by linarith)
        exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
      rw [heq]
      have hpA : ‖(χ a - χ b) • f a‖ ≤ |α t₀| * K * (R + 1 + ‖x₀‖) * ‖a - b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hχ_ab ha_bdd (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
      have hpB : ‖χ b • (f a - f b)‖ ≤ |α t₀| * (L' * (R + 1 + ‖x₀‖) + K) * ‖a - b‖ := by
        rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
        exact (mul_le_mul (max_le zero_le_one (min_le_left _ _)) hdiff
          (norm_nonneg _) zero_le_one).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by dsimp only [C_cut]; linarith)
    · push Not at hb
      have heq : f_cut a - f_cut b = (χ a - χ b) • f a := by
        dsimp only [f_cut, f]; rw [hχ_zero b hb.le, zero_smul, sub_zero, sub_zero]
      rw [heq, norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul hχ_ab ha_bdd (norm_nonneg _) (norm_nonneg _)
      have hpos : 0 ≤ |α t₀| * (L' * (R + 1 + ‖x₀‖) + K) * ‖a - b‖ := by positivity
      dsimp only [C_cut]; linarith
  rcases le_or_gt ‖y‖ (R + 1) with hy | hy
  · exact hsplit y y' hy
  · rcases le_or_gt ‖y'‖ (R + 1) with hy' | hy'
    · rw [norm_sub_rev (f_cut y) (f_cut y')]
      exact (hsplit y' y hy').trans_eq (by rw [norm_sub_rev])
    · simp only [f_cut, hχ_zero y hy.le, hχ_zero y' hy'.le, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hC_cut_nn (norm_nonneg _)

private lemma hkVelocity_time_space_integrable {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_cont : Continuous (Function.uncurry ψ)) (α : ℝ → ℝ)
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (α t * ψ z y) • (y - z))
      ν.toProbabilityMeasure.toMeasure := by
  let K := influenceSupNorm ψ
  have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
  have hint_y := integrable_norm_of_wasserstein ν
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (α t * ψ z y) • (y - z)) :=
    (continuous_const.mul (hψ_cont.comp (continuous_const.prodMk continuous_id))).smul
      (continuous_id.sub continuous_const)
  refine ((hint_y.add (integrable_const ‖z‖)).const_mul (|α t| * K)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_pos z y).le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (psi_le_influenceSupNorm hψ_bdd z y)
    (abs_nonneg _)) (norm_sub_le y z) (norm_nonneg _) (by positivity)

private lemma hkVelocity_pt_time_space_bound {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {L : ℝ} (hL : ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    (α : ℝ → ℝ) (t t₀ : ℝ) (x x₀ y : EuclideanSpace ℝ (Fin d)) :
    let K := influenceSupNorm ψ
    let L' := max L 0
    ‖(α t * ψ x y) • (y - x) - (α t₀ * ψ x₀ y) • (y - x₀)‖ ≤
      (|α t - α t₀| * K + |α t₀| * L' * ‖x - x₀‖) * (‖y‖ + ‖x‖) + |α t₀| * K * ‖x - x₀‖ := by
  intro K L'
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hL'_nn : 0 ≤ L' := le_max_right L 0
  have hsplit : (α t * ψ x y) • (y - x) - (α t₀ * ψ x₀ y) • (y - x₀) =
      ((α t - α t₀) * ψ x y + α t₀ * (ψ x y - ψ x₀ y)) • (y - x) +
        (α t₀ * ψ x₀ y) • (x₀ - x) := by
    simp only [sub_mul, mul_sub, add_smul, sub_smul, smul_sub]; abel
  have hψxx₀ : |ψ x y - ψ x₀ y| ≤ L' * ‖x - x₀‖ := by
    have h0 := hL x y x₀ y
    rw [sub_self, norm_zero, zero_add] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hp1 : ‖((α t - α t₀) * ψ x y + α t₀ * (ψ x y - ψ x₀ y)) • (y - x)‖ ≤
      (|α t - α t₀| * K + |α t₀| * L' * ‖x - x₀‖) * (‖y‖ + ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (norm_sub_le y x) (norm_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (hψ_pos x y)]
      exact mul_le_mul_of_nonneg_left (psi_le_influenceSupNorm hψ_bdd x y) (abs_nonneg _)
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hψxx₀ (abs_nonneg _)).trans_eq (by ring)
  have hp2 : ‖(α t₀ * ψ x₀ y) • (x₀ - x)‖ ≤ |α t₀| * K * ‖x - x₀‖ := by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_pos x₀ y).le, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (psi_le_influenceSupNorm hψ_bdd x₀ y) (abs_nonneg _))
      (norm_nonneg _)
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hp1 hp2)

private lemma hkVelocity_tail_pt_bound {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {α : ℝ → ℝ} (t₀ R : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)} (hR : 2 * ‖x₀‖ ≤ R)
    (y : EuclideanSpace ℝ (Fin d)) :
    let K := influenceSupNorm ψ
    let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ max 0 (min 1 (R + 1 - ‖z‖))
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (α t₀ * ψ x₀ z) • (z - x₀)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ max 0 (‖z‖ - R / 2)
    ‖f y - χ y • f y‖ ≤ 3 * (|α t₀| + 1) * K * g y := by
  intro K χ f g
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have heq : f y - χ y • f y = (1 - χ y) • f y := by rw [sub_smul, one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (max_le zero_le_one (min_le_left _ _)))]
  rcases le_or_gt ‖y‖ R with hy | hy
  · have h1 : max 0 (min 1 (R + 1 - ‖y‖)) = 1 := by
      simp only [min_eq_left (by linarith : 1 ≤ R + 1 - ‖y‖), max_eq_right zero_le_one]
    rw [h1, sub_self, zero_mul]
    exact mul_nonneg (by positivity) (le_max_left _ _)
  · have h1 : 1 - max 0 (min 1 (R + 1 - ‖y‖)) ≤ 1 := sub_le_self 1 (le_max_left _ _)
    have h2 : ‖y‖ + ‖x₀‖ ≤ 3 * g y := by
      have hmax : g y = ‖y‖ - R / 2 := max_eq_right (by linarith [norm_nonneg x₀])
      rw [hmax]; linarith
    have hf : ‖f y‖ ≤ (|α t₀| + 1) * K * (‖y‖ + ‖x₀‖) := by
      dsimp only [f]
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hψ_pos x₀ y).le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (psi_le_influenceSupNorm hψ_bdd x₀ y)
        (by positivity) |>.trans (mul_le_mul_of_nonneg_right (by linarith) hK.le))
        (norm_sub_le y x₀) (norm_nonneg _) (by positivity)
    calc (1 - max 0 (min 1 (R + 1 - ‖y‖))) * ‖f y‖
      _ ≤ 1 * ‖f y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (|α t₀| + 1) * K * (‖y‖ + ‖x₀‖) := by linarith
      _ ≤ (|α t₀| + 1) * K * (3 * g y) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * (|α t₀| + 1) * K * g y := by ring

private lemma tendsto_tail_integral_zero {d : ℕ}
    (ν₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n : ℕ ↦ ∫ y : EuclideanSpace ℝ (Fin d),
      max 0 (‖y‖ - (n : ℝ) / 2) ∂ν₀.toProbabilityMeasure.toMeasure) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν₀m : Measure E := ν₀.toProbabilityMeasure.toMeasure
  have hint_y₀ : Integrable (fun y : E ↦ ‖y‖) ν₀m := integrable_norm_of_wasserstein ν₀
  nth_rw 2 [← integral_zero E ℝ]
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖y‖)
    (fun n ↦ (continuous_const.max (continuous_norm.sub continuous_const)).aestronglyMeasurable)
    hint_y₀ (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg y) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (2 * ‖y‖))] with n hn
    have hn' : 2 * ‖y‖ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp only [max_eq_left (by linarith : ‖y‖ - (n : ℝ) / 2 ≤ 0)]

private lemma hkVelocity_time_space_close {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {L : ℝ} (hL : ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    (hψ_cont : Continuous (Function.uncurry ψ)) (α : ℝ → ℝ)
    (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    {t t₀ M₀ ε : ℝ} {x x₀ : EuclideanSpace ℝ (Fin d)} (hM₀ : 0 ≤ M₀)
    (hν_mom : ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ∂ν.toProbabilityMeasure.toMeasure ≤ M₀ + 1)
    (hx_1 : ‖x - x₀‖ < 1)
    (hα_lt : |α t - α t₀| < ε / (6 * (influenceSupNorm ψ * (M₀ + 1 + ‖x₀‖ + 1) + 1)))
    (hx_lt : ‖x - x₀‖ < ε / (6 * ((|α t₀| * max L 0 * (M₀ + 1 + ‖x₀‖ + 1) +
      |α t₀| * influenceSupNorm ψ) + 1))) :
    ‖hkVelocity ψ α ν.toProbabilityMeasure.toMeasure t x -
      hkVelocity ψ α ν.toProbabilityMeasure.toMeasure t₀ x₀‖ < ε / 3 := by
  let E := EuclideanSpace ℝ (Fin d)
  let K := influenceSupNorm ψ
  let L' := max L 0
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  have hL'_nn : 0 ≤ L' := le_max_right L 0
  let νm : Measure E := ν.toProbabilityMeasure.toMeasure
  let C₁ : ℝ := |α t - α t₀| * K + |α t₀| * L' * ‖x - x₀‖
  let C₂ : ℝ := |α t₀| * K * ‖x - x₀‖
  have hdiv6 {b : ℝ} (hb : 0 < b) : b * (ε / (6 * b)) = ε / 6 := by
    rw [← mul_div_assoc, mul_comm b ε, mul_div_mul_right _ _ hb.ne']
  have hcalc : ‖hkVelocity ψ α νm t x - hkVelocity ψ α νm t₀ x₀‖ ≤
      C₁ * (M₀ + 1 + ‖x₀‖ + 1) + C₂ := by
    rw [hkVelocity_def, hkVelocity_def,
      ← integral_sub (hkVelocity_time_space_integrable hψ_pos hψ_bdd hψ_cont α ν t x)
        (hkVelocity_time_space_integrable hψ_pos hψ_bdd hψ_cont α ν t₀ x₀)]
    have hint_rhs : Integrable (fun y : E ↦ C₁ * (‖y‖ + ‖x‖) + C₂) νm :=
      (((integrable_norm_of_wasserstein ν).add (integrable_const ‖x‖)).const_mul C₁).add
        (integrable_const C₂)
    refine (norm_integral_le_of_norm_le hint_rhs
      (ae_of_all _ (hkVelocity_pt_time_space_bound hψ_pos hψ_bdd hL α t t₀ x x₀))).trans ?_
    rw [integral_const_mul_norm_add_const ν C₁ ‖x‖ C₂]
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      linarith [norm_sub_norm_le x x₀, abs_le.1 (abs_norm_sub_norm_le x x₀ |>.trans hx_1.le)]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
  have hterm1 : |α t - α t₀| * K * (M₀ + 1 + ‖x₀‖ + 1) < ε / 6 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : K * (M₀ + 1 + ‖x₀‖ + 1) ≤
      K * (M₀ + 1 + ‖x₀‖ + 1) + 1) (abs_nonneg (α t - α t₀))
    have h2 := mul_lt_mul_of_pos_right hα_lt (by positivity : 0 < K * (M₀ + 1 + ‖x₀‖ + 1) + 1)
    rw [mul_assoc]
    exact (h1.trans_lt h2).trans_eq ((mul_comm _ _).trans (hdiv6 (by positivity)))
  have hterm2 : (|α t₀| * L' * (M₀ + 1 + ‖x₀‖ + 1) + |α t₀| * K) * ‖x - x₀‖ < ε / 6 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith :
      |α t₀| * L' * (M₀ + 1 + ‖x₀‖ + 1) + |α t₀| * K ≤
        (|α t₀| * L' * (M₀ + 1 + ‖x₀‖ + 1) + |α t₀| * K) + 1) (norm_nonneg (x - x₀))
    have h2 := mul_lt_mul_of_pos_left hx_lt
      (by positivity : 0 < (|α t₀| * L' * (M₀ + 1 + ‖x₀‖ + 1) + |α t₀| * K) + 1)
    exact (h1.trans_lt h2).trans_eq (hdiv6 (by positivity))
  calc ‖hkVelocity ψ α νm t x - hkVelocity ψ α νm t₀ x₀‖
    _ ≤ C₁ * (M₀ + 1 + ‖x₀‖ + 1) + C₂ := hcalc
    _ = |α t - α t₀| * K * (M₀ + 1 + ‖x₀‖ + 1) +
          (|α t₀| * L' * (M₀ + 1 + ‖x₀‖ + 1) + |α t₀| * K) * ‖x - x₀‖ := by
        dsimp only [C₁, C₂]; ring
    _ < ε / 6 + ε / 6 := add_lt_add hterm1 hterm2
    _ = ε / 3 := by ring

/-- Continuity of `hkVelocity ψ α ν t x` with respect to `(ν, t, x)` on `P_1(ℝ^d) × ℝ × ℝ^d`
for globally Lipschitz `ψ` and continuous `α`. -/
theorem hkVelocity_continuous {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    (hψ_lip : ∃ L, ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun q :
        TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)) ×
          ℝ × EuclideanSpace ℝ (Fin d) ↦
      hkVelocity ψ α q.1.toProbabilityMeasure.toMeasure q.2.1 q.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hψ_pos hψ_bdd
  obtain ⟨L, hL⟩ := hψ_lip
  let L' : ℝ := max L 0
  have hL'_nn : 0 ≤ L' := le_max_right L 0
  have hψ_cont : Continuous (Function.uncurry ψ) := continuous_of_psi_lipschitz ⟨L, hL⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨ν₀, t₀, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ν₀m : Measure E := ν₀.toProbabilityMeasure.toMeasure
  let M₀ : ℝ := ∫ y : E, ‖y‖ ∂ν₀m
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ ↦ norm_nonneg _
  let C_tail : ℝ := 3 * (|α t₀| + 1) * K
  have hC_tail : 0 < C_tail := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_tail_integral_zero ν₀)
    (ε / (6 * C_tail)) (by positivity)
  let N : ℕ := max N₀ (max 2 (Nat.ceil (2 * ‖x₀‖) + 1))
  let R : ℝ := (N : ℝ)
  have hR_x₀ : 2 * ‖x₀‖ ≤ R := (Nat.le_ceil _).trans <|
    Nat.cast_le.2 ((Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let g_R : E → ℝ := fun y ↦ max 0 (‖y‖ - R / 2)
  have hgN : ∫ y : E, g_R y ∂ν₀m < ε / (6 * C_tail) := by
    have h := hN₀ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_left _ _)] at h
  have hg_lip : ∀ y y' : E, ‖g_R y - g_R y'‖ ≤ 1 * ‖y - y'‖ := fun y y' ↦ by
    rw [one_mul, Real.norm_eq_abs]
    have h1 (a b : E) : g_R a - g_R b ≤ ‖a - b‖ := (max_sub_max_le_max _ _ _ _).trans
      (max_le (by simp [norm_nonneg]) (by linarith [norm_sub_norm_le a b]))
    exact abs_le.2 ⟨by linarith [h1 y' y, norm_sub_rev y' y], h1 y y'⟩
  let χ : E → ℝ := fun y ↦ max 0 (min 1 (R + 1 - ‖y‖))
  let f : E → E := fun y ↦ (α t₀ * ψ x₀ y) • (y - x₀)
  let f_cut : E → E := fun y ↦ χ y • f y
  let C_cut : ℝ := |α t₀| * K * (R + 1 + ‖x₀‖) + |α t₀| * (L' * (R + 1 + ‖x₀‖) + K)
  have hC_cut_nn : 0 ≤ C_cut := by positivity
  have hf_cut_lip := hkVelocity_cut_lipschitz hψ_pos hψ_bdd hL α t₀ (Nat.cast_nonneg N) x₀
  have htail_pt := hkVelocity_tail_pt_bound hψ_pos hψ_bdd (α := α) t₀ R hR_x₀
  obtain ⟨δ_α, hδ_α, hα_close⟩ := Metric.continuousAt_iff.1 (hα.continuousAt (x := t₀))
    (ε / (6 * (K * (M₀ + 1 + ‖x₀‖ + 1) + 1))) (by positivity)
  let δ : ℝ := min 1 (min δ_α (min (ε / (6 * (C_cut + C_tail + 1)))
    (ε / (6 * ((|α t₀| * L' * (M₀ + 1 + ‖x₀‖ + 1) + |α t₀| * K) + 1)))))
  refine ⟨δ, by positivity, ?_⟩
  rintro ⟨ν, t, x⟩ hdist
  have hν_dist : dist ν ν₀ < δ := (le_max_left _ _).trans_lt hdist
  have ht_dist : dist t t₀ < δ := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hdist)
  have hx_dist : dist x x₀ < δ := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hdist)
  have hx_1 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx_dist.trans_le (min_le_left _ _)
  let νm : Measure E := ν.toProbabilityMeasure.toMeasure
  have hν_mom : ∫ y : E, ‖y‖ ∂νm ≤ M₀ + 1 := by
    have hnorm_lip : ∀ y y' : E, ‖‖y‖ - ‖y'‖‖ ≤ 1 * ‖y - y'‖ := fun y y' ↦ by
      simpa only [one_mul, Real.norm_eq_abs] using abs_norm_sub_norm_le y y'
    have hsub := norm_integral_sub_le_of_lipschitz zero_le_one hnorm_lip ν ν₀
    rw [one_mul, Real.norm_eq_abs] at hsub
    linarith [(abs_le.1 hsub).2, hν_dist.trans_le (min_le_left _ _)]
  have hdiv6 (a : ℝ) {b : ℝ} (hb : 0 < b) : b * (a / (6 * b)) = a / 6 := by
    rw [← mul_div_assoc, mul_comm b a, mul_div_mul_right _ _ hb.ne']
  have hP1 : ‖hkVelocity ψ α νm t x - hkVelocity ψ α νm t₀ x₀‖ < ε / 3 :=
    hkVelocity_time_space_close hψ_pos hψ_bdd hL hψ_cont α ν hM₀ hν_mom hx_1
      (hα_close (ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      (by simpa only [dist_eq_norm] using
        hx_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hP2 : ‖hkVelocity ψ α νm t₀ x₀ - hkVelocity ψ α ν₀m t₀ x₀‖ < 2 * ε / 3 := by
    have hcut_diff := norm_integral_sub_le_of_lipschitz hC_cut_nn hf_cut_lip ν ν₀
    have hg_diff := norm_integral_sub_le_of_lipschitz zero_le_one hg_lip ν ν₀
    rw [one_mul, Real.norm_eq_abs] at hg_diff
    have htail (μ : TauCeti.WassersteinSpace 1 E) :
        ‖(∫ y, f y ∂μ.toProbabilityMeasure.toMeasure) -
          ∫ y, f_cut y ∂μ.toProbabilityMeasure.toMeasure‖ ≤
          C_tail * ∫ y, g_R y ∂μ.toProbabilityMeasure.toMeasure := by
      rw [← integral_sub (hkVelocity_time_space_integrable hψ_pos hψ_bdd hψ_cont α μ t₀ x₀)
        (wasserstein_integrable_of_lipschitz hC_cut_nn hf_cut_lip μ)]
      exact (norm_integral_le_of_norm_le
        ((wasserstein_integrable_of_lipschitz zero_le_one hg_lip μ).const_mul C_tail)
        (ae_of_all _ htail_pt)).trans_eq (integral_const_mul C_tail _)
    have hδ_ν : dist ν ν₀ < ε / (6 * (C_cut + C_tail + 1)) :=
      hν_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hbd_mul {c : ℝ} (hc : c ≤ C_cut + C_tail + 1) : c * dist ν ν₀ < ε / 6 :=
      ((mul_le_mul_of_nonneg_right hc dist_nonneg).trans_lt
        (mul_lt_mul_of_pos_left hδ_ν (by positivity))).trans_eq (hdiv6 ε (by positivity))
    have hcg₀ : C_tail * (∫ y, g_R y ∂ν₀m) < ε / 6 :=
      (mul_lt_mul_of_pos_left hgN hC_tail).trans_eq (hdiv6 ε hC_tail)
    have hb2 : C_tail * (∫ y, g_R y ∂νm) < ε / 3 := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hg_diff).2] :
        ∫ y, g_R y ∂νm ≤ (∫ y, g_R y ∂ν₀m) + dist ν ν₀) hC_tail.le
      linarith [hbd_mul (by linarith : C_tail ≤ C_cut + C_tail + 1)]
    let a := (∫ y, f y ∂νm) - ∫ y, f_cut y ∂νm
    let b := (∫ y, f_cut y ∂νm) - ∫ y, f_cut y ∂ν₀m
    let c := (∫ y, f y ∂ν₀m) - ∫ y, f_cut y ∂ν₀m
    change ‖(∫ y, f y ∂νm) - ∫ y, f y ∂ν₀m‖ < 2 * ε / 3
    rw [show (∫ y, f y ∂νm) - ∫ y, f y ∂ν₀m = a + b - c by dsimp only [a, b, c]; abel]
    linarith [norm_sub_le (a + b) c, norm_add_le a b, htail ν, hcut_diff, htail ν₀,
      hbd_mul (by linarith : C_cut ≤ C_cut + C_tail + 1)]
  rw [dist_eq_norm, show hkVelocity ψ α νm t x - hkVelocity ψ α ν₀m t₀ x₀ =
    (hkVelocity ψ α νm t x - hkVelocity ψ α νm t₀ x₀) +
      (hkVelocity ψ α νm t₀ x₀ - hkVelocity ψ α ν₀m t₀ x₀) by abel]
  linarith [norm_add_le (hkVelocity ψ α νm t x - hkVelocity ψ α νm t₀ x₀)
    (hkVelocity ψ α νm t₀ x₀ - hkVelocity ψ α ν₀m t₀ x₀)]

/-- Spatial Lipschitz bound for `hkVelocity` with respect to `x ∈ closedBall 0 R` and
arbitrary `x'` when `ψ` is globally Lipschitz. -/
theorem hkVelocity_lipschitzOn_closedBall {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_pos : ∀ y z, 0 < ψ y z) (hψ_bdd : ∃ K, ∀ y z, ψ y z ≤ K)
    {L : ℝ} (hL : ∀ x y x' y', |ψ x y - ψ x' y'| ≤ L * (‖y - y'‖ + ‖x - x'‖))
    (α : ℝ → ℝ) (ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (t R : ℝ) {x : EuclideanSpace ℝ (Fin d)} (x' : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ closedBall 0 R) :
    ‖hkVelocity ψ α ν.toProbabilityMeasure.toMeasure t x -
        hkVelocity ψ α ν.toProbabilityMeasure.toMeasure t x'‖ ≤
      |α t| * (max L 0 * ((∫ y, ‖y‖ ∂ν.toProbabilityMeasure.toMeasure) + R) +
        influenceSupNorm ψ) * ‖x - x'‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let νm : Measure E := ν.toProbabilityMeasure.toMeasure
  let K := influenceSupNorm ψ
  let L' := max L 0
  have hK : 0 ≤ K := (influenceSupNorm_pos hψ_pos hψ_bdd).le
  have hL'_nn : 0 ≤ L' := le_max_right L 0
  have hψ_cont : Continuous (Function.uncurry ψ) := continuous_of_psi_lipschitz ⟨L, hL⟩
  have hint_y : Integrable (fun y : E ↦ ‖y‖) νm := integrable_norm_of_wasserstein ν
  have hint_fn (z : E) : Integrable (fun y : E ↦ (α t * ψ z y) • (y - z)) νm :=
    hkVelocity_time_space_integrable hψ_pos hψ_bdd hψ_cont α ν t z
  rw [hkVelocity_def, hkVelocity_def, ← integral_sub (hint_fn x) (hint_fn x')]
  have hpt : ∀ y : E, ‖(α t * ψ x y) • (y - x) - (α t * ψ x' y) • (y - x')‖ ≤
      |α t| * (L' * (‖y‖ + R) + K) * ‖x - x'‖ := fun y ↦ by
    have hsplit : (α t * ψ x y) • (y - x) - (α t * ψ x' y) • (y - x') =
        α t • ((ψ x y - ψ x' y) • (y - x) + ψ x' y • (x' - x)) := by
      rw [mul_smul, mul_smul, ← smul_sub (α t)]
      congr 1; simp only [sub_smul, smul_sub]; abel
    rw [hsplit, norm_smul, Real.norm_eq_abs]
    have hψ_xx' : |ψ x y - ψ x' y| ≤ L' * ‖x - x'‖ := by
      have h0 := hL x y x' y
      rw [sub_self, norm_zero, zero_add] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    have hyx : ‖y - x‖ ≤ ‖y‖ + R :=
      (norm_sub_le y x).trans (add_le_add le_rfl (mem_closedBall_zero_iff.1 hx))
    have hp1 : ‖(ψ x y - ψ x' y) • (y - x)‖ ≤ L' * (‖y‖ + R) * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hψ_xx' hyx (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : ‖ψ x' y • (x' - x)‖ ≤ K * ‖x - x'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hψ_pos x' y).le, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (psi_le_influenceSupNorm hψ_bdd x' y) (norm_nonneg _)
    have hsum : ‖(ψ x y - ψ x' y) • (y - x) + ψ x' y • (x' - x)‖ ≤
        (L' * (‖y‖ + R) + K) * ‖x - x'‖ := (norm_add_le _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  have hint_bnd : Integrable (fun y : E ↦ |α t| * (L' * (‖y‖ + R) + K) * ‖x - x'‖) νm :=
    ((((hint_y.add (integrable_const R)).const_mul L').add (integrable_const K)).const_mul
      |α t|).mul_const ‖x - x'‖
  calc ‖∫ y, (α t * ψ x y) • (y - x) - (α t * ψ x' y) • (y - x') ∂νm‖
    _ ≤ ∫ y, |α t| * (L' * (‖y‖ + R) + K) * ‖x - x'‖ ∂νm :=
        norm_integral_le_of_norm_le hint_bnd (ae_of_all _ hpt)
    _ = |α t| * (L' * ((∫ y, ‖y‖ ∂νm) + R) + K) * ‖x - x'‖ := by
        rw [integral_mul_const, integral_const_mul, integral_const_mul_norm_add_const ν L' R K]

end VelocityRegularity

end Papers.arxiv_2306_07658
