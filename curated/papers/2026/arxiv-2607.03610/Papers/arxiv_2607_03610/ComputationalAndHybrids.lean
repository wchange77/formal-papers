module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.Probabilistic
public import Papers.arxiv_2607_03610.Defs
public import Papers.arxiv_2607_03610.ErrataEntropyAndISS

import PaperLib.MeasureTheory.Group.TranslationOverlap
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Observer-Quotient Security: Computational Games, Hybrid Averaging, and Observer Classes

Formalizes computational observer-quotient games, hybrid averaging, resource-bounded observer
classes, negligible security, and the IND-CPA embedding from
`main.tex` (`arXiv:2607.03610v1`):

- **Computational observer-quotient games**: `CompTransducer`, `CompDistinguisher`,
  `CompOQSG`, `compOQSGAdv`, `compObserverDist`, `CompEpsObsEquiv`,
  `HasBoundaryAdvantageBound`, and ISS recursion transfers
  (`boundary_advantage_one_step_iss_transfer`, `boundary_advantage_linear_pl_transfer`,
  `boundary_advantage_limsup_transfer`).
- **Averaging for indexed hybrids**: `exists_adjacent_abs_sub_gt_div`,
  `averaging_indexed_hybrids`, `averaging_indexed_hybrids_pmf`, and
  `averaging_indexed_hybrids_cond`.
- **Computational observer classes**: `resourceBoundedObserverDist`, `ResourceObsEquiv`,
  `resource_monotonicity`, `IsNegligible`, `IsNegligibleOQSGSecure`, and
  `ind_security_as_oqsg_special_case`.

## Formalization notes

None.
-/

public section

open Computability Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2607_03610

universe u v w r

/-! ### Computational Observer-Quotient Security Games -/

section ComputationalOQSG

/-- A randomized transducer from encoded states `X` to transcript outputs `Out`, realized by a
`Computability.ProbAlg` on random-tape space `(Ω, μ)` together with output measurability. -/
structure CompTransducer (X : Type u) [MeasurableSpace X]
    (Ω : Type r) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Transcript output space of the transducer. -/
  Out : Type v
  /-- Measurable space structure on `Out`. -/
  [instMeasurableSpace : MeasurableSpace Out]
  /-- Underlying probabilistic algorithm computing `(x, ω) ↦ out` and running time. -/
  alg : ProbAlg X Ω Out
  /-- Output measurability in `(x, ω)`. -/
  measurable_out : Measurable (fun p : X × Ω ↦ alg.out p.1 p.2)

scoped[Papers.arxiv_2607_03610] attribute [instance] CompTransducer.instMeasurableSpace

/-- The Markov kernel induced by a `Computability.ProbAlg` on random-tape probability space
`(Ω, μ)`, pushing forward `μ` through `alg.out x`. -/
noncomputable def probAlgKernel {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]
    {Ω : Type r} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : ProbAlg X Ω Y) (hmeas : Measurable (fun p : X × Ω ↦ alg.out p.1 p.2)) :
    Kernel X Y where
  toFun := fun x ↦ μ.map (fun ω ↦ alg.out x ω)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : (fun x : X ↦ (μ.map (fun ω ↦ alg.out x ω)) s) =
        fun x : X ↦ ∫⁻ ω, Set.indicator ((fun q : X × Ω ↦ alg.out q.1 q.2) ⁻¹' s)
          (1 : X × Ω → ℝ≥0∞) (x, ω) ∂μ := by
      funext x
      have hx : Measurable (fun ω ↦ alg.out x ω) :=
        hmeas.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hx hs, ← lintegral_indicator_one (hx hs)]
      exact lintegral_congr fun ω ↦ by by_cases h : alg.out x ω ∈ s <;> simp [Set.indicator, h]
    rw [h1]
    exact (measurable_const.indicator (hmeas hs)).lintegral_prod_right'

/-- Pointwise evaluation of `probAlgKernel`. -/
@[simp, grind =]
theorem probAlgKernel_apply {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]
    {Ω : Type r} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : ProbAlg X Ω Y) (hmeas : Measurable (fun p : X × Ω ↦ alg.out p.1 p.2)) (x : X) :
    probAlgKernel μ alg hmeas x = μ.map (fun ω ↦ alg.out x ω) := by rfl

/-- `probAlgKernel` is a Markov kernel. -/
instance isMarkovKernel_probAlgKernel {X : Type u} [MeasurableSpace X]
    {Y : Type v} [MeasurableSpace Y] {Ω : Type r} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (alg : ProbAlg X Ω Y)
    (hmeas : Measurable (fun p : X × Ω ↦ alg.out p.1 p.2)) :
    IsMarkovKernel (probAlgKernel μ alg hmeas) where
  isProbabilityMeasure x := by
    rw [probAlgKernel_apply]
    have hx : Measurable (fun ω ↦ alg.out x ω) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    exact (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance

/-- The `ObserverChannel` associated with a computational transducer `π`. -/
@[expose] noncomputable def CompTransducer.toObserverChannel {X : Type u} [MeasurableSpace X]
    {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : CompTransducer.{u, v, r} X Ω μ) : ObserverChannel.{u, v} X where
  Out := π.Out
  kernel := probAlgKernel μ π.alg π.measurable_out

/-- Pointwise evaluation of `CompTransducer.toObserverChannel`. -/
@[simp, grind =]
theorem CompTransducer.toObserverChannel_apply {X : Type u} [MeasurableSpace X]
    {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : CompTransducer.{u, v, r} X Ω μ) (x : X) :
    π.toObserverChannel.kernel x = μ.map (fun ω ↦ π.alg.out x ω) := by rfl

/-- The observer channel induced by a computational transducer is a Markov kernel. -/
instance CompTransducer.isMarkovKernel_toObserverChannel {X : Type u} [MeasurableSpace X]
    {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : CompTransducer.{u, v, r} X Ω μ) : IsMarkovKernel π.toObserverChannel.kernel :=
  isMarkovKernel_probAlgKernel μ π.alg π.measurable_out

/-- A randomized distinguisher on input space `Y` with random tape space `(Ω, μ)` and
Boolean decision output, together with a resource/size parameter (circuit size or step bound). -/
structure CompDistinguisher (Y : Type u) [MeasurableSpace Y]
    (Ω : Type r) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Probabilistic decision algorithm mapping `(y, ω)` to `Bool` with step count. -/
  alg : ProbAlg Y Ω Bool
  /-- Nonuniform circuit size or resource parameter of the distinguisher. -/
  circuitSize : ℕ
  /-- Joint measurability of the Boolean decision output. -/
  measurable_out : Measurable (fun p : Y × Ω ↦ alg.out p.1 p.2)

section DistinguisherAPI

variable {Y : Type u} [MeasurableSpace Y] {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Acceptance probability `Pr[D(y) = 1]` of a computational distinguisher `D` on input `y`. -/
noncomputable def CompDistinguisher.acceptProb
    (D : CompDistinguisher.{u, r} Y Ω μ) (y : Y) : ℝ :=
  μ.real {ω : Ω | D.alg.out y ω = true}

/-- Definitional unfolding of `CompDistinguisher.acceptProb`. -/
theorem CompDistinguisher.acceptProb_def (D : CompDistinguisher.{u, r} Y Ω μ) :
    D.acceptProb = fun y ↦ μ.real {ω : Ω | D.alg.out y ω = true} := by rfl

/-- Pointwise evaluation of `CompDistinguisher.acceptProb`. -/
@[simp, grind =]
theorem CompDistinguisher.acceptProb_apply (D : CompDistinguisher.{u, r} Y Ω μ) (y : Y) :
    D.acceptProb y = μ.real {ω : Ω | D.alg.out y ω = true} := by rfl

/-- Measurability of the acceptance probability map `y ↦ Pr[D(y) = 1]`. -/
theorem CompDistinguisher.measurable_acceptProb [IsFiniteMeasure μ]
    (D : CompDistinguisher.{u, r} Y Ω μ) : Measurable D.acceptProb := by
  have h1 : D.acceptProb = fun y : Y ↦
      (∫⁻ ω, Set.indicator ((fun p : Y × Ω ↦ D.alg.out p.1 p.2) ⁻¹' {true})
        (1 : Y × Ω → ℝ≥0∞) (y, ω) ∂μ).toReal := by
    funext y
    rw [CompDistinguisher.acceptProb_apply, Measure.real_def]
    congr 1
    have hy : Measurable (fun ω ↦ D.alg.out y ω) :=
      D.measurable_out.comp (measurable_const.prodMk measurable_id)
    have hset : {ω : Ω | D.alg.out y ω = true} = (fun ω ↦ D.alg.out y ω) ⁻¹' {true} := rfl
    rw [hset, ← lintegral_indicator_one (hy (measurableSet_singleton true))]
    exact lintegral_congr fun ω ↦ by by_cases h : D.alg.out y ω = true <;> simp [Set.indicator, h]
  rw [h1]
  have hmeas : Measurable (fun p : Y × Ω ↦
      Set.indicator ((fun q : Y × Ω ↦ D.alg.out q.1 q.2) ⁻¹' {true})
        (1 : Y × Ω → ℝ≥0∞) p) :=
    measurable_const.indicator (D.measurable_out (measurableSet_singleton true))
  exact ENNReal.measurable_toReal.comp hmeas.lintegral_prod_right'

/-- Nonnegativity of `CompDistinguisher.acceptProb`. -/
theorem CompDistinguisher.acceptProb_nonneg (D : CompDistinguisher.{u, r} Y Ω μ) (y : Y) :
    0 ≤ D.acceptProb y := MeasureTheory.measureReal_nonneg

/-- `CompDistinguisher.acceptProb` is at most `1` under a probability measure `μ`. -/
theorem CompDistinguisher.acceptProb_le_one [IsProbabilityMeasure μ]
    (D : CompDistinguisher.{u, r} Y Ω μ) (y : Y) : D.acceptProb y ≤ 1 := by
  rw [CompDistinguisher.acceptProb_apply]; exact MeasureTheory.measureReal_le_one

/-- Overall acceptance probability `Pr[D(Y) = 1]` of a distinguisher `D` on input law `ν`. -/
noncomputable def CompDistinguisher.evalProb
    (D : CompDistinguisher.{u, r} Y Ω μ) (ν : Measure Y) : ℝ :=
  (ν.prod μ).real {p : Y × Ω | D.alg.out p.1 p.2 = true}

/-- Definitional unfolding of `CompDistinguisher.evalProb`. -/
theorem CompDistinguisher.evalProb_def (D : CompDistinguisher.{u, r} Y Ω μ) :
    D.evalProb = fun ν ↦ (ν.prod μ).real {p : Y × Ω | D.alg.out p.1 p.2 = true} := by rfl

/-- Pointwise evaluation of `CompDistinguisher.evalProb`. -/
@[simp, grind =]
theorem CompDistinguisher.evalProb_apply (D : CompDistinguisher.{u, r} Y Ω μ) (ν : Measure Y) :
    D.evalProb ν = (ν.prod μ).real {p : Y × Ω | D.alg.out p.1 p.2 = true} := by rfl

/-- Nonnegativity of `CompDistinguisher.evalProb`. -/
theorem CompDistinguisher.evalProb_nonneg (D : CompDistinguisher.{u, r} Y Ω μ) (ν : Measure Y) :
    0 ≤ D.evalProb ν := MeasureTheory.measureReal_nonneg

/-- `CompDistinguisher.evalProb` is bounded above by `1` for probability measures. -/
theorem CompDistinguisher.evalProb_le_one [IsProbabilityMeasure μ]
    (D : CompDistinguisher.{u, r} Y Ω μ) (ν : Measure Y) [IsProbabilityMeasure ν] :
    D.evalProb ν ≤ 1 := by
  rw [CompDistinguisher.evalProb_apply]; exact MeasureTheory.measureReal_le_one

/-- `CompDistinguisher.evalProb` equals the integral of `D.acceptProb` against `ν`. -/
theorem CompDistinguisher.evalProb_eq_integral [IsProbabilityMeasure μ]
    (D : CompDistinguisher.{u, r} Y Ω μ) (ν : Measure Y) :
    D.evalProb ν = ∫ y, D.acceptProb y ∂ν := by
  rw [CompDistinguisher.evalProb_apply, Measure.real_def]
  let S : Set (Y × Ω) := (fun p : Y × Ω ↦ D.alg.out p.1 p.2) ⁻¹' {true}
  have hS : MeasurableSet S := D.measurable_out (measurableSet_singleton true)
  change ((ν.prod μ) S).toReal = ∫ y, D.acceptProb y ∂ν
  rw [Measure.prod_apply hS]
  have hmeas_g : AEMeasurable (fun y : Y ↦ μ (Prod.mk y ⁻¹' S)) ν :=
    (measurable_measure_prodMk_left hS).aemeasurable
  rw [← integral_toReal hmeas_g (Filter.Eventually.of_forall fun y ↦ (measure_ne_top μ _).lt_top)]
  rfl

/-- Acceptance probability of `D` on a `PMF`-distributed input equals the weighted sum
`∑' y, (P y).toReal * D.acceptProb y`. -/
theorem CompDistinguisher.evalProb_pmf_eq_tsum [MeasurableSingletonClass Y]
    [IsProbabilityMeasure μ] (D : CompDistinguisher.{u, r} Y Ω μ) (P : PMF Y) :
    D.evalProb P.toMeasure = ∑' y : Y, (P y).toReal * D.acceptProb y := by
  have _ : IsProbabilityMeasure P.toMeasure := PMF.toMeasure.isProbabilityMeasure P
  have hint : Integrable D.acceptProb P.toMeasure :=
    Integrable.of_bound D.measurable_acceptProb.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (D.acceptProb_nonneg y)]
        exact D.acceptProb_le_one y)
  rw [D.evalProb_eq_integral P.toMeasure, PMF.integral_eq_tsum P D.acceptProb hint]; rfl

/-- Distinguishing advantage of `D` between `ν₀, ν₁` is bounded by `probTvDist ν₀ ν₁`. -/
theorem CompDistinguisher.abs_evalProb_sub_le_probTvDist [IsProbabilityMeasure μ]
    (D : CompDistinguisher.{u, r} Y Ω μ) (ν₀ ν₁ : Measure Y)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    |D.evalProb ν₀ - D.evalProb ν₁| ≤ probTvDist ν₀ ν₁ := by
  let S : Set (Y × Ω) := {p : Y × Ω | D.alg.out p.1 p.2 = true}
  have hS : MeasurableSet S := D.measurable_out (measurableSet_singleton true)
  have h1 : |D.evalProb ν₀ - D.evalProb ν₁| ≤ probTvDist (ν₀.prod μ) (ν₁.prod μ) := by
    rw [CompDistinguisher.evalProb_apply, CompDistinguisher.evalProb_apply]
    exact abs_measureReal_sub_le_probTvDist (ν₀.prod μ) (ν₁.prod μ) hS
  have hprod_eq : ∀ ν : Measure Y, [IsProbabilityMeasure ν] →
      ν.prod μ = ν.bind (Kernel.id ×ₖ Kernel.const Y μ) := fun ν _ ↦ by
    rw [← Measure.compProd_const, Measure.compProd_eq_comp_prod]
  refine h1.trans ?_
  rw [hprod_eq ν₀, hprod_eq ν₁, probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left
    (MeasureTheory.tvDist_bind_le (Kernel.id ×ₖ Kernel.const Y μ) ν₀ ν₁) (by positivity)

end DistinguisherAPI

/-- A computational observer-quotient security game family
`G_κ = (X_κ, Σ_κ, K⁰_κ, K¹_κ, Π_κ, 𝒜_κ, 𝒪_κ, T_κ)` indexed by security parameter `κ : ℕ`,
with PPT transition algorithms (given oracle access `Oracle κ`), PPT observer transducers,
polynomially bounded horizon `T κ ≤ p.eval κ`, and nonuniform advice space `Advice κ`. -/
structure CompOQSG where
  /-- Encoded internal state space at security parameter `κ`. -/
  X : ℕ → Type u
  /-- Measurable space on `X κ`. -/
  [instMeasX : ∀ κ, MeasurableSpace (X κ)]
  /-- Input encoding length on `X κ`. -/
  stateSize : ∀ κ, X κ → ℕ
  /-- Transcript alphabet at security parameter `κ`. -/
  Sigma : ℕ → Type v
  /-- Measurable space on `Sigma κ`. -/
  [instMeasSigma : ∀ κ, MeasurableSpace (Sigma κ)]
  /-- Random-tape space at security parameter `κ`. -/
  Tape : ℕ → Type r
  /-- Measurable space on `Tape κ`. -/
  [instMeasTape : ∀ κ, MeasurableSpace (Tape κ)]
  /-- Probability law on random tapes at security parameter `κ`. -/
  tapeLaw : ∀ κ, Measure (Tape κ)
  /-- `tapeLaw κ` is a probability measure. -/
  [instProbTape : ∀ κ, IsProbabilityMeasure (tapeLaw κ)]
  /-- Oracle family `𝒪_κ` accessible to transition algorithms and adversaries. -/
  Oracle : ℕ → Type u
  /-- Nonuniform advice string space at security parameter `κ`. -/
  Advice : ℕ → Type u
  /-- Measurable space on `Advice κ`. -/
  [instMeasAdvice : ∀ κ, MeasurableSpace (Advice κ)]
  /-- World-0 PPT transition algorithm `(oracle, state) ↦ next state`. -/
  transAlg₀ : ∀ κ, Oracle κ → ProbAlg (X κ) (Tape κ) (X κ)
  /-- World-1 PPT transition algorithm `(oracle, state) ↦ next state`. -/
  transAlg₁ : ∀ κ, Oracle κ → ProbAlg (X κ) (Tape κ) (X κ)
  /-- Measurability of world-0 transition algorithm. -/
  measurable_trans₀ : ∀ κ o, Measurable (fun p : X κ × Tape κ ↦ (transAlg₀ κ o).out p.1 p.2)
  /-- Measurability of world-1 transition algorithm. -/
  measurable_trans₁ : ∀ κ o, Measurable (fun p : X κ × Tape κ ↦ (transAlg₁ κ o).out p.1 p.2)
  /-- Strict polynomial-time bound for world-0 transitions at each `(κ, o)`. -/
  ppt_trans₀ : ∀ κ o, RunsInStrictPolyTime (stateSize κ) (transAlg₀ κ o)
  /-- Strict polynomial-time bound for world-1 transitions at each `(κ, o)`. -/
  ppt_trans₁ : ∀ κ o, RunsInStrictPolyTime (stateSize κ) (transAlg₁ κ o)
  /-- Admissible family `Π_κ` of PPT observer transducers outputting in `Sigma κ`. -/
  Pi : ∀ κ, Set (CompTransducer.{u, v, r} (X κ) (Tape κ) (tapeLaw κ))
  /-- Every transducer in `Pi κ` runs in strict polynomial time in `stateSize κ`. -/
  ppt_Pi : ∀ κ, ∀ π ∈ Pi κ, RunsInStrictPolyTime (stateSize κ) π.alg
  /-- Horizon `T_κ` at security parameter `κ`. -/
  T : ℕ → ℕ
  /-- Polynomial horizon bound `T_κ ≤ p(κ)`. -/
  poly_T : ∃ p : Polynomial ℕ, ∀ κ, T κ ≤ p.eval κ
  /-- Admissible adversary/distinguisher class `𝒜_κ` acting on `(advice, transcript)`. -/
  AdvClass : ∀ κ, Set (CompDistinguisher (Advice κ × (Fin (T κ + 1) → Sigma κ))
    (Tape κ) (tapeLaw κ))

scoped[Papers.arxiv_2607_03610] attribute [instance]
  CompOQSG.instMeasX CompOQSG.instMeasSigma CompOQSG.instMeasTape
  CompOQSG.instProbTape CompOQSG.instMeasAdvice

/-- World-`b` (`false` = 0, `true` = 1) transition Markov kernel of a `CompOQSG` at security
parameter `κ` and oracle `o`. -/
noncomputable def CompOQSG.transKernel (G : CompOQSG.{u, v, r}) (κ : ℕ) (o : G.Oracle κ)
    (b : Bool) : Kernel (G.X κ) (G.X κ) :=
  match b with
  | false => probAlgKernel (G.tapeLaw κ) (G.transAlg₀ κ o) (G.measurable_trans₀ κ o)
  | true => probAlgKernel (G.tapeLaw κ) (G.transAlg₁ κ o) (G.measurable_trans₁ κ o)

/-- Pointwise evaluation of `CompOQSG.transKernel` in world 0 (`b = false`). -/
@[simp, grind =]
theorem CompOQSG.transKernel_false_apply (G : CompOQSG.{u, v, r}) (κ : ℕ) (o : G.Oracle κ)
    (x : G.X κ) :
    G.transKernel κ o false x = (G.tapeLaw κ).map (fun ω ↦ (G.transAlg₀ κ o).out x ω) := by rfl

/-- Pointwise evaluation of `CompOQSG.transKernel` in world 1 (`b = true`). -/
@[simp, grind =]
theorem CompOQSG.transKernel_true_apply (G : CompOQSG.{u, v, r}) (κ : ℕ) (o : G.Oracle κ)
    (x : G.X κ) :
    G.transKernel κ o true x = (G.tapeLaw κ).map (fun ω ↦ (G.transAlg₁ κ o).out x ω) := by rfl

/-- The transition kernel of a `CompOQSG` is a Markov kernel. -/
instance CompOQSG.isMarkovKernel_transKernel (G : CompOQSG.{u, v, r}) (κ : ℕ) (o : G.Oracle κ)
    (b : Bool) : IsMarkovKernel (G.transKernel κ o b) := by
  cases b
  · exact isMarkovKernel_probAlgKernel (G.tapeLaw κ) (G.transAlg₀ κ o) (G.measurable_trans₀ κ o)
  · exact isMarkovKernel_probAlgKernel (G.tapeLaw κ) (G.transAlg₁ κ o) (G.measurable_trans₁ κ o)

section CompAdvAPI

variable {Advice : Type u} [MeasurableSpace Advice] {View : Type v} [MeasurableSpace View]
variable {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Concrete distinguishing advantage
`Adv_G^{A, S}(κ, T) = |Pr[A(1^κ, advice, View⁰) = 1] - Pr[A(1^κ, advice, View¹) = 1]|`. -/
noncomputable def compOQSGAdv (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ : Measure View) : ℝ :=
  |A.evalProb ((Measure.dirac advice).prod view₀) -
    A.evalProb ((Measure.dirac advice).prod view₁)|

/-- Definitional unfolding of `compOQSGAdv`. -/
theorem compOQSGAdv_def (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ : Measure View) :
    compOQSGAdv A advice view₀ view₁ =
      |A.evalProb ((Measure.dirac advice).prod view₀) -
        A.evalProb ((Measure.dirac advice).prod view₁)| := by rfl

/-- `compOQSGAdv` is nonnegative. -/
theorem compOQSGAdv_nonneg (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ : Measure View) : 0 ≤ compOQSGAdv A advice view₀ view₁ := abs_nonneg _

/-- `compOQSGAdv` vanishes when the two view distributions are identical. -/
@[simp, grind =]
theorem compOQSGAdv_self (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view : Measure View) : compOQSGAdv A advice view view = 0 := by simp [compOQSGAdv_def]

/-- Symmetry of `compOQSGAdv`. -/
theorem compOQSGAdv_comm (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ : Measure View) :
    compOQSGAdv A advice view₀ view₁ = compOQSGAdv A advice view₁ view₀ := by
  rw [compOQSGAdv_def, compOQSGAdv_def, abs_sub_comm]

/-- Triangle inequality for `compOQSGAdv`. -/
theorem compOQSGAdv_triangle (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ view₂ : Measure View) :
    compOQSGAdv A advice view₀ view₂ ≤
      compOQSGAdv A advice view₀ view₁ + compOQSGAdv A advice view₁ view₂ := by
  rw [compOQSGAdv_def, compOQSGAdv_def, compOQSGAdv_def]; exact abs_sub_le _ _ _

/-- `compOQSGAdv` is at most `1` for probability view distributions and tape measure `μ`. -/
theorem compOQSGAdv_le_one [IsProbabilityMeasure μ]
    (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ : Measure View) [IsProbabilityMeasure view₀] [IsProbabilityMeasure view₁] :
    compOQSGAdv A advice view₀ view₁ ≤ 1 := by
  rw [compOQSGAdv_def]
  have h0_nn := A.evalProb_nonneg ((Measure.dirac advice).prod view₀)
  have h1_nn := A.evalProb_nonneg ((Measure.dirac advice).prod view₁)
  have h0_le := A.evalProb_le_one ((Measure.dirac advice).prod view₀)
  have h1_le := A.evalProb_le_one ((Measure.dirac advice).prod view₁)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `compOQSGAdv` is bounded above by `probTvDist view₀ view₁`. -/
theorem compOQSGAdv_le_probTvDist [IsProbabilityMeasure μ]
    (A : CompDistinguisher (Advice × View) Ω μ) (advice : Advice)
    (view₀ view₁ : Measure View) [IsProbabilityMeasure view₀] [IsProbabilityMeasure view₁] :
    compOQSGAdv A advice view₀ view₁ ≤ probTvDist view₀ view₁ := by
  rw [compOQSGAdv_def]
  refine (A.abs_evalProb_sub_le_probTvDist _ _).trans ?_
  rw [Measure.dirac_prod, Measure.dirac_prod]
  exact probTvDist_map_le measurable_prodMk_left view₀ view₁

end CompAdvAPI

section CompObserverPseudometric

variable {X : Type u} [MeasurableSpace X] {Out : Type v} [MeasurableSpace Out]
variable {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Computational PPT observer pseudometric `d^{ppt}_{Pi, q, t}(x, x')`. -/
noncomputable def compObserverDist (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x x' : X) : ℝ :=
  sSup {r : ℝ | ∃ π ∈ Pi_t, ∃ D ∈ D_all, D.circuitSize ≤ q ∧
    r = min 1 |D.evalProb (π x) - D.evalProb (π x')|}

/-- Definitional unfolding of `compObserverDist`. -/
theorem compObserverDist_def (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x x' : X) :
    compObserverDist Pi_t D_all q x x' =
      sSup {r : ℝ | ∃ π ∈ Pi_t, ∃ D ∈ D_all, D.circuitSize ≤ q ∧
        r = min 1 |D.evalProb (π x) - D.evalProb (π x')|} := by rfl

/-- `compObserverDist` is nonnegative. -/
theorem compObserverDist_nonneg (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x x' : X) :
    0 ≤ compObserverDist Pi_t D_all q x x' := by
  rw [compObserverDist_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ le_min zero_le_one (abs_nonneg _)

/-- `compObserverDist` is bounded above by `1`. -/
theorem compObserverDist_le_one (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x x' : X) :
    compObserverDist Pi_t D_all q x x' ≤ 1 := by
  rw [compObserverDist_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ min_le_left 1 _) zero_le_one

/-- Reflexivity of `compObserverDist`. -/
@[simp, grind =]
theorem compObserverDist_self (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x : X) :
    compObserverDist Pi_t D_all q x x = 0 := by
  refine le_antisymm ?_ (compObserverDist_nonneg Pi_t D_all q x x)
  rw [compObserverDist_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, _, h⟩ ↦ by simp [h]) le_rfl

/-- Symmetry of `compObserverDist`. -/
theorem compObserverDist_comm (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x x' : X) :
    compObserverDist Pi_t D_all q x x' = compObserverDist Pi_t D_all q x' x := by
  simp only [compObserverDist_def, abs_sub_comm]

/-- Pointwise distinguisher bound by `compObserverDist` for Markov kernels. -/
theorem abs_evalProb_sub_le_compObserverDist [IsProbabilityMeasure μ]
    {Pi_t : Set (Kernel X Out)} {D_all : Set (CompDistinguisher Out Ω μ)}
    {q : ℕ} {π : Kernel X Out} (hπ : π ∈ Pi_t) [IsMarkovKernel π]
    {D : CompDistinguisher Out Ω μ} (hD : D ∈ D_all) (hq : D.circuitSize ≤ q) (x x' : X) :
    |D.evalProb (π x) - D.evalProb (π x')| ≤ compObserverDist Pi_t D_all q x x' := by
  have hle1 : |D.evalProb (π x) - D.evalProb (π x')| ≤ 1 := by
    have h0 := D.evalProb_nonneg (π x); have h1 := D.evalProb_nonneg (π x')
    have h0' := D.evalProb_le_one (π x); have h1' := D.evalProb_le_one (π x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [← min_eq_right hle1, compObserverDist_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ min_le_left 1 _⟩ ⟨π, hπ, D, hD, hq, rfl⟩

/-- Triangle inequality for `compObserverDist` over Markov channels. -/
theorem compObserverDist_triangle [IsProbabilityMeasure μ]
    {Pi_t : Set (Kernel X Out)} (hmk : ∀ π ∈ Pi_t, IsMarkovKernel π)
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (x y z : X) :
    compObserverDist Pi_t D_all q x z ≤
      compObserverDist Pi_t D_all q x y + compObserverDist Pi_t D_all q y z := by
  rw [compObserverDist_def]
  refine Real.sSup_le ?_ (add_nonneg (compObserverDist_nonneg _ _ _ _ _)
    (compObserverDist_nonneg _ _ _ _ _))
  rintro _ ⟨π, hπ, D, hD, hq, rfl⟩
  have _ : IsMarkovKernel π := hmk π hπ
  calc min 1 |D.evalProb (π x) - D.evalProb (π z)|
      ≤ |D.evalProb (π x) - D.evalProb (π z)| := min_le_right 1 _
    _ ≤ |D.evalProb (π x) - D.evalProb (π y)| + |D.evalProb (π y) - D.evalProb (π z)| :=
        abs_sub_le _ _ _
    _ ≤ compObserverDist Pi_t D_all q x y + compObserverDist Pi_t D_all q y z :=
        add_le_add (abs_evalProb_sub_le_compObserverDist hπ hD hq x y)
          (abs_evalProb_sub_le_compObserverDist hπ hD hq y z)

/-- Monotonicity of `compObserverDist` in `Pi_t`, `D_all`, and circuit size `q`. -/
theorem compObserverDist_mono {Pi₁ Pi₂ : Set (Kernel X Out)} (hPi : Pi₁ ⊆ Pi₂)
    {D₁ D₂ : Set (CompDistinguisher Out Ω μ)} (hD : D₁ ⊆ D₂) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (x x' : X) : compObserverDist Pi₁ D₁ q₁ x x' ≤ compObserverDist Pi₂ D₂ q₂ x x' := by
  rw [compObserverDist_def]
  refine Real.sSup_le ?_ (compObserverDist_nonneg Pi₂ D₂ q₂ x x')
  rintro _ ⟨π, hπ, D, hDm, hDq, rfl⟩
  rw [compObserverDist_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ min_le_left 1 _⟩
    ⟨π, hPi hπ, D, hD hDm, hDq.trans hq, rfl⟩

/-- Computational `ε`-observer equivalence `x ≡^{ppt}_{Pi, ε} x'` at circuit size `q`. -/
def CompEpsObsEquiv (Pi_t : Set (Kernel X Out)) (D_all : Set (CompDistinguisher Out Ω μ))
    (q : ℕ) (ε : ℝ) (x x' : X) : Prop :=
  compObserverDist Pi_t D_all q x x' ≤ ε

/-- Definitional unfolding of `CompEpsObsEquiv`. -/
theorem compEpsObsEquiv_def (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) (ε : ℝ) (x x' : X) :
    CompEpsObsEquiv Pi_t D_all q ε x x' = (compObserverDist Pi_t D_all q x x' ≤ ε) := by rfl

/-- Characterization of `CompEpsObsEquiv`. -/
@[simp, grind =]
theorem compEpsObsEquiv_iff {Pi_t : Set (Kernel X Out)}
    {D_all : Set (CompDistinguisher Out Ω μ)} {q : ℕ} {ε : ℝ} {x x' : X} :
    CompEpsObsEquiv Pi_t D_all q ε x x' ↔ compObserverDist Pi_t D_all q x x' ≤ ε := by rfl

/-- Reflexivity of `CompEpsObsEquiv` for `ε ≥ 0`. -/
theorem compEpsObsEquiv_refl (Pi_t : Set (Kernel X Out))
    (D_all : Set (CompDistinguisher Out Ω μ)) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    CompEpsObsEquiv Pi_t D_all q ε x x := by simpa [compEpsObsEquiv_iff] using hε

/-- Symmetry of `CompEpsObsEquiv`. -/
theorem compEpsObsEquiv_symm {Pi_t : Set (Kernel X Out)}
    {D_all : Set (CompDistinguisher Out Ω μ)} {q : ℕ} {ε : ℝ} {x x' : X}
    (h : CompEpsObsEquiv Pi_t D_all q ε x x') : CompEpsObsEquiv Pi_t D_all q ε x' x := by
  rwa [compEpsObsEquiv_iff, compObserverDist_comm]

/-- Approximate transitivity of `CompEpsObsEquiv` over Markov channels. -/
theorem compEpsObsEquiv_trans [IsProbabilityMeasure μ]
    {Pi_t : Set (Kernel X Out)} (hmk : ∀ π ∈ Pi_t, IsMarkovKernel π)
    {D_all : Set (CompDistinguisher Out Ω μ)} {q : ℕ} {ε₁ ε₂ : ℝ} {x y z : X}
    (hxy : CompEpsObsEquiv Pi_t D_all q ε₁ x y) (hyz : CompEpsObsEquiv Pi_t D_all q ε₂ y z) :
    CompEpsObsEquiv Pi_t D_all q (ε₁ + ε₂) x z :=
  (compObserverDist_triangle hmk D_all q x y z).trans (add_le_add hxy hyz)

end CompObserverPseudometric

/-- Boundary advantage functional predicate: every step `t` satisfies
`Adv t ≤ ρ t (𝔼[Z t]) + η t` with nondecreasing `ρ t`. -/
def HasBoundaryAdvantageBound {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    (Adv : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (ρ : ℕ → ℝ → ℝ) (η : ℕ → ℝ) : Prop :=
  (∀ t, Monotone (ρ t)) ∧ ∀ t, Adv t ≤ ρ t (∫ ω, Z t ω ∂prob) + η t

/-- Definitional unfolding of `HasBoundaryAdvantageBound`. -/
theorem hasBoundaryAdvantageBound_def {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    (Adv : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (ρ : ℕ → ℝ → ℝ) (η : ℕ → ℝ) :
    HasBoundaryAdvantageBound prob Adv Z ρ η =
      ((∀ t, Monotone (ρ t)) ∧ ∀ t, Adv t ≤ ρ t (∫ ω, Z t ω ∂prob) + η t) := by rfl

/-- Characterization of `HasBoundaryAdvantageBound`. -/
@[simp, grind =]
theorem hasBoundaryAdvantageBound_iff {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {Adv : ℕ → ℝ} {Z : ℕ → Ω → ℝ} {ρ : ℕ → ℝ → ℝ} {η : ℕ → ℝ} :
    HasBoundaryAdvantageBound prob Adv Z ρ η ↔
      (∀ t, Monotone (ρ t)) ∧ ∀ t, Adv t ≤ ρ t (∫ ω, Z t ω ∂prob) + η t := by rfl

/-- One-step scalar ISS recursion transfer for a boundary advantage functional: if `Z` satisfies
`𝔼[Z_{t+1} | ℱ_t] ≤ Z_t - a_t φ(Z_t) + χ_t` with convex `φ` on `[0, ∞)`, then
`Adv (t + 1) ≤ ρ (t + 1) (𝔼[Z_t] - a_t φ(𝔼[Z_t]) + χ_t) + η (t + 1)`. -/
theorem boundary_advantage_one_step_iss_transfer
    {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (ℱ : Filtration ℕ m0) (Adv : ℕ → ℝ) (Z : ℕ → Ω → ℝ)
    (ρ : ℕ → ℝ → ℝ) (η : ℕ → ℝ)
    (hbnd : HasBoundaryAdvantageBound prob Adv Z ρ η)
    (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω) (hZ_int : ∀ k, Integrable (Z k) prob)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ)
    (hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r)
    (a_seq χ_seq : ℕ → ℝ) (ha_pos : ∀ k, 0 < a_seq k)
    (hdiss : ∀ k, prob[Z (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ Z k ω - a_seq k * φ (Z k ω) + χ_seq k)
    (t : ℕ) :
    Adv (t + 1) ≤
      ρ (t + 1) ((∫ ω, Z t ω ∂prob) - a_seq t * φ (∫ ω, Z t ω ∂prob) + χ_seq t) + η (t + 1) := by
  have hφ_int : Integrable (fun ω ↦ φ (Z t ω)) prob := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ φ (Z t ω)) prob :=
      hφ_cont.measurable.aestronglyMeasurable.comp_aemeasurable (hZ_int t).aemeasurable
    have hdom : Integrable (fun ω ↦
        (a_seq t)⁻¹ * (Z t ω - (prob[Z (t + 1) | ℱ t]) ω + χ_seq t)) prob :=
      (((hZ_int t).sub integrable_condExp).add (integrable_const _)).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [hdiss t] with ω hω
    have h0 : 0 ≤ φ (Z t ω) := hφ_nonneg _ (hZ_nonneg t ω)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have ha2 : a_seq t * φ (Z t ω) ≤ Z t ω - (prob[Z (t + 1) | ℱ t]) ω + χ_seq t := by linarith
    calc φ (Z t ω)
        = (a_seq t)⁻¹ * (a_seq t * φ (Z t ω)) := by rw [inv_mul_cancel_left₀ (ha_pos t).ne']
      _ ≤ (a_seq t)⁻¹ * (Z t ω - (prob[Z (t + 1) | ℱ t]) ω + χ_seq t) :=
            mul_le_mul_of_nonneg_left ha2 (inv_nonneg.2 (ha_pos t).le)
  have hjensen : φ (∫ ω, Z t ω ∂prob) ≤ ∫ ω, φ (Z t ω) ∂prob :=
    hφ_conv.map_integral_le hφ_cont.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall (hZ_nonneg t)) (hZ_int t) hφ_int
  have hint_rhs : Integrable (fun ω ↦ Z t ω - a_seq t * φ (Z t ω) + χ_seq t) prob :=
    ((hZ_int t).sub (hφ_int.const_mul (a_seq t))).add (integrable_const (χ_seq t))
  have hstep_int : ∫ ω, Z (t + 1) ω ∂prob ≤
      ∫ ω, (Z t ω - a_seq t * φ (Z t ω) + χ_seq t) ∂prob := by
    calc ∫ ω, Z (t + 1) ω ∂prob
        = ∫ ω, (prob[Z (t + 1) | ℱ t]) ω ∂prob := (integral_condExp (ℱ.le t)).symm
      _ ≤ ∫ ω, (Z t ω - a_seq t * φ (Z t ω) + χ_seq t) ∂prob :=
          integral_mono_ae integrable_condExp hint_rhs (hdiss t)
  have hlin : ∫ ω, (Z t ω - a_seq t * φ (Z t ω) + χ_seq t) ∂prob =
      (∫ ω, Z t ω ∂prob) - a_seq t * (∫ ω, φ (Z t ω) ∂prob) + χ_seq t := by
    rw [integral_add (f := fun ω ↦ Z t ω - a_seq t * φ (Z t ω)) (g := fun _ ↦ χ_seq t)
        ((hZ_int t).sub (hφ_int.const_mul (a_seq t))) (integrable_const (χ_seq t)),
      integral_sub (f := Z t) (g := fun ω ↦ a_seq t * φ (Z t ω)) (hZ_int t)
        (hφ_int.const_mul (a_seq t)),
      integral_const_mul, integral_const]; simp
  rw [hlin] at hstep_int
  have ha_jensen : a_seq t * φ (∫ ω, Z t ω ∂prob) ≤ a_seq t * ∫ ω, φ (Z t ω) ∂prob :=
    mul_le_mul_of_nonneg_left hjensen (ha_pos t).le
  have hrec : ∫ ω, Z (t + 1) ω ∂prob ≤
      (∫ ω, Z t ω ∂prob) - a_seq t * φ (∫ ω, Z t ω ∂prob) + χ_seq t := by linarith
  have hρ_le := hbnd.1 (t + 1) hrec
  linarith [hbnd.2 (t + 1)]

/-- Finite-horizon linear-PL ISS transfer for a boundary advantage functional via
`iss_leakage_floor_finite_horizon_repaired`. -/
theorem boundary_advantage_linear_pl_transfer
    {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (ℱ : Filtration ℕ m0) (Adv : ℕ → ℝ) (Z : ℕ → Ω → ℝ)
    (ρ : ℕ → ℝ → ℝ) (η : ℕ → ℝ)
    (hbnd : HasBoundaryAdvantageBound prob Adv Z ρ η)
    (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω) (hZ_int : ∀ k, Integrable (Z k) prob)
    (φ : ℝ → ℝ) (a_seq χ_seq : ℕ → ℝ) (a μ χ_bar : ℝ)
    (ha_pos : 0 < a) (hμ_pos : 0 < μ) (ha_le : ∀ k, a ≤ a_seq k)
    (hpl : ∀ r ≥ 0, μ * r ≤ φ r) (hχ_le : ∀ k, χ_seq k ≤ χ_bar)
    (hno_overshoot : a * μ ≤ 1)
    (hdiss : ∀ k, prob[Z (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ Z k ω - a_seq k * φ (Z k ω) + χ_seq k)
    (T : ℕ) :
    Adv T ≤ ρ T ((1 - a * μ) ^ T * (∫ ω, Z 0 ω ∂prob) + χ_bar / (a * μ)) + η T := by
  have hZ := iss_leakage_floor_finite_horizon_repaired prob ℱ Z hZ_nonneg hZ_int φ
    a_seq χ_seq a μ χ_bar ha_pos hμ_pos ha_le hpl hχ_le hno_overshoot hdiss T
  have hρ_le := hbnd.1 T hZ
  linarith [hbnd.2 T]

/-- Asymptotic ISS residual distinguishing floor transfer: under a continuous nondecreasing
envelope `ρ_bar` bounding `ρ_t`, the scalar ISS floor `r_star` transfers to
`limsup Adv_t ≤ ρ_bar r_star + limsup η_t`. -/
theorem boundary_advantage_limsup_transfer
    {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (ℱ : Filtration ℕ m0) (Adv : ℕ → ℝ) (Z : ℕ → Ω → ℝ)
    (ρ : ℕ → ℝ → ℝ) (η : ℕ → ℝ)
    (hbnd : HasBoundaryAdvantageBound prob Adv Z ρ η)
    (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω) (hZ_int : ∀ k, Integrable (Z k) prob)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_conv : ConvexOn ℝ (Set.Ici 0) φ) (hφ_zero : φ 0 = 0)
    (a_seq χ_seq : ℕ → ℝ) (a χ_bar r_star : ℝ)
    (ha_pos : 0 < a) (ha_le : ∀ k, a ≤ a_seq k) (hχ_le : ∀ k, χ_seq k ≤ χ_bar)
    (hr_nonneg : 0 ≤ r_star) (hr_eq : φ r_star = χ_bar / a)
    (hdiss : ∀ k, prob[Z (k + 1) | ℱ k] ≤ᵐ[prob] fun ω ↦ Z k ω - a_seq k * φ (Z k ω) + χ_seq k)
    (hno_overshoot : ∀ x y, 0 ≤ x → x ≤ y → x - a * φ x ≤ y - a * φ y)
    (ρ_bar : ℝ → ℝ) (hρ_cont : Continuous ρ_bar) (hρ_mono : Monotone ρ_bar)
    (hρ_dom : ∀ t x, 0 ≤ x → ρ t x ≤ ρ_bar x)
    (hAdv_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop Adv)
    (hη_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop η)
    (hη_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop η) :
    Filter.limsup Adv Filter.atTop ≤ ρ_bar r_star + Filter.limsup η Filter.atTop := by
  have hlimZ : Filter.limsup (fun k ↦ ∫ ω, Z k ω ∂prob) Filter.atTop ≤ r_star :=
    iss_leakage_floor_repaired prob ℱ Z hZ_nonneg hZ_int φ hφ_cont hφ_mono hφ_conv hφ_zero
      a_seq χ_seq a χ_bar r_star ha_pos ha_le hχ_le hr_nonneg hr_eq hdiss hno_overshoot
  have hm_nn : ∀ k, 0 ≤ ∫ ω, Z k ω ∂prob := fun k ↦ integral_nonneg (hZ_nonneg k)
  have hm_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ∫ ω, Z k ω ∂prob) := by
    refine ⟨max (∫ ω, Z 0 ω ∂prob) r_star, eventually_map.2 ?_⟩
    have hχ_eq : χ_bar = a * φ r_star := by rw [hr_eq, mul_div_cancel₀ _ ha_pos.ne']
    have hφ_nn : ∀ r ≥ 0, 0 ≤ φ r := fun r hr ↦ hφ_zero ▸ hφ_mono.monotoneOn le_rfl hr hr
    have hm_rec : ∀ k, ∫ ω, Z (k + 1) ω ∂prob ≤
        (∫ ω, Z k ω ∂prob) - a * φ (∫ ω, Z k ω ∂prob) + χ_bar := fun k ↦ by
      have h1 := boundary_advantage_one_step_iss_transfer prob ℱ
        (fun j ↦ ∫ ω, Z j ω ∂prob) Z (fun _ ↦ id) (fun _ ↦ 0)
        ⟨fun _ ↦ monotone_id, fun j ↦ by simp⟩ hZ_nonneg hZ_int φ hφ_cont hφ_conv hφ_nn
        a_seq χ_seq (fun j ↦ lt_of_lt_of_le ha_pos (ha_le j)) hdiss k
      have h2 := mul_le_mul_of_nonneg_right (ha_le k) (hφ_nn _ (hm_nn k))
      simp only [id_eq, add_zero] at h1; linarith [hχ_le k]
    refine Filter.Eventually.of_forall fun k ↦ ?_
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      by_cases hk : ∫ ω, Z k ω ∂prob ≤ r_star
      · have h1 := hno_overshoot (∫ ω, Z k ω ∂prob) r_star (hm_nn k) hk
        exact (show ∫ ω, Z (k + 1) ω ∂prob ≤ r_star by linarith [hm_rec k, hχ_eq]).trans
          (le_max_right _ _)
      · push Not at hk
        have hmul := mul_lt_mul_of_pos_left (hφ_mono hr_nonneg (hm_nn k) hk) ha_pos
        exact (show ∫ ω, Z (k + 1) ω ∂prob ≤ ∫ ω, Z k ω ∂prob by linarith [hm_rec k, hχ_eq]).trans
          ih
  have hle_ev : ∀ t, Adv t ≤ ρ_bar (∫ ω, Z t ω ∂prob) + η t := fun t ↦ by
    have hdom := hρ_dom t (∫ ω, Z t ω ∂prob) (hm_nn t); linarith [hbnd.2 t]
  have hρ_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ ρ_bar (∫ ω, Z k ω ∂prob)) := by
    obtain ⟨M, hM⟩ := hm_bdd_above
    refine ⟨ρ_bar M, eventually_map.2 ?_⟩
    filter_upwards [eventually_map.1 hM] with k hk; exact hρ_mono hk
  have hρ_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ ρ_bar (∫ ω, Z k ω ∂prob)) :=
    ⟨ρ_bar 0, eventually_map.2 (Filter.Eventually.of_forall fun k ↦ hρ_mono (hm_nn k))⟩
  have hsum_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ ρ_bar (∫ ω, Z k ω ∂prob) + η k) := by
    obtain ⟨B₁, hB₁⟩ := hρ_bdd_above; obtain ⟨B₂, hB₂⟩ := hη_bdd_above
    refine ⟨B₁ + B₂, eventually_map.2 ?_⟩
    filter_upwards [eventually_map.1 hB₁, eventually_map.1 hB₂] with k hk₁ hk₂
    exact add_le_add hk₁ hk₂
  have h1 := Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_ev)
    hAdv_bdd.isCoboundedUnder_le hsum_bdd_above
  have h2 : Filter.limsup (fun k ↦ ρ_bar (∫ ω, Z k ω ∂prob) + η k) Filter.atTop ≤
      Filter.limsup (fun k ↦ ρ_bar (∫ ω, Z k ω ∂prob)) Filter.atTop +
        Filter.limsup η Filter.atTop :=
    limsup_add_le hρ_bdd_below hρ_bdd_above hη_bdd_below.isCoboundedUnder_le hη_bdd_above
  have h3 : Filter.limsup (fun k ↦ ρ_bar (∫ ω, Z k ω ∂prob)) Filter.atTop ≤ ρ_bar r_star := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hρ_cont.continuousAt ε hε
    have hev : ∀ᶠ k in atTop, ∫ ω, Z k ω ∂prob < r_star + δ / 2 :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimZ (by linarith)) hm_bdd_above
    refine Filter.limsup_le_of_le hρ_bdd_below.isCoboundedUnder_le ?_
    filter_upwards [hev] with k hk
    have hle1 : ρ_bar (∫ ω, Z k ω ∂prob) ≤ ρ_bar (r_star + δ / 2) := hρ_mono hk.le
    have hdist : dist (r_star + δ / 2) r_star < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
    have hdist' := hδ hdist; rw [Real.dist_eq] at hdist'; linarith [(abs_lt.1 hdist').2]
  linarith

end ComputationalOQSG

/-! ### Averaging for Indexed Hybrids -/

section IndexedHybrids

/-- Pure real-valued telescoping averaging lemma: if `|f 0 - f N| > Δ` for `0 < N`, then some
index `j < N` satisfies `|f j - f (j + 1)| > Δ / N`. -/
theorem exists_adjacent_abs_sub_gt_div {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) {Δ : ℝ}
    (hΔ : Δ < |f 0 - f N|) : ∃ j < N, Δ / (N : ℝ) < |f j - f (j + 1)| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have htele : ∀ n : ℕ, f 0 - f n = ∑ j ∈ Finset.range n, (f j - f (j + 1)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hsum : Δ < ∑ j ∈ Finset.range N, |f j - f (j + 1)| :=
    hΔ.trans_le (by rw [htele N]; exact Finset.abs_sum_le_sum_abs _ _)
  by_contra hno; push Not at hno
  have hle : ∑ j ∈ Finset.range N, |f j - f (j + 1)| ≤ ∑ _j ∈ Finset.range N, (Δ / (N : ℝ)) :=
    Finset.sum_le_sum fun j hj ↦ hno j (Finset.mem_range.1 hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne'] at hle
  linarith

/-- Averaging for indexed hybrids (unconditional): if `|Pr[D(H 0) = 1] - Pr[D(H N) = 1]| > Δ`
with `0 < N`, then some adjacent pair satisfies
`|Pr[D(H j) = 1] - Pr[D(H (j + 1)) = 1]| > Δ / N`. -/
theorem averaging_indexed_hybrids {Y : Type u} [MeasurableSpace Y]
    {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (H : ℕ → Measure Y) (D : CompDistinguisher Y Ω μ) {Δ : ℝ}
    (hΔ : Δ < |D.evalProb (H 0) - D.evalProb (H N)|) :
    ∃ j < N, Δ / (N : ℝ) < |D.evalProb (H j) - D.evalProb (H (j + 1))| :=
  exists_adjacent_abs_sub_gt_div hN (fun k ↦ D.evalProb (H k)) hΔ

/-- Averaging for indexed hybrids on `PMF`-valued experiments and `D : Y → PMF Bool`. -/
theorem averaging_indexed_hybrids_pmf {Y : Type u} {N : ℕ} (hN : 0 < N)
    (H : ℕ → PMF Y) (D : Y → PMF Bool) {Δ : ℝ}
    (hΔ : Δ < |((H 0).bind D true).toReal - ((H N).bind D true).toReal|) :
    ∃ j < N, Δ / (N : ℝ) < |((H j).bind D true).toReal - ((H (j + 1)).bind D true).toReal| :=
  exists_adjacent_abs_sub_gt_div hN (fun k ↦ ((H k).bind D true).toReal) hΔ

/-- Conditional averaging for indexed hybrids sharing an identical prefix distribution `ν_pref`:
if each hybrid `H k = ν_pref ⊗ₘ K k` samples prefix `p` identically and continues via `K k p`,
and `|Pr[D(H 0) = 1] - Pr[D(H N) = 1]| > Δ` with `0 < N`, then some adjacent pair `j < N`
satisfies the unconditional, expected prefix-conditioned, and pointwise-prefix `> Δ / N` gaps. -/
theorem averaging_indexed_hybrids_cond {P : Type u} [MeasurableSpace P]
    {S : Type v} [MeasurableSpace S]
    {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ν_pref : Measure P) [IsProbabilityMeasure ν_pref]
    (K : ℕ → Kernel P S) [∀ k, IsMarkovKernel (K k)]
    (D : CompDistinguisher (P × S) Ω μ) {Δ : ℝ}
    (hΔ : Δ < |D.evalProb (ν_pref ⊗ₘ K 0) - D.evalProb (ν_pref ⊗ₘ K N)|) :
    (∃ j < N, Δ / (N : ℝ) <
        |D.evalProb (ν_pref ⊗ₘ K j) - D.evalProb (ν_pref ⊗ₘ K (j + 1))|) ∧
    (∃ j < N, Δ / (N : ℝ) <
        ∫ p, |D.evalProb ((Measure.dirac p).prod (K j p)) -
          D.evalProb ((Measure.dirac p).prod (K (j + 1) p))| ∂ν_pref) ∧
    (∃ j < N, ∃ p : P, Δ / (N : ℝ) <
        |D.evalProb ((Measure.dirac p).prod (K j p)) -
          D.evalProb ((Measure.dirac p).prod (K (j + 1) p))|) := by
  have heval_dirac : ∀ (k : ℕ) (p : P),
      D.evalProb ((Measure.dirac p).prod (K k p)) = ∫ s, D.acceptProb (p, s) ∂(K k p) := by
    intro k p
    have _ : IsProbabilityMeasure ((Measure.dirac p).prod (K k p)) := inferInstance
    rw [D.evalProb_eq_integral ((Measure.dirac p).prod (K k p)), Measure.dirac_prod,
      integral_map measurable_prodMk_left.aemeasurable
        D.measurable_acceptProb.aestronglyMeasurable]
  have hcomp_eq : ∀ k : ℕ, D.evalProb (ν_pref ⊗ₘ K k) =
      ∫ p, D.evalProb ((Measure.dirac p).prod (K k p)) ∂ν_pref := by
    intro k
    have _ : IsProbabilityMeasure (ν_pref ⊗ₘ K k) := inferInstance
    rw [D.evalProb_eq_integral (ν_pref ⊗ₘ K k)]
    have hint_D : Integrable D.acceptProb (ν_pref ⊗ₘ K k) :=
      Integrable.of_bound D.measurable_acceptProb.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (D.acceptProb_nonneg q)]
          exact D.acceptProb_le_one q)
    rw [Measure.integral_compProd hint_D]
    congr 1; funext p; exact (heval_dirac k p).symm
  have hmeas_g : ∀ k : ℕ,
      Measurable (fun p : P ↦ D.evalProb ((Measure.dirac p).prod (K k p))) := fun k ↦ by
    have heq : (fun p : P ↦ D.evalProb ((Measure.dirac p).prod (K k p))) =
        fun p : P ↦ (∫⁻ s, ENNReal.ofReal (D.acceptProb (p, s)) ∂(K k p)).toReal := by
      funext p
      rw [heval_dirac k p,
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun s ↦ D.acceptProb_nonneg (p, s))
          (D.measurable_acceptProb.comp measurable_prodMk_left).aestronglyMeasurable]
    rw [heq]
    exact ENNReal.measurable_toReal.comp
      ((ENNReal.measurable_ofReal.comp D.measurable_acceptProb).lintegral_kernel_prod_right')
  have hint_g : ∀ k : ℕ, Integrable (fun p : P ↦ D.evalProb ((Measure.dirac p).prod (K k p)))
      ν_pref := fun k ↦
    Integrable.of_bound (hmeas_g k).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (D.evalProb_nonneg _)]; exact D.evalProb_le_one _)
  obtain ⟨j, hj, hgap⟩ := averaging_indexed_hybrids hN (fun k ↦ ν_pref ⊗ₘ K k) D hΔ
  have hgap_int : Δ / (N : ℝ) <
      ∫ p, |D.evalProb ((Measure.dirac p).prod (K j p)) -
        D.evalProb ((Measure.dirac p).prod (K (j + 1) p))| ∂ν_pref := by
    rw [hcomp_eq j, hcomp_eq (j + 1), ← integral_sub (hint_g j) (hint_g (j + 1))] at hgap
    exact hgap.trans_le abs_integral_le_integral_abs
  have hex_p : ∃ p : P, Δ / (N : ℝ) <
      |D.evalProb ((Measure.dirac p).prod (K j p)) -
        D.evalProb ((Measure.dirac p).prod (K (j + 1) p))| := by
    by_contra hno; push Not at hno
    have hle : ∫ p, |D.evalProb ((Measure.dirac p).prod (K j p)) -
          D.evalProb ((Measure.dirac p).prod (K (j + 1) p))| ∂ν_pref ≤
        ∫ _ : P, (Δ / (N : ℝ)) ∂ν_pref :=
      integral_mono ((hint_g j).sub (hint_g (j + 1))).abs (integrable_const _) hno
    rw [integral_const, probReal_univ, one_smul] at hle; linarith
  obtain ⟨p, hp⟩ := hex_p
  exact ⟨⟨j, hj, hgap⟩, ⟨j, hj, hgap_int⟩, ⟨j, hj, p, hp⟩⟩

end IndexedHybrids

/-! ### Computational Observer Classes, Resource Monotonicity, and IND-CPA Embedding -/

section ComputationalObserverClasses

section ResourceBoundedMetric

variable {X : Type u} [MeasurableSpace X] {Ω : Type r} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Resource-bounded observer pseudometric `d_{Pi, t}(x, x')` over observer class `Pi` and
resource-bounded distinguisher class `𝒜`. Values are clipped by `min 1` so the supremum stays
bounded in `[0, 1]`, matching exact advantages on probability measures. -/
noncomputable def resourceBoundedObserverDist (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x x' : X) : ℝ :=
  sSup {r : ℝ | ∃ π ∈ Pi, ∃ A ∈ 𝒜 π,
    r = min 1 |A.evalProb (π.kernel x) - A.evalProb (π.kernel x')|}

/-- Definitional unfolding of `resourceBoundedObserverDist`. -/
theorem resourceBoundedObserverDist_def (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x x' : X) :
    resourceBoundedObserverDist Pi 𝒜 x x' =
      sSup {r : ℝ | ∃ π ∈ Pi, ∃ A ∈ 𝒜 π,
        r = min 1 |A.evalProb (π.kernel x) - A.evalProb (π.kernel x')|} := by rfl

/-- `resourceBoundedObserverDist` is nonnegative. -/
theorem resourceBoundedObserverDist_nonneg (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x x' : X) :
    0 ≤ resourceBoundedObserverDist Pi 𝒜 x x' := by
  rw [resourceBoundedObserverDist_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ le_min zero_le_one (abs_nonneg _)

/-- `resourceBoundedObserverDist` is bounded above by `1`. -/
theorem resourceBoundedObserverDist_le_one (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x x' : X) :
    resourceBoundedObserverDist Pi 𝒜 x x' ≤ 1 := by
  rw [resourceBoundedObserverDist_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ min_le_left 1 _) zero_le_one

/-- Reflexivity of `resourceBoundedObserverDist`. -/
@[simp, grind =]
theorem resourceBoundedObserverDist_self (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x : X) :
    resourceBoundedObserverDist Pi 𝒜 x x = 0 := by
  refine le_antisymm ?_ (resourceBoundedObserverDist_nonneg Pi 𝒜 x x)
  rw [resourceBoundedObserverDist_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, _, h⟩ ↦ by simp [h]) le_rfl

/-- Symmetry of `resourceBoundedObserverDist`. -/
theorem resourceBoundedObserverDist_comm (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x x' : X) :
    resourceBoundedObserverDist Pi 𝒜 x x' = resourceBoundedObserverDist Pi 𝒜 x' x := by
  simp only [resourceBoundedObserverDist_def, abs_sub_comm]

/-- Pointwise distinguisher bound by `resourceBoundedObserverDist` on Markov observers. -/
theorem abs_evalProb_sub_le_resourceBoundedObserverDist [IsProbabilityMeasure μ]
    {Pi : Set (ObserverChannel.{u, v} X)}
    {𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)}
    {π : ObserverChannel.{u, v} X} (hπ : π ∈ Pi) [IsMarkovKernel π.kernel]
    {A : CompDistinguisher π.Out Ω μ} (hA : A ∈ 𝒜 π) (x x' : X) :
    |A.evalProb (π.kernel x) - A.evalProb (π.kernel x')| ≤
      resourceBoundedObserverDist Pi 𝒜 x x' := by
  have hle1 : |A.evalProb (π.kernel x) - A.evalProb (π.kernel x')| ≤ 1 := by
    have h0 := A.evalProb_nonneg (π.kernel x); have h1 := A.evalProb_nonneg (π.kernel x')
    have h0' := A.evalProb_le_one (π.kernel x); have h1' := A.evalProb_le_one (π.kernel x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [← min_eq_right hle1, resourceBoundedObserverDist_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ min_le_left 1 _⟩ ⟨π, hπ, A, hA, rfl⟩

/-- Triangle inequality for `resourceBoundedObserverDist` over Markov observer classes. -/
theorem resourceBoundedObserverDist_triangle [IsProbabilityMeasure μ]
    {Pi : Set (ObserverChannel.{u, v} X)} (hPi : IsMarkovObserverClass Pi)
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x y z : X) :
    resourceBoundedObserverDist Pi 𝒜 x z ≤
      resourceBoundedObserverDist Pi 𝒜 x y + resourceBoundedObserverDist Pi 𝒜 y z := by
  rw [resourceBoundedObserverDist_def]
  refine Real.sSup_le ?_ (add_nonneg (resourceBoundedObserverDist_nonneg _ _ _ _)
    (resourceBoundedObserverDist_nonneg _ _ _ _))
  rintro _ ⟨π, hπ, A, hA, rfl⟩
  have _ : IsMarkovKernel π.kernel := (isMarkovObserverClass_iff.mp hPi) π hπ
  calc min 1 |A.evalProb (π.kernel x) - A.evalProb (π.kernel z)|
      ≤ |A.evalProb (π.kernel x) - A.evalProb (π.kernel z)| := min_le_right 1 _
    _ ≤ |A.evalProb (π.kernel x) - A.evalProb (π.kernel y)| +
          |A.evalProb (π.kernel y) - A.evalProb (π.kernel z)| := abs_sub_le _ _ _
    _ ≤ resourceBoundedObserverDist Pi 𝒜 x y + resourceBoundedObserverDist Pi 𝒜 y z :=
        add_le_add (abs_evalProb_sub_le_resourceBoundedObserverDist hπ hA x y)
          (abs_evalProb_sub_le_resourceBoundedObserverDist hπ hA y z)

/-- The resource-bounded pseudometric is bounded above by the statistical `observerDist`. -/
theorem resourceBoundedObserverDist_le_observerDist [IsProbabilityMeasure μ]
    {Pi : Set (ObserverChannel.{u, v} X)} (hPi : IsMarkovObserverClass Pi)
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)) (x x' : X) :
    resourceBoundedObserverDist Pi 𝒜 x x' ≤ observerDist Pi x x' := by
  rw [resourceBoundedObserverDist_def]
  refine Real.sSup_le ?_ (observerDist_nonneg Pi x x')
  rintro _ ⟨π, hπ, A, _, rfl⟩
  have _ : IsMarkovKernel π.kernel := (isMarkovObserverClass_iff.mp hPi) π hπ
  calc min 1 |A.evalProb (π.kernel x) - A.evalProb (π.kernel x')|
      ≤ |A.evalProb (π.kernel x) - A.evalProb (π.kernel x')| := min_le_right 1 _
    _ ≤ probTvDist (π.kernel x) (π.kernel x') := A.abs_evalProb_sub_le_probTvDist _ _
    _ ≤ observerDist Pi x x' := probTvDist_le_observerDist hPi hπ x x'

/-- Resource-bounded approximate observer equivalence `x ≡_{Pi, t, ε} x'`. -/
def ResourceObsEquiv (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ))
    (ε : ℝ) (x x' : X) : Prop :=
  resourceBoundedObserverDist Pi 𝒜 x x' ≤ ε

/-- Definitional unfolding of `ResourceObsEquiv`. -/
theorem resourceObsEquiv_def (Pi : Set (ObserverChannel.{u, v} X))
    (𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ))
    (ε : ℝ) (x x' : X) :
    ResourceObsEquiv Pi 𝒜 ε x x' = (resourceBoundedObserverDist Pi 𝒜 x x' ≤ ε) := by rfl

/-- Characterization of `ResourceObsEquiv`. -/
@[simp, grind =]
theorem resourceObsEquiv_iff {Pi : Set (ObserverChannel.{u, v} X)}
    {𝒜 : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)}
    {ε : ℝ} {x x' : X} :
    ResourceObsEquiv Pi 𝒜 ε x x' ↔ resourceBoundedObserverDist Pi 𝒜 x x' ≤ ε := by rfl

/-- Resource monotonicity: if `𝒜_t ⊆ 𝒜_{t'}` (channelwise) and `Pi ⊆ Pi'`, then
`d_{Pi, t}(x, x') ≤ d_{Pi', t'}(x, x')` for all states `x, x'`. -/
theorem resource_monotonicity {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hPi : Pi ⊆ Pi')
    {𝒜 𝒜' : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)}
    (h𝒜 : ∀ π ∈ Pi, 𝒜 π ⊆ 𝒜' π) (x x' : X) :
    resourceBoundedObserverDist Pi 𝒜 x x' ≤ resourceBoundedObserverDist Pi' 𝒜' x x' := by
  rw [resourceBoundedObserverDist_def]
  refine Real.sSup_le ?_ (resourceBoundedObserverDist_nonneg Pi' 𝒜' x x')
  rintro _ ⟨π, hπ, A, hA, rfl⟩
  rw [resourceBoundedObserverDist_def]
  exact le_csSup ⟨1, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ min_le_left 1 _⟩
    ⟨π, hPi hπ, A, h𝒜 π hπ hA, rfl⟩

/-- Antitonicity of `ResourceObsEquiv` under enlarging observers and distinguishers. -/
theorem resourceObsEquiv_anti {Pi Pi' : Set (ObserverChannel.{u, v} X)} (hPi : Pi ⊆ Pi')
    {𝒜 𝒜' : ∀ π : ObserverChannel.{u, v} X, Set (CompDistinguisher π.Out Ω μ)}
    (h𝒜 : ∀ π ∈ Pi, 𝒜 π ⊆ 𝒜' π) {ε : ℝ} {x x' : X}
    (h : ResourceObsEquiv Pi' 𝒜' ε x x') : ResourceObsEquiv Pi 𝒜 ε x x' :=
  (resource_monotonicity hPi h𝒜 x x').trans h

end ResourceBoundedMetric

/-- Standard cryptographic negligibility: for every polynomial exponent `c : ℕ`, eventually
`|ν κ| ≤ (κ : ℝ)⁻¹ ^ c` (for `κ ≥ κ₀` with `0 < κ`). -/
def IsNegligible (ν : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ κ₀ : ℕ, ∀ κ : ℕ, κ₀ ≤ κ → 0 < κ → |ν κ| ≤ ((κ : ℝ)⁻¹) ^ c

/-- Definitional unfolding of `IsNegligible`. -/
theorem isNegligible_def (ν : ℕ → ℝ) :
    IsNegligible ν = (∀ c : ℕ, ∃ κ₀ : ℕ, ∀ κ : ℕ, κ₀ ≤ κ → 0 < κ → |ν κ| ≤ ((κ : ℝ)⁻¹) ^ c) := by
  rfl

/-- Characterization of `IsNegligible`. -/
@[simp, grind =]
theorem isNegligible_iff {ν : ℕ → ℝ} :
    IsNegligible ν ↔ ∀ c : ℕ, ∃ κ₀ : ℕ, ∀ κ : ℕ, κ₀ ≤ κ → 0 < κ → |ν κ| ≤ ((κ : ℝ)⁻¹) ^ c := by
  rfl

/-- The identically zero function is negligible. -/
theorem isNegligible_zero : IsNegligible (fun _ : ℕ ↦ (0 : ℝ)) := fun c ↦
  ⟨1, fun κ _ _ ↦ by simp⟩

/-- Any nonnegative function dominated by a negligible function is negligible. -/
theorem isNegligible_of_le {μ ν : ℕ → ℝ} (hμ : ∀ κ, 0 ≤ μ κ) (hle : ∀ κ, μ κ ≤ ν κ)
    (hν : IsNegligible ν) : IsNegligible μ := fun c ↦ by
  obtain ⟨κ₀, hκ₀⟩ := hν c
  exact ⟨κ₀, fun κ hκ hpos ↦ by
    rw [abs_of_nonneg (hμ κ)]
    exact (hle κ).trans ((le_abs_self (ν κ)).trans (hκ₀ κ hκ hpos))⟩

/-- The sum of two negligible functions is negligible. -/
theorem isNegligible_add {μ ν : ℕ → ℝ} (hμ : IsNegligible μ) (hν : IsNegligible ν) :
    IsNegligible (fun κ ↦ μ κ + ν κ) := fun c ↦ by
  obtain ⟨κ₁, hκ₁⟩ := hμ (c + 1); obtain ⟨κ₂, hκ₂⟩ := hν (c + 1)
  refine ⟨max 2 (max κ₁ κ₂), fun κ hκ hpos ↦ ?_⟩
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast le_trans (le_max_left 2 _) hκ
  have hk1 : κ₁ ≤ κ := le_trans (le_trans (le_max_left κ₁ κ₂) (le_max_right 2 _)) hκ
  have hk2 : κ₂ ≤ κ := le_trans (le_trans (le_max_right κ₁ κ₂) (le_max_right 2 _)) hκ
  have hκ_pos : (0 : ℝ) < κ := Nat.cast_pos.2 hpos
  have hinv_le : (2 : ℝ) * ((κ : ℝ)⁻¹) ^ (c + 1) ≤ ((κ : ℝ)⁻¹) ^ c := by
    rw [pow_succ]
    have hmul : (2 : ℝ) * (κ : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hκ_pos]; linarith
    have hpow_nn : 0 ≤ ((κ : ℝ)⁻¹) ^ c := pow_nonneg (inv_nonneg.2 hκ_pos.le) c
    calc (2 : ℝ) * (((κ : ℝ)⁻¹) ^ c * (κ : ℝ)⁻¹)
        = ((κ : ℝ)⁻¹) ^ c * ((2 : ℝ) * (κ : ℝ)⁻¹) := by ring
      _ ≤ ((κ : ℝ)⁻¹) ^ c * 1 := mul_le_mul_of_nonneg_left hmul hpow_nn
      _ = ((κ : ℝ)⁻¹) ^ c := mul_one _
  calc |μ κ + ν κ| ≤ |μ κ| + |ν κ| := abs_add_le _ _
    _ ≤ ((κ : ℝ)⁻¹) ^ (c + 1) + ((κ : ℝ)⁻¹) ^ (c + 1) :=
        add_le_add (hκ₁ κ hk1 hpos) (hκ₂ κ hk2 hpos)
    _ = 2 * ((κ : ℝ)⁻¹) ^ (c + 1) := by ring
    _ ≤ ((κ : ℝ)⁻¹) ^ c := hinv_le

/-- A positive constant function is not negligible. -/
theorem not_isNegligible_const_pos {a : ℝ} (ha : 0 < a) : ¬ IsNegligible (fun _ : ℕ ↦ a) := by
  intro hneg
  obtain ⟨κ₀, hκ₀⟩ := hneg 1; obtain ⟨m, hm⟩ := exists_nat_gt (1 / a)
  let κ : ℕ := max (max κ₀ 1) m
  have hκ0 : κ₀ ≤ κ := le_trans (le_max_left κ₀ 1) (le_max_left _ _)
  have hκpos : 0 < κ := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right κ₀ 1) (le_max_left _ _))
  have hmκ : (m : ℝ) ≤ (κ : ℝ) := by exact_mod_cast le_max_right (max κ₀ 1) m
  have hκ_gt : 1 / a < (κ : ℝ) := hm.trans_le hmκ
  have hbound := hκ₀ κ hκ0 hκpos; rw [pow_one, abs_of_pos ha] at hbound
  have hκ_pos : (0 : ℝ) < κ := Nat.cast_pos.2 hκpos
  have h1 : 1 < a * (κ : ℝ) := by rwa [div_lt_iff₀ ha, mul_comm] at hκ_gt
  have h2 : a * (κ : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hbound hκ_pos.le
    rwa [inv_mul_cancel₀ hκ_pos.ne'] at this
  linarith

/-- Negligible observer-quotient security for a family of experiment pairs `(Exp₀ κ, Exp₁ κ)`
indexed by security parameter `κ : ℕ` with resource-indexed distinguisher classes `𝒜 κ r`. -/
def IsNegligibleOQSGSecure {X : ℕ → Type u} [∀ κ, MeasurableSpace (X κ)]
    (Exp₀ Exp₁ : ∀ κ, OQSGExperiment.{u, v} (X κ))
    (hT : ∀ κ, (Exp₀ κ).T = (Exp₁ κ).T) (hPi : ∀ κ, (Exp₀ κ).Pi = (Exp₁ κ).Pi)
    (π : ∀ κ, (t : Fin ((Exp₀ κ).T + 1)) → (Exp₀ κ).Pi)
    (𝒜 : ∀ κ, ℕ → Set (Set ((t : Fin ((Exp₀ κ).T + 1)) → (π κ t).1.Out))) : Prop :=
  ∀ p : Polynomial ℕ, ∃ ν : ℕ → ℝ, IsNegligible ν ∧
    ∀ κ : ℕ, oqsgAdvantage (Exp₀ κ) (Exp₁ κ) (hT κ) (hPi κ) (π κ) (𝒜 κ (p.eval κ)) ≤ ν κ

/-- Definitional unfolding of `IsNegligibleOQSGSecure`. -/
theorem isNegligibleOQSGSecure_def {X : ℕ → Type u} [∀ κ, MeasurableSpace (X κ)]
    (Exp₀ Exp₁ : ∀ κ, OQSGExperiment.{u, v} (X κ))
    (hT : ∀ κ, (Exp₀ κ).T = (Exp₁ κ).T) (hPi : ∀ κ, (Exp₀ κ).Pi = (Exp₁ κ).Pi)
    (π : ∀ κ, (t : Fin ((Exp₀ κ).T + 1)) → (Exp₀ κ).Pi)
    (𝒜 : ∀ κ, ℕ → Set (Set ((t : Fin ((Exp₀ κ).T + 1)) → (π κ t).1.Out))) :
    IsNegligibleOQSGSecure Exp₀ Exp₁ hT hPi π 𝒜 =
      (∀ p : Polynomial ℕ, ∃ ν : ℕ → ℝ, IsNegligible ν ∧
        ∀ κ : ℕ, oqsgAdvantage (Exp₀ κ) (Exp₁ κ) (hT κ) (hPi κ) (π κ)
          (𝒜 κ (p.eval κ)) ≤ ν κ) := by rfl

/-- Characterization of `IsNegligibleOQSGSecure`. -/
@[simp, grind =]
theorem isNegligibleOQSGSecure_iff {X : ℕ → Type u} [∀ κ, MeasurableSpace (X κ)]
    {Exp₀ Exp₁ : ∀ κ, OQSGExperiment.{u, v} (X κ)}
    {hT : ∀ κ, (Exp₀ κ).T = (Exp₁ κ).T} {hPi : ∀ κ, (Exp₀ κ).Pi = (Exp₁ κ).Pi}
    {π : ∀ κ, (t : Fin ((Exp₀ κ).T + 1)) → (Exp₀ κ).Pi}
    {𝒜 : ∀ κ, ℕ → Set (Set ((t : Fin ((Exp₀ κ).T + 1)) → (π κ t).1.Out))} :
    IsNegligibleOQSGSecure Exp₀ Exp₁ hT hPi π 𝒜 ↔
      ∀ p : Polynomial ℕ, ∃ ν : ℕ → ℝ, IsNegligible ν ∧
        ∀ κ : ℕ, oqsgAdvantage (Exp₀ κ) (Exp₁ κ) (hT κ) (hPi κ) (π κ)
          (𝒜 κ (p.eval κ)) ≤ ν κ := by rfl

/-- A symmetric-key encryption scheme for left-or-right chosen-plaintext (IND-CPA) experiments. -/
structure IndCpaScheme where
  /-- Key space. -/
  Key : Type u
  /-- Measurable space on keys. -/
  [instMeasKey : MeasurableSpace Key]
  /-- Plaintext message space. -/
  Msg : Type u
  /-- Measurable space on plaintexts. -/
  [instMeasMsg : MeasurableSpace Msg]
  /-- Encryption randomness space. -/
  Rand : Type u
  /-- Measurable space on randomness. -/
  [instMeasRand : MeasurableSpace Rand]
  /-- Ciphertext space. -/
  Ct : Type v
  /-- Measurable space on ciphertexts. -/
  [instMeasCt : MeasurableSpace Ct]
  /-- Key generation distribution. -/
  keyGen : Measure Key
  /-- `keyGen` is a probability measure. -/
  [instProbKey : IsProbabilityMeasure keyGen]
  /-- Per-query encryption randomness distribution. -/
  randGen : Measure Rand
  /-- `randGen` is a probability measure. -/
  [instProbRand : IsProbabilityMeasure randGen]
  /-- Encryption function `(k, r, m) ↦ c`. -/
  enc : Key → Rand → Msg → Ct
  /-- Joint measurability of encryption. -/
  measurable_enc : Measurable (fun t : (Key × Rand) × Msg ↦ enc t.1.1 t.1.2 t.2)

scoped[Papers.arxiv_2607_03610] attribute [instance]
  IndCpaScheme.instMeasKey IndCpaScheme.instMeasMsg
  IndCpaScheme.instMeasRand IndCpaScheme.instMeasCt IndCpaScheme.instProbKey
  IndCpaScheme.instProbRand

/-- Left-or-right IND-CPA ciphertext law for challenge pair `(m₀, m₁)` in world `b`. -/
noncomputable def IndCpaScheme.lrCipherLaw (E : IndCpaScheme.{u, v})
    (m₀ m₁ : E.Msg) (b : Bool) : Measure E.Ct :=
  (E.keyGen.prod E.randGen).map (fun kr ↦ E.enc kr.1 kr.2 (if b then m₁ else m₀))

/-- Definitional unfolding of `IndCpaScheme.lrCipherLaw`. -/
theorem IndCpaScheme.lrCipherLaw_def (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (b : Bool) :
    E.lrCipherLaw m₀ m₁ b =
      (E.keyGen.prod E.randGen).map (fun kr ↦ E.enc kr.1 kr.2 (if b then m₁ else m₀)) := by rfl

/-- Standard IND-CPA distinguishing advantage over ciphertext-event class `𝒜_ct`. -/
noncomputable def IndCpaScheme.indCpaAdv (E : IndCpaScheme.{u, v})
    (m₀ m₁ : E.Msg) (𝒜_ct : Set (Set E.Ct)) : ℝ :=
  sSup ((fun A : 𝒜_ct ↦
    min 1 |(E.lrCipherLaw m₀ m₁ false).real A.1 - (E.lrCipherLaw m₀ m₁ true).real A.1|) ''
      Set.univ)

/-- Definitional unfolding of `IndCpaScheme.indCpaAdv`. -/
theorem IndCpaScheme.indCpaAdv_def (E : IndCpaScheme.{u, v})
    (m₀ m₁ : E.Msg) (𝒜_ct : Set (Set E.Ct)) :
    E.indCpaAdv m₀ m₁ 𝒜_ct =
      sSup ((fun A : 𝒜_ct ↦
        min 1 |(E.lrCipherLaw m₀ m₁ false).real A.1 - (E.lrCipherLaw m₀ m₁ true).real A.1|) ''
          Set.univ) := by rfl

/-- Standard negligible IND-CPA security for a family of encryption schemes. -/
def IsNegligibleIndCpaSecure (E : ℕ → IndCpaScheme.{u, v})
    (m₀ m₁ : ∀ κ, (E κ).Msg) (𝒜_ct : ∀ κ, ℕ → Set (Set (E κ).Ct)) : Prop :=
  ∀ p : Polynomial ℕ, ∃ ν : ℕ → ℝ, IsNegligible ν ∧
    ∀ κ : ℕ, (E κ).indCpaAdv (m₀ κ) (m₁ κ) (𝒜_ct κ (p.eval κ)) ≤ ν κ

/-- Definitional unfolding of `IsNegligibleIndCpaSecure`. -/
theorem isNegligibleIndCpaSecure_def (E : ℕ → IndCpaScheme.{u, v})
    (m₀ m₁ : ∀ κ, (E κ).Msg) (𝒜_ct : ∀ κ, ℕ → Set (Set (E κ).Ct)) :
    IsNegligibleIndCpaSecure E m₀ m₁ 𝒜_ct =
      (∀ p : Polynomial ℕ, ∃ ν : ℕ → ℝ, IsNegligible ν ∧
        ∀ κ : ℕ, (E κ).indCpaAdv (m₀ κ) (m₁ κ) (𝒜_ct κ (p.eval κ)) ≤ ν κ) := by rfl

/-- Characterization of `IsNegligibleIndCpaSecure`. -/
@[simp, grind =]
theorem isNegligibleIndCpaSecure_iff {E : ℕ → IndCpaScheme.{u, v}}
    {m₀ m₁ : ∀ κ, (E κ).Msg} {𝒜_ct : ∀ κ, ℕ → Set (Set (E κ).Ct)} :
    IsNegligibleIndCpaSecure E m₀ m₁ 𝒜_ct ↔
      ∀ p : Polynomial ℕ, ∃ ν : ℕ → ℝ, IsNegligible ν ∧
        ∀ κ : ℕ, (E κ).indCpaAdv (m₀ κ) (m₁ κ) (𝒜_ct κ (p.eval κ)) ≤ ν κ := by rfl

/-- Markov kernel of the ciphertext-only observer mapping `(b, m₀, m₁)` to
`E.lrCipherLaw m₀ m₁ b`. -/
noncomputable def indCtKernel (E : IndCpaScheme.{u, v}) :
    Kernel (Bool × E.Msg × E.Msg) E.Ct where
  toFun := fun s ↦ E.lrCipherLaw s.2.1 s.2.2 s.1
  measurable' := by
    have henc_s : Measurable (fun p : (Bool × E.Msg × E.Msg) × (E.Key × E.Rand) ↦
        E.enc p.2.1 p.2.2 (if p.1.1 then p.1.2.2 else p.1.2.1)) := by
      have hsel : Measurable (fun s : Bool × E.Msg × E.Msg ↦ if s.1 then s.2.2 else s.2.1) :=
        Measurable.ite (measurable_fst (measurableSet_singleton true))
          (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
      exact E.measurable_enc.comp (measurable_snd.prodMk (hsel.comp measurable_fst))
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have h1 : (fun s : Bool × E.Msg × E.Msg ↦ (E.lrCipherLaw s.2.1 s.2.2 s.1) B) =
        fun s ↦ ∫⁻ kr, Set.indicator
          ((fun p : (Bool × E.Msg × E.Msg) × (E.Key × E.Rand) ↦
            E.enc p.2.1 p.2.2 (if p.1.1 then p.1.2.2 else p.1.2.1)) ⁻¹' B)
          (1 : (Bool × E.Msg × E.Msg) × (E.Key × E.Rand) → ℝ≥0∞) (s, kr)
          ∂(E.keyGen.prod E.randGen) := by
      funext s; rw [IndCpaScheme.lrCipherLaw_def]
      have hs : Measurable (fun kr : E.Key × E.Rand ↦
          E.enc kr.1 kr.2 (if s.1 then s.2.2 else s.2.1)) :=
        henc_s.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hs hB, ← lintegral_indicator_one (hs hB)]
      exact lintegral_congr fun kr ↦ by
        by_cases h : E.enc kr.1 kr.2 (if s.1 then s.2.2 else s.2.1) ∈ B <;>
          simp [Set.indicator, h]
    rw [h1]
    exact (measurable_const.indicator (henc_s hB)).lintegral_prod_right'

/-- Pointwise evaluation of `indCtKernel`. -/
@[simp, grind =]
theorem indCtKernel_apply (E : IndCpaScheme.{u, v}) (s : Bool × E.Msg × E.Msg) :
    indCtKernel E s = E.lrCipherLaw s.2.1 s.2.2 s.1 := by rfl

/-- `indCtKernel E` is a Markov kernel. -/
instance isMarkovKernel_indCtKernel (E : IndCpaScheme.{u, v}) :
    IsMarkovKernel (indCtKernel E) where
  isProbabilityMeasure s := by
    rw [indCtKernel_apply, IndCpaScheme.lrCipherLaw_def]
    have hsel : Measurable (fun kr : E.Key × E.Rand ↦
        E.enc kr.1 kr.2 (if s.1 then s.2.2 else s.2.1)) :=
      E.measurable_enc.comp (measurable_id.prodMk measurable_const)
    exact (Measure.isProbabilityMeasure_map_iff hsel.aemeasurable).2 inferInstance

/-- Ciphertext-only observer channel emitting `Enc_K(m_b; r)`. -/
@[expose] noncomputable def indCtObserver (E : IndCpaScheme.{u, v}) :
    ObserverChannel.{u, v} (Bool × E.Msg × E.Msg) where
  Out := E.Ct
  kernel := indCtKernel E

/-- Pointwise evaluation of `indCtObserver`. -/
@[simp, grind =]
theorem indCtObserver_apply (E : IndCpaScheme.{u, v}) (s : Bool × E.Msg × E.Msg) :
    (indCtObserver E).kernel s = E.lrCipherLaw s.2.1 s.2.2 s.1 := by rfl

/-- `indCtObserver E` is a Markov kernel. -/
instance isMarkovKernel_indCtObserver (E : IndCpaScheme.{u, v}) :
    IsMarkovKernel (indCtObserver E).kernel := isMarkovKernel_indCtKernel E

/-- Singleton ciphertext-only observer class `Pi_{ct} = {indCtObserver E}`. -/
@[expose] noncomputable def indPiCt (E : IndCpaScheme.{u, v}) :
    Set (ObserverChannel.{u, v} (Bool × E.Msg × E.Msg)) :=
  {indCtObserver E}

/-- Definitional unfolding of `indPiCt`. -/
theorem indPiCt_def (E : IndCpaScheme.{u, v}) : indPiCt E = {indCtObserver E} := by rfl

/-- Left-or-right IND-CPA experiment packaged as a horizon-`0` `OQSGExperiment`. -/
@[expose] noncomputable def indLrExperiment (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (b : Bool) :
    OQSGExperiment.{u, v} (Bool × E.Msg × E.Msg) where
  x₀ := (b, m₀, m₁)
  K := Kernel.id
  Pi := indPiCt E
  T := 0

/-- Definitional unfolding of `indLrExperiment`. -/
theorem indLrExperiment_def (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (b : Bool) :
    indLrExperiment E m₀ m₁ b =
      { x₀ := (b, m₀, m₁), K := Kernel.id, Pi := indPiCt E, T := 0 } := by rfl

/-- Unique observer schedule on `indPiCt E` at horizon `0`. -/
@[expose] noncomputable def indCtSchedule (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (b : Bool) :
    Fin ((indLrExperiment E m₀ m₁ b).T + 1) → (indLrExperiment E m₀ m₁ b).Pi :=
  fun _ ↦ ⟨indCtObserver E, Set.mem_singleton _⟩

/-- Definitional unfolding of `indCtSchedule`. -/
theorem indCtSchedule_def (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (b : Bool) :
    indCtSchedule E m₀ m₁ b = fun _ ↦ ⟨indCtObserver E, Set.mem_singleton _⟩ := by rfl

/-- Evaluation of `indCtSchedule`. -/
@[simp, grind =]
theorem indCtSchedule_apply (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (b : Bool) (t : Fin 1) :
    (indCtSchedule E m₀ m₁ b t).1 = indCtObserver E := by rfl

/-- The horizon-0 `transcriptLaw` of `indLrExperiment` equals the pushforward of
`E.lrCipherLaw m₀ m₁ b` into length-1 transcripts. -/
theorem transcriptLaw_indLrExperiment_eq_map (E : IndCpaScheme.{u, v})
    (m₀ m₁ : E.Msg) (b : Bool) :
    transcriptLaw (indLrExperiment E m₀ m₁ b) (indCtSchedule E m₀ m₁ b) =
      (E.lrCipherLaw m₀ m₁ b).map (fun c ↦
        Fin.cases (motive := fun t : Fin 1 ↦ ((indCtSchedule E m₀ m₁ b t).1).Out) c
          (fun i : Fin 0 ↦ Fin.elim0 i)) := by
  rw [transcriptLaw_def, transcriptLawFrom_def]
  change (markovChainLawFrom (Measure.dirac (b, m₀, m₁)) Kernel.id 0).bind
      (obsTrajectoryKernel 0 (fun t : Fin 1 ↦ (indCtSchedule E m₀ m₁ b t).1)) = _
  rw [markovChainLawFrom_zero]
  have hmeas0 : Measurable (fun x : Bool × E.Msg × E.Msg ↦ fun _ : Fin 1 ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_dirac' hmeas0,
    Measure.dirac_bind (obsTrajectoryKernel 0 (fun t ↦ (indCtSchedule E m₀ m₁ b t).1)).measurable,
    obsTrajectoryKernel_zero]
  rfl

/-- Pullback of ciphertext-event adversary class `𝒜_ct` to length-1 transcript events. -/
def liftIndCpaAdvClass (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg) (𝒜_ct : Set (Set E.Ct)) :
    Set (Set ((t : Fin ((indLrExperiment E m₀ m₁ false).T + 1)) →
      (indCtSchedule E m₀ m₁ false t).1.Out)) :=
  (fun A : Set E.Ct ↦ {tr | tr 0 ∈ A}) '' 𝒜_ct

/-- Definitional unfolding of `liftIndCpaAdvClass`. -/
theorem liftIndCpaAdvClass_def (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg)
    (𝒜_ct : Set (Set E.Ct)) :
    liftIndCpaAdvClass E m₀ m₁ 𝒜_ct = (fun A : Set E.Ct ↦ {tr | tr 0 ∈ A}) '' 𝒜_ct := by rfl

/-- Exact equality between the OQSG advantage of left-or-right experiments under `Pi_{ct}` and
the standard IND-CPA distinguishing advantage on measurable ciphertext events. -/
theorem oqsgAdvantage_indLrExperiment_eq_indCpaAdv (E : IndCpaScheme.{u, v}) (m₀ m₁ : E.Msg)
    (𝒜_ct : Set (Set E.Ct)) (hmeas : ∀ A ∈ 𝒜_ct, MeasurableSet A) :
    oqsgAdvantage (indLrExperiment E m₀ m₁ false) (indLrExperiment E m₀ m₁ true)
        rfl rfl (indCtSchedule E m₀ m₁ false) (liftIndCpaAdvClass E m₀ m₁ 𝒜_ct) =
      E.indCpaAdv m₀ m₁ 𝒜_ct := by
  let embed : E.Ct → (t : Fin ((indLrExperiment E m₀ m₁ false).T + 1)) →
      ((indCtSchedule E m₀ m₁ false t).1).Out :=
    fun c ↦ Fin.cases (motive := fun t : Fin 1 ↦ ((indCtSchedule E m₀ m₁ false t).1).Out) c
      (fun i : Fin 0 ↦ Fin.elim0 i)
  have hembed : Measurable embed := by
    refine measurable_pi_iff.2 fun i ↦ ?_; rcases Fin.eq_zero i with rfl; exact measurable_id
  have hlaw0 : transcriptLaw (indLrExperiment E m₀ m₁ false) (indCtSchedule E m₀ m₁ false) =
      (E.lrCipherLaw m₀ m₁ false).map embed :=
    transcriptLaw_indLrExperiment_eq_map E m₀ m₁ false
  have hlaw1 : transcriptLawOn (rfl : (indLrExperiment E m₀ m₁ false).T =
        (indLrExperiment E m₀ m₁ true).T)
      (rfl : (indLrExperiment E m₀ m₁ false).Pi = (indLrExperiment E m₀ m₁ true).Pi)
      (indLrExperiment E m₀ m₁ true).x₀ (indLrExperiment E m₀ m₁ true).K
      (indCtSchedule E m₀ m₁ false) =
      (E.lrCipherLaw m₀ m₁ true).map embed := by
    have hEq : transcriptLawOn (rfl : (indLrExperiment E m₀ m₁ false).T =
          (indLrExperiment E m₀ m₁ true).T)
        (rfl : (indLrExperiment E m₀ m₁ false).Pi = (indLrExperiment E m₀ m₁ true).Pi)
        (indLrExperiment E m₀ m₁ true).x₀ (indLrExperiment E m₀ m₁ true).K
        (indCtSchedule E m₀ m₁ false) =
        transcriptLaw (indLrExperiment E m₀ m₁ true) (indCtSchedule E m₀ m₁ true) := by
      rw [transcriptLawOn_rfl, transcriptLaw_def]; rfl
    exact hEq.trans (transcriptLaw_indLrExperiment_eq_map E m₀ m₁ true)
  have hpre : ∀ A : Set E.Ct, MeasurableSet A →
      ((E.lrCipherLaw m₀ m₁ false).map embed).real {tr | tr 0 ∈ A} =
        (E.lrCipherLaw m₀ m₁ false).real A ∧
      ((E.lrCipherLaw m₀ m₁ true).map embed).real {tr | tr 0 ∈ A} =
        (E.lrCipherLaw m₀ m₁ true).real A := fun A hA ↦ by
    have hset : MeasurableSet ({tr : (t : Fin ((indLrExperiment E m₀ m₁ false).T + 1)) →
        ((indCtSchedule E m₀ m₁ false t).1).Out | tr 0 ∈ A}) :=
      (measurable_pi_apply (0 : Fin 1)) hA
    have hinv : embed ⁻¹' {tr | tr 0 ∈ A} = A := by ext c; rfl
    exact ⟨by rw [Measure.real_def, Measure.real_def, Measure.map_apply hembed hset, hinv],
      by rw [Measure.real_def, Measure.real_def, Measure.map_apply hembed hset, hinv]⟩
  have hreal_eq : ∀ A : Set E.Ct, MeasurableSet A →
      |(transcriptLaw (indLrExperiment E m₀ m₁ false) (indCtSchedule E m₀ m₁ false)).real
          {tr | tr 0 ∈ A} -
        (transcriptLawOn (rfl : (indLrExperiment E m₀ m₁ false).T =
            (indLrExperiment E m₀ m₁ true).T)
          (rfl : (indLrExperiment E m₀ m₁ false).Pi = (indLrExperiment E m₀ m₁ true).Pi)
          (indLrExperiment E m₀ m₁ true).x₀ (indLrExperiment E m₀ m₁ true).K
          (indCtSchedule E m₀ m₁ false)).real {tr | tr 0 ∈ A}| =
      |(E.lrCipherLaw m₀ m₁ false).real A - (E.lrCipherLaw m₀ m₁ true).real A| := fun A hA ↦ by
    obtain ⟨h0, h1⟩ := hpre A hA
    congr 1; congr 1
    · exact (congrArg (fun ν ↦ ν.real {tr | tr 0 ∈ A}) hlaw0).trans h0
    · exact (congrArg (fun ν ↦ ν.real {tr | tr 0 ∈ A}) hlaw1).trans h1
  rw [oqsgAdvantage_def (indLrExperiment E m₀ m₁ false) (indLrExperiment E m₀ m₁ true)
      rfl rfl (indCtSchedule E m₀ m₁ false) (liftIndCpaAdvClass E m₀ m₁ 𝒜_ct),
    IndCpaScheme.indCpaAdv_def]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨B, hB, rfl⟩; obtain ⟨A, hA, rfl⟩ := hB
    exact ⟨A, hA, (congrArg (min (1 : ℝ)) (hreal_eq A (hmeas A hA))).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨{tr | tr 0 ∈ A}, ⟨A, hA, rfl⟩, congrArg (min (1 : ℝ)) (hreal_eq A (hmeas A hA))⟩

/-- Standard indistinguishability as a special case of observer-quotient security: for any family
of encryption schemes `E κ` with ciphertext-only observer class `Pi_{ct}` and measurable
resource-indexed adversary classes `𝒜_ct κ r`, concrete distinguishing advantages coincide
identically and negligible OQSG security is equivalent to negligible IND-CPA security. -/
theorem ind_security_as_oqsg_special_case (E : ℕ → IndCpaScheme.{u, v})
    (m₀ m₁ : ∀ κ, (E κ).Msg)
    (𝒜_ct : ∀ κ, ℕ → Set (Set (E κ).Ct))
    (hmeas : ∀ κ r, ∀ A ∈ 𝒜_ct κ r, MeasurableSet A) :
    (∀ κ r,
      oqsgAdvantage (indLrExperiment (E κ) (m₀ κ) (m₁ κ) false)
          (indLrExperiment (E κ) (m₀ κ) (m₁ κ) true)
          rfl rfl (indCtSchedule (E κ) (m₀ κ) (m₁ κ) false)
          (liftIndCpaAdvClass (E κ) (m₀ κ) (m₁ κ) (𝒜_ct κ r)) =
        (E κ).indCpaAdv (m₀ κ) (m₁ κ) (𝒜_ct κ r)) ∧
    (IsNegligibleOQSGSecure
        (fun κ ↦ indLrExperiment (E κ) (m₀ κ) (m₁ κ) false)
        (fun κ ↦ indLrExperiment (E κ) (m₀ κ) (m₁ κ) true)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun κ ↦ indCtSchedule (E κ) (m₀ κ) (m₁ κ) false)
        (fun κ r ↦ liftIndCpaAdvClass (E κ) (m₀ κ) (m₁ κ) (𝒜_ct κ r)) ↔
      IsNegligibleIndCpaSecure E m₀ m₁ 𝒜_ct) := by
  have hadv : ∀ κ r,
      oqsgAdvantage (indLrExperiment (E κ) (m₀ κ) (m₁ κ) false)
          (indLrExperiment (E κ) (m₀ κ) (m₁ κ) true)
          rfl rfl (indCtSchedule (E κ) (m₀ κ) (m₁ κ) false)
          (liftIndCpaAdvClass (E κ) (m₀ κ) (m₁ κ) (𝒜_ct κ r)) =
        (E κ).indCpaAdv (m₀ κ) (m₁ κ) (𝒜_ct κ r) :=
    fun κ r ↦ oqsgAdvantage_indLrExperiment_eq_indCpaAdv (E κ) (m₀ κ) (m₁ κ)
      (𝒜_ct κ r) (hmeas κ r)
  refine ⟨hadv, ?_⟩
  constructor
  · intro h p; obtain ⟨ν, hν, hle⟩ := h p
    exact ⟨ν, hν, fun κ ↦ by rw [← hadv κ (p.eval κ)]; exact hle κ⟩
  · intro h p; obtain ⟨ν, hν, hle⟩ := h p
    exact ⟨ν, hν, fun κ ↦ by rw [hadv κ (p.eval κ)]; exact hle κ⟩

end ComputationalObserverClasses

end Papers.arxiv_2607_03610
