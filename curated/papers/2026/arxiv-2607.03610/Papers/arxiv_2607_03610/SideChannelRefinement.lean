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

public import Papers.arxiv_2607_03610.TraceAndComposability
public import PaperLib.Order.Partition.Coarsening
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import PaperLib.Statistics.Bayesian.TiltedChannel
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Observer-Quotient Security: Operational Side-Channel Observer Classes and Benchmark

Formalizes operational side-channel observer refinement and the Gaussian side-observer benchmark
for `main.tex` (`arXiv:2607.03610v1`) on top of
`Papers.arxiv_2607_03610.TraceAndComposability`:

- Side-channel observer families (`SideChannelObservers`: `pi_tr`, `pi_time`, `pi_cache`,
  `pi_power`, `pi_em`, `pi_prof`), refinement monotonicity, and finite partition refinement.
- Profiled boundary calibration (`ProfiledCalibration`, `etaProf`, `etaSimultaneous`) and the
  simultaneous sub-Gaussian union bound proved from `ProbabilityTheory.HasSubgaussianMGF`.
- Leakage regimes (`LeakageRegime`: `stationary`, `drifting`, `schedulerInduced`) and validation
  envelopes (`validationEnvelope`).
- Finite-state leakage refinement (`finite_state_leakage_refinement`, `splitPairs`,
  `refineTranscriptPartition`) over `Finpartition`, and `regression_criterion_revision`.
- Finite-state Gaussian power case study (`gaussianPowerObserver`, `bonferroniRadius`,
  `deltaLower`, `bProfLower`, `gaussianBProf`, `gaussianAdvN`), Gaussian KL / `n`-sample TV bridge
  (`probTvDist_pi_gaussianReal_eq_gaussianAdvN`), and synthetic `Fin 256` benchmark properties.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace Papers.arxiv_2607_03610

universe u

/-! ### Operational Side-Channel Observer Families -/

section SideChannelObservers

private lemma measurable_addFeatureMap {Tr C : Type*} [MeasurableSpace Tr] [MeasurableSpace C] :
    Measurable (fun q : (Tr × ℝ) × ℝ ↦ (q.1.1, (Sum.inl (q.1.2 + q.2) : ℝ ⊕ C))) :=
  (measurable_fst.comp measurable_fst).prodMk
    (measurable_inl.comp ((measurable_snd.comp measurable_fst).add measurable_snd))

private lemma measurable_cacheFeatureMap {Tr C : Type*} [MeasurableSpace Tr] [MeasurableSpace C]
    [Add C] [MeasurableAdd₂ C] :
    Measurable (fun q : (Tr × C) × C ↦ (q.1.1, (Sum.inr (q.1.2 + q.2) : ℝ ⊕ C))) :=
  (measurable_fst.comp measurable_fst).prodMk
    (measurable_inr.comp ((measurable_snd.comp measurable_fst).add measurable_snd))

/-- Additive-noise feature observer channel pushing `noise` along `z ↦ (T x, Sum.inl (g x + z))`.
-/
@[expose] noncomputable def additiveFeatureObserver {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T)
    (g : X → ℝ) (hg : Measurable g) (noise : Measure ℝ) : ObserverChannel X where
  Out := Tr × (ℝ ⊕ C)
  kernel := (Kernel.deterministic (fun x : X ↦ (T x, g x)) (hT.prodMk hg) ×ₖ
    Kernel.const X noise).map (fun q : (Tr × ℝ) × ℝ ↦ (q.1.1, Sum.inl (q.1.2 + q.2)))

/-- Definitional unfolding of `additiveFeatureObserver`. -/
theorem additiveFeatureObserver_def {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T)
    (g : X → ℝ) (hg : Measurable g) (noise : Measure ℝ) :
    additiveFeatureObserver (C := C) T hT g hg noise =
      ⟨Tr × (ℝ ⊕ C), (Kernel.deterministic (fun x : X ↦ (T x, g x)) (hT.prodMk hg) ×ₖ
        Kernel.const X noise).map (fun q : (Tr × ℝ) × ℝ ↦ (q.1.1, Sum.inl (q.1.2 + q.2)))⟩ := by
  rfl

/-- Pointwise evaluation of `additiveFeatureObserver`. -/
@[simp, grind =]
theorem additiveFeatureObserver_apply {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T)
    (g : X → ℝ) (hg : Measurable g) (noise : Measure ℝ) [IsProbabilityMeasure noise] (x : X) :
    (additiveFeatureObserver (C := C) T hT g hg noise).kernel x =
      noise.map (fun z : ℝ ↦ (T x, (Sum.inl (g x + z) : ℝ ⊕ C))) := by
  have hm := measurable_addFeatureMap (Tr := Tr) (C := C)
  change ((Kernel.deterministic (fun x : X ↦ (T x, g x)) (hT.prodMk hg) ×ₖ
      Kernel.const X noise).map (fun q : (Tr × ℝ) × ℝ ↦ (q.1.1, Sum.inl (q.1.2 + q.2)))) x = _
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl

/-- `additiveFeatureObserver` is a Markov observer when `noise` is a probability measure. -/
instance isMarkovObserver_additiveFeatureObserver {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T)
    (g : X → ℝ) (hg : Measurable g) (noise : Measure ℝ) [IsProbabilityMeasure noise] :
    IsMarkovObserver (additiveFeatureObserver (C := C) T hT g hg noise) :=
  ⟨Kernel.IsMarkovKernel.map _ measurable_addFeatureMap⟩

/-- Cache-set observer channel emitting `(T x, Sum.inr (set_j x + N_j))` in `Tr × (ℝ ⊕ C)`. -/
@[expose] noncomputable def cacheFeatureObserver {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] [Add C]
    (T : X → Tr) (hT : Measurable T) (setFeat : X → C) (hset : Measurable setFeat)
    (noise : Measure C) : ObserverChannel X where
  Out := Tr × (ℝ ⊕ C)
  kernel := (Kernel.deterministic (fun x : X ↦ (T x, setFeat x)) (hT.prodMk hset) ×ₖ
    Kernel.const X noise).map (fun q : (Tr × C) × C ↦ (q.1.1, Sum.inr (q.1.2 + q.2)))

/-- Definitional unfolding of `cacheFeatureObserver`. -/
theorem cacheFeatureObserver_def {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] [Add C]
    (T : X → Tr) (hT : Measurable T) (setFeat : X → C) (hset : Measurable setFeat)
    (noise : Measure C) :
    cacheFeatureObserver T hT setFeat hset noise =
      ⟨Tr × (ℝ ⊕ C), (Kernel.deterministic (fun x : X ↦ (T x, setFeat x)) (hT.prodMk hset) ×ₖ
        Kernel.const X noise).map (fun q : (Tr × C) × C ↦ (q.1.1, Sum.inr (q.1.2 + q.2)))⟩ := by
  rfl

/-- Pointwise evaluation of `cacheFeatureObserver`. -/
@[simp, grind =]
theorem cacheFeatureObserver_apply {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] [Add C] [MeasurableAdd₂ C]
    (T : X → Tr) (hT : Measurable T) (setFeat : X → C) (hset : Measurable setFeat)
    (noise : Measure C) [IsProbabilityMeasure noise] (x : X) :
    (cacheFeatureObserver T hT setFeat hset noise).kernel x =
      noise.map (fun z : C ↦ (T x, (Sum.inr (setFeat x + z) : ℝ ⊕ C))) := by
  have hm := measurable_cacheFeatureMap (Tr := Tr) (C := C)
  change ((Kernel.deterministic (fun x : X ↦ (T x, setFeat x)) (hT.prodMk hset) ×ₖ
      Kernel.const X noise).map (fun q : (Tr × C) × C ↦ (q.1.1, Sum.inr (q.1.2 + q.2)))) x = _
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]; rfl

/-- `cacheFeatureObserver` is a Markov observer when `noise` is a probability measure. -/
instance isMarkovObserver_cacheFeatureObserver {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] [Add C] [MeasurableAdd₂ C]
    (T : X → Tr) (hT : Measurable T) (setFeat : X → C) (hset : Measurable setFeat)
    (noise : Measure C) [IsProbabilityMeasure noise] :
    IsMarkovObserver (cacheFeatureObserver T hT setFeat hset noise) :=
  ⟨Kernel.IsMarkovKernel.map _ measurable_cacheFeatureMap⟩

/-- Public transcript observer channel `x ↦ (T x, Sum.inl 0)` on `Tr × (ℝ ⊕ C)`. -/
@[expose] noncomputable def transcriptObserver {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T) :
    ObserverChannel X :=
  detObserver (fun x : X ↦ (T x, (Sum.inl 0 : ℝ ⊕ C))) (hT.prodMk measurable_const)

/-- Definitional unfolding of `transcriptObserver`. -/
theorem transcriptObserver_def {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T) :
    transcriptObserver (C := C) T hT =
      detObserver (fun x : X ↦ (T x, (Sum.inl 0 : ℝ ⊕ C))) (hT.prodMk measurable_const) := by
  rfl

/-- Pointwise evaluation of `transcriptObserver`. -/
@[simp, grind =]
theorem transcriptObserver_apply {X Tr C : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] (T : X → Tr) (hT : Measurable T) (x : X) :
    (transcriptObserver (C := C) T hT).kernel x = Measure.dirac (T x, (Sum.inl 0 : ℝ ⊕ C)) :=
  detObserver_apply _ _ x

/-- Operational side-channel observer specification over state space `X`, bundling transcript `T`,
timing `τ_j`, cache-set `set_j`, power `⟨w_j, p(x)⟩`, EM `⟨u_j, e(x)⟩`, and profiled statistics
`ψ_θ(ℓ(x))` with their noise laws. -/
structure SideChannelObservers (X Tr C L : Type u) [MeasurableSpace X]
    [MeasurableSpace Tr] [MeasurableSpace C] [AddCommGroup C] [MeasurableAdd₂ C]
    (kp ke : ℕ) (Jt Jc Jp Je Theta : Type u) where
  /-- Public transcript map `T : X → Tr`. -/
  T : X → Tr
  /-- Measurability of `T`. -/
  measurable_T : Measurable T
  /-- Timing feature maps `τ_j : X → ℝ`. -/
  tau : Jt → X → ℝ
  /-- Measurability of `tau j`. -/
  measurable_tau : ∀ j, Measurable (tau j)
  /-- Additive timing noise laws `N_j` on `ℝ`. -/
  timeNoise : Jt → Measure ℝ
  /-- Cache-set feature maps `set_j : X → C`. -/
  cacheSet : Jc → X → C
  /-- Measurability of `cacheSet j`. -/
  measurable_cacheSet : ∀ j, Measurable (cacheSet j)
  /-- Cache-set noise laws `N_j` on `C`. -/
  cacheNoise : Jc → Measure C
  /-- Power feature vector map `p : X → EuclideanSpace ℝ (Fin kp)`. -/
  powerVec : X → EuclideanSpace ℝ (Fin kp)
  /-- Measurability of `powerVec`. -/
  measurable_powerVec : Measurable powerVec
  /-- Power projection weights `w_j`. -/
  powerWeight : Jp → EuclideanSpace ℝ (Fin kp)
  /-- Additive power noise laws `N_j` on `ℝ`. -/
  powerNoise : Jp → Measure ℝ
  /-- Electromagnetic feature vector map `e : X → EuclideanSpace ℝ (Fin ke)`. -/
  emVec : X → EuclideanSpace ℝ (Fin ke)
  /-- Measurability of `emVec`. -/
  measurable_emVec : Measurable emVec
  /-- Electromagnetic projection weights `u_j`. -/
  emWeight : Je → EuclideanSpace ℝ (Fin ke)
  /-- Additive electromagnetic noise laws `N_j` on `ℝ`. -/
  emNoise : Je → Measure ℝ
  /-- Raw leakage map `ℓ : X → L`. -/
  leakage : X → L
  /-- Profiled statistics `ψ_θ : L → ℝ`. -/
  psi : Theta → L → ℝ
  /-- Measurability of `x ↦ ψ_θ(ℓ(x))`. -/
  measurable_profiled : ∀ θ, Measurable (fun x ↦ psi θ (leakage x))
  /-- Additive profiled noise laws `N_θ` on `ℝ`. -/
  profNoise : Theta → Measure ℝ

section ObserverFamilies

variable {X Tr C L : Type u} [MeasurableSpace X] [MeasurableSpace Tr] [MeasurableSpace C]
  [AddCommGroup C] [MeasurableAdd₂ C] {kp ke : ℕ} {Jt Jc Jp Je Theta : Type u}
  (S : SideChannelObservers X Tr C L kp ke Jt Jc Jp Je Theta)

/-- Transcript observer channel `π_tr : x ↦ T(x)`. -/
@[expose] noncomputable def SideChannelObservers.pi_tr : ObserverChannel X :=
  transcriptObserver (C := C) S.T S.measurable_T
/-- Definitional unfolding of `SideChannelObservers.pi_tr`. -/
theorem SideChannelObservers.pi_tr_def :
    S.pi_tr = transcriptObserver (C := C) S.T S.measurable_T := by rfl
/-- Pointwise evaluation of `SideChannelObservers.pi_tr`. -/
@[simp, grind =] theorem SideChannelObservers.pi_tr_apply (x : X) :
    S.pi_tr.kernel x = Measure.dirac (S.T x, (Sum.inl 0 : ℝ ⊕ C)) :=
  transcriptObserver_apply (C := C) S.T S.measurable_T x
/-- Transcript observer family `Π_tr = {x ↦ T(x)}`. -/
noncomputable def SideChannelObservers.Pi_tr : Set (ObserverChannel X) := {S.pi_tr}
/-- Definitional unfolding of `SideChannelObservers.Pi_tr`. -/
theorem SideChannelObservers.Pi_tr_def : S.Pi_tr = {S.pi_tr} := by rfl

/-- Timing observer channel `π_time(j) : x ↦ (T(x), τ_j(x) + N_j)`. -/
@[expose] noncomputable def SideChannelObservers.pi_time (j : Jt) : ObserverChannel X :=
  additiveFeatureObserver (C := C) S.T S.measurable_T (S.tau j) (S.measurable_tau j)
    (S.timeNoise j)
/-- Definitional unfolding of `SideChannelObservers.pi_time`. -/
theorem SideChannelObservers.pi_time_def (j : Jt) :
    S.pi_time j = additiveFeatureObserver (C := C) S.T S.measurable_T (S.tau j)
      (S.measurable_tau j) (S.timeNoise j) := by rfl
/-- Pointwise evaluation of `SideChannelObservers.pi_time`. -/
@[simp, grind =] theorem SideChannelObservers.pi_time_apply (j : Jt)
    [IsProbabilityMeasure (S.timeNoise j)] (x : X) :
    (S.pi_time j).kernel x =
      (S.timeNoise j).map (fun z ↦ (S.T x, (Sum.inl (S.tau j x + z) : ℝ ⊕ C))) :=
  additiveFeatureObserver_apply (C := C) S.T S.measurable_T _ (S.measurable_tau j) _ x
/-- Timing observer family `Π_time = {π_time(j) : j ∈ Jt}`. -/
noncomputable def SideChannelObservers.Pi_time : Set (ObserverChannel X) := Set.range S.pi_time
/-- Definitional unfolding of `SideChannelObservers.Pi_time`. -/
theorem SideChannelObservers.Pi_time_def : S.Pi_time = Set.range S.pi_time := by rfl

/-- Cache observer channel `π_cache(j) : x ↦ (T(x), set_j(x) ⊕ N_j)`. -/
@[expose] noncomputable def SideChannelObservers.pi_cache (j : Jc) : ObserverChannel X :=
  cacheFeatureObserver S.T S.measurable_T (S.cacheSet j) (S.measurable_cacheSet j)
    (S.cacheNoise j)
/-- Definitional unfolding of `SideChannelObservers.pi_cache`. -/
theorem SideChannelObservers.pi_cache_def (j : Jc) :
    S.pi_cache j = cacheFeatureObserver S.T S.measurable_T (S.cacheSet j)
      (S.measurable_cacheSet j) (S.cacheNoise j) := by rfl
/-- Pointwise evaluation of `SideChannelObservers.pi_cache`. -/
@[simp, grind =] theorem SideChannelObservers.pi_cache_apply (j : Jc)
    [IsProbabilityMeasure (S.cacheNoise j)] (x : X) :
    (S.pi_cache j).kernel x =
      (S.cacheNoise j).map (fun z ↦ (S.T x, (Sum.inr (S.cacheSet j x + z) : ℝ ⊕ C))) :=
  cacheFeatureObserver_apply S.T S.measurable_T _ (S.measurable_cacheSet j) _ x
/-- Cache observer family `Π_cache = {π_cache(j) : j ∈ Jc}`. -/
noncomputable def SideChannelObservers.Pi_cache : Set (ObserverChannel X) := Set.range S.pi_cache
/-- Definitional unfolding of `SideChannelObservers.Pi_cache`. -/
theorem SideChannelObservers.Pi_cache_def : S.Pi_cache = Set.range S.pi_cache := by rfl

/-- Measurability of inner product with a constant vector in `EuclideanSpace ℝ (Fin k)`. -/
theorem measurable_inner_euclidean {k : ℕ} (w : EuclideanSpace ℝ (Fin k))
    {p : X → EuclideanSpace ℝ (Fin k)} (hp : Measurable p) :
    Measurable (fun x : X ↦ ⟪w, p x⟫) :=
  (continuous_const.inner continuous_id).measurable.comp hp

/-- Power observer channel `π_power(j) : x ↦ (T(x), ⟨w_j, p(x)⟩ + N_j)`. -/
@[expose] noncomputable def SideChannelObservers.pi_power (j : Jp) : ObserverChannel X :=
  additiveFeatureObserver (C := C) S.T S.measurable_T (fun x ↦ ⟪S.powerWeight j, S.powerVec x⟫)
    (measurable_inner_euclidean (S.powerWeight j) S.measurable_powerVec) (S.powerNoise j)
/-- Definitional unfolding of `SideChannelObservers.pi_power`. -/
theorem SideChannelObservers.pi_power_def (j : Jp) :
    S.pi_power j = additiveFeatureObserver (C := C) S.T S.measurable_T
      (fun x ↦ ⟪S.powerWeight j, S.powerVec x⟫)
      (measurable_inner_euclidean (S.powerWeight j) S.measurable_powerVec) (S.powerNoise j) := by
  rfl
/-- Pointwise evaluation of `SideChannelObservers.pi_power`. -/
@[simp, grind =] theorem SideChannelObservers.pi_power_apply (j : Jp)
    [IsProbabilityMeasure (S.powerNoise j)] (x : X) :
    (S.pi_power j).kernel x = (S.powerNoise j).map
      (fun z ↦ (S.T x, (Sum.inl (⟪S.powerWeight j, S.powerVec x⟫ + z) : ℝ ⊕ C))) :=
  additiveFeatureObserver_apply (C := C) S.T S.measurable_T _
    (measurable_inner_euclidean (S.powerWeight j) S.measurable_powerVec) _ x
/-- Power observer family `Π_power = {π_power(j) : j ∈ Jp}`. -/
noncomputable def SideChannelObservers.Pi_power : Set (ObserverChannel X) := Set.range S.pi_power
/-- Definitional unfolding of `SideChannelObservers.Pi_power`. -/
theorem SideChannelObservers.Pi_power_def : S.Pi_power = Set.range S.pi_power := by rfl

/-- Electromagnetic observer channel `π_em(j) : x ↦ (T(x), ⟨u_j, e(x)⟩ + N_j)`. -/
@[expose] noncomputable def SideChannelObservers.pi_em (j : Je) : ObserverChannel X :=
  additiveFeatureObserver (C := C) S.T S.measurable_T (fun x ↦ ⟪S.emWeight j, S.emVec x⟫)
    (measurable_inner_euclidean (S.emWeight j) S.measurable_emVec) (S.emNoise j)
/-- Definitional unfolding of `SideChannelObservers.pi_em`. -/
theorem SideChannelObservers.pi_em_def (j : Je) :
    S.pi_em j = additiveFeatureObserver (C := C) S.T S.measurable_T
      (fun x ↦ ⟪S.emWeight j, S.emVec x⟫)
      (measurable_inner_euclidean (S.emWeight j) S.measurable_emVec) (S.emNoise j) := by rfl
/-- Pointwise evaluation of `SideChannelObservers.pi_em`. -/
@[simp, grind =] theorem SideChannelObservers.pi_em_apply (j : Je)
    [IsProbabilityMeasure (S.emNoise j)] (x : X) :
    (S.pi_em j).kernel x =
      (S.emNoise j).map (fun z ↦ (S.T x, (Sum.inl (⟪S.emWeight j, S.emVec x⟫ + z) : ℝ ⊕ C))) :=
  additiveFeatureObserver_apply (C := C) S.T S.measurable_T _
    (measurable_inner_euclidean (S.emWeight j) S.measurable_emVec) _ x
/-- Electromagnetic observer family `Π_em = {π_em(j) : j ∈ Je}`. -/
noncomputable def SideChannelObservers.Pi_em : Set (ObserverChannel X) := Set.range S.pi_em
/-- Definitional unfolding of `SideChannelObservers.Pi_em`. -/
theorem SideChannelObservers.Pi_em_def : S.Pi_em = Set.range S.pi_em := by rfl

/-- Profiled side-channel observer `π_prof(θ) : x ↦ (T(x), ψ_θ(ℓ(x)) + N_θ)`. -/
@[expose] noncomputable def SideChannelObservers.pi_prof (θ : Theta) : ObserverChannel X :=
  additiveFeatureObserver (C := C) S.T S.measurable_T (fun x ↦ S.psi θ (S.leakage x))
    (S.measurable_profiled θ) (S.profNoise θ)
/-- Definitional unfolding of `SideChannelObservers.pi_prof`. -/
theorem SideChannelObservers.pi_prof_def (θ : Theta) :
    S.pi_prof θ = additiveFeatureObserver (C := C) S.T S.measurable_T
      (fun x ↦ S.psi θ (S.leakage x)) (S.measurable_profiled θ) (S.profNoise θ) := by rfl
/-- Pointwise evaluation of `SideChannelObservers.pi_prof`. -/
@[simp, grind =] theorem SideChannelObservers.pi_prof_apply (θ : Theta)
    [IsProbabilityMeasure (S.profNoise θ)] (x : X) :
    (S.pi_prof θ).kernel x = (S.profNoise θ).map
      (fun z ↦ (S.T x, (Sum.inl (S.psi θ (S.leakage x) + z) : ℝ ⊕ C))) :=
  additiveFeatureObserver_apply (C := C) S.T S.measurable_T _ (S.measurable_profiled θ) _ x
/-- Profiled observer family `Π_prof = {π_prof(θ) : θ ∈ Θ}`. -/
noncomputable def SideChannelObservers.Pi_prof : Set (ObserverChannel X) := Set.range S.pi_prof
/-- Definitional unfolding of `SideChannelObservers.Pi_prof`. -/
theorem SideChannelObservers.Pi_prof_def : S.Pi_prof = Set.range S.pi_prof := by rfl

/-- Combined side-channel family `Π_side = Π_time ∪ Π_cache ∪ Π_power ∪ Π_em ∪ Π_prof`. -/
noncomputable def SideChannelObservers.Pi_side : Set (ObserverChannel X) :=
  S.Pi_time ∪ S.Pi_cache ∪ S.Pi_power ∪ S.Pi_em ∪ S.Pi_prof
/-- Definitional unfolding of `SideChannelObservers.Pi_side`. -/
theorem SideChannelObservers.Pi_side_def :
    S.Pi_side = S.Pi_time ∪ S.Pi_cache ∪ S.Pi_power ∪ S.Pi_em ∪ S.Pi_prof := by rfl

/-- Characterization of transcript equivalence under `S.Pi_tr` (`x ≡_{Π_tr} x' ↔ S.T x = S.T x'`).
-/
@[grind =]
theorem SideChannelObservers.obsEquiv_Pi_tr_iff [MeasurableSingletonClass Tr] (x x' : X) :
    ObsEquiv S.Pi_tr x x' ↔ S.T x = S.T x' := by
  rw [SideChannelObservers.Pi_tr_def, SideChannelObservers.pi_tr_def, transcriptObserver_def]
  refine ⟨fun h ↦ ?_, fun h ↦ obsEquiv_detObserver_of_eq _ (by rw [h])⟩
  have h1 := (obsEquiv_iff.mp h) _ (Set.mem_singleton _)
  rw [detObserver_apply, detObserver_apply] at h1
  have hmap := congrArg (fun μ : Measure (Tr × (ℝ ⊕ C)) ↦ μ.map Prod.fst) h1
  rw [Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst] at hmap
  by_contra hne
  have happ := congrArg (fun μ : Measure Tr ↦ μ {S.T x}) hmap
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (fun hx' : S.T x' ∈ ({S.T x} : Set Tr) ↦
      hne (Set.mem_singleton_iff.mp hx').symm)] at happ
  exact one_ne_zero happ

/-- **Side-channel observer refinement monotonicity**: adding `Pi_side` to `S.Pi_tr` satisfies
`S.Pi_tr ⊆ S.Pi_tr ∪ Pi_side`, increases `observerDist`, refines `ObsEquiv`, and induces a
surjective measurable quotient coarsening map. -/
theorem SideChannelObservers.refinement_monotonicity (Pi_side : Set (ObserverChannel X)) :
    S.Pi_tr ⊆ S.Pi_tr ∪ Pi_side ∧
    (∀ x x' : X, observerDist S.Pi_tr x x' ≤ observerDist (S.Pi_tr ∪ Pi_side) x x') ∧
    (∀ x x' : X, ObsEquiv (S.Pi_tr ∪ Pi_side) x x' → ObsEquiv S.Pi_tr x x') ∧
    Function.Surjective (quotientRefinementMap (Set.subset_union_left :
      S.Pi_tr ⊆ S.Pi_tr ∪ Pi_side)) ∧
    Measurable (quotientRefinementMap (Set.subset_union_left :
      S.Pi_tr ⊆ S.Pi_tr ∪ Pi_side)) :=
  ⟨Set.subset_union_left, observerDist_mono_subset Set.subset_union_left,
    fun _ _ h ↦ obsEquiv_anti_subset Set.subset_union_left h,
    surjective_quotientRefinementMap Set.subset_union_left,
    measurable_quotientRefinementMap Set.subset_union_left⟩

/-- Finite-state partition refinement under side-channel enrichment. -/
theorem SideChannelObservers.finpartition_le_Pi_tr [Fintype X] [DecidableEq X]
    (Pi_side : Set (ObserverChannel X)) [DecidableRel (obsSetoid S.Pi_tr).r]
    [DecidableRel (obsSetoid (S.Pi_tr ∪ Pi_side)).r] :
    Finpartition.ofSetoid (obsSetoid (S.Pi_tr ∪ Pi_side)) ≤
      Finpartition.ofSetoid (obsSetoid S.Pi_tr) := by
  let P_all := Finpartition.ofSetoid (obsSetoid (S.Pi_tr ∪ Pi_side))
  let P_tr := Finpartition.ofSetoid (obsSetoid S.Pi_tr)
  rw [Finpartition.le_def]; intro B hB
  obtain ⟨x, hx⟩ := P_all.nonempty_of_mem_parts hB
  rw [← P_all.part_eq_of_mem hB hx]
  refine ⟨P_tr.part x, P_tr.part_mem.2 (Finset.mem_univ x), fun y hy ↦ ?_⟩
  rw [Finpartition.mem_part_ofSetoid_iff_rel] at hy ⊢
  exact obsEquiv_anti_subset Set.subset_union_left hy

end ObserverFamilies
end SideChannelObservers

/-! ### Profiled Boundary Calibration and Sub-Gaussian Concentration -/

section ProfiledCalibration

/-- Single-pair sub-Gaussian estimation error envelope
`η_prof(n, δ) = √(2 * σ^2 * log(2 / δ) / n) + Δ_model`. -/
noncomputable def etaProf (σ Δ_model : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  √(2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ)) + Δ_model
/-- Definitional unfolding of `etaProf`. -/
theorem etaProf_def (σ Δ_model : ℝ) (n : ℕ) (δ : ℝ) :
    etaProf σ Δ_model n δ = √(2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ)) + Δ_model := by rfl

/-- Simultaneous `m`-pair sub-Gaussian estimation error envelope
`η_m(n, δ) = √(2 * σ^2 * log(2 * m / δ) / n) + Δ_model`. -/
noncomputable def etaSimultaneous (σ Δ_model : ℝ) (m n : ℕ) (δ : ℝ) : ℝ :=
  √(2 * σ ^ 2 * Real.log (2 * (m : ℝ) / δ) / (n : ℝ)) + Δ_model
/-- Definitional unfolding of `etaSimultaneous`. -/
theorem etaSimultaneous_def (σ Δ_model : ℝ) (m n : ℕ) (δ : ℝ) :
    etaSimultaneous σ Δ_model m n δ =
      √(2 * σ ^ 2 * Real.log (2 * (m : ℝ) / δ) / (n : ℝ)) + Δ_model := by rfl
/-- At `m = 1`, `etaSimultaneous` coincides with `etaProf`. -/
@[simp, grind =] theorem etaSimultaneous_one (σ Δ_model : ℝ) (n : ℕ) (δ : ℝ) :
    etaSimultaneous σ Δ_model 1 n δ = etaProf σ Δ_model n δ := by
  simp [etaSimultaneous_def, etaProf_def]

/-- Monotonicity of `etaSimultaneous` in the tested pair count `1 ≤ m₁ ≤ m₂` when `0 < δ`. -/
theorem etaSimultaneous_mono_pairs {σ Δ_model : ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    etaSimultaneous σ Δ_model m₁ n δ ≤ etaSimultaneous σ Δ_model m₂ n δ := by
  have hm₁_pos : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have hlog : Real.log (2 * (m₁ : ℝ) / δ) ≤ Real.log (2 * (m₂ : ℝ) / δ) :=
    Real.log_le_log (by positivity) (by gcongr)
  rw [etaSimultaneous_def, etaSimultaneous_def]
  exact add_le_add_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by positivity)) (Nat.cast_nonneg n))) Δ_model

/-- Profiled boundary calibration instance bundling leakage continuation map `ℓ_Γ`, feature map
`f_θ`, discrepancy `d_stat`, sub-Gaussian proxy scale `σ`, and model mismatch `Δ_model`. -/
structure ProfiledCalibration (X L Feat : Type u) [MeasurableSpace L] [MeasurableSpace Feat] where
  /-- Scheduled leakage law `ℓ_Γ(x)` for state `x`. -/
  leakageLaw : X → Measure L
  /-- Trained calibration feature map `f_θ : L → Feat`. -/
  featureMap : L → Feat
  /-- Measurability of `featureMap`. -/
  measurable_featureMap : Measurable featureMap
  /-- Statistical discrepancy `d_stat` on feature distributions. -/
  dStat : Measure Feat → Measure Feat → ℝ
  /-- Sub-Gaussian proxy scale `σ`. -/
  sigma : ℝ
  /-- Nonnegativity of `sigma`. -/
  sigma_nonneg : 0 ≤ sigma
  /-- Model mismatch bound `Δ_model`. -/
  deltaModel : ℝ
  /-- Nonnegativity of `deltaModel`. -/
  deltaModel_nonneg : 0 ≤ deltaModel

section CalibrationAPI

variable {X L Feat : Type u} [MeasurableSpace L] [MeasurableSpace Feat]
  (cal : ProfiledCalibration X L Feat)

/-- Profiled statistical boundary `B_prof(x, x') = d_stat(f_θ#(ℓ_Γ(x)), f_θ#(ℓ_Γ(x')))`. -/
noncomputable def ProfiledCalibration.B_prof (x x' : X) : ℝ :=
  cal.dStat ((cal.leakageLaw x).map cal.featureMap) ((cal.leakageLaw x').map cal.featureMap)
/-- Definitional unfolding of `ProfiledCalibration.B_prof`. -/
theorem ProfiledCalibration.B_prof_def (x x' : X) :
    cal.B_prof x x' = cal.dStat ((cal.leakageLaw x).map cal.featureMap)
      ((cal.leakageLaw x').map cal.featureMap) := by rfl
/-- Single-pair concentration envelope `η_prof(n, δ)` of a `ProfiledCalibration`. -/
noncomputable def ProfiledCalibration.eta_prof (n : ℕ) (δ : ℝ) : ℝ :=
  etaProf cal.sigma cal.deltaModel n δ
/-- Definitional unfolding of `ProfiledCalibration.eta_prof`. -/
theorem ProfiledCalibration.eta_prof_def (n : ℕ) (δ : ℝ) :
    cal.eta_prof n δ = etaProf cal.sigma cal.deltaModel n δ := by rfl
/-- Simultaneous `m`-pair concentration envelope `η_m(n, δ)` of a `ProfiledCalibration`. -/
noncomputable def ProfiledCalibration.eta_m (m n : ℕ) (δ : ℝ) : ℝ :=
  etaSimultaneous cal.sigma cal.deltaModel m n δ
/-- Definitional unfolding of `ProfiledCalibration.eta_m`. -/
theorem ProfiledCalibration.eta_m_def (m n : ℕ) (δ : ℝ) :
    cal.eta_m m n δ = etaSimultaneous cal.sigma cal.deltaModel m n δ := by rfl

end CalibrationAPI

/-- Single-pair sub-Gaussian mean-gap tail bound from `HasSubgaussianMGF`. -/
theorem single_pair_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {σ Δ_model B μ_B : ℝ}
    (hΔ : |μ_B - B| ≤ Δ_model) {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hsubG : ∀ i, HasSubgaussianMGF (Z i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    P.real {ω | etaProf σ Δ_model n δ < |μ_B + (∑ i : Fin n, Z i ω) / (n : ℝ) - B|} ≤ δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, Z i ω)
      (∑ _i : Fin n, NNReal.mk (σ ^ 2) (sq_nonneg σ)) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ) fun i _ ↦ hsubG i
  let c : ℝ≥0 := NNReal.mk (σ ^ 2 / (n : ℝ)) (div_nonneg (sq_nonneg σ) hn_pos.le)
  have hsum_c : (∑ _i : Fin n, NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
      (n : ℝ≥0) * NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_c] at hsum_subG
  have havg_subG : HasSubgaussianMGF (fun ω ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, Z i ω) c P := by
    refine (hsum_subG.const_mul (n : ℝ)⁻¹).mono (le_of_eq (Subtype.ext ?_))
    change ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * σ ^ 2) = σ ^ 2 / (n : ℝ); field_simp [hn_pos.ne']
  have htri_all : ∀ ω, |μ_B + (∑ i : Fin n, Z i ω) / (n : ℝ) - B| ≤
      |μ_B - B| + |((n : ℝ)⁻¹) * ∑ i : Fin n, Z i ω| := fun ω ↦ by
    rw [← div_eq_inv_mul,
      show μ_B + (∑ i : Fin n, Z i ω) / (n : ℝ) - B =
        (μ_B - B) + (∑ i : Fin n, Z i ω) / (n : ℝ) by ring]
    exact abs_add_le _ _
  rcases eq_zero_or_pos c with hc0 | hc_pos
  · have hrad0 : √(2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ)) = 0 := by
      have hc_val : σ ^ 2 / (n : ℝ) = 0 := congrArg NNReal.toReal hc0
      rw [show 2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ) =
          2 * (σ ^ 2 / (n : ℝ)) * Real.log (2 / δ) by ring,
        hc_val, mul_zero, zero_mul, Real.sqrt_zero]
    have hsub_ev0 : {ω | etaProf σ Δ_model n δ < |μ_B + (∑ i : Fin n, Z i ω) / (n : ℝ) - B|} ⊆
        {ω | 0 < |((n : ℝ)⁻¹) * ∑ i : Fin n, Z i ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [etaProf_def, hrad0, zero_add] at hω; linarith [htri_all ω]
    rw [hc0] at havg_subG
    have hnull := measure_mono_null hsub_ev0 havg_subG.measure_abs_pos_eq_zero_of_zero
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · have h2δ_ge1 : 1 ≤ 2 / δ := (one_le_div hδ0).mpr hδ2
    let ε : ℝ := √(2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ))
    have hrad_nn : 0 ≤ 2 * σ ^ 2 * Real.log (2 / δ) / (n : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg h2δ_ge1)) hn_pos.le
    have hc_real_pos : (0 : ℝ) < c := mod_cast hc_pos
    have hexp_eq : 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) = δ := by
      have hquot : -ε ^ 2 / (2 * (c : ℝ)) = -Real.log (2 / δ) := by
        rw [Real.sq_sqrt hrad_nn]
        have hc_val : (c : ℝ) = σ ^ 2 / (n : ℝ) := rfl
        rw [hc_val]
        have hσ2_pos : 0 < σ ^ 2 := (div_pos_iff_of_pos_right hn_pos).mp (hc_val ▸ hc_real_pos)
        have hσ_ne : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ2_pos
        field_simp [hn_pos.ne', hσ_ne]
      rw [hquot, Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ0.ne']
    have hsub_ev : {ω | etaProf σ Δ_model n δ < |μ_B + (∑ i : Fin n, Z i ω) / (n : ℝ) - B|} ⊆
        {ω | ε ≤ |((n : ℝ)⁻¹) * ∑ i : Fin n, Z i ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [etaProf_def] at hω; linarith [htri_all ω]
    exact (measureReal_mono hsub_ev (measure_ne_top P _)).trans
      ((havg_subG.measure_abs_ge_le hc_pos (Real.sqrt_nonneg _)).trans_eq hexp_eq)

/-- **Simultaneous sub-Gaussian calibration concentration**: for a finite family `s : Finset ι`
(`s.card ≤ m`, `0 < m`), sample size `n > 0`, and `0 < δ ≤ 2`, with probability at least `1 - δ`,
`|B_hat p ω - B p| ≤ etaSimultaneous σ Δ_model m n δ` holds simultaneously for all `p ∈ s`. -/
theorem simultaneous_subgaussian_calibration {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {m n : ℕ} (hm_card : s.card ≤ m)
    (hm_pos : 0 < m) (hn : 0 < n) {σ Δ_model : ℝ}
    {B μ_B : ι → ℝ} (hΔ : ∀ p ∈ s, |μ_B p - B p| ≤ Δ_model)
    {Z : ι → Fin n → Ω → ℝ} (hindep : ∀ p ∈ s, iIndepFun (Z p) P)
    (hsubG : ∀ p ∈ s, ∀ i, HasSubgaussianMGF (Z p i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤ P.real {ω | ∀ p ∈ s,
      |μ_B p + (∑ i : Fin n, Z p i ω) / (n : ℝ) - B p| ≤ etaSimultaneous σ Δ_model m n δ} := by
  classical
  by_cases hs : s = ∅
  · subst hs
    have huniv : ({ω : Ω | ∀ p ∈ (∅ : Finset ι),
        |μ_B p + (∑ i : Fin n, Z p i ω) / (n : ℝ) - B p| ≤
          etaSimultaneous σ Δ_model m n δ}) = Set.univ := by ext ω; simp
    rw [huniv, probReal_univ]; linarith
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hδm0 : 0 < δ / (m : ℝ) := div_pos hδ0 hm_real
  have hδm2 : δ / (m : ℝ) ≤ 2 :=
    (div_le_self hδ0.le (by exact_mod_cast hm_pos : (1 : ℝ) ≤ m)).trans hδ2
  have heta_eq : etaProf σ Δ_model n (δ / (m : ℝ)) = etaSimultaneous σ Δ_model m n δ := by
    rw [etaProf_def, etaSimultaneous_def]; congr 3; field_simp [hδ0.ne', hm_real.ne']
  let bad : ι → Set Ω := fun p ↦
    {ω | etaSimultaneous σ Δ_model m n δ < |μ_B p + (∑ i : Fin n, Z p i ω) / (n : ℝ) - B p|}
  have hbad_le : ∀ p ∈ s, P.real (bad p) ≤ δ / (m : ℝ) := fun p hp ↦ by
    dsimp only [bad]; rw [← heta_eq]
    exact single_pair_subgaussian_tail hn (hΔ p hp) (hindep p hp) (hsubG p hp) hδm0 hδm2
  have hbad_nm : ∀ p ∈ s, NullMeasurableSet (bad p) P := fun p hp ↦ by
    have hsum_aem : AEMeasurable (fun ω ↦ ∑ i : Fin n, Z p i ω) P :=
      (HasSubgaussianMGF.sum_of_iIndepFun (hindep p hp) (s := Finset.univ)
        fun i _ ↦ hsubG p hp i).aemeasurable
    exact (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_const.add (hsum_aem.div_const (n : ℝ))).sub_const
        (B p))).nullMeasurableSet_preimage measurableSet_Ioi
  have hunion_le : P.real (⋃ p ∈ s, bad p) ≤ δ :=
    calc P.real (⋃ p ∈ s, bad p)
        ≤ ∑ p ∈ s, P.real (bad p) := measureReal_biUnion_finset_le s bad
      _ ≤ ∑ _p ∈ s, (δ / (m : ℝ)) := Finset.sum_le_sum hbad_le
      _ = (s.card : ℝ) * (δ / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (δ / (m : ℝ)) := by
          have hcard : (s.card : ℝ) ≤ m := Nat.cast_le.mpr hm_card; gcongr
      _ = δ := mul_div_cancel₀ δ hm_real.ne'
  have hcompl_eq : (⋃ p ∈ s, bad p)ᶜ = {ω | ∀ p ∈ s,
      |μ_B p + (∑ i : Fin n, Z p i ω) / (n : ℝ) - B p| ≤ etaSimultaneous σ Δ_model m n δ} := by
    ext ω; simp [bad, not_lt]
  have hunion_nm : NullMeasurableSet (⋃ p ∈ s, bad p) P :=
    NullMeasurableSet.biUnion s.countable_toSet fun p hp ↦ hbad_nm p hp
  rw [← hcompl_eq, measureReal_compl₀ hunion_nm, probReal_univ]; linarith

end ProfiledCalibration

/-! ### Leakage Regimes and Validation Envelopes -/

section LeakageRegimes

/-- Operational leakage regimes (`stationary`, `drifting`, `schedulerInduced`). -/
inductive LeakageRegime (E Sched : Type u) [NormedAddCommGroup E] where
  /-- Stationary leakage regime. -/
  | stationary : LeakageRegime E Sched
  /-- Drifting leakage regime with trajectory `ν` over `K` steps and variation bound `D`. -/
  | drifting (K : ℕ) (ν : Fin (K + 1) → E) (D : ℝ)
      (hvar : ∑ t : Fin K, ‖ν t.succ - ν t.castSucc‖ ≤ D) : LeakageRegime E Sched
  /-- Scheduler-induced leakage regime over schedule family `Γ` with envelope `env`. -/
  | schedulerInduced (Γ : Set Sched) (env : Sched → ℝ) : LeakageRegime E Sched

/-- Validation confidence envelope associated with a `LeakageRegime` at base envelope `η_m`:
`η_m` (`stationary`), `η_m + D` (`drifting`), and `sSup (env '' Γ)` (`schedulerInduced`). -/
noncomputable def validationEnvelope {E Sched : Type u} [NormedAddCommGroup E]
    (η_m : ℝ) : LeakageRegime E Sched → ℝ
  | .stationary => η_m
  | .drifting _ _ D _ => η_m + D
  | .schedulerInduced Γ env => sSup (env '' Γ)

/-- Definitional unfolding of `validationEnvelope`. -/
theorem validationEnvelope_def {E Sched : Type u} [NormedAddCommGroup E]
    (η_m : ℝ) (reg : LeakageRegime E Sched) :
    validationEnvelope η_m reg =
      match reg with
      | .stationary => η_m
      | .drifting _ _ D _ => η_m + D
      | .schedulerInduced Γ env => sSup (env '' Γ) := by cases reg <;> rfl

/-- Validation envelope in the stationary leakage regime equals `η_m`. -/
@[simp, grind =] theorem validationEnvelope_stationary {E Sched : Type u} [NormedAddCommGroup E]
    (η_m : ℝ) :
    validationEnvelope η_m (LeakageRegime.stationary : LeakageRegime E Sched) = η_m := by rfl

/-- Validation envelope in the drifting leakage regime equals `η_m + D`. -/
@[simp, grind =] theorem validationEnvelope_drifting {E Sched : Type u} [NormedAddCommGroup E]
    (η_m : ℝ) (K : ℕ) (ν : Fin (K + 1) → E) (D : ℝ)
    (hvar : ∑ t : Fin K, ‖ν t.succ - ν t.castSucc‖ ≤ D) :
    validationEnvelope η_m (LeakageRegime.drifting K ν D hvar : LeakageRegime E Sched) =
      η_m + D := by rfl

private lemma norm_endpoint_le_sum_variation {E : Type*} [NormedAddCommGroup E] :
    ∀ (K : ℕ) (ν : Fin (K + 1) → E),
      ‖ν (Fin.last K) - ν 0‖ ≤ ∑ t : Fin K, ‖ν t.succ - ν t.castSucc‖
  | 0, _ => by simp
  | k + 1, ν => by
    have h1 := norm_endpoint_le_sum_variation k (fun i ↦ ν i.castSucc)
    rw [Fin.sum_univ_castSucc]
    have hzero : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have hsucc_eq : ∀ i : Fin k, (i.succ).castSucc = (i.castSucc).succ := fun _ ↦ rfl
    simp_rw [hzero, hsucc_eq] at h1
    rw [show ν (Fin.last (k + 1)) - ν 0 =
        (ν (Fin.last k).succ - ν (Fin.last k).castSucc) +
          (ν (Fin.last k).castSucc - ν 0) by rw [hlast]; abel]
    exact (norm_add_le _ _).trans (by linarith)

/-- Cumulative parameter drift `η_m + ‖ν(K) - ν(0)‖` is bounded by `validationEnvelope`. -/
theorem drift_endpoint_le_validationEnvelope {E Sched : Type u} [NormedAddCommGroup E]
    (η_m : ℝ) (K : ℕ) (ν : Fin (K + 1) → E) (D : ℝ)
    (hvar : ∑ t : Fin K, ‖ν t.succ - ν t.castSucc‖ ≤ D) :
    η_m + ‖ν (Fin.last K) - ν 0‖ ≤
      validationEnvelope η_m (LeakageRegime.drifting K ν D hvar : LeakageRegime E Sched) := by
  rw [validationEnvelope_drifting]; linarith [norm_endpoint_le_sum_variation K ν]

/-- Validation envelope in the scheduler-induced regime equals `sSup (env '' Γ)`. -/
@[simp, grind =] theorem validationEnvelope_schedulerInduced {E Sched : Type u}
    [NormedAddCommGroup E] (η_m : ℝ) (Γ : Set Sched) (env : Sched → ℝ) :
    validationEnvelope η_m (LeakageRegime.schedulerInduced Γ env : LeakageRegime E Sched) =
      sSup (env '' Γ) := by rfl

end LeakageRegimes

/-! ### Finite-State Leakage Refinement and Regression Criterion -/

section FiniteStateRefinement

/-- Lower-confidence split set `{(x, x') ∈ N : B̂_prof(x, x') - η > r_star}`. -/
noncomputable def splitPairs {X : Type*}
    (N : Finset (X × X)) (B_hat : X × X → ℝ) (η r_star : ℝ) : Finset (X × X) := by
  classical exact N.filter (fun p ↦ r_star < B_hat p - η)
/-- Definitional unfolding of `splitPairs`. -/
theorem splitPairs_def {X : Type*}
    (N : Finset (X × X)) (B_hat : X × X → ℝ) (η r_star : ℝ) :
    splitPairs N B_hat η r_star =
      @Finset.filter (X × X) (fun p ↦ r_star < B_hat p - η) (Classical.decPred _) N := by rfl
/-- Membership characterization for `splitPairs`. -/
@[simp, grind =] theorem mem_splitPairs_iff {X : Type*}
    {N : Finset (X × X)} {B_hat : X × X → ℝ} {η r_star : ℝ} {p : X × X} :
    p ∈ splitPairs N B_hat η r_star ↔ p ∈ N ∧ r_star < B_hat p - η := by
  classical simp [splitPairs_def]

/-- Finite-state partition refinement `Refine(P_tr, Split)` on `Finpartition Finset.univ` obtained
by intersecting `P_tr` with `Finpartition.atomise univ` along singleton cuts `{p.1}` for distinct
split pairs `p ∈ Split`. -/
noncomputable def refineTranscriptPartition {X : Type*} [Fintype X] [DecidableEq X]
    (P_tr : Finpartition (Finset.univ : Finset X)) (Split : Finset (X × X)) :
    Finpartition (Finset.univ : Finset X) :=
  P_tr ⊓ Finpartition.atomise Finset.univ
    ((Split.filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ ({p.1} : Finset X)))
/-- Definitional unfolding of `refineTranscriptPartition`. -/
theorem refineTranscriptPartition_def {X : Type*} [Fintype X] [DecidableEq X]
    (P_tr : Finpartition (Finset.univ : Finset X)) (Split : Finset (X × X)) :
    refineTranscriptPartition P_tr Split =
      P_tr ⊓ Finpartition.atomise Finset.univ
        ((Split.filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ ({p.1} : Finset X))) := by rfl

/-- `refineTranscriptPartition P_tr Split` always refines `P_tr` in the `Finpartition` order. -/
theorem refineTranscriptPartition_le {X : Type*} [Fintype X] [DecidableEq X]
    (P_tr : Finpartition (Finset.univ : Finset X)) (Split : Finset (X × X)) :
    refineTranscriptPartition P_tr Split ≤ P_tr := by
  rw [refineTranscriptPartition_def]; exact inf_le_left

/-- When no pairs are split, `refineTranscriptPartition P_tr ∅ = P_tr`. -/
theorem refineTranscriptPartition_of_empty {X : Type*} [Fintype X] [DecidableEq X]
    (P_tr : Finpartition (Finset.univ : Finset X)) :
    refineTranscriptPartition P_tr ∅ = P_tr := by
  rw [refineTranscriptPartition_def]; simp only [Finset.filter_empty, Finset.image_empty]
  rcases isEmpty_or_nonempty X with hX | hX
  · have hu : (Finset.univ : Finset X) = ⊥ := Finset.univ_eq_empty
    ext B; rw [Finpartition.parts_eq_empty_iff.mpr hu, Finpartition.parts_eq_empty_iff.mpr hu]
  · have htop : Finpartition.atomise (Finset.univ : Finset X) ∅ = ⊤ :=
      Finpartition.eq_top_of_mem_parts (by
        rw [Finpartition.atomise_empty Finset.univ_nonempty]; exact Finset.mem_singleton_self _)
    rw [htop, inf_top_eq]

/-- Distinct pairs `(x, x') ∈ Split` lie in distinct blocks of `refineTranscriptPartition`. -/
theorem part_ne_of_mem_split {X : Type*} [Fintype X] [DecidableEq X]
    (P_tr : Finpartition (Finset.univ : Finset X)) {Split : Finset (X × X)} {x x' : X}
    (hmem : (x, x') ∈ Split) (hne : x ≠ x') :
    (refineTranscriptPartition P_tr Split).part x ≠
      (refineTranscriptPartition P_tr Split).part x' := by
  intro heq
  let P' := refineTranscriptPartition P_tr Split
  have hx_in : x ∈ P'.part x := P'.mem_part_self.2 (Finset.mem_univ x)
  have hx'_in : x' ∈ P'.part x := heq ▸ P'.mem_part_self.2 (Finset.mem_univ x')
  have hu : ({x} : Finset X) ∈
      (Split.filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ ({p.1} : Finset X)) :=
    Finset.mem_image.mpr ⟨(x, x'), Finset.mem_filter.mpr ⟨hmem, hne⟩, rfl⟩
  rcases Finpartition.subset_or_disjoint_of_mem_inf_atomise
      (P'.part_mem.2 (Finset.mem_univ x)) hu with hsub | hdisj
  · exact hne (Finset.mem_singleton.mp (hsub hx'_in)).symm
  · exact Finset.disjoint_left.mp hdisj hx_in (Finset.mem_singleton_self x)

/-- If `(x, x') ∈ Split` (`x ≠ x'`) share a `P_tr` block, `refineTranscriptPartition < P_tr`. -/
theorem refineTranscriptPartition_lt_of_same_part {X : Type*} [Fintype X] [DecidableEq X]
    (P_tr : Finpartition (Finset.univ : Finset X)) {Split : Finset (X × X)} {x x' : X}
    (hmem : (x, x') ∈ Split) (hne : x ≠ x') (hsame : P_tr.part x = P_tr.part x') :
    refineTranscriptPartition P_tr Split < P_tr :=
  lt_of_le_of_ne (refineTranscriptPartition_le P_tr Split) fun heq ↦
    part_ne_of_mem_split P_tr hmem hne (by rw [heq, hsame])

/-- **Finite-state leakage refinement theorem**: on the simultaneous concentration event `E` of
probability at least `1 - δ`, every split pair satisfies `r_star < B_prof p`, every unsplit pair
satisfies `B_prof p ≤ r_star + 2 * η_m(n, δ)`, and `P' = refineTranscriptPartition P_tr Split`
refines `P_tr` while separating distinct split pairs. -/
theorem finite_state_leakage_refinement {Ω X : Type*} [MeasurableSpace Ω] [Fintype X]
    [DecidableEq X] {P : Measure Ω} [IsProbabilityMeasure P]
    (P_tr : Finpartition (Finset.univ : Finset X))
    (N : Finset (X × X)) (hN_blocks : ∀ p ∈ N, P_tr.part p.1 = P_tr.part p.2)
    {m n : ℕ} (hm_card : N.card ≤ m) (hm_pos : 0 < m) (hn : 0 < n)
    {σ Δ_model : ℝ} {B_prof μ_B : X × X → ℝ}
    (hΔ : ∀ p ∈ N, |μ_B p - B_prof p| ≤ Δ_model)
    {Z : (X × X) → Fin n → Ω → ℝ} (hindep : ∀ p ∈ N, iIndepFun (Z p) P)
    (hsubG : ∀ p ∈ N, ∀ i, HasSubgaussianMGF (Z p i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (r_star : ℝ) :
    let η := etaSimultaneous σ Δ_model m n δ
    let B_hat : X × X → Ω → ℝ := fun p ω ↦ μ_B p + (∑ i : Fin n, Z p i ω) / (n : ℝ)
    let E : Set Ω := {ω | ∀ p ∈ N, |B_hat p ω - B_prof p| ≤ η}
    1 - δ ≤ P.real E ∧
    (∀ ω ∈ E,
      let Split := splitPairs N (fun p ↦ B_hat p ω) η r_star
      let P' := refineTranscriptPartition P_tr Split
      (∀ p ∈ Split, r_star < B_prof p) ∧
      (∀ p ∈ N, p ∉ Split → B_prof p ≤ r_star + 2 * η) ∧
      P' ≤ P_tr ∧
      (∀ p ∈ Split, p.1 ≠ p.2 → P'.part p.1 ≠ P'.part p.2) ∧
      (∀ p ∈ Split, p.1 ≠ p.2 → P' < P_tr)) := by
  intro η B_hat E
  refine ⟨simultaneous_subgaussian_calibration N hm_card hm_pos hn hΔ hindep hsubG hδ0 hδ2,
    fun ω hω ↦ ?_⟩
  intro Split P'
  refine ⟨fun p hp ↦ ?_, fun p hpN hnotsplit ↦ ?_, refineTranscriptPartition_le P_tr Split,
    fun p hp hne ↦ part_ne_of_mem_split P_tr hp hne,
    fun p hp hne ↦ refineTranscriptPartition_lt_of_same_part P_tr hp hne
      (hN_blocks p (mem_splitPairs_iff.mp hp).1)⟩
  · obtain ⟨hpN, hgt⟩ := mem_splitPairs_iff.mp hp
    linarith [(abs_le.mp (hω p hpN)).2]
  · have hle : B_hat p ω - η ≤ r_star := by
      by_contra hgt; exact hnotsplit (mem_splitPairs_iff.mpr ⟨hpN, not_le.mp hgt⟩)
    linarith [(abs_le.mp (hω p hpN)).1]

/-- **Regression criterion for implementation revisions**: if revision `k + 1` keeps
`max 0 (B_hat_next p - η) ≤ r_star` on all pairs unsplit in revision `k` and records newly split
pairs in a refined partition `P_next ≤ P_k`, then `Split_{k+1} ⊆ Split_k` and on the concentration
event every previously unsplit pair satisfies `B_next p ≤ r_star + 2 * η`. -/
theorem regression_criterion_revision {X : Type*} [Fintype X] [DecidableEq X]
    (N Split_k : Finset (X × X))
    (P_k P_next : Finpartition (Finset.univ : Finset X))
    (B_hat_next B_next : X × X → ℝ) (η r_star : ℝ)
    (hunsplit_floor : ∀ p ∈ N, p ∉ Split_k → max 0 (B_hat_next p - η) ≤ r_star)
    (hrefine : P_next ≤ P_k)
    (hrecord : ∀ p ∈ splitPairs N B_hat_next η r_star,
      p.1 ≠ p.2 → P_next.part p.1 ≠ P_next.part p.2) :
    let Split_next := splitPairs N B_hat_next η r_star
    Split_next ⊆ Split_k ∧
    ((∀ p ∈ N, |B_hat_next p - B_next p| ≤ η) →
      (∀ p ∈ N, p ∉ Split_k → B_next p ≤ r_star + 2 * η) ∧
      (∀ p ∈ Split_next, r_star < B_next p)) ∧
    P_next ≤ P_k ∧
    (∀ p ∈ Split_next, p.1 ≠ p.2 → P_next.part p.1 ≠ P_next.part p.2) := by
  intro Split_next
  refine ⟨fun p hp ↦ ?_, fun hconc ↦ ⟨fun p hpN hnotk ↦ ?_, fun p hp ↦ ?_⟩, hrefine, hrecord⟩
  · obtain ⟨hpN, hgt⟩ := mem_splitPairs_iff.mp hp
    by_contra hnot
    linarith [(le_max_right 0 (B_hat_next p - η)).trans (hunsplit_floor p hpN hnot)]
  · linarith [(le_max_right 0 (B_hat_next p - η)).trans (hunsplit_floor p hpN hnotk),
      (abs_le.mp (hconc p hpN)).1]
  · obtain ⟨hpN, hgt⟩ := mem_splitPairs_iff.mp hp
    linarith [(abs_le.mp (hconc p hpN)).2]

/-- Unconditional non-degenerate joint-hypothesis witness for `finite_state_leakage_refinement`
(plus `SideChannelObservers` and `ProfiledCalibration` inhabitants) on `X = Fin 256` and
`Ω = Bool` with `P = Measure.dirac true`, indiscrete `P_tr`, and distinct pair `N = {(0, 15)}`. -/
theorem finite_state_leakage_refinement_nondegenerate_witness :
    let P : Measure Bool := Measure.dirac true
    let P_tr : Finpartition (Finset.univ : Finset (Fin 256)) :=
      Finpartition.indiscrete (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin 256)) ≠ ⊥)
    let N : Finset (Fin 256 × Fin 256) := {((0 : Fin 256), (15 : Fin 256))}
    let η := etaSimultaneous 1 0 1 1 (1 / 2)
    let B_hat : Fin 256 × Fin 256 → Bool → ℝ :=
      fun _ _ ↦ 0 + (∑ _i : Fin 1, (0 : ℝ)) / ((1 : ℕ) : ℝ)
    let E : Set Bool := {ω | ∀ p ∈ N, |B_hat p ω - 0| ≤ η}
    (1 - (1 / 2 : ℝ) ≤ P.real E) ∧
    (∀ ω ∈ E,
      let Split := splitPairs N (fun p ↦ B_hat p ω) η 0
      let P' := refineTranscriptPartition P_tr Split
      (∀ p ∈ Split, (0 : ℝ) < 0) ∧ (∀ p ∈ N, p ∉ Split → (0 : ℝ) ≤ 0 + 2 * η) ∧
      P' ≤ P_tr ∧ (∀ p ∈ Split, p.1 ≠ p.2 → P'.part p.1 ≠ P'.part p.2) ∧
      (∀ p ∈ Split, p.1 ≠ p.2 → P' < P_tr)) ∧
    Nonempty (SideChannelObservers (Fin 256) Unit Unit ℝ 1 1 Unit Unit Unit Unit Unit) ∧
    ∃ cal : ProfiledCalibration (Fin 256) ℝ ℝ, 0 ≤ cal.B_prof 0 15 := by
  intro P P_tr N η B_hat E
  have hpart : ∀ x : Fin 256, P_tr.part x = Finset.univ := fun x ↦ Finset.mem_singleton.mp
    (by rw [← Finpartition.indiscrete_parts]; exact P_tr.part_mem.2 (Finset.mem_univ x))
  have hindep : iIndepFun (fun (_ : Fin 1) (_ : Bool) ↦ (0 : ℝ)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
    · simp [P]
    · have hS : S = {i} := by
        ext j; exact ⟨fun _ ↦ by fin_cases i; fin_cases j; simp,
          fun hj ↦ (Finset.mem_singleton.mp hj) ▸ hi⟩
      rw [hS]; simp
  have hsubG : HasSubgaussianMGF (fun _ : Bool ↦ (0 : ℝ)) (NNReal.mk (1 ^ 2) (sq_nonneg 1)) P :=
    (HasSubgaussianMGF.zero (μ := P)).mono zero_le
  have href := finite_state_leakage_refinement (P := P) P_tr N
    (fun p _ ↦ by rw [hpart p.1, hpart p.2]) (m := 1) (n := 1) (by simp [N]) one_pos one_pos
    (σ := 1) (Δ_model := 0) (B_prof := fun _ ↦ 0) (μ_B := fun _ ↦ 0) (fun _ _ ↦ by simp)
    (Z := fun _ _ _ ↦ 0) (fun _ _ ↦ hindep) (fun _ _ _ ↦ hsubG) (δ := 1 / 2)
    (by norm_num) (by norm_num) 0
  let S : SideChannelObservers (Fin 256) Unit Unit ℝ 1 1 Unit Unit Unit Unit Unit :=
    ⟨fun _ ↦ (), measurable_const, fun _ x ↦ (x.val : ℝ), fun _ ↦ measurable_of_finite _,
      fun _ ↦ gaussianReal 0 1, fun _ _ ↦ (), fun _ ↦ measurable_const, fun _ ↦ Measure.dirac (),
      fun x ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(x.val : ℝ)], measurable_of_finite _,
      fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1], fun _ ↦ gaussianReal 0 1,
      fun _ ↦ 0, measurable_const, fun _ ↦ 0, fun _ ↦ gaussianReal 0 1,
      fun x ↦ (x.val : ℝ), fun _ y ↦ y, fun _ ↦ measurable_of_finite _, fun _ ↦ gaussianReal 0 1⟩
  let cal : ProfiledCalibration (Fin 256) ℝ ℝ :=
    ⟨fun x ↦ gaussianReal (x.val : ℝ) 1, id, measurable_id, probTvDist, 1, zero_le_one, 0, le_rfl⟩
  exact ⟨href.1, href.2, ⟨S⟩, ⟨cal, probTvDist_nonneg _ _⟩⟩

end FiniteStateRefinement

/-! ### Finite-State Gaussian Power Case Study and KL / Total-Variation Bridges -/

section GaussianPowerCaseStudy

/-- Bonferroni sample-mean concentration radius `σ * √(2 * log(4 * m / δ) / n)` for `2 * m`
sample means across `m` tested pairs at family error level `δ`. -/
noncomputable def bonferroniRadius (σ : ℝ) (n m : ℕ) (δ : ℝ) : ℝ :=
  σ * √(2 * Real.log (4 * (m : ℝ) / δ) / (n : ℝ))
/-- Definitional unfolding of `bonferroniRadius`. -/
theorem bonferroniRadius_def (σ : ℝ) (n m : ℕ) (δ : ℝ) :
    bonferroniRadius σ n m δ = σ * √(2 * Real.log (4 * (m : ℝ) / δ) / (n : ℝ)) := by rfl

/-- Simultaneous lower confidence bound on mean displacement
`Δ_lower = max 0 (|μ̂₁ - μ̂₂| - 2 * bonferroniRadius σ n m δ)`. -/
noncomputable def deltaLower (μ_hat₁ μ_hat₂ σ : ℝ) (n m : ℕ) (δ : ℝ) : ℝ :=
  max 0 (|μ_hat₁ - μ_hat₂| - 2 * bonferroniRadius σ n m δ)
/-- Definitional unfolding of `deltaLower`. -/
theorem deltaLower_def (μ_hat₁ μ_hat₂ σ : ℝ) (n m : ℕ) (δ : ℝ) :
    deltaLower μ_hat₁ μ_hat₂ σ n m δ =
      max 0 (|μ_hat₁ - μ_hat₂| - 2 * bonferroniRadius σ n m δ) := by rfl
/-- `deltaLower` is always nonnegative. -/
theorem deltaLower_nonneg (μ_hat₁ μ_hat₂ σ : ℝ) (n m : ℕ) (δ : ℝ) :
    0 ≤ deltaLower μ_hat₁ μ_hat₂ σ n m δ := le_max_left 0 _

/-- Lower-confidence profiled boundary functional `B_prof_lower = Δ_lower^2 / (2 * σ^2)`. -/
noncomputable def bProfLower (μ_hat₁ μ_hat₂ σ : ℝ) (n m : ℕ) (δ : ℝ) : ℝ :=
  (deltaLower μ_hat₁ μ_hat₂ σ n m δ) ^ 2 / (2 * σ ^ 2)
/-- Definitional unfolding of `bProfLower`. -/
theorem bProfLower_def (μ_hat₁ μ_hat₂ σ : ℝ) (n m : ℕ) (δ : ℝ) :
    bProfLower μ_hat₁ μ_hat₂ σ n m δ = (deltaLower μ_hat₁ μ_hat₂ σ n m δ) ^ 2 / (2 * σ ^ 2) := by
  rfl

/-- True profiled Gaussian boundary functional `B_prof(μ₁, μ₂) = (μ₁ - μ₂)^2 / (2 * σ^2)`. -/
noncomputable def gaussianBProf (μ₁ μ₂ σ : ℝ) : ℝ := (μ₁ - μ₂) ^ 2 / (2 * σ ^ 2)
/-- Definitional unfolding of `gaussianBProf`. -/
theorem gaussianBProf_def (μ₁ μ₂ σ : ℝ) :
    gaussianBProf μ₁ μ₂ σ = (μ₁ - μ₂) ^ 2 / (2 * σ ^ 2) := by rfl

/-- Exact identity connecting `gaussianBProf` to equal-variance Gaussian Kullback-Leibler
divergence `klDiv (gaussianReal μ₁ v) (gaussianReal μ₂ v)` for `σ ≠ 0`. -/
theorem gaussianBProf_eq_toReal_klDiv {μ₁ μ₂ σ : ℝ} (hσ : σ ≠ 0) :
    gaussianBProf μ₁ μ₂ σ =
      (klDiv (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))).toReal := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
    fun h0 ↦ hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  rw [gaussianBProf_def, toReal_klDiv_gaussianReal_same_var μ₁ μ₂ hv]; rfl

/-- Pinsker upper bound on single-sample Gaussian total variation via `gaussianBProf` (`σ ≠ 0`):
`probTvDist N(μ₁, σ^2) N(μ₂, σ^2) ≤ √(gaussianBProf μ₁ μ₂ σ / 2)`. -/
theorem probTvDist_gaussianReal_le_sqrt_half_gaussianBProf {μ₁ μ₂ σ : ℝ} (hσ : σ ≠ 0) :
    probTvDist (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ≤
      √(gaussianBProf μ₁ μ₂ σ / 2) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
    fun h0 ↦ hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  rw [gaussianBProf_eq_toReal_klDiv hσ]
  exact probTvDist_le_sqrt_half_klDiv (klDiv_gaussianReal_ne_top hv hv)

/-- Optimal `n`-sample equal-variance Gaussian distinguishing advantage
`Adv_n = 2 * Φ(√(n * B_prof / 2)) - 1`. -/
noncomputable def gaussianAdvN (n : ℕ) (B : ℝ) : ℝ :=
  2 * cdf (gaussianReal 0 1) √((n : ℝ) * B / 2) - 1
/-- Definitional unfolding of `gaussianAdvN`. -/
theorem gaussianAdvN_def (n : ℕ) (B : ℝ) :
    gaussianAdvN n B = 2 * cdf (gaussianReal 0 1) √((n : ℝ) * B / 2) - 1 := by rfl

/-- `gaussianAdvN` is monotone in `B`. -/
theorem gaussianAdvN_mono {n : ℕ} {B₁ B₂ : ℝ} (h : B₁ ≤ B₂) :
    gaussianAdvN n B₁ ≤ gaussianAdvN n B₂ := by
  rw [gaussianAdvN_def, gaussianAdvN_def]
  have hsq : √((n : ℝ) * B₁ / 2) ≤ √((n : ℝ) * B₂ / 2) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)) zero_le_two)
  linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hsq]

/-- **Exact `n`-sample i.i.d. Gaussian total-variation formula**: for `n : ℕ`, means `μ₁, μ₂`,
and `σ > 0`, `probTvDist` between `n` i.i.d. samples from `N(μ₁, σ^2)` and `N(μ₂, σ^2)` equals
`gaussianAdvN n (gaussianBProf μ₁ μ₂ σ)`. -/
theorem probTvDist_pi_gaussianReal_eq_gaussianAdvN (n : ℕ) (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    probTvDist (Measure.pi fun _ : Fin n ↦ gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (Measure.pi fun _ : Fin n ↦ gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
      gaussianAdvN n (gaussianBProf μ₁ μ₂ σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h0 ↦ by linarith [sq_eq_zero_iff.mp (congrArg NNReal.toReal h0)]
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsame : (Measure.pi fun _ : Fin 0 ↦ gaussianReal μ₁ v) =
        (Measure.pi fun _ : Fin 0 ↦ gaussianReal μ₂ v) := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [hsame, probTvDist_self, gaussianAdvN_def]
    simp [TauCeti.Probability.cdf_gaussianReal_self]
  have hwd : ∀ μ : ℝ, (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal μ v (x i))) := fun μ ↦ by
    have h1 : gaussianReal μ v =
        volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal μ v t)) := by
      rw [gaussianReal_of_var_ne_zero μ hv, gaussianPDF_def]
    have _ : IsProbabilityMeasure
        (volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal μ v t))) :=
      h1 ▸ inferInstance
    conv_lhs => rw [show (fun _ : Fin n ↦ gaussianReal μ v) =
      fun _ : Fin n ↦ volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal μ v t)) from
      funext fun _ ↦ h1]
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ ↦ (measurable_gaussianPDFReal μ v).ennreal_ofReal)]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg μ v (x i)).symm)
  let ρ := Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
  let f₁ : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i : Fin n, gaussianPDFReal μ₁ v (x i)
  let f₂ : (Fin n → ℝ) → ℝ := fun x ↦ ∏ i : Fin n, gaussianPDFReal μ₂ v (x i)
  have hf_meas : ∀ μ : ℝ, Measurable (fun x : Fin n → ℝ ↦ ∏ i, gaussianPDFReal μ v (x i)) :=
    fun μ ↦ Finset.measurable_prod _ fun i _ ↦
      (measurable_gaussianPDFReal μ v).comp (measurable_pi_apply i)
  have hf_nn : ∀ (μ : ℝ) (x : Fin n → ℝ), 0 ≤ ∏ i, gaussianPDFReal μ v (x i) :=
    fun μ x ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg μ v (x i)
  have hf_int : ∀ μ : ℝ, Integrable (fun x : Fin n → ℝ ↦ ∏ i, gaussianPDFReal μ v (x i)) ρ :=
    fun μ ↦ Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal μ v
  have hf_one : ∀ μ : ℝ, (∫ x : Fin n → ℝ, (∏ i, gaussianPDFReal μ v (x i)) ∂ρ) = 1 := fun μ ↦ by
    rw [integral_fintype_prod_eq_prod]; simp [integral_gaussianPDFReal_eq_one μ hv]
  rw [hwd μ₁, hwd μ₂, probTvDist_withDensity_eq_integral_posPart ρ (hf_meas μ₁) (hf_meas μ₂)
      (hf_nn μ₁) (hf_nn μ₂) (hf_int μ₁) (hf_int μ₂) (hf_one μ₁) (hf_one μ₂)]
  let L : (Fin n → ℝ) → ℝ := fun x ↦
    ∑ i : Fin n, ((μ₂ - μ₁) / σ ^ 2 * x i + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2))
  have hratio : ∀ x : Fin n → ℝ, f₂ x = f₁ x * Real.exp (L x) := fun x ↦ by
    have hcoord : ∀ i : Fin n, gaussianPDFReal μ₂ v (x i) = gaussianPDFReal μ₁ v (x i) *
        Real.exp ((μ₂ - μ₁) / σ ^ 2 * x i + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2)) := fun i ↦ by
      have hexp : -(x i - μ₂) ^ 2 / (2 * σ ^ 2) = -(x i - μ₁) ^ 2 / (2 * σ ^ 2) +
          ((μ₂ - μ₁) / σ ^ 2 * x i + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2)) := by
        field_simp [hσ.ne']; ring
      rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
      rw [hv_coe, hexp, Real.exp_add, ← mul_assoc]
    dsimp only [f₁, f₂, L]; simp_rw [hcoord, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hint_eq : (∫ x, max (f₁ x - f₂ x) 0 ∂ρ) = ∫ x, f₁ x * max 0 (1 - Real.exp (L x)) ∂ρ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [show f₁ x - f₂ x = f₁ x * (1 - Real.exp (L x)) by rw [hratio x]; ring,
        max_comm, mul_max_of_nonneg _ _ (hf_nn μ₁ x), mul_zero])
  let P₁ := Measure.pi fun _ : Fin n ↦ gaussianReal μ₁ v
  have hint_P₁ : (∫ x, f₁ x * max 0 (1 - Real.exp (L x)) ∂ρ) =
      ∫ x, max 0 (1 - Real.exp (L x)) ∂P₁ := by
    rw [show P₁ = ρ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) from hwd μ₁,
      integral_withDensity_eq_integral_toReal_smul (hf_meas μ₁).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn μ₁ x)])
  rw [hint_eq, hint_P₁]
  let s : ℝ := √(n : ℝ) * |μ₁ - μ₂| / σ
  have hs_nn : 0 ≤ s := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hσ.le
  have hs_sq : s ^ 2 = (n : ℝ) * (μ₁ - μ₂) ^ 2 / σ ^ 2 := by
    dsimp only [s]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]
  have hLaw_L : HasLaw L (gaussianReal (-(s ^ 2 / 2)) (NNReal.mk (s ^ 2) (sq_nonneg s))) P₁ := by
    have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) P₁ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hcoord_law : ∀ i : Fin n,
        HasLaw (fun x : Fin n → ℝ ↦
          (μ₂ - μ₁) / σ ^ 2 * x i + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2))
          (gaussianReal (-(μ₁ - μ₂) ^ 2 / (2 * σ ^ 2))
            (NNReal.mk (((μ₂ - μ₁) / σ) ^ 2) (sq_nonneg _))) P₁ := fun i ↦ by
      have heval : HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal μ₁ v) P₁ :=
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
      have haff : Measurable (fun t : ℝ ↦
          (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2) + (μ₂ - μ₁) / σ ^ 2 * t) := by fun_prop
      refine ⟨(by fun_prop : Measurable _).aemeasurable, ?_⟩
      have hfn : (fun x : Fin n → ℝ ↦
          (μ₂ - μ₁) / σ ^ 2 * x i + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2)) =
          (fun t : ℝ ↦ (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2) + (μ₂ - μ₁) / σ ^ 2 * t) ∘
            (fun x : Fin n → ℝ ↦ x i) := by ext x; simp [add_comm]
      rw [hfn, ← Measure.map_map haff (measurable_pi_apply i), heval.map_eq,
        TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · field_simp [hσ.ne']; ring
      · apply Subtype.ext; change ((μ₂ - μ₁) / σ ^ 2) ^ 2 * σ ^ 2 = ((μ₂ - μ₁) / σ) ^ 2
        field_simp [hσ.ne']
    have hind_aff : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦
        (μ₂ - μ₁) / σ ^ 2 * x i + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2)) P₁ :=
      hind.comp (fun _ t ↦ (μ₂ - μ₁) / σ ^ 2 * t + (μ₁ ^ 2 - μ₂ ^ 2) / (2 * σ ^ 2))
        fun _ ↦ by fun_prop
    have hsum :=
      PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_gaussianReal hind_aff hcoord_law
    have hmean_eq : (∑ _i : Fin n, -(μ₁ - μ₂) ^ 2 / (2 * σ ^ 2)) = -(s ^ 2 / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs_sq]
      field_simp [hσ.ne']
    have hvar_eq : (∑ _i : Fin n, NNReal.mk (((μ₂ - μ₁) / σ) ^ 2) (sq_nonneg _)) =
        NNReal.mk (s ^ 2) (sq_nonneg s) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply Subtype.ext; change (n : ℝ) * ((μ₂ - μ₁) / σ) ^ 2 = s ^ 2
      rw [hs_sq]; field_simp [hσ.ne']; ring
    rw [hmean_eq, hvar_eq] at hsum; exact hsum
  have hint_map :
      (∫ x, max 0 (1 - Real.exp (L x)) ∂P₁) = 2 * cdf (gaussianReal 0 1) (s / 2) - 1 :=
    (by rw [← hLaw_L.map_eq, integral_map hLaw_L.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))] :
      (∫ x, max 0 (1 - Real.exp (L x)) ∂P₁) = ∫ y, max 0 (1 - Real.exp y) ∂(gaussianReal
        (-(s ^ 2 / 2)) (NNReal.mk (s ^ 2) (sq_nonneg s)))).trans
      (integral_max_zero_one_sub_exp_gaussianReal_shifted hs_nn)
  rw [hint_map, gaussianAdvN_def, gaussianBProf_def]
  have h1 : (n : ℝ) * ((μ₁ - μ₂) ^ 2 / (2 * σ ^ 2)) / 2 = (s / 2) ^ 2 := by
    rw [show (s / 2) ^ 2 = s ^ 2 / 4 by ring, hs_sq]; field_simp [hσ.ne']; ring
  rw [h1, Real.sqrt_sq (by positivity)]

/-- Sample-mean total-variation identity: for `n > 0` and `σ > 0`, `probTvDist` between
`N(μ₁, σ^2 / n)` and `N(μ₂, σ^2 / n)` equals `gaussianAdvN n (gaussianBProf μ₁ μ₂ σ)`. -/
theorem probTvDist_sampleMean_gaussianReal_eq_gaussianAdvN {n : ℕ} (hn : 0 < n)
    (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    probTvDist (gaussianReal μ₁ (NNReal.mk ((σ / √(n : ℝ)) ^ 2) (sq_nonneg _)))
        (gaussianReal μ₂ (NNReal.mk ((σ / √(n : ℝ)) ^ 2) (sq_nonneg _))) =
      gaussianAdvN n (gaussianBProf μ₁ μ₂ σ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσn : 0 < σ / √(n : ℝ) := div_pos hσ (Real.sqrt_pos.mpr hn_pos)
  let vn : ℝ≥0 := NNReal.mk ((σ / √(n : ℝ)) ^ 2) (sq_nonneg _)
  have h1 := probTvDist_pi_gaussianReal_eq_gaussianAdvN 1 μ₁ μ₂ hσn
  have htv : probTvDist (gaussianReal μ₁ vn) (gaussianReal μ₂ vn) =
      probTvDist (Measure.pi fun _ : Fin 1 ↦ gaussianReal μ₁ vn)
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal μ₂ vn) := by
    conv_lhs => rw [← (measurePreserving_funUnique (gaussianReal μ₁ vn) (Fin 1)).map_eq,
      ← (measurePreserving_funUnique (gaussianReal μ₂ vn) (Fin 1)).map_eq]
    exact probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.funUnique (Fin 1) ℝ) _ _
  rw [htv, h1, gaussianAdvN_def, gaussianAdvN_def, gaussianBProf_def, gaussianBProf_def]
  congr 2; congr 1
  rw [Nat.cast_one, one_mul, div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne', hσ.ne']

/-- Profiled Gaussian power observer `L_j = α * HW(S_j) + N_j`, `N_j ~ N(0, σ^2)`. -/
@[expose] noncomputable def gaussianPowerObserver {X Tr : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] (T : X → Tr) (hT : Measurable T) (hw : X → ℝ) (hhw : Measurable hw)
    (α σ : ℝ) : ObserverChannel X :=
  additiveFeatureObserver (C := Unit) T hT (fun x ↦ α * hw x) (measurable_const.mul hhw)
    (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
/-- Definitional unfolding of `gaussianPowerObserver`. -/
theorem gaussianPowerObserver_def {X Tr : Type*} [MeasurableSpace X] [MeasurableSpace Tr]
    (T : X → Tr) (hT : Measurable T) (hw : X → ℝ) (hhw : Measurable hw) (α σ : ℝ) :
    gaussianPowerObserver T hT hw hhw α σ =
      additiveFeatureObserver (C := Unit) T hT (fun x ↦ α * hw x) (measurable_const.mul hhw)
        (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by rfl
/-- Pointwise evaluation of `gaussianPowerObserver`. -/
@[simp, grind =] theorem gaussianPowerObserver_apply {X Tr : Type*} [MeasurableSpace X]
    [MeasurableSpace Tr] (T : X → Tr) (hT : Measurable T) (hw : X → ℝ) (hhw : Measurable hw)
    (α σ : ℝ) (x : X) :
    (gaussianPowerObserver T hT hw hhw α σ).kernel x =
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (fun z ↦ (T x, (Sum.inl (α * hw x + z) : ℝ ⊕ Unit))) :=
  additiveFeatureObserver_apply (C := Unit) T hT _ (measurable_const.mul hhw) _ x

/-- **Simultaneous Gaussian sample-mean lower-bound soundness**: for `m > 0` state pairs `s`
(`s.card ≤ m`), `n > 0` samples per state, `σ ≥ 0`, and `0 < δ ≤ 2`, with probability at least
`1 - δ`, simultaneously for all `p ∈ s`, `deltaLower ≤ |μ₁ - μ₂|`, `bProfLower ≤ gaussianBProf`,
`gaussianAdvN n bProfLower ≤ gaussianAdvN n gaussianBProf`, and `r_star < bProfLower` implies
`r_star < gaussianBProf`. -/
theorem simultaneous_gaussian_power_lower_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {m n : ℕ} (hm_card : s.card ≤ m)
    (hm_pos : 0 < m) (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ)
    (μ : ι → Bool → ℝ) {N : ι → Bool → Fin n → Ω → ℝ}
    (hindep : ∀ p ∈ s, ∀ b : Bool, iIndepFun (N p b) P)
    (hsubG : ∀ p ∈ s, ∀ (b : Bool) (i : Fin n),
      HasSubgaussianMGF (N p b i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (r_star : ℝ) :
    let μ_hat : ι → Bool → Ω → ℝ := fun p b ω ↦ μ p b + (∑ i : Fin n, N p b i ω) / (n : ℝ)
    let E : Set Ω := {ω | ∀ p ∈ s, ∀ b : Bool, |μ_hat p b ω - μ p b| ≤ bonferroniRadius σ n m δ}
    1 - δ ≤ P.real E ∧
    (∀ ω ∈ E, ∀ p ∈ s,
      deltaLower (μ_hat p false ω) (μ_hat p true ω) σ n m δ ≤ |μ p false - μ p true| ∧
      bProfLower (μ_hat p false ω) (μ_hat p true ω) σ n m δ ≤
        gaussianBProf (μ p false) (μ p true) σ ∧
      gaussianAdvN n (bProfLower (μ_hat p false ω) (μ_hat p true ω) σ n m δ) ≤
        gaussianAdvN n (gaussianBProf (μ p false) (μ p true) σ) ∧
      (r_star < bProfLower (μ_hat p false ω) (μ_hat p true ω) σ n m δ →
        r_star < gaussianBProf (μ p false) (μ p true) σ)) := by
  classical
  intro μ_hat E
  let s2 : Finset (ι × Bool) := s ×ˢ (Finset.univ : Finset Bool)
  have hs2_card : s2.card ≤ 2 * m := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    exact Nat.mul_le_mul_left 2 hm_card
  have hrad_eq : etaSimultaneous σ 0 (2 * m) n δ = bonferroniRadius σ n m δ := by
    rw [etaSimultaneous_def, bonferroniRadius_def, add_zero]
    have hcast : 2 * ((2 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
    rw [show 2 * σ ^ 2 * Real.log (2 * ((2 * m : ℕ) : ℝ) / δ) / (n : ℝ) =
      σ ^ 2 * (2 * Real.log (4 * (m : ℝ) / δ) / (n : ℝ)) by rw [hcast]; ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
  have hconc := simultaneous_subgaussian_calibration s2 hs2_card (Nat.mul_pos two_pos hm_pos) hn
    (μ_B := fun q : ι × Bool ↦ μ q.1 q.2) (B := fun q : ι × Bool ↦ μ q.1 q.2)
    (Δ_model := 0) (fun q _ ↦ by simp)
    (Z := fun q ↦ N q.1 q.2) (fun q hq ↦ hindep q.1 (Finset.mem_product.mp hq).1 q.2)
    (fun q hq i ↦ hsubG q.1 (Finset.mem_product.mp hq).1 q.2 i) hδ0 hδ2
  have hE_eq : ({ω : Ω | ∀ q ∈ s2,
      |μ q.1 q.2 + (∑ i : Fin n, N q.1 q.2 i ω) / (n : ℝ) - μ q.1 q.2| ≤
        etaSimultaneous σ 0 (2 * m) n δ}) = E := by
    ext ω; exact ⟨fun h p hp b ↦
      hrad_eq ▸ h (p, b) (Finset.mem_product.mpr ⟨hp, Finset.mem_univ b⟩),
      fun h q hq ↦ hrad_eq.symm ▸ h q.1 (Finset.mem_product.mp hq).1 q.2⟩
  rw [hE_eq] at hconc
  refine ⟨hconc, fun ω hω p hp ↦ ?_⟩
  have hf := hω p hp false; have ht := hω p hp true
  have hdiff : |μ_hat p false ω - μ_hat p true ω| - 2 * bonferroniRadius σ n m δ ≤
      |μ p false - μ p true| := by
    have hdecomp : μ_hat p false ω - μ_hat p true ω = (μ p false - μ p true) +
        ((μ_hat p false ω - μ p false) - (μ_hat p true ω - μ p true)) := by ring
    have htri1 := abs_add_le (μ p false - μ p true)
      ((μ_hat p false ω - μ p false) - (μ_hat p true ω - μ p true))
    have htri2 := abs_sub (μ_hat p false ω - μ p false) (μ_hat p true ω - μ p true)
    rw [← hdecomp] at htri1; linarith
  have hΔ_le :
      deltaLower (μ_hat p false ω) (μ_hat p true ω) σ n m δ ≤ |μ p false - μ p true| := by
    rw [deltaLower_def]; exact max_le (abs_nonneg _) hdiff
  have hB_le : bProfLower (μ_hat p false ω) (μ_hat p true ω) σ n m δ ≤
      gaussianBProf (μ p false) (μ p true) σ := by
    rw [bProfLower_def, gaussianBProf_def, ← sq_abs (μ p false - μ p true)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (deltaLower_nonneg _ _ σ n m δ) hΔ_le 2) (by positivity)
  exact ⟨hΔ_le, hB_le, gaussianAdvN_mono hB_le, fun hlt ↦ hlt.trans_le hB_le⟩

end GaussianPowerCaseStudy

/-! ### Synthetic Gaussian Side-Observer Benchmark (`Fin 256`) -/

section GaussianBenchmark

/-- Exact 8-bit Hamming weight `HW(x)` of a byte state `x : Fin 256`. -/
def hammingWeight8 (x : Fin 256) : ℕ :=
  (Finset.univ : Finset (Fin 8)).filter (fun k : Fin 8 ↦ x.val.testBit k.val) |>.card
/-- Definitional unfolding of `hammingWeight8`. -/
theorem hammingWeight8_def (x : Fin 256) :
    hammingWeight8 x =
      ((Finset.univ : Finset (Fin 8)).filter (fun k : Fin 8 ↦ x.val.testBit k.val)).card := by rfl

/-- Exact 8 transcript-equivalent byte pairs from the synthetic Gaussian side-observer benchmark:
`![(0x00, 0x0F), (0x03, 0x3C), (0x55, 0xAA), (0x11, 0x77),
   (0x07, 0xF0), (0x22, 0xEE), (0x5A, 0xA5), (0x18, 0xE7)]`. -/
def benchmarkPairs : Fin 8 → Fin 256 × Fin 256 :=
  ![(0, 15), (3, 60), (85, 170), (17, 119), (7, 240), (34, 238), (90, 165), (24, 231)]
/-- Definitional unfolding of `benchmarkPairs`. -/
theorem benchmarkPairs_def : benchmarkPairs =
    ![(0, 15), (3, 60), (85, 170), (17, 119), (7, 240), (34, 238), (90, 165), (24, 231)] := by rfl

/-- Sample count per representative in the Gaussian benchmark (`n = 240`). -/
def benchmarkN : ℕ := 240
/-- Noise standard deviation in the Gaussian benchmark (`σ = 1`). -/
def benchmarkSigma : ℝ := 1
/-- Leakage scale in the Gaussian benchmark (`α = 0.28 = 7 / 25`). -/
noncomputable def benchmarkAlpha : ℝ := 7 / 25
/-- Family-wise error rate in the Gaussian benchmark (`δ = 0.05 = 1 / 20`). -/
noncomputable def benchmarkDelta : ℝ := 1 / 20
/-- Constant public transcript map `T_bench : Fin 256 → Unit`. -/
@[expose] def benchmarkTranscript : Fin 256 → Unit := fun _ ↦ ()
/-- Public transcript observer `π_tr` on `Fin 256` for the synthetic benchmark. -/
@[expose] noncomputable def benchmarkTranscriptObserver : ObserverChannel (Fin 256) :=
  transcriptObserver (C := Unit) benchmarkTranscript measurable_const
/-- Transcript total-variation distance `d_{Π_tr}(x, x')` on `Fin 256`. -/
noncomputable def transcriptTv (x x' : Fin 256) : ℝ :=
  observerDist {benchmarkTranscriptObserver} x x'
/-- Definitional unfolding of `transcriptTv`. -/
theorem transcriptTv_def (x x' : Fin 256) :
    transcriptTv x x' = observerDist {benchmarkTranscriptObserver} x x' := by rfl

/-- All byte states in `Fin 256` have `transcriptTv x x' = 0` (`max d_{Π_tr} = 0`). -/
@[simp, grind =] theorem transcriptTv_eq_zero (x x' : Fin 256) : transcriptTv x x' = 0 := by
  have hmk : IsMarkovObserverClass
      ({benchmarkTranscriptObserver} : Set (ObserverChannel (Fin 256))) := by
    rw [isMarkovObserverClass_iff]; intro obs hobs
    rw [Set.mem_singleton_iff.mp hobs, benchmarkTranscriptObserver, transcriptObserver_def]
    infer_instance
  have heq : ObsEquiv {benchmarkTranscriptObserver} x x' := by
    rw [benchmarkTranscriptObserver, transcriptObserver_def]
    exact obsEquiv_detObserver_of_eq _ rfl
  exact le_antisymm ((obsEquiv_iff_observerDist_le_zero hmk x x').mp heq)
    (observerDist_nonneg _ x x')

/-- Maximum transcript total-variation distance across all 8 benchmark pairs is `0`. -/
theorem max_benchmark_transcriptTv_eq_zero (i : Fin 8) :
    transcriptTv (benchmarkPairs i).1 (benchmarkPairs i).2 = 0 := transcriptTv_eq_zero _ _

/-- Exact Hamming weights of all left and right states in `benchmarkPairs`:
`[(0, 4), (2, 4), (4, 4), (2, 6), (3, 4), (2, 6), (4, 4), (2, 6)]`. -/
theorem benchmarkPairs_hammingWeight :
    (fun i : Fin 8 ↦ (hammingWeight8 (benchmarkPairs i).1, hammingWeight8 (benchmarkPairs i).2)) =
      ![(0, 4), (2, 4), (4, 4), (2, 6), (3, 4), (2, 6), (4, 4), (2, 6)] := by
  funext i; fin_cases i <;> decide

/-- True leakage mean `μ_x = α * HW(x)` for byte state `x : Fin 256` in the benchmark. -/
noncomputable def benchmarkMean (x : Fin 256) : ℝ := benchmarkAlpha * (hammingWeight8 x : ℝ)
/-- Definitional unfolding of `benchmarkMean`. -/
theorem benchmarkMean_def (x : Fin 256) :
    benchmarkMean x = benchmarkAlpha * (hammingWeight8 x : ℝ) := by rfl

/-- True profiled boundary gap `B_prof(x, x') = (μ_x - μ_{x'})^2 / (2 * σ^2)` for pair `i`. -/
noncomputable def trueBoundaryGap (i : Fin 8) : ℝ :=
  gaussianBProf (benchmarkMean (benchmarkPairs i).1) (benchmarkMean (benchmarkPairs i).2)
    benchmarkSigma
/-- Definitional unfolding of `trueBoundaryGap`. -/
theorem trueBoundaryGap_def (i : Fin 8) :
    trueBoundaryGap i =
      gaussianBProf (benchmarkMean (benchmarkPairs i).1) (benchmarkMean (benchmarkPairs i).2)
        benchmarkSigma := by rfl

/-- Exact rational values of `trueBoundaryGap` across all 8 benchmark pairs:
`392 / 625`, `98 / 625`, `0`, `392 / 625`, `49 / 1250`, `392 / 625`, `0`, and `392 / 625`. -/
theorem trueBoundaryGap_values :
    trueBoundaryGap 0 = 392 / 625 ∧ trueBoundaryGap 1 = 98 / 625 ∧
    trueBoundaryGap 2 = 0 ∧ trueBoundaryGap 3 = 392 / 625 ∧
    trueBoundaryGap 4 = 49 / 1250 ∧ trueBoundaryGap 5 = 392 / 625 ∧
    trueBoundaryGap 6 = 0 ∧ trueBoundaryGap 7 = 392 / 625 := by
  have hhw := congrFun benchmarkPairs_hammingWeight
  have h0 := Prod.mk.inj (hhw 0); have h1 := Prod.mk.inj (hhw 1)
  have h2 := Prod.mk.inj (hhw 2); have h3 := Prod.mk.inj (hhw 3)
  have h4 := Prod.mk.inj (hhw 4); have h5 := Prod.mk.inj (hhw 5)
  have h6 := Prod.mk.inj (hhw 6); have h7 := Prod.mk.inj (hhw 7)
  simp only [trueBoundaryGap_def, gaussianBProf_def, benchmarkMean_def, benchmarkAlpha,
    benchmarkSigma, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2]; norm_num

/-- Sorted vector of the 8 `trueBoundaryGap` values in nondecreasing order witnessed by the
explicit permutation `![2, 6, 4, 1, 0, 3, 5, 7]` of `Fin 8`, with exact median `49 / 125 = 0.392`.
-/
theorem benchmark_median_trueBoundaryGap :
    let perm : Fin 8 ≃ Fin 8 :=
      { toFun := ![2, 6, 4, 1, 0, 3, 5, 7], invFun := ![4, 3, 0, 5, 2, 6, 1, 7]
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun i ↦ by fin_cases i <;> decide }
    let sorted : Fin 8 → ℝ := fun k ↦ trueBoundaryGap (perm k)
    Monotone sorted ∧ (sorted 3 + sorted 4) / 2 = 49 / 125 := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := trueBoundaryGap_values
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  · change (trueBoundaryGap 1 + trueBoundaryGap 0) / 2 = 49 / 125; rw [g1, g0]; norm_num

/-- Tight numerical enclosure for `bonferroniRadius 1 240 8 (1 / 20) = √(log 640 / 120)` in
`(0.23, 0.235)`, proved from `exp_one_gt_d9`, `exp_one_lt_d9`, and `Real.add_one_le_exp`. -/
theorem benchmark_bonferroniRadius_bounds :
    (23 / 100 : ℝ) < bonferroniRadius benchmarkSigma benchmarkN 8 benchmarkDelta ∧
    bonferroniRadius benchmarkSigma benchmarkN 8 benchmarkDelta < (47 / 200 : ℝ) := by
  rw [bonferroniRadius_def, benchmarkSigma, benchmarkN, benchmarkDelta]
  rw [show 4 * ((8 : ℕ) : ℝ) / (1 / 20 : ℝ) = 640 by norm_num,
    show ((240 : ℕ) : ℝ) = 240 by norm_num, one_mul]
  have hexp_lo : Real.exp (638 / 100 : ℝ) < 640 := by
    rw [show (638 / 100 : ℝ) = (6 : ℕ) * (1 : ℝ) + (19 / 100 : ℝ) + (19 / 100 : ℝ) by norm_num,
      Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    have he6 : (Real.exp 1) ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
    have hr : Real.exp (19 / 100 : ℝ) ≤ (100 / 81 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(19 / 100 : ℝ)))
        (Real.exp_pos (19 / 100 : ℝ)).le
      rw [mul_add, mul_one, ← Real.exp_add,
        show (19 / 100 : ℝ) + -(19 / 100 : ℝ) = 0 by ring, Real.exp_zero] at hmul; linarith
    have hr2 : Real.exp (19 / 100 : ℝ) * Real.exp (19 / 100 : ℝ) ≤ (100 / 81) * (100 / 81) :=
      mul_le_mul hr hr (Real.exp_pos _).le (by norm_num)
    rw [mul_assoc]
    exact lt_of_le_of_lt
      (mul_le_mul he6.le hr2 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (by norm_num))
      (by norm_num)
  have hlog_gt : (638 / 100 : ℝ) < Real.log 640 :=
    (Real.log_exp (638 / 100 : ℝ)) ▸ Real.log_lt_log (Real.exp_pos _) hexp_lo
  have hexp_hi : (640 : ℝ) < Real.exp (661 / 100 : ℝ) := by
    rw [show (661 / 100 : ℝ) = (6 : ℕ) * (1 : ℝ) + (61 / 100 : ℝ) by norm_num,
      Real.exp_add, Real.exp_nat_mul]
    have he6 : (2.7182818283 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by decide)
    have hr : (161 / 100 : ℝ) ≤ Real.exp (61 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (61 / 100 : ℝ)]
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul he6.le hr (by norm_num) (pow_nonneg (Real.exp_pos 1).le 6))
  have hlog_lt : Real.log 640 < (661 / 100 : ℝ) :=
    (Real.log_exp (661 / 100 : ℝ)) ▸ Real.log_lt_log (by norm_num) hexp_hi
  exact ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 100)) ▸
      Real.sqrt_lt_sqrt (by norm_num) (by linarith),
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 200)) ▸
      Real.sqrt_lt_sqrt (by positivity) (by linarith)⟩

/-- Exact rational entries matching the empirical sample-mean differences `empirical_delta_mu`
recorded in the synthetic benchmark ledger (seed `1729`) up to `10⁻⁶`. -/
def benchmarkRecordedEmpDelta : Fin 8 → ℚ :=
  ![1285334 / 1000000, 680932 / 1000000, -24398 / 1000000, 1046186 / 1000000,
    126762 / 1000000, 1006590 / 1000000, 66726 / 1000000, 1078363 / 1000000]

/-- **5-of-8 separation after simultaneous Bonferroni correction**: for any empirical mean-gap
vector `empDelta` within `10⁻³` of `benchmarkRecordedEmpDelta`, pairs `{0, 1, 3, 5, 7}` satisfy
`0 < bProfLower`, whereas `{2, 4, 6}` satisfy `bProfLower = 0`, yielding `5` separated pairs. -/
theorem benchmark_separated_pairs_eq_five (empDelta : Fin 8 → ℝ)
    (hemp : ∀ i : Fin 8, |empDelta i - (benchmarkRecordedEmpDelta i : ℝ)| ≤ 1 / 1000) :
    let sep : Finset (Fin 8) :=
      (Finset.univ : Finset (Fin 8)).filter
        (fun i ↦ 0 < bProfLower (empDelta i) 0 benchmarkSigma benchmarkN 8 benchmarkDelta)
    sep = ({0, 1, 3, 5, 7} : Finset (Fin 8)) ∧ sep.card = 5 := by
  obtain ⟨hrad_lo, hrad_hi⟩ := benchmark_bonferroniRadius_bounds
  intro sep
  have hsep_iff : ∀ i : Fin 8, i ∈ sep ↔
      2 * bonferroniRadius benchmarkSigma benchmarkN 8 benchmarkDelta < |empDelta i| := fun i ↦ by
    simp only [sep, Finset.mem_filter, Finset.mem_univ, true_and, bProfLower_def,
      benchmarkSigma, deltaLower_def, sub_zero]
    refine ⟨fun hpos ↦ ?_, fun hgt ↦ ?_⟩
    · by_contra hle
      rw [max_eq_left (by linarith [not_lt.mp hle] :
        |empDelta i| - 2 * bonferroniRadius 1 benchmarkN 8 benchmarkDelta ≤ 0)] at hpos
      norm_num at hpos
    · have hpos : 0 < max 0 (|empDelta i| - 2 * bonferroniRadius 1 benchmarkN 8 benchmarkDelta) :=
        lt_max_of_lt_right (sub_pos.mpr hgt)
      positivity
  have hhi : ∀ i : Fin 8, (48 / 100 : ℝ) < (benchmarkRecordedEmpDelta i : ℝ) → i ∈ sep :=
    fun i hgt ↦ by rw [hsep_iff]; linarith [(abs_le.mp (hemp i)).1, le_abs_self (empDelta i)]
  have hlo : ∀ i : Fin 8, |(benchmarkRecordedEmpDelta i : ℝ)| < (45 / 100 : ℝ) → i ∉ sep :=
    fun i hlt hmem ↦ by
      rw [hsep_iff] at hmem; have hi := abs_le.mp (hemp i); have hq' := abs_lt.mp hlt
      linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |empDelta i| ≤ 451 / 1000)]
  have hmem : sep = ({0, 1, 3, 5, 7} : Finset (Fin 8)) := by
    ext i; fin_cases i
    · exact iff_of_true (hhi 0 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_true (hhi 1 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_false (hlo 2 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_true (hhi 3 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_false (hlo 4 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_true (hhi 5 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_false (hlo 6 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
    · exact iff_of_true (hhi 7 (by norm_num [benchmarkRecordedEmpDelta])) (by decide)
  exact ⟨hmem, by rw [hmem]; decide⟩

/-- **Simultaneous concentration lower-bound validity for the 8-pair `Fin 256` benchmark**: on the
canonical product space of `8 × 2 × 240` independent standard normal draws, with probability at
least `19 / 20`, every pair `i : Fin 8` satisfies `bProfLower ≤ trueBoundaryGap i`,
`gaussianAdvN 240 bProfLower ≤ probTvDist` of the `240`-sample Gaussian laws, and `0 < bProfLower`
rules out the equal-weight pairs `2` and `6`. -/
theorem benchmark_simultaneous_concentration_validity :
    let Ω := Fin 8 → Bool → Fin 240 → ℝ
    let P : Measure Ω := Measure.pi fun _ : Fin 8 ↦
      Measure.pi fun _ : Bool ↦ Measure.pi fun _ : Fin 240 ↦ gaussianReal 0 1
    let μ_pair : Fin 8 → Bool → ℝ := fun i b ↦
      if b then benchmarkMean (benchmarkPairs i).2 else benchmarkMean (benchmarkPairs i).1
    let μ_hat : Fin 8 → Bool → Ω → ℝ := fun i b ω ↦
      μ_pair i b + (∑ k : Fin 240, ω i b k) / (240 : ℝ)
    let E : Set Ω := {ω | ∀ i : Fin 8, ∀ b : Bool,
      |μ_hat i b ω - μ_pair i b| ≤ bonferroniRadius benchmarkSigma benchmarkN 8 benchmarkDelta}
    (19 / 20 : ℝ) ≤ P.real E ∧
    (∀ ω ∈ E, ∀ i : Fin 8,
      let b_lo := bProfLower (μ_hat i false ω) (μ_hat i true ω)
        benchmarkSigma benchmarkN 8 benchmarkDelta
      b_lo ≤ trueBoundaryGap i ∧
      gaussianAdvN benchmarkN b_lo ≤
        probTvDist (Measure.pi fun _ : Fin benchmarkN ↦
            gaussianReal (benchmarkMean (benchmarkPairs i).1) 1)
          (Measure.pi fun _ : Fin benchmarkN ↦
            gaussianReal (benchmarkMean (benchmarkPairs i).2) 1) ∧
      (0 < b_lo → i ≠ 2 ∧ i ≠ 6)) := by
  intro Ω P μ_pair μ_hat E
  have hmp_slice : ∀ (i : Fin 8) (b : Bool), MeasurePreserving (fun ω : Ω ↦ ω i b) P
      (Measure.pi fun _ : Fin 240 ↦ gaussianReal 0 1) := fun i b ↦
    (measurePreserving_eval (fun _ : Bool ↦ Measure.pi fun _ : Fin 240 ↦ gaussianReal 0 1) b).comp
      (measurePreserving_eval (fun _ : Fin 8 ↦ Measure.pi fun _ : Bool ↦
        Measure.pi fun _ : Fin 240 ↦ gaussianReal 0 1) i)
  have hmp_coord : ∀ (i : Fin 8) (b : Bool) (k : Fin 240),
      MeasurePreserving (fun ω : Ω ↦ ω i b k) P (gaussianReal 0 1) := fun i b k ↦
    (measurePreserving_eval (fun _ : Fin 240 ↦ gaussianReal 0 1) k).comp (hmp_slice i b)
  have hindep : ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∀ b : Bool,
      iIndepFun (fun (k : Fin 240) (ω : Ω) ↦ ω i b k) P := fun i _ b ↦ by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hmp_coord i b k).measurable.aemeasurable)]
    exact (hmp_slice i b).map_eq.trans
      (congrArg Measure.pi (funext fun k ↦ (hmp_coord i b k).map_eq.symm))
  have hv1 : NNReal.mk (benchmarkSigma ^ 2) (sq_nonneg benchmarkSigma) = 1 :=
    Subtype.ext (by simp [benchmarkSigma])
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin 8)), ∀ (b : Bool) (k : Fin 240),
      HasSubgaussianMGF (fun ω : Ω ↦ ω i b k)
        (NNReal.mk (benchmarkSigma ^ 2) (sq_nonneg benchmarkSigma)) P := fun i _ b k ↦ by
    rw [hv1]
    exact (hasSubgaussianMGF_id_gaussianReal 1).congr_identDistrib
      ⟨aemeasurable_id, (hmp_coord i b k).measurable.aemeasurable,
        by rw [Measure.map_id', (hmp_coord i b k).map_eq]⟩
  have hmain := simultaneous_gaussian_power_lower_bound (Finset.univ : Finset (Fin 8))
    (m := 8) (n := 240) (by simp) (by decide) (by decide)
    (by simp [benchmarkSigma] : 0 ≤ benchmarkSigma) μ_pair hindep hsubG
    (by norm_num [benchmarkDelta] : 0 < benchmarkDelta)
    (by norm_num [benchmarkDelta] : benchmarkDelta ≤ 2) 0
  have hE_eq : ({ω : Ω | ∀ p ∈ (Finset.univ : Finset (Fin 8)), ∀ b : Bool,
      |μ_pair p b + (∑ k : Fin 240, ω p b k) / (240 : ℝ) - μ_pair p b| ≤
        bonferroniRadius benchmarkSigma 240 8 benchmarkDelta}) = E := by
    ext ω; exact ⟨fun h i b ↦ h i (Finset.mem_univ i) b, fun h i _ b ↦ h i b⟩
  refine ⟨by rw [show (19 / 20 : ℝ) = 1 - benchmarkDelta by norm_num [benchmarkDelta], ← hE_eq]
             exact hmain.1, fun ω hω i ↦ ?_⟩
  intro b_lo
  obtain ⟨_, hB_le, hadv_le, hpos_imp⟩ := hmain.2 ω (hE_eq.symm ▸ hω) i (Finset.mem_univ i)
  have hgap_eq : gaussianBProf (μ_pair i false) (μ_pair i true) benchmarkSigma =
      trueBoundaryGap i := by simp [μ_pair, trueBoundaryGap_def]
  have htv_eq : probTvDist
      (Measure.pi fun _ : Fin benchmarkN ↦ gaussianReal (benchmarkMean (benchmarkPairs i).1) 1)
      (Measure.pi fun _ : Fin benchmarkN ↦ gaussianReal (benchmarkMean (benchmarkPairs i).2) 1) =
      gaussianAdvN benchmarkN (trueBoundaryGap i) := by
    have hpi := probTvDist_pi_gaussianReal_eq_gaussianAdvN benchmarkN
      (benchmarkMean (benchmarkPairs i).1) (benchmarkMean (benchmarkPairs i).2)
      (by norm_num [benchmarkSigma] : 0 < benchmarkSigma)
    rw [hv1, ← trueBoundaryGap_def] at hpi; exact hpi
  obtain ⟨_, _, g2, _, _, _, g6, _⟩ := trueBoundaryGap_values
  refine ⟨hgap_eq ▸ hB_le, by rw [htv_eq, ← hgap_eq]; exact hadv_le, fun hb_pos ↦ ?_⟩
  have hgt0 : 0 < trueBoundaryGap i := hgap_eq ▸ hpos_imp hb_pos
  exact ⟨fun h2 ↦ by subst h2; linarith [g2], fun h6 ↦ by subst h6; linarith [g6]⟩

end GaussianBenchmark

end Papers.arxiv_2607_03610
