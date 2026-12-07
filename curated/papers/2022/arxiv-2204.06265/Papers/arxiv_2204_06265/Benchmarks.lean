module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2204_06265.MonteCarlo
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Benchmark Models and Performance Indicators (`arXiv:2204.06265`)

Formalization of the benchmark state-space dynamical systems, concrete product probability spaces,
regular measurement schedules, and filtering performance indicators from Aspeel, Gouverneur,
Jungers, and Macq (`arXiv:2204.06265v1`), proved under standard Lean axioms.

## Main declarations

- **Interval clipping**: `Papers.arxiv_2204_06265.clipReal`, `clipReal_def`, `clipReal_mem_Icc`,
  `clipReal_eq_self`, `continuous_clipReal`, `measurable_clipReal`.
- **Tumor motion model**: `tumorModelEvolution`, `tumorStandardEvolution`, `tumorAMin`,
  `tumorAMax`, `tumorBMin`, `tumorBMax`, `tumorOmegaMin`, `tumorOmegaMax`, `tumorDelta`,
  `tumorHorizon`, `tumorBudget`, `tumorModel_freq_const`, `tumorModel_state_mem_bounds`,
  `norm_tumorModel_targetSeq_le`, `memLp_tumorModel_targetSeq`, `TumorSampleSpace`,
  `tumorInitMeasure`, `tumorMeasure`, `isProbabilityMeasure_tumorMeasure`, `tumorInitState`,
  `tumorProcessNoise`, `tumorMeasNoise`, `memLp_tumorStandard_targetSeq`,
  `tumorModel_sp_le_online_le_offline`.
- **Nonlinear particle-filter benchmark**: `benchmarkEvolution`, `benchmarkMeasStd`,
  `benchmarkMeasStd_pos`, `continuous_benchmarkEvolution_transition`,
  `measurable_benchmarkEvolution_transition`, `BenchmarkSampleSpace`, `benchmarkMeasure`,
  `isProbabilityMeasure_benchmarkMeasure`, `benchmarkInitState`, `benchmarkProcessNoise`,
  `benchmarkMeasNoise`, `memLp_benchmarkModel_targetSeq`,
  `benchmarkModel_sp_le_online_le_offline`.
- **Regular schedule and performance indicators**: `regularSchedule`, `length_regularSchedule`,
  `isAdmissibleSchedule_regularSchedule`, `regularSchedule_tumorBenchmark`, `filteringMSE`,
  `filteringMSE_nonneg`, `filteringMSE_eq_zero_iff`, `integral_filteringMSE_filterEstimate_eq`,
  `filteringGain`, `filteringGain_self`, `filteringGain_pos_iff`, `filteringGain_neg_iff`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 3.1:
  - , , ,
    , : `clipReal`, `tumorModelEvolution`,
    `tumorAMin`–`tumorBudget`, `tumorModel_freq_const`, `tumorModel_state_mem_bounds`,
    `norm_tumorModel_targetSeq_le`, `memLp_tumorModel_targetSeq`, `tumorMeasure`,
    `tumorModel_sp_le_online_le_offline`.
  - , , , ,
    : `benchmarkEvolution`, `benchmarkMeasStd`, `benchmarkMeasStd_pos`,
    `benchmarkMeasure`, `memLp_benchmarkModel_targetSeq`,
    `benchmarkModel_sp_le_online_le_offline`.
  - , , :
    `regularSchedule`, `isAdmissibleSchedule_regularSchedule`, `regularSchedule_tumorBenchmark`,
    `filteringMSE`, `filteringGain`, `filteringGain_pos_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Interval clipping and tumor motion model -/

section TumorModel

/-- Real interval clipping $\mathrm{clip}(x, x_{\min}, x_{\max}) :=
\min(\max(x, x_{\min}), x_{\max})$. -/
def clipReal (x xMin xMax : ℝ) : ℝ := min (max x xMin) xMax

/-- Definitional formula for `clipReal`. -/
lemma clipReal_def (x xMin xMax : ℝ) : clipReal x xMin xMax = min (max x xMin) xMax := rfl

/-- When $x_{\min} \le x_{\max}$, `clipReal x xMin xMax` lies in $[x_{\min}, x_{\max}]$. -/
theorem clipReal_mem_Icc (x : ℝ) {xMin xMax : ℝ} (h : xMin ≤ xMax) :
    clipReal x xMin xMax ∈ Set.Icc xMin xMax :=
  ⟨le_min (le_max_right x xMin) h, min_le_right (max x xMin) xMax⟩

/-- On $[x_{\min}, x_{\max}]$, `clipReal` acts as the identity. -/
@[simp, grind =] theorem clipReal_eq_self {x xMin xMax : ℝ} (hx : x ∈ Set.Icc xMin xMax) :
    clipReal x xMin xMax = x := by
  rw [clipReal_def, max_eq_left hx.1, min_eq_left hx.2]

/-- Continuity of `clipReal` with fixed interval bounds. -/
theorem continuous_clipReal (xMin xMax : ℝ) : Continuous fun x ↦ clipReal x xMin xMax :=
  (continuous_id.max continuous_const).min continuous_const

/-- Borel measurability of `clipReal` with fixed interval bounds. -/
theorem measurable_clipReal (xMin xMax : ℝ) : Measurable fun x ↦ clipReal x xMin xMax :=
  (continuous_clipReal xMin xMax).measurable

/-- Nonlinear state-space dynamics for one-dimensional sinusoidal tumor motion with bounded-walk
amplitude and offset and constant oscillation frequency. -/
noncomputable def tumorModelEvolution (aMin aMax bMin bMax δ : ℝ) :
    StateSpaceEvolution (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) ℝ ℝ ℝ where
  transition _ x w :=
    WithLp.toLp 2 ![clipReal (x 0 + w 0) aMin aMax, clipReal (x 1 + w 1) bMin bMax, x 2]
  observation t x v := x 0 * Real.sin (x 2 * (t : ℝ) * δ) + x 1 + v
  targetMap t x := x 0 * Real.sin (x 2 * (t : ℝ) * δ) + x 1

/-- State transition formula of `tumorModelEvolution`. -/
@[simp, grind =] lemma tumorModelEvolution_transition (aMin aMax bMin bMax δ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 2)) :
    (tumorModelEvolution aMin aMax bMin bMax δ).transition t x w =
      WithLp.toLp 2 ![clipReal (x 0 + w 0) aMin aMax, clipReal (x 1 + w 1) bMin bMax, x 2] := rfl

/-- Noisy measurement formula of `tumorModelEvolution`. -/
@[simp, grind =] lemma tumorModelEvolution_observation (aMin aMax bMin bMax δ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    (tumorModelEvolution aMin aMax bMin bMax δ).observation t x v =
      x 0 * Real.sin (x 2 * (t : ℝ) * δ) + x 1 + v := rfl

/-- Target position formula of `tumorModelEvolution`. -/
@[simp, grind =] lemma tumorModelEvolution_targetMap (aMin aMax bMin bMax δ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (tumorModelEvolution aMin aMax bMin bMax δ).targetMap t x =
      x 0 * Real.sin (x 2 * (t : ℝ) * δ) + x 1 := rfl

/-- Continuity of the state transition map of `tumorModelEvolution`. -/
theorem continuous_tumorModelEvolution_transition (aMin aMax bMin bMax δ : ℝ) (t : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      (tumorModelEvolution aMin aMax bMin bMax δ).transition t p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_clipReal aMin aMax).comp
      (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).add
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
  · exact (continuous_clipReal bMin bMax).comp
      (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).add
        ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
  · exact (PiLp.continuous_apply 2 _ 2).comp continuous_fst

/-- Joint measurability of the state transition map of `tumorModelEvolution`. -/
theorem measurable_tumorModelEvolution_transition (aMin aMax bMin bMax δ : ℝ) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      (tumorModelEvolution aMin aMax bMin bMax δ).transition t p.1 p.2 :=
  (continuous_tumorModelEvolution_transition aMin aMax bMin bMax δ t).measurable

/-- Continuity of the target position map of `tumorModelEvolution`. -/
theorem continuous_tumorModelEvolution_targetMap (aMin aMax bMin bMax δ : ℝ) (t : ℕ) :
    Continuous ((tumorModelEvolution aMin aMax bMin bMax δ).targetMap t) :=
  ((PiLp.continuous_apply 2 _ 0).mul (Real.continuous_sin.comp
    (((PiLp.continuous_apply 2 _ 2).mul continuous_const).mul continuous_const))).add
    (PiLp.continuous_apply 2 _ 1)

/-- Measurability of the target position map of `tumorModelEvolution`. -/
theorem measurable_tumorModelEvolution_targetMap (aMin aMax bMin bMax δ : ℝ) (t : ℕ) :
    Measurable ((tumorModelEvolution aMin aMax bMin bMax δ).targetMap t) :=
  (continuous_tumorModelEvolution_targetMap aMin aMax bMin bMax δ t).measurable

/-- Continuity of the noisy observation map of `tumorModelEvolution`. -/
theorem continuous_tumorModelEvolution_observation (aMin aMax bMin bMax δ : ℝ) (t : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (tumorModelEvolution aMin aMax bMin bMax δ).observation t p.1 p.2 :=
  ((continuous_tumorModelEvolution_targetMap aMin aMax bMin bMax δ t).comp continuous_fst).add
    continuous_snd

/-- Joint measurability of the noisy observation map of `tumorModelEvolution`. -/
theorem measurable_tumorModelEvolution_observation (aMin aMax bMin bMax δ : ℝ) (t : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (tumorModelEvolution aMin aMax bMin bMax δ).observation t p.1 p.2 :=
  (continuous_tumorModelEvolution_observation aMin aMax bMin bMax δ t).measurable

/-- Lower amplitude bound $\underline{a} = 8.8\,\mathrm{mm}$ for the tumor motion model. -/
noncomputable def tumorAMin : ℝ := 88 / 10

/-- Upper amplitude bound $\bar{a} = 24\,\mathrm{mm}$ for the tumor motion model. -/
noncomputable def tumorAMax : ℝ := 24

/-- Lower offset bound $\underline{b} = -5.8\,\mathrm{mm}$ for the tumor motion model. -/
noncomputable def tumorBMin : ℝ := -58 / 10

/-- Upper offset bound $\bar{b} = 5.8\,\mathrm{mm}$ for the tumor motion model. -/
noncomputable def tumorBMax : ℝ := 58 / 10

/-- Lower frequency bound $\underline{\omega} = 1.3\,\mathrm{rad/s}$ for the tumor model. -/
noncomputable def tumorOmegaMin : ℝ := 13 / 10

/-- Upper frequency bound $\bar{\omega} = 2.1\,\mathrm{rad/s}$ for the tumor model. -/
noncomputable def tumorOmegaMax : ℝ := 21 / 10

/-- Discrete sampling step $\delta = 0.25\,\mathrm{s}$ for the tumor motion model. -/
noncomputable def tumorDelta : ℝ := 1 / 4

/-- Discrete filtering horizon $T = 30$ used in the numerical benchmarks. -/
def tumorHorizon : ℕ := 30

/-- Measurement budget $N = 11$ used in the numerical benchmarks. -/
def tumorBudget : ℕ := 11

/-- Tumor motion state-space evolution instantiated with the benchmark physical parameters. -/
noncomputable def tumorStandardEvolution :
    StateSpaceEvolution (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) ℝ ℝ ℝ :=
  tumorModelEvolution tumorAMin tumorAMax tumorBMin tumorBMax tumorDelta

/-- Oscillation frequency coordinate $x_2(t)$ of `tumorModelEvolution` is invariant in time. -/
theorem tumorModel_freq_const {Ω : Type*} (aMin aMax bMin bMax δ : ℝ)
    (x0 : Ω → EuclideanSpace ℝ (Fin 3)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (ω : Ω) :
    stateSeq (tumorModelEvolution aMin aMax bMin bMax δ) x0 w t ω 2 = x0 ω 2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stateSeq_succ, tumorModelEvolution_transition]; exact ih

/-- Amplitude and offset coordinates of `tumorModelEvolution` remain inside
$[a_{\min}, a_{\max}] \times [b_{\min}, b_{\max}]$ for all $t \in \mathbb{N}$. -/
theorem tumorModel_state_mem_bounds {Ω : Type*} {aMin aMax bMin bMax : ℝ} (δ : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (x0 : Ω → EuclideanSpace ℝ (Fin 3))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) {ω : Ω} (hx0a : x0 ω 0 ∈ Set.Icc aMin aMax)
    (hx0b : x0 ω 1 ∈ Set.Icc bMin bMax) (t : ℕ) :
    stateSeq (tumorModelEvolution aMin aMax bMin bMax δ) x0 w t ω 0 ∈ Set.Icc aMin aMax ∧
      stateSeq (tumorModelEvolution aMin aMax bMin bMax δ) x0 w t ω 1 ∈ Set.Icc bMin bMax := by
  cases t with
  | zero => exact ⟨hx0a, hx0b⟩
  | succ t =>
    simp only [stateSeq_succ, tumorModelEvolution_transition, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨clipReal_mem_Icc _ ha, clipReal_mem_Icc _ hb⟩

private lemma abs_le_max_abs_of_mem_Icc {x uMin uMax : ℝ} (hx : x ∈ Set.Icc uMin uMax) :
    |x| ≤ max |uMin| |uMax| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le uMin).trans hx.1),
    hx.2.trans ((le_abs_self uMax).trans (le_max_right _ _))⟩

/-- Pointwise amplitude-plus-offset bound on the tumor target trajectory $z(t, \omega)$. -/
theorem norm_tumorModel_targetSeq_le {Ω : Type*} {aMin aMax bMin bMax : ℝ} (δ : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (x0 : Ω → EuclideanSpace ℝ (Fin 3))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) {ω : Ω} (hx0a : x0 ω 0 ∈ Set.Icc aMin aMax)
    (hx0b : x0 ω 1 ∈ Set.Icc bMin bMax) (t : ℕ) :
    |targetSeq (tumorModelEvolution aMin aMax bMin bMax δ) x0 w t ω| ≤
      max |aMin| |aMax| + max |bMin| |bMax| := by
  obtain ⟨hta, htb⟩ := tumorModel_state_mem_bounds δ ha hb x0 w hx0a hx0b t
  have ha_abs := abs_le_max_abs_of_mem_Icc hta
  have hb_abs := abs_le_max_abs_of_mem_Icc htb
  set st := stateSeq (tumorModelEvolution aMin aMax bMin bMax δ) x0 w t ω
  simp only [targetSeq_apply, tumorModelEvolution_targetMap]
  calc |st 0 * Real.sin (st 2 * (t : ℝ) * δ) + st 1|
      ≤ |st 0| * |Real.sin (st 2 * (t : ℝ) * δ)| + |st 1| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |st 0| * 1 + |st 1| := by gcongr; exact Real.abs_sin_le_one _
    _ ≤ max |aMin| |aMax| + max |bMin| |bMax| := by linarith

/-- Square-integrability of `targetSeq` for `tumorModelEvolution` on a finite measure space under
a.e.-bounded initial amplitude and offset. -/
theorem memLp_tumorModel_targetSeq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {aMin aMax bMin bMax : ℝ} (δ : ℝ) (ha : aMin ≤ aMax) (hb : bMin ≤ bMax)
    {x0 : Ω → EuclideanSpace ℝ (Fin 3)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k))
    (hbounds : ∀ᵐ ω ∂μ, x0 ω 0 ∈ Set.Icc aMin aMax ∧ x0 ω 1 ∈ Set.Icc bMin bMax) (t : ℕ) :
    MemLp (targetSeq (tumorModelEvolution aMin aMax bMin bMax δ) x0 w t) 2 μ := by
  refine MemLp.of_bound
    (stronglyMeasurable_targetSeq (tumorModelEvolution aMin aMax bMin bMax δ) hx0 hw
      (measurable_tumorModelEvolution_transition aMin aMax bMin bMax δ)
      (measurable_tumorModelEvolution_targetMap aMin aMax bMin bMax δ) t).aestronglyMeasurable
    (max |aMin| |aMax| + max |bMin| |bMax|) ?_
  filter_upwards [hbounds] with ω ⟨hx0a, hx0b⟩
  simpa only [Real.norm_eq_abs] using norm_tumorModel_targetSeq_le δ ha hb x0 w hx0a hx0b t

/-- Canonical product sample space for the tumor motion model. -/
abbrev TumorSampleSpace : Type := (ℝ × ℝ × ℝ) × (ℕ → Fin 2 → ℝ) × (ℕ → ℝ)

/-- Uniform prior measure on $[\underline{a}, \bar{a}] \times [\underline{b}, \bar{b}] \times
[\underline{\omega}, \bar{\omega}]$ for the tumor model initial state. -/
noncomputable def tumorInitMeasure : Measure (ℝ × ℝ × ℝ) :=
  (uniformMeasure tumorAMin tumorAMax).prod
    ((uniformMeasure tumorBMin tumorBMax).prod (uniformMeasure tumorOmegaMin tumorOmegaMax))

/-- `tumorInitMeasure` is a probability measure. -/
theorem isProbabilityMeasure_tumorInitMeasure : IsProbabilityMeasure tumorInitMeasure := by
  have : IsProbabilityMeasure (uniformMeasure tumorAMin tumorAMax) :=
    isProbabilityMeasure_uniformMeasure (by norm_num [tumorAMin, tumorAMax])
  have : IsProbabilityMeasure (uniformMeasure tumorBMin tumorBMax) :=
    isProbabilityMeasure_uniformMeasure (by norm_num [tumorBMin, tumorBMax])
  have : IsProbabilityMeasure (uniformMeasure tumorOmegaMin tumorOmegaMax) :=
    isProbabilityMeasure_uniformMeasure (by norm_num [tumorOmegaMin, tumorOmegaMax])
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Product probability measure on `TumorSampleSpace` combining the uniform box prior
`tumorInitMeasure` with independent unit-variance Gaussian process and measurement noises. -/
noncomputable def tumorMeasure : Measure TumorSampleSpace :=
  tumorInitMeasure.prod
    ((Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).prod
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1))

/-- `tumorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_tumorMeasure : IsProbabilityMeasure tumorMeasure := by
  have := isProbabilityMeasure_tumorInitMeasure
  exact Measure.prod.instIsProbabilityMeasure _ _

private instance instIsProbabilityMeasureTumorMeasure : IsProbabilityMeasure tumorMeasure :=
  isProbabilityMeasure_tumorMeasure

/-- Initial state random vector $x(0) = [a(0), b(0), \omega(0)]^\top \in \mathbb{R}^3$ on
`TumorSampleSpace`. -/
noncomputable def tumorInitState (ω : TumorSampleSpace) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ω.1.1, ω.1.2.1, ω.1.2.2]

/-- Process noise random vector $w(t) = [w_a(t), w_b(t)]^\top \in \mathbb{R}^2$ on
`TumorSampleSpace`. -/
noncomputable def tumorProcessNoise (t : ℕ) (ω : TumorSampleSpace) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (ω.2.1 t)

/-- Scalar measurement noise $v(t) \in \mathbb{R}$ on `TumorSampleSpace`. -/
def tumorMeasNoise (t : ℕ) (ω : TumorSampleSpace) : ℝ := ω.2.2 t

private lemma measurable_tumorInitState : Measurable tumorInitState := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact measurable_fst.comp measurable_fst
  · exact measurable_fst.comp (measurable_snd.comp measurable_fst)
  · exact measurable_snd.comp (measurable_snd.comp measurable_fst)

private lemma measurable_tumorProcessNoise (t : ℕ) : Measurable (tumorProcessNoise t) :=
  (WithLp.measurable_toLp 2 _).comp
    ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))

private lemma measurable_tumorMeasNoise (t : ℕ) : Measurable (tumorMeasNoise t) :=
  (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)

/-- Square-integrability of the tumor target trajectory at every time $t$ under `tumorMeasure`. -/
theorem memLp_tumorStandard_targetSeq (t : ℕ) :
    MemLp (targetSeq tumorStandardEvolution tumorInitState tumorProcessNoise t) 2
      tumorMeasure := by
  have : IsProbabilityMeasure (uniformMeasure tumorAMin tumorAMax) :=
    isProbabilityMeasure_uniformMeasure (by norm_num [tumorAMin, tumorAMax])
  have : IsProbabilityMeasure (uniformMeasure tumorBMin tumorBMax) :=
    isProbabilityMeasure_uniformMeasure (by norm_num [tumorBMin, tumorBMax])
  have : IsProbabilityMeasure (uniformMeasure tumorOmegaMin tumorOmegaMax) :=
    isProbabilityMeasure_uniformMeasure (by norm_num [tumorOmegaMin, tumorOmegaMax])
  have hmp_init : MeasurePreserving Prod.fst tumorMeasure tumorInitMeasure :=
    measurePreserving_fst
  have hmp_a : MeasurePreserving (fun ω : TumorSampleSpace ↦ ω.1.1) tumorMeasure
      (uniformMeasure tumorAMin tumorAMax) := measurePreserving_fst.comp hmp_init
  have hmp_b : MeasurePreserving (fun ω : TumorSampleSpace ↦ ω.1.2.1) tumorMeasure
      (uniformMeasure tumorBMin tumorBMax) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp hmp_init)
  refine memLp_tumorModel_targetSeq tumorDelta
    (by norm_num [tumorAMin, tumorAMax]) (by norm_num [tumorBMin, tumorBMax])
    measurable_tumorInitState measurable_tumorProcessNoise ?_ t
  filter_upwards [hmp_a.quasiMeasurePreserving.ae ae_mem_Ioc_uniformMeasure,
    hmp_b.quasiMeasurePreserving.ae ae_mem_Ioc_uniformMeasure] with ω hωa hωb
  exact ⟨Set.Ioc_subset_Icc_self hωa, Set.Ioc_subset_Icc_self hωb⟩

/-- Ordering $V_0(\emptyset; \emptyset) \le F_0(\emptyset; \emptyset) \le
J_0(\emptyset; \emptyset)$ between stochastic-program, online, and offline expected mean square
errors for the concrete tumor motion model at $(T, N) = (30, 11)$. -/
theorem tumorModel_sp_le_online_le_offline (ω : TumorSampleSpace) :
    spCostToGo tumorMeasure
        (measSeq tumorStandardEvolution tumorInitState tumorProcessNoise tumorMeasNoise)
        (targetSeq tumorStandardEvolution tumorInitState tumorProcessNoise)
        tumorHorizon tumorBudget [] ω ≤
      onlinePolicyCostToGo tumorMeasure
        (measSeq tumorStandardEvolution tumorInitState tumorProcessNoise tumorMeasNoise)
        (targetSeq tumorStandardEvolution tumorInitState tumorProcessNoise)
        tumorHorizon tumorBudget [] ω ∧
    onlinePolicyCostToGo tumorMeasure
        (measSeq tumorStandardEvolution tumorInitState tumorProcessNoise tumorMeasNoise)
        (targetSeq tumorStandardEvolution tumorInitState tumorProcessNoise)
        tumorHorizon tumorBudget [] ω ≤
      offlineOptimalValue tumorMeasure
        (measSeq tumorStandardEvolution tumorInitState tumorProcessNoise tumorMeasNoise)
        (targetSeq tumorStandardEvolution tumorInitState tumorProcessNoise)
        tumorHorizon tumorBudget :=
  stateSpace_sp_le_online_le_offline tumorMeasure tumorStandardEvolution
    measurable_tumorInitState measurable_tumorProcessNoise
    (measurable_tumorModelEvolution_transition tumorAMin tumorAMax tumorBMin tumorBMax tumorDelta)
    measurable_tumorMeasNoise
    (measurable_tumorModelEvolution_observation tumorAMin tumorAMax tumorBMin tumorBMax
      tumorDelta)
    (by decide : tumorBudget ≤ tumorHorizon + 1) ω

end TumorModel

/-! ### Nonlinear particle-filter benchmark -/

section BenchmarkModel

/-- Standard scalar nonlinear state-space benchmark model with rational state transition,
quadratic observation map $x^2 / 20 + v$, and identity target map. -/
noncomputable def benchmarkEvolution : StateSpaceEvolution ℝ ℝ ℝ ℝ ℝ where
  transition t x w := x / 2 + 25 * x / (1 + x ^ 2) + 8 * Real.cos ((6 / 5 : ℝ) * (t : ℝ)) + w
  observation _ x v := x ^ 2 / 20 + v
  targetMap _ x := x

/-- State transition formula of `benchmarkEvolution`. -/
@[simp, grind =] lemma benchmarkEvolution_transition (t : ℕ) (x w : ℝ) :
    benchmarkEvolution.transition t x w =
      x / 2 + 25 * x / (1 + x ^ 2) + 8 * Real.cos ((6 / 5 : ℝ) * (t : ℝ)) + w := rfl

/-- Observation formula of `benchmarkEvolution`. -/
@[simp, grind =] lemma benchmarkEvolution_observation (t : ℕ) (x v : ℝ) :
    benchmarkEvolution.observation t x v = x ^ 2 / 20 + v := rfl

/-- Target map formula of `benchmarkEvolution`. -/
@[simp, grind =] lemma benchmarkEvolution_targetMap (t : ℕ) (x : ℝ) :
    benchmarkEvolution.targetMap t x = x := rfl

/-- Time-varying observation noise standard deviation $\sigma_v(t) = \sin(t / 4) + 2$. -/
noncomputable def benchmarkMeasStd (t : ℕ) : ℝ := Real.sin ((1 / 4 : ℝ) * (t : ℝ)) + 2

/-- Definitional formula for `benchmarkMeasStd`. -/
lemma benchmarkMeasStd_def (t : ℕ) :
    benchmarkMeasStd t = Real.sin ((1 / 4 : ℝ) * (t : ℝ)) + 2 := rfl

/-- Strict positivity $0 < \sigma_v(t)$ of `benchmarkMeasStd` at every time step $t$. -/
theorem benchmarkMeasStd_pos (t : ℕ) : 0 < benchmarkMeasStd t := by
  rw [benchmarkMeasStd_def]; linarith [Real.neg_one_le_sin ((1 / 4 : ℝ) * (t : ℝ))]

/-- Continuity of the state transition map of `benchmarkEvolution` ($1 + x^2 > 0$ everywhere). -/
theorem continuous_benchmarkEvolution_transition (t : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ benchmarkEvolution.transition t p.1 p.2 := by
  have hrat : Continuous fun p : ℝ × ℝ ↦ 25 * p.1 / (1 + p.1 ^ 2) :=
    (continuous_const.mul continuous_fst).div
      (continuous_const.add (continuous_fst.pow 2)) fun p ↦ by positivity
  exact (((continuous_fst.div_const 2).add hrat).add continuous_const).add continuous_snd

/-- Joint measurability of the state transition map of `benchmarkEvolution`. -/
theorem measurable_benchmarkEvolution_transition (t : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ benchmarkEvolution.transition t p.1 p.2 :=
  (continuous_benchmarkEvolution_transition t).measurable

/-- Continuity of the quadratic observation map of `benchmarkEvolution`. -/
theorem continuous_benchmarkEvolution_observation (t : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ benchmarkEvolution.observation t p.1 p.2 :=
  ((continuous_fst.pow 2).div_const 20).add continuous_snd

/-- Joint measurability of the quadratic observation map of `benchmarkEvolution`. -/
theorem measurable_benchmarkEvolution_observation (t : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ benchmarkEvolution.observation t p.1 p.2 :=
  (continuous_benchmarkEvolution_observation t).measurable

/-- Continuity of the target map of `benchmarkEvolution`. -/
theorem continuous_benchmarkEvolution_targetMap (t : ℕ) :
    Continuous (benchmarkEvolution.targetMap t) := continuous_id

/-- Measurability of the target map of `benchmarkEvolution`. -/
theorem measurable_benchmarkEvolution_targetMap (t : ℕ) :
    Measurable (benchmarkEvolution.targetMap t) := measurable_id

/-- Canonical Gaussian product sample space for the scalar nonlinear benchmark. -/
abbrev BenchmarkSampleSpace : Type := ℝ × (ℕ → ℝ) × (ℕ → ℝ)

/-- Product Gaussian probability measure on `BenchmarkSampleSpace` with
$x(0) \sim \mathcal{N}(0, 25)$, $w(t) \sim \mathcal{N}(0, 1)$, and
$v(t) \sim \mathcal{N}(0, \sigma_v(t)^2)$. -/
noncomputable def benchmarkMeasure : Measure BenchmarkSampleSpace :=
  (gaussianReal 0 25).prod
    ((Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).prod
      (Measure.infinitePi fun t : ℕ ↦ gaussianReal 0 ⟨benchmarkMeasStd t ^ 2, sq_nonneg _⟩))

private lemma isProbabilityMeasure_benchmarkMeasInfinitePi :
    IsProbabilityMeasure
      (Measure.infinitePi fun t : ℕ ↦ gaussianReal 0 ⟨benchmarkMeasStd t ^ 2, sq_nonneg _⟩) := by
  have : ∀ t : ℕ, IsProbabilityMeasure
      ((fun s : ℕ ↦ gaussianReal 0 ⟨benchmarkMeasStd s ^ 2, sq_nonneg _⟩) t) :=
    fun t ↦ instIsProbabilityMeasureGaussianReal 0 ⟨benchmarkMeasStd t ^ 2, sq_nonneg _⟩
  infer_instance

/-- `benchmarkMeasure` is a probability measure. -/
theorem isProbabilityMeasure_benchmarkMeasure : IsProbabilityMeasure benchmarkMeasure := by
  have := isProbabilityMeasure_benchmarkMeasInfinitePi
  exact Measure.prod.instIsProbabilityMeasure _ _

private instance instIsProbabilityMeasureBenchmarkMeasure :
    IsProbabilityMeasure benchmarkMeasure := isProbabilityMeasure_benchmarkMeasure

/-- Initial scalar state $x(0)$ on `BenchmarkSampleSpace`. -/
def benchmarkInitState (ω : BenchmarkSampleSpace) : ℝ := ω.1

/-- Scalar process noise $w(t)$ on `BenchmarkSampleSpace`. -/
def benchmarkProcessNoise (t : ℕ) (ω : BenchmarkSampleSpace) : ℝ := ω.2.1 t

/-- Scalar observation noise $v(t)$ on `BenchmarkSampleSpace`. -/
def benchmarkMeasNoise (t : ℕ) (ω : BenchmarkSampleSpace) : ℝ := ω.2.2 t

private lemma measurable_benchmarkInitState : Measurable benchmarkInitState := measurable_fst

private lemma measurable_benchmarkProcessNoise (t : ℕ) : Measurable (benchmarkProcessNoise t) :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)

private lemma measurable_benchmarkMeasNoise (t : ℕ) : Measurable (benchmarkMeasNoise t) :=
  (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)

private lemma abs_benchmark_transition_le (t : ℕ) (x w : ℝ) :
    |benchmarkEvolution.transition t x w| ≤ |x| + 33 + |w| := by
  have hrat : |25 * x / (1 + x ^ 2)| ≤ 25 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 25),
      abs_of_pos (by positivity : 0 < 1 + x ^ 2), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - |x|), sq_abs x]
  have hcos : |8 * Real.cos ((6 / 5 : ℝ) * (t : ℝ))| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8)]
    linarith [Real.abs_cos_le_one ((6 / 5 : ℝ) * (t : ℝ))]
  have hhalf : |x / 2| ≤ |x| := by
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; linarith [abs_nonneg x]
  simp only [benchmarkEvolution_transition]
  linarith [abs_add_le (x / 2 + 25 * x / (1 + x ^ 2) + 8 * Real.cos ((6 / 5 : ℝ) * (t : ℝ))) w,
    abs_add_le (x / 2 + 25 * x / (1 + x ^ 2)) (8 * Real.cos ((6 / 5 : ℝ) * (t : ℝ))),
    abs_add_le (x / 2) (25 * x / (1 + x ^ 2))]

/-- Square-integrability of the nonlinear benchmark target trajectory at every time $t$ under
`benchmarkMeasure`. -/
theorem memLp_benchmarkModel_targetSeq (t : ℕ) :
    MemLp (targetSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise t) 2
      benchmarkMeasure := by
  have := isProbabilityMeasure_benchmarkMeasInfinitePi
  induction t with
  | zero =>
    exact (memLp_id_gaussianReal (μ := 0) (v := 25) 2).comp_measurePreserving
      measurePreserving_fst
  | succ k ih =>
    have hw : MemLp (benchmarkProcessNoise k) 2 benchmarkMeasure :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
        ((measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) k).comp
          (measurePreserving_fst.comp measurePreserving_snd))
    refine MemLp.mono' ((ih.norm.add (memLp_const 33)).add hw.norm)
      (measurable_stateSeq benchmarkEvolution measurable_benchmarkInitState
        measurable_benchmarkProcessNoise measurable_benchmarkEvolution_transition
        (k + 1)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, targetSeq_apply, benchmarkEvolution_targetMap, stateSeq_succ]
    exact abs_benchmark_transition_le k _ _

/-- Ordering $V_0(\emptyset; \emptyset) \le F_0(\emptyset; \emptyset) \le
J_0(\emptyset; \emptyset)$ between stochastic-program, online, and offline expected mean square
errors for the concrete scalar nonlinear benchmark at $(T, N) = (30, 11)$. -/
theorem benchmarkModel_sp_le_online_le_offline (ω : BenchmarkSampleSpace) :
    spCostToGo benchmarkMeasure
        (measSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise benchmarkMeasNoise)
        (targetSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise)
        tumorHorizon tumorBudget [] ω ≤
      onlinePolicyCostToGo benchmarkMeasure
        (measSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise benchmarkMeasNoise)
        (targetSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise)
        tumorHorizon tumorBudget [] ω ∧
    onlinePolicyCostToGo benchmarkMeasure
        (measSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise benchmarkMeasNoise)
        (targetSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise)
        tumorHorizon tumorBudget [] ω ≤
      offlineOptimalValue benchmarkMeasure
        (measSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise benchmarkMeasNoise)
        (targetSeq benchmarkEvolution benchmarkInitState benchmarkProcessNoise)
        tumorHorizon tumorBudget :=
  stateSpace_sp_le_online_le_offline benchmarkMeasure benchmarkEvolution
    measurable_benchmarkInitState measurable_benchmarkProcessNoise
    measurable_benchmarkEvolution_transition measurable_benchmarkMeasNoise
    measurable_benchmarkEvolution_observation (by decide : tumorBudget ≤ tumorHorizon + 1) ω

end BenchmarkModel

/-! ### Regular measurement schedule and filtering performance indicators -/

section PerformanceIndicators

/-- Regular (uniformly rounded) measurement schedule
$\{\mathrm{Round}(k T / (N - 1)) \mid k = 0, \dots, N - 1\}$. -/
noncomputable def regularSchedule (T N : ℕ) : List ℕ :=
  (List.range N).map fun k : ℕ ↦ Int.toNat (round ((k : ℝ) * (T : ℝ) / ((N : ℝ) - 1)))

/-- Definitional formula for `regularSchedule`. -/
lemma regularSchedule_def (T N : ℕ) :
    regularSchedule T N =
      (List.range N).map fun k : ℕ ↦ Int.toNat (round ((k : ℝ) * (T : ℝ) / ((N : ℝ) - 1))) := rfl

/-- The length of `regularSchedule T N` equals $N$. -/
@[simp, grind =] theorem length_regularSchedule (T N : ℕ) : (regularSchedule T N).length = N := by
  simp [regularSchedule]

private lemma round_mono_real : Monotone (round : ℝ → ℤ) := fun _ _ hxy ↦ by
  rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)

/-- Whenever $2 \le N$ and $N \le T + 1$, `regularSchedule T N` is an admissible schedule of $N$
strictly increasing measurement times in $\{0, \dots, T\}$. -/
theorem isAdmissibleSchedule_regularSchedule {T N : ℕ} (hN : 2 ≤ N) (hNT : N ≤ T + 1) :
    IsAdmissibleSchedule T N (regularSchedule T N) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNT_real : (N : ℝ) - 1 ≤ (T : ℝ) := by
    have hcast : (N : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hNT
    linarith
  have hnonneg : ∀ k : ℕ, 0 ≤ round ((k : ℝ) * (T : ℝ) / ((N : ℝ) - 1)) := fun k ↦ by
    simpa [round_zero] using round_mono_real (by positivity : (0 : ℝ) ≤ (k : ℝ) * T / (N - 1))
  refine ⟨length_regularSchedule T N, ?_, ?_⟩
  · rw [regularSchedule_def, List.pairwise_map]
    refine List.Pairwise.imp (fun {k₁ k₂} hk ↦ ?_) List.pairwise_lt_range
    have hk_diff : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
      have hk_cast : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (hk : k₁ + 1 ≤ k₂)
      linarith
    have hratio : (1 : ℝ) ≤ (T : ℝ) / ((N : ℝ) - 1) := (one_le_div hN1_pos).mpr hNT_real
    have hstep : (k₁ : ℝ) * (T : ℝ) / ((N : ℝ) - 1) + 1 ≤
        (k₂ : ℝ) * (T : ℝ) / ((N : ℝ) - 1) := by
      have hmul : (1 : ℝ) ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * ((T : ℝ) / ((N : ℝ) - 1)) := by nlinarith
      have hsub : (k₂ : ℝ) * (T : ℝ) / ((N : ℝ) - 1) - (k₁ : ℝ) * (T : ℝ) / ((N : ℝ) - 1) =
          ((k₂ : ℝ) - (k₁ : ℝ)) * ((T : ℝ) / ((N : ℝ) - 1)) := by ring
      linarith
    have hle := round_mono_real hstep
    rw [round_add_one] at hle; have hr1 := hnonneg k₁; omega
  · intro t ht
    rw [regularSchedule_def, List.mem_map] at ht
    obtain ⟨k, hk_mem, rfl⟩ := ht
    have hk_le : (k : ℝ) ≤ (N : ℝ) - 1 := by
      have hk_cast : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (List.mem_range.mp hk_mem)
      linarith
    have hval_le : (k : ℝ) * (T : ℝ) / ((N : ℝ) - 1) ≤ (T : ℝ) := by
      rw [div_le_iff₀ hN1_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) T]
    have hround_le : round ((k : ℝ) * (T : ℝ) / ((N : ℝ) - 1)) ≤ (T : ℤ) := by
      simpa [round_natCast] using round_mono_real hval_le
    omega

/-- At horizon $T = 30$ and budget $N = 11$, `regularSchedule 30 11` evaluates to the multiples of
$3$ in $\{0, \dots, 30\}$. -/
theorem regularSchedule_tumorBenchmark :
    regularSchedule 30 11 = [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30] := by
  have hterm : ∀ k : ℕ,
      Int.toNat (round ((k : ℝ) * ((30 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1))) = 3 * k := fun k ↦ by
    have hval : (k : ℝ) * ((30 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1) = ((3 * k : ℕ) : ℝ) := by
      push_cast; ring
    rw [hval, round_natCast, Int.toNat_natCast]
  rw [regularSchedule_def, List.map_congr_left fun k _ ↦ hterm k]; decide

/-- Time-averaged filtering mean square error
$\mathrm{MSE} = \frac{1}{T + 1} \sum_{t = 0}^T \|z(t) - \hat{z}(t)\|^2$. -/
noncomputable def filteringMSE {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z) (T : ℕ) : ℝ :=
  ((T : ℝ) + 1)⁻¹ * trajectorySquaredError z zHat 0 T

/-- Definitional formula for `filteringMSE`. -/
lemma filteringMSE_def {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z) (T : ℕ) :
    filteringMSE z zHat T = ((T : ℝ) + 1)⁻¹ * trajectorySquaredError z zHat 0 T := rfl

/-- Nonnegativity of `filteringMSE`. -/
theorem filteringMSE_nonneg {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z) (T : ℕ) :
    0 ≤ filteringMSE z zHat T :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (trajectorySquaredError_nonneg z zHat 0 T)

/-- `filteringMSE z zHat T` vanishes if and only if $z(t) = \hat{z}(t)$ for all $t \le T$. -/
theorem filteringMSE_eq_zero_iff {Z : Type*} [NormedAddCommGroup Z] (z zHat : ℕ → Z) (T : ℕ) :
    filteringMSE z zHat T = 0 ↔ ∀ t ≤ T, z t = zHat t := by
  have hinv_ne : ((T : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [filteringMSE_def, mul_eq_zero, or_iff_right hinv_ne, trajectorySquaredError_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (h t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩)))),
    fun h t ht ↦ by rw [h t (Finset.mem_Icc.mp ht).2, sub_self, norm_zero, zero_pow two_ne_zero]⟩

/-- Expected `filteringMSE` along the intermittent `filterEstimate` equals $\frac{1}{T + 1}$ times
`offlineScheduleCost`. -/
theorem integral_filteringMSE_filterEstimate_eq {Ω Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T : ℕ) (sch : List ℕ)
    (hy : ∀ s ∈ sch, s ≤ T → Measurable (y s)) (hz : ∀ t ∈ Finset.Icc 0 T, MemLp (z t) 2 μ) :
    ∫ ω, filteringMSE (fun t ↦ z t ω) (fun t ↦ filterEstimate μ y z t sch ω) T ∂μ =
      ((T : ℝ) + 1)⁻¹ * offlineScheduleCost μ y z T sch := by
  simp only [filteringMSE_def]
  rw [integral_const_mul,
    ← offlineScheduleCost_eq_integral_trajectorySquaredError y z T sch hy hz]

/-- Logarithmic filtering gain $G := \log_{10}(\mathrm{MSE}_{\mathrm{REG}} / \mathrm{MSE})$
comparing an intermittent schedule against the regular schedule. -/
noncomputable def filteringGain (mseReg mse : ℝ) : ℝ := Real.logb 10 (mseReg / mse)

/-- Definitional formula for `filteringGain`. -/
lemma filteringGain_def (mseReg mse : ℝ) :
    filteringGain mseReg mse = Real.logb 10 (mseReg / mse) := rfl

/-- Zero gain when comparing any nonzero mean square error against itself. -/
@[simp, grind =] theorem filteringGain_self {mse : ℝ} (hmse : mse ≠ 0) :
    filteringGain mse mse = 0 := by
  rw [filteringGain_def, div_self hmse, Real.logb_one]

/-- For strictly positive mean square errors, `filteringGain mseReg mse` is positive iff
$\mathrm{mse} < \mathrm{mseReg}$. -/
theorem filteringGain_pos_iff {mseReg mse : ℝ} (hReg : 0 < mseReg) (hmse : 0 < mse) :
    0 < filteringGain mseReg mse ↔ mse < mseReg := by
  rw [filteringGain_def, Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) (div_pos hReg hmse),
    one_lt_div hmse]

/-- For strictly positive mean square errors, `filteringGain mseReg mse` is negative iff
$\mathrm{mseReg} < \mathrm{mse}$. -/
theorem filteringGain_neg_iff {mseReg mse : ℝ} (hReg : 0 < mseReg) (hmse : 0 < mse) :
    filteringGain mseReg mse < 0 ↔ mseReg < mse := by
  rw [filteringGain_def, Real.logb_neg_iff (by norm_num : (1 : ℝ) < 10) (div_pos hReg hmse),
    div_lt_one hmse]

end PerformanceIndicators

end Papers.arxiv_2204_06265
