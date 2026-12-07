module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Dynamic Task Assignment Problem: Instances and States

Formalizes Sections 3.1–3.2 of `arXiv:2504.19933v1` (*Problem Description*) under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers (`PMF`, `ProbabilityTheory.IsProbDist`,
`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.expMeasure`, and `Multiset`):

- **Problem instance**: immutable parameters `(M, L, f_comp, G, f_trans, P, V, λ, τ_max)` with
  distinguished `Start` and `End` activity labels, resource pools, folded-Gaussian completion-time
  probability measures `|X|` for `X ~ N(μ, σ²)`, exponential interarrival measure `Exp(λ)`,
  stochastic activity-routing kernels `L → PMF L`, periodic resource calendars, and normalized
  resource working weights.
- **Problem state**: mutable execution tuple `s_τ = (M^a_τ, M^b_τ, C^a_τ, C^b_τ, B_τ, t)` tracking
  active and busy resource sets, multisets of active and busy cases, ongoing assignment triples
  `(m, c, τ_comp)`, structural well-formedness, pair feasibility, and the decision-step counter `t`.
- **Concrete witness**: non-degenerate 2-resource, 3-activity weekly-calendar `loanProcessDTAP`
  instance witnessing joint satisfiability of all `DTAPInstance` axioms.

## Main declarations

- `Papers.arxiv_2504_19933.DTAPInstance`: problem instance tuple (Definition 3.1).
- `Papers.arxiv_2504_19933.DTAPInstance.completionMeasure`: folded-Gaussian completion-time
  measure on `ℝ`, proved a probability measure supported on `(0, ∞)`.
- `Papers.arxiv_2504_19933.DTAPInstance.interarrivalMeasure`: exponential interarrival-time
  measure `Exp(λ)` on `ℝ`, proved a probability measure supported on `(0, ∞)`.
- `Papers.arxiv_2504_19933.DTAPInstance.calendarSlot`,
  `Papers.arxiv_2504_19933.DTAPInstance.calendarTarget`,
  `Papers.arxiv_2504_19933.DTAPInstance.IsHourlyTime`: hourly periodic calendar helpers.
- `Papers.arxiv_2504_19933.DTAPInstance.resourceWorkProb`,
  `Papers.arxiv_2504_19933.DTAPInstance.resourceWorkPMF`,
  `Papers.arxiv_2504_19933.DTAPInstance.condResourceWorkPMF`: normalized working-probability
  vector and conditional `PMF` induced by resource weights `V`.
- `Papers.arxiv_2504_19933.DTAPCase`, `Papers.arxiv_2504_19933.DTAPAssignment`,
  `Papers.arxiv_2504_19933.DTAPState`, `Papers.arxiv_2504_19933.DTAPState.WellFormed`,
  `Papers.arxiv_2504_19933.DTAPState.IsFeasiblePair`,
  `Papers.arxiv_2504_19933.DTAPState.HasFeasibleAssignment`: cases, assignments, states, and
  feasibility predicates (Definition 3.2).
- `Papers.arxiv_2504_19933.loanProcessDTAP`: concrete non-degenerate DTAP instance.

## Source correspondence

Corresponds to `03_problem_description.tex` (`arXiv:2504.19933v1`):
- Definition 3.1 (`03_problem_description.tex:38-53`): `DTAPInstance`,
  `DTAPInstance.resourcePool`, `DTAPInstance.eligibleResources`,
  `DTAPInstance.completionMeasure`, `DTAPInstance.interarrivalMeasure`,
  `DTAPInstance.calendarSlot`, `DTAPInstance.calendarTarget`,
  `DTAPInstance.resourceWorkProb`, `DTAPInstance.resourceWorkPMF`.
- Definition 3.2 (`03_problem_description.tex:68-82`): `DTAPCase`, `DTAPAssignment`,
  `DTAPState`, `DTAPState.WellFormed`.

## Formalization notes

As noted in `03_problem_description.tex:44`, `σ_{(l,m)}` denotes the Gaussian standard deviation
parameter in `f_comp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

universe u v

/-! ### 1. Problem Instance (Definition 3.1) -/

/-- Immutable instance parameters `(M, L, f_comp, G, f_trans, P, V, λ, τ_max)` of a Dynamic Task
Assignment Problem over finite resource set `M` and finite activity-label set `L`. -/
structure DTAPInstance (M : Type u) (L : Type v) [Fintype M] [Fintype L] where
  /-- Distinguished initial activity label assigned to newly arriving cases. -/
  startAct : L
  /-- Distinguished terminal activity label marking case completion. -/
  endAct : L
  /-- Distinctness of the initial and terminal activity labels. -/
  startAct_ne_endAct : startAct ≠ endAct
  /-- Admissible `(activity, resource)` assignment pairs `G ⊆ L × M`. -/
  resourcePairs : Set (L × M)
  /-- Completion-time mean `μ_{(l,m)}` and standard-deviation parameter `σ_{(l,m)}` on `G`. -/
  fComp : resourcePairs → ℝ × ℝ
  /-- Strict positivity of every mean completion time `μ_{(l,m)} > 0`. -/
  fComp_mean_pos : ∀ g : resourcePairs, 0 < (fComp g).1
  /-- Strict positivity of every completion-time dispersion parameter `σ_{(l,m)} > 0`. -/
  fComp_std_pos : ∀ g : resourcePairs, 0 < (fComp g).2
  /-- Next-activity transition probability kernel `f_trans : L → PMF L`. -/
  fTrans : L → PMF L
  /-- Existence of an activity with nonzero probability of transitioning to `endAct`. -/
  exists_end_reachable : ∃ l : L, fTrans l endAct ≠ 0
  /-- Length `K` of the periodic hourly resource calendar. -/
  calendarPeriod : ℕ
  /-- Positivity of the calendar period `K > 0`. -/
  calendarPeriod_pos : 0 < calendarPeriod
  /-- Expected active-resource count `P ∈ ℕ^K` for each calendar slot. -/
  calendar : Fin calendarPeriod → ℕ
  /-- Resource calendar sampling weights `V ∈ ℕ^{|M|}`. -/
  resourceWeight : M → ℕ
  /-- Positivity of total resource weight `∑_{m ∈ M} V_m > 0` so working probabilities normalize. -/
  sum_resourceWeight_pos : 0 < ∑ m : M, resourceWeight m
  /-- Constant case arrival rate `λ ∈ ℝ⁺`. -/
  arrivalRate : ℝ
  /-- Strict positivity of the case arrival rate `λ > 0`. -/
  arrivalRate_pos : 0 < arrivalRate
  /-- Episode simulation horizon `τ_max ∈ ℝ⁺` (in hours). -/
  horizon : ℝ
  /-- Strict positivity of the time horizon `τ_max > 0`. -/
  horizon_pos : 0 < horizon

section DTAPInstanceAPI
variable {M : Type u} {L : Type v} [Fintype M] [Fintype L] (P : DTAPInstance M L)

/-- Mean completion time `μ_{(l,m)}` of an admissible assignment pair `g ∈ G`. -/
def DTAPInstance.compMean (g : P.resourcePairs) : ℝ :=
  (P.fComp g).1

lemma DTAPInstance.compMean_def : P.compMean = fun g ↦ (P.fComp g).1 := by rfl

@[simp, grind =]
lemma DTAPInstance.compMean_apply (g : P.resourcePairs) : P.compMean g = (P.fComp g).1 := by rfl

/-- Standard deviation `σ_{(l,m)}` of the Gaussian completion-time law before folding. -/
def DTAPInstance.compStd (g : P.resourcePairs) : ℝ :=
  (P.fComp g).2

lemma DTAPInstance.compStd_def : P.compStd = fun g ↦ (P.fComp g).2 := by rfl

@[simp, grind =]
lemma DTAPInstance.compStd_apply (g : P.resourcePairs) : P.compStd g = (P.fComp g).2 := by rfl

/-- Nonnegative Gaussian variance parameter `σ_{(l,m)}² : ℝ≥0` of an assignment pair `g ∈ G`. -/
def DTAPInstance.compVar (g : P.resourcePairs) : ℝ≥0 :=
  ⟨(P.compStd g) ^ 2, sq_nonneg _⟩

@[simp, grind =]
lemma DTAPInstance.coe_compVar (g : P.resourcePairs) :
    (P.compVar g : ℝ) = (P.compStd g) ^ 2 := by rfl

/-- Strict positivity of the mean completion time `μ_{(l,m)}` for every `g ∈ G`. -/
theorem DTAPInstance.compMean_pos (g : P.resourcePairs) : 0 < P.compMean g :=
  P.fComp_mean_pos g

/-- Strict positivity of the dispersion parameter `σ_{(l,m)}` for every `g ∈ G`. -/
theorem DTAPInstance.compStd_pos (g : P.resourcePairs) : 0 < P.compStd g :=
  P.fComp_std_pos g

/-- Nonvanishing Gaussian variance `σ_{(l,m)}² ≠ 0` for every `g ∈ G`. -/
theorem DTAPInstance.compVar_ne_zero (g : P.resourcePairs) : P.compVar g ≠ 0 := by
  intro h
  have hsq : (P.compStd g) ^ 2 = 0 := by exact_mod_cast congrArg Subtype.val h
  exact (pow_ne_zero 2 (P.compStd_pos g).ne') hsq

/-- Folded-Gaussian completion-time distribution `|X|` for `X ~ N(μ_{(l,m)}, σ_{(l,m)}²)`. -/
def DTAPInstance.completionMeasure (g : P.resourcePairs) : Measure ℝ :=
  (gaussianReal (P.compMean g) (P.compVar g)).map abs

lemma DTAPInstance.completionMeasure_def (g : P.resourcePairs) :
    P.completionMeasure g = (gaussianReal (P.compMean g) (P.compVar g)).map abs := by rfl

/-- The folded-Gaussian completion-time law is a valid probability measure on `ℝ`. -/
instance DTAPInstance.instIsProbabilityMeasureCompletionMeasure (g : P.resourcePairs) :
    IsProbabilityMeasure (P.completionMeasure g) := by
  rw [DTAPInstance.completionMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff continuous_abs.measurable.aemeasurable).mpr
    inferInstance

/-- Negative completion times have measure zero under `DTAPInstance.completionMeasure`. -/
theorem DTAPInstance.completionMeasure_Iio_zero (g : P.resourcePairs) :
    P.completionMeasure g (Set.Iio 0) = 0 := by
  rw [DTAPInstance.completionMeasure_def,
    Measure.map_apply continuous_abs.measurable measurableSet_Iio]
  have hemp : abs ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
    ext x
    simp [abs_nonneg]
  simp [hemp]

/-- Zero completion duration has probability zero under `DTAPInstance.completionMeasure`. -/
theorem DTAPInstance.completionMeasure_singleton_zero (g : P.resourcePairs) :
    P.completionMeasure g {0} = 0 := by
  rw [DTAPInstance.completionMeasure_def,
    Measure.map_apply continuous_abs.measurable (measurableSet_singleton 0)]
  have hpre : abs ⁻¹' ({0} : Set ℝ) = {0} := by
    ext x
    simp
  rw [hpre]
  have := nullSingletonClass_gaussianReal (μ := P.compMean g) (P.compVar_ne_zero g)
  exact measure_singleton 0

/-- Completion durations sampled from `DTAPInstance.completionMeasure` are almost surely strictly
positive: `completionMeasure g (0, ∞) = 1`. -/
theorem DTAPInstance.completionMeasure_Ioi_zero (g : P.resourcePairs) :
    P.completionMeasure g (Set.Ioi 0) = 1 := by
  have huniv : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      true_iff]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hx)
  have hdisj₁ : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
    rw [Set.disjoint_left]
    rintro x hx (rfl | hx')
    · exact lt_irrefl 0 hx
    · exact lt_asymm hx hx'
  have hdisj₂ : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_singleton_left]
    simp
  have h1 : P.completionMeasure g Set.univ = 1 := measure_univ
  rw [huniv, measure_union hdisj₁ (MeasurableSet.union (measurableSet_singleton 0)
    measurableSet_Ioi), measure_union hdisj₂ measurableSet_Ioi,
    P.completionMeasure_Iio_zero g, P.completionMeasure_singleton_zero g, zero_add, zero_add] at h1
  exact h1

/-- Resource pool `{(l', m) ∈ G | l' = l}` associated with an activity label `l ∈ L`. -/
def DTAPInstance.resourcePool (l : L) : Set (L × M) :=
  { p ∈ P.resourcePairs | p.1 = l }

lemma DTAPInstance.resourcePool_def (l : L) :
    P.resourcePool l = { p ∈ P.resourcePairs | p.1 = l } := by rfl

@[grind =]
lemma DTAPInstance.mem_resourcePool_iff (l : L) (p : L × M) :
    p ∈ P.resourcePool l ↔ p ∈ P.resourcePairs ∧ p.1 = l := by rfl

/-- Set of resources `{m ∈ M | (l, m) ∈ G}` eligible to process activity `l`. -/
def DTAPInstance.eligibleResources (l : L) : Set M :=
  { m : M | (l, m) ∈ P.resourcePairs }

lemma DTAPInstance.eligibleResources_def (l : L) :
    P.eligibleResources l = { m : M | (l, m) ∈ P.resourcePairs } := by rfl

@[simp, grind =]
lemma DTAPInstance.mem_eligibleResources_iff (l : L) (m : M) :
    m ∈ P.eligibleResources l ↔ (l, m) ∈ P.resourcePairs := by rfl

/-- Normalized relative working probability `V_m / ∑_{m' ∈ M} V_{m'}` of resource `m ∈ M`. -/
def DTAPInstance.resourceWorkProb (m : M) : ℝ :=
  (P.resourceWeight m : ℝ) / ∑ m' : M, (P.resourceWeight m' : ℝ)

lemma DTAPInstance.resourceWorkProb_def :
    P.resourceWorkProb = fun m ↦ (P.resourceWeight m : ℝ) / ∑ m' : M, (P.resourceWeight m' : ℝ) :=
  by rfl

@[simp, grind =]
lemma DTAPInstance.resourceWorkProb_apply (m : M) :
    P.resourceWorkProb m =
      (P.resourceWeight m : ℝ) / ∑ m' : M, (P.resourceWeight m' : ℝ) := by rfl

/-- The normalized resource weights `V_m / ∑_{m'} V_{m'}` form a valid probability distribution on
`M`. -/
theorem DTAPInstance.isProbDist_resourceWorkProb : IsProbDist P.resourceWorkProb := by
  have hsum_pos : (0 : ℝ) < ∑ m' : M, (P.resourceWeight m' : ℝ) := by
    exact_mod_cast P.sum_resourceWeight_pos
  rw [isProbDist_iff]
  refine ⟨fun m ↦ div_nonneg (Nat.cast_nonneg _) hsum_pos.le, ?_⟩
  simp_rw [DTAPInstance.resourceWorkProb_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Discrete probability mass function `PMF M` induced by the resource weights `V`. -/
def DTAPInstance.resourceWorkPMF : PMF M :=
  P.isProbDist_resourceWorkProb.toPMF

lemma DTAPInstance.resourceWorkPMF_def :
    P.resourceWorkPMF = P.isProbDist_resourceWorkProb.toPMF := by rfl

@[simp, grind =]
lemma DTAPInstance.toReal_resourceWorkPMF_apply (m : M) :
    (P.resourceWorkPMF m).toReal = P.resourceWorkProb m :=
  P.isProbDist_resourceWorkProb.toReal_toPMF_apply m

/-- Existence of an activity `l ∈ L` with strictly positive transition probability to `endAct`. -/
theorem DTAPInstance.exists_end_prob_pos :
    ∃ l : L, 0 < (P.fTrans l P.endAct).toReal := by
  obtain ⟨l, hl⟩ := P.exists_end_reachable
  exact ⟨l, ENNReal.toReal_pos hl ((P.fTrans l).apply_ne_top P.endAct)⟩

/-- Exponential interarrival-time probability measure `Exp(λ)`
(`03_problem_description.tex:49, 96`). -/
def DTAPInstance.interarrivalMeasure : Measure ℝ :=
  expMeasure P.arrivalRate

lemma DTAPInstance.interarrivalMeasure_def :
    P.interarrivalMeasure = expMeasure P.arrivalRate := by rfl

/-- The exponential interarrival law `Exp(λ)` is a probability measure on `ℝ`. -/
instance DTAPInstance.instIsProbabilityMeasureInterarrivalMeasure :
    IsProbabilityMeasure P.interarrivalMeasure :=
  isProbabilityMeasure_expMeasure P.arrivalRate_pos

/-- Interarrival times sampled from `Exp(λ)` are almost surely strictly positive:
`interarrivalMeasure (0, ∞) = 1`. -/
theorem DTAPInstance.interarrivalMeasure_Ioi_zero :
    P.interarrivalMeasure (Set.Ioi 0) = 1 := by
  have hreal : P.interarrivalMeasure.real (Set.Ioi 0) = 1 := by
    rw [DTAPInstance.interarrivalMeasure_def,
      TauCeti.Probability.measureReal_Ioi_expMeasure P.arrivalRate_pos 0, ite_eq_left le_rfl]
    simp
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
  exact hreal

/-- Negative interarrival times have measure zero under `DTAPInstance.interarrivalMeasure`. -/
theorem DTAPInstance.interarrivalMeasure_Iio_zero :
    P.interarrivalMeasure (Set.Iio 0) = 0 := by
  have hsub : Set.Iio (0 : ℝ) ⊆ (Set.Ioi (0 : ℝ))ᶜ := fun x hx hgt ↦ lt_asymm hx hgt
  have hle : P.interarrivalMeasure (Set.Iio 0) ≤ P.interarrivalMeasure (Set.Ioi 0)ᶜ :=
    measure_mono hsub
  rw [measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
    P.interarrivalMeasure_Ioi_zero, tsub_self] at hle
  exact le_zero_iff.mp hle

/-- Hourly calendar slot index `⌊τ⌋ mod K` (`03_problem_description.tex:47, 104`). -/
def DTAPInstance.calendarSlot (τ : ℝ) : Fin P.calendarPeriod :=
  ⟨Nat.floor τ % P.calendarPeriod, Nat.mod_lt _ P.calendarPeriod_pos⟩

lemma DTAPInstance.calendarSlot_def (τ : ℝ) :
    P.calendarSlot τ = ⟨Nat.floor τ % P.calendarPeriod, Nat.mod_lt _ P.calendarPeriod_pos⟩ := by rfl

/-- Expected active-resource count `P_{⌊τ⌋ mod K}` from calendar `P` at simulation time `τ`
(`03_problem_description.tex:47, 104`). -/
def DTAPInstance.calendarTarget (τ : ℝ) : ℕ :=
  P.calendar (P.calendarSlot τ)

lemma DTAPInstance.calendarTarget_def (τ : ℝ) :
    P.calendarTarget τ = P.calendar (P.calendarSlot τ) := by rfl

/-- Predicate asserting that `τ` is an hourly calendar re-evaluation mark `τ = k` for some
`k : ℕ` (`03_problem_description.tex:104`). -/
def DTAPInstance.IsHourlyTime (τ : ℝ) : Prop :=
  ∃ k : ℕ, τ = (k : ℝ)

lemma DTAPInstance.isHourlyTime_iff (τ : ℝ) :
    DTAPInstance.IsHourlyTime τ ↔ ∃ k : ℕ, τ = (k : ℝ) := by rfl

/-- Conditional resource sampling probability proportional to weights `V` restricted to a subset
`S : Finset M` (`03_problem_description.tex:48, 104`). -/
def DTAPInstance.condResourceWorkProb (S : Finset M) (m : M) : ℝ := by
  classical
  exact if m ∈ S then (P.resourceWeight m : ℝ) / ∑ m' ∈ S, (P.resourceWeight m' : ℝ) else 0

lemma DTAPInstance.condResourceWorkProb_of_mem {S : Finset M} {m : M} (hm : m ∈ S) :
    P.condResourceWorkProb S m =
      (P.resourceWeight m : ℝ) / ∑ m' ∈ S, (P.resourceWeight m' : ℝ) := by
  classical simp [DTAPInstance.condResourceWorkProb, hm]

lemma DTAPInstance.condResourceWorkProb_of_notMem {S : Finset M} {m : M} (hm : m ∉ S) :
    P.condResourceWorkProb S m = 0 := by
  classical simp [DTAPInstance.condResourceWorkProb, hm]

/-- Whenever `∑_{m ∈ S} V_m > 0`, `P.condResourceWorkProb S` is a probability distribution on `M`
supported inside `S`. -/
theorem DTAPInstance.isProbDist_condResourceWorkProb {S : Finset M}
    (hS : 0 < ∑ m' ∈ S, P.resourceWeight m') :
    IsProbDist (P.condResourceWorkProb S) := by
  classical
  have hsum_pos : (0 : ℝ) < ∑ m' ∈ S, (P.resourceWeight m' : ℝ) := by exact_mod_cast hS
  rw [isProbDist_iff]
  refine ⟨fun m ↦ ?_, ?_⟩
  · by_cases hm : m ∈ S
    · rw [P.condResourceWorkProb_of_mem hm]
      exact div_nonneg (Nat.cast_nonneg _) hsum_pos.le
    · rw [P.condResourceWorkProb_of_notMem hm]
  · calc
      ∑ m : M, P.condResourceWorkProb S m =
          ∑ m ∈ S, P.condResourceWorkProb S m := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have hzero : ∑ m ∈ Finset.univ.filter (· ∉ S), P.condResourceWorkProb S m = 0 :=
          Finset.sum_eq_zero fun m hm ↦
            P.condResourceWorkProb_of_notMem (Finset.mem_filter.mp hm).2
        rw [hzero, add_zero]
        congr 1
        ext m
        simp
      _ = ∑ m ∈ S, (P.resourceWeight m : ℝ) / ∑ m' ∈ S, (P.resourceWeight m' : ℝ) :=
        Finset.sum_congr rfl fun m hm ↦ P.condResourceWorkProb_of_mem hm
      _ = (∑ m ∈ S, (P.resourceWeight m : ℝ)) / ∑ m' ∈ S, (P.resourceWeight m' : ℝ) := by
        rw [← Finset.sum_div]
      _ = 1 := div_self hsum_pos.ne'

/-- Conditional resource-sampling `PMF M` supported on `S` with weights proportional to `V`. -/
def DTAPInstance.condResourceWorkPMF {S : Finset M} (hS : 0 < ∑ m' ∈ S, P.resourceWeight m') :
    PMF M :=
  (P.isProbDist_condResourceWorkProb hS).toPMF

@[simp, grind =]
lemma DTAPInstance.toReal_condResourceWorkPMF_apply {S : Finset M}
    (hS : 0 < ∑ m' ∈ S, P.resourceWeight m') (m : M) :
    (P.condResourceWorkPMF hS m).toReal = P.condResourceWorkProb S m :=
  (P.isProbDist_condResourceWorkProb hS).toReal_toPMF_apply m

theorem DTAPInstance.support_condResourceWorkPMF_subset {S : Finset M}
    (hS : 0 < ∑ m' ∈ S, P.resourceWeight m') :
    (P.condResourceWorkPMF hS).support ⊆ (S : Set M) := by
  intro m hm
  by_contra hmS
  have hzero : (P.condResourceWorkPMF hS m).toReal = 0 := by
    rw [P.toReal_condResourceWorkPMF_apply hS m, P.condResourceWorkProb_of_notMem hmS]
  have hne : P.condResourceWorkPMF hS m ≠ 0 := (PMF.mem_support_iff _ m).mp hm
  have hne_top : P.condResourceWorkPMF hS m ≠ ⊤ := (P.condResourceWorkPMF hS).apply_ne_top m
  exact hne ((ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hne_top)

end DTAPInstanceAPI

/-! ### 2. Cases, Assignments, and Problem State (Definition 3.2) -/

/-- A case in the DTAP system, identified by its case ID, system arrival timestamp, and current
activity label `l ∈ L`. -/
@[ext]
structure DTAPCase (L : Type v) where
  /-- Unique case identifier from the arrival stream / event log. -/
  caseId : ℕ
  /-- Simulation timestamp at which the case entered the system. -/
  arrivalTime : ℝ
  /-- Current activity label characterizing the case. -/
  activity : L
  deriving DecidableEq

/-- Relabel a case's current activity to `l'` while preserving its `caseId` and `arrivalTime`. -/
def DTAPCase.withActivity {L : Type v} (c : DTAPCase L) (l' : L) : DTAPCase L :=
  { c with activity := l' }

lemma DTAPCase.withActivity_def {L : Type v} (c : DTAPCase L) (l' : L) :
    c.withActivity l' = { c with activity := l' } := by cases c; rfl

@[simp, grind =]
lemma DTAPCase.withActivity_caseId {L : Type v} (c : DTAPCase L) (l' : L) :
    (c.withActivity l').caseId = c.caseId := by rfl

@[simp, grind =]
lemma DTAPCase.withActivity_arrivalTime {L : Type v} (c : DTAPCase L) (l' : L) :
    (c.withActivity l').arrivalTime = c.arrivalTime := by rfl

@[simp, grind =]
lemma DTAPCase.withActivity_activity {L : Type v} (c : DTAPCase L) (l' : L) :
    (c.withActivity l').activity = l' := by rfl

/-- Ongoing assignment tuple `(m, c, τ_comp)` in `B_τ`, recording that busy resource `m` is working
on busy case `c` with unobservable completion timestamp `τ_comp`. -/
@[ext]
structure DTAPAssignment (M : Type u) (L : Type v) where
  /-- Resource assigned to perform the case's current activity. -/
  resource : M
  /-- Busy case currently being processed. -/
  taskCase : DTAPCase L
  /-- Unobservable completion timestamp `τ_comp` of the assignment. -/
  completionTime : ℝ

/-- Mutable DTAP problem state `s_τ = (M^a_τ, M^b_τ, C^a_τ, C^b_τ, B_τ, t)` at simulation time
`τ` (Definition 3.2). -/
@[ext]
structure DTAPState (M : Type u) (L : Type v) where
  /-- Subset `M^a_τ ⊆ M` of active (available for assignment) resources. -/
  activeResources : Set M
  /-- Subset `M^b_τ ⊆ M` of busy resources currently working on a case. -/
  busyResources : Set M
  /-- Multiset `C^a_τ` of active cases awaiting resource assignment. -/
  activeCases : Multiset (DTAPCase L)
  /-- Multiset `C^b_τ` of busy cases currently undergoing an activity assignment. -/
  busyCases : Multiset (DTAPCase L)
  /-- Set `B_τ` of in-progress assignment tuples `(m, c, τ_comp)`. -/
  assignments : Set (DTAPAssignment M L)
  /-- Decision-step counter `t`, counting resource-to-case assignments made so far. -/
  decisionStep : ℕ

section DTAPStateAPI
variable {M : Type u} {L : Type v}

/-- Initially empty DTAP state with a given initial active-resource pool `M₀ ⊆ M` and zero cases,
assignments, or decisions (`06_results.tex:63`). -/
def DTAPState.initial (M₀ : Set M) : DTAPState M L where
  activeResources := M₀
  busyResources := ∅
  activeCases := 0
  busyCases := 0
  assignments := ∅
  decisionStep := 0

@[simp, grind =]
lemma DTAPState.initial_activeResources (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).activeResources = M₀ := by rfl

@[simp, grind =]
lemma DTAPState.initial_busyResources (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).busyResources = ∅ := by rfl

@[simp, grind =]
lemma DTAPState.initial_activeCases (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).activeCases = 0 := by rfl

@[simp, grind =]
lemma DTAPState.initial_busyCases (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).busyCases = 0 := by rfl

@[simp, grind =]
lemma DTAPState.initial_assignments (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).assignments = ∅ := by rfl

@[simp, grind =]
lemma DTAPState.initial_decisionStep (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).decisionStep = 0 := by rfl

/-- Total number `|C^a_τ| + |C^b_τ|` of active and busy cases currently in the system. -/
def DTAPState.systemCaseCount (s : DTAPState M L) : ℕ :=
  Multiset.card s.activeCases + Multiset.card s.busyCases

lemma DTAPState.systemCaseCount_def :
    (DTAPState.systemCaseCount (M := M) (L := L)) =
      fun s ↦ Multiset.card s.activeCases + Multiset.card s.busyCases := by rfl

@[simp, grind =]
lemma DTAPState.systemCaseCount_apply (s : DTAPState M L) :
    s.systemCaseCount = Multiset.card s.activeCases + Multiset.card s.busyCases := by rfl

/-- Structural state invariants from Definition 3.2: active and busy resource pools are
disjoint, and every assignment tuple `(m, c, τ_comp) ∈ B_τ` references a busy resource `m ∈ M^b_τ`
and a busy case `c ∈ C^b_τ`. -/
structure DTAPState.WellFormed (s : DTAPState M L) : Prop where
  /-- Active and busy resource subsets are disjoint. -/
  disjoint_resources : Disjoint s.activeResources s.busyResources
  /-- Every ongoing assignment uses a resource recorded in `M^b_τ`. -/
  assignment_resource_mem : ∀ b ∈ s.assignments, b.resource ∈ s.busyResources
  /-- Every ongoing assignment works on a case recorded in `C^b_τ`. -/
  assignment_case_mem : ∀ b ∈ s.assignments, b.taskCase ∈ s.busyCases

/-- Every initial state `DTAPState.initial M₀` is structurally well-formed. -/
theorem DTAPState.wellFormed_initial (M₀ : Set M) :
    (DTAPState.initial (L := L) M₀).WellFormed where
  disjoint_resources := Set.disjoint_empty M₀
  assignment_resource_mem := by simp
  assignment_case_mem := by simp

/-- Feasibility of assigning resource `m` to an active case `c` in state `s`: `m ∈ M^a_τ`,
`c ∈ C^a_τ`, and `(c.activity, m) ∈ G`. -/
def DTAPState.IsFeasibleCaseAssignment [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (m : M) (c : DTAPCase L) : Prop :=
  m ∈ s.activeResources ∧ c ∈ s.activeCases ∧ (c.activity, m) ∈ P.resourcePairs

@[grind =]
lemma DTAPState.isFeasibleCaseAssignment_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    s.IsFeasibleCaseAssignment P m c ↔
      m ∈ s.activeResources ∧ c ∈ s.activeCases ∧ (c.activity, m) ∈ P.resourcePairs := by rfl

/-- Feasibility of an `(activity, resource)` pair `(l, m) ∈ G` in state `s`: `m ∈ M^a_τ` and at
least one active case in `C^a_τ` has current activity `l`. -/
def DTAPState.IsFeasiblePair [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (l : L) (m : M) : Prop :=
  (l, m) ∈ P.resourcePairs ∧ m ∈ s.activeResources ∧ ∃ c ∈ s.activeCases, c.activity = l

@[grind =]
lemma DTAPState.isFeasiblePair_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) (l : L) (m : M) :
    s.IsFeasiblePair P l m ↔
      (l, m) ∈ P.resourcePairs ∧ m ∈ s.activeResources ∧ ∃ c ∈ s.activeCases, c.activity = l :=
  by rfl

/-- Whether at least one resource-to-activity assignment is feasible in state `s`. -/
def DTAPState.HasFeasibleAssignment [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) : Prop :=
  ∃ l m, s.IsFeasiblePair P l m

lemma DTAPState.hasFeasibleAssignment_iff [Fintype M] [Fintype L]
    (P : DTAPInstance M L) (s : DTAPState M L) :
    s.HasFeasibleAssignment P ↔ ∃ l m, s.IsFeasiblePair P l m := by rfl

/-- Whenever a feasible assignment exists in state `s`, the active-case multiset `C^a_τ` is
nonempty. -/
theorem DTAPState.HasFeasibleAssignment.activeCases_ne_zero [Fintype M] [Fintype L]
    {P : DTAPInstance M L} {s : DTAPState M L} (h : s.HasFeasibleAssignment P) :
    s.activeCases ≠ 0 := by
  rcases h with ⟨_, _, _, _, c, hc, _⟩
  exact Multiset.ne_zero_iff_exists_mem.mpr ⟨c, hc⟩

end DTAPStateAPI

/-! ### 3. Concrete Non-Degenerate Loan-Application DTAP Instance -/

/-- Concrete 2-resource (`Fin 2`), 3-activity (`0 = Start`, `1 = Review`, `2 = End`), weekly
168-hour calendar DTAP instance witnessing joint satisfiability of `DTAPInstance`. -/
def loanProcessDTAP : DTAPInstance (Fin 2) (Fin 3) where
  startAct := 0
  endAct := 2
  startAct_ne_endAct := by decide
  resourcePairs := { p : Fin 3 × Fin 2 | p.1 ≠ 2 }
  fComp := fun g ↦ if (g.1.2 : ℕ) = 0 then (2, 1) else (3, 1)
  fComp_mean_pos := fun g ↦ by split_ifs <;> norm_num
  fComp_std_pos := fun g ↦ by split_ifs <;> norm_num
  fTrans := fun l ↦
    if l = 0 then PMF.pure 1
    else PMF.pure 2
  exists_end_reachable := ⟨1, by simp⟩
  calendarPeriod := 168
  calendarPeriod_pos := by decide
  calendar := fun _ ↦ 2
  resourceWeight := fun m ↦ if (m : ℕ) = 0 then 2 else 1
  sum_resourceWeight_pos := by decide
  arrivalRate := 1
  arrivalRate_pos := by norm_num
  horizon := 10
  horizon_pos := by norm_num

@[simp, grind =]
lemma loanProcessDTAP_startAct : loanProcessDTAP.startAct = 0 := by rfl

@[simp, grind =]
lemma loanProcessDTAP_endAct : loanProcessDTAP.endAct = 2 := by rfl

@[simp, grind =]
lemma loanProcessDTAP_horizon : loanProcessDTAP.horizon = 10 := by rfl

@[simp, grind =]
lemma loanProcessDTAP_calendar (k : Fin loanProcessDTAP.calendarPeriod) :
    loanProcessDTAP.calendar k = 2 := by rfl

@[simp, grind =]
lemma loanProcessDTAP_arrivalRate : loanProcessDTAP.arrivalRate = 1 := by rfl

@[simp, grind =]
lemma mem_loanProcessDTAP_resourcePairs_iff (p : Fin 3 × Fin 2) :
    p ∈ loanProcessDTAP.resourcePairs ↔ p.1 ≠ 2 := by rfl

@[simp, grind =]
lemma loanProcessDTAP_fTrans_zero : loanProcessDTAP.fTrans 0 = PMF.pure 1 := by rfl

@[simp, grind =]
lemma loanProcessDTAP_fComp (g : loanProcessDTAP.resourcePairs) :
    loanProcessDTAP.fComp g = if (g.1.2 : ℕ) = 0 then (2, 1) else (3, 1) := by rfl

@[simp, grind =]
lemma loanProcessDTAP_fTrans_one : loanProcessDTAP.fTrans 1 = PMF.pure 2 := by
  change (if (1 : Fin 3) = 0 then PMF.pure 1 else PMF.pure 2) = PMF.pure 2
  simp

end Papers.arxiv_2504_19933
