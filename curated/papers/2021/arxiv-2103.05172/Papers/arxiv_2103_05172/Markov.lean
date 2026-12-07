module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Fast Quantized Average Consensus over Static and Dynamic
   Directed Graphs", arXiv:2103.05172 (v1), https://arxiv.org/abs/2103.05172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2103_05172.Defs

/-!
# Step Transition Tables, Infinite-Horizon Trajectory Measures, and Token Walk Marginals

This module constructs the canonical infinite-horizon Markov trajectory probability space for the
mass-splitting quantized consensus algorithms (Algorithms 1 and 2) from Rikos, Hadjicostis, and
Johansson (*Fast Quantized Average Consensus over Static and Dynamic Directed Graphs*,
arXiv:2103.05172v1):

1. **Step transition tables and one-step probability mass functions**:
   - Step transition tables `StepTable V := V → V → V` specifying, for each moving token `l : V`
     and current vertex `u : V`, the destination vertex `ξ l u : V`.
   - Probability weights `stepTableProb` and probability mass function `stepTablePMF`, normalization
     `sum_stepTableProb`, support inclusion in the reflexive closure of the graph
     (`eq_or_adj_of_stepTableProb_pos`), and exact joint token-routing marginal
     `sum_stepTableProb_routing_eq`.
2. **Infinite-horizon trajectory probability space and coupled execution**:
   - Infinite-horizon trajectory probability measure `trajectoryMeasure` on `ℕ → StepTable V` via
     `MeasureTheory.Measure.infinitePi`, together with its `IsProbabilityMeasure` instance.
   - Infinite-horizon state evolution `runTrajectory` and finite-window evolution `runFinSteps`
     with joint probability weights `finStepsProb`, bridged to `runSteps` via `trajectoryRouting`.
   - Measurability of prefix cylinders (`measurableSet_prefixCylinder`), finite-prefix events
     (`measurableSet_prefix_event`), horizon-`K` state events (`measurableSet_runTrajectory_event`),
     and tail state events (`measurableSet_forall_ge_runTrajectory_event`).
3. **Multi-token random-walk marginals and cylinder measure bridges**:
   - Exact multi-token location marginal identity `sum_finStepsProb_loc_eq` proving that the
     `n` moving tokens execute independent Markov walks with joint location probability
     $\prod_{l \in V} (\mathcal{B}[k_0 + K - 1] \cdots \mathcal{B}[k_0])_{\mathrm{dest}(l),\,
     \mathrm{loc}(l)}$.
   - Exact all-tokens gathering identity `sum_finStepsProb_all_at_eq` and lower bound
     `le_sum_finStepsProb_all_at`.
   - Prefix cylinder bridge `trajectoryMeasure_runTrajectory_eq_ofReal_sum` equating the infinite
     product measure of any horizon-`K` state event to the finite sum over `Fin K → StepTable V`.

## Main declarations

- `Papers.arxiv_2103_05172.StepTable`, `Papers.arxiv_2103_05172.prefixCylinder`,
  `Papers.arxiv_2103_05172.stepTableProb`, `Papers.arxiv_2103_05172.stepTablePMF`,
  `Papers.arxiv_2103_05172.trajectoryMeasure`
- `Papers.arxiv_2103_05172.runTrajectory`, `Papers.arxiv_2103_05172.trajectoryRouting`,
  `Papers.arxiv_2103_05172.runFinSteps`, `Papers.arxiv_2103_05172.finStepsProb`
- `Papers.arxiv_2103_05172.measurableSet_prefixCylinder`,
  `Papers.arxiv_2103_05172.measurableSet_prefix_event`,
  `Papers.arxiv_2103_05172.measurableSet_runTrajectory_event`,
  `Papers.arxiv_2103_05172.measurableSet_forall_ge_runTrajectory_event`
- `Papers.arxiv_2103_05172.sum_stepTableProb_routing_eq`,
  `Papers.arxiv_2103_05172.sum_finStepsProb_loc_eq`,
  `Papers.arxiv_2103_05172.sum_finStepsProb_all_at_eq`,
  `Papers.arxiv_2103_05172.le_sum_finStepsProb_all_at`,
  `Papers.arxiv_2103_05172.trajectoryMeasure_runTrajectory_eq_ofReal_sum`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Sections 4.1 and 5.1 (``,
    ``, coupled `n`-token Markov chain interpretation of
    Algorithms 1 and 2 for Theorems 1 and 2): `StepTable`, `stepTableProb`, `stepTablePMF`,
    `trajectoryMeasure`, `runTrajectory`, `runFinSteps`, `finStepsProb`,
    `sum_stepTableProb_routing_eq`, `sum_finStepsProb_loc_eq`, `sum_finStepsProb_all_at_eq`,
    `le_sum_finStepsProb_all_at`, `measurableSet_runTrajectory_event`,
    `trajectoryMeasure_runTrajectory_eq_ofReal_sum`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2103_05172

section TrajectoryMeasure

/-- A one-step token transition table `ξ : StepTable V` specifies for each moving token `l : V` and
current vertex `u : V` the destination vertex `ξ l u : V` selected if token `l` is at vertex `u`. -/
abbrev StepTable (V : Type*) := V → V → V

variable {V : Type*}

/-- The elementary prefix cylinder `{ξ : ℕ → StepTable V | (fun i : Fin K ↦ ξ i.1) = η}` fixing the
first `K` step transition tables to `η : Fin K → StepTable V`. -/
def prefixCylinder (K : ℕ) (η : Fin K → StepTable V) : Set (ℕ → StepTable V) :=
  {ξ : ℕ → StepTable V | (fun i : Fin K ↦ ξ i.1) = η}

/-- Definitional unfolding of `prefixCylinder`. -/
lemma prefixCylinder_def (K : ℕ) (η : Fin K → StepTable V) :
    prefixCylinder K η = {ξ : ℕ → StepTable V | (fun i : Fin K ↦ ξ i.1) = η} := by rfl

@[simp, grind =] theorem mem_prefixCylinder_iff {K : ℕ} {η : Fin K → StepTable V}
    {ξ : ℕ → StepTable V} :
    ξ ∈ prefixCylinder K η ↔ (fun i : Fin K ↦ ξ i.1) = η := by rfl

/-- Representation of `prefixCylinder K η` as a measurable box `Set.pi (Finset.range K) ...`. -/
theorem prefixCylinder_eq_pi (K : ℕ) (η : Fin K → StepTable V) :
    prefixCylinder K η =
      Set.pi (Finset.range K) (fun k ↦ if hk : k < K then {η ⟨k, hk⟩} else Set.univ) := by
  ext ξ
  simp only [mem_prefixCylinder_iff, funext_iff, Fin.forall_iff, Set.mem_pi, Finset.mem_coe,
    Finset.mem_range]
  constructor
  · intro h k hk
    simp [hk, funext fun l ↦ funext fun u ↦ h k hk l u]
  · intro h k hk l u
    have hk' := h k hk
    simp only [hk, ↓reduceDIte, Set.mem_singleton_iff] at hk'
    exact congr_fun (congr_fun hk' l) u

/-- Every elementary prefix cylinder `prefixCylinder K η` is measurable on `ℕ → StepTable V`. -/
theorem measurableSet_prefixCylinder [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (K : ℕ) (η : Fin K → StepTable V) :
    MeasurableSet (prefixCylinder K η) := by
  rw [prefixCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

/-- Every event on `ℕ → StepTable V` depending only on the first `K` step transition tables is
measurable when `V` is finite with the discrete measurable space. -/
theorem measurableSet_prefix_event [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (K : ℕ) (Q : (Fin K → StepTable V) → Prop) :
    MeasurableSet {ξ : ℕ → StepTable V | Q (fun i : Fin K ↦ ξ i.1)} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hset :
      {ξ : ℕ → StepTable V | Q (fun i : Fin K ↦ ξ i.1)} =
        ⋃ η ∈ Finset.univ.filter Q, prefixCylinder K η := by
    ext ξ; simp
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun η _ ↦ measurableSet_prefixCylinder K η

variable [Fintype V]

/-- Product-distribution identity on `StepTable V`: summing `∏ l, ∏ u, F l u (ξ l u)` over all
tables `ξ : StepTable V` factors as `∏ l, ∏ u, ∑ v, F l u v`. -/
theorem sum_stepTable_prod [DecidableEq V] (F : V → V → V → ℝ) :
    (∑ ξ : StepTable V, ∏ l : V, ∏ u : V, F l u (ξ l u)) =
      ∏ l : V, ∏ u : V, ∑ v : V, F l u v := by
  rw [← Fintype.prod_sum (fun (l : V) (g : V → V) ↦ ∏ u : V, F l u (g u))]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← Fintype.prod_sum (fun u v ↦ F l u v)]

/-- The probability weight `∏ l : V, ∏ u : V, transitionMatrix H (ξ l u) u` of a step transition
table `ξ : StepTable V` over a digraph `H : Digraph V`. -/
noncomputable def stepTableProb (H : Digraph V) (ξ : StepTable V) : ℝ :=
  ∏ l : V, ∏ u : V, transitionMatrix H (ξ l u) u

/-- Definitional unfolding of `stepTableProb`. -/
lemma stepTableProb_def (H : Digraph V) (ξ : StepTable V) :
    stepTableProb H ξ = ∏ l : V, ∏ u : V, transitionMatrix H (ξ l u) u := by rfl

/-- Non-negativity of `stepTableProb H ξ`. -/
theorem stepTableProb_nonneg (H : Digraph V) (ξ : StepTable V) :
    0 ≤ stepTableProb H ξ := by
  rw [stepTableProb_def]
  exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ transitionMatrix_nonneg H _ _

/-- On any loopless finite digraph `H`, the step table probabilities `stepTableProb H ξ` sum to `1`
over `StepTable V`. -/
theorem sum_stepTableProb [DecidableEq V] {H : Digraph V} (hH : H.IsLoopless) :
    ∑ ξ : StepTable V, stepTableProb H ξ = 1 := by
  simp_rw [stepTableProb_def]
  rw [sum_stepTable_prod (fun _ u v ↦ transitionMatrix H v u)]
  simp_rw [sum_transitionMatrix_col hH, Finset.prod_const_one]

/-- If `stepTableProb H ξ > 0`, then for every token `l : V` and vertex `u : V`, the transition
`u → ξ l u` lies in the reflexive closure of `H` (`ξ l u = u ∨ H.Adj u (ξ l u)`). -/
theorem eq_or_adj_of_stepTableProb_pos {H : Digraph V} {ξ : StepTable V}
    (hpos : 0 < stepTableProb H ξ) (l u : V) :
    ξ l u = u ∨ H.Adj u (ξ l u) := by
  rw [← transitionMatrix_pos_iff H (ξ l u) u]
  by_contra hnot
  have h0 : transitionMatrix H (ξ l u) u = 0 :=
    le_antisymm (not_lt.mp hnot) (transitionMatrix_nonneg H (ξ l u) u)
  have hprod_u : (∏ w : V, transitionMatrix H (ξ l w) w) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) h0
  have hprod_l : stepTableProb H ξ = 0 := by
    rw [stepTableProb_def]
    exact Finset.prod_eq_zero (Finset.mem_univ l) hprod_u
  linarith

/-- Exact joint token-routing marginal of `stepTableProb`: given any current token location map
`loc : V → V` and target destination map `σ : V → V` on a loopless digraph `H`, the sum of
`stepTableProb H ξ` over all tables `ξ` routing each token `l` from `loc l` to `σ l` equals
`∏ l : V, transitionMatrix H (σ l) (loc l)`. -/
theorem sum_stepTableProb_routing_eq [DecidableEq V] {H : Digraph V} (hH : H.IsLoopless)
    (loc σ : V → V) :
    (∑ ξ : StepTable V, if (∀ l : V, ξ l (loc l) = σ l) then stepTableProb H ξ else 0) =
      ∏ l : V, transitionMatrix H (σ l) (loc l) := by
  let F : V → V → V → ℝ := fun l u v ↦
    if u = loc l then (if v = σ l then transitionMatrix H v u else 0)
    else transitionMatrix H v u
  have hterm :
      ∀ ξ : StepTable V,
        (if (∀ l : V, ξ l (loc l) = σ l) then stepTableProb H ξ else 0) =
          ∏ l : V, ∏ u : V, F l u (ξ l u) := by
    intro ξ
    split_ifs with h
    · rw [stepTableProb_def]
      refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
      dsimp only [F]
      split_ifs with hu hv
      · rfl
      · exact (hv (hu ▸ h l)).elim
      · rfl
    · push Not at h
      obtain ⟨l₀, hl₀⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (loc l₀)) ?_
      simp [F, hl₀]
  simp_rw [hterm]
  rw [sum_stepTable_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hinner :
      ∀ u : V,
        (∑ v : V, F l u v) =
          if u = loc l then transitionMatrix H (σ l) (loc l) else 1 := by
    intro u
    dsimp only [F]
    split_ifs with hu
    · subst hu; simp
    · exact sum_transitionMatrix_col hH u
  simp_rw [hinner]
  simp

/-- The probability mass function (`PMF (StepTable V)`) on one-step transition tables induced by a
loopless finite digraph `H`. -/
noncomputable def stepTablePMF (H : Digraph V) (hH : H.IsLoopless) : PMF (StepTable V) := by
  classical
  exact PMF.ofFintype (fun ξ ↦ ENNReal.ofReal (stepTableProb H ξ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ ↦ stepTableProb_nonneg H ξ),
      sum_stepTableProb hH, ENNReal.ofReal_one])

@[simp, grind =] theorem stepTablePMF_apply (H : Digraph V) (hH : H.IsLoopless)
    (ξ : StepTable V) :
    stepTablePMF H hH ξ = ENNReal.ofReal (stepTableProb H ξ) := by
  classical simp [stepTablePMF]

/-- The infinite-horizon trajectory probability measure on `ℕ → StepTable V` for a sequence of
loopless digraphs `G : ℕ → Digraph V`, defined as the countable product measure
`Measure.infinitePi` of `(stepTablePMF (G k) (hG k)).toMeasure`. -/
noncomputable def trajectoryMeasure [MeasurableSpace V] (G : ℕ → Digraph V)
    (hG : ∀ k : ℕ, (G k).IsLoopless) : Measure (ℕ → StepTable V) :=
  Measure.infinitePi (fun k ↦ (stepTablePMF (G k) (hG k)).toMeasure)

/-- Definitional unfolding of `trajectoryMeasure`. -/
lemma trajectoryMeasure_def [MeasurableSpace V] (G : ℕ → Digraph V)
    (hG : ∀ k : ℕ, (G k).IsLoopless) :
    trajectoryMeasure G hG =
      Measure.infinitePi (fun k ↦ (stepTablePMF (G k) (hG k)).toMeasure) := by rfl

/-- `trajectoryMeasure G hG` is a probability measure on `ℕ → StepTable V`. -/
scoped instance instIsProbabilityMeasureTrajectoryMeasure [MeasurableSpace V] (G : ℕ → Digraph V)
    (hG : ∀ k : ℕ, (G k).IsLoopless) :
    IsProbabilityMeasure (trajectoryMeasure G hG) := by
  rw [trajectoryMeasure_def]; infer_instance

/-- State trajectory `runTrajectory ord y₀ ξ k` of the mass-splitting token state machine driven by
an infinite sequence of step transition tables `ξ : ℕ → StepTable V`. -/
noncomputable def runTrajectory (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) : ℕ → AlgState V
  | 0 => initState y₀
  | k + 1 =>
    let sk := runTrajectory ord y₀ ξ k
    sk.stepState ord (fun l ↦ ξ k l (sk.loc l))

/-- At `k = 0`, `runTrajectory ord y₀ ξ 0 = initState y₀`. -/
@[simp] theorem runTrajectory_zero (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) :
    runTrajectory ord y₀ ξ 0 = initState y₀ := by rfl

/-- One-step recurrence for `runTrajectory`. -/
@[simp] theorem runTrajectory_succ (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) (k : ℕ) :
    runTrajectory ord y₀ ξ (k + 1) =
      (runTrajectory ord y₀ ξ k).stepState ord
        (fun l ↦ ξ k l ((runTrajectory ord y₀ ξ k).loc l)) := by rfl

/-- Induced step-routing sequence `trajectoryRouting ord y₀ ξ` matching `runTrajectory` to
`runSteps`. -/
noncomputable def trajectoryRouting (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) (k : ℕ) (l : V) : V :=
  ξ k l ((runTrajectory ord y₀ ξ k).loc l)

/-- Definitional unfolding of `trajectoryRouting`. -/
lemma trajectoryRouting_def (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) (k : ℕ) (l : V) :
    trajectoryRouting ord y₀ ξ k l = ξ k l ((runTrajectory ord y₀ ξ k).loc l) := by rfl

/-- Bridge from `runTrajectory` to `runSteps`: `runTrajectory ord y₀ ξ k` coincides with
`runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k` at every step `k : ℕ`. -/
theorem runTrajectory_eq_runSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) (k : ℕ) :
    runTrajectory ord y₀ ξ k = runSteps ord y₀ (trajectoryRouting ord y₀ ξ) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runTrajectory_succ, runSteps_succ, ← ih]; rfl

/-- Finite-horizon `K`-step execution `runFinSteps ord s K η` starting from an arbitrary state
`s : AlgState V` driven by `η : Fin K → StepTable V`. -/
noncomputable def runFinSteps (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) :
    ∀ (K : ℕ), (Fin K → StepTable V) → AlgState V
  | 0, _ => s
  | K + 1, η =>
    let sK := runFinSteps ord s K (fun i ↦ η i.castSucc)
    sK.stepState ord (fun l ↦ η (Fin.last K) l (sK.loc l))

/-- At `K = 0`, `runFinSteps ord s 0 η = s`. -/
@[simp] theorem runFinSteps_zero (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (η : Fin 0 → StepTable V) :
    runFinSteps ord s 0 η = s := by rfl

/-- At `K + 1`, `runFinSteps` advances the `K`-step prefix by `η (Fin.last K)`. -/
@[simp] theorem runFinSteps_succ (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (K : ℕ)
    (η : Fin (K + 1) → StepTable V) :
    runFinSteps ord s (K + 1) η =
      (runFinSteps ord s K (fun i ↦ η i.castSucc)).stepState ord
        (fun l ↦ η (Fin.last K) l ((runFinSteps ord s K (fun i ↦ η i.castSucc)).loc l)) := by rfl

/-- At horizon `K`, `runTrajectory ord y₀ ξ K` depends only on the first `K` tables
`fun i : Fin K ↦ ξ i.1` via `runFinSteps`. -/
theorem runTrajectory_eq_runFinSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ξ : ℕ → StepTable V) (K : ℕ) :
    runTrajectory ord y₀ ξ K = runFinSteps ord (initState y₀) K (fun i : Fin K ↦ ξ i.1) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [runTrajectory_succ, runFinSteps_succ, ih]; rfl

/-- Measurability of any horizon-`K` state event `{ξ | P (runTrajectory ord y₀ ξ K)}` on
`ℕ → StepTable V`. -/
theorem measurableSet_runTrajectory_event [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (K : ℕ) (P : AlgState V → Prop) :
    MeasurableSet {ξ : ℕ → StepTable V | P (runTrajectory ord y₀ ξ K)} := by
  simp_rw [runTrajectory_eq_runFinSteps ord y₀ _ K]
  exact measurableSet_prefix_event K (fun η ↦ P (runFinSteps ord (initState y₀) K η))

/-- Measurability of the tail event `{ξ | ∀ k ≥ k₀, P (runTrajectory ord y₀ ξ k)}` on
`ℕ → StepTable V`. -/
theorem measurableSet_forall_ge_runTrajectory_event [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (k₀ : ℕ)
    (P : AlgState V → Prop) :
    MeasurableSet {ξ : ℕ → StepTable V | ∀ k ≥ k₀, P (runTrajectory ord y₀ ξ k)} := by
  have hEq :
      {ξ : ℕ → StepTable V | ∀ k ≥ k₀, P (runTrajectory ord y₀ ξ k)} =
        ⋂ (k : ℕ) (_ : k ≥ k₀), {ξ : ℕ → StepTable V | P (runTrajectory ord y₀ ξ k)} := by
    ext ξ; simp
  rw [hEq]
  exact MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_runTrajectory_event ord y₀ k P

/-- The joint probability weight `∏ i : Fin K, stepTableProb (G (k₀ + i.1)) (η i)` of a finite
`K`-step sequence of transition tables `η : Fin K → StepTable V` starting at time step `k₀`. -/
noncomputable def finStepsProb (G : ℕ → Digraph V) (k₀ K : ℕ) (η : Fin K → StepTable V) : ℝ :=
  ∏ i : Fin K, stepTableProb (G (k₀ + i.1)) (η i)

/-- Definitional unfolding of `finStepsProb`. -/
lemma finStepsProb_def (G : ℕ → Digraph V) (k₀ K : ℕ) (η : Fin K → StepTable V) :
    finStepsProb G k₀ K η = ∏ i : Fin K, stepTableProb (G (k₀ + i.1)) (η i) := by rfl

/-- At `K = 0`, `finStepsProb G k₀ 0 η = 1`. -/
@[simp] theorem finStepsProb_zero (G : ℕ → Digraph V) (k₀ : ℕ) (η : Fin 0 → StepTable V) :
    finStepsProb G k₀ 0 η = 1 := by
  simp [finStepsProb_def]

/-- At `K + 1`, `finStepsProb` factors into the `K`-step prefix weight times the last-step table
weight. -/
theorem finStepsProb_succ (G : ℕ → Digraph V) (k₀ K : ℕ) (η : Fin (K + 1) → StepTable V) :
    finStepsProb G k₀ (K + 1) η =
      finStepsProb G k₀ K (fun i ↦ η i.castSucc) *
        stepTableProb (G (k₀ + K)) (η (Fin.last K)) := by
  simp [finStepsProb_def, Fin.prod_univ_castSucc]

/-- Non-negativity of `finStepsProb G k₀ K η`. -/
theorem finStepsProb_nonneg (G : ℕ → Digraph V) (k₀ K : ℕ) (η : Fin K → StepTable V) :
    0 ≤ finStepsProb G k₀ K η := by
  rw [finStepsProb_def]
  exact Finset.prod_nonneg fun i _ ↦ stepTableProb_nonneg (G (k₀ + i.1)) (η i)

/-- Non-dependent `snoc` operation appending a single value `ξ : α` to `η₀ : Fin K → α`. -/
def snocFinTables {α : Type*} {K : ℕ} (η₀ : Fin K → α) (ξ : α) : Fin (K + 1) → α :=
  fun i ↦ if h : i.1 < K then η₀ ⟨i.1, h⟩ else ξ

/-- Definitional unfolding of `snocFinTables`. -/
lemma snocFinTables_def {α : Type*} {K : ℕ} (η₀ : Fin K → α) (ξ : α) :
    snocFinTables η₀ ξ = fun i ↦ if h : i.1 < K then η₀ ⟨i.1, h⟩ else ξ := by rfl

@[simp] theorem snocFinTables_castSucc {α : Type*} {K : ℕ} (η₀ : Fin K → α) (ξ : α)
    (i : Fin K) : snocFinTables η₀ ξ i.castSucc = η₀ i := by
  simp [snocFinTables, i.2]

@[simp] theorem snocFinTables_last {α : Type*} {K : ℕ} (η₀ : Fin K → α) (ξ : α) :
    snocFinTables η₀ ξ (Fin.last K) = ξ := by
  simp [snocFinTables, Fin.last]

/-- Equivalence splitting `Fin (K + 1) → α` into `(Fin K → α) × α` via `snocFinTables`. -/
def finSuccPiEquiv (K : ℕ) (α : Type*) : ((Fin K → α) × α) ≃ (Fin (K + 1) → α) where
  toFun p := snocFinTables p.1 p.2
  invFun η := (fun i ↦ η i.castSucc, η (Fin.last K))
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
  right_inv η := by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp

/-- Reindexing a sum over `Fin (K + 1) → StepTable V` as a double sum over
`η₀ : Fin K → StepTable V` and `ξ : StepTable V` via `snocFinTables`. -/
theorem sum_finSteps_succ [DecidableEq V] {M : Type*} [AddCommMonoid M] (K : ℕ)
    (F : (Fin (K + 1) → StepTable V) → M) :
    (∑ η : (Fin (K + 1) → StepTable V), F η) =
      ∑ η₀ : (Fin K → StepTable V), ∑ ξ : StepTable V, F (snocFinTables η₀ ξ) := by
  rw [← (finSuccPiEquiv K (StepTable V)).sum_comp, Fintype.sum_prod_type]; rfl

/-- Evaluation of `runFinSteps` on `snocFinTables η₀ ξ`. -/
theorem runFinSteps_snocFinTables (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (K : ℕ) (η₀ : Fin K → StepTable V) (ξ : StepTable V) :
    runFinSteps ord s (K + 1) (snocFinTables η₀ ξ) =
      (runFinSteps ord s K η₀).stepState ord
        (fun l ↦ ξ l ((runFinSteps ord s K η₀).loc l)) := by
  have hcast : (fun i : Fin K ↦ (snocFinTables η₀ ξ) i.castSucc) = η₀ := by ext i; simp
  rw [runFinSteps_succ, hcast, snocFinTables_last]

/-- Evaluation of `finStepsProb` on `snocFinTables η₀ ξ`. -/
@[simp] theorem finStepsProb_snocFinTables (G : ℕ → Digraph V) (k₀ K : ℕ)
    (η₀ : Fin K → StepTable V) (ξ : StepTable V) :
    finStepsProb G k₀ (K + 1) (snocFinTables η₀ ξ) =
      finStepsProb G k₀ K η₀ * stepTableProb (G (k₀ + K)) ξ := by
  have hcast : (fun i : Fin K ↦ (snocFinTables η₀ ξ) i.castSucc) = η₀ := by ext i; simp
  rw [finStepsProb_succ, hcast, snocFinTables_last]

/-- Normalization of `finStepsProb`: when every `G k` is loopless, the weights
`finStepsProb G k₀ K η` sum to `1` over all `η : Fin K → StepTable V`. -/
theorem sum_finStepsProb [DecidableEq V] {G : ℕ → Digraph V}
    (hG : ∀ k : ℕ, (G k).IsLoopless) (k₀ K : ℕ) :
    ∑ η : (Fin K → StepTable V), finStepsProb G k₀ K η = 1 := by
  induction K with
  | zero => simp [finStepsProb_zero]
  | succ K ih =>
    rw [sum_finSteps_succ]
    simp_rw [finStepsProb_snocFinTables, ← Finset.mul_sum, sum_stepTableProb (hG (k₀ + K)),
      mul_one, ih]

/-- Exact multi-token location marginal identity: after `K` steps starting at time `k₀` from any
state `s : AlgState V`, the probability under `finStepsProb G k₀ K` that the moving-token location
map `(runFinSteps ord s K η).loc` equals `dest : V → V` is the product
`∏ l : V, matrixSeqProd (dynTransitionMatrix G) k₀ K (dest l) (s.loc l)` of the individual
time-inhomogeneous Markov chain transition probabilities. -/
theorem sum_finStepsProb_loc_eq [DecidableEq V] (ord : V ≃ Fin (Fintype.card V))
    {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless) (k₀ K : ℕ) (s : AlgState V)
    (dest : V → V) :
    (∑ η : (Fin K → StepTable V),
      if (runFinSteps ord s K η).loc = dest then finStepsProb G k₀ K η else 0) =
      ∏ l : V, matrixSeqProd (dynTransitionMatrix G) k₀ K (dest l) (s.loc l) := by
  induction K generalizing dest with
  | zero =>
    rw [matrixSeqProd_zero]
    simp only [runFinSteps_zero, finStepsProb_zero, Finset.sum_ite_irrel, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · have hex : ∃ l : V, dest l ≠ s.loc l := by
        by_contra hall; push Not at hall
        exact h (funext fun l ↦ (hall l).symm)
      obtain ⟨l₀, hl₀⟩ := hex
      symm
      rw [smul_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
      simp [hl₀]
  | succ K ih =>
    rw [sum_finSteps_succ]
    simp_rw [runFinSteps_snocFinTables, stepState_loc, finStepsProb_snocFinTables, funext_iff]
    have hinner :
        ∀ η₀ : Fin K → StepTable V,
          (∑ ξ : StepTable V,
            if (∀ l : V, ξ l ((runFinSteps ord s K η₀).loc l) = dest l) then
              finStepsProb G k₀ K η₀ * stepTableProb (G (k₀ + K)) ξ
            else 0) =
            finStepsProb G k₀ K η₀ *
              ∏ l : V,
                transitionMatrix (G (k₀ + K)) (dest l) ((runFinSteps ord s K η₀).loc l) := by
      intro η₀
      rw [← sum_stepTableProb_routing_eq (hG (k₀ + K)) (runFinSteps ord s K η₀).loc dest,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hinner]
    have hfiber :
        (∑ η₀ : (Fin K → StepTable V),
          finStepsProb G k₀ K η₀ *
            ∏ l : V,
              transitionMatrix (G (k₀ + K)) (dest l) ((runFinSteps ord s K η₀).loc l)) =
          ∑ mid : (V → V),
            (∑ η₀ : (Fin K → StepTable V),
              if (runFinSteps ord s K η₀).loc = mid then finStepsProb G k₀ K η₀ else 0) *
              ∏ l : V, transitionMatrix (G (k₀ + K)) (dest l) (mid l) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
      have hite :
          ∀ mid : V → V,
            (if (runFinSteps ord s K η₀).loc = mid then finStepsProb G k₀ K η₀ else 0) *
              (∏ l : V, transitionMatrix (G (k₀ + K)) (dest l) (mid l)) =
              if (runFinSteps ord s K η₀).loc = mid then
                finStepsProb G k₀ K η₀ *
                  ∏ l : V, transitionMatrix (G (k₀ + K)) (dest l) (mid l)
              else 0 := by
        intro mid; split_ifs <;> ring
      simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hfiber]
    simp_rw [ih]
    have hprod_mul :
        ∀ mid : V → V,
          (∏ l : V, matrixSeqProd (dynTransitionMatrix G) k₀ K (mid l) (s.loc l)) *
            (∏ l : V, transitionMatrix (G (k₀ + K)) (dest l) (mid l)) =
            ∏ l : V,
              (transitionMatrix (G (k₀ + K)) (dest l) (mid l) *
                matrixSeqProd (dynTransitionMatrix G) k₀ K (mid l) (s.loc l)) := by
      intro mid; rw [mul_comm, ← Finset.prod_mul_distrib]
    simp_rw [hprod_mul]
    rw [← Fintype.prod_sum (fun l u ↦
      transitionMatrix (G (k₀ + K)) (dest l) u *
        matrixSeqProd (dynTransitionMatrix G) k₀ K u (s.loc l))]
    simp_rw [matrixSeqProd_succ, Matrix.mul_apply, dynTransitionMatrix_apply]

/-- Exact all-tokens gathering identity: the probability under `finStepsProb G k₀ K` that all
moving tokens are simultaneously located at node `j : V` after `K` steps starting from state `s` at
time `k₀` equals `∏ l : V, matrixSeqProd (dynTransitionMatrix G) k₀ K j (s.loc l)`. -/
theorem sum_finStepsProb_all_at_eq [DecidableEq V] (ord : V ≃ Fin (Fintype.card V))
    {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless) (k₀ K : ℕ) (s : AlgState V)
    (j : V) :
    (∑ η : (Fin K → StepTable V),
      if (∀ l : V, (runFinSteps ord s K η).loc l = j) then finStepsProb G k₀ K η else 0) =
      ∏ l : V, matrixSeqProd (dynTransitionMatrix G) k₀ K j (s.loc l) := by
  have hiff : ∀ η : Fin K → StepTable V,
      (∀ l : V, (runFinSteps ord s K η).loc l = j) ↔ (runFinSteps ord s K η).loc = fun _ ↦ j :=
    fun _ ↦ funext_iff.symm
  simp_rw [hiff]
  exact sum_finStepsProb_loc_eq ord hG k₀ K s (fun _ ↦ j)

/-- All-tokens gathering probability lower bound: if `0 ≤ p` and every single-token arrival
probability `matrixSeqProd (dynTransitionMatrix G) k₀ K j u` into node `j` over `[k₀, k₀ + K)` is at
least `p`, then the probability that all `n = Fintype.card V` moving tokens simultaneously gather at
node `j` at step `k₀ + K` is at least `p ^ Fintype.card V`. -/
theorem le_sum_finStepsProb_all_at [DecidableEq V] (ord : V ≃ Fin (Fintype.card V))
    {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless) (k₀ K : ℕ) (s : AlgState V) (j : V)
    {p : ℝ} (hp₀ : 0 ≤ p)
    (hp : ∀ u : V, p ≤ matrixSeqProd (dynTransitionMatrix G) k₀ K j u) :
    p ^ Fintype.card V ≤
      ∑ η : (Fin K → StepTable V),
        if (∀ l : V, (runFinSteps ord s K η).loc l = j) then finStepsProb G k₀ K η else 0 := by
  rw [sum_finStepsProb_all_at_eq ord hG k₀ K s j]
  have hpow : p ^ Fintype.card V = ∏ _l : V, p := by rw [Finset.prod_const, Finset.card_univ]
  rw [hpow]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hp₀) (fun l _ ↦ hp (s.loc l))

/-! ### Prefix Cylinder Bridge for `trajectoryMeasure` -/

/-- The infinite-horizon measure `trajectoryMeasure G hG` of an elementary prefix cylinder
`prefixCylinder K η` equals `ENNReal.ofReal (finStepsProb G 0 K η)`. -/
theorem trajectoryMeasure_prefixCylinder [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : ℕ → Digraph V) (hG : ∀ k : ℕ, (G k).IsLoopless) (K : ℕ) (η : Fin K → StepTable V) :
    trajectoryMeasure G hG (prefixCylinder K η) = ENNReal.ofReal (finStepsProb G 0 K η) := by
  rw [trajectoryMeasure_def, prefixCylinder_eq_pi,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod :
      (∏ k ∈ Finset.range K,
        (stepTablePMF (G k) (hG k)).toMeasure
          (if hk : k < K then {η ⟨k, hk⟩} else Set.univ)) =
        ∏ i : Fin K, ENNReal.ofReal (stepTableProb (G i.1) (η i)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [i.2, ↓reduceDIte,
      (stepTablePMF (G i.1) (hG i.1)).toMeasure_apply_singleton (η i) (measurableSet_singleton _),
      stepTablePMF_apply]
  rw [hprod, finStepsProb_def,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ stepTableProb_nonneg (G (0 + i.1)) (η i))]
  simp

/-- Finite-prefix event measure formula: for any predicate `Q : (Fin K → StepTable V) → Prop`,
the `trajectoryMeasure G hG` of `{ξ | Q (fun i : Fin K ↦ ξ i.1)}` equals
`ENNReal.ofReal (∑ η : (Fin K → StepTable V), if Q η then finStepsProb G 0 K η else 0)`. -/
theorem trajectoryMeasure_prefix_eq_ofReal_sum [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : ℕ → Digraph V) (hG : ∀ k : ℕ, (G k).IsLoopless) (K : ℕ)
    (Q : (Fin K → StepTable V) → Prop) [DecidablePred Q] :
    trajectoryMeasure G hG {ξ : ℕ → StepTable V | Q (fun i : Fin K ↦ ξ i.1)} =
      ENNReal.ofReal
        (∑ η : (Fin K → StepTable V), if Q η then finStepsProb G 0 K η else 0) := by
  have hset :
      {ξ : ℕ → StepTable V | Q (fun i : Fin K ↦ ξ i.1)} =
        ⋃ η ∈ Finset.univ.filter Q, prefixCylinder K η := by
    ext ξ; simp
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ.filter Q) : Set (Fin K → StepTable V))
        (prefixCylinder K) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hset, measure_biUnion_finset hdisj (fun η _ ↦ measurableSet_prefixCylinder K η)]
  simp_rw [trajectoryMeasure_prefixCylinder]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ finStepsProb_nonneg G 0 K η), Finset.sum_filter]

/-- Horizon-`K` state event measure bridge: for any state predicate `P : AlgState V → Prop`,
`trajectoryMeasure G hG {ξ | P (runTrajectory ord y₀ ξ K)}` equals
`ENNReal.ofReal` of the sum of `finStepsProb G 0 K η` over `η : Fin K → StepTable V` satisfying
`P (runFinSteps ord (initState y₀) K η)`. -/
theorem trajectoryMeasure_runTrajectory_eq_ofReal_sum [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (G : ℕ → Digraph V) (hG : ∀ k : ℕ, (G k).IsLoopless) (K : ℕ) (P : AlgState V → Prop)
    [DecidablePred P] :
    trajectoryMeasure G hG {ξ : ℕ → StepTable V | P (runTrajectory ord y₀ ξ K)} =
      ENNReal.ofReal
        (∑ η : (Fin K → StepTable V),
          if P (runFinSteps ord (initState y₀) K η) then finStepsProb G 0 K η else 0) := by
  simp_rw [runTrajectory_eq_runFinSteps ord y₀ _ K]
  exact trajectoryMeasure_prefix_eq_ofReal_sum G hG K
    (fun η ↦ P (runFinSteps ord (initState y₀) K η))

end TrajectoryMeasure

end Papers.arxiv_2103_05172
