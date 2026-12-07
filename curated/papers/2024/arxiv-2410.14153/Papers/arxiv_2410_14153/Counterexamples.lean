module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Dusit Niyato,
   Daniel Quevedo, Branka Vucetic, Yonghui Li, "Wireless Human-Machine Collaboration in Industry
   5.0", arXiv:2410.14153 (v1), https://arxiv.org/abs/2410.14153. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14153.Defs
public import Papers.arxiv_2410_14153.HarqChannelDistributions
public import Papers.arxiv_2410_14153.ControlLoopDistributions
public import Papers.arxiv_2410_14153.StabilityAnalysis
public import Papers.arxiv_2410_14153.StabilityRegion
public import Papers.arxiv_2410_14153.CartPoleExperiment
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi

/-!
# Intended-Domain Witnesses and Statement-Errata Counterexamples

Joint non-vacuity witnesses and compiling genuine-carrier disproofs for verified statement
discrepancies in `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`).

## Main declarations

### Joint non-vacuity witnesses
* `whmcWitnessProb`, `whmc_stochastic_stability_witness`: non-degenerate 5D WHMC system on
  `EuclideanSpace ℝ (Fin 5)` starting at `cartPoleInitState` with `N = 2` SH HARQ, two-state
  human lag `{5, 25}`, `pBarM = pBarH = 1 / 2`, and `α = 5 / 4 > 1`, jointly satisfying every
  hypothesis of `whmc_stochastic_stability_of_closedLoopIntervalProb` and concluding
  `IsStochasticallyStable`.
* `machine_only_stochastic_stability_witness`: non-degenerate 5D machine-only system jointly
  satisfying all hypotheses of Proposition 1 (`machine_only_stochastic_stability`).
* `cartPole_machineStepFactor_lt_one`: Section IV-C estimated machine-only gain verification.

### Genuine-carrier errata counterexamples
* `erratum_eq7_openMachineProb_ne_closed`: refutes the closed-loop vs open-loop first equality
  in `\label{Pr_OpenMachineLoop}` (eq. 7, lines 260--263).
* `erratum_eq17_paperShDelayConv_invalid`: refutes the off-by-one convolution index in
  `\label{eq:DistriS-H}` (lines 350--358).
* `erratum_eq19_paperClosedLoopIntervalCondProb_invalid`: refutes the off-by-one conditional
  interval convolution index in `\label{eq:CondiProb}` (lines 382--390).
* `erratum_eq38_markov_lag_nonmultiplicative`: refutes Appendix A (`\label{proofThrem1}`, lines
  731--764) cycle-expectation multiplicativity under `prolongedResponseMatrix` (`\mathbf{M}_h`).
* `erratum_threm1_markov_unbounded`: genuine-carrier counterexample showing Theorem 1
  (`\label{threm:stability}`, eq. 21) and `\label{eq:Error-Free}` (lines 486--490) fail without
  inter-cycle independence even under all standing assumptions and `prolongedResponseMatrix`.
* `erratum_threm1_lt_one_exponent_shift`: counterexample showing literal eq. (21) with exponent `L`
  fails when `Ω < 1` even for constant i.i.d. `L ≡ 3` (repaired by `L - 1`).
* `erratum_coro1_eq23_false_boundary`: refutes Corollary 1(ii) (`\label{eq:linearEqual2}`,
  lines 462--466).
* `erratum_coro1_part3_boundary_nonconvex`: refutes global convexity of the true boundary curve
  $\Lambda(\Omega) = 1 / \mathbb{E}[\Omega^L]$ (Corollary 1(iii)) on a two-state WHMC law.

## Source correspondence

* `Human_Machine_Collaboration.tex` (`arXiv:2410.14153v1`), Sections III-A--III-C, IV-C, and
  Appendices A--B.

## Formalization Notes

* See `README.md#formalization-notes` for full mathematical summaries corresponding to each
  counterexample below.
-/

public section

namespace Papers.arxiv_2410_14153

open Function MeasureTheory ProbabilityTheory Filter Topology BigOperators Matrix
open scoped ENNReal NNReal unitInterval

/-! ### 1. Joint Non-Vacuity Witnesses on Canonical 5D WHMC Carriers -/

section NonVacuityWitnesses

/-- Exponentially decaying HARQ error probabilities `Θ r = (1 / 2) ^ r` for `N = 2` witness. -/
noncomputable def witnessHarqTheta (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ r

lemma witnessHarqTheta_def (r : ℕ) : witnessHarqTheta r = (1 / 2 : ℝ) ^ r := by rfl

/-- Single-attempt error bound `witnessHarqTheta 1 ≤ 1`. -/
lemma witnessHarqTheta_one_le : witnessHarqTheta 1 ≤ 1 := by
  rw [witnessHarqTheta_def]; norm_num

/-- Two-attempt error bound `witnessHarqTheta 2 ∈ [0, 1)`. -/
lemma witnessHarqTheta_two_mem : witnessHarqTheta 2 ∈ Set.Ico 0 1 := by
  rw [witnessHarqTheta_def]; constructor <;> norm_num

/-- Monotonicity of `witnessHarqTheta` on `{1, 2}`. -/
lemma witnessHarqTheta_antitoneOn : AntitoneOn witnessHarqTheta (Set.Icc 1 2) := by
  intro a _ b _ hab
  rw [witnessHarqTheta_def, witnessHarqTheta_def]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

/-- Cycle-length distribution for the 5D joint witness (`N = 2`, `pBarH = 1 / 2`, `{5, 25}`). -/
noncomputable def witnessCycleDist : ℕ → ℝ :=
  closedLoopIntervalProb (shDelayConv (shDelayProb 2 witnessHarqTheta))
    (lagSumProb randomResponseMatrix uniformTwoState humanLagTwoStates) (1 / 2)

lemma witnessCycleDist_def :
    witnessCycleDist =
      closedLoopIntervalProb (shDelayConv (shDelayProb 2 witnessHarqTheta))
        (lagSumProb randomResponseMatrix uniformTwoState humanLagTwoStates) (1 / 2) := by rfl

private lemma witnessLag_ge_one (s : Fin 2) : 1 ≤ humanLagTwoStates s := by
  fin_cases s <;> norm_num [humanLagTwoStates_def]

/-- Total probability mass `HasSum witnessCycleDist 1` for the joint witness cycle distribution. -/
lemma hasSum_witnessCycleDist_eq_one : HasSum witnessCycleDist 1 := by
  have hM := humanResponseMatrices_isStochasticMatrix.2.1
  have hv := isProbDist_uniformTwoState
  have h1 := witnessHarqTheta_one_le
  have h2 := witnessHarqTheta_two_mem
  have ha := witnessHarqTheta_antitoneOn
  have hw0 := shDelayProb_nonneg_of_antitoneOn (by norm_num : 1 ≤ 2) h2.1 h1 ha
  exact hasSum_closedLoopIntervalProb_eq_one
    (fun _ hm ↦ shDelayConv_zero_of_lt (shDelayProb_zero 2 witnessHarqTheta) hm)
    (fun _ hm ↦ lagSumProb_zero_of_lt randomResponseMatrix uniformTwoState witnessLag_ge_one hm)
    (fun m _ ↦ shDelayConv_nonneg hw0 m)
    (fun m _ ↦ lagSumProb_nonneg hM.1 hv.nonneg humanLagTwoStates m)
    (fun _ hm ↦ hasSum_shDelayConv_eq_one hm (shDelayProb_zero 2 witnessHarqTheta) hw0
      (hasSum_shDelayProb_eq_one (by norm_num : 1 ≤ 2) h2.1 h2.2 h1 ha))
    (fun m _ ↦ sum_lagSumProb_eq_one hM hv humanLagTwoStates m) (by norm_num) (by norm_num)

/-- Pointwise nonnegativity of `witnessCycleDist`. -/
lemma witnessCycleDist_nonneg (l : ℕ) : 0 ≤ witnessCycleDist l := by
  have hM := humanResponseMatrices_isStochasticMatrix.2.1
  have hv := isProbDist_uniformTwoState
  have hw0 := shDelayProb_nonneg_of_antitoneOn (by norm_num : 1 ≤ 2)
    witnessHarqTheta_two_mem.1 witnessHarqTheta_one_le witnessHarqTheta_antitoneOn
  exact closedLoopIntervalProb_nonneg (fun m _ ↦ shDelayConv_nonneg hw0 m)
    (fun m _ ↦ lagSumProb_nonneg hM.1 hv.nonneg humanLagTwoStates m)
    ⟨by norm_num, by norm_num⟩ l

/-- Zero mass at cycle length `0` for `witnessCycleDist`. -/
lemma witnessCycleDist_zero : witnessCycleDist 0 = 0 :=
  closedLoopIntervalProb_zero_of_lt_three
    (fun _ hm ↦ lagSumProb_zero_of_lt randomResponseMatrix uniformTwoState witnessLag_ge_one hm)
    (1 / 2) (by norm_num)

/-- Shifted cycle-length `PMF ℕ` representing `L - 1` so `L ≥ 1` holds everywhere. -/
noncomputable def witnessCycleSuccPMF : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (witnessCycleDist (n + 1)), by
    refine CompleteLattice.summable.hasSum_iff_tendsto_nat.mpr ?_
    have hsum : HasSum (fun n ↦ witnessCycleDist (n + 1)) 1 := by
      have h := (hasSum_nat_add_iff' 1).mpr hasSum_witnessCycleDist_eq_one
      simpa [witnessCycleDist_zero] using h
    have ht : Tendsto (fun n ↦ ENNReal.ofReal (∑ k ∈ Finset.range n, witnessCycleDist (k + 1)))
        atTop (nhds 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum.tendsto_sum_nat
    exact ht.congr fun n ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ witnessCycleDist_nonneg (k + 1)⟩

/-- Bernoulli law `Ber(false, true, 1 / 2)` for the machine loop indicator. -/
noncomputable def witnessMachineBernoulli : Measure Bool :=
  bernoulliMeasure false true ⟨1 / 2, by norm_num⟩

/-- Probability-measure instance for `witnessMachineBernoulli`. -/
instance instIsProbabilityMeasureWitnessMachineBernoulli :
    IsProbabilityMeasure witnessMachineBernoulli := by
  unfold witnessMachineBernoulli
  infer_instance

/-- Product sample space `(ℕ → Bool) × (ℕ → ℕ)` for independent machine indicators and cycles. -/
abbrev WhmcWitnessSample : Type := (ℕ → Bool) × (ℕ → ℕ)

/-- Product probability measure on `WhmcWitnessSample`. -/
noncomputable def whmcWitnessProb : Measure WhmcWitnessSample :=
  (Measure.infinitePi (fun _ : ℕ ↦ witnessMachineBernoulli)).prod
    (Measure.infinitePi (fun _ : ℕ ↦ witnessCycleSuccPMF.toMeasure))

/-- Probability-measure instance for `whmcWitnessProb`. -/
instance instIsProbabilityMeasureWhmcWitnessProb : IsProbabilityMeasure whmcWitnessProb := by
  unfold whmcWitnessProb
  infer_instance

/-- Independent machine control-loop closed indicators (`P(closed = false) = 1 / 2`). -/
def witnessMachineClosed (s : ℕ) (ω : WhmcWitnessSample) : Bool := ω.1 s

/-- Independent cycle lengths `L n ω = ω.2 n + 1 ≥ 1` distributed as `witnessCycleDist`. -/
def witnessCycleLen (n : ℕ) (ω : WhmcWitnessSample) : ℕ := ω.2 n + 1

/-- Cumulative closed human-loop boundary times `k n ω`. -/
def witnessCycleStart : ℕ → WhmcWitnessSample → ℕ
  | 0, _ => 0
  | n + 1, ω => witnessCycleStart n ω + witnessCycleLen n ω

/-- Closed human-loop indicator `humanClosed t ω = true ↔ ∃ n, t = k n ω`. -/
def witnessHumanClosed (t : ℕ) (ω : WhmcWitnessSample) : Bool :=
  decide (∃ n < t + 1, t = witnessCycleStart n ω)

private lemma witnessCycleStart_ge_id (n : ℕ) (ω : WhmcWitnessSample) :
    n ≤ witnessCycleStart n ω := by
  induction n with
  | zero => simp [witnessCycleStart]
  | succ n ih =>
    have h1 : 1 ≤ witnessCycleLen n ω := Nat.succ_pos _
    rw [witnessCycleStart]; omega

private lemma witnessHumanClosed_iff (ω : WhmcWitnessSample) (t : ℕ) :
    witnessHumanClosed t ω = true ↔ ∃ n, t = witnessCycleStart n ω := by
  simp only [witnessHumanClosed, decide_eq_true_eq]
  exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦
    ⟨n, Nat.lt_succ_of_le (hn ▸ witnessCycleStart_ge_id n ω), hn⟩⟩

/-- 5D trajectory evolving from `cartPoleInitState` by scaling by `lyapunovCaseGain`. -/
noncomputable def witnessTrajectory (αHM αM αH α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) (t : ℕ) (ω : WhmcWitnessSample) :
    EuclideanSpace ℝ (Fin 5) :=
  match t with
  | 0 => x₀
  | t + 1 =>
    (lyapunovCaseGain αHM αM αH α
      (loopStatusCase (witnessHumanClosed t ω) (witnessMachineClosed t ω))) •
      witnessTrajectory αHM αM αH α x₀ t ω

private lemma measurable_witnessMachineClosed (s : ℕ) : Measurable (witnessMachineClosed s) :=
  (measurable_pi_apply s).comp measurable_fst

private lemma measurable_witnessCycleLen (n : ℕ) : Measurable (witnessCycleLen n) := by
  unfold witnessCycleLen
  exact Measurable.of_discrete.comp ((measurable_pi_apply n).comp measurable_snd)

private lemma measurable_witnessCycleStart (n : ℕ) : Measurable (witnessCycleStart n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (measurable_witnessCycleLen n)

private lemma measurable_witnessHumanClosed (t : ℕ) : Measurable (witnessHumanClosed t) := by
  refine measurable_to_bool ?_
  rw [show (fun ω ↦ witnessHumanClosed t ω) ⁻¹' {true} =
      ⋃ n < t + 1, (fun ω ↦ witnessCycleStart n ω) ⁻¹' {t} by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
      witnessHumanClosed, decide_eq_true_eq]
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ eq_comm]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (measurable_witnessCycleStart n) (measurableSet_singleton t)

private lemma measurable_witnessTrajectory (αHM αM αH α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) (t : ℕ) :
    Measurable (witnessTrajectory αHM αM αH α x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hgain : Measurable (fun ω ↦ lyapunovCaseGain αHM αM αH α
        (loopStatusCase (witnessHumanClosed t ω) (witnessMachineClosed t ω))) :=
      (Measurable.of_discrete (f := fun p : Bool × Bool ↦
        lyapunovCaseGain αHM αM αH α (loopStatusCase p.1 p.2))).comp
        ((measurable_witnessHumanClosed t).prodMk (measurable_witnessMachineClosed t))
    exact hgain.smul ih

private lemma witnessCycleGain_isLyapunovGainBound {αHM αM αH α : ℝ}
    (hHM : 0 ≤ αHM) (hM : 0 ≤ αM) (hH : 0 ≤ αH) (hα : 0 < α)
    (x₀ : EuclideanSpace ℝ (Fin 5)) :
    IsLyapunovGainBound whmcWitnessProb (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖)
      (witnessTrajectory αHM αM αH α x₀) witnessHumanClosed witnessMachineClosed αHM αM αH α where
  lyapunovLike := isLyapunovLike_norm 5
  αHM_nonneg := hHM
  αM_nonneg := hM
  αH_nonneg := hH
  α_pos := hα
  integrable_init := by simp only [witnessTrajectory]; exact integrable_const _
  measurable_cost := fun t ↦ (continuous_norm.measurable.comp
    (measurable_witnessTrajectory αHM αM αH α x₀ t)).aemeasurable
  step_le := fun t ω ↦ by
    have hnn : 0 ≤ lyapunovCaseGain αHM αM αH α
        (loopStatusCase (witnessHumanClosed t ω) (witnessMachineClosed t ω)) := by
      cases loopStatusCase (witnessHumanClosed t ω) (witnessMachineClosed t ω) <;>
        simp [hHM, hM, hH, hα.le]
    rw [witnessTrajectory, norm_smul, Real.norm_of_nonneg hnn]

private lemma whmcWitnessProb_map_fst :
    whmcWitnessProb.map Prod.fst = Measure.infinitePi (fun _ : ℕ ↦ witnessMachineBernoulli) := by
  unfold whmcWitnessProb
  ext s hs
  rw [Measure.map_apply measurable_fst hs, ← Set.prod_univ, Measure.prod_prod,
    measure_univ, mul_one]

private lemma whmcWitnessProb_map_snd :
    whmcWitnessProb.map Prod.snd =
      Measure.infinitePi (fun _ : ℕ ↦ witnessCycleSuccPMF.toMeasure) := by
  unfold whmcWitnessProb
  ext s hs
  rw [Measure.map_apply measurable_snd hs, ← Set.univ_prod, Measure.prod_prod,
    measure_univ, one_mul]

private lemma iIndepFun_witnessMachineClosed :
    iIndepFun witnessMachineClosed whmcWitnessProb := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ measurable_witnessMachineClosed s)]
  have hfst : whmcWitnessProb.map (fun ω s ↦ witnessMachineClosed s ω) =
      Measure.infinitePi (fun _ : ℕ ↦ witnessMachineBernoulli) := by
    rw [show (fun ω s ↦ witnessMachineClosed s ω) = Prod.fst from rfl, whmcWitnessProb_map_fst]
  have heval (s : ℕ) : whmcWitnessProb.map (witnessMachineClosed s) = witnessMachineBernoulli := by
    rw [show witnessMachineClosed s = (fun x : ℕ → Bool ↦ x s) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply s) measurable_fst, whmcWitnessProb_map_fst,
      Measure.infinitePi_map_eval]
  rw [hfst]; simp_rw [heval]

private lemma iIndepFun_witnessCycleLen : iIndepFun witnessCycleLen whmcWitnessProb := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ measurable_witnessCycleLen n)]
  have hm1 : Measurable (fun (x : ℕ → ℕ) (n : ℕ) ↦ x n + 1) :=
    Measurable.of_eval fun n ↦ Measurable.of_discrete.comp (measurable_pi_apply n)
  have hsnd : whmcWitnessProb.map (fun ω n ↦ witnessCycleLen n ω) =
      Measure.infinitePi (fun _ : ℕ ↦ witnessCycleSuccPMF.toMeasure.map (· + 1)) := by
    calc
      whmcWitnessProb.map (fun ω n ↦ witnessCycleLen n ω)
          = whmcWitnessProb.map ((fun (x : ℕ → ℕ) (n : ℕ) ↦ x n + 1) ∘ Prod.snd) := rfl
      _ = (whmcWitnessProb.map Prod.snd).map (fun (x : ℕ → ℕ) (n : ℕ) ↦ x n + 1) :=
          (Measure.map_map hm1 measurable_snd).symm
      _ = (Measure.infinitePi fun _ : ℕ ↦ witnessCycleSuccPMF.toMeasure).map
            (fun (x : ℕ → ℕ) (n : ℕ) ↦ x n + 1) := by rw [whmcWitnessProb_map_snd]
      _ = Measure.infinitePi (fun _ : ℕ ↦ witnessCycleSuccPMF.toMeasure.map (· + 1)) :=
          Measure.infinitePi_map_pi (f := fun _ x ↦ x + 1) _ fun _ ↦ Measurable.of_discrete
  have heval (n : ℕ) : whmcWitnessProb.map (witnessCycleLen n) =
      witnessCycleSuccPMF.toMeasure.map (· + 1) := by
    have hm_cl : Measurable (fun ω n ↦ witnessCycleLen n ω) :=
      Measurable.of_eval fun k ↦ measurable_witnessCycleLen k
    calc
      whmcWitnessProb.map (witnessCycleLen n)
          = whmcWitnessProb.map ((fun y : ℕ → ℕ ↦ y n) ∘ (fun ω k ↦ witnessCycleLen k ω)) := rfl
      _ = (whmcWitnessProb.map (fun ω k ↦ witnessCycleLen k ω)).map (fun y ↦ y n) :=
          (Measure.map_map (measurable_pi_apply n) hm_cl).symm
      _ = (Measure.infinitePi fun _ : ℕ ↦ witnessCycleSuccPMF.toMeasure.map (· + 1)).map
            (fun y ↦ y n) := by rw [hsnd]
      _ = witnessCycleSuccPMF.toMeasure.map (· + 1) := Measure.infinitePi_map_eval _ n
  rw [hsnd]; simp_rw [heval]

private lemma witnessMachineClosed_law (s : ℕ) :
    whmcWitnessProb.real {ω | witnessMachineClosed s ω = false} = 1 / 2 := by
  have hpre : {ω : WhmcWitnessSample | witnessMachineClosed s ω = false} =
      ((fun x : ℕ → Bool ↦ x s) ∘ Prod.fst) ⁻¹' {false} := rfl
  rw [Measure.real, hpre, ← Measure.map_apply ((measurable_pi_apply s).comp measurable_fst)
    (measurableSet_singleton false), ← Measure.map_map (measurable_pi_apply s) measurable_fst,
    whmcWitnessProb_map_fst, Measure.infinitePi_map_eval, ← Measure.real, witnessMachineBernoulli,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton false)
      (Set.mem_singleton false) (by simp)]

private lemma witnessCycleLen_law (n l : ℕ) :
    whmcWitnessProb.real {ω | witnessCycleLen n ω = l} = witnessCycleDist l := by
  rcases l with _ | m
  · have hemp : {ω : WhmcWitnessSample | witnessCycleLen n ω = 0} = ∅ := by
      ext ω; simp [witnessCycleLen]
    rw [hemp, Measure.real, measure_empty, ENNReal.toReal_zero, witnessCycleDist_zero]
  · have hpre : {ω : WhmcWitnessSample | witnessCycleLen n ω = m + 1} =
        ((fun x : ℕ → ℕ ↦ x n) ∘ Prod.snd) ⁻¹' {m} := by
      ext ω; simp [witnessCycleLen]
    rw [Measure.real, hpre, ← Measure.map_apply ((measurable_pi_apply n).comp measurable_snd)
      (measurableSet_singleton m), ← Measure.map_map (measurable_pi_apply n) measurable_snd,
      whmcWitnessProb_map_snd, Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton m), show (witnessCycleSuccPMF m : ℝ≥0∞) =
          ENNReal.ofReal (witnessCycleDist (m + 1)) from rfl,
      ENNReal.toReal_ofReal (witnessCycleDist_nonneg (m + 1))]

/-- Joint non-vacuity witness for `whmc_stochastic_stability_of_closedLoopIntervalProb`:
on `WhmcWitnessSample`, a 5D state trajectory starting at `cartPoleInitState ≠ 0` with
`N = 2` HARQ (`witnessHarqTheta`), `{5, 25}` lag, `pBarH = pBarM = 1 / 2`, and open-loop gain
`α = 5 / 4 > 1` jointly satisfies every hypothesis and is `IsStochasticallyStable`. -/
theorem whmc_stochastic_stability_witness :
    cartPoleInitState ≠ 0 ∧
      IsStochasticallyStable whmcWitnessProb (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖)
        (witnessTrajectory (1 / 4) (1 / 2) (1 / 2) (5 / 4) cartPoleInitState) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h2 : cartPoleInitState 2 = (0 : EuclideanSpace ℝ (Fin 5)) 2 := by rw [h0]
    have hc : cartPoleInitState 2 = Real.pi / 6 := by simp [cartPoleInitState_apply]
    rw [hc, PiLp.zero_apply] at h2
    exact Real.pi_pos.ne' (by linarith)
  · have hM := humanResponseMatrices_isStochasticMatrix.2.1
    have hv := isProbDist_uniformTwoState
    have hB := witnessCycleGain_isLyapunovGainBound (αHM := 1 / 4) (αM := 1 / 2)
      (αH := 1 / 2) (α := 5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cartPoleInitState
    have hLm_indep : IndepFun (fun ω s ↦ witnessCycleLen s ω)
        (fun ω s ↦ witnessMachineClosed s ω) whmcWitnessProb := by
      unfold whmcWitnessProb
      exact (indepFun_prod (X := id) (Y := fun (x : ℕ → ℕ) (s : ℕ) ↦ x s + 1) measurable_id
        (Measurable.of_eval fun s ↦ Measurable.of_discrete.comp (measurable_pi_apply s))).symm
    have hV_indep : IndepFun (fun ω ↦ ‖witnessTrajectory (1 / 4) (1 / 2) (1 / 2) (5 / 4)
        cartPoleInitState 0 ω‖)
        (fun ω ↦ (fun s ↦ witnessCycleLen s ω, fun s ↦ witnessMachineClosed s ω))
        whmcWitnessProb := by
      rw [show (fun ω ↦ ‖witnessTrajectory (1 / 4) (1 / 2) (1 / 2) (5 / 4)
          cartPoleInitState 0 ω‖) = fun _ ↦ ‖cartPoleInitState‖ from
        funext fun _ ↦ by simp [witnessTrajectory]]
      exact indepFun_const_left _ _
    have hΩ : machineStepFactor (1 / 2) (5 / 4) (1 / 2) = 7 / 8 := by
      rw [machineStepFactor_def]; norm_num
    have hΛ : humanStepFactor (1 / 4) (1 / 2) (1 / 2) = 3 / 8 := by
      rw [humanStepFactor_def]; norm_num
    have hz_exp : Summable (fun l : ℕ ↦
        (machineStepFactor (1 / 2) (5 / 4) (1 / 2)) ^ (l - 1) * witnessCycleDist l) := by
      rw [hΩ]
      exact hasSum_witnessCycleDist_eq_one.summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (pow_nonneg (by norm_num) _) (witnessCycleDist_nonneg l))
        (fun l ↦ mul_le_of_le_one_left (witnessCycleDist_nonneg l)
          (pow_le_one₀ (by norm_num) (by norm_num)))
    have htsum_le : (∑' l : ℕ, (machineStepFactor (1 / 2) (5 / 4) (1 / 2)) ^ (l - 1) *
        witnessCycleDist l) ≤ 1 := by
      rw [hΩ]
      exact (Summable.tsum_le_tsum
        (fun l ↦ mul_le_of_le_one_left (witnessCycleDist_nonneg l)
          (pow_le_one₀ (by norm_num) (by norm_num)))
        (by rw [← hΩ]; exact hz_exp) hasSum_witnessCycleDist_eq_one.summable).trans_eq
        hasSum_witnessCycleDist_eq_one.tsum_eq
    have hstab : humanStepFactor (1 / 4) (1 / 2) (1 / 2) *
        (∑' l : ℕ, (machineStepFactor (1 / 2) (5 / 4) (1 / 2)) ^ (l - 1) *
          witnessCycleDist l) < 1 := by
      rw [hΛ]
      linarith
    exact whmc_stochastic_stability_of_closedLoopIntervalProb (by norm_num : 1 ≤ 2)
      witnessHarqTheta_two_mem.1 witnessHarqTheta_two_mem.2 witnessHarqTheta_one_le
      witnessHarqTheta_antitoneOn hM hv witnessLag_ge_one (by norm_num) (by norm_num) hB
      ⟨by norm_num, by norm_num⟩ iIndepFun_witnessMachineClosed
      (fun s ↦ (measurable_witnessMachineClosed s).aemeasurable) witnessMachineClosed_law
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.succ_pos _) witnessHumanClosed_iff
      iIndepFun_witnessCycleLen (fun n ↦ (measurable_witnessCycleLen n).aemeasurable)
      witnessCycleLen_law hLm_indep hV_indep hz_exp hstab

/-- Joint non-vacuity witness for Proposition 1 (`machine_only_stochastic_stability`) on
`WhmcWitnessSample` with `humanClosed ≡ false`, `pBarM = 1 / 2`, `αM = 1 / 2`, and `α = 5 / 4`. -/
theorem machine_only_stochastic_stability_witness :
    IsStochasticallyStable whmcWitnessProb (fun x : EuclideanSpace ℝ (Fin 5) ↦ ‖x‖)
      (fun t ω ↦ (∏ s ∈ Finset.range t,
        lyapunovCaseGain (1 / 4) (1 / 2) (1 / 2) (5 / 4)
          (loopStatusCase false (witnessMachineClosed s ω))) • cartPoleInitState) := by
  let x : ℕ → WhmcWitnessSample → EuclideanSpace ℝ (Fin 5) := fun t ω ↦
    (∏ s ∈ Finset.range t, lyapunovCaseGain (1 / 4) (1 / 2) (1 / 2) (5 / 4)
      (loopStatusCase false (witnessMachineClosed s ω))) • cartPoleInitState
  have hB : IsLyapunovGainBound whmcWitnessProb (fun v : EuclideanSpace ℝ (Fin 5) ↦ ‖v‖)
      x (fun _ _ ↦ false) witnessMachineClosed (1 / 4) (1 / 2) (1 / 2) (5 / 4) := {
    lyapunovLike := isLyapunovLike_norm 5
    αHM_nonneg := by norm_num
    αM_nonneg := by norm_num
    αH_nonneg := by norm_num
    α_pos := by norm_num
    integrable_init := by
      simp only [x, Finset.range_zero, Finset.prod_empty, one_smul]
      exact integrable_const _
    measurable_cost := fun t ↦ by
      have hm : Measurable (fun ω ↦ x t ω) :=
        (Finset.measurable_fun_prod _ fun s _ ↦
          (Measurable.of_discrete (f := fun b : Bool ↦ lyapunovCaseGain (1 / 4) (1 / 2) (1 / 2)
            (5 / 4) (loopStatusCase false b))).comp (measurable_witnessMachineClosed s)).smul
          measurable_const
      exact (continuous_norm.measurable.comp hm).aemeasurable
    step_le := fun t ω ↦ by
      have hnn : 0 ≤ lyapunovCaseGain (1 / 4) (1 / 2) (1 / 2) (5 / 4)
          (loopStatusCase false (witnessMachineClosed t ω)) := by
        cases witnessMachineClosed t ω <;> simp; norm_num
      change ‖(∏ s ∈ Finset.range (t + 1), lyapunovCaseGain (1 / 4) (1 / 2) (1 / 2) (5 / 4)
          (loopStatusCase false (witnessMachineClosed s ω))) • cartPoleInitState‖ ≤ _
      rw [Finset.prod_range_succ, mul_comm, mul_smul, norm_smul, Real.norm_of_nonneg hnn] }
  have hcrit : ((1 / 2 : ℝ) / (5 / 4)) *
      (∑' l : ℕ, (5 / 4 : ℝ) ^ l * openHumanCountProb (1 / 2) l) < 1 := by
    rw [(machine_only_criterion_iff (αM := 1 / 2) (α := 5 / 4) (pBarM := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)).2, machineStepFactor_def]
    norm_num
  have hV0_indep : IndepFun (fun ω ↦ ‖x 0 ω‖)
      (fun ω s ↦ witnessMachineClosed s ω) whmcWitnessProb := by
    rw [show (fun ω ↦ ‖x 0 ω‖) = fun _ ↦ ‖cartPoleInitState‖ from funext fun _ ↦ by
      simp [x]]
    exact indepFun_const_left _ _
  exact machine_only_stochastic_stability hB (fun _ _ ↦ rfl) (by norm_num) (by norm_num)
    (by norm_num) iIndepFun_witnessMachineClosed
    (fun s ↦ (measurable_witnessMachineClosed s).aemeasurable) witnessMachineClosed_law
    hV0_indep hcrit

/-- Section IV-C estimated machine-only gain verification: with estimated gains `αM = 0.7949`
and `α = 1.0134`, at sample open-loop probability `pBarM = 0.295` we have
`machineStepFactor 0.7949 1.0134 0.295 = 0.8593575 < 1` (so Proposition 1's criterion in
`machine_only_criterion_iff` holds strictly; Section IV-C reports `0.8594 < 1` for the left-hand
side of `\label{SpecialCaseMachineOnly}`). -/
theorem cartPole_machineStepFactor_lt_one :
    machineStepFactor 0.7949 1.0134 0.295 < 1 := by
  rw [machineStepFactor_def]; norm_num

end NonVacuityWitnesses

/-! ### 2. Compiling Counterexamples for Verified `README.md#formalization-notes` Discrepancies -/

section ErrataCounterexamples

/-- (E1) `\label{Pr_OpenMachineLoop}` (eq. 7, lines 260--263): closed-loop probability
`(1 - εSC) * (1 - εCA)` differs from open-loop `openMachineProb εSC εCA` on genuine links. -/
theorem erratum_eq7_openMachineProb_ne_closed :
    (1 - (0 : ℝ)) * (1 - 0) ≠ openMachineProb 0 0 ∧
      (1 - (1 / 4 : ℝ)) * (1 - 1 / 4) ≠ openMachineProb (1 / 4) (1 / 4) := by
  simp only [openMachineProb_def]
  constructor <;> norm_num

/-- (E2a) `\label{eq:DistriS-H}` (lines 350--358): verbatim `paperShDelayConv` assigns
positive mass at `k = 1` for a 2-step sum of positive SH delays (`w = shDelayProb 1 0` and
`w = shDelayProb 2 witnessHarqTheta`). -/
theorem erratum_eq17_paperShDelayConv_invalid :
    paperShDelayConv (shDelayProb 1 (fun _ ↦ 0)) 2 1 = 1 ∧
      shDelayConv (shDelayProb 1 (fun _ ↦ 0)) 2 1 = 0 ∧
      paperShDelayConv (shDelayProb 2 witnessHarqTheta) 2 1 = 1 / 4 ∧
      shDelayConv (shDelayProb 2 witnessHarqTheta) 2 1 = 0 := by
  have hw0 : shDelayProb 1 (fun _ ↦ (0 : ℝ)) 0 = 0 := shDelayProb_zero 1 _
  have hw1 : shDelayProb 1 (fun _ ↦ (0 : ℝ)) 1 = 1 :=
    (shDelayProb_errorFree (N := 1) le_rfl rfl rfl (fun _ _ _ _ _ ↦ le_rfl)).1
  have hθ0 : shDelayProb 2 witnessHarqTheta 0 = 0 := shDelayProb_zero 2 _
  have hθ1 : shDelayProb 2 witnessHarqTheta 1 = 1 / 2 := by
    have hb := shDelayProb_eq_first (N := 2) (by norm_num) witnessHarqTheta 0
    simp only [zero_mul, pow_zero, one_mul, zero_add, witnessHarqTheta_def, pow_one] at hb
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [paperShDelayConv_def]; simp [hw1]
  · exact shDelayConv_zero_of_lt hw0 (by norm_num)
  · rw [paperShDelayConv_def]; simp [hθ1]; norm_num
  · exact shDelayConv_zero_of_lt hθ0 (by norm_num)

/-- (E2b) `\label{eq:CondiProb}` (lines 382--390): verbatim `paperClosedLoopIntervalCondProb`
assigns mass `1` to `L = 2` given `M = 1`, whereas `L = τSH + τH + 1 ≥ 3`. -/
theorem erratum_eq19_paperClosedLoopIntervalCondProb_invalid :
    let w := shDelayConv (shDelayProb 1 (fun _ ↦ 0))
    let v := lagSumProb randomResponseMatrix uniformTwoState ![1, 1]
    paperClosedLoopIntervalCondProb w v 1 2 = 1 ∧ closedLoopIntervalCondProb w v 1 2 = 0 := by
  intro w v
  have hw1 : w 1 1 = 1 := by
    dsimp [w]; rw [shDelayConv_one_apply]
    exact (shDelayProb_errorFree (N := 1) (Θ := fun _ ↦ (0 : ℝ)) le_rfl rfl rfl
      (fun _ _ _ _ _ ↦ le_rfl)).1
  have hv0 : v 1 0 = 0 := lagSumProb_zero_of_lt randomResponseMatrix uniformTwoState
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)
  have hv1 : v 1 1 = 1 := by
    rw [show v 1 1 = lagSumProb randomResponseMatrix uniformTwoState ![1, 1] 1 1 from rfl,
      lagSumProb_one]
    simp [Fin.sum_univ_two, uniformTwoState_def]; norm_num
  refine ⟨?_, ?_⟩
  · rw [paperClosedLoopIntervalCondProb_def]
    simp [hw1, hv1]
  · rw [closedLoopIntervalCondProb_def]
    simp [hv0]

/-! #### (E3a) Markovian Counterexample to Appendix A Factorization, Theorem 1, & Error-Free -/

/-- Stationary law of the Prolonged Response Markov chain (`\mathbf{M}_h`) on `ℕ → Fin 2`. -/
noncomputable def prolongedMarkovMeasure : Measure (ℕ → Fin 2) :=
  TauCeti.Probability.markovChainLaw
    (probVecMeasure uniformTwoState isProbDist_uniformTwoState.nonneg
      isProbDist_uniformTwoState.sum_eq_one)
    (stochasticMatrixKernel prolongedResponseMatrix
      humanResponseMatrices_isStochasticMatrix.1.1
      humanResponseMatrices_isStochasticMatrix.1.2)

/-- Probability-measure instance for `prolongedMarkovMeasure`. -/
instance instIsProbabilityMeasureProlongedMarkov :
    IsProbabilityMeasure prolongedMarkovMeasure := by
  unfold prolongedMarkovMeasure
  infer_instance

/-- Error-free cycle length `L n ω = humanLagTwoStates (ω n) + 2 ∈ {7, 27}` on `M_h`. -/
def prolongedCycleLen (n : ℕ) (ω : ℕ → Fin 2) : ℕ := humanLagTwoStates (ω n) + 2

/-- Cumulative cycle start time `k n ω` on the `M_h` chain. -/
def prolongedCycleStart : ℕ → (ℕ → Fin 2) → ℕ
  | 0, _ => 0
  | n + 1, ω => prolongedCycleStart n ω + prolongedCycleLen n ω

/-- Human closed-loop indicator on the `M_h` chain. -/
def prolongedHumanClosed (t : ℕ) (ω : ℕ → Fin 2) : Bool :=
  decide (∃ n < t + 1, t = prolongedCycleStart n ω)

private lemma prolongedCycleStart_ge_id (n : ℕ) (ω : ℕ → Fin 2) :
    n ≤ prolongedCycleStart n ω := by
  induction n with
  | zero => simp [prolongedCycleStart]
  | succ n ih =>
    have h1 : 1 ≤ prolongedCycleLen n ω := Nat.succ_pos _
    rw [prolongedCycleStart]; omega

private lemma prolongedHumanClosed_iff (ω : ℕ → Fin 2) (t : ℕ) :
    prolongedHumanClosed t ω = true ↔ ∃ n, t = prolongedCycleStart n ω := by
  simp only [prolongedHumanClosed, decide_eq_true_eq]
  exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦
    ⟨n, Nat.lt_succ_of_le (hn ▸ prolongedCycleStart_ge_id n ω), hn⟩⟩

/-- 1D Euclidean trajectory evolving deterministically along the `M_h` loop sequence. -/
noncomputable def prolongedTrajectory (αHM αM : ℝ) : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => WithLp.toLp 2 ![1]
  | t + 1, ω =>
    (if prolongedHumanClosed t ω then αHM else αM) • prolongedTrajectory αHM αM t ω

private lemma measurable_prolongedHumanClosed (t : ℕ) : Measurable (prolongedHumanClosed t) := by
  refine measurable_to_bool ?_
  have hk_meas : ∀ n, Measurable (prolongedCycleStart n) := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact ih.add ((Measurable.of_discrete (f := fun s ↦ humanLagTwoStates s + 2)).comp
        (measurable_pi_apply n))
  rw [show (fun ω ↦ prolongedHumanClosed t ω) ⁻¹' {true} =
      ⋃ n < t + 1, (fun ω ↦ prolongedCycleStart n ω) ⁻¹' {t} by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
      prolongedHumanClosed, decide_eq_true_eq]
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ eq_comm]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    (hk_meas n) (measurableSet_singleton t)

private lemma prolonged_isLyapunovGainBound {αHM αM αH α : ℝ}
    (hHM : 0 ≤ αHM) (hM : 0 ≤ αM) (hH : 0 ≤ αH) (hα : 0 < α) :
    IsLyapunovGainBound prolongedMarkovMeasure (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖)
      (prolongedTrajectory αHM αM) prolongedHumanClosed (fun _ _ ↦ true) αHM αM αH α where
  lyapunovLike := isLyapunovLike_norm 1
  αHM_nonneg := hHM
  αM_nonneg := hM
  αH_nonneg := hH
  α_pos := hα
  integrable_init := by simp only [prolongedTrajectory]; exact integrable_const _
  measurable_cost := fun t ↦ by
    have hm : Measurable (fun ω ↦ prolongedTrajectory αHM αM t ω) := by
      induction t with
      | zero => exact measurable_const
      | succ t ih =>
        have hs : MeasurableSet {ω | prolongedHumanClosed t ω = true} :=
          measurable_prolongedHumanClosed t (measurableSet_singleton true)
        exact ((Measurable.ite hs (measurable_const : Measurable fun _ ↦ αHM)
          measurable_const).smul ih)
    exact (continuous_norm.measurable.comp hm).aemeasurable
  step_le := fun t ω ↦ by
    have hnn : 0 ≤ if prolongedHumanClosed t ω then αHM else αM := by
      split_ifs <;> assumption
    change ‖(if prolongedHumanClosed t ω then αHM else αM) •
        prolongedTrajectory αHM αM t ω‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hnn]
    cases prolongedHumanClosed t ω <;> simp

private lemma prolongedTrajectory_norm_all_slow {αHM αM : ℝ} (hHM : 0 ≤ αHM) (hM : 0 ≤ αM)
    {n : ℕ} {ω : ℕ → Fin 2} (hslow : ∀ j < n, ω j = 1) :
    ‖prolongedTrajectory αHM αM (27 * n) ω‖ = (αHM * αM ^ 26) ^ n := by
  have hk_slow : ∀ j ≤ n, prolongedCycleStart j ω = 27 * j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [prolongedCycleStart, ih (Nat.le_of_succ_le hj), prolongedCycleLen,
        hslow j (by omega), humanLagTwoStates_def]
      norm_num; omega
  have hnorm_all (t : ℕ) (ht : t ≤ 27 * n) :
      ‖prolongedTrajectory αHM αM t ω‖ =
        (∏ s ∈ Finset.range t, if prolongedHumanClosed s ω then αHM else αM) := by
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      change ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1
      rw [EuclideanSpace.norm_eq]; simp
    | succ t ih =>
      have hnn : 0 ≤ if prolongedHumanClosed t ω then αHM else αM := by split_ifs <;> assumption
      rw [prolongedTrajectory, norm_smul, Real.norm_of_nonneg hnn,
        ih (Nat.le_of_succ_le ht), Finset.prod_range_succ]; ring
  have hcycle (j : ℕ) (hj : j < n) :
      (∏ s ∈ Finset.range 27, if prolongedHumanClosed (27 * j + s) ω then αHM else αM) =
        αHM * αM ^ 26 := by
    have h0 : prolongedHumanClosed (27 * j + 0) ω = true :=
      (prolongedHumanClosed_iff ω _).mpr ⟨j, by rw [hk_slow j hj.le, add_zero]⟩
    have hgt (s : ℕ) (hs1 : 1 ≤ s) (hs27 : s < 27) :
        prolongedHumanClosed (27 * j + s) ω = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        obtain ⟨m, hm⟩ := (prolongedHumanClosed_iff ω _).mp ht
        have hmono : ∀ a b, a ≤ b → prolongedCycleStart a ω ≤ prolongedCycleStart b ω :=
          fun a b hab ↦ by
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ihb => exact ihb.trans (by rw [prolongedCycleStart]; omega)
        rcases le_or_gt m j with hmj | hjm
        · have hle : prolongedCycleStart m ω ≤ prolongedCycleStart j ω := hmono m j hmj
          rw [hk_slow j hj.le] at hle; omega
        · have hge : prolongedCycleStart (j + 1) ω ≤ prolongedCycleStart m ω := hmono (j + 1) m hjm
          rw [hk_slow (j + 1) hj] at hge; omega
    rw [Finset.prod_range_succ']
    have hprod_rest :
        (∏ s ∈ Finset.range 26,
          if prolongedHumanClosed (27 * j + (s + 1)) ω then αHM else αM) = αM ^ 26 := by
      calc (∏ s ∈ Finset.range 26,
              if prolongedHumanClosed (27 * j + (s + 1)) ω then αHM else αM)
          = ∏ _ ∈ Finset.range 26, αM := Finset.prod_congr rfl fun s hs ↦ by
              rw [hgt (s + 1) (by omega) (by rw [Finset.mem_range] at hs; omega)]
              simp
        _ = αM ^ 26 := by simp
    rw [h0, hprod_rest, mul_comm]; simp
  have hprod_m (m : ℕ) (hm : m ≤ n) :
      (∏ s ∈ Finset.range (27 * m), if prolongedHumanClosed s ω then αHM else αM) =
        (αHM * αM ^ 26) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, Finset.prod_range_add, ih (Nat.le_of_succ_le hm),
        hcycle m hm, ← pow_succ]
  exact (hnorm_all (27 * n) le_rfl).trans (hprod_m n le_rfl)

private lemma prolongedMarkov_all_slow_prob {n : ℕ} (hn : 1 ≤ n) :
    prolongedMarkovMeasure.real {ω : ℕ → Fin 2 | ∀ j < n, ω j = 1} =
      (1 / 2 : ℝ) * (9 / 10 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let w0 : Fin (m + 1) → Fin 2 := fun _ ↦ 1
  have hpre : {ω : ℕ → Fin 2 | ∀ j < m + 1, ω j = 1} =
      (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' {w0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w0]
    exact ⟨fun h i ↦ h i.1 i.2, fun h j hj ↦ h ⟨j, hj⟩⟩
  rw [Measure.real, hpre,
    ← Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
      (measurableSet_singleton w0)]
  have hm_eq := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
    (probVecMeasure uniformTwoState isProbDist_uniformTwoState.nonneg
      isProbDist_uniformTwoState.sum_eq_one)
    (stochasticMatrixKernel prolongedResponseMatrix
      humanResponseMatrices_isStochasticMatrix.1.1
      humanResponseMatrices_isStochasticMatrix.1.2) m w0
  rw [prolongedMarkovMeasure, hm_eq, ENNReal.toReal_mul, ENNReal.toReal_prod,
    probVecMeasure_apply_singleton, ENNReal.toReal_ofReal (isProbDist_uniformTwoState.nonneg _)]
  simp only [w0, uniformTwoState_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1
  have hprod : (∏ _ : Fin m,
      ((stochasticMatrixKernel prolongedResponseMatrix
        humanResponseMatrices_isStochasticMatrix.1.1
        humanResponseMatrices_isStochasticMatrix.1.2) 1 {(1 : Fin 2)}).toReal) =
      (9 / 10 : ℝ) ^ m := by
    calc (∏ _ : Fin m,
          ((stochasticMatrixKernel prolongedResponseMatrix
            humanResponseMatrices_isStochasticMatrix.1.1
            humanResponseMatrices_isStochasticMatrix.1.2) 1 {(1 : Fin 2)}).toReal)
        = ∏ _ : Fin m, (9 / 10 : ℝ) := Finset.prod_congr rfl fun _ _ ↦ by
            rw [stochasticMatrixKernel_apply_singleton,
              ENNReal.toReal_ofReal (humanResponseMatrices_isStochasticMatrix.1.1 1 1),
              prolongedResponseMatrix_def]
            norm_num
      _ = (9 / 10 : ℝ) ^ m := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simpa using hprod

/-- (E3a-1) Appendix A (`\label{proofThrem1}`, lines 731--764) cycle-expectation multiplicativity
fails for the stationary `M_h` chain (`Ω = 5 / 4`, `n = 2`): `E[Ω^{L_0 + L_1}] ≠ E[Ω^{L_0}]^2`. -/
theorem erratum_eq38_markov_lag_nonmultiplicative :
    (∫ ω : ℕ → Fin 2, (5 / 4 : ℝ) ^ (prolongedCycleLen 0 ω + prolongedCycleLen 1 ω)
        ∂prolongedMarkovMeasure) ≠
      (∫ ω : ℕ → Fin 2, (5 / 4 : ℝ) ^ (prolongedCycleLen 0 ω) ∂prolongedMarkovMeasure) ^ 2 := by
  have hint2 := integral_markovChainLaw_prefix isProbDist_uniformTwoState.nonneg
    isProbDist_uniformTwoState.sum_eq_one humanResponseMatrices_isStochasticMatrix.1.1
    humanResponseMatrices_isStochasticMatrix.1.2 1
    (fun δ : Fin 2 → Fin 2 ↦
      (5 / 4 : ℝ) ^ ((humanLagTwoStates (δ 0) + 2) + (humanLagTwoStates (δ 1) + 2)))
  have hint1 := integral_markovChainLaw_prefix isProbDist_uniformTwoState.nonneg
    isProbDist_uniformTwoState.sum_eq_one humanResponseMatrices_isStochasticMatrix.1.1
    humanResponseMatrices_isStochasticMatrix.1.2 0
    (fun δ : Fin 1 → Fin 2 ↦ (5 / 4 : ℝ) ^ (humanLagTwoStates (δ 0) + 2))
  change (∫ ω : ℕ → Fin 2, (5 / 4 : ℝ) ^ ((humanLagTwoStates (ω 0) + 2) +
      (humanLagTwoStates (ω 1) + 2)) ∂prolongedMarkovMeasure) ≠
    (∫ ω : ℕ → Fin 2, (5 / 4 : ℝ) ^ (humanLagTwoStates (ω 0) + 2) ∂prolongedMarkovMeasure) ^ 2
  have hLHS : (∫ ω : ℕ → Fin 2, (5 / 4 : ℝ) ^ ((humanLagTwoStates (ω 0) + 2) +
      (humanLagTwoStates (ω 1) + 2)) ∂prolongedMarkovMeasure) =
      (5 / 4 : ℝ) ^ 4 * (1 / 2) * (0.9 * (5 / 4) ^ 10 + 0.2 * (5 / 4) ^ 30 +
        0.9 * (5 / 4) ^ 50) := by
    unfold prolongedMarkovMeasure
    refine hint2.trans ?_
    simp only [Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have hfactor : (∑ δ : Fin 2 → Fin 2,
        uniformTwoState (δ 0) * prolongedResponseMatrix (δ 0) (δ 1) *
          (5 / 4 : ℝ) ^ ((humanLagTwoStates (δ 0) + 2) + (humanLagTwoStates (δ 1) + 2))) =
        (5 / 4 : ℝ) ^ 4 * ∑ δ : Fin 2 → Fin 2,
          uniformTwoState (δ 0) * prolongedResponseMatrix (δ 0) (δ 1) *
            (5 / 4 : ℝ) ^ (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [show (humanLagTwoStates (δ 0) + 2) + (humanLagTwoStates (δ 1) + 2) =
        4 + (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1)) by omega, pow_add]; ring
    have hsum : (∑ δ : Fin 2 → Fin 2,
        uniformTwoState (δ 0) * prolongedResponseMatrix (δ 0) (δ 1) *
          (5 / 4 : ℝ) ^ (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1))) =
        (1 / 2 : ℝ) * (0.9 * (5 / 4) ^ 10 + 0.2 * (5 / 4) ^ 30 + 0.9 * (5 / 4) ^ 50) := by
      let g : (Fin 2 → Fin 2) → ℝ := fun δ ↦ uniformTwoState (δ 0) *
        prolongedResponseMatrix (δ 0) (δ 1) *
          (5 / 4 : ℝ) ^ (humanLagTwoStates (δ 0) + humanLagTwoStates (δ 1))
      refine (Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 ↦ Fin 2) g).symm.trans ?_
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have hsub (a : Fin 2) : (∑ p : Fin 1 → Fin 2, g (Fin.consEquiv _ (a, p))) =
          (1 / 2 : ℝ) * (prolongedResponseMatrix a 0 * (5 / 4 : ℝ) ^ (humanLagTwoStates a + 5) +
            prolongedResponseMatrix a 1 * (5 / 4 : ℝ) ^ (humanLagTwoStates a + 25)) :=
        (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm _).symm.trans <| by
          simp only [g, Fin.consEquiv_apply, Fin.sum_univ_two, Equiv.funUnique_symm_apply]
          fin_cases a <;> simp [uniformTwoState_def, humanLagTwoStates_def] <;> ring
      rw [hsub 0, hsub 1]
      simp only [prolongedResponseMatrix_def, humanLagTwoStates_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hfactor, hsum]; ring
  have hRHS : (∫ ω : ℕ → Fin 2, (5 / 4 : ℝ) ^ (humanLagTwoStates (ω 0) + 2)
      ∂prolongedMarkovMeasure) =
      (5 / 4 : ℝ) ^ 2 * (1 / 2) * ((5 / 4) ^ 5 + (5 / 4) ^ 25) := by
    unfold prolongedMarkovMeasure
    refine hint1.trans ?_
    simp only [Fin.prod_univ_zero, mul_one]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
      (fun a : Fin 2 ↦ uniformTwoState a * (5 / 4 : ℝ) ^ (humanLagTwoStates a + 2))
      fun _ ↦ rfl).trans ?_
    simp only [Fin.sum_univ_two, uniformTwoState_def, humanLagTwoStates_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hLHS, hRHS]
  have h20 : (5 / 4 : ℝ) ^ 20 ≠ 1 := (one_lt_pow₀ (by norm_num) (by norm_num)).ne'
  have hgap : 0 < (5 / 4 : ℝ) ^ 4 * (1 / 5) * (5 / 4) ^ 10 * ((5 / 4 : ℝ) ^ 20 - 1) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr h20))
  have hdiff : (5 / 4 : ℝ) ^ 4 * (1 / 2) * (0.9 * (5 / 4) ^ 10 + 0.2 * (5 / 4) ^ 30 +
      0.9 * (5 / 4) ^ 50) - ((5 / 4 : ℝ) ^ 2 * (1 / 2) * ((5 / 4) ^ 5 + (5 / 4) ^ 25)) ^ 2 =
      (5 / 4 : ℝ) ^ 4 * (1 / 5) * (5 / 4) ^ 10 * ((5 / 4 : ℝ) ^ 20 - 1) ^ 2 := by ring
  intro heq; linarith

private lemma prolongedErrorFreeCycle_eq (l : ℕ) :
    closedLoopIntervalProb (shDelayConv (shDelayProb 1 (fun _ ↦ 0)))
        (lagSumProb prolongedResponseMatrix uniformTwoState humanLagTwoStates) 0 l =
      if l = 7 then 1 / 2 else if l = 27 then 1 / 2 else 0 := by
  have hw1 : shDelayConv (shDelayProb 1 (fun _ ↦ (0 : ℝ))) 1 = Pi.single 1 1 := by
    ext k; rw [shDelayConv_one_apply]
    have herr := shDelayProb_errorFree (N := 1) (Θ := fun _ ↦ (0 : ℝ)) le_rfl rfl rfl
      (fun _ _ _ _ _ ↦ le_rfl)
    by_cases hk : k = 1 <;> simp [hk, herr.1, herr.2]
  by_cases hl : l < 3
  · rw [closedLoopIntervalProb_zero_of_lt_three (fun _ hm ↦ lagSumProb_zero_of_lt
      prolongedResponseMatrix uniformTwoState
      (fun i ↦ by fin_cases i <;> norm_num [humanLagTwoStates_def]) hm) 0 hl]
    simp [show l ≠ 7 by omega, show l ≠ 27 by omega]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
    rw [closedLoopIntervalProb_errorFree hw1 (by omega), lagSumProb_one, Fin.sum_univ_two]
    simp only [humanLagTwoStates_def, uniformTwoState_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases h5 : k = 5 <;> by_cases h25 : k = 25
    · omega
    · subst h5; simp
    · subst h25; simp
    · simp [Ne.symm h5, Ne.symm h25, show k + 2 ≠ 7 by omega, show k + 2 ≠ 27 by omega]

/-- (E3a-2) Genuine-carrier counterexample showing Theorem 1 (`\label{threm:stability}`, eq. 21)
and `\label{eq:Error-Free}` (lines 486--490) fail without inter-cycle independence: under
stationary `M_h`, `αM = 5 / 4`, and `αHM = (3 / 2) * (4 / 5) ^ 26`, every standing hypothesis
except inter-cycle independence holds and both `\label{eq:Stability}` and `\label{eq:Error-Free}`
are `< 1`, yet `E[V(x(27n))] ≥ (5 / 9) * (27 / 20)^n` and `¬ IsStochasticallyStable`. -/
theorem erratum_threm1_markov_unbounded :
    let αHM : ℝ := (3 / 2) * (4 / 5) ^ 26
    let αM : ℝ := 5 / 4
    let z := closedLoopIntervalProb (shDelayConv (shDelayProb 1 (fun _ ↦ 0)))
      (lagSumProb prolongedResponseMatrix uniformTwoState humanLagTwoStates) 0
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ‖v‖
    let x := prolongedTrajectory αHM αM
    IsLyapunovGainBound prolongedMarkovMeasure V x prolongedHumanClosed (fun _ _ ↦ true)
      αHM αM 1 1 ∧
      (∀ t ω, prolongedHumanClosed t ω = true ↔ ∃ n, t = prolongedCycleStart n ω) ∧
      (∀ n l, prolongedMarkovMeasure.real {ω | prolongedCycleLen n ω = l} = z l) ∧
      humanStepFactor αHM 1 0 * (∑' l : ℕ, (machineStepFactor αM 1 0) ^ l * z l) < 1 ∧
      αHM * (∑ s : Fin 2, αM ^ (humanLagTwoStates s + 1) * uniformTwoState s) < 1 ∧
      (∀ n, 1 ≤ n → (5 / 9 : ℝ) * (27 / 20) ^ n ≤ ∫ ω, V (x (27 * n) ω) ∂prolongedMarkovMeasure) ∧
      ¬ IsStochasticallyStable prolongedMarkovMeasure V x := by
  intro αHM αM z V x
  have hB : IsLyapunovGainBound prolongedMarkovMeasure V x prolongedHumanClosed
      (fun _ _ ↦ true) αHM αM 1 1 :=
    prolonged_isLyapunovGainBound (by positivity) (by norm_num) zero_le_one zero_lt_one
  have hlaw (n l : ℕ) : prolongedMarkovMeasure.real {ω | prolongedCycleLen n ω = l} = z l := by
    have hpre : {ω : ℕ → Fin 2 | prolongedCycleLen n ω = l} =
        (fun ω ↦ ω n) ⁻¹' {s : Fin 2 | humanLagTwoStates s + 2 = l} := rfl
    dsimp only [z]
    rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
      prolongedMarkovMeasure, markovChainLaw_eval_eq_of_isStationaryMeasure
        humanResponseMatrices_isStochasticMatrix.1.1 humanResponseMatrices_isStochasticMatrix.1.2
        isProbDist_uniformTwoState.nonneg isProbDist_uniformTwoState.sum_eq_one
        uniformTwoState_isStationaryMeasure.1 n, prolongedErrorFreeCycle_eq l]
    have hs0 : humanLagTwoStates 0 + 2 = 7 := by simp [humanLagTwoStates_def]
    have hs1 : humanLagTwoStates 1 + 2 = 27 := by simp [humanLagTwoStates_def]
    by_cases hl7 : l = 7
    · subst hl7
      have hset : {s : Fin 2 | humanLagTwoStates s + 2 = 7} = {0} := by
        ext s; fin_cases s <;> simp [humanLagTwoStates_def]
      rw [hset, probVecMeasure_apply_singleton, ENNReal.toReal_ofReal
        (isProbDist_uniformTwoState.nonneg 0)]
      simp [uniformTwoState_def]
    · by_cases hl27 : l = 27
      · subst hl27
        have hset : {s : Fin 2 | humanLagTwoStates s + 2 = 27} = {1} := by
          ext s; fin_cases s <;> simp [humanLagTwoStates_def]
        rw [hset, probVecMeasure_apply_singleton, ENNReal.toReal_ofReal
          (isProbDist_uniformTwoState.nonneg 1)]
        simp [uniformTwoState_def]
      · have hset : {s : Fin 2 | humanLagTwoStates s + 2 = l} = ∅ := by
          ext s; fin_cases s <;> simp [hs0, hs1, Ne.symm hl7, Ne.symm hl27]
        simp [hset, hl7, hl27]
  have h45 : (4 / 5 : ℝ) ^ 20 < 1 / 15 := by
    have h5 : (4 / 5 : ℝ) ^ 5 < 1 / 3 := by norm_num
    have h4 : (4 / 5 : ℝ) ^ 20 < (1 / 3 : ℝ) ^ 4 := by
      rw [show (4 / 5 : ℝ) ^ 20 = ((4 / 5 : ℝ) ^ 5) ^ 4 by ring]
      exact pow_lt_pow_left₀ h5 (by positivity) (by norm_num)
    linarith [show (1 / 3 : ℝ) ^ 4 < 1 / 15 by norm_num]
  have heq24 : αHM * (∑ s : Fin 2, αM ^ (humanLagTwoStates s + 1) * uniformTwoState s) < 1 := by
    rw [Fin.sum_univ_two]
    simp only [humanLagTwoStates_def, uniformTwoState_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have heq : αHM * ((5 / 4 : ℝ) ^ (5 + 1) * (1 / 2) + (5 / 4 : ℝ) ^ (25 + 1) * (1 / 2)) =
        (3 / 4 : ℝ) * ((4 / 5 : ℝ) ^ 20 + 1) := by
      dsimp [αHM]; ring_nf
    rw [heq]; linarith
  have heq21 : humanStepFactor αHM 1 0 * (∑' l : ℕ, (machineStepFactor αM 1 0) ^ l * z l) <
      1 := by
    rw [humanStepFactor_zero, machineStepFactor_zero]
    have hts : (∑' l : ℕ, αM ^ l * z l) = αM ^ 7 * (1 / 2) + αM ^ 27 * (1 / 2) := by
      rw [tsum_eq_sum (s := ({7, 27} : Finset ℕ))]
      · rw [Finset.sum_pair (by norm_num)]; simp [z, prolongedErrorFreeCycle_eq]
      · intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [z, prolongedErrorFreeCycle_eq, hl.1, hl.2]
    rw [hts]
    have heq : αHM * (αM ^ 7 * (1 / 2) + αM ^ 27 * (1 / 2)) =
        (15 / 16 : ℝ) * ((4 / 5 : ℝ) ^ 20 + 1) := by
      dsimp [αHM, αM]; ring_nf
    rw [heq]; linarith
  have hlow (n : ℕ) (hn : 1 ≤ n) :
      (5 / 9 : ℝ) * (27 / 20) ^ n ≤ ∫ ω, V (x (27 * n) ω) ∂prolongedMarkovMeasure := by
    let A : Set (ℕ → Fin 2) := {ω | ∀ j < n, ω j = 1}
    have hA_meas : MeasurableSet A := by
      rw [show A = ⋂ j : Fin n, (fun ω : ℕ → Fin 2 ↦ ω j.1) ⁻¹' {1} by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          Fin.isValue, A]
        exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩]
      exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton 1)
    have hInt : Integrable (fun ω ↦ V (x (27 * n) ω)) prolongedMarkovMeasure :=
      integrable_lyapunov_cost hB (27 * n)
    have hcongr : ∫ ω in A, (3 / 2 : ℝ) ^ n ∂prolongedMarkovMeasure =
        ∫ ω in A, V (x (27 * n) ω) ∂prolongedMarkovMeasure := by
      refine setIntegral_congr_fun hA_meas fun ω hω ↦ ?_
      change (3 / 2 : ℝ) ^ n = ‖prolongedTrajectory αHM αM (27 * n) ω‖
      rw [prolongedTrajectory_norm_all_slow (by positivity) (by norm_num) hω]
      have hid : αHM * αM ^ 26 = 3 / 2 := by dsimp [αHM, αM]; ring_nf
      rw [hid]
    have hset := setIntegral_le_integral (s := A) hInt (.of_forall fun ω ↦ norm_nonneg _)
    rw [← hcongr, setIntegral_const, smul_eq_mul, prolongedMarkov_all_slow_prob hn] at hset
    have heq : (1 / 2 : ℝ) * (9 / 10 : ℝ) ^ (n - 1) * (3 / 2 : ℝ) ^ n =
        (5 / 9 : ℝ) * (27 / 20 : ℝ) ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel]
      rw [show (27 / 20 : ℝ) = (9 / 10) * (3 / 2) by norm_num, mul_pow, pow_succ]
      ring
    exact heq ▸ hset
  refine ⟨hB, fun t ω ↦ prolongedHumanClosed_iff ω t, hlaw, heq21, heq24, hlow, fun hstab ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ ∫ ω, V (x (27 * n) ω) ∂prolongedMarkovMeasure)
      atTop (nhds 0) :=
    (isStochasticallyStable_iff.mp hstab).2.2.tendsto_atTop_zero.comp
      (tendsto_atTop_mono (fun n ↦ show n ≤ 27 * n by omega) tendsto_id)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (5 / 9) (by norm_num)
  have h1 := hlow (max N 1) (le_max_right N 1)
  have h2 : (5 / 9 : ℝ) ≤ (5 / 9 : ℝ) * (27 / 20 : ℝ) ^ max N 1 :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have hd := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)] at hd
  linarith

/-! #### (E3b) Literal Eq. (21) Exponent `L` Failure When `Ω < 1` -/

private lemma dirac_iIndepFun {ι β : Type*} [MeasurableSpace β] (f : ι → Unit → β) :
    iIndepFun f (Measure.dirac () : Measure Unit) := by
  rw [iIndepFun_iff]
  intro s sets _
  by_cases hall : ∀ i ∈ s, () ∈ sets i
  · have hinter : () ∈ ⋂ i ∈ s, sets i := Set.mem_iInter₂.mpr hall
    rw [Measure.dirac_apply, Set.indicator_of_mem hinter, Pi.one_apply]
    symm; exact Finset.prod_eq_one fun i hi ↦ by
      rw [Measure.dirac_apply, Set.indicator_of_mem (hall i hi), Pi.one_apply]
  · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
    have hinter : () ∉ ⋂ i ∈ s, sets i := fun hm ↦ hnot (Set.mem_iInter₂.mp hm i₀ hi₀)
    rw [Measure.dirac_apply, Set.indicator_of_notMem hinter]
    symm; exact Finset.prod_eq_zero hi₀ (by
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot])

private lemma dirac_indepFun {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (f : Unit → β) (g : Unit → γ) : IndepFun f g (Measure.dirac () : Measure Unit) := by
  rw [IndepFun_iff]
  intro s t _ _
  by_cases hsf : () ∈ s <;> by_cases htg : () ∈ t <;> simp [hsf, htg]

/-- Deterministic 3-step periodic trajectory for (E3b) literal eq. (21) counterexample. -/
noncomputable def detThreeTrajectory : ℕ → Unit → EuclideanSpace ℝ (Fin 1)
  | 0, _ => WithLp.toLp 2 ![1]
  | t + 1, ω => (if decide (t % 3 = 0) then (5 : ℝ) else 1 / 2) • detThreeTrajectory t ω

/-- (E3b) Counterexample to literal eq. (21) with exponent `L` when `Ω < 1`: for constant
cycle length `L ≡ 3`, `αM = 1 / 2`, `αHM = 5`, every hypothesis of Theorem 1 (except replacing
`L - 1` by literal `L`) holds and `E[Ω^L] Λ = 5 / 8 < 1`, whereas the true per-cycle multiplier
is `5 * (1 / 2) ^ 2 = 5 / 4 > 1` and `¬ IsStochasticallyStable`. -/
theorem erratum_threm1_lt_one_exponent_shift :
    let P : Measure Unit := Measure.dirac ()
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ ‖v‖
    let h : ℕ → Unit → Bool := fun t _ ↦ decide (t % 3 = 0)
    let m : ℕ → Unit → Bool := fun _ _ ↦ true
    let k : ℕ → Unit → ℕ := fun n _ ↦ 3 * n
    let L : ℕ → Unit → ℕ := fun _ _ ↦ 3
    let z := closedLoopIntervalProb (shDelayConv (shDelayProb 1 (fun _ ↦ 0)))
      (lagSumProb (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) ![1] (fun _ : Fin 1 ↦ 1)) 0
    IsLyapunovGainBound P V detThreeTrajectory h m 5 (1 / 2) 1 1 ∧
      iIndepFun m P ∧ (∀ s, P.real {ω | m s ω = false} = 0) ∧
      (∀ ω, k 0 ω = 0) ∧ (∀ n ω, k (n + 1) ω = k n ω + L n ω) ∧ (∀ n ω, 1 ≤ L n ω) ∧
      (∀ ω t, h t ω = true ↔ ∃ n, t = k n ω) ∧
      iIndepFun L P ∧ (∀ n l, P.real {ω | L n ω = l} = z l) ∧ HasSum z 1 ∧
      IndepFun (fun ω s ↦ L s ω) (fun ω s ↦ m s ω) P ∧
      IndepFun (fun ω ↦ V (detThreeTrajectory 0 ω))
        (fun ω ↦ (fun s ↦ L s ω, fun s ↦ m s ω)) P ∧
      (∑' l : ℕ, (machineStepFactor (1 / 2) 1 0) ^ l * z l) * humanStepFactor 5 1 0 < 1 ∧
      1 < humanStepFactor 5 1 0 * (∑' l : ℕ, (machineStepFactor (1 / 2) 1 0) ^ (l - 1) * z l) ∧
      ¬ IsStochasticallyStable P V detThreeTrajectory := by
  intro P V h m k L z
  have hz_eq (l : ℕ) : z l = if l = 3 then 1 else 0 := by
    have hw1 : shDelayConv (shDelayProb 1 (fun _ ↦ (0 : ℝ))) 1 = Pi.single 1 1 := by
      ext j; rw [shDelayConv_one_apply]
      have herr := shDelayProb_errorFree (N := 1) (Θ := fun _ ↦ (0 : ℝ)) le_rfl rfl rfl
        (fun _ _ _ _ _ ↦ le_rfl)
      by_cases hj : j = 1 <;> simp [hj, herr.1, herr.2]
    by_cases hl : l < 3
    · rw [show z l = closedLoopIntervalProb _ _ 0 l from rfl,
        closedLoopIntervalProb_zero_of_lt_three
          (fun _ hm ↦ lagSumProb_zero_of_lt _ _ (fun _ ↦ le_rfl) hm) 0 hl]
      simp [show l ≠ 3 by omega]
    · obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
      rw [show z (j + 2) = closedLoopIntervalProb _ _ 0 (j + 2) from rfl,
        closedLoopIntervalProb_errorFree hw1 (by omega), lagSumProb_one, Fintype.sum_unique]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · simp [Ne.symm hj1, show j + 2 ≠ 3 by omega]
  have hB : IsLyapunovGainBound P V detThreeTrajectory h m 5 (1 / 2) 1 1 := {
    lyapunovLike := isLyapunovLike_norm 1
    αHM_nonneg := by norm_num
    αM_nonneg := by norm_num
    αH_nonneg := zero_le_one
    α_pos := zero_lt_one
    integrable_init := by simp only [V, detThreeTrajectory]; exact integrable_const _
    measurable_cost := fun _ ↦ Measurable.of_discrete.aemeasurable
    step_le := fun t ω ↦ by
      have hnn : 0 ≤ if decide (t % 3 = 0) then (5 : ℝ) else 1 / 2 := by split_ifs <;> norm_num
      change ‖(if decide (t % 3 = 0) then (5 : ℝ) else 1 / 2) • detThreeTrajectory t ω‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hnn]
      cases hc : decide (t % 3 = 0) <;> simp [V, h, m, hc] }
  have hnorm (n : ℕ) : ‖detThreeTrajectory (3 * n) ()‖ = (5 / 4 : ℝ) ^ n := by
    induction n with
    | zero =>
      change ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1
      rw [EuclideanSpace.norm_eq]; simp
    | succ n ih =>
      have hn0 : decide ((3 * n) % 3 = 0) = true := decide_eq_true (Nat.mul_mod_right 3 n)
      have hn1 : decide ((3 * n + 1) % 3 = 0) = false := decide_eq_false (by omega)
      have hn2 : decide ((3 * n + 2) % 3 = 0) = false := decide_eq_false (by omega)
      rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]
      simp only [detThreeTrajectory, hn2, hn1, hn0, Bool.false_eq_true, ↓reduceIte,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), ih]
      ring
  have hts_lit : (∑' l : ℕ, (machineStepFactor (1 / 2) 1 0) ^ l * z l) *
      humanStepFactor 5 1 0 = 5 / 8 := by
    rw [machineStepFactor_zero, humanStepFactor_zero,
      tsum_eq_single 3 (fun l hl ↦ by simp [hz_eq l, hl])]
    simp [hz_eq 3]; norm_num
  have hts_cor : humanStepFactor 5 1 0 *
      (∑' l : ℕ, (machineStepFactor (1 / 2) 1 0) ^ (l - 1) * z l) = 5 / 4 := by
    rw [machineStepFactor_zero, humanStepFactor_zero,
      tsum_eq_single 3 (fun l hl ↦ by simp [hz_eq l, hl])]
    simp [hz_eq 3]; norm_num
  refine ⟨hB, dirac_iIndepFun m, fun s ↦ by simp [P, m], fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ by norm_num, fun ω t ↦ by
      simp only [h, k, decide_eq_true_eq]
      exact ⟨fun hmod ↦ ⟨t / 3, by omega⟩, fun ⟨n, hn⟩ ↦ by subst hn; exact Nat.mul_mod_right 3 n⟩,
    dirac_iIndepFun L, fun n l ↦ by
      rw [hz_eq l]; by_cases hl : l = 3
      · subst hl; simp [P, L]
      · simp [P, L, Ne.symm hl, hl],
    (funext hz_eq) ▸ hasSum_ite_eq 3 1, dirac_indepFun _ _, dirac_indepFun _ _,
    by rw [hts_lit]; norm_num, by rw [hts_cor]; norm_num, fun hstab ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ ∫ ω, V (detThreeTrajectory (3 * n) ω) ∂P) atTop (nhds 0) :=
    (isStochasticallyStable_iff.mp hstab).2.2.tendsto_atTop_zero.comp
      (tendsto_atTop_mono (fun n ↦ show n ≤ 3 * n by omega) tendsto_id)
  have hge (n : ℕ) : (1 : ℝ) ≤ ∫ ω, V (detThreeTrajectory (3 * n) ω) ∂P := by
    rw [integral_dirac]; dsimp only [V]; rw [hnorm n]; exact one_le_pow₀ (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (hge N))] at hN'
  linarith [hge N]

/-! #### (E4) Corollary 1(ii) False Linear Boundary Eq. (23) -/

/-- (E4) Counterexample to Corollary 1(ii) (`\label{eq:linearEqual2}`, lines 462--466): for
`z = (1 / 3) 1_{1,2,3}` (`Lbar = 2`), `pBarM = 1 / 2`, `αHM = αH = 3 / 2` (`Λ = 3 / 2`), and
`(αM, α) = (1 / 2, 3 / 2)`, `\label{eq:linearEqual2}` holds identically whereas
`E[Ω^L] Λ = 3 / 2 ≠ 1` and the point lies outside the stability region. -/
theorem erratum_coro1_eq23_false_boundary :
    let pBarM : ℝ := 1 / 2
    let z : ℕ → ℝ := fun l ↦ if l = 1 ∨ l = 2 ∨ l = 3 then 1 / 3 else 0
    let Lbar : ℕ := 2
    let αHM : ℝ := 3 / 2
    let αH : ℝ := 3 / 2
    let αM : ℝ := 1 / 2
    let α : ℝ := 3 / 2
    let Λ := humanStepFactor αHM αH pBarM
    (∀ l, 0 ≤ z l) ∧ HasSum z 1 ∧ (∑' l : ℕ, (l : ℝ) * z l) = Lbar ∧
      αM = -(pBarM / (1 - pBarM)) * α +
        (1 / ((1 - pBarM) * Lbar)) * ∑ l ∈ Finset.Icc 1 Lbar, (Lbar * Λ * z l) ^ (-(l : ℝ)) ∧
      cycleGeneratingFun z (machineStepFactor αM α pBarM) * Λ ≠ 1 ∧
      ¬ IsInStabilityRegion pBarM z αHM αM αH α := by
  intro pBarM z Lbar αHM αH αM α Λ
  have hz_nn : ∀ l, 0 ≤ z l := fun l ↦ by dsimp [z]; split_ifs <;> norm_num
  have hz_sum : HasSum z 1 := by
    have hfin : (∑ l ∈ Finset.range 4, z l) = 1 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [z]
    exact hfin ▸ hasSum_sum_of_ne_finset_zero fun l hl ↦ by
      simp only [Finset.mem_range, not_lt] at hl
      simp [z, show l ≠ 1 by omega, show l ≠ 2 by omega, show l ≠ 3 by omega]
  have hLbar : (∑' l : ℕ, (l : ℝ) * z l) = Lbar := by
    rw [tsum_eq_sum (s := Finset.range 4)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [z, Lbar]
    · intro l hl; simp only [Finset.mem_range, not_lt] at hl
      dsimp [z]; split_ifs <;> [omega; simp]
  have hΛ : Λ = 3 / 2 := by dsimp [Λ]; rw [humanStepFactor_def]; norm_num
  have hΩ : machineStepFactor αM α pBarM = 1 := by rw [machineStepFactor_def]; norm_num
  have heq23 : αM = -(pBarM / (1 - pBarM)) * α +
      (1 / ((1 - pBarM) * Lbar)) * ∑ l ∈ Finset.Icc 1 Lbar, (Lbar * Λ * z l) ^ (-(l : ℝ)) := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [show (Lbar : ℝ) = 2 by rfl, hΛ, hIcc, Finset.sum_pair (by norm_num)]
    have hz1 : z 1 = 1 / 3 := by simp [z]
    have hz2 : z 2 = 1 / 3 := by simp [z]
    rw [hz1, hz2]
    norm_num [pBarM, αM, α]
  have hval : cycleGeneratingFun z (machineStepFactor αM α pBarM) * Λ = 3 / 2 := by
    rw [hΩ, hΛ, cycleGeneratingFun_def]
    simp only [one_pow, one_mul, hz_sum.tsum_eq]
  refine ⟨hz_nn, hz_sum, hLbar, heq23, by rw [hval]; norm_num, fun hstab ↦ ?_⟩
  have hlt : cycleGeneratingFun z (machineStepFactor αM α pBarM) * Λ < 1 := by
    rw [cycleGeneratingFun_def]
    exact ((isInStabilityRegion_iff _ _ _ _ _ _).mp hstab).2.2.2.2.2
  rw [hval] at hlt; norm_num at hlt

/-! #### (E5) Non-Convexity of True Multi-Term Boundary (Corollary 1(iii)) -/

/-- (E5) Counterexample refuting global convexity of the true stability boundary (Corollary 1(iii))
for the two-point cycle law `z = (9 / 10) δ_3 + (1 / 10) δ_30`: at `Ω₁ = 99 / 100` and
`Ω₂ = 101 / 100`, the exact boundary `Λ(Ω) = 1 / E[Ω^L]` satisfies `(Λ(Ω₁) + Λ(Ω₂)) / 2 < Λ(1)`,
so `Λ(Ω)` is not `ConvexOn` on `[99 / 100, 101 / 100]`, any inverse boundary curve `Ω(Λ)` is not
`ConvexOn`, and the midpoint of the corresponding `(αH, α)` boundary points lies strictly inside
the stability region. -/
theorem erratum_coro1_part3_boundary_nonconvex :
    let z : ℕ → ℝ := fun l ↦ if l = 3 then 9 / 10 else if l = 30 then 1 / 10 else 0
    let Λbd : ℝ → ℝ := fun Ω ↦ (cycleGeneratingFun z Ω)⁻¹
    (∀ l, 0 ≤ z l) ∧ HasSum z 1 ∧ (∀ l < 3, z l = 0) ∧
      cycleGeneratingFun z (99 / 100) * Λbd (99 / 100) = 1 ∧
      cycleGeneratingFun z (101 / 100) * Λbd (101 / 100) = 1 ∧
      cycleGeneratingFun z 1 * Λbd 1 = 1 ∧
      (Λbd (99 / 100) + Λbd (101 / 100)) / 2 < Λbd 1 ∧
      ¬ ConvexOn ℝ (Set.Icc (99 / 100 : ℝ) (101 / 100)) Λbd ∧
      (∀ Ωbd : ℝ → ℝ, Ωbd (Λbd (99 / 100)) = 99 / 100 → Ωbd (Λbd (101 / 100)) = 101 / 100 →
        (∀ Λ ∈ Set.Icc (Λbd (101 / 100)) (Λbd (99 / 100)),
          0 ≤ Ωbd Λ ∧ cycleGeneratingFun z (Ωbd Λ) * Λ = 1) →
        ¬ ConvexOn ℝ (Set.Icc (Λbd (101 / 100)) (Λbd (99 / 100))) Ωbd) ∧
      IsInStabilityRegion (1 / 2) z 0 0 ((2 * Λbd (99 / 100) + 2 * Λbd (101 / 100)) / 2)
        ((2 * (99 / 100) + 2 * (101 / 100)) / 2) := by
  intro z Λbd
  have hz_nn : ∀ l, 0 ≤ z l := fun l ↦ by dsimp [z]; split_ifs <;> norm_num
  have hz0 : z 0 = 0 := by simp [z]
  have hz_pos : ∃ l, 1 ≤ l ∧ 0 < z l := ⟨3, by norm_num, by simp [z]⟩
  have hz_sum : HasSum z 1 := by
    have hfin : (∑ l ∈ Finset.range 31, z l) = 1 := by
      rw [← Finset.sum_subset (s₁ := ({3, 30} : Finset ℕ)) (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> norm_num)]
      · rw [Finset.sum_pair (by norm_num)]; norm_num [z]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [z, hk.1, hk.2]
    exact hfin ▸ hasSum_sum_of_ne_finset_zero fun l hl ↦ by
      simp only [Finset.mem_range, not_lt] at hl
      simp [z, show l ≠ 3 by omega, show l ≠ 30 by omega]
  have hg_eval (Ω : ℝ) : cycleGeneratingFun z Ω = (9 / 10 : ℝ) * Ω ^ 3 + (1 / 10 : ℝ) * Ω ^ 30 := by
    rw [cycleGeneratingFun_def, tsum_eq_sum (s := ({3, 30} : Finset ℕ))]
    · rw [Finset.sum_pair (by norm_num)]; simp [z]; ring
    · intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [z, hl.1, hl.2]
  have hg_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < cycleGeneratingFun z Ω := by rw [hg_eval]; positivity
  have h1 : cycleGeneratingFun z (99 / 100) * Λbd (99 / 100) = 1 :=
    mul_inv_cancel₀ (hg_pos (by norm_num)).ne'
  have h2 : cycleGeneratingFun z (101 / 100) * Λbd (101 / 100) = 1 :=
    mul_inv_cancel₀ (hg_pos (by norm_num)).ne'
  have hm : cycleGeneratingFun z 1 * Λbd 1 = 1 := mul_inv_cancel₀ (hg_pos one_pos).ne'
  have hg_lo1 : (947 / 1000 : ℝ) < cycleGeneratingFun z (99 / 100) := by
    have h5 : (950 / 1000 : ℝ) < (99 / 100 : ℝ) ^ 5 := by norm_num
    have h30 : (950 / 1000 : ℝ) ^ 6 < (99 / 100 : ℝ) ^ 30 := by
      rw [show (99 / 100 : ℝ) ^ 30 = ((99 / 100 : ℝ) ^ 5) ^ 6 by ring]
      exact pow_lt_pow_left₀ h5 (by norm_num) (by norm_num)
    have h6 : (735 / 1000 : ℝ) < (950 / 1000 : ℝ) ^ 6 := by norm_num
    rw [hg_eval]; linarith [show (9 / 10 : ℝ) * (99 / 100 : ℝ) ^ 3 = 0.8732691 by norm_num]
  have hg_lo2 : (1062 / 1000 : ℝ) < cycleGeneratingFun z (101 / 100) := by
    have h5 : (1051 / 1000 : ℝ) < (101 / 100 : ℝ) ^ 5 := by norm_num
    have h30 : (1051 / 1000 : ℝ) ^ 6 < (101 / 100 : ℝ) ^ 30 := by
      rw [show (101 / 100 : ℝ) ^ 30 = ((101 / 100 : ℝ) ^ 5) ^ 6 by ring]
      exact pow_lt_pow_left₀ h5 (by norm_num) (by norm_num)
    have h6 : (1347 / 1000 : ℝ) < (1051 / 1000 : ℝ) ^ 6 := by norm_num
    rw [hg_eval]; linarith [show (9 / 10 : ℝ) * (101 / 100 : ℝ) ^ 3 = 0.9272709 by norm_num]
  have hmid_lt : (Λbd (99 / 100) + Λbd (101 / 100)) / 2 < Λbd 1 := by
    have hΛ1 : Λbd (99 / 100) < (947 / 1000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hg_lo1
    have hΛ2 : Λbd (101 / 100) < (1062 / 1000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hg_lo2
    have hΛm : Λbd 1 = 1 := by dsimp [Λbd]; rw [hg_eval]; norm_num
    rw [hΛm]; linarith [show ((947 / 1000 : ℝ)⁻¹ + (1062 / 1000 : ℝ)⁻¹) / 2 < 1 by norm_num]
  have hnot_conv_Λ : ¬ ConvexOn ℝ (Set.Icc (99 / 100 : ℝ) (101 / 100)) Λbd := by
    intro hconv
    have h := hconv.2 (⟨le_rfl, by norm_num⟩ : (99 / 100 : ℝ) ∈ Set.Icc (99 / 100) (101 / 100))
      (⟨by norm_num, le_rfl⟩ : (101 / 100 : ℝ) ∈ Set.Icc (99 / 100) (101 / 100))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (99 / 100 : ℝ) + (1 / 2 : ℝ) • (101 / 100 : ℝ) = 1 by
      rw [smul_eq_mul, smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul] at h
    linarith
  have hnot_conv_Ω : ∀ Ωbd : ℝ → ℝ, Ωbd (Λbd (99 / 100)) = 99 / 100 →
      Ωbd (Λbd (101 / 100)) = 101 / 100 →
      (∀ Λ ∈ Set.Icc (Λbd (101 / 100)) (Λbd (99 / 100)),
        0 ≤ Ωbd Λ ∧ cycleGeneratingFun z (Ωbd Λ) * Λ = 1) →
      ¬ ConvexOn ℝ (Set.Icc (Λbd (101 / 100)) (Λbd (99 / 100))) Ωbd := by
    intro Ωbd hΩ1 hΩ2 hspec hconv
    have hg1_lt_2 : cycleGeneratingFun z (99 / 100) < cycleGeneratingFun z (101 / 100) := by
      have hsumm : Summable (fun l : ℕ ↦ (101 / 100 : ℝ) ^ l * z l) :=
        summable_of_ne_finset_zero (s := {3, 30}) fun l hl ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [z, hl.1, hl.2]
      exact strictMonoOn_cycleGeneratingFun hz_nn hz0 hz_pos hsumm
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hΛ_le : Λbd (101 / 100) ≤ Λbd (99 / 100) :=
      (inv_strictAnti₀ (hg_pos (by norm_num)) hg1_lt_2).le
    let Λm := (Λbd (99 / 100) + Λbd (101 / 100)) / 2
    have hΛm_pos : 0 < Λm := by
      have := inv_pos.mpr (hg_pos (by norm_num : (0 : ℝ) < 99 / 100))
      have := inv_pos.mpr (hg_pos (by norm_num : (0 : ℝ) < 101 / 100))
      change 0 < (Λbd (99 / 100) + Λbd (101 / 100)) / 2; positivity
    have hΛm_mem : Λm ∈ Set.Icc (Λbd (101 / 100)) (Λbd (99 / 100)) :=
      ⟨by dsimp [Λm]; linarith, by dsimp [Λm]; linarith⟩
    have hΛm_lt1 : Λm < 1 := by
      have hΛm1 : Λbd 1 = 1 := by dsimp [Λbd]; rw [hg_eval]; norm_num
      exact hΛm1 ▸ hmid_lt
    have ⟨hΩm0, hΩm_eq⟩ := hspec Λm hΛm_mem
    have hg_gt1 : 1 < cycleGeneratingFun z (Ωbd Λm) := by
      rw [eq_one_div_of_mul_eq_one_left hΩm_eq]
      exact (one_lt_one_div hΛm_pos) hΛm_lt1
    have hΩm_gt1 : 1 < Ωbd Λm := by
      by_contra hle; push Not at hle
      have hs1 : Summable (fun l : ℕ ↦ (1 : ℝ) ^ l * z l) := by simpa using hz_sum.summable
      have hle_g := (strictMonoOn_cycleGeneratingFun hz_nn hz0 hz_pos hs1).monotoneOn
        ⟨hΩm0, hle⟩ ⟨zero_le_one, le_rfl⟩ hle
      rw [show cycleGeneratingFun z 1 = 1 by rw [hg_eval]; norm_num] at hle_g
      linarith
    have hconv_m := hconv.2 ⟨hΛ_le, le_rfl⟩ ⟨le_rfl, hΛ_le⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • Λbd (99 / 100) + (1 / 2 : ℝ) • Λbd (101 / 100) = Λm by
        dsimp [Λm]; ring,
      smul_eq_mul, smul_eq_mul, hΩ1, hΩ2] at hconv_m
    linarith
  have hstab : IsInStabilityRegion (1 / 2) z 0 0
      ((2 * Λbd (99 / 100) + 2 * Λbd (101 / 100)) / 2)
      ((2 * (99 / 100) + 2 * (101 / 100)) / 2) := by
    have hΛ1_pos : 0 < Λbd (99 / 100) := inv_pos.mpr (hg_pos (by norm_num))
    have hΛ2_pos : 0 < Λbd (101 / 100) := inv_pos.mpr (hg_pos (by norm_num))
    have hΩ_m : machineStepFactor 0 ((2 * (99 / 100 : ℝ) + 2 * (101 / 100)) / 2) (1 / 2) = 1 := by
      rw [machineStepFactor_def]; norm_num
    have hΛ_m : humanStepFactor 0 ((2 * Λbd (99 / 100) + 2 * Λbd (101 / 100)) / 2) (1 / 2) =
        (Λbd (99 / 100) + Λbd (101 / 100)) / 2 := by
      rw [humanStepFactor_def]; ring
    refine (isInStabilityRegion_iff _ _ _ _ _ _).mpr
      ⟨le_rfl, le_rfl, by positivity, by norm_num, ?_, ?_⟩
    · rw [hΩ_m]; simpa using hz_sum.summable
    · rw [hΩ_m, hΛ_m, ← cycleGeneratingFun_def, show cycleGeneratingFun z 1 = 1 by
        rw [hg_eval]; norm_num, one_mul]
      exact hmid_lt.trans_eq (by dsimp [Λbd]; rw [hg_eval]; norm_num)
  exact ⟨hz_nn, hz_sum, fun l hl ↦ by simp [z, show l ≠ 3 by omega, show l ≠ 30 by omega],
    h1, h2, hm, hmid_lt, hnot_conv_Λ, hnot_conv_Ω, hstab⟩

end ErrataCounterexamples

end Papers.arxiv_2410_14153
