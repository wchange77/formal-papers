module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyi Nie, Nian Si, Zijie Zhou, "A
   Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory
   Constraints", arXiv:2605.04595 (v1), https://arxiv.org/abs/2605.04595v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04595.Defs
public import Papers.arxiv_2605_04595.Batching
public import Papers.arxiv_2605_04595.Overload
public import PaperLib.Probability.MarkovChain.FosterDrift

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.PMF

/-!
# Foster–Lyapunov Positive Recurrence and Stability Analysis of LLM Inference

Finite sublevel sets of the remaining KV cache demand Lyapunov function $V(x)$, one-step
conditional Foster–Lyapunov drift bound (`proof.tex`, Eq. `\label{eq:lya}`), **Theorem 2**
(`theory.tex`, `proof.tex:80-177`) establishing positive recurrence and
existence/uniqueness of the stationary probability distribution whenever $\lambda < \mu(1 - \delta)$
(both for any irreducible work-conserving policy on `ValidSystemState` and unconditionally on the
communicating class `ReachableSystemState`), drift obstruction in the overloaded regime
$\lambda > \mu$, piecewise-stationary mixture processing rate identity (`numerical.tex:59-66`),
multi-GPU provisioning threshold (`conclusion.tex:4`), and a joint non-vacuity witness on
`arXiv:2605.04595v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04595.lyapunovSublevel`,
  `Papers.arxiv_2605_04595.finite_lyapunovSublevel`: finiteness of Lyapunov sublevel sets
  $\{x : V(x) \le C\}$ on `ValidSystemState`.
- `Papers.arxiv_2605_04595.summable_and_tsum_llmQueueKernel_sysRemDemand`,
  `Papers.arxiv_2605_04595.foster_drift_llmQueueKernel`: exact one-step expected Lyapunov value
  and Foster–Lyapunov drift inequality outside the compact sublevel $\{x : V(x) \le K\}$.
- `Papers.arxiv_2605_04595.stable_of_lt_processingRate_mul_one_sub`,
  `Papers.arxiv_2605_04595.stable_reachable_of_lt_processingRate_mul_one_sub`,
  `Papers.arxiv_2605_04595.stable_reachable_poisson_of_lt_processingRate_mul_one_sub`:
  **Theorem 2** proving positive recurrence and unique stationary
  probability measure under $\lambda < \mu(1 - \delta)$.
- `Papers.arxiv_2605_04595.mixtureProcessingRate`,
  `Papers.arxiv_2605_04595.mixtureProcessingRate_eq_inv_sum`,
  `Papers.arxiv_2605_04595.multiGPU_per_worker_rate_lt_iff`,
  `Papers.arxiv_2605_04595.stable_nonvacuous_witness`: piecewise-stationary mixture rate
  identity, multi-GPU provisioning bound, and multi-workload GPU stability witness.

## Source correspondence

Source files: `theory.tex`,
`proof.tex`,
`numerical.tex`, and
`conclusion.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2605_04595

/-- `llmQueueKernel` is a Markov kernel. -/
instance instIsMarkovKernelLLMQueueKernel {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ) :
    IsMarkovKernel (llmQueueKernel hv pol countPMF) := by
  rw [llmQueueKernel_def]
  infer_instance

/-- `reachableQueueKernel` is a Markov kernel. -/
instance instIsMarkovKernelReachableQueueKernel {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    IsMarkovKernel (reachableQueueKernel hv hM pol countPMF) := by
  rw [reachableQueueKernel_def]
  infer_instance

/-! ### 1. Finiteness of Lyapunov Sublevel Sets -/

/-- Sublevel set `{x : ValidSystemState sHat M reqPMF | sysRemDemand sHat x ≤ C}` of the total
remaining KV cache memory demand Lyapunov function. -/
def lyapunovSublevel (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) (C : ℝ) :
    Set (ValidSystemState sHat M reqPMF) :=
  {x | sysRemDemand sHat x ≤ C}

/-- Definitional membership characterization for `lyapunovSublevel`. -/
@[simp]
theorem mem_lyapunovSublevel_iff {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)} {C : ℝ}
    {x : ValidSystemState sHat M reqPMF} :
    x ∈ lyapunovSublevel sHat M reqPMF C ↔ sysRemDemand sHat x ≤ C :=
  Iff.rfl

private def reqCoords {sHat : ℕ} (r : ActiveRequest sHat) : ℕ × ℕ × ℕ × ℕ × Bool :=
  (r.promptLen, r.decodeLen, r.prefillDone, r.decodeDone, r.inGPU)

private lemma reqCoords_injective (sHat : ℕ) :
    Function.Injective (reqCoords (sHat := sHat)) := by
  intro r₁ r₂ h
  simp only [reqCoords, Prod.mk.injEq] at h
  exact ActiveRequest.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private lemma finite_supported_activeRequest {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) :
    {r : ActiveRequest sHat | (r.promptLen, r.decodeLen) ∈ reqPMF.support}.Finite := by
  let B : ℕ := Nat.floor (maxRequestTokensReal reqPMF)
  let box : Finset (ℕ × ℕ × ℕ × ℕ × Bool) :=
    Finset.Icc 0 B ×ˢ Finset.Icc 0 B ×ˢ Finset.Icc 0 B ×ˢ Finset.Icc 0 B ×ˢ Finset.univ
  have hsub : reqCoords ''
      {r : ActiveRequest sHat | (r.promptLen, r.decodeLen) ∈ reqPMF.support} ⊆
      (box : Set (ℕ × ℕ × ℕ × ℕ × Bool)) := by
    rintro _ ⟨r, hr, rfl⟩
    have hadd : ((r.promptLen + r.decodeLen : ℕ) : ℝ) ≤ maxRequestTokensReal reqPMF :=
      add_le_maxRequestTokensReal_of_mem_support hv.essSup_ne_top hr
    have hadd_nat : r.promptLen + r.decodeLen ≤ B := Nat.le_floor hadd
    have hp_le : r.promptLen ≤ B := by omega
    have hd_le : r.decodeLen ≤ B := by omega
    have hc_le : r.prefillDone ≤ B := r.prefillDone_le.trans ((Nat.div_le_self _ _).trans hp_le)
    have ho_le : r.decodeDone ≤ B := r.decodeDone_le.trans hd_le
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      reqCoords]
    exact ⟨⟨Nat.zero_le _, hp_le⟩, ⟨Nat.zero_le _, hd_le⟩,
      ⟨Nat.zero_le _, hc_le⟩, ⟨Nat.zero_le _, ho_le⟩, trivial⟩
  exact ((box.finite_toSet).subset hsub).of_finite_image ((reqCoords_injective sHat).injOn)

private lemma finite_lists_of_finite_and_length_le {α : Type*} {S₀ : Set α}
    (hS₀ : S₀.Finite) (L : ℕ) :
    {l : List α | l.length ≤ L ∧ ∀ a ∈ l, a ∈ S₀}.Finite := by
  have : Fintype S₀ := hS₀.fintype
  have hsub : {l : List α | l.length ≤ L ∧ ∀ a ∈ l, a ∈ S₀} ⊆
      ⋃ k ∈ Finset.range (L + 1),
        Set.range (fun f : Fin k → S₀ ↦ List.ofFn fun i ↦ (f i).1) := by
    intro l ⟨hlen, hmem⟩
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)) ?_
    refine ⟨fun i : Fin l.length ↦ ⟨l[i], hmem l[i] (List.getElem_mem _)⟩, ?_⟩
    exact List.ofFn_getElem
  exact ((Finset.finite_toSet _).biUnion fun k _ ↦ Set.finite_range _).subset hsub

/-- Under `ValidRequestDist sHat reqPMF`, every sublevel set `{x : ValidSystemState | V(x) ≤ C}`
is finite (`proof.tex:126-133`). -/
theorem finite_lyapunovSublevel {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (C : ℝ) :
    (lyapunovSublevel sHat M reqPMF C).Finite := by
  let S₀ : Set (ActiveRequest sHat) :=
    {r : ActiveRequest sHat | (r.promptLen, r.decodeLen) ∈ reqPMF.support}
  let L : ℕ := Nat.floor (max C 0)
  let proj : ValidSystemState sHat M reqPMF → List (ActiveRequest sHat) := fun x ↦ x.state.requests
  have hinj : Function.Injective proj := by
    intro x y h
    exact ValidSystemState.ext (QueueState.ext h)
  have himg : proj '' lyapunovSublevel sHat M reqPMF C ⊆
      {l : List (ActiveRequest sHat) | l.length ≤ L ∧ ∀ r ∈ l, r ∈ S₀} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, x.valid⟩
    have hcnt : (x.state.requests.length : ℝ) ≤ max C 0 := by
      have h1 : (requestCount x.state : ℝ) ≤ totalRemDemand sHat x.state :=
        requestCount_le_totalRemDemand hv.sHat_pos x.state
      rw [requestCount_apply, ← sysRemDemand_def] at h1
      exact h1.trans (hx.trans (le_max_left C 0))
    exact Nat.le_floor hcnt
  exact ((finite_lists_of_finite_and_length_le (finite_supported_activeRequest hv) L).subset
    himg).of_finite_image hinj.injOn

/-- When `0 < M`, the Lyapunov sublevel `{x : ValidSystemState | V(x) ≤ K}` at the threshold
`K = lyapunovThreshold sHat M reqPMF` is nonempty (containing `emptySystemState`). -/
theorem nonempty_lyapunovSublevel_threshold {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) :
    (lyapunovSublevel sHat M reqPMF (lyapunovThreshold sHat M reqPMF)).Nonempty := by
  refine ⟨emptySystemState sHat hM.le reqPMF, ?_⟩
  rw [mem_lyapunovSublevel_iff, sysRemDemand_emptySystemState]
  exact (lyapunovThreshold_pos hv hM).le

/-! ### 2. One-Step Conditional Expectation and Foster–Lyapunov Drift Bound -/

private noncomputable def batchToRequestsOrNil {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (z : SlotArrivalBatch) : List (ActiveRequest sHat) := by
  classical
  exact if hz : ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support then
    batchToRequests hv z hz
  else
    []

private lemma batchToRequestsOrNil_of_supp {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (z : SlotArrivalBatch)
    (hz : ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support) :
    batchToRequestsOrNil hv z = batchToRequests hv z hz := by
  rw [batchToRequestsOrNil, dite_eq_left hz]

private lemma map_batchToRequestsOrNil_slotArrivalPMF {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (countPMF : PMF ℕ) :
    (slotArrivalPMF countPMF reqPMF).map (batchToRequestsOrNil hv) =
      slotArrivalsPMF hv countPMF := by
  rw [slotArrivalPMF_def, slotArrivalsPMF_def, PMF.map_bind]
  congr 1
  funext n
  rw [PMF.map_comp]
  ext l
  simp only [PMF.map_apply, Function.comp_def]
  let emb : (Fin n → {p : ℕ × ℕ // p ∈ reqPMF.support}) → (Fin n → ℕ × ℕ) :=
    fun g i ↦ (g i).1
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    funext i
    exact Subtype.ext (congr_fun h i)
  refine (hemb_inj.tsum_eq ?_).symm.trans (tsum_congr fun g ↦ ?_)
  · intro f hf
    by_cases hall : ∀ i : Fin n, f i ∈ reqPMF.support
    · exact ⟨fun i ↦ ⟨f i, hall i⟩, funext fun _ ↦ rfl⟩
    · exfalso
      push Not at hall
      rcases hall with ⟨i, hi⟩
      have hp0 : reqPMF (f i) = 0 := (reqPMF.apply_eq_zero_iff (f i)).mpr hi
      have hiid0 : PMF.iidPMF n reqPMF f = 0 := by
        rw [PMF.iidPMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hp0
      rw [Function.mem_support] at hf
      exact hf (by simp [hiid0])
  · have hz : ∀ i : Fin n, (emb g) i ∈ reqPMF.support := fun i ↦ (g i).2
    have hiid : PMF.iidPMF n reqPMF (emb g) = PMF.iidPMF n (supportPMF reqPMF) g := by
      simp [PMF.iidPMF_apply, emb, supportPMF_apply]
    rw [batchToRequestsOrNil_of_supp hv ⟨n, emb g⟩ hz, batchToRequests_def, hiid]

private lemma sysRemDemand_step_batchToRequestsOrNil_ae {sHat : ℕ} {M : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) (x : ValidSystemState sHat M reqPMF) :
    ∀ᵐ z ∂(slotArrivalPMF countPMF reqPMF).toMeasure,
      sysRemDemand sHat (stepValidSystemStateOrSelf pol x (batchToRequestsOrNil hv z)) =
        sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests) +
          slotBatchDemand sHat z := by
  rw [ae_iff]
  have hdisj : Disjoint (slotArrivalPMF countPMF reqPMF).support
      {z : SlotArrivalBatch |
        ¬ sysRemDemand sHat (stepValidSystemStateOrSelf pol x (batchToRequestsOrNil hv z)) =
          sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests) +
            slotBatchDemand sHat z} := by
    refine Set.disjoint_left.mpr fun z hz hnot ↦ hnot ?_
    obtain ⟨_, hz_supp⟩ := mem_support_slotArrivalPMF_iff.mp hz
    rw [batchToRequestsOrNil_of_supp hv z hz_supp]
    have hnew : ∀ r ∈ batchToRequests hv z hz_supp,
        (r.promptLen, r.decodeLen) ∈ reqPMF.support ∧ r.inGPU = false := by
      intro r hr
      rw [batchToRequests_def, List.mem_ofFn] at hr
      rcases hr with ⟨i, rfl⟩
      exact ⟨by simp [hz_supp i], waitingRequest_inGPU _ _ _ _ _ _⟩
    rw [stepValidSystemStateOrSelf_of_valid pol x _ hnew, sysRemDemand_stepValidSystemState,
      sum_remDemand_batchToRequests]
  exact (PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).mpr hdisj

private lemma integrable_and_integral_oneStep_sysRemDemand {sHat : ℕ} {M : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M)
    {countPMF : PMF ℕ} {lam bBar : ℝ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (x : ValidSystemState sHat M reqPMF) :
    Integrable (sysRemDemand sHat) (llmQueuePMF hv pol countPMF x).toMeasure ∧
      (∫ y, sysRemDemand sHat y ∂(llmQueuePMF hv pol countPMF x).toMeasure) =
        sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests) +
          lam * bBar * expectedLifetimeMemory sHat reqPMF := by
  obtain ⟨hint_slot, hval_slot⟩ := integrable_and_integral_slotBatchDemand hv hCount hMean
  let g : SlotArrivalBatch → ValidSystemState sHat M reqPMF :=
    fun z ↦ stepValidSystemStateOrSelf pol x (batchToRequestsOrNil hv z)
  have hmap_pmf : (slotArrivalPMF countPMF reqPMF).map g = llmQueuePMF hv pol countPMF x := by
    rw [llmQueuePMF_def, ← map_batchToRequestsOrNil_slotArrivalPMF hv countPMF, PMF.map_comp]
    rfl
  have hmap_meas : ((slotArrivalPMF countPMF reqPMF).toMeasure).map g =
      (llmQueuePMF hv pol countPMF x).toMeasure := by
    rw [PMF.toMeasure_map g (slotArrivalPMF countPMF reqPMF) (measurable_of_countable _),
      hmap_pmf]
  let rhs : SlotArrivalBatch → ℝ := fun z ↦
    (sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests)) +
      slotBatchDemand sHat z
  have hint_rhs : Integrable rhs (slotArrivalPMF countPMF reqPMF).toMeasure :=
    (integrable_const _).add hint_slot
  have hae := sysRemDemand_step_batchToRequestsOrNil_ae hv pol countPMF x
  have hint_comp : Integrable (fun z ↦ sysRemDemand sHat (g z))
      (slotArrivalPMF countPMF reqPMF).toMeasure :=
    hint_rhs.congr (hae.mono fun _ h ↦ h.symm)
  have hint_y : Integrable (sysRemDemand sHat) (llmQueuePMF hv pol countPMF x).toMeasure := by
    rw [← hmap_meas]
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr hint_comp
  refine ⟨hint_y, ?_⟩
  rw [← hmap_meas, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, integral_congr_ae hae]
  change ∫ z,
    ((sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests)) +
      slotBatchDemand sHat z) ∂(slotArrivalPMF countPMF reqPMF).toMeasure = _
  rw [integral_add (integrable_const _) hint_slot, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, hval_slot]

/-- Exact one-step expected remaining KV cache memory demand under `llmQueueKernel`: for every
valid system state `x`, `(llmQueueKernel x).real {y} * V(y)` is summable with series equal to
`V(x) - batchMemory + lam * bBar * E[g(s, o)]` (`proof.tex`, Eq. `\label{eq:recursion}`). -/
theorem summable_and_tsum_llmQueueKernel_sysRemDemand {sHat : ℕ} {M : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M)
    {countPMF : PMF ℕ} {lam bBar : ℝ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (x : ValidSystemState sHat M reqPMF) :
    Summable (fun y : ValidSystemState sHat M reqPMF ↦
        (llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) ∧
      (∑' y : ValidSystemState sHat M reqPMF,
        (llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) =
          sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests) +
            lam * bBar * expectedLifetimeMemory sHat reqPMF := by
  obtain ⟨hint_y, hval_y⟩ := integrable_and_integral_oneStep_sysRemDemand hv pol hCount hMean x
  set Q := llmQueuePMF hv pol countPMF x
  have hlint_lt : (∫⁻ y, ENNReal.ofReal (sysRemDemand sHat y) ∂Q.toMeasure) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (sysRemDemand_nonneg sHat))).mp
      hint_y.2
  rw [lintegral_countable'] at hlint_lt
  have heq_enn : (fun y : ValidSystemState sHat M reqPMF ↦
      ENNReal.ofReal (sysRemDemand sHat y) * Q.toMeasure {y}) =
      fun y : ValidSystemState sHat M reqPMF ↦
        ENNReal.ofReal ((llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) := by
    funext y
    rw [llmQueueKernel_real_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Q.apply_ne_top y)]
  rw [heq_enn] at hlint_lt
  have hsumm : Summable (fun y : ValidSystemState sHat M reqPMF ↦
      (llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) := by
    refine (ENNReal.summable_toReal hlint_lt.ne).congr fun y ↦ ?_
    exact ENNReal.toReal_ofReal
      (mul_nonneg ENNReal.toReal_nonneg (sysRemDemand_nonneg sHat y))
  refine ⟨hsumm, ?_⟩
  have htsum_eq := PMF.integral_eq_tsum Q (sysRemDemand sHat) hint_y
  simp_rw [smul_eq_mul] at htsum_eq
  have htsum_real : (∑' y : ValidSystemState sHat M reqPMF,
      (llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) =
      ∫ y, sysRemDemand sHat y ∂Q.toMeasure := by
    simpa only [llmQueueKernel_real_singleton] using htsum_eq.symm
  exact htsum_real.trans hval_y

/-- **One-step Foster–Lyapunov drift inequality** (`proof.tex`, Eq. `\label{eq:lya}`): whenever
$\lambda < \mu(1 - \delta)$ and $V(x) > K$, the expected remaining demand decreases by at least
$\varepsilon = (\mu(1 - \delta) - \lambda)\bar{b}\mathbb{E}[g(s, o)] > 0$. -/
theorem foster_drift_llmQueueKernel {sHat : ℕ} {M bBar lam : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (hb : 0 < bBar)
    (pol : BatchingPolicy sHat M) {countPMF : PMF ℕ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (hstable : lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF)) :
    let eps :=
      (processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) - lam) *
        bBar * expectedLifetimeMemory sHat reqPMF
    0 < eps ∧
      ∀ x ∉ lyapunovSublevel sHat M reqPMF (lyapunovThreshold sHat M reqPMF),
        Summable (fun y : ValidSystemState sHat M reqPMF ↦
          (llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) ∧
        eps + (∑' y : ValidSystemState sHat M reqPMF,
          (llmQueueKernel hv pol countPMF x).real {y} * sysRemDemand sHat y) ≤
            sysRemDemand sHat x := by
  dsimp only
  have hexp : 0 < expectedLifetimeMemory sHat reqPMF :=
    (summable_and_pos_expectedLifetimeMemory hv).2
  have heps : 0 < (processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) - lam) *
      bBar * expectedLifetimeMemory sHat reqPMF :=
    mul_pos (mul_pos (sub_pos.mpr hstable) hb) hexp
  have heps_eq :
      (processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) - lam) *
        bBar * expectedLifetimeMemory sHat reqPMF =
      M * (1 - memorySlack M reqPMF) - lam * bBar * expectedLifetimeMemory sHat reqPMF := by
    have hden : bBar * expectedLifetimeMemory sHat reqPMF ≠ 0 := (mul_pos hb hexp).ne'
    rw [processingRate_def]
    calc (M / (bBar * expectedLifetimeMemory sHat reqPMF) *
            (1 - memorySlack M reqPMF) - lam) * bBar * expectedLifetimeMemory sHat reqPMF
        = (M / (bBar * expectedLifetimeMemory sHat reqPMF) *
            (bBar * expectedLifetimeMemory sHat reqPMF)) * (1 - memorySlack M reqPMF) -
            lam * bBar * expectedLifetimeMemory sHat reqPMF := by ring
      _ = M * (1 - memorySlack M reqPMF) - lam * bBar * expectedLifetimeMemory sHat reqPMF := by
            rw [div_mul_cancel₀ _ hden]
  refine ⟨heps, fun x hx ↦ ?_⟩
  rw [mem_lyapunovSublevel_iff, not_le] at hx
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_llmQueueKernel_sysRemDemand hv pol hCount hMean x
  have hsat :=
    workConserving_saturation_of_gt_threshold hv hM x (pol.workConserving x.state.requests) hx
  refine ⟨hsumm, ?_⟩
  rw [htsum, heps_eq]
  linarith

/-! ### 3. Theorem 2: Positive Recurrence and Unique Stationary Distribution -/

/-- **Theorem 2 (`\label{thm:stable}`, Irreducible Policy Form)**: If $\lambda < \mu(1 - \delta)$,
then under any irreducible work-conserving continuous-batching policy (`model.tex:79`), every
valid system state is positive recurrent and the discrete-time Markov chain admits a unique
stationary probability measure. -/
theorem stable_of_lt_processingRate_mul_one_sub {sHat : ℕ} {M bBar lam : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (hb : 0 < bBar)
    (pol : BatchingPolicy sHat M) {countPMF : PMF ℕ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (hstable : lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF))
    [(llmQueueKernel hv pol countPMF).IsIrreducible Measure.count] :
    (∀ x : ValidSystemState sHat M reqPMF,
        (llmQueueKernel hv pol countPMF).IsPositiveRecurrent x) ∧
      ∃! π : Measure (ValidSystemState sHat M reqPMF),
        IsProbabilityMeasure π ∧ (llmQueueKernel hv pol countPMF).Invariant π := by
  let A : Set (ValidSystemState sHat M reqPMF) :=
    lyapunovSublevel sHat M reqPMF (lyapunovThreshold sHat M reqPMF)
  let eps : ℝ :=
    (processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) - lam) *
      bBar * expectedLifetimeMemory sHat reqPMF
  obtain ⟨heps, hdrift⟩ := foster_drift_llmQueueKernel hv hM hb pol hCount hMean hstable
  have hA_fin : A.Finite := finite_lyapunovSublevel hv _
  have hA_ne : A.Nonempty := nonempty_lyapunovSublevel_threshold hv hM
  have hbound : ∀ a ∈ A, Summable (fun y : ValidSystemState sHat M reqPMF ↦
      (llmQueueKernel hv pol countPMF a).real {y} * sysRemDemand sHat y) :=
    fun a _ ↦ (summable_and_tsum_llmQueueKernel_sysRemDemand hv pol hCount hMean a).1
  exact ⟨fun x ↦ Kernel.isPositiveRecurrent_of_foster_real (llmQueueKernel hv pol countPMF)
      A hA_fin hA_ne eps heps (sysRemDemand sHat) (sysRemDemand_nonneg sHat) hdrift hbound x,
    Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
      (llmQueueKernel hv pol countPMF) A hA_fin hA_ne eps heps (sysRemDemand sHat)
      (sysRemDemand_nonneg sHat) hdrift hbound⟩

private lemma summable_and_tsum_reachableQueueKernel_sysRemDemand {sHat : ℕ} {M : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M)
    (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ)
    (hsumm_valid : ∀ z : ValidSystemState sHat M reqPMF,
      Summable (fun y : ValidSystemState sHat M reqPMF ↦
        (llmQueueKernel hv pol countPMF z).real {y} * sysRemDemand sHat y))
    (x : ReachableSystemState hv hM pol countPMF) :
    Summable (fun y : ReachableSystemState hv hM pol countPMF ↦
        (reachableQueueKernel hv hM pol countPMF x).real {y} * sysRemDemand sHat y.val) ∧
      (∑' y : ReachableSystemState hv hM pol countPMF,
        (reachableQueueKernel hv hM pol countPMF x).real {y} * sysRemDemand sHat y.val) =
          ∑' z : ValidSystemState sHat M reqPMF,
            (llmQueueKernel hv pol countPMF x.val).real {z} * sysRemDemand sHat z := by
  let f : ValidSystemState sHat M reqPMF → ℝ :=
    fun z ↦ (llmQueueKernel hv pol countPMF x.val).real {z} * sysRemDemand sHat z
  have hcomp : Summable (fun y : ReachableSystemState hv hM pol countPMF ↦ f y.val) :=
    (hsumm_valid x.val).comp_injective (ReachableSystemState.val_injective hv hM pol countPMF)
  have heq_term : ∀ y : ReachableSystemState hv hM pol countPMF,
      (reachableQueueKernel hv hM pol countPMF x).real {y} * sysRemDemand sHat y.val = f y.val := by
    intro y
    dsimp only [f]
    rw [reachableQueueKernel_real_singleton, llmQueueKernel_real_singleton]
  have hsupp : Function.support f ⊆
      Set.range (ReachableSystemState.val (hv := hv) (hM := hM) (pol := pol)
        (countPMF := countPMF)) := by
    intro z hz
    dsimp only [f, Function.mem_support] at hz
    have hmass_ne : (llmQueueKernel hv pol countPMF x.val).real {z} ≠ 0 := left_ne_zero_of_mul hz
    have hpos_pmf : 0 < llmQueuePMF hv pol countPMF x.val z := by
      rw [llmQueueKernel_real_singleton] at hmass_ne
      exact pos_iff_ne_zero.mpr (ENNReal.toReal_ne_zero.mp hmass_ne).1
    have hstep : (llmQueueKernel hv pol countPMF).Reaches x.val z := by
      refine Kernel.reaches_of_pos ?_
      rw [llmQueueKernel_def, Kernel.ofPMF_apply_singleton]
      exact hpos_pmf
    exact ⟨⟨z, x.reaches.trans hstep⟩, rfl⟩
  refine ⟨hcomp.congr fun y ↦ (heq_term y).symm, ?_⟩
  simp_rw [heq_term]
  exact (tsum_range f (ReachableSystemState.val_injective hv hM pol countPMF)).symm.trans
    (tsum_subtype_eq_of_support_subset hsupp)

/-- **Theorem 2 (`\label{thm:stable}`, Unconditional Communicating-Class Form)**: Whenever
$0 < M$, $\delta \le 1$, $0 < \mathbb{P}(N = 0)$, and $\lambda < \mu(1 - \delta)$, the
discrete-time Markov chain on the communicating class `ReachableSystemState` is unconditionally
irreducible, every reachable state is positive recurrent, and there exists a unique stationary
probability measure. -/
theorem stable_reachable_of_lt_processingRate_mul_one_sub {sHat : ℕ} {M bBar lam : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (hb : 0 < bBar)
    (hδ : memorySlack M reqPMF ≤ 1) (pol : BatchingPolicy sHat M) {countPMF : PMF ℕ}
    (hzero : 0 < countPMF 0)
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (hstable : lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF)) :
    (∀ x : ReachableSystemState hv hM pol countPMF,
        (reachableQueueKernel hv hM pol countPMF).IsPositiveRecurrent x) ∧
      ∃! π : Measure (ReachableSystemState hv hM pol countPMF),
        IsProbabilityMeasure π ∧ (reachableQueueKernel hv hM pol countPMF).Invariant π := by
  have : (reachableQueueKernel hv hM pol countPMF).IsIrreducible Measure.count :=
    isIrreducible_reachableQueueKernel hv hM hδ hzero pol
  let K := lyapunovThreshold sHat M reqPMF
  let A : Set (ReachableSystemState hv hM pol countPMF) :=
    {x | sysRemDemand sHat x.val ≤ K}
  let eps : ℝ :=
    (processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) - lam) *
      bBar * expectedLifetimeMemory sHat reqPMF
  obtain ⟨heps, hdrift_valid⟩ := foster_drift_llmQueueKernel hv hM hb pol hCount hMean hstable
  have hA_fin : A.Finite :=
    (finite_lyapunovSublevel hv K).preimage
      ((ReachableSystemState.val_injective hv hM pol countPMF).injOn)
  have hA_ne : A.Nonempty := by
    refine ⟨emptyReachableState hv hM pol countPMF, ?_⟩
    change sysRemDemand sHat (emptyReachableState hv hM pol countPMF).val ≤ K
    rw [emptyReachableState_val, sysRemDemand_emptySystemState]
    exact (lyapunovThreshold_pos hv hM).le
  have hsumm_all : ∀ z : ValidSystemState sHat M reqPMF,
      Summable (fun y : ValidSystemState sHat M reqPMF ↦
        (llmQueueKernel hv pol countPMF z).real {y} * sysRemDemand sHat y) :=
    fun z ↦ (summable_and_tsum_llmQueueKernel_sysRemDemand hv pol hCount hMean z).1
  have hbound : ∀ a ∈ A, Summable (fun y : ReachableSystemState hv hM pol countPMF ↦
      (reachableQueueKernel hv hM pol countPMF a).real {y} * sysRemDemand sHat y.val) :=
    fun a _ ↦ (summable_and_tsum_reachableQueueKernel_sysRemDemand hv hM pol countPMF
      hsumm_all a).1
  have hdrift : ∀ x ∉ A,
      Summable (fun y : ReachableSystemState hv hM pol countPMF ↦
        (reachableQueueKernel hv hM pol countPMF x).real {y} * sysRemDemand sHat y.val) ∧
      eps + (∑' y : ReachableSystemState hv hM pol countPMF,
        (reachableQueueKernel hv hM pol countPMF x).real {y} * sysRemDemand sHat y.val) ≤
          sysRemDemand sHat x.val := by
    intro x hx
    obtain ⟨hs, ht⟩ :=
      summable_and_tsum_reachableQueueKernel_sysRemDemand hv hM pol countPMF hsumm_all x
    obtain ⟨_, hle⟩ := hdrift_valid x.val hx
    exact ⟨hs, by linarith⟩
  exact ⟨fun x ↦ Kernel.isPositiveRecurrent_of_foster_real
      (reachableQueueKernel hv hM pol countPMF) A hA_fin hA_ne eps heps
      (fun x ↦ sysRemDemand sHat x.val) (fun x ↦ sysRemDemand_nonneg sHat x.val)
      hdrift hbound x,
    Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
      (reachableQueueKernel hv hM pol countPMF) A hA_fin hA_ne eps heps
      (fun x ↦ sysRemDemand sHat x.val) (fun x ↦ sysRemDemand_nonneg sHat x.val)
      hdrift hbound⟩

/-- Specialization of **Theorem 2** to Poisson slot arrivals
`Po(lam * bBar)`: when $\lambda < \mu(1 - \delta)$, every reachable state is positive recurrent and
there exists a unique stationary probability measure. -/
theorem stable_reachable_poisson_of_lt_processingRate_mul_one_sub {sHat : ℕ} {M bBar lam : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (hb : 0 < bBar)
    (hδ : memorySlack M reqPMF ≤ 1) (pol : BatchingPolicy sHat M)
    {r : ℝ≥0} (hr : (r : ℝ) = lam * bBar)
    (hstable : lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF)) :
    (∀ x : ReachableSystemState hv hM pol (poissonMeasure r).toPMF,
        (reachableQueueKernel hv hM pol (poissonMeasure r).toPMF).IsPositiveRecurrent x) ∧
      ∃! π : Measure (ReachableSystemState hv hM pol (poissonMeasure r).toPMF),
        IsProbabilityMeasure π ∧
          (reachableQueueKernel hv hM pol (poissonMeasure r).toPMF).Invariant π := by
  have hmeas : (poissonMeasure r).toPMF.toMeasure = poissonMeasure r :=
    Measure.toPMF_toMeasure _
  have hzero : 0 < (poissonMeasure r).toPMF 0 := by
    rw [Measure.toPMF_apply, poissonMeasure_singleton]
    simp [ENNReal.ofReal_pos.mpr (Real.exp_pos _)]
  have hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r).toPMF.toMeasure := by
    rw [hmeas]
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hMean : (∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r).toPMF.toMeasure) = lam * bBar := by
    rw [hmeas, TauCeti.Probability.integral_natCast_poissonMeasure, hr]
  exact stable_reachable_of_lt_processingRate_mul_one_sub hv hM hb hδ pol hzero hCount hMean
    hstable

/-- **Drift Obstruction to Stationarity in the Overloaded Regime**: when
$\lambda > \mu$, every state `x` has strictly positive expected one-step drift in `sysRemDemand`,
so no `sysRemDemand`-integrable invariant probability measure can exist. -/
theorem not_invariant_of_overload {sHat : ℕ} {M bBar lam : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (hb : 0 < bBar)
    (pol : BatchingPolicy sHat M) {countPMF : PMF ℕ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (hover : processingRate M bBar sHat reqPMF < lam)
    {π : Measure (ValidSystemState sHat M reqPMF)} [IsProbabilityMeasure π]
    (hint : Integrable (sysRemDemand sHat) π) :
    ¬ (llmQueueKernel hv pol countPMF).Invariant π := by
  have hML : M < lam * bBar * expectedLifetimeMemory sHat reqPMF := by
    have h1 := (processingRate_lt_iff hv hb).mp hover
    have h2 := (div_lt_iff₀ hb).mp h1
    linarith
  refine Kernel.not_invariant_of_pos_drift (llmQueueKernel hv pol countPMF) hint fun x ↦ ?_
  obtain ⟨_, hval⟩ := integrable_and_integral_oneStep_sysRemDemand hv pol hCount hMean x
  have hfeas : IsFeasibleBatch sHat M x.state.requests (pol.select x.state.requests) :=
    ((isWorkConservingBatch_def _ _ _ _).mp (pol.workConserving x.state.requests)).1
  have hbatch : batchMemory sHat x.state.requests (pol.select x.state.requests) ≤ M :=
    ((isFeasibleBatch_def _ _ _ _).mp hfeas).2
  rw [llmQueueKernel_def, Kernel.ofPMF_apply]
  linarith

/-! ### 4. Mixture Processing Rate, Multi-GPU Provisioning, and Joint Witness -/

/-- Effective long-run processing rate $\mu_{\mathrm{mix}} = \frac{M}{\sum_{\ell \in s} q_\ell
\bar{b}_\ell \mathbb{E}_{F_\ell}[g(s, o)]}$ for a piecewise-stationary workload mixture
(`numerical.tex`, lines 60--66). -/
noncomputable def mixtureProcessingRate {ι : Type*} (s : Finset ι) (M : ℝ)
    (q bBar : ι → ℝ) (sHat : ℕ) (reqPMF : ι → PMF (ℕ × ℕ)) : ℝ :=
  M / ∑ l ∈ s, q l * bBar l * expectedLifetimeMemory sHat (reqPMF l)

/-- Definitional expansion of `mixtureProcessingRate`. -/
theorem mixtureProcessingRate_def {ι : Type*} (s : Finset ι) (M : ℝ)
    (q bBar : ι → ℝ) (sHat : ℕ) (reqPMF : ι → PMF (ℕ × ℕ)) :
    mixtureProcessingRate s M q bBar sHat reqPMF =
      M / ∑ l ∈ s, q l * bBar l * expectedLifetimeMemory sHat (reqPMF l) := by
  rw [mixtureProcessingRate]

/-- Harmonic-mean identity $\mu_{\mathrm{mix}} = \left(\sum_{\ell \in s} \frac{q_\ell}{\mu_\ell}
\right)^{-1}$ for piecewise-stationary workload mixtures (`numerical.tex`, lines 61--66). -/
theorem mixtureProcessingRate_eq_inv_sum {ι : Type*} (s : Finset ι) (M : ℝ)
    (q bBar : ι → ℝ) (sHat : ℕ) (reqPMF : ι → PMF (ℕ × ℕ)) :
    mixtureProcessingRate s M q bBar sHat reqPMF =
      (∑ l ∈ s, q l / processingRate M (bBar l) sHat (reqPMF l))⁻¹ := by
  rw [mixtureProcessingRate_def]
  have hsum : (∑ l ∈ s, q l / processingRate M (bBar l) sHat (reqPMF l)) =
      (∑ l ∈ s, q l * bBar l * expectedLifetimeMemory sHat (reqPMF l)) / M := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [processingRate_def, div_div_eq_mul_div]
    ring
  rw [hsum, inv_div]

/-- Multi-GPU replica provisioning threshold (`conclusion.tex:4`, `theory.tex:59`): for `N > 0`
identical replicas each sustaining effective service rate `muEff > 0`, the per-replica arrival rate
`lam / N` is strictly below `muEff` if and only if `⌊lam / muEff⌋₊ + 1 ≤ N`. -/
theorem multiGPU_per_worker_rate_lt_iff {lam muEff : ℝ} (hmu : 0 < muEff)
    {N : ℕ} (hN : 0 < N) :
    lam / (N : ℝ) < muEff ↔ Nat.floor (lam / muEff) + 1 ≤ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_lt_iff₀ hN_pos, mul_comm muEff, ← div_lt_iff₀ hmu, ← Nat.floor_lt' hN.ne']
  omega

private noncomputable def witnessReqPMF : PMF (ℕ × ℕ) :=
  ⟨fun p ↦
    if p = (512, 512) then (1 / 2 : ℝ≥0∞)
    else if p = (1024, 1024) then (1 / 2 : ℝ≥0∞) else 0,
    by
      have hhas : HasSum
          (fun p : ℕ × ℕ ↦
            if p = (512, 512) then (1 / 2 : ℝ≥0∞)
            else if p = (1024, 1024) then (1 / 2 : ℝ≥0∞) else 0)
          (∑ p ∈ ({(512, 512), (1024, 1024)} : Finset (ℕ × ℕ)),
            if p = (512, 512) then (1 / 2 : ℝ≥0∞)
            else if p = (1024, 1024) then (1 / 2 : ℝ≥0∞) else 0) := by
        refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2]
      have hne : ((512, 512) : ℕ × ℕ) ≠ (1024, 1024) := by decide
      rw [Finset.sum_pair hne] at hhas
      simp only [↓reduceIte, hne.symm] at hhas
      rwa [ENNReal.add_halves] at hhas⟩

private lemma witnessReqPMF_apply (p : ℕ × ℕ) :
    witnessReqPMF p =
      if p = (512, 512) then (1 / 2 : ℝ≥0∞)
      else if p = (1024, 1024) then (1 / 2 : ℝ≥0∞) else 0 := rfl

private lemma witnessReqPMF_support :
    witnessReqPMF.support = ({(512, 512), (1024, 1024)} : Set (ℕ × ℕ)) := by
  ext p
  rw [PMF.mem_support_iff, witnessReqPMF_apply]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

private lemma witness_maxRequestTokens_le : maxRequestTokens witnessReqPMF ≤ (2048 : ℝ≥0∞) := by
  rw [maxRequestTokens_def]
  refine essSup_le_of_ae_le (2048 : ℝ≥0∞) ?_
  rw [Filter.EventuallyLE, ae_iff]
  have hdisj : Disjoint witnessReqPMF.support
      {p : ℕ × ℕ | ¬ ((p.1 + p.2 : ℕ) : ℝ≥0∞) ≤ (2048 : ℝ≥0∞)} := by
    refine Set.disjoint_left.mpr fun p hp hnot ↦ hnot ?_
    rw [witnessReqPMF_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num
  exact (PMF.toMeasure_apply_eq_zero_iff witnessReqPMF MeasurableSet.of_discrete).mpr hdisj

private lemma witnessValidRequestDist : ValidRequestDist 512 witnessReqPMF where
  sHat_pos := by decide
  prompt_pos p hp := by
    rw [witnessReqPMF_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> decide
  decode_pos p hp := by
    rw [witnessReqPMF_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> decide
  chunk_dvd p hp := by
    rw [witnessReqPMF_support, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> decide
  essSup_ne_top := ne_top_of_le_ne_top (by norm_num) witness_maxRequestTokens_le

private lemma witness_memorySlack_le : memorySlack 131000 witnessReqPMF ≤ 2048 / 131000 := by
  rw [memorySlack_def, maxRequestTokensReal_def]
  have htoReal : (maxRequestTokens witnessReqPMF).toReal ≤ 2048 := by
    simpa using ENNReal.toReal_mono (by norm_num) witness_maxRequestTokens_le
  exact div_le_div_of_nonneg_right htoReal (by norm_num)

private lemma witness_expectedLifetimeMemory :
    expectedLifetimeMemory 512 witnessReqPMF = 984448 := by
  have hlife1 : lifetimeMemory 512 512 512 = 393984 := by
    rw [lifetimeMemory_eq_formula (dvd_refl 512)]
    norm_num
  have hlife2 : lifetimeMemory 512 1024 1024 = 1574912 := by
    rw [lifetimeMemory_eq_formula ⟨2, rfl⟩]
    norm_num
  have hne : ((512, 512) : ℕ × ℕ) ≠ (1024, 1024) := by decide
  rw [expectedLifetimeMemory_def,
    tsum_eq_sum (s := ({(512, 512), (1024, 1024)} : Finset (ℕ × ℕ)))]
  · rw [Finset.sum_pair hne]
    have hp1 : (witnessReqPMF (512, 512)).toReal = 1 / 2 := by
      simp [witnessReqPMF_apply]
    have hp2 : (witnessReqPMF (1024, 1024)).toReal = 1 / 2 := by
      simp [witnessReqPMF_apply, hne.symm]
    rw [hp1, hp2, hlife1, hlife2]
    norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hp0 : (witnessReqPMF p).toReal = 0 := by
      simp [witnessReqPMF_apply, hp.1, hp.2]
    rw [hp0, zero_mul]

/-- Joint non-vacuity witness for **Theorem 2**: constructs a concrete
multi-point GPU inference workload (`sHat = 512`, `M = 131000`, `bBar = 372 / 10000`, `lam = 1`,
two distinct supported request types `(512, 512)` and `(1024, 1024)`, Poisson slot arrivals
`Po(lam * bBar)`, and FCFS continuous batching `fcfsPolicy`) satisfying every hypothesis of
Theorem 2 and concluding positive recurrence and unique stationary distribution. -/
theorem stable_nonvacuous_witness :
    ∃ (sHat : ℕ) (M bBar lam : ℝ) (reqPMF : PMF (ℕ × ℕ))
      (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M),
      0 < bBar ∧
      memorySlack M reqPMF ≤ 1 ∧
      ∃ r : ℝ≥0,
        (r : ℝ) = lam * bBar ∧
        lam < processingRate M bBar sHat reqPMF * (1 - memorySlack M reqPMF) ∧
        (∀ x : ReachableSystemState hv hM (fcfsPolicy sHat hM.le) (poissonMeasure r).toPMF,
          (reachableQueueKernel hv hM (fcfsPolicy sHat hM.le)
            (poissonMeasure r).toPMF).IsPositiveRecurrent x) ∧
        ∃! π : Measure (ReachableSystemState hv hM (fcfsPolicy sHat hM.le)
            (poissonMeasure r).toPMF),
          IsProbabilityMeasure π ∧
            (reachableQueueKernel hv hM (fcfsPolicy sHat hM.le)
              (poissonMeasure r).toPMF).Invariant π := by
  have hδ1 : memorySlack 131000 witnessReqPMF ≤ 1 := witness_memorySlack_le.trans (by norm_num)
  have hmu_eq : processingRate 131000 (372 / 10000) 512 witnessReqPMF =
      131000 / ((372 / 10000 : ℝ) * 984448) := by
    rw [processingRate_def, witness_expectedLifetimeMemory]
  have hslack_ge : 1 - 2048 / 131000 ≤ 1 - memorySlack 131000 witnessReqPMF := by
    linarith [witness_memorySlack_le]
  have hprod : (131000 / ((372 / 10000 : ℝ) * 984448)) * (1 - 2048 / 131000) ≤
      processingRate 131000 (372 / 10000) 512 witnessReqPMF *
        (1 - memorySlack 131000 witnessReqPMF) := by
    rw [hmu_eq]
    exact mul_le_mul_of_nonneg_left hslack_ge (by positivity)
  have hrate : (1 : ℝ) <
      processingRate 131000 (372 / 10000) 512 witnessReqPMF *
        (1 - memorySlack 131000 witnessReqPMF) := by
    linarith [show (1 : ℝ) < (131000 / ((372 / 10000 : ℝ) * 984448)) * (1 - 2048 / 131000) by
      norm_num]
  let r : ℝ≥0 := ⟨372 / 10000, by norm_num⟩
  have hr : (r : ℝ) = (1 : ℝ) * (372 / 10000) := by
    change (372 / 10000 : ℝ) = (1 : ℝ) * (372 / 10000)
    norm_num
  obtain ⟨hpos, huniq⟩ := stable_reachable_poisson_of_lt_processingRate_mul_one_sub
    witnessValidRequestDist (by norm_num : (0 : ℝ) < 131000)
    (by norm_num : (0 : ℝ) < 372 / 10000) hδ1 (fcfsPolicy 512 (by norm_num)) hr hrate
  exact ⟨512, 131000, 372 / 10000, 1, witnessReqPMF, witnessValidRequestDist,
    by norm_num, by norm_num, hδ1, r, hr, hrate, hpos, huniq⟩

end Papers.arxiv_2605_04595
