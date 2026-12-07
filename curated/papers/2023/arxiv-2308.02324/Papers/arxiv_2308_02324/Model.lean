module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Giuseppe Caire, Sławomir
   Stańczak, "Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse
   synchronization", arXiv:2308.02324 (v1), https://arxiv.org/abs/2308.02324. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.MarkovChain.Stationary
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Multi-point intermittent block fading channel model

This module formalizes the probabilistic channel model for a multi-point intermittent block
fading link between `L` transmitters and a single receiver, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2308_02324.blockageKernel`: two-state Markov transition kernel on `Bool`.
* `Papers.arxiv_2308_02324.blockageProb`: stationary blockage probability `p / (p + q)`.
* `Papers.arxiv_2308_02324.blockageStationaryMeasure`: Bernoulli stationary law on `Bool`.
* `Papers.arxiv_2308_02324.activeCount`: number of connected transmitters in a blockage profile.
* `Papers.arxiv_2308_02324.channelCoeff`, `Papers.arxiv_2308_02324.channelVec`: complex
  intermittent line-of-sight channel coefficients and channel vector.
* `Papers.arxiv_2308_02324.IsAdmissibleCSITPolicy`: partial-CSIT transmit covariance policies
  with positive semidefinite matrices and per-transmitter power bound `Pmax`.
* `Papers.arxiv_2308_02324.instCapacityRate`: instantaneous mutual information rate.
* `Papers.arxiv_2308_02324.phaseMeasure`, `Papers.arxiv_2308_02324.modelMeasure`: uniform
  phase distribution on `(0, 2π]` and canonical joint product space for independent blockages and
  phases.
-/

public section

namespace Papers.arxiv_2308_02324

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal ProbabilityTheory unitInterval

/-! ### Binary Markov blockage chain -/

/-- Transition kernel of the two-state Markov blockage chain on `Bool` (`true` connected,
`false` blocked), with transitions `p` (`true ↦ false`) and `q` (`false ↦ true`). -/
noncomputable def blockageKernel (p q : unitInterval) : Kernel Bool Bool :=
  ⟨fun b ↦ if b then Ber(false, true, p) else Ber(true, false, q), .of_discrete⟩

/-- Definitional characterization of `blockageKernel`. -/
theorem blockageKernel_def (p q : unitInterval) :
    (blockageKernel p q : Bool → Measure Bool) =
      fun b ↦ if b then Ber(false, true, p) else Ber(true, false, q) := by rfl

/-- Evaluation of `blockageKernel` at a state `b : Bool`. -/
@[simp]
theorem blockageKernel_apply (p q : unitInterval) (b : Bool) :
    blockageKernel p q b = if b then Ber(false, true, p) else Ber(true, false, q) := by rfl

instance isMarkovKernel_blockageKernel (p q : unitInterval) :
    IsMarkovKernel (blockageKernel p q) :=
  ⟨fun b ↦ by rw [blockageKernel_apply]; cases b <;> infer_instance⟩

/-- Transition probability from the connected state `true` to the blocked state `false`. -/
theorem blockageKernel_true_false (p q : unitInterval) :
    blockageKernel p q true {false} = unitInterval.toNNReal p := by simp

/-- Real-valued transition probability from `true` to `false`. -/
theorem blockageKernel_true_real_false (p q : unitInterval) :
    (blockageKernel p q true).real {false} = p := by simp

/-- Transition probability from the blocked state `false` to the connected state `true`. -/
theorem blockageKernel_false_true (p q : unitInterval) :
    blockageKernel p q false {true} = unitInterval.toNNReal q := by simp

/-- Real-valued transition probability from `false` to `true`. -/
theorem blockageKernel_false_real_true (p q : unitInterval) :
    (blockageKernel p q false).real {true} = q := by simp

/-- Stationary blockage probability `p / (p + q)` of the two-state blockage Markov chain. -/
noncomputable def blockageProb (p q : ℝ) : ℝ := p / (p + q)

/-- Definitional characterization of `blockageProb`. -/
theorem blockageProb_def : blockageProb = fun p q : ℝ ↦ p / (p + q) := by rfl

/-- Evaluation formula for `blockageProb`. -/
@[simp]
theorem blockageProb_apply (p q : ℝ) : blockageProb p q = p / (p + q) := by rfl

/-- When `p ≥ 0`, `q ≥ 0`, and `p + q > 0`, the stationary blockage probability lies in
`[0, 1]`. -/
theorem blockageProb_mem_unitInterval {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
    blockageProb p q ∈ unitInterval := by
  rw [blockageProb_apply]
  exact ⟨div_nonneg hp hpq.le, (div_le_one hpq).mpr (le_add_of_nonneg_right hq)⟩

/-- Stationary Bernoulli law on `Bool` assigning probability `p_B` to `false` and `1 - p_B` to
`true`. -/
noncomputable def blockageStationaryMeasure (p_B : unitInterval) : Measure Bool :=
  Ber(false, true, p_B)

/-- Definitional characterization of `blockageStationaryMeasure`. -/
theorem blockageStationaryMeasure_def :
    blockageStationaryMeasure = fun p_B : unitInterval ↦ Ber(false, true, p_B) := by rfl

/-- Evaluation formula for `blockageStationaryMeasure`. -/
@[simp]
theorem blockageStationaryMeasure_apply (p_B : unitInterval) (s : Set Bool) :
    blockageStationaryMeasure p_B s = Ber(false, true, p_B) s := by rfl

instance isProbabilityMeasure_blockageStationaryMeasure (p_B : unitInterval) :
    IsProbabilityMeasure (blockageStationaryMeasure p_B) := by
  rw [blockageStationaryMeasure_def]; infer_instance

private lemma measure_bool_bind_real {μ : Measure Bool} [IsFiniteMeasure μ]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] (b : Bool) :
    (μ.bind κ).real {b} =
      μ.real {true} * (κ true).real {b} + μ.real {false} * (κ false).real {b} := by
  rw [Measure.real, Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable,
    lintegral_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [Measure.real, ENNReal.toReal_mul]; ring

/-- The Bernoulli law with parameter `p / (p + q)` is invariant for `blockageKernel p q` whenever
`p + q > 0`. -/
theorem blockageKernel_invariant {p q : unitInterval} (hpq : 0 < (p : ℝ) + (q : ℝ)) :
    (blockageKernel p q).Invariant
      (blockageStationaryMeasure
        ⟨blockageProb p q, blockageProb_mem_unitInterval p.2.1 q.2.1 hpq⟩) := by
  set pB : unitInterval := ⟨blockageProb p q, blockageProb_mem_unitInterval p.2.1 q.2.1 hpq⟩
  set ν := blockageStationaryMeasure pB
  rw [Kernel.Invariant]
  refine Measure.ext_of_measureReal_singleton fun b ↦ ?_
  have : IsProbabilityMeasure (ν.bind (blockageKernel p q)) := inferInstance
  rw [measure_bool_bind_real (blockageKernel p q) b]
  have h1 : ν.real {true} = 1 - (pB : ℝ) := by simp [ν, blockageStationaryMeasure_def]
  have h2 : ν.real {false} = (pB : ℝ) := by simp [ν, blockageStationaryMeasure_def]
  cases b
  · rw [h1, h2]
    have h3 : (blockageKernel p q true).real {false} = p := by simp
    have h4 : (blockageKernel p q false).real {false} = 1 - q := by simp
    rw [h3, h4]; simp only [pB, blockageProb_apply]; field_simp [hpq.ne']; ring
  · rw [h1, h2]
    have h3 : (blockageKernel p q true).real {true} = 1 - p := by simp
    have h4 : (blockageKernel p q false).real {true} = q := by simp
    rw [h3, h4]; simp only [pB, blockageProb_apply]; field_simp [hpq.ne']; ring

/-- Any invariant probability measure on `Bool` for `blockageKernel p q` with `p + q > 0`
coincides with `blockageStationaryMeasure (p / (p + q))`. -/
theorem eq_blockageStationaryMeasure_of_invariant {p q : unitInterval}
    (hpq : 0 < (p : ℝ) + (q : ℝ)) {μ : Measure Bool} [IsProbabilityMeasure μ]
    (hμ : (blockageKernel p q).Invariant μ) :
    μ = blockageStationaryMeasure
      ⟨blockageProb p q, blockageProb_mem_unitInterval p.2.1 q.2.1 hpq⟩ := by
  set pB : unitInterval := ⟨blockageProb p q, blockageProb_mem_unitInterval p.2.1 q.2.1 hpq⟩
  have hsum : μ.real {true} + μ.real {false} = 1 := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have hadd := measureReal_union (μ := μ) hdisj (measurableSet_singleton false)
    rw [huniv, probReal_univ] at hadd
    exact hadd.symm
  have hbind : (μ.bind (blockageKernel p q)).real {false} = μ.real {false} := by rw [hμ.def]
  rw [measure_bool_bind_real] at hbind
  have h1 : (blockageKernel p q true).real {false} = p := by simp
  have h2 : (blockageKernel p q false).real {false} = 1 - q := by simp
  rw [h1, h2] at hbind
  have hfalse : μ.real {false} = pB := by
    have htrue : μ.real {true} = 1 - μ.real {false} := by linarith
    rw [htrue] at hbind
    have hmul : μ.real {false} * ((p : ℝ) + q) = p := by linarith
    simpa [pB, blockageProb_apply] using eq_div_of_mul_eq hpq.ne' hmul
  have htrue : μ.real {true} = 1 - pB := by linarith
  refine Measure.ext_of_measureReal_singleton fun b ↦ ?_
  cases b <;> simp [hfalse, htrue, blockageStationaryMeasure_def]

/-- Every single-time marginal of a Markov blockage chain started at an invariant measure `ν`
has law `ν`. -/
theorem hasLaw_eval_of_invariant_markovChainLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure Bool} {p q : unitInterval} (hν : (blockageKernel p q).Invariant ν)
    {β : ℕ → Ω → Bool}
    (hβ : HasLaw (fun ω t ↦ β t ω) (markovChainLaw ν (blockageKernel p q)) P) (t : ℕ) :
    HasLaw (β t) ν P := by
  have hev := hβ.eval_markovChainLaw ν (blockageKernel p q) t
  have hpow : ∀ n : ℕ, ((blockageKernel p q) ^ n).Invariant ν := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Kernel.Invariant]
      change Kernel.id ∘ₘ ν = ν
      exact Measure.id_comp
    | succ n ih =>
      rw [pow_succ']
      exact hν.comp ih
  rwa [(hpow t).def] at hev

/-! ### Joint blockage process and active transmitter count -/

/-- Number of non-blocked (connected) transmitters in a blockage realization
`b : Fin L → Bool`. -/
def activeCount {L : ℕ} (b : Fin L → Bool) : ℕ :=
  ∑ l : Fin L, if b l then 1 else 0

/-- Definitional characterization of `activeCount`. -/
theorem activeCount_def {L : ℕ} :
    (activeCount : (Fin L → Bool) → ℕ) = fun b ↦ ∑ l : Fin L, if b l then 1 else 0 := by rfl

/-- Evaluation formula for `activeCount`. -/
theorem activeCount_apply {L : ℕ} (b : Fin L → Bool) :
    activeCount b = ∑ l : Fin L, if b l then 1 else 0 := by rfl

/-- The active transmitter count is bounded above by the total number of transmitters `L`. -/
@[simp]
theorem activeCount_le {L : ℕ} (b : Fin L → Bool) : activeCount b ≤ L := by
  calc
    activeCount b = ∑ l : Fin L, (if b l then 1 else 0) := by rfl
    _ ≤ ∑ _l : Fin L, 1 := Finset.sum_le_sum fun l _ ↦ by split_ifs <;> omega
    _ = L := by simp

/-- The active transmitter count is zero if and only if all transmitters are blocked. -/
@[simp]
theorem activeCount_eq_zero_iff {L : ℕ} (b : Fin L → Bool) :
    activeCount b = 0 ↔ b = fun _ ↦ false := by
  rw [activeCount_apply, Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext l; have hl := h l (Finset.mem_univ l); cases hbl : b l <;> simp_all
  · intro h l _; simp [h]

/-- At least one transmitter is active if and only if the blockage vector is not all `false`. -/
@[simp]
theorem activeCount_pos_iff {L : ℕ} (b : Fin L → Bool) :
    1 ≤ activeCount b ↔ b ≠ fun _ ↦ false := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, activeCount_eq_zero_iff]

/-- Real coercion of `activeCount`. -/
@[simp]
theorem activeCount_cast_real {L : ℕ} (b : Fin L → Bool) :
    (activeCount b : ℝ) = ∑ l : Fin L, if b l then (1 : ℝ) else 0 := by
  rw [activeCount_apply]; push_cast
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases b l <;> simp

private lemma hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = μ.real s := by
  rw [Measure.real, Measure.real, ← hX.map_eq,
    Measure.map_apply_of_aemeasurable hX.aemeasurable hs]

/-- Joint probability of an independent blockage profile factors as the product of marginal
blockage probabilities. -/
theorem jointBlockage_prob_eq_prod {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hIndep : iIndepFun β P)
    (hLaw : ∀ l, HasLaw (β l) (Ber(false, true, p_B)) P) (b : Fin L → Bool) :
    P.real {ω | (fun l ↦ β l ω) = b} = ∏ l : Fin L, P.real {ω | β l ω = b l} := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hPi : HasLaw (fun ω l ↦ β l ω) (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) P :=
    hIndep.hasLaw_pi hLaw
  have hpre : {ω | (fun l ↦ β l ω) = b} = (fun ω l ↦ β l ω) ⁻¹' {b} := rfl
  rw [hpre, hasLaw_measureReal_preimage hPi (measurableSet_singleton b),
    Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hprel : {ω | β l ω = b l} = β l ⁻¹' {b l} := rfl
  rw [hprel, hasLaw_measureReal_preimage (hLaw l) (measurableSet_singleton (b l))]
  rfl

private lemma activeCount_eq_card_filter {L : ℕ} (b : Fin L → Bool) :
    activeCount b = (Finset.univ.filter fun l : Fin L ↦ b l = true).card := by
  rw [activeCount_apply, Finset.card_filter]

private lemma pi_bernoulli_real_singleton {L : ℕ} (p_B : unitInterval) (b : Fin L → Bool) :
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b} =
      (1 - (p_B : ℝ)) ^ activeCount b * (p_B : ℝ) ^ (L - activeCount b) := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  have hprod : ∏ l : Fin L, (Ber(false, true, p_B) {b l}).toReal =
      ∏ l : Fin L, if b l = true then (1 - (p_B : ℝ)) else (p_B : ℝ) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    cases b l
    · change Ber(false, true, p_B).real {false} = p_B; simp
    · change Ber(false, true, p_B).real {true} = 1 - p_B; simp
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter fun l : Fin L ↦ b l = true).card = activeCount b :=
    (activeCount_eq_card_filter b).symm
  have hcard2 : (Finset.univ.filter fun l : Fin L ↦ ¬(b l = true)).card = L - activeCount b := by
    rw [Finset.filter_not, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin, ← hcard1]
  rw [hcard1, hcard2]

/-- The number of non-blocked transmitters among `L` independent `Ber(false, true, p_B)` links
follows the `Bin(L, 1 - p_B)` distribution. -/
theorem hasLaw_activeCount_binomial {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hIndep : iIndepFun β P)
    (hLaw : ∀ l, HasLaw (β l) (Ber(false, true, p_B)) P) :
    HasLaw (fun ω ↦ activeCount (fun l ↦ β l ω)) Bin(L, σ p_B) P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hPi : HasLaw (fun ω l ↦ β l ω) (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) P :=
    hIndep.hasLaw_pi hLaw
  have hcomp : HasLaw (activeCount ∘ fun ω l ↦ β l ω)
      ((Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).map activeCount) P :=
    HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩ hPi
  suffices hmap :
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).map activeCount = Bin(L, σ p_B) by
    simpa [Function.comp_def, hmap] using hcomp
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_measureReal_apply .of_discrete (measurableSet_singleton k)]
  have hpre : activeCount ⁻¹' {k} =
      ⋃ b ∈ (Finset.univ.filter fun b : Fin L → Bool ↦ activeCount b = k),
        ({b} : Set (Fin L → Bool)) := by ext b; simp
  rw [hpre, measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
    fun _ _ ↦ measurableSet_singleton _]
  have hconst : ∀ b ∈ Finset.univ.filter (fun b : Fin L → Bool ↦ activeCount b = k),
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b} =
        (1 - (p_B : ℝ)) ^ k * (p_B : ℝ) ^ (L - k) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [pi_bernoulli_real_singleton, hb]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun b : Fin L → Bool ↦ activeCount b = k).card =
      Nat.choose L k := by
    let φ : (Fin L → Bool) ≃ Finset (Fin L) :=
      { toFun := fun b ↦ Finset.univ.filter fun l ↦ b l = true
        invFun := fun s l ↦ decide (l ∈ s)
        left_inv := fun b ↦ by funext l; by_cases h : b l = true <;> simp [h]
        right_inv := fun s ↦ by ext l; simp }
    have himg : (Finset.univ.filter fun b : Fin L → Bool ↦ activeCount b = k).map φ.toEmbedding =
        (Finset.univ : Finset (Fin L)).powersetCard k := by
      ext s
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨b, hb, rfl⟩; simpa [φ, activeCount_eq_card_filter] using hb
      · intro hs
        refine ⟨φ.symm s, ?_, φ.apply_symm_apply s⟩
        rw [activeCount_eq_card_filter]
        simpa [φ] using hs
    rw [← Finset.card_map φ.toEmbedding, himg, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [hcard, binomial_real_singleton]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]; ring

/-- Probability that at least one transmitter is connected (`1 ≤ activeCount`). -/
theorem prob_activeCount_pos {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hIndep : iIndepFun β P)
    (hLaw : ∀ l, HasLaw (β l) (Ber(false, true, p_B)) P) :
    P.real {ω | 1 ≤ activeCount (fun l ↦ β l ω)} = 1 - (p_B : ℝ) ^ L := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hBin := hasLaw_activeCount_binomial hIndep hLaw
  have hset : {ω | 1 ≤ activeCount (fun l ↦ β l ω)} =
      ((fun ω ↦ activeCount (fun l ↦ β l ω)) ⁻¹' {0})ᶜ := by
    ext ω; simp [Nat.one_le_iff_ne_zero]
  have hnull : NullMeasurableSet ((fun ω ↦ activeCount (fun l ↦ β l ω)) ⁻¹' {0}) P :=
    hBin.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  rw [hset, measureReal_compl₀ hnull,
    hasLaw_measureReal_preimage hBin (measurableSet_singleton 0), binomial_real_zero]
  simp

/-- Probability that the joint blockage realization is not identically blocked. -/
theorem prob_jointBlockage_ne_zero {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p_B : unitInterval} {β : Fin L → Ω → Bool} (hIndep : iIndepFun β P)
    (hLaw : ∀ l, HasLaw (β l) (Ber(false, true, p_B)) P) :
    P.real {ω | (fun l ↦ β l ω) ≠ fun _ ↦ false} = 1 - (p_B : ℝ) ^ L := by
  have hset : {ω | (fun l ↦ β l ω) ≠ fun _ ↦ false} =
      {ω | 1 ≤ activeCount (fun l ↦ β l ω)} := by ext ω; simp
  rw [hset, prob_activeCount_pos hIndep hLaw]

/-! ### Channel vector and admissible CSIT covariance policies -/

/-- Complex channel coefficient `β * exp (I * θ)` for blockage indicator `β : Bool` and phase
shift `θ : ℝ`. -/
noncomputable def channelCoeff (β : Bool) (θ : ℝ) : ℂ :=
  (if β then (1 : ℂ) else 0) * Complex.exp (Complex.I * θ)

/-- Definitional characterization of `channelCoeff`. -/
theorem channelCoeff_def :
    channelCoeff =
      fun (β : Bool) (θ : ℝ) ↦ (if β then (1 : ℂ) else 0) * Complex.exp (Complex.I * θ) := by rfl

/-- Evaluation formula for `channelCoeff`. -/
@[simp]
theorem channelCoeff_apply (β : Bool) (θ : ℝ) :
    channelCoeff β θ = (if β then (1 : ℂ) else 0) * Complex.exp (Complex.I * θ) := by rfl

/-- Squared modulus of `channelCoeff` is `1` when connected and `0` when blocked. -/
theorem normSq_channelCoeff (β : Bool) (θ : ℝ) :
    Complex.normSq (channelCoeff β θ) = if β then 1 else 0 := by
  cases β
  · simp [channelCoeff_apply]
  · rw [channelCoeff_apply]
    simp only [↓reduceIte, one_mul]
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq]

/-- Measurability of `channelCoeff` on `Bool × ℝ`. -/
theorem measurable_channelCoeff : Measurable (fun p : Bool × ℝ ↦ channelCoeff p.1 p.2) := by
  have h1 : Measurable (fun b : Bool ↦ if b then (1 : ℂ) else 0) := .of_discrete
  have h2 : Measurable (fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) := by fun_prop
  exact (h1.comp measurable_fst).mul (h2.comp measurable_snd)

/-- Complex channel vector `h(b, t)` across `L` transmitters. -/
noncomputable def channelVec {L : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ) : Fin L → ℂ :=
  fun l ↦ channelCoeff (b l) (t l)

/-- Definitional characterization of `channelVec`. -/
theorem channelVec_def {L : ℕ} :
    (channelVec : (Fin L → Bool) → (Fin L → ℝ) → Fin L → ℂ) =
      fun b t l ↦ channelCoeff (b l) (t l) := by rfl

/-- Coordinate evaluation formula for `channelVec`. -/
@[simp]
theorem channelVec_apply {L : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ) (l : Fin L) :
    channelVec b t l = channelCoeff (b l) (t l) := by rfl

/-- Measurability of `channelVec` on `(Fin L → Bool) × (Fin L → ℝ)`. -/
theorem measurable_channelVec {L : ℕ} :
    Measurable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ channelVec p.1 p.2) := by
  refine measurable_pi_iff.mpr fun l ↦ ?_
  have hl : Measurable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ (p.1 l, p.2 l)) :=
    ((measurable_pi_apply l).comp measurable_fst).prodMk
      ((measurable_pi_apply l).comp measurable_snd)
  exact measurable_channelCoeff.comp hl

/-- Measurability of `channelVec b` as a function of phases `t : Fin L → ℝ`. -/
theorem measurable_channelVec_right {L : ℕ} (b : Fin L → Bool) :
    Measurable (channelVec b) :=
  measurable_channelVec.comp (measurable_const.prodMk measurable_id)

/-- Admissibility of a partial-CSIT transmit covariance policy `Q`: for every blockage state `b`,
`Q b` is Hermitian positive semidefinite with every diagonal power entry bounded by `Pmax`. -/
def IsAdmissibleCSITPolicy {L : ℕ} (Pmax : ℝ)
    (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) : Prop :=
  ∀ b, (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax

/-- Definitional characterization of `IsAdmissibleCSITPolicy`. -/
theorem isAdmissibleCSITPolicy_def {L : ℕ} (Pmax : ℝ)
    (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) :
    IsAdmissibleCSITPolicy Pmax Q ↔ ∀ b, (Q b).PosSemidef ∧ ∀ l, (Q b l l).re ≤ Pmax := by rfl

/-- Positive semidefiniteness of each covariance matrix in an admissible policy. -/
theorem IsAdmissibleCSITPolicy.posSemidef {L : ℕ} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hQ : IsAdmissibleCSITPolicy Pmax Q)
    (b : Fin L → Bool) : (Q b).PosSemidef :=
  (hQ b).1

/-- Per-transmitter power bound on the diagonal entries of an admissible policy. -/
theorem IsAdmissibleCSITPolicy.diag_re_le {L : ℕ} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hQ : IsAdmissibleCSITPolicy Pmax Q)
    (b : Fin L → Bool) (l : Fin L) : (Q b l l).re ≤ Pmax :=
  (hQ b).2 l

/-- Nonnegativity of the diagonal real parts of an admissible policy. -/
theorem IsAdmissibleCSITPolicy.diag_re_nonneg {L : ℕ} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hQ : IsAdmissibleCSITPolicy Pmax Q)
    (b : Fin L → Bool) (l : Fin L) : 0 ≤ (Q b l l).re := by
  classical
  simpa using (hQ.posSemidef b).re_dotProduct_nonneg (Pi.single l (1 : ℂ))

/-- The scaled identity policy `Q(b) = Pmax • I` is admissible whenever `0 ≤ Pmax`. -/
theorem isAdmissibleCSITPolicy_const_smul_one {L : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax) :
    IsAdmissibleCSITPolicy Pmax (fun _ ↦ (Pmax : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) := by
  intro b
  refine ⟨?_, fun l ↦ by simp⟩
  have h1 : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef := Matrix.PosSemidef.one
  simpa [Complex.coe_smul] using h1.smul hP

/-- Instantaneous mutual information rate `log (1 + h(b, t)ᴴ Q(b) h(b, t))`. -/
noncomputable def instCapacityRate {L : ℕ} (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ)
    (b : Fin L → Bool) (t : Fin L → ℝ) : ℝ :=
  Real.log (1 + (star (channelVec b t) ⬝ᵥ (Q b *ᵥ channelVec b t)).re)

/-- Definitional characterization of `instCapacityRate`. -/
theorem instCapacityRate_def {L : ℕ} (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) :
    instCapacityRate Q =
      fun b t ↦ Real.log (1 + (star (channelVec b t) ⬝ᵥ (Q b *ᵥ channelVec b t)).re) := by rfl

/-- Evaluation formula for `instCapacityRate`. -/
@[simp]
theorem instCapacityRate_apply {L : ℕ} (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ)
    (b : Fin L → Bool) (t : Fin L → ℝ) :
    instCapacityRate Q b t =
      Real.log (1 + (star (channelVec b t) ⬝ᵥ (Q b *ᵥ channelVec b t)).re) := by rfl

/-- Formula for `instCapacityRate` under the constant scaled identity policy `Pmax • I`. -/
theorem instCapacityRate_const_smul_one {L : ℕ} (Pmax : ℝ) (b : Fin L → Bool) (t : Fin L → ℝ) :
    instCapacityRate (fun _ ↦ (Pmax : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) b t =
      Real.log (1 + (activeCount b : ℝ) * Pmax) := by
  rw [instCapacityRate_apply]
  congr 2
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Pmax, activeCount_cast_real, Finset.sum_mul]
  have hdot : (star (channelVec b t) ⬝ᵥ channelVec b t).re =
      ∑ l : Fin L, if b l then (1 : ℝ) else 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsq : (star (channelVec b t l) * channelVec b t l).re =
        Complex.normSq (channelVec b t l) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]; simp
    rw [hsq, channelVec_apply, normSq_channelCoeff]
  rw [hdot, ← Finset.sum_mul]

/-- Measurability of `instCapacityRate Q` on `(Fin L → Bool) × (Fin L → ℝ)` for any policy `Q`. -/
theorem measurable_instCapacityRate {L : ℕ}
    (Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ) :
    Measurable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ instCapacityRate Q p.1 p.2) := by
  have hQ : ∀ i j : Fin L, Measurable fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ Q p.1 i j :=
    fun i j ↦ (Measurable.of_discrete (f := fun b : Fin L → Bool ↦ Q b i j)).comp measurable_fst
  have hv : ∀ i : Fin L, Measurable fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ channelVec p.1 p.2 i :=
    fun i ↦ (measurable_pi_apply i).comp measurable_channelVec
  have hquad : Measurable fun p : (Fin L → Bool) × (Fin L → ℝ) ↦
      (star (channelVec p.1 p.2) ⬝ᵥ (Q p.1 *ᵥ channelVec p.1 p.2)).re := by
    have heq : (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦
        (star (channelVec p.1 p.2) ⬝ᵥ (Q p.1 *ᵥ channelVec p.1 p.2)).re) =
        fun p ↦ ∑ i : Fin L, ∑ j : Fin L,
          (star (channelVec p.1 p.2 i) * Q p.1 i j * channelVec p.1 p.2 j).re := by
      funext p
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
        mul_assoc]
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact Complex.continuous_re.measurable.comp
      (((continuous_star.measurable.comp (hv i)).mul (hQ i j)).mul (hv j))
  exact Real.measurable_log.comp (measurable_const.add hquad)

/-- Nonnegativity of `instCapacityRate` whenever every `Q b` is positive semidefinite. -/
theorem instCapacityRate_nonneg {L : ℕ} {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ}
    (hQ : ∀ b, (Q b).PosSemidef) (b : Fin L → Bool) (t : Fin L → ℝ) :
    0 ≤ instCapacityRate Q b t := by
  rw [instCapacityRate_apply]
  have h0 : 0 ≤ (star (channelVec b t) ⬝ᵥ (Q b *ᵥ channelVec b t)).re := by
    simpa using (hQ b).re_dotProduct_nonneg (channelVec b t)
  exact Real.log_nonneg (by linarith)

private lemma posSemidef_two_mul_re_entry_le {L : ℕ} {A : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.PosSemidef) (x : Fin L → ℂ) (i j : Fin L) :
    2 * (star (x i) * A i j * x j).re ≤
      Complex.normSq (x i) * (A i i).re + Complex.normSq (x j) * (A j j).re := by
  have hdiag : ∀ k : Fin L,
      (star (x k) * A k k * x k).re = Complex.normSq (x k) * (A k k).re := by
    intro k
    have hm : star (x k) * A k k * x k = (x k * star (x k)) * A k k := by ring
    rw [hm, Complex.star_def, Complex.mul_conj]; simp
  by_cases hij : i = j
  · subst hij; rw [hdiag i]; linarith
  · classical
    let v : Fin L → ℂ := Pi.single i (x i) - Pi.single j (x j)
    have hv : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by simpa using hA.re_dotProduct_nonneg v
    have hherm : A j i = star (A i j) := by
      simpa using (Matrix.IsHermitian.apply hA.isHermitian j i).symm
    have hji : (star (x j) * A j i * x i).re = (star (x i) * A i j * x j).re := by
      have hconj : star (x j) * A j i * x i = star (star (x i) * A i j * x j) := by
        rw [hherm]; simp [mul_comm, mul_left_comm]
      rw [hconj, Complex.star_def, Complex.conj_re]
    have hdot : ∀ (a b : Fin L) (ca cb : ℂ),
        star (Pi.single a ca : Fin L → ℂ) ⬝ᵥ (A *ᵥ (Pi.single b cb : Fin L → ℂ)) =
          star ca * A a b * cb := by
      intro a b ca cb
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, apply_ite, mul_assoc]
    have hexp : star v ⬝ᵥ (A *ᵥ v) =
        star (x i) * A i i * x i + star (x j) * A j j * x j -
          star (x i) * A i j * x j - star (x j) * A j i * x i := by
      have hvuw : v = Pi.single i (x i) - Pi.single j (x j) := rfl
      rw [hvuw, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hdot i i (x i) (x i), hdot i j (x i) (x j), hdot j i (x j) (x i), hdot j j (x j) (x j)]
      ring
    rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, hdiag i, hdiag j, hji] at hv
    linarith

private lemma posSemidef_re_quad_le {L : ℕ} {Pmax : ℝ} {A : Matrix (Fin L) (Fin L) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ l, (A l l).re ≤ Pmax) (b : Fin L → Bool) (t : Fin L → ℝ) :
    (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re ≤ (activeCount b : ℝ) ^ 2 * Pmax := by
  let S : Finset (Fin L) := Finset.univ.filter fun l ↦ b l = true
  have hScard : (S.card : ℝ) = activeCount b := by rw [activeCount_eq_card_filter]
  have hzero : ∀ l, l ∉ S → channelVec b t l = 0 := by
    intro l hl
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp [channelVec_apply, channelCoeff_apply, Bool.eq_false_iff.mpr hl]
  have hsum_eq : (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re =
      ∑ i ∈ S, ∑ j ∈ S, (star (channelVec b t i) * A i j * channelVec b t j).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
      mul_assoc]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
      Finset.sum_eq_zero fun j _ ↦ by rw [hzero i hi]; simp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by rw [hzero j hj]; simp]
  have h2sum : 2 * (star (channelVec b t) ⬝ᵥ (A *ᵥ channelVec b t)).re ≤
      2 * ((S.card : ℝ) ^ 2 * Pmax) := by
    rw [hsum_eq, Finset.mul_sum]
    calc
      ∑ i ∈ S, 2 * ∑ j ∈ S, (star (channelVec b t i) * A i j * channelVec b t j).re
          = ∑ i ∈ S, ∑ j ∈ S, 2 * (star (channelVec b t i) * A i j * channelVec b t j).re :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S,
            (Complex.normSq (channelVec b t i) * (A i i).re +
              Complex.normSq (channelVec b t j) * (A j j).re) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              posSemidef_two_mul_re_entry_le hA (channelVec b t) i j
      _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, (Pmax + Pmax) := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            have hni : Complex.normSq (channelVec b t i) = 1 := by
              rw [channelVec_apply, normSq_channelCoeff, hi]; simp
            have hnj : Complex.normSq (channelVec b t j) = 1 := by
              rw [channelVec_apply, normSq_channelCoeff, hj]; simp
            rw [hni, hnj, one_mul, one_mul]
            exact add_le_add (hdiag i) (hdiag j)
      _ = 2 * ((S.card : ℝ) ^ 2 * Pmax) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [← hScard]
  linarith

/-- Sharp upper bound on `instCapacityRate` in terms of the squared active transmitter count. -/
theorem instCapacityRate_le_activeCount_sq {L : ℕ} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hQ : IsAdmissibleCSITPolicy Pmax Q)
    (b : Fin L → Bool) (t : Fin L → ℝ) :
    instCapacityRate Q b t ≤ Real.log (1 + (activeCount b : ℝ) ^ 2 * Pmax) := by
  rw [instCapacityRate_apply]
  have hnonneg : 0 ≤ (star (channelVec b t) ⬝ᵥ (Q b *ᵥ channelVec b t)).re := by
    simpa using (hQ.posSemidef b).re_dotProduct_nonneg (channelVec b t)
  have hle := posSemidef_re_quad_le (hQ.posSemidef b) (hQ.diag_re_le b) b t
  exact Real.log_le_log (by linarith) (by linarith)

/-- Uniform upper bound `log (1 + L² Pmax)` on `instCapacityRate` for admissible policies. -/
theorem instCapacityRate_le_bound {L : ℕ} {Pmax : ℝ}
    {Q : (Fin L → Bool) → Matrix (Fin L) (Fin L) ℂ} (hP : 0 ≤ Pmax)
    (hQ : IsAdmissibleCSITPolicy Pmax Q) (b : Fin L → Bool) (t : Fin L → ℝ) :
    instCapacityRate Q b t ≤ Real.log (1 + (L : ℝ) ^ 2 * Pmax) := by
  refine (instCapacityRate_le_activeCount_sq hQ b t).trans ?_
  have hcnt : (activeCount b : ℝ) ≤ L := by exact_mod_cast activeCount_le b
  have hpos1 : 0 < 1 + (activeCount b : ℝ) ^ 2 * Pmax := by positivity
  have hsq : (activeCount b : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by gcongr
  exact Real.log_le_log hpos1 (by nlinarith)

/-! ### Canonical uniform phase distribution and product space witness -/

/-- Canonical uniform phase distribution on `(0, 2π]`. -/
noncomputable def phaseMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)

/-- Definitional characterization of `phaseMeasure`. -/
theorem phaseMeasure_def :
    phaseMeasure = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := by rfl

/-- Evaluation formula for `phaseMeasure`. -/
@[simp]
theorem phaseMeasure_apply (s : Set ℝ) :
    phaseMeasure s = TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) s := by rfl

instance isProbabilityMeasure_phaseMeasure : IsProbabilityMeasure phaseMeasure := by
  rw [phaseMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos

private lemma integral_cexp_mul_int_phaseMeasure {k : ℤ} (hk : k ≠ 0) :
    ∫ θ : ℝ, Complex.exp (Complex.I * (k : ℂ) * θ) ∂phaseMeasure = 0 := by
  have hcf := TauCeti.Probability.charFun_uniformMeasure (a := 0) (b := 2 * Real.pi)
    (t := (k : ℝ)) Real.two_pi_pos (Int.cast_ne_zero.mpr hk)
  have hleft : charFun (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) (k : ℝ) =
      ∫ θ : ℝ, Complex.exp (Complex.I * (k : ℂ) * θ) ∂phaseMeasure := by
    rw [charFun, phaseMeasure_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
    congr 1
    ring
  rw [hleft] at hcf
  push_cast at hcf
  have hexp : Complex.exp (Complex.I * (2 * ↑Real.pi) * ↑k) = 1 := by
    have : Complex.I * (2 * ↑Real.pi) * ↑k = ↑k * (2 * ↑Real.pi * Complex.I) := by ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hcf, hexp]
  simp

/-- First circular moment `∫ exp (I θ) dθ` vanishes under `phaseMeasure`. -/
theorem integral_cexp_phaseMeasure :
    ∫ θ : ℝ, Complex.exp (Complex.I * θ) ∂phaseMeasure = 0 := by
  simpa using integral_cexp_mul_int_phaseMeasure (k := 1) one_ne_zero

/-- Conjugate first circular moment `∫ exp (-I θ) dθ` vanishes under `phaseMeasure`. -/
theorem integral_cexp_neg_phaseMeasure :
    ∫ θ : ℝ, Complex.exp (-Complex.I * θ) ∂phaseMeasure = 0 := by
  simpa using integral_cexp_mul_int_phaseMeasure (k := -1) (by omega)

private lemma integrable_cexp_mul_real_phaseMeasure (c : ℝ) :
    Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * θ)) phaseMeasure := by
  rw [phaseMeasure_def]
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  have hcont : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * θ) := by fun_prop
  exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma cexp_I_mul_re (x : ℝ) : (Complex.exp (Complex.I * x)).re = Real.cos x := by
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma cexp_I_mul_im (x : ℝ) : (Complex.exp (Complex.I * x)).im = Real.sin x := by
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma integral_cos_int_mul_phaseMeasure {k : ℤ} (hk : k ≠ 0) :
    ∫ θ : ℝ, Real.cos ((k : ℝ) * θ) ∂phaseMeasure = 0 := by
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * θ)) phaseMeasure := by
    simpa using integrable_cexp_mul_real_phaseMeasure k
  have hre := Complex.reCLM.integral_comp_comm hint
  have heq : (fun θ : ℝ ↦ Complex.reCLM (Complex.exp (Complex.I * (k : ℂ) * θ))) =
      fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) := by
    funext θ
    have hmul : Complex.I * (k : ℂ) * θ = Complex.I * ↑((k : ℝ) * θ) := by push_cast; ring
    change (Complex.exp _).re = Real.cos ((k : ℝ) * θ)
    rw [hmul, cexp_I_mul_re]
  rw [← heq, hre, integral_cexp_mul_int_phaseMeasure hk, map_zero]

private lemma integral_sin_int_mul_phaseMeasure {k : ℤ} (hk : k ≠ 0) :
    ∫ θ : ℝ, Real.sin ((k : ℝ) * θ) ∂phaseMeasure = 0 := by
  have hint : Integrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * θ)) phaseMeasure := by
    simpa using integrable_cexp_mul_real_phaseMeasure k
  have him := Complex.imCLM.integral_comp_comm hint
  have heq : (fun θ : ℝ ↦ Complex.imCLM (Complex.exp (Complex.I * (k : ℂ) * θ))) =
      fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) := by
    funext θ
    have hmul : Complex.I * (k : ℂ) * θ = Complex.I * ↑((k : ℝ) * θ) := by push_cast; ring
    change (Complex.exp _).im = Real.sin ((k : ℝ) * θ)
    rw [hmul, cexp_I_mul_im]
  rw [← heq, him, integral_cexp_mul_int_phaseMeasure hk, map_zero]

/-- Mean of `cos θ` under `phaseMeasure` is zero. -/
theorem integral_cos_phaseMeasure : ∫ θ : ℝ, Real.cos θ ∂phaseMeasure = 0 := by
  simpa using integral_cos_int_mul_phaseMeasure (k := 1) one_ne_zero

/-- Mean of `sin θ` under `phaseMeasure` is zero. -/
theorem integral_sin_phaseMeasure : ∫ θ : ℝ, Real.sin θ ∂phaseMeasure = 0 := by
  simpa using integral_sin_int_mul_phaseMeasure (k := 1) one_ne_zero

/-- Second moment of `cos θ` under `phaseMeasure` is `1 / 2`. -/
theorem integral_cos_sq_phaseMeasure : ∫ θ : ℝ, (Real.cos θ) ^ 2 ∂phaseMeasure = 1 / 2 := by
  have hfn : (fun θ : ℝ ↦ (Real.cos θ) ^ 2) =
      fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * θ) := by
    funext θ; linarith [Real.cos_two_mul θ]
  have hint2 : Integrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)) phaseMeasure := by
    rw [phaseMeasure_def]
    exact (TauCeti.Probability.integrable_uniformMeasure
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)).const_mul _
  have hcos2 : ∫ θ : ℝ, Real.cos (2 * θ) ∂phaseMeasure = 0 := by
    simpa using integral_cos_int_mul_phaseMeasure (k := 2) (by omega)
  rw [hfn, integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul,
    integral_const_mul, hcos2, mul_zero, add_zero]

/-- Second moment of `sin θ` under `phaseMeasure` is `1 / 2`. -/
theorem integral_sin_sq_phaseMeasure : ∫ θ : ℝ, (Real.sin θ) ^ 2 ∂phaseMeasure = 1 / 2 := by
  have hfn : (fun θ : ℝ ↦ (Real.sin θ) ^ 2) =
      fun θ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * θ) := by
    funext θ; linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  have hint2 : Integrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * θ)) phaseMeasure := by
    rw [phaseMeasure_def]
    exact (TauCeti.Probability.integrable_uniformMeasure
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)).const_mul _
  have hcos2 : ∫ θ : ℝ, Real.cos (2 * θ) ∂phaseMeasure = 0 := by
    simpa using integral_cos_int_mul_phaseMeasure (k := 2) (by omega)
  rw [hfn, integral_sub (integrable_const _) hint2, integral_const, probReal_univ, one_smul,
    integral_const_mul, hcos2, mul_zero, sub_zero]

/-- Cross moment of `cos θ * sin θ` under `phaseMeasure` vanishes. -/
theorem integral_cos_mul_sin_phaseMeasure :
    ∫ θ : ℝ, Real.cos θ * Real.sin θ ∂phaseMeasure = 0 := by
  have hfn : (fun θ : ℝ ↦ Real.cos θ * Real.sin θ) = fun θ ↦ (1 / 2 : ℝ) * Real.sin (2 * θ) := by
    funext θ; rw [Real.sin_two_mul]; ring
  have hsin2 : ∫ θ : ℝ, Real.sin (2 * θ) ∂phaseMeasure = 0 := by
    simpa using integral_sin_int_mul_phaseMeasure (k := 2) (by omega)
  rw [hfn, integral_const_mul, hsin2, mul_zero]

/-- Rotational invariance of the law of `exp (I θ)` under `phaseMeasure` for any deterministic
phase shift `α`. -/
theorem map_phaseShift_cexp_phaseMeasure (α : ℝ) :
    phaseMeasure.map (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ + α))) =
      phaseMeasure.map (fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) := by
  have hm1 : Measurable fun θ : ℝ ↦ Complex.exp (Complex.I * (θ + α)) := by fun_prop
  have hm2 : Measurable fun θ : ℝ ↦ Complex.exp (Complex.I * θ) := by fun_prop
  refine Measure.ext fun S hS ↦ ?_
  suffices h : (phaseMeasure.map fun θ : ℝ ↦ Complex.exp (Complex.I * (θ + α))).real S =
      (phaseMeasure.map fun θ : ℝ ↦ Complex.exp (Complex.I * θ)).real S by
    have h1 := ENNReal.ofReal_toReal (measure_ne_top
      (phaseMeasure.map fun θ : ℝ ↦ Complex.exp (Complex.I * (θ + α))) S)
    have h2 := ENNReal.ofReal_toReal (measure_ne_top
      (phaseMeasure.map fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) S)
    rw [← h1, ← h2]
    exact congrArg ENNReal.ofReal h
  rw [map_measureReal_apply hm1 hS, map_measureReal_apply hm2 hS]
  have hper : Function.Periodic (fun θ : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ))
      (Complex.exp (Complex.I * θ))) (2 * Real.pi) := by
    intro θ
    have hexp : Complex.exp (Complex.I * ↑(θ + 2 * Real.pi)) =
        Complex.exp (Complex.I * ↑θ) := by
      have h2pi : Complex.I * ↑(2 * Real.pi) = 2 * ↑Real.pi * Complex.I := by push_cast; ring
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, h2pi, Complex.exp_two_pi_mul_I, mul_one]
    dsimp only
    rw [hexp]
  have hint1 : phaseMeasure.real ((fun θ : ℝ ↦ Complex.exp (Complex.I * (θ + α))) ⁻¹' S) =
      ∫ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ))
        (Complex.exp (Complex.I * ↑(θ + α))) ∂phaseMeasure := by
    rw [← integral_indicator_one (hm1 hS)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp only [Complex.ofReal_add]
    rfl
  have hint2 : phaseMeasure.real ((fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) ⁻¹' S) =
      ∫ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (Complex.exp (Complex.I * θ)) ∂phaseMeasure := by
    rw [← integral_indicator_one (hm2 hS)]
    rfl
  rw [hint1, hint2, phaseMeasure_def,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le]
  congr 1
  rw [intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Complex.exp (Complex.I * θ))) α,
    zero_add, add_comm (2 * Real.pi) α]
  simpa using hper.intervalIntegral_add_eq α 0

/-- Canonical joint product probability space `((Fin L → Bool) × (Fin L → ℝ))` for `L` independent
`Ber(false, true, p_B)` blockages and `L` independent `Uniform(0, 2π]` phases. -/
noncomputable def modelMeasure (L : ℕ) (p_B : unitInterval) :
    Measure ((Fin L → Bool) × (Fin L → ℝ)) :=
  (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).prod
    (Measure.pi fun _ : Fin L ↦ phaseMeasure)

/-- Definitional characterization of `modelMeasure`. -/
theorem modelMeasure_def (L : ℕ) (p_B : unitInterval) :
    modelMeasure L p_B =
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).prod
        (Measure.pi fun _ : Fin L ↦ phaseMeasure) := by rfl

/-- Evaluation formula for `modelMeasure`. -/
@[simp]
theorem modelMeasure_apply (L : ℕ) (p_B : unitInterval)
    (s : Set ((Fin L → Bool) × (Fin L → ℝ))) :
    modelMeasure L p_B s =
      ((Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).prod
        (Measure.pi fun _ : Fin L ↦ phaseMeasure)) s := by rfl

instance isProbabilityMeasure_modelMeasure (L : ℕ) (p_B : unitInterval) :
    IsProbabilityMeasure (modelMeasure L p_B) := by
  rw [modelMeasure_def]; infer_instance

/-- Marginal law of each blockage coordinate under `modelMeasure` is `Ber(false, true, p_B)`. -/
theorem hasLaw_blockage_modelMeasure (L : ℕ) (p_B : unitInterval) (l : Fin L) :
    HasLaw (fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦ ω.1 l)
      (Ber(false, true, p_B)) (modelMeasure L p_B) := by
  rw [modelMeasure_def]
  exact HasLaw.comp (measurePreserving_eval (μ := fun _ : Fin L ↦ Ber(false, true, p_B)) l).hasLaw
    measurePreserving_fst.hasLaw

/-- Marginal law of each phase coordinate under `modelMeasure` is `phaseMeasure`. -/
theorem hasLaw_phase_modelMeasure (L : ℕ) (p_B : unitInterval) (l : Fin L) :
    HasLaw (fun ω : (Fin L → Bool) × (Fin L → ℝ) ↦ ω.2 l)
      phaseMeasure (modelMeasure L p_B) := by
  rw [modelMeasure_def]
  exact HasLaw.comp (measurePreserving_eval (μ := fun _ : Fin L ↦ phaseMeasure) l).hasLaw
    measurePreserving_snd.hasLaw

/-- Coordinate blockage indicators are mutually independent under `modelMeasure`. -/
theorem iIndepFun_blockage_modelMeasure (L : ℕ) (p_B : unitInterval) :
    iIndepFun (fun l (ω : (Fin L → Bool) × (Fin L → ℝ)) ↦ ω.1 l) (modelMeasure L p_B) := by
  have hfst : HasLaw (Prod.fst : (Fin L → Bool) × (Fin L → ℝ) → Fin L → Bool)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) (modelMeasure L p_B) := by
    rw [modelMeasure_def]; exact measurePreserving_fst.hasLaw
  exact (iIndepFun_iff_hasLaw_pi_pi (hasLaw_blockage_modelMeasure L p_B)).mpr hfst

/-- Coordinate phases are mutually independent under `modelMeasure`. -/
theorem iIndepFun_phase_modelMeasure (L : ℕ) (p_B : unitInterval) :
    iIndepFun (fun l (ω : (Fin L → Bool) × (Fin L → ℝ)) ↦ ω.2 l) (modelMeasure L p_B) := by
  have hsnd : HasLaw (Prod.snd : (Fin L → Bool) × (Fin L → ℝ) → Fin L → ℝ)
      (Measure.pi fun _ : Fin L ↦ phaseMeasure) (modelMeasure L p_B) := by
    rw [modelMeasure_def]; exact measurePreserving_snd.hasLaw
  exact (iIndepFun_iff_hasLaw_pi_pi (hasLaw_phase_modelMeasure L p_B)).mpr hsnd

/-- The blockage vector and phase vector are independent under `modelMeasure`. -/
theorem indepFun_blockage_phase_modelMeasure (L : ℕ) (p_B : unitInterval) :
    IndepFun (Prod.fst : (Fin L → Bool) × (Fin L → ℝ) → Fin L → Bool) Prod.snd
      (modelMeasure L p_B) := by
  have hfst : HasLaw (Prod.fst : (Fin L → Bool) × (Fin L → ℝ) → Fin L → Bool)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) (modelMeasure L p_B) := by
    rw [modelMeasure_def]; exact measurePreserving_fst.hasLaw
  have hsnd : HasLaw (Prod.snd : (Fin L → Bool) × (Fin L → ℝ) → Fin L → ℝ)
      (Measure.pi fun _ : Fin L ↦ phaseMeasure) (modelMeasure L p_B) := by
    rw [modelMeasure_def]; exact measurePreserving_snd.hasLaw
  refine (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ?_
  rw [modelMeasure_def]
  exact (MeasurePreserving.id _).hasLaw

end Papers.arxiv_2308_02324
