module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.InducedFilters
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.Ergodic.StationaryProcess

import TauCeti.Probability.Kernel.Invariance

/-!
# Empirical Channel Estimation, Hidden Markov Recursions, and Stationary Markov-DMC System

Formalizes the Section V.A empirical channel estimator (Eq. (17)), the Section VI.G
Hidden Markov Model (HMM) forward, delayed, and backward smoothing recursions, and the Section VI.F
invertible $3 \times 3$ additive-noise channel and stationary binary Markov-DMC process from
`main.tex`.

## Main declarations
- **Section V.A (Eq. (17))**: `empiricalPairCount`, `empiricalInputCount`, `empiricalChannelMatrix`,
  `sum_empiricalPairCount_eq_empiricalInputCount`, `isChannelMatrix_empiricalChannelMatrix`.
- **Section VI.G recursions**: `IsHMMSeq`, `IsHMMSeq.isDMCSeq`, `hmmForwardPred`, `hmmForwardAlpha`,
  `hmmForwardPred_eq_condProbVec`, `hmmForwardAlpha_eq_condProbVec`, `hmmDelayStep`, `hmmDelayPred`,
  `hmmDelayPred_eq_condProbVec`, `condProbVec_hmm_backward_eq`.
- **Section VI.F Markov-DMC**: `markovStateVal`, `markovObsVal`, `markovExperimentChannel`,
  `isChannelMatrix_markovExperimentChannel`, `det_markovExperimentChannel`,
  `instIsInvertibleChannelMarkovExperiment`, `binaryMarkovTransition`, `binaryMarkovInit`,
  `binaryMarkovDMCLaw`, `markovCleanProc`, `markovNoisyProc`,
  `isProbabilityMeasure_binaryMarkovDMCLaw`, `isStationaryProcess_binaryMarkovDMC`,
  `isHMMSeq_binaryMarkovDMC`, `isDMCProcess_binaryMarkovDMC`, `not_indepFun_binaryMarkovDMC`.

## Source correspondence
`main.tex` Section V.A (Eq. (17), lines 800–808), Section VI.F
(Fig. 2, Eqs. (20)–(22), lines 976–1029), and Section VI.G (lines 1030–1051).

## Formalization Notes
None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2501_10609

/-! ### 1. Section V.A Empirical Channel Matrix Estimation (Eq. (17)) -/
section EmpiricalEstimation
variable {AX AZ : Type*} [DecidableEq AX] [DecidableEq AZ] {m : ℕ}

/-- Empirical joint count $\mathrm{Count}(X = x, Z = z)$ in paired training data. -/
def empiricalPairCount (xTrain : Fin m → AX) (zTrain : Fin m → AZ) (x : AX) (z : AZ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ xTrain i = x ∧ zTrain i = z).card
/-- Definitional unfolding of `empiricalPairCount`. -/
lemma empiricalPairCount_def (xTrain : Fin m → AX) (zTrain : Fin m → AZ) (x : AX) (z : AZ) :
    empiricalPairCount xTrain zTrain x z =
      (Finset.univ.filter fun i : Fin m ↦ xTrain i = x ∧ zTrain i = z).card := by
  unfold empiricalPairCount; rfl
/-- Empirical input count $\mathrm{Count}(X = x)$ in clean training data. -/
def empiricalInputCount (xTrain : Fin m → AX) (x : AX) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ xTrain i = x).card
/-- Definitional unfolding of `empiricalInputCount`. -/
lemma empiricalInputCount_def (xTrain : Fin m → AX) (x : AX) : empiricalInputCount xTrain x =
    (Finset.univ.filter fun i : Fin m ↦ xTrain i = x).card := by unfold empiricalInputCount; rfl
/-- Empirical channel matrix $\hat{\Pi}(x, z) = \mathrm{Count}(x, z) / \mathrm{Count}(x)$. -/
def empiricalChannelMatrix (xTrain : Fin m → AX) (zTrain : Fin m → AZ) : Matrix AX AZ ℝ :=
  fun x z ↦ (empiricalPairCount xTrain zTrain x z : ℝ) / (empiricalInputCount xTrain x : ℝ)
/-- Definitional unfolding of `empiricalChannelMatrix`. -/
lemma empiricalChannelMatrix_def (xTrain : Fin m → AX) (zTrain : Fin m → AZ) :
    empiricalChannelMatrix xTrain zTrain =
      fun x z ↦ (empiricalPairCount xTrain zTrain x z : ℝ) / (empiricalInputCount xTrain x : ℝ) :=
  by unfold empiricalChannelMatrix; rfl
/-- Pointwise entry formula for `empiricalChannelMatrix`. -/
@[simp, grind =] lemma empiricalChannelMatrix_apply (xTrain : Fin m → AX) (zTrain : Fin m → AZ)
    (x : AX) (z : AZ) : empiricalChannelMatrix xTrain zTrain x z =
      (empiricalPairCount xTrain zTrain x z : ℝ) / (empiricalInputCount xTrain x : ℝ) := by
  unfold empiricalChannelMatrix; rfl
/-- Summing `empiricalPairCount` over all output symbols `z : AZ` recovers `empiricalInputCount`. -/
theorem sum_empiricalPairCount_eq_empiricalInputCount [Fintype AZ] (xTrain : Fin m → AX)
    (zTrain : Fin m → AZ) (x : AX) :
    ∑ z : AZ, empiricalPairCount xTrain zTrain x z = empiricalInputCount xTrain x := by
  rw [empiricalInputCount_def,
    Finset.card_eq_sum_card_fiberwise (f := zTrain) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [empiricalPairCount_def, Finset.filter_filter]
/-- When every input `x` occurs positively often, `empiricalChannelMatrix` is a channel matrix. -/
theorem isChannelMatrix_empiricalChannelMatrix [Fintype AZ] (xTrain : Fin m → AX)
    (zTrain : Fin m → AZ) (hpos : ∀ x : AX, 0 < empiricalInputCount xTrain x) :
    IsChannelMatrix (empiricalChannelMatrix xTrain zTrain) where
  entry_nonneg _ _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  row_sum_eq_one x := by
    simp_rw [empiricalChannelMatrix_apply, ← Finset.sum_div, ← Nat.cast_sum,
      sum_empiricalPairCount_eq_empiricalInputCount]
    exact div_self (Nat.cast_ne_zero.mpr (hpos x).ne')
end EmpiricalEstimation

/-! ### 2. Hidden Markov Model Sequences & Section VI.G Forward, Delay, and Backward Recursions -/
/-- Finite-horizon Hidden Markov Model (HMM) sequence $(X^n, Z^n)$ under `μ` with initial state
distribution `π₀`, Markov transition matrix `A`, and emission channel matrix `M`. -/
structure IsHMMSeq {Ω AX AZ : Type*} {n : ℕ} [MeasurableSpace Ω]
    [Fintype AX] [MeasurableSpace AX] [Fintype AZ] [MeasurableSpace AZ]
    (μ : Measure Ω) (π₀ : AX → ℝ) (A : Matrix AX AX ℝ) (M : Matrix AX AZ ℝ)
    (X : Fin n → Ω → AX) (Z : Fin n → Ω → AZ) : Prop where
  /-- Coordinatewise a.e. measurability of the hidden Markov state sequence `X`. -/
  aemeasurable_X : ∀ t, AEMeasurable (X t) μ
  /-- Coordinatewise a.e. measurability of the noisy observation sequence `Z`. -/
  aemeasurable_Z : ∀ t, AEMeasurable (Z t) μ
  /-- Exact HMM joint cylinder law $P(X^n = x, Z^n = z) = P(X^n = x) \prod_t M(x_t, z_t)$. -/
  joint_eq : ∀ (x : Fin n → AX) (z : Fin n → AZ),
    μ.real {ω | (∀ t, X t ω = x t) ∧ (∀ t, Z t ω = z t)} =
      (if hn : 0 < n then
        π₀ (x ⟨0, hn⟩) * ∏ i : Fin (n - 1), A (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩)
       else 1) * ∏ t : Fin n, M (x t) (z t)

private def hmmCleanMass {AX : Type*} {n : ℕ} (π₀ : AX → ℝ) (A : Matrix AX AX ℝ)
    (x : Fin n → AX) : ℝ :=
  if hn : 0 < n then
    π₀ (x ⟨0, hn⟩) * ∏ i : Fin (n - 1), A (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) else 1
private lemma hmmCleanMass_snoc {AX : Type*} {m : ℕ} (π₀ : AX → ℝ) (A : Matrix AX AX ℝ)
    (u : Fin (m + 1) → AX) (xLast : AX) :
    hmmCleanMass π₀ A (Fin.snoc u xLast : Fin (m + 2) → AX) =
      hmmCleanMass π₀ A u * A (u (Fin.last m)) xLast := by
  simp only [hmmCleanMass, Nat.zero_lt_succ, ↓reduceDIte]
  have h0 : (Fin.snoc u xLast : Fin (m + 2) → AX) ⟨0, Nat.zero_lt_succ (m + 1)⟩ =
      u ⟨0, Nat.zero_lt_succ m⟩ :=
    Fin.snoc_castSucc (α := fun _ ↦ AX) xLast u ⟨0, Nat.zero_lt_succ m⟩
  have hA : (∏ i : Fin (m + 1), A ((Fin.snoc u xLast : Fin (m + 2) → AX) ⟨i.1, by omega⟩)
        ((Fin.snoc u xLast : Fin (m + 2) → AX) ⟨i.1 + 1, by omega⟩)) =
      (∏ i : Fin m, A (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) * A (u (Fin.last m)) xLast := by
    rw [Fin.prod_univ_castSucc]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ congrArg₂ (fun a b ↦ A a b)
      (Fin.snoc_castSucc (α := fun _ ↦ AX) xLast u ⟨i.1, by omega⟩)
      (Fin.snoc_castSucc (α := fun _ ↦ AX) xLast u ⟨i.1 + 1, by omega⟩))
      (congrArg₂ (fun a b ↦ A a b) (Fin.snoc_castSucc (α := fun _ ↦ AX) xLast u (Fin.last m))
        (Fin.snoc_last (α := fun _ ↦ AX) xLast u))
  exact (congrArg₂ (· * ·) (congrArg π₀ h0) hA).trans (mul_assoc _ _ _).symm

/-- Forward hidden-state prediction $P(X_t = x \mid Z^{t-1} = z)$ for a finite-alphabet HMM. -/
def hmmForwardPred {AX AZ : Type*} [Fintype AX]
    (π₀ : AX → ℝ) (A : Matrix AX AX ℝ) (M : Matrix AX AZ ℝ) : (t : ℕ) → (Fin t → AZ) → AX → ℝ
  | 0, _, x => π₀ x
  | t + 1, z, x =>
      let pred := hmmForwardPred π₀ A M t (Fin.init z); let zt := z (Fin.last t)
      ∑ xPrev : AX, A xPrev x * ((pred xPrev * M xPrev zt) / ∑ x' : AX, pred x' * M x' zt)
/-- Multi-step Markov prediction iterating `v ↦ Aᵀ.mulVec v`. -/
def hmmDelayStep {AX : Type*} [Fintype AX] (A : Matrix AX AX ℝ) : ℕ → (AX → ℝ) → AX → ℝ
  | 0, v => v
  | k + 1, v => fun x ↦ ∑ xPrev : AX, A xPrev x * hmmDelayStep A k v xPrev

section HMMDefs
variable {AX AZ : Type*} [Fintype AX] (π₀ : AX → ℝ) (A : Matrix AX AX ℝ) (M : Matrix AX AZ ℝ)
/-- Filtered hidden-state posterior $\alpha(X_t = x \mid Z^t = z)$ given observations $Z^t = z$. -/
def hmmForwardAlpha (t : ℕ) (z : Fin (t + 1) → AZ) (x : AX) : ℝ :=
  (hmmForwardPred π₀ A M t (Fin.init z) x * M x (z (Fin.last t))) /
    ∑ x' : AX, hmmForwardPred π₀ A M t (Fin.init z) x' * M x' (z (Fin.last t))
/-- Definitional unfolding of `hmmForwardAlpha`. -/
lemma hmmForwardAlpha_def (t : ℕ) (z : Fin (t + 1) → AZ) (x : AX) :
    hmmForwardAlpha π₀ A M t z x = (hmmForwardPred π₀ A M t (Fin.init z) x * M x (z (Fin.last t))) /
      ∑ x' : AX, hmmForwardPred π₀ A M t (Fin.init z) x' * M x' (z (Fin.last t)) := by
  unfold hmmForwardAlpha; rfl
/-- Base equation `hmmForwardPred π₀ A M 0 z x = π₀ x` at `t = 0`. -/
@[simp] lemma hmmForwardPred_zero (z : Fin 0 → AZ) (x : AX) :
    hmmForwardPred π₀ A M 0 z x = π₀ x := by rw [hmmForwardPred]
/-- Step equation for `hmmForwardPred` via `hmmForwardAlpha`. -/
@[simp] lemma hmmForwardPred_succ (t : ℕ) (z : Fin (t + 1) → AZ) (x : AX) :
    hmmForwardPred π₀ A M (t + 1) z x =
      ∑ xPrev : AX, A xPrev x * hmmForwardAlpha π₀ A M t z xPrev := by
  rw [hmmForwardPred]; unfold hmmForwardAlpha; rfl
/-- Zero-step Markov prediction is the identity. -/
@[simp] lemma hmmDelayStep_zero (v : AX → ℝ) : hmmDelayStep A 0 v = v := by rw [hmmDelayStep]
/-- Successor-step equation for `hmmDelayStep`. -/
@[simp] lemma hmmDelayStep_succ (k : ℕ) (v : AX → ℝ) (x : AX) :
    hmmDelayStep A (k + 1) v x = ∑ xPrev : AX, A xPrev x * hmmDelayStep A k v xPrev := by
  rw [hmmDelayStep]
/-- `hmmDelayStep A k` agrees with iterating `Aᵀ.mulVec` `k` times. -/
theorem hmmDelayStep_eq_iterate (k : ℕ) (v : AX → ℝ) :
    hmmDelayStep A k v = (fun w ↦ Aᵀ.mulVec w)^[k] v := by
  induction k with
  | zero => unfold hmmDelayStep; rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; ext x; simp [Matrix.mulVec, dotProduct]
/-- Recursion for the $d$-step delayed state distribution $P(X_t \mid Z^{t-d} = z)$. -/
def hmmDelayPred (d t : ℕ) (z : Fin ((t + 1) - d) → AZ) : AX → ℝ :=
  if hdt : d ≤ t then hmmDelayStep A d (hmmForwardAlpha π₀ A M (t - d) (z ∘ Fin.cast (by omega)))
  else hmmDelayStep A t π₀
/-- Definitional unfolding of `hmmDelayPred`. -/
lemma hmmDelayPred_def (d t : ℕ) (z : Fin ((t + 1) - d) → AZ) : hmmDelayPred π₀ A M d t z =
    if hdt : d ≤ t then hmmDelayStep A d (hmmForwardAlpha π₀ A M (t - d) (z ∘ Fin.cast (by omega)))
    else hmmDelayStep A t π₀ := by unfold hmmDelayPred; rfl
end HMMDefs

private abbrev zPrefEq {Ω AZ : Type*} {n s : ℕ} (Z : Fin n → Ω → AZ) (hs : s ≤ n)
    (z : Fin s → AZ) (ω : Ω) : Prop := ∀ i : Fin s, Z ⟨i.1, by omega⟩ ω = z i
private lemma prefixZ_ne_zero_of_le {Ω AZ : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Fin n → Ω → AZ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ n)
    {z₁ : Fin s₁ → AZ} {z₂ : Fin s₂ → AZ} (hz12 : ∀ i : Fin s₁, z₁ i = z₂ ⟨i.1, by omega⟩)
    (hz₂ : μ.real {ω | zPrefEq Z hs₂ z₂ ω} ≠ 0) :
    μ.real {ω | zPrefEq Z (hs.trans hs₂) z₁ ω} ≠ 0 := fun h0 ↦ by
  have hsub : {ω | zPrefEq Z hs₂ z₂ ω} ⊆ {ω | zPrefEq Z (hs.trans hs₂) z₁ ω} :=
    fun _ hω i ↦ (hz12 i).symm ▸ hω ⟨i.1, by omega⟩
  exact hz₂ (le_antisymm ((measureReal_mono hsub).trans_eq h0) measureReal_nonneg)
private lemma condProbVec_prefixZ_apply {Ω AX AZ : Type*} [MeasurableSpace Ω] {n s : ℕ}
    {μ : Measure Ω} {Y : Ω → AX} {Z : Fin n → Ω → AZ} (hs : s ≤ n) (z : Fin s → AZ) (x : AX) :
    condProbVec μ Y (fun ω (i : Fin s) ↦ Z ⟨i.1, by omega⟩ ω) z x =
      μ.real {ω | Y ω = x ∧ zPrefEq Z hs z ω} / μ.real {ω | zPrefEq Z hs z ω} := by
  rw [condProbVec_apply]; congr 1 <;> congr 1 <;> ext <;> simp [funext_iff, zPrefEq]
private lemma measureReal_sum_fiber' {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → α} (hY : AEMeasurable Y μ) {P : Ω → Prop} (hP : NullMeasurableSet {ω | P ω} μ)
    {Q : α → Ω → Prop} (hPQ : ∀ a ω, (Y ω = a ∧ P ω) ↔ Q a ω) :
    μ.real {ω | P ω} = ∑ a : α, μ.real {ω | Q a ω} := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α) (fun a ↦ {ω | Y ω = a ∧ P ω}) :=
    fun _ _ _ _ ha ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ ha (h₁.1.symm.trans h₂.1)
  rw [show {ω | P ω} = ⋃ a ∈ (Finset.univ : Finset α), {ω | Y ω = a ∧ P ω} by ext; simp,
    measureReal_biUnion_finset₀ hdisj.aedisjoint fun a _ ↦
      (hY.nullMeasurable (measurableSet_singleton a)).inter hP]
  exact Finset.sum_congr rfl fun a _ ↦ by congr 1; ext ω; exact hPQ a ω

section HMMTheorems
variable {Ω AX AZ : Type*} [MeasurableSpace Ω] [Fintype AX] [MeasurableSpace AX]
  [MeasurableSingletonClass AX] [Fintype AZ] [MeasurableSpace AZ] [MeasurableSingletonClass AZ]

section FiniteHMM
variable {n : ℕ} {μ : Measure Ω} {π₀ : AX → ℝ} {A : Matrix AX AX ℝ} {M : Matrix AX AZ ℝ}
  {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ}

private lemma IsHMMSeq.nm (h : IsHMMSeq μ π₀ A M X Z)
    (R : (Fin n → AX) → (Fin n → AZ) → Prop) :
    NullMeasurableSet {ω | R (fun t ↦ X t ω) (fun t ↦ Z t ω)} μ :=
  ((AEMeasurable.of_eval h.aemeasurable_X).prodMk
    (AEMeasurable.of_eval h.aemeasurable_Z)).nullMeasurable
    (Set.toFinite {q : (Fin n → AX) × (Fin n → AZ) | R q.1 q.2}).measurableSet
private lemma hmm_clean_prefixZ_eq [IsFiniteMeasure μ] [IsChannelMatrix M]
    (h : IsHMMSeq μ π₀ A M X Z) (x : Fin n → AX) :
    ∀ (k s : ℕ) (hsk : s + k = n) (z₀ : Fin s → AZ),
      μ.real {ω | (∀ t, X t ω = x t) ∧ zPrefEq Z (by omega) z₀ ω} =
        hmmCleanMass π₀ A x * ∏ i : Fin s, M (x ⟨i.1, by omega⟩) (z₀ i)
  | 0, s, hsk, z₀ => by subst hsk; simpa [hmmCleanMass, zPrefEq] using h.joint_eq x z₀
  | k + 1, s, hsk, z₀ => by
      rw [measureReal_sum_fiber' (h.aemeasurable_Z ⟨s, by omega⟩)
        (h.nm fun u w ↦ (∀ t, u t = x t) ∧ ∀ i : Fin s, w ⟨i.1, by omega⟩ = z₀ i)
        (Q := fun a ω ↦ (∀ t, X t ω = x t) ∧ zPrefEq Z (by omega) (Fin.snoc z₀ a) ω)
        (fun a ω ↦ ⟨fun ⟨ha, hx, hz⟩ ↦ ⟨hx, fun i ↦ Fin.lastCases (by simpa)
          (fun j ↦ by simpa using hz j) i⟩, fun ⟨hx, hz⟩ ↦
          ⟨by simpa using hz (Fin.last s), hx, fun j ↦ by simpa using hz j.castSucc⟩⟩)]
      simp_rw [hmm_clean_prefixZ_eq h x k (s + 1) (by omega), Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, ← mul_assoc, ← Finset.mul_sum,
        IsChannelMatrix.row_sum_eq_one (M := M), mul_one]; rfl
private lemma hmm_filterX_prefixZ_eq [IsFiniteMeasure μ] [IsChannelMatrix M]
    (h : IsHMMSeq μ π₀ A M X Z) (P : (Fin n → AX) → Prop) [DecidablePred P]
    {s : ℕ} (hs : s ≤ n) (z₀ : Fin s → AZ) :
    μ.real {ω | P (fun t ↦ X t ω) ∧ zPrefEq Z hs z₀ ω} = ∑ x : Fin n → AX,
      if P x then hmmCleanMass π₀ A x * ∏ i : Fin s, M (x ⟨i.1, by omega⟩) (z₀ i) else 0 := by
  rw [measureReal_sum_fiber' (AEMeasurable.of_eval h.aemeasurable_X)
    (h.nm fun u w ↦ P u ∧ ∀ i : Fin s, w ⟨i.1, by omega⟩ = z₀ i)
    (Q := fun x ω ↦ P x ∧ (∀ t, X t ω = x t) ∧ zPrefEq Z hs z₀ ω)
    (fun x ω ↦ ⟨fun ⟨hx, hP, hz⟩ ↦ ⟨hx ▸ hP, congrFun hx, hz⟩,
      fun ⟨hP, hx, hz⟩ ↦ ⟨funext hx, (funext hx).symm ▸ hP, hz⟩⟩)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hP
  · rw [show {ω | P x ∧ (∀ t, X t ω = x t) ∧ zPrefEq Z hs z₀ ω} =
      {ω | (∀ t, X t ω = x t) ∧ zPrefEq Z hs z₀ ω} by ext; simp [hP]]
    exact hmm_clean_prefixZ_eq h x (n - s) s (by omega) z₀
  · rw [show {ω | P x ∧ (∀ t, X t ω = x t) ∧ zPrefEq Z hs z₀ ω} = ∅ by ext; simp [hP]]
    exact measureReal_empty

/-- Every finite-horizon HMM sequence with channel emission matrix `M` is an `IsDMCSeq`. -/
theorem IsHMMSeq.isDMCSeq [IsFiniteMeasure μ] [IsChannelMatrix M] (h : IsHMMSeq μ π₀ A M X Z) :
    IsDMCSeq μ M X Z where
  aemeasurable_X := h.aemeasurable_X
  aemeasurable_Z := h.aemeasurable_Z
  joint_prob x z := by
    have hc := hmm_clean_prefixZ_eq h x n 0 (by omega) Fin.elim0
    simp only [zPrefEq, IsEmpty.forall_iff, and_true, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one] at hc
    rw [hc, hmmCleanMass, h.joint_eq x z]
end FiniteHMM

section ProbHMM
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {π₀ : AX → ℝ}
  {A : Matrix AX AX ℝ} [IsChannelMatrix A] {M : Matrix AX AZ ℝ} [IsChannelMatrix M]

private lemma isHMMSeq_dropLast {k : ℕ} {X : Fin (k + 1) → Ω → AX} {Z : Fin (k + 1) → Ω → AZ}
    (h : IsHMMSeq μ π₀ A M X Z) :
    IsHMMSeq μ π₀ A M (fun i : Fin k ↦ X i.castSucc) (fun i : Fin k ↦ Z i.castSucc) where
  aemeasurable_X i := h.aemeasurable_X i.castSucc
  aemeasurable_Z i := h.aemeasurable_Z i.castSucc
  joint_eq x z := by
    rcases k with _ | m
    · simp [IsEmpty.forall_iff, probReal_univ]
    · rw [measureReal_sum_fiber' (h.aemeasurable_X (Fin.last (m + 1)))
        (h.nm fun u w ↦ (∀ i : Fin (m + 1), u i.castSucc = x i) ∧
          ∀ i : Fin (m + 1), w i.castSucc = z i)
        (Q := fun xLast ω ↦ (∀ t, X t ω = (Fin.snoc x xLast : Fin (m + 2) → AX) t) ∧
          zPrefEq Z (by omega) z ω)
        (fun xLast ω ↦ ⟨fun ⟨hl, hx, hz⟩ ↦ ⟨fun t ↦ Fin.lastCases (by simpa)
          (fun j ↦ by simpa using hx j) t, hz⟩, fun ⟨hx, hz⟩ ↦
          ⟨by simpa using hx (Fin.last (m + 1)), fun j ↦ by simpa using hx j.castSucc, hz⟩⟩)]
      have hterm (xLast : AX) : hmmCleanMass π₀ A (Fin.snoc x xLast : Fin (m + 2) → AX) *
            (∏ i : Fin (m + 1), M ((Fin.snoc x xLast : Fin (m + 2) → AX) ⟨i.1, by omega⟩) (z i)) =
          hmmCleanMass π₀ A x * (∏ i : Fin (m + 1), M (x i) (z i)) * A (x (Fin.last m)) xLast := by
        rw [hmmCleanMass_snoc, show (∏ i : Fin (m + 1),
            M ((Fin.snoc x xLast : Fin (m + 2) → AX) ⟨i.1, by omega⟩) (z i)) =
          ∏ i : Fin (m + 1), M (x i) (z i) from Finset.prod_congr rfl fun i _ ↦
            congrArg₂ (fun a b ↦ M a b)
              (Fin.snoc_castSucc (α := fun _ ↦ AX) xLast x i) rfl]; ring
      simp_rw [hmm_clean_prefixZ_eq h _ 1 (m + 1) (by omega) z, hterm, ← Finset.mul_sum,
        IsChannelMatrix.row_sum_eq_one (M := A), mul_one]; simp [hmmCleanMass]
private lemma isHMMSeq_take {n : ℕ} {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ}
    (h : IsHMMSeq μ π₀ A M X Z) : ∀ (d m : ℕ) (hmd : m + d = n),
      IsHMMSeq μ π₀ A M (fun i : Fin m ↦ X ⟨i.1, by omega⟩) (fun i : Fin m ↦ Z ⟨i.1, by omega⟩)
  | 0, _, hmd => by subst hmd; exact h
  | d + 1, m, hmd => isHMMSeq_dropLast (isHMMSeq_take h d (m + 1) (by omega))

section FixedHMM
variable {n : ℕ} {X : Fin n → Ω → AX} {Z : Fin n → Ω → AZ}

private lemma hmm_obs_eq (h : IsHMMSeq μ π₀ A M X Z) {k : ℕ} (hk : k < n)
    {Q : (Fin (k + 1) → AX) → Prop} {x : AX} (hQx : ∀ u, Q u → u ⟨k, by omega⟩ = x)
    (z : Fin (k + 1) → AZ) :
    μ.real {ω | Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧ zPrefEq Z (by omega) z ω} =
      μ.real {ω | Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧
        zPrefEq Z (by omega) (fun i : Fin k ↦ z ⟨i.1, by omega⟩) ω} * M x (z ⟨k, by omega⟩) := by
  classical
  have htake := isHMMSeq_take h (n - (k + 1)) (k + 1) (by omega)
  rw [hmm_filterX_prefixZ_eq htake Q (le_refl _) z,
    hmm_filterX_prefixZ_eq htake Q (Nat.le_succ k) (fun i : Fin k ↦ z ⟨i.1, by omega⟩),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · rw [Fin.prod_univ_castSucc, show u ⟨(Fin.last k).1, by omega⟩ = x from hQx u hu, mul_assoc]; rfl
  · simp
private lemma hmm_step_eq (h : IsHMMSeq μ π₀ A M X Z) {k : ℕ} (hk : k + 1 < n) {s : ℕ}
    (hs : s ≤ k + 1) {Q : (Fin (k + 1) → AX) → Prop} {xPrev : AX}
    (hQ : ∀ u, Q u → u ⟨k, by omega⟩ = xPrev) (z₀ : Fin s → AZ) (x : AX) :
    μ.real {ω | (Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧ X ⟨k + 1, hk⟩ ω = x) ∧
        zPrefEq Z (by omega) z₀ ω} =
      μ.real {ω | Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧ zPrefEq Z (by omega) z₀ ω} * A xPrev x := by
  classical
  have h2 : μ.real {ω | (Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧ X ⟨k + 1, hk⟩ ω = x) ∧
        zPrefEq Z (by omega) z₀ ω} = _ :=
    hmm_filterX_prefixZ_eq (isHMMSeq_take h (n - (k + 2)) (k + 2) (by omega))
      (fun p : Fin (k + 2) → AX ↦ Q (Fin.init p) ∧ p (Fin.last (k + 1)) = x) (by omega) z₀
  rw [h2, ← (Fin.snocEquiv fun _ : Fin (k + 2) ↦ AX).sum_comp, Fintype.sum_prod_type_right,
    hmm_filterX_prefixZ_eq (isHMMSeq_take h (n - (k + 1)) (k + 1) (by omega)) Q hs z₀,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last, ite_and, ite_mul, zero_mul]
  split_ifs with hu
  · rw [Fintype.sum_ite_eq' x, hmmCleanMass_snoc, show u (Fin.last k) = xPrev from hQ u hu,
      show (∏ i : Fin s, M ((Fin.snoc u x : Fin (k + 2) → AX) ⟨i.1, by omega⟩) (z₀ i)) =
        ∏ i : Fin s, M (u ⟨i.1, by omega⟩) (z₀ i) from Finset.prod_congr rfl fun i _ ↦
          congrArg₂ (fun a b ↦ M a b)
            (Fin.snoc_castSucc (α := fun _ ↦ AX) x u ⟨i.1, by omega⟩) rfl]; ring
  · exact Finset.sum_const_zero
private lemma hmm_condProbVec_step_eq (h : IsHMMSeq μ π₀ A M X Z) {k : ℕ} (hk : k + 1 < n)
    {s : ℕ} (hs : s ≤ k + 1) (z₀ : Fin s → AZ) (x : AX) :
    condProbVec μ (X ⟨k + 1, hk⟩) (fun ω (i : Fin s) ↦ Z ⟨i.1, by omega⟩ ω) z₀ x = ∑ xPrev : AX,
      A xPrev x * condProbVec μ (X ⟨k, by omega⟩) (fun ω (i : Fin s) ↦ Z ⟨i.1, by omega⟩ ω) z₀
        xPrev := by
  rw [condProbVec_prefixZ_apply (by omega), measureReal_sum_fiber' (h.aemeasurable_X ⟨k, by omega⟩)
    (h.nm fun u w ↦ u ⟨k + 1, hk⟩ = x ∧ ∀ i : Fin s, w ⟨i.1, by omega⟩ = z₀ i)
    (Q := fun xPrev ω ↦ (X ⟨k, by omega⟩ ω = xPrev ∧ X ⟨k + 1, hk⟩ ω = x) ∧
      zPrefEq Z (by omega) z₀ ω) (fun _ _ ↦ by simp [zPrefEq, and_assoc]), Finset.sum_div]
  refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
  have hstep := hmm_step_eq h hk hs (Q := fun u ↦ u ⟨k, by omega⟩ = xPrev) (fun _ hu ↦ hu) z₀ x
  dsimp only at hstep; rw [condProbVec_prefixZ_apply (by omega), hstep]; ring
private lemma hmm_condProbVec_zero_eq (h : IsHMMSeq μ π₀ A M X Z) (hn : 0 < n) {s : ℕ} (hs : s = 0)
    (z : Fin s → AZ) (x : AX) :
    condProbVec μ (X ⟨0, hn⟩) (fun ω (i : Fin s) ↦ Z ⟨i.1, by omega⟩ ω) z x = π₀ x := by
  subst hs
  have h1 := hmm_clean_prefixZ_eq (isHMMSeq_take h (n - 1) 1 (by omega)) (fun _ : Fin 1 ↦ x)
    1 0 (by omega) Fin.elim0
  simp only [hmmCleanMass, zPrefEq, Nat.zero_lt_one, ↓reduceDIte, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, IsEmpty.forall_iff, and_true] at h1
  rw [Finset.prod_eq_one fun i _ ↦ Fin.elim0 i, mul_one] at h1
  rw [condProbVec_prefixZ_apply (Nat.zero_le n),
    show {ω | zPrefEq Z (Nat.zero_le n) z ω} = Set.univ by ext; simp [zPrefEq], probReal_univ,
    div_one, show {ω | X ⟨0, hn⟩ ω = x ∧ zPrefEq Z (Nat.zero_le n) z ω} =
      {ω | ∀ t : Fin 1, X ⟨t.1, by omega⟩ ω = x} by ext; simp [zPrefEq, Fin.forall_fin_one], h1]
private lemma hmmForwardAlpha_step_of_pred (h : IsHMMSeq μ π₀ A M X Z) {t : ℕ} (ht : t < n)
    (z : Fin (t + 1) → AZ) (hz : μ.real {ω | zPrefEq Z (by omega) z ω} ≠ 0)
    (hpred : ∀ x' : AX, hmmForwardPred π₀ A M t (Fin.init z) x' =
      condProbVec μ (X ⟨t, ht⟩) (fun ω (i : Fin t) ↦ Z ⟨i.1, by omega⟩ ω) (Fin.init z) x')
    (x : AX) : hmmForwardAlpha π₀ A M t z x =
      condProbVec μ (X ⟨t, ht⟩) (fun ω (i : Fin (t + 1)) ↦ Z ⟨i.1, by omega⟩ ω) z x := by
  have hz_prev := prefixZ_ne_zero_of_le (Nat.le_succ t) (by omega) (z₁ := Fin.init z)
    (fun _ ↦ rfl) hz
  have hobs (x' : AX) : μ.real {ω | X ⟨t, ht⟩ ω = x' ∧ zPrefEq Z (by omega) z ω} =
      μ.real {ω | X ⟨t, ht⟩ ω = x' ∧ zPrefEq Z (by omega) (Fin.init z) ω} * M x' (z (Fin.last t)) :=
    hmm_obs_eq h ht (Q := fun u ↦ u ⟨t, by omega⟩ = x') (fun _ hu ↦ hu) z
  have hden := (measureReal_sum_fiber' (h.aemeasurable_X ⟨t, ht⟩)
    (h.nm fun _ w ↦ ∀ i : Fin (t + 1), w ⟨i.1, by omega⟩ = z i)
    (Q := fun x' ω ↦ X ⟨t, ht⟩ ω = x' ∧ zPrefEq Z (by omega) z ω) (fun _ _ ↦ Iff.rfl)).symm
  rw [hmmForwardAlpha_def, condProbVec_prefixZ_apply (by omega)]
  simp_rw [hpred, condProbVec_prefixZ_apply (by omega : t ≤ n), div_mul_eq_mul_div, ← hobs]
  rw [← Finset.sum_div]; dsimp only [zPrefEq] at hden ⊢
  rw [hden, div_div_div_cancel_right₀ hz_prev]
/-- Under `IsHMMSeq`, `hmmForwardPred π₀ A M t.1 z` equals $P(X_t \mid Z^{t-1} = z)$. -/
theorem hmmForwardPred_eq_condProbVec (h : IsHMMSeq μ π₀ A M X Z) (t : Fin n) (z : Fin t.1 → AZ)
    (hz : μ.real {ω | ∀ i : Fin t.1, Z ⟨i.1, by omega⟩ ω = z i} ≠ 0) (x : AX) :
    hmmForwardPred π₀ A M t.1 z x =
      condProbVec μ (X t) (fun ω (i : Fin t.1) ↦ Z ⟨i.1, by omega⟩ ω) z x := by
  rcases t with ⟨t, ht⟩; revert ht z hz x; induction t with
  | zero => intro x ht z _; exact (hmm_condProbVec_zero_eq h ht rfl z x).symm
  | succ k ih =>
      intro x ht z hz
      have hz_init := prefixZ_ne_zero_of_le (Nat.le_succ k) (by omega) (z₁ := Fin.init z)
        (fun _ ↦ rfl) hz
      rw [hmmForwardPred_succ, hmm_condProbVec_step_eq h ht (le_refl _) z x]
      exact Finset.sum_congr rfl fun xPrev _ ↦ by
        rw [hmmForwardAlpha_step_of_pred h (by omega) z hz
          (fun x' ↦ ih x' (by omega) (Fin.init z) hz_init) xPrev]
/-- Under `IsHMMSeq`, `hmmForwardAlpha π₀ A M t.1 z` equals $\alpha(X_t \mid Z^t = z)$. -/
theorem hmmForwardAlpha_eq_condProbVec (h : IsHMMSeq μ π₀ A M X Z) (t : Fin n)
    (z : Fin (t.1 + 1) → AZ)
    (hz : μ.real {ω | ∀ i : Fin (t.1 + 1), Z ⟨i.1, by omega⟩ ω = z i} ≠ 0) (x : AX) :
    hmmForwardAlpha π₀ A M t.1 z x =
      condProbVec μ (X t) (fun ω (i : Fin (t.1 + 1)) ↦ Z ⟨i.1, by omega⟩ ω) z x :=
  hmmForwardAlpha_step_of_pred h t.2 z hz (hmmForwardPred_eq_condProbVec h t (Fin.init z)
    (prefixZ_ne_zero_of_le (Nat.le_succ t.1) (by omega) (fun _ ↦ rfl) hz)) x
private lemma hmmDelayStep_condProbVec_eq (h : IsHMMSeq μ π₀ A M X Z) {t₀ k s : ℕ}
    (htk : t₀ + k < n) (hs : s ≤ t₀ + 1) (z₀ : Fin s → AZ) {v : AX → ℝ}
    (hv : ∀ x' : AX, v x' =
      condProbVec μ (X ⟨t₀, by omega⟩) (fun ω (i : Fin s) ↦ Z ⟨i.1, by omega⟩ ω) z₀ x') (x : AX) :
    hmmDelayStep A k v x =
      condProbVec μ (X ⟨t₀ + k, htk⟩) (fun ω (i : Fin s) ↦ Z ⟨i.1, by omega⟩ ω) z₀ x := by
  induction k generalizing x with
  | zero => simpa using hv x
  | succ m ih =>
      rw [hmmDelayStep_succ, show (⟨t₀ + (m + 1), htk⟩ : Fin n) = ⟨(t₀ + m) + 1, by omega⟩
        from rfl, hmm_condProbVec_step_eq h (by omega) (by omega) z₀ x]
      exact Finset.sum_congr rfl fun xPrev _ ↦ by rw [ih (by omega) hv xPrev]
/-- Under `IsHMMSeq`, `hmmDelayPred π₀ A M d t.1 z` equals $P(X_t \mid Z^{t-d} = z)$. -/
theorem hmmDelayPred_eq_condProbVec (h : IsHMMSeq μ π₀ A M X Z) (d : ℕ) (t : Fin n)
    (z : Fin ((t.1 + 1) - d) → AZ)
    (hz : μ.real {ω | ∀ i : Fin ((t.1 + 1) - d), Z ⟨i.1, by omega⟩ ω = z i} ≠ 0) (x : AX) :
    hmmDelayPred π₀ A M d t.1 z x =
      condProbVec μ (X t) (fun ω (i : Fin ((t.1 + 1) - d)) ↦ Z ⟨i.1, by omega⟩ ω) z x := by
  rw [hmmDelayPred_def]; split_ifs with hdt
  · let z' : Fin ((t.1 - d) + 1) → AZ := z ∘ Fin.cast (by omega)
    have hz' : μ.real {ω | ∀ i : Fin ((t.1 - d) + 1), Z ⟨i.1, by omega⟩ ω = z' i} ≠ 0 := by
      convert hz using 2; ext; exact ⟨fun hω i ↦ hω ⟨i.1, by omega⟩, fun hω i ↦ hω ⟨i.1, by omega⟩⟩
    have hstep := hmmDelayStep_condProbVec_eq h (t₀ := t.1 - d) (k := d) (s := (t.1 + 1) - d)
      (by omega) (by omega) z (v := hmmForwardAlpha π₀ A M (t.1 - d) z') (fun x' ↦ by
        rw [hmmForwardAlpha_eq_condProbVec h ⟨t.1 - d, by omega⟩ z' hz' x',
          condProbVec_prefixZ_apply (by omega), condProbVec_prefixZ_apply (by omega)]
        congr 1 <;> congr 1 <;> ext <;>
          simp only [Set.mem_ofPred_eq, zPrefEq, z', Function.comp_apply]
        · exact and_congr_right' ⟨fun hω i ↦ hω ⟨i.1, by omega⟩, fun hω i ↦ hω ⟨i.1, by omega⟩⟩
        · exact ⟨fun hω i ↦ hω ⟨i.1, by omega⟩, fun hω i ↦ hω ⟨i.1, by omega⟩⟩) x
    rwa [show (⟨t.1 - d + d, by omega⟩ : Fin n) = t by ext; simp; omega] at hstep
  · have hstep := hmmDelayStep_condProbVec_eq h (t₀ := 0) (k := t.1) (s := (t.1 + 1) - d)
      (by omega) (by omega) z (v := π₀)
      (fun x' ↦ (hmm_condProbVec_zero_eq h (by omega) (by omega) z x').symm) x
    rwa [show (⟨0 + t.1, by omega⟩ : Fin n) = t by ext; simp] at hstep
private lemma hmm_future_eq (h : IsHMMSeq μ π₀ A M X Z) (z : Fin n → AZ) :
    ∀ (d k : ℕ) (hkd : k + 1 + d = n), ∃ β : AX → ℝ,
      ∀ (Q : (Fin (k + 1) → AX) → Prop) (y : AX), (∀ u, Q u → u ⟨k, by omega⟩ = y) →
        μ.real {ω | Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧ zPrefEq Z (le_refl n) z ω} =
          μ.real {ω | Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧
            zPrefEq Z (by omega) (fun i : Fin k ↦ z ⟨i.1, by omega⟩) ω} * β y
  | 0, k, hkd => ⟨fun y ↦ M y (z ⟨k, by omega⟩), fun Q y hQy ↦ by
      have ho := hmm_obs_eq h (k := k) (by omega) hQy (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩)
      dsimp only at ho; rw [← ho]; congr 1; ext; simp only [Set.mem_ofPred_eq, zPrefEq]
      exact and_congr_right' ⟨fun hz i ↦ hz ⟨i.1, by omega⟩, fun hz i ↦ hz ⟨i.1, by omega⟩⟩⟩
  | d + 1, k, hkd => by
      obtain ⟨β', hβ'⟩ := hmm_future_eq h z d (k + 1) (by omega)
      refine ⟨fun y ↦ M y (z ⟨k, by omega⟩) * ∑ yNext : AX, A y yNext * β' yNext, fun Q y hQy ↦ ?_⟩
      dsimp only; rw [measureReal_sum_fiber' (h.aemeasurable_X ⟨k + 1, by omega⟩)
          (h.nm fun u w ↦ Q (fun i ↦ u ⟨i.1, by omega⟩) ∧ ∀ i : Fin n, w ⟨i.1, by omega⟩ = z i)
          (Q := fun yNext ω ↦ (Q (fun i ↦ X ⟨i.1, by omega⟩ ω) ∧ X ⟨k + 1, by omega⟩ ω = yNext) ∧
            zPrefEq Z (le_refl n) z ω) (fun _ _ ↦ by dsimp only [zPrefEq]; tauto),
        ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun yNext _ ↦ ?_
      have hb := hβ' (fun p ↦ Q (fun i ↦ p ⟨i.1, by omega⟩) ∧ p ⟨k + 1, by omega⟩ = yNext) yNext
        fun _ hp ↦ hp.2
      have hs := hmm_step_eq h (k := k) (by omega) (le_refl (k + 1)) hQy
        (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩) yNext
      have ho := hmm_obs_eq h (k := k) (by omega) hQy (fun i : Fin (k + 1) ↦ z ⟨i.1, by omega⟩)
      dsimp only at hb hs ho; rw [hb, hs, ho]; ring
/-- Backward smoothing recursion for the finite-alphabet HMM posterior $P(X_t \mid Z^n = z)$
in terms of filtered `hmmForwardAlpha`, `hmmForwardPred`, and the next-step posterior. -/
theorem condProbVec_hmm_backward_eq (h : IsHMMSeq μ π₀ A M X Z) {t : ℕ} (ht : t + 1 < n)
    (z : Fin n → AZ) (hz : μ.real {ω | ∀ i : Fin n, Z i ω = z i} ≠ 0) (x : AX) :
    condProbVec μ (X ⟨t, by omega⟩) (fun ω i ↦ Z i ω) z x =
      hmmForwardAlpha π₀ A M t (fun i : Fin (t + 1) ↦ z ⟨i.1, by omega⟩) x *
        ∑ xNext : AX, A x xNext * condProbVec μ (X ⟨t + 1, by omega⟩) (fun ω i ↦ Z i ω) z xNext /
          hmmForwardPred π₀ A M (t + 1) (fun i : Fin (t + 1) ↦ z ⟨i.1, by omega⟩) xNext := by
  obtain ⟨β, hβ⟩ := hmm_future_eq h z (n - (t + 2)) (t + 1) (by omega)
  let zPref : Fin (t + 1) → AZ := fun i ↦ z ⟨i.1, by omega⟩
  have hDp := prefixZ_ne_zero_of_le (by omega) (le_refl n) (z₁ := zPref) (fun _ ↦ rfl) hz
  let αu (x' : AX) := μ.real {ω | X ⟨t, by omega⟩ ω = x' ∧ zPrefEq Z (by omega) zPref ω}
  let pu (xNext : AX) := μ.real {ω | X ⟨t + 1, ht⟩ ω = xNext ∧ zPrefEq Z (by omega) zPref ω}
  have hstep1 (x' xNext : AX) : μ.real {ω | (X ⟨t, by omega⟩ ω = x' ∧ X ⟨t + 1, ht⟩ ω = xNext) ∧
        zPrefEq Z (by omega) zPref ω} = αu x' * A x' xNext :=
    hmm_step_eq h ht (le_refl _) (Q := fun u ↦ u ⟨t, by omega⟩ = x') (fun _ hu ↦ hu) zPref xNext
  have hpu_sum (xNext : AX) : pu xNext = ∑ x' : AX, αu x' * A x' xNext := by
    dsimp only [pu]; rw [measureReal_sum_fiber' (h.aemeasurable_X ⟨t, by omega⟩)
      (h.nm fun u w ↦ u ⟨t + 1, ht⟩ = xNext ∧ ∀ i : Fin (t + 1), w ⟨i.1, by omega⟩ = zPref i)
      (Q := fun x' ω ↦ (X ⟨t, by omega⟩ ω = x' ∧ X ⟨t + 1, ht⟩ ω = xNext) ∧
        zPrefEq Z (by omega) zPref ω) (fun _ _ ↦ by dsimp only [zPrefEq]; tauto)]
    exact Finset.sum_congr rfl fun x' _ ↦ hstep1 x' xNext
  have hcur : μ.real {ω | X ⟨t, by omega⟩ ω = x ∧ zPrefEq Z (le_refl n) z ω} =
      ∑ xNext : AX, αu x * A x xNext * β xNext := by
    rw [measureReal_sum_fiber' (h.aemeasurable_X ⟨t + 1, ht⟩)
      (h.nm fun u w ↦ u ⟨t, by omega⟩ = x ∧ ∀ i : Fin n, w ⟨i.1, by omega⟩ = z i)
      (Q := fun xNext ω ↦ (X ⟨t, by omega⟩ ω = x ∧ X ⟨t + 1, ht⟩ ω = xNext) ∧
        zPrefEq Z (le_refl n) z ω) (fun _ _ ↦ by dsimp only [zPrefEq]; tauto)]
    refine Finset.sum_congr rfl fun xNext _ ↦ ?_
    have hp := hβ (fun u ↦ u ⟨t, by omega⟩ = x ∧ u ⟨t + 1, by omega⟩ = xNext) xNext fun _ hu ↦ hu.2
    dsimp only at hp; rw [hp, hstep1 x xNext]
  rw [condProbVec_prefixZ_apply (le_refl n) z x, hcur,
    hmmForwardAlpha_eq_condProbVec h ⟨t, by omega⟩ zPref hDp x,
    condProbVec_prefixZ_apply (by omega) zPref x, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xNext _ ↦ ?_
  have hnext : μ.real {ω | X ⟨t + 1, ht⟩ ω = xNext ∧ zPrefEq Z (le_refl n) z ω} =
      pu xNext * β xNext := hβ (fun u ↦ u ⟨t + 1, by omega⟩ = xNext) xNext fun _ hu ↦ hu
  rw [condProbVec_prefixZ_apply (le_refl n) z xNext, hnext,
    hmmForwardPred_eq_condProbVec h ⟨t + 1, ht⟩ zPref hDp xNext,
    condProbVec_prefixZ_apply (by omega) zPref xNext]
  change (αu x * A x xNext * β xNext) / μ.real {ω | zPrefEq Z (le_refl n) z ω} =
    (αu x / μ.real {ω | zPrefEq Z (by omega) zPref ω}) *
      (A x xNext * ((pu xNext * β xNext) / μ.real {ω | zPrefEq Z (le_refl n) z ω}) /
        (pu xNext / μ.real {ω | zPrefEq Z (by omega) zPref ω}))
  rcases eq_or_ne (pu xNext) 0 with hpu0 | hpu0
  · have hx0 : αu x * A x xNext = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        mul_nonneg measureReal_nonneg (IsChannelMatrix.entry_nonneg x' xNext)).mp
        ((hpu_sum xNext).symm.trans hpu0) x (Finset.mem_univ x)
    simp [hpu0, hx0]
  · have hz' : μ.real {ω | zPrefEq Z (le_refl n) z ω} ≠ 0 := hz
    field_simp [hDp, hpu0, hz']
end FixedHMM
end ProbHMM
end HMMTheorems

/-! ### 3. Section VI.F Concrete 3×3 Channel & Stationary Binary Markov-DMC Process -/
/-- Numerical state alphabet values $\{-1, 0, 1\}$ for `Fin 3`. -/
def markovStateVal : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
/-- Definitional unfolding of `markovStateVal`. -/
lemma markovStateVal_def : markovStateVal = ![(-1 : ℝ), 0, 1] := by unfold markovStateVal; rfl
/-- Numerical noisy output values $\{-2, 0, 2\}$ for `Fin 3`. -/
def markovObsVal : Fin 3 → ℝ := ![(-2 : ℝ), 0, 2]
/-- Definitional unfolding of `markovObsVal`. -/
lemma markovObsVal_def : markovObsVal = ![(-2 : ℝ), 0, 2] := by unfold markovObsVal; rfl
/-- Concrete $3 \times 3$ additive $\pm 1$ noise channel matrix $\Pi$. -/
def markovExperimentChannel : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 1 / 2, 0], ![1 / 3, 1 / 3, 1 / 3], ![0, 1 / 2, 1 / 2]]
/-- Definitional unfolding of `markovExperimentChannel`. -/
lemma markovExperimentChannel_def :
    markovExperimentChannel =
      Matrix.of ![![1 / 2, 1 / 2, 0], ![1 / 3, 1 / 3, 1 / 3], ![0, 1 / 2, 1 / 2]] := by
  unfold markovExperimentChannel; rfl
/-- `markovExperimentChannel` has nonnegative entries and unit row sums (`IsChannelMatrix`). -/
theorem isChannelMatrix_markovExperimentChannel : IsChannelMatrix markovExperimentChannel where
  entry_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [markovExperimentChannel]
  row_sum_eq_one i := by fin_cases i <;> norm_num [Fin.sum_univ_three, markovExperimentChannel]
/-- Determinant $\det \Pi = -1 / 12$ of `markovExperimentChannel`. -/
theorem det_markovExperimentChannel : markovExperimentChannel.det = -(1 / 12 : ℝ) := by
  rw [Matrix.det_fin_three]; norm_num [markovExperimentChannel]
/-- `markovExperimentChannel` is an invertible discrete memoryless channel. -/
instance instIsInvertibleChannelMarkovExperiment : IsInvertibleChannel markovExperimentChannel := by
  let _ : IsChannelMatrix markovExperimentChannel := isChannelMatrix_markovExperimentChannel
  exact IsInvertibleChannel.of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [det_markovExperimentChannel]; norm_num)
/-- Symmetric binary Markov transition matrix on `Fin 3` with zero-probability middle state. -/
def binaryMarkovTransition (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 - p, 0, p], ![0, 1, 0], ![p, 0, 1 - p]]
/-- Definitional unfolding of `binaryMarkovTransition`. -/
lemma binaryMarkovTransition_def (p : ℝ) :
    binaryMarkovTransition p = Matrix.of ![![1 - p, 0, p], ![0, 1, 0], ![p, 0, 1 - p]] := by
  unfold binaryMarkovTransition; rfl
/-- Uniform stationary distribution $(1/2, 0, 1/2)$ on active states $\{-1, 1\}$. -/
def binaryMarkovInit : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
/-- Definitional unfolding of `binaryMarkovInit`. -/
lemma binaryMarkovInit_def : binaryMarkovInit = ![1 / 2, 0, 1 / 2] := by
  unfold binaryMarkovInit; rfl
/-- For `0 ≤ p ≤ 1`, `binaryMarkovTransition p` is a valid Markov transition (`IsChannelMatrix`). -/
theorem isChannelMatrix_binaryMarkovTransition {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsChannelMatrix (binaryMarkovTransition p) where
  entry_nonneg i j := by fin_cases i <;> fin_cases j <;> simp [binaryMarkovTransition] <;> linarith
  row_sum_eq_one i := by fin_cases i <;> simp [Fin.sum_univ_three, binaryMarkovTransition]

private lemma binaryMarkovInit_nonneg (i : Fin 3) : 0 ≤ binaryMarkovInit i := by
  fin_cases i <;> norm_num [binaryMarkovInit]
private def binaryMarkovInitPMF : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun q ↦ ENNReal.ofReal (binaryMarkovInit q.1 * markovExperimentChannel q.1 q.2)) <|
    by
      rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (binaryMarkovInit_nonneg q.1)
        (isChannelMatrix_markovExperimentChannel.entry_nonneg q.1 q.2), Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, isChannelMatrix_markovExperimentChannel.row_sum_eq_one, mul_one]
      norm_num [Fin.sum_univ_three, binaryMarkovInit]
private def binaryMarkovStepPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (q : Fin 3 × Fin 3) : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun q' ↦ ENNReal.ofReal
      (binaryMarkovTransition p q.1 q'.1 * markovExperimentChannel q'.1 q'.2)) <| by
    have hA := isChannelMatrix_binaryMarkovTransition hp0 hp1
    rw [← ENNReal.ofReal_sum_of_nonneg fun q' _ ↦ mul_nonneg (hA.entry_nonneg q.1 q'.1)
      (isChannelMatrix_markovExperimentChannel.entry_nonneg q'.1 q'.2), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, isChannelMatrix_markovExperimentChannel.row_sum_eq_one, mul_one,
      hA.row_sum_eq_one, ENNReal.ofReal_one]

/-- Canonical infinite-horizon path law of the symmetric binary Markov-DMC system. -/
def binaryMarkovDMCLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (ℕ → Fin 3 × Fin 3) :=
  TauCeti.Probability.markovChainLaw binaryMarkovInitPMF.toMeasure
    (ProbabilityTheory.Kernel.ofPMF (binaryMarkovStepPMF p hp0 hp1))
/-- Coordinate clean-state process $X_t(\omega) = (\omega_t)_1$ on `ℕ → Fin 3 × Fin 3`. -/
def markovCleanProc : ℕ → (ℕ → Fin 3 × Fin 3) → Fin 3 := fun t ω ↦ (ω t).1
/-- Pointwise evaluation of `markovCleanProc`. -/
@[simp] lemma markovCleanProc_apply (t : ℕ) (ω : ℕ → Fin 3 × Fin 3) :
    markovCleanProc t ω = (ω t).1 := by unfold markovCleanProc; rfl
/-- Coordinate noisy-observation process $Z_t(\omega) = (\omega_t)_2$ on `ℕ → Fin 3 × Fin 3`. -/
def markovNoisyProc : ℕ → (ℕ → Fin 3 × Fin 3) → Fin 3 := fun t ω ↦ (ω t).2
/-- Pointwise evaluation of `markovNoisyProc`. -/
@[simp] lemma markovNoisyProc_apply (t : ℕ) (ω : ℕ → Fin 3 × Fin 3) :
    markovNoisyProc t ω = (ω t).2 := by unfold markovNoisyProc; rfl
/-- `binaryMarkovDMCLaw p hp0 hp1` is a probability measure. -/
instance isProbabilityMeasure_binaryMarkovDMCLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (binaryMarkovDMCLaw p hp0 hp1) := by
  unfold binaryMarkovDMCLaw; infer_instance
/-- `(markovCleanProc, markovNoisyProc)` is strictly stationary under `binaryMarkovDMCLaw`. -/
theorem isStationaryProcess_binaryMarkovDMC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStationaryProcess (fun t ω ↦ (markovCleanProc t ω, markovNoisyProc t ω))
      (binaryMarkovDMCLaw p hp0 hp1) := by
  change IsStationaryProcess (fun t (ω : ℕ → Fin 3 × Fin 3) ↦ ω t) (binaryMarkovDMCLaw p hp0 hp1)
  unfold binaryMarkovDMCLaw; rw [ProbabilityTheory.isStationaryProcess_markovChainLaw_iff,
    ProbabilityTheory.Kernel.invariant_ofPMF_toMeasure_iff]
  rintro ⟨x', z'⟩; rw [tsum_fintype]
  have hA := isChannelMatrix_binaryMarkovTransition hp0 hp1
  have hM := isChannelMatrix_markovExperimentChannel
  simp_rw [show ∀ q : Fin 3 × Fin 3,
      binaryMarkovInitPMF q * binaryMarkovStepPMF p hp0 hp1 q (x', z') =
        ENNReal.ofReal ((binaryMarkovInit q.1 * markovExperimentChannel q.1 q.2) *
          (binaryMarkovTransition p q.1 x' * markovExperimentChannel x' z')) from fun q ↦ by
    simp only [binaryMarkovInitPMF, binaryMarkovStepPMF, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (binaryMarkovInit_nonneg q.1) (hM.entry_nonneg q.1 q.2))]]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (binaryMarkovInit_nonneg q.1) (hM.entry_nonneg q.1 q.2))
      (mul_nonneg (hA.entry_nonneg q.1 x') (hM.entry_nonneg x' z')), Fintype.sum_prod_type]
  simp only [binaryMarkovInitPMF, PMF.ofFintype_apply]; congr 1
  simp_rw [show ∀ x z : Fin 3, (binaryMarkovInit x * markovExperimentChannel x z) *
      (binaryMarkovTransition p x x' * markovExperimentChannel x' z') =
    ((binaryMarkovInit x * binaryMarkovTransition p x x') * markovExperimentChannel x' z') *
      markovExperimentChannel x z from fun _ _ ↦ by ring,
    ← Finset.mul_sum, hM.row_sum_eq_one, mul_one, ← Finset.sum_mul]
  congr 1; fin_cases x' <;> simp [Fin.sum_univ_three, binaryMarkovInit, binaryMarkovTransition] <;>
    ring
/-- Every finite horizon `n` of `(markovCleanProc, markovNoisyProc)` is an `IsHMMSeq`. -/
theorem isHMMSeq_binaryMarkovDMC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    IsHMMSeq (binaryMarkovDMCLaw p hp0 hp1) binaryMarkovInit (binaryMarkovTransition p)
      markovExperimentChannel (fun t : Fin n ↦ markovCleanProc t.1)
      (fun t : Fin n ↦ markovNoisyProc t.1) where
  aemeasurable_X t := (measurable_fst.comp (measurable_pi_apply t.1)).aemeasurable
  aemeasurable_Z t := (measurable_snd.comp (measurable_pi_apply t.1)).aemeasurable
  joint_eq x z := by
    rcases n with _ | m
    · simp [IsEmpty.forall_iff, probReal_univ]
    · let w : Fin (m + 1) → Fin 3 × Fin 3 := fun t ↦ (x t, z t)
      let proj : (ℕ → Fin 3 × Fin 3) → Fin (m + 1) → Fin 3 × Fin 3 := fun ω t ↦ ω t.1
      have hproj : Measurable proj := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hset : {ω : ℕ → Fin 3 × Fin 3 | (∀ t : Fin (m + 1), markovCleanProc t.1 ω = x t) ∧
            ∀ t : Fin (m + 1), markovNoisyProc t.1 ω = z t} = proj ⁻¹' {w} := by
        ext; simp [proj, w, funext_iff, Prod.ext_iff, forall_and]
      have hA := isChannelMatrix_binaryMarkovTransition hp0 hp1
      have hM := isChannelMatrix_markovExperimentChannel
      rw [hset, Measure.real, ← Measure.map_apply hproj (measurableSet_singleton w)]
      unfold binaryMarkovDMCLaw
      rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton _ _ m w,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp_rw [ProbabilityTheory.Kernel.ofPMF_apply_singleton]
      simp only [binaryMarkovInitPMF, binaryMarkovStepPMF, PMF.ofFintype_apply, w,
        Nat.zero_lt_succ, ↓reduceDIte]
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (binaryMarkovInit_nonneg _) (hM.entry_nonneg _ _)),
        ENNReal.toReal_prod,
        show (∏ i : Fin m, (ENNReal.ofReal (binaryMarkovTransition p (x i.castSucc) (x i.succ) *
              markovExperimentChannel (x i.succ) (z i.succ))).toReal) =
          (∏ i : Fin m, binaryMarkovTransition p (x i.castSucc) (x i.succ)) *
            ∏ i : Fin m, markovExperimentChannel (x i.succ) (z i.succ) by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦
            ENNReal.toReal_ofReal (mul_nonneg (hA.entry_nonneg _ _) (hM.entry_nonneg _ _)),
        Fin.prod_univ_succ (fun t : Fin (m + 1) ↦ markovExperimentChannel (x t) (z t))]
      have hx0 : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
      have hA_eq : (∏ i : Fin m, binaryMarkovTransition p (x i.castSucc) (x i.succ)) =
          ∏ i : Fin (m + 1 - 1), binaryMarkovTransition p
            (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) := Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [hA_eq, ← hx0]; ring
/-- `(markovCleanProc, markovNoisyProc)` is an infinite-horizon `IsDMCProcess`. -/
theorem isDMCProcess_binaryMarkovDMC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDMCProcess (binaryMarkovDMCLaw p hp0 hp1) markovExperimentChannel
      markovCleanProc markovNoisyProc where
  aemeasurable_X t := (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
  aemeasurable_Z t := (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
  joint_prob n := by
    let _ := isChannelMatrix_markovExperimentChannel
    exact (isHMMSeq_binaryMarkovDMC p hp0 hp1 n).isDMCSeq.joint_prob
/-- For `p = 1 / 4`, `markovCleanProc 0` and `markovCleanProc 1` are not independent. -/
theorem not_indepFun_binaryMarkovDMC :
    ¬ IndepFun (markovCleanProc 0) (markovCleanProc 1)
        (binaryMarkovDMCLaw (1 / 4) (by norm_num) (by norm_num)) := by
  let μ := binaryMarkovDMCLaw (1 / 4) (by norm_num) (by norm_num)
  let _ : IsChannelMatrix markovExperimentChannel := isChannelMatrix_markovExperimentChannel
  intro hindep
  have h12 : μ.real (markovCleanProc 0 ⁻¹' {0} ∩ markovCleanProc 1 ⁻¹' {0}) =
      μ.real (markovCleanProc 0 ⁻¹' {0}) * μ.real (markovCleanProc 1 ⁻¹' {0}) := by
    simp only [Measure.real]
    rw [hindep.measure_inter_preimage_eq_mul (s := {(0 : Fin 3)}) (t := {(0 : Fin 3)})
      (measurableSet_singleton 0) (measurableSet_singleton 0), ENNReal.toReal_mul]
  have hcyl (m : ℕ) (u : Fin m → Fin 3) :
      μ.real {ω | ∀ t : Fin m, markovCleanProc t.1 ω = u t} =
        hmmCleanMass binaryMarkovInit (binaryMarkovTransition (1 / 4)) u := by
    dsimp only [μ]
    simpa [zPrefEq, IsEmpty.forall_iff] using hmm_clean_prefixZ_eq
      (isHMMSeq_binaryMarkovDMC (1 / 4) (by norm_num) (by norm_num) m) u m 0 (by omega) Fin.elim0
  have hp00 : μ.real (markovCleanProc 0 ⁻¹' {0} ∩ markovCleanProc 1 ⁻¹' {0}) = 3 / 8 := by
    rw [show markovCleanProc 0 ⁻¹' {(0 : Fin 3)} ∩ markovCleanProc 1 ⁻¹' {(0 : Fin 3)} =
        {ω | ∀ t : Fin 2, markovCleanProc t.1 ω = (![0, 0] : Fin 2 → Fin 3) t} by
      ext; simp [Fin.forall_fin_two], hcyl 2 ![0, 0]]
    norm_num [hmmCleanMass, Fin.prod_univ_one, binaryMarkovInit, binaryMarkovTransition]
  have hp0 : μ.real (markovCleanProc 0 ⁻¹' {0}) = 1 / 2 := by
    rw [show markovCleanProc 0 ⁻¹' {(0 : Fin 3)} =
        {ω | ∀ t : Fin 1, markovCleanProc t.1 ω = (![0] : Fin 1 → Fin 3) t} by ext; simp,
      hcyl 1 ![0]]
    simp only [hmmCleanMass, Nat.zero_lt_one, ↓reduceDIte]
    rw [Finset.prod_eq_one fun i _ ↦ Fin.elim0 i]; norm_num [binaryMarkovInit]
  have hp1 : μ.real (markovCleanProc 1 ⁻¹' {0}) = 1 / 2 := by
    have hid := ((isStationaryProcess_binaryMarkovDMC (1 / 4) (by norm_num)
      (by norm_num)).identDistrib_coord 1).comp (measurable_fst (α := Fin 3) (β := Fin 3))
    have heq : μ (markovCleanProc 1 ⁻¹' {(0 : Fin 3)}) = μ (markovCleanProc 0 ⁻¹' {(0 : Fin 3)}) :=
      hid.measure_mem_eq (measurableSet_singleton 0)
    rw [Measure.real, heq, ← Measure.real, hp0]
  rw [hp00, hp0, hp1] at h12; norm_num at h12

end Papers.arxiv_2501_10609
