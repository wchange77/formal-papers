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

public import Papers.arxiv_2103_05172.Lyapunov

/-!
# Absorbing Consensus States and Monotone Integer Potential

This module formalizes absorbing quantized average consensus configurations, the Case 1
($2n - 2R \ge n$) and Case 2 ($2n - 2R < n$) stationary-token characterizations in the proof of
Theorem 1, and the combined quadratic-plus-stationary integer potential $\Psi$ driving every
non-absorbing state toward absorbing consensus from Rikos, Hadjicostis, and Johansson (*Fast
Quantized Average Consensus over Static and Dynamic Directed Graphs*, arXiv:2103.05172v1):

1. **Mass-conserving states and absorbing consensus configurations**:
   - Arbitrary-start execution `runStepsFrom` and its semigroup identities `runStepsFrom_add` and
     `runSteps_add`.
   - Mass-conserving algorithm states `ConservesInitialMass` preserving global token sum $2 S$ and
     `qsPrev = yIns`.
   - Absorbing consensus configurations `IsAbsorbingConsensus`, invariance under arbitrary step
     routing maps, zero-Lyapunov property `IsAbsorbingConsensus.tokenLyapunov_eq_zero`, permanent
     stabilization `IsAbsorbingConsensus.reachesQuantizedAverageConsensusFrom`, and exact Case 1
     ($2R \le n$) and Case 2 ($n < 2R$) node-partition characterizations.
2. **Quadratic-plus-stationary integer potential $\Psi$ (`statePotential`)**:
   - Quadratic token sum `tokenSqSum`, stationary token sum `stationarySum`, and exact local and
     global quadratic mass-splitting difference identities (`local_sq_split_sub_eq`,
     `tokenSqSum_sub_stepState_eq`).
   - Combined `ℕ`-valued lexicographic potential `statePotential`, one-step and multi-step
     monotonicity, preservation of `yIns` and moving-token threshold excesses/deficits along
     constant-potential windows, and target-node strict potential decrease
     `exists_target_node_of_not_isAbsorbingConsensus` for every non-absorbing state.

## Main declarations

- `Papers.arxiv_2103_05172.runStepsFrom`,
  `Papers.arxiv_2103_05172.ConservesInitialMass`,
  `Papers.arxiv_2103_05172.IsAbsorbingConsensus`
- `Papers.arxiv_2103_05172.IsAbsorbingConsensus.tokenLyapunov_eq_zero`,
  `Papers.arxiv_2103_05172.IsAbsorbingConsensus.reachesQuantizedAverageConsensusFrom`,
  `Papers.arxiv_2103_05172.IsAbsorbingConsensus.yIns_eq_floorAverage_of_two_mul_rem_le`,
  `Papers.arxiv_2103_05172.IsAbsorbingConsensus.card_yIns_of_lt_two_mul_rem`,
  `Papers.arxiv_2103_05172.IsAbsorbingConsensus.exists_partition_of_lt_two_mul_rem`
- `Papers.arxiv_2103_05172.tokenSqSum`, `Papers.arxiv_2103_05172.stationarySum`,
  `Papers.arxiv_2103_05172.statePotential`,
  `Papers.arxiv_2103_05172.statePotential_stepState_le`,
  `Papers.arxiv_2103_05172.statePotential_runStepsFrom_le`,
  `Papers.arxiv_2103_05172.exists_target_node_of_not_isAbsorbingConsensus`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Section 4.1, Proof of Theorem 1 (``, Case 1 and Case 2,
    lines 1273–1313): `ConservesInitialMass`, `IsAbsorbingConsensus`,
    `IsAbsorbingConsensus.tokenLyapunov_eq_zero`,
    `IsAbsorbingConsensus.reachesQuantizedAverageConsensusFrom`,
    `IsAbsorbingConsensus.yIns_eq_floorAverage_of_two_mul_rem_le`,
    `IsAbsorbingConsensus.card_yIns_of_lt_two_mul_rem`,
    `IsAbsorbingConsensus.exists_partition_of_lt_two_mul_rem`.
  - Section 4.1 & Section 5.1, token-meeting stabilization mechanism (lines 1226–1230, 1280–1312,
    1545–1565): `tokenSqSum`, `stationarySum`, `statePotential`,
    `exists_target_node_of_not_isAbsorbingConsensus`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Relation

namespace Papers.arxiv_2103_05172

section AbsorbingConsensusAndPotential
variable {V : Type*} [Fintype V]

/-- Multi-step execution `runStepsFrom ord s ω k` of Algorithms 1 and 2 starting from an arbitrary
state `s : AlgState V` under step routing maps `ω : ℕ → V → V`. -/
noncomputable def runStepsFrom (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (ω : ℕ → V → V) : ℕ → AlgState V
  | 0 => s
  | k + 1 => (runStepsFrom ord s ω k).stepState ord (ω k)

/-- At `k = 0`, `runStepsFrom ord s ω 0 = s`. -/
@[simp] theorem runStepsFrom_zero (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (ω : ℕ → V → V) :
    runStepsFrom ord s ω 0 = s := by rfl

/-- At step `k + 1`, `runStepsFrom ord s ω (k + 1) = (runStepsFrom ord s ω k).stepState ord (ω k)`.
-/
@[simp] theorem runStepsFrom_succ (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (ω : ℕ → V → V) (k : ℕ) :
    runStepsFrom ord s ω (k + 1) = (runStepsFrom ord s ω k).stepState ord (ω k) := by rfl

/-- `runSteps ord y₀ ω k` coincides with `runStepsFrom ord (initState y₀) ω k`. -/
theorem runSteps_eq_runStepsFrom_initState (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) (k : ℕ) :
    runSteps ord y₀ ω k = runStepsFrom ord (initState y₀) ω k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Semigroup property for `runStepsFrom`: running `k₁ + k₂` steps from `s` under `ω` equals
running `k₂` steps from `runStepsFrom ord s ω k₁` under the shifted routing sequence
`fun t ↦ ω (k₁ + t)`. -/
theorem runStepsFrom_add (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (ω : ℕ → V → V)
    (k₁ k₂ : ℕ) :
    runStepsFrom ord s ω (k₁ + k₂) =
      runStepsFrom ord (runStepsFrom ord s ω k₁) (fun t ↦ ω (k₁ + t)) k₂ := by
  induction k₂ with
  | zero => simp
  | succ k₂ ih => rw [← Nat.add_assoc, runStepsFrom_succ, ih, runStepsFrom_succ]

/-- Semigroup property for `runSteps`: `runSteps ord y₀ ω (k₁ + k₂)` equals running `k₂` steps from
`runSteps ord y₀ ω k₁` under `fun t ↦ ω (k₁ + t)`. -/
theorem runSteps_add (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V)
    (k₁ k₂ : ℕ) :
    runSteps ord y₀ ω (k₁ + k₂) =
      runStepsFrom ord (runSteps ord y₀ ω k₁) (fun t ↦ ω (k₁ + t)) k₂ := by
  rw [runSteps_eq_runStepsFrom_initState, runSteps_eq_runStepsFrom_initState, runStepsFrom_add]

/-- A state `s : AlgState V` conserves the initial mass invariants for initial values `y₀ : V → ℤ`
if the total moving-plus-stationary token sum equals `2 * initialSum y₀` and `s.qsPrev = s.yIns`. -/
def ConservesInitialMass (y₀ : V → ℤ) (s : AlgState V) : Prop :=
  (∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) = 2 * initialSum y₀ ∧ s.qsPrev = s.yIns

/-- Definitional unfolding of `ConservesInitialMass`. -/
lemma conservesInitialMass_def (y₀ : V → ℤ) (s : AlgState V) :
    ConservesInitialMass y₀ s =
      ((∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) = 2 * initialSum y₀ ∧ s.qsPrev = s.yIns) := by rfl

/-- Characterization of `ConservesInitialMass`. -/
@[simp, grind =] theorem conservesInitialMass_iff {y₀ : V → ℤ} {s : AlgState V} :
    ConservesInitialMass y₀ s ↔
      (∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) = 2 * initialSum y₀ ∧ s.qsPrev = s.yIns := by rfl

/-- The initial state `initState y₀` satisfies `ConservesInitialMass y₀`. -/
theorem conservesInitialMass_initState (y₀ : V → ℤ) : ConservesInitialMass y₀ (initState y₀) :=
  ⟨by simp [initialSum_def, two_mul], rfl⟩

/-- `ConservesInitialMass y₀` is preserved by any one-step transition `s.stepState ord σ`. -/
theorem ConservesInitialMass.stepState (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (hs : ConservesInitialMass y₀ s) (σ : V → V) :
    ConservesInitialMass y₀ (s.stepState ord σ) :=
  ⟨(sum_yOut_add_sum_yIns_stepState ord s σ).trans hs.1, stepState_qsPrev_eq_yIns ord hs.2 σ⟩

/-- `ConservesInitialMass y₀` is preserved by `runStepsFrom ord s ω k` for all `k : ℕ`. -/
theorem ConservesInitialMass.runStepsFrom_invariant (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (hs : ConservesInitialMass y₀ s) (ω : ℕ → V → V) (k : ℕ) :
    ConservesInitialMass y₀ (runStepsFrom ord s ω k) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact ih.stepState ord (ω k)

/-- Every state `runSteps ord y₀ ω k` along an execution trajectory satisfies
`ConservesInitialMass y₀`. -/
theorem conservesInitialMass_runSteps (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) (k : ℕ) :
    ConservesInitialMass y₀ (runSteps ord y₀ ω k) :=
  ⟨sum_yOut_add_sum_yIns_runSteps ord y₀ ω k, qsPrev_runSteps_eq_yIns ord y₀ ω k⟩

/-- At any mass-conserving algorithm state `s`, `s.stateQ = s.splitDelta`. -/
theorem ConservesInitialMass.stateQ_eq_splitDelta_fun {y₀ : V → ℤ} {s : AlgState V}
    (hs : ConservesInitialMass y₀ s) :
    s.stateQ = s.splitDelta :=
  funext fun j ↦ stateQ_eq_splitDelta hs.2 j

/-- An absorbing quantized average consensus configuration `IsAbsorbingConsensus y₀ s`: a
mass-conserving algorithm state `s` in which every moving token value `s.yOut l` lies in
`{s.yIns j, s.yIns j + 1}` for every stationary token `s.yIns j` (so whenever any set of moving
tokens arrives at node `j`, node `j`'s stationary token `s.yIns j` and quantized estimate
`s.stateQ j` remain invariant). -/
def IsAbsorbingConsensus (y₀ : V → ℤ) (s : AlgState V) : Prop :=
  ConservesInitialMass y₀ s ∧ ∀ j l : V, s.yIns j ≤ s.yOut l ∧ s.yOut l ≤ s.yIns j + 1

/-- Definitional unfolding of `IsAbsorbingConsensus`. -/
lemma isAbsorbingConsensus_def (y₀ : V → ℤ) (s : AlgState V) :
    IsAbsorbingConsensus y₀ s =
      (ConservesInitialMass y₀ s ∧
        ∀ j l : V, s.yIns j ≤ s.yOut l ∧ s.yOut l ≤ s.yIns j + 1) := by rfl

/-- Characterization of `IsAbsorbingConsensus`. -/
@[simp, grind =] theorem isAbsorbingConsensus_iff {y₀ : V → ℤ} {s : AlgState V} :
    IsAbsorbingConsensus y₀ s ↔
      ConservesInitialMass y₀ s ∧
        ∀ j l : V, s.yIns j ≤ s.yOut l ∧ s.yOut l ≤ s.yIns j + 1 := by rfl

/-- Local split invariance when every moving token currently at node `j` satisfies
`s.yIns j ≤ s.yOut l ≤ s.yIns j + 1`: the post-split stationary token `s.splitDelta j` equals
`s.yIns j` and `(s.splitRem j : ℤ) = ∑ l ∈ s.tokensAt j, (s.yOut l - s.yIns j)`. -/
theorem splitDelta_eq_yIns_and_splitRem_eq_sum_of_local_bounds {s : AlgState V} {j : V}
    (hj : ∀ l ∈ s.tokensAt j, s.yIns j ≤ s.yOut l ∧ s.yOut l ≤ s.yIns j + 1) :
    s.splitDelta j = s.yIns j ∧
      (s.splitRem j : ℤ) = ∑ l ∈ s.tokensAt j, (s.yOut l - s.yIns j) := by
  have hsum_ge :
      ∑ l ∈ s.tokensAt j, s.yIns j ≤ ∑ l ∈ s.tokensAt j, s.yOut l :=
    Finset.sum_le_sum fun l hl ↦ (hj l hl).1
  have hsum_le :
      ∑ l ∈ s.tokensAt j, s.yOut l ≤ ∑ l ∈ s.tokensAt j, (s.yIns j + 1) :=
    Finset.sum_le_sum fun l hl ↦ (hj l hl).2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hsum_le
  have hrem_nonneg : 0 ≤ ∑ l ∈ s.tokensAt j, (s.yOut l - s.yIns j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
  have hrem_lt : ∑ l ∈ s.tokensAt j, (s.yOut l - s.yIns j) < (s.massZ j : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, AlgState.massZ_def, Nat.cast_add,
      Nat.cast_one]
    linarith
  have hmass_eq :
      s.massY j =
        (∑ l ∈ s.tokensAt j, (s.yOut l - s.yIns j)) + s.yIns j * (s.massZ j : ℤ) := by
    rw [AlgState.massY_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      AlgState.massZ_def, Nat.cast_add, Nat.cast_one]
    ring
  have hz_ne : (s.massZ j : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt (massZ_pos s j)
  have hdelta : s.splitDelta j = s.yIns j := by
    rw [AlgState.splitDelta_def, hmass_eq, Int.add_mul_ediv_right _ _ hz_ne,
      Int.ediv_eq_zero_of_lt hrem_nonneg hrem_lt, zero_add]
  refine ⟨hdelta, ?_⟩
  have hmass2 := massY_eq_splitDelta_mul_add_splitRem s j
  rw [hdelta] at hmass2
  linarith

/-- At any absorbing consensus state `s`, `s.splitDelta = s.yIns`. -/
theorem IsAbsorbingConsensus.splitDelta_eq_yIns {y₀ : V → ℤ} {s : AlgState V}
    (h : IsAbsorbingConsensus y₀ s) :
    s.splitDelta = s.yIns :=
  funext fun j ↦ (splitDelta_eq_yIns_and_splitRem_eq_sum_of_local_bounds fun l _ ↦ h.2 j l).1

/-- At any absorbing consensus state `s`, `(s.stepState ord σ).yIns = s.yIns` for every routing map
`σ : V → V`. -/
theorem IsAbsorbingConsensus.stepState_yIns_eq (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (h : IsAbsorbingConsensus y₀ s) (σ : V → V) :
    (s.stepState ord σ).yIns = s.yIns :=
  h.splitDelta_eq_yIns

/-- At any absorbing consensus state `s`, `s.stateQ = s.yIns`. -/
theorem IsAbsorbingConsensus.stateQ_eq_yIns {y₀ : V → ℤ} {s : AlgState V}
    (h : IsAbsorbingConsensus y₀ s) :
    s.stateQ = s.yIns :=
  h.1.stateQ_eq_splitDelta_fun.trans h.splitDelta_eq_yIns

/-- `IsAbsorbingConsensus y₀` is invariant under `s.stepState ord σ` for any routing map
`σ : V → V`. -/
theorem IsAbsorbingConsensus.stepState (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (h : IsAbsorbingConsensus y₀ s) (σ : V → V) :
    IsAbsorbingConsensus y₀ (s.stepState ord σ) := by
  refine ⟨h.1.stepState ord σ, fun j l ↦ ?_⟩
  rw [stepState_yIns, stepState_yOut]
  have hdelta_all := h.splitDelta_eq_yIns
  have hdelta_j : s.splitDelta j = s.yIns j := congrFun hdelta_all j
  rw [hdelta_j]
  set u := s.loc l
  have hu_mem : l ∈ s.tokensAt u := AlgState.mem_tokensAt_iff.mpr rfl
  have hdelta_u : s.splitDelta u = s.yIns u := congrFun hdelta_all u
  have hnext_bounds := splitDelta_le_nextYOut_and_le_add_one ord s l
  change s.splitDelta u ≤ s.nextYOut ord l ∧ s.nextYOut ord l ≤ s.splitDelta u + 1 at hnext_bounds
  rw [hdelta_u] at hnext_bounds
  have hju1 := h.2 j l
  have hju2 := h.2 u l
  rcases lt_trichotomy (s.yIns u) (s.yIns j) with hlt | heq | hgt
  · have hEq_j : s.yIns j = s.yIns u + 1 := by omega
    have hall_out : ∀ m ∈ s.tokensAt u, s.yOut m = s.yIns u + 1 := by
      intro m _; have h1 := (h.2 j m).1; have h2 := (h.2 u m).2; omega
    have hrem_eq : s.splitRem u = (s.tokensAt u).card := by
      have hrem :=
        (splitDelta_eq_yIns_and_splitRem_eq_sum_of_local_bounds fun m _ ↦ h.2 u m).2
      have hsum : ∑ m ∈ s.tokensAt u, (s.yOut m - s.yIns u) = ((s.tokensAt u).card : ℤ) := by
        calc
          ∑ m ∈ s.tokensAt u, (s.yOut m - s.yIns u) = ∑ m ∈ s.tokensAt u, (1 : ℤ) :=
            Finset.sum_congr rfl fun m hm ↦ by rw [hall_out m hm]; ring
          _ = ((s.tokensAt u).card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hrem.trans hsum
    have hrank_lt : s.tokenRank ord l < s.splitRem u := by
      rw [hrem_eq, AlgState.tokenRank_def]
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
      have hl_not : l ∉ (s.tokensAt u).filter (fun m ↦ ord m < ord l) := by simp
      exact hl_not (hsub hu_mem)
    have hnext_eq : s.nextYOut ord l = s.yIns u + 1 := by
      rw [AlgState.nextYOut_def]
      change s.splitDelta u + (if s.tokenRank ord l < s.splitRem u then 1 else 0) = s.yIns u + 1
      simp [hdelta_u, hrank_lt]
    omega
  · omega
  · have hEq_u : s.yIns u = s.yIns j + 1 := by omega
    have hall_out : ∀ m ∈ s.tokensAt u, s.yOut m = s.yIns u := by
      intro m _; have h1 := (h.2 u m).1; have h2 := (h.2 j m).2; omega
    have hrem_eq : s.splitRem u = 0 := by
      have hrem :=
        (splitDelta_eq_yIns_and_splitRem_eq_sum_of_local_bounds fun m _ ↦ h.2 u m).2
      have hsum : ∑ m ∈ s.tokensAt u, (s.yOut m - s.yIns u) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [hall_out m hm, sub_self]
      exact_mod_cast hrem.trans hsum
    have hnext_eq : s.nextYOut ord l = s.yIns u := by
      rw [AlgState.nextYOut_def]
      change s.splitDelta u + (if s.tokenRank ord l < s.splitRem u then 1 else 0) = s.yIns u
      simp [hdelta_u, hrem_eq]
    omega

/-- At any absorbing consensus state `s`, `(s.stepState ord σ).stateQ = s.yIns`. -/
theorem IsAbsorbingConsensus.stepState_stateQ_eq (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (h : IsAbsorbingConsensus y₀ s) (σ : V → V) :
    (s.stepState ord σ).stateQ = s.yIns :=
  (h.stepState ord σ).stateQ_eq_yIns.trans (h.stepState_yIns_eq ord σ)

/-- Multi-step invariance of `IsAbsorbingConsensus` along `runStepsFrom ord s ω k`. -/
theorem IsAbsorbingConsensus.runStepsFrom_invariants (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (h : IsAbsorbingConsensus y₀ s) (ω : ℕ → V → V) (k : ℕ) :
    IsAbsorbingConsensus y₀ (runStepsFrom ord s ω k) ∧
      (runStepsFrom ord s ω k).yIns = s.yIns ∧
        (runStepsFrom ord s ω k).stateQ = s.yIns := by
  induction k with
  | zero => exact ⟨h, rfl, h.stateQ_eq_yIns⟩
  | succ k ih =>
    rcases ih with ⟨hk, hyins, _⟩
    have hk1 := hk.stepState ord (ω k)
    have hyins1 : (runStepsFrom ord s ω (k + 1)).yIns = s.yIns :=
      (hk.stepState_yIns_eq ord (ω k)).trans hyins
    exact ⟨hk1, hyins1, hk1.stateQ_eq_yIns.trans hyins1⟩

/-- On a nonempty network, every absorbing consensus state `s` satisfies
`tokenLyapunov y₀ s = 0` (so all stationary and moving token values lie in
`{floorAverage y₀, ceilAverage y₀}`). -/
theorem IsAbsorbingConsensus.tokenLyapunov_eq_zero [Nonempty V] {y₀ : V → ℤ} {s : AlgState V}
    (h : IsAbsorbingConsensus y₀ s) :
    tokenLyapunov y₀ s = 0 := by
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ s.yIns Finset.univ_nonempty
  set m := s.yIns j₀
  have hm_ins_ge : ∀ j : V, m ≤ s.yIns j := fun j ↦ hj₀_min j (Finset.mem_univ j)
  have hm_out_ge : ∀ l : V, m ≤ s.yOut l := fun l ↦ (h.2 j₀ l).1
  have hm_out_le : ∀ l : V, s.yOut l ≤ m + 1 := fun l ↦ (h.2 j₀ l).2
  have hm_ins_le : ∀ j : V, s.yIns j ≤ m + 1 := fun j ↦ (h.2 j j₀).1.trans (hm_out_le j₀)
  have hsum_out_ge : (Fintype.card V : ℤ) * m ≤ ∑ l : V, s.yOut l := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hm_out_ge l
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hsum_ins_ge : (Fintype.card V : ℤ) * m ≤ ∑ j : V, s.yIns j := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hm_ins_ge j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hsum_out_le : ∑ l : V, s.yOut l ≤ (Fintype.card V : ℤ) * (m + 1) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hm_out_le l
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hsum_ins_lt : ∑ j : V, s.yIns j < (Fintype.card V : ℤ) * (m + 1) := by
    have h1 : ∑ j : V, s.yIns j < ∑ _ : V, (m + 1) :=
      Finset.sum_lt_sum (fun j _ ↦ hm_ins_le j) ⟨j₀, Finset.mem_univ j₀, by omega⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1
  have hS_total := h.1.1
  have hS_ge : (Fintype.card V : ℤ) * m ≤ initialSum y₀ := by linarith
  have hS_lt : initialSum y₀ < (Fintype.card V : ℤ) * (m + 1) := by linarith
  have hS_decomp := initialSum_eq_card_mul_add_remainder y₀
  have hR0 := initialRemainder_nonneg y₀
  have hR1 := initialRemainder_lt_card y₀
  have hn_pos : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos
  have hm_eq : m = initialQuotient y₀ := by
    have h1 : (Fintype.card V : ℤ) * (m - initialQuotient y₀) ≤ initialRemainder y₀ := by linarith
    have h2 : initialRemainder y₀ - (Fintype.card V : ℤ) <
        (Fintype.card V : ℤ) * (m - initialQuotient y₀) := by linarith
    nlinarith
  have hfloor : floorAverage y₀ = m := (floorAverage_eq_initialQuotient y₀).trans hm_eq.symm
  rw [tokenLyapunov_eq_zero_iff]
  by_cases hR : initialRemainder y₀ = 0
  · have hceil : ceilAverage y₀ = m :=
      ((ceilAverage_eq_floorAverage_iff y₀).mpr hR).trans hfloor
    rw [← hm_eq, hR, add_zero] at hS_decomp
    have hsum_ins_eq : ∑ j : V, s.yIns j = (Fintype.card V : ℤ) * m := by linarith
    have hsum_out_eq : ∑ l : V, s.yOut l = (Fintype.card V : ℤ) * m := by linarith
    have hconst_ins : ∑ _ ∈ (Finset.univ : Finset V), m = ∑ j : V, s.yIns j := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_ins_eq]
    have hconst_out : ∑ _ ∈ (Finset.univ : Finset V), m = ∑ l : V, s.yOut l := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_out_eq]
    have hins_all : ∀ j ∈ (Finset.univ : Finset V), m = s.yIns j :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hm_ins_ge j).mp hconst_ins
    have hout_all : ∀ l ∈ (Finset.univ : Finset V), m = s.yOut l :=
      (Finset.sum_eq_sum_iff_of_le fun l _ ↦ hm_out_ge l).mp hconst_out
    intro j
    have hj1 := hins_all j (Finset.mem_univ j)
    have hj2 := hout_all j (Finset.mem_univ j)
    omega
  · have hceil : ceilAverage y₀ = m + 1 := by
      rw [(ceilAverage_eq_floorAverage_add_one_iff y₀).mpr hR, hfloor]
    intro j
    have h1 := hm_ins_ge j; have h2 := hm_ins_le j
    have h3 := hm_out_ge j; have h4 := hm_out_le j
    omega

/-- If an execution trajectory `runSteps ord y₀ ω` reaches an absorbing consensus state at time step
`k₀`, then it satisfies oscillation-free quantized average consensus from `k₀` onward. -/
theorem IsAbsorbingConsensus.reachesQuantizedAverageConsensusFrom [Nonempty V]
    (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ} {ω : ℕ → V → V} {k₀ : ℕ}
    (h : IsAbsorbingConsensus y₀ (runSteps ord y₀ ω k₀)) :
    ReachesQuantizedAverageConsensusFrom y₀ (fun k j ↦ (runSteps ord y₀ ω k).stateQ j) k₀ := by
  have hY0 : tokenLyapunov y₀ (runSteps ord y₀ ω k₀) = 0 := h.tokenLyapunov_eq_zero
  intro j
  have hstab : ∀ k ≥ k₀, (runSteps ord y₀ ω k).stateQ j = (runSteps ord y₀ ω k₀).yIns j := by
    intro k hk
    have hEq : k = k₀ + (k - k₀) := (Nat.add_sub_of_le hk).symm
    rw [hEq, runSteps_add]
    exact congrFun (h.runStepsFrom_invariants ord (fun t ↦ ω (k₀ + t)) (k - k₀)).2.2 j
  rcases yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY0 j with hfloor | hceil
  · exact .inl fun k hk ↦ (hstab k hk).trans hfloor
  · exact .inr fun k hk ↦ (hstab k hk).trans hceil

/-- **Case 1 of Theorem 1 ($2n - 2R \ge n$, i.e. $2R \le n$)**: At any absorbing consensus state
`s`, if `2 * initialRemainder y₀ ≤ (Fintype.card V : ℤ)`, then every node `j : V` has stationary
token `s.yIns j = floorAverage y₀` and quantized state `s.stateQ j = floorAverage y₀`. -/
theorem IsAbsorbingConsensus.yIns_eq_floorAverage_of_two_mul_rem_le [Nonempty V] {y₀ : V → ℤ}
    {s : AlgState V} (h : IsAbsorbingConsensus y₀ s)
    (hR : 2 * initialRemainder y₀ ≤ (Fintype.card V : ℤ)) (j : V) :
    s.yIns j = floorAverage y₀ ∧ s.stateQ j = floorAverage y₀ := by
  have hY : tokenLyapunov y₀ s = 0 := h.tokenLyapunov_eq_zero
  suffices hins : s.yIns j = floorAverage y₀ by
    exact ⟨hins, (congrFun h.stateQ_eq_yIns j).trans hins⟩
  by_cases hR0 : initialRemainder y₀ = 0
  · exact (yIns_and_yOut_eq_floorAverage_of_tokenLyapunov_eq_zero_of_rem_eq_zero hY hR0 j).1
  · rcases yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY j with hj | hj
    · exact hj
    · exfalso
      have hceil : ceilAverage y₀ = floorAverage y₀ + 1 :=
        (ceilAverage_eq_floorAverage_add_one_iff y₀).mpr hR0
      have hout_all : ∀ l : V, s.yOut l ≠ floorAverage y₀ := by
        intro l; have h1 := (h.2 j l).1; omega
      have hout_empty : Finset.univ.filter (fun l ↦ s.yOut l = floorAverage y₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro l _; exact hout_all l
      have hins_lt :
          (Finset.univ.filter (fun u ↦ s.yIns u = floorAverage y₀)).card < Fintype.card V := by
        rw [← Finset.card_univ]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        have hj_mem : j ∈ Finset.univ.filter (fun u ↦ s.yIns u = floorAverage y₀) :=
          hsub (Finset.mem_univ j)
        rw [Finset.mem_filter] at hj_mem; omega
      have hcnt := card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero hY h.1.1 hR0
      simp [hout_empty] at hcnt
      have hins_lt_int :
          ((Finset.univ.filter (fun u ↦ s.yIns u = floorAverage y₀)).card : ℤ) <
            (Fintype.card V : ℤ) := by exact_mod_cast hins_lt
      omega

/-- **Case 2 of Theorem 1 ($2n - 2R < n$, i.e. $n < 2R$)**: At any absorbing consensus state `s`,
if `(Fintype.card V : ℤ) < 2 * initialRemainder y₀`, then every moving token `s.yOut l` equals
`ceilAverage y₀`, the number of nodes `j` with `s.yIns j = floorAverage y₀` (and
`s.stateQ j = floorAverage y₀`) is `2 * Fintype.card V - 2 * (initialRemainder y₀).toNat`, and the
number of nodes `j` with `s.yIns j = ceilAverage y₀` (and `s.stateQ j = ceilAverage y₀`) is
`2 * (initialRemainder y₀).toNat - Fintype.card V`. -/
theorem IsAbsorbingConsensus.card_yIns_of_lt_two_mul_rem [Nonempty V] {y₀ : V → ℤ}
    {s : AlgState V} (h : IsAbsorbingConsensus y₀ s)
    (hR : (Fintype.card V : ℤ) < 2 * initialRemainder y₀) :
    (∀ l : V, s.yOut l = ceilAverage y₀) ∧
      (Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card =
        2 * Fintype.card V - 2 * (initialRemainder y₀).toNat ∧
        (Finset.univ.filter (fun j ↦ s.yIns j = ceilAverage y₀)).card =
          2 * (initialRemainder y₀).toNat - Fintype.card V := by
  have hY : tokenLyapunov y₀ s = 0 := h.tokenLyapunov_eq_zero
  have hR_nonneg := initialRemainder_nonneg y₀
  have hR_lt := initialRemainder_lt_card y₀
  have hR0 : initialRemainder y₀ ≠ 0 := by omega
  have hceil : ceilAverage y₀ = floorAverage y₀ + 1 :=
    (ceilAverage_eq_floorAverage_add_one_iff y₀).mpr hR0
  have hcnt := card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero hY h.1.1 hR0
  have hins_lt :
      (Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card < Fintype.card V := by
    have hlt_int :
        ((Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card : ℤ) <
          (Fintype.card V : ℤ) := by omega
    exact_mod_cast hlt_int
  have hex_ceil : ∃ j₁ : V, s.yIns j₁ = ceilAverage y₀ := by
    by_contra hall
    push Not at hall
    have hEq : Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY j).resolve_right (hall j)
    rw [hEq, Finset.card_univ] at hins_lt
    exact lt_irrefl _ hins_lt
  obtain ⟨j₁, hj₁⟩ := hex_ceil
  have hout_all : ∀ l : V, s.yOut l = ceilAverage y₀ := by
    intro l
    have h1 := (h.2 j₁ l).1
    rcases yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY l with hl | hl
    · omega
    · exact hl
  have hout_empty : Finset.univ.filter (fun l ↦ s.yOut l = floorAverage y₀) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro l _; rw [hout_all l]; omega
  simp [hout_empty] at hcnt
  have hcnt_ceil := card_ceilAverage_tokens_eq_of_tokenLyapunov_eq_zero hY h.1.1 hR0
  have hout_univ : Finset.univ.filter (fun l ↦ s.yOut l = ceilAverage y₀) = Finset.univ := by
    ext l; simp [hout_all l]
  rw [hout_univ, Finset.card_univ] at hcnt_ceil
  exact ⟨hout_all, by omega, by omega⟩

/-- **Explicit Case 2 node partition ($\mathcal{V} = \mathcal{V}' \sqcup \mathcal{V}''$)**: when
`(Fintype.card V : ℤ) < 2 * initialRemainder y₀` at an absorbing consensus state `s`, the vertex set
partitions into disjoint subsets `V₁` and `V₂` of cardinalities
`2 * Fintype.card V - 2 * (initialRemainder y₀).toNat` and
`2 * (initialRemainder y₀).toNat - Fintype.card V` on which both `s.yIns` and `s.stateQ` equal
`floorAverage y₀` and `ceilAverage y₀`, respectively. -/
theorem IsAbsorbingConsensus.exists_partition_of_lt_two_mul_rem [Nonempty V] [DecidableEq V]
    {y₀ : V → ℤ} {s : AlgState V} (h : IsAbsorbingConsensus y₀ s)
    (hR : (Fintype.card V : ℤ) < 2 * initialRemainder y₀) :
    ∃ V₁ V₂ : Finset V,
      Disjoint V₁ V₂ ∧
        V₁ ∪ V₂ = Finset.univ ∧
          V₁.card = 2 * Fintype.card V - 2 * (initialRemainder y₀).toNat ∧
            V₂.card = 2 * (initialRemainder y₀).toNat - Fintype.card V ∧
              (∀ j ∈ V₁, s.yIns j = floorAverage y₀ ∧ s.stateQ j = floorAverage y₀) ∧
                (∀ j ∈ V₂, s.yIns j = ceilAverage y₀ ∧ s.stateQ j = ceilAverage y₀) := by
  have hY : tokenLyapunov y₀ s = 0 := h.tokenLyapunov_eq_zero
  have hcards := h.card_yIns_of_lt_two_mul_rem hR
  have hR_nonneg := initialRemainder_nonneg y₀
  have hR0 : initialRemainder y₀ ≠ 0 := by omega
  have hceil : ceilAverage y₀ = floorAverage y₀ + 1 :=
    (ceilAverage_eq_floorAverage_add_one_iff y₀).mpr hR0
  let V₁ : Finset V := Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)
  let V₂ : Finset V := Finset.univ.filter (fun j ↦ s.yIns j = ceilAverage y₀)
  refine ⟨V₁, V₂, ?_, ?_, hcards.2.1, hcards.2.2, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [V₁, V₂, Finset.mem_filter] at hj1 hj2
    omega
  · ext j
    simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY j
  · intro j hj
    have hj' : s.yIns j = floorAverage y₀ := (Finset.mem_filter.mp hj).2
    exact ⟨hj', (congrFun h.stateQ_eq_yIns j).trans hj'⟩
  · intro j hj
    have hj' : s.yIns j = ceilAverage y₀ := (Finset.mem_filter.mp hj).2
    exact ⟨hj', (congrFun h.stateQ_eq_yIns j).trans hj'⟩

/-- Sum of squared token values $\sum_{j \in V} (y_j^{\mathrm{ins}})^2 + \sum_{l \in V}
(y_l^{\mathrm{out}})^2$. -/
def tokenSqSum (s : AlgState V) : ℤ :=
  (∑ j : V, s.yIns j ^ 2) + (∑ l : V, s.yOut l ^ 2)

/-- Definitional unfolding of `tokenSqSum`. -/
lemma tokenSqSum_def (s : AlgState V) :
    tokenSqSum s = (∑ j : V, s.yIns j ^ 2) + (∑ l : V, s.yOut l ^ 2) := by rfl

/-- Sum of stationary token values $\sum_{j \in V} y_j^{\mathrm{ins}}$. -/
def stationarySum (s : AlgState V) : ℤ := ∑ j : V, s.yIns j

/-- Definitional unfolding of `stationarySum`. -/
lemma stationarySum_def (s : AlgState V) : stationarySum s = ∑ j : V, s.yIns j := by rfl

/-- Every state `s` satisfies `0 ≤ tokenSqSum s`. -/
theorem tokenSqSum_nonneg (s : AlgState V) : 0 ≤ tokenSqSum s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma mul_sub_add_one_nonneg (x δ : ℤ) : 0 ≤ (x - δ) * (x - (δ + 1)) := by
  rcases le_or_gt x δ with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma mul_sub_add_one_eq_zero_iff (x δ : ℤ) :
    (x - δ) * (x - (δ + 1)) = 0 ↔ x = δ ∨ x = δ + 1 := by
  rw [mul_eq_zero]; omega

/-- Exact local quadratic split identity at node `j : V`: the reduction in the sum of squared token
values at node `j` under mass splitting equals
`(s.yIns j - δ) * (s.yIns j - (δ + 1)) + ∑ l ∈ s.tokensAt j, (s.yOut l - δ) * (s.yOut l - (δ + 1))`
where `δ = s.splitDelta j`. -/
theorem local_sq_split_sub_eq (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (j : V) :
    (s.yIns j ^ 2 + ∑ l ∈ s.tokensAt j, s.yOut l ^ 2) -
        (s.splitDelta j ^ 2 + ∑ l ∈ s.tokensAt j, s.nextYOut ord l ^ 2) =
      (s.yIns j - s.splitDelta j) * (s.yIns j - (s.splitDelta j + 1)) +
        ∑ l ∈ s.tokensAt j,
          (s.yOut l - s.splitDelta j) * (s.yOut l - (s.splitDelta j + 1)) := by
  set δ := s.splitDelta j
  have hpost_term :
      ∀ l ∈ s.tokensAt j,
        s.nextYOut ord l ^ 2 = (2 * δ + 1) * s.nextYOut ord l - δ * (δ + 1) := by
    intro l hl
    have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
    rcases nextYOut_eq_splitDelta_or_add_one ord s l with h | ⟨_, h⟩ <;>
      (rw [h, hloc]; ring)
  have hpre_term :
      ∀ x : ℤ, x ^ 2 = ((2 * δ + 1) * x - δ * (δ + 1)) + (x - δ) * (x - (δ + 1)) :=
    fun x ↦ by ring
  have hpost_sum :
      ∑ l ∈ s.tokensAt j, s.nextYOut ord l ^ 2 =
        (2 * δ + 1) * (∑ l ∈ s.tokensAt j, s.nextYOut ord l) -
          ∑ l ∈ s.tokensAt j, δ * (δ + 1) := by
    rw [Finset.sum_congr rfl hpost_term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpre_sum :
      ∑ l ∈ s.tokensAt j, s.yOut l ^ 2 =
        ((2 * δ + 1) * (∑ l ∈ s.tokensAt j, s.yOut l) -
            ∑ l ∈ s.tokensAt j, δ * (δ + 1)) +
          ∑ l ∈ s.tokensAt j, (s.yOut l - δ) * (s.yOut l - (δ + 1)) := by
    rw [Finset.sum_congr rfl fun l _ ↦ hpre_term (s.yOut l), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcons := splitDelta_add_sum_nextYOut_eq_massY ord s j
  rw [AlgState.massY_def] at hcons
  change δ + ∑ l ∈ s.tokensAt j, s.nextYOut ord l = s.yIns j + ∑ l ∈ s.tokensAt j, s.yOut l
    at hcons
  have hcons_mul :
      (2 * δ + 1) * δ + (2 * δ + 1) * ∑ l ∈ s.tokensAt j, s.nextYOut ord l =
        (2 * δ + 1) * s.yIns j + (2 * δ + 1) * ∑ l ∈ s.tokensAt j, s.yOut l := by
    linarith [congrArg (fun z ↦ (2 * δ + 1) * z) hcons]
  have hdelta_sq : δ ^ 2 = (2 * δ + 1) * δ - δ * (δ + 1) := by ring
  rw [hpre_term (s.yIns j), hpre_sum, hpost_sum, hdelta_sq]
  linarith

/-- Global one-step quadratic difference identity for `tokenSqSum`. -/
theorem tokenSqSum_sub_stepState_eq (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (σ : V → V) :
    tokenSqSum s - tokenSqSum (s.stepState ord σ) =
      ∑ j : V,
        ((s.yIns j - s.splitDelta j) * (s.yIns j - (s.splitDelta j + 1)) +
          ∑ l ∈ s.tokensAt j,
            (s.yOut l - s.splitDelta j) * (s.yOut l - (s.splitDelta j + 1))) := by
  have hpre :
      tokenSqSum s = ∑ j : V, (s.yIns j ^ 2 + ∑ l ∈ s.tokensAt j, s.yOut l ^ 2) := by
    rw [tokenSqSum_def, Finset.sum_add_distrib,
      sum_univ_eq_sum_tokensAt s (fun l ↦ s.yOut l ^ 2)]
  have hpost :
      tokenSqSum (s.stepState ord σ) =
        ∑ j : V, (s.splitDelta j ^ 2 + ∑ l ∈ s.tokensAt j, s.nextYOut ord l ^ 2) := by
    rw [tokenSqSum_def, Finset.sum_add_distrib]
    simp only [stepState_yIns, stepState_yOut]
    rw [sum_univ_eq_sum_tokensAt s (fun l ↦ s.nextYOut ord l ^ 2)]
  rw [hpre, hpost, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ local_sq_split_sub_eq ord s j

/-- One-step monotonicity of `tokenSqSum`: `tokenSqSum (s.stepState ord σ) ≤ tokenSqSum s`. -/
theorem tokenSqSum_stepState_le (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V) :
    tokenSqSum (s.stepState ord σ) ≤ tokenSqSum s := by
  have hsub := tokenSqSum_sub_stepState_eq ord s σ
  have hnonneg :
      0 ≤ ∑ j : V,
        ((s.yIns j - s.splitDelta j) * (s.yIns j - (s.splitDelta j + 1)) +
          ∑ l ∈ s.tokensAt j,
            (s.yOut l - s.splitDelta j) * (s.yOut l - (s.splitDelta j + 1))) :=
    Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_sub_add_one_nonneg _ _)
        (Finset.sum_nonneg fun _ _ ↦ mul_sub_add_one_nonneg _ _)
  linarith

/-- Multi-step monotonicity of `tokenSqSum` along `runStepsFrom`. -/
theorem tokenSqSum_runStepsFrom_le (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (ω : ℕ → V → V) (k : ℕ) :
    tokenSqSum (runStepsFrom ord s ω k) ≤ tokenSqSum s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (tokenSqSum_stepState_le ord _ _).trans ih

/-- Multi-step monotonicity of `tokenSqSum` along `runSteps`: at every time step `k : ℕ`,
`tokenSqSum (runSteps ord y₀ ω k) ≤ tokenSqSum (initState y₀)`. -/
theorem tokenSqSum_runSteps_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (ω : ℕ → V → V)
    (k : ℕ) :
    tokenSqSum (runSteps ord y₀ ω k) ≤ tokenSqSum (initState y₀) := by
  rw [runSteps_eq_runStepsFrom_initState]
  exact tokenSqSum_runStepsFrom_le ord (initState y₀) ω k

/-- If `tokenSqSum (s.stepState ord σ) = tokenSqSum s`, then at every node `j : V`:
- `s.yIns j = s.splitDelta j ∨ s.yIns j = s.splitDelta j + 1` (so `s.splitDelta j ≤ s.yIns j`),
- for every `l ∈ s.tokensAt j`, `s.yOut l = s.splitDelta j ∨ s.yOut l = s.splitDelta j + 1`, and
- `stationarySum (s.stepState ord σ) ≤ stationarySum s`. -/
theorem stationarySum_stepState_le_of_tokenSqSum_eq (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) (σ : V → V) (hsq : tokenSqSum (s.stepState ord σ) = tokenSqSum s) :
    (∀ j : V, s.yIns j = s.splitDelta j ∨ s.yIns j = s.splitDelta j + 1) ∧
      (∀ j : V, ∀ l ∈ s.tokensAt j,
        s.yOut l = s.splitDelta j ∨ s.yOut l = s.splitDelta j + 1) ∧
        stationarySum (s.stepState ord σ) ≤ stationarySum s := by
  have hsum_zero :
      ∑ j : V,
        ((s.yIns j - s.splitDelta j) * (s.yIns j - (s.splitDelta j + 1)) +
          ∑ l ∈ s.tokensAt j,
            (s.yOut l - s.splitDelta j) * (s.yOut l - (s.splitDelta j + 1))) = 0 := by
    linarith [tokenSqSum_sub_stepState_eq ord s σ]
  have hall_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (mul_sub_add_one_nonneg _ _)
        (Finset.sum_nonneg fun _ _ ↦ mul_sub_add_one_nonneg _ _)).mp hsum_zero
  have hins : ∀ j : V, s.yIns j = s.splitDelta j ∨ s.yIns j = s.splitDelta j + 1 := by
    intro j
    have hj := hall_zero j (Finset.mem_univ j)
    have h1 : 0 ≤ (s.yIns j - s.splitDelta j) * (s.yIns j - (s.splitDelta j + 1)) :=
      mul_sub_add_one_nonneg _ _
    have h2 :
        0 ≤ ∑ l ∈ s.tokensAt j,
          (s.yOut l - s.splitDelta j) * (s.yOut l - (s.splitDelta j + 1)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_sub_add_one_nonneg _ _
    exact (mul_sub_add_one_eq_zero_iff _ _).mp (by linarith)
  have hout :
      ∀ j : V, ∀ l ∈ s.tokensAt j,
        s.yOut l = s.splitDelta j ∨ s.yOut l = s.splitDelta j + 1 := by
    intro j l hl
    have hj := hall_zero j (Finset.mem_univ j)
    have h1 : 0 ≤ (s.yIns j - s.splitDelta j) * (s.yIns j - (s.splitDelta j + 1)) :=
      mul_sub_add_one_nonneg _ _
    have h2 :
        0 ≤ ∑ m ∈ s.tokensAt j,
          (s.yOut m - s.splitDelta j) * (s.yOut m - (s.splitDelta j + 1)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_sub_add_one_nonneg _ _
    have hsum_l :
        ∑ m ∈ s.tokensAt j,
          (s.yOut m - s.splitDelta j) * (s.yOut m - (s.splitDelta j + 1)) = 0 := by linarith
    have hl_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_sub_add_one_nonneg _ _).mp hsum_l l hl
    exact (mul_sub_add_one_eq_zero_iff _ _).mp hl_zero
  refine ⟨hins, hout, ?_⟩
  rw [stationarySum_def, stationarySum_def]
  exact Finset.sum_le_sum fun j _ ↦ by
    simp only [stepState_yIns]; rcases hins j with h | h <;> omega

/-- If both `tokenSqSum (s.stepState ord σ) = tokenSqSum s` and
`stationarySum (s.stepState ord σ) = stationarySum s`, then `(s.stepState ord σ).yIns = s.yIns` and
for every integer threshold `M : ℤ` the moving-token excess sum
`∑ l : V, ((s.stepState ord σ).yOut l - M).toNat = ∑ l : V, (s.yOut l - M).toNat` and deficit sum
`∑ l : V, (M - (s.stepState ord σ).yOut l).toNat = ∑ l : V, (M - s.yOut l).toNat` are preserved. -/
theorem stepState_yIns_eq_and_yOut_excess_deficit_eq_of_tokenSqSum_eq_and_stationarySum_eq
    (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (σ : V → V)
    (hsq : tokenSqSum (s.stepState ord σ) = tokenSqSum s)
    (hstat : stationarySum (s.stepState ord σ) = stationarySum s) :
    (s.stepState ord σ).yIns = s.yIns ∧
      (∀ M : ℤ,
        ∑ l : V, ((s.stepState ord σ).yOut l - M).toNat = ∑ l : V, (s.yOut l - M).toNat) ∧
        (∀ M : ℤ,
          ∑ l : V, (M - (s.stepState ord σ).yOut l).toNat = ∑ l : V, (M - s.yOut l).toNat) := by
  rcases stationarySum_stepState_le_of_tokenSqSum_eq ord s σ hsq with ⟨hins, hout, _⟩
  have hdelta_le : ∀ j ∈ (Finset.univ : Finset V), s.splitDelta j ≤ s.yIns j := by
    intro j _; rcases hins j with h | h <;> omega
  rw [stationarySum_def, stationarySum_def, stepState_yIns] at hstat
  have hdelta_eq : ∀ j : V, s.splitDelta j = s.yIns j :=
    fun j ↦ (Finset.sum_eq_sum_iff_of_le hdelta_le).mp hstat j (Finset.mem_univ j)
  have hyins_eq : (s.stepState ord σ).yIns = s.yIns := by
    rw [stepState_yIns]; exact funext hdelta_eq
  refine ⟨hyins_eq, fun M ↦ ?_, fun M ↦ ?_⟩
  · simp only [stepState_yOut]
    rw [sum_univ_eq_sum_tokensAt s (fun l ↦ (s.nextYOut ord l - M).toNat),
      sum_univ_eq_sum_tokensAt s (fun l ↦ (s.yOut l - M).toNat)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcons := splitDelta_add_sum_nextYOut_eq_massY ord s j
    rw [AlgState.massY_def, hdelta_eq j] at hcons
    have hsum_out : ∑ l ∈ s.tokensAt j, s.nextYOut ord l = ∑ l ∈ s.tokensAt j, s.yOut l := by
      linarith
    rcases le_or_gt M (s.yIns j) with hM | hM
    · have hcast :
          ((∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat : ℕ) : ℤ) =
            ((∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat : ℕ) : ℤ) := by
        push_cast
        have h1 :
            ∑ l ∈ s.tokensAt j, ((s.nextYOut ord l - M).toNat : ℤ) =
              ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
          have hb := splitDelta_le_nextYOut_and_le_add_one ord s l
          rw [hloc, hdelta_eq j] at hb; exact Int.toNat_of_nonneg (by omega)
        have h2 :
            ∑ l ∈ s.tokensAt j, ((s.yOut l - M).toNat : ℤ) =
              ∑ l ∈ s.tokensAt j, (s.yOut l - M) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hb := hout j l hl; rw [hdelta_eq j] at hb; exact Int.toNat_of_nonneg (by omega)
        rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_out]
      exact_mod_cast hcast
    · have h1 : ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
        have hb := splitDelta_le_nextYOut_and_le_add_one ord s l
        rw [hloc, hdelta_eq j] at hb; exact Int.toNat_eq_zero.mpr (by omega)
      have h2 : ∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hb := hout j l hl; rw [hdelta_eq j] at hb; exact Int.toNat_eq_zero.mpr (by omega)
      rw [h1, h2]
  · simp only [stepState_yOut]
    rw [sum_univ_eq_sum_tokensAt s (fun l ↦ (M - s.nextYOut ord l).toNat),
      sum_univ_eq_sum_tokensAt s (fun l ↦ (M - s.yOut l).toNat)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcons := splitDelta_add_sum_nextYOut_eq_massY ord s j
    rw [AlgState.massY_def, hdelta_eq j] at hcons
    have hsum_out : ∑ l ∈ s.tokensAt j, s.nextYOut ord l = ∑ l ∈ s.tokensAt j, s.yOut l := by
      linarith
    rcases le_or_gt M (s.yIns j) with hM | hM
    · have h1 : ∑ l ∈ s.tokensAt j, (M - s.nextYOut ord l).toNat = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
        have hb := splitDelta_le_nextYOut_and_le_add_one ord s l
        rw [hloc, hdelta_eq j] at hb; exact Int.toNat_eq_zero.mpr (by omega)
      have h2 : ∑ l ∈ s.tokensAt j, (M - s.yOut l).toNat = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hb := hout j l hl; rw [hdelta_eq j] at hb; exact Int.toNat_eq_zero.mpr (by omega)
      rw [h1, h2]
    · have hcast :
          ((∑ l ∈ s.tokensAt j, (M - s.nextYOut ord l).toNat : ℕ) : ℤ) =
            ((∑ l ∈ s.tokensAt j, (M - s.yOut l).toNat : ℕ) : ℤ) := by
        push_cast
        have h1 :
            ∑ l ∈ s.tokensAt j, ((M - s.nextYOut ord l).toNat : ℤ) =
              ∑ l ∈ s.tokensAt j, (M - s.nextYOut ord l) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
          have hb := splitDelta_le_nextYOut_and_le_add_one ord s l
          rw [hloc, hdelta_eq j] at hb; exact Int.toNat_of_nonneg (by omega)
        have h2 :
            ∑ l ∈ s.tokensAt j, ((M - s.yOut l).toNat : ℤ) =
              ∑ l ∈ s.tokensAt j, (M - s.yOut l) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hb := hout j l hl; rw [hdelta_eq j] at hb; exact Int.toNat_of_nonneg (by omega)
        rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_out]
      exact_mod_cast hcast

private lemma neg_sq_le_and_le_sq (x : ℤ) : -(x ^ 2) ≤ x ∧ x ≤ x ^ 2 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact ⟨by nlinarith, by nlinarith⟩
  · simp
  · exact ⟨by nlinarith, by nlinarith⟩

/-- For every state `s : AlgState V`, `- tokenSqSum s ≤ stationarySum s ∧
stationarySum s ≤ tokenSqSum s`. -/
theorem neg_tokenSqSum_le_stationarySum_and_le (s : AlgState V) :
    -tokenSqSum s ≤ stationarySum s ∧ stationarySum s ≤ tokenSqSum s := by
  rw [tokenSqSum_def, stationarySum_def]
  have h1 : ∑ j : V, -(s.yIns j ^ 2) ≤ ∑ j : V, s.yIns j :=
    Finset.sum_le_sum fun j _ ↦ (neg_sq_le_and_le_sq (s.yIns j)).1
  have h2 : ∑ j : V, s.yIns j ≤ ∑ j : V, s.yIns j ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ (neg_sq_le_and_le_sq (s.yIns j)).2
  have h3 : 0 ≤ ∑ l : V, s.yOut l ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Finset.sum_neg_distrib] at h1
  exact ⟨by linarith, by linarith⟩

/-- Combined `ℕ`-valued lexicographic state potential $\Psi(y_0, s)$ combining the quadratic token
sum `tokenSqSum s` and the stationary token sum `stationarySum s`:
`((2 * B + 1) * tokenSqSum s + (stationarySum s + B)).toNat` where
`B = tokenSqSum (initState y₀)`. -/
def statePotential (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  ((2 * tokenSqSum (initState y₀) + 1) * tokenSqSum s +
    (stationarySum s + tokenSqSum (initState y₀))).toNat

/-- Definitional unfolding of `statePotential`. -/
lemma statePotential_def (y₀ : V → ℤ) (s : AlgState V) :
    statePotential y₀ s =
      ((2 * tokenSqSum (initState y₀) + 1) * tokenSqSum s +
        (stationarySum s + tokenSqSum (initState y₀))).toNat := by rfl

/-- When `tokenSqSum s ≤ tokenSqSum (initState y₀)`, the integer argument of `statePotential y₀ s`
is non-negative and `(statePotential y₀ s : ℤ)` equals that integer potential. -/
theorem natCast_statePotential_eq {y₀ : V → ℤ} {s : AlgState V}
    (hB : tokenSqSum s ≤ tokenSqSum (initState y₀)) :
    (statePotential y₀ s : ℤ) =
      (2 * tokenSqSum (initState y₀) + 1) * tokenSqSum s +
        (stationarySum s + tokenSqSum (initState y₀)) := by
  rw [statePotential_def, Int.toNat_of_nonneg]
  have hsq_nonneg := tokenSqSum_nonneg s
  have hB_nonneg := tokenSqSum_nonneg (initState y₀)
  have hstat := (neg_tokenSqSum_le_stationarySum_and_le s).1
  nlinarith

/-- One-step monotonicity of `statePotential y₀` whenever
`tokenSqSum s ≤ tokenSqSum (initState y₀)`:
- `statePotential y₀ (s.stepState ord σ) ≤ statePotential y₀ s`,
- if `tokenSqSum (s.stepState ord σ) < tokenSqSum s`, then
  `statePotential y₀ (s.stepState ord σ) + 1 ≤ statePotential y₀ s`, and
- if `statePotential y₀ (s.stepState ord σ) = statePotential y₀ s`, then both `tokenSqSum` and
  `stationarySum` are preserved. -/
theorem statePotential_stepState_le (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (hB : tokenSqSum s ≤ tokenSqSum (initState y₀)) (σ : V → V) :
    statePotential y₀ (s.stepState ord σ) ≤ statePotential y₀ s ∧
      (tokenSqSum (s.stepState ord σ) < tokenSqSum s →
        statePotential y₀ (s.stepState ord σ) + 1 ≤ statePotential y₀ s) ∧
        (statePotential y₀ (s.stepState ord σ) = statePotential y₀ s →
          tokenSqSum (s.stepState ord σ) = tokenSqSum s ∧
            stationarySum (s.stepState ord σ) = stationarySum s) := by
  set s' := s.stepState ord σ
  set B := tokenSqSum (initState y₀)
  have hsq_le : tokenSqSum s' ≤ tokenSqSum s := tokenSqSum_stepState_le ord s σ
  have hB' : tokenSqSum s' ≤ B := hsq_le.trans hB
  have hcast_s := natCast_statePotential_eq hB
  have hcast_s' := natCast_statePotential_eq hB'
  have hstat_s := neg_tokenSqSum_le_stationarySum_and_le s
  have hstat_s' := neg_tokenSqSum_le_stationarySum_and_le s'
  have hB_nonneg := tokenSqSum_nonneg (initState y₀)
  rcases lt_or_eq_of_le hsq_le with hsq_lt | hsq_eq
  · have hdiff : (statePotential y₀ s' : ℤ) + 1 ≤ (statePotential y₀ s : ℤ) := by
      rw [hcast_s', hcast_s]
      have h1 : 1 ≤ tokenSqSum s - tokenSqSum s' := by omega
      have h2 : (2 * B + 1) * 1 ≤ (2 * B + 1) * (tokenSqSum s - tokenSqSum s') :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
    have hlt_nat : statePotential y₀ s' + 1 ≤ statePotential y₀ s := by exact_mod_cast hdiff
    exact ⟨by omega, fun _ ↦ hlt_nat, fun hEq ↦ by omega⟩
  · have hstat_le : stationarySum s' ≤ stationarySum s :=
      (stationarySum_stepState_le_of_tokenSqSum_eq ord s σ hsq_eq).2.2
    have hdiff : (statePotential y₀ s' : ℤ) ≤ (statePotential y₀ s : ℤ) := by
      rw [hcast_s', hcast_s, hsq_eq]; linarith
    have hle_nat : statePotential y₀ s' ≤ statePotential y₀ s := by exact_mod_cast hdiff
    refine ⟨hle_nat, fun hlt ↦ (ne_of_lt hlt hsq_eq).elim, fun hEq ↦ ⟨hsq_eq, ?_⟩⟩
    have hEq_int : (statePotential y₀ s' : ℤ) = (statePotential y₀ s : ℤ) := by exact_mod_cast hEq
    rw [hcast_s', hcast_s, hsq_eq] at hEq_int
    linarith

/-- Multi-step monotonicity of `statePotential y₀` along `runStepsFrom`: whenever
`tokenSqSum s ≤ tokenSqSum (initState y₀)`, `statePotential y₀ (runStepsFrom ord s ω k) ≤
statePotential y₀ s`, and if equality holds then `yIns` and all moving-token threshold excess and
deficit sums are preserved across the `k` steps. -/
theorem statePotential_runStepsFrom_le (ord : V ≃ Fin (Fintype.card V)) {y₀ : V → ℤ}
    {s : AlgState V} (hB : tokenSqSum s ≤ tokenSqSum (initState y₀)) (ω : ℕ → V → V) (k : ℕ) :
    statePotential y₀ (runStepsFrom ord s ω k) ≤ statePotential y₀ s ∧
      (statePotential y₀ (runStepsFrom ord s ω k) = statePotential y₀ s →
        (runStepsFrom ord s ω k).yIns = s.yIns ∧
          (∀ M : ℤ,
            ∑ l : V, ((runStepsFrom ord s ω k).yOut l - M).toNat =
              ∑ l : V, (s.yOut l - M).toNat) ∧
            (∀ M : ℤ,
              ∑ l : V, (M - (runStepsFrom ord s ω k).yOut l).toNat =
                ∑ l : V, (M - s.yOut l).toNat)) := by
  induction k with
  | zero => exact ⟨le_rfl, fun _ ↦ ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  | succ k ih =>
    have hBk : tokenSqSum (runStepsFrom ord s ω k) ≤ tokenSqSum (initState y₀) :=
      (tokenSqSum_runStepsFrom_le ord s ω k).trans hB
    have hstep := statePotential_stepState_le ord hBk (ω k)
    rw [runStepsFrom_succ]
    refine ⟨hstep.1.trans ih.1, fun hEq ↦ ?_⟩
    have h1 := hstep.1
    have h2 := ih.1
    have hEq_step :
        statePotential y₀ ((runStepsFrom ord s ω k).stepState ord (ω k)) =
          statePotential y₀ (runStepsFrom ord s ω k) := by omega
    have hEq_k : statePotential y₀ (runStepsFrom ord s ω k) = statePotential y₀ s := by omega
    rcases hstep.2.2 hEq_step with ⟨hsq_eq, hstat_eq⟩
    rcases
      stepState_yIns_eq_and_yOut_excess_deficit_eq_of_tokenSqSum_eq_and_stationarySum_eq
        ord (runStepsFrom ord s ω k) (ω k) hsq_eq hstat_eq with ⟨hyins1, hex1, hdef1⟩
    rcases ih.2 hEq_k with ⟨hyins0, hex0, hdef0⟩
    exact ⟨hyins1.trans hyins0, fun M ↦ (hex1 M).trans (hex0 M), fun M ↦ (hdef1 M).trans (hdef0 M)⟩

/-- Multi-step monotonicity of `statePotential y₀` along `runSteps`. -/
theorem statePotential_runSteps_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    statePotential y₀ (runSteps ord y₀ ω k₂) ≤ statePotential y₀ (runSteps ord y₀ ω k₁) := by
  have hEq : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_of_le hk).symm
  rw [hEq, runSteps_add]
  exact (statePotential_runStepsFrom_le ord (tokenSqSum_runSteps_le ord y₀ ω k₁)
    (fun t ↦ ω (k₁ + t)) (k₂ - k₁)).1

/-- **Target-node strict potential decrease for any non-absorbing state**: if `s` is a
mass-conserving algorithm state with `tokenSqSum s ≤ tokenSqSum (initState y₀)` and
`¬ IsAbsorbingConsensus y₀ s`, then there exists a target node `j : V` such that for any step
sequence `ω : ℕ → V → V`, horizon `W : ℕ`, and next routing map `σ : V → V`, whenever all moving
tokens are located at node `j` at step `W` (`∀ m : V, (runStepsFrom ord s ω W).loc m = j`), the
potential strictly decreases by at least `1`:
`statePotential y₀ ((runStepsFrom ord s ω W).stepState ord σ) + 1 ≤ statePotential y₀ s`. -/
theorem exists_target_node_of_not_isAbsorbingConsensus (ord : V ≃ Fin (Fintype.card V))
    {y₀ : V → ℤ} {s : AlgState V} (hcons : ConservesInitialMass y₀ s)
    (hB : tokenSqSum s ≤ tokenSqSum (initState y₀)) (hnot : ¬ IsAbsorbingConsensus y₀ s) :
    ∃ j : V,
      ∀ (ω : ℕ → V → V) (W : ℕ) (σ : V → V),
        (∀ m : V, (runStepsFrom ord s ω W).loc m = j) →
          statePotential y₀ ((runStepsFrom ord s ω W).stepState ord σ) + 1 ≤
            statePotential y₀ s := by
  have hex_bad : ∃ j l : V, s.yOut l < s.yIns j ∨ s.yIns j + 1 < s.yOut l := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hcons, fun j l ↦ ⟨(hno j l).1, (hno j l).2⟩⟩
  obtain ⟨j, l₀, hbad⟩ := hex_bad
  refine ⟨j, fun ω W σ hloc ↦ ?_⟩
  set sW := runStepsFrom ord s ω W
  set s' := sW.stepState ord σ
  have hBW : tokenSqSum sW ≤ tokenSqSum (initState y₀) :=
    (tokenSqSum_runStepsFrom_le ord s ω W).trans hB
  have hW := statePotential_runStepsFrom_le ord hB ω W
  have hstep := statePotential_stepState_le ord hBW σ
  rcases lt_or_eq_of_le hW.1 with hlt | hEq
  · exact le_trans (Nat.add_le_add_right hstep.1 1) hlt
  · rcases hW.2 hEq with ⟨hyins_eq, hex_eq, hdef_eq⟩
    have hyins_j : sW.yIns j = s.yIns j := congrFun hyins_eq j
    have hex_m : ∃ m : V, sW.yOut m < sW.yIns j ∨ sW.yIns j + 1 < sW.yOut m := by
      rcases hbad with hlt0 | hgt0
      · have hpos : 0 < ∑ m : V, (s.yIns j - sW.yOut m).toNat := by
          rw [hdef_eq (s.yIns j)]
          have h1 : 1 ≤ (s.yIns j - s.yOut l₀).toNat := by omega
          have h2 : (s.yIns j - s.yOut l₀).toNat ≤ ∑ m : V, (s.yIns j - s.yOut m).toNat :=
            Finset.single_le_sum (f := fun m ↦ (s.yIns j - s.yOut m).toNat)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l₀)
          omega
        obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        exact ⟨m, .inl (by omega)⟩
      · have hpos : 0 < ∑ m : V, (sW.yOut m - (s.yIns j + 1)).toNat := by
          rw [hex_eq (s.yIns j + 1)]
          have h1 : 1 ≤ (s.yOut l₀ - (s.yIns j + 1)).toNat := by omega
          have h2 :
              (s.yOut l₀ - (s.yIns j + 1)).toNat ≤
                ∑ m : V, (s.yOut m - (s.yIns j + 1)).toNat :=
            Finset.single_le_sum (f := fun m ↦ (s.yOut m - (s.yIns j + 1)).toNat)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l₀)
          omega
        obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        exact ⟨m, .inr (by omega)⟩
    obtain ⟨m, hm_bad⟩ := hex_m
    have hm_tok : m ∈ sW.tokensAt j := AlgState.mem_tokensAt_iff.mpr (hloc m)
    rcases lt_or_eq_of_le (tokenSqSum_stepState_le ord sW σ) with hsq_lt | hsq_eq
    · exact hEq ▸ hstep.2.1 hsq_lt
    · rcases stationarySum_stepState_le_of_tokenSqSum_eq ord sW σ hsq_eq with ⟨hinsW, houtW, _⟩
      have hj_ins := hinsW j
      have hm_out := houtW j m hm_tok
      have hj_gt : sW.splitDelta j < sW.yIns j := by omega
      have hstat_lt : stationarySum s' < stationarySum sW := by
        rw [stationarySum_def, stationarySum_def]
        refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · simp only [s', stepState_yIns]; rcases hinsW u with h | h <;> omega
        · simp only [s', stepState_yIns]; exact hj_gt
      have hBW' : tokenSqSum s' ≤ tokenSqSum (initState y₀) :=
        (tokenSqSum_stepState_le ord sW σ).trans hBW
      have hcW := natCast_statePotential_eq hBW
      have hc' := natCast_statePotential_eq hBW'
      have hdiff_int : (statePotential y₀ s' : ℤ) + 1 ≤ (statePotential y₀ sW : ℤ) := by
        rw [hc', hcW, hsq_eq]; linarith
      have hdiff_nat : statePotential y₀ s' + 1 ≤ statePotential y₀ sW := by
        exact_mod_cast hdiff_int
      exact hEq ▸ hdiff_nat

end AbsorbingConsensusAndPotential

end Papers.arxiv_2103_05172
