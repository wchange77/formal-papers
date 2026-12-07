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

public import Papers.arxiv_2103_05172.Markov

/-!
# Finite-Horizon Concatenation and Multi-Phase Potential Absorption

This module formalizes finite-horizon transition-table concatenation and the general multi-phase
potential absorption theorem on `trajectoryMeasure` for the mass-splitting quantized consensus
algorithms (Algorithms 1 and 2) from Rikos, Hadjicostis, and Johansson (*Fast Quantized Average
Consensus over Static and Dynamic Directed Graphs*, arXiv:2103.05172v1):

1. **Finite-horizon table concatenation (`concatFinTables`)**:
   - Concatenation `concatFinTables` of `Fin K₁ → α` and `Fin K₂ → α` into `Fin (K₁ + K₂) → α`,
     with equivalence `concatFinTablesEquiv` and double-sum reindexing `sum_concatFinTables`.
   - Semigroup identity `runFinSteps_concatFinTables` for `runFinSteps` and product factorization
     `finStepsProb_concatFinTables` for `finStepsProb`.
2. **Block, multi-block, and multi-stage potential descent bounds**:
   - Single `(W + 1)`-step block potential descent lower bound `le_sum_finStepsProb_block_descent`
     and complementary non-descent upper bound `sum_finStepsProb_block_no_descent_le`.
   - Multi-block exponential failure decay `sum_finStepsProb_multiBlock_no_descent_le` and
     single-stage progress bound `one_sub_pow_le_sum_finStepsProb_stage_progress` across `τ`
     consecutive blocks.
   - Multi-stage cumulative progress `pow_one_sub_pow_le_sum_finStepsProb_multiStage_progress` and
     strict-bound absorption `pow_one_sub_pow_le_sum_finStepsProb_absorb` when `Ψ s < M`.
3. **Infinite-horizon trajectory measure absorption**:
   - Permanent tail absorption `absorb_runTrajectory_of_le` and event identity
     `setOf_forall_ge_absorb_runTrajectory_eq`.
   - Quantitative horizon bound `pow_one_sub_le_trajectoryMeasure_absorb` and existential
     convergence theorem `exists_trajectoryMeasure_absorb_ge_pow` showing that under `Ψ s₀ < M`,
     for every `0 < ε < 1`, there exists `k₀ : ℕ` from which `Absorb` holds permanently with
     probability at least `(1 - ε) ^ M`.

## Main declarations

- `Papers.arxiv_2103_05172.concatFinTables`, `Papers.arxiv_2103_05172.concatFinTablesEquiv`,
  `Papers.arxiv_2103_05172.sum_concatFinTables`,
  `Papers.arxiv_2103_05172.runFinSteps_concatFinTables`,
  `Papers.arxiv_2103_05172.finStepsProb_concatFinTables`
- `Papers.arxiv_2103_05172.le_sum_finStepsProb_block_descent`,
  `Papers.arxiv_2103_05172.sum_finStepsProb_block_no_descent_le`,
  `Papers.arxiv_2103_05172.sum_finStepsProb_multiBlock_no_descent_le`,
  `Papers.arxiv_2103_05172.one_sub_pow_le_sum_finStepsProb_stage_progress`
- `Papers.arxiv_2103_05172.pow_one_sub_pow_le_sum_finStepsProb_multiStage_progress`,
  `Papers.arxiv_2103_05172.pow_one_sub_pow_le_sum_finStepsProb_absorb`,
  `Papers.arxiv_2103_05172.pow_one_sub_le_trajectoryMeasure_absorb`,
  `Papers.arxiv_2103_05172.exists_trajectoryMeasure_absorb_ge_pow`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Sections 4.1 and 5.1 (``,
    ``, multi-window failure decay eq. (13)
    ``, eq. (14) ``, and
    multi-stage absorption for Theorems 1 and 2): `le_sum_finStepsProb_block_descent`,
    `sum_finStepsProb_block_no_descent_le`, `sum_finStepsProb_multiBlock_no_descent_le`,
    `pow_one_sub_pow_le_sum_finStepsProb_multiStage_progress`,
    `pow_one_sub_pow_le_sum_finStepsProb_absorb`, `pow_one_sub_le_trajectoryMeasure_absorb`,
    `exists_trajectoryMeasure_absorb_ge_pow`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2103_05172

section MultiPhaseAbsorption
variable {V : Type*} [Fintype V]

/-- Concatenation of a `K₁`-step table sequence `η₁ : Fin K₁ → α` and a `K₂`-step table sequence
`η₂ : Fin K₂ → α` into a `(K₁ + K₂)`-step sequence `Fin (K₁ + K₂) → α`. -/
def concatFinTables {α : Type*} {K₁ K₂ : ℕ} (η₁ : Fin K₁ → α) (η₂ : Fin K₂ → α) :
    Fin (K₁ + K₂) → α :=
  fun i ↦ if h : i.1 < K₁ then η₁ ⟨i.1, h⟩ else η₂ ⟨i.1 - K₁, by omega⟩

/-- Definitional unfolding of `concatFinTables`. -/
lemma concatFinTables_def {α : Type*} {K₁ K₂ : ℕ} (η₁ : Fin K₁ → α) (η₂ : Fin K₂ → α) :
    concatFinTables η₁ η₂ =
      fun i ↦ if h : i.1 < K₁ then η₁ ⟨i.1, h⟩ else η₂ ⟨i.1 - K₁, by omega⟩ := by rfl

/-- Equivalence between `(Fin K₁ → α) × (Fin K₂ → α)` and `Fin (K₁ + K₂) → α` induced by
`concatFinTables`. -/
def concatFinTablesEquiv (K₁ K₂ : ℕ) (α : Type*) :
    ((Fin K₁ → α) × (Fin K₂ → α)) ≃ (Fin (K₁ + K₂) → α) where
  toFun p := concatFinTables p.1 p.2
  invFun η := (fun i : Fin K₁ ↦ η ⟨i.1, by omega⟩, fun j : Fin K₂ ↦ η ⟨K₁ + j.1, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext i
    · simp [concatFinTables, i.2]
    · have hnot : ¬ (K₁ + i.1 < K₁) := by omega
      simp [concatFinTables, hnot]
  right_inv η := by
    ext i
    dsimp only [concatFinTables]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega

/-- Reindexing a sum over `Fin (K₁ + K₂) → StepTable V` as a double sum over `Fin K₁ → StepTable V`
and `Fin K₂ → StepTable V` via `concatFinTables`. -/
theorem sum_concatFinTables [DecidableEq V] {M : Type*} [AddCommMonoid M] (K₁ K₂ : ℕ)
    (F : (Fin (K₁ + K₂) → StepTable V) → M) :
    (∑ η : (Fin (K₁ + K₂) → StepTable V), F η) =
      ∑ η₁ : (Fin K₁ → StepTable V), ∑ η₂ : (Fin K₂ → StepTable V),
        F (concatFinTables η₁ η₂) := by
  rw [← (concatFinTablesEquiv K₁ K₂ (StepTable V)).sum_comp, Fintype.sum_prod_type]; rfl

/-- Semigroup property of `runFinSteps` under `concatFinTables`: running `K₁ + K₂` steps with
`concatFinTables η₁ η₂` from `s` equals running `K₂` steps with `η₂` from
`runFinSteps ord s K₁ η₁`. -/
theorem runFinSteps_concatFinTables (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    {K₁ K₂ : ℕ} (η₁ : Fin K₁ → StepTable V) (η₂ : Fin K₂ → StepTable V) :
    runFinSteps ord s (K₁ + K₂) (concatFinTables η₁ η₂) =
      runFinSteps ord (runFinSteps ord s K₁ η₁) K₂ η₂ := by
  induction K₂ with
  | zero =>
    have hEq : concatFinTables η₁ η₂ = η₁ := by
      ext i l u; dsimp only [concatFinTables]; split_ifs with h
      · rfl
      · exact (h i.2).elim
    rw [runFinSteps_zero, hEq]; rfl
  | succ K₂ ih =>
    have hcast :
        (fun i : Fin (K₁ + K₂) ↦ (concatFinTables η₁ η₂) i.castSucc) =
          concatFinTables η₁ (fun j : Fin K₂ ↦ η₂ j.castSucc) := by rfl
    have hlast : (concatFinTables η₁ η₂) (Fin.last (K₁ + K₂)) = η₂ (Fin.last K₂) := by
      have hnot : ¬ (K₁ + K₂ < K₁) := by omega
      simp [concatFinTables, Fin.last, hnot]
    change runFinSteps ord s ((K₁ + K₂) + 1) (@concatFinTables _ K₁ (K₂ + 1) η₁ η₂) =
      runFinSteps ord (runFinSteps ord s K₁ η₁) (K₂ + 1) η₂
    rw [runFinSteps_succ, hcast, hlast, ih, ← runFinSteps_succ]

/-- Multiplicativity of `finStepsProb` under `concatFinTables`. -/
theorem finStepsProb_concatFinTables (G : ℕ → Digraph V) (k₀ : ℕ) {K₁ K₂ : ℕ}
    (η₁ : Fin K₁ → StepTable V) (η₂ : Fin K₂ → StepTable V) :
    finStepsProb G k₀ (K₁ + K₂) (concatFinTables η₁ η₂) =
      finStepsProb G k₀ K₁ η₁ * finStepsProb G (k₀ + K₁) K₂ η₂ := by
  induction K₂ with
  | zero =>
    have hEq : concatFinTables η₁ η₂ = η₁ := by
      ext i l u; dsimp only [concatFinTables]; split_ifs with h
      · rfl
      · exact (h i.2).elim
    rw [finStepsProb_zero, mul_one, hEq]; rfl
  | succ K₂ ih =>
    have hcast :
        (fun i : Fin (K₁ + K₂) ↦ (concatFinTables η₁ η₂) i.castSucc) =
          concatFinTables η₁ (fun j : Fin K₂ ↦ η₂ j.castSucc) := by rfl
    have hlast : (concatFinTables η₁ η₂) (Fin.last (K₁ + K₂)) = η₂ (Fin.last K₂) := by
      have hnot : ¬ (K₁ + K₂ < K₁) := by omega
      simp [concatFinTables, Fin.last, hnot]
    change finStepsProb G k₀ ((K₁ + K₂) + 1) (@concatFinTables _ K₁ (K₂ + 1) η₁ η₂) =
      finStepsProb G k₀ K₁ η₁ * finStepsProb G (k₀ + K₁) (K₂ + 1) η₂
    rw [finStepsProb_succ, hcast, hlast, ih, finStepsProb_succ,
      Nat.add_assoc k₀ K₁ K₂, mul_assoc]

/-- Horizon congruence for state-event probability sums over `Fin K → StepTable V`. -/
theorem sum_finStepsProb_congr [DecidableEq V] (ord : V ≃ Fin (Fintype.card V))
    (G : ℕ → Digraph V) (k₀ : ℕ) (s : AlgState V) {K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (P : AlgState V → Prop) [DecidablePred P] :
    (∑ η : (Fin K₁ → StepTable V),
      if P (runFinSteps ord s K₁ η) then finStepsProb G k₀ K₁ η else 0) =
    (∑ η : (Fin K₂ → StepTable V),
      if P (runFinSteps ord s K₂ η) then finStepsProb G k₀ K₂ η else 0) := by
  subst hK; rfl

/-- Any 1-step invariant `Inv : AlgState V → Prop` (`∀ s σ, Inv s → Inv (s.stepState ord σ)`) is
preserved along `runFinSteps ord s K η`. -/
theorem inv_runFinSteps (ord : V ≃ Fin (Fintype.card V)) {Inv : AlgState V → Prop}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ)) {s : AlgState V} (hs : Inv s)
    (K : ℕ) (η : Fin K → StepTable V) :
    Inv (runFinSteps ord s K η) := by
  induction K with
  | zero => rw [runFinSteps_zero]; exact hs
  | succ K ih => rw [runFinSteps_succ]; exact hInv _ _ (ih _)

/-- Any 1-step monotone potential `Ψ : AlgState V → ℕ`
(`∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s`) is non-increasing along `runFinSteps ord s K η`
from any state `s` satisfying `Inv s`. -/
theorem potential_runFinSteps_le (ord : V ≃ Fin (Fintype.card V)) {Inv : AlgState V → Prop}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ)) {Ψ : AlgState V → ℕ}
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) {s : AlgState V} (hs : Inv s)
    (K : ℕ) (η : Fin K → StepTable V) :
    Ψ (runFinSteps ord s K η) ≤ Ψ s := by
  induction K with
  | zero => rw [runFinSteps_zero]
  | succ K ih =>
    rw [runFinSteps_succ]
    exact (hΨ _ _ (inv_runFinSteps ord hInv hs K _)).trans (ih _)

/-- Single `(W + 1)`-step block potential descent lower bound: if from state `s` all tokens
gathering at target node `j` at step `W` guarantees a potential drop `Ψ + 1 ≤ Ψ s` at step `W + 1`,
and each single token reaches `j` in `W` steps from time `k₀` with probability at least `p ≥ 0`,
then the `(W + 1)`-step potential drop event has probability at least `p ^ Fintype.card V`. -/
theorem le_sum_finStepsProb_block_descent [DecidableEq V] (ord : V ≃ Fin (Fintype.card V))
    {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless) {Ψ : AlgState V → ℕ} (k₀ W : ℕ)
    (s : AlgState V) {j : V}
    (hdrop : ∀ (η₀ : Fin W → StepTable V) (ξ : StepTable V),
      (∀ l : V, (runFinSteps ord s W η₀).loc l = j) →
        Ψ ((runFinSteps ord s W η₀).stepState ord
          (fun l ↦ ξ l ((runFinSteps ord s W η₀).loc l))) + 1 ≤ Ψ s)
    {p : ℝ} (hp₀ : 0 ≤ p)
    (hp : ∀ u : V, p ≤ matrixSeqProd (dynTransitionMatrix G) k₀ W j u) :
    p ^ Fintype.card V ≤
      ∑ η : (Fin (W + 1) → StepTable V),
        if Ψ (runFinSteps ord s (W + 1) η) + 1 ≤ Ψ s then finStepsProb G k₀ (W + 1) η
        else 0 := by
  rw [sum_finSteps_succ W]
  calc p ^ Fintype.card V
    _ ≤ (∑ η₀ : (Fin W → StepTable V),
          if (∀ l : V, (runFinSteps ord s W η₀).loc l = j) then finStepsProb G k₀ W η₀ else 0) *
          (∑ ξ : StepTable V, stepTableProb (G (k₀ + W)) ξ) := by
      rw [sum_stepTableProb (hG (k₀ + W)), mul_one]
      exact le_sum_finStepsProb_all_at ord hG k₀ W s j hp₀ hp
    _ = ∑ η₀ : (Fin W → StepTable V), ∑ ξ : StepTable V,
          if (∀ l : V, (runFinSteps ord s W η₀).loc l = j) then
            finStepsProb G k₀ (W + 1) (snocFinTables η₀ ξ)
          else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [finStepsProb_snocFinTables]; split_ifs <;> ring
    _ ≤ ∑ η₀ : (Fin W → StepTable V), ∑ ξ : StepTable V,
          if Ψ (runFinSteps ord s (W + 1) (snocFinTables η₀ ξ)) + 1 ≤ Ψ s then
            finStepsProb G k₀ (W + 1) (snocFinTables η₀ ξ)
          else 0 := by
      refine Finset.sum_le_sum fun η₀ _ ↦ Finset.sum_le_sum fun ξ _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · have h2' : Ψ (runFinSteps ord s (W + 1) (snocFinTables η₀ ξ)) + 1 ≤ Ψ s := by
          rw [runFinSteps_snocFinTables]
          exact hdrop η₀ ξ h1
        exact (h2 h2').elim
      · exact finStepsProb_nonneg G k₀ (W + 1) (snocFinTables η₀ ξ)
      · exact le_rfl

/-- Single `(W + 1)`-step block non-descent upper bound: under the hypotheses of
`le_sum_finStepsProb_block_descent`, the complementary probability that
`¬ Absorb (runFinSteps ord s (W + 1) η) ∧ Ψ (runFinSteps ord s (W + 1) η) = Ψ s` is at most
`1 - p ^ Fintype.card V`. -/
theorem sum_finStepsProb_block_no_descent_le [DecidableEq V] (ord : V ≃ Fin (Fintype.card V))
    {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless) {Absorb : AlgState V → Prop}
    [DecidablePred Absorb] {Ψ : AlgState V → ℕ} (k₀ W : ℕ) (s : AlgState V) {j : V}
    (hdrop : ∀ (η₀ : Fin W → StepTable V) (ξ : StepTable V),
      (∀ l : V, (runFinSteps ord s W η₀).loc l = j) →
        Ψ ((runFinSteps ord s W η₀).stepState ord
          (fun l ↦ ξ l ((runFinSteps ord s W η₀).loc l))) + 1 ≤ Ψ s)
    {p : ℝ} (hp₀ : 0 ≤ p)
    (hp : ∀ u : V, p ≤ matrixSeqProd (dynTransitionMatrix G) k₀ W j u) :
    (∑ η : (Fin (W + 1) → StepTable V),
      if ¬ Absorb (runFinSteps ord s (W + 1) η) ∧ Ψ (runFinSteps ord s (W + 1) η) = Ψ s then
        finStepsProb G k₀ (W + 1) η
      else 0) ≤
      1 - p ^ Fintype.card V := by
  have hsum1 :
      (∑ η : (Fin (W + 1) → StepTable V),
        if Ψ (runFinSteps ord s (W + 1) η) + 1 ≤ Ψ s then finStepsProb G k₀ (W + 1) η else 0) +
      (∑ η : (Fin (W + 1) → StepTable V),
        if ¬ (Ψ (runFinSteps ord s (W + 1) η) + 1 ≤ Ψ s) then finStepsProb G k₀ (W + 1) η
        else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_finStepsProb hG k₀ (W + 1)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    split_ifs <;> ring
  have hle_comp :
      (∑ η : (Fin (W + 1) → StepTable V),
        if ¬ Absorb (runFinSteps ord s (W + 1) η) ∧ Ψ (runFinSteps ord s (W + 1) η) = Ψ s then
          finStepsProb G k₀ (W + 1) η
        else 0) ≤
      (∑ η : (Fin (W + 1) → StepTable V),
        if ¬ (Ψ (runFinSteps ord s (W + 1) η) + 1 ≤ Ψ s) then finStepsProb G k₀ (W + 1) η
        else 0) := by
    refine Finset.sum_le_sum fun η _ ↦ ?_
    split_ifs with h1 h2
    · omega
    · exact le_rfl
    · exact le_rfl
    · exact finStepsProb_nonneg G k₀ (W + 1) η
  linarith [le_sum_finStepsProb_block_descent ord hG k₀ W s hdrop hp₀ hp]

/-- Multi-block exponential failure decay: across `τ` consecutive `B`-step blocks starting at time
`b₀ * B` from any state `s` with `Inv s`, if each single block from any non-absorbed state `s'`
satisfying `Inv s'` has non-descent probability at most `1 - q` (with `0 ≤ 1 - q`), then the
probability that `runFinSteps ord s (τ * B) η` has neither absorbed nor decreased `Ψ` is at most
`(1 - q) ^ τ`. -/
theorem sum_finStepsProb_multiBlock_no_descent_le [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless)
    {Inv Absorb : AlgState V → Prop} [DecidablePred Absorb] {Ψ : AlgState V → ℕ}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ))
    (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) (B : ℕ) {q : ℝ} (hq : q ≤ 1)
    (hblock : ∀ (b : ℕ) (s' : AlgState V), Inv s' → ¬ Absorb s' →
      (∑ η : (Fin B → StepTable V),
        if ¬ Absorb (runFinSteps ord s' B η) ∧ Ψ (runFinSteps ord s' B η) = Ψ s' then
          finStepsProb G (b * B) B η
        else 0) ≤ 1 - q)
    (b₀ τ : ℕ) {s : AlgState V} (hs : Inv s) :
    (∑ η : (Fin (τ * B) → StepTable V),
      if ¬ Absorb (runFinSteps ord s (τ * B) η) ∧ Ψ (runFinSteps ord s (τ * B) η) = Ψ s then
        finStepsProb G (b₀ * B) (τ * B) η
      else 0) ≤
      (1 - q) ^ τ := by
  induction τ with
  | zero =>
    rw [pow_zero, ← sum_finStepsProb hG (b₀ * B) (0 * B)]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact finStepsProb_nonneg G (b₀ * B) (0 * B) η
  | succ τ ih =>
    have htime : b₀ * B + τ * B = (b₀ + τ) * B := by ring
    rw [sum_finStepsProb_congr ord G (b₀ * B) s (Nat.succ_mul τ B)
      (fun s' ↦ ¬ Absorb s' ∧ Ψ s' = Ψ s)]
    rw [sum_concatFinTables (τ * B) B]
    have hle_prod :
        (∑ η₁ : (Fin (τ * B) → StepTable V), ∑ η₂ : (Fin B → StepTable V),
          if ¬ Absorb (runFinSteps ord s (τ * B + B) (concatFinTables η₁ η₂)) ∧
              Ψ (runFinSteps ord s (τ * B + B) (concatFinTables η₁ η₂)) = Ψ s then
            finStepsProb G (b₀ * B) (τ * B + B) (concatFinTables η₁ η₂)
          else 0) ≤
        ∑ η₁ : (Fin (τ * B) → StepTable V),
          (if ¬ Absorb (runFinSteps ord s (τ * B) η₁) ∧
              Ψ (runFinSteps ord s (τ * B) η₁) = Ψ s then
            finStepsProb G (b₀ * B) (τ * B) η₁
          else 0) *
          (∑ η₂ : (Fin B → StepTable V),
            if ¬ Absorb (runFinSteps ord (runFinSteps ord s (τ * B) η₁) B η₂) ∧
                Ψ (runFinSteps ord (runFinSteps ord s (τ * B) η₁) B η₂) =
                  Ψ (runFinSteps ord s (τ * B) η₁) then
              finStepsProb G ((b₀ + τ) * B) B η₂
            else 0) := by
      refine Finset.sum_le_sum fun η₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun η₂ _ ↦ ?_
      rw [runFinSteps_concatFinTables, finStepsProb_concatFinTables, htime]
      set s₁ := runFinSteps ord s (τ * B) η₁
      set s₂ := runFinSteps ord s₁ B η₂
      have hs₁_inv : Inv s₁ := inv_runFinSteps ord hInv hs (τ * B) η₁
      have hΨ₁ : Ψ s₁ ≤ Ψ s := potential_runFinSteps_le ord hInv hΨ hs (τ * B) η₁
      have hΨ₂ : Ψ s₂ ≤ Ψ s₁ := potential_runFinSteps_le ord hInv hΨ hs₁_inv B η₂
      split_ifs with h2 h1 h12
      · exact le_rfl
      · exact (h12 ⟨h2.1, by omega⟩).elim
      · exact (h1 ⟨fun habs ↦ h2.1 (inv_runFinSteps ord hAbs habs B η₂), by omega⟩).elim
      · exact (h1 ⟨fun habs ↦ h2.1 (inv_runFinSteps ord hAbs habs B η₂), by omega⟩).elim
      · exact mul_nonneg (finStepsProb_nonneg G (b₀ * B) (τ * B) η₁)
          (finStepsProb_nonneg G ((b₀ + τ) * B) B η₂)
      · exact mul_nonneg (finStepsProb_nonneg G (b₀ * B) (τ * B) η₁) le_rfl
      · exact mul_nonneg le_rfl (finStepsProb_nonneg G ((b₀ + τ) * B) B η₂)
      · exact mul_nonneg le_rfl le_rfl
    refine hle_prod.trans ?_
    have hstep :
        (∑ η₁ : (Fin (τ * B) → StepTable V),
          (if ¬ Absorb (runFinSteps ord s (τ * B) η₁) ∧
              Ψ (runFinSteps ord s (τ * B) η₁) = Ψ s then
            finStepsProb G (b₀ * B) (τ * B) η₁
          else 0) *
          (∑ η₂ : (Fin B → StepTable V),
            if ¬ Absorb (runFinSteps ord (runFinSteps ord s (τ * B) η₁) B η₂) ∧
                Ψ (runFinSteps ord (runFinSteps ord s (τ * B) η₁) B η₂) =
                  Ψ (runFinSteps ord s (τ * B) η₁) then
              finStepsProb G ((b₀ + τ) * B) B η₂
            else 0)) ≤
        (∑ η₁ : (Fin (τ * B) → StepTable V),
          if ¬ Absorb (runFinSteps ord s (τ * B) η₁) ∧
              Ψ (runFinSteps ord s (τ * B) η₁) = Ψ s then
            finStepsProb G (b₀ * B) (τ * B) η₁
          else 0) * (1 - q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun η₁ _ ↦ ?_
      split_ifs with h1
      · exact mul_le_mul_of_nonneg_left
          (hblock (b₀ + τ) _ (inv_runFinSteps ord hInv hs (τ * B) η₁) h1.1)
          (finStepsProb_nonneg G (b₀ * B) (τ * B) η₁)
      · simp
    exact hstep.trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith))

/-- Single-stage success probability lower bound across `τ` blocks of length `B`: for any state `s`
satisfying `Inv s` (whether already absorbed or not), the probability over `η : Fin (τ * B) →
StepTable V` that `Absorb (runFinSteps ord s (τ * B) η) ∨
Ψ (runFinSteps ord s (τ * B) η) + 1 ≤ Ψ s` holds is at least `1 - (1 - q) ^ τ`. -/
theorem one_sub_pow_le_sum_finStepsProb_stage_progress [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless)
    {Inv Absorb : AlgState V → Prop} [DecidablePred Absorb] {Ψ : AlgState V → ℕ}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ))
    (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) (B : ℕ) {q : ℝ} (hq : q ≤ 1)
    (hblock : ∀ (b : ℕ) (s' : AlgState V), Inv s' → ¬ Absorb s' →
      (∑ η : (Fin B → StepTable V),
        if ¬ Absorb (runFinSteps ord s' B η) ∧ Ψ (runFinSteps ord s' B η) = Ψ s' then
          finStepsProb G (b * B) B η
        else 0) ≤ 1 - q)
    (b₀ τ : ℕ) {s : AlgState V} (hs : Inv s) :
    1 - (1 - q) ^ τ ≤
      ∑ η : (Fin (τ * B) → StepTable V),
        if Absorb (runFinSteps ord s (τ * B) η) ∨
            Ψ (runFinSteps ord s (τ * B) η) + 1 ≤ Ψ s then
          finStepsProb G (b₀ * B) (τ * B) η
        else 0 := by
  have hsum1 :
      (∑ η : (Fin (τ * B) → StepTable V),
        if Absorb (runFinSteps ord s (τ * B) η) ∨
            Ψ (runFinSteps ord s (τ * B) η) + 1 ≤ Ψ s then
          finStepsProb G (b₀ * B) (τ * B) η
        else 0) +
      (∑ η : (Fin (τ * B) → StepTable V),
        if ¬ (Absorb (runFinSteps ord s (τ * B) η) ∨
            Ψ (runFinSteps ord s (τ * B) η) + 1 ≤ Ψ s) then
          finStepsProb G (b₀ * B) (τ * B) η
        else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_finStepsProb hG (b₀ * B) (τ * B)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    split_ifs <;> ring
  have hcomp_le :
      (∑ η : (Fin (τ * B) → StepTable V),
        if ¬ (Absorb (runFinSteps ord s (τ * B) η) ∨
            Ψ (runFinSteps ord s (τ * B) η) + 1 ≤ Ψ s) then
          finStepsProb G (b₀ * B) (τ * B) η
        else 0) ≤
      (∑ η : (Fin (τ * B) → StepTable V),
        if ¬ Absorb (runFinSteps ord s (τ * B) η) ∧
            Ψ (runFinSteps ord s (τ * B) η) = Ψ s then
          finStepsProb G (b₀ * B) (τ * B) η
        else 0) := by
    refine Finset.sum_le_sum fun η _ ↦ ?_
    have hle := potential_runFinSteps_le ord hInv hΨ hs (τ * B) η
    split_ifs with h1 h2 h3
    · exact finStepsProb_nonneg G (b₀ * B) (τ * B) η
    · exact le_rfl
    · exact le_rfl
    · push Not at h1
      exact (h3 ⟨h1.1, by omega⟩).elim
  linarith [sum_finStepsProb_multiBlock_no_descent_le ord hG hInv hAbs hΨ B hq hblock b₀ τ hs]

/-- Multi-stage cumulative potential progress lower bound: across `M` consecutive stages of `τ * B`
steps each starting at time `b₀ * B` from any state `s` with `Inv s`, the probability that
`Absorb (runFinSteps ord s (M * (τ * B)) η) ∨ Ψ (runFinSteps ord s (M * (τ * B)) η) + M ≤ Ψ s`
holds is at least `(1 - (1 - q) ^ τ) ^ M`. -/
theorem pow_one_sub_pow_le_sum_finStepsProb_multiStage_progress [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless)
    {Inv Absorb : AlgState V → Prop} [DecidablePred Absorb] {Ψ : AlgState V → ℕ}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ))
    (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) (B : ℕ) {q : ℝ} (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1)
    (hblock : ∀ (b : ℕ) (s' : AlgState V), Inv s' → ¬ Absorb s' →
      (∑ η : (Fin B → StepTable V),
        if ¬ Absorb (runFinSteps ord s' B η) ∧ Ψ (runFinSteps ord s' B η) = Ψ s' then
          finStepsProb G (b * B) B η
        else 0) ≤ 1 - q)
    (b₀ τ M : ℕ) {s : AlgState V} (hs : Inv s) :
    (1 - (1 - q) ^ τ) ^ M ≤
      ∑ η : (Fin (M * (τ * B)) → StepTable V),
        if Absorb (runFinSteps ord s (M * (τ * B)) η) ∨
            Ψ (runFinSteps ord s (M * (τ * B)) η) + M ≤ Ψ s then
          finStepsProb G (b₀ * B) (M * (τ * B)) η
        else 0 := by
  have h1q_le : (1 - q) ^ τ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hstage_nonneg : 0 ≤ 1 - (1 - q) ^ τ := by linarith
  induction M with
  | zero =>
    rw [pow_zero, sum_finStepsProb_congr ord G (b₀ * B) s (Nat.zero_mul (τ * B))
      (fun s' ↦ Absorb s' ∨ Ψ s' + 0 ≤ Ψ s)]
    simp only [Nat.add_zero, runFinSteps_zero, le_refl, or_true, ↓reduceIte,
      sum_finStepsProb hG (b₀ * B) 0]
  | succ M ih =>
    have htime : b₀ * B + M * (τ * B) = (b₀ + M * τ) * B := by ring
    rw [sum_finStepsProb_congr ord G (b₀ * B) s (Nat.succ_mul M (τ * B))
      (fun s' ↦ Absorb s' ∨ Ψ s' + (M + 1) ≤ Ψ s)]
    rw [sum_concatFinTables (M * (τ * B)) (τ * B)]
    have hge_prod :
        (∑ η₁ : (Fin (M * (τ * B)) → StepTable V),
          (if Absorb (runFinSteps ord s (M * (τ * B)) η₁) ∨
              Ψ (runFinSteps ord s (M * (τ * B)) η₁) + M ≤ Ψ s then
            finStepsProb G (b₀ * B) (M * (τ * B)) η₁
          else 0) *
          (∑ η₂ : (Fin (τ * B) → StepTable V),
            if Absorb (runFinSteps ord (runFinSteps ord s (M * (τ * B)) η₁) (τ * B) η₂) ∨
                Ψ (runFinSteps ord (runFinSteps ord s (M * (τ * B)) η₁) (τ * B) η₂) + 1 ≤
                  Ψ (runFinSteps ord s (M * (τ * B)) η₁) then
              finStepsProb G ((b₀ + M * τ) * B) (τ * B) η₂
            else 0)) ≤
        ∑ η₁ : (Fin (M * (τ * B)) → StepTable V), ∑ η₂ : (Fin (τ * B) → StepTable V),
          if Absorb (runFinSteps ord s (M * (τ * B) + τ * B) (concatFinTables η₁ η₂)) ∨
              Ψ (runFinSteps ord s (M * (τ * B) + τ * B) (concatFinTables η₁ η₂)) +
                (M + 1) ≤ Ψ s then
            finStepsProb G (b₀ * B) (M * (τ * B) + τ * B) (concatFinTables η₁ η₂)
          else 0 := by
      refine Finset.sum_le_sum fun η₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun η₂ _ ↦ ?_
      rw [runFinSteps_concatFinTables, finStepsProb_concatFinTables, htime]
      set s₁ := runFinSteps ord s (M * (τ * B)) η₁
      set s₂ := runFinSteps ord s₁ (τ * B) η₂
      split_ifs with h1 h2 h3
      · exact le_rfl
      · rcases h1 with habs1 | hΨ1
        · exact (h3 (.inl (inv_runFinSteps ord hAbs habs1 (τ * B) η₂))).elim
        · rcases h2 with habs2 | hΨ2
          · exact (h3 (.inl habs2)).elim
          · exact (h3 (.inr (by omega))).elim
      · rw [mul_zero]
        exact mul_nonneg (finStepsProb_nonneg G (b₀ * B) (M * (τ * B)) η₁)
          (finStepsProb_nonneg G ((b₀ + M * τ) * B) (τ * B) η₂)
      · rw [mul_zero]
      · rw [zero_mul]
        exact mul_nonneg (finStepsProb_nonneg G (b₀ * B) (M * (τ * B)) η₁)
          (finStepsProb_nonneg G ((b₀ + M * τ) * B) (τ * B) η₂)
      · rw [zero_mul]
      · rw [zero_mul]
        exact mul_nonneg (finStepsProb_nonneg G (b₀ * B) (M * (τ * B)) η₁)
          (finStepsProb_nonneg G ((b₀ + M * τ) * B) (τ * B) η₂)
      · rw [zero_mul]
    refine (?_ : (1 - (1 - q) ^ τ) ^ (M + 1) ≤ _).trans hge_prod
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih hstage_nonneg).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun η₁ _ ↦ ?_
    split_ifs with h1
    · exact mul_le_mul_of_nonneg_left
        (one_sub_pow_le_sum_finStepsProb_stage_progress ord hG hInv hAbs hΨ B hq₁ hblock
          (b₀ + M * τ) τ (inv_runFinSteps ord hInv hs (M * (τ * B)) η₁))
        (finStepsProb_nonneg G (b₀ * B) (M * (τ * B)) η₁)
    · simp

/-- Multi-stage potential absorption lower bound on `finStepsProb`: when `Ψ s < M`, after `M`
stages of `τ * B` steps each from state `s`, `Ψ _ + M ≤ Ψ s` is impossible, so the absorption
probability is at least `(1 - (1 - q) ^ τ) ^ M`. -/
theorem pow_one_sub_pow_le_sum_finStepsProb_absorb [DecidableEq V]
    (ord : V ≃ Fin (Fintype.card V)) {G : ℕ → Digraph V} (hG : ∀ k : ℕ, (G k).IsLoopless)
    {Inv Absorb : AlgState V → Prop} [DecidablePred Absorb] {Ψ : AlgState V → ℕ}
    (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ))
    (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) (B : ℕ) {q : ℝ} (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1)
    (hblock : ∀ (b : ℕ) (s' : AlgState V), Inv s' → ¬ Absorb s' →
      (∑ η : (Fin B → StepTable V),
        if ¬ Absorb (runFinSteps ord s' B η) ∧ Ψ (runFinSteps ord s' B η) = Ψ s' then
          finStepsProb G (b * B) B η
        else 0) ≤ 1 - q)
    (b₀ τ M : ℕ) {s : AlgState V} (hs : Inv s) (hM : Ψ s < M) :
    (1 - (1 - q) ^ τ) ^ M ≤
      ∑ η : (Fin (M * (τ * B)) → StepTable V),
        if Absorb (runFinSteps ord s (M * (τ * B)) η) then
          finStepsProb G (b₀ * B) (M * (τ * B)) η
        else 0 := by
  refine (pow_one_sub_pow_le_sum_finStepsProb_multiStage_progress ord hG hInv hAbs hΨ B hq₀ hq₁
    hblock b₀ τ M hs).trans ?_
  refine Finset.sum_le_sum fun η _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with habs | hle
    · exact (h2 habs).elim
    · omega
  · exact finStepsProb_nonneg G (b₀ * B) (M * (τ * B)) η
  · exact le_rfl

/-- Once `Absorb (runTrajectory ord y₀ ξ k₀)` holds, any 1-step absorbing predicate `Absorb`
continues to hold at all subsequent time steps `k ≥ k₀`. -/
theorem absorb_runTrajectory_of_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    {Absorb : AlgState V → Prop} (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (ξ : ℕ → StepTable V) {k₀ k : ℕ} (hk : k₀ ≤ k)
    (h₀ : Absorb (runTrajectory ord y₀ ξ k₀)) :
    Absorb (runTrajectory ord y₀ ξ k) := by
  induction k, hk using Nat.le_induction with
  | base => exact h₀
  | succ k _ ih => rw [runTrajectory_succ]; exact hAbs _ _ ih

/-- Equality of the horizon-`k₀` absorption event and the permanent-from-`k₀`-onward absorption
event under a 1-step absorbing predicate `Absorb`. -/
theorem setOf_forall_ge_absorb_runTrajectory_eq (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    {Absorb : AlgState V → Prop} (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (k₀ : ℕ) :
    {ξ : ℕ → StepTable V | ∀ k ≥ k₀, Absorb (runTrajectory ord y₀ ξ k)} =
      {ξ : ℕ → StepTable V | Absorb (runTrajectory ord y₀ ξ k₀)} := by
  ext ξ
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h k₀ le_rfl, fun h k hk ↦ absorb_runTrajectory_of_le ord y₀ hAbs ξ hk h⟩

/-- Quantitative multi-stage trajectory measure absorption bound: if `Ψ (initState y₀) < M`, each
`(W + 1)`-step block from any non-absorbed invariant state has a target node `j` where all tokens
gathering at step `W` strictly decreases `Ψ`, each token reaches `j` in `W` steps with probability
at least `p ≥ 0`, and `(1 - p ^ Fintype.card V) ^ τ ≤ ε` (with `ε ≤ 1`), then at horizon
`k₀ = M * (τ * (W + 1))` the permanent absorption probability under `trajectoryMeasure G hG` is at
least `ENNReal.ofReal ((1 - ε) ^ M)`. -/
theorem pow_one_sub_le_trajectoryMeasure_absorb [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) {G : ℕ → Digraph V}
    (hG : ∀ k : ℕ, (G k).IsLoopless) {Inv Absorb : AlgState V → Prop} {Ψ : AlgState V → ℕ}
    (hInv₀ : Inv (initState y₀)) (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ))
    (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) (W : ℕ)
    (hdrop : ∀ s' : AlgState V, Inv s' → ¬ Absorb s' →
      ∃ j : V, ∀ (η₀ : Fin W → StepTable V) (ξ : StepTable V),
        (∀ l : V, (runFinSteps ord s' W η₀).loc l = j) →
          Ψ ((runFinSteps ord s' W η₀).stepState ord
            (fun l ↦ ξ l ((runFinSteps ord s' W η₀).loc l))) + 1 ≤ Ψ s')
    {p : ℝ} (hp₀ : 0 ≤ p)
    (hp : ∀ (b : ℕ) (j u : V),
      p ≤ matrixSeqProd (dynTransitionMatrix G) (b * (W + 1)) W j u)
    {M : ℕ} (hM : Ψ (initState y₀) < M) {τ : ℕ} {ε : ℝ} (hε₁ : ε ≤ 1)
    (hτ : (1 - p ^ Fintype.card V) ^ τ ≤ ε) :
    ENNReal.ofReal ((1 - ε) ^ M) ≤
      trajectoryMeasure G hG
        {ξ : ℕ → StepTable V |
          ∀ k ≥ M * (τ * (W + 1)), Absorb (runTrajectory ord y₀ ξ k)} := by
  classical
  rw [setOf_forall_ge_absorb_runTrajectory_eq ord y₀ hAbs,
    trajectoryMeasure_runTrajectory_eq_ofReal_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq₀ : 0 ≤ p ^ Fintype.card V := pow_nonneg hp₀ _
  have hq₁ : p ^ Fintype.card V ≤ 1 := by
    by_cases hne : Nonempty V
    · let j₀ : V := Classical.arbitrary V
      have := le_sum_finStepsProb_all_at ord hG (0 * (W + 1)) W (initState y₀) j₀ hp₀ (hp 0 j₀)
      refine this.trans ?_
      rw [← sum_finStepsProb hG (0 * (W + 1)) W]
      refine Finset.sum_le_sum fun η _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact finStepsProb_nonneg G (0 * (W + 1)) W η
    · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      simp [h0]
  have hblock :
      ∀ (b : ℕ) (s' : AlgState V), Inv s' → ¬ Absorb s' →
        (∑ η : (Fin (W + 1) → StepTable V),
          if ¬ Absorb (runFinSteps ord s' (W + 1) η) ∧
              Ψ (runFinSteps ord s' (W + 1) η) = Ψ s' then
            finStepsProb G (b * (W + 1)) (W + 1) η
          else 0) ≤ 1 - p ^ Fintype.card V := by
    intro b s' hs' hnot'
    obtain ⟨j, hj⟩ := hdrop s' hs' hnot'
    exact sum_finStepsProb_block_no_descent_le ord hG (b * (W + 1)) W s' hj hp₀ (hp b j)
  have hpow_le : (1 - ε) ^ M ≤ (1 - (1 - p ^ Fintype.card V) ^ τ) ^ M :=
    pow_le_pow_left₀ (by linarith) (by linarith) M
  have habs :=
    pow_one_sub_pow_le_sum_finStepsProb_absorb ord hG hInv hAbs hΨ (W + 1) hq₀ hq₁
      hblock 0 τ M hInv₀ hM
  rw [Nat.zero_mul] at habs
  exact hpow_le.trans habs

/-- Existential multi-stage trajectory measure absorption theorem: under the hypotheses of
`pow_one_sub_le_trajectoryMeasure_absorb` with `0 < p` and `Ψ (initState y₀) < M`, for every
`ε : ℝ` with `0 < ε` and `ε < 1`, there exists a finite time horizon `k₀ : ℕ` from which `Absorb`
holds permanently with `trajectoryMeasure G hG` at least `ENNReal.ofReal ((1 - ε) ^ M)`. -/
theorem exists_trajectoryMeasure_absorb_ge_pow [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) {G : ℕ → Digraph V}
    (hG : ∀ k : ℕ, (G k).IsLoopless) {Inv Absorb : AlgState V → Prop} {Ψ : AlgState V → ℕ}
    (hInv₀ : Inv (initState y₀)) (hInv : ∀ s σ, Inv s → Inv (s.stepState ord σ))
    (hAbs : ∀ s σ, Absorb s → Absorb (s.stepState ord σ))
    (hΨ : ∀ s σ, Inv s → Ψ (s.stepState ord σ) ≤ Ψ s) (W : ℕ)
    (hdrop : ∀ s' : AlgState V, Inv s' → ¬ Absorb s' →
      ∃ j : V, ∀ (η₀ : Fin W → StepTable V) (ξ : StepTable V),
        (∀ l : V, (runFinSteps ord s' W η₀).loc l = j) →
          Ψ ((runFinSteps ord s' W η₀).stepState ord
            (fun l ↦ ξ l ((runFinSteps ord s' W η₀).loc l))) + 1 ≤ Ψ s')
    {p : ℝ} (hp₀ : 0 < p)
    (hp : ∀ (b : ℕ) (j u : V),
      p ≤ matrixSeqProd (dynTransitionMatrix G) (b * (W + 1)) W j u)
    {M : ℕ} (hM : Ψ (initState y₀) < M) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ k₀ : ℕ,
      ENNReal.ofReal ((1 - ε) ^ M) ≤
        trajectoryMeasure G hG
          {ξ : ℕ → StepTable V | ∀ k ≥ k₀, Absorb (runTrajectory ord y₀ ξ k)} := by
  classical
  have hq_pos : 0 < p ^ Fintype.card V := pow_pos hp₀ _
  have hq_le_one : p ^ Fintype.card V ≤ 1 := by
    by_cases hne : Nonempty V
    · let j₀ : V := Classical.arbitrary V
      have :=
        le_sum_finStepsProb_all_at ord hG (0 * (W + 1)) W (initState y₀) j₀ (le_of_lt hp₀)
          (hp 0 j₀)
      refine this.trans ?_
      rw [← sum_finStepsProb hG (0 * (W + 1)) W]
      refine Finset.sum_le_sum fun η _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact finStepsProb_nonneg G (0 * (W + 1)) W η
    · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      simp [h0]
  rcases lt_or_eq_of_le hq_le_one with hq_lt | hq_eq
  · let τ : ℕ := ⌈Real.log ε / Real.log (1 - p ^ Fintype.card V)⌉.toNat
    have hτ_le : ⌈Real.log ε / Real.log (1 - p ^ Fintype.card V)⌉ ≤ (τ : ℤ) :=
      Int.self_le_toNat _
    have hpow : (1 - p ^ Fintype.card V) ^ τ ≤ ε :=
      one_sub_pow_le_of_ceil_log_div_le hε₀ hq_pos hq_lt hτ_le
    exact ⟨M * (τ * (W + 1)),
      pow_one_sub_le_trajectoryMeasure_absorb ord y₀ hG hInv₀ hInv hAbs hΨ W hdrop
        (le_of_lt hp₀) hp hM (le_of_lt hε₁) hpow⟩
  · refine ⟨M * (1 * (W + 1)),
      pow_one_sub_le_trajectoryMeasure_absorb ord y₀ hG hInv₀ hInv hAbs hΨ W hdrop
        (le_of_lt hp₀) hp hM (le_of_lt hε₁) ?_⟩
    rw [hq_eq, sub_self, pow_one]
    exact le_of_lt hε₀

end MultiPhaseAbsorption

end Papers.arxiv_2103_05172
