module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sandeep Banik and Naira Hovakimyan, "Flip-Team: Cooperative Takeover Games with Stochastic Human
Override", arXiv:2608.16311 (v1), https://arxiv.org/abs/2608.16311. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Positivity

/-!
# Problem Formulation and Stochastic Objective (`arXiv:2608.16311v1`)

Foundational definitions, transition probabilities, stochastic finite-horizon objective,
sample-path expectation identities, team-optimality and Nash-equilibrium equivalences, and
single-agent MDP equivalence for the `Flip-Team` cooperative takeover game, following Sandeep Banik
and Naira Hovakimyan, *Flip-Team: Cooperative Takeover Games with Stochastic Human Override*
(`arXiv:2608.16311v1`, Section II).

## Main declarations

- `Papers.arxiv_2608_16311.Authority`, `Papers.arxiv_2608_16311.Authority.other`,
  `Papers.arxiv_2608_16311.Authority.univ_eq`, `Papers.arxiv_2608_16311.Authority.sum_eq`:
  binary `FlipDyn` authority state $\alpha_k \in \{\mathrm{H}, \mathrm{A}\}$ and finite summation
  identities.
- `Papers.arxiv_2608_16311.actionCostIndicator`: indicator $\pi_k^j \in \{0, 1\}$ mapping
  Boolean takeover actions (`false` = idle, `true` = takeover / request) to $\{0, 1\} \subset
  \mathbb{R}$.
- `Papers.arxiv_2608_16311.humanNextProb`, `Papers.arxiv_2608_16311.switchProb`,
  `Papers.arxiv_2608_16311.switchPMF`, `Papers.arxiv_2608_16311.tsum_switchPMF_mul_eq_sum`:
  asymmetric stochastic authority transition law with human override probability $p_k \in (0, 1)$
  and its `PMF` realization.
- `Papers.arxiv_2608_16311.TakeoverGame`,
  `Papers.arxiv_2608_16311.TakeoverGame.HasUnitOverrideProb`,
  `Papers.arxiv_2608_16311.TakeoverGame.HasNonnegCosts`: finite-horizon `Flip-Team` game
  parameters, open unit-interval override probability condition, and non-negative
  stage/takeover/terminal costs.
- `Papers.arxiv_2608_16311.SwitchingPolicy`, `Papers.arxiv_2608_16311.closedLoopNext`,
  `Papers.arxiv_2608_16311.expectedCostFrom`, `Papers.arxiv_2608_16311.expectedCost`,
  `Papers.arxiv_2608_16311.expectedCostFrom_nonneg`,
  `Papers.arxiv_2608_16311.expectedCost_nonneg`: state- and authority-feedback switching
  policies, mode-dependent state transition, backward expected cost-to-go, and finite-horizon
  objective $J$.
- `Papers.arxiv_2608_16311.horizonPathProb`, `Papers.arxiv_2608_16311.horizonPathCost`,
  `Papers.arxiv_2608_16311.pathState`, `Papers.arxiv_2608_16311.pathAuthority`,
  `Papers.arxiv_2608_16311.sum_horizonPathProb_eq_one`,
  `Papers.arxiv_2608_16311.expectedCostFrom_eq_sum_horizonPath`,
  `Papers.arxiv_2608_16311.expectedCost_eq_sum_horizonPath`,
  `Papers.arxiv_2608_16311.horizonPathCost_eq_sum`: explicit sample-path probability measure and
  pathwise cost decomposition over `Fin d → Authority`.
- `Papers.arxiv_2608_16311.IsTeamOptimalAt`, `Papers.arxiv_2608_16311.IsTeamOptimalPolicy`,
  `Papers.arxiv_2608_16311.takeoverStrategySet`, `Papers.arxiv_2608_16311.takeoverUtility`,
  `Papers.arxiv_2608_16311.strategyProfile`,
  `Papers.arxiv_2608_16311.isNashEquilibrium_of_isTeamOptimalAt`,
  `Papers.arxiv_2608_16311.isNashEquilibrium_of_isTeamOptimalAt_profile`,
  `Papers.arxiv_2608_16311.isNashEquilibriumOn_takeoverStrategySet_iff`,
  `Papers.arxiv_2608_16311.isNashEquilibrium_iff_unilateral_cost`,
  `Papers.arxiv_2608_16311.jointPolicyEquiv`, `Papers.arxiv_2608_16311.expectedCostMDP`,
  `Papers.arxiv_2608_16311.mdp_equivalence`,
  `Papers.arxiv_2608_16311.exists_isTeamOptimalAt_iff_mdp`: team-optimality, strategic-form
  Nash equilibrium bridge, and single-agent MDP equivalence.
- `Papers.arxiv_2608_16311.nonempty_takeoverGame_witness`,
  `Papers.arxiv_2608_16311.exists_teamOptimal_and_nashEquilibrium_witness`: non-vacuity witnesses
  on two-dimensional, two-step `TakeoverGame` instances.

## Source correspondence

- Section II (`Problem_Formulation.tex`):
  - Problem formulation: `Authority`, `TakeoverGame`,
    `TakeoverGame.HasUnitOverrideProb`, `SwitchingPolicy`, `closedLoopNext`.
  - Eqs. (1)–(2): `TakeoverGame.dynamicsH`, `TakeoverGame.dynamicsA`, `closedLoopNext`.
  - Eqs. (3)–(4): `humanNextProb`, `switchProb`, `switchPMF`.
  - Eq. (5): `actionCostIndicator`, `expectedCostFrom`, `expectedCost`,
    `horizonPathProb`, `horizonPathCost`, `expectedCost_eq_sum_horizonPath`,
    `horizonPathCost_eq_sum`.
  - Team-optimality and Nash equilibrium property: `IsTeamOptimalAt`,
    `IsTeamOptimalPolicy`, `takeoverStrategySet`, `takeoverUtility`,
    `isNashEquilibrium_of_isTeamOptimalAt`, `isNashEquilibrium_iff_unilateral_cost`.
  - Remark 1 (Relation to MDPs): `jointPolicyEquiv`, `expectedCostMDP`, `mdp_equivalence`.
- Section III-B (`FT_general_system.tex`):
  - Assumption 1 (Non-negative costs): `TakeoverGame.HasNonnegCosts`.
-/

@[expose] public section

namespace Papers.arxiv_2608_16311

section AuthorityAndTransitions

/-- Discrete authority state indicating whether the human (`H`) or autonomous agent (`A`) holds
control of the system at a given step. -/
inductive Authority : Type
  | H
  | A
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Authority where
  elems := {.H, .A}
  complete x := by cases x <;> simp

/-- The complementary authority state: swaps `H` and `A`. -/
def Authority.other : Authority → Authority
  | .H => .A
  | .A => .H

@[simp] theorem Authority.other_H : Authority.other .H = .A := rfl
@[simp] theorem Authority.other_A : Authority.other .A = .H := rfl

@[simp]
theorem Authority.other_other (α : Authority) : Authority.other (Authority.other α) = α := by
  cases α <;> rfl

/-- Explicit enumeration of `Finset.univ` on `Authority`. -/
theorem Authority.univ_eq : (Finset.univ : Finset Authority) = {.H, .A} := rfl

@[simp]
theorem Authority.sum_eq {M : Type*} [AddCommMonoid M] (f : Authority → M) :
    ∑ α : Authority, f α = f .H + f .A := by
  rw [Authority.univ_eq, Finset.sum_pair (by decide)]

/-- Numeric indicator in `{0, 1} ⊂ ℝ` for a Boolean takeover action (`false` = idle, `true` =
takeover or request to takeover). -/
def actionCostIndicator (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional equality for `actionCostIndicator`. -/
theorem actionCostIndicator_def (b : Bool) : actionCostIndicator b = if b then 1 else 0 := rfl

@[simp] theorem actionCostIndicator_false : actionCostIndicator false = 0 := by
  simp [actionCostIndicator]

@[simp] theorem actionCostIndicator_true : actionCostIndicator true = 1 := by
  simp [actionCostIndicator]

/-- Non-negativity of `actionCostIndicator`. -/
theorem actionCostIndicator_nonneg (b : Bool) : 0 ≤ actionCostIndicator b := by
  cases b <;> simp

/-- Upper bound `actionCostIndicator b ≤ 1`. -/
theorem actionCostIndicator_le_one (b : Bool) : actionCostIndicator b ≤ 1 := by
  cases b <;> simp

/-- Probability that the next authority state is `H`, given current authority `α`, human action
`bH`, autonomous action `bA`, and human override success probability `p`.

When `α = H`, the human retains control unless both agents request handoff (`bH = true` and
`bA = true`). When `α = A`, autonomy retains control if `bH = false`, human override succeeds with
probability `p` when `bH = true` and `bA = false`, and handoff to human is deterministic when both
`bH = true` and `bA = true`. -/
def humanNextProb (α : Authority) (bH bA : Bool) (p : ℝ) : ℝ :=
  match α, bH, bA with
  | .H, false, false => 1
  | .H, false, true => 1
  | .H, true, false => 1
  | .H, true, true => 0
  | .A, false, false => 0
  | .A, false, true => 0
  | .A, true, false => p
  | .A, true, true => 1

/-- Definitional equality for `humanNextProb`. -/
theorem humanNextProb_def (α : Authority) (bH bA : Bool) (p : ℝ) :
    humanNextProb α bH bA p =
      match α, bH, bA with
      | .H, false, false => 1
      | .H, false, true => 1
      | .H, true, false => 1
      | .H, true, true => 0
      | .A, false, false => 0
      | .A, false, true => 0
      | .A, true, false => p
      | .A, true, true => 1 := rfl

@[simp] theorem humanNextProb_H_false_false (p : ℝ) : humanNextProb .H false false p = 1 := rfl
@[simp] theorem humanNextProb_H_false_true (p : ℝ) : humanNextProb .H false true p = 1 := rfl
@[simp] theorem humanNextProb_H_true_false (p : ℝ) : humanNextProb .H true false p = 1 := rfl
@[simp] theorem humanNextProb_H_true_true (p : ℝ) : humanNextProb .H true true p = 0 := rfl
@[simp] theorem humanNextProb_A_false_false (p : ℝ) : humanNextProb .A false false p = 0 := rfl
@[simp] theorem humanNextProb_A_false_true (p : ℝ) : humanNextProb .A false true p = 0 := rfl
@[simp] theorem humanNextProb_A_true_false (p : ℝ) : humanNextProb .A true false p = p := rfl
@[simp] theorem humanNextProb_A_true_true (p : ℝ) : humanNextProb .A true true p = 1 := rfl

/-- Non-negativity of `humanNextProb` whenever `0 ≤ p`. -/
theorem humanNextProb_nonneg {p : ℝ} (hp : 0 ≤ p) (α : Authority) (bH bA : Bool) :
    0 ≤ humanNextProb α bH bA p := by
  cases α <;> cases bH <;> cases bA <;> simp [hp]

/-- Upper bound `humanNextProb α bH bA p ≤ 1` whenever `p ≤ 1`. -/
theorem humanNextProb_le_one {p : ℝ} (hp : p ≤ 1) (α : Authority) (bH bA : Bool) :
    humanNextProb α bH bA p ≤ 1 := by
  cases α <;> cases bH <;> cases bA <;> simp [hp]

/-- One-step authority transition probability `P(α' | α, bH, bA)` under override probability `p`. -/
def switchProb (α : Authority) (bH bA : Bool) (p : ℝ) (α' : Authority) : ℝ :=
  if α' = .H then humanNextProb α bH bA p else 1 - humanNextProb α bH bA p

/-- Definitional equality for `switchProb`. -/
theorem switchProb_def (α : Authority) (bH bA : Bool) (p : ℝ) (α' : Authority) :
    switchProb α bH bA p α' =
      if α' = .H then humanNextProb α bH bA p else 1 - humanNextProb α bH bA p := rfl

@[simp] theorem switchProb_H (α : Authority) (bH bA : Bool) (p : ℝ) :
    switchProb α bH bA p .H = humanNextProb α bH bA p := rfl

@[simp] theorem switchProb_A (α : Authority) (bH bA : Bool) (p : ℝ) :
    switchProb α bH bA p .A = 1 - humanNextProb α bH bA p := rfl

/-- Non-negativity of `switchProb` when `0 ≤ p ≤ 1`. -/
theorem switchProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (α : Authority) (bH bA : Bool) (α' : Authority) :
    0 ≤ switchProb α bH bA p α' := by
  cases α' with
  | H => exact humanNextProb_nonneg hp0 α bH bA
  | A => simp [humanNextProb_le_one hp1 α bH bA]

/-- The one-step authority transition probabilities sum to `1`. -/
theorem sum_switchProb_eq_one (α : Authority) (bH bA : Bool) (p : ℝ) :
    ∑ α' : Authority, switchProb α bH bA p α' = 1 := by
  simp only [Authority.sum_eq, switchProb_H, switchProb_A, add_sub_cancel]

/-- One-step authority transition distribution as a `PMF Authority` for `0 ≤ p ≤ 1`. -/
noncomputable def switchPMF (α : Authority) (bH bA : Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Authority :=
  PMF.ofFintype (fun α' ↦ ENNReal.ofReal (switchProb α bH bA p α')) <| by
    rw [Authority.sum_eq, ← ENNReal.ofReal_add
      (switchProb_nonneg hp0 hp1 α bH bA .H)
      (switchProb_nonneg hp0 hp1 α bH bA .A)]
    simp

@[simp] theorem switchPMF_apply (α : Authority) (bH bA : Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (α' : Authority) :
    switchPMF α bH bA p hp0 hp1 α' = ENNReal.ofReal (switchProb α bH bA p α') := rfl

/-- Expectation of a real-valued function under `switchPMF` equals the `switchProb`-weighted
finite sum over `Authority`. -/
theorem tsum_switchPMF_mul_eq_sum (α : Authority) (bH bA : Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Authority → ℝ) :
    (∑' α' : Authority, (switchPMF α bH bA p hp0 hp1 α').toReal * f α') =
      ∑ α' : Authority, switchProb α bH bA p α' * f α' := by
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [switchPMF_apply, ENNReal.toReal_ofReal (switchProb_nonneg hp0 hp1 α bH bA α')]

end AuthorityAndTransitions

section GameDefinition

/-- Finite-horizon cooperative takeover game with horizon `L`, continuous state dimension `n`,
human control dimension `m`, and autonomous control dimension `q`. -/
@[ext]
structure TakeoverGame (L n m q : ℕ) where
  /-- Human-controlled state transition $F_k^{\mathrm{H}}(x_k, u_k)$ at step $k$. -/
  dynamicsH : Fin L → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  /-- Autonomous-agent state transition $F_k^{\mathrm{A}}(x_k, w_k)$ at step $k$. -/
  dynamicsA : Fin L → (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)
  /-- Human override success probability $p_k$ when intervening alone from state `A`. -/
  overrideProb : Fin L → ℝ
  /-- Running continuous-state and authority cost $g_k(x_k, \alpha_k)$ at step $k$. -/
  stageCost : Fin L → (Fin n → ℝ) → Authority → ℝ
  /-- Terminal continuous-state and authority cost $g_{L+1}(x_{L+1}, \alpha_{L+1})$. -/
  terminalCost : (Fin n → ℝ) → Authority → ℝ
  /-- Human takeover action cost $h_k(x_k)$ at step $k$. -/
  takeoverCostH : Fin L → (Fin n → ℝ) → ℝ
  /-- Autonomous takeover action cost $a_k(x_k)$ at step $k$. -/
  takeoverCostA : Fin L → (Fin n → ℝ) → ℝ

namespace TakeoverGame

/-- Condition that every stage override probability `G.overrideProb k` lies strictly inside the open
unit interval `(0, 1)`. -/
def HasUnitOverrideProb {L n m q : ℕ} (G : TakeoverGame L n m q) : Prop :=
  ∀ k : Fin L, 0 < G.overrideProb k ∧ G.overrideProb k < 1

/-- Definitional equality for `TakeoverGame.HasUnitOverrideProb`. -/
theorem hasUnitOverrideProb_def {L n m q : ℕ} (G : TakeoverGame L n m q) :
    G.HasUnitOverrideProb = ∀ k : Fin L, 0 < G.overrideProb k ∧ G.overrideProb k < 1 := rfl

/-- Logical characterization of `TakeoverGame.HasUnitOverrideProb`. -/
@[simp, grind =]
theorem hasUnitOverrideProb_iff {L n m q : ℕ} {G : TakeoverGame L n m q} :
    G.HasUnitOverrideProb ↔ ∀ k : Fin L, 0 < G.overrideProb k ∧ G.overrideProb k < 1 := Iff.rfl

/-- Non-negativity of all stage, terminal, and takeover cost functions of `G`. -/
def HasNonnegCosts {L n m q : ℕ} (G : TakeoverGame L n m q) : Prop :=
  (∀ k x α, 0 ≤ G.stageCost k x α) ∧ (∀ x α, 0 ≤ G.terminalCost x α) ∧
    (∀ k x, 0 ≤ G.takeoverCostH k x) ∧ (∀ k x, 0 ≤ G.takeoverCostA k x)

/-- Definitional equality for `TakeoverGame.HasNonnegCosts`. -/
theorem hasNonnegCosts_def {L n m q : ℕ} (G : TakeoverGame L n m q) :
    G.HasNonnegCosts =
      ((∀ k x α, 0 ≤ G.stageCost k x α) ∧ (∀ x α, 0 ≤ G.terminalCost x α) ∧
        (∀ k x, 0 ≤ G.takeoverCostH k x) ∧ (∀ k x, 0 ≤ G.takeoverCostA k x)) := rfl

/-- Logical characterization of `TakeoverGame.HasNonnegCosts`. -/
@[simp, grind =]
theorem hasNonnegCosts_iff {L n m q : ℕ} {G : TakeoverGame L n m q} :
    G.HasNonnegCosts ↔
      (∀ k x α, 0 ≤ G.stageCost k x α) ∧ (∀ x α, 0 ≤ G.terminalCost x α) ∧
        (∀ k x, 0 ≤ G.takeoverCostH k x) ∧ (∀ k x, 0 ≤ G.takeoverCostA k x) := Iff.rfl

end TakeoverGame

/-- Markov feedback switching policy mapping step `k : Fin L`, continuous state `x : Fin n → ℝ`,
and current authority `α : Authority` to a Boolean takeover action. -/
abbrev SwitchingPolicy (L n : ℕ) : Type := Fin L → (Fin n → ℝ) → Authority → Bool

/-- Closed-loop continuous state at the next step given realized next authority `α'`. -/
def closedLoopNext {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) (α' : Authority) : Fin n → ℝ :=
  match α' with
  | .H => G.dynamicsH k x (u k x)
  | .A => G.dynamicsA k x (w k x)

/-- Definitional equality for `closedLoopNext`. -/
theorem closedLoopNext_def {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) (α' : Authority) :
    closedLoopNext G u w k x α' =
      match α' with | .H => G.dynamicsH k x (u k x) | .A => G.dynamicsA k x (w k x) := rfl

@[simp] theorem closedLoopNext_H {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    closedLoopNext G u w k x .H = G.dynamicsH k x (u k x) := rfl

@[simp] theorem closedLoopNext_A {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    closedLoopNext G u w k x .A = G.dynamicsA k x (w k x) := rfl

end GameDefinition

section ObjectiveAndSamplePaths

/-- Expected cost-to-go from step `k ≤ L`, continuous state `x`, and authority `α` under control
policies `(u, w)` and switching policies `(πH, πA)`, defined backward from the horizon `L`. -/
noncomputable def expectedCostFrom {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) : ℝ :=
  if hEq : k = L then
    G.terminalCost x α
  else
    let hlt : k < L := lt_of_le_of_ne hk hEq
    let kFin : Fin L := ⟨k, hlt⟩
    let bH := πH kFin x α
    let bA := πA kFin x α
    G.stageCost kFin x α +
      actionCostIndicator bH * G.takeoverCostH kFin x +
      actionCostIndicator bA * G.takeoverCostA kFin x +
      ∑ α' : Authority, switchProb α bH bA (G.overrideProb kFin) α' *
        expectedCostFrom G u w πH πA (k + 1) hlt (closedLoopNext G u w kFin x α') α'
termination_by L - k

@[simp]
theorem expectedCostFrom_self {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (hk : L ≤ L) (x : Fin n → ℝ) (α : Authority) :
    expectedCostFrom G u w πH πA L hk x α = G.terminalCost x α := by
  rw [expectedCostFrom]
  exact dite_eq_left rfl

/-- One-step backward dynamic programming expansion of `expectedCostFrom` for `k < L`. -/
theorem expectedCostFrom_lt {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) {k : ℕ} (hk : k ≤ L) (hlt : k < L)
    (x : Fin n → ℝ) (α : Authority) :
    expectedCostFrom G u w πH πA k hk x α =
      G.stageCost ⟨k, hlt⟩ x α +
        actionCostIndicator (πH ⟨k, hlt⟩ x α) * G.takeoverCostH ⟨k, hlt⟩ x +
        actionCostIndicator (πA ⟨k, hlt⟩ x α) * G.takeoverCostA ⟨k, hlt⟩ x +
        ∑ α' : Authority,
          switchProb α (πH ⟨k, hlt⟩ x α) (πA ⟨k, hlt⟩ x α) (G.overrideProb ⟨k, hlt⟩) α' *
            expectedCostFrom G u w πH πA (k + 1) hlt
              (closedLoopNext G u w ⟨k, hlt⟩ x α') α' := by
  rw [expectedCostFrom, dite_eq_right fun h ↦ absurd h hlt.ne]

/-- Finite-horizon expected total cost `J(x₁, α₁, πH, πA)` starting at initial continuous state
`x₁` and initial authority `α₁`. -/
noncomputable def expectedCost {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (πH πA : SwitchingPolicy L n) : ℝ :=
  expectedCostFrom G u w πH πA 0 (Nat.zero_le L) x₁ α₁

/-- Definitional equality for `expectedCost`. -/
theorem expectedCost_def {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (πH πA : SwitchingPolicy L n) :
    expectedCost G u w x₁ α₁ πH πA =
      expectedCostFrom G u w πH πA 0 (Nat.zero_le L) x₁ α₁ := rfl

/-- Non-negativity of `expectedCostFrom` under unit-interval override probabilities and non-negative
costs. -/
theorem expectedCostFrom_nonneg {L n m q : ℕ} {G : TakeoverGame L n m q}
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    0 ≤ expectedCostFrom G u w πH πA k hk x α := by
  by_cases hEq : k = L
  · subst hEq
    rw [expectedCostFrom_self]
    exact hc.2.1 x α
  · have hlt : k < L := lt_of_le_of_ne hk hEq
    rw [expectedCostFrom_lt G u w πH πA hk hlt x α]
    have hprob := hp ⟨k, hlt⟩
    refine add_nonneg (add_nonneg (add_nonneg (hc.1 ⟨k, hlt⟩ x α)
      (mul_nonneg (actionCostIndicator_nonneg _) (hc.2.2.1 ⟨k, hlt⟩ x)))
      (mul_nonneg (actionCostIndicator_nonneg _) (hc.2.2.2 ⟨k, hlt⟩ x)))
      (Finset.sum_nonneg fun α' _ ↦ mul_nonneg
        (switchProb_nonneg hprob.1.le hprob.2.le α _ _ α')
        (expectedCostFrom_nonneg hp hc u w πH πA (k + 1) hlt _ α'))
termination_by L - k

/-- Non-negativity of `expectedCost` under unit-interval override probabilities and non-negative
costs. -/
theorem expectedCost_nonneg {L n m q : ℕ} {G : TakeoverGame L n m q}
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (πH πA : SwitchingPolicy L n) :
    0 ≤ expectedCost G u w x₁ α₁ πH πA :=
  expectedCostFrom_nonneg hp hc u w πH πA 0 (Nat.zero_le L) x₁ α₁

/-- Sample-path probability of realizing the `d`-step authority sequence `ω : Fin d → Authority`
starting from step `k`, continuous state `x`, and authority `α` (with `k + d ≤ L`). -/
noncomputable def horizonPathProb {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) :
    (k d : ℕ) → k + d ≤ L → (Fin n → ℝ) → Authority → (Fin d → Authority) → ℝ
  | _, 0, _, _, _, _ => 1
  | k, d + 1, hkd, x, α, ω =>
      let kFin : Fin L := ⟨k, by omega⟩
      switchProb α (πH kFin x α) (πA kFin x α) (G.overrideProb kFin) (ω 0) *
        horizonPathProb G u w πH πA (k + 1) d (by omega)
          (closedLoopNext G u w kFin x (ω 0)) (ω 0) (Fin.tail ω)

@[simp] theorem horizonPathProb_zero {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k : ℕ) (hkd : k + 0 ≤ L)
    (x : Fin n → ℝ) (α : Authority) (ω : Fin 0 → Authority) :
    horizonPathProb G u w πH πA k 0 hkd x α ω = 1 := rfl

/-- One-step recursive expansion of `horizonPathProb`. -/
theorem horizonPathProb_succ {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k d : ℕ) (hkd : k + (d + 1) ≤ L)
    (x : Fin n → ℝ) (α : Authority) (ω : Fin (d + 1) → Authority) :
    horizonPathProb G u w πH πA k (d + 1) hkd x α ω =
      switchProb α (πH ⟨k, by omega⟩ x α) (πA ⟨k, by omega⟩ x α)
        (G.overrideProb ⟨k, by omega⟩) (ω 0) *
        horizonPathProb G u w πH πA (k + 1) d (by omega)
          (closedLoopNext G u w ⟨k, by omega⟩ x (ω 0)) (ω 0) (Fin.tail ω) := rfl

/-- Total realized path cost along the `d`-step authority sequence `ω : Fin d → Authority` starting
from step `k`, continuous state `x`, and authority `α` (with `k + d ≤ L`). -/
noncomputable def horizonPathCost {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) :
    (k d : ℕ) → k + d ≤ L → (Fin n → ℝ) → Authority → (Fin d → Authority) → ℝ
  | _, 0, _, x, α, _ => G.terminalCost x α
  | k, d + 1, hkd, x, α, ω =>
      let kFin : Fin L := ⟨k, by omega⟩
      G.stageCost kFin x α +
        actionCostIndicator (πH kFin x α) * G.takeoverCostH kFin x +
        actionCostIndicator (πA kFin x α) * G.takeoverCostA kFin x +
        horizonPathCost G u w πH πA (k + 1) d (by omega)
          (closedLoopNext G u w kFin x (ω 0)) (ω 0) (Fin.tail ω)

@[simp] theorem horizonPathCost_zero {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k : ℕ) (hkd : k + 0 ≤ L)
    (x : Fin n → ℝ) (α : Authority) (ω : Fin 0 → Authority) :
    horizonPathCost G u w πH πA k 0 hkd x α ω = G.terminalCost x α := rfl

/-- One-step recursive expansion of `horizonPathCost`. -/
theorem horizonPathCost_succ {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k d : ℕ) (hkd : k + (d + 1) ≤ L)
    (x : Fin n → ℝ) (α : Authority) (ω : Fin (d + 1) → Authority) :
    horizonPathCost G u w πH πA k (d + 1) hkd x α ω =
      G.stageCost ⟨k, by omega⟩ x α +
        actionCostIndicator (πH ⟨k, by omega⟩ x α) * G.takeoverCostH ⟨k, by omega⟩ x +
        actionCostIndicator (πA ⟨k, by omega⟩ x α) * G.takeoverCostA ⟨k, by omega⟩ x +
        horizonPathCost G u w πH πA (k + 1) d (by omega)
          (closedLoopNext G u w ⟨k, by omega⟩ x (ω 0)) (ω 0) (Fin.tail ω) := rfl

/-- Continuous-state trajectory induced by an authority realization `ω : Fin d → Authority`
starting from step `k` and state `x`. -/
def pathState {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    (k d : ℕ) → k + d ≤ L → (Fin n → ℝ) → (Fin d → Authority) → Fin (d + 1) → (Fin n → ℝ)
  | _, 0, _, x, _ => fun _ ↦ x
  | k, d + 1, hkd, x, ω =>
      Fin.cons x
        (pathState G u w (k + 1) d (by omega)
          (closedLoopNext G u w ⟨k, by omega⟩ x (ω 0)) (Fin.tail ω))

@[simp] theorem pathState_zero {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k d : ℕ) (hkd : k + d ≤ L) (x : Fin n → ℝ) (ω : Fin d → Authority) :
    pathState G u w k d hkd x ω 0 = x := by
  cases d <;> rfl

@[simp] theorem pathState_succ {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k d : ℕ) (hkd : k + (d + 1) ≤ L) (x : Fin n → ℝ)
    (ω : Fin (d + 1) → Authority) (j : Fin (d + 1)) :
    pathState G u w k (d + 1) hkd x ω j.succ =
      pathState G u w (k + 1) d (by omega)
        (closedLoopNext G u w ⟨k, by omega⟩ x (ω 0)) (Fin.tail ω) j := rfl

/-- Authority trajectory induced by initial authority `α` and future realization
`ω : Fin d → Authority`. -/
def pathAuthority : (d : ℕ) → Authority → (Fin d → Authority) → Fin (d + 1) → Authority
  | 0, α, _ => fun _ ↦ α
  | d + 1, α, ω => Fin.cons α (pathAuthority d (ω 0) (Fin.tail ω))

@[simp] theorem pathAuthority_zero (d : ℕ) (α : Authority) (ω : Fin d → Authority) :
    pathAuthority d α ω 0 = α := by
  cases d <;> rfl

@[simp] theorem pathAuthority_succ (d : ℕ) (α : Authority)
    (ω : Fin (d + 1) → Authority) (j : Fin (d + 1)) :
    pathAuthority (d + 1) α ω j.succ = pathAuthority d (ω 0) (Fin.tail ω) j := rfl

private def pathConsEquiv (d : ℕ) :
    Authority × (Fin d → Authority) ≃ (Fin (d + 1) → Authority) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by ext <;> simp
  right_inv ω := Fin.cons_self_tail ω

private lemma sum_path_succ {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : (Fin (d + 1) → Authority) → M) :
    ∑ ω : Fin (d + 1) → Authority, f ω =
      ∑ α' : Authority, ∑ ω' : Fin d → Authority, f (Fin.cons α' ω') := by
  rw [← (pathConsEquiv d).sum_comp]
  exact Fintype.sum_prod_type fun p : Authority × (Fin d → Authority) ↦ f (Fin.cons p.1 p.2)

/-- The sample-path probabilities over `Fin d → Authority` sum to `1`. -/
theorem sum_horizonPathProb_eq_one {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k d : ℕ) (hkd : k + d ≤ L)
    (x : Fin n → ℝ) (α : Authority) :
    ∑ ω : Fin d → Authority, horizonPathProb G u w πH πA k d hkd x α ω = 1 := by
  induction d generalizing k x α with
  | zero =>
    rw [Fintype.sum_unique]
    exact horizonPathProb_zero G u w πH πA k hkd x α default
  | succ d ih =>
    rw [sum_path_succ]
    have hinner : ∀ α' : Authority,
        (∑ ω' : Fin d → Authority,
          horizonPathProb G u w πH πA k (d + 1) hkd x α (Fin.cons α' ω')) =
          switchProb α (πH ⟨k, by omega⟩ x α) (πA ⟨k, by omega⟩ x α)
            (G.overrideProb ⟨k, by omega⟩) α' := by
      intro α'
      simp_rw [horizonPathProb_succ, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
      rw [ih (k + 1) (by omega) (closedLoopNext G u w ⟨k, by omega⟩ x α') α', mul_one]
    simp_rw [hinner]
    exact sum_switchProb_eq_one _ _ _ _

private lemma expectedCostFrom_add_eq_sum_horizonPath {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (d k : ℕ) (hkd : k + d = L)
    (x : Fin n → ℝ) (α : Authority) :
    expectedCostFrom G u w πH πA k (by omega) x α =
      ∑ ω : Fin d → Authority,
        horizonPathProb G u w πH πA k d (by omega) x α ω *
          horizonPathCost G u w πH πA k d (by omega) x α ω := by
  induction d generalizing k x α with
  | zero =>
    have hkL : k = L := by omega
    subst hkL
    rw [expectedCostFrom_self, Fintype.sum_unique]
    simp
  | succ d ih =>
    have hlt : k < L := by omega
    rw [expectedCostFrom_lt G u w πH πA (by omega) hlt x α, sum_path_succ]
    let kFin : Fin L := ⟨k, hlt⟩
    let c0 : ℝ :=
      G.stageCost kFin x α +
        actionCostIndicator (πH kFin x α) * G.takeoverCostH kFin x +
        actionCostIndicator (πA kFin x α) * G.takeoverCostA kFin x
    have hinner : ∀ α' : Authority,
        (∑ ω' : Fin d → Authority,
          horizonPathProb G u w πH πA k (d + 1) (by omega) x α (Fin.cons α' ω') *
            horizonPathCost G u w πH πA k (d + 1) (by omega) x α (Fin.cons α' ω')) =
          switchProb α (πH kFin x α) (πA kFin x α) (G.overrideProb kFin) α' *
            (c0 + expectedCostFrom G u w πH πA (k + 1) hlt
              (closedLoopNext G u w kFin x α') α') := by
      intro α'
      have hterm : ∀ ω' : Fin d → Authority,
          horizonPathProb G u w πH πA k (d + 1) (by omega) x α (Fin.cons α' ω') *
            horizonPathCost G u w πH πA k (d + 1) (by omega) x α (Fin.cons α' ω') =
            switchProb α (πH kFin x α) (πA kFin x α) (G.overrideProb kFin) α' *
              (c0 * horizonPathProb G u w πH πA (k + 1) d (by omega)
                (closedLoopNext G u w kFin x α') α' ω' +
               horizonPathProb G u w πH πA (k + 1) d (by omega)
                (closedLoopNext G u w kFin x α') α' ω' *
                horizonPathCost G u w πH πA (k + 1) d (by omega)
                  (closedLoopNext G u w kFin x α') α' ω') := by
        intro ω'
        simp only [horizonPathProb_succ, horizonPathCost_succ, Fin.cons_zero, Fin.tail_cons, c0,
          kFin]
        ring
      rw [Finset.sum_congr rfl fun ω' _ ↦ hterm ω', ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_horizonPathProb_eq_one, mul_one,
        ← ih (k + 1) (by omega) (closedLoopNext G u w kFin x α') α']
    simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_switchProb_eq_one, one_mul]
    rfl

/-- Sample-path expectation representation of `expectedCostFrom`. -/
theorem expectedCostFrom_eq_sum_horizonPath {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    expectedCostFrom G u w πH πA k hk x α =
      ∑ ω : Fin (L - k) → Authority,
        horizonPathProb G u w πH πA k (L - k) (Nat.add_sub_of_le hk).le x α ω *
          horizonPathCost G u w πH πA k (L - k) (Nat.add_sub_of_le hk).le x α ω :=
  expectedCostFrom_add_eq_sum_horizonPath G u w πH πA (L - k) k (Nat.add_sub_of_le hk) x α

/-- Sample-path expectation representation of the finite-horizon objective `expectedCost`. -/
theorem expectedCost_eq_sum_horizonPath {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (πH πA : SwitchingPolicy L n) :
    expectedCost G u w x₁ α₁ πH πA =
      ∑ ω : Fin L → Authority,
        horizonPathProb G u w πH πA 0 L (by omega) x₁ α₁ ω *
          horizonPathCost G u w πH πA 0 L (by omega) x₁ α₁ ω :=
  expectedCostFrom_add_eq_sum_horizonPath G u w πH πA L 0 (Nat.zero_add L) x₁ α₁

private lemma horizonPathCost_add_eq_sum {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k d : ℕ) (hkd : k + d ≤ L)
    (x : Fin n → ℝ) (α : Authority) (ω : Fin d → Authority) :
    horizonPathCost G u w πH πA k d hkd x α ω =
      G.terminalCost (pathState G u w k d hkd x ω (Fin.last d))
        (pathAuthority d α ω (Fin.last d)) +
        ∑ t : Fin d,
          (G.stageCost ⟨k + t.1, by omega⟩
            (pathState G u w k d hkd x ω t.castSucc) (pathAuthority d α ω t.castSucc) +
            actionCostIndicator (πH ⟨k + t.1, by omega⟩
              (pathState G u w k d hkd x ω t.castSucc) (pathAuthority d α ω t.castSucc)) *
              G.takeoverCostH ⟨k + t.1, by omega⟩ (pathState G u w k d hkd x ω t.castSucc) +
            actionCostIndicator (πA ⟨k + t.1, by omega⟩
              (pathState G u w k d hkd x ω t.castSucc) (pathAuthority d α ω t.castSucc)) *
              G.takeoverCostA ⟨k + t.1, by omega⟩ (pathState G u w k d hkd x ω t.castSucc)) := by
  induction d generalizing k x α with
  | zero =>
    simp
  | succ d ih =>
    rw [horizonPathCost_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero]
    have h0_state : pathState G u w k (d + 1) hkd x ω (0 : Fin (d + 1)).castSucc = x := rfl
    have h0_auth : pathAuthority (d + 1) α ω (0 : Fin (d + 1)).castSucc = α := rfl
    have hlast_state :
        pathState G u w k (d + 1) hkd x ω (Fin.last (d + 1)) =
          pathState G u w (k + 1) d (by omega)
            (closedLoopNext G u w ⟨k, by omega⟩ x (ω 0)) (Fin.tail ω) (Fin.last d) :=
      rfl
    have hlast_auth :
        pathAuthority (d + 1) α ω (Fin.last (d + 1)) =
          pathAuthority d (ω 0) (Fin.tail ω) (Fin.last d) :=
      rfl
    rw [h0_state, h0_auth, hlast_state, hlast_auth]
    have hk_eq : ∀ j : Fin d,
        (⟨k + j.succ.1, by omega⟩ : Fin L) = ⟨(k + 1) + j.1, by omega⟩ :=
      fun j ↦ Fin.ext (by simp only [Fin.val_succ]; omega)
    simp_rw [hk_eq, Fin.castSucc_succ, pathState_succ, pathAuthority_succ]
    rw [ih (k + 1) (by omega) (closedLoopNext G u w ⟨k, by omega⟩ x (ω 0)) (ω 0) (Fin.tail ω)]
    ring

/-- Decomposition of the sample-path cost `horizonPathCost` into terminal cost plus the sum of
stage and takeover costs over `t : Fin L`. -/
theorem horizonPathCost_eq_sum {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (x₁ : Fin n → ℝ) (α₁ : Authority) (ω : Fin L → Authority) :
    horizonPathCost G u w πH πA 0 L (by omega) x₁ α₁ ω =
      G.terminalCost (pathState G u w 0 L (by omega) x₁ ω (Fin.last L))
        (pathAuthority L α₁ ω (Fin.last L)) +
        ∑ t : Fin L,
          (G.stageCost t (pathState G u w 0 L (by omega) x₁ ω t.castSucc)
            (pathAuthority L α₁ ω t.castSucc) +
            actionCostIndicator (πH t (pathState G u w 0 L (by omega) x₁ ω t.castSucc)
              (pathAuthority L α₁ ω t.castSucc)) *
              G.takeoverCostH t (pathState G u w 0 L (by omega) x₁ ω t.castSucc) +
            actionCostIndicator (πA t (pathState G u w 0 L (by omega) x₁ ω t.castSucc)
              (pathAuthority L α₁ ω t.castSucc)) *
              G.takeoverCostA t (pathState G u w 0 L (by omega) x₁ ω t.castSucc)) := by
  simpa using horizonPathCost_add_eq_sum G u w πH πA 0 L (by omega) x₁ α₁ ω

end ObjectiveAndSamplePaths

section OptimalityAndEquilibrium

/-- Joint switching policy pair `(πH, πA)` is team-optimal at initial state `(x₁, α₁)` for control
policies `(u, w)` if it minimizes `expectedCost G u w x₁ α₁` over all switching policy pairs. -/
def IsTeamOptimalAt {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (πH πA : SwitchingPolicy L n) : Prop :=
  ∀ πH' πA' : SwitchingPolicy L n,
    expectedCost G u w x₁ α₁ πH πA ≤ expectedCost G u w x₁ α₁ πH' πA'

/-- Definitional equality for `IsTeamOptimalAt`. -/
theorem isTeamOptimalAt_def {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (πH πA : SwitchingPolicy L n) :
    IsTeamOptimalAt G u w x₁ α₁ πH πA =
      (∀ πH' πA' : SwitchingPolicy L n,
        expectedCost G u w x₁ α₁ πH πA ≤ expectedCost G u w x₁ α₁ πH' πA') := rfl

/-- Logical characterization of `IsTeamOptimalAt`. -/
@[simp, grind =]
theorem isTeamOptimalAt_iff {L n m q : ℕ} {G : TakeoverGame L n m q}
    {u : Fin L → (Fin n → ℝ) → Fin m → ℝ} {w : Fin L → (Fin n → ℝ) → Fin q → ℝ}
    {x₁ : Fin n → ℝ} {α₁ : Authority} {πH πA : SwitchingPolicy L n} :
    IsTeamOptimalAt G u w x₁ α₁ πH πA ↔
      ∀ πH' πA' : SwitchingPolicy L n,
        expectedCost G u w x₁ α₁ πH πA ≤ expectedCost G u w x₁ α₁ πH' πA' := Iff.rfl

/-- Joint switching policy pair `(πH, πA)` is globally team-optimal for control policies `(u, w)`
if it is team-optimal at every initial continuous state `x₁` and initial authority `α₁`. -/
def IsTeamOptimalPolicy {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) : Prop :=
  ∀ (x₁ : Fin n → ℝ) (α₁ : Authority), IsTeamOptimalAt G u w x₁ α₁ πH πA

/-- Definitional equality for `IsTeamOptimalPolicy`. -/
theorem isTeamOptimalPolicy_def {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) :
    IsTeamOptimalPolicy G u w πH πA =
      (∀ (x₁ : Fin n → ℝ) (α₁ : Authority), IsTeamOptimalAt G u w x₁ α₁ πH πA) := rfl

/-- Logical characterization of `IsTeamOptimalPolicy`. -/
@[simp, grind =]
theorem isTeamOptimalPolicy_iff {L n m q : ℕ} {G : TakeoverGame L n m q}
    {u : Fin L → (Fin n → ℝ) → Fin m → ℝ} {w : Fin L → (Fin n → ℝ) → Fin q → ℝ}
    {πH πA : SwitchingPolicy L n} :
    IsTeamOptimalPolicy G u w πH πA ↔
      ∀ (x₁ : Fin n → ℝ) (α₁ : Authority), IsTeamOptimalAt G u w x₁ α₁ πH πA := Iff.rfl

/-- Unconstrained switching-policy strategy set `Set.univ` for each player `α : Authority`. -/
def takeoverStrategySet (L n : ℕ) : ∀ _ : Authority, Set (SwitchingPolicy L n) :=
  fun _ ↦ Set.univ

/-- Definitional equality for `takeoverStrategySet`. -/
theorem takeoverStrategySet_def (L n : ℕ) :
    takeoverStrategySet L n = fun _ : Authority ↦ (Set.univ : Set (SwitchingPolicy L n)) := rfl

@[simp] theorem takeoverStrategySet_apply (L n : ℕ) (α : Authority) :
    takeoverStrategySet L n α = Set.univ := rfl

/-- Common-interest utility function for the strategic-form takeover game at `(x₁, α₁)`:
both players receive `- expectedCost G u w x₁ α₁ (s .H) (s .A)`. -/
noncomputable def takeoverUtility {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    Authority → (∀ _ : Authority, SwitchingPolicy L n) → ℝ :=
  fun _ s ↦ - expectedCost G u w x₁ α₁ (s .H) (s .A)

/-- Definitional equality for `takeoverUtility`. -/
theorem takeoverUtility_def {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    takeoverUtility G u w x₁ α₁ =
      fun _ s ↦ - expectedCost G u w x₁ α₁ (s .H) (s .A) := rfl

@[simp] theorem takeoverUtility_apply {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (α : Authority)
    (s : ∀ _ : Authority, SwitchingPolicy L n) :
    takeoverUtility G u w x₁ α₁ α s = - expectedCost G u w x₁ α₁ (s .H) (s .A) := rfl

/-- Bundles a pair `(πH, πA)` of switching policies into a two-player strategy profile indexed by
`Authority`. -/
abbrev strategyProfile {L n : ℕ} (πH πA : SwitchingPolicy L n) :
    ∀ _ : Authority, SwitchingPolicy L n
  | .H => πH
  | .A => πA

/-- Characterization of pure Nash equilibria of `takeoverUtility` via unilateral cost
non-improvement for human and autonomous switching policies. -/
theorem isNashEquilibrium_iff_unilateral_cost {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (s : ∀ _ : Authority, SwitchingPolicy L n) :
    GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁) s ↔
      (∀ πH' : SwitchingPolicy L n,
        expectedCost G u w x₁ α₁ (s .H) (s .A) ≤ expectedCost G u w x₁ α₁ πH' (s .A)) ∧
      (∀ πA' : SwitchingPolicy L n,
        expectedCost G u w x₁ α₁ (s .H) (s .A) ≤ expectedCost G u w x₁ α₁ (s .H) πA') := by
  rw [GameTheory.isNashEquilibrium_iff]
  constructor
  · intro hne
    refine ⟨fun πH' ↦ ?_, fun πA' ↦ ?_⟩
    · have hH := hne .H πH'
      simp only [takeoverUtility_apply, Function.update_self,
        Function.update_of_ne (by decide : Authority.A ≠ .H), neg_le_neg_iff] at hH
      exact hH
    · have hA := hne .A πA'
      simp only [takeoverUtility_apply,
        Function.update_of_ne (by decide : Authority.H ≠ .A),
        Function.update_self, neg_le_neg_iff] at hA
      exact hA
  · rintro ⟨hH, hA⟩ α π'
    cases α with
    | H =>
      simp only [takeoverUtility_apply, Function.update_self,
        Function.update_of_ne (by decide : Authority.A ≠ .H), neg_le_neg_iff]
      exact hH π'
    | A =>
      simp only [takeoverUtility_apply,
        Function.update_of_ne (by decide : Authority.H ≠ .A),
        Function.update_self, neg_le_neg_iff]
      exact hA π'

/-- Every team-optimal switching policy pair `(πH, πA)` at `(x₁, α₁)` induces a pure Nash
equilibrium of the identical-interest takeover game `takeoverUtility G u w x₁ α₁`. -/
theorem isNashEquilibrium_of_isTeamOptimalAt {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) {πH πA : SwitchingPolicy L n}
    (hopt : IsTeamOptimalAt G u w x₁ α₁ πH πA) :
    GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁) (strategyProfile πH πA) := by
  rw [isNashEquilibrium_iff_unilateral_cost]
  exact ⟨fun πH' ↦ hopt πH' πA, fun πA' ↦ hopt πH πA'⟩

/-- Any two-player strategy profile `s` whose `(H, A)` components are team-optimal at `(x₁, α₁)`
is a pure Nash equilibrium of `takeoverUtility G u w x₁ α₁`. -/
theorem isNashEquilibrium_of_isTeamOptimalAt_profile {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (s : ∀ _ : Authority, SwitchingPolicy L n)
    (hopt : IsTeamOptimalAt G u w x₁ α₁ (s .H) (s .A)) :
    GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁) s := by
  rw [isNashEquilibrium_iff_unilateral_cost]
  exact ⟨fun πH' ↦ hopt πH' (s .A), fun πA' ↦ hopt (s .H) πA'⟩

/-- Constrained pure Nash equilibrium on `takeoverStrategySet L n` coincides with unconstrained
pure Nash equilibrium for `takeoverUtility`. -/
theorem isNashEquilibriumOn_takeoverStrategySet_iff {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) (s : ∀ _ : Authority, SwitchingPolicy L n) :
    GameTheory.IsNashEquilibriumOn (takeoverStrategySet L n)
      (takeoverUtility G u w x₁ α₁) s ↔
      GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁) s :=
  GameTheory.isNashEquilibriumOn_univ_iff

/-- Equivalence between pairs of individual switching policies `(SwitchingPolicy L n ×
SwitchingPolicy L n)` and joint single-agent MDP switching policies
`Fin L → (Fin n → ℝ) → Authority → Bool × Bool`. -/
def jointPolicyEquiv (L n : ℕ) :
    (SwitchingPolicy L n × SwitchingPolicy L n) ≃
      (Fin L → (Fin n → ℝ) → Authority → Bool × Bool) where
  toFun p k x α := (p.1 k x α, p.2 k x α)
  invFun π := (fun k x α ↦ (π k x α).1, fun k x α ↦ (π k x α).2)
  left_inv p := by ext <;> rfl
  right_inv π := by ext <;> rfl

@[simp] theorem jointPolicyEquiv_apply (L n : ℕ) (p : SwitchingPolicy L n × SwitchingPolicy L n)
    (k : Fin L) (x : Fin n → ℝ) (α : Authority) :
    jointPolicyEquiv L n p k x α = (p.1 k x α, p.2 k x α) := rfl

@[simp] theorem jointPolicyEquiv_symm_apply (L n : ℕ)
    (π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool) :
    (jointPolicyEquiv L n).symm π =
      (fun k x α ↦ (π k x α).1, fun k x α ↦ (π k x α).2) := rfl

/-- Single-agent MDP expected cost for a joint switching policy
`π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool`. -/
noncomputable def expectedCostMDP {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority)
    (π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool) : ℝ :=
  expectedCost G u w x₁ α₁ (fun k x α ↦ (π k x α).1) (fun k x α ↦ (π k x α).2)

/-- Definitional equality for `expectedCostMDP`. -/
theorem expectedCostMDP_def {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority)
    (π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool) :
    expectedCostMDP G u w x₁ α₁ π =
      expectedCost G u w x₁ α₁ (fun k x α ↦ (π k x α).1) (fun k x α ↦ (π k x α).2) := rfl

/-- Equivalence between two-agent cooperative optimization over `SwitchingPolicy L n ×
SwitchingPolicy L n` and single-agent MDP optimization over
`Fin L → (Fin n → ℝ) → Authority → Bool × Bool`. -/
theorem mdp_equivalence {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    sInf (Set.range fun p : SwitchingPolicy L n × SwitchingPolicy L n ↦
      expectedCost G u w x₁ α₁ p.1 p.2) =
    sInf (Set.range fun π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool ↦
      expectedCostMDP G u w x₁ α₁ π) := by
  have hrange :
      (Set.range fun p : SwitchingPolicy L n × SwitchingPolicy L n ↦
        expectedCost G u w x₁ α₁ p.1 p.2) =
      Set.range fun π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool ↦
        expectedCostMDP G u w x₁ α₁ π := by
    ext r
    simp only [Set.mem_range, expectedCostMDP_def]
    constructor
    · rintro ⟨⟨πH, πA⟩, rfl⟩
      exact ⟨jointPolicyEquiv L n (πH, πA), rfl⟩
    · rintro ⟨π, rfl⟩
      exact ⟨(jointPolicyEquiv L n).symm π, rfl⟩
  rw [hrange]

/-- Existence of a team-optimal switching policy pair `(πH, πA)` at `(x₁, α₁)` is equivalent to
existence of an optimal single-agent MDP policy for `expectedCostMDP`. -/
theorem exists_isTeamOptimalAt_iff_mdp {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    (∃ p : SwitchingPolicy L n × SwitchingPolicy L n,
      IsTeamOptimalAt G u w x₁ α₁ p.1 p.2) ↔
    (∃ π : Fin L → (Fin n → ℝ) → Authority → Bool × Bool,
      ∀ π' : Fin L → (Fin n → ℝ) → Authority → Bool × Bool,
        expectedCostMDP G u w x₁ α₁ π ≤ expectedCostMDP G u w x₁ α₁ π') := by
  constructor
  · rintro ⟨⟨πH, πA⟩, hopt⟩
    exact ⟨jointPolicyEquiv L n (πH, πA), fun π' ↦ hopt _ _⟩
  · rintro ⟨π, hopt⟩
    refine ⟨(jointPolicyEquiv L n).symm π, fun πH' πA' ↦ ?_⟩
    exact hopt (jointPolicyEquiv L n (πH', πA'))

end OptimalityAndEquilibrium

section NonVacuity

/-- Non-vacuity witness showing that `TakeoverGame 2 2 1 1` with `HasUnitOverrideProb` and
`HasNonnegCosts` is inhabited by a concrete two-dimensional, two-step controlled system. -/
theorem nonempty_takeoverGame_witness :
    ∃ G : TakeoverGame 2 2 1 1, G.HasUnitOverrideProb ∧ G.HasNonnegCosts := by
  refine ⟨{
    dynamicsH := fun _ x u i ↦ x i + u 0
    dynamicsA := fun _ x w i ↦ x i + w 0
    overrideProb := fun _ ↦ 1 / 2
    stageCost := fun _ x _ ↦ ∑ i : Fin 2, (x i) ^ 2
    terminalCost := fun x _ ↦ ∑ i : Fin 2, (x i) ^ 2
    takeoverCostH := fun _ x ↦ 1 + ∑ i : Fin 2, (x i) ^ 2
    takeoverCostA := fun _ x ↦ 1 + ∑ i : Fin 2, (x i) ^ 2
  }, ?_, ?_⟩
  · rw [TakeoverGame.hasUnitOverrideProb_iff]
    intro k
    norm_num
  · rw [TakeoverGame.hasNonnegCosts_iff]
    refine ⟨fun _ x _ ↦ ?_, fun x _ ↦ ?_, fun _ x ↦ ?_, fun _ x ↦ ?_⟩ <;> positivity

/-- Joint non-vacuity witness exhibiting a `TakeoverGame 2 2 1 1` satisfying
`HasUnitOverrideProb` and `HasNonnegCosts` together with a globally team-optimal switching policy
pair that induces a pure Nash equilibrium at every initial state. -/
theorem exists_teamOptimal_and_nashEquilibrium_witness :
    ∃ (G : TakeoverGame 2 2 1 1)
      (u : Fin 2 → (Fin 2 → ℝ) → Fin 1 → ℝ) (w : Fin 2 → (Fin 2 → ℝ) → Fin 1 → ℝ)
      (πH πA : SwitchingPolicy 2 2),
      G.HasUnitOverrideProb ∧ G.HasNonnegCosts ∧
        IsTeamOptimalPolicy G u w πH πA ∧
        ∀ x₁ α₁, GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁)
          (strategyProfile πH πA) := by
  let G : TakeoverGame 2 2 1 1 := {
    dynamicsH := fun _ x u i ↦ x i + u 0
    dynamicsA := fun _ x w i ↦ x i + w 0
    overrideProb := fun _ ↦ 1 / 2
    stageCost := fun _ _ _ ↦ 0
    terminalCost := fun _ _ ↦ 0
    takeoverCostH := fun _ _ ↦ 1
    takeoverCostA := fun _ _ ↦ 1
  }
  let u : Fin 2 → (Fin 2 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let w : Fin 2 → (Fin 2 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let πIdle : SwitchingPolicy 2 2 := fun _ _ _ ↦ false
  have hp : G.HasUnitOverrideProb := fun _ ↦ by norm_num
  have hc : G.HasNonnegCosts :=
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one⟩
  have hidle : ∀ (k : ℕ) (hk : k ≤ 2) (x : Fin 2 → ℝ) (α : Authority),
      expectedCostFrom G u w πIdle πIdle k hk x α = 0 := by
    intro k hk x α
    rcases k with _ | _ | _ | k
    · rw [expectedCostFrom_lt G u w πIdle πIdle hk (by decide)]
      simp only [G, πIdle, actionCostIndicator_false, zero_mul, add_zero, zero_add,
        Authority.sum_eq, switchProb_H, switchProb_A, closedLoopNext_H, closedLoopNext_A]
      rw [expectedCostFrom_lt G u w πIdle πIdle (by decide) (by decide),
        expectedCostFrom_lt G u w πIdle πIdle (by decide) (by decide)]
      simp [G, πIdle]
    · rw [expectedCostFrom_lt G u w πIdle πIdle hk (by decide)]
      simp [G, πIdle]
    · simp [G]
    · omega
  have hopt : IsTeamOptimalPolicy G u w πIdle πIdle := by
    intro x₁ α₁ πH' πA'
    rw [expectedCost_def, hidle 0 (Nat.zero_le 2) x₁ α₁]
    exact expectedCost_nonneg hp hc u w x₁ α₁ πH' πA'
  exact ⟨G, u, w, πIdle, πIdle, hp, hc, hopt,
    fun x₁ α₁ ↦ isNashEquilibrium_of_isTeamOptimalAt G u w x₁ α₁ (hopt x₁ α₁)⟩

end NonVacuity

end Papers.arxiv_2608_16311

end
