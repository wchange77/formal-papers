module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sandeep Banik and Naira Hovakimyan, "Flip-Team: Cooperative Takeover Games with Stochastic Human
Override", arXiv:2608.16311 (v1), https://arxiv.org/abs/2608.16311. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_16311.GeneralValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-System Team-Optimal Switching Policies, Bellman Optimality, and Threshold Monotonicity

Formalizes the Bellman optimality principle, team-optimal switching policy characterization,
threshold sensitivity remark, and the Pareto-dominated Nash equilibrium counterexample + sharp
team-optimality theorem for Section III of Sandeep Banik
and Naira Hovakimyan, *Flip-Team: Cooperative Takeover Games with Stochastic Human Override*
(`arXiv:2608.16311v1`, `FT_general_system.tex`).

## Main declarations

- `Papers.arxiv_2608_16311.optimalValueFrom`, `Papers.arxiv_2608_16311.optimalPolicyH`,
  `Papers.arxiv_2608_16311.optimalPolicyA`: exact Bellman value recursion via `matrixVal` and
  the Pareto-dominant threshold switching policies replacing `h_k(x) / p_k` by
  `min (h_k(x) / p_k) (h_k(x) + a_k(x))` in autonomous mode `A`.
- `Papers.arxiv_2608_16311.optimalValueFrom_le_expectedCostFrom`,
  `Papers.arxiv_2608_16311.expectedCostFrom_optimalPolicy`,
  `Papers.arxiv_2608_16311.optimalPolicy_isTeamOptimalPolicy`,
  `Papers.arxiv_2608_16311.optimalPolicy_isNashEquilibrium`: dynamic programming optimality
  proof establishing that `(optimalPolicyH, optimalPolicyA)` is both globally team-optimal and a
  pure Nash equilibrium at every initial state.
- `Papers.arxiv_2608_16311.paperPolicy_eq_optimalPolicy_of_threshold_le`,
  `Papers.arxiv_2608_16311.paperPolicy_isTeamOptimalPolicy_of_threshold_le`: equivalence of
  `(paperPolicyH, paperPolicyA)` with `(optimalPolicyH, optimalPolicyA)` whenever
  `h_k(x) / p_k ≤ a_k(x) / (1 - p_k)`.
- `Papers.arxiv_2608_16311.paperPolicy_not_teamOptimal_counterexample`: explicit
  one-dimensional, one-step `TakeoverGame` satisfying `HasUnitOverrideProb` and `HasNonnegCosts`
  where `(paperPolicyH, paperPolicyA)` selects `{0, 0}` with cost `7 / 10` while `{1, 1}`
  achieves `11 / 20`.
- `Papers.arxiv_2608_16311.overrideThresholdH_antitone`,
  `Papers.arxiv_2608_16311.handoffThresholdA_monotone`: monotonicity of the human override and
  autonomous handoff thresholds in the override probability `p_k`.

## Source correspondence

- `FT_general_system.tex` (lines 25–56, 69–142, 211–213):
  - `\label{eq:V_k^0_cost_to_go}`, `\label{th:NE_Val_gen_FDC}`:
    `optimalValueFrom`, `optimalPolicyH`, `optimalPolicyA`, `optimalPolicy_isTeamOptimalPolicy`,
    `optimalPolicy_isNashEquilibrium`, `paperPolicy_isTeamOptimalPolicy_of_threshold_le`,
    `paperPolicy_not_teamOptimal_counterexample`.
  - Unnumbered Remark on threshold modulation (lines 211–213): `overrideThresholdH_antitone`,
    `handoffThresholdA_monotone`.

## Formalization Notes

See `paperPolicy_not_teamOptimal_counterexample` and `README.md#formalization-notes` (Item 1)
for the exact counterexample and sharp repair to `\label{th:NE_Val_gen_FDC}` when
`a_k(x) / (1 - p_k) < h_k(x) / p_k`.
-/

public section

namespace Papers.arxiv_2608_16311

section BellmanOptimality

/-- Exact backward Bellman optimal value recursion `V_k^α(x)` defined via `matrixVal`. -/
noncomputable def optimalValueFrom {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) : ℝ :=
  if hEq : k = L then
    G.terminalCost x α
  else
    let hlt : k < L := lt_of_le_of_ne hk hEq
    let kFin : Fin L := ⟨k, hlt⟩
    let vH := optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H
    let vA := optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A
    G.stageCost kFin x α +
      matrixVal (costToGoMatrix α vH vA (G.takeoverCostH kFin x)
        (G.takeoverCostA kFin x) (G.overrideProb kFin))
termination_by L - k

@[simp]
theorem optimalValueFrom_self {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (hk : L ≤ L) (x : Fin n → ℝ) (α : Authority) :
    optimalValueFrom G u w L hk x α = G.terminalCost x α := by
  rw [optimalValueFrom]
  exact dite_eq_left rfl

/-- One-step Bellman equation for `optimalValueFrom` when `k < L`. -/
theorem optimalValueFrom_lt {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    {k : ℕ} (hk : k ≤ L) (hlt : k < L) (x : Fin n → ℝ) (α : Authority) :
    let kFin : Fin L := ⟨k, hlt⟩
    let vH := optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H
    let vA := optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A
    optimalValueFrom G u w k hk x α =
      G.stageCost kFin x α +
        matrixVal (costToGoMatrix α vH vA (G.takeoverCostH kFin x)
          (G.takeoverCostA kFin x) (G.overrideProb kFin)) := by
  rw [optimalValueFrom]
  exact dite_eq_right fun hEq ↦ absurd hEq hlt.ne

/-- Team-optimal human switching policy using the Pareto-dominant threshold
`min (h_k(x) / p_k) (h_k(x) + a_k(x))` in mode `A`. -/
noncomputable def optimalPolicyH {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    SwitchingPolicy L n :=
  fun k x α ↦
    let vH := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
    let vA := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
    let vTilde := vA - vH
    let h := G.takeoverCostH k x
    let a := G.takeoverCostA k x
    let p := G.overrideProb k
    match α with
    | .H => if vTilde + h + a > 0 then false else true
    | .A => if vTilde < min (h / p) (h + a) then false else true

/-- Team-optimal autonomous switching policy using the Pareto-dominant threshold
`min (h_k(x) / p_k) (h_k(x) + a_k(x))` in mode `A`. -/
noncomputable def optimalPolicyA {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    SwitchingPolicy L n :=
  fun k x α ↦
    let vH := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
    let vA := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
    let vTilde := vA - vH
    let h := G.takeoverCostH k x
    let a := G.takeoverCostA k x
    let p := G.overrideProb k
    match α with
    | .H => if vTilde + h + a > 0 then false else true
    | .A =>
      if vTilde < min (h / p) (h + a) then false
      else if vTilde ≤ a / (1 - p) then false
      else true

@[simp]
theorem optimalPolicyH_H {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    optimalPolicyH G u w k x .H =
      let vH := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      if (vA - vH) + G.takeoverCostH k x + G.takeoverCostA k x > 0 then false else true := by
  rw [optimalPolicyH]

@[simp]
theorem optimalPolicyA_H {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    optimalPolicyA G u w k x .H =
      let vH := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      if (vA - vH) + G.takeoverCostH k x + G.takeoverCostA k x > 0 then false else true := by
  rw [optimalPolicyA]

@[simp]
theorem optimalPolicyH_A {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    optimalPolicyH G u w k x .A =
      let vH := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      let h := G.takeoverCostH k x
      let a := G.takeoverCostA k x
      if (vA - vH) < min (h / G.overrideProb k) (h + a) then false else true := by
  rw [optimalPolicyH]

@[simp]
theorem optimalPolicyA_A {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    optimalPolicyA G u w k x .A =
      let vH := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := optimalValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      let vTilde := vA - vH
      let h := G.takeoverCostH k x
      let a := G.takeoverCostA k x
      if vTilde < min (h / G.overrideProb k) (h + a) then false
      else if vTilde ≤ a / (1 - G.overrideProb k) then false
      else true := by
  rw [optimalPolicyA]

/-- The mode-`H` threshold action pair attains `matrixVal (costToGoMatrixH vH vA h a)`. -/
theorem optimalAction_H_eq_matrixVal {vH vA h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) :
    let b : Bool := if (vA - vH) + h + a > 0 then false else true
    costToGoMatrixH vH vA h a (actionIndex b) (actionIndex b) =
      matrixVal (costToGoMatrixH vH vA h a) := by
  intro b
  rw [matrixVal_costToGoMatrixH hh ha]
  by_cases hcond : (vA - vH) + h + a > 0
  · have hb : b = false := by simp only [b, hcond, ↓reduceIte]
    rw [hb, actionIndex_false, costToGoMatrixH_zero_zero, eq_comm, min_eq_left_iff]
    linarith
  · have hb : b = true := by simp only [b, hcond, ↓reduceIte]
    rw [hb, actionIndex_true, costToGoMatrixH_one_one, eq_comm, min_eq_right_iff]
    linarith

/-- The repaired mode-`A` threshold action pair attains
`matrixVal (costToGoMatrixA vH vA h a p)`. -/
theorem optimalAction_A_eq_matrixVal {vH vA h a p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 ≤ a) :
    let vTilde := vA - vH
    let thresh := min (h / p) (h + a)
    let bH : Bool := if vTilde < thresh then false else true
    let bA : Bool :=
      if vTilde < thresh then false
      else if vTilde ≤ a / (1 - p) then false
      else true
    costToGoMatrixA vH vA h a p (actionIndex bH) (actionIndex bA) =
      matrixVal (costToGoMatrixA vH vA h a p) := by
  intro vTilde thresh bH bA
  rw [matrixVal_costToGoMatrixA ha]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  by_cases h1 : vTilde < thresh
  · have hbH : bH = false := by simp only [bH, h1, ↓reduceIte]
    have hbA : bA = false := by simp only [bA, h1, ↓reduceIte]
    have hlt_hp : vTilde < h / p := lt_of_lt_of_le h1 (min_le_left _ _)
    have hlt_ha : vTilde < h + a := lt_of_lt_of_le h1 (min_le_right _ _)
    have hpv : vA ≤ p * vH + (1 - p) * vA + h := by
      have hmul : vTilde * p < h := (lt_div_iff₀ hp0).mp hlt_hp
      nlinarith
    have hva : vA ≤ vH + h + a := by linarith
    rw [hbH, hbA, actionIndex_false, costToGoMatrixA_zero_zero,
      min_eq_left (le_min hpv hva)]
  · have hbH : bH = true := by simp only [bH, h1, ↓reduceIte]
    have hge_thresh : thresh ≤ vTilde := le_of_not_gt h1
    by_cases h2 : vTilde ≤ a / (1 - p)
    · have hbA : bA = false := by simp only [bA, h1, h2, ↓reduceIte]
      have hge_hp : h / p ≤ vTilde := by
        by_contra hlt_hp
        have hlt_hp' : vTilde < h / p := lt_of_not_ge hlt_hp
        have hle_ha : h + a ≤ vTilde := by
          dsimp only [thresh] at hge_thresh
          rcases min_cases (h / p) (h + a) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hge_thresh
            exact absurd hge_thresh (not_le_of_gt hlt_hp')
          · rw [hmin] at hge_thresh
            exact hge_thresh
        have hmul1 : vTilde * (1 - p) ≤ a := (le_div_iff₀ h1p).mp h2
        have hmul2 : vTilde * p < h := (lt_div_iff₀ hp0).mp hlt_hp'
        linarith
      have hle1 : p * vH + (1 - p) * vA + h ≤ vA := by
        have hmul : h ≤ vTilde * p := (div_le_iff₀ hp0).mp hge_hp
        nlinarith
      have hle2 : p * vH + (1 - p) * vA + h ≤ vH + h + a := by
        have hmul : vTilde * (1 - p) ≤ a := (le_div_iff₀ h1p).mp h2
        nlinarith
      rw [hbH, hbA, actionIndex_true, actionIndex_false, costToGoMatrixA_one_zero,
        min_eq_left hle2, min_eq_right hle1]
    · have hbA : bA = true := by simp only [bA, h1, h2, ↓reduceIte]
      have hlt_a : a / (1 - p) < vTilde := lt_of_not_ge h2
      have hge_ha : h + a ≤ vTilde := by
        by_contra hlt_ha
        have hlt_ha' : vTilde < h + a := lt_of_not_ge hlt_ha
        have hle_hp : h / p ≤ vTilde := by
          dsimp only [thresh] at hge_thresh
          rcases min_cases (h / p) (h + a) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hge_thresh
            exact hge_thresh
          · rw [hmin] at hge_thresh
            exact absurd hge_thresh (not_le_of_gt hlt_ha')
        have hmul1 : h ≤ vTilde * p := (div_le_iff₀ hp0).mp hle_hp
        have hmul2 : a < vTilde * (1 - p) := (div_lt_iff₀ h1p).mp hlt_a
        linarith
      have hle1 : vH + h + a ≤ vA := by linarith
      have hle2 : vH + h + a ≤ p * vH + (1 - p) * vA + h := by
        have hmul : a < vTilde * (1 - p) := (div_lt_iff₀ h1p).mp hlt_a
        nlinarith
      rw [hbH, hbA, actionIndex_true, costToGoMatrixA_one_one,
        min_eq_right hle2, min_eq_right hle1]

/-- Lower bound (Bellman optimality inequality): no switching policy pair `(πH, πA)` can achieve
strictly lower expected cost-to-go than `optimalValueFrom`. -/
theorem optimalValueFrom_le_expectedCostFrom {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n) (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    optimalValueFrom G u w k hk x α ≤ expectedCostFrom G u w πH πA k hk x α := by
  by_cases hEq : k = L
  · subst hEq
    rw [optimalValueFrom_self, expectedCostFrom_self]
  · have hlt : k < L := lt_of_le_of_ne hk hEq
    let kFin : Fin L := ⟨k, hlt⟩
    have hprob := hp kFin
    rw [optimalValueFrom_lt G u w hk hlt x α,
      expectedCostFrom_lt G u w πH πA hk hlt x α,
      stagePlusContinuation_eq_costToGoMatrix]
    simp only [closedLoopNext_H, closedLoopNext_A]
    have hval := matrixVal_le
      (costToGoMatrix α
        (optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
        (optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
        (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin))
      (actionIndex (πH kFin x α)) (actionIndex (πA kFin x α))
    have ihH := optimalValueFrom_le_expectedCostFrom G hp u w πH πA (k + 1) hlt
      (G.dynamicsH kFin x (u kFin x)) .H
    have ihA := optimalValueFrom_le_expectedCostFrom G hp u w πH πA (k + 1) hlt
      (G.dynamicsA kFin x (w kFin x)) .A
    have hmono :
        costToGoMatrix α
          (optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
          (optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
          (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
          (actionIndex (πH kFin x α)) (actionIndex (πA kFin x α)) ≤
        costToGoMatrix α
          (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
          (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
          (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
          (actionIndex (πH kFin x α)) (actionIndex (πA kFin x α)) := by
      rw [costToGoMatrix_actionIndex, costToGoMatrix_actionIndex]
      have hprobH := switchProb_nonneg hprob.1.le hprob.2.le α
        (πH kFin x α) (πA kFin x α) .H
      have hprobA := switchProb_nonneg hprob.1.le hprob.2.le α
        (πH kFin x α) (πA kFin x α) .A
      nlinarith
    linarith
termination_by L - k

/-- Attainment: `(optimalPolicyH, optimalPolicyA)` attains `optimalValueFrom` at every step
`k ≤ L`, state `x`, and authority `α`. -/
theorem expectedCostFrom_optimalPolicy {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    expectedCostFrom G u w (optimalPolicyH G u w) (optimalPolicyA G u w) k hk x α =
      optimalValueFrom G u w k hk x α := by
  by_cases hEq : k = L
  · subst hEq
    rw [expectedCostFrom_self, optimalValueFrom_self]
  · have hlt : k < L := lt_of_le_of_ne hk hEq
    let kFin : Fin L := ⟨k, hlt⟩
    have hprob := hp kFin
    have hh := hc.2.2.1 kFin x
    have ha := hc.2.2.2 kFin x
    rw [expectedCostFrom_lt G u w (optimalPolicyH G u w) (optimalPolicyA G u w) hk hlt x α,
      optimalValueFrom_lt G u w hk hlt x α,
      stagePlusContinuation_eq_costToGoMatrix]
    simp only [closedLoopNext_H, closedLoopNext_A,
      expectedCostFrom_optimalPolicy G hp hc u w (k + 1) hlt _ .H,
      expectedCostFrom_optimalPolicy G hp hc u w (k + 1) hlt _ .A]
    congr 1
    cases α with
    | H =>
      rw [optimalPolicyH_H, optimalPolicyA_H]
      exact optimalAction_H_eq_matrixVal hh ha
    | A =>
      rw [optimalPolicyH_A, optimalPolicyA_A]
      exact optimalAction_A_eq_matrixVal hprob.1 hprob.2 ha
termination_by L - k

/-- Repaired general-system theorem: under `HasUnitOverrideProb` and `HasNonnegCosts`,
`(optimalPolicyH, optimalPolicyA)` is globally team-optimal (`IsTeamOptimalPolicy`). -/
theorem optimalPolicy_isTeamOptimalPolicy {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    IsTeamOptimalPolicy G u w (optimalPolicyH G u w) (optimalPolicyA G u w) := by
  intro x₁ α₁ πH' πA'
  rw [expectedCost_def, expectedCost_def,
    expectedCostFrom_optimalPolicy G hp hc u w 0 (Nat.zero_le L) x₁ α₁]
  exact optimalValueFrom_le_expectedCostFrom G hp u w πH' πA' 0 (Nat.zero_le L) x₁ α₁

/-- `(optimalPolicyH, optimalPolicyA)` also induces a pure Nash equilibrium at every initial
state `(x₁, α₁)`. -/
theorem optimalPolicy_isNashEquilibrium {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁)
      (strategyProfile (optimalPolicyH G u w) (optimalPolicyA G u w)) :=
  isNashEquilibrium_of_isTeamOptimalAt G u w x₁ α₁
    (optimalPolicy_isTeamOptimalPolicy G hp hc u w x₁ α₁)

end BellmanOptimality

section ThresholdConditionAndCounterexample

private lemma min_div_eq_left_of_div_le {h a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hle : h / p ≤ a / (1 - p)) : min (h / p) (h + a) = h / p := by
  rw [min_eq_left_iff]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hmul : h * (1 - p) ≤ a * p := by
    have h1 : h ≤ (a / (1 - p)) * p := (div_le_iff₀ hp0).mp hle
    have h2 : (a / (1 - p)) * p * (1 - p) = a * p := by field_simp
    nlinarith
  have hdiv : h / p ≤ h + a := by
    rw [div_le_iff₀ hp0]
    linarith
  exact hdiv

/-- Whenever `h_k(x) / p_k ≤ a_k(x) / (1 - p_k)` holds everywhere under `HasNonnegCosts`,
`paperValueFrom` and `(paperPolicyH, paperPolicyA)` coincide identically with `optimalValueFrom`
and `(optimalPolicyH, optimalPolicyA)`. -/
theorem paperPolicy_eq_optimalPolicy_of_threshold_le {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (hthr : ∀ (k : Fin L) (x : Fin n → ℝ),
      G.takeoverCostH k x / G.overrideProb k ≤
        G.takeoverCostA k x / (1 - G.overrideProb k))
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    (∀ (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority),
      paperValueFrom G u w k hk x α = optimalValueFrom G u w k hk x α) ∧
      paperPolicyH G u w = optimalPolicyH G u w ∧
      paperPolicyA G u w = optimalPolicyA G u w := by
  have hval : ∀ (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority),
      paperValueFrom G u w k hk x α = optimalValueFrom G u w k hk x α := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      intro x α
      rw [paperValueFrom_self, optimalValueFrom_self]
    | of_succ k hlt ih =>
      intro x α
      let kFin : Fin L := ⟨k, hlt⟩
      have hk' : k ≤ L := hlt.le
      have hprob := hp kFin
      have hh := hc.2.2.1 kFin x
      have ha := hc.2.2.2 kFin x
      have ihH := ih (G.dynamicsH kFin x (u kFin x)) .H
      have ihA := ih (G.dynamicsA kFin x (w kFin x)) .A
      cases α with
      | H =>
        rw [paperValueFrom_lt_H G u w hk' hlt x, optimalValueFrom_lt G u w hk' hlt x .H,
          costToGoMatrix_H, matrixVal_costToGoMatrixH hh ha]
        dsimp only [kFin]
        rw [ihH, ihA]
        split_ifs with hcond
        · rw [min_eq_left (by linarith)]
        · rw [min_eq_right (by linarith)]
          ring
      | A =>
        rw [paperValueFrom_lt_A G u w hk' hlt x, optimalValueFrom_lt G u w hk' hlt x .A,
          costToGoMatrix_A, matrixVal_costToGoMatrixA ha]
        dsimp only [kFin]
        rw [ihH, ihA]
        have h1p : 0 < 1 - G.overrideProb kFin := sub_pos.mpr hprob.2
        have hmin :
            min (G.takeoverCostH kFin x / G.overrideProb kFin)
              (G.takeoverCostH kFin x + G.takeoverCostA kFin x) =
              G.takeoverCostH kFin x / G.overrideProb kFin :=
          min_div_eq_left_of_div_le hprob.1 hprob.2 (hthr kFin x)
        have hle_sum :
            G.takeoverCostH kFin x / G.overrideProb kFin ≤
              G.takeoverCostH kFin x + G.takeoverCostA kFin x :=
          hmin ▸ min_le_right _ _
        dsimp only [kFin] at *
        split_ifs with h1 h2
        · have hpv :
              G.overrideProb kFin *
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
              (1 - G.overrideProb kFin) *
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A +
              G.takeoverCostH kFin x >
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A := by
            have hmul := (lt_div_iff₀ hprob.1).mp h1
            nlinarith
          have hva :
              optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
                G.takeoverCostH kFin x + G.takeoverCostA kFin x >
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A := by
            dsimp only [kFin]
            linarith
          rw [min_eq_left (le_min hpv.le hva.le)]
        · have hge1 := le_of_not_gt h1
          have hle1 :
              G.overrideProb kFin *
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
              (1 - G.overrideProb kFin) *
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A +
              G.takeoverCostH kFin x ≤
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A := by
            have hmul := (div_le_iff₀ hprob.1).mp hge1
            nlinarith
          have hle2 :
              G.overrideProb kFin *
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
              (1 - G.overrideProb kFin) *
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A +
              G.takeoverCostH kFin x ≤
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
                  G.takeoverCostH kFin x + G.takeoverCostA kFin x := by
            have hmul := (le_div_iff₀ h1p).mp h2
            nlinarith
          rw [min_eq_left hle2, min_eq_right hle1]
          ring
        · have hge1 := le_of_not_gt h1
          have hgt2 := lt_of_not_ge h2
          have hmul1 := (div_le_iff₀ hprob.1).mp hge1
          have hmul2 := (div_lt_iff₀ h1p).mp hgt2
          have hle1 :
              optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
                G.takeoverCostH kFin x + G.takeoverCostA kFin x ≤
                optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A := by
            nlinarith
          have hle2 :
              optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
                G.takeoverCostH kFin x + G.takeoverCostA kFin x ≤
                G.overrideProb kFin *
                  optimalValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H +
                (1 - G.overrideProb kFin) *
                  optimalValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A +
                G.takeoverCostH kFin x := by
            nlinarith
          rw [min_eq_right hle2, min_eq_right hle1]
          ring
  refine ⟨hval, ?_, ?_⟩
  · ext k x α
    have hprob := hp k
    have hmin := min_div_eq_left_of_div_le hprob.1 hprob.2 (hthr k x)
    cases α with
    | H =>
      simp only [paperPolicyH_H, optimalPolicyH_H, hval]
    | A =>
      simp only [paperPolicyH_A, optimalPolicyH_A, hval, hmin]
  · ext k x α
    have hprob := hp k
    have hmin := min_div_eq_left_of_div_le hprob.1 hprob.2 (hthr k x)
    cases α with
    | H =>
      simp only [paperPolicyA_H, optimalPolicyA_H, hval]
    | A =>
      simp only [paperPolicyA_A, optimalPolicyA_A, hval, hmin]

/-- Whenever `h_k(x) / p_k ≤ a_k(x) / (1 - p_k)` holds everywhere under `HasNonnegCosts`,
`(paperPolicyH, paperPolicyA)` is globally team-optimal. -/
theorem paperPolicy_isTeamOptimalPolicy_of_threshold_le {L n m q : ℕ}
    (G : TakeoverGame L n m q) (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (hthr : ∀ (k : Fin L) (x : Fin n → ℝ),
      G.takeoverCostH k x / G.overrideProb k ≤
        G.takeoverCostA k x / (1 - G.overrideProb k))
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    IsTeamOptimalPolicy G u w (paperPolicyH G u w) (paperPolicyA G u w) := by
  obtain ⟨_, hH, hA⟩ := paperPolicy_eq_optimalPolicy_of_threshold_le G hp hc hthr u w
  rw [hH, hA]
  exact optimalPolicy_isTeamOptimalPolicy G hp hc u w

/-- Counterexample showing that when `a_k(x) / (1 - p_k) < h_k(x) / p_k`, `(paperPolicyH,
paperPolicyA)` can select the Pareto-dominated Nash equilibrium `{0, 0}` instead of `{1, 1}`,
failing team-optimality on a genuine one-step, one-dimensional `TakeoverGame` satisfying
`HasUnitOverrideProb` and `HasNonnegCosts`. -/
theorem paperPolicy_not_teamOptimal_counterexample :
    ∃ (G : TakeoverGame 1 1 1 1)
      (u : Fin 1 → (Fin 1 → ℝ) → Fin 1 → ℝ) (w : Fin 1 → (Fin 1 → ℝ) → Fin 1 → ℝ)
      (x₁ : Fin 1 → ℝ),
      G.HasUnitOverrideProb ∧ G.HasNonnegCosts ∧
        expectedCost G u w x₁ .A (optimalPolicyH G u w) (optimalPolicyA G u w) <
          expectedCost G u w x₁ .A (paperPolicyH G u w) (paperPolicyA G u w) ∧
        ¬ IsTeamOptimalPolicy G u w (paperPolicyH G u w) (paperPolicyA G u w) := by
  let G : TakeoverGame 1 1 1 1 := {
    dynamicsH := fun _ x _ ↦ x
    dynamicsA := fun _ x _ ↦ x
    overrideProb := fun _ ↦ 2 / 5
    stageCost := fun _ _ _ ↦ 0
    terminalCost := fun _ α ↦ match α with | .H => 0 | .A => 7 / 10
    takeoverCostH := fun _ _ ↦ 7 / 20
    takeoverCostA := fun _ _ ↦ 1 / 5
  }
  let u : Fin 1 → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let w : Fin 1 → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hp : G.HasUnitOverrideProb := fun _ ↦ by norm_num
  have hc : G.HasNonnegCosts := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ α ↦ ?_, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
    cases α <;> norm_num
  have hpaper :
      expectedCost G u w x₁ .A (paperPolicyH G u w) (paperPolicyA G u w) = 7 / 10 := by
    rw [expectedCost_paperPolicy, paperValueFrom_lt_A G u w (Nat.zero_le 1) Nat.zero_lt_one x₁]
    simp only [paperValueFrom_self, G]
    norm_num
  have hopt :
      expectedCost G u w x₁ .A (optimalPolicyH G u w) (optimalPolicyA G u w) = 11 / 20 := by
    rw [expectedCost_def,
      expectedCostFrom_optimalPolicy G hp hc u w 0 (Nat.zero_le 1) x₁ .A,
      optimalValueFrom_lt G u w (Nat.zero_le 1) Nat.zero_lt_one x₁ .A]
    simp only [optimalValueFrom_self, costToGoMatrix_A]
    rw [matrixVal_costToGoMatrixA (by norm_num)]
    simp only [G]
    norm_num
  have hlt :
      expectedCost G u w x₁ .A (optimalPolicyH G u w) (optimalPolicyA G u w) <
        expectedCost G u w x₁ .A (paperPolicyH G u w) (paperPolicyA G u w) := by
    linarith
  have hnot : ¬ IsTeamOptimalPolicy G u w (paperPolicyH G u w) (paperPolicyA G u w) := by
    intro hteam
    have hle := hteam x₁ .A (optimalPolicyH G u w) (optimalPolicyA G u w)
    linarith
  exact ⟨G, u, w, x₁, hp, hc, hlt, hnot⟩

/-- Monotonicity of the human override threshold `h / p`: higher override probability `p₁ ≤ p₂`
lowers the required cost-to-go advantage for human override (`h / p₂ ≤ h / p₁`). -/
theorem overrideThresholdH_antitone {h p₁ p₂ : ℝ} (hh : 0 ≤ h) (hp₁ : 0 < p₁)
    (hp : p₁ ≤ p₂) : h / p₂ ≤ h / p₁ :=
  div_le_div_of_nonneg_left hh hp₁ hp

/-- Monotonicity of the autonomous handoff threshold `a / (1 - p)`: higher override probability
`p₁ ≤ p₂ < 1` raises the upper threshold (`a / (1 - p₁) ≤ a / (1 - p₂)`). -/
theorem handoffThresholdA_monotone {a p₁ p₂ : ℝ} (ha : 0 ≤ a) (hp₂ : p₂ < 1)
    (hp : p₁ ≤ p₂) : a / (1 - p₁) ≤ a / (1 - p₂) :=
  div_le_div_of_nonneg_left ha (sub_pos.mpr hp₂) (sub_le_sub_left hp 1)

end ThresholdConditionAndCounterexample

end Papers.arxiv_2608_16311

end

