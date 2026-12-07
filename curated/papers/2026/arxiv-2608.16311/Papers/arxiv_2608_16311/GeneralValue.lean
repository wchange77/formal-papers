module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sandeep Banik and Naira Hovakimyan, "Flip-Team: Cooperative Takeover Games with Stochastic Human
Override", arXiv:2608.16311 (v1), https://arxiv.org/abs/2608.16311. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_16311.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-System Cost-to-Go Matrices, Value Function, and Nash Equilibrium Policies

Formalizes Section III of Sandeep Banik and Naira
Hovakimyan, *Flip-Team: Cooperative Takeover Games with Stochastic Human Override*
(`arXiv:2608.16311v1`, `FT_general_system.tex`), covering the
$2 \times 2$ cost-to-go matrices $\Xi_{k+1}^{\mathrm{H}}$ and $\Xi_{k+1}^{\mathrm{A}}$, the
matrix minimum operator $\mathrm{Val}$, the backward dynamic programming value recursion, and the
pure Nash equilibrium characterization of the threshold switching policies.

## Main declarations

- `Papers.arxiv_2608_16311.actionIndex`, `Papers.arxiv_2608_16311.boolFinTwoEquiv`:
  indexing equivalence between Boolean takeover actions (`false` = idle, `true` = takeover /
  request) and `Fin 2`.
- `Papers.arxiv_2608_16311.costToGoMatrixH`, `Papers.arxiv_2608_16311.costToGoMatrixA`,
  `Papers.arxiv_2608_16311.costToGoMatrix`,
  `Papers.arxiv_2608_16311.stagePlusContinuation_eq_costToGoMatrix`: $2 \times 2$ cost-to-go
  matrices $\Xi_{k+1}^{\mathrm{H}}, \Xi_{k+1}^{\mathrm{A}} \in \mathbb{R}^{2 \times 2}$ and
  their identity with the one-step Bellman continuation cost.
- `Papers.arxiv_2608_16311.matrixVal`, `Papers.arxiv_2608_16311.matrixVal_zero`,
  `Papers.arxiv_2608_16311.matrixVal_costToGoMatrixH`,
  `Papers.arxiv_2608_16311.matrixVal_costToGoMatrixA`: minimum entry operator
  $\mathrm{Val}(X)$ on $2 \times 2$ matrices, terminal zero-matrix boundary identity, and closed
  forms under non-negative takeover costs.
- `Papers.arxiv_2608_16311.paperValueFrom`, `Papers.arxiv_2608_16311.paperPolicyH`,
  `Papers.arxiv_2608_16311.paperPolicyA`,
  `Papers.arxiv_2608_16311.expectedCostFrom_paperPolicy`: threshold switching policies and
  backward value recursion.
- `Papers.arxiv_2608_16311.stageCostGameUtility`,
  `Papers.arxiv_2608_16311.isNashEquilibrium_stageCostGame_H`,
  `Papers.arxiv_2608_16311.isNashEquilibrium_stageCostGame_A`,
  `Papers.arxiv_2608_16311.isNashEquilibrium_paperPolicy`: stage-game and finite-horizon pure
  Nash equilibrium theorem under unit-interval override probabilities and non-negative costs.

## Source correspondence

- `FT_general_system.tex` (lines 1–209):
  - `\label{eq:Cost_to_go_H}`,
    `\label{eq:V_k^0_cost_to_go}`: `costToGoMatrixH`, `matrixVal`, `matrixVal_costToGoMatrixH`.
  - `\label{eq:Cost_to_go_A}`, `\label{eq:V_k^1_cost_to_go}`: `costToGoMatrixA`,
    `matrixVal_costToGoMatrixA`.
  - `\label{th:NE_Val_gen_FDC}`, `\label{eq:b_cond_NE_Val_gen_FDC}`:
    `paperValueFrom`, `paperPolicyH`, `paperPolicyA`, `expectedCostFrom_paperPolicy`,
    `isNashEquilibrium_stageCostGame_H`, `isNashEquilibrium_stageCostGame_A`,
    `isNashEquilibrium_paperPolicy`, `matrixVal_zero`.

## Formalization Notes

The threshold policy `(paperPolicyH, paperPolicyA)` is proved here to form a pure Nash equilibrium
with expected cost equal to `paperValueFrom`. However, when `a_k(x) / (1 - p_k) < h_k(x) / p_k`
and `h_k(x) + a_k(x) < v_{k+1}^A - v_{k+1}^H < h_k(x) / p_k`, the `{0, 0}` equilibrium selected
in `\label{eq:TP_gen_A}` is Pareto-dominated by `{1, 1}` and therefore is not team-optimal; see
`Papers.arxiv_2608_16311.GeneralPolicy` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_16311

section CostToGoMatrices

/-- Maps a Boolean takeover action (`false` = idle, `true` = takeover / request) to `Fin 2`. -/
@[expose] def actionIndex : Bool → Fin 2
  | false => 0
  | true => 1

/-- Definitional equality for `actionIndex`. -/
theorem actionIndex_def (b : Bool) :
    actionIndex b = match b with | false => 0 | true => 1 := rfl

@[simp] theorem actionIndex_false : actionIndex false = 0 := rfl
@[simp] theorem actionIndex_true : actionIndex true = 1 := rfl

/-- Equivalence between Boolean takeover actions and `Fin 2` matrix indices. -/
@[expose] def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun := actionIndex
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> simp
  right_inv i := by fin_cases i <;> simp

@[simp] theorem boolFinTwoEquiv_apply (b : Bool) :
    boolFinTwoEquiv b = actionIndex b := rfl

@[simp] theorem boolFinTwoEquiv_symm_zero : boolFinTwoEquiv.symm 0 = false := rfl

@[simp] theorem boolFinTwoEquiv_symm_one : boolFinTwoEquiv.symm 1 = true := rfl

/-- $2 \times 2$ cost-to-go matrix $\Xi_{k+1}^{\mathrm{H}}$ when the human holds authority at
step $k$, indexed by `(humanAction, autonomousAction)` (`0` = idle, `1` = takeover / request). -/
@[expose] def costToGoMatrixH (vH vA h a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => vH
    | 0, 1 => vH + a
    | 1, 0 => vH + h
    | 1, 1 => vA + h + a

/-- Entrywise evaluation of `costToGoMatrixH`. -/
theorem costToGoMatrixH_apply (vH vA h a : ℝ) (i j : Fin 2) :
    costToGoMatrixH vH vA h a i j =
      match i, j with
      | 0, 0 => vH
      | 0, 1 => vH + a
      | 1, 0 => vH + h
      | 1, 1 => vA + h + a := rfl

@[simp] theorem costToGoMatrixH_zero_zero (vH vA h a : ℝ) :
    costToGoMatrixH vH vA h a 0 0 = vH := rfl

@[simp] theorem costToGoMatrixH_zero_one (vH vA h a : ℝ) :
    costToGoMatrixH vH vA h a 0 1 = vH + a := rfl

@[simp] theorem costToGoMatrixH_one_zero (vH vA h a : ℝ) :
    costToGoMatrixH vH vA h a 1 0 = vH + h := rfl

@[simp] theorem costToGoMatrixH_one_one (vH vA h a : ℝ) :
    costToGoMatrixH vH vA h a 1 1 = vA + h + a := rfl

/-- $2 \times 2$ cost-to-go matrix $\Xi_{k+1}^{\mathrm{A}}$ when the autonomous agent holds
authority at step $k$, with human override probability `p`. -/
@[expose] def costToGoMatrixA (vH vA h a p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => vA
    | 0, 1 => vA + a
    | 1, 0 => p * vH + (1 - p) * vA + h
    | 1, 1 => vH + h + a

/-- Entrywise evaluation of `costToGoMatrixA`. -/
theorem costToGoMatrixA_apply (vH vA h a p : ℝ) (i j : Fin 2) :
    costToGoMatrixA vH vA h a p i j =
      match i, j with
      | 0, 0 => vA
      | 0, 1 => vA + a
      | 1, 0 => p * vH + (1 - p) * vA + h
      | 1, 1 => vH + h + a := rfl

@[simp] theorem costToGoMatrixA_zero_zero (vH vA h a p : ℝ) :
    costToGoMatrixA vH vA h a p 0 0 = vA := rfl

@[simp] theorem costToGoMatrixA_zero_one (vH vA h a p : ℝ) :
    costToGoMatrixA vH vA h a p 0 1 = vA + a := rfl

@[simp] theorem costToGoMatrixA_one_zero (vH vA h a p : ℝ) :
    costToGoMatrixA vH vA h a p 1 0 = p * vH + (1 - p) * vA + h := rfl

@[simp] theorem costToGoMatrixA_one_one (vH vA h a p : ℝ) :
    costToGoMatrixA vH vA h a p 1 1 = vH + h + a := rfl

/-- Authority-indexed $2 \times 2$ cost-to-go matrix $\Xi_{k+1}^{\alpha}$. -/
@[expose] def costToGoMatrix (α : Authority) (vH vA h a p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  match α with
  | .H => costToGoMatrixH vH vA h a
  | .A => costToGoMatrixA vH vA h a p

/-- Definitional equality for `costToGoMatrix`. -/
theorem costToGoMatrix_def (α : Authority) (vH vA h a p : ℝ) :
    costToGoMatrix α vH vA h a p =
      match α with
      | .H => costToGoMatrixH vH vA h a
      | .A => costToGoMatrixA vH vA h a p := rfl

@[simp] theorem costToGoMatrix_H (vH vA h a p : ℝ) :
    costToGoMatrix .H vH vA h a p = costToGoMatrixH vH vA h a := rfl

@[simp] theorem costToGoMatrix_A (vH vA h a p : ℝ) :
    costToGoMatrix .A vH vA h a p = costToGoMatrixA vH vA h a p := rfl

/-- Evaluating `costToGoMatrix` at `(actionIndex bH, actionIndex bA)` equals the takeover action
cost plus the `switchProb`-weighted expected continuation value. -/
theorem costToGoMatrix_actionIndex (α : Authority) (bH bA : Bool) (vH vA h a p : ℝ) :
    costToGoMatrix α vH vA h a p (actionIndex bH) (actionIndex bA) =
      actionCostIndicator bH * h + actionCostIndicator bA * a +
        (switchProb α bH bA p .H * vH + switchProb α bH bA p .A * vA) := by
  cases α <;> cases bH <;> cases bA <;> simp <;> ring

/-- One-step Bellman continuation cost decomposes into `G.stageCost` plus the corresponding entry
of `costToGoMatrix`. -/
theorem stagePlusContinuation_eq_costToGoMatrix {L n m q : ℕ} (G : TakeoverGame L n m q)
    (kFin : Fin L) (x : Fin n → ℝ) (α : Authority) (bH bA : Bool)
    (vNext : Authority → ℝ) :
    G.stageCost kFin x α +
      actionCostIndicator bH * G.takeoverCostH kFin x +
      actionCostIndicator bA * G.takeoverCostA kFin x +
      ∑ α' : Authority, switchProb α bH bA (G.overrideProb kFin) α' * vNext α' =
    G.stageCost kFin x α +
      costToGoMatrix α (vNext .H) (vNext .A) (G.takeoverCostH kFin x)
        (G.takeoverCostA kFin x) (G.overrideProb kFin)
        (actionIndex bH) (actionIndex bA) := by
  rw [Authority.sum_eq, costToGoMatrix_actionIndex]
  ring

/-- Minimum entry operator $\mathrm{Val}(X) := \min_{i, j} X(i, j)$ on $2 \times 2$ real
matrices. -/
noncomputable def matrixVal (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 ↦ X ij.1 ij.2)

/-- Definitional equality for `matrixVal`. -/
theorem matrixVal_def (X : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixVal X =
      Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 ↦ X ij.1 ij.2) := by
  rw [matrixVal]

/-- Every entry of `X` bounds `matrixVal X` from above. -/
theorem matrixVal_le (X : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    matrixVal X ≤ X i j := by
  rw [matrixVal_def]
  exact Finset.inf'_le (fun ij : Fin 2 × Fin 2 ↦ X ij.1 ij.2) (Finset.mem_univ (i, j))

/-- Lower bound characterization of `matrixVal X`. -/
theorem le_matrixVal_iff (X : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    r ≤ matrixVal X ↔ ∀ i j : Fin 2, r ≤ X i j := by
  rw [matrixVal_def, Finset.le_inf'_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ij _ ↦ h ij.1 ij.2⟩

/-- Attainment of `matrixVal X` at some entry `(i, j)`. -/
theorem exists_eq_matrixVal (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ i j : Fin 2, X i j = matrixVal X := by
  rw [matrixVal_def]
  obtain ⟨⟨i, j⟩, _, hij⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 ↦ X ij.1 ij.2)
  exact ⟨i, j, hij.symm⟩

/-- Boundary identity $\mathrm{Val}(\mathbf{0}_{2 \times 2}) = 0$ at terminal horizon $L + 1$. -/
@[simp]
theorem matrixVal_zero : matrixVal (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using matrixVal_le (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  · rw [le_matrixVal_iff]
    intro i j
    simp

/-- Closed form for $\mathrm{Val}(\Xi_{k+1}^{\mathrm{H}})$ under non-negative takeover costs. -/
theorem matrixVal_costToGoMatrixH {vH vA h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) :
    matrixVal (costToGoMatrixH vH vA h a) = min vH (vA + h + a) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · simpa using matrixVal_le (costToGoMatrixH vH vA h a) 0 0
    · simpa using matrixVal_le (costToGoMatrixH vH vA h a) 1 1
  · rw [le_matrixVal_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp
    · exact min_le_left _ _
    · exact le_trans (min_le_left _ _) (le_add_of_nonneg_right ha)
    · exact le_trans (min_le_left _ _) (le_add_of_nonneg_right hh)
    · exact min_le_right _ _

/-- Closed form for $\mathrm{Val}(\Xi_{k+1}^{\mathrm{A}})$ under non-negative takeover costs. -/
theorem matrixVal_costToGoMatrixA {vH vA h a p : ℝ} (ha : 0 ≤ a) :
    matrixVal (costToGoMatrixA vH vA h a p) =
      min vA (min (p * vH + (1 - p) * vA + h) (vH + h + a)) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_min ?_ ?_)
    · simpa using matrixVal_le (costToGoMatrixA vH vA h a p) 0 0
    · simpa using matrixVal_le (costToGoMatrixA vH vA h a p) 1 0
    · simpa using matrixVal_le (costToGoMatrixA vH vA h a p) 1 1
  · rw [le_matrixVal_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp
    · exact min_le_left _ _
    · exact le_trans (min_le_left _ _) (le_add_of_nonneg_right ha)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)

end CostToGoMatrices

section PaperRecursionAndNash

/-- Backward value recursion `v_k^α(x)` from the general-system threshold characterization. -/
noncomputable def paperValueFrom {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) : ℝ :=
  if hEq : k = L then
    G.terminalCost x α
  else
    let hlt : k < L := lt_of_le_of_ne hk hEq
    let kFin : Fin L := ⟨k, hlt⟩
    let vH := paperValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H
    let vA := paperValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A
    let vTilde := vA - vH
    let h := G.takeoverCostH kFin x
    let a := G.takeoverCostA kFin x
    let p := G.overrideProb kFin
    match α with
    | .H =>
      if vTilde + h + a > 0 then
        G.stageCost kFin x .H + vH
      else
        G.stageCost kFin x .H + vA + h + a
    | .A =>
      if vTilde < h / p then
        G.stageCost kFin x .A + vA
      else if vTilde ≤ a / (1 - p) then
        G.stageCost kFin x .A + p * vH + (1 - p) * vA + h
      else
        G.stageCost kFin x .A + vH + h + a
termination_by L - k

@[simp]
theorem paperValueFrom_self {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (hk : L ≤ L) (x : Fin n → ℝ) (α : Authority) :
    paperValueFrom G u w L hk x α = G.terminalCost x α := by
  rw [paperValueFrom]
  exact dite_eq_left rfl

/-- One-step backward expansion of `paperValueFrom` in human authority mode `H` for `k < L`. -/
theorem paperValueFrom_lt_H {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    {k : ℕ} (hk : k ≤ L) (hlt : k < L) (x : Fin n → ℝ) :
    let kFin : Fin L := ⟨k, hlt⟩
    let vH := paperValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H
    let vA := paperValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A
    let h := G.takeoverCostH kFin x
    let a := G.takeoverCostA kFin x
    paperValueFrom G u w k hk x .H =
      if (vA - vH) + h + a > 0 then
        G.stageCost kFin x .H + vH
      else
        G.stageCost kFin x .H + vA + h + a := by
  rw [paperValueFrom]
  exact dite_eq_right fun hEq ↦ absurd hEq hlt.ne

/-- One-step backward expansion of `paperValueFrom` in autonomous authority mode `A` for
`k < L`. -/
theorem paperValueFrom_lt_A {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    {k : ℕ} (hk : k ≤ L) (hlt : k < L) (x : Fin n → ℝ) :
    let kFin : Fin L := ⟨k, hlt⟩
    let vH := paperValueFrom G u w (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H
    let vA := paperValueFrom G u w (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A
    let h := G.takeoverCostH kFin x
    let a := G.takeoverCostA kFin x
    let p := G.overrideProb kFin
    paperValueFrom G u w k hk x .A =
      if (vA - vH) < h / p then
        G.stageCost kFin x .A + vA
      else if (vA - vH) ≤ a / (1 - p) then
        G.stageCost kFin x .A + p * vH + (1 - p) * vA + h
      else
        G.stageCost kFin x .A + vH + h + a := by
  rw [paperValueFrom]
  exact dite_eq_right fun hEq ↦ absurd hEq hlt.ne

/-- Human switching policy `π^{H*}` induced by the threshold characterization. -/
noncomputable def paperPolicyH {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    SwitchingPolicy L n :=
  fun k x α ↦
    let vH := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
    let vA := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
    let vTilde := vA - vH
    let h := G.takeoverCostH k x
    let a := G.takeoverCostA k x
    let p := G.overrideProb k
    match α with
    | .H => if vTilde + h + a > 0 then false else true
    | .A => if vTilde < h / p then false else true

/-- Autonomous switching policy `π^{A*}` induced by the threshold characterization. -/
noncomputable def paperPolicyA {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ) :
    SwitchingPolicy L n :=
  fun k x α ↦
    let vH := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
    let vA := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
    let vTilde := vA - vH
    let h := G.takeoverCostH k x
    let a := G.takeoverCostA k x
    let p := G.overrideProb k
    match α with
    | .H => if vTilde + h + a > 0 then false else true
    | .A =>
      if vTilde < h / p then false
      else if vTilde ≤ a / (1 - p) then false
      else true

@[simp]
theorem paperPolicyH_H {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    paperPolicyH G u w k x .H =
      let vH := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      if (vA - vH) + G.takeoverCostH k x + G.takeoverCostA k x > 0 then false else true := by
  rw [paperPolicyH]

@[simp]
theorem paperPolicyA_H {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    paperPolicyA G u w k x .H =
      let vH := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      if (vA - vH) + G.takeoverCostH k x + G.takeoverCostA k x > 0 then false else true := by
  rw [paperPolicyA]

@[simp]
theorem paperPolicyH_A {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    paperPolicyH G u w k x .A =
      let vH := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      if (vA - vH) < G.takeoverCostH k x / G.overrideProb k then false else true := by
  rw [paperPolicyH]

@[simp]
theorem paperPolicyA_A {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : Fin L) (x : Fin n → ℝ) :
    paperPolicyA G u w k x .A =
      let vH := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      let vTilde := vA - vH
      if vTilde < G.takeoverCostH k x / G.overrideProb k then false
      else if vTilde ≤ G.takeoverCostA k x / (1 - G.overrideProb k) then false
      else true := by
  rw [paperPolicyA]

/-- The expected cost-to-go of `(paperPolicyH, paperPolicyA)` satisfies the `paperValueFrom`
backward recursion at every step `k ≤ L`, continuous state `x`, and authority `α`. -/
theorem expectedCostFrom_paperPolicy {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority) :
    expectedCostFrom G u w (paperPolicyH G u w) (paperPolicyA G u w) k hk x α =
      paperValueFrom G u w k hk x α := by
  by_cases hEq : k = L
  · subst hEq
    rw [expectedCostFrom_self, paperValueFrom_self]
  · have hlt : k < L := lt_of_le_of_ne hk hEq
    let kFin : Fin L := ⟨k, hlt⟩
    rw [expectedCostFrom_lt G u w (paperPolicyH G u w) (paperPolicyA G u w) hk hlt x α,
      Authority.sum_eq, closedLoopNext_H, closedLoopNext_A,
      expectedCostFrom_paperPolicy G u w (k + 1) hlt _ .H,
      expectedCostFrom_paperPolicy G u w (k + 1) hlt _ .A]
    cases α with
    | H =>
      rw [paperValueFrom_lt_H G u w hk hlt x]
      simp only [paperPolicyH_H, paperPolicyA_H]
      split_ifs
      · simp only [actionCostIndicator_false, zero_mul, add_zero, switchProb_H, switchProb_A,
          humanNextProb_H_false_false, one_mul, sub_self]
      · simp only [actionCostIndicator_true, one_mul, switchProb_H, switchProb_A,
          humanNextProb_H_true_true, zero_mul, sub_zero, zero_add]
        ring
    | A =>
      rw [paperValueFrom_lt_A G u w hk hlt x]
      simp only [paperPolicyH_A, paperPolicyA_A]
      split_ifs
      · simp only [actionCostIndicator_false, zero_mul, add_zero, switchProb_H, switchProb_A,
          humanNextProb_A_false_false, sub_zero, one_mul, zero_add]
      · simp only [actionCostIndicator_true, actionCostIndicator_false, one_mul, zero_mul,
          add_zero, switchProb_H, switchProb_A, humanNextProb_A_true_false]
        ring
      · simp only [actionCostIndicator_true, one_mul, switchProb_H, switchProb_A,
          humanNextProb_A_true_true, sub_self, zero_mul, add_zero]
        ring
termination_by L - k

/-- Finite-horizon objective $J$ achieved by `(paperPolicyH, paperPolicyA)`. -/
theorem expectedCost_paperPolicy {L n m q : ℕ} (G : TakeoverGame L n m q)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    expectedCost G u w x₁ α₁ (paperPolicyH G u w) (paperPolicyA G u w) =
      paperValueFrom G u w 0 (Nat.zero_le L) x₁ α₁ :=
  expectedCostFrom_paperPolicy G u w 0 (Nat.zero_le L) x₁ α₁

/-- Two-player common-interest stage utility `- Ξ_{k+1}^α(b_H, b_A)` induced by the $2 \times 2$
cost-to-go matrix `costToGoMatrix`. -/
@[expose] def stageCostGameUtility (α : Authority) (vH vA h a p : ℝ) :
    Authority → (∀ _ : Authority, Bool) → ℝ :=
  fun _ b ↦ - costToGoMatrix α vH vA h a p (actionIndex (b .H)) (actionIndex (b .A))

/-- Definitional equality for `stageCostGameUtility`. -/
theorem stageCostGameUtility_def (α : Authority) (vH vA h a p : ℝ) :
    stageCostGameUtility α vH vA h a p =
      fun _ b ↦ - costToGoMatrix α vH vA h a p (actionIndex (b .H)) (actionIndex (b .A)) := rfl

@[simp]
theorem stageCostGameUtility_apply (α : Authority) (vH vA h a p : ℝ)
    (j : Authority) (b : ∀ _ : Authority, Bool) :
    stageCostGameUtility α vH vA h a p j b =
      - costToGoMatrix α vH vA h a p (actionIndex (b .H)) (actionIndex (b .A)) := rfl

/-- Stage-game pure Nash equilibrium for mode `H`: under non-negative takeover costs, the
threshold action pair `(b, b)` where `b = if (vA - vH) + h + a > 0 then false else true` is a Nash
equilibrium of `stageCostGameUtility .H vH vA h a p`. -/
theorem isNashEquilibrium_stageCostGame_H (vH vA h a p : ℝ) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    let b : Bool := if (vA - vH) + h + a > 0 then false else true
    let s : ∀ _ : Authority, Bool := fun j ↦ match j with | .H => b | .A => b
    GameTheory.IsNashEquilibrium (stageCostGameUtility .H vH vA h a p) s := by
  intro b s
  rw [GameTheory.isNashEquilibrium_iff]
  intro j b'
  simp only [stageCostGameUtility_apply, neg_le_neg_iff]
  have hHA : (Authority.A : Authority) ≠ .H := by decide
  have hAH : (Authority.H : Authority) ≠ .A := by decide
  by_cases hcond : (vA - vH) + h + a > 0
  · have hb : b = false := by simp only [b, hcond, ↓reduceIte]
    cases j <;> cases b' <;>
      simp only [s, hb, Function.update_self, Function.update_of_ne hHA,
        Function.update_of_ne hAH, costToGoMatrix_H, actionIndex_false, actionIndex_true,
        costToGoMatrixH_zero_zero, costToGoMatrixH_one_zero, costToGoMatrixH_zero_one]
    · exact le_rfl
    · exact le_add_of_nonneg_right hh
    · exact le_rfl
    · exact le_add_of_nonneg_right ha
  · have hb : b = true := by simp only [b, hcond, ↓reduceIte]
    have hle : vA + h + a ≤ vH := by linarith
    cases j <;> cases b' <;>
      simp only [s, hb, Function.update_self, Function.update_of_ne hHA,
        Function.update_of_ne hAH, costToGoMatrix_H, actionIndex_false, actionIndex_true,
        costToGoMatrixH_one_one, costToGoMatrixH_zero_one, costToGoMatrixH_one_zero]
    · linarith
    · exact le_rfl
    · linarith
    · exact le_rfl

/-- Stage-game pure Nash equilibrium for mode `A`: under `p ∈ (0, 1)` and non-negative autonomous
takeover cost `0 ≤ a`, the three-region threshold action pair is a pure Nash equilibrium of
`stageCostGameUtility .A vH vA h a p`. -/
theorem isNashEquilibrium_stageCostGame_A (vH vA h a p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 ≤ a) :
    let vTilde := vA - vH
    let bH : Bool := if vTilde < h / p then false else true
    let bA : Bool :=
      if vTilde < h / p then false
      else if vTilde ≤ a / (1 - p) then false
      else true
    let s : ∀ _ : Authority, Bool := fun j ↦ match j with | .H => bH | .A => bA
    GameTheory.IsNashEquilibrium (stageCostGameUtility .A vH vA h a p) s := by
  intro vTilde bH bA s
  rw [GameTheory.isNashEquilibrium_iff]
  intro j b'
  simp only [stageCostGameUtility_apply, neg_le_neg_iff]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hHA : (Authority.A : Authority) ≠ .H := by decide
  have hAH : (Authority.H : Authority) ≠ .A := by decide
  by_cases h1 : vTilde < h / p
  · have hbH : bH = false := by simp only [bH, h1, ↓reduceIte]
    have hbA : bA = false := by simp only [bA, h1, ↓reduceIte]
    have hpv : p * vH + (1 - p) * vA + h > vA := by
      have hmul : vTilde * p < h := (lt_div_iff₀ hp0).mp h1
      nlinarith
    cases j <;> cases b' <;>
      simp only [s, hbH, hbA, Function.update_self, Function.update_of_ne hHA,
        Function.update_of_ne hAH, costToGoMatrix_A, actionIndex_false, actionIndex_true,
        costToGoMatrixA_zero_zero, costToGoMatrixA_one_zero, costToGoMatrixA_zero_one]
    · exact le_rfl
    · exact hpv.le
    · exact le_rfl
    · exact le_add_of_nonneg_right ha
  · have hbH : bH = true := by simp only [bH, h1, ↓reduceIte]
    have hge1 : h / p ≤ vTilde := le_of_not_gt h1
    have hpv_le : p * vH + (1 - p) * vA + h ≤ vA := by
      have hmul : h ≤ vTilde * p := (div_le_iff₀ hp0).mp hge1
      nlinarith
    by_cases h2 : vTilde ≤ a / (1 - p)
    · have hbA : bA = false := by simp only [bA, h1, h2, ↓reduceIte]
      have hpv_ha : p * vH + (1 - p) * vA + h ≤ vH + h + a := by
        have hmul : vTilde * (1 - p) ≤ a := (le_div_iff₀ h1p).mp h2
        nlinarith
      cases j <;> cases b' <;>
        simp only [s, hbH, hbA, Function.update_self, Function.update_of_ne hHA,
          Function.update_of_ne hAH, costToGoMatrix_A, actionIndex_false, actionIndex_true,
          costToGoMatrixA_one_zero, costToGoMatrixA_zero_zero, costToGoMatrixA_one_one]
      · exact hpv_le
      · exact le_rfl
      · exact le_rfl
      · exact hpv_ha
    · have hbA : bA = true := by simp only [bA, h1, h2, ↓reduceIte]
      have hv_lt : vH + h + a < p * vH + (1 - p) * vA + h := by
        have hmul : a < vTilde * (1 - p) := (div_lt_iff₀ h1p).mp (lt_of_not_ge h2)
        nlinarith
      have hvH_le : vH + h ≤ vA := by
        have hmul : h ≤ vTilde * p := (div_le_iff₀ hp0).mp hge1
        have hhv : h ≤ vTilde := by
          have : h ≤ vTilde * 1 := by nlinarith
          linarith
        linarith
      cases j <;> cases b' <;>
        simp only [s, hbH, hbA, Function.update_self, Function.update_of_ne hHA,
          Function.update_of_ne hAH, costToGoMatrix_A, actionIndex_false, actionIndex_true,
          costToGoMatrixA_one_one, costToGoMatrixA_zero_one, costToGoMatrixA_one_zero]
      · linarith
      · exact le_rfl
      · exact hv_lt.le
      · exact le_rfl

/-- Backward-induction Nash equilibrium principle: if `(πH, πA)` is a stage-game Nash equilibrium
with respect to its own continuation value at every step `k < L`, then `(πH, πA)` is a pure
Nash equilibrium of the full finite-horizon game `takeoverUtility G u w x₁ α₁`. -/
theorem isNashEquilibrium_of_stage_nash {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (πH πA : SwitchingPolicy L n)
    (hstage : ∀ (k : Fin L) (x : Fin n → ℝ) (α : Authority),
      let vH := expectedCostFrom G u w πH πA (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H
      let vA := expectedCostFrom G u w πH πA (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A
      let s : ∀ _ : Authority, Bool := fun j ↦ match j with | .H => πH k x α | .A => πA k x α
      GameTheory.IsNashEquilibrium
        (stageCostGameUtility α vH vA (G.takeoverCostH k x) (G.takeoverCostA k x)
          (G.overrideProb k)) s) :
    ∀ (x₁ : Fin n → ℝ) (α₁ : Authority),
      GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁) (strategyProfile πH πA) := by
  have hback : ∀ (k : ℕ) (hk : k ≤ L) (x : Fin n → ℝ) (α : Authority),
      (∀ πH' : SwitchingPolicy L n,
        expectedCostFrom G u w πH πA k hk x α ≤ expectedCostFrom G u w πH' πA k hk x α) ∧
      (∀ πA' : SwitchingPolicy L n,
        expectedCostFrom G u w πH πA k hk x α ≤ expectedCostFrom G u w πH πA' k hk x α) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      intro x α
      rw [expectedCostFrom_self]
      exact ⟨fun πH' ↦ by rw [expectedCostFrom_self], fun πA' ↦ by rw [expectedCostFrom_self]⟩
    | of_succ k hlt ih =>
      intro x α
      let kFin : Fin L := ⟨k, hlt⟩
      have hk' : k ≤ L := hlt.le
      have hprob := hp kFin
      have hs := hstage kFin x α
      rw [GameTheory.isNashEquilibrium_iff] at hs
      have ihH := ih (G.dynamicsH kFin x (u kFin x)) .H
      have ihA := ih (G.dynamicsA kFin x (w kFin x)) .A
      constructor
      · intro πH'
        rw [expectedCostFrom_lt G u w πH πA hk' hlt x α,
          expectedCostFrom_lt G u w πH' πA hk' hlt x α,
          stagePlusContinuation_eq_costToGoMatrix,
          stagePlusContinuation_eq_costToGoMatrix]
        simp only [closedLoopNext_H, closedLoopNext_A]
        have hcont :
            costToGoMatrix α
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH kFin x α)) (actionIndex (πA kFin x α)) ≤
            costToGoMatrix α
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH' kFin x α)) (actionIndex (πA kFin x α)) := by
          have hsH := hs .H (πH' kFin x α)
          simpa only [stageCostGameUtility_apply, Function.update_self,
            Function.update_of_ne (by decide : Authority.A ≠ .H), neg_le_neg_iff] using hsH
        have hstep :
            costToGoMatrix α
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH' kFin x α)) (actionIndex (πA kFin x α)) ≤
            costToGoMatrix α
              (expectedCostFrom G u w πH' πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH' πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH' kFin x α)) (actionIndex (πA kFin x α)) := by
          rw [costToGoMatrix_actionIndex, costToGoMatrix_actionIndex]
          have hprobH := switchProb_nonneg hprob.1.le hprob.2.le α
            (πH' kFin x α) (πA kFin x α) .H
          have hprobA := switchProb_nonneg hprob.1.le hprob.2.le α
            (πH' kFin x α) (πA kFin x α) .A
          nlinarith [ihH.1 πH', ihA.1 πH']
        linarith
      · intro πA'
        rw [expectedCostFrom_lt G u w πH πA hk' hlt x α,
          expectedCostFrom_lt G u w πH πA' hk' hlt x α,
          stagePlusContinuation_eq_costToGoMatrix,
          stagePlusContinuation_eq_costToGoMatrix]
        simp only [closedLoopNext_H, closedLoopNext_A]
        have hcont :
            costToGoMatrix α
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH kFin x α)) (actionIndex (πA kFin x α)) ≤
            costToGoMatrix α
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH kFin x α)) (actionIndex (πA' kFin x α)) := by
          have hsA := hs .A (πA' kFin x α)
          simpa only [stageCostGameUtility_apply,
            Function.update_of_ne (by decide : Authority.H ≠ .A),
            Function.update_self, neg_le_neg_iff] using hsA
        have hstep :
            costToGoMatrix α
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH kFin x α)) (actionIndex (πA' kFin x α)) ≤
            costToGoMatrix α
              (expectedCostFrom G u w πH πA' (k + 1) hlt (G.dynamicsH kFin x (u kFin x)) .H)
              (expectedCostFrom G u w πH πA' (k + 1) hlt (G.dynamicsA kFin x (w kFin x)) .A)
              (G.takeoverCostH kFin x) (G.takeoverCostA kFin x) (G.overrideProb kFin)
              (actionIndex (πH kFin x α)) (actionIndex (πA' kFin x α)) := by
          rw [costToGoMatrix_actionIndex, costToGoMatrix_actionIndex]
          have hprobH := switchProb_nonneg hprob.1.le hprob.2.le α
            (πH kFin x α) (πA' kFin x α) .H
          have hprobA := switchProb_nonneg hprob.1.le hprob.2.le α
            (πH kFin x α) (πA' kFin x α) .A
          nlinarith [ihH.2 πA', ihA.2 πA']
        linarith
  intro x₁ α₁
  rw [isNashEquilibrium_iff_unilateral_cost]
  exact hback 0 (Nat.zero_le L) x₁ α₁

/-- Under unit-interval override probabilities and non-negative costs, `(paperPolicyH,
paperPolicyA)` induces a pure Nash equilibrium of the `Flip-Team` game at every initial state
`(x₁, α₁)`. -/
theorem isNashEquilibrium_paperPolicy {L n m q : ℕ} (G : TakeoverGame L n m q)
    (hp : G.HasUnitOverrideProb) (hc : G.HasNonnegCosts)
    (u : Fin L → (Fin n → ℝ) → Fin m → ℝ) (w : Fin L → (Fin n → ℝ) → Fin q → ℝ)
    (x₁ : Fin n → ℝ) (α₁ : Authority) :
    GameTheory.IsNashEquilibrium (takeoverUtility G u w x₁ α₁)
      (strategyProfile (paperPolicyH G u w) (paperPolicyA G u w)) := by
  refine isNashEquilibrium_of_stage_nash G hp u w (paperPolicyH G u w) (paperPolicyA G u w)
    (fun k x α ↦ ?_) x₁ α₁
  simp only [expectedCostFrom_paperPolicy]
  have hprob := hp k
  have hh := hc.2.2.1 k x
  have ha := hc.2.2.2 k x
  cases α with
  | H =>
    have hne := isNashEquilibrium_stageCostGame_H
      (paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H)
      (paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A)
      (G.takeoverCostH k x) (G.takeoverCostA k x) (G.overrideProb k) hh ha
    simpa only [paperPolicyH_H, paperPolicyA_H] using hne
  | A =>
    have hne := isNashEquilibrium_stageCostGame_A
      (paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsH k x (u k x)) .H)
      (paperValueFrom G u w (k.1 + 1) k.isLt (G.dynamicsA k x (w k x)) .A)
      (G.takeoverCostH k x) (G.takeoverCostA k x) (G.overrideProb k)
      hprob.1 hprob.2 ha
    simpa only [paperPolicyH_A, paperPolicyA_A] using hne

end PaperRecursionAndNash

end Papers.arxiv_2608_16311

end
