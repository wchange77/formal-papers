module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Marcell Bartos, Amber
   Srivastava, Sebastien Gros, Roy S. Smith, "Once upon a time step: A closed-loop approach to
   robust MPC design", arXiv:2303.11021 (v1), https://arxiv.org/abs/2303.11021v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11021.CondensedPolytope
public import PaperLib.Dynamics.DiscreteStability.InputToState

/-!
# Recursive Feasibility, Strong Recursive Feasibility, and Theorem 1

Formalization of Section 3 (`Def:RecFeas`, `Def:RecFeas2`, `Th:RF_RCS`, Remark 1) and the
flexible MPC recursive feasibility extension (`eq:OnlOptProb_flex`) from *Once upon a time step: A
closed-loop approach to robust MPC design* (`arXiv:2303.11021v1`,
`CLR_main.tex`), together with an intended-domain non-vacuity witness
on a nontrivial LFT plant.

## Main declarations

- `Papers.arxiv_2303_11021.closedLoopTraj` and its `_def`/`_zero`/`_succ` API.
- `Papers.arxiv_2303_11021.IsRecursivelyFeasible`,
  `Papers.arxiv_2303_11021.IsStronglyRecursivelyFeasible`,
  `Papers.arxiv_2303_11021.isStronglyRecursivelyFeasible_iff_polytopeP0`,
  `Papers.arxiv_2303_11021.isRecursivelyFeasible_of_isStronglyRecursivelyFeasible`.
- `Papers.arxiv_2303_11021.constraintSatisfaction_of_isRecursivelyFeasible` (**Theorem 1**).
- `Papers.arxiv_2303_11021.constraintSatisfaction_of_isStronglyRecursivelyFeasible`
  (**Remark 1**),
  `Papers.arxiv_2303_11021.isStronglyRecursivelyFeasible_iff_isRobustPosInvariant_polytopeP0x`
  (Section 6.5.2 RCI characterization).
- `Papers.arxiv_2303_11021.IsFlexRecursivelyFeasible`,
  `Papers.arxiv_2303_11021.constraintSatisfaction_flex_of_isRecursivelyFeasible`.
- `Papers.arxiv_2303_11021.exists_nondegenerate_closedLoop_constraintSatisfaction`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section RecursiveFeasibility

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Closed-loop state trajectory $\{x_k\}_{k \ge 0}$ generated from initial state `x₀` under
state-feedback policy `π`, disturbance sequence `w`, and LFT uncertainty sequence `Δ`. -/
def closedLoopTraj (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (w : ℕ → Fin n_w → ℝ)
    (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (x₀ : Fin n_x → ℝ) : ℕ → Fin n_x → ℝ
  | 0 => x₀
  | k + 1 => sys.step (closedLoopTraj π w Δ x₀ k) (π (closedLoopTraj π w Δ x₀ k)) (w k) (Δ k)

/-- Definitional equality for `closedLoopTraj`. -/
lemma closedLoopTraj_def (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (w : ℕ → Fin n_w → ℝ)
    (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (x₀ : Fin n_x → ℝ) : closedLoopTraj sys π w Δ x₀ =
      fun k ↦ Nat.rec x₀ (fun n prev ↦ sys.step prev (π prev) (w n) (Δ n)) k := by
  suffices h : ∀ k : ℕ, closedLoopTraj sys π w Δ x₀ k =
      Nat.rec x₀ (fun n prev ↦ sys.step prev (π prev) (w n) (Δ n)) k from funext h
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    change sys.step (closedLoopTraj sys π w Δ x₀ k) (π (closedLoopTraj sys π w Δ x₀ k))
        (w k) (Δ k) =
      sys.step (Nat.rec x₀ (fun n prev ↦ sys.step prev (π prev) (w n) (Δ n)) k)
        (π (Nat.rec x₀ (fun n prev ↦ sys.step prev (π prev) (w n) (Δ n)) k)) (w k) (Δ k)
    rw [ih]

/-- Initial state of `closedLoopTraj` at `k = 0`. -/
@[simp, grind =] lemma closedLoopTraj_zero (π : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (w : ℕ → Fin n_w → ℝ) (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (x₀ : Fin n_x → ℝ) :
    closedLoopTraj sys π w Δ x₀ 0 = x₀ := rfl

/-- One-step transition of `closedLoopTraj` at `k + 1`. -/
@[simp, grind =] lemma closedLoopTraj_succ (π : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (w : ℕ → Fin n_w → ℝ) (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (x₀ : Fin n_x → ℝ) (k : ℕ) :
    closedLoopTraj sys π w Δ x₀ (k + 1) = sys.step (closedLoopTraj sys π w Δ x₀ k)
      (π (closedLoopTraj sys π w Δ x₀ k)) (w k) (Δ k) := rfl

/-- Recursive feasibility of a feedback controller `π`: for every state `x` where the online MPC
problem is feasible, applying `π x` produces a next state `sys.step x (π x) w Δ` at which the
online MPC problem remains feasible for all `w ∈ sys.disturbanceSet` and
`Δ ∈ sys.uncertaintySet`. -/
def IsRecursivelyFeasible (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) : Prop :=
  ∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
    ∀ w ∈ sys.disturbanceSet, ∀ Δ ∈ sys.uncertaintySet,
      (feasibleInputSeqs sys N Y z t_stage t_term (sys.step x (π x) w Δ)).Nonempty

/-- Definitional equality for `IsRecursivelyFeasible`. -/
lemma isRecursivelyFeasible_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) :
    IsRecursivelyFeasible sys N Y z t_stage t_term π =
      (∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty → ∀ w ∈ sys.disturbanceSet,
        ∀ Δ ∈ sys.uncertaintySet, (feasibleInputSeqs sys N Y z t_stage t_term
          (sys.step x (π x) w Δ)).Nonempty) := rfl

/-- Unfolding characterization of `IsRecursivelyFeasible`. -/
@[simp, grind =] lemma isRecursivelyFeasible_iff (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) : IsRecursivelyFeasible sys N Y z t_stage t_term π ↔
      ∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty → ∀ w ∈ sys.disturbanceSet,
        ∀ Δ ∈ sys.uncertaintySet, (feasibleInputSeqs sys N Y z t_stage t_term
          (sys.step x (π x) w Δ)).Nonempty := Iff.rfl

/-- Strong recursive feasibility of the online MPC problem: for every feasible state `x` and
every feasible first-step input `u₀ ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x`, the
successor state `sys.step x u₀ w Δ` remains feasible for all `w ∈ sys.disturbanceSet` and
`Δ ∈ sys.uncertaintySet`. -/
def IsStronglyRecursivelyFeasible (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) : Prop :=
  ∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
    ∀ u₀ ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x,
      ∀ w ∈ sys.disturbanceSet, ∀ Δ ∈ sys.uncertaintySet,
        (feasibleInputSeqs sys N Y z t_stage t_term (sys.step x u₀ w Δ)).Nonempty

/-- Definitional equality for `IsStronglyRecursivelyFeasible`. -/
lemma isStronglyRecursivelyFeasible_def (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term =
      (∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
        ∀ u₀ ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x, ∀ w ∈ sys.disturbanceSet,
          ∀ Δ ∈ sys.uncertaintySet, (feasibleInputSeqs sys N Y z t_stage t_term
            (sys.step x u₀ w Δ)).Nonempty) := rfl

/-- Unfolding characterization of `IsStronglyRecursivelyFeasible`. -/
@[simp, grind =] lemma isStronglyRecursivelyFeasible_iff (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) : IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term ↔
      ∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
        ∀ u₀ ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x, ∀ w ∈ sys.disturbanceSet,
          ∀ Δ ∈ sys.uncertaintySet, (feasibleInputSeqs sys N Y z t_stage t_term
            (sys.step x u₀ w Δ)).Nonempty := Iff.rfl

/-- Condensed-polytope characterization of strong recursive feasibility. -/
theorem isStronglyRecursivelyFeasible_iff_polytopeP0 (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term ↔
      ∀ x u, Sum.elim x (Function.uncurry u) ∈ polytopeP0 sys N Y z t_stage t_term →
        ∀ w ∈ sys.disturbanceSet, ∀ Δ ∈ sys.uncertaintySet, ∃ u_next,
          Sum.elim (sys.step x (u ⟨0, hN⟩) w Δ) (Function.uncurry u_next) ∈
            polytopeP0 sys N Y z t_stage t_term := by
  simp only [isStronglyRecursivelyFeasible_iff, mem_polytopeP0_iff_isOnlineMPCFeasible,
    mem_feasibleFirstInputs_iff, Set.Nonempty, mem_feasibleInputSeqs_iff]
  refine ⟨fun h x u hu w hw Δ hΔ ↦ h x ⟨u, hu⟩ (u ⟨0, hN⟩) ⟨u, hu, rfl⟩ w hw Δ hΔ, ?_⟩
  rintro h x _ u₀ ⟨u, hu, rfl⟩ w hw Δ hΔ; exact h x u hu w hw Δ hΔ

/-- Strong recursive feasibility implies recursive feasibility for any feedback policy `π`
selecting a feasible first-step input whenever `feasibleInputSeqs ... x` is nonempty. -/
theorem isRecursivelyFeasible_of_isStronglyRecursivelyFeasible (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (hsrf : IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term)
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (hπ : ∀ x,
      (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
        π x ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x) :
    IsRecursivelyFeasible sys N Y z t_stage t_term π :=
  fun x hx w hw Δ hΔ ↦ hsrf x hx (π x) (hπ x hx) w hw Δ hΔ

/-- **Closed-loop constraint satisfaction from recursive feasibility (Theorem 1)**: if `0 < N`,
`π` selects a first-step feasible input whenever `feasibleInputSeqs ... x` is nonempty, `π` is
recursively feasible, `x₀` is initially feasible, and `0 ≤ t_stage ⟨0, hN⟩`, then along every
closed-loop trajectory driven by disturbances in `sys.disturbanceSet` and uncertainties in
`sys.uncertaintySet`, the online MPC problem stays feasible at every step `k` and
`(x_k, π x_k) ∈ sys.constraintSet`. -/
theorem constraintSatisfaction_of_isRecursivelyFeasible (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (π : (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (hπ : ∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
      π x ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x)
    (hrf : IsRecursivelyFeasible sys N Y z t_stage t_term π) (x₀ : Fin n_x → ℝ)
    (hx₀ : (feasibleInputSeqs sys N Y z t_stage t_term x₀).Nonempty) (ht₀ : 0 ≤ t_stage ⟨0, hN⟩)
    (w : ℕ → Fin n_w → ℝ) (hw : ∀ k, w k ∈ sys.disturbanceSet)
    (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (hΔ : ∀ k, Δ k ∈ sys.uncertaintySet) :
    ∀ k : ℕ, (feasibleInputSeqs sys N Y z t_stage t_term (closedLoopTraj sys π w Δ x₀ k)).Nonempty ∧
      (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈ sys.constraintSet := by
  have hfeas : ∀ k : ℕ,
      (feasibleInputSeqs sys N Y z t_stage t_term (closedLoopTraj sys π w Δ x₀ k)).Nonempty := by
    intro k; induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      rw [closedLoopTraj_succ]
      exact hrf (closedLoopTraj sys π w Δ x₀ k) ih (w k) (hw k) (Δ k) (hΔ k)
  intro k; have hk_feas := hfeas k; refine ⟨hk_feas, ?_⟩
  obtain ⟨u_hat, hu_hat, hu₀⟩ := hπ (closedLoopTraj sys π w Δ x₀ k) hk_feas
  obtain ⟨x_hat, h0, _, hstage, _⟩ := hu_hat
  have hstage0 := hstage ⟨0, hN⟩
  have hcast0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
  rw [hcast0, h0, hu₀] at hstage0; rw [sys.mem_constraintSet_iff]
  intro c
  have hc1 : (sys.F *ᵥ closedLoopTraj sys π w Δ x₀ k +
      sys.G *ᵥ π (closedLoopTraj sys π w Δ x₀ k)) c ≤ sys.b c - t_stage ⟨0, hN⟩ c := hstage0 c
  have hc2 : 0 ≤ t_stage ⟨0, hN⟩ c := ht₀ c; linarith

/-- **Closed-loop constraint satisfaction from strong recursive feasibility (Remark 1)**: under
strong recursive feasibility, any feedback policy `π` selecting a first-step feasible input
whenever `feasibleInputSeqs ... x` is nonempty preserves online MPC feasibility and satisfies
`sys.constraintSet` at all time steps `k`. -/
theorem constraintSatisfaction_of_isStronglyRecursivelyFeasible (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) (hsrf : IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term)
    (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (hπ : ∀ x,
      (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
        π x ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x)
    (x₀ : Fin n_x → ℝ) (hx₀ : (feasibleInputSeqs sys N Y z t_stage t_term x₀).Nonempty)
    (ht₀ : 0 ≤ t_stage ⟨0, hN⟩) (w : ℕ → Fin n_w → ℝ) (hw : ∀ k, w k ∈ sys.disturbanceSet)
    (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (hΔ : ∀ k, Δ k ∈ sys.uncertaintySet) :
    ∀ k : ℕ, (feasibleInputSeqs sys N Y z t_stage t_term (closedLoopTraj sys π w Δ x₀ k)).Nonempty ∧
      (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈ sys.constraintSet :=
  constraintSatisfaction_of_isRecursivelyFeasible sys N hN Y z t_stage t_term π hπ
    (isRecursivelyFeasible_of_isStronglyRecursivelyFeasible sys N hN Y z t_stage t_term hsrf π hπ)
    x₀ hx₀ ht₀ w hw Δ hΔ

/-- **Robust control invariance characterization of SRF (Section 6.5.2, `CLR_main.tex`,
line 1062)**: strong recursive feasibility holds if and only if for every selector `π`
choosing a feasible first-step control input on `polytopeP0x`, the feasible state region
`polytopeP0x` is robust positively invariant (`Dynamics.IsRobustPosInvariant`) under the
closed-loop dynamics `x ↦ sys.step x (π x) w Δ`. -/
theorem isStronglyRecursivelyFeasible_iff_isRobustPosInvariant_polytopeP0x
    (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term ↔
      ∀ π : (Fin n_x → ℝ) → (Fin n_u → ℝ),
        (∀ x ∈ polytopeP0x sys N Y z t_stage t_term,
          π x ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x) →
        Dynamics.IsRobustPosInvariant
          (fun x w Δ ↦ sys.step x (π x) w Δ)
          (polytopeP0x sys N Y z t_stage t_term)
          sys.disturbanceSet sys.uncertaintySet := by
  simp only [isStronglyRecursivelyFeasible_iff, Dynamics.isRobustPosInvariant_iff,
    mem_polytopeP0x_iff_nonempty]
  refine ⟨fun hsrf π hπ x hx w hw Δ hΔ ↦ hsrf x hx (π x) (hπ x hx) w hw Δ hΔ, ?_⟩
  open scoped Classical in
  intro hrpi x hx u₀ hu₀ w hw Δ hΔ
  let π : (Fin n_x → ℝ) → (Fin n_u → ℝ) := fun y ↦
    if y = x then u₀
    else Classical.epsilon (fun u ↦ u ∈ feasibleFirstInputs sys N hN Y z t_stage t_term y)
  have hπ : ∀ y, (feasibleInputSeqs sys N Y z t_stage t_term y).Nonempty →
      π y ∈ feasibleFirstInputs sys N hN Y z t_stage t_term y := by
    intro y hy
    dsimp only [π]
    split_ifs with hyx
    · subst hyx; exact hu₀
    · obtain ⟨u_hat, hu_hat⟩ := hy
      exact Classical.epsilon_spec ⟨u_hat ⟨0, hN⟩, first_mem_feasibleFirstInputs sys hN hu_hat⟩
  have hstep := hrpi π hπ x hx w hw Δ hΔ
  simpa [π] using hstep

/-- Recursive feasibility of feedback policy `π` for the flexible online MPC formulation. -/
def IsFlexRecursivelyFeasible {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) : Prop :=
  ∀ x, (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x).Nonempty → ∀ w ∈ sys.disturbanceSet,
    ∀ Δ ∈ sys.uncertaintySet,
      (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ (sys.step x (π x) w Δ)).Nonempty

/-- Definitional equality for `IsFlexRecursivelyFeasible`. -/
lemma isFlexRecursivelyFeasible_def {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) :
    IsFlexRecursivelyFeasible sys N hN Φ_x Φ_u φ π =
      (∀ x, (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x).Nonempty → ∀ w ∈ sys.disturbanceSet,
        ∀ Δ ∈ sys.uncertaintySet, (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ
          (sys.step x (π x) w Δ)).Nonempty) := rfl

/-- Unfolding characterization of `IsFlexRecursivelyFeasible`. -/
@[simp, grind =] lemma isFlexRecursivelyFeasible_iff {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) :
    IsFlexRecursivelyFeasible sys N hN Φ_x Φ_u φ π ↔
      ∀ x, (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x).Nonempty → ∀ w ∈ sys.disturbanceSet,
        ∀ Δ ∈ sys.uncertaintySet, (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ
          (sys.step x (π x) w Δ)).Nonempty := Iff.rfl

/-- **Closed-loop constraint satisfaction for the flexible MPC formulation**: if `0 < N`, `π`
selects a first-step feasible input in `flexFeasibleFirstInputs` whenever `flexFeasibleInputSeqs`
is nonempty, `π` is recursively feasible for the flexible formulation, and `x₀` is initially
feasible, then along every closed-loop trajectory driven by disturbances in `sys.disturbanceSet`
and uncertainties in `sys.uncertaintySet`, the flexible MPC problem remains feasible at every
step `k` and `(x_k, π x_k) ∈ sys.constraintSet`. -/
theorem constraintSatisfaction_flex_of_isRecursivelyFeasible {n_Φ : ℕ} (N : ℕ) (hN : 0 < N)
    (Φ_x : Matrix (Fin n_Φ) (Fin n_x) ℝ) (Φ_u : Matrix (Fin n_Φ) (Fin N × Fin n_u) ℝ)
    (φ : Fin n_Φ → ℝ) (π : (Fin n_x → ℝ) → (Fin n_u → ℝ)) (hπ : ∀ x,
      (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x).Nonempty →
        π x ∈ flexFeasibleFirstInputs sys N hN Φ_x Φ_u φ x)
    (hrf : IsFlexRecursivelyFeasible sys N hN Φ_x Φ_u φ π) (x₀ : Fin n_x → ℝ)
    (hx₀ : (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ x₀).Nonempty)
    (w : ℕ → Fin n_w → ℝ) (hw : ∀ k, w k ∈ sys.disturbanceSet)
    (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ) (hΔ : ∀ k, Δ k ∈ sys.uncertaintySet) :
    ∀ k : ℕ, (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ (closedLoopTraj sys π w Δ x₀ k)).Nonempty ∧
      (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈ sys.constraintSet := by
  have hfeas : ∀ k : ℕ,
      (flexFeasibleInputSeqs sys N hN Φ_x Φ_u φ (closedLoopTraj sys π w Δ x₀ k)).Nonempty := by
    intro k; induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      rw [closedLoopTraj_succ]
      exact hrf (closedLoopTraj sys π w Δ x₀ k) ih (w k) (hw k) (Δ k) (hΔ k)
  intro k; have hk_feas := hfeas k; refine ⟨hk_feas, ?_⟩
  obtain ⟨u_hat, hu_hat, hu₀⟩ := hπ (closedLoopTraj sys π w Δ x₀ k) hk_feas
  obtain ⟨x_hat, h0, _, hfirst, _⟩ := hu_hat; rw [h0, hu₀] at hfirst; exact hfirst

end RecursiveFeasibility

section Witness

private noncomputable def sampleLFTPlant : UncertainLFTPlant 1 1 1 1 2 2 2 where
  A := Matrix.of fun _ _ ↦ (1 / 2 : ℝ); B := Matrix.of fun _ _ ↦ (1 : ℝ)
  Bp := Matrix.of fun _ _ ↦ (1 / 8 : ℝ); Bw := Matrix.of fun _ _ ↦ (1 / 8 : ℝ)
  Dx := Matrix.of fun _ _ ↦ (1 : ℝ); Du := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  Dw := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  ΔVert := fun v _ _ ↦ if v = 0 then (-1 : ℝ) else (1 : ℝ)
  Hw := fun i _ ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ); hw := fun _ ↦ (1 : ℝ)
  F := fun i _ ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ)
  G := fun i _ ↦ if i = 0 then (1 / 4 : ℝ) else (-1 / 4 : ℝ); b := fun _ ↦ (2 : ℝ)

private lemma sampleLFTPlant_convexHull_bound
    {Δ : Matrix (Fin 1) (Fin 1) ℝ} (hΔ : Δ ∈ sampleLFTPlant.uncertaintySet) : |Δ 0 0| ≤ 1 := by
  let S : Set (Matrix (Fin 1) (Fin 1) ℝ) := {M | |M 0 0| ≤ 1}
  have hS_conv : Convex ℝ S := by
    intro M₁ h₁ M₂ h₂ a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      abs_le] at h₁ h₂ ⊢
    constructor <;> nlinarith
  have hS_range : Set.range sampleLFTPlant.ΔVert ⊆ S := by
    rintro M ⟨v, rfl⟩; change |(sampleLFTPlant.ΔVert v) 0 0| ≤ 1
    fin_cases v <;> norm_num [sampleLFTPlant]
  exact convexHull_min hS_range hS_conv hΔ

/-- Intended-domain non-vacuity witness: on a non-degenerate LFT system with nonzero coupling
matrices and interval vertex uncertainty, strong recursive feasibility and closed-loop
constraint satisfaction hold jointly for a nonempty set of initial states. -/
theorem exists_nondegenerate_closedLoop_constraintSatisfaction :
    ∃ (sys : UncertainLFTPlant 1 1 1 1 2 2 2) (Y : Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 2 → ℝ)
      (t_stage : Fin 1 → Fin 2 → ℝ) (t_term : Fin 2 → ℝ)
      (π : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (x₀ : Fin 1 → ℝ),
      sys.Bp ≠ 0 ∧ sys.ΔVert 0 ≠ sys.ΔVert 1 ∧
        IsStronglyRecursivelyFeasible sys 1 Nat.zero_lt_one Y z t_stage t_term ∧
        (∀ w : ℕ → Fin 1 → ℝ, (∀ k, w k ∈ sys.disturbanceSet) →
          ∀ Δ : ℕ → Matrix (Fin 1) (Fin 1) ℝ, (∀ k, Δ k ∈ sys.uncertaintySet) → ∀ k : ℕ,
            (feasibleInputSeqs sys 1 Y z t_stage t_term
              (closedLoopTraj sys π w Δ x₀ k)).Nonempty ∧
            (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈
              sys.constraintSet) := by
  let Y : Matrix (Fin 2) (Fin 1) ℝ := fun i _ ↦ if i = 0 then (2 : ℝ) else (-2 : ℝ)
  let z : Fin 2 → ℝ := fun _ ↦ (2 : ℝ); let t_stage : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ (0 : ℝ)
  let t_term : Fin 2 → ℝ := fun _ ↦ (0 : ℝ)
  let π : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ -(8 / 9 : ℝ) * x 0
  let x₀ : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
  have hBp : sampleLFTPlant.Bp ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [sampleLFTPlant] at h00
  have hVert : sampleLFTPlant.ΔVert 0 ≠ sampleLFTPlant.ΔVert 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [sampleLFTPlant] at h00
  have hchar : ∀ (x : Fin 1 → ℝ) (u : Fin 1 → Fin 1 → ℝ),
      u ∈ feasibleInputSeqs sampleLFTPlant 1 Y z t_stage t_term x ↔
        |x 0 + (1 / 4 : ℝ) * u 0 0| ≤ 2 ∧ |(1 / 2 : ℝ) * x 0 + u 0 0| ≤ 1 := by
    intro x u; rw [mem_feasibleInputSeqs_iff, isOnlineMPCFeasible_iff_eq_nomRollout]
    have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := Fin.ext rfl
    rw [Fin.forall_fin_one, hlast, nomRollout_succ, Fin.castSucc_zero, nomRollout_zero]
    simp only [Pi.le_def, Fin.forall_fin_two, Fin.isValue, Pi.sub_apply, Pi.add_apply, t_stage,
      t_term, sub_zero, sampleLFTPlant, Y, z, mulVec, dotProduct, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ite_true, Fin.reduceEq,
      ite_false, one_mul, abs_le]
    exact ⟨fun ⟨_, ⟨h1, _⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨_, h2⟩, ⟨_, _⟩⟩ ↦ ⟨trivial, ⟨h2, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hsrf :
      IsStronglyRecursivelyFeasible sampleLFTPlant 1 Nat.zero_lt_one Y z t_stage t_term := by
    intro x _ u₀ hu₀ w hw Δ hΔ; obtain ⟨u, hu, rfl⟩ := hu₀
    have hx := (hchar x u).mp hu; have hΔb := sampleLFTPlant_convexHull_bound hΔ
    have hw0 := hw 0; have hw1 := hw 1
    simp only [sampleLFTPlant, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, ite_true, Fin.reduceEq, ite_false, one_mul, neg_mul]
      at hw0 hw1
    have hstep : sampleLFTPlant.step x (u 0) w Δ 0 = ((1 / 2 : ℝ) * x 0 + u 0 0) +
        (1 / 8 : ℝ) * (Δ 0 0 * (x 0 + (1 / 2 : ℝ) * u 0 0 + (1 / 4 : ℝ) * w 0)) +
        (1 / 8 : ℝ) * w 0 := by
      simp only [UncertainLFTPlant.step_def, UncertainLFTPlant.outputChan_def, sampleLFTPlant,
        Pi.add_apply, mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton]; ring
    simp only [abs_le] at hx hΔb
    have hprod : |Δ 0 0 * (x 0 + (1 / 2 : ℝ) * u 0 0 + (1 / 4 : ℝ) * w 0)| ≤ (1 : ℝ) * 4 := by
      rw [abs_mul]; refine mul_le_mul (abs_le.mpr hΔb) ?_ (abs_nonneg _) zero_le_one
      rw [abs_le]; constructor <;> linarith
    rw [abs_le] at hprod
    have hxbnd : |sampleLFTPlant.step x (u 0) w Δ 0| ≤ 2 := by
      rw [hstep, abs_le]; constructor <;> linarith
    refine ⟨fun _ _ ↦ -(8 / 9 : ℝ) * sampleLFTPlant.step x (u 0) w Δ 0, (hchar _ _).mpr ?_⟩
    have h0eq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    rw [abs_le] at hxbnd; simp only [abs_le, h0eq]; constructor <;> constructor <;> linarith
  have hpi : ∀ x, (feasibleInputSeqs sampleLFTPlant 1 Y z t_stage t_term x).Nonempty →
      π x ∈ feasibleFirstInputs sampleLFTPlant 1 Nat.zero_lt_one Y z t_stage t_term x := by
    intro x ⟨u, hu⟩; have hx := (hchar x u).mp hu; simp only [abs_le] at hx
    refine ⟨fun _ _ ↦ -(8 / 9 : ℝ) * x 0, (hchar x _).mpr ?_, rfl⟩
    simp only [abs_le]; constructor <;> constructor <;> linarith
  have hx0 : (feasibleInputSeqs sampleLFTPlant 1 Y z t_stage t_term x₀).Nonempty :=
    ⟨fun _ _ ↦ 0, (hchar x₀ _).mpr (by simp [x₀])⟩
  exact ⟨sampleLFTPlant, Y, z, t_stage, t_term, π, x₀, hBp, hVert, hsrf, fun w hw Δ hΔ ↦
    constraintSatisfaction_of_isStronglyRecursivelyFeasible sampleLFTPlant 1 Nat.zero_lt_one Y z
      t_stage t_term hsrf π hpi x₀ hx0 (fun _ ↦ le_rfl) w hw Δ hΔ⟩

end Witness

end Papers.arxiv_2303_11021
