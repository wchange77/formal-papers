module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.CentralizedLQR

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Numerical Simulation Systems: Algebraic, Topological, and Riccati Analysis

Formalizes the exact parameters, graph topologies, controllability properties, and discrete-time
algebraic Riccati equation (DARE) solvability analyses for both numerical simulation systems in
Section 4 of `Optimal-Consensus0922.tex` (`arXiv:2309.12577`v1) under standard Lean axioms:

- Four-agent homogeneous neighbor-error system (`Fin 4`, `n = Fin 2`, `m i = Fin 1`): unstable
  open-loop matrix `sim1A`, single-agent controllability of `(sim1A, sim1B)`, directed spanning
  tree `sim1Tree` with three neighbor-error blocks and root `H_4 = 0`, global error controllability
  and unique positive definite stabilizing DARE solution on `sim1Tree`, and impossibility of
  closed-loop Schur stability or positive definite error DARE solutions on any strongly connected
  four-agent digraph (`4 ≤ |E|`).
- Three-agent heterogeneous neighbor-state system (`Fin 3`, `n = Fin 1`, `m i = Fin 2`) on the
  directed 3-cycle `directedCycle3Graph`: row-space equivalence between `sim2C` and
  `neighborStateMeas`, equality of `unweightedGraphStateCost` with `completeLaplacianCost`,
  non-existence of a positive definite DARE solution for `completeLaplacianCost sim2Q` via the
  marginal consensus mode `sim2Ones`, and existence and uniqueness of a positive definite
  stabilizing DARE solution under `(1 / 2 : ℝ) • 1`.

## Main declarations

- `Papers.arxiv_2309_12577.sim1A`, `Papers.arxiv_2309_12577.sim1B`,
  `Papers.arxiv_2309_12577.sim1Q`, `Papers.arxiv_2309_12577.sim1R`,
  `Papers.arxiv_2309_12577.sim1H1`, `Papers.arxiv_2309_12577.sim1H2`,
  `Papers.arxiv_2309_12577.sim1H3`, `Papers.arxiv_2309_12577.sim1H4`,
  `Papers.arxiv_2309_12577.not_isSchurStable_sim1A`,
  `Papers.arxiv_2309_12577.isControllable_sim1A_sim1B`.
- `Papers.arxiv_2309_12577.sim1Tree`,
  `Papers.arxiv_2309_12577.isControllable_sim1Tree_error`,
  `Papers.arxiv_2309_12577.sim1Tree_existsUnique_posDef_dare`,
  `Papers.arxiv_2309_12577.four_le_card_errorEdge_of_isStronglyConnected`,
  `Papers.arxiv_2309_12577.sim1_no_posDef_dare_of_isStronglyConnected`.
- `Papers.arxiv_2309_12577.directedCycle3Graph`, `Papers.arxiv_2309_12577.sim2A`,
  `Papers.arxiv_2309_12577.sim2B`, `Papers.arxiv_2309_12577.sim2Q`,
  `Papers.arxiv_2309_12577.sim2R`, `Papers.arxiv_2309_12577.sim2C`,
  `Papers.arxiv_2309_12577.unweightedGraphStateCost_directedCycle3Graph`,
  `Papers.arxiv_2309_12577.sim2_no_posDef_dare_completeLaplacian`,
  `Papers.arxiv_2309_12577.sim2_existsUnique_posDef_dare_half_one`.

## Source correspondence

- `Optimal-Consensus0922.tex` (`arXiv:2309.12577`v1) Section 4 (L2242–2437):
  first simulation system (L2248–2341) and second simulation
  system (L2344–2437).

## Formalization Notes

- In `Optimal-Consensus0922.tex` Section 4 (L2268–2280), three error blocks with `H_4 = 0` define a
  rooted spanning tree (`¬ sim1Tree.IsStronglyConnected`), whereas on any strongly connected
  four-agent digraph, `4 ≤ |E|` yields a cycle vector on which
  `sim1Aᵀ` has uncontrollable eigenvalue `11 / 10 > 1`, precluding any positive definite error DARE
  solution (`sim1_no_posDef_dare_of_isStronglyConnected`). Moreover, L2277–2279 prints
  `H_3 = [0, I_2, 0]` (duplicating `H_2`) instead of `[0, 0, I_2]` (`sim1H3`).
- In `Optimal-Consensus0922.tex` Section 4 (L2352–2397), with `A = 1`, `Q = 1`, and Laplacian state
  weight `completeLaplacianCost sim2Q`, every positive semidefinite DARE solution annihilates
  `sim2Ones` and cannot be positive definite (`sim2_no_posDef_dare_completeLaplacian`); the
  strictly positive definite state weight `(1 / 2 : ℝ) • 1` yields a unique positive definite
  stabilizing DARE solution (`sim2_existsUnique_posDef_dare_half_one`) matching L2383–2396.
-/

public section

open Filter Matrix Relation
open scoped Kronecker Matrix

namespace Papers.arxiv_2309_12577

private lemma existsUnique_posDef_dare_of_smul_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {c : ℝ} (hc : 0 < c) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B (c • 1) R P) ∧
    ∃! P : Matrix n n ℝ, P.PosDef ∧ Matrix.riccatiStep A B (c • 1) R P = P := by
  let C : Matrix n n ℝ := Real.sqrt c • (1 : Matrix n n ℝ)
  have hC_sq : Cᵀ * C = c • (1 : Matrix n n ℝ) := by
    simp only [C, Matrix.transpose_smul, Matrix.transpose_one, mul_smul_comm, mul_one, smul_smul,
      Real.mul_self_sqrt hc.le]
  have hobs : Matrix.IsObservable A C := Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ by
    have h0 := hx 0
    simp only [C, pow_zero, mul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr hc).ne'
  have hexu : ∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B (c • 1) R P := by
    rw [← hC_sq]; exact Matrix.existsUnique_isStabilizingDARE hR hstab hobs.isDetectable
  let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B (Cᵀ * C) R 0)
  have hPstar_stab : Matrix.IsStabilizingDARE A B (c • 1) R Pstar := by
    rw [← hC_sq]; exact Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab hobs.isDetectable
  have hPstar_pd : Pstar.PosDef :=
    Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hstab hobs
  refine ⟨hexu, Pstar, ⟨hPstar_pd, (Matrix.isStabilizingDARE_iff.mp hPstar_stab).2.1⟩, ?_⟩
  rintro P' ⟨hP'pd, hdare'⟩
  exact hexu.unique (isStabilizingDARE_of_posDef_of_posDef_Q (Matrix.PosDef.one.smul hc)
    hR hP'pd hdare') hPstar_stab

/-! ### Four-agent homogeneous neighbor-error simulation system -/

section FirstSimulation

/-- Two-dimensional open-loop state matrix `A` with entries `11 / 10`, `3 / 10`, `0`, `4 / 5`. -/
@[nolint defsWithUnderscore]
noncomputable def sim1A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 11 / 10 | 0, 1 => 3 / 10 | 1, 0 => 0 | 1, 1 => 4 / 5

/-- Definitional formula for `sim1A`. -/
theorem sim1A_def :
    sim1A = Matrix.of fun | 0, 0 => 11 / 10 | 0, 1 => 3 / 10 | 1, 0 => 0 | 1, 1 => 4 / 5 := by rfl

@[simp] lemma sim1A_zero_zero : sim1A 0 0 = 11 / 10 := by rfl
@[simp] lemma sim1A_zero_one : sim1A 0 1 = 3 / 10 := by rfl
@[simp] lemma sim1A_one_zero : sim1A 1 0 = 0 := by rfl
@[simp] lemma sim1A_one_one : sim1A 1 1 = 4 / 5 := by rfl

/-- Single-input column matrix `B = [1, 1 / 2]ᵀ` for the four-agent homogeneous system. -/
@[nolint defsWithUnderscore]
noncomputable def sim1B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, _ => 1 | 1, _ => 1 / 2

/-- Definitional formula for `sim1B`. -/
theorem sim1B_def : sim1B = Matrix.of fun | 0, _ => 1 | 1, _ => 1 / 2 := by rfl

@[simp] lemma sim1B_zero_zero : sim1B 0 0 = 1 := by rfl
@[simp] lemma sim1B_one_zero : sim1B 1 0 = 1 / 2 := by rfl

/-- Identity error-block state weight `Q = I_2` for the four-agent homogeneous system. -/
@[nolint defsWithUnderscore]
noncomputable def sim1Q : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional formula for `sim1Q`. -/
theorem sim1Q_def : sim1Q = 1 := by rfl

/-- Positive definiteness of `sim1Q = I_2`. -/
theorem posDef_sim1Q : sim1Q.PosDef := sim1Q_def ▸ Matrix.PosDef.one

/-- Unit scalar input weights `R_i = 1` for each of the four agents. -/
@[nolint defsWithUnderscore]
noncomputable def sim1R : Fin 4 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

/-- Definitional formula for `sim1R`. -/
theorem sim1R_def : sim1R = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp] lemma sim1R_apply (i : Fin 4) : sim1R i = 1 := by rfl

/-- Positive definiteness of `sim1R i` for every agent `i : Fin 4`. -/
theorem posDef_sim1R (i : Fin 4) : (sim1R i).PosDef := (sim1R_apply i).symm ▸ Matrix.PosDef.one

/-- First agent neighbor-error measurement matrix `H_1 = [I_2, 0, 0]`. -/
@[nolint defsWithUnderscore]
noncomputable def sim1H1 : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun α p ↦ if p.1 = 0 ∧ α = p.2 then 1 else 0

/-- Second agent neighbor-error measurement matrix `H_2 = [0, I_2, 0]`. -/
@[nolint defsWithUnderscore]
noncomputable def sim1H2 : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun α p ↦ if p.1 = 1 ∧ α = p.2 then 1 else 0

/-- Third agent neighbor-error measurement matrix `H_3 = [0, 0, I_2]` selecting the third block. -/
@[nolint defsWithUnderscore]
noncomputable def sim1H3 : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun α p ↦ if p.1 = 2 ∧ α = p.2 then 1 else 0

/-- Fourth agent zero neighbor-error measurement matrix `H_4 = 0` at the spanning-tree root. -/
@[nolint defsWithUnderscore]
noncomputable def sim1H4 : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ := 0

@[simp] lemma sim1H1_apply (α : Fin 2) (p : Fin 3 × Fin 2) :
    sim1H1 α p = if p.1 = 0 ∧ α = p.2 then 1 else 0 := by rfl
@[simp] lemma sim1H2_apply (α : Fin 2) (p : Fin 3 × Fin 2) :
    sim1H2 α p = if p.1 = 1 ∧ α = p.2 then 1 else 0 := by rfl
@[simp] lemma sim1H3_apply (α : Fin 2) (p : Fin 3 × Fin 2) :
    sim1H3 α p = if p.1 = 2 ∧ α = p.2 then 1 else 0 := by rfl
@[simp] lemma sim1H4_apply (α : Fin 2) (p : Fin 3 × Fin 2) : sim1H4 α p = 0 := by rfl

/-- The open-loop state matrix `sim1A` is not Schur stable because its eigenvalue `11 / 10` lies
outside the open unit disk. -/
theorem not_isSchurStable_sim1A : ¬ sim1A.IsSchurStable := by
  rw [Matrix.isSchurStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num

private noncomputable def sim1SteerControl (v : Fin 2 → ℝ) : ℕ → Fin 1 → ℝ
  | 0 => fun _ ↦ (20 / 9 : ℝ) * (v 0 - 2 * v 1)
  | 1 => fun _ ↦ (-16 / 9 : ℝ) * v 0 + (50 / 9 : ℝ) * v 1
  | _ + 2 => 0

private lemma controlTrajectory_sim1SteerControl (v : Fin 2 → ℝ) :
    Matrix.controlTrajectory sim1A sim1B 0 (sim1SteerControl v) 2 = v := by
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
  ext α; fin_cases α <;>
  · simp [sim1SteerControl, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The single-agent pair `(sim1A, sim1B)` is controllable in two steps. -/
theorem isControllable_sim1A_sim1B : Matrix.IsControllable sim1A sim1B :=
  Matrix.isControllable_iff_forall_exists_control_zero.mpr fun v ↦
    ⟨2, sim1SteerControl v, controlTrajectory_sim1SteerControl v⟩

/-- Directed spanning-tree topology `3 → 0 → 1 → 2` on `Fin 4` with three error arcs and root `3`
having empty in-neighborhood. -/
@[nolint defsWithUnderscore]
def sim1Tree : Digraph (Fin 4) where
  Adj u v := (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Decidability of adjacency in `sim1Tree`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSim1TreeAdj : DecidableRel sim1Tree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))

@[simp] lemma sim1Tree_adj (u v : Fin 4) :
    sim1Tree.Adj u v ↔ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := Iff.rfl

/-- `sim1Tree` has no self-loops. -/
theorem isLoopless_sim1Tree : sim1Tree.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> simp

/-- `sim1Tree` is quasi-strongly connected with directed spanning root `3 : Fin 4`. -/
theorem isQuasiStronglyConnected_sim1Tree : sim1Tree.IsQuasiStronglyConnected := by
  rw [Digraph.isQuasiStronglyConnected_iff]
  have h30 : sim1Tree.Adj 3 0 := by simp
  have h01 : sim1Tree.Adj 0 1 := by simp
  have h12 : sim1Tree.Adj 1 2 := by simp
  refine ⟨3, fun v ↦ ?_⟩; fin_cases v
  · exact ReflTransGen.single h30
  · exact (ReflTransGen.single h30).tail h01
  · exact ((ReflTransGen.single h30).tail h01).tail h12
  · exact ReflTransGen.refl

/-- The underlying undirected graph of `sim1Tree` is preconnected. -/
theorem preconnected_sim1Tree : sim1Tree.toSimpleGraphInclusive.Preconnected :=
  isQuasiStronglyConnected_sim1Tree.preconnected

private lemma eq_three_of_reflTransGen_sim1Tree {u v : Fin 4}
    (h : ReflTransGen sim1Tree.Adj u v) (hv : v = 3) : u = 3 := by
  induction h with
  | refl => exact hv
  | @tail _ _ _ hab _ => subst hv; simp at hab

/-- `sim1Tree` is not strongly connected because root `3` has no incoming arcs. -/
theorem not_isStronglyConnected_sim1Tree : ¬ sim1Tree.IsStronglyConnected := fun hsc ↦
  absurd (eq_three_of_reflTransGen_sim1Tree (hsc.reflTransGen 0 3) rfl) (by decide)

/-- Explicit bijection between `Fin 3` and the three neighbor-error edges of `sim1Tree`. -/
@[nolint defsWithUnderscore]
def sim1ErrorEdgeEquiv : Fin 3 ≃ ErrorEdge sim1Tree where
  toFun | 0 => ⟨(0, 3), by simp⟩ | 1 => ⟨(1, 0), by simp⟩ | 2 => ⟨(2, 1), by simp⟩
  invFun e := if e.1.1 = 0 then 0 else if e.1.1 = 1 then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, hab⟩; dsimp only at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- `sim1Tree` has exactly three neighbor-error edges. -/
theorem card_errorEdge_sim1Tree : Fintype.card (ErrorEdge sim1Tree) = 3 := by
  simpa using (Fintype.card_congr sim1ErrorEdgeEquiv).symm

/-- Root agent `3 : Fin 4` has no in-neighbors in `sim1Tree`, matching `sim1H4 = 0`. -/
theorem isEmpty_inNeighbor_sim1Tree_three : IsEmpty { j : Fin 4 // sim1Tree.Adj j 3 } :=
  ⟨fun ⟨_, hj⟩ ↦ by simp at hj⟩

/-- Under `sim1ErrorEdgeEquiv`, `sim1H1`, `sim1H2`, and `sim1H3` match `neighborErrorMeas sim1Tree`
for agents `0`, `1`, and `2`. -/
theorem sim1H_mulVec_eq_neighborErrorMeas (v : ErrorEdge sim1Tree × Fin 2 → ℝ) (α : Fin 2) :
    let v₃ : Fin 3 × Fin 2 → ℝ := fun p ↦ v (sim1ErrorEdgeEquiv p.1, p.2)
    (sim1H1 *ᵥ v₃) α = (neighborErrorMeas sim1Tree 0 *ᵥ v) (⟨3, by simp⟩, α) ∧
      (sim1H2 *ᵥ v₃) α = (neighborErrorMeas sim1Tree 1 *ᵥ v) (⟨0, by simp⟩, α) ∧
      (sim1H3 *ᵥ v₃) α = (neighborErrorMeas sim1Tree 2 *ᵥ v) (⟨1, by simp⟩, α) := by
  intro v₃; refine ⟨?_, ?_, ?_⟩ <;>
  · rw [neighborErrorMeas_mulVec_apply]; fin_cases α <;>
      simp [v₃, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        sim1ErrorEdgeEquiv]

private lemma agentTrajectory_eq_controlTrajectory_agent {V n : Type*} {m : V → Type*}
    [Fintype n] [∀ i, Fintype (m i)] (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (x₀ : V → n → ℝ) (u : ℕ → ∀ i : V, m i → ℝ) (k : ℕ) (i : V) :
    agentTrajectory A B x₀ u k i =
      Matrix.controlTrajectory A (B i) (x₀ i) (fun j ↦ u j i) k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [agentTrajectory_succ, Matrix.controlTrajectory_succ, ih]

/-- On the spanning tree `sim1Tree`, the lifted neighbor-error pair `(tildeAErr, barB)` is
controllable in two steps. -/
theorem isControllable_sim1Tree_error :
    Matrix.IsControllable (tildeAErr sim1Tree sim1A) (barB sim1Tree (fun _ ↦ sim1B)) := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]; intro e
  let e₀ : Fin 2 → ℝ := fun α ↦ e (⟨(0, 3), by simp⟩, α)
  let e₁ : Fin 2 → ℝ := fun α ↦ e (⟨(1, 0), by simp⟩, α)
  let e₂ : Fin 2 → ℝ := fun α ↦ e (⟨(2, 1), by simp⟩, α)
  let xf : Fin 4 → Fin 2 → ℝ := fun | 0 => e₀ | 1 => e₀ + e₁ | 2 => e₀ + e₁ + e₂ | 3 => 0
  let u : ℕ → Fin 4 → Fin 1 → ℝ := fun k i ↦ sim1SteerControl (xf i) k
  refine ⟨2, fun j ↦ stackInput (u j), ?_⟩
  have hx2 : agentTrajectory sim1A (fun _ ↦ sim1B) 0 u 2 = xf := by
    ext i α; rw [agentTrajectory_eq_controlTrajectory_agent]
    exact congrFun (controlTrajectory_sim1SteerControl (xf i)) α
  have herr0 : errorVector sim1Tree (0 : Fin 4 → Fin 2 → ℝ) = 0 := by ext ⟨_, _⟩; simp
  have hlift := errorVector_agentTrajectory_eq_controlTrajectory sim1Tree sim1A (fun _ ↦ sim1B)
    0 u 2
  rw [hx2, herr0] at hlift; rw [← hlift]
  ext ⟨⟨⟨a, b⟩, hab⟩, α⟩; dsimp only at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [xf, e₀, e₁, e₂]

/-- Stabilizability of the lifted neighbor-error pair on `sim1Tree`. -/
theorem isStabilizable_sim1Tree_error :
    Matrix.IsStabilizable (tildeAErr sim1Tree sim1A) (barB sim1Tree (fun _ ↦ sim1B)) :=
  isControllable_sim1Tree_error.isStabilizable

/-- On the spanning tree `sim1Tree`, the error DARE admits a unique stabilizing solution, and this
solution is also the unique positive definite DARE solution. -/
theorem sim1Tree_existsUnique_posDef_dare :
    (∃! Pe : Matrix (ErrorEdge sim1Tree × Fin 2) (ErrorEdge sim1Tree × Fin 2) ℝ,
      Matrix.IsStabilizingDARE (tildeAErr sim1Tree sim1A) (barB sim1Tree (fun _ ↦ sim1B))
        (tildeQErr sim1Tree sim1Q) (rDiag sim1R) Pe) ∧
    ∃! Pe : Matrix (ErrorEdge sim1Tree × Fin 2) (ErrorEdge sim1Tree × Fin 2) ℝ,
      Pe.PosDef ∧
        Matrix.riccatiStep (tildeAErr sim1Tree sim1A) (barB sim1Tree (fun _ ↦ sim1B))
          (tildeQErr sim1Tree sim1Q) (rDiag sim1R) Pe = Pe := by
  have hQ_eq : tildeQErr sim1Tree sim1Q = (1 : ℝ) • 1 := by
    ext ⟨e₁, α₁⟩ ⟨e₂, α₂⟩
    by_cases he : e₁ = e₂ <;> by_cases hα : α₁ = α₂ <;> simp [tildeQ_err_def, sim1Q_def, he, hα]
  rw [hQ_eq]
  exact existsUnique_posDef_dare_of_smul_one zero_lt_one (posDef_R_diag posDef_sim1R)
    isStabilizable_sim1Tree_error

/-- Every strongly connected digraph on `Fin 4` has at least four directed error edges. -/
theorem four_le_card_errorEdge_of_isStronglyConnected (G : Digraph (Fin 4)) [DecidableRel G.Adj]
    (hG : G.IsStronglyConnected) : 4 ≤ Fintype.card (ErrorEdge G) := by
  classical
  have hin : ∀ i : Fin 4, ∃ j : Fin 4, G.Adj j i := fun i ↦ by
    have hne : i + 1 ≠ i := by fin_cases i <;> decide
    have hwalk := hG.reflTransGen (i + 1) i
    generalize hu : i + 1 = u at hwalk
    cases hwalk with | refl => exact absurd hu hne | tail _ hji => exact ⟨_, hji⟩
  let f : Fin 4 → ErrorEdge G := fun i ↦ ⟨(i, (hin i).choose), (hin i).choose_spec⟩
  simpa using Fintype.card_le_of_injective f fun _ _ h ↦ congrArg (fun e : ErrorEdge G ↦ e.1.1) h

private lemma exists_nonzero_cycle_vec_of_isStronglyConnected (G : Digraph (Fin 4))
    [DecidableRel G.Adj] (hG : G.IsStronglyConnected) :
    ∃ c : ErrorEdge G → ℝ, c ≠ 0 ∧ ∀ i : Fin 4,
      (∑ e : ErrorEdge G, ((if e.1.1 = i then c e else 0) - (if e.1.2 = i then c e else 0))) =
        0 := by
  let incMap : (ErrorEdge G → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun c i ↦
        ∑ e : ErrorEdge G, ((if e.1.1 = i then c e else 0) - (if e.1.2 = i then c e else 0))
      map_add' := fun _ _ ↦ by
        ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring }
  let proj3 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v k ↦ v k.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcard := four_le_card_errorEdge_of_isStronglyConnected G hG
  have hlt : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (ErrorEdge G → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hker : LinearMap.ker (proj3.comp incMap) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  have hex : ∃ c : ErrorEdge G → ℝ, c ≠ 0 ∧ (proj3.comp incMap) c = 0 := by
    by_contra! hall; apply hker; rw [Submodule.eq_bot_iff]
    exact fun c hc ↦ by by_contra hc0; exact hall c hc0 hc
  obtain ⟨c, hc_ne, hc3⟩ := hex
  have hsum0 : (∑ i : Fin 4, incMap c i) = 0 := by
    dsimp [incMap]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [Finset.sum_sub_distrib]; simp
  have h0 : incMap c 0 = 0 := congrFun hc3 0
  have h1 : incMap c 1 = 0 := congrFun hc3 1
  have h2 : incMap c 2 = 0 := congrFun hc3 2
  have h3 : incMap c 3 = 0 := by rw [Fin.sum_univ_four] at hsum0; linarith
  exact ⟨c, hc_ne, fun i ↦ by fin_cases i <;> assumption⟩

/-- **Impossibility on strongly connected four-agent graphs**: for every strongly connected digraph
`G : Digraph (Fin 4)`, no feedback gain `Ke` makes
`tildeAErr G sim1A + barB G (fun _ ↦ sim1B) * Ke` Schur stable, and the error DARE admits no
positive definite solution `Pe`. -/
theorem sim1_no_posDef_dare_of_isStronglyConnected (G : Digraph (Fin 4)) [DecidableRel G.Adj]
    (hG : G.IsStronglyConnected) :
    (∀ Ke : Matrix (Σ _ : Fin 4, Fin 1) (ErrorEdge G × Fin 2) ℝ,
      ¬ (tildeAErr G sim1A + barB G (fun _ ↦ sim1B) * Ke).IsSchurStable) ∧
    ¬ ∃ Pe : Matrix (ErrorEdge G × Fin 2) (ErrorEdge G × Fin 2) ℝ,
      Pe.PosDef ∧
        Matrix.riccatiStep (tildeAErr G sim1A) (barB G (fun _ ↦ sim1B))
          (tildeQErr G sim1Q) (rDiag sim1R) Pe = Pe := by
  obtain ⟨c, hc_ne, hc_inc⟩ := exists_nonzero_cycle_vec_of_isStronglyConnected G hG
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let u : ErrorEdge G × Fin 2 → ℝ := fun p ↦ c p.1 * w p.2
  have hw_eig : sim1Aᵀ *ᵥ w = (11 / 10 : ℝ) • w := by
    ext α; fin_cases α
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hu_Bt : (barB G (fun _ ↦ sim1B))ᵀ *ᵥ u = 0 := by
    ext ⟨i, β⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, barB_apply, barB_agent_apply,
      Fintype.sum_prod_type, u, Pi.zero_apply]
    have hfactor : ∀ e : ErrorEdge G,
        (∑ x : Fin 2,
          ((if e.1.1 = i then sim1B x β else 0) - (if e.1.2 = i then sim1B x β else 0)) *
            (c e * w x)) =
          ((if e.1.1 = i then c e else 0) - (if e.1.2 = i then c e else 0)) *
            (∑ x : Fin 2, sim1B x β * w x) := fun e ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    simp_rw [hfactor, ← Finset.sum_mul, hc_inc i, zero_mul]
  have hu_At : (tildeAErr G sim1A)ᵀ *ᵥ u = (11 / 10 : ℝ) • u := by
    ext ⟨e, α⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tildeA_err_def,
      Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, u, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte, one_mul]
      have hα := congrFun hw_eig α
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
        smul_eq_mul] at hα
      calc (∑ x : Fin 2, sim1A x α * (c e * w x))
          = c e * (∑ x : Fin 2, sim1A x α * w x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = c e * (11 / 10 * w α) := by rw [hα]
        _ = 11 / 10 * (c e * w α) := by ring
    · intro e' _ he'; simp [he']
    · intro he; exact absurd (Finset.mem_univ e) he
  have hno_schur : ∀ Ke : Matrix (Σ _ : Fin 4, Fin 1) (ErrorEdge G × Fin 2) ℝ,
      ¬ (tildeAErr G sim1A + barB G (fun _ ↦ sim1B) * Ke).IsSchurStable := by
    intro Ke hschur
    let Mcl := (tildeAErr G sim1A + barB G (fun _ ↦ sim1B) * Ke)ᵀ
    have hMu : Mcl *ᵥ u = (11 / 10 : ℝ) • u := by
      dsimp only [Mcl]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        hu_Bt, Matrix.mulVec_zero, add_zero, hu_At]
    let uℂ : ErrorEdge G × Fin 2 → ℂ := fun p ↦ (u p : ℂ)
    have huℂ_ne : uℂ ≠ 0 := by
      obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hc_ne
      exact fun h0 ↦ he₀ (by simpa [uℂ, u, w] using congrArg Complex.re (congrFun h0 (e₀, 0)))
    have hMuℂ : (Mcl.map (algebraMap ℝ ℂ)) *ᵥ uℂ = (11 / 10 : ℂ) • uℂ := by
      ext p
      have hp : ((Mcl *ᵥ u) p : ℂ) = (((11 / 10 : ℝ) • u) p : ℂ) :=
        congrArg Complex.ofReal (congrFun hMu p)
      simpa [uℂ, Matrix.mulVec, dotProduct] using hp
    have hlt1 := (Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one.mp hschur.transpose)
      (11 / 10 : ℂ) uℂ huℂ_ne hMuℂ
    linarith [show (1 : ℝ) ≤ ‖(11 / 10 : ℂ)‖ by norm_num]
  refine ⟨hno_schur, fun ⟨Pe, hPe, hdare⟩ ↦ ?_⟩
  have hcl := (Matrix.isStabilizingDARE_iff.mp (isStabilizingDARE_of_posDef_of_posDef_Q
    (posDef_tildeQ_err G posDef_sim1Q) (posDef_R_diag posDef_sim1R) hPe hdare)).2.2
  rw [← add_mul_dareFeedbackGain] at hcl
  exact hno_schur _ hcl

end FirstSimulation

/-! ### Three-agent heterogeneous neighbor-state simulation system -/

section SecondSimulation

/-- Directed three-cycle graph `0 → 1 → 2 → 0` on `Fin 3`. -/
@[nolint defsWithUnderscore]
def directedCycle3Graph : Digraph (Fin 3) where
  Adj u v := v = u + 1

/-- Decidability of adjacency in `directedCycle3Graph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDirectedCycle3GraphAdj : DecidableRel directedCycle3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v = u + 1))

@[simp]
lemma directedCycle3Graph_adj (u v : Fin 3) : directedCycle3Graph.Adj u v ↔ v = u + 1 := Iff.rfl

/-- `directedCycle3Graph` has no self-loops. -/
theorem isLoopless_directedCycle3Graph : directedCycle3Graph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> decide

/-- `directedCycle3Graph` is strongly connected. -/
theorem isStronglyConnected_directedCycle3Graph : directedCycle3Graph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : directedCycle3Graph.Adj 0 1 := by decide
  have h12 : directedCycle3Graph.Adj 1 2 := by decide
  have h20 : directedCycle3Graph.Adj 2 0 := by decide
  intro u v; fin_cases u <;> fin_cases v
  · exact ReflTransGen.refl
  · exact ReflTransGen.single h01
  · exact (ReflTransGen.single h01).tail h12
  · exact (ReflTransGen.single h12).tail h20
  · exact ReflTransGen.refl
  · exact ReflTransGen.single h12
  · exact ReflTransGen.single h20
  · exact (ReflTransGen.single h20).tail h01
  · exact ReflTransGen.refl

/-- Scalar state matrix `A = 1` for the three-agent heterogeneous system. -/
@[nolint defsWithUnderscore]
noncomputable def sim2A : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional formula for `sim2A`. -/
theorem sim2A_def : sim2A = 1 := by rfl

/-- Heterogeneous two-input row matrices `B_1 = [3/2, 1/2]`, `B_2 = [4/5, 1]`,
`B_3 = [1, -1/5]`. -/
@[nolint defsWithUnderscore]
noncomputable def sim2B : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ
  | 0 => Matrix.of fun _ β ↦ match β with | 0 => 3 / 2 | 1 => 1 / 2
  | 1 => Matrix.of fun _ β ↦ match β with | 0 => 4 / 5 | 1 => 1
  | 2 => Matrix.of fun _ β ↦ match β with | 0 => 1 | 1 => -1 / 5

/-- Definitional formula for `sim2B`. -/
theorem sim2B_def :
    sim2B = fun
      | 0 => Matrix.of fun _ β ↦ match β with | 0 => 3 / 2 | 1 => 1 / 2
      | 1 => Matrix.of fun _ β ↦ match β with | 0 => 4 / 5 | 1 => 1
      | 2 => Matrix.of fun _ β ↦ match β with | 0 => 1 | 1 => -1 / 5 := by
  funext i; fin_cases i <;> rfl

@[simp] lemma sim2B_zero_zero : sim2B 0 0 0 = 3 / 2 := by rfl
@[simp] lemma sim2B_zero_one : sim2B 0 0 1 = 1 / 2 := by rfl
@[simp] lemma sim2B_one_zero : sim2B 1 0 0 = 4 / 5 := by rfl
@[simp] lemma sim2B_one_one : sim2B 1 0 1 = 1 := by rfl
@[simp] lemma sim2B_two_zero : sim2B 2 0 0 = 1 := by rfl
@[simp] lemma sim2B_two_one : sim2B 2 0 1 = -1 / 5 := by rfl

/-- Unit scalar state weight `Q = 1` for the three-agent heterogeneous system. -/
@[nolint defsWithUnderscore]
noncomputable def sim2Q : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional formula for `sim2Q`. -/
theorem sim2Q_def : sim2Q = 1 := by rfl

/-- Positive definiteness of `sim2Q = 1`. -/
theorem posDef_sim2Q : sim2Q.PosDef := sim2Q_def ▸ Matrix.PosDef.one

/-- Identity `2 × 2` input weights `R_i = I_2` for each of the three agents. -/
@[nolint defsWithUnderscore]
noncomputable def sim2R : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Definitional formula for `sim2R`. -/
theorem sim2R_def : sim2R = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

@[simp] lemma sim2R_apply (i : Fin 3) : sim2R i = 1 := by rfl

/-- Positive definiteness of `sim2R i` for every agent `i : Fin 3`. -/
theorem posDef_sim2R (i : Fin 3) : (sim2R i).PosDef := (sim2R_apply i).symm ▸ Matrix.PosDef.one

/-- Per-agent `2 × 3` state measurement matrices `C_1, C_2, C_3` on `directedCycle3Graph`. -/
@[nolint defsWithUnderscore]
noncomputable def sim2C : Fin 3 → Matrix (Fin 2) (Fin 3 × Fin 1) ℝ
  | 0 => Matrix.of fun | 0, c => if c.1 = 0 then 1 else 0 | 1, c => if c.1 = 2 then 1 else 0
  | 1 => Matrix.of fun | 0, c => if c.1 = 0 then 1 else 0 | 1, c => if c.1 = 1 then 1 else 0
  | 2 => Matrix.of fun | 0, c => if c.1 = 1 then 1 else 0 | 1, c => if c.1 = 2 then 1 else 0

/-- Explicit row equivalence between `Fin 2` and the closed in-neighborhood measurement index of
agent `i` in `directedCycle3Graph`. -/
@[nolint defsWithUnderscore]
def sim2MeasRowEquiv :
    ∀ i : Fin 3, Fin 2 ≃ ({ j : Fin 3 // j = i ∨ directedCycle3Graph.Adj j i } × Fin 1)
  | 0 =>
    { toFun := fun | 0 => (⟨0, Or.inl rfl⟩, 0) | 1 => (⟨2, Or.inr (by decide)⟩, 0)
      invFun := fun p ↦ if p.1.1 = 0 then 0 else 1
      left_inv := fun r ↦ by fin_cases r <;> rfl
      right_inv := by rintro ⟨⟨j, hj⟩, α⟩; fin_cases α; fin_cases j <;> simp at hj ⊢ }
  | 1 =>
    { toFun := fun | 0 => (⟨0, Or.inr (by decide)⟩, 0) | 1 => (⟨1, Or.inl rfl⟩, 0)
      invFun := fun p ↦ if p.1.1 = 0 then 0 else 1
      left_inv := fun r ↦ by fin_cases r <;> rfl
      right_inv := by rintro ⟨⟨j, hj⟩, α⟩; fin_cases α; fin_cases j <;> simp at hj ⊢ }
  | 2 =>
    { toFun := fun | 0 => (⟨1, Or.inr (by decide)⟩, 0) | 1 => (⟨2, Or.inl rfl⟩, 0)
      invFun := fun p ↦ if p.1.1 = 1 then 0 else 1
      left_inv := fun r ↦ by fin_cases r <;> rfl
      right_inv := by rintro ⟨⟨j, hj⟩, α⟩; fin_cases α; fin_cases j <;> simp at hj ⊢ }

/-- Each `sim2C i` is obtained from `neighborStateMeas directedCycle3Graph i` by reindexing rows
along `sim2MeasRowEquiv i`. -/
theorem sim2C_eq_submatrix_neighborStateMeas (i : Fin 3) :
    sim2C i = (neighborStateMeas directedCycle3Graph i).submatrix (sim2MeasRowEquiv i) id := by
  ext r ⟨j, α⟩; fin_cases α; fin_cases i <;> fin_cases r <;> fin_cases j <;> rfl

/-- Each `sim2C i` has the exact same row space as `neighborStateMeas directedCycle3Graph i`. -/
theorem range_transpose_sim2C_eq_neighborStateMeas (i : Fin 3) :
    LinearMap.range (sim2C i)ᵀ.mulVecLin =
      LinearMap.range (neighborStateMeas directedCycle3Graph i)ᵀ.mulVecLin := by
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, rfl⟩; refine ⟨y ∘ (sim2MeasRowEquiv i).symm, ?_⟩
    ext c; rw [sim2C_eq_submatrix_neighborStateMeas]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Fintype.sum_equiv (sim2MeasRowEquiv i).symm _ _ fun _ ↦ by simp
  · rintro ⟨z, rfl⟩; refine ⟨z ∘ sim2MeasRowEquiv i, ?_⟩
    ext c; rw [sim2C_eq_submatrix_neighborStateMeas]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    exact Fintype.sum_equiv (sim2MeasRowEquiv i) _ _ fun _ ↦ rfl

/-- On `directedCycle3Graph`, the unweighted neighbor-error state cost coincides with the complete
Laplacian cost `completeLaplacianCost sim2Q`. -/
theorem unweightedGraphStateCost_directedCycle3Graph :
    unweightedGraphStateCost directedCycle3Graph sim2Q =
      completeLaplacianCost (V := Fin 3) sim2Q := by
  ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
  rw [unweightedGraphStateCost_def, Matrix.kronecker_apply, completeLaplacianCost_apply]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Pi.add_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.outWeight_def, Matrix.inWeight_def, Fin.sum_univ_three,
    unweightedAdj_apply, directedCycle3Graph_adj, sim2Q_def, Matrix.one_apply, ↓reduceIte,
    Fintype.card_fin]
  fin_cases i <;> fin_cases j <;> norm_num

/-- All-ones consensus state vector on `Fin 3 × Fin 1`. -/
@[nolint defsWithUnderscore]
noncomputable def sim2Ones : Fin 3 × Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional formula for `sim2Ones`. -/
theorem sim2Ones_def : sim2Ones = fun _ ↦ (1 : ℝ) := by rfl

@[simp] lemma sim2Ones_apply (p : Fin 3 × Fin 1) : sim2Ones p = 1 := by rfl

/-- `sim2Ones` is a fixed point of `tildeAState sim2A`. -/
theorem tildeA_state_sim2A_mulVec_sim2Ones :
    tildeAState (V := Fin 3) sim2A *ᵥ sim2Ones = sim2Ones := by
  ext ⟨i, α⟩; fin_cases α; rw [tildeA_state_mulVec_apply]
  simp [sim2A_def, Matrix.mulVec, dotProduct]

/-- `sim2Ones` lies in the kernel of `completeLaplacianCost sim2Q`. -/
theorem completeLaplacianCost_sim2Q_mulVec_sim2Ones :
    completeLaplacianCost (V := Fin 3) sim2Q *ᵥ sim2Ones = 0 := by
  ext ⟨i, α⟩; fin_cases α; fin_cases i <;>
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      completeLaplacianCost_apply, sim2Q_def]
    norm_num

/-- **Non-existence of a positive definite DARE solution for `completeLaplacianCost sim2Q`**: every
positive semidefinite DARE solution `P` satisfies `P *ᵥ sim2Ones = 0` and hence cannot be positive
definite. -/
theorem sim2_no_posDef_dare_completeLaplacian :
    (∀ P : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ,
      P.PosSemidef →
      Matrix.riccatiStep (tildeAState sim2A) (tildeB sim2B)
        (completeLaplacianCost (V := Fin 3) sim2Q) (rDiag sim2R) P = P →
      P *ᵥ sim2Ones = 0 ∧ ¬ P.PosDef) ∧
    ¬ ∃ P : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ,
      P.PosDef ∧
        Matrix.riccatiStep (tildeAState sim2A) (tildeB sim2B)
          (completeLaplacianCost (V := Fin 3) sim2Q) (rDiag sim2R) P = P := by
  have hmain : ∀ P : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ,
      P.PosSemidef →
      Matrix.riccatiStep (tildeAState sim2A) (tildeB sim2B)
        (completeLaplacianCost (V := Fin 3) sim2Q) (rDiag sim2R) P = P →
      P *ᵥ sim2Ones = 0 ∧ ¬ P.PosDef := by
    intro P hP_psd hdare
    let A₂ := tildeAState (V := Fin 3) sim2A
    let B₂ := tildeB sim2B
    let H := Matrix.lqrControlHessian B₂ (rDiag sim2R) P
    let z : Fin 3 × Fin 1 → ℝ := P *ᵥ sim2Ones
    let y : (Σ _ : Fin 3, Fin 2) → ℝ := B₂ᵀ *ᵥ z
    have hPsymm : Pᵀ = P := hP_psd.isHermitian.isSymm.eq
    have hA1 : A₂ *ᵥ sim2Ones = sim2Ones := tildeA_state_sim2A_mulVec_sim2Ones
    have hAtPA : sim2Ones ⬝ᵥ ((A₂ᵀ * P * A₂) *ᵥ sim2Ones) = sim2Ones ⬝ᵥ z := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA1,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hA1]
    have hquad0 : y ⬝ᵥ (H⁻¹ *ᵥ y) = 0 := by
      have happ := congrArg (fun M ↦ sim2Ones ⬝ᵥ (M *ᵥ sim2Ones)) hdare
      rw [Matrix.riccatiStep_def, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
        dotProduct_add, completeLaplacianCost_sim2Q_mulVec_sim2Ones, dotProduct_zero, zero_add,
        hAtPA] at happ
      have hterm : sim2Ones ⬝ᵥ ((A₂ᵀ * P * B₂ * H⁻¹ * (B₂ᵀ * P * A₂)) *ᵥ sim2Ones) =
          y ⬝ᵥ (H⁻¹ *ᵥ y) := by
        have hy_eq : (B₂ᵀ * P * A₂) *ᵥ sim2Ones = y := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA1]
        have htr : (B₂ᵀ * P * A₂)ᵀ = A₂ᵀ * P * B₂ := by
          simp [Matrix.transpose_mul, hPsymm, Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec sim2Ones (A₂ᵀ * P * B₂ * H⁻¹) (B₂ᵀ * P * A₂), hy_eq,
          ← Matrix.mulVec_mulVec y (A₂ᵀ * P * B₂) H⁻¹, ← htr, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, hy_eq]
      change sim2Ones ⬝ᵥ z - sim2Ones ⬝ᵥ ((A₂ᵀ * P * B₂ * H⁻¹ * (B₂ᵀ * P * A₂)) *ᵥ sim2Ones) =
          sim2Ones ⬝ᵥ z at happ
      rw [hterm] at happ; linarith
    have hHinv : H⁻¹.PosDef :=
      Matrix.posDef_inv_lqrControlHessian B₂ (posDef_R_diag posDef_sim2R) hP_psd
    have hy0 : y = 0 := by
      by_contra hy_ne
      linarith [show 0 < y ⬝ᵥ (H⁻¹ *ᵥ y) by
        simpa only [star_trivial] using hHinv.dotProduct_mulVec_pos hy_ne]
    have hz_eq : ∀ i : Fin 3, sim2B i 0 0 * z (i, 0) = 0 := fun i ↦ by
      have hi := congrFun hy0 ⟨i, 0⟩
      simp only [y, B₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply, tildeB_apply,
        tildeB_agent_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hz0 : z = 0 := by
      ext ⟨i, α⟩; fin_cases α
      fin_cases i <;> [simpa using hz_eq 0; simpa using hz_eq 1; simpa using hz_eq 2]
    refine ⟨hz0, fun hP_pd ↦ ?_⟩
    have h1_ne : sim2Ones ≠ 0 := fun h ↦ by simpa using congrFun h (0, 0)
    have hpos : 0 < sim2Ones ⬝ᵥ z := by
      simpa only [star_trivial, z] using hP_pd.dotProduct_mulVec_pos h1_ne
    rw [hz0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hmain, fun ⟨P, hP_pd, hdare⟩ ↦ (hmain P hP_pd.posSemidef hdare).2 hP_pd⟩

/-- The stacked-state system `(tildeAState sim2A, tildeB sim2B)` is controllable in one step. -/
theorem isControllable_sim2 :
    Matrix.IsControllable (tildeAState (V := Fin 3) sim2A) (tildeB sim2B) := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]; intro X
  let u₀ : Fin 3 → Fin 2 → ℝ := fun
    | 0, 0 => (2 / 3 : ℝ) * X (0, 0) | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => X (1, 0)
    | 2, 0 => X (2, 0) | 2, 1 => 0
  refine ⟨1, fun _ ↦ stackInput u₀, ?_⟩
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, Matrix.mulVec_zero, zero_add]
  ext ⟨i, α⟩; fin_cases α
  rw [tildeB_mulVec_stackInput_apply]
  fin_cases i
  · simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Existence and uniqueness of a positive definite stabilizing DARE solution under `(1/2) • 1`**:
replacing the singular Laplacian cost by `(1 / 2 : ℝ) • 1` yields a unique stabilizing DARE
solution, which is also the unique positive definite DARE solution. -/
theorem sim2_existsUnique_posDef_dare_half_one :
    (∃! P : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ,
      Matrix.IsStabilizingDARE (tildeAState sim2A) (tildeB sim2B)
        ((1 / 2 : ℝ) • 1) (rDiag sim2R) P) ∧
    ∃! P : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ,
      P.PosDef ∧
        Matrix.riccatiStep (tildeAState sim2A) (tildeB sim2B)
          ((1 / 2 : ℝ) • 1) (rDiag sim2R) P = P :=
  existsUnique_posDef_dare_of_smul_one (by norm_num : (0 : ℝ) < 1 / 2)
    (posDef_R_diag posDef_sim2R) isControllable_sim2.isStabilizable

end SecondSimulation

end Papers.arxiv_2309_12577
