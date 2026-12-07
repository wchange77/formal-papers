module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Analysis.Analytic.ZeroSet
public import Papers.arxiv_2510_20537.Model

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Ring

/-!
# Unfolded Digraph, Network Matrices, and Generic Rank (`arXiv:2510.20537`)

Formalizes the unfolded digraph $H_v(G)$, the output-indexed and input-indexed network Jacobian
matrices $J_\pi^0(\mathbf{y}^v)$ and $J_{H_v(G)}(\mathbf{u}^v)$, the Neumann-series transfer
matrix $T_{H_v(G)}(\mathbf{u}^v)$,
Proposition 1, and the zero-excitation tail-independence
identities from Section 3 and Section 4.1 of `arXiv:2510.20537` under standard Lean axioms.
-/

public section

open Filter Finset Function MeasureTheory Relation Set Topology

namespace Papers.arxiv_2510_20537

section UnfoldedDigraph

variable {V : Type*}

/-- Directed adjacency in the unfolded digraph $H_v(G)$: there is a directed edge from
`(j, t)` to `(i, m)` if `G.Adj j i`, `m ≤ t`, and `t - m ≤ d.maxDelay i j`, corresponding to copy
`j_t` directly influencing copy `i_m` via `π_{i_m, j_t} = f_{i,j}^{t-m}`. -/
@[expose] def unfoldedDigraph [Fintype V] (G : Digraph V) (d : DelayConfig G) :
    Digraph (UnfoldedVertex G d) where
  Adj u w :=
    G.Adj u.1 w.1 ∧ w.2.1 ≤ u.2.1 ∧ u.2.1 - w.2.1 ≤ d.maxDelay w.1 u.1

/-- Adjacency characterization for `unfoldedDigraph`. -/
theorem unfoldedDigraph_adj [Fintype V] (G : Digraph V) (d : DelayConfig G)
    (u w : UnfoldedVertex G d) :
    (unfoldedDigraph G d).Adj u w ↔
      G.Adj u.1 w.1 ∧ w.2.1 ≤ u.2.1 ∧ u.2.1 - w.2.1 ≤ d.maxDelay w.1 u.1 := Iff.rfl

instance instDecidableRelUnfoldedAdj [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (d : DelayConfig G) : DecidableRel (unfoldedDigraph G d).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- If `G` is acyclic, then `unfoldedDigraph G d` is also acyclic. -/
theorem isAcyclic_unfoldedDigraph [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (d : DelayConfig G) : (unfoldedDigraph G d).IsAcyclic := by
  intro x hx
  have hproj : ∀ {a b : UnfoldedVertex G d},
      TransGen (unfoldedDigraph G d).Adj a b → TransGen G.Adj a.1 b.1 := by
    intro a b hab
    induction hab with
    | single h => exact TransGen.single h.1
    | tail _ h ih => exact TransGen.tail ih h.1
  exact hG x.1 (hproj hx)

/-- Embed an unfolded excitation vector `uVec : UnfoldedVertex G d → ℝ` into `ExcitationSignal V`
supported on `Ne` by placing `uVec (i, t)` at time `-(t : ℤ) - 1`. -/
def excitationOfUnfolded [Fintype V] {G : Digraph V} {d : DelayConfig G}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (uVec : UnfoldedVertex G d → ℝ) : ExcitationSignal V :=
  fun i k ↦ if _ : i ∈ Ne then
    if h : 0 ≤ -(k + 1) ∧ (-(k + 1)).toNat < maxLagBound d + 1 then
      uVec (i, ⟨(-(k + 1)).toNat, h.2⟩) else 0 else 0

/-- Evaluation of `excitationOfUnfolded`. -/
theorem excitationOfUnfolded_apply [Fintype V] {G : Digraph V} {d : DelayConfig G}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (uVec : UnfoldedVertex G d → ℝ) (i : V) (k : ℤ) :
    excitationOfUnfolded Ne uVec i k = if _ : i ∈ Ne then
      if h : 0 ≤ -(k + 1) ∧ (-(k + 1)).toNat < maxLagBound d + 1 then
        uVec (i, ⟨(-(k + 1)).toNat, h.2⟩) else 0 else 0 := by
  unfold excitationOfUnfolded; rfl

@[simp]
theorem excitationOfUnfolded_zero [Fintype V] {G : Digraph V} {d : DelayConfig G}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (i : V) (k : ℤ) :
    excitationOfUnfolded (G := G) (d := d) Ne 0 i k = 0 := by
  simp only [excitationOfUnfolded_apply]; split_ifs <;> rfl

/-- `restrictExcitation Ne` is idempotent on `excitationOfUnfolded Ne uVec`. -/
@[simp]
theorem restrictExcitation_excitationOfUnfolded [Fintype V] {G : Digraph V} {d : DelayConfig G}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (uVec : UnfoldedVertex G d → ℝ) :
    restrictExcitation Ne (excitationOfUnfolded Ne uVec) = excitationOfUnfolded Ne uVec := by
  funext v k; simp only [restrictExcitation_apply, excitationOfUnfolded_apply]; split_ifs <;> rfl

/-- `excitationOfUnfolded` is supported on `Ne`. -/
theorem supportedOn_excitationOfUnfolded [Fintype V] {G : Digraph V} {d : DelayConfig G}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (uVec : UnfoldedVertex G d → ℝ) :
    SupportedOn Ne (excitationOfUnfolded Ne uVec) := by
  rw [supportedOn_def]; intro i hi k; simp only [excitationOfUnfolded_apply, hi, ↓reduceDIte]

/-- Evaluating `excitationOfUnfolded` at time `-(t : ℤ) - 1` for `i ∈ Ne` recovers `uVec (i, t)`. -/
@[simp]
theorem excitationOfUnfolded_apply_neg_sub_one [Fintype V] {G : Digraph V} {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)] (uVec : UnfoldedVertex G d → ℝ)
    {i : V} (hi : i ∈ Ne) (t : Fin (maxLagBound d + 1)) :
    excitationOfUnfolded Ne uVec i (-(t.1 : ℤ) - 1) = uVec (i, t) := by
  have h2 : 0 ≤ -(-(t.1 : ℤ) - 1 + 1) := by omega
  have h3 : (-(-(t.1 : ℤ) - 1 + 1)).toNat = t.1 := by
    rw [show -(-(t.1 : ℤ) - 1 + 1) = (t.1 : ℤ) by omega, Int.toNat_natCast]
  have h4 : (-(-(t.1 : ℤ) - 1 + 1)).toNat < maxLagBound d + 1 := by rw [h3]; exact t.2
  simp only [excitationOfUnfolded_apply, hi, dite_true, h2, h4, and_self]
  exact congrArg uVec (Prod.ext rfl (Fin.ext h3))

/-- Output of unfolded vertex `w = (i, m)` as a function of `uVec` under `(α, β)`. -/
noncomputable def unfoldedOutput [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (w : UnfoldedVertex G d) (uVec : UnfoldedVertex G d → ℝ) : ℝ :=
  nodeOutput hG (fullyAdditiveDynamics α β) (excitationOfUnfolded Ne uVec) w.1 (-(w.2.1 : ℤ))

/-- Definitional unfolding of `unfoldedOutput`. -/
theorem unfoldedOutput_def [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (w : UnfoldedVertex G d) (uVec : UnfoldedVertex G d → ℝ) :
    unfoldedOutput hG Ne α β w uVec =
      nodeOutput hG (fullyAdditiveDynamics α β) (excitationOfUnfolded Ne uVec) w.1
        (-(w.2.1 : ℤ)) := by unfold unfoldedOutput; rfl

end UnfoldedDigraph

/-! ### Nonlinear network matrices $J_\pi^0$, $J_{H_v(G)}$, and $T_{H_v(G)}$ -/

section NetworkMatrices

variable {V : Type*}

/-- Output-indexed nonlinear network matrix
$J_\pi^0(\mathbf{y}^v) = [\pi'_{i_m, j_t}(\mathbf{y}^v)]$
from Equation (7), evaluated at a free unfolded output vector
`yVec : UnfoldedVertex G d → ℝ`. -/
noncomputable def unfoldedOutputJacobianMatrix [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ} (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (yVec : UnfoldedVertex G d → ℝ) :
    Matrix (UnfoldedVertex G d) (UnfoldedVertex G d) ℝ :=
  Matrix.of fun w z ↦
    if h : (unfoldedDigraph G d).Adj z w then
      edgeDelayDeriv α β
        ⟨w.1, ⟨⟨z.1, h.1⟩, ⟨z.2.1 - w.2.1, Nat.lt_succ_of_le h.2.2⟩⟩⟩ (yVec z)
    else 0

/-- Entry formula for `unfoldedOutputJacobianMatrix`. -/
theorem unfoldedOutputJacobianMatrix_apply [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ} (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (yVec : UnfoldedVertex G d → ℝ)
    (w z : UnfoldedVertex G d) :
    unfoldedOutputJacobianMatrix α β yVec w z =
      if h : (unfoldedDigraph G d).Adj z w then
        edgeDelayDeriv α β
          ⟨w.1, ⟨⟨z.1, h.1⟩, ⟨z.2.1 - w.2.1, Nat.lt_succ_of_le h.2.2⟩⟩⟩ (yVec z)
      else 0 := by unfold unfoldedOutputJacobianMatrix; rfl

/-- The nonlinear network matrix $J_{H(G)}(u)$ (Equation (8)):
entry `(w, z)` (row `w = i_m`, column `z = j_t`) is
$(f_{i,j}^{\{t-m\}})'(y_j^{-t}(u))$ if `(j_t, i_m)` is an edge of $H(G)$, and `0` otherwise. -/
noncomputable def unfoldedJacobianMatrix [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (uVec : UnfoldedVertex G d → ℝ) :
    Matrix (UnfoldedVertex G d) (UnfoldedVertex G d) ℝ :=
  Matrix.of fun w z ↦
    if h : (unfoldedDigraph G d).Adj z w then
      edgeDelayDeriv α β
        ⟨w.1, ⟨⟨z.1, h.1⟩, ⟨z.2.1 - w.2.1, Nat.lt_succ_of_le h.2.2⟩⟩⟩
        (unfoldedOutput hG Ne α β z uVec)
    else 0

/-- Entry formula for `unfoldedJacobianMatrix`. -/
theorem unfoldedJacobianMatrix_apply [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (uVec : UnfoldedVertex G d → ℝ) (w z : UnfoldedVertex G d) :
    unfoldedJacobianMatrix hG Ne α β uVec w z =
      if h : (unfoldedDigraph G d).Adj z w then
        edgeDelayDeriv α β
          ⟨w.1, ⟨⟨z.1, h.1⟩, ⟨z.2.1 - w.2.1, Nat.lt_succ_of_le h.2.2⟩⟩⟩
          (unfoldedOutput hG Ne α β z uVec)
      else 0 := by unfold unfoldedJacobianMatrix; rfl

/-- Equation (8) as the evaluation of $J_\pi^0$ from Equation (7) along the unfolded node
outputs $z \mapsto y_z(u)$. -/
theorem unfoldedJacobianMatrix_eq_unfoldedOutputJacobianMatrix [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (uVec : UnfoldedVertex G d → ℝ) :
    unfoldedJacobianMatrix hG Ne α β uVec =
      unfoldedOutputJacobianMatrix α β (fun z ↦ unfoldedOutput hG Ne α β z uVec) := by
  ext w z; rw [unfoldedJacobianMatrix_apply, unfoldedOutputJacobianMatrix_apply]

/-- The transfer matrix $T_{H(G)}(u) = (I - J_{H(G)}(u))^{-1}$ for a DAG (Section 4.1). -/
noncomputable def transferMatrix [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (uVec : UnfoldedVertex G d → ℝ) :
    Matrix (UnfoldedVertex G d) (UnfoldedVertex G d) ℝ :=
  (1 - unfoldedJacobianMatrix hG Ne α β uVec)⁻¹

/-- Definitional unfolding of `transferMatrix`. -/
theorem transferMatrix_def [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (uVec : UnfoldedVertex G d → ℝ) :
    transferMatrix hG Ne α β uVec =
      (1 - unfoldedJacobianMatrix hG Ne α β uVec)⁻¹ := by unfold transferMatrix; rfl

end NetworkMatrices

/-! ### Analyticity, Proposition 1, Neumann Series, and Zero-Tail Identities -/

section GenericRankAndNeumann

variable {V : Type*}

/-- Helper: `unfoldedOutput` is real-analytic in `(α, uVec)` jointly for fixed `β`. -/
theorem analyticOnNhd_unfoldedOutput_joint [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (β : EdgeDelayIdx G d → AnalyticTail K) (i : V) (k : ℤ) :
    AnalyticOnNhd ℝ
      (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        nodeOutput hG (fullyAdditiveDynamics p.1 β) (excitationOfUnfolded Ne p.2) i k)
      Set.univ := by
  induction i using (wf_adj_of_isAcyclic hG).induction generalizing k with
  | h v ih =>
    have hfun : (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        nodeOutput hG (fullyAdditiveDynamics p.1 β) (excitationOfUnfolded Ne p.2) v k) =
        fun p ↦ excitationOfUnfolded Ne p.2 v (k - 1) +
          ∑ idx : NodeInputIdx G d v, edgeDelayFn p.1 β ⟨v, idx⟩
            (nodeOutput hG (fullyAdditiveDynamics p.1 β) (excitationOfUnfolded Ne p.2)
              idx.1.1 (k - idx.2.1)) := by
      funext p; rw [nodeOutput_eq, fullyAdditiveDynamics_apply]
    rw [hfun]
    intro p _
    have hu : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        excitationOfUnfolded Ne q.2 v (k - 1)) p := by
      simp only [excitationOfUnfolded_apply]
      split_ifs with _ h2
      · exact ((ContinuousLinearMap.proj (R := ℝ) (v, ⟨(-(k - 1 + 1)).toNat, h2.2⟩)).comp
          (ContinuousLinearMap.snd ℝ _ _)).analyticAt p
      · exact analyticAt_const
      · exact analyticAt_const
    refine hu.add (Finset.analyticAt_fun_sum Finset.univ fun idx _ ↦ ?_)
    have hrec := ih idx.1.1 idx.1.2 (k - idx.2.1) p (Set.mem_univ p)
    simp only [edgeDelayFn_def]
    refine (Finset.analyticAt_fun_sum Finset.univ fun s _ ↦ ?_).add
      (((β ⟨v, idx⟩).analyticOnNhd_eval _ (Set.mem_univ _)).comp hrec)
    have hα : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        q.1 (⟨v, idx⟩, s)) p :=
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ParamIdx G d K ↦ ℝ) (⟨v, idx⟩, s)).comp
        (ContinuousLinearMap.fst ℝ _ _)).analyticAt p
    exact hα.mul (hrec.pow (s.1 + 1))

/-- Each entry of `unfoldedJacobianMatrix` is jointly real-analytic in `(α, uVec)` for fixed `β`. -/
theorem analyticOnNhd_unfoldedJacobianMatrix_entry [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (β : EdgeDelayIdx G d → AnalyticTail K) (w z : UnfoldedVertex G d) :
    AnalyticOnNhd ℝ
      (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        unfoldedJacobianMatrix hG Ne p.1 β p.2 w z)
      Set.univ := by
  intro p _
  simp only [unfoldedJacobianMatrix_apply]
  split_ifs with h
  · let e : EdgeDelayIdx G d := ⟨w.1, ⟨⟨z.1, h.1⟩, ⟨z.2.1 - w.2.1, Nat.lt_succ_of_le h.2.2⟩⟩⟩
    have hfun : (fun q : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        edgeDelayDeriv q.1 β e (unfoldedOutput hG Ne q.1 β z q.2)) =
        fun q ↦ (∑ s : Fin K, q.1 (e, s) * ((s.1 + 1 : ℕ) : ℝ) *
          (unfoldedOutput hG Ne q.1 β z q.2) ^ s.1) +
          deriv (β e).eval (unfoldedOutput hG Ne q.1 β z q.2) :=
      funext fun q ↦ edgeDelayDeriv_eq q.1 β e _
    rw [hfun]
    have hout : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        unfoldedOutput hG Ne q.1 β z q.2) p := by
      simp only [unfoldedOutput_def]
      exact analyticOnNhd_unfoldedOutput_joint hG Ne β z.1 (-(z.2.1 : ℤ)) p (Set.mem_univ p)
    refine (Finset.analyticAt_fun_sum Finset.univ fun s _ ↦ ?_).add
      (((β e).analyticOnNhd_deriv_eval _ (Set.mem_univ _)).comp hout)
    have hα : AnalyticAt ℝ (fun q : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        q.1 (e, s)) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (e, s)).comp
        (ContinuousLinearMap.fst ℝ _ _)).analyticAt p
    exact (hα.mul analyticAt_const).mul (hout.pow s.1)
  · exact analyticAt_const

/-- Determinant of a matrix of real-analytic functions is real-analytic. -/
theorem analyticOnNhd_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set E}
    {M : E → Matrix ι ι ℝ} (hM : ∀ i j, AnalyticOnNhd ℝ (fun x ↦ M x i j) U) :
    AnalyticOnNhd ℝ (fun x ↦ (M x).det) U := by
  intro x hx
  have hdet : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M y (σ i) i := by
    funext y; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hM (σ i) i x hx)

/-- Helper: if `f : E × F → ℝ` is jointly real-analytic on all of `E × F` (with `E`, `F`
finite-dimensional) and does not vanish identically, then for almost all `x ∈ E`, the slice
`y ↦ f (x, y)` is nonzero for almost all `y ∈ F`. -/
theorem ae_forall_ae_ne_zero_of_analytic_joint
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {f : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ p : (ι₁ → ℝ) × (ι₂ → ℝ), f p ≠ 0) :
    (volume : Measure (ι₁ → ℝ))
      {x | ¬ ((volume : Measure (ι₂ → ℝ)) {y | f (x, y) = 0} = 0)} = 0 := by
  classical
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hne
  have hg : AnalyticOnNhd ℝ (fun x : ι₁ → ℝ ↦ f (x, y₀)) Set.univ := fun x _ ↦
    AnalyticAt.comp (g := f) (f := fun z : ι₁ → ℝ ↦ (z, y₀))
      (hf (x, y₀) (Set.mem_univ _)) (analyticAt_id.prod analyticAt_const)
  have hg_null : (volume : Measure (ι₁ → ℝ))
      {x ∈ (Set.univ : Set (ι₁ → ℝ)) | f (x, y₀) = 0} = 0 :=
    hg.measure_setOf_eq_zero isPreconnected_univ ⟨x₀, Set.mem_univ _, hxy₀⟩
  refine measure_mono_null (fun x hx ↦ ?_) hg_null
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and] at hx ⊢
  by_contra hgx
  apply hx
  have hslice : AnalyticOnNhd ℝ (fun y : ι₂ → ℝ ↦ f (x, y)) Set.univ := fun y _ ↦
    AnalyticAt.comp (g := f) (f := fun z : ι₂ → ℝ ↦ (x, z))
      (hf (x, y) (Set.mem_univ _)) (analyticAt_const.prod analyticAt_id)
  have hnull : (volume : Measure (ι₂ → ℝ)) {y ∈ (Set.univ : Set (ι₂ → ℝ)) | f (x, y) = 0} = 0 :=
    hslice.measure_setOf_eq_zero isPreconnected_univ ⟨y₀, Set.mem_univ _, hgx⟩
  rwa [show {y : ι₂ → ℝ | f (x, y) = 0} =
    {y ∈ (Set.univ : Set (ι₂ → ℝ)) | f (x, y) = 0} by ext y; simp]

/-- **Proposition 1:**
For any square submatrix `J_{H(G)}^{A, B}(u)` of the nonlinear network matrix (with `A ≃ B`),
if its determinant is nonzero for at least one parameter choice `(α₀, u₀)` (for a given tail `β`),
then for Lebesgue-almost all parameter vectors `α`, the determinant `det(J_{H(G)}^{A, B}(u))` is
nonzero for Lebesgue-almost all excitation vectors `u`. -/
theorem generic_rank_submatrix [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : Finset (UnfoldedVertex G d)) (eAB : A ≃ B) (β : EdgeDelayIdx G d → AnalyticTail K)
    (hne : ∃ (α₀ : ParamIdx G d K → ℝ) (u₀ : UnfoldedVertex G d → ℝ),
      ((unfoldedJacobianMatrix hG Ne α₀ β u₀).submatrix Subtype.val (Subtype.val ∘ eAB)).det ≠ 0) :
    (volume : Measure (ParamIdx G d K → ℝ))
      {α | ¬ ((volume : Measure (UnfoldedVertex G d → ℝ))
        {u | ((unfoldedJacobianMatrix hG Ne α β u).submatrix Subtype.val
          (Subtype.val ∘ eAB)).det = 0} = 0)} = 0 := by
  let f : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) → ℝ := fun p ↦
    ((unfoldedJacobianMatrix hG Ne p.1 β p.2).submatrix Subtype.val (Subtype.val ∘ eAB)).det
  have hf : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_det_of_entries fun a b ↦
    analyticOnNhd_unfoldedJacobianMatrix_entry hG Ne β a.1 (eAB b).1
  obtain ⟨α₀, u₀, h₀⟩ := hne
  exact ae_forall_ae_ne_zero_of_analytic_joint hf ⟨(α₀, u₀), h₀⟩

/-- **Proposition 1 (`\label{prop:generic_rank_submatrix}`, `IsGenericProperty` form):**
For any DAG `G`, excited set `Ne`, and family of square submatrix index sets `(A d, B d)` with
`eAB d : A d ≃ B d`, nonsingularity of `J_{H(G)}^{A, B}(u)` for almost all `u` (whenever not
identically singular) holds generically (`IsGenericProperty G`) in the sense of Definitions 4–5. -/
theorem generic_rank_submatrix_isGenericProperty [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (A B : ∀ d : DelayConfig G, Finset (UnfoldedVertex G d))
    (eAB : ∀ d : DelayConfig G, A d ≃ B d) :
    IsGenericProperty G fun d K α β ↦
      (∃ (α₀ : ParamIdx G d K → ℝ) (u₀ : UnfoldedVertex G d → ℝ),
        ((unfoldedJacobianMatrix hG Ne α₀ β u₀).submatrix Subtype.val
          (Subtype.val ∘ eAB d)).det ≠ 0) →
      (volume : Measure (UnfoldedVertex G d → ℝ))
        {u | ((unfoldedJacobianMatrix hG Ne α β u).submatrix Subtype.val
          (Subtype.val ∘ eAB d)).det = 0} = 0 := by
  rw [isGenericProperty_def]
  refine ⟨1, zero_lt_one, fun d ↦ ?_⟩
  rw [isKGeneric_def]
  intro β
  by_cases hne : ∃ (α₀ : ParamIdx G d 1 → ℝ) (u₀ : UnfoldedVertex G d → ℝ),
      ((unfoldedJacobianMatrix hG Ne α₀ β u₀).submatrix Subtype.val
        (Subtype.val ∘ eAB d)).det ≠ 0
  · refine measure_mono_null (fun α hα ↦ ?_)
      (generic_rank_submatrix hG d 1 Ne (A d) (B d) (eAB d) β hne)
    intro hgood; exact hα fun _ ↦ hgood
  · refine measure_mono_null (fun α hα ↦ False.elim (hα fun h ↦ False.elim (hne h))) measure_empty

/-- Helper lemma: on a DAG, `(unfoldedJacobianMatrix ^ N) = 0` for
`N = card (UnfoldedVertex G d)`. -/
theorem unfoldedJacobianMatrix_pow_card_eq_zero [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (uVec : UnfoldedVertex G d → ℝ) :
    (unfoldedJacobianMatrix hG Ne α β uVec) ^ Fintype.card (UnfoldedVertex G d) = 0 := by
  let H := unfoldedDigraph G d
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin (D := H)).mp
    (isAcyclic_unfoldedDigraph hG d)
  let J := unfoldedJacobianMatrix hG Ne α β uVec
  have hpow : ∀ (k : ℕ) (w z : UnfoldedVertex G d),
      (J ^ k) w z ≠ 0 → (σ z).1 + k ≤ (σ w).1 := by
    intro k
    induction k with
    | zero =>
      intro w z hne; simp only [pow_zero, Matrix.one_apply] at hne
      have hwz : w = z := by by_contra h; exact hne (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
      subst hwz; omega
    | succ k ih =>
      intro w z hne; rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hle1 : (σ y).1 + k ≤ (σ w).1 := ih w y (left_ne_zero_of_mul hy)
      have hadj : H.Adj z y := by
        by_contra hnadj; apply right_ne_zero_of_mul hy
        dsimp only [J]; rw [unfoldedJacobianMatrix_apply]
        exact dite_eq_right_iff.mpr fun h' ↦ absurd h' hnadj
      exact Nat.le_trans (Nat.succ_le_of_lt (Nat.add_lt_add_right (hσ hadj) k)) hle1
  ext w z; by_contra hne
  have hle := hpow (Fintype.card (UnfoldedVertex G d)) w z hne
  have hlt := (σ w).2
  omega

/-- On a DAG, the matrix `J = unfoldedJacobianMatrix` is nilpotent. -/
theorem isNilpotent_unfoldedJacobianMatrix [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (uVec : UnfoldedVertex G d → ℝ) :
    IsNilpotent (unfoldedJacobianMatrix hG Ne α β uVec) :=
  ⟨Fintype.card (UnfoldedVertex G d), unfoldedJacobianMatrix_pow_card_eq_zero hG Ne α β uVec⟩

/-- Because `J = unfoldedJacobianMatrix` is nilpotent, `1 - J` has finite Neumann series inverse
`∑ k < N, J ^ k`, so `(1 - J)⁻¹ = ∑ k < N, J ^ k`. -/
theorem transferMatrix_eq_neumannSum [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (uVec : UnfoldedVertex G d → ℝ) :
    transferMatrix hG Ne α β uVec =
      ∑ k ∈ Finset.range (Fintype.card (UnfoldedVertex G d)),
        (unfoldedJacobianMatrix hG Ne α β uVec) ^ k := by
  let J := unfoldedJacobianMatrix hG Ne α β uVec
  let N := Fintype.card (UnfoldedVertex G d)
  have hJN : J ^ N = 0 := unfoldedJacobianMatrix_pow_card_eq_zero hG Ne α β uVec
  let S : Matrix (UnfoldedVertex G d) (UnfoldedVertex G d) ℝ := ∑ k ∈ Finset.range N, J ^ k
  have hmul : (1 - J) * S = 1 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ x ∈ Finset.range N, J * J ^ x = ∑ x ∈ Finset.range N, J ^ (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ (pow_succ' J x).symm
    rw [hshift, show S = ∑ k ∈ Finset.range N, J ^ k from rfl,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ J ^ k) N, hJN, pow_zero, sub_zero]
  have hdet : IsUnit (1 - J).det := by
    have hdet1 : (1 - J).det * S.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  rw [transferMatrix_def]
  change (1 - J)⁻¹ = S
  have hmul' : (1 - J)⁻¹ * (1 - J) * S = (1 - J)⁻¹ * 1 := by rw [Matrix.mul_assoc, hmul]
  rw [Matrix.nonsing_inv_mul _ hdet, one_mul, mul_one] at hmul'
  exact hmul'.symm

private theorem analyticOnNhd_unfoldedJacobianMatrix_pow_entry [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (β : EdgeDelayIdx G d → AnalyticTail K)
    (k : ℕ) (a b : UnfoldedVertex G d) :
    AnalyticOnNhd ℝ
      (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        ((unfoldedJacobianMatrix hG Ne p.1 β p.2) ^ k) a b) Set.univ := by
  induction k generalizing a b with
  | zero => simp only [pow_zero]; exact analyticOnNhd_const
  | succ k ih =>
    intro x hx
    have hfun : (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        ((unfoldedJacobianMatrix hG Ne p.1 β p.2) ^ (k + 1)) a b) =
        fun p ↦ ∑ c : UnfoldedVertex G d, ((unfoldedJacobianMatrix hG Ne p.1 β p.2) ^ k) a c *
          unfoldedJacobianMatrix hG Ne p.1 β p.2 c b := by
      funext p; rw [pow_succ, Matrix.mul_apply]
    rw [hfun]
    refine Finset.analyticAt_fun_sum Finset.univ fun c _ ↦ ?_
    exact (ih a c x hx).mul (analyticOnNhd_unfoldedJacobianMatrix_entry hG Ne β c b x hx)

/-- Each entry of `transferMatrix` is jointly real-analytic in `(α, uVec)` for fixed `β`. -/
theorem analyticOnNhd_transferMatrix_entry [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (β : EdgeDelayIdx G d → AnalyticTail K)
    (w z : UnfoldedVertex G d) :
    AnalyticOnNhd ℝ
      (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
        transferMatrix hG Ne p.1 β p.2 w z)
      Set.univ := by
  have heq : (fun p : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) ↦
      transferMatrix hG Ne p.1 β p.2 w z) =
      fun p ↦ ∑ k ∈ Finset.range (Fintype.card (UnfoldedVertex G d)),
        ((unfoldedJacobianMatrix hG Ne p.1 β p.2) ^ k) w z := by
    funext p; rw [transferMatrix_eq_neumannSum, Matrix.sum_apply]
  rw [heq]
  intro x hx
  refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
  exact analyticOnNhd_unfoldedJacobianMatrix_pow_entry hG Ne β k w z x hx

/-- Generic rank of any square submatrix of the transfer matrix `T_{H(G)}(u)`:
if `det(T_{H(G)}^{A,B}(u))` is nonzero for some `(α₀, u₀)`, then for almost all `α`, it is
nonzero for almost all `u`. -/
theorem generic_rank_transfer_submatrix [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) (K : ℕ)
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (A B : Finset (UnfoldedVertex G d)) (eAB : A ≃ B)
    (β : EdgeDelayIdx G d → AnalyticTail K)
    (hne : ∃ (α₀ : ParamIdx G d K → ℝ) (u₀ : UnfoldedVertex G d → ℝ),
      ((transferMatrix hG Ne α₀ β u₀).submatrix Subtype.val (Subtype.val ∘ eAB)).det ≠ 0) :
    (volume : Measure (ParamIdx G d K → ℝ))
      {α | ¬ ((volume : Measure (UnfoldedVertex G d → ℝ))
        {u | ((transferMatrix hG Ne α β u).submatrix Subtype.val
          (Subtype.val ∘ eAB)).det = 0} = 0)} = 0 := by
  let f : (ParamIdx G d K → ℝ) × (UnfoldedVertex G d → ℝ) → ℝ := fun p ↦
    ((transferMatrix hG Ne p.1 β p.2).submatrix Subtype.val (Subtype.val ∘ eAB)).det
  have hf : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_det_of_entries fun a b ↦
    analyticOnNhd_transferMatrix_entry hG Ne β a.1 (eAB b).1
  obtain ⟨α₀, u₀, h₀⟩ := hne
  exact ae_forall_ae_ne_zero_of_analytic_joint hf ⟨(α₀, u₀), h₀⟩

/-- For every `K ≥ 1` and every `t : AnalyticTail K`, `deriv t.eval 0 = 0`. -/
theorem AnalyticTail.deriv_eval_zero {K : ℕ} (hK : 0 < K) (t : AnalyticTail K) :
    deriv t.eval 0 = 0 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (K + 1)) (((K + 1 : ℕ) : ℝ) * (0 : ℝ) ^ K) 0 := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (K + 1) (0 : ℝ)
  have h2 := (t.analytic 0 (Set.mem_univ 0)).differentiableAt.hasDerivAt
  have hprod : HasDerivAt (fun x : ℝ ↦ x ^ (K + 1) * t.factor x)
      ((((K + 1 : ℕ) : ℝ) * (0 : ℝ) ^ K) * t.factor 0 +
        (0 : ℝ) ^ (K + 1) * deriv t.factor 0) 0 := h1.mul h2
  rw [funext t.eval_def, hprod.deriv, zero_pow (Nat.ne_of_gt hK), zero_pow (Nat.succ_ne_zero K)]
  ring

/-- For `uVec = 0`, every node output under `fullyAdditiveDynamics α β` vanishes identically. -/
theorem nodeOutput_fullyAdditive_zero [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K) (v : V) (k : ℤ) :
    nodeOutput hG (fullyAdditiveDynamics α β)
      (excitationOfUnfolded (G := G) (d := d) Ne 0) v k = 0 := by
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing k with
  | h v ih =>
    rw [nodeOutput_eq, excitationOfUnfolded_zero, zero_add, fullyAdditiveDynamics_apply]
    exact Finset.sum_eq_zero fun idx _ ↦ by
      rw [ih idx.1.1 idx.1.2 (k - idx.2.1), edgeDelayFn_zero]

/-- At `uVec = 0`, for any `K ≥ 1`, `unfoldedJacobianMatrix` is independent of `β`. -/
theorem unfoldedJacobianMatrix_zero_eq_zero_tail [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (hK : 0 < K)
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) :
    unfoldedJacobianMatrix hG Ne α β 0 =
      unfoldedJacobianMatrix hG Ne α (fun _ ↦ AnalyticTail.zero K) 0 := by
  ext w z; rw [unfoldedJacobianMatrix_apply, unfoldedJacobianMatrix_apply]
  split_ifs with h
  · rw [unfoldedOutput_def, unfoldedOutput_def,
      nodeOutput_fullyAdditive_zero hG d Ne α β z.1 (-(z.2.1 : ℤ)),
      nodeOutput_fullyAdditive_zero hG d Ne α (fun _ ↦ AnalyticTail.zero K) z.1 (-(z.2.1 : ℤ)),
      edgeDelayDeriv_eq, edgeDelayDeriv_eq,
      (β _).deriv_eval_zero hK, (AnalyticTail.zero K).deriv_eval_zero hK]
  · rfl

/-- At `uVec = 0`, for any `K ≥ 1`, `transferMatrix` is independent of `β`. -/
theorem transferMatrix_zero_eq_zero_tail [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (hK : 0 < K)
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) :
    transferMatrix hG Ne α β 0 =
      transferMatrix hG Ne α (fun _ ↦ AnalyticTail.zero K) 0 := by
  rw [transferMatrix_def, transferMatrix_def,
    unfoldedJacobianMatrix_zero_eq_zero_tail hG d hK Ne α β]

end GenericRankAndNeumann

end Papers.arxiv_2510_20537
