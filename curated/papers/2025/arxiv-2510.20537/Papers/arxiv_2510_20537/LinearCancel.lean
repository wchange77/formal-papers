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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import Papers.arxiv_2510_20537.Foundations
public import Papers.arxiv_2510_20537.TransferRank

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith

/-!
# Inductive Linearization Cancellation and Unfolded In-Neighbor Map (`arXiv:2510.20537`)

Auxiliary constructions and inductive Fréchet-derivative cancellation lemmas for Theorem 1 in
Section 4.1 of `arXiv:2510.20537`:

- `delay_lt_maxLagBound_succ`, `unfoldedInNeighborMap`, `unfoldedInNeighborMap_apply`,
  `unfoldedInNeighborMap_linearPathWitness`: finite-dimensional unfolded in-neighbor output map
  and its coordinate-projection identity under the linear path witness.
- `linearCancelSpec`, `zeroExcitationOutput`, `linearCancelAlpha`,
  `fderiv_nodeOutput_linearCancel_zero_eq`: inductive topological-order construction of degree-1
  edge-delay coefficients `α₀` cancelling arbitrary analytic tails `β` and non-additive
  interactions `g` at the zero-excitation equilibrium `y₀`.
-/

public section

open Filter Finset Function MeasureTheory Relation Set TauCeti Topology

namespace Papers.arxiv_2510_20537

section LinearCancel

variable {V : Type*}

/-- For any finite DAG `G`, delay config `d`, and node `i`, every input delay `ℓ ≤ d.maxDelay i j`
fits inside `Fin (maxLagBound d + 1)`. -/
theorem delay_lt_maxLagBound_succ [Fintype V] {G : Digraph V} {d : DelayConfig G} {i : V}
    (idx : NodeInputIdx G d i) :
    idx.2.1 < maxLagBound d + 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have h1 : idx.2.1 ≤ d.maxDelay i idx.1.1 := Nat.lt_succ_iff.mp idx.2.2
  have h2 : d.maxDelay i idx.1.1 ≤ maxDelayBound d :=
    Finset.le_sup (f := fun p : V × V ↦ d.maxDelay p.1 p.2) (Finset.mem_univ (i, idx.1.1))
  have h3 : maxDelayBound d ≤ maxLagBound d := by
    rw [maxLagBound_def]
    exact Nat.le_mul_of_pos_left _ hpos
  omega

/-- Finite-dimensional in-neighbor output map
`Ξ_i : (UnfoldedVertex G d → ℝ) → NodeInputSpace G d i` at time `k = 0`. -/
@[expose]
noncomputable def unfoldedInNeighborMap [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)] (i : V)
    (uVec : UnfoldedVertex G d → ℝ) : NodeInputSpace G d i :=
  inNeighborOutputMap hG Φ Ne i (excitationOfUnfolded Ne uVec) 0

/-- Evaluation formula for `unfoldedInNeighborMap`. -/
@[simp]
theorem unfoldedInNeighborMap_apply [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)] (i : V)
    (uVec : UnfoldedVertex G d → ℝ) (idx : NodeInputIdx G d i) :
    unfoldedInNeighborMap hG Φ Ne i uVec idx =
      nodeOutput hG Φ (restrictExcitation Ne (excitationOfUnfolded Ne uVec)) idx.1.1
        (0 - (idx.2.1 : ℤ)) := rfl

/-- Under `(linearPathWitness d K P, 0)` (for `0 < K`) on trimmed vertex-disjoint paths `P`,
`unfoldedInNeighborMap` at node `i` is the exact coordinate projection
`uVec ↦ (fun idx ↦ uVec (a idx.1, ⟨idx.2.1, _⟩))`. -/
theorem unfoldedInNeighborMap_linearPathWitness [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (hK : 0 < K)
    {Ne : Finset V} {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (ha : ∀ b, a b ∈ Ne) (hP : ∀ b, (P b).IsPath)
    (hdisj : Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices)
    (hint : ∀ b, ∀ v ∈ (P b).vertices, v ≠ a b → v ∉ Ne)
    (uVec : UnfoldedVertex G d → ℝ) (idx : NodeInputIdx G d i) :
    unfoldedInNeighborMap hG
        (fullyAdditiveDynamics (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K))
        (Ne : Set V) i uVec idx =
      uVec (a ⟨idx.1.1, mem_inNeighborFinset.mpr idx.1.2⟩,
        ⟨idx.2.1, delay_lt_maxLagBound_succ idx⟩) := by
  rw [unfoldedInNeighborMap_apply, restrictExcitation_excitationOfUnfolded]
  have h1 := nodeOutput_linearPathWitness_endpoint hG d hK P ha hP hdisj hint
    (excitationOfUnfolded (Ne : Set V) uVec)
    ⟨idx.1.1, mem_inNeighborFinset.mpr idx.1.2⟩ (0 - (idx.2.1 : ℤ))
  rw [restrictExcitation_excitationOfUnfolded] at h1
  rw [h1]
  have htime : (0 : ℤ) - (idx.2.1 : ℤ) - 1 = -(idx.2.1 : ℤ) - 1 := by ring
  rw [htime]
  exact excitationOfUnfolded_apply_neg_sub_one uVec (ha _) ⟨idx.2.1, delay_lt_maxLagBound_succ idx⟩

/-- Inductive cancellation along `G.Adj`: given any target univariate coefficients
`c : EdgeDelayIdx G d → ℝ`, analytic tails `β`, and higher-order dynamics `g`, define in
topological order:
- equilibrium zero-excitation outputs `y₀ v` (independent of `k`), and
- degree-1 edge coefficients `α_lin ⟨v, idx⟩ := c ⟨v, idx⟩ - deriv (β ⟨v, idx⟩).eval (y₀ idx.1.1)
  - ∂(g v)/∂x_idx (fun idx' ↦ y₀ idx'.1.1)`,
so that `edgeDelayFn α β ⟨v, idx⟩ (y₀ idx.1.1)` cancels inductively at `uVec = 0`, matching `c`
at first order without assuming `g v 0 = 0` or `fderiv ℝ (g v) 0 = 0`. -/
@[expose]
noncomputable def linearCancelSpec [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) :
    ∀ v : V, Σ' (_y : ℝ), (NodeInputIdx G d v → ℝ) :=
  WellFounded.fix (wf_adj_of_isAcyclic hG) fun v rec ↦
    let _ : Fintype (NodeInputIdx G d v) := Fintype.ofFinite _
    let x₀ : NodeInputSpace G d v := fun idx ↦ (rec idx.1.1 idx.1.2).1
    let a : NodeInputIdx G d v → ℝ := fun idx ↦
      c ⟨v, idx⟩ - deriv (β ⟨v, idx⟩).eval (x₀ idx) - fderiv ℝ (g v) x₀ (Pi.single idx 1)
    let y₀ : ℝ :=
      (∑ idx : NodeInputIdx G d v, (a idx * x₀ idx + (β ⟨v, idx⟩).eval (x₀ idx))) + g v x₀
    ⟨y₀, a⟩

/-- Equilibrium output at node `v` under zero external excitation `uVec = 0` for the inductive
linearization-cancellation parameters `linearCancelSpec hG c β g`. -/
@[expose]
noncomputable def zeroExcitationOutput [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) (v : V) : ℝ :=
  (linearCancelSpec hG c β g v).1

/-- Degree-1 edge-delay coefficient vector `α₀` built inductively in topological order so that at
zero excitation `uVec = 0`, the nonlinear network matrix matches the pure linear coefficients `c`
for arbitrary analytic tails `β` and non-additive dynamics `g`. -/
@[expose]
noncomputable def linearCancelAlpha [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) : ParamIdx G d K → ℝ :=
  fun ⟨⟨v, idx⟩, s⟩ ↦ if s.1 = 0 then (linearCancelSpec hG c β g v).2 idx else 0

private lemma linearCancelAlpha_zero [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (hK : 0 < K)
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) (v : V) (idx : NodeInputIdx G d v) :
    linearCancelAlpha hG c β g (⟨v, idx⟩, ⟨0, hK⟩) =
      (linearCancelSpec hG c β g v).2 idx := by
  simp [linearCancelAlpha]

private theorem linearCancelSpec_eq [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ}
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) (v : V) :
    let _ : Fintype (NodeInputIdx G d v) := Fintype.ofFinite _
    let x₀ : NodeInputSpace G d v := fun idx ↦ zeroExcitationOutput hG c β g idx.1.1
    let a : NodeInputIdx G d v → ℝ := fun idx ↦
      c ⟨v, idx⟩ - deriv (β ⟨v, idx⟩).eval (x₀ idx) - fderiv ℝ (g v) x₀ (Pi.single idx 1)
    (linearCancelSpec hG c β g v).2 = a ∧
      zeroExcitationOutput hG c β g v =
        (∑ idx : NodeInputIdx G d v, (a idx * x₀ idx + (β ⟨v, idx⟩).eval (x₀ idx))) + g v x₀ := by
  let _ : Fintype (NodeInputIdx G d v) := Fintype.ofFinite _
  let x₀ : NodeInputSpace G d v := fun idx ↦ (linearCancelSpec hG c β g idx.1.1).1
  let a : NodeInputIdx G d v → ℝ := fun idx ↦
    c ⟨v, idx⟩ - deriv (β ⟨v, idx⟩).eval (x₀ idx) - fderiv ℝ (g v) x₀ (Pi.single idx 1)
  let rhs : Σ' (_y : ℝ), (NodeInputIdx G d v → ℝ) :=
    ⟨(∑ idx : NodeInputIdx G d v, (a idx * x₀ idx + (β ⟨v, idx⟩).eval (x₀ idx))) + g v x₀, a⟩
  have hfix : linearCancelSpec hG c β g v = rhs := by
    rw [linearCancelSpec, WellFounded.fix_eq]
    rfl
  constructor
  · rw [hfix]; rfl
  · change (linearCancelSpec hG c β g v).1 = _; rw [hfix]; rfl

private theorem edgeDelayFn_linearCancel [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (hK : 0 < K)
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) (v : V) (idx : NodeInputIdx G d v) (y : ℝ) :
    edgeDelayFn (linearCancelAlpha hG c β g) β ⟨v, idx⟩ y =
      (linearCancelAlpha hG c β g (⟨v, idx⟩, ⟨0, hK⟩)) * y + (β ⟨v, idx⟩).eval y := by
  rw [edgeDelayFn_def]
  congr 1
  rw [Finset.sum_eq_single ⟨0, hK⟩]
  · simp
  · intro s _ hs
    have hs0 : s.1 ≠ 0 := fun h ↦ hs (Fin.ext h)
    simp [linearCancelAlpha, hs0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem nodeOutput_linearCancel_zero [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G} {K : ℕ} (hK : 0 < K)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) (v : V) (k : ℤ) :
    nodeOutput hG (nonAdditiveDynamics (linearCancelAlpha hG c β g) β g)
      (excitationOfUnfolded Ne (0 : UnfoldedVertex G d → ℝ)) v k =
      zeroExcitationOutput hG c β g v := by
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing k with
  | h v ih =>
    rw [nodeOutput_eq, excitationOfUnfolded_zero, zero_add]
    have harg : (fun idx : NodeInputIdx G d v ↦
        nodeOutput hG (nonAdditiveDynamics (linearCancelAlpha hG c β g) β g)
          (excitationOfUnfolded Ne (0 : UnfoldedVertex G d → ℝ)) idx.1.1 (k - idx.2.1)) =
        fun idx ↦ zeroExcitationOutput hG c β g idx.1.1 := by
      funext idx
      exact ih idx.1.1 idx.1.2 (k - idx.2.1)
    change nonAdditiveDynamics (linearCancelAlpha hG c β g) β g v _ = _
    rw [harg, nonAdditiveDynamics_apply, fullyAdditiveDynamics_apply]
    obtain ⟨ha_eq, hy_eq⟩ := linearCancelSpec_eq hG c β g v
    rw [hy_eq]
    congr 1
    refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun idx _ ↦ ?_
    rw [edgeDelayFn_linearCancel hG hK c β g v idx,
      linearCancelAlpha_zero hG hK c β g v idx, ha_eq]

private theorem differentiableAt_nodeOutput_unfolded [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {d : DelayConfig G}
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (Ψ : NodeDynamics G d) (hΨ : IsAnalyticNodeDynamics Ψ) (w : V) (t : ℤ) :
    DifferentiableAt ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
      nodeOutput hG Ψ (excitationOfUnfolded Ne uVec) w t) 0 := by
  induction w using (wf_adj_of_isAcyclic hG).induction generalizing t with
  | h w ihw =>
    have hfun : (fun uVec : UnfoldedVertex G d → ℝ ↦
        nodeOutput hG Ψ (excitationOfUnfolded Ne uVec) w t) =
        fun uVec ↦ excitationOfUnfolded Ne uVec w (t - 1) +
          Ψ w (fun idx ↦ nodeOutput hG Ψ (excitationOfUnfolded Ne uVec)
            idx.1.1 (t - idx.2.1)) := by
      funext uVec; rw [nodeOutput_eq]
    rw [hfun]
    have hu : DifferentiableAt ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
        excitationOfUnfolded Ne uVec w (t - 1)) 0 := by
      simp only [excitationOfUnfolded_apply]
      split_ifs with h1 h2
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : UnfoldedVertex G d ↦ ℝ)
          (w, (⟨(-(t - 1 + 1)).toNat, h2.2⟩ : Fin (maxLagBound d + 1)))).differentiableAt
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have harg : DifferentiableAt ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
        fun idx : NodeInputIdx G d w ↦
          nodeOutput hG Ψ (excitationOfUnfolded Ne uVec) idx.1.1 (t - idx.2.1)) 0 :=
      differentiableAt_pi.mpr fun idx ↦ ihw idx.1.1 idx.1.2 (t - idx.2.1)
    exact hu.add ((hΨ w _ (Set.mem_univ _)).differentiableAt.comp 0 harg)

/-- **Inductive linearization cancellation (`uVec = 0`):**
For any `K ≥ 1`, any linear target coefficients `c : EdgeDelayIdx G d → ℝ`, any tail `β`, and
**any** real-analytic `g` (even with nonzero constant terms and nonzero partial derivatives at `0`),
setting `α₀ = linearCancelAlpha hG c β g` cancels `(β, g)`'s linearizations at the zero-input
equilibrium `y₀` inductively so that the Fréchet derivative of the non-additive node output at
`uVec = 0` equals that of the purely linear network with coefficients `c` (zero tail, zero `g`). -/
theorem fderiv_nodeOutput_linearCancel_zero_eq [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G) {K : ℕ} (hK : 0 < K)
    (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (c : EdgeDelayIdx G d → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    {g : NodeDynamics G d} (hg_an : IsAnalyticNodeDynamics g)
    (v : V) (k : ℤ) :
    let α₀ := linearCancelAlpha hG c β g
    let αlin : ParamIdx G d K → ℝ := fun ⟨e, s⟩ ↦ if s.1 = 0 then c e else 0
    fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
      nodeOutput hG (nonAdditiveDynamics α₀ β g) (excitationOfUnfolded Ne uVec) v k) 0 =
    fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
      nodeOutput hG (fullyAdditiveDynamics αlin (fun _ ↦ AnalyticTail.zero K))
        (excitationOfUnfolded Ne uVec) v k) 0 := by
  intro α₀ αlin
  let β₀ : EdgeDelayIdx G d → AnalyticTail K := fun _ ↦ AnalyticTail.zero K
  let Φ₁ := nonAdditiveDynamics α₀ β g
  let Φ₂ := fullyAdditiveDynamics αlin β₀
  have hdiff₁ := differentiableAt_nodeOutput_unfolded hG Ne Φ₁
    (isAnalyticNodeDynamics_nonAdditive α₀ β hg_an)
  have hdiff₂ := differentiableAt_nodeOutput_unfolded hG Ne Φ₂
    (isAnalyticNodeDynamics_fullyAdditive αlin β₀)
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing k with
  | h v ih =>
    let x₀ : NodeInputSpace G d v := fun idx ↦ zeroExcitationOutput hG c β g idx.1.1
    let X₁ : (UnfoldedVertex G d → ℝ) → NodeInputSpace G d v := fun uVec idx ↦
      nodeOutput hG Φ₁ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1)
    let fU : (UnfoldedVertex G d → ℝ) → ℝ := fun uVec ↦ excitationOfUnfolded Ne uVec v (k - 1)
    let fS₁ : (UnfoldedVertex G d → ℝ) → ℝ := fun uVec ↦
      ∑ idx : NodeInputIdx G d v, edgeDelayFn α₀ β ⟨v, idx⟩ (X₁ uVec idx)
    let fS₂ : (UnfoldedVertex G d → ℝ) → ℝ := fun uVec ↦
      ∑ idx : NodeInputIdx G d v, edgeDelayFn αlin β₀ ⟨v, idx⟩
        (nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1))
    let fG : (UnfoldedVertex G d → ℝ) → ℝ := fun uVec ↦ g v (X₁ uVec)
    have hfun₁ : (fun uVec : UnfoldedVertex G d → ℝ ↦
        nodeOutput hG Φ₁ (excitationOfUnfolded Ne uVec) v k) =
        fun uVec ↦ fU uVec + (fS₁ uVec + fG uVec) := by
      funext uVec
      rw [nodeOutput_eq]
      change excitationOfUnfolded Ne uVec v (k - 1) +
          nonAdditiveDynamics α₀ β g v (X₁ uVec) = _
      rw [nonAdditiveDynamics_apply, fullyAdditiveDynamics_apply]
    have hfun₂ : (fun uVec : UnfoldedVertex G d → ℝ ↦
        nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) v k) =
        fun uVec ↦ fU uVec + fS₂ uVec := by
      funext uVec; rw [nodeOutput_eq]; rfl
    have hu_diff : DifferentiableAt ℝ fU 0 := by
      dsimp only [fU]
      simp only [excitationOfUnfolded_apply]
      split_ifs with h1 h2
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : UnfoldedVertex G d ↦ ℝ)
          (v, (⟨(-(k - 1 + 1)).toNat, h2.2⟩ : Fin (maxLagBound d + 1)))).differentiableAt
      · exact differentiableAt_const _
      · exact differentiableAt_const _
    have hX₁_diff : DifferentiableAt ℝ X₁ 0 :=
      differentiableAt_pi.mpr fun idx ↦ hdiff₁ idx.1.1 (k - idx.2.1)
    have hX₁_0 : X₁ 0 = x₀ := by
      funext idx; exact nodeOutput_linearCancel_zero hG hK Ne c β g idx.1.1 (k - idx.2.1)
    have hterm_diff₁ : ∀ idx : NodeInputIdx G d v,
        DifferentiableAt ℝ (fun uVec ↦ edgeDelayFn α₀ β ⟨v, idx⟩ (X₁ uVec idx)) 0 := fun idx ↦
      (analyticOnNhd_edgeDelayFn α₀ β ⟨v, idx⟩ _ (Set.mem_univ _)).differentiableAt.comp 0
        (hdiff₁ idx.1.1 (k - idx.2.1))
    have hterm_diff₂ : ∀ idx : NodeInputIdx G d v,
        DifferentiableAt ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
          edgeDelayFn αlin β₀ ⟨v, idx⟩
            (nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1))) 0 := fun idx ↦
      (analyticOnNhd_edgeDelayFn αlin β₀ ⟨v, idx⟩ _ (Set.mem_univ _)).differentiableAt.comp 0
        (hdiff₂ idx.1.1 (k - idx.2.1))
    have hS₁_diff : DifferentiableAt ℝ fS₁ 0 :=
      DifferentiableAt.fun_sum fun idx _ ↦ hterm_diff₁ idx
    have hS₂_diff : DifferentiableAt ℝ fS₂ 0 :=
      DifferentiableAt.fun_sum fun idx _ ↦ hterm_diff₂ idx
    have hg_diff : DifferentiableAt ℝ fG 0 :=
      (hg_an v _ (Set.mem_univ _)).differentiableAt.comp 0 hX₁_diff
    rw [hfun₁, hfun₂, fderiv_fun_add hu_diff (hS₁_diff.fun_add hg_diff),
      fderiv_fun_add hu_diff hS₂_diff, fderiv_fun_add hS₁_diff hg_diff]
    congr 1
    have hfG : fderiv ℝ fG 0 =
        ∑ idx : NodeInputIdx G d v,
          fderiv ℝ (g v) x₀ (Pi.single idx 1) •
            fderiv ℝ (fun uVec ↦ nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec)
              idx.1.1 (k - idx.2.1)) 0 := by
      have hcomp : fderiv ℝ fG 0 = (fderiv ℝ (g v) x₀).comp (fderiv ℝ X₁ 0) := by
        change fderiv ℝ (g v ∘ X₁) 0 = _
        rw [fderiv_comp 0 (hg_an v _ (Set.mem_univ _)).differentiableAt hX₁_diff, hX₁_0]
      ext z
      rw [hcomp, ContinuousLinearMap.comp_apply, sum_apply]
      have hvec : fderiv ℝ X₁ 0 z = ∑ idx : NodeInputIdx G d v,
          (fderiv ℝ (fun uVec ↦ X₁ uVec idx) 0 z) • Pi.single idx (1 : ℝ) := by
        ext j
        have hj : fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) ∘ X₁) 0 =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp (fderiv ℝ X₁ 0) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).hasFDerivAt.comp
            0 hX₁_diff.hasFDerivAt).fderiv
        have hcomp_j : fderiv ℝ (fun uVec ↦ X₁ uVec j) 0 z = fderiv ℝ X₁ 0 z j :=
          congrArg (fun f : (UnfoldedVertex G d → ℝ) →L[ℝ] ℝ ↦ f z) hj
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun idx _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
          (fun hn ↦ False.elim (hn (Finset.mem_univ _))), Pi.single_eq_same, mul_one, hcomp_j]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      have hih_idx : fderiv ℝ (fun uVec ↦ X₁ uVec idx) 0 z =
          fderiv ℝ (fun uVec ↦ nodeOutput hG Φ₂
            (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1)) 0 z :=
        congrArg (fun f : (UnfoldedVertex G d → ℝ) →L[ℝ] ℝ ↦ f z)
          (ih idx.1.1 idx.1.2 (k - idx.2.1))
      simp only [smul_apply, smul_eq_mul]
      rw [hih_idx]
    rw [fderiv_fun_sum fun idx _ ↦ hterm_diff₁ idx,
      fderiv_fun_sum fun idx _ ↦ hterm_diff₂ idx, hfG, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hcomp₁ : fderiv ℝ (fun uVec ↦ edgeDelayFn α₀ β ⟨v, idx⟩ (X₁ uVec idx)) 0 =
        deriv (edgeDelayFn α₀ β ⟨v, idx⟩) (x₀ idx) •
          fderiv ℝ (fun uVec ↦ X₁ uVec idx) 0 := by
      have hc := fderiv_comp (𝕜 := ℝ) (x := (0 : UnfoldedVertex G d → ℝ))
        (g := edgeDelayFn α₀ β ⟨v, idx⟩) (f := fun uVec ↦ X₁ uVec idx)
        (analyticOnNhd_edgeDelayFn α₀ β ⟨v, idx⟩ _ (Set.mem_univ _)).differentiableAt
        (hdiff₁ idx.1.1 (k - idx.2.1))
      change fderiv ℝ (edgeDelayFn α₀ β ⟨v, idx⟩ ∘ fun uVec ↦ X₁ uVec idx) 0 = _
      rw [hc, show X₁ 0 idx = x₀ idx from congrFun hX₁_0 idx]
      ext w
      simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    have hcomp₂ : fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦ edgeDelayFn αlin β₀ ⟨v, idx⟩
          (nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1))) 0 =
        c ⟨v, idx⟩ • fderiv ℝ (fun uVec : UnfoldedVertex G d → ℝ ↦
          nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1)) 0 := by
      have hc := fderiv_comp (𝕜 := ℝ) (x := (0 : UnfoldedVertex G d → ℝ))
        (g := edgeDelayFn αlin β₀ ⟨v, idx⟩)
        (f := fun uVec ↦ nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1))
        (analyticOnNhd_edgeDelayFn αlin β₀ ⟨v, idx⟩ _ (Set.mem_univ _)).differentiableAt
        (hdiff₂ idx.1.1 (k - idx.2.1))
      have hlin_α : ∀ e (s : Fin K), s.1 ≠ 0 → αlin (e, s) = 0 := fun e s hs ↦ by
        simp [αlin, hs]
      have hder := edgeDelayDeriv_linear hK αlin hlin_α ⟨v, idx⟩
        (nodeOutput hG Φ₂ (excitationOfUnfolded Ne (0 : UnfoldedVertex G d → ℝ))
          idx.1.1 (k - idx.2.1))
      change deriv (edgeDelayFn αlin β₀ ⟨v, idx⟩) _ = c ⟨v, idx⟩ at hder
      change fderiv ℝ (edgeDelayFn αlin β₀ ⟨v, idx⟩ ∘ fun uVec ↦
        nodeOutput hG Φ₂ (excitationOfUnfolded Ne uVec) idx.1.1 (k - idx.2.1)) 0 = _
      rw [hc]
      ext w
      simp [fderiv_eq_smul_deriv, hder, smul_eq_mul, mul_comm]
    have hder₁ : deriv (edgeDelayFn α₀ β ⟨v, idx⟩) (x₀ idx) +
        fderiv ℝ (g v) x₀ (Pi.single idx 1) = c ⟨v, idx⟩ := by
      have hfn : edgeDelayFn α₀ β ⟨v, idx⟩ =
          fun y ↦ α₀ (⟨v, idx⟩, ⟨0, hK⟩) * y + (β ⟨v, idx⟩).eval y :=
        funext (edgeDelayFn_linearCancel hG hK c β g v idx)
      have hd1 : HasDerivAt (fun y ↦ α₀ (⟨v, idx⟩, ⟨0, hK⟩) * y)
          (α₀ (⟨v, idx⟩, ⟨0, hK⟩)) (x₀ idx) := by
        simpa using (hasDerivAt_id (x₀ idx)).const_mul (α₀ (⟨v, idx⟩, ⟨0, hK⟩))
      have hd2 : HasDerivAt (β ⟨v, idx⟩).eval (deriv (β ⟨v, idx⟩).eval (x₀ idx)) (x₀ idx) :=
        ((β ⟨v, idx⟩).analyticOnNhd_eval _ (Set.mem_univ _)).differentiableAt.hasDerivAt
      rw [hfn, (hd1.fun_add hd2).deriv]
      have hα : α₀ (⟨v, idx⟩, ⟨0, hK⟩) = (linearCancelSpec hG c β g v).2 idx :=
        linearCancelAlpha_zero hG hK c β g v idx
      obtain ⟨ha_eq, _⟩ := linearCancelSpec_eq hG c β g v
      rw [hα, ha_eq]
      ring
    rw [hcomp₁, hcomp₂, ih idx.1.1 idx.1.2 (k - idx.2.1), ← add_smul, hder₁]

end LinearCancel

end Papers.arxiv_2510_20537
