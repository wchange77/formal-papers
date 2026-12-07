module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine P. Leeman, Johannes Köhler,
   Melanie N. Zeilinger, "Guaranteed Robust Nonlinear MPC via Disturbance Feedback",
   arXiv:2509.18760, https://arxiv.org/abs/2509.18760. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2509_18760.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Recursive Feasibility and Robust Constraint Satisfaction

Receding-horizon feedback extraction, feasible region, shifted disturbance-feedback candidate
construction, reachable-tube inclusions, one-step and multi-step recursive feasibility, robust
positive invariance of the feasible region, and a counterexample to literal unanchored recursive
feasibility in Lean with standard Lean axioms for *Guaranteed Robust Nonlinear MPC via Disturbance
Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.rmpcFeedbackInput`, `Papers.arxiv_2509_18760.feasibleRegion`,
  `Papers.arxiv_2509_18760.mem_feasibleRegion_iff`: receding-horizon control input and nominal-
  anchored RMPC feasible region.
- `Papers.arxiv_2509_18760.shiftedCandidate`,
  `Papers.arxiv_2509_18760.exists_equiv_disturbance`,
  `Papers.arxiv_2509_18760.stateTube_shiftedCandidate_subset`,
  `Papers.arxiv_2509_18760.inputTube_shiftedCandidate_subset`,
  `Papers.arxiv_2509_18760.jointTube_shiftedCandidate_subset`,
  `Papers.arxiv_2509_18760.concatTubeInfNorm_shiftedCandidate_le`: shifted candidate sequence,
  equivalent normalized disturbance, and shifted reachable-tube inclusions.
- `Papers.arxiv_2509_18760.IsAnchoredNominalRMPCFeasible.shiftedCandidate_feasible`,
  `Papers.arxiv_2509_18760.IsAnchoredNominalRMPCFeasible.exists_next_step_feasible`: one-step
  recursive feasibility of nominal-anchored RMPC.
- `Papers.arxiv_2509_18760.isRobustPositiveInvariantSet_feasibleRegion`,
  `Papers.arxiv_2509_18760.isRobustControlInvariantSet_feasibleRegion`,
  `Papers.arxiv_2509_18760.recursive_feasibility_of_selector`,
  `Papers.arxiv_2509_18760.recursive_feasibility`: robust positive/control invariance of the
  feasible region and closed-loop recursive feasibility and constraint satisfaction over all
  bounded disturbance realizations.
- `Papers.arxiv_2509_18760.erratum_literal_rmpc_not_recursively_feasible`: concrete $C^2$
  counterexample showing that literal RMPC feasibility without nominal anchoring in $\mathcal{C}$
  fails recursive feasibility at horizon $T = 1$.

## Source correspondence

- §IV Receding-Horizon Input & §IV-A Recursive Feasibility:
  `rmpcFeedbackInput`, `feasibleRegion`, `isRobustPositiveInvariantSet_feasibleRegion`,
  `recursive_feasibility_of_selector`, `recursive_feasibility`.
- Appendix A Proof of Recursive Feasibility:
  `shiftedCandidate`, `exists_equiv_disturbance`, `stateTube_shiftedCandidate_subset`,
  `inputTube_shiftedCandidate_subset`, `jointTube_shiftedCandidate_subset`,
  `concatTubeInfNorm_shiftedCandidate_le`,
  `IsAnchoredNominalRMPCFeasible.shiftedCandidate_feasible`.

## Formalization Notes

- In `arXiv:2509.18760v1`, Problem `\label{eq:nonlinear_sls}` constrains the tightened tubes around
  $(z_k + \psi_k^{\mathrm{x}}, v_k + \psi_k^{\mathrm{u}})$ to lie in $\mathcal{C}$ without
  constraining the linearization point $(z_k, v_k)$ itself to lie in $\mathcal{C}$, whereas the
  proof of `\label{thm:rec_feas}` in `\label{sec:proof_rec_feas}` invokes Assumption 1 around
  $(z_0^\star, v_0^\star)$ to construct $\bar{w} \in
  \mathcal{B}^{n_{\mathrm{x}}}$. Theorem `erratum_literal_rmpc_not_recursively_feasible` exhibits a
  well-posed scalar $C^2$ system satisfying all standing assumptions where `IsLiteralRMPCFeasible`
  holds at $t = 0$ via an off-polytope nominal point $(z_0, v_0) \notin \mathcal{C}$ yet loses
  feasibility in one step; `IsAnchoredNominalRMPCFeasible` restores full recursive feasibility.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2509_18760

/-! ## §IV Receding-Horizon Control Input, Constraint Projections, and Feasible Region -/

section FeedbackAndFeasibleRegion

theorem IsLiteralRMPCFeasible.nominalTrajectory {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) :
    IsNominalTrajectory f T cand.z cand.v :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).1

theorem IsLiteralRMPCFeasible.ψx_zero {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) :
    cand.ψx 0 = xt - cand.z 0 :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2.1

theorem IsLiteralRMPCFeasible.z_terminal {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) :
    cand.z T = 0 :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2.2.1

theorem IsLiteralRMPCFeasible.Φx_diag {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) {j : ℕ} (hj : j < T) :
    cand.Φx (j + 1) j = Matrix.diagonal (σ (cand.z j) (cand.v j) (cand.τ j)) :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2.2.2.1 j hj

theorem IsLiteralRMPCFeasible.Φx_step {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand)
    {j k : ℕ} (hj : j < T) (hjk : j < k) (hk : k < T) :
    cand.Φx (k + 1) j =
      stateJacobian f (cand.z k) (cand.v k) * cand.Φx k j +
        inputJacobian f (cand.z k) (cand.v k) * cand.Φu k j :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2.2.2.2.1 j hj k hjk hk

theorem IsLiteralRMPCFeasible.ψx_step {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) {k : ℕ} (hk : k < T) :
    cand.ψx (k + 1) = ltvStep f (cand.z k) (cand.v k) (cand.ψx k) (cand.ψu k) :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2.2.2.2.2.1 k hk

theorem IsLiteralRMPCFeasible.concatTubeInfNorm_le_tau {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) {k : ℕ} (hk : k < T) :
    concatTubeInfNorm (cand.Φx k) (cand.Φu k) (cand.ψx k) (cand.ψu k) k ≤ cand.τ k :=
  ((isLiteralRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2.2.2.2.2.2.2.2 k hk

theorem IsAnchoredNominalRMPCFeasible.nominal_mem {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand) {k : ℕ} (hk : k < T) :
    (cand.z k, cand.v k) ∈ constraintPolytope c b :=
  ((isAnchoredNominalRMPCFeasible_def f σ c b cf bf T xt cand).mp h).2 k hk

/-- First-step receding-horizon control input $u_0 = v_0 + \psi_0^{\mathrm{u}}$ applied to the
uncertain nonlinear plant from an RMPC candidate solution. -/
def rmpcFeedbackInput {nx nu : ℕ} (cand : RMPCCandidate nx nu) : Fin nu → ℝ :=
  cand.v 0 + cand.ψu 0

theorem rmpcFeedbackInput_def {nx nu : ℕ} (cand : RMPCCandidate nx nu) :
    rmpcFeedbackInput cand = cand.v 0 + cand.ψu 0 :=
  rfl

@[simp, grind =]
theorem rmpcFeedbackInput_apply {nx nu : ℕ} (cand : RMPCCandidate nx nu) (j : Fin nu) :
    rmpcFeedbackInput cand j = cand.v 0 j + cand.ψu 0 j :=
  rfl

/-- At prediction step $k = 0$, the causal affine error-feedback control law coincides with
`rmpcFeedbackInput cand`. -/
theorem affineErrorFeedback_zero_eq_rmpcFeedbackInput {nx nu : ℕ}
    (cand : RMPCCandidate nx nu) (K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (dx : ℕ → Fin nx → ℝ) :
    affineErrorFeedback cand.v cand.ψx cand.ψu K dx 0 = rmpcFeedbackInput cand :=
  affineErrorFeedback_zero cand.v cand.ψx cand.ψu K dx

/-- At any positive horizon $T > 0$, the current state $x_t$ paired with `rmpcFeedbackInput cand`
satisfies the state-input constraints $\mathcal{C}$ whenever `cand` is literally RMPC-feasible. -/
theorem IsLiteralRMPCFeasible.state_rmpcFeedbackInput_mem {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} (hT : 0 < T) {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (h : IsLiteralRMPCFeasible f σ c b cf bf T xt cand) :
    (xt, rmpcFeedbackInput cand) ∈ constraintPolytope c b := by
  rw [rmpcFeedbackInput_def]
  exact h.head_mem_constraintPolytope hT

/-- Region of states $x \in \mathbb{R}^{n_{\mathrm{x}}}$ at which the nominal-anchored finite-
horizon RMPC optimization problem admits at least one feasible candidate solution. -/
def feasibleRegion {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (T : ℕ) : Set (Fin nx → ℝ) :=
  {x | ∃ cand, IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand}

theorem feasibleRegion_def {nx nu nc nf : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)) (b : Fin nc → ℝ)
    (cf : Fin nf → Fin nx → ℝ) (bf : Fin nf → ℝ)
    (T : ℕ) :
    feasibleRegion f σ c b cf bf T =
      {x | ∃ cand, IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand} :=
  rfl

@[simp, grind =]
theorem mem_feasibleRegion_iff {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {x : Fin nx → ℝ} :
    x ∈ feasibleRegion f σ c b cf bf T ↔
      ∃ cand, IsAnchoredNominalRMPCFeasible f σ c b cf bf T x cand :=
  Iff.rfl

end FeedbackAndFeasibleRegion

/-! ## Shifted Candidate Construction and Equivalent Disturbance -/

section ShiftedCandidate

/-- Shifted RMPC candidate sequence constructed from a feasible candidate `cand` at time $t$ and
equivalent normalized first-step disturbance $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$, appending
the linear terminal controller $u = K_{\mathrm{f}} x$ around the origin at the end of the
prediction horizon. -/
noncomputable def shiftedCandidate {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) :
    RMPCCandidate nx nu where
  z := fun k ↦ if k < T then cand.z (k + 1) else 0
  v := fun k ↦ if k + 1 < T then cand.v (k + 1) else 0
  ψx := fun k ↦
    if k < T then cand.ψx (k + 1) + cand.Φx (k + 1) 0 *ᵥ wbar
    else closedLoopTerminalMat f Kf *ᵥ (cand.ψx T + cand.Φx T 0 *ᵥ wbar)
  ψu := fun k ↦
    if k + 1 < T then cand.ψu (k + 1) + cand.Φu (k + 1) 0 *ᵥ wbar
    else Kf *ᵥ (cand.ψx T + cand.Φx T 0 *ᵥ wbar)
  Φx := fun k j ↦
    if k < T then cand.Φx (k + 1) (j + 1)
    else if k = T then
      if j + 1 < T then closedLoopTerminalMat f Kf * cand.Φx T (j + 1)
      else terminalSigma σ Xf Kf
    else 0
  Φu := fun k j ↦
    if k + 1 < T then cand.Φu (k + 1) (j + 1)
    else if k = T - 1 then Kf * cand.Φx T (j + 1)
    else 0
  τ := fun k ↦ if k + 1 < T then cand.τ (k + 1) else terminalRadius Xf Kf

theorem shiftedCandidate_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) :
    shiftedCandidate f σ Xf Kf T cand wbar =
      { z := fun k ↦ if k < T then cand.z (k + 1) else 0
        v := fun k ↦ if k + 1 < T then cand.v (k + 1) else 0
        ψx := fun k ↦
          if k < T then cand.ψx (k + 1) + cand.Φx (k + 1) 0 *ᵥ wbar
          else closedLoopTerminalMat f Kf *ᵥ (cand.ψx T + cand.Φx T 0 *ᵥ wbar)
        ψu := fun k ↦
          if k + 1 < T then cand.ψu (k + 1) + cand.Φu (k + 1) 0 *ᵥ wbar
          else Kf *ᵥ (cand.ψx T + cand.Φx T 0 *ᵥ wbar)
        Φx := fun k j ↦
          if k < T then cand.Φx (k + 1) (j + 1)
          else if k = T then
            if j + 1 < T then closedLoopTerminalMat f Kf * cand.Φx T (j + 1)
            else terminalSigma σ Xf Kf
          else 0
        Φu := fun k j ↦
          if k + 1 < T then cand.Φu (k + 1) (j + 1)
          else if k = T - 1 then Kf * cand.Φx T (j + 1)
          else 0
        τ := fun k ↦ if k + 1 < T then cand.τ (k + 1) else terminalRadius Xf Kf } :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_z {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).z k =
      if k < T then cand.z (k + 1) else 0 :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_v {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).v k =
      if k + 1 < T then cand.v (k + 1) else 0 :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_ψx {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).ψx k =
      if k < T then cand.ψx (k + 1) + cand.Φx (k + 1) 0 *ᵥ wbar
      else closedLoopTerminalMat f Kf *ᵥ (cand.ψx T + cand.Φx T 0 *ᵥ wbar) :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_ψu {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).ψu k =
      if k + 1 < T then cand.ψu (k + 1) + cand.Φu (k + 1) 0 *ᵥ wbar
      else Kf *ᵥ (cand.ψx T + cand.Φx T 0 *ᵥ wbar) :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_Φx {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k j : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).Φx k j =
      if k < T then cand.Φx (k + 1) (j + 1)
      else if k = T then
        if j + 1 < T then closedLoopTerminalMat f Kf * cand.Φx T (j + 1)
        else terminalSigma σ Xf Kf
      else 0 :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_Φu {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k j : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).Φu k j =
      if k + 1 < T then cand.Φu (k + 1) (j + 1)
      else if k = T - 1 then Kf * cand.Φx T (j + 1)
      else 0 :=
  rfl

@[simp, grind =]
theorem shiftedCandidate_τ {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) (wbar : Fin nx → ℝ) (k : ℕ) :
    (shiftedCandidate f σ Xf Kf T cand wbar).τ k =
      if k + 1 < T then cand.τ (k + 1) else terminalRadius Xf Kf :=
  rfl

/-- Existence of an equivalent normalized disturbance $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$
realizing the one-step mismatch between the true uncertain plant state $x_{t+1}$ and the linearized
nominal-plus-auxiliary prediction $z_1 + \psi_1^{\mathrm{x}}$. -/
theorem exists_equiv_disturbance {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ}
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hT : 0 < T)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand)
    (hwt : wt ∈ unitInfBall nx) :
    ∃ wbar ∈ unitInfBall nx,
      Matrix.diagonal (σ (cand.z 0) (cand.v 0) (cand.τ 0)) *ᵥ wbar =
        nonlinearStep f E xt (rmpcFeedbackInput cand) wt -
          (f (cand.z 0, cand.v 0) +
            ltvStep f (cand.z 0) (cand.v 0) (cand.ψx 0) (cand.ψu 0)) ∧
      cand.Φx 1 0 *ᵥ wbar =
        nonlinearStep f E xt (rmpcFeedbackInput cand) wt - cand.z 1 - cand.ψx 1 := by
  have hlit := hfeas.toLiteral
  have hxu : (xt, rmpcFeedbackInput cand) ∈ constraintPolytope c b :=
    hlit.state_rmpcFeedbackInput_mem hT
  have hzv : (cand.z 0, cand.v 0) ∈ constraintPolytope c b := hfeas.nominal_mem hT
  have hdx : xt - cand.z 0 = cand.ψx 0 := hlit.ψx_zero.symm
  have hdu : rmpcFeedbackInput cand - cand.v 0 = cand.ψu 0 := by
    rw [rmpcFeedbackInput_def, add_sub_cancel_left]
  have hτ0 : ‖(xt - cand.z 0, rmpcFeedbackInput cand - cand.v 0)‖ ≤ cand.τ 0 := by
    rw [hdx, hdu, ← concatTubeInfNorm_zero (cand.Φx 0) (cand.Φu 0)]
    exact hlit.concatTubeInfNorm_le_tau hT
  obtain ⟨wbar, hwbar, hdiag⟩ :=
    hσ.exists_mem_unitInfBall_diagonal_mulVec hxu hzv hwt hτ0
  rw [hdx, hdu] at hdiag
  refine ⟨wbar, hwbar, hdiag, ?_⟩
  rw [hlit.Φx_diag hT, hdiag, hlit.nominalTrajectory.step hT, hlit.ψx_step hT, sub_sub]

end ShiftedCandidate

/-! ## Tube Inclusions and One-Step Recursive Feasibility -/

section TubeInclusionAndStepFeasibility

private def consDisturbance {nx : ℕ} (wbar : Fin nx → ℝ) (d : ℕ → Fin nx → ℝ) :
    ℕ → Fin nx → ℝ
  | 0 => wbar
  | j + 1 => d j

private lemma consDisturbance_mem_unitInfBall {nx : ℕ}
    {wbar : Fin nx → ℝ} {d : ℕ → Fin nx → ℝ} {k : ℕ}
    (hwbar : wbar ∈ unitInfBall nx) (hd : ∀ j < k, d j ∈ unitInfBall nx) :
    ∀ j < k + 1, consDisturbance wbar d j ∈ unitInfBall nx := by
  rintro (_ | j) hj
  · exact hwbar
  · exact hd j (Nat.lt_of_succ_lt_succ hj)

private lemma sum_range_succ_consDisturbance {m nx : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin nx) ℝ) (wbar : Fin nx → ℝ) (d : ℕ → Fin nx → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), M j *ᵥ consDisturbance wbar d j) =
      M 0 *ᵥ wbar + ∑ j ∈ Finset.range k, M (j + 1) *ᵥ d j := by
  rw [Finset.sum_range_succ', add_comm]
  rfl

private lemma mulVec_finset_sum {m n : ℕ} {ι : Type*}
    (M : Matrix (Fin m) (Fin n) ℝ) (s : Finset ι) (v : ι → Fin n → ℝ) :
    M *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, M *ᵥ v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, mulVec_add, ih]

/-- Shifted state-tube inclusion: for every $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$ and $k < T$,
the $k$-step state reachable tube of `shiftedCandidate` is contained in the $(k + 1)$-step state
reachable tube of `cand`. -/
theorem stateTube_shiftedCandidate_subset {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) {wbar : Fin nx → ℝ}
    (hwbar : wbar ∈ unitInfBall nx) {k : ℕ} (hk : k < T) :
    stateTube ((shiftedCandidate f σ Xf Kf T cand wbar).z k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).ψx k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).Φx k) k ⊆
      stateTube (cand.z (k + 1)) (cand.ψx (k + 1)) (cand.Φx (k + 1)) (k + 1) := by
  intro x hx
  rw [mem_stateTube_iff] at hx ⊢
  rcases hx with ⟨d, hd, rfl⟩
  refine ⟨consDisturbance wbar d, consDisturbance_mem_unitInfBall hwbar hd, ?_⟩
  simp only [shiftedCandidate_z, shiftedCandidate_ψx, shiftedCandidate_Φx, hk, ↓reduceIte]
  rw [sum_range_succ_consDisturbance]
  abel

/-- Shifted input-tube inclusion: for every $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$ and
$k + 1 < T$, the $k$-step input reachable tube of `shiftedCandidate` is contained in the
$(k + 1)$-step input reachable tube of `cand`. -/
theorem inputTube_shiftedCandidate_subset {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) {wbar : Fin nx → ℝ}
    (hwbar : wbar ∈ unitInfBall nx) {k : ℕ} (hk : k + 1 < T) :
    inputTube ((shiftedCandidate f σ Xf Kf T cand wbar).v k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).ψu k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).Φu k) k ⊆
      inputTube (cand.v (k + 1)) (cand.ψu (k + 1)) (cand.Φu (k + 1)) (k + 1) := by
  intro u hu
  rw [mem_inputTube_iff] at hu ⊢
  rcases hu with ⟨d, hd, rfl⟩
  refine ⟨consDisturbance wbar d, consDisturbance_mem_unitInfBall hwbar hd, ?_⟩
  simp only [shiftedCandidate_v, shiftedCandidate_ψu, shiftedCandidate_Φu, hk, ↓reduceIte]
  rw [sum_range_succ_consDisturbance]
  abel

/-- Shifted joint state-input tube inclusion: for every $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$
and $k + 1 < T$, the $k$-step joint state-input tube of `shiftedCandidate` is contained in the
$(k + 1)$-step joint state-input tube of `cand`. -/
theorem jointTube_shiftedCandidate_subset {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) {wbar : Fin nx → ℝ}
    (hwbar : wbar ∈ unitInfBall nx) {k : ℕ} (hk : k + 1 < T) :
    jointTube ((shiftedCandidate f σ Xf Kf T cand wbar).z k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).ψx k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).v k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).ψu k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).Φx k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).Φu k) k ⊆
      jointTube (cand.z (k + 1)) (cand.ψx (k + 1)) (cand.v (k + 1)) (cand.ψu (k + 1))
        (cand.Φx (k + 1)) (cand.Φu (k + 1)) (k + 1) := by
  intro p hp
  rw [mem_jointTube_iff] at hp ⊢
  rcases hp with ⟨d, hd, hp1, hp2⟩
  have hkT : k < T := Nat.lt_of_succ_lt hk
  refine ⟨consDisturbance wbar d, consDisturbance_mem_unitInfBall hwbar hd, ?_, ?_⟩
  · simp only [shiftedCandidate_z, shiftedCandidate_ψx, shiftedCandidate_Φx, hkT, ↓reduceIte] at hp1
    rw [hp1, sum_range_succ_consDisturbance]
    abel
  · simp only [shiftedCandidate_v, shiftedCandidate_ψu, shiftedCandidate_Φu, hk, ↓reduceIte] at hp2
    rw [hp2, sum_range_succ_consDisturbance]
    abel

/-- Shifted concatenated tube-norm inequality: for every $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$
and $k + 1 < T$, the $k$-step concatenated tube $\ell_\infty$ norm of `shiftedCandidate` is at most
the $(k + 1)$-step concatenated tube $\ell_\infty$ norm of `cand`. -/
theorem concatTubeInfNorm_shiftedCandidate_le {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (Xf : Set (Fin nx → ℝ)) (Kf : Matrix (Fin nu) (Fin nx) ℝ)
    (T : ℕ) (cand : RMPCCandidate nx nu) {wbar : Fin nx → ℝ}
    (hwbar : wbar ∈ unitInfBall nx) {k : ℕ} (hk : k + 1 < T) :
    concatTubeInfNorm ((shiftedCandidate f σ Xf Kf T cand wbar).Φx k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).Φu k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).ψx k)
        ((shiftedCandidate f σ Xf Kf T cand wbar).ψu k) k ≤
      concatTubeInfNorm (cand.Φx (k + 1)) (cand.Φu (k + 1))
        (cand.ψx (k + 1)) (cand.ψu (k + 1)) (k + 1) := by
  rw [concatTubeInfNorm_le_iff _ _ _ _ k (concatTubeInfNorm_nonneg _ _ _ _ _)]
  intro d hd
  have hkT : k < T := Nat.lt_of_succ_lt hk
  simp only [shiftedCandidate_ψx, shiftedCandidate_Φx, shiftedCandidate_ψu, shiftedCandidate_Φu,
    hkT, hk, ↓reduceIte]
  have hx_eq :
      cand.ψx (k + 1) + cand.Φx (k + 1) 0 *ᵥ wbar +
          ∑ j ∈ Finset.range k, cand.Φx (k + 1) (j + 1) *ᵥ d j =
        cand.ψx (k + 1) +
          ∑ j ∈ Finset.range (k + 1), cand.Φx (k + 1) j *ᵥ consDisturbance wbar d j := by
    rw [sum_range_succ_consDisturbance, add_assoc]
  have hu_eq :
      cand.ψu (k + 1) + cand.Φu (k + 1) 0 *ᵥ wbar +
          ∑ j ∈ Finset.range k, cand.Φu (k + 1) (j + 1) *ᵥ d j =
        cand.ψu (k + 1) +
          ∑ j ∈ Finset.range (k + 1), cand.Φu (k + 1) j *ᵥ consDisturbance wbar d j := by
    rw [sum_range_succ_consDisturbance, add_assoc]
  rw [hx_eq, hu_eq]
  exact norm_tubeDeviation_le_concatTubeInfNorm (cand.Φx (k + 1)) (cand.Φu (k + 1))
    (cand.ψx (k + 1)) (cand.ψu (k + 1)) (k + 1) (consDisturbance_mem_unitInfBall hwbar hd)

/-- At stage $T'$ of horizon $T' + 1$, every state deviation of `shiftedCandidate` lies in the
terminal polytope $\mathcal{X}_{\mathrm{f}}$ and its corresponding input deviation equals
$K_{\mathrm{f}}$ times that state deviation. -/
private lemma shiftedCandidate_penultimate_tube_mem {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (Kf : Matrix (Fin nu) (Fin nx) ℝ) (T' : ℕ)
    {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (hlit : IsLiteralRMPCFeasible f σ c b cf bf (T' + 1) xt cand)
    {wbar : Fin nx → ℝ} (hwbar : wbar ∈ unitInfBall nx)
    {d : ℕ → Fin nx → ℝ} (hd : ∀ j < T', d j ∈ unitInfBall nx) :
    let sc := shiftedCandidate f σ (terminalPolytope cf bf) Kf (T' + 1) cand wbar
    let dx := sc.ψx T' + ∑ j ∈ Finset.range T', sc.Φx T' j *ᵥ d j
    dx ∈ terminalPolytope cf bf ∧
      sc.ψu T' + (∑ j ∈ Finset.range T', sc.Φu T' j *ᵥ d j) = Kf *ᵥ dx := by
  intro sc dx
  have hkT : T' < T' + 1 := Nat.lt_succ_self T'
  have hdx_mem : dx ∈ terminalPolytope cf bf := by
    have hz_pen : sc.z T' = 0 := by
      dsimp only [sc]
      simp only [shiftedCandidate_z, hkT, ↓reduceIte, hlit.z_terminal]
    have hmem_sc : dx ∈ stateTube (sc.z T') (sc.ψx T') (sc.Φx T') T' := by
      rw [mem_stateTube_iff]
      exact ⟨d, hd, by rw [hz_pen, zero_add]⟩
    have hmem_T : dx ∈ stateTube (cand.z (T' + 1)) (cand.ψx (T' + 1))
        (cand.Φx (T' + 1)) (T' + 1) :=
      stateTube_shiftedCandidate_subset f σ (terminalPolytope cf bf) Kf (T' + 1) cand
        hwbar hkT hmem_sc
    rw [hlit.z_terminal] at hmem_T
    exact hlit.stateTube_terminal_subset dx hmem_T
  refine ⟨hdx_mem, ?_⟩
  have hψu : sc.ψu T' = Kf *ᵥ sc.ψx T' := by
    dsimp only [sc]
    simp only [shiftedCandidate_ψu, shiftedCandidate_ψx, lt_irrefl, hkT, ↓reduceIte]
  have hsum :
      (∑ j ∈ Finset.range T', sc.Φu T' j *ᵥ d j) =
        Kf *ᵥ ∑ j ∈ Finset.range T', sc.Φx T' j *ᵥ d j := by
    rw [mulVec_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [sc]
    simp only [shiftedCandidate_Φu, shiftedCandidate_Φx, lt_irrefl, hkT, Nat.add_sub_cancel,
      ↓reduceIte]
    rw [mulVec_mulVec]
  rw [hψu, hsum, ← mulVec_add]

private lemma shiftedCandidate_terminal_tightened {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    (T' : ℕ) {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wbar : Fin nx → ℝ}
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hlit : IsLiteralRMPCFeasible f σ c b cf bf (T' + 1) xt cand)
    (hwbar : wbar ∈ unitInfBall nx) :
    let sc := shiftedCandidate f σ (terminalPolytope cf bf) Kf (T' + 1) cand wbar
    ∀ i : Fin nf,
      (∑ j ∈ Finset.range (T' + 1),
        vecL1Norm (fun col ↦ ∑ r : Fin nx, cf i r * sc.Φx (T' + 1) j r col)) +
        cf i ⬝ᵥ sc.ψx (T' + 1) + bf i ≤ 0 := by
  intro sc
  rw [← forall_mem_terminalPolytope_iff_tightened]
  intro x hx
  rw [mem_stateTube_iff] at hx
  rcases hx with ⟨d, hd, rfl⟩
  have hkT : T' < T' + 1 := Nat.lt_succ_self T'
  have hd_pen : ∀ j < T', d j ∈ unitInfBall nx := fun j hj ↦ hd j (lt_trans hj hkT)
  obtain ⟨hdx_mem, _⟩ := shiftedCandidate_penultimate_tube_mem Kf T' hlit hwbar hd_pen
  let Xf := terminalPolytope cf bf
  let dx := sc.ψx T' + ∑ j ∈ Finset.range T', sc.Φx T' j *ᵥ d j
  have hψT : sc.ψx (T' + 1) = closedLoopTerminalMat f Kf *ᵥ sc.ψx T' := by
    dsimp only [sc]
    simp only [shiftedCandidate_ψx, lt_irrefl, hkT, ↓reduceIte]
  have hsum_split :
      (∑ j ∈ Finset.range (T' + 1), sc.Φx (T' + 1) j *ᵥ d j) =
        closedLoopTerminalMat f Kf *ᵥ (∑ j ∈ Finset.range T', sc.Φx T' j *ᵥ d j) +
          terminalSigma σ Xf Kf *ᵥ d T' := by
    rw [Finset.sum_range_succ, mulVec_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j + 1 < T' + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      dsimp only [sc]
      simp only [shiftedCandidate_Φx, lt_irrefl, hj_lt, hkT, ↓reduceIte]
      rw [mulVec_mulVec]
    · dsimp only [sc]
      simp only [shiftedCandidate_Φx, lt_irrefl, ↓reduceIte]
      rfl
  have hx_eq :
      0 + sc.ψx (T' + 1) + (∑ j ∈ Finset.range (T' + 1), sc.Φx (T' + 1) j *ᵥ d j) =
        closedLoopTerminalMat f Kf *ᵥ dx + terminalSigma σ Xf Kf *ᵥ d T' := by
    rw [zero_add, hψT, hsum_split, ← add_assoc, ← mulVec_add]
  rw [hx_eq]
  exact ((isTerminalRPISet_def f σ c b Xf Kf).mp hRPI).1 dx hdx_mem (d T') (hd T' hkT)

/-- One-step recursive feasibility of the shifted candidate: if `cand` is nominal-anchored RMPC-
feasible at $x_t$ and $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$ satisfies
$\Phi_{1,0}^{\mathrm{x}} \bar{w} = x_{t+1} - z_1 - \psi_1^{\mathrm{x}}$, then `shiftedCandidate` is
nominal-anchored RMPC-feasible at $x_{t+1}$. -/
theorem IsAnchoredNominalRMPCFeasible.shiftedCandidate_feasible {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    {T : ℕ} {xt xt1 : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wbar : Fin nx → ℝ}
    (hT : 0 < T) (hf0 : f (0, 0) = 0)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf_ne : (terminalPolytope cf bf).Nonempty)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand)
    (hwbar : wbar ∈ unitInfBall nx)
    (hwbar_eq : cand.Φx 1 0 *ᵥ wbar = xt1 - cand.z 1 - cand.ψx 1) :
    IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt1
      (shiftedCandidate f σ (terminalPolytope cf bf) Kf T cand wbar) := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  let Xf := terminalPolytope cf bf
  let sc := shiftedCandidate f σ Xf Kf (T' + 1) cand wbar
  have hlit := hfeas.toLiteral
  obtain ⟨_, hτf_nn, hτf_le⟩ := hRPI.isBounded_and_radius_bounds hadm.isBounded hXf_ne
  rw [isAnchoredNominalRMPCFeasible_def]
  refine ⟨?_, ?_⟩
  · rw [isLiteralRMPCFeasible_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, shiftedCandidate_terminal_tightened T' hRPI hlit hwbar, ?_⟩
    · rw [isNominalTrajectory_def]
      intro k hk
      by_cases hk1 : k + 1 < T' + 1
      · simp only [shiftedCandidate_z, shiftedCandidate_v, hk1, hk, ↓reduceIte]
        exact hlit.nominalTrajectory.step hk1
      · have hk_eq : k = T' := by omega
        subst hk_eq
        simp only [shiftedCandidate_z, shiftedCandidate_v, lt_irrefl, hk, ↓reduceIte]
        rw [hlit.z_terminal, hf0]
    · simp only [shiftedCandidate_ψx, shiftedCandidate_z, hT, ↓reduceIte, zero_add]
      rw [hwbar_eq]
      abel
    · simp only [shiftedCandidate_z, lt_irrefl, ↓reduceIte]
    · intro j hj
      by_cases hj1 : j + 1 < T' + 1
      · simp only [shiftedCandidate_Φx, shiftedCandidate_z, shiftedCandidate_v,
          shiftedCandidate_τ, hj1, hj, ↓reduceIte]
        exact hlit.Φx_diag hj1
      · have hj_eq : j = T' := by omega
        subst hj_eq
        simp only [shiftedCandidate_Φx, shiftedCandidate_z, shiftedCandidate_v,
          shiftedCandidate_τ, lt_irrefl, hj, ↓reduceIte]
        rw [hlit.z_terminal, terminalSigma_def]
    · intro j _ k hjk hk
      have hj1 : j + 1 < T' + 1 := by omega
      by_cases hk1 : k + 1 < T' + 1
      · simp only [shiftedCandidate_Φx, shiftedCandidate_Φu, shiftedCandidate_z,
          shiftedCandidate_v, hk1, hk, ↓reduceIte]
        exact hlit.Φx_step hj1 (Nat.succ_lt_succ hjk) hk1
      · have hk_eq : k = T' := by omega
        subst hk_eq
        have hj1' : j + 1 < k + 1 := Nat.succ_lt_succ hjk
        simp only [shiftedCandidate_Φx, shiftedCandidate_Φu, shiftedCandidate_z,
          shiftedCandidate_v, lt_irrefl, hk, hj1', Nat.add_sub_cancel, ↓reduceIte]
        rw [hlit.z_terminal, closedLoopTerminalMat_def, terminalStateJac_def,
          terminalInputJac_def, Matrix.add_mul, Matrix.mul_assoc]
    · intro k hk
      by_cases hk1 : k + 1 < T' + 1
      · simp only [shiftedCandidate_ψx, shiftedCandidate_ψu, shiftedCandidate_z,
          shiftedCandidate_v, hk1, hk, ↓reduceIte]
        have hψ := hlit.ψx_step hk1
        have hΦ := hlit.Φx_step hT (Nat.succ_pos k) hk1
        rw [hψ, hΦ, ltvStep_def, ltvStep_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
          mulVec_add, mulVec_add]
        abel
      · have hk_eq : k = T' := by omega
        subst hk_eq
        simp only [shiftedCandidate_ψx, shiftedCandidate_ψu, shiftedCandidate_z,
          shiftedCandidate_v, lt_irrefl, hk, ↓reduceIte]
        rw [hlit.z_terminal, closedLoopTerminalMat_mulVec]
    · intro k hk
      rw [← forall_mem_constraintPolytope_iff_tightened]
      intro p hp
      by_cases hk1 : k + 1 < T' + 1
      · exact hlit.jointTube_subset_constraintPolytope hk1 p
          (jointTube_shiftedCandidate_subset f σ Xf Kf (T' + 1) cand hwbar hk1 hp)
      · have hk_eq : k = T' := by omega
        subst hk_eq
        rw [mem_jointTube_iff] at hp
        rcases hp with ⟨d, hd, hp1, hp2⟩
        obtain ⟨hdx_mem, hdu_eq⟩ := shiftedCandidate_penultimate_tube_mem Kf k hlit hwbar hd
        have hz_pen : sc.z k = 0 := by
          dsimp only [sc]
          simp only [shiftedCandidate_z, hk, ↓reduceIte, hlit.z_terminal]
        have hv_pen : sc.v k = 0 := by
          dsimp only [sc]
          simp only [shiftedCandidate_v, lt_irrefl, ↓reduceIte]
        rw [hz_pen, zero_add] at hp1
        rw [hv_pen, zero_add, hdu_eq] at hp2
        have hp_eq : p = (p.1, Kf *ᵥ p.1) := Prod.ext rfl (hp2.trans (congrArg (Kf *ᵥ ·) hp1.symm))
        rw [hp_eq]
        exact hRPI.state_input_mem (hp1 ▸ hdx_mem)
    · intro k hk
      by_cases hk1 : k + 1 < T' + 1
      · simp only [shiftedCandidate_τ, hk1, ↓reduceIte]
        exact (concatTubeInfNorm_shiftedCandidate_le f σ Xf Kf (T' + 1) cand hwbar hk1).trans
          (hlit.concatTubeInfNorm_le_tau hk1)
      · have hk_eq : k = T' := by omega
        subst hk_eq
        simp only [shiftedCandidate_τ, lt_irrefl, ↓reduceIte]
        rw [concatTubeInfNorm_le_iff _ _ _ _ k hτf_nn]
        intro d hd
        obtain ⟨hdx_mem, hdu_eq⟩ := shiftedCandidate_penultimate_tube_mem Kf k hlit hwbar hd
        rw [hdu_eq]
        exact hτf_le _ hdx_mem
  · intro k hk
    by_cases hk1 : k + 1 < T' + 1
    · simp only [shiftedCandidate_z, shiftedCandidate_v, hk, hk1, ↓reduceIte]
      exact hfeas.nominal_mem hk1
    · have hk_eq : k = T' := by omega
      subst hk_eq
      simp only [shiftedCandidate_z, shiftedCandidate_v, hk, lt_irrefl, ↓reduceIte,
        hlit.z_terminal]
      exact hadm.zero_mem

/-- One-step recursive feasibility under uncertain nonlinear dynamics: if `cand` is nominal-
anchored RMPC-feasible at $x_t$, then for every disturbance $w_t \in \mathcal{B}^{n_{\mathrm{x}}}$,
there exists a nominal-anchored RMPC-feasible candidate at the next plant state
$x_{t+1} = f(x_t, v_0 + \psi_0^{\mathrm{u}}) + E(x_t, v_0 + \psi_0^{\mathrm{u}}) w_t$. -/
theorem IsAnchoredNominalRMPCFeasible.exists_next_step_feasible {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ}
    (hT : 0 < T) (hf0 : f (0, 0) = 0)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf_ne : (terminalPolytope cf bf).Nonempty)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand)
    (hwt : wt ∈ unitInfBall nx) :
    ∃ cand1 : RMPCCandidate nx nu,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T
        (nonlinearStep f E xt (rmpcFeedbackInput cand) wt) cand1 := by
  obtain ⟨wbar, hwbar, _, hwbar_eq⟩ := exists_equiv_disturbance hσ hT hfeas hwt
  exact ⟨shiftedCandidate f σ (terminalPolytope cf bf) Kf T cand wbar,
    hfeas.shiftedCandidate_feasible hT hf0 hadm hXf_ne hRPI hwbar hwbar_eq⟩

theorem IsAnchoredNominalRMPCFeasible.next_step_mem_feasibleRegion {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ}
    {T : ℕ} {xt : Fin nx → ℝ} {cand : RMPCCandidate nx nu} {wt : Fin nx → ℝ}
    (hT : 0 < T) (hf0 : f (0, 0) = 0)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf_ne : (terminalPolytope cf bf).Nonempty)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T xt cand)
    (hwt : wt ∈ unitInfBall nx) :
    nonlinearStep f E xt (rmpcFeedbackInput cand) wt ∈ feasibleRegion f σ c b cf bf T :=
  mem_feasibleRegion_iff.mpr
    (hfeas.exists_next_step_feasible hT hf0 hadm hXf_ne hσ hRPI hwt)

end TubeInclusionAndStepFeasibility

/-! ## §IV-A Robust Positive Invariance of `feasibleRegion` and Closed-Loop Recursive Feasibility -/

section MainRecursiveFeasibility

/-- For any receding-horizon candidate selector `sel` choosing a nominal-anchored feasible RMPC
candidate on `feasibleRegion`, the closed-loop uncertain plant under
`x ↦ rmpcFeedbackInput (sel x)` renders `feasibleRegion` a robust positive invariant set under
disturbances in `unitInfBall nx`. -/
theorem isRobustPositiveInvariantSet_feasibleRegion {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hT : 0 < T)
    {sel : (Fin nx → ℝ) → RMPCCandidate nx nu}
    (hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (sel x)) :
    Dynamics.IsRobustPositiveInvariantSet
      (fun x w ↦ nonlinearStep f E x (rmpcFeedbackInput (sel x)) w)
      Set.univ (unitInfBall nx) (feasibleRegion f σ c b cf bf T) := by
  rw [Dynamics.isRobustPositiveInvariantSet_iff]
  refine ⟨Set.subset_univ _, fun x hx w hw ↦ ?_⟩
  exact (hsel x hx).next_step_mem_feasibleRegion hT hsys.f_zero hadm ⟨0, hXf.zero_mem⟩ hσ hRPI hw

/-- The nominal-anchored RMPC feasible region is a robust control invariant set for the uncertain
nonlinear system under bounded disturbances in `unitInfBall nx`. -/
theorem isRobustControlInvariantSet_feasibleRegion {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hT : 0 < T) :
    Dynamics.IsRobustControlInvariantSet
      (nonlinearStep f E) Set.univ Set.univ (unitInfBall nx)
      (feasibleRegion f σ c b cf bf T) := by
  classical
  let defaultCand : RMPCCandidate nx nu :=
    { z := 0, v := 0, ψx := 0, ψu := 0, Φx := 0, Φu := 0, τ := 0 }
  let sel : (Fin nx → ℝ) → RMPCCandidate nx nu :=
    fun x ↦ if hx : x ∈ feasibleRegion f σ c b cf bf T then hx.choose else defaultCand
  have hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (sel x) := by
    intro x hx
    simp only [sel, hx, ↓reduceDIte]
    exact hx.choose_spec
  exact (isRobustPositiveInvariantSet_feasibleRegion hsys hadm hXf hσ hRPI hT hsel)
    |>.isRobustControlInvariantSet_of_policy fun _ _ ↦ Set.mem_univ _

/-- Policy-parametric closed-loop recursive feasibility and robust constraint satisfaction: for
every receding-horizon candidate selector `sel` (including any optimal RMPC solver) and every
initial state $x_0$ in `feasibleRegion`, the closed-loop trajectory under
`rmpcFeedbackInput (sel x)` remains feasible and satisfies the state-input constraints
$\mathcal{C}$ for all $t \in \mathbb{N}$ and all disturbance realizations
$w_t \in \mathcal{B}^{n_{\mathrm{x}}}$. -/
theorem recursive_feasibility_of_selector {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hT : 0 < T)
    {sel : (Fin nx → ℝ) → RMPCCandidate nx nu}
    (hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (sel x))
    {x₀ : Fin nx → ℝ} (hx₀ : x₀ ∈ feasibleRegion f σ c b cf bf T)
    {w : ℕ → Fin nx → ℝ} (hw : ∀ t, w t ∈ unitInfBall nx) (t : ℕ) :
    let x := closedLoopRollout f E x₀ (fun _ s ↦ rmpcFeedbackInput (sel s)) w
    x t ∈ feasibleRegion f σ c b cf bf T ∧
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T (x t) (sel (x t)) ∧
      (x t, rmpcFeedbackInput (sel (x t))) ∈ constraintPolytope c b := by
  intro x
  have hinv := isRobustPositiveInvariantSet_feasibleRegion hsys hadm hXf hσ hRPI hT hsel
  have hmem : x t ∈ feasibleRegion f σ c b cf bf T := by
    induction t with
    | zero =>
      simpa [x] using hx₀
    | succ t ih =>
      change nonlinearStep f E (x t) (rmpcFeedbackInput (sel (x t))) (w t) ∈
        feasibleRegion f σ c b cf bf T
      exact hinv.step_mem ih (hw t)
  have hcand := hsel (x t) hmem
  exact ⟨hmem, hcand, hcand.toLiteral.state_rmpcFeedbackInput_mem hT⟩

/-- Closed-loop recursive feasibility and robust constraint satisfaction from initial feasibility:
if the nominal-anchored RMPC optimization problem is feasible at $x_0$, there exists a receding-
horizon state-feedback law $\kappa(x) = v_0(x) + \psi_0^{\mathrm{u}}(x)$ induced by feasible RMPC
candidates such that for all disturbance realizations $w_t \in \mathcal{B}^{n_{\mathrm{x}}}$ and
all $t \in \mathbb{N}$, the closed-loop state remains in `feasibleRegion` and satisfies
$(x_t, \kappa(x_t)) \in \mathcal{C}$. -/
theorem recursive_feasibility {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    {Kf : Matrix (Fin nu) (Fin nx) ℝ} {T : ℕ}
    (hsys : IsWellPosedSystem f E)
    (hadm : IsAdmissibleConstraintSet c b)
    (hXf : IsOriginInteriorTerminalSet cf bf)
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    (hRPI : IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf)
    (hT : 0 < T)
    {x₀ : Fin nx → ℝ}
    (hfeas₀ : ∃ cand₀, IsAnchoredNominalRMPCFeasible f σ c b cf bf T x₀ cand₀) :
    ∃ (κ : (Fin nx → ℝ) → (Fin nu → ℝ)) (sel : (Fin nx → ℝ) → RMPCCandidate nx nu),
      (∀ x, κ x = rmpcFeedbackInput (sel x)) ∧
      (∀ x ∈ feasibleRegion f σ c b cf bf T,
        IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (sel x)) ∧
      ∀ w : ℕ → Fin nx → ℝ, (∀ t, w t ∈ unitInfBall nx) → ∀ t : ℕ,
        closedLoopRollout f E x₀ (fun _ ↦ κ) w t ∈ feasibleRegion f σ c b cf bf T ∧
        (closedLoopRollout f E x₀ (fun _ ↦ κ) w t,
          κ (closedLoopRollout f E x₀ (fun _ ↦ κ) w t)) ∈ constraintPolytope c b := by
  classical
  let defaultCand : RMPCCandidate nx nu :=
    { z := 0, v := 0, ψx := 0, ψu := 0, Φx := 0, Φu := 0, τ := 0 }
  let sel : (Fin nx → ℝ) → RMPCCandidate nx nu :=
    fun x ↦ if hx : x ∈ feasibleRegion f σ c b cf bf T then hx.choose else defaultCand
  have hsel : ∀ x ∈ feasibleRegion f σ c b cf bf T,
      IsAnchoredNominalRMPCFeasible f σ c b cf bf T x (sel x) := by
    intro x hx
    simp only [sel, hx, ↓reduceDIte]
    exact hx.choose_spec
  refine ⟨fun x ↦ rmpcFeedbackInput (sel x), sel, fun _ ↦ rfl, hsel, fun w hw t ↦ ?_⟩
  have hstep := recursive_feasibility_of_selector hsys hadm hXf hσ hRPI hT hsel
    (mem_feasibleRegion_iff.mpr hfeas₀) hw t
  exact ⟨hstep.1, hstep.2.2⟩

end MainRecursiveFeasibility

/-! ## Counterexample to Unanchored Literal RMPC Recursive Feasibility -/

section ErratumCounterexample

private noncomputable def erratumF (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 262144 : ℝ) * (p.1 0) ^ 3 + (9 / 4 : ℝ) * p.1 0 + p.2 0

private noncomputable def erratumE₀ : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 16 : ℝ)

private noncomputable def erratumE (_ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 1) (Fin 1) ℝ :=
  erratumE₀

private def erratumC : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)
  | 0 => Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  | 1 => Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  | 2 => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  | 3 => Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)

private def erratumB : Fin 4 → ℝ := fun _ ↦ -1

private def erratumCf : Fin 2 → Fin 1 → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ -1

private noncomputable def erratumBf : Fin 2 → ℝ := fun _ ↦ -(3 / 8 : ℝ)

private noncomputable def erratumKf : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -(9 / 4 : ℝ)

private noncomputable abbrev erratumSigma :
    (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  lagrangeOverbound erratumF erratumE (constraintPolytope erratumC erratumB)

private def erratumX0 : Fin 1 → ℝ := fun _ ↦ 1

private noncomputable def erratumCand0 : RMPCCandidate 1 1 where
  z
    | 0 => fun _ ↦ (64 : ℝ)
    | _ + 1 => 0
  v
    | 0 => fun _ ↦ (-145 : ℝ)
    | _ + 1 => 0
  ψx
    | 0 => fun _ ↦ (-63 : ℝ)
    | _ + 1 => 0
  ψu
    | 0 => fun _ ↦ (9261 / 64 : ℝ)
    | _ + 1 => 0
  Φx
    | 1, 0 => Matrix.diagonal (erratumSigma (fun _ ↦ (64 : ℝ)) (fun _ ↦ (-145 : ℝ)) (145 : ℝ))
    | _, _ => 0
  Φu := 0
  τ := fun _ ↦ (145 : ℝ)

private lemma mem_erratumC_iff (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    p ∈ constraintPolytope erratumC erratumB ↔ |p.1 0| ≤ 1 ∧ |p.2 0| ≤ 1 := by
  rw [mem_constraintPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [erratumC, erratumB, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3
    rw [abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩ i
    rw [abs_le] at h1 h2
    fin_cases i <;>
      simp [erratumC, erratumB, dotProduct, Fintype.sum_sum_type] <;>
      linarith

private lemma mem_erratumXf_iff (x : Fin 1 → ℝ) :
    x ∈ terminalPolytope erratumCf erratumBf ↔ |x 0| ≤ (3 / 8 : ℝ) := by
  rw [mem_terminalPolytope_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [erratumCf, erratumBf, dotProduct, Fin.sum_univ_one] at h0 h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro h i
    rw [abs_le] at h
    fin_cases i <;> simp [erratumCf, erratumBf, dotProduct] <;> linarith

private noncomputable def erratumProjX : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))

private noncomputable def erratumProjU : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))

private lemma hasFDerivAt_erratumStep0 (w : Fin 1 → ℝ) (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep erratumF erratumE q.1 q.2 w 0)
      (((3 / 262144 : ℝ) * (y.1 0) ^ 2 + (9 / 4 : ℝ)) • erratumProjX + erratumProjU) y := by
  have hx0 : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0) erratumProjX y :=
    erratumProjX.hasFDerivAt
  have hu0 : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.2 0) erratumProjU y :=
    erratumProjU.hasFDerivAt
  have hsq : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ q.1 0 * q.1 0)
      (y.1 0 • erratumProjX + y.1 0 • erratumProjX) y := hx0.mul hx0
  have hcub := hsq.mul hx0
  have hnom := ((hcub.const_mul (1 / 262144 : ℝ)).add (hx0.const_mul (9 / 4 : ℝ))).add hu0
  have hconst := hnom.add (hasFDerivAt_const ((erratumE₀ *ᵥ w) 0) y)
  have heq : (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep erratumF erratumE q.1 q.2 w 0) =
      fun q ↦ ((1 / 262144 : ℝ) * ((q.1 0 * q.1 0) * q.1 0) + (9 / 4 : ℝ) * q.1 0 + q.2 0) +
        (erratumE₀ *ᵥ w) 0 := by
    ext q
    rw [nonlinearStep_apply]
    simp only [erratumF, erratumE]
    ring
  rw [heq]
  convert hconst using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

private lemma erratumF_fderiv (z v dx du : Fin 1 → ℝ) :
    fderiv ℝ erratumF (z, v) (dx, du) =
      fun _ ↦ ((3 / 262144 : ℝ) * (z 0) ^ 2 + (9 / 4 : ℝ)) * dx 0 + du 0 := by
  have hhas : HasFDerivAt erratumF
      (ContinuousLinearMap.pi fun _ ↦
        ((3 / 262144 : ℝ) * (z 0) ^ 2 + (9 / 4 : ℝ)) • erratumProjX + erratumProjU) (z, v) := by
    rw [hasFDerivAt_pi]
    intro i
    rw [Fin.fin_one_eq_zero i]
    simpa only [nonlinearStep_zero_disturbance] using hasFDerivAt_erratumStep0 0 (z, v)
  rw [hhas.fderiv]
  ext _
  simp [erratumProjX, erratumProjU, smul_eq_mul]

private lemma erratum_stepHessianForm (ξ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (w : Fin 1 → ℝ)
    (h : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    stepHessianForm erratumF erratumE 0 ξ w h =
      (3 / 131072 : ℝ) * ξ.1 0 * (h.1 0) ^ 2 := by
  rw [stepHessianForm_def]
  have hf1 : fderiv ℝ
        (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ nonlinearStep erratumF erratumE q.1 q.2 w 0) =
      fun y ↦ ((3 / 262144 : ℝ) * (erratumProjX y * erratumProjX y) + (9 / 4 : ℝ)) •
        erratumProjX + erratumProjU := by
    funext y
    rw [(hasFDerivAt_erratumStep0 w y).fderiv]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [erratumProjX, sq]
  rw [hf1]
  have hx0 : HasFDerivAt erratumProjX erratumProjX ξ := erratumProjX.hasFDerivAt
  have hcoef : HasFDerivAt
      (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (3 / 262144 : ℝ) * (erratumProjX y * erratumProjX y) + (9 / 4 : ℝ))
      (((3 / 131072 : ℝ) * ξ.1 0) • erratumProjX) ξ := by
    convert ((hx0.mul hx0).const_mul (3 / 262144 : ℝ)).add (hasFDerivAt_const (9 / 4 : ℝ) ξ)
      using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change (3 / 131072 * ξ.1 0) * p.1 0 = (3 / 262144) * (ξ.1 0 * p.1 0 + ξ.1 0 * p.1 0) + 0
    ring
  have hf2 : HasFDerivAt
      (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        ((3 / 262144 : ℝ) * (erratumProjX y * erratumProjX y) + (9 / 4 : ℝ)) •
          erratumProjX + erratumProjU)
      ((((3 / 131072 : ℝ) * ξ.1 0) • erratumProjX).smulRight erratumProjX + 0) ξ :=
    (hcoef.smul_const erratumProjX).add (hasFDerivAt_const erratumProjU ξ)
  rw [hf2.fderiv]
  change ((3 / 131072 * ξ.1 0) * h.1 0) * h.1 0 + 0 = (3 / 131072 : ℝ) * ξ.1 0 * (h.1 0) ^ 2
  ring

private lemma erratumSigma_bounds (z v : Fin 1 → ℝ) (τ : ℝ) :
    0 ≤ erratumSigma z v τ 0 ∧
      erratumSigma z v τ 0 ≤ (3 / 262144 : ℝ) * τ ^ 2 + (1 / 16 : ℝ) := by
  have hadm0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ constraintPolytope erratumC erratumB := by
    rw [mem_erratumC_iff]; simp
  have hcurv_le : curvatureBound erratumF erratumE (constraintPolytope erratumC erratumB) 0 ≤
      (3 / 262144 : ℝ) := by
    rw [curvatureBound_def]
    have hsup : sSup {r : ℝ | ∃ ξ ∈ constraintPolytope erratumC erratumB, ∃ w ∈ unitInfBall 1,
        ∃ h : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖h‖ ≤ 1 ∧
          r = |stepHessianForm erratumF erratumE 0 ξ w h|} ≤ (3 / 131072 : ℝ) := by
      refine csSup_le ⟨|stepHessianForm erratumF erratumE 0 (0, 0) 0 0|,
        ⟨(0, 0), hadm0, 0, zero_mem_unitInfBall 1, 0, by simp, rfl⟩⟩ ?_
      rintro _ ⟨ξ, hξ, w, _, h, hh, rfl⟩
      have hξ0 : |ξ.1 0| ≤ 1 := ((mem_erratumC_iff ξ).mp hξ).1
      have hh0 : |h.1 0| ≤ 1 := by
        have h1 : |h.1 0| ≤ ‖h.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h.1 0
        exact h1.trans ((le_max_left ‖h.1‖ ‖h.2‖).trans hh)
      have hsq : (h.1 0) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h.1 0)) hh0 2
      rw [erratum_stepHessianForm, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 131072), abs_of_nonneg (sq_nonneg (h.1 0))]
      nlinarith [abs_nonneg (ξ.1 0), sq_nonneg (h.1 0)]
    linarith
  have hrow : (∑ j : Fin 1, |erratumE (z, v) 0 j|) = (1 / 16 : ℝ) := by
    simp [erratumE, erratumE₀]
  rw [erratumSigma, lagrangeOverbound_apply, hrow]
  have hcurv_nn := curvatureBound_nonneg erratumF erratumE (constraintPolytope erratumC erratumB) 0
  exact ⟨by positivity, by nlinarith [sq_nonneg τ]⟩

private lemma erratum_standing :
    IsWellPosedSystem erratumF erratumE ∧
    IsAdmissibleConstraintSet erratumC erratumB ∧
    IsOriginInteriorTerminalSet erratumCf erratumBf ∧
    IsUncertainLinearizationBound erratumF erratumE
      (constraintPolytope erratumC erratumB) erratumSigma ∧
    IsTerminalRPISet erratumF erratumSigma erratumC erratumB
      (terminalPolytope erratumCf erratumBf) erratumKf := by
  have hwell : IsWellPosedSystem erratumF erratumE := by
    refine ⟨?_, by ext _; simp [erratumF], continuous_const, fun _ _ ↦ ?_⟩
    · refine contDiff_pi.mpr fun _ ↦ ?_
      have hx0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
      have hu0 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd
      exact ((contDiff_const.mul (hx0.pow 3)).add (contDiff_const.mul hx0)).add hu0
    · simp only [erratumE, erratumE₀, Matrix.det_fin_one, Matrix.of_apply]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hadm : IsAdmissibleConstraintSet erratumC erratumB := by
    refine ⟨?_, ?_⟩
    · have hEq : constraintPolytope erratumC erratumB = Metric.closedBall (0, 0) 1 := by
        ext p
        rw [mem_erratumC_iff, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
          pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
        simp [Real.norm_eq_abs]
      rw [hEq]; exact isCompact_closedBall _ _
    · rw [zero_mem_constraintPolytope_iff]; intro _; norm_num [erratumB]
  have hXf_int : IsOriginInteriorTerminalSet erratumCf erratumBf := by
    rw [isOriginInteriorTerminalSet_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨3 / 8, by norm_num, fun x hx ↦ ?_⟩
    rw [mem_erratumXf_iff]
    have hnorm : ‖x‖ < (3 / 8 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
    exact h0.trans hnorm.le
  have hσ : IsUncertainLinearizationBound erratumF erratumE
      (constraintPolytope erratumC erratumB) erratumSigma :=
    isUncertainLinearizationBound_lagrangeOverbound_of_const (E₀ := erratumE₀)
      hwell.contDiff_f hadm.isCompact (convex_constraintPolytope erratumC erratumB)
  have hAcl : closedLoopTerminalMat erratumF erratumKf = 0 := by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    have hmv := congrFun (closedLoopTerminalMat_mulVec erratumF erratumKf (Pi.single 0 1)) 0
    have hmul : (closedLoopTerminalMat erratumF erratumKf *ᵥ Pi.single 0 1) 0 =
        closedLoopTerminalMat erratumF erratumKf 0 0 := by simp [mulVec, dotProduct]
    rw [hmul, ltvStep_eq_fderiv, erratumF_fderiv] at hmv
    simp only [Pi.zero_apply, Pi.single_eq_same, mulVec, dotProduct, Fin.sum_univ_one,
      erratumKf, Matrix.of_apply, Matrix.zero_apply] at hmv ⊢
    linarith
  have hrpi : IsTerminalRPISet erratumF erratumSigma erratumC erratumB
      (terminalPolytope erratumCf erratumBf) erratumKf := by
    rw [isTerminalRPISet_def]
    have hrad_bdd : ∀ y ∈ terminalPolytope erratumCf erratumBf,
        ‖(y, erratumKf *ᵥ y)‖ ≤ 1 := by
      intro y hy
      have hy0 : |y 0| ≤ (3 / 8 : ℝ) := (mem_erratumXf_iff y).mp hy
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]; linarith
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; rw [Fin.fin_one_eq_zero k, Real.norm_eq_abs]
        simp only [mulVec, dotProduct, Fin.sum_univ_one, erratumKf, Matrix.of_apply]
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    constructor
    · intro x _ d hd
      rw [mem_erratumXf_iff, hAcl, Matrix.zero_mulVec, zero_add, terminalSigma_def]
      have hrad_le : terminalRadius (terminalPolytope erratumCf erratumBf) erratumKf ≤ 1 := by
        rw [terminalRadius_def]
        refine csSup_le ⟨‖((0 : Fin 1 → ℝ), erratumKf *ᵥ 0)‖, ⟨0, hXf_int.zero_mem, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy
      have hrad_nn : 0 ≤ terminalRadius (terminalPolytope erratumCf erratumBf) erratumKf := by
        rw [terminalRadius_def]
        refine le_csSup ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hrad_bdd y hy⟩
          ⟨0, hXf_int.zero_mem, by simp⟩
      obtain ⟨hsig_nn, hsig_le⟩ :=
        erratumSigma_bounds 0 0 (terminalRadius (terminalPolytope erratumCf erratumBf) erratumKf)
      have hsq : (terminalRadius (terminalPolytope erratumCf erratumBf) erratumKf) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ hrad_nn hrad_le 2
      have hd0 : |d 0| ≤ 1 := mem_unitInfBall_iff.mp hd 0
      simp only [mulVec_diagonal]
      rw [abs_mul, abs_of_nonneg hsig_nn]
      nlinarith
    · intro x hx y hy
      rw [mem_erratumC_iff]
      have hx0 := (mem_erratumXf_iff x).mp hx
      have hy0 := (mem_erratumXf_iff y).mp hy
      refine ⟨by linarith, ?_⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_one, erratumKf, Matrix.of_apply]
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      linarith
  exact ⟨hwell, hadm, hXf_int, hσ, hrpi⟩

private lemma erratumCand0_literalFeasible :
    IsLiteralRMPCFeasible erratumF erratumSigma erratumC erratumB
      erratumCf erratumBf 1 erratumX0 erratumCand0 := by
  rw [isLiteralRMPCFeasible_def]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNominalTrajectory_def]
    intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    ext _; simp [erratumCand0, erratumF]; norm_num
  · ext _; simp [erratumCand0, erratumX0]; norm_num
  · intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    rfl
  · intro j _ k hjk hk; omega
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    ext _; rw [ltvStep_eq_fderiv, erratumF_fderiv]
    simp [erratumCand0]; norm_num
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    rw [← forall_mem_constraintPolytope_iff_tightened]; intro p hp
    rw [mem_jointTube_iff] at hp; rcases hp with ⟨_, _, hp1, hp2⟩
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hp1 hp2
    rw [mem_erratumC_iff, hp1, hp2]
    simp [erratumCand0]; norm_num
  · rw [← forall_mem_terminalPolytope_iff_tightened]; intro x hx
    rw [mem_stateTube_iff] at hx; rcases hx with ⟨d, hd, rfl⟩
    rw [mem_erratumXf_iff]
    have hd0 : |d 0 0| ≤ 1 := mem_unitInfBall_iff.mp (hd 0 zero_lt_one) 0
    obtain ⟨hsig_nn, hsig_le⟩ :=
      erratumSigma_bounds (fun _ ↦ (64 : ℝ)) (fun _ ↦ (-145 : ℝ)) (145 : ℝ)
    simp only [erratumCand0, Finset.range_one, Finset.sum_singleton, zero_add, Pi.add_apply,
      Pi.zero_apply, mulVec_diagonal]
    rw [abs_mul, abs_of_nonneg hsig_nn]
    nlinarith
  · intro k hk; have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    rw [concatTubeInfNorm_zero, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg (by norm_num [erratumCand0])]
      intro _; simp [erratumCand0]; norm_num
    · rw [pi_norm_le_iff_of_nonneg (by norm_num [erratumCand0])]
      intro _; simp [erratumCand0]; norm_num

/-- Counterexample showing that literal unanchored RMPC feasibility (`IsLiteralRMPCFeasible`)
with the Lagrange Hessian overbound `σ := lagrangeOverbound f E (constraintPolytope c b)` does
not guarantee one-step recursive feasibility even when `IsWellPosedSystem`,
`IsAdmissibleConstraintSet`, `IsOriginInteriorTerminalSet`, `IsUncertainLinearizationBound`, and
`IsTerminalRPISet` all hold: an off-polytope nominal point $(z_0, v_0) \notin \mathcal{C}$ makes
`IsLiteralRMPCFeasible` satisfiable at $x_0 = 1$ with horizon $T = 1$, yet for every literally
feasible candidate at $x_0$, disturbance $w_0 = 1 \in \mathcal{B}^1$ drives the state outside
$\mathcal{C}$ where no literally feasible candidate exists. -/
theorem erratum_literal_rmpc_not_recursively_feasible :
    ∃ (f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)) (b : Fin 4 → ℝ)
      (cf : Fin 2 → Fin 1 → ℝ) (bf : Fin 2 → ℝ)
      (Kf : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Fin 1 → ℝ),
      let σ := lagrangeOverbound f E (constraintPolytope c b)
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      IsOriginInteriorTerminalSet cf bf ∧
      IsUncertainLinearizationBound f E (constraintPolytope c b) σ ∧
      IsTerminalRPISet f σ c b (terminalPolytope cf bf) Kf ∧
      (∃ cand₀, IsLiteralRMPCFeasible f σ c b cf bf 1 x₀ cand₀) ∧
      (∀ cand₀, IsLiteralRMPCFeasible f σ c b cf bf 1 x₀ cand₀ →
        ∃ w₀ ∈ unitInfBall 1,
          ¬ ∃ cand₁, IsLiteralRMPCFeasible f σ c b cf bf 1
            (nonlinearStep f E x₀ (rmpcFeedbackInput cand₀) w₀) cand₁) := by
  obtain ⟨hwell, hadm, hXf_int, hσ, hrpi⟩ := erratum_standing
  refine ⟨erratumF, erratumE, erratumC, erratumB, erratumCf, erratumBf, erratumKf, erratumX0,
    hwell, hadm, hXf_int, hσ, hrpi, ⟨erratumCand0, erratumCand0_literalFeasible⟩, ?_⟩
  intro cand₀ hcand₀
  let w₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hw₀ : w₀ ∈ unitInfBall 1 := by rw [mem_unitInfBall_iff]; intro _; simp [w₀]
  refine ⟨w₀, hw₀, ?_⟩
  rintro ⟨cand₁, hcand₁⟩
  have hu₀ : |(rmpcFeedbackInput cand₀) 0| ≤ 1 :=
    ((mem_erratumC_iff _).mp (hcand₀.state_rmpcFeedbackInput_mem zero_lt_one)).2
  have hx₁ : |nonlinearStep erratumF erratumE erratumX0 (rmpcFeedbackInput cand₀) w₀ 0| ≤ 1 :=
    ((mem_erratumC_iff _).mp (hcand₁.state_rmpcFeedbackInput_mem zero_lt_one)).1
  rw [abs_le] at hu₀ hx₁
  have hstep_val :
      nonlinearStep erratumF erratumE erratumX0 (rmpcFeedbackInput cand₀) w₀ 0 =
        (606209 / 262144 : ℝ) + (rmpcFeedbackInput cand₀) 0 := by
    rw [nonlinearStep_apply]
    simp only [erratumF, erratumE, erratumE₀, erratumX0, w₀, mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply]
    ring
  linarith [hu₀.1, hx₁.2, hstep_val]

end ErratumCounterexample

end Papers.arxiv_2509_18760
