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

public import Papers.arxiv_2509_18760.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Disturbance-Feedback Reachable Sets (Proposition 1) and Linearization Error Discrepancies

Formalization of Proposition 1 (`prop:slp`, Eqs. 16–19), causal equivalence between affine
error feedback and closed-loop disturbance feedback, robust constraint satisfaction over the
prediction horizon, and Lean counterexamples documenting the two Section III-A linearization-bound
source discrepancies for *Guaranteed Robust Nonlinear MPC via Disturbance Feedback*
(`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.IsDisturbanceFeedbackLoop`,
  `Papers.arxiv_2509_18760.isDisturbanceFeedbackLoop_def`: closed-loop nonlinear rollout
  predicate driven by the disturbance-feedback policy
  $u_k = v_k + \psi_k^{\mathrm{u}} + \sum_{j<k} \Phi_{k,j}^{\mathrm{u}} d_j$,
  with realized nonlinear mismatch sequence $d_j \in \mathcal{B}^{n_{\mathrm{x}}}$.
- `Papers.arxiv_2509_18760.slp_tube_representation`,
  `Papers.arxiv_2509_18760.exists_disturbanceFeedbackLoop`: exact finite-horizon
  disturbance-feedback reachability theorems, showing by induction on $k \le T$ that if
  $(z_k, v_k) \in \mathcal{C}$, the joint tubes lie in $\mathcal{C}$, and
  $\|[\Phi_{(k)}, \psi_k]\|_\infty \le \tau_k$, then $d_j \in \mathcal{B}^{n_{\mathrm{x}}}$,
  $x_k \in \mathcal{R}_{\mathrm{x}}(z_k, \psi_k^{\mathrm{x}}, \Phi_{(k)}^{\mathrm{x}})$,
  $u_k \in \mathcal{R}_{\mathrm{u}}(v_k, \psi_k^{\mathrm{u}}, \Phi_{(k)}^{\mathrm{u}})$,
  and $(x_k, u_k) \in \mathcal{R}_{x,u}(k)$.
- `Papers.arxiv_2509_18760.affineErrorFeedback_eq_disturbanceFeedback`,
  `Papers.arxiv_2509_18760.exists_affineErrorFeedback_gains_of_isUnit`,
  `Papers.arxiv_2509_18760.slp_reachable_sets_of_affineErrorFeedback`,
  `Papers.arxiv_2509_18760.forall_slp_reachable_sets_of_affineErrorFeedback`: causal equivalence
  extending disturbance-feedback reachability to every closed-loop trajectory under an affine
  causal error-feedback controller
  $u_k = v_k + \psi_k^{\mathrm{u}} + \sum_{j<k} K_{k,j} (\Delta x_j - \psi_j^{\mathrm{x}})$
  whenever $\Phi_{k,j}^{\mathrm{u}}$ matches the closed-loop impulse gains
  ($\Phi_{k,j}^{\mathrm{u}} = \sum_{m=j+1}^{k-1} K_{k,m}\Phi_{m,j}^{\mathrm{x}}$), with
  unconditional existence of $K_{k,j}$ from $\Phi^{\mathrm{x}}_{j+1,j} = \mathrm{diag}(\sigma_j)$
  when $\Phi^{\mathrm{x}}_{j+1,j}$ is invertible, and the closed-loop causal representation
  $u_k = v_k + \psi_k^{\mathrm{u}} + \sum_{j<k} \Phi_{k,j}^{\mathrm{u}} d_j$.
- `Papers.arxiv_2509_18760.IsAnchoredNominalRMPCFeasible.closedLoop_constraints_and_terminal`:
  horizon constraint satisfaction $(x_k, u_k) \in \mathcal{C}$ for every $k < T$ and terminal
  inclusion $x_T \in \mathcal{X}_{\mathrm{f}}$ under an anchored feasible RMPC solution.
- `Papers.arxiv_2509_18760.erratum_eq_LTV_uncertain_literal_insufficient` and
  `Papers.arxiv_2509_18760.erratum_rem_def_stateDependent_E_counterexample`: genuine
  well-posed counterexamples showing that literal `IsLiteralLinearizationBound` fails to control
  nonzero disturbances $E(x, u) w$ and that the Lagrange curvature formula
  $\tau^2 \mu_i + \|e_i^\top E(z, v)\|_1$ can underestimate the true uncertain mismatch when
  $E(x, u)$ varies with $(x, u)$.

## Source correspondence

- §III-A:
  `IsDisturbanceFeedbackLoop`, `slp_tube_representation`, `exists_disturbanceFeedbackLoop`,
  `affineErrorFeedback_eq_disturbanceFeedback`, `exists_affineErrorFeedback_gains_of_isUnit`,
  `slp_reachable_sets_of_affineErrorFeedback`,
  `forall_slp_reachable_sets_of_affineErrorFeedback`,
  `IsAnchoredNominalRMPCFeasible.closedLoop_constraints_and_terminal`.
- §III-A: `erratum_eq_LTV_uncertain_literal_insufficient`,
  `erratum_rem_def_stateDependent_E_counterexample`.

## Formalization Notes

- Discrepancy 1: `erratum_eq_LTV_uncertain_literal_insufficient`
  constructs a well-posed linear system ($f = 0$, $E \equiv I_1$, $\sigma \equiv 0$) satisfying
  `IsLiteralLinearizationBound` for which `IsUncertainLinearizationBound` fails at $w = 1$.
- Discrepancy 2: `erratum_rem_def_stateDependent_E_counterexample`
  constructs a well-posed $C^2$ system ($f = 0$, $E(x, u) = \begin{bmatrix} 1 + (x_0 + 1)^2
  \end{bmatrix}$) on $\mathcal{C} = [-1/2, 1/2]^2$ for which `lagrangeOverbound` (Remark 1) gives
  $\sigma(0, 0, 1/2) \le (1/2)^2 \cdot 1 + 2 = 9/4$ (with $\mu_0 \le 1$ and $|E(0, 0)| = 2$),
  while the actual uncertain mismatch at $x = 1/2, u = 0, w = 1, \tau = 1/2$ is $13/4 > 9/4$.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2509_18760

/-! ## §III-A Closed-Loop Disturbance-Feedback Rollout & Proposition 1 -/

section DisturbanceFeedbackReachability

/-- Closed-loop trajectory relation driven by the causal disturbance-feedback policy
$u_k = v_k + \psi_k^{\mathrm{u}} + \sum_{j=0}^{k-1} \Phi_{k,j}^{\mathrm{u}}\,d_j$, where the
realized mismatch $d_k \in \mathcal{B}^{n_{\mathrm{x}}}$ satisfies
$\mathrm{diag}(\sigma(z_k, v_k, \tau_k))\,d_k =
f(x_k, u_k) + E(x_k, u_k)\,w_k - (f(z_k, v_k) + \widehat{\Delta x}_k^+)$ for every $k < T$. -/
def IsDisturbanceFeedbackLoop {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (T : ℕ) (x₀ : Fin nx → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψu : ℕ → Fin nu → ℝ)
    (Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (τ : ℕ → ℝ) (w : ℕ → Fin nx → ℝ)
    (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (d : ℕ → Fin nx → ℝ) : Prop :=
  x 0 = x₀ ∧
  (∀ k < T, u k = v k + ψu k + ∑ j ∈ Finset.range k, Φu k j *ᵥ d j) ∧
  (∀ k < T, x (k + 1) = nonlinearStep f E (x k) (u k) (w k)) ∧
  (∀ k < T, d k ∈ unitInfBall nx ∧
    Matrix.diagonal (σ (z k) (v k) (τ k)) *ᵥ d k =
      x (k + 1) - (f (z k, v k) + ltvStep f (z k) (v k) (x k - z k) (u k - v k)))

theorem isDisturbanceFeedbackLoop_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ))
    (T : ℕ) (x₀ : Fin nx → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψu : ℕ → Fin nu → ℝ)
    (Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (τ : ℕ → ℝ) (w : ℕ → Fin nx → ℝ)
    (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (d : ℕ → Fin nx → ℝ) :
    IsDisturbanceFeedbackLoop f E σ T x₀ z v ψu Φu τ w x u d ↔
      x 0 = x₀ ∧
      (∀ k < T, u k = v k + ψu k + ∑ j ∈ Finset.range k, Φu k j *ᵥ d j) ∧
      (∀ k < T, x (k + 1) = nonlinearStep f E (x k) (u k) (w k)) ∧
      (∀ k < T, d k ∈ unitInfBall nx ∧
        Matrix.diagonal (σ (z k) (v k) (τ k)) *ᵥ d k =
          x (k + 1) - (f (z k, v k) + ltvStep f (z k) (v k) (x k - z k) (u k - v k))) :=
  Iff.rfl

/-- Given a nominal trajectory $(z, v)$, auxiliary LTV trajectory
$(\psi^{\mathrm{x}}, \psi^{\mathrm{u}})$, and closed-loop response blocks
$(\Phi^{\mathrm{x}}, \Phi^{\mathrm{u}})$ satisfying the LTV tube propagation recurrence, any
closed-loop trajectory $(x, u, d)$ satisfying `IsDisturbanceFeedbackLoop` admits the exact state
representation $x_k = z_k + \psi_k^{\mathrm{x}} + \sum_{j<k} \Phi_{k,j}^{\mathrm{x}}\,d_j$ for
every $k \le T$. -/
theorem slp_tube_representation {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {T : ℕ} {x₀ : Fin nx → ℝ}
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hnom : IsNominalTrajectory f T z v)
    {ψx : ℕ → Fin nx → ℝ} {ψu : ℕ → Fin nu → ℝ}
    (haux : IsLTVAuxTrajectory f T x₀ z v ψx ψu)
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {τ : ℕ → ℝ}
    (hdiag : ∀ j < T, Φx (j + 1) j = Matrix.diagonal (σ (z j) (v j) (τ j)))
    (hprop : ∀ j < T, ∀ k, j < k → k < T →
      Φx (k + 1) j = stateJacobian f (z k) (v k) * Φx k j +
        inputJacobian f (z k) (v k) * Φu k j)
    {w : ℕ → Fin nx → ℝ}
    {x : ℕ → Fin nx → ℝ} {u : ℕ → Fin nu → ℝ} {d : ℕ → Fin nx → ℝ}
    (hloop : IsDisturbanceFeedbackLoop f E σ T x₀ z v ψu Φu τ w x u d) :
    ∀ k ≤ T, x k = z k + ψx k + ∑ j ∈ Finset.range k, Φx k j *ᵥ d j := by
  intro k hk
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero, hloop.1, haux.1]
    abel
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    have ihk : x k = z k + ψx k + ∑ j ∈ Finset.range k, Φx k j *ᵥ d j := ih hkT.le
    have hdx_k : x k - z k = ψx k + ∑ j ∈ Finset.range k, Φx k j *ᵥ d j := by
      rw [ihk]
      abel
    have hdu_k : u k - v k = ψu k + ∑ j ∈ Finset.range k, Φu k j *ᵥ d j := by
      rw [hloop.2.1 k hkT]
      abel
    have hstep_x : x (k + 1) =
        f (z k, v k) + ltvStep f (z k) (v k) (x k - z k) (u k - v k) +
          Matrix.diagonal (σ (z k) (v k) (τ k)) *ᵥ d k := by
      have hm := (hloop.2.2.2 k hkT).2
      rw [hm]
      abel
    have hltv_lin : ltvStep f (z k) (v k) (x k - z k) (u k - v k) =
        ltvStep f (z k) (v k) (ψx k) (ψu k) +
          ∑ j ∈ Finset.range k,
            (stateJacobian f (z k) (v k) * Φx k j +
              inputJacobian f (z k) (v k) * Φu k j) *ᵥ d j := by
      rw [hdx_k, hdu_k, ltvStep_def, ltvStep_def, mulVec_add, mulVec_add,
        mulVec_sum, mulVec_sum]
      have hlin_sum :
          (∑ j ∈ Finset.range k,
              stateJacobian f (z k) (v k) *ᵥ (Φx k j *ᵥ d j)) +
            ∑ j ∈ Finset.range k,
              inputJacobian f (z k) (v k) *ᵥ (Φu k j *ᵥ d j) =
            ∑ j ∈ Finset.range k,
              (stateJacobian f (z k) (v k) * Φx k j +
                inputJacobian f (z k) (v k) * Φu k j) *ᵥ d j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
      rw [add_add_add_comm, hlin_sum]
    have hsum_succ :
        (∑ j ∈ Finset.range (k + 1), Φx (k + 1) j *ᵥ d j) =
          (∑ j ∈ Finset.range k,
            (stateJacobian f (z k) (v k) * Φx k j +
              inputJacobian f (z k) (v k) * Φu k j) *ᵥ d j) +
            Matrix.diagonal (σ (z k) (v k) (τ k)) *ᵥ d k := by
      rw [Finset.sum_range_succ, hdiag k hkT]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hprop j (Nat.lt_trans (Finset.mem_range.mp hj) hkT) k (Finset.mem_range.mp hj) hkT]
    rw [hstep_x, hnom.step hkT, haux.2 k hkT, hltv_lin, hsum_succ]
    abel

private lemma ltvStep_tube_sum {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z ψx : Fin nx → ℝ) (v ψu : Fin nu → ℝ)
    (Φx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Φu : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (d : ℕ → Fin nx → ℝ) (k : ℕ) :
    ltvStep f z v (ψx + ∑ j ∈ Finset.range k, Φx j *ᵥ d j)
        (ψu + ∑ j ∈ Finset.range k, Φu j *ᵥ d j) =
      ltvStep f z v ψx ψu +
        ∑ j ∈ Finset.range k,
          (stateJacobian f z v * Φx j + inputJacobian f z v * Φu j) *ᵥ d j := by
  rw [ltvStep_def, ltvStep_def, mulVec_add, mulVec_add, mulVec_sum, mulVec_sum]
  have hlin_sum :
      (∑ j ∈ Finset.range k, stateJacobian f z v *ᵥ (Φx j *ᵥ d j)) +
        ∑ j ∈ Finset.range k, inputJacobian f z v *ᵥ (Φu j *ᵥ d j) =
        ∑ j ∈ Finset.range k,
          (stateJacobian f z v * Φx j + inputJacobian f z v * Φu j) *ᵥ d j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [add_add_add_comm, hlin_sum]

private lemma exists_disturbanceFeedbackPrefix {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (hσ : IsUncertainLinearizationBound f E C σ)
    {T : ℕ} (x₀ : Fin nx → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hnom : IsNominalTrajectory f T z v)
    {ψx : ℕ → Fin nx → ℝ} {ψu : ℕ → Fin nu → ℝ}
    (haux : IsLTVAuxTrajectory f T x₀ z v ψx ψu)
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {τ : ℕ → ℝ}
    (hdiag : ∀ j < T, Φx (j + 1) j = Matrix.diagonal (σ (z j) (v j) (τ j)))
    (hprop : ∀ j < T, ∀ k, j < k → k < T →
      Φx (k + 1) j = stateJacobian f (z k) (v k) * Φx k j +
        inputJacobian f (z k) (v k) * Φu k j)
    (hnomC : ∀ k < T, (z k, v k) ∈ C)
    (htubeC : ∀ k < T,
      ∀ p ∈ jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k, p ∈ C)
    (hτ : ∀ k < T, concatTubeInfNorm (Φx k) (Φu k) (ψx k) (ψu k) k ≤ τ k)
    {w : ℕ → Fin nx → ℝ} (hw : ∀ k < T, w k ∈ unitInfBall nx)
    (m : ℕ) (hmT : m ≤ T) :
    ∃ (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (d : ℕ → Fin nx → ℝ),
      x 0 = x₀ ∧
      (∀ k < m, u k = v k + ψu k + ∑ j ∈ Finset.range k, Φu k j *ᵥ d j) ∧
      (∀ k < m, x (k + 1) = nonlinearStep f E (x k) (u k) (w k)) ∧
      (∀ k < m, d k ∈ unitInfBall nx ∧
        Matrix.diagonal (σ (z k) (v k) (τ k)) *ᵥ d k =
          x (k + 1) - (f (z k, v k) + ltvStep f (z k) (v k) (x k - z k) (u k - v k))) ∧
      (∀ k ≤ m, x k = z k + ψx k + ∑ j ∈ Finset.range k, Φx k j *ᵥ d j) := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ ↦ x₀, fun _ ↦ 0, fun _ ↦ 0, rfl,
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
      fun k hk ↦ ?_⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rw [Finset.range_zero, Finset.sum_empty, add_zero, haux.1]
    abel
  | succ m ih =>
    have hm_lt : m < T := hmT
    obtain ⟨x, u, d, hx0, hu_lt, hx_lt, hd_lt, hrep⟩ := ih (Nat.le_of_succ_le hmT)
    let um : Fin nu → ℝ := v m + ψu m + ∑ j ∈ Finset.range m, Φu m j *ᵥ d j
    let xm1 : Fin nx → ℝ := nonlinearStep f E (x m) um (w m)
    have hxm_rep : x m = z m + ψx m + ∑ j ∈ Finset.range m, Φx m j *ᵥ d j := hrep m le_rfl
    have hdm_ball : ∀ j < m, d j ∈ unitInfBall nx := fun j hj ↦ (hd_lt j hj).1
    have hpm_C : (x m, um) ∈ C :=
      htubeC m hm_lt _ (mem_jointTube_iff.mpr ⟨d, hdm_ball, hxm_rep, rfl⟩)
    have hdxm : x m - z m = ψx m + ∑ j ∈ Finset.range m, Φx m j *ᵥ d j := by rw [hxm_rep]; abel
    have hdum : um - v m = ψu m + ∑ j ∈ Finset.range m, Φu m j *ᵥ d j := by dsimp [um]; abel
    have hnorm_dev : ‖(x m - z m, um - v m)‖ ≤ τ m := by
      rw [hdxm, hdum]
      exact (norm_tubeDeviation_le_concatTubeInfNorm (Φx m) (Φu m) (ψx m) (ψu m) m hdm_ball).trans
        (hτ m hm_lt)
    obtain ⟨dm, hdm_mem, hdm_eq⟩ :=
      hσ.exists_mem_unitInfBall_diagonal_mulVec hpm_C (hnomC m hm_lt) (hw m hm_lt) hnorm_dev
    let x' : ℕ → Fin nx → ℝ := fun k ↦ if k = m + 1 then xm1 else x k
    let u' : ℕ → Fin nu → ℝ := fun k ↦ if k = m then um else u k
    let d' : ℕ → Fin nx → ℝ := fun k ↦ if k = m then dm else d k
    have hx'_le : ∀ k ≤ m, x' k = x k :=
      fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le hk))
    have hu'_lt : ∀ k < m, u' k = u k :=
      fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hk)
    have hd'_lt : ∀ k < m, d' k = d k :=
      fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hk)
    refine ⟨x', u', d', ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx'_le 0 (Nat.zero_le m), hx0]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · rw [hu'_lt k hk_lt, hu_lt k hk_lt]
        exact congrArg _ (Finset.sum_congr rfl fun j hj ↦
          by rw [hd'_lt j (Nat.lt_trans (Finset.mem_range.mp hj) hk_lt)])
      · simp only [u', ↓reduceIte, um]
        exact congrArg _ (Finset.sum_congr rfl fun j hj ↦
          by rw [hd'_lt j (Finset.mem_range.mp hj)])
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · rw [hx'_le (k + 1) hk_lt, hx'_le k hk_lt.le, hu'_lt k hk_lt, hx_lt k hk_lt]
      · simp only [x', ↓reduceIte, hx'_le k le_rfl, u', xm1]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · rw [hd'_lt k hk_lt, hx'_le (k + 1) hk_lt, hx'_le k hk_lt.le, hu'_lt k hk_lt]
        exact hd_lt k hk_lt
      · simp only [d', ↓reduceIte, x', u', hx'_le k le_rfl]
        have hxm1_ne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
        simpa only [hxm1_ne, ↓reduceIte] using ⟨hdm_mem, hdm_eq⟩
    · intro k hk
      rcases Nat.lt_or_eq_of_le hk with hk_lt | rfl
      · have hk_le : k ≤ m := Nat.le_of_lt_succ hk_lt
        rw [hx'_le k hk_le, hrep k hk_le]
        exact congrArg _ (Finset.sum_congr rfl fun j hj ↦
          by rw [hd'_lt j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hk_le)])
      · have hsum_succ :
            (∑ j ∈ Finset.range (m + 1), Φx (m + 1) j *ᵥ d' j) =
              (∑ j ∈ Finset.range m,
                (stateJacobian f (z m) (v m) * Φx m j +
                  inputJacobian f (z m) (v m) * Φu m j) *ᵥ d j) +
                Matrix.diagonal (σ (z m) (v m) (τ m)) *ᵥ dm := by
          rw [Finset.sum_range_succ, hdiag m hm_lt]
          have hdm_ite : d' m = dm := by simp [d']
          change (∑ j ∈ Finset.range m, Φx (m + 1) j *ᵥ d' j) +
              Matrix.diagonal (σ (z m) (v m) (τ m)) *ᵥ d' m = _
          rw [hdm_ite]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hd'_lt j (Finset.mem_range.mp hj),
            hprop j (Nat.lt_trans (Finset.mem_range.mp hj) hm_lt) m (Finset.mem_range.mp hj) hm_lt]
        have hxm1_eq : xm1 =
            f (z m, v m) + ltvStep f (z m) (v m) (x m - z m) (um - v m) +
              Matrix.diagonal (σ (z m) (v m) (τ m)) *ᵥ dm := by
          rw [hdm_eq]; abel
        simp only [x', ↓reduceIte]
        rw [hxm1_eq, hdxm, hdum, ltvStep_tube_sum, hnom.step hm_lt, haux.2 m hm_lt, hsum_succ]
        abel

/-- Existence of a causal closed-loop trajectory `(x, u, d)` satisfying
`IsDisturbanceFeedbackLoop` under `IsUncertainLinearizationBound`, assuming
$(z_k, v_k) \in \mathcal{C}$, tube containment inside $\mathcal{C}$, and
$\|[\Phi_{(k)}, \psi_k]\|_\infty \le \tau_k$ for all $k < T$. -/
theorem exists_disturbanceFeedbackLoop {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (hσ : IsUncertainLinearizationBound f E C σ)
    {T : ℕ} (x₀ : Fin nx → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hnom : IsNominalTrajectory f T z v)
    {ψx : ℕ → Fin nx → ℝ} {ψu : ℕ → Fin nu → ℝ}
    (haux : IsLTVAuxTrajectory f T x₀ z v ψx ψu)
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {τ : ℕ → ℝ}
    (hdiag : ∀ j < T, Φx (j + 1) j = Matrix.diagonal (σ (z j) (v j) (τ j)))
    (hprop : ∀ j < T, ∀ k, j < k → k < T →
      Φx (k + 1) j = stateJacobian f (z k) (v k) * Φx k j +
        inputJacobian f (z k) (v k) * Φu k j)
    (hnomC : ∀ k < T, (z k, v k) ∈ C)
    (htubeC : ∀ k < T,
      ∀ p ∈ jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k, p ∈ C)
    (hτ : ∀ k < T, concatTubeInfNorm (Φx k) (Φu k) (ψx k) (ψu k) k ≤ τ k)
    {w : ℕ → Fin nx → ℝ} (hw : ∀ k < T, w k ∈ unitInfBall nx) :
    ∃ (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (d : ℕ → Fin nx → ℝ),
      IsDisturbanceFeedbackLoop f E σ T x₀ z v ψu Φu τ w x u d ∧
      (∀ k ≤ T, x k ∈ stateTube (z k) (ψx k) (Φx k) k) ∧
      (∀ k < T, u k ∈ inputTube (v k) (ψu k) (Φu k) k) ∧
      (∀ k < T, (x k, u k) ∈ jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k) := by
  obtain ⟨x, u, d, hx0, hu_lt, hx_lt, hd_lt, hrep⟩ :=
    exists_disturbanceFeedbackPrefix hσ x₀ hnom haux hdiag hprop hnomC htubeC hτ hw T le_rfl
  refine ⟨x, u, d, ⟨hx0, hu_lt, hx_lt, hd_lt⟩, ?_, ?_, ?_⟩
  · intro k hk
    rw [mem_stateTube_iff]
    exact ⟨d, fun j hj ↦ (hd_lt j (Nat.lt_of_lt_of_le hj hk)).1, hrep k hk⟩
  · intro k hk
    rw [mem_inputTube_iff]
    exact ⟨d, fun j hj ↦ (hd_lt j (Nat.lt_trans hj hk)).1, hu_lt k hk⟩
  · intro k hk
    rw [mem_jointTube_iff]
    exact ⟨d, fun j hj ↦ (hd_lt j (Nat.lt_trans hj hk)).1, hrep k hk.le, hu_lt k hk⟩

/-- Causal equivalence between disturbance feedback and affine error feedback: whenever the
feedback gains $K_{k,j}$ satisfy
$\Phi_{k,j}^{\mathrm{u}} = \sum_{m=j+1}^{k-1} K_{k,m}\,\Phi_{m,j}^{\mathrm{x}}$ and
$\Phi^{\mathrm{x}}$ satisfies $\Delta x_m = \psi_m^{\mathrm{x}} + \sum_{j<m} \Phi_{m,j}^{\mathrm{x}}
d_j$ for all $m < k$, the affine error-feedback control law
`affineErrorFeedback v ψx ψu K (fun m ↦ x m - z m) k` coincides with
$v_k + \psi_k^{\mathrm{u}} + \sum_{j<k} \Phi_{k,j}^{\mathrm{u}}\,d_j$. -/
theorem affineErrorFeedback_eq_disturbanceFeedback {nx nu : ℕ}
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    {ψx : ℕ → Fin nx → ℝ} {ψu : ℕ → Fin nu → ℝ}
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {x : ℕ → Fin nx → ℝ} {d : ℕ → Fin nx → ℝ} {k : ℕ}
    (hrep : ∀ m < k, x m = z m + ψx m + ∑ j ∈ Finset.range m, Φx m j *ᵥ d j)
    (hK : ∀ j < k,
      Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j) :
    affineErrorFeedback v ψx ψu K (fun m ↦ x m - z m) k =
      v k + ψu k + ∑ j ∈ Finset.range k, Φu k j *ᵥ d j := by
  rw [affineErrorFeedback_def]
  congr 1
  have hdx : ∀ m ∈ Finset.range k,
      x m - z m - ψx m = ∑ j ∈ Finset.range m, Φx m j *ᵥ d j := by
    intro m hm
    rw [hrep m (Finset.mem_range.mp hm)]
    abel
  calc
    ∑ m ∈ Finset.range k, K k m *ᵥ (x m - z m - ψx m)
      = ∑ m ∈ Finset.range k, K k m *ᵥ (∑ j ∈ Finset.range m, Φx m j *ᵥ d j) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hdx m hm]
    _ = ∑ m ∈ Finset.range k, ∑ j ∈ Finset.range m, (K k m * Φx m j) *ᵥ d j := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mulVec_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mulVec_mulVec]
    _ = ∑ m ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (if j < m then (K k m * Φx m j) *ᵥ d j else 0) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_lt : m < k := Finset.mem_range.mp hm
          rw [← Finset.sum_filter]
          have hflt : (Finset.range k).filter (fun j ↦ j < m) = Finset.range m := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hflt]
    _ = ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range k,
          (if j < m then (K k m * Φx m j) *ᵥ d j else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range k,
          (∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j) *ᵥ d j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [sum_mulVec, ← Finset.sum_filter]
          have hflt : (Finset.range k).filter (fun m ↦ j < m) = Finset.Ico (j + 1) k := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          rw [hflt]
    _ = ∑ j ∈ Finset.range k, Φu k j *ᵥ d j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hK j (Finset.mem_range.mp hj)]

/-- Explicit construction of causal affine error-feedback gains $K_{k,j}$ from any response blocks
$(\Phi^{\mathrm{x}}, \Phi^{\mathrm{u}})$ when $\Phi_{j+1,j}^{\mathrm{x}}$ is pointwise invertible
(for instance when $\sigma(z_j, v_j, \tau_j) > 0$ componentwise): back-substituting
$K_{k,j+1} =
  \bigl(\Phi_{k,j}^{\mathrm{u}} - \sum_{m=j+2}^{k-1} K_{k,m}\,\Phi_{m,j}^{\mathrm{x}}\bigr)
  (\Phi_{j+1,j}^{\mathrm{x}})^{-1}$ from $j = k - 2$ down to $0$ yields
$\Phi_{k,j}^{\mathrm{u}} = \sum_{m=j+1}^{k-1} K_{k,m}\,\Phi_{m,j}^{\mathrm{x}}$ for all $j < k$
whenever $\Phi_{k,k-1}^{\mathrm{u}} = 0$. -/
theorem exists_affineErrorFeedback_gains_of_isUnit {nx nu : ℕ}
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {T : ℕ}
    (hunit : ∀ j < T, IsUnit (Φx (j + 1) j).det)
    (htop : ∀ k < T, 0 < k → Φu k (k - 1) = 0) :
    ∃ K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ,
      ∀ k < T, ∀ j < k,
        Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j := by
  classical
  have hk_exists : ∀ k < T, ∃ Kk : ℕ → Matrix (Fin nu) (Fin nx) ℝ,
      ∀ j < k, Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, Kk m * Φx m j := by
    intro k hkT
    have hgap : ∀ d ≤ k, ∃ Kk : ℕ → Matrix (Fin nu) (Fin nx) ℝ,
        ∀ j < k, k - d ≤ j →
          Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, Kk m * Φx m j := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨fun _ ↦ 0, fun j hj hle ↦ ?_⟩
        rw [Nat.sub_zero] at hle
        exact absurd hle (Nat.not_le_of_gt hj)
      | succ d ih =>
        intro hd
        obtain ⟨Kk, hKk⟩ := ih (Nat.le_of_succ_le hd)
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · refine ⟨Kk, fun j hj hle ↦ ?_⟩
          have hjk : j = k - 1 := by omega
          have hk1 : k - 1 + 1 = k := by omega
          rw [hjk, hk1, Finset.Ico_self, Finset.sum_empty]
          exact htop k hkT (by omega)
        · let j₀ : ℕ := k - (d + 1)
          have hj₀_def : j₀ = k - (d + 1) := rfl
          have hj₀_lt_k : j₀ + 1 < k := by omega
          have hj₀_T : j₀ < T := by omega
          let invBlock : Matrix (Fin nx) (Fin nx) ℝ := (Φx (j₀ + 1) j₀)⁻¹
          let tailSum : Matrix (Fin nu) (Fin nx) ℝ :=
            ∑ m ∈ Finset.Ico (j₀ + 2) k, Kk m * Φx m j₀
          let newGain : Matrix (Fin nu) (Fin nx) ℝ := (Φu k j₀ - tailSum) * invBlock
          let Kk' : ℕ → Matrix (Fin nu) (Fin nx) ℝ :=
            fun m ↦ if m = j₀ + 1 then newGain else Kk m
          refine ⟨Kk', fun j hj hle ↦ ?_⟩
          rcases eq_or_lt_of_le hle with hjeq | hjlt
          · have hjj₀ : j = j₀ := hjeq.symm
            rw [hjj₀]
            have hsplit :
                Finset.Ico (j₀ + 1) k = insert (j₀ + 1) (Finset.Ico (j₀ + 2) k) := by
              ext m
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            have hnot : j₀ + 1 ∉ Finset.Ico (j₀ + 2) k := by
              simp [Finset.mem_Ico]
            rw [hsplit, Finset.sum_insert hnot]
            have htail :
                ∑ m ∈ Finset.Ico (j₀ + 2) k, Kk' m * Φx m j₀ = tailSum := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm1 : j₀ + 2 ≤ m := (Finset.mem_Ico.mp hm).1
              have hne : m ≠ j₀ + 1 := by omega
              simp [Kk', hne]
            rw [htail]
            simp only [Kk', ↓reduceIte, newGain, invBlock]
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hunit j₀ hj₀_T),
              Matrix.mul_one, sub_add_cancel]
          · have hge : k - d ≤ j := by omega
            rw [hKk j hj hge]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm1 : j + 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have hne : m ≠ j₀ + 1 := by omega
            simp [Kk', hne]
    obtain ⟨Kk, hKk⟩ := hgap k le_rfl
    exact ⟨Kk, fun j hj ↦ hKk j hj (by rw [Nat.sub_self]; exact Nat.zero_le j)⟩
  let K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ := fun k ↦
    if hk : k < T then (hk_exists k hk).choose else fun _ ↦ 0
  refine ⟨K, fun k hk j hj ↦ ?_⟩
  have hspec := (hk_exists k hk).choose_spec j hj
  rw [hspec]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [K]
  split_ifs
  rfl

/-- Reachable-tube containment for any causal affine error-feedback controller
`affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j)` whose impulse response
`Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j` satisfies the LTV tube propagation and
tightening conditions: there exists a closed-loop nonlinear trajectory `x` satisfying
`x k ∈ stateTube`, `u k ∈ inputTube`, and `(x k, u k) ∈ jointTube`. -/
theorem slp_reachable_sets_of_affineErrorFeedback {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (hσ : IsUncertainLinearizationBound f E C σ)
    {T : ℕ} (x₀ : Fin nx → ℝ)
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hnom : IsNominalTrajectory f T z v)
    {ψx : ℕ → Fin nx → ℝ} {ψu : ℕ → Fin nu → ℝ}
    (haux : IsLTVAuxTrajectory f T x₀ z v ψx ψu)
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {τ : ℕ → ℝ}
    (hdiag : ∀ j < T, Φx (j + 1) j = Matrix.diagonal (σ (z j) (v j) (τ j)))
    (hprop : ∀ j < T, ∀ k, j < k → k < T →
      Φx (k + 1) j = stateJacobian f (z k) (v k) * Φx k j +
        inputJacobian f (z k) (v k) * Φu k j)
    (hK : ∀ k < T, ∀ j < k, Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j)
    (hnomC : ∀ k < T, (z k, v k) ∈ C)
    (htubeC : ∀ k < T,
      ∀ p ∈ jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k, p ∈ C)
    (hτ : ∀ k < T, concatTubeInfNorm (Φx k) (Φu k) (ψx k) (ψu k) k ≤ τ k)
    {w : ℕ → Fin nx → ℝ} (hw : ∀ k < T, w k ∈ unitInfBall nx) :
    ∃ x : ℕ → Fin nx → ℝ,
      x 0 = x₀ ∧
      (∀ k < T, x (k + 1) =
        nonlinearStep f E (x k) (affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k) (w k)) ∧
      (∀ k ≤ T, x k ∈ stateTube (z k) (ψx k) (Φx k) k) ∧
      (∀ k < T, affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k ∈
        inputTube (v k) (ψu k) (Φu k) k) ∧
      (∀ k < T, (x k, affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k) ∈
        jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k) := by
  obtain ⟨x, u, d, hloop, hstate, hinput, hjoint⟩ :=
    exists_disturbanceFeedbackLoop hσ x₀ hnom haux hdiag hprop hnomC htubeC hτ hw
  have hrep := slp_tube_representation hnom haux hdiag hprop hloop
  have hu_eq : ∀ k < T, u k = affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k := by
    intro k hk
    rw [hloop.2.1 k hk]
    exact (affineErrorFeedback_eq_disturbanceFeedback
      (fun m hm ↦ hrep m (Nat.lt_trans hm hk).le) (hK k hk)).symm
  refine ⟨x, hloop.1, ?_, hstate, ?_, ?_⟩
  · intro k hk
    rw [← hu_eq k hk]
    exact hloop.2.2.1 k hk
  · intro k hk
    rw [← hu_eq k hk]
    exact hinput k hk
  · intro k hk
    rw [← hu_eq k hk]
    exact hjoint k hk

/-- Universal closed-loop reachable-tube containment for any causal affine error-feedback
controller `affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j)` whose impulse response
`Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j` satisfies the LTV tube propagation and
tightening conditions: every closed-loop nonlinear trajectory `x` starting at `x₀` satisfies
`x k ∈ stateTube`, `u k ∈ inputTube`, and `(x k, u k) ∈ jointTube`. -/
theorem forall_slp_reachable_sets_of_affineErrorFeedback {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (hσ : IsUncertainLinearizationBound f E C σ)
    {T : ℕ} {x₀ : Fin nx → ℝ}
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (hnom : IsNominalTrajectory f T z v)
    {ψx : ℕ → Fin nx → ℝ} {ψu : ℕ → Fin nu → ℝ}
    (haux : IsLTVAuxTrajectory f T x₀ z v ψx ψu)
    {Φx : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φu : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    {τ : ℕ → ℝ}
    (hdiag : ∀ j < T, Φx (j + 1) j = Matrix.diagonal (σ (z j) (v j) (τ j)))
    (hprop : ∀ j < T, ∀ k, j < k → k < T →
      Φx (k + 1) j = stateJacobian f (z k) (v k) * Φx k j +
        inputJacobian f (z k) (v k) * Φu k j)
    (hK : ∀ k < T, ∀ j < k, Φu k j = ∑ m ∈ Finset.Ico (j + 1) k, K k m * Φx m j)
    (hnomC : ∀ k < T, (z k, v k) ∈ C)
    (htubeC : ∀ k < T,
      ∀ p ∈ jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k, p ∈ C)
    (hτ : ∀ k < T, concatTubeInfNorm (Φx k) (Φu k) (ψx k) (ψu k) k ≤ τ k)
    {w : ℕ → Fin nx → ℝ} (hw : ∀ k < T, w k ∈ unitInfBall nx)
    {x : ℕ → Fin nx → ℝ} (hx0 : x 0 = x₀)
    (hstep : ∀ k < T, x (k + 1) =
      nonlinearStep f E (x k) (affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k) (w k)) :
    (∀ k ≤ T, x k ∈ stateTube (z k) (ψx k) (Φx k) k) ∧
    (∀ k < T, affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k ∈
      inputTube (v k) (ψu k) (Φu k) k) ∧
    (∀ k < T, (x k, affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k) ∈
      jointTube (z k) (ψx k) (v k) (ψu k) (Φx k) (Φu k) k) := by
  obtain ⟨x_wit, hx_wit0, hx_wit_step, hstate, hinput, hjoint⟩ :=
    slp_reachable_sets_of_affineErrorFeedback hσ x₀ hnom haux hdiag hprop hK hnomC htubeC hτ hw
  have hfb_congr : ∀ k, (∀ j < k, x j = x_wit j) →
      affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k =
        affineErrorFeedback v ψx ψu K (fun j ↦ x_wit j - z j) k := by
    intro k hprev
    rw [affineErrorFeedback_def, affineErrorFeedback_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hprev j (Finset.mem_range.mp hj)]
  have heq : ∀ k ≤ T, ∀ m ≤ k, x m = x_wit m := by
    intro k
    induction k with
    | zero =>
      intro _ m hm
      rw [Nat.le_zero.mp hm, hx0, hx_wit0]
    | succ k ih =>
      intro hk1 m hm
      have hk : k < T := Nat.lt_of_succ_le hk1
      have ihk : ∀ j ≤ k, x j = x_wit j := ih hk.le
      rcases Nat.of_le_succ hm with hmk | rfl
      · exact ihk m hmk
      · rw [hstep k hk, hx_wit_step k hk, ihk k le_rfl, hfb_congr k fun j hj ↦ ihk j hj.le]
  have hx_eq : ∀ k ≤ T, x k = x_wit k := fun k hk ↦ heq k hk k le_rfl
  have hu_eq : ∀ k < T,
      affineErrorFeedback v ψx ψu K (fun j ↦ x j - z j) k =
        affineErrorFeedback v ψx ψu K (fun j ↦ x_wit j - z j) k :=
    fun k hk ↦ hfb_congr k fun j hj ↦ hx_eq j (Nat.lt_trans hj hk).le
  refine ⟨fun k hk ↦ hx_eq k hk ▸ hstate k hk,
    fun k hk ↦ hu_eq k hk ▸ hinput k hk,
    fun k hk ↦ ?_⟩
  rw [hx_eq k hk.le, hu_eq k hk]
  exact hjoint k hk

/-- Horizon robust constraint satisfaction: if `cand` is feasible for
`IsAnchoredNominalRMPCFeasible` at state `x₀`, then for any admissible disturbance sequence `w`
there exists a closed-loop trajectory `(x, u, d)` satisfying `IsDisturbanceFeedbackLoop`, the
state-input constraints `(x k, u k) ∈ constraintPolytope c b` for all `k < T`, and terminal set
inclusion `x T ∈ terminalPolytope cf bf`. -/
theorem IsAnchoredNominalRMPCFeasible.closedLoop_constraints_and_terminal {nx nu nc nf : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    {c : Fin nc → (Fin nx ⊕ Fin nu → ℝ)} {b : Fin nc → ℝ}
    {cf : Fin nf → Fin nx → ℝ} {bf : Fin nf → ℝ}
    (hσ : IsUncertainLinearizationBound f E (constraintPolytope c b) σ)
    {T : ℕ} {x₀ : Fin nx → ℝ} {cand : RMPCCandidate nx nu}
    (hfeas : IsAnchoredNominalRMPCFeasible f σ c b cf bf T x₀ cand)
    {w : ℕ → Fin nx → ℝ} (hw : ∀ k < T, w k ∈ unitInfBall nx) :
    ∃ (x : ℕ → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (d : ℕ → Fin nx → ℝ),
      IsDisturbanceFeedbackLoop f E σ T x₀ cand.z cand.v cand.ψu
        cand.Φu cand.τ w x u d ∧
      (∀ k < T, (x k, u k) ∈ constraintPolytope c b) ∧
      x T ∈ terminalPolytope cf bf := by
  have hlit := hfeas.toLiteral
  obtain ⟨x, u, d, hloop, hstate, _, hjoint⟩ :=
    exists_disturbanceFeedbackLoop hσ x₀ hlit.1
      ⟨hlit.2.1, hlit.2.2.2.2.2.1⟩ hlit.2.2.2.1 hlit.2.2.2.2.1
      hfeas.2 (fun k hk ↦ hlit.jointTube_subset_constraintPolytope hk)
      hlit.2.2.2.2.2.2.2.2 hw
  refine ⟨x, u, d, hloop, ?_, ?_⟩
  · intro k hk
    exact hlit.jointTube_subset_constraintPolytope hk _ (hjoint k hk)
  · have hT := hstate T le_rfl
    rw [hlit.2.2.1] at hT
    exact hlit.stateTube_terminal_subset _ hT

end DisturbanceFeedbackReachability

/-! ## Source Discrepancy Counterexamples (Section III-A) -/

section SectionIIIAErrata

/-- Well-posed $1$-state, $1$-input linear counterexample $f(x, u) = 0$, $E(x, u) = I_1$ on the
compact polytope $\mathcal{C} = [-1, 1] \times [-1, 1]$ with error overbound $\sigma \equiv 0$:
$(f, \mathcal{C}, \sigma)$ satisfies the disturbance-free bound
`IsLiteralLinearizationBound f C σ` ($|0 + 0 - 0| \le 0$), yet fails
`IsUncertainLinearizationBound` at $x = z = 0$, $u = v = 0$, $w_0 = 1 \in \mathcal{B}^1$
($|0 + 0 - (0 + 1 \cdot 1)| = 1 > 0$) and exhibits explicit horizon-$1$ state-tube escape
$x_1 = 1 \notin \mathcal{R}_{\mathrm{x}}(z_1, \psi_1^{\mathrm{x}}, \Phi_{(1)}^{\mathrm{x}}) = \{0\}$
despite satisfying all nominal, auxiliary LTV, diagonal initialization, tube-norm, and polytopic
tube-inclusion hypotheses. -/
theorem erratum_eq_LTV_uncertain_literal_insufficient :
    ∃ (f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)) (b : Fin 4 → ℝ)
      (σ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)),
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      IsLiteralLinearizationBound f (constraintPolytope c b) σ ∧
      ¬ IsUncertainLinearizationBound f E (constraintPolytope c b) σ ∧
      ∃ (x₀ : Fin 1 → ℝ) (z : ℕ → Fin 1 → ℝ) (v : ℕ → Fin 1 → ℝ)
        (ψx : ℕ → Fin 1 → ℝ) (ψu : ℕ → Fin 1 → ℝ)
        (Φx : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ) (Φu : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ)
        (K : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ) (τ : ℕ → ℝ) (w₀ : Fin 1 → ℝ),
        IsNominalTrajectory f 1 z v ∧
        IsLTVAuxTrajectory f 1 x₀ z v ψx ψu ∧
        Φx 1 0 = Matrix.diagonal (σ (z 0) (v 0) (τ 0)) ∧
        concatTubeInfNorm (Φx 0) (Φu 0) (ψx 0) (ψu 0) 0 ≤ τ 0 ∧
        (z 0, v 0) ∈ constraintPolytope c b ∧
        jointTube (z 0) (ψx 0) (v 0) (ψu 0) (Φx 0) (Φu 0) 0 ⊆ constraintPolytope c b ∧
        w₀ ∈ unitInfBall 1 ∧
        nonlinearStep f E x₀ (affineErrorFeedback v ψx ψu K (fun j ↦ x₀ - z j) 0) w₀ ∉
          stateTube (z 1) (ψx 1) (Φx 1) 1 := by
  let f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)
    | 0 => Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    | 1 => Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
    | 2 => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    | 3 => Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
  let b : Fin 4 → ℝ := fun _ ↦ -1
  let σ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  have hwell : IsWellPosedSystem f E := by
    refine ⟨contDiff_const, rfl, continuous_const, fun _ _ ↦ ?_⟩
    simp [E]
  have hadm : IsAdmissibleConstraintSet c b := by
    have hmem : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
        p ∈ constraintPolytope c b ↔ |p.1 0| ≤ 1 ∧ |p.2 0| ≤ 1 := by
      intro p
      rw [mem_constraintPolytope_iff]
      constructor
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
        simp only [c, b, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3
        rw [abs_le, abs_le]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨h1, h2⟩ i
        rw [abs_le] at h1 h2
        fin_cases i <;> simp [c, b, dotProduct, Fintype.sum_sum_type] <;> linarith
    refine ⟨?_, ?_⟩
    · have hEq : constraintPolytope c b = Metric.closedBall (0, 0) 1 := by
        ext p
        rw [hmem, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
          pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
        simp [Real.norm_eq_abs]
      rw [hEq]
      exact isCompact_closedBall _ _
    · rw [zero_mem_constraintPolytope_iff]
      intro i
      norm_num [b]
  have hlit : IsLiteralLinearizationBound f (constraintPolytope c b) σ := by
    intro x u z v τ _ _ _ i
    have hfderiv : fderiv ℝ f (z, v) = 0 :=
      (hasFDerivAt_const (0 : Fin 1 → ℝ) (z, v)).fderiv
    have hltv : ltvStep f z v (x - z) (u - v) = 0 := by rw [ltvStep_eq_fderiv, hfderiv]; rfl
    rw [hltv]; simp [f, σ]
  have hw1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ unitInfBall 1 := by
    rw [mem_unitInfBall_iff]; intro _; norm_num
  have hnot : ¬ IsUncertainLinearizationBound f E (constraintPolytope c b) σ := by
    intro hunc
    have hi := hunc 0 0 0 0 (fun _ ↦ 1) 0 hadm.zero_mem hadm.zero_mem hw1 (by simp) 0
    have hfderiv : fderiv ℝ f (0, 0) = 0 :=
      (hasFDerivAt_const (0 : Fin 1 → ℝ) (0, 0)).fderiv
    have hltv : ltvStep f 0 0 (0 - 0) (0 - 0) = 0 := by rw [ltvStep_eq_fderiv, hfderiv]; rfl
    rw [vecAbs_apply, hltv, Pi.sub_apply, Pi.add_apply, nonlinearStep_apply] at hi
    simp only [f, E, σ, Pi.zero_apply, zero_add, one_mulVec] at hi
    norm_num at hi
  refine ⟨f, E, c, b, σ, hwell, hadm, hlit, hnot,
    0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ 1, ?_, ?_, ?_, ?_, hadm.zero_mem, ?_, hw1, ?_⟩
  · intro _ _; rfl
  · exact ⟨by simp, fun _ _ ↦ by simp [ltvStep_def]⟩
  · ext i j; simp [σ]
  · simp
  · intro p hp
    rw [mem_jointTube_iff] at hp
    rcases hp with ⟨_, _, hp1, hp2⟩
    have hp0 : p = (0, 0) := Prod.ext (by simpa using hp1) (by simpa using hp2)
    rw [hp0]
    exact hadm.zero_mem
  · intro hmem
    rw [mem_stateTube_iff] at hmem
    rcases hmem with ⟨d, _, hd_eq⟩
    have h0 := congr_fun hd_eq 0
    simp [f, E] at h0

private noncomputable def stateDepErratumF :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun _ ↦ 0

private noncomputable def stateDepErratumE
    (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 + (p.1 0 + 1) ^ 2

private def stateDepErratumC : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)
  | 0 => Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  | 1 => Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  | 2 => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  | 3 => Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)

private noncomputable def stateDepErratumB : Fin 4 → ℝ := fun _ ↦ -(1 / 2 : ℝ)

private lemma stateDepErratum_stepHessianForm
    (ξ : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (w' : Fin 1 → ℝ)
    (h : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    stepHessianForm stateDepErratumF stateDepErratumE 0 ξ w' h =
      2 * w' 0 * (h.1 0) ^ 2 := by
  have hstep_eq :
      (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          nonlinearStep stateDepErratumF stateDepErratumE y.1 y.2 w' 0) =
        fun y ↦ w' 0 * (1 + (y.1 0 + 1) ^ 2) := by
    ext y
    rw [nonlinearStep_apply]
    simp [stateDepErratumF, stateDepErratumE, mulVec, dotProduct, mul_comm]
  let px : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  have hpx_apply : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), px p = p.1 0 := fun _ ↦ rfl
  have h1 : fderiv ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        nonlinearStep stateDepErratumF stateDepErratumE y.1 y.2 w' 0) =
      fun y ↦ (2 * w' 0 * (y.1 0 + 1)) • px := by
    funext y
    rw [hstep_eq]
    have hpx : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0 + 1) px y := by
      simpa [px] using (px.hasFDerivAt).add_const (1 : ℝ)
    have hsq : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0 + 1) ^ 2)
        ((2 * (y.1 0 + 1)) • px) y := by
      have hpow : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0 + 1) ^ 2) =
          fun p ↦ (p.1 0 + 1) * (p.1 0 + 1) := by
        ext p; ring
      rw [hpow]
      have hm := hpx.mul hpx
      have heqL : ((y.1 0 + 1) • px + (y.1 0 + 1) • px) = (2 * (y.1 0 + 1)) • px := by
        ext p <;> (simp [smul_apply, smul_eq_mul]; ring)
      rwa [heqL] at hm
    have htot := (hsq.const_add (1 : ℝ)).const_mul (w' 0)
    have heqL2 : (w' 0 • ((2 * (y.1 0 + 1)) • px)) = (2 * w' 0 * (y.1 0 + 1)) • px := by
      ext p <;> (simp [smul_apply, smul_eq_mul]; ring)
    rw [htot.fderiv, heqL2]
  have h2 : fderiv ℝ (fderiv ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        nonlinearStep stateDepErratumF stateDepErratumE y.1 y.2 w' 0)) ξ =
      (2 * w' 0) • (px.smulRight px) := by
    rw [h1]
    have hpx : HasFDerivAt (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ 2 * w' 0 * (y.1 0 + 1))
        ((2 * w' 0) • px) ξ := by
      have hadd : HasFDerivAt (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0 + 1) px ξ :=
        (px.hasFDerivAt).add_const (1 : ℝ)
      simpa using hadd.const_mul (2 * w' 0)
    have hs := hpx.smul_const px
    have heqL3 : (((2 * w' 0) • px).smulRight px) = (2 * w' 0) • (px.smulRight px) := by
      refine ContinuousLinearMap.ext fun p ↦ ContinuousLinearMap.ext fun q ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    rw [← heqL3]
    exact hs.fderiv
  rw [stepHessianForm_def, h2]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hpx_apply]
  ring

private lemma stateDepErratum_curvatureBound_le
    (h0mem : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈
      constraintPolytope stateDepErratumC stateDepErratumB) :
    curvatureBound stateDepErratumF stateDepErratumE
      (constraintPolytope stateDepErratumC stateDepErratumB) 0 ≤ 1 := by
  rw [curvatureBound_def]
  have hsup_le :
      sSup {r : ℝ | ∃ ξ ∈ constraintPolytope stateDepErratumC stateDepErratumB,
        ∃ w' ∈ unitInfBall 1, ∃ h : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖h‖ ≤ 1 ∧
          r = |stepHessianForm stateDepErratumF stateDepErratumE 0 ξ w' h|} ≤ 2 := by
    refine csSup_le
      ⟨|stepHessianForm stateDepErratumF stateDepErratumE 0 (0, 0) 0 0|,
        ⟨(0, 0), h0mem, 0, zero_mem_unitInfBall 1, 0, by simp, rfl⟩⟩ ?_
    rintro _ ⟨ξ, _, w', hw', h, hh, rfl⟩
    rw [stateDepErratum_stepHessianForm, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hw'0 : |w' 0| ≤ 1 := mem_unitInfBall_iff.mp hw' 0
    have hh0 : |h.1 0| ≤ 1 := by
      have hle1 : |h.1 0| ≤ ‖h.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h.1 0
      exact hle1.trans ((le_max_left ‖h.1‖ ‖h.2‖).trans hh)
    have hsq : |(h.1 0) ^ 2| ≤ 1 := by
      rw [abs_pow]
      nlinarith [abs_nonneg (h.1 0)]
    nlinarith [abs_nonneg (w' 0), abs_nonneg ((h.1 0) ^ 2)]
  linarith

/-- Well-posed $1$-state, $1$-input counterexample $f(x, u) = 0$,
$E(x, u) = \begin{bmatrix} 1 + (x_0 + 1)^2 \end{bmatrix}$ on $\mathcal{C} = [-1/2, 1/2]^2$
(so $E(x, u) \ge 1 > 0$ everywhere): for $y \mapsto f(y) + E(y)\tilde w = [(1 + (x_0 + 1)^2)
\tilde w_0]$, the Hessian is $2\tilde w_0$, giving $\mu_0 \le 1$, so
`lagrangeOverbound f E C 0 0 (1 / 2)` is at most $(1/2)^2 \cdot 1 + |E(0, 0)_{0,0}| = 9/4$,
whereas at $x = 1/2, u = 0, z = 0, v = 0, w = 1 \in \mathcal{B}^1, \tau = 1/2$ the true
uncertain mismatch is $|0 + 0 - (0 + E(1/2, 0) \cdot 1)| = 13/4 > 9/4$. -/
theorem erratum_rem_def_stateDependent_E_counterexample :
    ∃ (f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (E : (Fin 1 → ℝ) × (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (c : Fin 4 → (Fin 1 ⊕ Fin 1 → ℝ)) (b : Fin 4 → ℝ),
      IsWellPosedSystem f E ∧
      IsAdmissibleConstraintSet c b ∧
      ¬ IsUncertainLinearizationBound f E (constraintPolytope c b)
          (lagrangeOverbound f E (constraintPolytope c b)) := by
  have hCmem : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      p ∈ constraintPolytope stateDepErratumC stateDepErratumB ↔
        |p.1 0| ≤ (1 / 2 : ℝ) ∧ |p.2 0| ≤ (1 / 2 : ℝ) := by
    intro p
    rw [mem_constraintPolytope_iff]
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp only [stateDepErratumC, stateDepErratumB, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr] at h0 h1 h2 h3
      rw [abs_le, abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨h1, h2⟩ i
      rw [abs_le] at h1 h2
      fin_cases i <;>
        simp [stateDepErratumC, stateDepErratumB, dotProduct, Fintype.sum_sum_type] <;>
        linarith
  have hwell : IsWellPosedSystem stateDepErratumF stateDepErratumE := by
    refine ⟨contDiff_const, rfl, ?_, fun _ _ ↦ ?_⟩
    · refine continuous_matrix fun _ _ ↦ ?_
      exact continuous_const.add
        ((((continuous_apply 0).comp continuous_fst).add continuous_const).pow 2)
    · simp only [stateDepErratumE, Matrix.det_fin_one, Matrix.of_apply]
      exact isUnit_iff_ne_zero.mpr (by positivity)
  have hadm : IsAdmissibleConstraintSet stateDepErratumC stateDepErratumB := by
    refine ⟨?_, ?_⟩
    · have hEq : constraintPolytope stateDepErratumC stateDepErratumB =
          Metric.closedBall (0, 0) (1 / 2 : ℝ) := by
        ext p
        rw [hCmem, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff,
          pi_norm_le_iff_of_nonneg (by norm_num), pi_norm_le_iff_of_nonneg (by norm_num)]
        simp [Real.norm_eq_abs]
      rw [hEq]
      exact isCompact_closedBall _ _
    · rw [zero_mem_constraintPolytope_iff]
      intro _; norm_num [stateDepErratumB]
  have hnot : ¬ IsUncertainLinearizationBound stateDepErratumF stateDepErratumE
      (constraintPolytope stateDepErratumC stateDepErratumB)
      (lagrangeOverbound stateDepErratumF stateDepErratumE
        (constraintPolytope stateDepErratumC stateDepErratumB)) := by
    intro hunc
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let w : Fin 1 → ℝ := fun _ ↦ 1
    have hxu : (x, (0 : Fin 1 → ℝ)) ∈ constraintPolytope stateDepErratumC stateDepErratumB := by
      rw [hCmem]; norm_num [x]
    have hw : w ∈ unitInfBall 1 := by rw [mem_unitInfBall_iff]; intro _; norm_num [w]
    have hτ : ‖(x - (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ) - 0)‖ ≤ (1 / 2 : ℝ) := by
      rw [Prod.norm_def, max_le_iff,
        pi_norm_le_iff_of_nonneg (by norm_num), pi_norm_le_iff_of_nonneg (by norm_num)]
      constructor <;> intro _ <;> norm_num [x]
    have hi := hunc x 0 0 0 w (1 / 2) hxu hadm.zero_mem hw hτ 0
    have hfderiv : fderiv ℝ stateDepErratumF (0, 0) = 0 :=
      (hasFDerivAt_const (0 : Fin 1 → ℝ) (0, 0)).fderiv
    have hltv : ltvStep stateDepErratumF 0 0 (x - 0) (0 - 0) = 0 := by
      rw [ltvStep_eq_fderiv, hfderiv]; rfl
    have hlhs :
        (vecAbs (stateDepErratumF (0, 0) + ltvStep stateDepErratumF 0 0 (x - 0) (0 - 0) -
          nonlinearStep stateDepErratumF stateDepErratumE x 0 w)) 0 = (13 / 4 : ℝ) := by
      rw [vecAbs_apply, hltv, Pi.sub_apply, Pi.add_apply, nonlinearStep_apply]
      simp [stateDepErratumF, stateDepErratumE, x, w, mulVec, dotProduct]
      norm_num
    have hcurv_le := stateDepErratum_curvatureBound_le hadm.zero_mem
    have hE0 : (∑ j : Fin 1, |stateDepErratumE (0, 0) 0 j|) = 2 := by
      simp [stateDepErratumE]; norm_num
    rw [hlhs, lagrangeOverbound_apply, hE0] at hi
    nlinarith
  exact ⟨stateDepErratumF, stateDepErratumE, stateDepErratumC, stateDepErratumB,
    hwell, hadm, hnot⟩

end SectionIIIAErrata

end Papers.arxiv_2509_18760
