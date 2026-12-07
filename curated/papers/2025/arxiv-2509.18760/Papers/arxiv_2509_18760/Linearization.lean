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

public import Papers.arxiv_2509_18760.Setup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Nominal Dynamics, Partial-Jacobian LTV Linearization, and Error Overbounds

Nominal trajectories, Fréchet partial Jacobians, literal and disturbance-inclusive LTV
linearization error bounds, Remark 1 Lagrange Hessian curvature overbounds, auxiliary LTV
trajectories, and causal affine error-feedback control laws for *Guaranteed Robust Nonlinear MPC
via Disturbance Feedback* (`arXiv:2509.18760v1`).

## Main declarations

- `Papers.arxiv_2509_18760.IsNominalTrajectory`, `Papers.arxiv_2509_18760.stateJacobian`,
  `Papers.arxiv_2509_18760.inputJacobian`, `Papers.arxiv_2509_18760.ltvStep`.
- `Papers.arxiv_2509_18760.IsLiteralLinearizationBound`,
  `Papers.arxiv_2509_18760.IsUncertainLinearizationBound`,
  `Papers.arxiv_2509_18760.stepHessianForm`, `Papers.arxiv_2509_18760.curvatureBound`,
  `Papers.arxiv_2509_18760.lagrangeOverbound`,
  `Papers.arxiv_2509_18760.isUncertainLinearizationBound_lagrangeOverbound_of_const`,
  `Papers.arxiv_2509_18760.isLiteralLinearizationBound_lagrangeOverbound`.
- `Papers.arxiv_2509_18760.IsLTVAuxTrajectory`,
  `Papers.arxiv_2509_18760.affineErrorFeedback`.

## Source correspondence

- §III-A Robust Reachable Sets:
  `IsNominalTrajectory`, `stateJacobian`, `inputJacobian`, `ltvStep`,
  `IsLiteralLinearizationBound`, `IsUncertainLinearizationBound`, `stepHessianForm`,
  `curvatureBound`, `lagrangeOverbound`, `IsLTVAuxTrajectory`, `affineErrorFeedback`.

## Formalization Notes

- In Assumption 1 (`\label{eq:LTV_uncertain}`, `arXiv:2509.18760v1`), the displayed inequality
  omits the additive disturbance term $E(x, u) w$; both `IsLiteralLinearizationBound` and
  `IsUncertainLinearizationBound` are formalized here.
- In Remark 1, $\sigma_i(z, v, \tau) = \tau^2 \mu_i +
  \|e_i^\top E(z, v)\|_1$ bounds the disturbance term at $(z, v)$ rather than $(x, u)$; we prove
  `isLiteralLinearizationBound_lagrangeOverbound` in general and
  `isUncertainLinearizationBound_lagrangeOverbound_of_const` when $E$ is constant on $\mathcal{C}$.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2509_18760

/-! ## §III-A Nominal Dynamics, Partial-Jacobian LTV Linearization, Assumption 1 & Remark 1 -/

section Linearization

/-- Nominal disturbance-free trajectory condition $z_{k+1} = f(z_k, v_k)$ for
$k = 0, \dots, T-1$. -/
def IsNominalTrajectory {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) (T : ℕ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : Prop :=
  ∀ k < T, z (k + 1) = f (z k, v k)

theorem IsNominalTrajectory.step {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)} {T : ℕ}
    {z : ℕ → Fin nx → ℝ} {v : ℕ → Fin nu → ℝ}
    (h : IsNominalTrajectory f T z v) {k : ℕ} (hk : k < T) :
    z (k + 1) = f (z k, v k) :=
  h k hk

/-- Partial state-Jacobian matrix $A(z, v) = \frac{\partial f}{\partial x}\big|_{(z, v)}$ defined
via the Fréchet derivative `fderiv ℝ f (z, v)`. -/
noncomputable def stateJacobian {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f (z, v) (Pi.single j 1, 0) i

theorem stateJacobian_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) :
    stateJacobian f z v = Matrix.of fun i j ↦ fderiv ℝ f (z, v) (Pi.single j 1, 0) i :=
  rfl

@[simp, grind =]
theorem stateJacobian_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (i j : Fin nx) :
    stateJacobian f z v i j = fderiv ℝ f (z, v) (Pi.single j 1, 0) i :=
  rfl

/-- Partial input-Jacobian matrix $B(z, v) = \frac{\partial f}{\partial u}\big|_{(z, v)}$ defined
via the Fréchet derivative `fderiv ℝ f (z, v)`. -/
noncomputable def inputJacobian {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) : Matrix (Fin nx) (Fin nu) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f (z, v) (0, Pi.single j 1) i

theorem inputJacobian_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) :
    inputJacobian f z v = Matrix.of fun i j ↦ fderiv ℝ f (z, v) (0, Pi.single j 1) i :=
  rfl

@[simp, grind =]
theorem inputJacobian_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (i : Fin nx) (j : Fin nu) :
    inputJacobian f z v i j = fderiv ℝ f (z, v) (0, Pi.single j 1) i :=
  rfl

/-- Linear time-varying (LTV) one-step deviation map
$\widehat{\Delta x}^+ = A(z, v)\,\Delta x + B(z, v)\,\Delta u$. -/
noncomputable def ltvStep {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ)
    (dx : Fin nx → ℝ) (du : Fin nu → ℝ) : Fin nx → ℝ :=
  stateJacobian f z v *ᵥ dx + inputJacobian f z v *ᵥ du

theorem ltvStep_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ)
    (dx : Fin nx → ℝ) (du : Fin nu → ℝ) :
    ltvStep f z v dx du = stateJacobian f z v *ᵥ dx + inputJacobian f z v *ᵥ du :=
  rfl

/-- Exact Fréchet decomposition: $A(z, v)\,\Delta x + B(z, v)\,\Delta u$ equals the Fréchet
derivative `fderiv ℝ f (z, v) (dx, du)`. -/
theorem stateJacobian_mulVec_add_inputJacobian_mulVec {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ)
    (dx : Fin nx → ℝ) (du : Fin nu → ℝ) :
    stateJacobian f z v *ᵥ dx + inputJacobian f z v *ᵥ du = fderiv ℝ f (z, v) (dx, du) := by
  let L := fderiv ℝ f (z, v)
  have hdx : dx = ∑ j : Fin nx, dx j • Pi.single j 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hdu : du = ∑ j : Fin nu, du j • Pi.single j 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hpair : (dx, du) =
      (∑ j : Fin nx, dx j • (Pi.single j (1 : ℝ), (0 : Fin nu → ℝ))) +
        ∑ j : Fin nu, du j • ((0 : Fin nx → ℝ), Pi.single j (1 : ℝ)) := by
    ext k
    · conv_lhs => rw [hdx]
      simp [Prod.fst_sum]
    · conv_lhs => rw [hdu]
      simp [Prod.snd_sum]
  ext i
  change (stateJacobian f z v *ᵥ dx) i + (inputJacobian f z v *ᵥ du) i = L (dx, du) i
  rw [hpair, map_add, map_sum, map_sum]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, stateJacobian_apply, inputJacobian_apply, L, mul_comm]

theorem ltvStep_eq_fderiv {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ)
    (dx : Fin nx → ℝ) (du : Fin nu → ℝ) :
    ltvStep f z v dx du = fderiv ℝ f (z, v) (dx, du) :=
  stateJacobian_mulVec_add_inputJacobian_mulVec f z v dx du

/-- Literal linearization error bound as printed without the additive disturbance term:
$|f(z, v) + \widehat{\Delta x}^+ - f(x, u)| \le \sigma(z, v, \tau)$ whenever $(x, u), (z, v) \in
\mathcal{C}$ and $\|(\Delta x, \Delta u)\|_\infty \le \tau$. -/
def IsLiteralLinearizationBound {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)) : Prop :=
  ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (z : Fin nx → ℝ) (v : Fin nu → ℝ) (τ : ℝ),
    (x, u) ∈ C → (z, v) ∈ C → ‖(x - z, u - v)‖ ≤ τ →
      vecAbs (f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) ≤ σ z v τ

/-- Uncertain-system linearization error bound including the additive disturbance $E(x, u) w$ for
all $w \in \mathcal{B}^{n_{\mathrm{x}}}$:
$|f(z, v) + \widehat{\Delta x}^+ - (f(x, u) + E(x, u) w)| \le \sigma(z, v, \tau)$. -/
def IsUncertainLinearizationBound {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)) : Prop :=
  ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (z : Fin nx → ℝ) (v : Fin nu → ℝ)
    (w : Fin nx → ℝ) (τ : ℝ),
    (x, u) ∈ C → (z, v) ∈ C → w ∈ unitInfBall nx → ‖(x - z, u - v)‖ ≤ τ →
      vecAbs (f (z, v) + ltvStep f z v (x - z) (u - v) - nonlinearStep f E x u w) ≤ σ z v τ

/-- Evaluating `IsUncertainLinearizationBound` at $w = 0 \in \mathcal{B}^{n_{\mathrm{x}}}$ yields
`IsLiteralLinearizationBound`. -/
theorem IsUncertainLinearizationBound.toLiteral {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (h : IsUncertainLinearizationBound f E C σ) :
    IsLiteralLinearizationBound f C σ := by
  intro x u z v τ hxu hzv hτ
  simpa using h x u z v 0 τ hxu hzv (zero_mem_unitInfBall nx) hτ

/-- Evaluating `IsUncertainLinearizationBound` at $(x, u) = (z, v)$ shows that every row $\ell_1$
norm of $E(z, v)$ is bounded by $\sigma_i(z, v, \tau)$ for all $\tau \ge 0$. -/
theorem IsUncertainLinearizationBound.row_l1_le_sigma {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (h : IsUncertainLinearizationBound f E C σ)
    {z : Fin nx → ℝ} {v : Fin nu → ℝ} (hzv : (z, v) ∈ C) {τ : ℝ} (hτ : 0 ≤ τ)
    (i : Fin nx) :
    (∑ j : Fin nx, |E (z, v) i j|) ≤ σ z v τ i := by
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_unitInfBall_dotProduct_eq_vecL1Norm (E (z, v) i)
  have hnorm : ‖(z - z, v - v)‖ ≤ τ := by simpa using hτ
  have hi := h z v z v w τ hzv hzv hw hnorm i
  have hltv : ltvStep f z v (z - z) (v - v) = 0 := by simp [ltvStep]
  have hsimp :
      |(f (z, v) + ltvStep f z v (z - z) (v - v) - nonlinearStep f E z v w) i| =
        |(E (z, v) *ᵥ w) i| := by
    rw [hltv, nonlinearStep_def]
    simp
  rw [vecAbs_apply, hsimp] at hi
  have hdot : (E (z, v) *ᵥ w) i = vecL1Norm (E (z, v) i) := hw_eq
  calc
    (∑ j : Fin nx, |E (z, v) i j|) = vecL1Norm (E (z, v) i) := rfl
    _ ≤ |vecL1Norm (E (z, v) i)| := le_abs_self _
    _ = |(E (z, v) *ᵥ w) i| := by rw [hdot]
    _ ≤ σ z v τ i := hi

theorem IsUncertainLinearizationBound.sigma_nonneg {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (h : IsUncertainLinearizationBound f E C σ)
    {z : Fin nx → ℝ} {v : Fin nu → ℝ} (hzv : (z, v) ∈ C) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ σ z v τ :=
  fun i ↦ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h.row_l1_le_sigma hzv hτ i)

/-- Under `IsUncertainLinearizationBound`, the one-step mismatch between the true uncertain step
and the LTV approximation around $(z, v)$ lies in
$\mathrm{diag}(\sigma(z, v, \tau))\,\mathcal{B}^{n_{\mathrm{x}}}$. -/
theorem IsUncertainLinearizationBound.exists_mem_unitInfBall_diagonal_mulVec {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    {σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)}
    (h : IsUncertainLinearizationBound f E C σ)
    {x z : Fin nx → ℝ} {u v : Fin nu → ℝ} {w : Fin nx → ℝ} {τ : ℝ}
    (hxu : (x, u) ∈ C) (hzv : (z, v) ∈ C) (hw : w ∈ unitInfBall nx)
    (hτ : ‖(x - z, u - v)‖ ≤ τ) :
    ∃ d ∈ unitInfBall nx,
      Matrix.diagonal (σ z v τ) *ᵥ d =
        nonlinearStep f E x u w - (f (z, v) + ltvStep f z v (x - z) (u - v)) := by
  apply exists_mem_unitInfBall_diagonal_mulVec_eq
  rw [vecAbs_sub_comm]
  exact h x u z v w τ hxu hzv hw hτ

/-- Second Fréchet quadratic form $h^\top H_i(\xi, \tilde w) h$ of the $i$-th component of
$y \mapsto f(y) + E(y)\,\tilde w$ evaluated at $\xi \in \mathbb{R}^{n_{\mathrm{x}}} \times
\mathbb{R}^{n_{\mathrm{u}}}$ in direction $h$. -/
noncomputable def stepHessianForm {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (i : Fin nx) (ξ : (Fin nx → ℝ) × (Fin nu → ℝ)) (w : Fin nx → ℝ)
    (h : (Fin nx → ℝ) × (Fin nu → ℝ)) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ nonlinearStep f E y.1 y.2 w i)) ξ h h

theorem stepHessianForm_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (i : Fin nx) (ξ : (Fin nx → ℝ) × (Fin nu → ℝ)) (w : Fin nx → ℝ)
    (h : (Fin nx → ℝ) × (Fin nu → ℝ)) :
    stepHessianForm f E i ξ w h =
      fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ nonlinearStep f E y.1 y.2 w i))
        ξ h h :=
  rfl

/-- Componentwise curvature bound
$\mu_i = \frac{1}{2} \sup_{\xi \in \mathcal{C},\, \tilde w \in \mathcal{B}^{n_{\mathrm{x}}},\,
\|h\|_\infty \le 1} |h^\top H_i(\xi, \tilde w) h|$. -/
noncomputable def curvatureBound {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))) (i : Fin nx) : ℝ :=
  (1 / 2 : ℝ) * sSup {r : ℝ | ∃ ξ ∈ C, ∃ w ∈ unitInfBall nx,
    ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧ r = |stepHessianForm f E i ξ w h|}

theorem curvatureBound_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))) (i : Fin nx) :
    curvatureBound f E C i =
      (1 / 2 : ℝ) * sSup {r : ℝ | ∃ ξ ∈ C, ∃ w ∈ unitInfBall nx,
        ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧ r = |stepHessianForm f E i ξ w h|} :=
  rfl

theorem curvatureBound_nonneg {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))) (i : Fin nx) :
    0 ≤ curvatureBound f E C i := by
  refine mul_nonneg (by positivity) ?_
  refine Real.sSup_nonneg ?_
  rintro r ⟨ξ, _, w, _, h, _, rfl⟩
  exact abs_nonneg _

/-- Lagrange linearization overbound
$\sigma_i(z, v, \tau) = \tau^2 \mu_i + \|e_i^\top E(z, v)\|_1$. -/
noncomputable def lagrangeOverbound {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (τ : ℝ) : Fin nx → ℝ :=
  fun i ↦ τ ^ 2 * curvatureBound f E C i + ∑ j : Fin nx, |E (z, v) i j|

theorem lagrangeOverbound_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (τ : ℝ) :
    lagrangeOverbound f E C z v τ =
      fun i ↦ τ ^ 2 * curvatureBound f E C i + ∑ j : Fin nx, |E (z, v) i j| :=
  rfl

@[simp, grind =]
theorem lagrangeOverbound_apply {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (z : Fin nx → ℝ) (v : Fin nu → ℝ) (τ : ℝ) (i : Fin nx) :
    lagrangeOverbound f E C z v τ i =
      τ ^ 2 * curvatureBound f E C i + ∑ j : Fin nx, |E (z, v) i j| :=
  rfl

/-- One-dimensional quadratic Lagrange remainder on $[0, 1]$: for a $C^2$ real function $\varphi$,
there exists $\theta \in (0, 1)$ such that $\varphi(1) - \varphi(0) - \varphi'(0) = \frac{1}{2}
\varphi''(\theta)$. -/
private lemma exists_quadratic_lagrange_unit {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      φ 1 - φ 0 - deriv φ 0 = (1 / 2 : ℝ) * deriv (deriv φ) θ := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv φ) := by
    simpa using (contDiff_succ_iff_deriv (n := 1)).mp hφ |>.2.2
  have hd2 : Differentiable ℝ (deriv φ) := hc1.differentiable (by norm_num)
  let F : ℝ → ℝ := fun t ↦ φ 1 - φ t - (1 - t) * deriv φ t
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (-(1 - t) * deriv (deriv φ) t) t := by
    intro t _
    have h1 : HasDerivAt φ (deriv φ t) t := hd1.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t := hd2.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 - s) * deriv φ s)
        ((-1) * deriv φ t + (1 - t) * deriv (deriv φ) t) t := h3.mul h2
    have hsub : HasDerivAt F
        (0 - deriv φ t - ((-1) * deriv φ t + (1 - t) * deriv (deriv φ) t)) t :=
      ((hasDerivAt_const t (φ 1)).sub h1).sub hmul
    convert hsub using 1
    ring
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (-2 * (1 - t)) t := by
    intro t _
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert h3.pow 2 using 1
    ring
  have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
    ((continuous_const.sub hd1.continuous).sub
      ((continuous_const.sub continuous_id).mul hd2.continuous)).continuousOn
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn
  obtain ⟨θ, hθ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F
    (fun t ↦ -(1 - t) * deriv (deriv φ) t) zero_lt_one hF_cont hF_deriv G
    (fun t ↦ -2 * (1 - t)) hG_cont hG_deriv
  refine ⟨θ, hθ, ?_⟩
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
  have hF1 : F 1 = 0 := by simp [F]
  have hF0 : F 0 = φ 1 - φ 0 - deriv φ 0 := by simp [F]
  have hG1 : G 1 = 0 := by simp [G]
  have hG0 : G 0 = 1 := by simp [G]
  rw [hF1, hF0, hG1, hG0] at hratio
  have h2ne : -2 * (1 - θ) ≠ 0 := mul_ne_zero (by norm_num) h1θ
  field_simp [h2ne] at hratio
  linarith

private lemma deriv_deriv_comp_add_smul {nx nu : ℕ}
    {g : (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (ξ₀ d : (Fin nx → ℝ) × (Fin nu → ℝ)) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ g (ξ₀ + s • d))) t = fderiv ℝ (fderiv ℝ g) (ξ₀ + t • d) d d := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := by
    have := (contDiff_succ_iff_fderiv (n := 1)).mp hg |>.2.2
    simpa using this
  have hderiv1 : deriv (fun s : ℝ ↦ g (ξ₀ + s • d)) =
      fun s ↦ fderiv ℝ g (ξ₀ + s • d) d := by
    ext s
    exact hd1.differentiableAt.deriv_comp_add_smul
  rw [hderiv1]
  have hf2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y d) (ξ₀ + t • d) :=
    (ContinuousLinearMap.apply ℝ ℝ d).differentiableAt.comp _ (hf1.differentiable (by norm_num) _)
  rw [DifferentiableAt.deriv_comp_add_smul hf2]
  have hfderiv_apply :
      fderiv ℝ (fun y ↦ fderiv ℝ g y d) (ξ₀ + t • d) =
        (ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ g) (ξ₀ + t • d)) := by
    have hchain := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (ξ₀ + t • d)
      (hf1.differentiable (by norm_num) _).hasFDerivAt
    exact hchain.fderiv
  rw [hfderiv_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma bddAbove_hessianSet {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    (hf : ContDiff ℝ 2 f)
    (hE : ∀ i j, ContDiff ℝ 2 (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ E y i j))
    (hC : IsCompact C) (i : Fin nx) :
    BddAbove {r : ℝ | ∃ ξ ∈ C, ∃ w ∈ unitInfBall nx,
      ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧ r = |stepHessianForm f E i ξ w h|} := by
  have hfi : ContDiff ℝ 2 (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f y i) :=
    (contDiff_apply ℝ (fun _ : Fin nx ↦ ℝ) i).comp hf
  have hf2_cont : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) y‖) := by
    have h2 : Continuous (fderiv ℝ (fderiv ℝ (fun p ↦ f p i))) := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ (fun p ↦ f p i)) := by
        simpa using (contDiff_succ_iff_fderiv (n := 1)).mp hfi |>.2.2
      exact h1.continuous_fderiv (by norm_num)
    exact h2.norm
  obtain ⟨Cf, hCf⟩ := hC.bddAbove_image hf2_cont.continuousOn
  have hE_bound : ∀ j : Fin nx, ∃ CEj : ℝ, ∀ ξ ∈ C,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ E y i j)) ξ‖ ≤ CEj := by
    intro j
    have hEij : ContDiff ℝ 2 (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ E y i j) := hE i j
    have h2 : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ (fun p ↦ E p i j)) y‖) := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ (fun p ↦ E p i j)) := by
        simpa using (contDiff_succ_iff_fderiv (n := 1)).mp hEij |>.2.2
      exact (h1.continuous_fderiv (by norm_num)).norm
    obtain ⟨CEj, hCEj⟩ := hC.bddAbove_image h2.continuousOn
    exact ⟨CEj, fun ξ hξ ↦ hCEj ⟨ξ, hξ, rfl⟩⟩
  choose CE hCE using hE_bound
  refine ⟨max Cf 0 + ∑ j : Fin nx, max (CE j) 0, ?_⟩
  rintro r ⟨ξ, hξ, w, hw, h, hh, rfl⟩
  have hd_f : DifferentiableAt ℝ (fderiv ℝ (fun p ↦ f p i)) ξ := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fun p ↦ f p i)) := by
      simpa using (contDiff_succ_iff_fderiv (n := 1)).mp hfi |>.2.2
    exact h1.differentiable (by norm_num) _
  have hd_E : ∀ j : Fin nx, DifferentiableAt ℝ (fderiv ℝ (fun p ↦ E p i j)) ξ := by
    intro j
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fun p ↦ E p i j)) := by
      simpa using (contDiff_succ_iff_fderiv (n := 1)).mp (hE i j) |>.2.2
    exact h1.differentiable (by norm_num) _
  let Eij : Fin nx → (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ := fun j y ↦ E y i j
  have hstep_eq :
      (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ nonlinearStep f E y.1 y.2 w i) =
        (fun y ↦ f y i + ∑ j : Fin nx, w j • Eij j y) := by
    ext y
    rw [nonlinearStep_apply, mulVec, dotProduct]
    simp [Eij, mul_comm]
  have hfderiv1 :
      fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ nonlinearStep f E y.1 y.2 w i) =
        fun y ↦ fderiv ℝ (fun p ↦ f p i) y +
          ∑ j : Fin nx, w j • fderiv ℝ (Eij j) y := by
    funext y
    rw [hstep_eq]
    have hdf : DifferentiableAt ℝ (fun p ↦ f p i) y := (hfi.differentiable (by norm_num)) y
    have hdE : ∀ j : Fin nx, DifferentiableAt ℝ (fun p ↦ w j • Eij j p) y :=
      fun j ↦ ((hE i j).differentiable (by norm_num) y).const_smul (w j)
    have hdsum : DifferentiableAt ℝ (fun p ↦ ∑ j : Fin nx, w j • Eij j p) y :=
      DifferentiableAt.fun_sum fun j _ ↦ hdE j
    have hsum1 :
        fderiv ℝ (fun p ↦ ∑ j : Fin nx, w j • Eij j p) y =
          ∑ j : Fin nx, w j • fderiv ℝ (Eij j) y := by
      rw [fderiv_fun_sum fun j _ ↦ hdE j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact fderiv_const_smul ((hE i j).differentiable (by norm_num) y) (w j)
    rw [fderiv_fun_add hdf hdsum, hsum1]
  have hfderiv2 :
      fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
          nonlinearStep f E y.1 y.2 w i)) ξ =
        fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ +
          ∑ j : Fin nx, w j • fderiv ℝ (fderiv ℝ (Eij j)) ξ := by
    rw [hfderiv1]
    have hd_sum : DifferentiableAt ℝ
        (fun y ↦ ∑ j : Fin nx, w j • fderiv ℝ (Eij j) y) ξ :=
      DifferentiableAt.fun_sum fun j _ ↦ (hd_E j).const_smul (w j)
    have hsum_fderiv :
        fderiv ℝ (fun y ↦ ∑ j : Fin nx, w j • fderiv ℝ (Eij j) y) ξ =
          ∑ j : Fin nx, w j • fderiv ℝ (fderiv ℝ (Eij j)) ξ := by
      have h' : ∀ j ∈ (Finset.univ : Finset (Fin nx)),
          DifferentiableAt ℝ (fun y ↦ w j • fderiv ℝ (Eij j) y) ξ :=
        fun j _ ↦ (hd_E j).const_smul (w j)
      rw [fderiv_fun_sum h']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact fderiv_const_smul (hd_E j) (w j)
    rw [fderiv_fun_add hd_f hd_sum, hsum_fderiv]
  have hform : stepHessianForm f E i ξ w h =
      fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ h h +
        ∑ j : Fin nx, w j * fderiv ℝ (fderiv ℝ (Eij j)) ξ h h := by
    change (fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
        nonlinearStep f E y.1 y.2 w i)) ξ h) h = _
    rw [hfderiv2]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [hform]
  have hnorm_f : |fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ h h| ≤ max Cf 0 := by
    have hb1 : ‖fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ h h‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ‖ * ‖h‖ * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm₂ _ h h).trans_eq (by ring)
    have hb2 : ‖fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ‖ * ‖h‖ * ‖h‖ ≤ max Cf 0 := by
      have hCf_xi : ‖fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ‖ ≤ Cf := hCf ⟨ξ, hξ, rfl⟩
      have hCf_nn : 0 ≤ max Cf 0 := le_max_right _ _
      calc
        ‖fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ‖ * ‖h‖ * ‖h‖ ≤ max Cf 0 * 1 * 1 := by
          gcongr
          exact hCf_xi.trans (le_max_left _ _)
        _ = max Cf 0 := by ring
    simpa [Real.norm_eq_abs] using hb1.trans hb2
  have hnorm_E : ∀ j : Fin nx,
      |w j * fderiv ℝ (fderiv ℝ (Eij j)) ξ h h| ≤ max (CE j) 0 := by
    intro j
    rw [abs_mul]
    have hwj : |w j| ≤ 1 := mem_unitInfBall_iff.mp hw j
    have hb1 : |fderiv ℝ (fderiv ℝ (Eij j)) ξ h h| ≤
        ‖fderiv ℝ (fderiv ℝ (Eij j)) ξ‖ * ‖h‖ * ‖h‖ := by
      have hle := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ (Eij j)) ξ) h h
      simpa [Real.norm_eq_abs, mul_assoc] using hle
    have hb2 : ‖fderiv ℝ (fderiv ℝ (Eij j)) ξ‖ * ‖h‖ * ‖h‖ ≤ max (CE j) 0 := by
      have hCE_nn : 0 ≤ max (CE j) 0 := le_max_right _ _
      calc
        ‖fderiv ℝ (fderiv ℝ (Eij j)) ξ‖ * ‖h‖ * ‖h‖ ≤ max (CE j) 0 * 1 * 1 := by
          gcongr
          exact (hCE j ξ hξ).trans (le_max_left _ _)
        _ = max (CE j) 0 := by ring
    calc
      |w j| * |fderiv ℝ (fderiv ℝ (Eij j)) ξ h h| ≤ 1 * max (CE j) 0 :=
        mul_le_mul hwj (hb1.trans hb2) (abs_nonneg _) zero_le_one
      _ = max (CE j) 0 := one_mul _
  calc
    |fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ h h +
        ∑ j : Fin nx, w j * fderiv ℝ (fderiv ℝ (Eij j)) ξ h h|
      ≤ |fderiv ℝ (fderiv ℝ (fun p ↦ f p i)) ξ h h| +
          |∑ j : Fin nx, w j * fderiv ℝ (fderiv ℝ (Eij j)) ξ h h| := abs_add_le _ _
    _ ≤ max Cf 0 + ∑ j : Fin nx, |w j * fderiv ℝ (fderiv ℝ (Eij j)) ξ h h| :=
        add_le_add hnorm_f (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ max Cf 0 + ∑ j : Fin nx, max (CE j) 0 := by
        gcongr with j
        exact hnorm_E j

/-- `lagrangeOverbound` satisfies `IsUncertainLinearizationBound` whenever $f$ is $C^2$,
$\mathcal{C}$ is compact and convex, and $E$ is constant on $\mathcal{C}$ (and in particular
`IsLiteralLinearizationBound` for any $C^2$ dynamics $f$ on a compact convex $\mathcal{C}$ when
$E \equiv 0$, or with $E(z, v)$ evaluated on $w = 0$). -/
theorem isUncertainLinearizationBound_lagrangeOverbound_of_const {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E₀ : Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    (hf : ContDiff ℝ 2 f) (hCcomp : IsCompact C) (hCconv : Convex ℝ C) :
    IsUncertainLinearizationBound f (fun _ ↦ E₀) C
      (lagrangeOverbound f (fun _ ↦ E₀) C) := by
  intro x u z v w τ hxu hzv hw hτ i
  rw [vecAbs_apply, lagrangeOverbound_apply]
  have hltv_i : ltvStep f z v (x - z) (u - v) i = fderiv ℝ f (z, v) (x - z, u - v) i := by
    rw [ltvStep_eq_fderiv]
  have hEcont : ∀ r s : Fin nx,
      ContDiff ℝ 2 (fun _ : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ E₀ r s) := fun _ _ ↦ contDiff_const
  have hBdd : BddAbove {r : ℝ | ∃ ξ ∈ C, ∃ w' ∈ unitInfBall nx,
      ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧
        r = |stepHessianForm f (fun _ ↦ E₀) i ξ w' h|} :=
    bddAbove_hessianSet hf hEcont hCcomp i
  let g : (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ := fun y ↦ f y i
  have hg : ContDiff ℝ 2 g := (contDiff_apply ℝ (fun _ : Fin nx ↦ ℝ) i).comp hf
  let d : (Fin nx → ℝ) × (Fin nu → ℝ) := (x - z, u - v)
  let φ : ℝ → ℝ := fun t ↦ g ((z, v) + t • d)
  have hφ : ContDiff ℝ 2 φ :=
    hg.comp (contDiff_const.add ((contDiff_id : ContDiff ℝ 2 id).smul contDiff_const))
  obtain ⟨θ, hθ, hlag⟩ := exists_quadratic_lagrange_unit hφ
  have hφ0 : φ 0 = f (z, v) i := by simp [φ, g]
  have hφ1 : φ 1 = f (x, u) i := by
    have hz1 : (z, v) + (1 : ℝ) • d = (x, u) := by
      ext k <;> simp [d]
    simp only [φ, g, hz1]
  have hdφ0 : deriv φ 0 = fderiv ℝ f (z, v) (x - z, u - v) i := by
    have hcomp : φ = fun s ↦ g ((z, v) + s • d) := rfl
    rw [hcomp, DifferentiableAt.deriv_comp_add_smul ((hg.differentiable (by norm_num)) _)]
    simp only [zero_smul, add_zero]
    have hchain :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin nx) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
        (z, v) (hf.differentiable (by norm_num) (z, v)).hasFDerivAt
    have heq : fderiv ℝ g (z, v) =
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin nx) (φ := fun _ ↦ ℝ) i).comp
          (fderiv ℝ f (z, v)) := hchain.fderiv
    rw [heq]
    rfl
  have hξ : (z, v) + θ • d ∈ C := by
    have hEq : (z, v) + θ • d = (1 - θ) • (z, v) + θ • (x, u) := by
      ext k <;> simp [d] <;> ring
    rw [hEq]
    exact hCconv hzv hxu (by linarith [hθ.2]) hθ.1.le (by ring)
  have hdd : deriv (deriv φ) θ = fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d :=
    deriv_deriv_comp_add_smul hg (z, v) d θ
  have hstep_f_eq :
      fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
          nonlinearStep f (fun _ ↦ E₀) y.1 y.2 w i)) =
        fderiv ℝ (fderiv ℝ g) := by
    have h1 : fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
        nonlinearStep f (fun _ ↦ E₀) y.1 y.2 w i) = fderiv ℝ g := by
      funext y
      change fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ g y + (E₀ *ᵥ w) i) y = fderiv ℝ g y
      exact fderiv_add_const ((E₀ *ᵥ w) i)
    rw [h1]
  have hf_diff :
      |(f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) i| ≤
        τ ^ 2 * curvatureBound f (fun _ ↦ E₀) C i := by
    have hneg : (f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) i =
        -(φ 1 - φ 0 - deriv φ 0) := by
      simp only [Pi.sub_apply, Pi.add_apply, hφ1, hφ0, hdφ0, hltv_i]
      ring
    rw [hneg, abs_neg, hlag, hdd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    by_cases hd0 : ‖d‖ = 0
    · have hdzero : d = 0 := norm_eq_zero.mp hd0
      simp only [hdzero, map_zero, abs_zero, mul_zero]
      exact mul_nonneg (sq_nonneg τ) (curvatureBound_nonneg _ _ _ _)
    · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      let hhat : (Fin nx → ℝ) × (Fin nu → ℝ) := ‖d‖⁻¹ • d
      have hhnorm : ‖hhat‖ ≤ 1 := by
        simp [hhat, norm_smul, inv_mul_cancel₀ hd0]
      have hscale : |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d| =
          ‖d‖ ^ 2 * |stepHessianForm f (fun _ ↦ E₀) i ((z, v) + θ • d) w hhat| := by
        have hdeq : d = ‖d‖ • hhat := by
          simp [hhat, smul_smul, mul_inv_cancel₀ hd0]
        calc
          |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d|
            = |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) (‖d‖ • hhat) (‖d‖ • hhat)| := by
                conv_lhs =>
                  arg 1
                  arg 1
                  arg 2
                  rw [hdeq]
                conv_lhs =>
                  arg 1
                  arg 2
                  rw [hdeq]
          _ = |‖d‖ * (‖d‖ * fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) hhat hhat)| := by
                simp only [map_smul, smul_apply, smul_eq_mul]
          _ = ‖d‖ ^ 2 * |stepHessianForm f (fun _ ↦ E₀) i ((z, v) + θ • d) w hhat| := by
                simp only [stepHessianForm, hstep_f_eq]
                rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg d)]
                ring
      have hmem :
          |stepHessianForm f (fun _ ↦ E₀) i ((z, v) + θ • d) w hhat| ≤
            sSup {r : ℝ | ∃ ξ ∈ C, ∃ w' ∈ unitInfBall nx,
              ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧
                r = |stepHessianForm f (fun _ ↦ E₀) i ξ w' h|} :=
        le_csSup hBdd ⟨(z, v) + θ • d, hξ, w, hw, hhat, hhnorm, rfl⟩
      have hd_sq : ‖d‖ ^ 2 ≤ τ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg d) hτ 2
      have hcurv : (1 / 2 : ℝ) * |stepHessianForm f (fun _ ↦ E₀) i ((z, v) + θ • d) w hhat| ≤
          curvatureBound f (fun _ ↦ E₀) C i := by
        rw [curvatureBound]
        gcongr
      calc
        (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d|
          = ‖d‖ ^ 2 * ((1 / 2 : ℝ) *
              |stepHessianForm f (fun _ ↦ E₀) i ((z, v) + θ • d) w hhat|) := by
            rw [hscale]
            ring
        _ ≤ τ ^ 2 * curvatureBound f (fun _ ↦ E₀) C i :=
            mul_le_mul hd_sq hcurv (by positivity) (sq_nonneg τ)
  have hEw : |(E₀ *ᵥ w) i| ≤ ∑ j : Fin nx, |E₀ i j| :=
    abs_dotProduct_le_vecL1Norm_of_mem_unitInfBall (E₀ i) hw
  have hsplit :
      (f (z, v) + ltvStep f z v (x - z) (u - v) - nonlinearStep f (fun _ ↦ E₀) x u w) i =
        (f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) i - (E₀ *ᵥ w) i := by
    rw [Pi.sub_apply, Pi.sub_apply, nonlinearStep_apply]
    ring
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add hf_diff hEw)

/-- `lagrangeOverbound` satisfies `IsLiteralLinearizationBound` for any $C^2$ dynamics $f$,
any $C^2$ disturbance matrix $E$, and any compact convex constraint set $\mathcal{C}$. -/
theorem isLiteralLinearizationBound_lagrangeOverbound {nx nu : ℕ}
    {f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)}
    {E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ}
    {C : Set ((Fin nx → ℝ) × (Fin nu → ℝ))}
    (hf : ContDiff ℝ 2 f)
    (hE : ∀ i j, ContDiff ℝ 2 (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ E y i j))
    (hCcomp : IsCompact C) (hCconv : Convex ℝ C) :
    IsLiteralLinearizationBound f C (lagrangeOverbound f E C) := by
  intro x u z v τ hxu hzv hτ i
  rw [vecAbs_apply, lagrangeOverbound_apply]
  have hltv_i : ltvStep f z v (x - z) (u - v) i = fderiv ℝ f (z, v) (x - z, u - v) i := by
    rw [ltvStep_eq_fderiv]
  have hBdd : BddAbove {r : ℝ | ∃ ξ ∈ C, ∃ w' ∈ unitInfBall nx,
      ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧
        r = |stepHessianForm f E i ξ w' h|} :=
    bddAbove_hessianSet hf hE hCcomp i
  let g : (Fin nx → ℝ) × (Fin nu → ℝ) → ℝ := fun y ↦ f y i
  have hg : ContDiff ℝ 2 g := (contDiff_apply ℝ (fun _ : Fin nx ↦ ℝ) i).comp hf
  let d : (Fin nx → ℝ) × (Fin nu → ℝ) := (x - z, u - v)
  let φ : ℝ → ℝ := fun t ↦ g ((z, v) + t • d)
  have hφ : ContDiff ℝ 2 φ :=
    hg.comp (contDiff_const.add ((contDiff_id : ContDiff ℝ 2 id).smul contDiff_const))
  obtain ⟨θ, hθ, hlag⟩ := exists_quadratic_lagrange_unit hφ
  have hφ0 : φ 0 = f (z, v) i := by simp [φ, g]
  have hφ1 : φ 1 = f (x, u) i := by
    have hz1 : (z, v) + (1 : ℝ) • d = (x, u) := by
      ext k <;> simp [d]
    simp only [φ, g, hz1]
  have hdφ0 : deriv φ 0 = fderiv ℝ f (z, v) (x - z, u - v) i := by
    have hcomp : φ = fun s ↦ g ((z, v) + s • d) := rfl
    rw [hcomp, DifferentiableAt.deriv_comp_add_smul ((hg.differentiable (by norm_num)) _)]
    simp only [zero_smul, add_zero]
    have hchain :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin nx) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
        (z, v) (hf.differentiable (by norm_num) (z, v)).hasFDerivAt
    have heq : fderiv ℝ g (z, v) =
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin nx) (φ := fun _ ↦ ℝ) i).comp
          (fderiv ℝ f (z, v)) := hchain.fderiv
    rw [heq]
    rfl
  have hξ : (z, v) + θ • d ∈ C := by
    have hEq : (z, v) + θ • d = (1 - θ) • (z, v) + θ • (x, u) := by
      ext k <;> simp [d] <;> ring
    rw [hEq]
    exact hCconv hzv hxu (by linarith [hθ.2]) hθ.1.le (by ring)
  have hdd : deriv (deriv φ) θ = fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d :=
    deriv_deriv_comp_add_smul hg (z, v) d θ
  have hstep_f_eq :
      fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
          nonlinearStep f E y.1 y.2 0 i)) =
        fderiv ℝ (fderiv ℝ g) := by
    have h1 : fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
        nonlinearStep f E y.1 y.2 0 i) = fderiv ℝ g := by
      rw [show (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ nonlinearStep f E y.1 y.2 0 i) = g by
        ext y; rw [nonlinearStep_zero_disturbance]]
    rw [show fderiv ℝ (fderiv ℝ (fun y : (Fin nx → ℝ) × (Fin nu → ℝ) ↦
        nonlinearStep f E y.1 y.2 0 i)) = fderiv ℝ (fderiv ℝ g) by rw [h1]]
  have hf_diff :
      |(f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) i| ≤
        τ ^ 2 * curvatureBound f E C i := by
    have hneg : (f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) i =
        -(φ 1 - φ 0 - deriv φ 0) := by
      simp only [Pi.sub_apply, Pi.add_apply, hφ1, hφ0, hdφ0, hltv_i]
      ring
    rw [hneg, abs_neg, hlag, hdd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    by_cases hd0 : ‖d‖ = 0
    · have hdzero : d = 0 := norm_eq_zero.mp hd0
      simp only [hdzero, map_zero, abs_zero, mul_zero]
      exact mul_nonneg (sq_nonneg τ) (curvatureBound_nonneg _ _ _ _)
    · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      let hhat : (Fin nx → ℝ) × (Fin nu → ℝ) := ‖d‖⁻¹ • d
      have hhnorm : ‖hhat‖ ≤ 1 := by
        simp [hhat, norm_smul, inv_mul_cancel₀ hd0]
      have hscale : |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d| =
          ‖d‖ ^ 2 * |stepHessianForm f E i ((z, v) + θ • d) 0 hhat| := by
        have hdeq : d = ‖d‖ • hhat := by
          simp [hhat, smul_smul, mul_inv_cancel₀ hd0]
        calc
          |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d|
            = |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) (‖d‖ • hhat) (‖d‖ • hhat)| := by
                conv_lhs =>
                  arg 1
                  arg 1
                  arg 2
                  rw [hdeq]
                conv_lhs =>
                  arg 1
                  arg 2
                  rw [hdeq]
          _ = |‖d‖ * (‖d‖ * fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) hhat hhat)| := by
                simp only [map_smul, smul_apply, smul_eq_mul]
          _ = ‖d‖ ^ 2 * |stepHessianForm f E i ((z, v) + θ • d) 0 hhat| := by
                simp only [stepHessianForm, hstep_f_eq]
                rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg d)]
                ring
      have hmem :
          |stepHessianForm f E i ((z, v) + θ • d) 0 hhat| ≤
            sSup {r : ℝ | ∃ ξ ∈ C, ∃ w' ∈ unitInfBall nx,
              ∃ h : (Fin nx → ℝ) × (Fin nu → ℝ), ‖h‖ ≤ 1 ∧
                r = |stepHessianForm f E i ξ w' h|} :=
        le_csSup hBdd ⟨(z, v) + θ • d, hξ, 0, zero_mem_unitInfBall nx, hhat, hhnorm, rfl⟩
      have hd_sq : ‖d‖ ^ 2 ≤ τ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg d) hτ 2
      have hcurv : (1 / 2 : ℝ) * |stepHessianForm f E i ((z, v) + θ • d) 0 hhat| ≤
          curvatureBound f E C i := by
        rw [curvatureBound]
        gcongr
      calc
        (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ g) ((z, v) + θ • d) d d|
          = ‖d‖ ^ 2 * ((1 / 2 : ℝ) *
              |stepHessianForm f E i ((z, v) + θ • d) 0 hhat|) := by
            rw [hscale]
            ring
        _ ≤ τ ^ 2 * curvatureBound f E C i :=
            mul_le_mul hd_sq hcurv (by positivity) (sq_nonneg τ)
  exact hf_diff.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Auxiliary causal LTV deviation state evolution:
$\psi_0^{\mathrm{x}} = x_0 - z_0$ and $\psi_{k+1}^{\mathrm{x}} = A(z_k, v_k)\,\psi_k^{\mathrm{x}} +
B(z_k, v_k)\,\psi_k^{\mathrm{u}}$ for $k < T$. -/
def IsLTVAuxTrajectory {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) (T : ℕ)
    (x₀ : Fin nx → ℝ) (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ) : Prop :=
  ψx 0 = x₀ - z 0 ∧ ∀ k < T, ψx (k + 1) = ltvStep f (z k) (v k) (ψx k) (ψu k)

/-- Causal affine error-feedback control law
$u_k = v_k + \psi_k^{\mathrm{u}} + \sum_{j=0}^{k-1} K_{k,j}\,(\Delta x_j - \psi_j^{\mathrm{x}})$. -/
def affineErrorFeedback {nx nu : ℕ}
    (v : ℕ → Fin nu → ℝ) (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ)
    (K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (dx : ℕ → Fin nx → ℝ) (k : ℕ) : Fin nu → ℝ :=
  v k + ψu k + ∑ j ∈ Finset.range k, K k j *ᵥ (dx j - ψx j)

theorem affineErrorFeedback_def {nx nu : ℕ}
    (v : ℕ → Fin nu → ℝ) (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ)
    (K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (dx : ℕ → Fin nx → ℝ) (k : ℕ) :
    affineErrorFeedback v ψx ψu K dx k =
      v k + ψu k + ∑ j ∈ Finset.range k, K k j *ᵥ (dx j - ψx j) :=
  rfl

theorem isNominalTrajectory_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) (T : ℕ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    IsNominalTrajectory f T z v ↔ ∀ k < T, z (k + 1) = f (z k, v k) :=
  Iff.rfl

theorem isLiteralLinearizationBound_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)) :
    IsLiteralLinearizationBound f C σ ↔
      ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (z : Fin nx → ℝ) (v : Fin nu → ℝ) (τ : ℝ),
        (x, u) ∈ C → (z, v) ∈ C → ‖(x - z, u - v)‖ ≤ τ →
          vecAbs (f (z, v) + ltvStep f z v (x - z) (u - v) - f (x, u)) ≤ σ z v τ :=
  Iff.rfl

theorem isUncertainLinearizationBound_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ))
    (E : (Fin nx → ℝ) × (Fin nu → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (C : Set ((Fin nx → ℝ) × (Fin nu → ℝ)))
    (σ : (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ → (Fin nx → ℝ)) :
    IsUncertainLinearizationBound f E C σ ↔
      ∀ (x : Fin nx → ℝ) (u : Fin nu → ℝ) (z : Fin nx → ℝ) (v : Fin nu → ℝ)
        (w : Fin nx → ℝ) (τ : ℝ),
        (x, u) ∈ C → (z, v) ∈ C → w ∈ unitInfBall nx → ‖(x - z, u - v)‖ ≤ τ →
          vecAbs (f (z, v) + ltvStep f z v (x - z) (u - v) - nonlinearStep f E x u w) ≤ σ z v τ :=
  Iff.rfl

theorem isLTVAuxTrajectory_def {nx nu : ℕ}
    (f : (Fin nx → ℝ) × (Fin nu → ℝ) → (Fin nx → ℝ)) (T : ℕ)
    (x₀ : Fin nx → ℝ) (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ) :
    IsLTVAuxTrajectory f T x₀ z v ψx ψu ↔
      ψx 0 = x₀ - z 0 ∧ ∀ k < T, ψx (k + 1) = ltvStep f (z k) (v k) (ψx k) (ψu k) :=
  Iff.rfl

@[simp]
theorem affineErrorFeedback_zero {nx nu : ℕ}
    (v : ℕ → Fin nu → ℝ) (ψx : ℕ → Fin nx → ℝ) (ψu : ℕ → Fin nu → ℝ)
    (K : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) (dx : ℕ → Fin nx → ℝ) :
    affineErrorFeedback v ψx ψu K dx 0 = v 0 + ψu 0 := by
  simp [affineErrorFeedback]

end Linearization

end Papers.arxiv_2509_18760
