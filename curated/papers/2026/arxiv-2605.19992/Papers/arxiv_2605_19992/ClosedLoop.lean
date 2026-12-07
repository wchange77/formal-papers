module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.Systems

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Closed-Loop Parabolic PDE Solution Structures, Error Systems, and Witness Family

This module formalizes the classical PDE solution structures, error-system reductions, lifted
spatial operator domain, and explicit exponential-linear witness family from Sections 2, 3, and 4
of Yongchun Bi, Jun Zheng, Guchuan Zhu, and Jiye Zhang, *Robust synchronization for multi-agent
systems governed by PDEs with observable and unobservable disturbances* (`arXiv:2605.19992v1`):

1. **Classical PDE solution predicates**: `IsAgentSystemSolution`, `IsReferenceSystemSolution`,
   `IsAuxVSystemSolution`, `IsObserverSystemSolution`, and the full coupled closed-loop predicate
   `IsClosedLoopSolution`, together with `InOperatorDomain` and `IsLiftedTrackingSolution`.
2. **Error system reductions**: projections from `IsClosedLoopSolution` to
   `IsTrackingErrorSolution`, `IsSyncErrorSolution`, `IsDecoupledWSystemSolution`,
   `IsObserverErrorSolution`, and the boundary cancellation identity
   `q_sub_qHat_zero_eq_observerErrorField_zero`.
3. **Exponential-linear witness family**: `isClassicalParabolicField_exp_linear` and
   `closedLoop_exp_linear_family`, providing explicit non-trivial compatible closed-loop solutions.

## Main declarations

* `Papers.arxiv_2605_19992.IsAgentSystemSolution`,
  `Papers.arxiv_2605_19992.IsReferenceSystemSolution`,
  `Papers.arxiv_2605_19992.IsAuxVSystemSolution`,
  `Papers.arxiv_2605_19992.IsObserverSystemSolution`,
  `Papers.arxiv_2605_19992.IsClosedLoopSolution`
* `Papers.arxiv_2605_19992.IsTrackingErrorSolution`,
  `Papers.arxiv_2605_19992.IsSyncErrorSolution`,
  `Papers.arxiv_2605_19992.IsDecoupledWSystemSolution`,
  `Papers.arxiv_2605_19992.IsObserverErrorSolution`,
  `Papers.arxiv_2605_19992.InOperatorDomain`,
  `Papers.arxiv_2605_19992.IsLiftedTrackingSolution`
* `Papers.arxiv_2605_19992.closedLoop_exp_linear_family`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 2, Section 3, Section 4.1, Section 4.2
  (`Step 2`), and Section 5.1.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Classical PDE solution structures and operator domain -/

/-- Classical solution predicate for the $i$-th agent PDE system (Equation (1)). -/
structure IsAgentSystemSolution {N : ℕ} (P : MASParams N)
    (u : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (q U₀ U₁ : ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $u$. -/
  regularity : IsClassicalParabolicField u
  /-- Continuity of the in-domain disturbance $f$ on $\overline{Q}_\infty$. -/
  continuousOn_f : ContinuousOn (Function.uncurry f) qBarInfty
  /-- Parabolic PDE $\partial_t u = \alpha \partial_{xx} u - \lambda u + f$ on $Q_\infty$. -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT u x t = P.α * partialXX u x t - P.lam * u x t + f x t
  /-- Left Dirichlet boundary condition $u(0, t) = q(t) + U_0(t)$ for $t > 0$. -/
  bc_left : ∀ t : ℝ, 0 < t → u 0 t = q t + U₀ t
  /-- Right Robin boundary condition $u_x(1, t) = -l u(1, t) + U_1(t)$ for $t > 0$. -/
  bc_right : ∀ t : ℝ, 0 < t → partialX u 1 t = -P.l * u 1 t + U₁ t
  /-- Initial condition $u(x, 0) = u_0(x)$ for $x \in [0, 1]$. -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x

/-- Classical solution predicate for the reference system (Equation (2)). -/
structure IsReferenceSystemSolution {N : ℕ} (P : MASParams N)
    (uRef : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (uRef₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $u^{\mathrm{ref}}$. -/
  regularity : IsClassicalParabolicField uRef
  /-- Continuity of the reference signal $r$ on $[0, \infty)$. -/
  continuousOn_r : ContinuousOn r (Ici 0)
  /-- Parabolic PDE $\partial_t u^{\mathrm{ref}} = \alpha \partial_{xx} u^{\mathrm{ref}} -
  \lambda u^{\mathrm{ref}}$ on $Q_\infty$. -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT uRef x t = P.α * partialXX uRef x t - P.lam * uRef x t
  /-- Left Dirichlet boundary condition $u^{\mathrm{ref}}(0, t) = r(t)$ for $t > 0$. -/
  bc_left : ∀ t : ℝ, 0 < t → uRef 0 t = r t
  /-- Right Robin boundary condition $u_x^{\mathrm{ref}}(1, t) = -l u^{\mathrm{ref}}(1, t)$ for
  $t > 0$. -/
  bc_right : ∀ t : ℝ, 0 < t → partialX uRef 1 t = -P.l * uRef 1 t
  /-- Initial condition $u^{\mathrm{ref}}(x, 0) = u_0^{\mathrm{ref}}(x)$ for $x \in [0, 1]$. -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, uRef x 0 = uRef₀ x

/-- Classical solution predicate for the $i$-th auxiliary decoupling $v^{(i)}$-system
(Equation (3)). -/
structure IsAuxVSystemSolution {N : ℕ} (P : MASParams N)
    (v : ℝ → ℝ → ℝ) (U₀ U₁ : ℝ → ℝ) (v₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $v$. -/
  regularity : IsClassicalParabolicField v
  /-- Parabolic PDE $\partial_t v = \alpha \partial_{xx} v - \lambda v$ on $Q_\infty$. -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT v x t = P.α * partialXX v x t - P.lam * v x t
  /-- Left Dirichlet boundary condition $v(0, t) = U_0(t)$ for $t > 0$. -/
  bc_left : ∀ t : ℝ, 0 < t → v 0 t = U₀ t
  /-- Right Robin boundary condition $v_x(1, t) = -l v(1, t) + U_1(t)$ for $t > 0$. -/
  bc_right : ∀ t : ℝ, 0 < t → partialX v 1 t = -P.l * v 1 t + U₁ t
  /-- Initial condition $v(x, 0) = v_0(x)$ for $x \in [0, 1]$. -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, v x 0 = v₀ x

/-- Classical solution predicate for the $i$-th disturbance observer $\hat{q}^{(i)}$-system
(Equation (4)). -/
structure IsObserverSystemSolution {N : ℕ} (P : MASParams N)
    (qHat : ℝ → ℝ → ℝ) (y yv : ℝ → ℝ) (qHat₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $\hat{q}$. -/
  regularity : IsClassicalParabolicField qHat
  /-- Parabolic PDE $\partial_t \hat{q} = \alpha \partial_{xx} \hat{q} - \lambda \hat{q}$ on
  $Q_\infty$. -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT qHat x t = P.α * partialXX qHat x t - P.lam * qHat x t
  /-- Left Neumann measurement injection $\hat{q}_x(0, t) = y(t) - y_v(t)$ for $t > 0$. -/
  bc_left : ∀ t : ℝ, 0 < t → partialX qHat 0 t = y t - yv t
  /-- Right Robin boundary condition $\hat{q}_x(1, t) = -l \hat{q}(1, t)$ for $t > 0$. -/
  bc_right : ∀ t : ℝ, 0 < t → partialX qHat 1 t = -P.l * qHat 1 t
  /-- Initial condition $\hat{q}(x, 0) = \hat{q}_0(x)$ for $x \in [0, 1]$. -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, qHat x 0 = qHat₀ x

/-- Complete closed-loop solution predicate for the $(u^{(i)}, u^{\mathrm{ref}}, v^{(i)},
\hat{q}^{(i)})$-system composed of Equations (1)--(4) under the distributed control laws
Equation (6). -/
structure IsClosedLoopSolution {N : ℕ} [NeZero N] (P : MASParams N)
    (u v qHat : Fin N → ℝ → ℝ → ℝ) (uRef : ℝ → ℝ → ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (r : ℝ → ℝ)
    (u₀ v₀ qHat₀ : Fin N → ℝ → ℝ) (uRef₀ : ℝ → ℝ) : Prop where
  /-- Each agent $u^{(i)}$ solves Equation (1) under the control laws Equation (6). -/
  agent_sol : ∀ i : Fin N,
    IsAgentSystemSolution P (u i) (f i) (q i)
      (controlU0 r qHat d₀ i) (controlU1 P u uRef d₁ i) (u₀ i)
  /-- The reference trajectory $u^{\mathrm{ref}}$ solves Equation (2). -/
  ref_sol : IsReferenceSystemSolution P uRef r uRef₀
  /-- Each auxiliary state $v^{(i)}$ solves Equation (3) under the control laws Equation (6). -/
  aux_sol : ∀ i : Fin N,
    IsAuxVSystemSolution P (v i)
      (controlU0 r qHat d₀ i) (controlU1 P u uRef d₁ i) (v₀ i)
  /-- Each disturbance observer $\hat{q}^{(i)}$ solves Equation (4) driven by the boundary outputs
  $y^{(i)} = u_x^{(i)}(0, \cdot)$ and $y_v^{(i)} = v_x^{(i)}(0, \cdot)$. -/
  obs_sol : ∀ i : Fin N,
    IsObserverSystemSolution P (qHat i)
      (agentOutputY (u i)) (auxVOutputY (v i)) (qHat₀ i)
  /-- Continuity of the observable Dirichlet boundary disturbances $q^{(i)}$ on $[0, \infty)$. -/
  continuousOn_q : ∀ i : Fin N, ContinuousOn (q i) (Ici 0)
  /-- Continuity of the unobservable left-boundary implementation disturbances $d_0^{(i)}$ on
  $[0, \infty)$. -/
  continuousOn_d₀ : ∀ i : Fin N, ContinuousOn (d₀ i) (Ici 0)
  /-- Continuity of the unobservable right-boundary implementation disturbances $d_1^{(i)}$ on
  $[0, \infty)$. -/
  continuousOn_d₁ : ∀ i : Fin N, ContinuousOn (d₁ i) (Ici 0)

/-- Classical solution predicate for the closed-loop tracking error $\widetilde{u}^{(i)}$-system
(Equation (9)). -/
structure IsTrackingErrorSolution {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde qHat : Fin N → ℝ → ℝ → ℝ) (f : Fin N → ℝ → ℝ → ℝ)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (uTilde₀ : Fin N → ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of each $\widetilde{u}^{(i)}$. -/
  regularity : ∀ i : Fin N, IsClassicalParabolicField (uTilde i)
  /-- Parabolic PDE $\partial_t \widetilde{u}^{(i)} = \alpha \partial_{xx} \widetilde{u}^{(i)} -
  \lambda \widetilde{u}^{(i)} + f^{(i)}$ on $Q_\infty$ (Equation (9a)). -/
  pde : ∀ i : Fin N, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT (uTilde i) x t =
      P.α * partialXX (uTilde i) x t - P.lam * uTilde i x t + f i x t
  /-- Left Dirichlet boundary condition $\widetilde{u}^{(i)}(0, t) = q^{(i)}(t) + d_0^{(i)}(t) -
  \hat{q}^{(i)}(0, t)$ for $t > 0$ (Equation (9b)). -/
  bc_left : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    uTilde i 0 t = q i t + d₀ i t - qHat i 0 t
  /-- Right Robin boundary condition $\widetilde{u}_x^{(i)}(1, t) = -l \widetilde{u}^{(i)}(1, t) +
  k_i \widetilde{u}^{(i-1)}(1, t) + d_1^{(i)}(t)$ for $t > 0$ (Equation (9c)). -/
  bc_right : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    partialX (uTilde i) 1 t =
      -P.l * uTilde i 1 t + P.k i * uTilde (prevAgent i) 1 t + d₁ i t
  /-- Initial condition $\widetilde{u}^{(i)}(x, 0) = \widetilde{u}_0^{(i)}(x)$ for $x \in [0, 1]$
  (Equation (9d)). -/
  ic : ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, uTilde i x 0 = uTilde₀ i x

/-- Classical solution predicate for the pairwise synchronization error
$\widetilde{u}^{(i,j)}$-system (Equation (10)). -/
structure IsSyncErrorSolution {N : ℕ} [NeZero N] (P : MASParams N)
    (uSync : Fin N → Fin N → ℝ → ℝ → ℝ) (uTilde qHat : Fin N → ℝ → ℝ → ℝ)
    (f : Fin N → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ)
    (uSync₀ : Fin N → Fin N → ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of each $\widetilde{u}^{(i,j)}$. -/
  regularity : ∀ i j : Fin N, IsClassicalParabolicField (uSync i j)
  /-- Parabolic PDE $\partial_t \widetilde{u}^{(i,j)} = \alpha \partial_{xx} \widetilde{u}^{(i,j)} -
  \lambda \widetilde{u}^{(i,j)} + f^{(i,j)}$ on $Q_\infty$ (Equation (10a)). -/
  pde : ∀ i j : Fin N, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT (uSync i j) x t =
      P.α * partialXX (uSync i j) x t - P.lam * uSync i j x t + fieldDiff f i j x t
  /-- Left Dirichlet boundary condition $\widetilde{u}^{(i,j)}(0, t) = q^{(i,j)}(t) +
  d_0^{(i,j)}(t) - \hat{q}^{(i,j)}(0, t)$ for $t > 0$ (Equation (10b)). -/
  bc_left : ∀ i j : Fin N, ∀ t : ℝ, 0 < t →
    uSync i j 0 t = signalDiff q i j t + signalDiff d₀ i j t - (qHat i 0 t - qHat j 0 t)
  /-- Right Robin boundary condition $\widetilde{u}_x^{(i,j)}(1, t) =
  -l \widetilde{u}^{(i,j)}(1, t) + d_1^{(i,j)}(t) + k_i \widetilde{u}^{(i-1)}(1, t) -
  k_j \widetilde{u}^{(j-1)}(1, t)$ for $t > 0$ (Equation (10c)). -/
  bc_right : ∀ i j : Fin N, ∀ t : ℝ, 0 < t →
    partialX (uSync i j) 1 t =
      -P.l * uSync i j 1 t + signalDiff d₁ i j t +
        P.k i * uTilde (prevAgent i) 1 t - P.k j * uTilde (prevAgent j) 1 t
  /-- Initial condition $\widetilde{u}^{(i,j)}(x, 0) = \widetilde{u}_0^{(i,j)}(x)$ for
  $x \in [0, 1]$ (Equation (10d)). -/
  ic : ∀ i j : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, uSync i j x 0 = uSync₀ i j x

/-- Classical solution predicate for the decoupled $w^{(i)} = u^{(i)} - v^{(i)}$ system
(Equation (31)). -/
structure IsDecoupledWSystemSolution {N : ℕ} (P : MASParams N)
    (w : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (w₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $w^{(i)}$. -/
  regularity : IsClassicalParabolicField w
  /-- Parabolic PDE $\partial_t w^{(i)} = \alpha \partial_{xx} w^{(i)} - \lambda w^{(i)} +
  f^{(i)}$ on $Q_\infty$ (Equation (31a)). -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT w x t = P.α * partialXX w x t - P.lam * w x t + f x t
  /-- Left Dirichlet boundary condition $w^{(i)}(0, t) = q^{(i)}(t)$ for $t > 0$
  (Equation (31b)). -/
  bc_left : ∀ t : ℝ, 0 < t → w 0 t = q t
  /-- Right Robin boundary condition $w_x^{(i)}(1, t) = -l w^{(i)}(1, t)$ for $t > 0$
  (Equation (31c)). -/
  bc_right : ∀ t : ℝ, 0 < t → partialX w 1 t = -P.l * w 1 t
  /-- Initial condition $w^{(i)}(x, 0) = w_0^{(i)}(x)$ for $x \in [0, 1]$ (Equation (31d)). -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, w x 0 = w₀ x

/-- Classical solution predicate for the auxiliary observer error
$\widetilde{q}^{(i)} = u^{(i)} - v^{(i)} - \hat{q}^{(i)}$ system (Equation (34)). -/
structure IsObserverErrorSolution {N : ℕ} (P : MASParams N)
    (qTilde : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (qTilde₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $\widetilde{q}^{(i)}$. -/
  regularity : IsClassicalParabolicField qTilde
  /-- Parabolic PDE $\partial_t \widetilde{q}^{(i)} = \alpha \partial_{xx} \widetilde{q}^{(i)} -
  \lambda \widetilde{q}^{(i)} + f^{(i)}$ on $Q_\infty$ (Equation (34a)). -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT qTilde x t = P.α * partialXX qTilde x t - P.lam * qTilde x t + f x t
  /-- Homogeneous left Neumann boundary condition $\widetilde{q}_x^{(i)}(0, t) = 0$ for $t > 0$
  (Equation (34b)). -/
  bc_left : ∀ t : ℝ, 0 < t → partialX qTilde 0 t = 0
  /-- Homogeneous right Robin boundary condition $\widetilde{q}_x^{(i)}(1, t) =
  -l \widetilde{q}^{(i)}(1, t)$ for $t > 0$ (Equation (34c)). -/
  bc_right : ∀ t : ℝ, 0 < t → partialX qTilde 1 t = -P.l * qTilde 1 t
  /-- Initial condition $\widetilde{q}^{(i)}(x, 0) = \widetilde{q}_0^{(i)}(x)$ for $x \in [0, 1]$
  (Equation (34d)). -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, qTilde x 0 = qTilde₀ x

/-- Domain predicate $D(\mathcal{A})$ for classical spatial profiles $\Phi : \mathrm{Fin}\;N
\to \mathbb{R} \to \mathbb{R}$: each component $\Phi_i$ is twice differentiable on $[0, 1]$ with
continuous second derivative on $[0, 1]$ and satisfies the homogeneous coupled boundary conditions
$\Phi_i(0) = 0$ and $\Phi_i'(1) = -l \Phi_i(1) + k_i \Phi_{i-1}(1)$. -/
structure InOperatorDomain {N : ℕ} [NeZero N] (P : MASParams N) (Φ : Fin N → ℝ → ℝ) : Prop where
  /-- First-order spatial differentiability of each $\Phi_i$ on $[0, 1]$. -/
  differentiable_x : ∀ i : Fin N, DifferentiableOn ℝ (Φ i) (Icc 0 1)
  /-- Second-order spatial differentiability of each $\Phi_i$ on $[0, 1]$. -/
  differentiable_xx : ∀ i : Fin N, DifferentiableOn ℝ (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1)
  /-- Continuity of $\Phi_i''$ on $[0, 1]$. -/
  continuousOn_xx : ∀ i : Fin N,
    ContinuousOn (derivWithin (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1)) (Icc 0 1)
  /-- Homogeneous left Dirichlet boundary condition $\Phi_i(0) = 0$. -/
  bc_left : ∀ i : Fin N, Φ i 0 = 0
  /-- Homogeneous right coupled Robin boundary condition $\Phi_i'(1) = -l \Phi_i(1) + k_i
  \Phi_{i-1}(1) = (B \Phi(1))_i$. -/
  bc_right : ∀ i : Fin N,
    derivWithin (Φ i) (Icc 0 1) 1 = -P.l * Φ i 1 + P.k i * Φ (prevAgent i) 1

namespace InOperatorDomain

variable {N : ℕ} [NeZero N] {P : MASParams N} {Φ : Fin N → ℝ → ℝ}

theorem continuous_x (hΦ : InOperatorDomain P Φ) (i : Fin N) : ContinuousOn (Φ i) (Icc 0 1) :=
  (hΦ.differentiable_x i).continuousOn

theorem continuous_deriv (hΦ : InOperatorDomain P Φ) (i : Fin N) :
    ContinuousOn (derivWithin (Φ i) (Icc 0 1)) (Icc 0 1) :=
  (hΦ.differentiable_xx i).continuousOn

theorem add {Φ₁ Φ₂ : Fin N → ℝ → ℝ}
    (h₁ : InOperatorDomain P Φ₁) (h₂ : InOperatorDomain P Φ₂) :
    InOperatorDomain P (fun i x ↦ Φ₁ i x + Φ₂ i x) where
  differentiable_x i := (h₁.differentiable_x i).add (h₂.differentiable_x i)
  differentiable_xx i := by
    have h : Set.EqOn (derivWithin (fun x ↦ Φ₁ i x + Φ₂ i x) (Icc 0 1))
        (fun x ↦ derivWithin (Φ₁ i) (Icc 0 1) x + derivWithin (Φ₂ i) (Icc 0 1) x) (Icc 0 1) :=
      fun x hx ↦ derivWithin_add (h₁.differentiable_x i x hx) (h₂.differentiable_x i x hx)
    exact ((h₁.differentiable_xx i).add (h₂.differentiable_xx i)).congr h
  continuousOn_xx i := by
    have h1 : Set.EqOn (derivWithin (fun x ↦ Φ₁ i x + Φ₂ i x) (Icc 0 1))
        (fun x ↦ derivWithin (Φ₁ i) (Icc 0 1) x + derivWithin (Φ₂ i) (Icc 0 1) x) (Icc 0 1) :=
      fun x hx ↦ derivWithin_add (h₁.differentiable_x i x hx) (h₂.differentiable_x i x hx)
    have h2 : Set.EqOn
        (derivWithin (derivWithin (fun x ↦ Φ₁ i x + Φ₂ i x) (Icc 0 1)) (Icc 0 1))
        (fun x ↦ derivWithin (derivWithin (Φ₁ i) (Icc 0 1)) (Icc 0 1) x +
          derivWithin (derivWithin (Φ₂ i) (Icc 0 1)) (Icc 0 1) x) (Icc 0 1) := fun x hx ↦ by
      rw [derivWithin_congr h1 (h1 hx)]
      exact derivWithin_add (h₁.differentiable_xx i x hx) (h₂.differentiable_xx i x hx)
    exact ((h₁.continuousOn_xx i).add (h₂.continuousOn_xx i)).congr fun x hx ↦ h2 hx
  bc_left i := by simp [h₁.bc_left i, h₂.bc_left i]
  bc_right i := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hd : derivWithin (fun x ↦ Φ₁ i x + Φ₂ i x) (Icc 0 1) 1 =
        derivWithin (Φ₁ i) (Icc 0 1) 1 + derivWithin (Φ₂ i) (Icc 0 1) 1 :=
      derivWithin_add (h₁.differentiable_x i 1 h1) (h₂.differentiable_x i 1 h1)
    rw [hd, h₁.bc_right i, h₂.bc_right i]; ring

theorem sub {Φ₁ Φ₂ : Fin N → ℝ → ℝ}
    (h₁ : InOperatorDomain P Φ₁) (h₂ : InOperatorDomain P Φ₂) :
    InOperatorDomain P (fun i x ↦ Φ₁ i x - Φ₂ i x) where
  differentiable_x i := (h₁.differentiable_x i).sub (h₂.differentiable_x i)
  differentiable_xx i := by
    have h : Set.EqOn (derivWithin (fun x ↦ Φ₁ i x - Φ₂ i x) (Icc 0 1))
        (fun x ↦ derivWithin (Φ₁ i) (Icc 0 1) x - derivWithin (Φ₂ i) (Icc 0 1) x) (Icc 0 1) :=
      fun x hx ↦ derivWithin_sub (h₁.differentiable_x i x hx) (h₂.differentiable_x i x hx)
    exact ((h₁.differentiable_xx i).sub (h₂.differentiable_xx i)).congr h
  continuousOn_xx i := by
    have h1 : Set.EqOn (derivWithin (fun x ↦ Φ₁ i x - Φ₂ i x) (Icc 0 1))
        (fun x ↦ derivWithin (Φ₁ i) (Icc 0 1) x - derivWithin (Φ₂ i) (Icc 0 1) x) (Icc 0 1) :=
      fun x hx ↦ derivWithin_sub (h₁.differentiable_x i x hx) (h₂.differentiable_x i x hx)
    have h2 : Set.EqOn
        (derivWithin (derivWithin (fun x ↦ Φ₁ i x - Φ₂ i x) (Icc 0 1)) (Icc 0 1))
        (fun x ↦ derivWithin (derivWithin (Φ₁ i) (Icc 0 1)) (Icc 0 1) x -
          derivWithin (derivWithin (Φ₂ i) (Icc 0 1)) (Icc 0 1) x) (Icc 0 1) := fun x hx ↦ by
      rw [derivWithin_congr h1 (h1 hx)]
      exact derivWithin_sub (h₁.differentiable_xx i x hx) (h₂.differentiable_xx i x hx)
    exact ((h₁.continuousOn_xx i).sub (h₂.continuousOn_xx i)).congr fun x hx ↦ h2 hx
  bc_left i := by simp [h₁.bc_left i, h₂.bc_left i]
  bc_right i := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hd : derivWithin (fun x ↦ Φ₁ i x - Φ₂ i x) (Icc 0 1) 1 =
        derivWithin (Φ₁ i) (Icc 0 1) 1 - derivWithin (Φ₂ i) (Icc 0 1) 1 :=
      derivWithin_sub (h₁.differentiable_x i 1 h1) (h₂.differentiable_x i 1 h1)
    rw [hd, h₁.bc_right i, h₂.bc_right i]; ring

end InOperatorDomain

/-- Classical solution predicate for the homogeneous lifted tracking-error system (Equations
(14)--(15) in Section 4.1). -/
structure IsLiftedTrackingSolution {N : ℕ} [NeZero N] (P : MASParams N)
    (Φ F : Fin N → ℝ → ℝ → ℝ) (Φ₀ : Fin N → ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of each lifted state $\Phi_i$. -/
  regularity : ∀ i : Fin N, IsClassicalParabolicField (Φ i)
  /-- Lifted parabolic PDE $\Phi_{i,t} = \alpha \Phi_{i,xx} - \lambda \Phi_i + \widetilde{F}_i$
  on $Q_\infty$. -/
  pde : ∀ i : Fin N, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT (Φ i) x t = P.α * partialXX (Φ i) x t - P.lam * Φ i x t + F i x t
  /-- Homogeneous left Dirichlet boundary condition $\Phi_i(0, t) = 0$ for $t > 0$. -/
  bc_left : ∀ i : Fin N, ∀ t : ℝ, 0 < t → Φ i 0 t = 0
  /-- Homogeneous right coupled Robin boundary condition $\Phi_{i,x}(1, t) = -l \Phi_i(1, t) +
  k_i \Phi_{i-1}(1, t)$ for $t > 0$. -/
  bc_right : ∀ i : Fin N, ∀ t : ℝ, 0 < t →
    partialX (Φ i) 1 t = -P.l * Φ i 1 t + P.k i * Φ (prevAgent i) 1 t
  /-- Initial condition $\Phi_i(x, 0) = \Phi_{0,i}(x)$ for $x \in [0, 1]$. -/
  ic : ∀ i : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, Φ i x 0 = Φ₀ i x

namespace IsClosedLoopSolution

variable {N : ℕ} [NeZero N] {P : MASParams N}
  {u v qHat : Fin N → ℝ → ℝ → ℝ} {uRef : ℝ → ℝ → ℝ}
  {f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
  {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ}

/-- Every closed-loop solution induces a classical solution of the tracking error
$\widetilde{u}^{(i)}$-system (Equation (9)). -/
theorem toIsTrackingErrorSolution
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀) :
    IsTrackingErrorSolution P (trackingError u uRef) qHat f q d₀ d₁
      (trackingErrorInit u₀ uRef₀) where
  regularity i := by
    rw [show trackingError u uRef i = fun x t ↦ u i x t - uRef x t from
      funext₂ (trackingError_def u uRef i)]
    exact (hcl.agent_sol i).regularity.sub hcl.ref_sol.regularity
  pde i x hx t ht := by
    have hu := (hcl.agent_sol i).regularity; have hr := hcl.ref_sol.regularity
    rw [show trackingError u uRef i = fun y s ↦ u i y s - uRef y s from
      funext₂ (trackingError_def u uRef i)]
    rw [partialT_sub hu hr (Ioo_subset_Icc_self hx) ht.le,
      partialXX_sub hu hr (Ioo_subset_Icc_self hx) ht.le,
      (hcl.agent_sol i).pde x hx t ht, hcl.ref_sol.pde x hx t ht]; ring
  bc_left i t ht := by
    rw [trackingError_def, (hcl.agent_sol i).bc_left t ht, hcl.ref_sol.bc_left t ht,
      controlU0_def]; ring
  bc_right i t ht := by
    have hu := (hcl.agent_sol i).regularity; have hr := hcl.ref_sol.regularity
    rw [show trackingError u uRef i = fun y s ↦ u i y s - uRef y s from
        funext₂ (trackingError_def u uRef i),
      show trackingError u uRef (prevAgent i) = fun y s ↦ u (prevAgent i) y s - uRef y s from
        funext₂ (trackingError_def u uRef (prevAgent i))]
    rw [partialX_sub (hu.differentiable_x t ht.le) (hr.differentiable_x t ht.le)
        ⟨zero_le_one, le_rfl⟩,
      (hcl.agent_sol i).bc_right t ht, hcl.ref_sol.bc_right t ht, controlU1_def]; ring
  ic i x hx := by
    rw [trackingError_def, trackingErrorInit_def,
      (hcl.agent_sol i).ic x hx, hcl.ref_sol.ic x hx]

/-- Every closed-loop solution induces a classical solution of the pairwise synchronization error
$\widetilde{u}^{(i,j)}$-system (Equation (10)). -/
theorem toIsSyncErrorSolution
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀) :
    IsSyncErrorSolution P (syncError u) (trackingError u uRef) qHat f q d₀ d₁
      (syncErrorInit u₀) where
  regularity i j := by
    rw [show syncError u i j = fun x t ↦ u i x t - u j x t from funext₂ (syncError_def u i j)]
    exact (hcl.agent_sol i).regularity.sub (hcl.agent_sol j).regularity
  pde i j x hx t ht := by
    have hui := (hcl.agent_sol i).regularity; have huj := (hcl.agent_sol j).regularity
    rw [show syncError u i j = fun y s ↦ u i y s - u j y s from funext₂ (syncError_def u i j)]
    rw [partialT_sub hui huj (Ioo_subset_Icc_self hx) ht.le,
      partialXX_sub hui huj (Ioo_subset_Icc_self hx) ht.le, fieldDiff_def,
      (hcl.agent_sol i).pde x hx t ht, (hcl.agent_sol j).pde x hx t ht]; ring
  bc_left i j t ht := by
    rw [syncError_def, signalDiff_def, signalDiff_def,
      (hcl.agent_sol i).bc_left t ht, (hcl.agent_sol j).bc_left t ht,
      controlU0_def, controlU0_def]; ring
  bc_right i j t ht := by
    have hui := (hcl.agent_sol i).regularity; have huj := (hcl.agent_sol j).regularity
    rw [show syncError u i j = fun y s ↦ u i y s - u j y s from funext₂ (syncError_def u i j)]
    rw [partialX_sub (hui.differentiable_x t ht.le) (huj.differentiable_x t ht.le)
        ⟨zero_le_one, le_rfl⟩,
      (hcl.agent_sol i).bc_right t ht, (hcl.agent_sol j).bc_right t ht,
      signalDiff_def, controlU1_def, controlU1_def, trackingError_def, trackingError_def]; ring
  ic i j x hx := by
    rw [syncError_def, syncErrorInit_def, (hcl.agent_sol i).ic x hx, (hcl.agent_sol j).ic x hx]

/-- Every closed-loop solution induces a classical solution of the decoupled
$w^{(i)} = u^{(i)} - v^{(i)}$ system (Equation (31)). -/
theorem toIsDecoupledWSystemSolution
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀) (i : Fin N) :
    IsDecoupledWSystemSolution P (decoupledW u v i) (f i) (q i) (decoupledWInit u₀ v₀ i) where
  regularity := by
    rw [show decoupledW u v i = fun x t ↦ u i x t - v i x t from
      funext₂ (decoupledW_def u v i)]
    exact (hcl.agent_sol i).regularity.sub (hcl.aux_sol i).regularity
  pde x hx t ht := by
    have hu := (hcl.agent_sol i).regularity; have hv := (hcl.aux_sol i).regularity
    rw [show decoupledW u v i = fun y s ↦ u i y s - v i y s from
      funext₂ (decoupledW_def u v i)]
    rw [partialT_sub hu hv (Ioo_subset_Icc_self hx) ht.le,
      partialXX_sub hu hv (Ioo_subset_Icc_self hx) ht.le,
      (hcl.agent_sol i).pde x hx t ht, (hcl.aux_sol i).pde x hx t ht]; ring
  bc_left t ht := by
    rw [decoupledW_def, (hcl.agent_sol i).bc_left t ht, (hcl.aux_sol i).bc_left t ht]; ring
  bc_right t ht := by
    have hu := (hcl.agent_sol i).regularity; have hv := (hcl.aux_sol i).regularity
    rw [show decoupledW u v i = fun y s ↦ u i y s - v i y s from
      funext₂ (decoupledW_def u v i)]
    rw [partialX_sub (hu.differentiable_x t ht.le) (hv.differentiable_x t ht.le)
        ⟨zero_le_one, le_rfl⟩,
      (hcl.agent_sol i).bc_right t ht, (hcl.aux_sol i).bc_right t ht]; ring
  ic x hx := by
    rw [decoupledW_def, decoupledWInit_def,
      (hcl.agent_sol i).ic x hx, (hcl.aux_sol i).ic x hx]

/-- Every closed-loop solution induces a classical solution of the auxiliary observer error
$\widetilde{q}^{(i)} = u^{(i)} - v^{(i)} - \hat{q}^{(i)}$ system (Equation (34)). -/
theorem toIsObserverErrorSolution
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀) (i : Fin N) :
    IsObserverErrorSolution P (observerErrorField u v qHat i) (f i)
      (observerErrorInit u₀ v₀ qHat₀ i) where
  regularity := by
    rw [show observerErrorField u v qHat i = fun x t ↦ u i x t - v i x t - qHat i x t from
      funext₂ (observerErrorField_def u v qHat i)]
    exact ((hcl.agent_sol i).regularity.sub (hcl.aux_sol i).regularity).sub
      (hcl.obs_sol i).regularity
  pde x hx t ht := by
    have hw := (hcl.toIsDecoupledWSystemSolution i).regularity
    have hq := (hcl.obs_sol i).regularity
    rw [show observerErrorField u v qHat i = fun y s ↦ decoupledW u v i y s - qHat i y s from
      funext₂ fun y s ↦ by rw [observerErrorField_def, decoupledW_def]]
    rw [partialT_sub hw hq (Ioo_subset_Icc_self hx) ht.le,
      partialXX_sub hw hq (Ioo_subset_Icc_self hx) ht.le,
      (hcl.toIsDecoupledWSystemSolution i).pde x hx t ht, (hcl.obs_sol i).pde x hx t ht]; ring
  bc_left t ht := by
    have hu := (hcl.agent_sol i).regularity; have hv := (hcl.aux_sol i).regularity
    have hw := (hcl.toIsDecoupledWSystemSolution i).regularity
    have hq := (hcl.obs_sol i).regularity
    rw [show observerErrorField u v qHat i = fun y s ↦ decoupledW u v i y s - qHat i y s from
      funext₂ fun y s ↦ by rw [observerErrorField_def, decoupledW_def]]
    rw [partialX_sub (hw.differentiable_x t ht.le) (hq.differentiable_x t ht.le)
        ⟨le_rfl, zero_le_one⟩,
      show decoupledW u v i = fun y s ↦ u i y s - v i y s from funext₂ (decoupledW_def u v i),
      partialX_sub (hu.differentiable_x t ht.le) (hv.differentiable_x t ht.le)
        ⟨le_rfl, zero_le_one⟩,
      (hcl.obs_sol i).bc_left t ht, agentOutputY_def, auxVOutputY_def]; ring
  bc_right t ht := by
    have hw := (hcl.toIsDecoupledWSystemSolution i).regularity
    have hq := (hcl.obs_sol i).regularity
    rw [show observerErrorField u v qHat i = fun y s ↦ decoupledW u v i y s - qHat i y s from
      funext₂ fun y s ↦ by rw [observerErrorField_def, decoupledW_def]]
    rw [partialX_sub (hw.differentiable_x t ht.le) (hq.differentiable_x t ht.le)
        ⟨zero_le_one, le_rfl⟩,
      (hcl.toIsDecoupledWSystemSolution i).bc_right t ht, (hcl.obs_sol i).bc_right t ht]; ring
  ic x hx := by
    rw [observerErrorField_def, observerErrorInit_def,
      (hcl.agent_sol i).ic x hx, (hcl.aux_sol i).ic x hx, (hcl.obs_sol i).ic x hx]

/-- Boundary identity $q^{(i)}(t) - \hat{q}^{(i)}(0, t) = \widetilde{q}^{(i)}(0, t)$ at $x = 0$
for all $t > 0$ (Equation (40)). -/
theorem q_sub_qHat_zero_eq_observerErrorField_zero
    (hcl : IsClosedLoopSolution P u v qHat uRef f q d₀ d₁ r u₀ v₀ qHat₀ uRef₀)
    (i : Fin N) {t : ℝ} (ht : 0 < t) :
    q i t - qHat i 0 t = observerErrorField u v qHat i 0 t := by
  rw [observerErrorField_def, (hcl.agent_sol i).bc_left t ht, (hcl.aux_sol i).bc_left t ht]; ring

end IsClosedLoopSolution

/-! ### Section 2: Exponential-linear classical parabolic fields and non-vacuity family -/

theorem partialX_exp_linear (c₀ γ a b : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    partialX (fun y s ↦ c₀ * Real.exp (γ * s) * (a + b * y)) x t =
      c₀ * Real.exp (γ * t) * b := by
  have h1 : HasDerivAt (fun z : ℝ ↦ a + b * z) (0 + b * 1) x :=
    (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)
  exact partialX_eq_of_hasDerivAt hx ((h1.const_mul (c₀ * Real.exp (γ * t))).congr_deriv
    (by ring))

theorem partialXX_exp_linear (c₀ γ a b : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    partialXX (fun y s ↦ c₀ * Real.exp (γ * s) * (a + b * y)) x t = 0 := by
  have hd1 : Set.EqOn (fun y ↦ partialX (fun z s ↦ c₀ * Real.exp (γ * s) * (a + b * z)) y t)
      (fun _ ↦ c₀ * Real.exp (γ * t) * b) (Icc 0 1) := fun y hy ↦
    partialX_exp_linear c₀ γ a b hy t
  rw [partialXX_def, derivWithin_congr hd1 (hd1 hx)]
  exact (hasDerivAt_const x (c₀ * Real.exp (γ * t) * b)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

theorem partialT_exp_linear (c₀ γ a b x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    partialT (fun y s ↦ c₀ * Real.exp (γ * s) * (a + b * y)) x t =
      c₀ * (Real.exp (γ * t) * γ) * (a + b * x) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (Real.exp (γ * t) * γ) t :=
    ((hasDerivAt_id t).const_mul γ).exp.congr_deriv (by simp [id])
  exact partialT_eq_of_hasDerivAt ht ((h1.const_mul c₀).mul_const (a + b * x))

theorem isClassicalParabolicField_exp_linear (c₀ γ a b : ℝ) :
    IsClassicalParabolicField (fun x t ↦ c₀ * Real.exp (γ * t) * (a + b * x)) where
  continuousOn :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
      (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn
  differentiable_x _ _ :=
    ((differentiable_const _).mul
      ((differentiable_const a).add (differentiable_id.const_mul b))).differentiableOn
  differentiable_xx t _ := by
    have hd1 : Set.EqOn (fun y ↦ partialX (fun z s ↦ c₀ * Real.exp (γ * s) * (a + b * z)) y t)
        (fun _ ↦ c₀ * Real.exp (γ * t) * b) (Icc 0 1) := fun y hy ↦
      partialX_exp_linear c₀ γ a b hy t
    exact (differentiable_const _).differentiableOn.congr hd1
  differentiable_t x _ :=
    (((differentiable_id.const_mul γ).exp.const_mul c₀).mul_const (a + b * x)).differentiableOn
  continuousOn_partialX :=
    (((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
      continuous_const).continuousOn).congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦
      partialX_exp_linear c₀ γ a b hx t
  continuousOn_partialXX :=
    continuousOn_const.congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦ partialXX_exp_linear c₀ γ a b hx t
  continuousOn_partialT :=
    (((continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul continuous_const)).mul
      (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn).congr
      fun ⟨x, t⟩ ⟨_, ht⟩ ↦ partialT_exp_linear c₀ γ a b x ht

/-- Explicit family of non-trivial exponential-linear closed-loop classical solutions and
compatible initial data for any parameter tuple with $l = 1$. -/
theorem closedLoop_exp_linear_family {N : ℕ} [NeZero N] (P : MASParams N)
    (hl : P.l = 1) (u_c v_c q_c : ℝ) (huvq : u_c - v_c = q_c) :
    IsClosedLoopSolution P
      (fun _ x t ↦ u_c * Real.exp (-P.lam * t) * (1 + (-1 / 2) * x))
      (fun _ x t ↦ v_c * Real.exp (-P.lam * t) * (1 + (-1 / 2) * x))
      (fun _ x t ↦ q_c * Real.exp (-P.lam * t) * (1 + (-1 / 2) * x))
      (fun x t ↦ u_c * Real.exp (-P.lam * t) * (1 + (-1 / 2) * x))
      (fun _ _ _ ↦ 0) (fun _ t ↦ q_c * Real.exp (-P.lam * t))
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun t ↦ u_c * Real.exp (-P.lam * t))
      (fun _ x ↦ u_c * (1 + (-1 / 2) * x)) (fun _ x ↦ v_c * (1 + (-1 / 2) * x))
      (fun _ x ↦ q_c * (1 + (-1 / 2) * x)) (fun x ↦ u_c * (1 + (-1 / 2) * x)) ∧
    SatisfiesCompatibilityConditions P
      (fun _ x ↦ u_c * (1 + (-1 / 2) * x)) (fun _ x ↦ v_c * (1 + (-1 / 2) * x))
      (fun _ x ↦ q_c * (1 + (-1 / 2) * x)) (fun x ↦ u_c * (1 + (-1 / 2) * x))
      (fun _ t ↦ q_c * Real.exp (-P.lam * t)) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun t ↦ u_c * Real.exp (-P.lam * t)) := by
  have hd_lin : ∀ c : ℝ, deriv (fun x : ℝ ↦ c * (1 + (-1 / 2) * x)) 1 = c * (-1 / 2) := fun c ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (-1 / 2) * x) (0 + (-1 / 2) * 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (1 : ℝ)).const_mul (-1 / 2 : ℝ))
    rw [(h1.const_mul c).deriv]; ring
  have hx0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hx1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · refine
      { agent_sol := fun _ ↦
          { regularity := isClassicalParabolicField_exp_linear u_c (-P.lam) 1 (-1 / 2)
            continuousOn_f := continuousOn_const
            pde := fun x hx t ht ↦ by
              rw [partialT_exp_linear _ _ _ _ x ht.le,
                partialXX_exp_linear _ _ _ _ (Ioo_subset_Icc_self hx)]; ring
            bc_left := fun t _ ↦ by rw [controlU0_def]; ring
            bc_right := fun t _ ↦ by
              rw [controlU1_def, partialX_exp_linear _ _ _ _ hx1, hl]; ring
            ic := fun x _ ↦ by simp only [mul_zero, Real.exp_zero]; ring }
        ref_sol :=
          { regularity := isClassicalParabolicField_exp_linear u_c (-P.lam) 1 (-1 / 2)
            continuousOn_r := (continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
            pde := fun x hx t ht ↦ by
              rw [partialT_exp_linear _ _ _ _ x ht.le,
                partialXX_exp_linear _ _ _ _ (Ioo_subset_Icc_self hx)]; ring
            bc_left := fun t _ ↦ by ring
            bc_right := fun t _ ↦ by rw [partialX_exp_linear _ _ _ _ hx1, hl]; ring
            ic := fun x _ ↦ by simp only [mul_zero, Real.exp_zero]; ring }
        aux_sol := fun _ ↦
          { regularity := isClassicalParabolicField_exp_linear v_c (-P.lam) 1 (-1 / 2)
            pde := fun x hx t ht ↦ by
              rw [partialT_exp_linear _ _ _ _ x ht.le,
                partialXX_exp_linear _ _ _ _ (Ioo_subset_Icc_self hx)]; ring
            bc_left := fun t _ ↦ by rw [controlU0_def, ← huvq]; ring
            bc_right := fun t _ ↦ by
              rw [controlU1_def, partialX_exp_linear _ _ _ _ hx1, hl]; ring
            ic := fun x _ ↦ by simp only [mul_zero, Real.exp_zero]; ring }
        obs_sol := fun _ ↦
          { regularity := isClassicalParabolicField_exp_linear q_c (-P.lam) 1 (-1 / 2)
            pde := fun x hx t ht ↦ by
              rw [partialT_exp_linear _ _ _ _ x ht.le,
                partialXX_exp_linear _ _ _ _ (Ioo_subset_Icc_self hx)]; ring
            bc_left := fun t _ ↦ by
              rw [agentOutputY_def, auxVOutputY_def, partialX_exp_linear _ _ _ _ hx0,
                partialX_exp_linear _ _ _ _ hx0, partialX_exp_linear _ _ _ _ hx0, ← huvq]; ring
            bc_right := fun t _ ↦ by rw [partialX_exp_linear _ _ _ _ hx1, hl]; ring
            ic := fun x _ ↦ by simp only [mul_zero, Real.exp_zero]; ring }
        continuousOn_q := fun _ ↦ (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
        continuousOn_d₀ := fun _ ↦ continuousOn_const
        continuousOn_d₁ := fun _ ↦ continuousOn_const }
  · refine
      { cc_tracking_left := fun _ ↦ by
          rw [trackingErrorInit_def]; simp only [mul_zero, Real.exp_zero]; ring
        cc_tracking_right := fun i ↦ by
          have : (trackingErrorInit (fun _ x ↦ u_c * (1 + (-1 / 2) * x))
              (fun x ↦ u_c * (1 + (-1 / 2) * x)) i) = fun _ ↦ 0 := by
            ext x; rw [trackingErrorInit_def]; ring
          rw [this, deriv_const, trackingErrorInit_def]; ring
        cc_ref_left := by simp only [mul_zero, Real.exp_zero]; ring
        cc_ref_right := by rw [hd_lin u_c, hl]; ring
        cc_aux_left := fun _ ↦ by rw [← huvq]; simp only [mul_zero, Real.exp_zero]; ring
        cc_aux_right := fun _ ↦ by rw [hd_lin v_c, hl]; ring }

end Papers.arxiv_2605_19992

end
