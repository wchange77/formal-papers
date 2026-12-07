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

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2605_19992.ClosedLoop

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Boundary Coupling Matrix $B$, Scalar Domains, and Tracking Boundary Lifting

This module formalizes the boundary coupling matrix $B$, the scalar lifted operator domains and
PDE predicates, the quadratic lifting calculus primitives, and the tracking-error boundary lifting
transformation from Section 4.1 of Yongchun Bi, Jun Zheng, Guchuan Zhu, and Jiye Zhang, *Robust
synchronization for multi-agent systems governed by PDEs with observable and unobservable
disturbances* (`arXiv:2605.19992v1`):

1. **Boundary coupling matrix $B$**: `boundaryCouplingMatrix` ($B = -l I_N + [k_i \delta_{j,
   i-1}]_{N \times N}$), componentwise product `boundaryCouplingMatrix_mulVec_apply`, and strict
   negativity of column sums (`sum_col_boundaryCouplingMatrix_neg`).
2. **Scalar lifted operator domains and PDE predicates**: `InScalarDROperatorDomain`,
   `InScalarNROperatorDomain`, `IsLiftedScalarDRSolution`, and `IsLiftedScalarNRSolution`.
3. **Quadratic lifting calculus**: `quadLift`, parabolic regularity preservation
   `isClassicalParabolicField_quadLift`, and bidirectional PDE equivalence
   `scalar_dr_quadLift_iff`.
4. **Tracking error lift (Section 4.1, Eqs. (18)–(19))**: `trackingBoundaryQ`, `trackingLiftH`,
   `trackingLiftedPhi`, `trackingLiftedF`, `trackingLiftedInit`, bidirectional equivalence
   `trackingLiftedPhi_iff_isTrackingErrorSolution`, and compatibility lemma
   `trackingLiftedInit_compatibility`.

## Main declarations

* `Papers.arxiv_2605_19992.boundaryCouplingMatrix`,
  `Papers.arxiv_2605_19992.sum_col_boundaryCouplingMatrix_neg`
* `Papers.arxiv_2605_19992.InScalarDROperatorDomain`,
  `Papers.arxiv_2605_19992.InScalarNROperatorDomain`,
  `Papers.arxiv_2605_19992.IsLiftedScalarDRSolution`,
  `Papers.arxiv_2605_19992.IsLiftedScalarNRSolution`
* `Papers.arxiv_2605_19992.quadLift`,
  `Papers.arxiv_2605_19992.isClassicalParabolicField_quadLift`,
  `Papers.arxiv_2605_19992.scalar_dr_quadLift_iff`
* `Papers.arxiv_2605_19992.trackingLiftH`, `Papers.arxiv_2605_19992.trackingLiftedPhi`,
  `Papers.arxiv_2605_19992.trackingLiftedPhi_iff_isTrackingErrorSolution`,
  `Papers.arxiv_2605_19992.trackingLiftedInit_compatibility`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 4.1 (lines
  634–695) and compatibility conditions (Equations (11a)–(11b), lines 472–476).

## Formalization Notes

None in this module (see `Papers.arxiv_2605_19992.ExamplesAndErrata` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Boundary coupling matrix $B$ and scalar operator domains -/

/-- The cyclic Robin boundary coupling matrix $B = -l I_N + [k_i \delta_{j,
\mathrm{prev}(i)}]_{N \times N}$ governing the right boundary condition $\widetilde{\nu}_x(1,
t) = B \widetilde{\nu}(1, t) + D(t)$ in Section 4.1. -/
def boundaryCouplingMatrix {N : ℕ} [NeZero N] (P : MASParams N) : Matrix (Fin N) (Fin N) ℝ :=
  -P.l • (1 : Matrix (Fin N) (Fin N) ℝ) +
    Matrix.of (fun i j ↦ if j = prevAgent i then P.k i else 0)

theorem boundaryCouplingMatrix_def {N : ℕ} [NeZero N] (P : MASParams N) :
    boundaryCouplingMatrix P =
      -P.l • (1 : Matrix (Fin N) (Fin N) ℝ) +
        Matrix.of (fun i j ↦ if j = prevAgent i then P.k i else 0) := by
  unfold boundaryCouplingMatrix; rfl

@[simp] theorem boundaryCouplingMatrix_apply {N : ℕ} [NeZero N] (P : MASParams N) (i j : Fin N) :
    boundaryCouplingMatrix P i j =
      (if i = j then -P.l else 0) + (if j = prevAgent i then P.k i else 0) := by
  dsimp [boundaryCouplingMatrix, Matrix.one_apply]; split_ifs <;> ring

theorem prevAgent_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N) : prevAgent i ≠ i := by
  intro h
  rw [prevAgent_def] at h
  have hval : (i.val + N - 1) % N = i.val := congrArg Fin.val h
  have hi := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · have h1 : i.val + N - 1 = (i.val - 1) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega

theorem boundaryCouplingMatrix_diag_of_ne {N : ℕ} [NeZero N] (P : MASParams N)
    (i : Fin N) (hne : prevAgent i ≠ i) : boundaryCouplingMatrix P i i = -P.l := by
  rw [boundaryCouplingMatrix_apply]; simp [hne.symm]

theorem boundaryCouplingMatrix_diag {N : ℕ} [NeZero N] (P : MASParams N)
    (hN : 2 ≤ N) (i : Fin N) : boundaryCouplingMatrix P i i = -P.l :=
  boundaryCouplingMatrix_diag_of_ne P i (prevAgent_ne_self hN i)

theorem boundaryCouplingMatrix_prevAgent_of_ne {N : ℕ} [NeZero N] (P : MASParams N)
    (i : Fin N) (hne : prevAgent i ≠ i) : boundaryCouplingMatrix P i (prevAgent i) = P.k i := by
  rw [boundaryCouplingMatrix_apply]; simp [hne.symm]

theorem boundaryCouplingMatrix_prevAgent {N : ℕ} [NeZero N] (P : MASParams N)
    (hN : 2 ≤ N) (i : Fin N) : boundaryCouplingMatrix P i (prevAgent i) = P.k i :=
  boundaryCouplingMatrix_prevAgent_of_ne P i (prevAgent_ne_self hN i)

theorem boundaryCouplingMatrix_eq_zero {N : ℕ} [NeZero N] (P : MASParams N)
    (i j : Fin N) (hji : j ≠ i) (hjp : j ≠ prevAgent i) : boundaryCouplingMatrix P i j = 0 := by
  rw [boundaryCouplingMatrix_apply]; simp [hji.symm, hjp]

/-- For every $N \ge 1$ and vector $w \in \mathbb{R}^N$, the $i$-th component of $B w$ is $-l
w_i + k_i w_{i-1}$. -/
@[simp] theorem boundaryCouplingMatrix_mulVec_apply {N : ℕ} [NeZero N] (P : MASParams N)
    (w : Fin N → ℝ) (i : Fin N) :
    (boundaryCouplingMatrix P).mulVec w i = -P.l * w i + P.k i * w (prevAgent i) := by
  dsimp [Matrix.mulVec, dotProduct]
  simp only [boundaryCouplingMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq']; simp

/-- Column sum of the boundary coupling matrix $B$: $\sum_{i=1}^N b_{i,j} = -l + k_{j+1}$. -/
theorem sum_col_boundaryCouplingMatrix {N : ℕ} [NeZero N] (P : MASParams N) (j : Fin N) :
    ∑ i : Fin N, boundaryCouplingMatrix P i j = -P.l + P.k (nextAgent j) := by
  simp only [boundaryCouplingMatrix_apply, Finset.sum_add_distrib]
  have hiff : ∀ i : Fin N, (j = prevAgent i) ↔ (i = nextAgent j) := fun i ↦
    ⟨fun h ↦ by rw [h, nextAgent_prevAgent], fun h ↦ by rw [h, prevAgent_nextAgent]⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ -P.l),
    Finset.sum_ite_eq' Finset.univ (nextAgent j) (fun i ↦ P.k i)]
  simp

/-- Every column sum of $B$ is strictly negative since $k_i < l$ for all $i$. -/
theorem sum_col_boundaryCouplingMatrix_neg {N : ℕ} [NeZero N] (P : MASParams N) (j : Fin N) :
    ∑ i : Fin N, boundaryCouplingMatrix P i j < 0 := by
  rw [sum_col_boundaryCouplingMatrix]; linarith [P.k_lt_l (nextAgent j)]

theorem InOperatorDomain.bc_right_mulVec {N : ℕ} [NeZero N] {P : MASParams N}
    {Φ : Fin N → ℝ → ℝ} (hΦ : InOperatorDomain P Φ) (i : Fin N) :
    derivWithin (Φ i) (Icc 0 1) 1 = (boundaryCouplingMatrix P).mulVec (fun j ↦ Φ j 1) i := by
  rw [boundaryCouplingMatrix_mulVec_apply, hΦ.bc_right i]

/-- Classical spatial domain $D(\mathcal{A}_{\mathrm{ref}}) \cap C^2([0, 1])$ for the scalar
homogeneous Dirichlet–Robin operator: $\psi(0) = 0$ and $\psi'(1) = -l \psi(1)$. -/
structure InScalarDROperatorDomain {N : ℕ} (P : MASParams N) (ψ : ℝ → ℝ) : Prop where
  /-- First-order spatial differentiability of $\psi$ on $[0, 1]$. -/
  differentiable_x : DifferentiableOn ℝ ψ (Icc 0 1)
  /-- Second-order spatial differentiability of $\psi$ on $[0, 1]$. -/
  differentiable_xx : DifferentiableOn ℝ (derivWithin ψ (Icc 0 1)) (Icc 0 1)
  /-- Continuity of $\psi''$ on $[0, 1]$. -/
  continuousOn_xx : ContinuousOn (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)
  /-- Homogeneous left Dirichlet condition $\psi(0) = 0$. -/
  bc_left : ψ 0 = 0
  /-- Homogeneous right Robin condition $\psi'(1) = -l \psi(1)$. -/
  bc_right : derivWithin ψ (Icc 0 1) 1 = -P.l * ψ 1

/-- Classical spatial domain $D(\hat{\mathcal{A}}) \cap C^2([0, 1])$ for the scalar
homogeneous Neumann–Robin observer operator: $\psi'(0) = 0$ and $\psi'(1) = -l \psi(1)$. -/
structure InScalarNROperatorDomain {N : ℕ} (P : MASParams N) (ψ : ℝ → ℝ) : Prop where
  /-- First-order spatial differentiability of $\psi$ on $[0, 1]$. -/
  differentiable_x : DifferentiableOn ℝ ψ (Icc 0 1)
  /-- Second-order spatial differentiability of $\psi$ on $[0, 1]$. -/
  differentiable_xx : DifferentiableOn ℝ (derivWithin ψ (Icc 0 1)) (Icc 0 1)
  /-- Continuity of $\psi''$ on $[0, 1]$. -/
  continuousOn_xx : ContinuousOn (derivWithin (derivWithin ψ (Icc 0 1)) (Icc 0 1)) (Icc 0 1)
  /-- Homogeneous left Neumann condition $\psi'(0) = 0$. -/
  bc_left : derivWithin ψ (Icc 0 1) 0 = 0
  /-- Homogeneous right Robin condition $\psi'(1) = -l \psi(1)$. -/
  bc_right : derivWithin ψ (Icc 0 1) 1 = -P.l * ψ 1

/-- Classical solution predicate for a lifted scalar parabolic PDE with homogeneous
Dirichlet–Robin boundary conditions $\phi(0, t) = 0$ and $\phi_x(1, t) = -l \phi(1, t)$. -/
structure IsLiftedScalarDRSolution {N : ℕ} (P : MASParams N)
    (φ F : ℝ → ℝ → ℝ) (φ₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $\phi$. -/
  regularity : IsClassicalParabolicField φ
  /-- Parabolic PDE $\phi_t = \alpha \phi_{xx} - \lambda \phi + F$ on $Q_\infty$. -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT φ x t = P.α * partialXX φ x t - P.lam * φ x t + F x t
  /-- Homogeneous left Dirichlet boundary condition $\phi(0, t) = 0$ for $t > 0$. -/
  bc_left : ∀ t : ℝ, 0 < t → φ 0 t = 0
  /-- Homogeneous right Robin boundary condition $\phi_x(1, t) = -l \phi(1, t)$ for $t > 0$. -/
  bc_right : ∀ t : ℝ, 0 < t → partialX φ 1 t = -P.l * φ 1 t
  /-- Initial condition $\phi(x, 0) = \phi_0(x)$ for $x \in [0, 1]$. -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, φ x 0 = φ₀ x

/-- Classical solution predicate for a lifted scalar parabolic PDE with homogeneous
Neumann–Robin boundary conditions $\hat{\phi}_x(0, t) = 0$ and
$\hat{\phi}_x(1, t) = -l \hat{\phi}(1, t)$. -/
structure IsLiftedScalarNRSolution {N : ℕ} (P : MASParams N)
    (φ F : ℝ → ℝ → ℝ) (φ₀ : ℝ → ℝ) : Prop where
  /-- Classical parabolic regularity of $\hat{\phi}$. -/
  regularity : IsClassicalParabolicField φ
  /-- Parabolic PDE $\hat{\phi}_t = \alpha \hat{\phi}_{xx} - \lambda \hat{\phi} + F$ on
  $Q_\infty$. -/
  pde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    partialT φ x t = P.α * partialXX φ x t - P.lam * φ x t + F x t
  /-- Homogeneous left Neumann boundary condition $\hat{\phi}_x(0, t) = 0$ for $t > 0$. -/
  bc_left : ∀ t : ℝ, 0 < t → partialX φ 0 t = 0
  /-- Homogeneous right Robin boundary condition $\hat{\phi}_x(1, t) = -l \hat{\phi}(1, t)$ for
  $t > 0$. -/
  bc_right : ∀ t : ℝ, 0 < t → partialX φ 1 t = -P.l * φ 1 t
  /-- Initial condition $\hat{\phi}(x, 0) = \phi_0(x)$ for $x \in [0, 1]$. -/
  ic : ∀ x ∈ Icc (0 : ℝ) 1, φ x 0 = φ₀ x

/-! ### Section 2: Quadratic lifting calculus primitives -/

/-- Canonical quadratic boundary lifting function $h(x, t) := a(t) + (x^2 - x) b(t)$, satisfying
$h(0, t) = h(1, t) = a(t)$ and $h_x(1, t) = b(t)$. -/
def quadLift (a b : ℝ → ℝ) (x t : ℝ) : ℝ := a t + (x ^ 2 - x) * b t

theorem quadLift_def (a b : ℝ → ℝ) (x t : ℝ) :
    quadLift a b x t = a t + (x ^ 2 - x) * b t := by unfold quadLift; rfl

@[simp] theorem quadLift_zero (a b : ℝ → ℝ) (t : ℝ) : quadLift a b 0 t = a t := by
  dsimp [quadLift]; ring

@[simp] theorem quadLift_one (a b : ℝ → ℝ) (t : ℝ) : quadLift a b 1 t = a t := by
  dsimp [quadLift]; ring

theorem hasDerivAt_quadLift_x (a b : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ quadLift a b y t) ((2 * x - 1) * b t) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - y) (2 * x - 1) x := by
    simpa [pow_one] using (hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id x)
  exact ((hasDerivAt_const x (a t)).fun_add (h1.mul_const (b t))).congr_deriv (by ring)

@[simp] theorem partialX_quadLift (a b : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    partialX (quadLift a b) x t = (2 * x - 1) * b t :=
  partialX_eq_of_hasDerivAt hx (hasDerivAt_quadLift_x a b x t)

@[simp] theorem partialXX_quadLift (a b : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    partialXX (quadLift a b) x t = 2 * b t := by
  have hd1 : Set.EqOn (fun y ↦ partialX (quadLift a b) y t) (fun y ↦ (2 * y - 1) * b t)
      (Icc 0 1) := fun y hy ↦ partialX_quadLift a b hy t
  rw [partialXX_def, derivWithin_congr hd1 (hd1 hx)]
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_sub (hasDerivAt_const x (1 : ℝ))
  exact ((h1.mul_const (b t)).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma continuousOn_comp_qBarInfty {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) qBarInfty :=
  hf.comp continuousOn_snd fun _ hp ↦ hp.2

/-- Classical parabolic regularity `IsClassicalParabolicField` for `quadLift a b` when $a, b \in
C^1([0, \infty))$. -/
theorem isClassicalParabolicField_quadLift {a b : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ici 0)) (hb_cont : ContinuousOn b (Ici 0))
    (ha_diff : DifferentiableOn ℝ a (Ici 0)) (hb_diff : DifferentiableOn ℝ b (Ici 0))
    (ha_dcont : ContinuousOn (derivWithin a (Ici 0)) (Ici 0))
    (hb_dcont : ContinuousOn (derivWithin b (Ici 0)) (Ici 0)) :
    IsClassicalParabolicField (quadLift a b) where
  continuousOn := by
    have hpoly : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1) qBarInfty :=
      (continuousOn_fst.pow 2).fun_sub continuousOn_fst
    exact (continuousOn_comp_qBarInfty ha_cont).fun_add
      (hpoly.fun_mul (continuousOn_comp_qBarInfty hb_cont))
  differentiable_x t _ := fun x _ ↦
    (hasDerivAt_quadLift_x a b x t).differentiableAt.differentiableWithinAt
  differentiable_xx t _ := by
    have hd1 : Set.EqOn (fun y ↦ partialX (quadLift a b) y t) (fun y ↦ (2 * y - 1) * b t)
        (Icc 0 1) := fun y hy ↦ partialX_quadLift a b hy t
    exact (((((differentiable_id.const_mul 2).fun_sub (differentiable_const 1))).mul_const
      (b t)).differentiableOn).congr hd1
  differentiable_t x _ := (ha_diff.fun_add (hb_diff.const_mul (x ^ 2 - x)))
  continuousOn_partialX :=
    (((continuousOn_fst.const_mul 2).fun_sub continuousOn_const).fun_mul
      (continuousOn_comp_qBarInfty hb_cont)).congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦
      partialX_quadLift a b hx t
  continuousOn_partialXX :=
    ((continuousOn_comp_qBarInfty hb_cont).const_mul 2).congr fun ⟨x, t⟩ ⟨hx, _⟩ ↦
      partialXX_quadLift a b hx t
  continuousOn_partialT := by
    have hpoly : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1) qBarInfty :=
      (continuousOn_fst.pow 2).fun_sub continuousOn_fst
    refine ((continuousOn_comp_qBarInfty ha_dcont).fun_add
      (hpoly.fun_mul (continuousOn_comp_qBarInfty hb_dcont))).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    dsimp only [Function.uncurry]; rw [partialT_def]
    exact ((ha_diff t ht).hasDerivWithinAt.fun_add
      ((hb_diff t ht).hasDerivWithinAt.const_mul (x ^ 2 - x))).derivWithin
      (uniqueDiffOn_Ici 0 t ht)

/-- Generic quadratic lifting equivalence reducing a nonhomogeneous scalar Dirichlet–Robin parabolic
PDE $u(0, t) = a(t)$, $u_x(1, t) = -l u(1, t) + g(t)$ to `IsLiftedScalarDRSolution`. -/
theorem scalar_dr_quadLift_iff {N : ℕ} (P : MASParams N)
    (u src : ℝ → ℝ → ℝ) (u₀ a g : ℝ → ℝ)
    (H phi F : ℝ → ℝ → ℝ) (phi₀ : ℝ → ℝ)
    (hH : H = quadLift a (fun s ↦ -P.l * a s + g s))
    (hphi : phi = fun x t ↦ u x t - H x t)
    (hF : F = fun x t ↦ src x t + P.α * partialXX H x t - P.lam * H x t - partialT H x t)
    (hphi₀ : phi₀ = fun x ↦ u₀ x - H x 0)
    (ha_cont : ContinuousOn a (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (ha_diff : DifferentiableOn ℝ a (Ici 0)) (hg_diff : DifferentiableOn ℝ g (Ici 0))
    (ha_dcont : ContinuousOn (derivWithin a (Ici 0)) (Ici 0))
    (hg_dcont : ContinuousOn (derivWithin g (Ici 0)) (Ici 0)) :
    (IsClassicalParabolicField u ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
        partialT u x t = P.α * partialXX u x t - P.lam * u x t + src x t) ∧
      (∀ t : ℝ, 0 < t → u 0 t = a t) ∧
      (∀ t : ℝ, 0 < t → partialX u 1 t = -P.l * u 1 t + g t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, u x 0 = u₀ x)) ↔
    IsLiftedScalarDRSolution P phi F phi₀ := by
  let b : ℝ → ℝ := fun s ↦ -P.l * a s + g s
  have hb_cont : ContinuousOn b (Ici 0) := (ha_cont.const_mul (-P.l)).fun_add hg_cont
  have hb_diff : DifferentiableOn ℝ b (Ici 0) := (ha_diff.const_mul (-P.l)).fun_add hg_diff
  have hb_dcont : ContinuousOn (derivWithin b (Ici 0)) (Ici 0) :=
    ((ha_dcont.const_mul (-P.l)).fun_add hg_dcont).congr fun s hs ↦ by
      have ha1 := (ha_diff s hs).const_mul (-P.l)
      have hb1 := hg_diff s hs
      dsimp only [b]
      rw [derivWithin_fun_add ha1 hb1, derivWithin_const_mul _ (ha_diff s hs)]
  have hH_reg : IsClassicalParabolicField H := by
    rw [hH]
    exact isClassicalParabolicField_quadLift ha_cont hb_cont ha_diff hb_diff ha_dcont hb_dcont
  have hH0 : ∀ t, H 0 t = a t := fun t ↦ by rw [hH, quadLift_zero]
  have hH1 : ∀ t, partialX H 1 t = -P.l * H 1 t + g t := fun t ↦ by
    rw [hH, partialX_quadLift a _ ⟨zero_le_one, le_rfl⟩, quadLift_one]; ring
  have hphi_at : ∀ x t, phi x t = u x t - H x t := fun x t ↦ congrFun (congrFun hphi x) t
  have hF_at : ∀ x t, F x t =
      src x t + P.α * partialXX H x t - P.lam * H x t - partialT H x t :=
    fun x t ↦ congrFun (congrFun hF x) t
  have hphi0_at : ∀ x, phi₀ x = u₀ x - H x 0 := fun x ↦ congrFun hphi₀ x
  constructor
  · rintro ⟨hreg, hpde, hbc0, hbc1, hic⟩
    refine
      { regularity := by rw [hphi]; exact hreg.sub hH_reg
        pde := fun x hx t ht ↦ by
          rw [hphi, hF, partialT_sub hreg hH_reg (Ioo_subset_Icc_self hx) ht.le,
            partialXX_sub hreg hH_reg (Ioo_subset_Icc_self hx) ht.le, hpde x hx t ht]; ring
        bc_left := fun t ht ↦ by rw [hphi_at, hbc0 t ht, hH0 t, sub_self]
        bc_right := fun t ht ↦ by
          rw [hphi_at 1 t, hphi,
            partialX_sub (hreg.differentiable_x t ht.le) (hH_reg.differentiable_x t ht.le)
              ⟨zero_le_one, le_rfl⟩,
            hbc1 t ht, hH1 t]
          ring
        ic := fun x hx ↦ by rw [hphi_at, hphi0_at, hic x hx] }
  · intro hlift
    have hu_eq : u = fun x t ↦ phi x t + H x t := by ext x t; rw [hphi_at]; ring
    have hreg : IsClassicalParabolicField u := by rw [hu_eq]; exact hlift.regularity.add hH_reg
    refine ⟨hreg, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      have hdT : partialT u x t = partialT phi x t + partialT H x t := by
        rw [hu_eq, partialT_add hlift.regularity hH_reg (Ioo_subset_Icc_self hx) ht.le]
      have hdXX : partialXX u x t = partialXX phi x t + partialXX H x t := by
        rw [hu_eq, partialXX_add hlift.regularity hH_reg (Ioo_subset_Icc_self hx) ht.le]
      have hux : u x t = phi x t + H x t := by rw [hphi_at]; ring
      rw [hdT, hdXX, hlift.pde x hx t ht, hF_at, hux]
      ring
    · intro t ht
      have h0 := hlift.bc_left t ht
      rw [hphi_at, hH0 t] at h0; linarith
    · intro t ht
      have h1 := hlift.bc_right t ht
      have hd : partialX u 1 t = partialX (fun x s ↦ phi x s + H x s) 1 t := by rw [← hu_eq]
      rw [hd, partialX_add (hlift.regularity.differentiable_x t ht.le)
          (hH_reg.differentiable_x t ht.le) ⟨zero_le_one, le_rfl⟩, h1, hH1 t]
      have hu1 : phi 1 t + H 1 t = u 1 t := by rw [hphi_at]; ring
      rw [← hu1]; ring
    · intro x hx
      have hic := hlift.ic x hx
      rw [hphi_at, hphi0_at] at hic; linarith

/-! ### Section 3: Exact quadratic lifting for the tracking error system (Section 4.1) -/

/-- The left boundary trace $Q_i(t) := q^{(i)}(t) + d_0^{(i)}(t) - \hat{q}^{(i)}(0, t)$ of the
tracking error system in Section 4.1. -/
def trackingBoundaryQ {N : ℕ} (q d₀ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  q i t + d₀ i t - qHat i 0 t

theorem trackingBoundaryQ_def {N : ℕ} (q d₀ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (t : ℝ) :
    trackingBoundaryQ q d₀ qHat i t = q i t + d₀ i t - qHat i 0 t := by
  unfold trackingBoundaryQ; rfl

/-- Exact paper tracking-error boundary lifting function
$h_i(x, t) := Q_i(t) + (x^2 - x)\big((B Q(t))_i + d_1^{(i)}(t)\big)$ (Section 4.1, line 658). -/
def trackingLiftH {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  trackingBoundaryQ q d₀ qHat i t +
    (x ^ 2 - x) *
      ((boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j t) i +
        d₁ i t)

/-- The lifted tracking-error state $\Phi_i(x, t) := \widetilde{u}^{(i)}(x, t) - h_i(x, t)$. -/
def trackingLiftedPhi {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde qHat : Fin N → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  uTilde i x t - trackingLiftH P q d₀ d₁ qHat i x t

/-- The lifted tracking-error source term $\widetilde{F}_i(x, t) :=
f^{(i)}(x, t) + \alpha h_{i,xx}(x, t) - \lambda h_i(x, t) - h_{i,t}(x, t)$. -/
def trackingLiftedF {N : ℕ} [NeZero N] (P : MASParams N)
    (qHat f : Fin N → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  f i x t + P.α * partialXX (trackingLiftH P q d₀ d₁ qHat i) x t -
    P.lam * trackingLiftH P q d₀ d₁ qHat i x t -
    partialT (trackingLiftH P q d₀ d₁ qHat i) x t

/-- The lifted initial tracking-error datum $\Phi_{0,i}(x) := \widetilde{u}_0^{(i)}(x) - h_i(x,
0)$. -/
def trackingLiftedInit {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde₀ : Fin N → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  uTilde₀ i x - trackingLiftH P q d₀ d₁ qHat i x 0

theorem trackingLiftH_def {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    trackingLiftH P q d₀ d₁ qHat i x t =
      trackingBoundaryQ q d₀ qHat i t +
        (x ^ 2 - x) *
          ((boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j t) i +
            d₁ i t) := by unfold trackingLiftH; rfl

theorem trackingLiftedPhi_def {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde qHat : Fin N → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t =
      uTilde i x t - trackingLiftH P q d₀ d₁ qHat i x t := by unfold trackingLiftedPhi; rfl

theorem trackingLiftedF_def {N : ℕ} [NeZero N] (P : MASParams N)
    (qHat f : Fin N → ℝ → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    trackingLiftedF P qHat f q d₀ d₁ i x t =
      f i x t + P.α * partialXX (trackingLiftH P q d₀ d₁ qHat i) x t -
        P.lam * trackingLiftH P q d₀ d₁ qHat i x t -
        partialT (trackingLiftH P q d₀ d₁ qHat i) x t := by unfold trackingLiftedF; rfl

theorem trackingLiftedInit_def {N : ℕ} [NeZero N] (P : MASParams N)
    (uTilde₀ : Fin N → ℝ → ℝ) (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ)
    (i : Fin N) (x : ℝ) :
    trackingLiftedInit P uTilde₀ q d₀ d₁ qHat i x =
      uTilde₀ i x - trackingLiftH P q d₀ d₁ qHat i x 0 := by unfold trackingLiftedInit; rfl

private lemma trackingLiftH_eq_quadLift {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) :
    trackingLiftH P q d₀ d₁ qHat i =
      quadLift (trackingBoundaryQ q d₀ qHat i)
        (fun s ↦ (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i +
          d₁ i s) := rfl

@[simp] theorem trackingLiftH_zero {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    trackingLiftH P q d₀ d₁ qHat i 0 t = q i t + d₀ i t - qHat i 0 t := by
  rw [trackingLiftH_eq_quadLift, quadLift_zero, trackingBoundaryQ_def]

@[simp] theorem trackingLiftH_one {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    trackingLiftH P q d₀ d₁ qHat i 1 t = q i t + d₀ i t - qHat i 0 t := by
  rw [trackingLiftH_eq_quadLift, quadLift_one, trackingBoundaryQ_def]

@[simp] theorem partialX_trackingLiftH_one {N : ℕ} [NeZero N] (P : MASParams N)
    (q d₀ d₁ : Fin N → ℝ → ℝ) (qHat : Fin N → ℝ → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    partialX (trackingLiftH P q d₀ d₁ qHat i) 1 t =
      -P.l * trackingLiftH P q d₀ d₁ qHat i 1 t +
        P.k i * trackingLiftH P q d₀ d₁ qHat (prevAgent i) 1 t + d₁ i t := by
  rw [trackingLiftH_one, trackingLiftH_one]
  rw [trackingLiftH_eq_quadLift, partialX_quadLift _ _ ⟨zero_le_one, le_rfl⟩,
    boundaryCouplingMatrix_mulVec_apply, trackingBoundaryQ_def, trackingBoundaryQ_def]; ring

/-- Regularity of the quadratic tracking-error boundary lifting function $h_i$ under $C^1$
boundary disturbances and classical observer states. -/
theorem trackingLiftH_regularity {N : ℕ} [NeZero N] (P : MASParams N)
    {q d₀ d₁ : Fin N → ℝ → ℝ} {qHat : Fin N → ℝ → ℝ → ℝ}
    (hq_cont : ∀ i, ContinuousOn (q i) (Ici 0))
    (hd₀_cont : ∀ i, ContinuousOn (d₀ i) (Ici 0))
    (hd₁_cont : ∀ i, ContinuousOn (d₁ i) (Ici 0))
    (hq_diff : ∀ i, DifferentiableOn ℝ (q i) (Ici 0))
    (hd₀_diff : ∀ i, DifferentiableOn ℝ (d₀ i) (Ici 0))
    (hd₁_diff : ∀ i, DifferentiableOn ℝ (d₁ i) (Ici 0))
    (hq_dcont : ∀ i, ContinuousOn (derivWithin (q i) (Ici 0)) (Ici 0))
    (hd₀_dcont : ∀ i, ContinuousOn (derivWithin (d₀ i) (Ici 0)) (Ici 0))
    (hd₁_dcont : ∀ i, ContinuousOn (derivWithin (d₁ i) (Ici 0)) (Ici 0))
    (hqHat_reg : ∀ i, IsClassicalParabolicField (qHat i)) (i : Fin N) :
    IsClassicalParabolicField (trackingLiftH P q d₀ d₁ qHat i) := by
  have hx0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hqHat0_cont : ∀ j, ContinuousOn (fun s ↦ qHat j 0 s) (Ici 0) := fun j ↦
    (hqHat_reg j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hx0, hs⟩
  have hqHat0_diff : ∀ j, DifferentiableOn ℝ (fun s ↦ qHat j 0 s) (Ici 0) := fun j ↦
    (hqHat_reg j).differentiable_t 0 hx0
  have hqHat0_dcont : ∀ j, ContinuousOn (derivWithin (fun s ↦ qHat j 0 s) (Ici 0)) (Ici 0) :=
    fun j ↦ by
      rw [show derivWithin (fun s ↦ qHat j 0 s) (Ici 0) = fun s ↦ partialT (qHat j) 0 s from
        funext fun _ ↦ (partialT_def _ _ _).symm]
      exact (hqHat_reg j).continuousOn_partialT.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hx0, hs⟩
  have hQ_cont : ∀ j, ContinuousOn (trackingBoundaryQ q d₀ qHat j) (Ici 0) := fun j ↦
    ((hq_cont j).fun_add (hd₀_cont j)).fun_sub (hqHat0_cont j)
  have hQ_diff : ∀ j, DifferentiableOn ℝ (trackingBoundaryQ q d₀ qHat j) (Ici 0) := fun j ↦
    ((hq_diff j).fun_add (hd₀_diff j)).fun_sub (hqHat0_diff j)
  have hQ_dcont : ∀ j, ContinuousOn (derivWithin (trackingBoundaryQ q d₀ qHat j) (Ici 0)) (Ici 0) :=
    fun j ↦ (((hq_dcont j).fun_add (hd₀_dcont j)).fun_sub (hqHat0_dcont j)).congr fun s hs ↦ by
      change derivWithin (fun t ↦ q j t + d₀ j t - qHat j 0 t) (Ici 0) s = _
      rw [derivWithin_fun_sub ((hq_diff j s hs).fun_add (hd₀_diff j s hs))
          (hqHat0_diff j s hs),
        derivWithin_fun_add (hq_diff j s hs) (hd₀_diff j s hs)]
  let b : ℝ → ℝ := fun s ↦
    (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i + d₁ i s
  have hb_eq : b = fun s ↦ -P.l * trackingBoundaryQ q d₀ qHat i s +
      P.k i * trackingBoundaryQ q d₀ qHat (prevAgent i) s + d₁ i s := by
    ext s; dsimp [b]; rw [boundaryCouplingMatrix_mulVec_apply]
  have hb_cont : ContinuousOn b (Ici 0) := by
    rw [hb_eq]
    exact (((hQ_cont i).const_mul (-P.l)).fun_add
      ((hQ_cont (prevAgent i)).const_mul (P.k i))).fun_add (hd₁_cont i)
  have hb_diff : DifferentiableOn ℝ b (Ici 0) := by
    rw [hb_eq]
    exact (((hQ_diff i).const_mul (-P.l)).fun_add
      ((hQ_diff (prevAgent i)).const_mul (P.k i))).fun_add (hd₁_diff i)
  have hb_dcont : ContinuousOn (derivWithin b (Ici 0)) (Ici 0) :=
    (((hQ_dcont i).const_mul (-P.l)).fun_add
      ((hQ_dcont (prevAgent i)).const_mul (P.k i))).fun_add (hd₁_dcont i) |>.congr fun s hs ↦ by
      rw [hb_eq]
      have h1 : DifferentiableWithinAt ℝ (fun t ↦ -P.l * trackingBoundaryQ q d₀ qHat i t)
          (Ici 0) s := (hQ_diff i s hs).const_mul (-P.l)
      have h2 : DifferentiableWithinAt ℝ
          (fun t ↦ P.k i * trackingBoundaryQ q d₀ qHat (prevAgent i) t) (Ici 0) s :=
        (hQ_diff (prevAgent i) s hs).const_mul (P.k i)
      rw [derivWithin_fun_add (h1.fun_add h2) (hd₁_diff i s hs), derivWithin_fun_add h1 h2,
        derivWithin_const_mul _ (hQ_diff i s hs),
        derivWithin_const_mul _ (hQ_diff (prevAgent i) s hs)]
  rw [trackingLiftH_eq_quadLift]
  exact isClassicalParabolicField_quadLift (hQ_cont i) hb_cont (hQ_diff i) hb_diff (hQ_dcont i)
    hb_dcont

/-- Bidirectional equivalence between classical solutions `IsTrackingErrorSolution` of Equation (9)
and classical lifted solutions `IsLiftedTrackingSolution` of the Section 4.1 lifted system,
together with spatial operator-domain membership $\Phi(\cdot, t) \in D(\mathcal{A})$ for all
$t > 0$ (Theorem 4.1 lifting). -/
theorem trackingLiftedPhi_iff_isTrackingErrorSolution {N : ℕ} [NeZero N] (P : MASParams N)
    {uTilde qHat f : Fin N → ℝ → ℝ → ℝ} {q d₀ d₁ uTilde₀ : Fin N → ℝ → ℝ}
    (hq_cont : ∀ i, ContinuousOn (q i) (Ici 0))
    (hd₀_cont : ∀ i, ContinuousOn (d₀ i) (Ici 0))
    (hd₁_cont : ∀ i, ContinuousOn (d₁ i) (Ici 0))
    (hq_diff : ∀ i, DifferentiableOn ℝ (q i) (Ici 0))
    (hd₀_diff : ∀ i, DifferentiableOn ℝ (d₀ i) (Ici 0))
    (hd₁_diff : ∀ i, DifferentiableOn ℝ (d₁ i) (Ici 0))
    (hq_dcont : ∀ i, ContinuousOn (derivWithin (q i) (Ici 0)) (Ici 0))
    (hd₀_dcont : ∀ i, ContinuousOn (derivWithin (d₀ i) (Ici 0)) (Ici 0))
    (hd₁_dcont : ∀ i, ContinuousOn (derivWithin (d₁ i) (Ici 0)) (Ici 0))
    (hqHat_reg : ∀ i, IsClassicalParabolicField (qHat i)) :
    IsTrackingErrorSolution P uTilde qHat f q d₀ d₁ uTilde₀ ↔
      IsLiftedTrackingSolution P
          (trackingLiftedPhi P uTilde qHat q d₀ d₁)
          (trackingLiftedF P qHat f q d₀ d₁)
          (trackingLiftedInit P uTilde₀ q d₀ d₁ qHat) ∧
        (∀ t : ℝ, 0 < t →
          InOperatorDomain P (fun i x ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t)) := by
  have hH_reg : ∀ i, IsClassicalParabolicField (trackingLiftH P q d₀ d₁ qHat i) :=
    trackingLiftH_regularity P hq_cont hd₀_cont hd₁_cont hq_diff hd₀_diff hd₁_diff
      hq_dcont hd₀_dcont hd₁_dcont hqHat_reg
  have hphi_eq : ∀ i, trackingLiftedPhi P uTilde qHat q d₀ d₁ i =
      fun x t ↦ uTilde i x t - trackingLiftH P q d₀ d₁ qHat i x t := fun _ ↦ rfl
  constructor
  · intro hsol
    have hreg : ∀ i, IsClassicalParabolicField (trackingLiftedPhi P uTilde qHat q d₀ d₁ i) :=
      fun i ↦ by rw [hphi_eq i]; exact (hsol.regularity i).sub (hH_reg i)
    have hlift : IsLiftedTrackingSolution P
        (trackingLiftedPhi P uTilde qHat q d₀ d₁)
        (trackingLiftedF P qHat f q d₀ d₁)
        (trackingLiftedInit P uTilde₀ q d₀ d₁ qHat) :=
      { regularity := hreg
        pde := fun i x hx t ht ↦ by
          rw [hphi_eq i, partialT_sub (hsol.regularity i) (hH_reg i) (Ioo_subset_Icc_self hx) ht.le,
            partialXX_sub (hsol.regularity i) (hH_reg i) (Ioo_subset_Icc_self hx) ht.le,
            hsol.pde i x hx t ht, trackingLiftedF_def]; ring
        bc_left := fun i t ht ↦ by
          rw [trackingLiftedPhi_def, hsol.bc_left i t ht, trackingLiftH_zero, sub_self]
        bc_right := fun i t ht ↦ by
          rw [trackingLiftedPhi_def, trackingLiftedPhi_def, hphi_eq i,
            partialX_sub ((hsol.regularity i).differentiable_x t ht.le)
              ((hH_reg i).differentiable_x t ht.le) ⟨zero_le_one, le_rfl⟩,
            hsol.bc_right i t ht, partialX_trackingLiftH_one, trackingLiftH_one, trackingLiftH_one]
          ring
        ic := fun i x hx ↦ by
          rw [trackingLiftedPhi_def, trackingLiftedInit_def, hsol.ic i x hx] }
    refine ⟨hlift, fun t ht ↦
      { differentiable_x := fun i ↦ (hlift.regularity i).differentiable_x t ht.le
        differentiable_xx := fun i ↦ by
          rw [show derivWithin (fun x ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t) (Icc 0 1) =
              fun y ↦ partialX (trackingLiftedPhi P uTilde qHat q d₀ d₁ i) y t from
            funext fun _ ↦ (partialX_def _ _ _).symm]
          exact (hlift.regularity i).differentiable_xx t ht.le
        continuousOn_xx := fun i ↦ by
          rw [show derivWithin (derivWithin (fun x ↦
                trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t) (Icc 0 1)) (Icc 0 1) =
              fun x ↦ partialXX (trackingLiftedPhi P uTilde qHat q d₀ d₁ i) x t from
            funext fun _ ↦ by
              rw [partialXX_def]; congr 1; exact funext fun _ ↦ (partialX_def _ _ _).symm]
          exact (hlift.regularity i).continuousOn_partialXX.comp
            (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht.le⟩
        bc_left := fun i ↦ hlift.bc_left i t ht
        bc_right := fun i ↦ by
          simpa only [← partialX_def] using hlift.bc_right i t ht }⟩
  · rintro ⟨hlift, _⟩
    have hu_eq : ∀ i, uTilde i = fun x t ↦
        trackingLiftedPhi P uTilde qHat q d₀ d₁ i x t + trackingLiftH P q d₀ d₁ qHat i x t :=
      fun i ↦ by ext x t; rw [trackingLiftedPhi_def]; ring
    refine
      { regularity := fun i ↦ by rw [hu_eq i]; exact (hlift.regularity i).add (hH_reg i)
        pde := fun i x hx t ht ↦ by
          have hdT : partialT (uTilde i) x t =
              partialT (trackingLiftedPhi P uTilde qHat q d₀ d₁ i) x t +
                partialT (trackingLiftH P q d₀ d₁ qHat i) x t := by
            rw [hu_eq i,
              partialT_add (hlift.regularity i) (hH_reg i) (Ioo_subset_Icc_self hx) ht.le]
          have hdXX : partialXX (uTilde i) x t =
              partialXX (trackingLiftedPhi P uTilde qHat q d₀ d₁ i) x t +
                partialXX (trackingLiftH P q d₀ d₁ qHat i) x t := by
            rw [hu_eq i, partialXX_add (hlift.regularity i) (hH_reg i)
              (Ioo_subset_Icc_self hx) ht.le]
          rw [hdT, hdXX, hlift.pde i x hx t ht, trackingLiftedF_def, trackingLiftedPhi_def]
          ring
        bc_left := fun i t ht ↦ by
          have h0 := hlift.bc_left i t ht
          rw [trackingLiftedPhi_def, trackingLiftH_zero] at h0; linarith
        bc_right := fun i t ht ↦ by
          have h1 := hlift.bc_right i t ht
          have hd : partialX (uTilde i) 1 t =
              partialX (fun x s ↦ trackingLiftedPhi P uTilde qHat q d₀ d₁ i x s +
                trackingLiftH P q d₀ d₁ qHat i x s) 1 t := by rw [← hu_eq i]
          rw [hd, partialX_add ((hlift.regularity i).differentiable_x t ht.le)
              ((hH_reg i).differentiable_x t ht.le) ⟨zero_le_one, le_rfl⟩,
            h1, partialX_trackingLiftH_one, trackingLiftedPhi_def, trackingLiftedPhi_def]
          ring
        ic := fun i x hx ↦ by
          have hic := hlift.ic i x hx
          rw [trackingLiftedPhi_def, trackingLiftedInit_def] at hic; linarith }

/-- Under `SatisfiesCompatibilityConditions` (Equations (11a)–(11b)), the lifted initial datum
$\Phi_0$ satisfies the homogeneous left and right boundary conditions of $D(\mathcal{A})$. -/
theorem trackingLiftedInit_compatibility {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {qHat : Fin N → ℝ → ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hqHat0 : ∀ i : Fin N, qHat i 0 0 = qHat₀ i 0)
    (hu₀ : ∀ i : Fin N, Differentiable ℝ (u₀ i)) (huRef₀ : Differentiable ℝ uRef₀) (i : Fin N) :
    trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat i 0 = 0 ∧
      deriv (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat i) 1 =
        -P.l * trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat i 1 +
          P.k i * trackingLiftedInit P (trackingErrorInit u₀ uRef₀)
            q d₀ d₁ qHat (prevAgent i) 1 := by
  refine ⟨?_, ?_⟩
  · dsimp [trackingLiftedInit]
    rw [hcc.cc_tracking_left i, trackingLiftH_zero, hqHat0 i, sub_self]
  · have hd : deriv (trackingLiftedInit P (trackingErrorInit u₀ uRef₀) q d₀ d₁ qHat i) 1 =
        deriv (trackingErrorInit u₀ uRef₀ i) 1 -
          partialX (trackingLiftH P q d₀ d₁ qHat i) 1 0 := by
      change deriv (fun x ↦ trackingErrorInit u₀ uRef₀ i x -
        trackingLiftH P q d₀ d₁ qHat i x 0) 1 = _
      rw [trackingLiftH_eq_quadLift, partialX_quadLift _ _ ⟨zero_le_one, le_rfl⟩,
        show trackingErrorInit u₀ uRef₀ i = fun x ↦ u₀ i x - uRef₀ x from
          funext (trackingErrorInit_def u₀ uRef₀ i)]
      have hd1 : deriv (fun x ↦ (u₀ i x - uRef₀ x) -
          quadLift (trackingBoundaryQ q d₀ qHat i) (fun s ↦
            (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i +
              d₁ i s) x 0) 1 =
          deriv (fun x ↦ u₀ i x - uRef₀ x) 1 -
            deriv (fun y ↦ quadLift (trackingBoundaryQ q d₀ qHat i) (fun s ↦
              (boundaryCouplingMatrix P).mulVec (fun j ↦ trackingBoundaryQ q d₀ qHat j s) i +
                d₁ i s) y 0) 1 :=
        deriv_fun_sub (((hu₀ i).fun_sub huRef₀) 1)
          (hasDerivAt_quadLift_x _ _ 1 0).differentiableAt
      rw [hd1, (hasDerivAt_quadLift_x _ _ 1 0).deriv]
    rw [hd, hcc.cc_tracking_right i, partialX_trackingLiftH_one]
    dsimp [trackingLiftedInit]; ring

attribute [nolint defsWithUnderscore]
  boundaryCouplingMatrix quadLift trackingBoundaryQ
  trackingLiftH trackingLiftedPhi trackingLiftedF trackingLiftedInit

end Papers.arxiv_2605_19992

end
