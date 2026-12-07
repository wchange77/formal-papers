module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priscilla Canizares, Davide Murari,
   Carola-Bibiane Schönlieb, Ferdia Sherry, Zakhar Shumaylov, "Hamiltonian Matching for
   Symplectic Neural Integrators", arXiv:2410.18262 (v1), https://arxiv.org/abs/2410.18262.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.FlowComposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Hamiltonian Systems, Phase-Space Gradients, and Symplectic Flow Maps

Formalization of Section 1 of Canizares, Murari, Schönlieb, Sherry,
and Shumaylov, *Hamiltonian Matching for Symplectic Neural Integrators* (`arXiv:2410.18262v1`),
built on `PaperLib.Dynamics.Hamiltonian.FlowComposition` and
`Mathlib.LinearAlgebra.SymplecticGroup` under standard Lean axioms.

For a finite-dimensional real inner product space $V$ (specializing to $\mathbb{R}^d$ via
`EuclideanSpace ℝ (Fin d)`), the phase space $V \times V$ of positions $q \in V$ and momenta
$p \in V$ carries the standard symplectic form $\omega_0((q_1, p_1), (q_2, p_2)) =
\langle q_1, p_2 \rangle - \langle p_1, q_2 \rangle$ (`TauCeti.stdSymplecticForm`) and the
canonical skew-symmetric Poisson operator
$$\mathbf{J} = \begin{pmatrix} 0 & \mathrm{id}_d \\ -\mathrm{id}_d & 0 \end{pmatrix}, \qquad
\mathbf{J}(q, p) = (p, -q).$$
We recall the phase-space gradient $\nabla H = (\nabla_q H, \nabla_p H)$, the Hamiltonian vector
field $\mathbf{J}\nabla H(x)$, exact autonomous Hamiltonian flows, energy conservation,
Poincaré's symplecticity theorem, and Liouville phase-space volume preservation, and bridge the
paper's block-matrix condition
$M^\top \mathbf{J} M = \mathbf{J}$ directly to `Matrix.symplecticGroup (Fin d) ℝ`.

## Main declarations

- `Papers.arxiv_2410_18262.symplecticJ`, `Papers.arxiv_2410_18262.phaseGrad`,
  `Papers.arxiv_2410_18262.hamiltonianGradField`: Poisson operator, phase-space gradient, and
  Hamiltonian vector field $\mathbf{J}\nabla H$, recalled from
  `Dynamics.Hamiltonian`.
- `Papers.arxiv_2410_18262.IsSymplecticLinearMap`,
  `Papers.arxiv_2410_18262.IsSymplecticMap`,
  `Papers.arxiv_2410_18262.det_eq_one_of_isSymplecticLinearMap`,
  `Papers.arxiv_2410_18262.addHaar_image_of_isSymplecticLinearMap`,
  `Papers.arxiv_2410_18262.addHaar_image_of_isSymplecticMap`,
  `Papers.arxiv_2410_18262.measurePreserving_of_isSymplecticMap`: symplectic linear and
  nonlinear maps together with linear and nonlinear Liouville volume preservation.
- `Papers.arxiv_2410_18262.IsAutonomousHamiltonianFlow`,
  `Papers.arxiv_2410_18262.energy_conserved_of_autonomous`,
  `Papers.arxiv_2410_18262.eq_of_isAutonomousHamiltonianFlow_of_lipschitz`,
  `Papers.arxiv_2410_18262.hamiltonianFlow_semigroup_of_lipschitz`,
  `Papers.arxiv_2410_18262.isAutonomousHamiltonianFlow_of_lipschitz`,
  `Papers.arxiv_2410_18262.isSymplecticMap_of_contDiff_hamiltonian_flow`: exact autonomous
  Hamiltonian flows, energy conservation, Lipschitz existence,
  uniqueness, flow semigroup property, and Poincaré's symplecticity theorem.
- `Papers.arxiv_2410_18262.symplecticJMatrix`, `Papers.arxiv_2410_18262.IsSymplecticMatrix`,
  `Papers.arxiv_2410_18262.isSymplecticMatrix_iff_mem_symplecticGroup`,
  `Papers.arxiv_2410_18262.det_eq_one_of_isSymplecticMatrix`,
  `Papers.arxiv_2410_18262.isSymplecticLinearMap_iff_toMatrix_isSymplecticMatrix`,
  `Papers.arxiv_2410_18262.isSymplecticLinearMap_iff_toMatrix_euclideanSpace`,
  `Papers.arxiv_2410_18262.phaseJacobianMatrix`,
  `Papers.arxiv_2410_18262.isSymplecticMap_iff_jacobianMatrix`: canonical bridge between the
  paper's matrix symplecticity identity $M^\top \mathbf{J} M = \mathbf{J}$ and
  `Matrix.symplecticGroup (Fin d) ℝ`, including the nonlinear Jacobian matrix condition
  $[D\phi(x)]^\top \mathbf{J} [D\phi(x)] = \mathbf{J}$.
- `Papers.arxiv_2410_18262.phaseSqNorm`, `Papers.arxiv_2410_18262.phaseSqNorm_euclideanSpace`:
  squared Euclidean $L^2$ phase-space norm $\|(q, p)\|_2^2 = \|q\|^2 + \|p\|^2$.

## Source correspondence

- `\label{sec:introduction}` (`main.tex`, lines 150–165):
  - `\label{eq:hamiltonian_ode}` (lines 153–156): `symplecticJ`, `symplecticJMatrix`, `phaseGrad`,
    `hamiltonianGradField`, `hamiltonianGradField_eq_hamiltonianVectorField`.
  - `\label{eq:hamiltonian_flow_map}` (lines 157–159): `IsAutonomousHamiltonianFlow`,
    `eq_of_isAutonomousHamiltonianFlow_of_lipschitz`, `hamiltonianFlow_semigroup_of_lipschitz`,
    `isAutonomousHamiltonianFlow_of_lipschitz`.
  - Structural properties of Hamiltonian flows (line 160): `IsSymplecticLinearMap`,
    `IsSymplecticMatrix`, `IsSymplecticMap`, `phaseJacobianMatrix`,
    `isSymplecticMap_iff_jacobianMatrix`, `det_eq_one_of_isSymplecticLinearMap`,
    `det_eq_one_of_isSymplecticMatrix`, `addHaar_image_of_isSymplecticMap`,
    `measurePreserving_of_isSymplecticMap`, `energy_conserved_of_autonomous`,
    `isSymplecticMap_of_contDiff_hamiltonian_flow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_18262

open ContinuousLinearMap InnerProductSpace MeasureTheory PaperLib TauCeti
open scoped InnerProductSpace Gradient ContDiff BigOperators

noncomputable section

/-! ### Canonical Poisson operator, phase-space gradient, and Hamiltonian vector field -/

section HamiltonianFieldRecall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The canonical skew-symmetric continuous linear equivalence $\mathbf{J} : V \times V \simeq_L
V \times V$ given by $\mathbf{J}(q, p) = (p, -q)$. -/
abbrev symplecticJ : (V × V) ≃L[ℝ] (V × V) :=
  Dynamics.Hamiltonian.symplecticJ

variable [FiniteDimensional ℝ V]

/-- The phase-space gradient $\nabla H(x) = (\nabla_q H(x), \nabla_p H(x)) \in V \times V$ of a
Hamiltonian $H : V \times V \to \mathbb{R}$. -/
abbrev phaseGrad (H : V × V → ℝ) (x : V × V) : V × V :=
  Dynamics.Hamiltonian.phaseGrad H x

/-- The Hamiltonian vector field $\mathbf{J}\nabla H(x)$ from `\label{eq:hamiltonian_ode}`. -/
abbrev hamiltonianGradField (H : V × V → ℝ) (x : V × V) : V × V :=
  Dynamics.Hamiltonian.hamiltonianGradField H x

/-- Unconditional identification $\mathbf{J}\nabla H(x) =
\omega_0.\mathrm{hamiltonianVectorField}\,H\,x$. -/
theorem hamiltonianGradField_eq_hamiltonianVectorField (H : V × V → ℝ) (x : V × V) :
    hamiltonianGradField H x = (stdSymplecticForm (V := V)).hamiltonianVectorField H x :=
  Dynamics.Hamiltonian.hamiltonianGradField_eq_hamiltonianVectorField H x

/-- At a differentiability point, $\mathbf{J}\nabla H(q, p) =
(\nabla_p H(q, p), -\nabla_q H(q, p))$. -/
theorem hamiltonianGradField_eq_of_differentiableAt {H : V × V → ℝ} {x : V × V}
    (hH : DifferentiableAt ℝ H x) :
    hamiltonianGradField H x =
      (∇ (fun p ↦ H (x.1, p)) x.2, -∇ (fun q ↦ H (q, x.2)) x.1) :=
  Dynamics.Hamiltonian.hamiltonianGradField_eq_of_differentiableAt hH

/-- If $H$ has partial gradients $\nabla_q H = a$ and $\nabla_p H = b$ at $x$, then
$\mathbf{J}\nabla H(x) = (b, -a)$. -/
theorem hamiltonianGradField_of_hasFDerivAt {H : V × V → ℝ} {x : V × V} {a b : V}
    (hH : HasFDerivAt H ((innerSL ℝ a).coprod (innerSL ℝ b)) x) :
    hamiltonianGradField H x = (b, -a) :=
  Dynamics.Hamiltonian.hamiltonianGradField_of_hasFDerivAt hH

/-- For a position-only Hamiltonian $H(q, p) = h(q)$,
$\mathbf{J}\nabla H(q, p) = (0, -\nabla h(q))$. -/
theorem hamiltonianGradField_comp_fst (h : V → ℝ) (x : V × V) :
    hamiltonianGradField (fun y : V × V ↦ h y.1) x = (0, -∇ h x.1) :=
  Dynamics.Hamiltonian.hamiltonianGradField_comp_fst h x

/-- For a momentum-only Hamiltonian $H(q, p) = h(p)$,
$\mathbf{J}\nabla H(q, p) = (\nabla h(p), 0)$. -/
theorem hamiltonianGradField_comp_snd (h : V → ℝ) (x : V × V) :
    hamiltonianGradField (fun y : V × V ↦ h y.2) x = (∇ h x.2, 0) :=
  Dynamics.Hamiltonian.hamiltonianGradField_comp_snd h x

/-- Adding a spatially constant offset $c$ leaves $\mathbf{J}\nabla H$ unchanged. -/
theorem hamiltonianGradField_add_const (H : V × V → ℝ) (c : ℝ) (x : V × V) :
    hamiltonianGradField (fun y ↦ H y + c) x = hamiltonianGradField H x :=
  Dynamics.Hamiltonian.hamiltonianGradField_add_const H c x

end HamiltonianFieldRecall

/-! ### Symplectic operators, nonlinear symplectic maps, and Liouville volume preservation -/

section SymplecticMapsRecall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A continuous linear map $A : V \times V \to_L V \times V$ is symplectic if
$\omega_0(A u, A w) = \omega_0(u, w)$ for all $u, w \in V \times V$. -/
abbrev IsSymplecticLinearMap (A : (V × V) →L[ℝ] (V × V)) : Prop :=
  Dynamics.Hamiltonian.IsSymplecticLinearMap A

/-- Operator transpose characterization $A^\top \mathbf{J} A = \mathbf{J}$ of
`IsSymplecticLinearMap A`. -/
theorem isSymplecticLinearMap_iff_inner_symplecticJ (A : (V × V) →L[ℝ] (V × V)) :
    IsSymplecticLinearMap A ↔
      ∀ u w : V × V,
        ⟪(A u).1, (symplecticJ (A w)).1⟫_ℝ + ⟪(A u).2, (symplecticJ (A w)).2⟫_ℝ =
          ⟪u.1, (symplecticJ w).1⟫_ℝ + ⟪u.2, (symplecticJ w).2⟫_ℝ :=
  Dynamics.Hamiltonian.isSymplecticLinearMap_iff_inner_symplecticJ A

/-- Every symplectic linear map on finite-dimensional phase space has determinant $1$. -/
theorem det_eq_one_of_isSymplecticLinearMap [FiniteDimensional ℝ V]
    {A : (V × V) →L[ℝ] (V × V)} (hA : IsSymplecticLinearMap A) :
    LinearMap.det A.toLinearMap = 1 :=
  Dynamics.Hamiltonian.det_eq_one_of_isSymplecticLinearMap hA

/-- Linear Liouville theorem: every symplectic linear map preserves every additive Haar measure
on phase space $V \times V$. -/
theorem addHaar_image_of_isSymplecticLinearMap [FiniteDimensional ℝ V]
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    {A : (V × V) →L[ℝ] (V × V)} (hA : IsSymplecticLinearMap A) (s : Set (V × V)) :
    μ (A '' s) = μ s :=
  Dynamics.Hamiltonian.addHaar_image_of_isSymplecticLinearMap hA s

/-- A differentiable map $\phi : V \times V \to V \times V$ is symplectic if its Fréchet
derivative $D\phi(x)$ is symplectic at every point $x \in V \times V$. -/
abbrev IsSymplecticMap (φ : V × V → V × V) : Prop :=
  Dynamics.Hamiltonian.IsSymplecticMap φ

/-- Nonlinear Liouville theorem: a symplectic map preserves the additive Haar measure of every
measurable set on which it is injective. -/
theorem addHaar_image_of_isSymplecticMap [FiniteDimensional ℝ V]
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    {φ : V × V → V × V} (hφ : IsSymplecticMap φ)
    {s : Set (V × V)} (hs : MeasurableSet s) (hinj : Set.InjOn φ s) :
    μ (φ '' s) = μ s :=
  Dynamics.Hamiltonian.addHaar_image_of_isSymplecticMap hφ hs hinj

/-- Liouville's phase-space volume preservation theorem: every symplectic bijection preserves
every additive Haar measure $\mu$ on $V \times V$. -/
theorem measurePreserving_of_isSymplecticMap [FiniteDimensional ℝ V]
    [MeasurableSpace (V × V)] [BorelSpace (V × V)]
    {μ : Measure (V × V)} [μ.IsAddHaarMeasure]
    {φ : V × V ≃ V × V} (hφ : IsSymplecticMap φ) :
    MeasurePreserving φ μ μ :=
  Dynamics.Hamiltonian.measurePreserving_of_isSymplecticMap hφ

end SymplecticMapsRecall

/-! ### Autonomous Hamiltonian flows, energy conservation, and Poincaré's theorem -/

section AutonomousFlowsRecall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An exact autonomous Hamiltonian flow map $\phi_H : \mathbb{R} \to V \times V \to V \times V$
solving `\label{eq:hamiltonian_flow_map}`. -/
abbrev IsAutonomousHamiltonianFlow (H : V × V → ℝ) (φ : ℝ → V × V → V × V) : Prop :=
  Dynamics.Hamiltonian.IsAutonomousHamiltonianFlow H φ

/-- **Conservation of energy (`\label{sec:introduction}`, line 160).**
Along any exact flow $\phi_{H, t}$ of a differentiable autonomous Hamiltonian $H$,
$H(\phi_{H, t}(x)) = H(x)$ for all $t \in \mathbb{R}$ and $x \in V \times V$. -/
theorem energy_conserved_of_autonomous {H : V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hφ : IsAutonomousHamiltonianFlow H φ) (hH : Differentiable ℝ H) (t : ℝ) (x : V × V) :
    H (φ t x) = H x :=
  hφ.energy_conserved hH t x

/-- Any globally Lipschitz Hamiltonian vector field generates an exact autonomous Hamiltonian
flow. -/
theorem isAutonomousHamiltonianFlow_of_lipschitz {H : V × V → ℝ} {K : NNReal}
    (hX : LipschitzWith K ((stdSymplecticForm (V := V)).hamiltonianVectorField H)) :
    IsAutonomousHamiltonianFlow H
      (fun t x ↦ (stdSymplecticForm (V := V)).hamiltonianFlow H hX t x) :=
  Dynamics.Hamiltonian.isAutonomousHamiltonianFlow_of_lipschitz hX

/-- Uniqueness of autonomous Hamiltonian flows: when $X_H$ is
globally Lipschitz, any two autonomous Hamiltonian flows $\phi_1, \phi_2$ of $H$ agree for all
$t \in \mathbb{R}$ and $x \in V \times V$. -/
theorem eq_of_isAutonomousHamiltonianFlow_of_lipschitz
    {H : V × V → ℝ} {K : NNReal}
    (hX : LipschitzWith K ((stdSymplecticForm (V := V)).hamiltonianVectorField H))
    {φ₁ φ₂ : ℝ → V × V → V × V}
    (hφ₁ : IsAutonomousHamiltonianFlow H φ₁) (hφ₂ : IsAutonomousHamiltonianFlow H φ₂)
    (t : ℝ) (x : V × V) : φ₁ t x = φ₂ t x := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun u ↦ φ₁ u x)
      ((stdSymplecticForm (V := V)).hamiltonianVectorField H (φ₁ s x)) s := fun s ↦ by
    simpa only [hamiltonianGradField_eq_hamiltonianVectorField] using hφ₁.hasDerivAt s x
  have h2 : ∀ s : ℝ, HasDerivAt (fun u ↦ φ₂ u x)
      ((stdSymplecticForm (V := V)).hamiltonianVectorField H (φ₂ s x)) s := fun s ↦ by
    simpa only [hamiltonianGradField_eq_hamiltonianVectorField] using hφ₂.hasDerivAt s x
  exact congrFun (ODE_solution_unique_univ
    (s := fun _ ↦ Set.univ) (fun _ ↦ hX.lipschitzOnWith)
    (fun s ↦ ⟨h1 s, Set.mem_univ _⟩) (fun s ↦ ⟨h2 s, Set.mem_univ _⟩)
    ((hφ₁.apply_zero x).trans (hφ₂.apply_zero x).symm)) t

/-- Flow semigroup property: for any autonomous Hamiltonian
flow $\phi$ of $H$ with globally Lipschitz vector field,
$\phi_{s + r}(x) = \phi_s(\phi_r(x))$ for all $s, r \in \mathbb{R}$ and $x \in V \times V$. -/
theorem hamiltonianFlow_semigroup_of_lipschitz
    {H : V × V → ℝ} {K : NNReal}
    (hX : LipschitzWith K ((stdSymplecticForm (V := V)).hamiltonianVectorField H))
    {φ : ℝ → V × V → V × V} (hφ : IsAutonomousHamiltonianFlow H φ)
    (s r : ℝ) (x : V × V) : φ (s + r) x = φ s (φ r x) := by
  have h1 : ∀ u : ℝ, HasDerivAt (fun τ ↦ φ (τ + r) x)
      ((stdSymplecticForm (V := V)).hamiltonianVectorField H (φ (u + r) x)) u := fun u ↦ by
    simpa only [hamiltonianGradField_eq_hamiltonianVectorField] using
      (hφ.hasDerivAt (u + r) x).comp_add_const u r
  have h2 : ∀ u : ℝ, HasDerivAt (fun τ ↦ φ τ (φ r x))
      ((stdSymplecticForm (V := V)).hamiltonianVectorField H (φ u (φ r x))) u := fun u ↦ by
    simpa only [hamiltonianGradField_eq_hamiltonianVectorField] using hφ.hasDerivAt u (φ r x)
  exact congrFun (ODE_solution_unique_univ
    (v := fun _ ↦ (stdSymplecticForm (V := V)).hamiltonianVectorField H)
    (s := fun _ ↦ Set.univ) (t₀ := 0) (fun _ ↦ hX.lipschitzOnWith)
    (fun u ↦ ⟨h1 u, Set.mem_univ _⟩) (fun u ↦ ⟨h2 u, Set.mem_univ _⟩)
    (by simp [hφ.apply_zero])) s

/-- **Poincaré's symplecticity theorem (`\label{sec:introduction}`, line 160).**
Every jointly $C^2$ flow of a spatially $C^2$ time-dependent Hamiltonian has symplectic
time-slices $\phi_t$. -/
theorem isSymplecticMap_of_contDiff_hamiltonian_flow
    {H : ℝ → V × V → ℝ} {φ : ℝ → V × V → V × V}
    (hH : ∀ t, ContDiff ℝ 2 (H t)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hode : ∀ t x, HasDerivAt (fun s ↦ φ s x) (hamiltonianGradField (H t) (φ t x)) t)
    (hzero : ∀ x, φ 0 x = x) (t : ℝ) : IsSymplecticMap (φ t) :=
  Dynamics.Hamiltonian.isSymplecticMap_of_contDiff_hamiltonian_flow hH hφ hode hzero t

end AutonomousFlowsRecall

/-! ### Canonical `Matrix.symplecticGroup` bridge (`\label{eq:hamiltonian_ode}`, line 160) -/

section SymplecticMatrixBridge

/-- The $2d \times 2d$ canonical Poisson matrix
$\mathbf{J} = \begin{pmatrix} 0 & I_d \\ -I_d & 0 \end{pmatrix} = -\mathrm{Matrix.J}$ on
`Fin d ⊕ Fin d`. -/
def symplecticJMatrix (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  -Matrix.J (Fin d) ℝ

theorem symplecticJMatrix_eq_neg_J (d : ℕ) :
    symplecticJMatrix d = -Matrix.J (Fin d) ℝ := by rfl

/-- Block-matrix presentation $\mathbf{J} = \begin{pmatrix} 0 & I_d \\ -I_d & 0 \end{pmatrix}$
from `\label{eq:hamiltonian_ode}`. -/
theorem symplecticJMatrix_eq_fromBlocks (d : ℕ) :
    symplecticJMatrix d = Matrix.fromBlocks 0 1 (-1) 0 := by
  rw [symplecticJMatrix_eq_neg_J, Matrix.J, Matrix.fromBlocks_neg]
  simp

/-- The canonical matrix $\mathbf{J}$ is skew-symmetric: $\mathbf{J}^\top = -\mathbf{J}$. -/
@[simp]
theorem transpose_symplecticJMatrix (d : ℕ) :
    (symplecticJMatrix d).transpose = -symplecticJMatrix d := by
  rw [symplecticJMatrix_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

/-- $\mathbf{J}^2 = -I_{2d}$ as a block matrix. -/
@[simp]
theorem symplecticJMatrix_mul_self (d : ℕ) :
    symplecticJMatrix d * symplecticJMatrix d = -1 := by
  rw [symplecticJMatrix_eq_neg_J, neg_mul_neg, Matrix.J_squared]

/-- $\mathbf{J}^\top \mathbf{J} = I_{2d}$ as a block matrix. -/
theorem transpose_symplecticJMatrix_mul_self (d : ℕ) :
    (symplecticJMatrix d).transpose * symplecticJMatrix d = 1 := by
  rw [transpose_symplecticJMatrix, Matrix.neg_mul, symplecticJMatrix_mul_self, neg_neg]

/-- A matrix $M \in \mathbb{R}^{2d \times 2d}$ is symplectic if
$M^\top \mathbf{J} M = \mathbf{J}$ (`\label{sec:introduction}`, line 160). -/
def IsSymplecticMatrix {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Prop :=
  M.transpose * symplecticJMatrix d * M = symplecticJMatrix d

theorem isSymplecticMatrix_iff {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    IsSymplecticMatrix M ↔ M.transpose * symplecticJMatrix d * M = symplecticJMatrix d := Iff.rfl

/-- Equivalence between `IsSymplecticMatrix M` and membership in `Matrix.symplecticGroup`. -/
theorem isSymplecticMatrix_iff_mem_symplecticGroup {d : ℕ}
    (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    IsSymplecticMatrix M ↔ M ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  rw [isSymplecticMatrix_iff, symplecticJMatrix_eq_neg_J, SymplecticGroup.mem_iff']
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- The identity matrix is symplectic. -/
@[simp]
theorem IsSymplecticMatrix.one (d : ℕ) :
    IsSymplecticMatrix (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :=
  (isSymplecticMatrix_iff_mem_symplecticGroup 1).mpr (Submonoid.one_mem _)

/-- Symplectic matrices are closed under multiplication. -/
theorem IsSymplecticMatrix.mul {d : ℕ}
    {M N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hM : IsSymplecticMatrix M) (hN : IsSymplecticMatrix N) :
    IsSymplecticMatrix (M * N) :=
  (isSymplecticMatrix_iff_mem_symplecticGroup (M * N)).mpr
    (Submonoid.mul_mem _ ((isSymplecticMatrix_iff_mem_symplecticGroup M).mp hM)
      ((isSymplecticMatrix_iff_mem_symplecticGroup N).mp hN))

/-- Every symplectic matrix has determinant $1$ (`SymplecticGroup.det_eq_one`). -/
theorem det_eq_one_of_isSymplecticMatrix {d : ℕ}
    {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : IsSymplecticMatrix M) :
    M.det = 1 :=
  SymplecticGroup.det_eq_one ((isSymplecticMatrix_iff_mem_symplecticGroup M).mp hM)

/-- Symplecticity implies $(\det M)^2 = 1$. -/
theorem det_sq_eq_one_of_isSymplecticMatrix {d : ℕ}
    {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : IsSymplecticMatrix M) :
    M.det ^ 2 = 1 := by
  rw [det_eq_one_of_isSymplecticMatrix hM, one_pow]

/-- Every symplectic matrix preserves unsigned volume: $|\det M| = 1$. -/
theorem abs_det_eq_one_of_isSymplecticMatrix {d : ℕ}
    {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : IsSymplecticMatrix M) :
    |M.det| = 1 := by
  rw [det_eq_one_of_isSymplecticMatrix hM, abs_one]

/-- In the product basis of any orthonormal basis `b`, a continuous linear operator $A$ is
symplectic if and only if its matrix satisfies $M^\top \mathbf{J} M = \mathbf{J}$. -/
theorem isSymplecticLinearMap_iff_toMatrix_isSymplecticMatrix
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) (A : (V × V) →L[ℝ] (V × V)) :
    IsSymplecticLinearMap A ↔
      IsSymplecticMatrix
        (LinearMap.toMatrix (b.toBasis.prod b.toBasis) (b.toBasis.prod b.toBasis) A.toLinearMap) :=
  (Dynamics.Hamiltonian.isSymplecticLinearMap_iff_toMatrix_mem_symplecticGroup b A).trans
    (isSymplecticMatrix_iff_mem_symplecticGroup _).symm

/-- Specialization to standard Euclidean phase space
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`: $A$ is symplectic if and only if its
coordinate matrix in the standard basis satisfies $M^\top \mathbf{J} M = \mathbf{J}$. -/
theorem isSymplecticLinearMap_iff_toMatrix_euclideanSpace {d : ℕ}
    (A : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsSymplecticLinearMap A ↔
      IsSymplecticMatrix
        (LinearMap.toMatrix
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
            (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
            (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
          A.toLinearMap) :=
  isSymplecticLinearMap_iff_toMatrix_isSymplecticMatrix (EuclideanSpace.basisFun (Fin d) ℝ) A

/-- The $2d \times 2d$ Jacobian matrix $D\phi(x)$ of
$\phi : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d \times \mathbb{R}^d$ in the standard
product basis (`\label{sec:introduction}`, line 160). -/
@[expose]
def phaseJacobianMatrix {d : ℕ}
    (φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  LinearMap.toMatrix B B (fderiv ℝ φ x).toLinearMap

theorem phaseJacobianMatrix_def {d : ℕ}
    (φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseJacobianMatrix φ x =
      LinearMap.toMatrix
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
        (fderiv ℝ φ x).toLinearMap := by rfl

/-- Jacobian matrix characterization of symplectic maps (`\label{sec:introduction}`, line 160):
$\phi$ is symplectic iff it is differentiable and
$[D\phi(x)]^\top \mathbf{J} [D\phi(x)] = \mathbf{J}$ for all $x$. -/
theorem isSymplecticMap_iff_jacobianMatrix {d : ℕ}
    (φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsSymplecticMap φ ↔
      Differentiable ℝ φ ∧
        ∀ x, (phaseJacobianMatrix φ x).transpose * symplecticJMatrix d *
          phaseJacobianMatrix φ x = symplecticJMatrix d := by
  simp only [Dynamics.Hamiltonian.isSymplecticMap_iff,
    isSymplecticLinearMap_iff_toMatrix_euclideanSpace, isSymplecticMatrix_iff,
    phaseJacobianMatrix_def]

end SymplecticMatrixBridge

/-! ### Squared Euclidean $L^2$ phase-space norm -/

section PhaseNorm

variable {V : Type*} [NormedAddCommGroup V]

/-- The squared Euclidean $L^2$ norm on phase space $V \times V$, defined as
$\|(q, p)\|_2^2 = \|q\|^2 + \|p\|^2$. -/
def phaseSqNorm (x : V × V) : ℝ :=
  ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

theorem phaseSqNorm_def (x : V × V) :
    phaseSqNorm x = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by rfl

@[simp]
theorem phaseSqNorm_zero : phaseSqNorm (0 : V × V) = 0 := by
  rw [phaseSqNorm_def]
  simp

theorem phaseSqNorm_nonneg (x : V × V) : 0 ≤ phaseSqNorm x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp]
theorem phaseSqNorm_eq_zero_iff (x : V × V) :
    phaseSqNorm x = 0 ↔ x = 0 := by
  rw [phaseSqNorm_def, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero, Prod.ext_iff]
  rfl

/-- Coordinate expansion of the squared Euclidean $L^2$ phase-space norm on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem phaseSqNorm_euclideanSpace {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseSqNorm x = (∑ i, x.1 i ^ 2) + (∑ i, x.2 i ^ 2) := by
  rw [phaseSqNorm_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

end PhaseNorm

end

end Papers.arxiv_2410_18262
