module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Baran, Ronny Bergmann, "A geometric perspective of state estimation using Kalman filters",
arXiv:2506.01086 (v1), https://arxiv.org/abs/2506.01086v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.RiemannianRetraction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Geometric Foundations for Kalman Filtering on Connection Manifolds (`arXiv:2506.01086v1`)

Formalization of Section I (Eq. (1)), Section II.A–D (Eqs. (2)–(7)), and Section III (discrete
stochastic dynamical systems, Eqs. (7)–(8)) of Mateusz Baran and Ronny Bergmann, *A geometric
perspective of state estimation using Kalman filters* (`arXiv:2506.01086v1`,
`content.tex`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Tangent basis coordinates**:
  - `Papers.arxiv_2506_01086.basisCoord`, `Papers.arxiv_2506_01086.basisCoord_apply`,
    `Papers.arxiv_2506_01086.basisCoord_symm_apply`, `Papers.arxiv_2506_01086.basisCoord_self`.
- **Affine connections, parallel transport ODE, exponential/logarithmic maps, retractions**:
  - `Papers.arxiv_2506_01086.ChristoffelMap`,
    `Papers.arxiv_2506_01086.IsParallelTransportODE`,
    `Papers.arxiv_2506_01086.IsGeodesicODE`,
    `Papers.arxiv_2506_01086.printed_eq2_not_geodesic_counterexample`,
    `Papers.arxiv_2506_01086.ExpLogMaps`,
    `Papers.arxiv_2506_01086.ManifoldRetraction`,
    `Papers.arxiv_2506_01086.ManifoldInverseRetraction`,
    `Papers.arxiv_2506_01086.ManifoldVectorTransport`,
    `Papers.arxiv_2506_01086.manifoldRetraction_apply_zero`,
    `Papers.arxiv_2506_01086.manifoldRetraction_mfderiv_zero_apply`,
    `Papers.arxiv_2506_01086.manifoldInverseRetraction_apply_self`,
    `Papers.arxiv_2506_01086.manifoldInverseRetraction_mfderiv_self_apply`,
    `Papers.arxiv_2506_01086.exists_riemannian_retraction_log_parallelTransport`.
- **Lie group translated maps and Jacobians**:
  - `Papers.arxiv_2506_01086.leftTranslatedMap`,
    `Papers.arxiv_2506_01086.crossedMapRight`,
    `Papers.arxiv_2506_01086.crossedMapLeft`,
    `Papers.arxiv_2506_01086.fderiv_addLeftTranslated_zero`,
    `Papers.arxiv_2506_01086.fderiv_addCrossedRight`,
    `Papers.arxiv_2506_01086.fderiv_addCrossedLeft_zero`.
- **Manifold normal distributions**:
  - `Papers.arxiv_2506_01086.IsCovarianceMatrix`,
    `Papers.arxiv_2506_01086.isSymm_of_isCovarianceMatrix`,
    `Papers.arxiv_2506_01086.posSemidef_of_isCovarianceMatrix`,
    `Papers.arxiv_2506_01086.concentratedGaussianDensity`,
    `Papers.arxiv_2506_01086.expWrappedNormalDensity`,
    `Papers.arxiv_2506_01086.concentratedGaussianDensity_le_at_zero`,
    `Papers.arxiv_2506_01086.expWrappedNormalDensity_eq_concentrated_of_volume_one`,
    `Papers.arxiv_2506_01086.printed_gaussianDensity_precision_counterexample`.
- **Continuous dynamics, forward Euler discretization, and discrete stochastic systems**:
  - `Papers.arxiv_2506_01086.IsManifoldContinuousDynamics`,
    `Papers.arxiv_2506_01086.isManifoldContinuousDynamics_euclidean_iff`,
    `Papers.arxiv_2506_01086.IsEuclideanContinuousDynamics`,
    `Papers.arxiv_2506_01086.forwardEulerDynamics`,
    `Papers.arxiv_2506_01086.DiscreteStochasticSystem`,
    `Papers.arxiv_2506_01086.DiscreteStochasticSystem.trueState`,
    `Papers.arxiv_2506_01086.DiscreteStochasticSystem.observation`.
- **Non-vacuity witnesses**:
  - `Papers.arxiv_2506_01086.witness_isCovarianceMatrix_2x2`,
    `Papers.arxiv_2506_01086.witness_discreteStochasticSystem`,
    `Papers.arxiv_2506_01086.witness_manifoldRetraction_euclidean`.

## Source correspondence

`content.tex`:
- Section I, Eq. (1) (`\label{eq:f_system}`, line 14): `IsManifoldContinuousDynamics`,
  `IsEuclideanContinuousDynamics`.
- Section II.A, tangent basis coordinates & parallel transport ODE (lines 63–103, Eq. (2)):
  `basisCoord`, `ChristoffelMap`, `IsParallelTransportODE`,
  `IsGeodesicODE`, `ExpLogMaps`, `ManifoldRetraction`, `ManifoldInverseRetraction`,
  `ManifoldVectorTransport`.
- Section II.B, left/right/crossed Jacobians on Lie groups (lines 133–140): `leftTranslatedMap`,
  `crossedMapRight`, `crossedMapLeft`, `fderiv_addLeftTranslated_zero`, `fderiv_addCrossedRight`,
  `fderiv_addCrossedLeft_zero`.
- Section II.C, manifold normal distributions (lines 158–180, Eqs. (3)–(5)): `IsCovarianceMatrix`,
  `posSemidef_of_isCovarianceMatrix`, `concentratedGaussianDensity`, `expWrappedNormalDensity`.
- Section II.D & Section III, forward Euler discretization and discrete stochastic system
  (lines 205–241, Eqs. (6)–(8)): `forwardEulerDynamics`, `DiscreteStochasticSystem`.

## Formalization notes

1. In Eq. (2) (line 84 of `content.tex`), the velocity equation
   $\frac{\mathrm{d}}{\mathrm{d}t}\Xi_c(t)$ is printed as $-\Gamma(\gamma_c(t), \Xi_c(t),
   \Psi_c(t))$
   instead of the geodesic equation $-\Gamma(\gamma_c(t), \Xi_c(t), \Xi_c(t))$ (cf. Eq. (34),
   line 903). `IsParallelTransportODE` formalizes the standard geodesic-plus-parallel-transport
   system with $-\Gamma(\gamma_c(t), \Xi_c(t), \Xi_c(t))$, and
   `printed_eq2_not_geodesic_counterexample` refutes the literal printed Eq. (2).
2. In Eqs. (4)–(5) (lines 170 and 176 of `content.tex`), the density
   exponent is printed as $-\frac{1}{2} c_X^{\mathrm{T}} \Sigma c_X$ using the covariance matrix
   $\Sigma$ instead of the precision matrix $-\frac{1}{2} c_X^{\mathrm{T}} \Sigma^{-1} c_X$.
   `concentratedGaussianDensity` and `expWrappedNormalDensity` use `Cov⁻¹`, and
   `printed_gaussianDensity_precision_counterexample` refutes the literal printed exponent.
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2506_01086

section TangentCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}

/-- Linear equivalence $c_{B_p} \colon T_p\mathcal{M} \simeq_{\mathbb{R}} \mathbb{R}^d$ sending a
tangent vector $X = \sum_{i=1}^d c_i e_i$ to its coordinate vector in a basis $B_p$. -/
noncomputable def basisCoord (B : Module.Basis (Fin d) ℝ V) : V ≃ₗ[ℝ] (Fin d → ℝ) :=
  B.equivFun

/-- Definitional expansion of `basisCoord`. -/
theorem basisCoord_def (B : Module.Basis (Fin d) ℝ V) :
    basisCoord B = B.equivFun := by
  rw [basisCoord]

/-- Evaluation of `basisCoord B X` at index `i`. -/
@[simp]
theorem basisCoord_apply (B : Module.Basis (Fin d) ℝ V) (X : V) (i : Fin d) :
    basisCoord B X i = B.equivFun X i := by
  rw [basisCoord]

/-- Inverse coordinate map $c_{B_p}^{-1}(c) = \sum_{i=1}^d c_i e_i$. -/
@[simp]
theorem basisCoord_symm_apply (B : Module.Basis (Fin d) ℝ V) (c : Fin d → ℝ) :
    (basisCoord B).symm c = ∑ i : Fin d, c i • B i := by
  rw [basisCoord, Module.Basis.equivFun_symm_apply]

/-- Coordinates of the `i`-th basis vector `B i` form the standard unit vector `Pi.single i 1`. -/
@[simp]
theorem basisCoord_self (B : Module.Basis (Fin d) ℝ V) (i : Fin d) :
    basisCoord B (B i) = Pi.single i 1 := by
  ext j
  simp [basisCoord, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

end TangentCoordinates

section ConnectionAndMaps

/-- Coordinate representation $\Gamma \colon \mathbb{R}^d \to (\mathbb{R}^d \to_{\mathbb{R}}
\mathbb{R}^d \to_{\mathbb{R}} \mathbb{R}^d)$ of an affine connection in a local chart. -/
abbrev ChristoffelMap (d : ℕ) :=
  (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)

/-- Parallel transport ODE system (Eq. (2)) along a coordinate curve $\gamma_c(t)$ with velocity
$\Xi_c(t)$ and transported vector field $\Psi_c(t)$ on an interval `I ⊆ ℝ`. -/
def IsParallelTransportODE {d : ℕ} (Γ : ChristoffelMap d)
    (γc Ξc Ψc : ℝ → Fin d → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivWithinAt γc (Ξc t) I t ∧
      HasDerivWithinAt Ξc (-Γ (γc t) (Ξc t) (Ξc t)) I t ∧
      HasDerivWithinAt Ψc (-Γ (γc t) (Ξc t) (Ψc t)) I t

/-- Definitional expansion of `IsParallelTransportODE`. -/
theorem isParallelTransportODE_def {d : ℕ} (Γ : ChristoffelMap d)
    (γc Ξc Ψc : ℝ → Fin d → ℝ) (I : Set ℝ) :
    IsParallelTransportODE Γ γc Ξc Ψc I ↔
      ∀ t ∈ I,
        HasDerivWithinAt γc (Ξc t) I t ∧
          HasDerivWithinAt Ξc (-Γ (γc t) (Ξc t) (Ξc t)) I t ∧
          HasDerivWithinAt Ψc (-Γ (γc t) (Ξc t) (Ψc t)) I t := by
  rw [IsParallelTransportODE]

/-- Coordinate geodesic ODE $\dot{\gamma}_c = \Xi_c$,
$\dot{\Xi}_c = -\Gamma(\gamma_c, \Xi_c, \Xi_c)$. -/
def IsGeodesicODE {d : ℕ} (Γ : ChristoffelMap d) (γc Ξc : ℝ → Fin d → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivWithinAt γc (Ξc t) I t ∧
      HasDerivWithinAt Ξc (-Γ (γc t) (Ξc t) (Ξc t)) I t

/-- A solution to `IsParallelTransportODE` projects to a geodesic coordinate curve. -/
theorem IsParallelTransportODE.isGeodesicODE {d : ℕ} {Γ : ChristoffelMap d}
    {γc Ξc Ψc : ℝ → Fin d → ℝ} {I : Set ℝ}
    (h : IsParallelTransportODE Γ γc Ξc Ψc I) : IsGeodesicODE Γ γc Ξc I :=
  fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩

/-- The velocity field $\Xi_c$ of a geodesic is parallel-transported along itself. -/
theorem IsGeodesicODE.self_parallelTransport {d : ℕ} {Γ : ChristoffelMap d}
    {γc Ξc : ℝ → Fin d → ℝ} {I : Set ℝ}
    (h : IsGeodesicODE Γ γc Ξc I) : IsParallelTransportODE Γ γc Ξc Ξc I :=
  fun t ht ↦ ⟨(h t ht).1, (h t ht).2, (h t ht).2⟩

/-- The zero vector field is parallel-transported along any geodesic. -/
theorem IsGeodesicODE.zero_parallelTransport {d : ℕ} {Γ : ChristoffelMap d}
    {γc Ξc : ℝ → Fin d → ℝ} {I : Set ℝ}
    (h : IsGeodesicODE Γ γc Ξc I) : IsParallelTransportODE Γ γc Ξc 0 I := by
  intro t ht
  refine ⟨(h t ht).1, (h t ht).2, ?_⟩
  simp only [Pi.zero_apply, map_zero, neg_zero]
  exact hasDerivWithinAt_const t I (0 : Fin d → ℝ)

/-- Sum of two parallel-transported vector fields along the same geodesic is
parallel-transported. -/
theorem IsParallelTransportODE.add_vec {d : ℕ} {Γ : ChristoffelMap d}
    {γc Ξc Ψ₁ Ψ₂ : ℝ → Fin d → ℝ} {I : Set ℝ}
    (h₁ : IsParallelTransportODE Γ γc Ξc Ψ₁ I)
    (h₂ : IsParallelTransportODE Γ γc Ξc Ψ₂ I) :
    IsParallelTransportODE Γ γc Ξc (Ψ₁ + Ψ₂) I := by
  intro t ht
  refine ⟨(h₁ t ht).1, (h₁ t ht).2.1, ?_⟩
  have hsum := ((h₁ t ht).2.2).add ((h₂ t ht).2.2)
  have hrhs : -Γ (γc t) (Ξc t) (Ψ₁ t) + -Γ (γc t) (Ξc t) (Ψ₂ t) =
      -Γ (γc t) (Ξc t) ((Ψ₁ + Ψ₂) t) := by
    simp only [Pi.add_apply, map_add]
    abel
  rwa [hrhs] at hsum

/-- Scalar multiple of a parallel-transported vector field is parallel-transported. -/
theorem IsParallelTransportODE.smul_vec {d : ℕ} {Γ : ChristoffelMap d}
    {γc Ξc Ψ : ℝ → Fin d → ℝ} {I : Set ℝ} (a : ℝ)
    (h : IsParallelTransportODE Γ γc Ξc Ψ I) :
    IsParallelTransportODE Γ γc Ξc (a • Ψ) I := by
  intro t ht
  refine ⟨(h t ht).1, (h t ht).2.1, ?_⟩
  have hsmul := ((h t ht).2.2).const_smul a
  have hrhs : a • (-Γ (γc t) (Ξc t) (Ψ t)) = -Γ (γc t) (Ξc t) ((a • Ψ) t) := by
    simp [map_smul, smul_neg]
  rwa [hrhs] at hsmul

private lemma hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![d₀, d₁] t := by
  have hpi := (hasFDerivAt_pi (φ := fun (i : Fin 2) (s : ℝ) ↦ ![f₀ s, f₁ s] i)
    (φ' := fun (i : Fin 2) ↦ ContinuousLinearMap.toSpanSingleton ℝ (![d₀, d₁] i))
    (x := t)).mpr fun i ↦ by
      fin_cases i
      · exact h₀.hasFDerivAt
      · exact h₁.hasFDerivAt
  have hfn : (fun s (i : Fin 2) ↦ ![f₀ s, f₁ s] i) = fun s ↦ ![f₀ s, f₁ s] := rfl
  have hclm : ContinuousLinearMap.pi
      (fun (i : Fin 2) ↦ ContinuousLinearMap.toSpanSingleton ℝ (![d₀, d₁] i)) =
      ContinuousLinearMap.toSpanSingleton ℝ ![d₀, d₁] := by
    refine ContinuousLinearMap.ext fun x ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [hfn, hclm] at hpi
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hpi.hasDerivAt

/-- Counterexample for Eq. (2) (`content.tex:84`):
for a non-trivial symmetric Christoffel symbol $\Gamma$, the printed velocity equation
$\dot{\Xi}_c = -\Gamma(\gamma_c, \Xi_c, \Psi_c)$ differs from the geodesic equation
$\dot{\Xi}_c = -\Gamma(\gamma_c, \Xi_c, \Xi_c)$ whenever $\Psi_c$ is not collinear with $\Xi_c$,
so any curve solving the literal printed Eq. (2) with $\gamma_c(0) = (0, 0)$, $\Xi_c(0) = (1, 0)$,
$\Psi_c(0) = (0, 1)$ cannot satisfy `IsGeodesicODE` on `[0, 1]`. -/
theorem printed_eq2_not_geodesic_counterexample :
    ∃ (Γ : ChristoffelMap 2) (γc Ξc Ψc : ℝ → Fin 2 → ℝ),
      (∀ x u v, Γ x u v = Γ x v u) ∧
      IsGeodesicODE Γ γc Ξc (Set.Icc 0 1) ∧
      -Γ (γc 0) (Ξc 0) (Ψc 0) ≠ -Γ (γc 0) (Ξc 0) (Ξc 0) ∧
      (∀ (γc' Ξc' Ψc' : ℝ → Fin 2 → ℝ),
        γc' 0 = ![0, 0] → Ξc' 0 = ![1, 0] → Ψc' 0 = ![0, 1] →
        HasDerivWithinAt Ξc' (-Γ (γc' 0) (Ξc' 0) (Ψc' 0)) (Set.Icc 0 1) 0 →
        ¬ IsGeodesicODE Γ γc' Ξc' (Set.Icc 0 1)) ∧
      (∃ (γc' Ξc' Ψc' : ℝ → Fin 2 → ℝ),
        γc' 0 = ![0, 0] ∧ Ξc' 0 = ![1, 0] ∧ Ψc' 0 = ![0, 1] ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt γc' (Ξc' t) (Set.Icc 0 1) t ∧
            HasDerivWithinAt Ξc' (-Γ (γc' t) (Ξc' t) (Ψc' t)) (Set.Icc 0 1) t ∧
            HasDerivWithinAt Ψc' (-Γ (γc' t) (Ξc' t) (Ψc' t)) (Set.Icc 0 1) t) ∧
        ¬ IsGeodesicODE Γ γc' Ξc' (Set.Icc 0 1)) := by
  let Γ : ChristoffelMap 2 := fun _ ↦
    { toFun := fun u ↦
        { toFun := fun v ↦ ![u 0 * v 1 + u 1 * v 0, 0]
          map_add' := fun v₁ v₂ ↦ by
            ext i
            fin_cases i
            · simp [mul_add]; ring
            · simp
          map_smul' := fun c v ↦ by
            ext i
            fin_cases i
            · simp [smul_eq_mul]; ring
            · simp }
      map_add' := fun u₁ u₂ ↦ by
        ext v i
        fin_cases i
        · simp [add_mul]; ring
        · simp
      map_smul' := fun c u ↦ by
        ext v i
        fin_cases i
        · simp [smul_eq_mul]; ring
        · simp }
  let γc : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 0]
  let Ξc : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let Ψc : ℝ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  have hsymm : ∀ x u v, Γ x u v = Γ x v u := by
    intro x u v
    ext i
    fin_cases i
    · simp [Γ]; ring
    · simp [Γ]
  have hgeo : IsGeodesicODE Γ γc Ξc (Set.Icc 0 1) := by
    intro t _
    refine ⟨?_, ?_⟩
    · exact (hasDerivAt_fin2 (hasDerivAt_id t) (hasDerivAt_const t 0)).hasDerivWithinAt
    · have hzero : -Γ (γc t) (Ξc t) (Ξc t) = 0 := by
        ext i
        fin_cases i <;> simp [Γ, Ξc]
      rw [hzero]
      exact hasDerivWithinAt_const t (Set.Icc 0 1) (![1, 0] : Fin 2 → ℝ)
  have hne : -Γ (γc 0) (Ξc 0) (Ψc 0) ≠ -Γ (γc 0) (Ξc 0) (Ξc 0) := by
    intro heq
    have h0 := congrFun heq 0
    simp [Γ, γc, Ξc, Ψc] at h0
  have himp : ∀ (γc' Ξc' Ψc' : ℝ → Fin 2 → ℝ),
      γc' 0 = ![0, 0] → Ξc' 0 = ![1, 0] → Ψc' 0 = ![0, 1] →
      HasDerivWithinAt Ξc' (-Γ (γc' 0) (Ξc' 0) (Ψc' 0)) (Set.Icc (0 : ℝ) 1) 0 →
      ¬ IsGeodesicODE Γ γc' Ξc' (Set.Icc (0 : ℝ) 1) := by
    intro γc' Ξc' Ψc' hγ0 hΞ0 hΨ0 hprinted hgeo'
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc_zero_one 0 h0mem
    have h1 := hprinted.derivWithin hu
    have h2 := (hgeo' 0 h0mem).2.derivWithin hu
    have heq' : -Γ (γc' 0) (Ξc' 0) (Ψc' 0) = -Γ (γc' 0) (Ξc' 0) (Ξc' 0) := h1.symm.trans h2
    have hγc0 : γc 0 = ![0, 0] := rfl
    have hΞc0 : Ξc 0 = ![1, 0] := rfl
    have hΨc0 : Ψc 0 = ![0, 1] := rfl
    rw [hγ0, hΞ0, hΨ0, ← hγc0, ← hΞc0, ← hΨc0] at heq'
    exact hne heq'
  refine ⟨Γ, γc, Ξc, Ψc, hsymm, hgeo, hne, himp, ?_⟩
  let γc' : ℝ → Fin 2 → ℝ := fun t ↦ ![1 - Real.exp (-t), 0]
  let Ξc' : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), 0]
  let Ψc' : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t) - 1, 1]
  have hγ'0 : γc' 0 = ![0, 0] := by simp [γc']
  have hΞ'0 : Ξc' 0 = ![1, 0] := by simp [Ξc']
  have hΨ'0 : Ψc' 0 = ![0, 1] := by simp [Ψc']
  have hode' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γc' (Ξc' t) (Set.Icc 0 1) t ∧
        HasDerivWithinAt Ξc' (-Γ (γc' t) (Ξc' t) (Ψc' t)) (Set.Icc 0 1) t ∧
        HasDerivWithinAt Ψc' (-Γ (γc' t) (Ξc' t) (Ψc' t)) (Set.Icc 0 1) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hrhs : -Γ (γc' t) (Ξc' t) (Ψc' t) = ![-Real.exp (-t), 0] := by
      ext i
      fin_cases i <;> simp [Γ, γc', Ξc', Ψc']
    refine ⟨?_, ?_, ?_⟩
    · have h0 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
        simpa [sub_eq_add_neg] using hexp.neg.const_add (1 : ℝ)
      exact (hasDerivAt_fin2 h0 (hasDerivAt_const t 0)).hasDerivWithinAt
    · rw [hrhs]
      exact (hasDerivAt_fin2 hexp (hasDerivAt_const t 0)).hasDerivWithinAt
    · rw [hrhs]
      have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1) (-Real.exp (-t)) t := by
        simpa using hexp.sub_const (1 : ℝ)
      exact (hasDerivAt_fin2 h0 (hasDerivAt_const t 1)).hasDerivWithinAt
  exact ⟨γc', Ξc', Ψc', hγ'0, hΞ'0, hΨ'0, hode',
    himp γc' Ξc' Ψc' hγ'0 hΞ'0 hΨ'0 (hode' 0 ⟨le_rfl, zero_le_one⟩).2.1⟩

/-- Local exponential and logarithmic inverse-pair interface on a manifold `M` with tangent
spaces `V p`, locally inverse to each other on `domain p ⊆ M` and `vecDomain p ⊆ V p` (used for
concrete embedded spaces in `ManifoldExamples.lean`). -/
structure ExpLogMaps (M : Type*) (V : M → Type*) [∀ p, Zero (V p)] where
  /-- Exponential map $\exp_p \colon T_p\mathcal{M} \to \mathcal{M}$. -/
  exp : ∀ p : M, V p → M
  /-- Logarithmic map $\log_p \colon \mathcal{M} \to T_p\mathcal{M}$. -/
  log : ∀ p : M, M → V p
  /-- Manifold domain on which $\exp_p \circ \log_p = \mathrm{id}$. -/
  domain : M → Set M
  /-- Tangent domain around `0` on which $\log_p \circ \exp_p = \mathrm{id}$. -/
  vecDomain : ∀ p : M, Set (V p)
  /-- Basepoint membership `p ∈ domain p`. -/
  mem_domain_self : ∀ p : M, p ∈ domain p
  /-- Origin membership `0 ∈ vecDomain p`. -/
  zero_mem_vecDomain : ∀ p : M, (0 : V p) ∈ vecDomain p
  /-- Exponential map sends `0` to the basepoint `p`. -/
  exp_zero : ∀ p : M, exp p 0 = p
  /-- Logarithmic map sends `p` to `0`. -/
  log_self : ∀ p : M, log p p = 0
  /-- Right-inverse identity $\exp_p(\log_p q) = q$ on `domain p`. -/
  exp_log : ∀ {p q : M}, q ∈ domain p → exp p (log p q) = q
  /-- Left-inverse identity $\log_p(\exp_p X) = X$ on `vecDomain p`. -/
  log_exp : ∀ {p : M} {X : V p}, X ∈ vecDomain p → log p (exp p X) = X

/-- Canonical $C^1$ manifold retraction $\mathrm{retr}_p \colon T_p\mathcal{M} \to \mathcal{M}$
satisfying $\mathrm{retr}_p(0) = p$ and $D(\mathrm{retr}_p)_0 = \mathrm{id}_{T_p\mathcal{M}}$
(Section II.A, lines 100–102), recalling `Optimization.Retraction`. -/
abbrev ManifoldRetraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :=
  Optimization.Retraction I M

/-- Canonical local inverse retraction $\mathrm{retr}_p^{-1} \colon \mathcal{M} \to
T_p\mathcal{M}$ defined on an open neighborhood of $p$ (Section II.A, lines 102–103), recalling
`Optimization.InverseRetraction`. -/
abbrev ManifoldInverseRetraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (R : ManifoldRetraction I M) :=
  Optimization.InverseRetraction R

/-- Canonical vector transport $T_x(v) \colon T_x\mathcal{M} \to T_{R_x(v)}\mathcal{M}$
associated with a retraction `R`, recalling `Optimization.VectorTransport`. -/
abbrev ManifoldVectorTransport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (R : ManifoldRetraction I M) :=
  Optimization.VectorTransport R

/-- Centering property of a manifold retraction: $\mathrm{retr}_x(0) = x$. -/
theorem manifoldRetraction_apply_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (R : ManifoldRetraction I M) (x : M) :
    R x 0 = x :=
  Optimization.Retraction.apply_zero_eq R x

/-- Local rigidity of a manifold retraction: $D(\mathrm{retr}_x)_0(v) = v$. -/
theorem manifoldRetraction_mfderiv_zero_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (R : ManifoldRetraction I M) (x : M) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 v = v :=
  Optimization.Retraction.mfderiv_zero_apply R x v

/-- Basepoint identity of an inverse retraction: $\mathrm{retr}_x^{-1}(x) = 0$. -/
theorem manifoldInverseRetraction_apply_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {R : ManifoldRetraction I M} (Rinv : ManifoldInverseRetraction R) (x : M) :
    Rinv x x = 0 :=
  Optimization.InverseRetraction.apply_self Rinv x

/-- Differential of an inverse retraction at the basepoint: $D(\mathrm{retr}_x^{-1})_x(w) = w$. -/
theorem manifoldInverseRetraction_mfderiv_self_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : ManifoldRetraction I M} (Rinv : ManifoldInverseRetraction R) (x : M)
    (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, TangentSpace I x) (Rinv x) x w = w :=
  Optimization.InverseRetraction.mfderiv_self_apply Rinv x w

/-- Every geodesically complete smooth Riemannian manifold admits canonical retraction,
local inverse retraction, and parallel-transport vector transport structures given by
`Optimization.Retraction.riemannianExp`, `Optimization.InverseRetraction.riemannianLog`, and
`Optimization.VectorTransport.parallelTransport`. -/
theorem exists_riemannian_retraction_log_parallelTransport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ p : M, TauCeti.Manifold.IsGeodesicallyCompleteAt I M p) :
    ∃ (R : ManifoldRetraction I M)
      (Rinv : ManifoldInverseRetraction R)
      (T : ManifoldVectorTransport R),
      R = Optimization.Retraction.riemannianExp I M hcomp ∧
      (∀ x y, Rinv x y = Optimization.InverseRetraction.riemannianLog I M hcomp x y) ∧
      (∀ x v w, T x v w = Optimization.VectorTransport.parallelTransport I M hcomp x v w) :=
  ⟨Optimization.Retraction.riemannianExp I M hcomp,
    Optimization.InverseRetraction.riemannianLog I M hcomp,
    Optimization.VectorTransport.parallelTransport I M hcomp,
    rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end ConnectionAndMaps

section LieGroupJacobians

/-- Left-translated map $q \mapsto f(q \cdot p) \cdot f(p)^{-1}$ whose differential at $q = 1$
defines the left Jacobian of $f$ at $p$ (Section II.B, item 2). -/
def leftTranslatedMap {G₁ G₂ : Type*} [Mul G₁] [Group G₂]
    (f : G₁ → G₂) (p q : G₁) : G₂ :=
  f (q * p) * (f p)⁻¹

/-- Definitional expansion of `leftTranslatedMap`. -/
theorem leftTranslatedMap_def {G₁ G₂ : Type*} [Mul G₁] [Group G₂] (f : G₁ → G₂) (p q : G₁) :
    leftTranslatedMap f p q = f (q * p) * (f p)⁻¹ := by
  rw [leftTranslatedMap]

/-- Evaluating `leftTranslatedMap f p` at the identity `1` yields `1`. -/
@[simp]
theorem leftTranslatedMap_one {G₁ G₂ : Type*} [MulOneClass G₁] [Group G₂] (f : G₁ → G₂) (p : G₁) :
    leftTranslatedMap f p 1 = 1 := by
  simp [leftTranslatedMap_def]

/-- First crossed-translated map $q \mapsto f(q) \cdot f(p)^{-1}$ whose differential at $q = p$
defines the first crossed Jacobian of $f$ at $p$ (Section II.B, item 3). -/
def crossedMapRight {G₁ G₂ : Type*} [Group G₂] (f : G₁ → G₂) (p q : G₁) : G₂ :=
  f q * (f p)⁻¹

/-- Definitional expansion of `crossedMapRight`. -/
theorem crossedMapRight_def {G₁ G₂ : Type*} [Group G₂] (f : G₁ → G₂) (p q : G₁) :
    crossedMapRight f p q = f q * (f p)⁻¹ := by
  rw [crossedMapRight]

/-- Evaluating `crossedMapRight f p` at `p` yields `1`. -/
@[simp]
theorem crossedMapRight_self {G₁ G₂ : Type*} [Group G₂] (f : G₁ → G₂) (p : G₁) :
    crossedMapRight f p p = 1 := by
  simp [crossedMapRight_def]

/-- Second crossed-translated map $q \mapsto f(q \cdot p)$ whose differential at $q = 1$ defines
the second crossed Jacobian of $f$ at $p$ (Section II.B, item 3). -/
def crossedMapLeft {G₁ G₂ : Type*} [Mul G₁] (f : G₁ → G₂) (p q : G₁) : G₂ :=
  f (q * p)

/-- Definitional expansion of `crossedMapLeft`. -/
theorem crossedMapLeft_def {G₁ G₂ : Type*} [Mul G₁] (f : G₁ → G₂) (p q : G₁) :
    crossedMapLeft f p q = f (q * p) := by
  rw [crossedMapLeft]

/-- Evaluating `crossedMapLeft f p` at `1` yields `f p`. -/
@[simp]
theorem crossedMapLeft_one {G₁ G₂ : Type*} [MulOneClass G₁] (f : G₁ → G₂) (p : G₁) :
    crossedMapLeft f p 1 = f p := by
  simp [crossedMapLeft_def]

/-- Composition identity linking `crossedMapRight`, `crossedMapLeft`, and `leftTranslatedMap`. -/
theorem crossedMapRight_comp_crossedMapLeft {G₁ G₂ : Type*} [Mul G₁] [Group G₂]
    (f : G₁ → G₂) (p q : G₁) :
    crossedMapRight f p (crossedMapLeft id p q) = leftTranslatedMap f p q := by
  rw [crossedMapRight_def, crossedMapLeft_def, leftTranslatedMap_def, id_eq]

/-- On normed additive spaces, the Fréchet derivative at `0` of the additive left-translated map
$q \mapsto f(q + p) - f(p)$ equals `fderiv ℝ f p` (confirming that left and right Jacobians
coincide in Euclidean spaces). -/
theorem fderiv_addLeftTranslated_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} :
    fderiv ℝ (fun q ↦ f (q + p) - f p) 0 = fderiv ℝ f p := by
  have hcomp : fderiv ℝ (fun q ↦ f (q + p)) 0 = fderiv ℝ f (0 + p) :=
    fderiv_comp_add_right p
  have hsub : fderiv ℝ (fun q ↦ f (q + p) - f p) 0 = fderiv ℝ (fun q ↦ f (q + p)) 0 :=
    fderiv_sub_const (f p)
  rw [hsub, hcomp, zero_add]

/-- On normed additive spaces, the Fréchet derivative at `p` of the first additive crossed map
$q \mapsto f(q) - f(p)$ equals `fderiv ℝ f p` (Section II.B, item 3). -/
theorem fderiv_addCrossedRight {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} :
    fderiv ℝ (fun q ↦ f q - f p) p = fderiv ℝ f p :=
  fderiv_sub_const (f p)

/-- On normed additive spaces, the Fréchet derivative at `0` of the second additive crossed map
$q \mapsto f(q + p)$ equals `fderiv ℝ f p` (Section II.B, item 3). -/
theorem fderiv_addCrossedLeft_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} :
    fderiv ℝ (fun q ↦ f (q + p)) 0 = fderiv ℝ f p := by
  rw [fderiv_comp_add_right p, zero_add]

end LieGroupJacobians

section ManifoldNormal

/-- Covariance matrix condition $\Sigma^{ij} = \int_{\mathcal{M}} c_{B_p}(\log_p q)_i \,
c_{B_p}(\log_p q)_j \, \mu(\mathrm{d}q)$ (Eq. (3)). -/
def IsCovarianceMatrix {M V : Type*} [MeasurableSpace M] {d : ℕ}
    (μ : MeasureTheory.Measure M) (logMap : M → M → V) (coord : V → Fin d → ℝ)
    (p : M) (Cov : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d, Cov i j = ∫ q, coord (logMap p q) i * coord (logMap p q) j ∂μ

/-- Definitional expansion of `IsCovarianceMatrix`. -/
theorem isCovarianceMatrix_def {M V : Type*} [MeasurableSpace M] {d : ℕ}
    (μ : MeasureTheory.Measure M) (logMap : M → M → V) (coord : V → Fin d → ℝ)
    (p : M) (Cov : Matrix (Fin d) (Fin d) ℝ) :
    IsCovarianceMatrix μ logMap coord p Cov ↔
      ∀ i j : Fin d, Cov i j = ∫ q, coord (logMap p q) i * coord (logMap p q) j ∂μ := by
  rw [IsCovarianceMatrix]

/-- Any covariance matrix satisfying `IsCovarianceMatrix` is symmetric. -/
theorem isSymm_of_isCovarianceMatrix {M V : Type*} [MeasurableSpace M] {d : ℕ}
    {μ : MeasureTheory.Measure M} {logMap : M → M → V} {coord : V → Fin d → ℝ}
    {p : M} {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : IsCovarianceMatrix μ logMap coord p Cov) : Cov.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hCov j i, hCov i j]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  exact mul_comm _ _

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun q ↦ ∑ i ∈ s, f i q) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MeasureTheory.integrable_zero α ℝ μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ q, (∑ i ∈ s, f i q) ∂μ = ∑ i ∈ s, ∫ q, f i q ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : MeasureTheory.Integrable (fun q ↦ ∑ i ∈ s, f i q) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add ha_int hs_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Any integrable covariance matrix satisfying `IsCovarianceMatrix` is positive semidefinite. -/
theorem posSemidef_of_isCovarianceMatrix {M V : Type*} [MeasurableSpace M] {d : ℕ}
    {μ : MeasureTheory.Measure M} {logMap : M → M → V} {coord : V → Fin d → ℝ}
    {p : M} {Cov : Matrix (Fin d) (Fin d) ℝ}
    (hCov : IsCovarianceMatrix μ logMap coord p Cov)
    (hint : ∀ i j : Fin d,
      MeasureTheory.Integrable (fun q ↦ coord (logMap p q) i * coord (logMap p q) j) μ) :
    Cov.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_of_isCovarianceMatrix hCov, fun x ↦ ?_⟩
  let g : Fin d → Fin d → M → ℝ :=
    fun i j q ↦ x i * (coord (logMap p q) i * coord (logMap p q) j * x j)
  have hint_ij : ∀ i j : Fin d, MeasureTheory.Integrable (g i j) μ :=
    fun i j ↦ ((hint i j).mul_const (x j)).const_mul (x i)
  have hquad : star x ⬝ᵥ (Cov *ᵥ x) =
      ∫ q, (∑ i : Fin d, x i * coord (logMap p q) i) ^ 2 ∂μ := by
    have h1 : star x ⬝ᵥ (Cov *ᵥ x) = ∑ i : Fin d, ∑ j : Fin d, ∫ q, g i j q ∂μ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hCov i j, ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
    have h2 : (∑ i : Fin d, ∑ j : Fin d, ∫ q, g i j q ∂μ) =
        ∫ q, (∑ i : Fin d, ∑ j : Fin d, g i j q) ∂μ := by
      have hinner : ∀ i : Fin d,
          (∑ j : Fin d, ∫ q, g i j q ∂μ) = ∫ q, (∑ j : Fin d, g i j q) ∂μ :=
        fun i ↦ (integral_finset_sum_real Finset.univ (fun j q ↦ g i j q)
          (fun j _ ↦ hint_ij i j)).symm
      simp_rw [hinner]
      exact (integral_finset_sum_real Finset.univ (fun i q ↦ ∑ j : Fin d, g i j q)
        (fun i _ ↦ integrable_finset_sum_real Finset.univ (fun j q ↦ g i j q)
          fun j _ ↦ hint_ij i j)).symm
    have h3 : (fun q ↦ ∑ i : Fin d, ∑ j : Fin d, g i j q) =
        fun q ↦ (∑ i : Fin d, x i * coord (logMap p q) i) ^ 2 := by
      funext q
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g]
      ring
    rw [h1, h2, h3]
  rw [hquad]
  exact MeasureTheory.integral_nonneg fun q ↦ sq_nonneg _

/-- Concentrated Gaussian probability density $p_{\mathrm{pdf},c}(p; p_\mu, \Sigma) =
A \exp(-\frac{1}{2} c_X^{\mathrm{T}} \Sigma^{-1} c_X)$ (Eq. (4), repaired with precision matrix
$\Sigma^{-1}$). -/
noncomputable def concentratedGaussianDensity {d : ℕ} (A : ℝ) (c : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  A * Real.exp (-(1 / 2 : ℝ) * (c ⬝ᵥ (Cov⁻¹ *ᵥ c)))

/-- Definitional expansion of `concentratedGaussianDensity`. -/
theorem concentratedGaussianDensity_def {d : ℕ} (A : ℝ) (c : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) :
    concentratedGaussianDensity A c Cov =
      A * Real.exp (-(1 / 2 : ℝ) * (c ⬝ᵥ (Cov⁻¹ *ᵥ c))) := by
  rw [concentratedGaussianDensity]

/-- Exponential wrapped normal probability density $p_{\mathrm{pdf},w}(p; p_\mu, \Sigma) =
B \nu_{p_\mu}(p) \exp(-\frac{1}{2} c_X^{\mathrm{T}} \Sigma^{-1} c_X)$ (Eq. (5), repaired with
precision matrix $\Sigma^{-1}$). -/
noncomputable def expWrappedNormalDensity {d : ℕ} (B ν : ℝ) (c : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  B * ν * Real.exp (-(1 / 2 : ℝ) * (c ⬝ᵥ (Cov⁻¹ *ᵥ c)))

/-- Definitional expansion of `expWrappedNormalDensity`. -/
theorem expWrappedNormalDensity_def {d : ℕ} (B ν : ℝ) (c : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) :
    expWrappedNormalDensity B ν c Cov =
      B * ν * Real.exp (-(1 / 2 : ℝ) * (c ⬝ᵥ (Cov⁻¹ *ᵥ c))) := by
  rw [expWrappedNormalDensity]

/-- Concentrated Gaussian density at `c = 0` ($p = p_\mu$) equals the normalization constant `A`. -/
@[simp]
theorem concentratedGaussianDensity_zero_coord {d : ℕ} (A : ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) :
    concentratedGaussianDensity A 0 Cov = A := by
  simp [concentratedGaussianDensity_def]

/-- Exponential wrapped normal density at `c = 0` equals `B * ν`. -/
@[simp]
theorem expWrappedNormalDensity_zero_coord {d : ℕ} (B ν : ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) :
    expWrappedNormalDensity B ν 0 Cov = B * ν := by
  simp [expWrappedNormalDensity_def]

/-- Concentrated Gaussian density is nonnegative when `0 ≤ A`. -/
theorem concentratedGaussianDensity_nonneg {d : ℕ} {A : ℝ} (hA : 0 ≤ A) (c : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ concentratedGaussianDensity A c Cov := by
  rw [concentratedGaussianDensity_def]
  exact mul_nonneg hA (Real.exp_nonneg _)

/-- Exponential wrapped normal density is nonnegative when `0 ≤ B` and `0 ≤ ν`. -/
theorem expWrappedNormalDensity_nonneg {d : ℕ} {B ν : ℝ} (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (c : Fin d → ℝ) (Cov : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ expWrappedNormalDensity B ν c Cov := by
  rw [expWrappedNormalDensity_def]
  exact mul_nonneg (mul_nonneg hB hν) (Real.exp_nonneg _)

/-- When `0 ≤ A` and `Cov` is positive definite, `concentratedGaussianDensity A c Cov` is
bounded above by its value `A` at the mean `c = 0`. -/
theorem concentratedGaussianDensity_le_at_zero {d : ℕ} {A : ℝ} (hA : 0 ≤ A) (c : Fin d → ℝ)
    {Cov : Matrix (Fin d) (Fin d) ℝ} (hCov : Cov.PosDef) :
    concentratedGaussianDensity A c Cov ≤ concentratedGaussianDensity A 0 Cov := by
  rw [concentratedGaussianDensity_zero_coord, concentratedGaussianDensity_def]
  have hquad : 0 ≤ c ⬝ᵥ (Cov⁻¹ *ᵥ c) := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hCov.inv.posSemidef).2 c
    simpa only [star_trivial] using h0
  have hexp : Real.exp (-(1 / 2 : ℝ) * (c ⬝ᵥ (Cov⁻¹ *ᵥ c))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  nlinarith

/-- On flat manifolds where the volume density satisfies `ν = 1` and `B = A`, the exponential
wrapped normal density reduces identically to the concentrated Gaussian density. -/
theorem expWrappedNormalDensity_eq_concentrated_of_volume_one {d : ℕ} (A : ℝ) (c : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) :
    expWrappedNormalDensity A 1 c Cov = concentratedGaussianDensity A c Cov := by
  simp [expWrappedNormalDensity_def, concentratedGaussianDensity_def]

/-- Counterexample for Eqs. (4)–(5) (`content.tex:170,176`): the printed density
exponent $-\frac{1}{2} c_X^{\mathrm{T}} \Sigma c_X$ uses $\Sigma$ instead of the precision matrix
$\Sigma^{-1}$. For the non-diagonal positive definite matrix
$\Sigma = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $c = (1, 0)^{\mathrm{T}}$,
the printed negative-twice log-density exponent equals `2`, whereas
$c^{\mathrm{T}} \Sigma^{-1} c = 2 / 3$. -/
theorem printed_gaussianDensity_precision_counterexample :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ),
      S 0 1 ≠ 0 ∧ S.PosDef ∧
        -(2 : ℝ) * Real.log (Real.exp (-(1 / 2 : ℝ) * (c ⬝ᵥ (S *ᵥ c)))) ≠
          c ⬝ᵥ (S⁻¹ *ᵥ c) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  let c : Fin 2 → ℝ := ![(1 : ℝ), 0]
  refine ⟨S, c, by norm_num [S], ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    · have hquad : star x ⬝ᵥ (S *ᵥ x) =
          (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, S,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      rw [hquad]
      rcases Function.ne_iff.mp hx with ⟨i, hi⟩
      fin_cases i
      · have hx0 : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · have hx1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  · let B : Matrix (Fin 2) (Fin 2) ℝ := !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), (2 / 3)]
    have hmul : S * B = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [S, B]
    have hinv : S⁻¹ = B := Matrix.inv_eq_right_inv hmul
    rw [hinv, Real.log_exp]
    have hlhs : -(2 : ℝ) * (-(1 / 2 : ℝ) * (c ⬝ᵥ (S *ᵥ c))) = 2 := by
      norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S, c]
    have hrhs : c ⬝ᵥ (B *ᵥ c) = 2 / 3 := by
      norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two, B, c]
    rw [hlhs, hrhs]
    norm_num

end ManifoldNormal

section DynamicalSystems

/-- Continuous deterministic dynamical system $\frac{\mathrm{d}}{\mathrm{d}t} p(t) =
f(p(t), q(t), t)$ on a smooth manifold `M` with model `I` (Eq. (1)). -/
def IsManifoldContinuousDynamics
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Q : Type*} (f : (x : M) → Q → ℝ → TangentSpace I x)
    (p : ℝ → M) (q : ℝ → Q) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasMFDerivWithinAt 𝓘(ℝ) I p s t ((ContinuousLinearMap.id ℝ ℝ).smulRight (f (p t) (q t) t))

/-- Definitional expansion of `IsManifoldContinuousDynamics`. -/
theorem isManifoldContinuousDynamics_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Q : Type*} (f : (x : M) → Q → ℝ → TangentSpace I x)
    (p : ℝ → M) (q : ℝ → Q) (s : Set ℝ) :
    IsManifoldContinuousDynamics I f p q s ↔
      ∀ t ∈ s,
        HasMFDerivWithinAt 𝓘(ℝ) I p s t
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (f (p t) (q t) t)) := by
  rw [IsManifoldContinuousDynamics]

/-- Continuous deterministic dynamical system $\frac{\mathrm{d}}{\mathrm{d}t} p(t) =
f(p(t), q(t), t)$ on a normed state space $E$ (Eq. (1)). -/
def IsEuclideanContinuousDynamics {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Q → ℝ → E) (p : ℝ → E) (q : ℝ → Q) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt p (f (p t) (q t) t) I t

/-- On a normed vector space `E` with the trivial model `𝓘(ℝ, E)`, `IsManifoldContinuousDynamics`
is equivalent to `IsEuclideanContinuousDynamics`. -/
theorem isManifoldContinuousDynamics_euclidean_iff
    {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Q → ℝ → E) (p : ℝ → E) (q : ℝ → Q) (s : Set ℝ) :
    IsManifoldContinuousDynamics 𝓘(ℝ, E) f p q s ↔ IsEuclideanContinuousDynamics f p q s := by
  refine forall₂_congr fun t _ ↦ ?_
  have h1 :
      HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, E) p s t
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (f (p t) (q t) t)) ↔
        HasFDerivWithinAt p
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (f (p t) (q t) t)) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt
  have h2 :
      HasDerivWithinAt p (f (p t) (q t) t) s t ↔
        HasFDerivWithinAt p
          (ContinuousLinearMap.toSpanSingleton ℝ (f (p t) (q t) t)) s t :=
    hasDerivWithinAt_iff_hasFDerivWithinAt
  exact h1.trans h2.symm

/-- Forward Euler discretization $\tilde{f}(p, q, t) = \exp_p(\Delta t \, f(p, q, t))$ on a
manifold `M` with tangent space `V` (Eq. (6)). -/
def forwardEulerDynamics {M V Q : Type*} [SMul ℝ V]
    (expMap : M → V → M) (f : M → Q → ℝ → V) (dt : ℝ) (p : M) (q : Q) (t : ℝ) : M :=
  expMap p (dt • f p q t)

/-- Definitional expansion of `forwardEulerDynamics`. -/
theorem forwardEulerDynamics_def {M V Q : Type*} [SMul ℝ V]
    (expMap : M → V → M) (f : M → Q → ℝ → V) (dt : ℝ) (p : M) (q : Q) (t : ℝ) :
    forwardEulerDynamics expMap f dt p q t = expMap p (dt • f p q t) := by
  rw [forwardEulerDynamics]

/-- At zero time step `dt = 0`, `forwardEulerDynamics` leaves the state unchanged whenever
`expMap p 0 = p`. -/
@[simp]
theorem forwardEulerDynamics_zero_dt {M V Q : Type*} [AddCommMonoid V] [Module ℝ V]
    {expMap : M → V → M} (hexp : ∀ p, expMap p 0 = p) (f : M → Q → ℝ → V) (p : M) (q : Q)
    (t : ℝ) :
    forwardEulerDynamics expMap f 0 p q t = p := by
  simp [forwardEulerDynamics_def, hexp]

/-- In a Euclidean space with `expMap p v = p + v`, `forwardEulerDynamics` reduces to the
standard forward Euler step $p + \Delta t \, f(p, q, t)$. -/
theorem forwardEulerDynamics_euclidean {E Q : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → Q → ℝ → E) (dt : ℝ) (p : E) (q : Q) (t : ℝ) :
    forwardEulerDynamics (fun x v ↦ x + v) f dt p q t = p + dt • f p q t := by
  rw [forwardEulerDynamics_def]

/-- Discrete stochastic system on state manifold `M` (dimension `d`) and measurement manifold `N`
(dimension `dN`) over `K` discrete time steps with step size `dt` (Section III, lines 225–241). -/
structure DiscreteStochasticSystem (M N Q : Type*) (d dN K : ℕ) where
  /-- Initial state $p_0 \in \mathcal{M}$. -/
  p₀ : M
  /-- Time step $\Delta t$. -/
  dt : ℝ
  /-- Discrete stochastic dynamics $\tilde{f} \colon \mathcal{M} \times Q \times \mathbb{R}^d
  \times \mathbb{R} \to \mathcal{M}$ (Eq. (7)). -/
  fTilde : M → Q → (Fin d → ℝ) → ℝ → M
  /-- Measurement function $h \colon \mathcal{M} \times Q \times \mathbb{R}^{d_{\mathcal{N}}}
  \times \mathbb{R} \to \mathcal{N}$ (Eq. (8)). -/
  hMeas : M → Q → (Fin dN → ℝ) → ℝ → N
  /-- Control sequence $q_0, \dots, q_{K-1} \in Q$. -/
  controls : Fin K → Q
  /-- Process noise sequence $w_0, \dots, w_{K-1} \in \mathbb{R}^d$. -/
  procNoise : Fin K → Fin d → ℝ
  /-- Process noise covariance matrices $Q_0, \dots, Q_{K-1} \in \mathbb{R}^{d \times d}$. -/
  procCov : Fin K → Matrix (Fin d) (Fin d) ℝ
  /-- Observation noise sequence $v_1, \dots, v_K \in \mathbb{R}^{d_{\mathcal{N}}}$. -/
  obsNoise : Fin K → Fin dN → ℝ
  /-- Observation noise covariance matrices $R_0, \dots, R_K$. -/
  obsCov : Fin (K + 1) → Matrix (Fin dN) (Fin dN) ℝ

/-- Unobserved state trajectory $p_0, p_1, \dots, p_K \in \mathcal{M}$ defined recursively by
$p_{n+1} = \tilde{f}(p_n, q_n, w_n, n\Delta t)$ (line 232). -/
def DiscreteStochasticSystem.trueState {M N Q : Type*} {d dN K : ℕ}
    (sys : DiscreteStochasticSystem M N Q d dN K) : Fin (K + 1) → M :=
  Fin.induction sys.p₀ fun n pn ↦
    sys.fTilde pn (sys.controls n) (sys.procNoise n) ((n.val : ℝ) * sys.dt)

/-- Initial state `trueState 0` equals `sys.p₀`. -/
@[simp]
theorem DiscreteStochasticSystem.trueState_zero {M N Q : Type*} {d dN K : ℕ}
    (sys : DiscreteStochasticSystem M N Q d dN K) :
    sys.trueState 0 = sys.p₀ := by
  rw [DiscreteStochasticSystem.trueState]
  simp

/-- Recursive step equation $p_{n+1} = \tilde{f}(p_n, q_n, w_n, n\Delta t)$ for `trueState`. -/
@[simp]
theorem DiscreteStochasticSystem.trueState_succ {M N Q : Type*} {d dN K : ℕ}
    (sys : DiscreteStochasticSystem M N Q d dN K) (n : Fin K) :
    sys.trueState n.succ =
      sys.fTilde (sys.trueState n.castSucc) (sys.controls n) (sys.procNoise n)
        ((n.val : ℝ) * sys.dt) := by
  simp [DiscreteStochasticSystem.trueState]

/-- Observation sequence $z_n = h(p_n, q_{n-1}, v_{n-1}, n\Delta t) \in \mathcal{N}$ for
$n \in \{1, \dots, K\}$ (indexed by `n : Fin K`, corresponding to step `n + 1`, line 240). -/
def DiscreteStochasticSystem.observation {M N Q : Type*} {d dN K : ℕ}
    (sys : DiscreteStochasticSystem M N Q d dN K) (n : Fin K) : N :=
  sys.hMeas (sys.trueState n.succ) (sys.controls n) (sys.obsNoise n)
    (((n.val + 1 : ℕ) : ℝ) * sys.dt)

/-- Definitional expansion of `DiscreteStochasticSystem.observation`. -/
theorem DiscreteStochasticSystem.observation_def {M N Q : Type*} {d dN K : ℕ}
    (sys : DiscreteStochasticSystem M N Q d dN K) (n : Fin K) :
    sys.observation n =
      sys.hMeas (sys.trueState n.succ) (sys.controls n) (sys.obsNoise n)
        (((n.val + 1 : ℕ) : ℝ) * sys.dt) := by
  rw [DiscreteStochasticSystem.observation]

end DynamicalSystems

section Witness

/-- Non-vacuity witness for `IsCovarianceMatrix`: uniform 2-point probability measure supported
on `(2, 1)` and `(0, 2)` around `0` in `ℝ^2`, yielding a non-diagonal positive definite
covariance matrix. -/
theorem witness_isCovarianceMatrix_2x2 :
    ∃ (μ : MeasureTheory.Measure (Fin 2 → ℝ)) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (Cov : Matrix (Fin 2) (Fin 2) ℝ),
      Cov 0 1 ≠ 0 ∧ Cov.PosDef ∧ IsCovarianceMatrix μ (fun p q ↦ q - p) id 0 Cov := by
  let x₀ : Fin 2 → ℝ := ![2, 1]
  let x₁ : Fin 2 → ℝ := ![0, 2]
  let μ : MeasureTheory.Measure (Fin 2 → ℝ) :=
    (2⁻¹ : ENNReal) • (MeasureTheory.Measure.dirac x₀ + MeasureTheory.Measure.dirac x₁)
  let Cov : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, (5 / 2 : ℝ)]
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    rw [MeasureTheory.isProbabilityMeasure_iff]
    simp only [μ, FunLike.coe_smul, FunLike.coe_add,
      Pi.smul_apply, Pi.add_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel two_ne_zero (by norm_num)]
  refine ⟨μ, hprob, Cov, by norm_num [Cov], ?_, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Cov]
    · have hquad : star v ⬝ᵥ (Cov *ᵥ v) =
          (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (3 / 2 : ℝ) * (v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Cov,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      rw [hquad]
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      fin_cases i
      · have hv0 : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · have hv1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  · intro i j
    have hint0 : MeasureTheory.Integrable (fun q : Fin 2 → ℝ ↦ (q - 0) i * (q - 0) j)
        (MeasureTheory.Measure.dirac x₀) :=
      MeasureTheory.integrable_dirac eNorm_lt_top
    have hint1 : MeasureTheory.Integrable (fun q : Fin 2 → ℝ ↦ (q - 0) i * (q - 0) j)
        (MeasureTheory.Measure.dirac x₁) :=
      MeasureTheory.integrable_dirac eNorm_lt_top
    simp only [id_eq, μ, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_add_measure hint0 hint1, MeasureTheory.integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [Cov, x₀, x₁]

/-- Non-vacuity witness for `DiscreteStochasticSystem` with a non-trivial state trajectory
`sys.trueState 1 ≠ sys.p₀`. -/
theorem witness_discreteStochasticSystem :
    ∃ sys : DiscreteStochasticSystem (Fin 2 → ℝ) (Fin 2 → ℝ) ℝ 2 2 2,
      sys.trueState 1 ≠ sys.p₀ := by
  let sys : DiscreteStochasticSystem (Fin 2 → ℝ) (Fin 2 → ℝ) ℝ 2 2 2 :=
    { p₀ := ![0, 0]
      dt := 1
      fTilde := fun p _ w _ ↦ p + w
      hMeas := fun p _ v _ ↦ p + v
      controls := fun _ ↦ 0
      procNoise := fun _ ↦ ![1, 0]
      procCov := fun _ ↦ 1
      obsNoise := fun _ ↦ 0
      obsCov := fun _ ↦ 1 }
  refine ⟨sys, ?_⟩
  have h1 : sys.trueState 1 = ![1, 0] := by
    change sys.trueState (0 : Fin 2).succ = ![1, 0]
    rw [DiscreteStochasticSystem.trueState_succ, Fin.castSucc_zero,
      DiscreteStochasticSystem.trueState_zero]
    ext i
    fin_cases i <;> norm_num [sys]
  rw [h1]
  intro heq
  have h0 := congrFun heq 0
  norm_num [sys] at h0

/-- Non-vacuity witness instantiating `ManifoldRetraction`, `ManifoldInverseRetraction`, and
`ManifoldVectorTransport` on `EuclideanSpace ℝ (Fin 2)` via `Optimization.Retraction.euclidean`,
`Optimization.InverseRetraction.euclidean`, and `Optimization.VectorTransport.euclidean`. -/
theorem witness_manifoldRetraction_euclidean :
    ∃ (R : ManifoldRetraction 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (Rinv : ManifoldInverseRetraction R)
      (T : ManifoldVectorTransport R),
      R = Optimization.Retraction.euclidean (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x y, Rinv x y =
        Optimization.InverseRetraction.euclidean (EuclideanSpace ℝ (Fin 2)) x y) ∧
      (∀ x v w, T x v w =
        Optimization.VectorTransport.euclidean (EuclideanSpace ℝ (Fin 2)) x v w) ∧
      (∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)),
        R 0 v ≠ 0) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let R : ManifoldRetraction 𝓘(ℝ, E) E := Optimization.Retraction.euclidean E
  let Rinv : ManifoldInverseRetraction R := Optimization.InverseRetraction.euclidean E
  let T : ManifoldVectorTransport R := Optimization.VectorTransport.euclidean E
  refine ⟨R, Rinv, T, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
  let x₁ : E := WithLp.toLp 2 ![1, 0]
  let v : TangentSpace 𝓘(ℝ, E) (0 : E) :=
    (NormedSpace.fromTangentSpace (0 : E)).symm x₁
  refine ⟨v, ?_⟩
  have hR : R 0 v = x₁ := by
    change Optimization.Retraction.euclidean E 0 v = x₁
    rw [Optimization.Retraction.euclidean_apply, zero_add]
    exact (NormedSpace.fromTangentSpace (0 : E)).apply_symm_apply x₁
  rw [hR]
  intro hzero
  have h0 := congrArg (fun u : E ↦ u 0) hzero
  simp [x₁] at h0

end Witness

end Papers.arxiv_2506_01086
