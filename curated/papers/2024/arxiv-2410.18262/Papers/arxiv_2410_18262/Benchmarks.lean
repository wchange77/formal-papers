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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2410_18262.Training
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic

/-!
# Benchmark Hamiltonian Systems: Harmonic Oscillator and Hénon–Heiles

Formalization of the mathematical benchmark systems from Section 3 and Appendix A (lines 236–290)
of Canizares, Murari, Schönlieb, Sherry, and Shumaylov, *Hamiltonian Matching for Symplectic
Neural Integrators* (`arXiv:2410.18262v1`), proved under standard Lean axioms.

## Mathematical overview

1. **Harmonic oscillator (Section 3, line 238; Appendix A.1, lines 263–282)**:
   - Hamiltonian $H(q, p) = (q^2 + p^2) / 2$ on $\mathbb{R} \times \mathbb{R}$
     (`harmonicOscillatorHamiltonian`), identified with `TauCeti.oscillatorHamiltonian 1 1`.
   - Exact symplectic flow `harmonicOscillatorFlowEquiv` via `TauCeti.oscillatorEvolution`,
     satisfying both `IsAutonomousHamiltonianFlow` and `IsExactHamiltonianFlow`, Liouville
     phase-space volume preservation (`measurePreserving_harmonicOscillator`), conservation of
     energy, compact forward-invariant sublevel sets $\Omega_E = \{x \mid H(x) \le E\}$, exact
     long-time extension recovery, and a non-vacuous self-composition witness via
     `isExactHamiltonianFlow_compFlow_of_contDiff2_ode`
     (`isExactHamiltonianFlow_compFlow_harmonicOscillator_self`).

2. **Hénon–Heiles system (Section 3, line 238; Appendix A.2, lines 284–290)**:
   - Separable Hamiltonian
     $$H(q_1, q_2, p_1, p_2) = \frac{p_1^2 + p_2^2}{2} + \frac{q_1^2 + q_2^2}{2} +
       q_1^2 q_2 - \frac{q_2^3}{3}$$
     on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` (`henonHeilesKinetic`,
     `henonHeilesPotential`, `henonHeilesHamiltonian`), $C^\infty$ smoothness, and explicit
     Hamiltonian vector field
     $\mathbf{J}\nabla H(q, p) = (p_1, p_2, -q_1 - 2 q_1 q_2, -q_2 - q_1^2 + q_2^2)$
     (`hamiltonianGradField_henonHeilesHamiltonian`).
   - Concrete $C^2$ SympFlow splitting layer `henonHeilesSplittingLayer` recovering $H$ at
     $t = 0$, together with a half-scaled second layer `henonHeilesHalfLayer` forming a
     non-degenerate $2$-layer Hénon–Heiles SympFlow network `henonHeilesTwoLayerNet` that
     generates an exact time-dependent symplectic Hamiltonian flow, preserves additive Haar
     phase-space volume (`measurePreserving_henonHeilesTwoLayer`), and remains symplectic and
     volume-preserving under long-time extension
     (`isSymplecticMap_longTimeExtension_henonHeilesTwoLayer`,
     `measurePreserving_longTimeExtension_henonHeilesTwoLayer`).

(Numerical training comparisons between SympFlow, an MLP, and SciPy `ODE45` appear in the
figures of Section 3 and Appendix A.)

## Main declarations

- `Papers.arxiv_2410_18262.harmonicOscillatorHamiltonian`,
  `Papers.arxiv_2410_18262.harmonicOscillatorFlowEquiv`,
  `Papers.arxiv_2410_18262.isAutonomousHamiltonianFlow_harmonicOscillator`,
  `Papers.arxiv_2410_18262.isExactHamiltonianFlow_harmonicOscillator`,
  `Papers.arxiv_2410_18262.measurePreserving_harmonicOscillator`,
  `Papers.arxiv_2410_18262.isCompact_harmonicOscillatorSublevel`,
  `Papers.arxiv_2410_18262.isForwardInvariant_harmonicOscillatorSublevel`,
  `Papers.arxiv_2410_18262.harmonicOscillatorSublevel_nontrivial`,
  `Papers.arxiv_2410_18262.isExactHamiltonianFlow_compFlow_harmonicOscillator_self`: harmonic
  oscillator benchmark system, Liouville volume preservation, and self-composition witness.
- `Papers.arxiv_2410_18262.henonHeilesKinetic`,
  `Papers.arxiv_2410_18262.henonHeilesPotential`,
  `Papers.arxiv_2410_18262.henonHeilesHamiltonian`,
  `Papers.arxiv_2410_18262.hamiltonianGradField_henonHeilesHamiltonian`,
  `Papers.arxiv_2410_18262.henonHeilesSplittingLayer`,
  `Papers.arxiv_2410_18262.henonHeilesHalfLayer`,
  `Papers.arxiv_2410_18262.henonHeilesTwoLayerNet`,
  `Papers.arxiv_2410_18262.isExactHamiltonianFlow_henonHeilesTwoLayer`,
  `Papers.arxiv_2410_18262.measurePreserving_henonHeilesTwoLayer`,
  `Papers.arxiv_2410_18262.isSymplecticMap_longTimeExtension_henonHeilesTwoLayer`:
  Hénon–Heiles benchmark system and concrete non-degenerate $2$-layer SympFlow network witness.

## Source correspondence

- Section 3 and Appendix A (`main.tex`, lines 236–290):
  - Harmonic oscillator $H(q, p) = (q^2 + p^2)/2$ (line 238, lines 263–282):
    `harmonicOscillatorHamiltonian`, `harmonicOscillatorFlowEquiv`,
    `isAutonomousHamiltonianFlow_harmonicOscillator`, `isExactHamiltonianFlow_harmonicOscillator`,
    `measurePreserving_harmonicOscillator`, `harmonicOscillator_energy_conserved`,
    `isCompact_harmonicOscillatorSublevel`, `isForwardInvariant_harmonicOscillatorSublevel`,
    `harmonicOscillatorSublevel_nontrivial`, `longTimeExtension_harmonicOscillator`,
    `isExactHamiltonianFlow_compFlow_harmonicOscillator_self`.
  - Hénon–Heiles system (line 238, lines 284–290): `henonHeilesKinetic`, `henonHeilesPotential`,
    `henonHeilesHamiltonian`, `contDiff_henonHeilesHamiltonian`,
    `hamiltonianGradField_henonHeilesHamiltonian`, `henonHeilesSplittingLayer`,
    `henonHeilesSplittingLayer_isC2`, `isExactHamiltonianFlow_henonHeilesSplittingLayer`,
    `layerHamiltonian_henonHeilesSplittingLayer_zero`, `henonHeilesHalfLayer`,
    `henonHeilesTwoLayerNet`, `henonHeilesTwoLayerNet_isC2`,
    `isExactHamiltonianFlow_henonHeilesTwoLayer`, `measurePreserving_henonHeilesTwoLayer`,
    `isSymplecticMap_longTimeExtension_henonHeilesTwoLayer`,
    `measurePreserving_longTimeExtension_henonHeilesTwoLayer`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_18262

open ContinuousLinearMap InnerProductSpace MeasureTheory PaperLib TauCeti
open scoped InnerProductSpace Gradient ContDiff

noncomputable section

/-! ### Harmonic oscillator (`Section 3` and `Appendix A.1`) -/

section HarmonicOscillator

/-- The harmonic oscillator Hamiltonian $H(q, p) = (q^2 + p^2) / 2$ on
$\mathbb{R} \times \mathbb{R}$ (Section 3, line 238, and Appendix A.1). -/
def harmonicOscillatorHamiltonian (x : ℝ × ℝ) : ℝ :=
  (x.1 ^ 2 + x.2 ^ 2) / 2

@[simp, grind =]
lemma harmonicOscillatorHamiltonian_apply (x : ℝ × ℝ) :
    harmonicOscillatorHamiltonian x = (x.1 ^ 2 + x.2 ^ 2) / 2 := by rfl

/-- The harmonic oscillator Hamiltonian is one half of the squared Euclidean phase-space norm
$\|(q, p)\|_2^2 = q^2 + p^2$. -/
lemma harmonicOscillatorHamiltonian_eq_half_phaseSqNorm (x : ℝ × ℝ) :
    harmonicOscillatorHamiltonian x = phaseSqNorm x / 2 := by
  simp [harmonicOscillatorHamiltonian, phaseSqNorm_def, Real.norm_eq_abs, sq_abs]

/-- The harmonic oscillator Hamiltonian equals `TauCeti.oscillatorHamiltonian 1 1`. -/
lemma harmonicOscillatorHamiltonian_eq_oscillatorHamiltonian (x : ℝ × ℝ) :
    harmonicOscillatorHamiltonian x = TauCeti.oscillatorHamiltonian 1 1 x := by
  simp [harmonicOscillatorHamiltonian, TauCeti.oscillatorHamiltonian_apply]
  ring

/-- The harmonic oscillator Hamiltonian is $C^\infty$. -/
theorem contDiff_harmonicOscillatorHamiltonian {n : WithTop ℕ∞} :
    ContDiff ℝ n harmonicOscillatorHamiltonian := by
  unfold harmonicOscillatorHamiltonian
  fun_prop

theorem differentiable_harmonicOscillatorHamiltonian :
    Differentiable ℝ harmonicOscillatorHamiltonian :=
  (contDiff_harmonicOscillatorHamiltonian (n := 1)).differentiable one_ne_zero

/-- The Hamiltonian vector field of the harmonic oscillator is
$\mathbf{J}\nabla H(q, p) = (p, -q)$. -/
@[simp]
theorem hamiltonianGradField_harmonicOscillatorHamiltonian (x : ℝ × ℝ) :
    hamiltonianGradField harmonicOscillatorHamiltonian x = (x.2, -x.1) := by
  rw [hamiltonianGradField_eq_hamiltonianVectorField]
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField_oscillator x

/-- The exact time-$t$ flow equivalence of the harmonic oscillator on
$\mathbb{R} \times \mathbb{R}$, given by rotation in phase space
(`TauCeti.oscillatorEvolution t`). -/
def harmonicOscillatorFlowEquiv (t : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := TauCeti.oscillatorEvolution t
  invFun := TauCeti.oscillatorEvolution (-t)
  left_inv x := TauCeti.oscillatorEvolution_neg_apply t x
  right_inv x := by
    have h := TauCeti.oscillatorEvolution_neg_apply (-t) x
    rwa [neg_neg] at h

@[simp, grind =]
lemma harmonicOscillatorFlowEquiv_apply (t : ℝ) (x : ℝ × ℝ) :
    harmonicOscillatorFlowEquiv t x = TauCeti.oscillatorEvolution t x := by rfl

@[simp, grind =]
lemma harmonicOscillatorFlowEquiv_symm_apply (t : ℝ) (x : ℝ × ℝ) :
    (harmonicOscillatorFlowEquiv t).symm x = TauCeti.oscillatorEvolution (-t) x := by rfl

/-- The harmonic oscillator flow is an exact autonomous Hamiltonian flow of
$H(q, p) = (q^2 + p^2) / 2$. -/
theorem isAutonomousHamiltonianFlow_harmonicOscillator :
    IsAutonomousHamiltonianFlow harmonicOscillatorHamiltonian
      (fun t x ↦ TauCeti.oscillatorEvolution t x) where
  hasDerivAt t x := by
    simp only [hamiltonianGradField_harmonicOscillatorHamiltonian]
    exact TauCeti.hasDerivAt_oscillatorEvolution t x
  apply_zero := TauCeti.oscillatorEvolution_zero

/-- The harmonic oscillator flow is an exact time-dependent Hamiltonian flow in the sense of
`IsExactHamiltonianFlow`. -/
theorem isExactHamiltonianFlow_harmonicOscillator :
    IsExactHamiltonianFlow (fun _ ↦ harmonicOscillatorHamiltonian)
      harmonicOscillatorFlowEquiv where
  apply_zero := TauCeti.oscillatorEvolution_zero
  hasDerivAt t x := by
    simp only [hamiltonianGradField_harmonicOscillatorHamiltonian,
      harmonicOscillatorFlowEquiv_apply]
    exact TauCeti.hasDerivAt_oscillatorEvolution t x
  differentiable_uncurry :=
    (TauCeti.contDiff_oscillatorEvolution (n := 1)).differentiable one_ne_zero
  differentiable_symm t := (TauCeti.oscillatorEvolution (-t)).differentiable
  isSymplectic t x := (Dynamics.Hamiltonian.isSymplecticLinearMap_iff _).mpr fun u w ↦ by
    have hcoe : (harmonicOscillatorFlowEquiv t : ℝ × ℝ → ℝ × ℝ) = TauCeti.oscillatorEvolution t :=
      funext (harmonicOscillatorFlowEquiv_apply t)
    rw [hcoe, (TauCeti.oscillatorEvolution t).fderiv]
    exact TauCeti.stdSymplecticForm_oscillatorEvolution t u w

/-- **Liouville phase-space volume preservation for the harmonic oscillator**: for every time
$t \in \mathbb{R}$, the harmonic oscillator flow $\phi_{H, t}$ preserves every additive Haar
measure $\mu$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurePreserving_harmonicOscillator
    {μ : Measure (ℝ × ℝ)} [μ.IsAddHaarMeasure] (t : ℝ) :
    MeasurePreserving (harmonicOscillatorFlowEquiv t) μ μ :=
  isExactHamiltonianFlow_harmonicOscillator.measurePreserving t

/-- Conservation of energy for the harmonic oscillator:
$H(\phi_{H, t}(x)) = H(x)$ for all $t \in \mathbb{R}$ and $x \in \mathbb{R} \times \mathbb{R}$. -/
theorem harmonicOscillator_energy_conserved (t : ℝ) (x : ℝ × ℝ) :
    harmonicOscillatorHamiltonian (TauCeti.oscillatorEvolution t x) =
      harmonicOscillatorHamiltonian x :=
  isAutonomousHamiltonianFlow_harmonicOscillator.energy_conserved
    differentiable_harmonicOscillatorHamiltonian t x

/-- Every energy sublevel set $\Omega_E = \{x \in \mathbb{R} \times \mathbb{R} \mid H(x) \le E\}$ of
the harmonic oscillator is compact, providing a concrete compact forward-invariant domain
$\Omega \subset \mathbb{R}^{2d}$ as assumed in Section 2.3 (line 219). -/
theorem isCompact_harmonicOscillatorSublevel (E : ℝ) :
    IsCompact {x : ℝ × ℝ | harmonicOscillatorHamiltonian x ≤ E} := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) (Real.sqrt (max 0 (2 * E)))).of_isClosed_subset
    (isClosed_le differentiable_harmonicOscillatorHamiltonian.continuous continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' : (x.1 ^ 2 + x.2 ^ 2) / 2 ≤ E := hx
  have hE : x.1 ^ 2 + x.2 ^ 2 ≤ max 0 (2 * E) := by
    refine le_trans ?_ (le_max_right 0 (2 * E))
    linarith [hx']
  have h1 : |x.1| ≤ Real.sqrt (max 0 (2 * E)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.2])
  have h2 : |x.2| ≤ Real.sqrt (max 0 (2 * E)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.1])
  exact max_le h1 h2

/-- Every energy sublevel set $\Omega_E = \{x \in \mathbb{R} \times \mathbb{R} \mid H(x) \le E\}$ of
the harmonic oscillator is forward invariant under the harmonic oscillator flow. -/
theorem isForwardInvariant_harmonicOscillatorSublevel (E : ℝ) :
    IsForwardInvariant (fun t x ↦ TauCeti.oscillatorEvolution t x)
      {x : ℝ × ℝ | harmonicOscillatorHamiltonian x ≤ E} :=
  isForwardInvariant_sublevel_of_autonomous isAutonomousHamiltonianFlow_harmonicOscillator
    differentiable_harmonicOscillatorHamiltonian E

/-- Non-vacuity witness: for any energy level $E \ge 1 / 2$, the harmonic oscillator sublevel
set $\Omega_E = \{x \in \mathbb{R} \times \mathbb{R} \mid H(x) \le E\}$ contains at least two
distinct points $(0, 0)$ and $(1, 0)$. -/
theorem harmonicOscillatorSublevel_nontrivial {E : ℝ} (hE : 1 / 2 ≤ E) :
    ((0 : ℝ), (0 : ℝ)) ∈ {x : ℝ × ℝ | harmonicOscillatorHamiltonian x ≤ E} ∧
      ((1 : ℝ), (0 : ℝ)) ∈ {x : ℝ × ℝ | harmonicOscillatorHamiltonian x ≤ E} ∧
      ((0 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), (0 : ℝ)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · change harmonicOscillatorHamiltonian (0, 0) ≤ E
    rw [harmonicOscillatorHamiltonian_apply]
    linarith
  · change harmonicOscillatorHamiltonian (1, 0) ≤ E
    rw [harmonicOscillatorHamiltonian_apply]
    linarith

/-- The long-time extension of the exact harmonic oscillator flow from any step size $\Delta t > 0$
recovers the exact harmonic oscillator flow for all $t \ge 0$. -/
theorem longTimeExtension_harmonicOscillator {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t)
    (x₀ : ℝ × ℝ) :
    longTimeExtension (fun s x ↦ TauCeti.oscillatorEvolution s x) Δt t x₀ =
      TauCeti.oscillatorEvolution t x₀ :=
  longTimeExtension_eq_of_semigroup hΔt TauCeti.oscillatorEvolution_zero
    (fun _ _ _ _ x ↦ TauCeti.oscillatorEvolution_add _ _ x) ht x₀

/-- Concrete non-vacuous witness of `isExactHamiltonianFlow_compFlow_of_contDiff2_ode`
(Proposition 1): composing `harmonicOscillatorFlowEquiv` with itself
directly from pure $C^2$ ODE data yields an exact Hamiltonian flow of `composedHamiltonian`. -/
theorem isExactHamiltonianFlow_compFlow_harmonicOscillator_self :
    IsExactHamiltonianFlow
      (composedHamiltonian (fun _ ↦ harmonicOscillatorHamiltonian)
        (fun _ ↦ harmonicOscillatorHamiltonian) harmonicOscillatorFlowEquiv)
      (compFlow harmonicOscillatorFlowEquiv harmonicOscillatorFlowEquiv) :=
  isExactHamiltonianFlow_compFlow_of_contDiff2_ode
    (fun _ ↦ contDiff_harmonicOscillatorHamiltonian)
    (fun _ ↦ contDiff_harmonicOscillatorHamiltonian)
    TauCeti.contDiff_oscillatorEvolution
    TauCeti.contDiff_oscillatorEvolution
    (fun t ↦ (TauCeti.oscillatorEvolution (-t)).differentiable)
    (fun t ↦ (TauCeti.oscillatorEvolution (-t)).differentiable)
    TauCeti.oscillatorEvolution_zero
    TauCeti.oscillatorEvolution_zero
    (fun t x ↦ by
      simp only [hamiltonianGradField_harmonicOscillatorHamiltonian,
        harmonicOscillatorFlowEquiv_apply]
      exact TauCeti.hasDerivAt_oscillatorEvolution t x)
    (fun t x ↦ by
      simp only [hamiltonianGradField_harmonicOscillatorHamiltonian,
        harmonicOscillatorFlowEquiv_apply]
      exact TauCeti.hasDerivAt_oscillatorEvolution t x)

/-- Composing the harmonic oscillator flow with itself doubles the rotation time parameter. -/
theorem compFlow_harmonicOscillator_self_apply (t : ℝ) (x : ℝ × ℝ) :
    compFlow harmonicOscillatorFlowEquiv harmonicOscillatorFlowEquiv t x =
      harmonicOscillatorFlowEquiv (2 * t) x := by
  rw [Dynamics.Hamiltonian.compFlow_apply, harmonicOscillatorFlowEquiv_apply,
    harmonicOscillatorFlowEquiv_apply, harmonicOscillatorFlowEquiv_apply,
    ← TauCeti.oscillatorEvolution_add, two_mul]

/-- By energy conservation along the harmonic oscillator flow, the composed Hamiltonian of
self-composition equals $2 H(x)$. -/
theorem composedHamiltonian_harmonicOscillator_self (t : ℝ) (x : ℝ × ℝ) :
    composedHamiltonian (fun _ ↦ harmonicOscillatorHamiltonian)
      (fun _ ↦ harmonicOscillatorHamiltonian) harmonicOscillatorFlowEquiv t x =
      2 * harmonicOscillatorHamiltonian x := by
  refine (Dynamics.Hamiltonian.composedHamiltonian_apply _ _ _ t x).trans ?_
  rw [harmonicOscillatorFlowEquiv_symm_apply, harmonicOscillator_energy_conserved (-t) x,
    two_mul]

end HarmonicOscillator

/-! ### Hénon–Heiles system (`Section 3` and `Appendix A.2`) -/

section HenonHeiles

/-- The kinetic energy $T(p_1, p_2) = (p_1^2 + p_2^2) / 2$ of the Hénon–Heiles system on
`EuclideanSpace ℝ (Fin 2)` (Section 3, line 238). -/
def henonHeilesKinetic (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2) / 2

@[simp, grind =]
lemma henonHeilesKinetic_apply (p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesKinetic p = (p 0 ^ 2 + p 1 ^ 2) / 2 := by rfl

/-- The potential energy $U(q_1, q_2) = (q_1^2 + q_2^2) / 2 + q_1^2 q_2 - q_2^3 / 3$ of the
Hénon–Heiles system on `EuclideanSpace ℝ (Fin 2)` (Section 3, line 238). -/
def henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 0 ^ 2 + q 1 ^ 2) / 2 + q 0 ^ 2 * q 1 - q 1 ^ 3 / 3

@[simp, grind =]
lemma henonHeilesPotential_apply (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPotential q = (q 0 ^ 2 + q 1 ^ 2) / 2 + q 0 ^ 2 * q 1 - q 1 ^ 3 / 3 := by rfl

/-- The Hénon–Heiles Hamiltonian on phase space
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` (Section 3, line 238, and Appendix A.2):
$$H(q_1, q_2, p_1, p_2) = \frac{p_1^2 + p_2^2}{2} + \frac{q_1^2 + q_2^2}{2} +
  q_1^2 q_2 - \frac{q_2^3}{3}.$$ -/
def henonHeilesHamiltonian (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.2 0 ^ 2 + x.2 1 ^ 2) / 2 + (x.1 0 ^ 2 + x.1 1 ^ 2) / 2 +
    x.1 0 ^ 2 * x.1 1 - x.1 1 ^ 3 / 3

@[simp, grind =]
lemma henonHeilesHamiltonian_apply (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian x =
      (x.2 0 ^ 2 + x.2 1 ^ 2) / 2 + (x.1 0 ^ 2 + x.1 1 ^ 2) / 2 +
        x.1 0 ^ 2 * x.1 1 - x.1 1 ^ 3 / 3 := by rfl

/-- The Hénon–Heiles Hamiltonian separates into kinetic energy $T(p_1, p_2)$ and potential energy
$U(q_1, q_2)$: $H(q, p) = T(p) + U(q)$. -/
lemma henonHeilesHamiltonian_eq_kinetic_add_potential
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian x = henonHeilesKinetic x.2 + henonHeilesPotential x.1 := by
  simp [henonHeilesHamiltonian, henonHeilesKinetic, henonHeilesPotential]
  ring

/-- The Hénon–Heiles kinetic energy is $C^\infty$. -/
theorem contDiff_henonHeilesKinetic {n : WithTop ℕ∞} :
    ContDiff ℝ n henonHeilesKinetic := by
  have h0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold henonHeilesKinetic
  fun_prop

/-- The Hénon–Heiles potential energy is $C^\infty$. -/
theorem contDiff_henonHeilesPotential {n : WithTop ℕ∞} :
    ContDiff ℝ n henonHeilesPotential := by
  have h0 : ContDiff ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ n (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  unfold henonHeilesPotential
  fun_prop

/-- The Hénon–Heiles Hamiltonian is $C^\infty$. -/
theorem contDiff_henonHeilesHamiltonian {n : WithTop ℕ∞} :
    ContDiff ℝ n henonHeilesHamiltonian := by
  have h : henonHeilesHamiltonian =
      fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        henonHeilesKinetic x.2 + henonHeilesPotential x.1 :=
    funext henonHeilesHamiltonian_eq_kinetic_add_potential
  rw [h]
  exact (contDiff_henonHeilesKinetic.comp contDiff_snd).add
    (contDiff_henonHeilesPotential.comp contDiff_fst)

theorem differentiable_henonHeilesHamiltonian :
    Differentiable ℝ henonHeilesHamiltonian :=
  (contDiff_henonHeilesHamiltonian (n := 1)).differentiable one_ne_zero

/-- The Fréchet derivative of the Hénon–Heiles potential $U(q_1, q_2)$ at $q = (q_1, q_2)$ is
given by the inner product with `!₂[q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2]`. -/
lemma hasFDerivAt_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesPotential
      (innerSL ℝ !₂[q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2]) q := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h := ((((h0.pow 2).add (h1.pow 2)).mul_const (2 : ℝ)⁻¹).add
    ((h0.pow 2).mul h1)).sub ((h1.pow 3).mul_const (3 : ℝ)⁻¹)
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [henonHeilesPotential, div_eq_mul_inv]
  · ext u
    simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring

/-- The gradient of the Hénon–Heiles potential $U(q_1, q_2)$ is
$\nabla U(q_1, q_2) = (q_1 + 2 q_1 q_2, \, q_2 + q_1^2 - q_2^2)$. -/
@[simp]
theorem gradient_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    ∇ henonHeilesPotential q = !₂[q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2] :=
  HasGradientAt.gradient (hasFDerivAt_henonHeilesPotential q)

/-- The Fréchet derivative of the Hénon–Heiles kinetic energy $T(p_1, p_2)$ at $p = (p_1, p_2)$ is
given by the inner product with $p$. -/
lemma hasFDerivAt_henonHeilesKinetic (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesKinetic (innerSL ℝ p) p := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h := ((h0.pow 2).add (h1.pow 2)).mul_const (2 : ℝ)⁻¹
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [henonHeilesKinetic, div_eq_mul_inv]
  · ext u
    simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    ring

/-- The gradient of the Hénon–Heiles kinetic energy $T(p_1, p_2)$ is $\nabla T(p) = p$. -/
@[simp]
theorem gradient_henonHeilesKinetic (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ henonHeilesKinetic p = p :=
  HasGradientAt.gradient (hasFDerivAt_henonHeilesKinetic p)

/-- **Hamilton's equations for the Hénon–Heiles system (Section 3, line 238).**
At any phase-space point $x = (q, p) \in \mathbb{R}^2 \times \mathbb{R}^2$, the Hamiltonian vector
field is
$$\mathbf{J}\nabla H(q, p) = \left(p, \,
  -\begin{pmatrix} q_1 + 2 q_1 q_2 \\ q_2 + q_1^2 - q_2^2 \end{pmatrix}\right).$$ -/
theorem hamiltonianGradField_henonHeilesHamiltonian
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    hamiltonianGradField henonHeilesHamiltonian x =
      (x.2, -!₂[x.1 0 + 2 * x.1 0 * x.1 1, x.1 1 + x.1 0 ^ 2 - x.1 1 ^ 2]) := by
  have hU : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ henonHeilesPotential y.1)
      ((innerSL ℝ !₂[x.1 0 + 2 * x.1 0 * x.1 1, x.1 1 + x.1 0 ^ 2 - x.1 1 ^ 2]).comp
        (fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x :=
    (hasFDerivAt_henonHeilesPotential x.1).comp x hasFDerivAt_fst
  have hT : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ henonHeilesKinetic y.2)
      ((innerSL ℝ x.2).comp
        (snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x :=
    (hasFDerivAt_henonHeilesKinetic x.2).comp x hasFDerivAt_snd
  have hH : HasFDerivAt henonHeilesHamiltonian
      ((innerSL ℝ !₂[x.1 0 + 2 * x.1 0 * x.1 1, x.1 1 + x.1 0 ^ 2 - x.1 1 ^ 2]).coprod
        (innerSL ℝ x.2)) x := by
    refine ((hT.add hU).congr_of_eventuallyEq
      (.of_forall fun y ↦ henonHeilesHamiltonian_eq_kinetic_add_potential y)).congr_fderiv ?_
    ext <;> simp [add_comm]
  exact hamiltonianGradField_of_hasFDerivAt hH

/-- Concrete $C^2$ SympFlow splitting layer pair for the separable Hénon–Heiles system
$H(q, p) = T(p) + U(q)$, defined by the linear-in-time potentials
$V_{\mathrm{p}}(t, q) = t \, U(q)$ and $V_{\mathrm{m}}(t, p) = t \, T(p)$
(Section 2.1, line 177, and Section 3, line 238). -/
def henonHeilesSplittingLayer : SympFlowLayer (EuclideanSpace ℝ (Fin 2)) where
  Vp t q := t * henonHeilesPotential q
  Vm t p := t * henonHeilesKinetic p

@[simp, grind =]
lemma henonHeilesSplittingLayer_Vp (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesSplittingLayer.Vp t q = t * henonHeilesPotential q := by rfl

@[simp, grind =]
lemma henonHeilesSplittingLayer_Vm (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesSplittingLayer.Vm t p = t * henonHeilesKinetic p := by rfl

/-- The Hénon–Heiles splitting layer pair has jointly $C^2$ position and momentum potentials. -/
theorem henonHeilesSplittingLayer_isC2 : henonHeilesSplittingLayer.IsC2 where
  contDiff_Vp := contDiff_fst.mul (contDiff_henonHeilesPotential.comp contDiff_snd)
  contDiff_Vm := contDiff_fst.mul (contDiff_henonHeilesKinetic.comp contDiff_snd)

/-- The Hénon–Heiles SympFlow splitting layer generates an exact time-dependent symplectic
Hamiltonian flow on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem isExactHamiltonianFlow_henonHeilesSplittingLayer :
    IsExactHamiltonianFlow (layerHamiltonian henonHeilesSplittingLayer)
      (layerFlow henonHeilesSplittingLayer) :=
  isExactHamiltonianFlow_layerFlow henonHeilesSplittingLayer_isC2

/-- At $t = 0$, the generating Hamiltonian of `henonHeilesSplittingLayer` coincides exactly with the
Hénon–Heiles Hamiltonian $H(q, p) = T(p) + U(q)$. -/
theorem layerHamiltonian_henonHeilesSplittingLayer_zero
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    layerHamiltonian henonHeilesSplittingLayer 0 x = henonHeilesHamiltonian x := by
  have hdT : _root_.deriv (fun s : ℝ ↦ s * henonHeilesKinetic x.2) 0 =
      henonHeilesKinetic x.2 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (henonHeilesKinetic x.2)).deriv
  have hdU : _root_.deriv (fun s : ℝ ↦ s * henonHeilesPotential x.1) 0 =
      henonHeilesPotential x.1 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (henonHeilesPotential x.1)).deriv
  simp only [layerHamiltonian_apply, henonHeilesSplittingLayer_Vm, henonHeilesSplittingLayer_Vp,
    sub_self, sub_zero, hdT, hdU, henonHeilesHamiltonian_eq_kinetic_add_potential]

/-- Second concrete Hénon–Heiles SympFlow layer pair with half-scaled time potentials
$V_{\mathrm{p}}(t, q) = \frac{t}{2} U(q)$ and $V_{\mathrm{m}}(t, p) = \frac{t}{2} T(p)$. -/
def henonHeilesHalfLayer : SympFlowLayer (EuclideanSpace ℝ (Fin 2)) where
  Vp t q := (t / 2) * henonHeilesPotential q
  Vm t p := (t / 2) * henonHeilesKinetic p

@[simp, grind =]
lemma henonHeilesHalfLayer_Vp (t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHalfLayer.Vp t q = (t / 2) * henonHeilesPotential q := by rfl

@[simp, grind =]
lemma henonHeilesHalfLayer_Vm (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHalfLayer.Vm t p = (t / 2) * henonHeilesKinetic p := by rfl

/-- The half-scaled Hénon–Heiles SympFlow layer pair has jointly $C^2$ potentials. -/
theorem henonHeilesHalfLayer_isC2 : henonHeilesHalfLayer.IsC2 where
  contDiff_Vp := (contDiff_fst.div_const 2).mul (contDiff_henonHeilesPotential.comp contDiff_snd)
  contDiff_Vm := (contDiff_fst.div_const 2).mul (contDiff_henonHeilesKinetic.comp contDiff_snd)

/-- Concrete non-degenerate $2$-layer Hénon–Heiles SympFlow network assigning
`henonHeilesSplittingLayer` to layer $1$ and `henonHeilesHalfLayer` to layer $2$. -/
def henonHeilesTwoLayerNet : ℕ → SympFlowLayer (EuclideanSpace ℝ (Fin 2))
  | 1 => henonHeilesSplittingLayer
  | _ => henonHeilesHalfLayer

@[simp]
lemma henonHeilesTwoLayerNet_one :
    henonHeilesTwoLayerNet 1 = henonHeilesSplittingLayer := by rfl

@[simp]
lemma henonHeilesTwoLayerNet_two :
    henonHeilesTwoLayerNet 2 = henonHeilesHalfLayer := by rfl

/-- Both active layers ($1 \le j \le 2$) of `henonHeilesTwoLayerNet` are jointly $C^2$. -/
theorem henonHeilesTwoLayerNet_isC2 :
    ∀ j, 1 ≤ j → j ≤ 2 → (henonHeilesTwoLayerNet j).IsC2 := by
  intro j hj1 hj2
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · exact henonHeilesSplittingLayer_isC2
  · exact henonHeilesHalfLayer_isC2

/-- Non-degeneracy witness: the two active layers of `henonHeilesTwoLayerNet` are distinct. -/
theorem henonHeilesTwoLayerNet_one_ne_two :
    henonHeilesTwoLayerNet 1 ≠ henonHeilesTwoLayerNet 2 := by
  intro h
  have hv := congrArg (fun L : SympFlowLayer (EuclideanSpace ℝ (Fin 2)) ↦
    L.Vp 1 !₂[1, 0]) h
  simp only [henonHeilesTwoLayerNet_one, henonHeilesTwoLayerNet_two,
    henonHeilesSplittingLayer_Vp, henonHeilesHalfLayer_Vp, henonHeilesPotential_apply] at hv
  norm_num at hv

/-- Concrete $2$-layer Hénon–Heiles SympFlow network backward-error theorem:
`henonHeilesTwoLayerNet` generates an exact time-dependent symplectic Hamiltonian flow of its
assembled network Hamiltonian `sympFlowNetworkHamiltonian henonHeilesTwoLayerNet 2`. -/
theorem isExactHamiltonianFlow_henonHeilesTwoLayer :
    IsExactHamiltonianFlow
      (sympFlowNetworkHamiltonian henonHeilesTwoLayerNet 2)
      (sympFlowNetworkFlow henonHeilesTwoLayerNet 2) :=
  isExactHamiltonianFlow_sympFlowNetwork (by decide : 1 ≤ 2) henonHeilesTwoLayerNet_isC2

/-- **Liouville phase-space volume preservation for the $2$-layer Hénon–Heiles SympFlow network**:
for every $t \in \mathbb{R}$, the network flow preserves every additive Haar measure $\mu$ on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_henonHeilesTwoLayer
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    [μ.IsAddHaarMeasure] (t : ℝ) :
    MeasurePreserving (sympFlowNetworkFlow henonHeilesTwoLayerNet 2 t) μ μ :=
  measurePreserving_sympFlowNetworkFlow (by decide : 1 ≤ 2) henonHeilesTwoLayerNet_isC2 t

/-- **Long-time symplecticity for the $2$-layer Hénon–Heiles SympFlow network**: for every
training horizon $\Delta t > 0$ and every $t \ge 0$, the long-time extension of
`henonHeilesTwoLayerNet` is a symplectic map. -/
theorem isSymplecticMap_longTimeExtension_henonHeilesTwoLayer
    {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t) :
    IsSymplecticMap
      (longTimeExtension
        (fun s x ↦ sympFlowNetworkFlow henonHeilesTwoLayerNet 2 s x) Δt t) :=
  isSymplecticMap_longTimeExtension_sympFlowNetwork (by decide : 1 ≤ 2)
    henonHeilesTwoLayerNet_isC2 hΔt ht

/-- **Long-time Liouville volume preservation for the $2$-layer Hénon–Heiles SympFlow network**:
for every training horizon $\Delta t > 0$ and every $t \ge 0$, `longTimeExtensionEquiv` preserves
every additive Haar measure $\mu$ on phase space. -/
theorem measurePreserving_longTimeExtension_henonHeilesTwoLayer
    {μ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    [μ.IsAddHaarMeasure] {Δt t : ℝ} (hΔt : 0 < Δt) (ht : 0 ≤ t) :
    MeasurePreserving
      (longTimeExtensionEquiv (sympFlowNetworkFlow henonHeilesTwoLayerNet 2) Δt t) μ μ :=
  measurePreserving_longTimeExtension_sympFlowNetwork (by decide : 1 ≤ 2)
    henonHeilesTwoLayerNet_isC2 hΔt ht

end HenonHeiles

end

end Papers.arxiv_2410_18262
