module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Li, "A new symmetric linearly implicit
   exponential integrator preserving polynomial invariants or Lyapunov functions for
   conservative or dissipative systems", arXiv:2104.12118v1, https://arxiv.org/abs/2104.12118v1,
   DOI: https://doi.org/10.1016/j.jcp.2021.110800. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12118.Conservation
public import Papers.arxiv_2104_12118.MonomialPolarizations
public import Papers.arxiv_2104_12118.Symmetry

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Models for Wind-Induced Oscillation and Polynomial Pendulum

Exact Hamiltonian and dissipative matrix structures, Fr\'echet gradient verifications, closed-form
matrix exponential formulas, permutation-free polarizations, symmetric polarized discrete gradients,
linearly implicit step reformulations, and LIEEP conservation, dissipation, and time-reversal laws
for Test problem one (averaged wind-induced oscillation) and Test problem three (polynomial pendulum
oscillator) in Section 3 of Lu Li (`arXiv:2104.12118v1`).

## Main declarations

- **Wind-induced oscillation (Test problem one)**:
  `Papers.arxiv_2104_12118.windOscillationJ`,
  `Papers.arxiv_2104_12118.windOscillationM`,
  `Papers.arxiv_2104_12118.windOscillationU`,
  `Papers.arxiv_2104_12118.windOscillationGradU`,
  `Papers.arxiv_2104_12118.hasFDerivAt_windOscillationU`,
  `Papers.arxiv_2104_12118.windOscillation_rhs_eq`,
  `Papers.arxiv_2104_12118.windOscillation_exp_eq`,
  `Papers.arxiv_2104_12118.windOscillationPolarization`,
  `Papers.arxiv_2104_12118.windOscillationPolarizedGrad`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_windOscillationPolarization`,
  `Papers.arxiv_2104_12118.isSymmetricPolarizedDiscreteGradient_windOscillationPolarizedGrad`,
  `Papers.arxiv_2104_12118.windOscillationLastStepMatrix`,
  `Papers.arxiv_2104_12118.windOscillationLastStepOffset`,
  `Papers.arxiv_2104_12118.isAffineInLastStep_windOscillationPolarizedGrad`,
  `Papers.arxiv_2104_12118.windOscillation_lieep_conservative_and_symmetric`,
  `Papers.arxiv_2104_12118.windOscillation_lieep_dissipative_and_symmetric`.
- **Polynomial pendulum oscillator (Test problem three)**:
  `Papers.arxiv_2104_12118.pendulumPolyU`,
  `Papers.arxiv_2104_12118.pendulumPolyGradU`,
  `Papers.arxiv_2104_12118.pendulum_totalEnergy_eq`,
  `Papers.arxiv_2104_12118.hasFDerivAt_pendulumPolyU`,
  `Papers.arxiv_2104_12118.pendulumPolarization`,
  `Papers.arxiv_2104_12118.pendulumPolarizedGrad`,
  `Papers.arxiv_2104_12118.pendulumPolarizedGrad_inl_eq`,
  `Papers.arxiv_2104_12118.isPermutationFreePolarization_pendulumPolarization`,
  `Papers.arxiv_2104_12118.isSymmetricPolarizedDiscreteGradient_pendulumPolarizedGrad`,
  `Papers.arxiv_2104_12118.pendulumLastStepMatrix`,
  `Papers.arxiv_2104_12118.pendulumLastStepOffset`,
  `Papers.arxiv_2104_12118.isAffineInLastStep_pendulumPolarizedGrad`,
  `Papers.arxiv_2104_12118.pendulum_higherLIEEP_energy_eq_and_symmetric`.

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 3, Test problem one, Eq. (18), unnumbered $\exp(V)$ formula, and Eq. (19):
    `windOscillationJ` through `windOscillation_lieep_dissipative_and_symmetric`.
  - Section 3, Test problem three, Eqs. (22)–(24): `pendulumPolyU` through
    `pendulum_higherLIEEP_energy_eq_and_symmetric`.
-/

public section

open NumericalAnalysis
open scoped BigOperators Matrix

namespace Papers.arxiv_2104_12118

/-! ### 1. Test Problem One: Averaged System in Wind-Induced Oscillation -/

section WindInducedOscillation

/-- Structure matrix $J(\theta) = \begin{bmatrix} -\cos\theta & -\sin\theta \\
\sin\theta & -\cos\theta \end{bmatrix}$ for the averaged wind-induced oscillation system. -/
noncomputable def windOscillationJ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -Real.cos θ else if i = 0 then -Real.sin θ else Real.sin θ

/-- Definitional formula for `windOscillationJ`. -/
theorem windOscillationJ_def (θ : ℝ) : windOscillationJ θ = Matrix.of fun i j ↦
    if i = j then -Real.cos θ else if i = 0 then -Real.sin θ else Real.sin θ := by rfl

/-- Linear stiffness matrix $M(r) = \begin{bmatrix} r & 0 \\ 0 & r \end{bmatrix}$ for the
averaged wind-induced oscillation system. -/
def windOscillationM (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  r • 1

/-- Definitional formula for `windOscillationM`. -/
theorem windOscillationM_def (r : ℝ) : windOscillationM r = r • 1 := by rfl

/-- Cubic potential $U_\theta(x) = -\frac{1}{2}\sin\theta\,(x_0 x_1^2 - \frac{1}{3} x_0^3) +
\frac{1}{2}\cos\theta\,(\frac{1}{3} x_1^3 - x_0^2 x_1)$. -/
noncomputable def windOscillationU (θ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.sin θ * (x 0 * (x 1) ^ 2 - (1 / 3 : ℝ) * (x 0) ^ 3) +
    (1 / 2 : ℝ) * Real.cos θ * ((1 / 3 : ℝ) * (x 1) ^ 3 - (x 0) ^ 2 * x 1)

/-- Definitional formula for `windOscillationU`. -/
theorem windOscillationU_def (θ : ℝ) (x : Fin 2 → ℝ) : windOscillationU θ x =
    -(1 / 2 : ℝ) * Real.sin θ * (x 0 * (x 1) ^ 2 - (1 / 3 : ℝ) * (x 0) ^ 3) +
      (1 / 2 : ℝ) * Real.cos θ * ((1 / 3 : ℝ) * (x 1) ^ 3 - (x 0) ^ 2 * x 1) := by rfl

/-- Exact Euclidean gradient $\nabla U_\theta(x)$ of `windOscillationU θ`. -/
noncomputable def windOscillationGradU (θ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(1 / 2 : ℝ) * Real.sin θ * ((x 1) ^ 2 - (x 0) ^ 2) - Real.cos θ * (x 0 * x 1),
    -Real.sin θ * (x 0 * x 1) + (1 / 2 : ℝ) * Real.cos θ * ((x 1) ^ 2 - (x 0) ^ 2)]

/-- Definitional formula for `windOscillationGradU`. -/
theorem windOscillationGradU_def (θ : ℝ) (x : Fin 2 → ℝ) : windOscillationGradU θ x =
    ![-(1 / 2 : ℝ) * Real.sin θ * ((x 1) ^ 2 - (x 0) ^ 2) - Real.cos θ * (x 0 * x 1),
      -Real.sin θ * (x 0 * x 1) + (1 / 2 : ℝ) * Real.cos θ * ((x 1) ^ 2 - (x 0) ^ 2)] := by rfl

/-- `windOscillationM r` is symmetric for every $r \in \mathbb{R}$. -/
theorem windOscillationM_isSymm (r : ℝ) : (windOscillationM r).IsSymm := by
  simp [windOscillationM_def, Matrix.IsSymm]

/-- At $\theta = \pi / 2$, `windOscillationJ (π / 2)` is skew-symmetric. -/
theorem windOscillationJ_pi_div_two_skew :
    (windOscillationJ (Real.pi / 2))ᵀ = -windOscillationJ (Real.pi / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [windOscillationJ_def, Real.cos_pi_div_two]

/-- For every $\theta$ with $\cos \theta \ge 0$ (in particular $0 \le \theta \le \pi / 2$),
`windOscillationJ θ` is quadratically nonpositive:
$x^{\mathsf{T}} J(\theta) x = -\cos\theta (x_0^2 + x_1^2) \le 0$. -/
theorem windOscillationJ_isQuadNonpos {θ : ℝ} (hcos : 0 ≤ Real.cos θ) :
    (windOscillationJ θ).IsQuadNonpos := by
  rw [Matrix.isQuadNonpos_iff]
  intro x
  have hq : dotProduct x (windOscillationJ θ *ᵥ x) =
      -(Real.cos θ * ((x 0) ^ 2 + (x 1) ^ 2)) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, windOscillationJ_def]; ring
  rw [hq, neg_nonpos]
  exact mul_nonneg hcos (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Fr\'echet differentiability of `windOscillationU θ` with exact gradient
`windOscillationGradU θ`. -/
theorem hasFDerivAt_windOscillationU (θ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (windOscillationU θ) (Dynamics.dotProductCLM (windOscillationGradU θ x)) x := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1) p1 x := p1.hasFDerivAt
  have hp1_2 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 1) ^ 2) ((2 * x 1) • p1) x := by
    simpa [nsmul_eq_mul] using hp1.pow 2
  have hp0_3 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 3) ((3 * (x 0) ^ 2) • p0) x := by
    simpa [nsmul_eq_mul] using hp0.pow 3
  have hp1_3 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 1) ^ 3) ((3 * (x 1) ^ 2) • p1) x := by
    simpa [nsmul_eq_mul] using hp1.pow 3
  have hp0_2 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2) ((2 * x 0) • p0) x := by
    simpa [nsmul_eq_mul] using hp0.pow 2
  have h1 := (hp0.fun_mul hp1_2).fun_sub (hp0_3.const_mul (1 / 3 : ℝ))
  have h2 := (hp1_3.const_mul (1 / 3 : ℝ)).fun_sub (hp0_2.fun_mul hp1)
  have hU :=
    (h1.const_mul (-(1 / 2 : ℝ) * Real.sin θ)).fun_add (h2.const_mul ((1 / 2 : ℝ) * Real.cos θ))
  rw [show (fun x ↦ -(1 / 2 : ℝ) * Real.sin θ * (x 0 * (x 1) ^ 2 - (1 / 3 : ℝ) * (x 0) ^ 3) +
      (1 / 2 : ℝ) * Real.cos θ * ((1 / 3 : ℝ) * (x 1) ^ 3 - (x 0) ^ 2 * x 1)) =
      windOscillationU θ from (funext (windOscillationU_def θ)).symm] at hU
  refine hU.congr_fderiv ?_
  ext v
  simp only [Dynamics.dotProductCLM_apply, windOscillationGradU_def, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, p0, p1, smul_eq_mul]
  ring

/-- Exact vector-field identity: $J(\theta)(M(r) x + \nabla U_\theta(x))$ equals the averaged
wind-induced oscillation ODE right-hand side with $\zeta = r\cos\theta$ and
$\lambda = r\sin\theta$. -/
theorem windOscillation_rhs_eq (θ r : ℝ) (x : Fin 2 → ℝ) :
    windOscillationJ θ *ᵥ (windOscillationM r *ᵥ x + windOscillationGradU θ x) =
      ![-(r * Real.cos θ) * x 0 - (r * Real.sin θ) * x 1 + x 0 * x 1,
        (r * Real.sin θ) * x 0 - (r * Real.cos θ) * x 1 +
          (1 / 2 : ℝ) * ((x 0) ^ 2 - (x 1) ^ 2)] := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, windOscillationJ_def,
      windOscillationM_def, windOscillationGradU_def, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one,
      mul_zero]
  · calc _ = -(r * Real.cos θ) * x 0 - r * Real.sin θ * x 1 +
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 * x 1) := by ring
      _ = -(r * Real.cos θ) * x 0 - r * Real.sin θ * x 1 + x 0 * x 1 := by
          rw [Real.cos_sq_add_sin_sq, one_mul]
  · calc _ = r * Real.sin θ * x 0 - r * Real.cos θ * x 1 +
            1 / 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x 0 ^ 2 - x 1 ^ 2) := by ring
      _ = r * Real.sin θ * x 0 - r * Real.cos θ * x 1 + 1 / 2 * (x 0 ^ 2 - x 1 ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Exact closed-form matrix exponential $\exp(2 h J(\theta) M(r))$ for the wind-induced
oscillation system. -/
theorem windOscillation_exp_eq (θ r h : ℝ) :
    NormedSpace.exp ((2 * h) • (windOscillationJ θ * windOscillationM r)) =
      Real.exp (-2 * h * Real.cos θ * r) •
        Matrix.of fun i j : Fin 2 ↦
          if i = j then Real.cos (2 * h * Real.sin θ * r)
          else if i = 0 then -Real.sin (2 * h * Real.sin θ * r)
          else Real.sin (2 * h * Real.sin θ * r) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := windOscillationJ θ * windOscillationM r
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Real.exp (-t * Real.cos θ * r) •
      Matrix.of fun i j : Fin 2 ↦
        if i = j then Real.cos (t * Real.sin θ * r)
        else if i = 0 then -Real.sin (t * Real.sin θ * r)
        else Real.sin (t * Real.sin θ * r)
  have hmulVec : ∀ e : Fin 2 → ℝ, NormedSpace.exp ((2 * h) • L) *ᵥ e = E (2 * h) *ᵥ e := fun e ↦ by
    let u : ℝ → Fin 2 → ℝ := fun t ↦ E t *ᵥ e
    have hu_sol : IsSemilinearMatrixODESolution L (fun _ _ ↦ 0) u := by
      intro t
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have hu0 : (fun s ↦ u s ⟨0, by decide⟩) = fun s ↦
            Real.exp (-s * Real.cos θ * r) *
              (Real.cos (s * Real.sin θ * r) * e 0 - Real.sin (s * Real.sin θ * r) * e 1) := by
          ext s; simp [u, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [hu0]
        have hd1 : HasDerivAt (fun s ↦ Real.exp (-s * Real.cos θ * r))
            (Real.exp (-t * Real.cos θ * r) * (-Real.cos θ * r)) t := by
          simpa [Function.comp_def, mul_assoc] using
            (Real.hasDerivAt_exp (-t * Real.cos θ * r)).comp t
              (((hasDerivAt_id t).neg.mul_const (Real.cos θ)).mul_const r)
        have hd2 : HasDerivAt
            (fun s ↦ Real.cos (s * Real.sin θ * r) * e 0 - Real.sin (s * Real.sin θ * r) * e 1)
            ((-Real.sin (t * Real.sin θ * r) * (Real.sin θ * r)) * e 0 -
              (Real.cos (t * Real.sin θ * r) * (Real.sin θ * r)) * e 1) t := by
          have harg : HasDerivAt (fun s ↦ s * Real.sin θ * r) (Real.sin θ * r) t := by
            simpa [mul_assoc] using ((hasDerivAt_id t).mul_const (Real.sin θ)).mul_const r
          exact (((Real.hasDerivAt_cos (t * Real.sin θ * r)).comp t harg).mul_const (e 0)).sub
            (((Real.hasDerivAt_sin (t * Real.sin θ * r)).comp t harg).mul_const (e 1))
        refine (hd1.mul hd2).congr_deriv ?_
        simp [u, E, L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, windOscillationJ_def,
          windOscillationM_def, Matrix.mul_apply]
        ring
      · have hu1 : (fun s ↦ u s ⟨1, by decide⟩) = fun s ↦
            Real.exp (-s * Real.cos θ * r) *
              (Real.sin (s * Real.sin θ * r) * e 0 + Real.cos (s * Real.sin θ * r) * e 1) := by
          ext s; simp [u, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        rw [hu1]
        have hd1 : HasDerivAt (fun s ↦ Real.exp (-s * Real.cos θ * r))
            (Real.exp (-t * Real.cos θ * r) * (-Real.cos θ * r)) t := by
          simpa [Function.comp_def, mul_assoc] using
            (Real.hasDerivAt_exp (-t * Real.cos θ * r)).comp t
              (((hasDerivAt_id t).neg.mul_const (Real.cos θ)).mul_const r)
        have hd2 : HasDerivAt
            (fun s ↦ Real.sin (s * Real.sin θ * r) * e 0 + Real.cos (s * Real.sin θ * r) * e 1)
            ((Real.cos (t * Real.sin θ * r) * (Real.sin θ * r)) * e 0 +
              (-Real.sin (t * Real.sin θ * r) * (Real.sin θ * r)) * e 1) t := by
          have harg : HasDerivAt (fun s ↦ s * Real.sin θ * r) (Real.sin θ * r) t := by
            simpa [mul_assoc] using ((hasDerivAt_id t).mul_const (Real.sin θ)).mul_const r
          exact (((Real.hasDerivAt_sin (t * Real.sin θ * r)).comp t harg).mul_const (e 0)).add
            (((Real.hasDerivAt_cos (t * Real.sin θ * r)).comp t harg).mul_const (e 1))
        refine (hd1.mul hd2).congr_deriv ?_
        simp [u, E, L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, windOscillationJ_def,
          windOscillationM_def, Matrix.mul_apply]
        ring
    have hduh :=
      ((isSemilinearMatrixODESolution_iff_duhamel (L := L) (N := fun _ _ ↦ 0)
        continuous_const).mp hu_sol).2 0 (2 * h)
    have hu0 : u 0 = e := by
      ext i; fin_cases i <;> simp [u, E, Matrix.mulVec, dotProduct]
    simp only [zero_add, hu0, Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] at hduh
    exact hduh.symm
  ext i j
  have hj := congrFun (hmulVec (Pi.single j 1)) i
  dsimp only [L, E] at hj
  simpa [Matrix.mulVec_single, Function.swap] using hj

/-- Family of two-argument quadratic polarizations $\overline{U}_{\theta, a}(x, y)$ of
`windOscillationU θ` parametrized by $a \in \mathbb{R}$. -/
noncomputable def windOscillationPolarization (θ a : ℝ) (us : Fin 2 → Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.sin θ *
      (a * ((us 0 0 + us 1 0) / 2) * us 0 1 * us 1 1 +
        (1 - a) * ((us 0 0 * (us 1 1) ^ 2 + us 1 0 * (us 0 1) ^ 2) / 2) -
        (1 / 3 : ℝ) * cubicPolarization (us 0 0) (us 1 0)) +
    (1 / 2 : ℝ) * Real.cos θ *
      ((1 / 3 : ℝ) * cubicPolarization (us 0 1) (us 1 1) -
        a * us 0 0 * us 1 0 * ((us 0 1 + us 1 1) / 2) -
        (1 - a) * ((us 0 1 * (us 1 0) ^ 2 + us 1 1 * (us 0 0) ^ 2) / 2))

/-- Definitional formula for `windOscillationPolarization`. -/
theorem windOscillationPolarization_def (θ a : ℝ) (us : Fin 2 → Fin 2 → ℝ) :
    windOscillationPolarization θ a us =
      -(1 / 2 : ℝ) * Real.sin θ *
          (a * ((us 0 0 + us 1 0) / 2) * us 0 1 * us 1 1 +
            (1 - a) * ((us 0 0 * (us 1 1) ^ 2 + us 1 0 * (us 0 1) ^ 2) / 2) -
            (1 / 3 : ℝ) * cubicPolarization (us 0 0) (us 1 0)) +
        (1 / 2 : ℝ) * Real.cos θ *
          ((1 / 3 : ℝ) * cubicPolarization (us 0 1) (us 1 1) -
            a * us 0 0 * us 1 0 * ((us 0 1 + us 1 1) / 2) -
            (1 - a) * ((us 0 1 * (us 1 0) ^ 2 + us 1 1 * (us 0 0) ^ 2) / 2)) := by rfl

/-- Explicit reversal-symmetric 3-point polarized discrete gradient
$\overline{\nabla}\overline{U}_{\theta, a}(x, y, z)$ for `windOscillationPolarization θ a`. -/
noncomputable def windOscillationPolarizedGrad (θ a : ℝ) (ys : Fin 3 → Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(1 / 2 : ℝ) * Real.sin θ *
      (a * ys 1 1 * (ys 0 1 + ys 2 1) / 2 + (1 - a) * (ys 1 1) ^ 2 -
        (1 / 3 : ℝ) * cubicPolarizedGrad (fun k ↦ ys k 0)) +
      (1 / 2 : ℝ) * Real.cos θ *
        (-a * ys 1 0 * (ys 0 1 + 2 * ys 1 1 + ys 2 1) / 2 -
          (1 - a) * ys 1 1 * (ys 0 0 + ys 2 0)),
    -(1 / 2 : ℝ) * Real.sin θ *
      (a * ys 1 1 * (ys 0 0 + 2 * ys 1 0 + ys 2 0) / 2 +
        (1 - a) * ys 1 0 * (ys 0 1 + ys 2 1)) +
      (1 / 2 : ℝ) * Real.cos θ *
        ((1 / 3 : ℝ) * cubicPolarizedGrad (fun k ↦ ys k 1) -
          a * ys 1 0 * (ys 0 0 + ys 2 0) / 2 - (1 - a) * (ys 1 0) ^ 2)]

/-- Definitional formula for `windOscillationPolarizedGrad`. -/
theorem windOscillationPolarizedGrad_def (θ a : ℝ) (ys : Fin 3 → Fin 2 → ℝ) :
    windOscillationPolarizedGrad θ a ys =
      ![-(1 / 2 : ℝ) * Real.sin θ *
          (a * ys 1 1 * (ys 0 1 + ys 2 1) / 2 + (1 - a) * (ys 1 1) ^ 2 -
            (1 / 3 : ℝ) * cubicPolarizedGrad (fun k ↦ ys k 0)) +
          (1 / 2 : ℝ) * Real.cos θ *
            (-a * ys 1 0 * (ys 0 1 + 2 * ys 1 1 + ys 2 1) / 2 -
              (1 - a) * ys 1 1 * (ys 0 0 + ys 2 0)),
        -(1 / 2 : ℝ) * Real.sin θ *
          (a * ys 1 1 * (ys 0 0 + 2 * ys 1 0 + ys 2 0) / 2 +
            (1 - a) * ys 1 0 * (ys 0 1 + ys 2 1)) +
          (1 / 2 : ℝ) * Real.cos θ *
            ((1 / 3 : ℝ) * cubicPolarizedGrad (fun k ↦ ys k 1) -
              a * ys 1 0 * (ys 0 0 + ys 2 0) / 2 - (1 - a) * (ys 1 0) ^ 2)] := by rfl

/-- For every $a \in \mathbb{R}$, `windOscillationPolarization θ a` is a permutation-free 2-step
polarization of `windOscillationU θ`. -/
theorem isPermutationFreePolarization_windOscillationPolarization (θ a : ℝ) :
    IsPermutationFreePolarization 2 (windOscillationU θ) (windOscillationPolarization θ a) := by
  rw [← isMultiStepPolarization_two_iff_isPermutationFreePolarization, isMultiStepPolarization_iff]
  refine ⟨fun x ↦ ?_, fun us ↦ ?_⟩
  · simp only [windOscillationPolarization_def, windOscillationU_def, cubicPolarization_def]
    ring
  · simp only [windOscillationPolarization_def, cubicPolarization_def, cyclicShiftTuple_apply,
      OfNat.ofNat_ne_zero, ↓reduceDIte, Fin.isValue, Fin.val_zero, zero_add, Nat.one_mod,
      Fin.mk_one, Fin.val_one, Nat.mod_self, Fin.zero_eta]
    ring

/-- For every $a \in \mathbb{R}$, `windOscillationPolarizedGrad θ a` is a symmetric 2-step
polarized discrete gradient for `(windOscillationGradU θ, windOscillationPolarization θ a)`. -/
theorem isSymmetricPolarizedDiscreteGradient_windOscillationPolarizedGrad (θ a : ℝ) :
    IsSymmetricPolarizedDiscreteGradient 2 (windOscillationGradU θ)
      (windOscillationPolarization θ a) (windOscillationPolarizedGrad θ a) := by
  rw [isSymmetricPolarizedDiscreteGradient_iff, isPolarizedDiscreteGradient_iff]
  refine ⟨⟨fun ys ↦ ?_, fun x ↦ ?_⟩, fun ys ↦ ?_⟩
  · have hlast : ys (Fin.last 2) = ys 2 := rfl
    rw [hlast]
    simp only [windOscillationPolarization_def, windOscillationPolarizedGrad_def,
      cubicPolarization_def, cubicPolarizedGrad_def, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one, Nat.cast_ofNat, dotProduct,
      Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  · ext i
    fin_cases i <;>
      simp [windOscillationPolarizedGrad_def, windOscillationGradU_def, cubicPolarizedGrad_def] <;>
      ring
  · ext i
    fin_cases i <;>
      simp [windOscillationPolarizedGrad_def, cubicPolarizedGrad_def] <;> ring

/-- Last-argument Jacobian matrix for `windOscillationPolarizedGrad θ a`. -/
noncomputable def windOscillationLastStepMatrix (θ a : ℝ) (init : Fin 2 → Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let s := Real.sin θ
  let c := Real.cos θ
  let y10 := init 1 0
  let y11 := init 1 1
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then (1 / 6 : ℝ) * s * y10 - (1 / 2 : ℝ) * (1 - a) * c * y11
      else -(1 / 4 : ℝ) * a * s * y11 - (1 / 4 : ℝ) * a * c * y10
    else
      if j = 0 then -(1 / 4 : ℝ) * a * s * y11 - (1 / 4 : ℝ) * a * c * y10
      else -(1 / 2 : ℝ) * (1 - a) * s * y10 + (1 / 6 : ℝ) * c * y11

/-- History-dependent offset vector for `windOscillationPolarizedGrad θ a`. -/
noncomputable def windOscillationLastStepOffset (θ a : ℝ) (init : Fin 2 → Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![-(1 / 2 : ℝ) * Real.sin θ *
      (a * init 1 1 * init 0 1 / 2 + (1 - a) * (init 1 1) ^ 2 -
        (1 / 3 : ℝ) * (init 1 0 * (init 0 0 + init 1 0))) +
      (1 / 2 : ℝ) * Real.cos θ *
        (-a * init 1 0 * (init 0 1 + 2 * init 1 1) / 2 - (1 - a) * init 1 1 * init 0 0),
    -(1 / 2 : ℝ) * Real.sin θ *
      (a * init 1 1 * (init 0 0 + 2 * init 1 0) / 2 + (1 - a) * init 1 0 * init 0 1) +
      (1 / 2 : ℝ) * Real.cos θ *
        ((1 / 3 : ℝ) * (init 1 1 * (init 0 1 + init 1 1)) -
          a * init 1 0 * init 0 0 / 2 - (1 - a) * (init 1 0) ^ 2)]

/-- `windOscillationPolarizedGrad θ a` is affine in its last argument, confirming linear
implicitness of the two-step LIEEP scheme on Test problem one. -/
theorem isAffineInLastStep_windOscillationPolarizedGrad (θ a : ℝ) :
    IsAffineInLastStep 2 (windOscillationPolarizedGrad θ a)
      (windOscillationLastStepMatrix θ a) (windOscillationLastStepOffset θ a) := by
  rw [isAffineInLastStep_iff]
  intro init z
  have h0 : Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) init z 0 = init 0 := by
    change Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) init z (Fin.castSucc 0) = init 0
    rw [Fin.snoc_castSucc]
  have h1 : Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) init z 1 = init 1 := by
    change Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) init z (Fin.castSucc 1) = init 1
    rw [Fin.snoc_castSucc]
  have h2 : Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) init z 2 = z := by
    change Fin.snoc (α := fun _ ↦ Fin 2 → ℝ) init z (Fin.last 2) = z
    rw [Fin.snoc_last]
  ext i
  fin_cases i <;>
    simp only [windOscillationPolarizedGrad_def, windOscillationLastStepMatrix,
      windOscillationLastStepOffset, cubicPolarizedGrad_def, h0, h1, h2, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      one_ne_zero] <;> ring

/-- Conservative and time-reversible LIEEP behavior on the wind-induced oscillation system at
$\theta = \pi / 2$ for every polarization parameter $a \in \mathbb{R}$. -/
theorem windOscillation_lieep_conservative_and_symmetric (r a h : ℝ) (y₀ y₁ y₂ : Fin 2 → ℝ)
    (hstep : IsLIEEPStep (windOscillationJ (Real.pi / 2)) (windOscillationM r)
      (windOscillationPolarizedGrad (Real.pi / 2) a) h y₀ y₁ y₂) :
    polarizedEnergyTwo (windOscillationM r) (windOscillationPolarization (Real.pi / 2) a) y₁ y₂ =
        polarizedEnergyTwo (windOscillationM r) (windOscillationPolarization (Real.pi / 2) a)
          y₀ y₁ ∧
      IsLIEEPStep (windOscillationJ (Real.pi / 2)) (windOscillationM r)
        (windOscillationPolarizedGrad (Real.pi / 2) a) (-h) y₂ y₁ y₀ :=
  ⟨hstep.polarizedEnergyTwo_eq_of_skew windOscillationJ_pi_div_two_skew (windOscillationM_isSymm r)
      (isSymmetricPolarizedDiscreteGradient_windOscillationPolarizedGrad
        (Real.pi / 2) a).toPolarized,
    (isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
      (isSymmetricPolarizedDiscreteGradient_windOscillationPolarizedGrad (Real.pi / 2) a)
      (windOscillationJ (Real.pi / 2)) (windOscillationM r) h y₀ y₁ y₂).mp hstep⟩

/-- Dissipative and time-reversible LIEEP behavior on the wind-induced oscillation system whenever
$\cos\theta \ge 0$ and $0 \le h$. -/
theorem windOscillation_lieep_dissipative_and_symmetric {θ : ℝ} (hcos : 0 ≤ Real.cos θ)
    (r a : ℝ) {h : ℝ} (hh : 0 ≤ h) (y₀ y₁ y₂ : Fin 2 → ℝ)
    (hstep : IsLIEEPStep (windOscillationJ θ) (windOscillationM r)
      (windOscillationPolarizedGrad θ a) h y₀ y₁ y₂) :
    polarizedEnergyTwo (windOscillationM r) (windOscillationPolarization θ a) y₁ y₂ ≤
        polarizedEnergyTwo (windOscillationM r) (windOscillationPolarization θ a) y₀ y₁ ∧
      IsLIEEPStep (windOscillationJ θ) (windOscillationM r)
        (windOscillationPolarizedGrad θ a) (-h) y₂ y₁ y₀ :=
  ⟨hstep.polarizedEnergyTwo_le_of_isQuadNonpos (windOscillationJ_isQuadNonpos hcos)
      (windOscillationM_isSymm r) hh
      (isSymmetricPolarizedDiscreteGradient_windOscillationPolarizedGrad θ a).toPolarized,
    (isLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
      (isSymmetricPolarizedDiscreteGradient_windOscillationPolarizedGrad θ a)
      (windOscillationJ θ) (windOscillationM r) h y₀ y₁ y₂).mp hstep⟩

end WindInducedOscillation

/-! ### 2. Test Problem Three: Polynomial Pendulum Oscillator -/

section PolynomialPendulum

/-- Quartic-sextic truncated cosine potential $U(q, p) = -\frac{1}{24} q^4 + \frac{1}{720} q^6$
of the polynomial pendulum oscillator on `Unit ⊕ Unit`. -/
noncomputable def pendulumPolyU (y : Unit ⊕ Unit → ℝ) : ℝ :=
  -(1 / 24 : ℝ) * (y (Sum.inl ())) ^ 4 + (1 / 720 : ℝ) * (y (Sum.inl ())) ^ 6

/-- Definitional formula for `pendulumPolyU`. -/
theorem pendulumPolyU_def (y : Unit ⊕ Unit → ℝ) :
    pendulumPolyU y = -(1 / 24 : ℝ) * (y (Sum.inl ())) ^ 4 + (1 / 720 : ℝ) * (y (Sum.inl ())) ^ 6 :=
  by rfl

/-- Exact gradient $\nabla U(q, p) = (-\frac{1}{6} q^3 + \frac{1}{120} q^5, 0)^{\mathsf{T}}$ of
`pendulumPolyU`. -/
noncomputable def pendulumPolyGradU (y : Unit ⊕ Unit → ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim
    (fun _ ↦ -(1 / 6 : ℝ) * (y (Sum.inl ())) ^ 3 + (1 / 120 : ℝ) * (y (Sum.inl ())) ^ 5)
    (fun _ ↦ 0)

/-- Definitional formula for `pendulumPolyGradU`. -/
theorem pendulumPolyGradU_def (y : Unit ⊕ Unit → ℝ) :
    pendulumPolyGradU y = Sum.elim
      (fun _ ↦ -(1 / 6 : ℝ) * (y (Sum.inl ())) ^ 3 + (1 / 120 : ℝ) * (y (Sum.inl ())) ^ 5)
      (fun _ ↦ 0) := by rfl

/-- Exact truncated Taylor energy identity on `Unit ⊕ Unit`:
$H(q, p) = \frac{1}{2} p^2 + \frac{1}{2} q^2 - \frac{1}{24} q^4 + \frac{1}{720} q^6$. -/
theorem pendulum_totalEnergy_eq (y : Unit ⊕ Unit → ℝ) :
    totalEnergy (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) pendulumPolyU y =
      (1 / 2 : ℝ) * (y (Sum.inr ())) ^ 2 + (1 / 2 : ℝ) * (y (Sum.inl ())) ^ 2 -
        (1 / 24 : ℝ) * (y (Sum.inl ())) ^ 4 + (1 / 720 : ℝ) * (y (Sum.inl ())) ^ 6 := by
  rw [totalEnergy_def, pendulumPolyU_def, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  ring

/-- Fr\'echet differentiability of `pendulumPolyU` with exact gradient `pendulumPolyGradU`. -/
theorem hasFDerivAt_pendulumPolyU (y : Unit ⊕ Unit → ℝ) :
    HasFDerivAt pendulumPolyU (Dynamics.dotProductCLM (pendulumPolyGradU y)) y := by
  let pq : (Unit ⊕ Unit → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ⊕ Unit ↦ ℝ) (Sum.inl ())
  have hpq : HasFDerivAt (fun z : Unit ⊕ Unit → ℝ ↦ z (Sum.inl ())) pq y := pq.hasFDerivAt
  have hpq4 : HasFDerivAt (fun z : Unit ⊕ Unit → ℝ ↦ (z (Sum.inl ())) ^ 4)
      ((4 * (y (Sum.inl ())) ^ 3) • pq) y := by
    simpa [nsmul_eq_mul] using hpq.pow 4
  have hpq6 : HasFDerivAt (fun z : Unit ⊕ Unit → ℝ ↦ (z (Sum.inl ())) ^ 6)
      ((6 * (y (Sum.inl ())) ^ 5) • pq) y := by
    simpa [nsmul_eq_mul] using hpq.pow 6
  have h4 := hpq4.const_mul (-(1 / 24 : ℝ))
  have h6 := hpq6.const_mul (1 / 720 : ℝ)
  have hU := h4.fun_add h6
  rw [show (fun y ↦ -(1 / 24 : ℝ) * (y (Sum.inl ())) ^ 4 +
      (1 / 720 : ℝ) * (y (Sum.inl ())) ^ 6) =
      pendulumPolyU from (funext pendulumPolyU_def).symm] at hU
  refine hU.congr_fderiv ?_
  ext v
  simp only [Dynamics.dotProductCLM_apply, pendulumPolyGradU_def, dotProduct, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, zero_mul, add_zero,
    add_apply, smul_apply, ContinuousLinearMap.proj_apply, pq, smul_eq_mul]
  ring

/-- Three-argument quadratic polarization
$\overline{U}(y_0, y_1, y_2) = -\frac{1}{24} q_0 q_1 q_2 \frac{q_0 + q_1 + q_2}{3} +
\frac{1}{720} q_0^2 q_1^2 q_2^2$ of `pendulumPolyU`. -/
noncomputable def pendulumPolarization (ys : Fin 3 → Unit ⊕ Unit → ℝ) : ℝ :=
  -(1 / 24 : ℝ) * quarticThreeStepPolarization (fun k ↦ ys k (Sum.inl ())) +
    (1 / 720 : ℝ) * sexticPolarization (fun k ↦ ys k (Sum.inl ()))

/-- Definitional formula for `pendulumPolarization`. -/
theorem pendulumPolarization_def (ys : Fin 3 → Unit ⊕ Unit → ℝ) :
    pendulumPolarization ys =
      -(1 / 24 : ℝ) * quarticThreeStepPolarization (fun k ↦ ys k (Sum.inl ())) +
        (1 / 720 : ℝ) * sexticPolarization (fun k ↦ ys k (Sum.inl ())) := by rfl

/-- Four-point symmetric polarized discrete gradient $\overline{\nabla}\overline{U}$ for
`pendulumPolarization`. -/
noncomputable def pendulumPolarizedGrad (ys : Fin 4 → Unit ⊕ Unit → ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim
    (fun _ ↦
      -(1 / 24 : ℝ) * quarticThreeStepPolarizedGrad (fun k ↦ ys k (Sum.inl ())) +
        (1 / 720 : ℝ) * sexticPolarizedGrad (fun k ↦ ys k (Sum.inl ())))
    (fun _ ↦ 0)

/-- Definitional formula for `pendulumPolarizedGrad`. -/
theorem pendulumPolarizedGrad_def (ys : Fin 4 → Unit ⊕ Unit → ℝ) :
    pendulumPolarizedGrad ys = Sum.elim
      (fun _ ↦
        -(1 / 24 : ℝ) * quarticThreeStepPolarizedGrad (fun k ↦ ys k (Sum.inl ())) +
          (1 / 720 : ℝ) * sexticPolarizedGrad (fun k ↦ ys k (Sum.inl ())))
      (fun _ ↦ 0) := by rfl

/-- Explicit expanded coordinate formula for the $q$-component of `pendulumPolarizedGrad`:
$\frac{1}{240} q_1^2 q_2^2 (q_0 + q_3) - \frac{1}{24} q_1 q_2 (q_0 + q_1 + q_2 + q_3)$. -/
theorem pendulumPolarizedGrad_inl_eq (ys : Fin 4 → Unit ⊕ Unit → ℝ) :
    pendulumPolarizedGrad ys (Sum.inl ()) =
      (1 / 240 : ℝ) * (ys 1 (Sum.inl ())) ^ 2 * (ys 2 (Sum.inl ())) ^ 2 *
          (ys 0 (Sum.inl ()) + ys 3 (Sum.inl ())) -
        (1 / 24 : ℝ) * ys 1 (Sum.inl ()) * ys 2 (Sum.inl ()) *
          (ys 0 (Sum.inl ()) + ys 1 (Sum.inl ()) + ys 2 (Sum.inl ()) + ys 3 (Sum.inl ())) := by
  simp only [pendulumPolarizedGrad_def, Sum.elim_inl, quarticThreeStepPolarizedGrad_def,
    sexticPolarizedGrad_def]
  ring

/-- `pendulumPolarization` is a 3-step permutation-free polarization of `pendulumPolyU`. -/
theorem isPermutationFreePolarization_pendulumPolarization :
    IsPermutationFreePolarization 3 pendulumPolyU pendulumPolarization := by
  rw [isPermutationFreePolarization_iff]
  refine ⟨fun x ↦ ?_, fun σ ys ↦ ?_⟩
  · simp only [pendulumPolarization_def, pendulumPolyU_def, quarticThreeStepPolarization_self,
      sexticPolarization_self]
  · change -(1 / 24 : ℝ) *
        quarticThreeStepPolarization ((fun k ↦ ys k (Sum.inl ())) ∘ σ) +
      (1 / 720 : ℝ) * sexticPolarization ((fun k ↦ ys k (Sum.inl ())) ∘ σ) =
    -(1 / 24 : ℝ) * quarticThreeStepPolarization (fun k ↦ ys k (Sum.inl ())) +
      (1 / 720 : ℝ) * sexticPolarization (fun k ↦ ys k (Sum.inl ()))
    rw [quarticThreeStepPolarization_perm, sexticPolarization_perm]

/-- `pendulumPolarizedGrad` is a symmetric 3-step polarized discrete gradient for
`(pendulumPolyGradU, pendulumPolarization)`. -/
theorem isSymmetricPolarizedDiscreteGradient_pendulumPolarizedGrad :
    IsSymmetricPolarizedDiscreteGradient 3 pendulumPolyGradU pendulumPolarization
      pendulumPolarizedGrad := by
  rw [isSymmetricPolarizedDiscreteGradient_iff, isPolarizedDiscreteGradient_iff]
  refine ⟨⟨fun ys ↦ ?_, fun x ↦ ?_⟩, fun ys ↦ ?_⟩
  · have hq4 := isScalarPolarizedDiscreteGradient_quarticThreeStepPolarizedGrad.secant
      (fun k ↦ ys k (Sum.inl ()))
    have hq6 := isScalarPolarizedDiscreteGradient_sexticPolarizedGrad.secant
      (fun k ↦ ys k (Sum.inl ()))
    change (-(1 / 24 : ℝ) *
          quarticThreeStepPolarization ((fun k ↦ ys k (Sum.inl ())) ∘ Fin.succ) +
        (1 / 720 : ℝ) * sexticPolarization ((fun k ↦ ys k (Sum.inl ())) ∘ Fin.succ)) -
      (-(1 / 24 : ℝ) *
          quarticThreeStepPolarization ((fun k ↦ ys k (Sum.inl ())) ∘ Fin.castSucc) +
        (1 / 720 : ℝ) * sexticPolarization ((fun k ↦ ys k (Sum.inl ())) ∘ Fin.castSucc)) =
      (1 / (3 : ℕ)) *
        dotProduct (ys (Fin.last 3) - ys 0) (pendulumPolarizedGrad ys)
    simp only [pendulumPolarizedGrad_def, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero]
    rw [Subsingleton.elim default (), sub_mul, add_sub_add_comm, ← mul_sub, ← mul_sub, hq4, hq6]
    ring
  · ext (u | u)
    · simp only [pendulumPolarizedGrad_def, pendulumPolyGradU_def, Sum.elim_inl,
        quarticThreeStepPolarizedGrad_self, sexticPolarizedGrad_self]
      ring
    · simp [pendulumPolarizedGrad_def, pendulumPolyGradU_def]
  · ext (u | u)
    · change -(1 / 24 : ℝ) *
          quarticThreeStepPolarizedGrad ((fun k ↦ ys k (Sum.inl ())) ∘ Fin.rev) +
        (1 / 720 : ℝ) * sexticPolarizedGrad ((fun k ↦ ys k (Sum.inl ())) ∘ Fin.rev) =
      -(1 / 24 : ℝ) * quarticThreeStepPolarizedGrad (fun k ↦ ys k (Sum.inl ())) +
        (1 / 720 : ℝ) * sexticPolarizedGrad (fun k ↦ ys k (Sum.inl ()))
      rw [quarticThreeStepPolarizedGrad_rev, sexticPolarizedGrad_rev]
    · simp [pendulumPolarizedGrad_def]

/-- Last-argument Jacobian matrix for `pendulumPolarizedGrad`. -/
noncomputable def pendulumLastStepMatrix (init : Fin 3 → Unit ⊕ Unit → ℝ) :
    Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (((1 / 240 : ℝ) * (init 1 (Sum.inl ())) ^ 2 * (init 2 (Sum.inl ())) ^ 2 -
      (1 / 24 : ℝ) * init 1 (Sum.inl ()) * init 2 (Sum.inl ())) • 1)
    0 0 0

/-- History-dependent offset vector for `pendulumPolarizedGrad`. -/
noncomputable def pendulumLastStepOffset (init : Fin 3 → Unit ⊕ Unit → ℝ) :
    Unit ⊕ Unit → ℝ :=
  Sum.elim
    (fun _ ↦
      (1 / 240 : ℝ) * (init 1 (Sum.inl ())) ^ 2 * (init 2 (Sum.inl ())) ^ 2 *
          init 0 (Sum.inl ()) -
        (1 / 24 : ℝ) * init 1 (Sum.inl ()) * init 2 (Sum.inl ()) *
          (init 0 (Sum.inl ()) + init 1 (Sum.inl ()) + init 2 (Sum.inl ())))
    (fun _ ↦ 0)

/-- `pendulumPolarizedGrad` is affine in its last argument, confirming linear implicitness of the
3-step LIEEP scheme on Test problem three. -/
theorem isAffineInLastStep_pendulumPolarizedGrad :
    IsAffineInLastStep 3 pendulumPolarizedGrad pendulumLastStepMatrix pendulumLastStepOffset := by
  rw [isAffineInLastStep_iff]
  intro init z
  have h0 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 0 = init 0 := by
    change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 0) = init 0
    rw [Fin.snoc_castSucc]
  have h1 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 1 = init 1 := by
    change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 1) = init 1
    rw [Fin.snoc_castSucc]
  have h2 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 2 = init 2 := by
    change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.castSucc 2) = init 2
    rw [Fin.snoc_castSucc]
  have h3 : Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z 3 = z := by
    change Fin.snoc (α := fun _ ↦ Unit ⊕ Unit → ℝ) init z (Fin.last 3) = z
    rw [Fin.snoc_last]
  ext (u | u)
  · rw [Subsingleton.elim u (), Pi.add_apply, pendulumPolarizedGrad_inl_eq, h0, h1, h2, h3,
      pendulumLastStepMatrix, pendulumLastStepOffset]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, zero_mul, add_zero,
      Sum.elim_inl]
    ring
  · simp [pendulumPolarizedGrad_def, pendulumLastStepMatrix, pendulumLastStepOffset, Matrix.mulVec,
      dotProduct]

/-- Exact 3-step polarized energy conservation and 3-step time-reversal symmetry of the LIEEP
scheme on the polynomial pendulum oscillator (`canonicalSkewMatrix Unit`, $M = I$, $p = 3$). -/
theorem pendulum_higherLIEEP_energy_eq_and_symmetric (h : ℝ)
    (ys : Fin 4 → Unit ⊕ Unit → ℝ)
    (hstep : IsHigherLIEEPStep 3 (canonicalSkewMatrix Unit) 1 pendulumPolarizedGrad h ys) :
    polarizedEnergy 3 1 pendulumPolarization (ys ∘ Fin.succ) =
        polarizedEnergy 3 1 pendulumPolarization (ys ∘ Fin.castSucc) ∧
      IsHigherLIEEPStep 3 (canonicalSkewMatrix Unit) 1 pendulumPolarizedGrad (-h)
        (ys ∘ Fin.rev) :=
  ⟨hstep.polarizedEnergy_eq_of_skew (canonicalSkewMatrix_transpose Unit) Matrix.isSymm_one
      isSymmetricPolarizedDiscreteGradient_pendulumPolarizedGrad.toPolarized,
    (isHigherLIEEPStep_neg_iff_of_isSymmetricPolarizedDiscreteGradient
      isSymmetricPolarizedDiscreteGradient_pendulumPolarizedGrad
      (canonicalSkewMatrix Unit) 1 h ys).mp hstep⟩

end PolynomialPendulum

end Papers.arxiv_2104_12118
