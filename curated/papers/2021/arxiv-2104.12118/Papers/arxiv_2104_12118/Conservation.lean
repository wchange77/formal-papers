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

public import Papers.arxiv_2104_12118.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.OscillatoryBlockExp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Variation of Constants, EAVF Bridge, and Discrete Polarized Energy-Dissipation Laws

Analytical conservation and Lyapunov-dissipation theory for Sections 1, 2, and 3 of Lu Li
(`arXiv:2104.12118v1`):

1. **Continuous-time variation of constants and structure laws**: unit-interval Duhamel formulas for
   autonomous stiff semilinear systems and two-step structured ODEs, together with exact energy
   conservation for skew-symmetric structure matrices $J^{\mathsf{T}} = -J$ and Lyapunov
   monotonicity for quadratically nonpositive (or negative semidefinite) structure matrices.
2. **EAVF energy balance and reversal bridge**: conservation, Lyapunov dissipation, and
   time-reversal symmetry of the fully implicit EAVF reference scheme with `totalEnergy`.
3. **Discrete LIEEP conservation and dissipation**: congruence matrix properties (Lemma 1),
   skew-symmetry of $\exp(V)^{\mathsf{T}} M - M \exp(V)$, argument-swap symmetry of the two-step
   polarized energy, exact polarized energy conservation for $p$-step and two-step LIEEP schemes
   (Corollary 1 and Theorem 1), and polarized Lyapunov dissipation for $p$-step and two-step LIEEP
   schemes (Corollary 2 and Theorem 2).

## Main declarations

- **Section 1 (Continuous-time structure)**:
  `Papers.arxiv_2104_12118.variation_of_constants_stiff`,
  `Papers.arxiv_2104_12118.variation_of_constants_structured_two_step`,
  `Papers.arxiv_2104_12118.hasDerivAt_totalEnergy_structuredODE`,
  `Papers.arxiv_2104_12118.totalEnergy_structuredODE_eq_of_skew`,
  `Papers.arxiv_2104_12118.totalEnergy_structuredODE_antitone_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.totalEnergy_structuredODE_antitone_of_posSemidef_neg`.
- **Section 2 (EAVF energy & symmetry bridge)**:
  `Papers.arxiv_2104_12118.eavf_totalEnergy_eq_of_skew`,
  `Papers.arxiv_2104_12118.eavf_totalEnergy_le_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.eavf_avf_conservation_and_symmetric`,
  `Papers.arxiv_2104_12118.eavf_avf_dissipation_and_symmetric`.
- **Section 3 (LIEEP congruence, conservation & dissipation)**:
  `Papers.arxiv_2104_12118.lieepCongruenceMatrix`,
  `Papers.arxiv_2104_12118.lieepCongruenceMatrix_def`,
  `Papers.arxiv_2104_12118.lieepCongruenceMatrix_eq_zero_of_skew`,
  `Papers.arxiv_2104_12118.posSemidef_neg_lieepCongruenceMatrix_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.posSemidef_neg_lieepCongruenceMatrix_of_posSemidef_neg`,
  `Papers.arxiv_2104_12118.transpose_exp_transpose_mul_sub_mul_exp`,
  `Papers.arxiv_2104_12118.polarizedEnergyTwo_swap_of_isPolarizedDiscreteGradient`,
  `Papers.arxiv_2104_12118.IsHigherLIEEPStep.polarizedEnergy_eq_of_skew`,
  `Papers.arxiv_2104_12118.polarizedEnergy_trajectory_eq_of_skew`,
  `Papers.arxiv_2104_12118.IsLIEEPStep.polarizedEnergyTwo_eq_of_skew`,
  `Papers.arxiv_2104_12118.polarizedEnergyTwo_trajectory_eq_of_skew`,
  `Papers.arxiv_2104_12118.IsHigherLIEEPStep.polarizedEnergy_le_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.IsHigherLIEEPStep.polarizedEnergy_le_of_posSemidef_neg`,
  `Papers.arxiv_2104_12118.polarizedEnergy_trajectory_antitone_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.IsLIEEPStep.polarizedEnergyTwo_le_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.IsLIEEPStep.polarizedEnergyTwo_le_swap_of_isQuadNonpos`,
  `Papers.arxiv_2104_12118.IsLIEEPStep.polarizedEnergyTwo_le_of_posSemidef_neg`,
  `Papers.arxiv_2104_12118.polarizedEnergyTwo_trajectory_antitone_of_isQuadNonpos`.

## Source correspondence

- `LIEEP_Lu_arxiv.tex` (`arXiv:2104.12118v1`):
  - Section 1, Eqs. (1)–(2): `variation_of_constants_stiff`.
  - Section 1, Eq. (3): `hasDerivAt_totalEnergy_structuredODE`,
    `totalEnergy_structuredODE_eq_of_skew`, `totalEnergy_structuredODE_antitone_of_isQuadNonpos`,
    `totalEnergy_structuredODE_antitone_of_posSemidef_neg`.
  - Section 2, Eq. (5): `variation_of_constants_structured_two_step`.
  - Section 2, Lemma 1 and proof skew-symmetry identity: `lieepCongruenceMatrix`,
    `lieepCongruenceMatrix_eq_zero_of_skew`,
    `posSemidef_neg_lieepCongruenceMatrix_of_isQuadNonpos`,
    `posSemidef_neg_lieepCongruenceMatrix_of_posSemidef_neg`,
    `transpose_exp_transpose_mul_sub_mul_exp`.
  - Section 2, Theorem 1 and Corollary 1: `IsHigherLIEEPStep.polarizedEnergy_eq_of_skew`,
    `polarizedEnergy_trajectory_eq_of_skew`, `IsLIEEPStep.polarizedEnergyTwo_eq_of_skew`,
    `polarizedEnergyTwo_trajectory_eq_of_skew`.
  - Section 2, Theorem 2 and Corollary 2: `polarizedEnergyTwo_swap_of_isPolarizedDiscreteGradient`,
    `IsHigherLIEEPStep.polarizedEnergy_le_of_isQuadNonpos`,
    `IsHigherLIEEPStep.polarizedEnergy_le_of_posSemidef_neg`,
    `polarizedEnergy_trajectory_antitone_of_isQuadNonpos`,
    `IsLIEEPStep.polarizedEnergyTwo_le_of_isQuadNonpos`,
    `IsLIEEPStep.polarizedEnergyTwo_le_swap_of_isQuadNonpos`,
    `IsLIEEPStep.polarizedEnergyTwo_le_of_posSemidef_neg`,
    `polarizedEnergyTwo_trajectory_antitone_of_isQuadNonpos`.
  - Section 3, Eqs. (16)–(17): `eavf_totalEnergy_eq_of_skew`,
    `eavf_totalEnergy_le_of_isQuadNonpos`, `eavf_avf_conservation_and_symmetric`,
    `eavf_avf_dissipation_and_symmetric`.
-/

public section

open NumericalAnalysis
open scoped Matrix

namespace Papers.arxiv_2104_12118

/-! ### 1. Variation of Constants and Continuous-Time Structure Laws -/

section VariationOfConstants

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rescaled unit-interval variation-of-constants formula on $[t_0, t_0 + h]$ for an autonomous
semilinear matrix ODE $\dot{y}(t) = A y(t) + f(y(t))$. -/
theorem variation_of_constants_stiff {A : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)}
    {y : ℝ → n → ℝ} (hy : IsSemilinearMatrixODESolution A (fun _ ↦ f) y)
    (hf : Continuous fun s ↦ f (y s)) (t₀ h : ℝ) :
    y (t₀ + h) = NormedSpace.exp (h • A) *ᵥ y t₀ +
      h • ∫ τ in (0 : ℝ)..1, NormedSpace.exp (((1 - τ) * h) • A) *ᵥ f (y (t₀ + τ * h)) := by
  let z : ℝ → n → ℝ := fun s ↦ y (t₀ + s)
  have hz : IsSemilinearMatrixODESolution A (fun _ ↦ f) z :=
    isSemilinearMatrixODESolution_iff.mpr fun s ↦ (hy (t₀ + s)).comp_const_add t₀ s
  have hzf : Continuous fun s ↦ f (z s) := hf.comp (continuous_const.add continuous_id)
  simpa only [z, add_zero] using semilinear_variation_of_constants_unitInterval hz hzf h

/-- Two-step rescaled variation-of-constants formula on $[t_0, t_0 + 2 h]$ for the structured ODE
$\dot{y}(t) = J(M y(t) + \nabla U(y(t)))$. -/
theorem variation_of_constants_structured_two_step {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ}
    (hy : IsStructuredODESolution J M gradU y)
    (hg : Continuous fun s ↦ gradU (y s)) (t₀ h : ℝ) :
    y (t₀ + 2 * h) = NormedSpace.exp ((2 * h) • (J * M)) *ᵥ y t₀ +
      (2 * h) • ∫ ξ in (0 : ℝ)..1,
        NormedSpace.exp ((2 * (1 - ξ) * h) • (J * M)) *ᵥ (J *ᵥ gradU (y (t₀ + 2 * h * ξ))) := by
  have hJg : Continuous fun s ↦ J *ᵥ gradU (y s) := by
    rw [show (fun s ↦ J *ᵥ gradU (y s)) = fun s ↦ Dynamics.mulVecCLM J (gradU (y s)) from
      funext fun s ↦ (Dynamics.mulVecCLM_apply J _).symm]
    exact (Dynamics.mulVecCLM J).continuous.comp hg
  rw [variation_of_constants_stiff (f := fun u ↦ J *ᵥ gradU u)
    (isStructuredODESolution_def J M gradU y ▸ hy) hJg t₀ (2 * h)]
  congr 2
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [show (1 - ξ) * (2 * h) = 2 * (1 - ξ) * h by ring,
    show t₀ + ξ * (2 * h) = t₀ + 2 * h * ξ by ring]

end VariationOfConstants

section ContinuousStructureLaws

variable {n : Type*} [Fintype n]

/-- Instantaneous rate of change of $H(y) = \frac{1}{2} y^{\mathsf{T}} M y + U(y)$ along any
classical solution of $\dot{y}(t) = J(M y(t) + \nabla U(y(t)))$ with symmetric $M$. -/
theorem hasDerivAt_totalEnergy_structuredODE {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} (hM : M.IsSymm)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x)
    (hy : IsStructuredODESolution J M gradU y) (t : ℝ) :
    HasDerivAt (fun s ↦ totalEnergy M U (y s))
      (dotProduct (M *ᵥ y t + gradU (y t)) (J *ᵥ (M *ᵥ y t + gradU (y t)))) t := by
  have hH : HasFDerivAt (totalEnergy M U)
      (Dynamics.dotProductCLM (M *ᵥ y t + gradU (y t))) (y t) := by
    rw [show totalEnergy M U = fun x ↦ (1 / 2 : ℝ) * dotProduct x (M *ᵥ x) + U x from
      funext (totalEnergy_def M U)]
    refine ((Dynamics.hasFDerivAt_quadraticForm hM.eq (y t)).fun_add (hU (y t))).congr_fderiv ?_
    ext v
    simp only [add_apply, Dynamics.dotProductCLM_apply, add_dotProduct]
  have hy_t : HasDerivAt y (J *ᵥ (M *ᵥ y t + gradU (y t))) t := by
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_add] using isStructuredODESolution_iff.mp hy t
  exact Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM
    (gradH := fun x ↦ M *ᵥ x + gradU x) hy_t hH

/-- Continuous-time energy conservation: if $J^{\mathsf{T}} = -J$ and $M$ is symmetric, then
`totalEnergy M U` is constant along every classical solution of
$\dot{y}(t) = J(M y(t) + \nabla U(y(t)))$. -/
theorem totalEnergy_structuredODE_eq_of_skew {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} (hJ : Jᵀ = -J) (hM : M.IsSymm)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x)
    (hy : IsStructuredODESolution J M gradU y) (t₁ t₂ : ℝ) :
    totalEnergy M U (y t₂) = totalEnergy M U (y t₁) := by
  have h0 : ∀ t : ℝ, HasDerivAt (fun s ↦ totalEnergy M U (y s)) 0 t := fun t ↦ by
    simpa only [Matrix.dotProduct_mulVec_self_eq_zero_of_skewSymm hJ] using
      hasDerivAt_totalEnergy_structuredODE hM hU hy t
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := t₂)
    (fun t _ ↦ h0 t) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hsub
  linarith

/-- Continuous-time Lyapunov dissipation: if $J$ is quadratically nonpositive and $M$ is symmetric,
then `totalEnergy M U` decreases monotonically along every classical solution of
$\dot{y}(t) = J(M y(t) + \nabla U(y(t)))$. -/
theorem totalEnergy_structuredODE_antitone_of_isQuadNonpos {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} (hJ : J.IsQuadNonpos) (hM : M.IsSymm)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x)
    (hy : IsStructuredODESolution J M gradU y) :
    Antitone fun s : ℝ ↦ totalEnergy M U (y s) :=
  antitone_of_hasDerivAt_nonpos (hasDerivAt_totalEnergy_structuredODE hM hU hy)
    fun _ ↦ Matrix.isQuadNonpos_iff.mp hJ _

/-- Continuous-time Lyapunov dissipation when $-J$ is positive semidefinite and $M$ is symmetric. -/
theorem totalEnergy_structuredODE_antitone_of_posSemidef_neg {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {y : ℝ → n → ℝ} (hJ : (-J).PosSemidef) (hM : M.IsSymm)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x)
    (hy : IsStructuredODESolution J M gradU y) :
    Antitone fun s : ℝ ↦ totalEnergy M U (y s) :=
  totalEnergy_structuredODE_antitone_of_isQuadNonpos (Matrix.PosSemidef.isQuadNonpos_of_neg hJ)
    hM hU hy

end ContinuousStructureLaws

/-! ### 2. EAVF Energy Balance and Time-Reversal Bridge -/

section EAVFBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact total-energy conservation for the EAVF scheme (`IsEAVFStep`) when $J^{\mathsf{T}} = -J$,
$M$ is symmetric, and `dg` is a two-point discrete gradient for `(U, gradU)`. -/
theorem eavf_totalEnergy_eq_of_skew {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ}
    (hstep : IsEAVFStep J M dg h y₀ y₁) (hJ : Jᵀ = -J) (hM : M.IsSymm)
    (hdg : IsTwoPointDiscreteGradient U gradU dg) :
    totalEnergy M U y₁ = totalEnergy M U y₀ := by
  simpa only [totalEnergy_def] using hstep.energy_eq_of_skew hJ hM hdg

/-- Exact total-energy Lyapunov dissipation for the EAVF scheme (`IsEAVFStep`) when $J$ is
quadratically nonpositive, $M$ is symmetric, $0 \le h$, and `dg` is a two-point discrete gradient
for `(U, gradU)`. -/
theorem eavf_totalEnergy_le_of_isQuadNonpos {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {dg : (n → ℝ) → (n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ : n → ℝ}
    (hstep : IsEAVFStep J M dg h y₀ y₁) (hJ : J.IsQuadNonpos) (hM : M.IsSymm) (hh : 0 ≤ h)
    (hdg : IsTwoPointDiscreteGradient U gradU dg) :
    totalEnergy M U y₁ ≤ totalEnergy M U y₀ := by
  simpa only [totalEnergy_def] using hstep.energy_le_of_isQuadNonpos hJ hM hh hdg

/-- Conservative energy preservation and time-reversal symmetry of the EAVF scheme using the
Quispel–McLaren AVF discrete gradient `avfDiscreteGradient`. -/
theorem eavf_avf_conservation_and_symmetric {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} (hcont : Continuous gradU)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x)
    (hJ : Jᵀ = -J) (hM : M.IsSymm) {h : ℝ} {y₀ y₁ : n → ℝ}
    (hstep : IsEAVFStep J M (avfDiscreteGradient gradU) h y₀ y₁) :
    totalEnergy M U y₁ = totalEnergy M U y₀ ∧
      IsEAVFStep J M (avfDiscreteGradient gradU) (-h) y₁ y₀ :=
  let hdg := isSymmetricTwoPointDiscreteGradient_avf hcont hU
  ⟨eavf_totalEnergy_eq_of_skew hstep hJ hM hdg.toTwoPointDiscreteGradient,
    (isEAVFStep_neg_iff_of_isSymmetricTwoPointDiscreteGradient hdg h y₀ y₁).mp hstep⟩

/-- Dissipative Lyapunov monotonicity and time-reversal symmetry of the EAVF scheme using the
Quispel–McLaren AVF discrete gradient `avfDiscreteGradient`. -/
theorem eavf_avf_dissipation_and_symmetric {J M : Matrix n n ℝ} {U : (n → ℝ) → ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} (hcont : Continuous gradU)
    (hU : ∀ x : n → ℝ, HasFDerivAt U (Dynamics.dotProductCLM (gradU x)) x)
    (hJ : J.IsQuadNonpos) (hM : M.IsSymm) {h : ℝ} (hh : 0 ≤ h) {y₀ y₁ : n → ℝ}
    (hstep : IsEAVFStep J M (avfDiscreteGradient gradU) h y₀ y₁) :
    totalEnergy M U y₁ ≤ totalEnergy M U y₀ ∧
      IsEAVFStep J M (avfDiscreteGradient gradU) (-h) y₁ y₀ :=
  let hdg := isSymmetricTwoPointDiscreteGradient_avf hcont hU
  ⟨eavf_totalEnergy_le_of_isQuadNonpos hstep hJ hM hh hdg.toTwoPointDiscreteGradient,
    (isEAVFStep_neg_iff_of_isSymmetricTwoPointDiscreteGradient hdg h y₀ y₁).mp hstep⟩

end EAVFBridge

/-! ### 3. Congruence Matrix, Polarized Energy Conservation, and Lyapunov Dissipation -/

section PolarizedEnergySwap

variable {n : Type*} [Fintype n]

/-- Argument-swap symmetry of the two-step polarized energy whenever `dg` is a 2-step polarized
discrete gradient for `(gradU, Ubar)`. -/
theorem polarizedEnergyTwo_swap_of_isPolarizedDiscreteGradient {M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ} {dg : (Fin 3 → n → ℝ) → (n → ℝ)}
    (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) (y₀ y₁ : n → ℝ) :
    polarizedEnergyTwo M Ubar y₁ y₀ = polarizedEnergyTwo M Ubar y₀ y₁ := by
  rw [polarizedEnergyTwo_def, polarizedEnergyTwo_def,
    ubar_two_swap_of_isPolarizedDiscreteGradient hdg y₀ y₁, add_comm (dotProduct y₁ (M *ᵥ y₁))]

private lemma sum_fin_succ_sub_castSucc {p : ℕ} (q : Fin (p + 1) → ℝ) :
    (∑ i : Fin p, q i.succ) - (∑ i : Fin p, q i.castSucc) = q (Fin.last p) - q 0 := by
  have h1 := Fin.sum_univ_succ q
  have h2 := Fin.sum_univ_castSucc q
  linarith

private lemma polarizedEnergy_succ_sub_castSucc_of_pos {p : ℕ} (hp : 0 < p) {M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)}
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) (ys : Fin (p + 1) → n → ℝ) :
    polarizedEnergy p M Ubar (ys ∘ Fin.succ) - polarizedEnergy p M Ubar (ys ∘ Fin.castSucc) =
      (1 / (p : ℝ)) *
        ((1 / 2 : ℝ) *
          (dotProduct (ys (Fin.last p)) (M *ᵥ ys (Fin.last p)) -
            dotProduct (ys 0) (M *ᵥ ys 0)) +
          dotProduct (ys (Fin.last p) - ys 0) (dg ys)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have htele := sum_fin_succ_sub_castSucc (fun k : Fin (p + 1) ↦ dotProduct (ys k) (M *ᵥ ys k))
  have hU := hdg.secant ys
  rw [polarizedEnergy_def, polarizedEnergy_def]
  dsimp only [Function.comp_apply]
  have hlin :
      ((1 / (2 * (p : ℝ))) * ∑ i : Fin p, dotProduct (ys i.succ) (M *ᵥ ys i.succ) +
          Ubar (ys ∘ Fin.succ)) -
        ((1 / (2 * (p : ℝ))) * ∑ i : Fin p, dotProduct (ys i.castSucc) (M *ᵥ ys i.castSucc) +
          Ubar (ys ∘ Fin.castSucc)) =
      (1 / (2 * (p : ℝ))) *
          ((∑ i : Fin p, dotProduct (ys i.succ) (M *ᵥ ys i.succ)) -
            ∑ i : Fin p, dotProduct (ys i.castSucc) (M *ᵥ ys i.castSucc)) +
        (Ubar (ys ∘ Fin.succ) - Ubar (ys ∘ Fin.castSucc)) := by ring
  rw [hlin, htele, hU]
  field_simp [hp_ne]

end PolarizedEnergySwap

section CongruenceAndConservation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exponential congruence defect matrix
$B = \exp(p h J M)^{\mathsf{T}} M \exp(p h J M) - M$ associated with a $p$-step LIEEP update. -/
noncomputable def lieepCongruenceMatrix (p : ℕ) (J M : Matrix n n ℝ) (h : ℝ) : Matrix n n ℝ :=
  (NormedSpace.exp (((p : ℝ) * h) • (J * M)))ᵀ * M *
    NormedSpace.exp (((p : ℝ) * h) • (J * M)) - M

/-- Definitional formula for `lieepCongruenceMatrix`. -/
theorem lieepCongruenceMatrix_def (p : ℕ) (J M : Matrix n n ℝ) (h : ℝ) :
    lieepCongruenceMatrix p J M h =
      (NormedSpace.exp (((p : ℝ) * h) • (J * M)))ᵀ * M *
        NormedSpace.exp (((p : ℝ) * h) • (J * M)) - M := by rfl

/-- When $J^{\mathsf{T}} = -J$ and $M$ is symmetric, the $p$-step congruence defect matrix
`lieepCongruenceMatrix p J M h` vanishes identically for all $p \in \mathbb{N}$ and $h \in
\mathbb{R}$. -/
theorem lieepCongruenceMatrix_eq_zero_of_skew (p : ℕ) {J M : Matrix n n ℝ} (hJ : Jᵀ = -J)
    (hM : M.IsSymm) (h : ℝ) :
    lieepCongruenceMatrix p J M h = 0 := by
  rw [lieepCongruenceMatrix_def]
  exact exp_transpose_mul_symm_mul_exp_sub_eq_zero_of_skew hJ hM ((p : ℝ) * h)

/-- When $J$ is quadratically nonpositive, $M$ is symmetric, and $0 \le h$, the negated $p$-step
congruence defect matrix `-lieepCongruenceMatrix p J M h` is positive semidefinite. -/
theorem posSemidef_neg_lieepCongruenceMatrix_of_isQuadNonpos (p : ℕ) {J M : Matrix n n ℝ} {h : ℝ}
    (hJ : J.IsQuadNonpos) (hM : M.IsSymm) (hh : 0 ≤ h) :
    (-lieepCongruenceMatrix p J M h).PosSemidef := by
  rw [lieepCongruenceMatrix_def]
  exact posSemidef_neg_exp_transpose_mul_symm_mul_exp_sub_of_isQuadNonpos hJ hM
    (mul_nonneg (Nat.cast_nonneg p) hh)

/-- When $-J$ is positive semidefinite, $M$ is symmetric, and $0 \le h$, the negated $p$-step
congruence defect matrix `-lieepCongruenceMatrix p J M h` is positive semidefinite. -/
theorem posSemidef_neg_lieepCongruenceMatrix_of_posSemidef_neg (p : ℕ) {J M : Matrix n n ℝ} {h : ℝ}
    (hJ : (-J).PosSemidef) (hM : M.IsSymm) (hh : 0 ≤ h) :
    (-lieepCongruenceMatrix p J M h).PosSemidef :=
  posSemidef_neg_lieepCongruenceMatrix_of_isQuadNonpos p
    (Matrix.PosSemidef.isQuadNonpos_of_neg hJ) hM hh

/-- For any symmetric matrix $M$ and square matrix $V$, the matrix
$\exp(V)^{\mathsf{T}} M - M \exp(V)$ is skew-symmetric. -/
theorem transpose_exp_transpose_mul_sub_mul_exp {M : Matrix n n ℝ} (hM : M.IsSymm)
    (V : Matrix n n ℝ) :
    ((NormedSpace.exp V)ᵀ * M - M * NormedSpace.exp V)ᵀ =
      -((NormedSpace.exp V)ᵀ * M - M * NormedSpace.exp V) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, neg_sub]

/-- Exact $p$-step polarized energy conservation for `IsHigherLIEEPStep` whenever
$J^{\mathsf{T}} = -J$, $M$ is symmetric, and `dg` is a $p$-step polarized discrete gradient for
`(gradU, Ubar)`, without requiring invertibility of $M$ or positivity of $p$. -/
theorem IsHigherLIEEPStep.polarizedEnergy_eq_of_skew {p : ℕ} {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ}
    (hstep : IsHigherLIEEPStep p J M dg h ys) (hJ : Jᵀ = -J) (hM : M.IsSymm)
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) :
    polarizedEnergy p M Ubar (ys ∘ Fin.succ) = polarizedEnergy p M Ubar (ys ∘ Fin.castSucc) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · congr 1; exact funext fun i ↦ i.elim0
  · apply sub_eq_zero.mp
    rw [polarizedEnergy_succ_sub_castSucc_of_pos hp hdg ys,
      isHigherLIEEPStep_iff_expPhiAffineFlow.mp hstep,
      quadLinearEnergy_expPhiAffineFlow_eq_of_skew hJ hM (ys 0) (dg ys) ((p : ℝ) * h), mul_zero]

/-- Trajectory conservation of the $p$-step polarized energy along any sequence satisfying
`IsHigherLIEEPStep` at every step when $J^{\mathsf{T}} = -J$ and $M$ is symmetric. -/
theorem polarizedEnergy_trajectory_eq_of_skew {p : ℕ} {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {y : ℕ → n → ℝ}
    (hstep : ∀ k : ℕ, IsHigherLIEEPStep p J M dg h (fun i ↦ y (k + i)))
    (hJ : Jᵀ = -J) (hM : M.IsSymm) (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) (k : ℕ) :
    polarizedEnergy p M Ubar (fun i ↦ y (k + i)) =
      polarizedEnergy p M Ubar (fun i ↦ y i) := by
  induction k with
  | zero => simp only [zero_add]
  | succ k ih =>
    have hk := (hstep k).polarizedEnergy_eq_of_skew hJ hM hdg
    have hsucc : ((fun i : Fin (p + 1) ↦ y (k + i)) ∘ Fin.succ) = fun i : Fin p ↦ y (k + 1 + i) :=
      funext fun i ↦ congrArg y (by simp only [Fin.val_succ]; omega)
    have hcast : ((fun i : Fin (p + 1) ↦ y (k + i)) ∘ Fin.castSucc) = fun i : Fin p ↦ y (k + i) :=
      funext fun i ↦ congrArg y (by simp only [Fin.val_castSucc])
    rw [hsucc, hcast] at hk
    exact hk.trans ih

/-- Exact two-step polarized energy conservation for `IsLIEEPStep` whenever $J^{\mathsf{T}} = -J$,
$M$ is symmetric, and `dg` is a 2-step polarized discrete gradient for `(gradU, Ubar)`, without
requiring invertibility of $M$. -/
theorem IsLIEEPStep.polarizedEnergyTwo_eq_of_skew {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ y₂ : n → ℝ}
    (hstep : IsLIEEPStep J M dg h y₀ y₁ y₂) (hJ : Jᵀ = -J) (hM : M.IsSymm)
    (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) :
    polarizedEnergyTwo M Ubar y₁ y₂ = polarizedEnergyTwo M Ubar y₀ y₁ := by
  have hp :=
    ((isHigherLIEEPStep_two_vec_iff J M dg h y₀ y₁ y₂).mpr hstep).polarizedEnergy_eq_of_skew
      hJ hM hdg
  have hsucc : (![y₀, y₁, y₂] ∘ Fin.succ) = ![y₁, y₂] := by ext k; fin_cases k <;> rfl
  have hcast : (![y₀, y₁, y₂] ∘ Fin.castSucc) = ![y₀, y₁] := by ext k; fin_cases k <;> rfl
  rw [hsucc, hcast, polarizedEnergy_two_eq, polarizedEnergy_two_eq] at hp
  exact hp

/-- Trajectory conservation of `polarizedEnergyTwo` along any sequence satisfying `IsLIEEPStep` at
every step when $J^{\mathsf{T}} = -J$ and $M$ is symmetric. -/
theorem polarizedEnergyTwo_trajectory_eq_of_skew {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ} {y : ℕ → n → ℝ}
    (hstep : ∀ k : ℕ, IsLIEEPStep J M dg h (y k) (y (k + 1)) (y (k + 2)))
    (hJ : Jᵀ = -J) (hM : M.IsSymm) (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) (k : ℕ) :
    polarizedEnergyTwo M Ubar (y k) (y (k + 1)) = polarizedEnergyTwo M Ubar (y 0) (y 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hstep k).polarizedEnergyTwo_eq_of_skew hJ hM hdg).trans ih

/-- Exact $p$-step polarized Lyapunov dissipation for `IsHigherLIEEPStep` whenever $J$ is
quadratically nonpositive, $M$ is symmetric, $0 \le h$, and `dg` is a $p$-step polarized discrete
gradient for `(gradU, Ubar)`. -/
theorem IsHigherLIEEPStep.polarizedEnergy_le_of_isQuadNonpos {p : ℕ} {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ}
    (hstep : IsHigherLIEEPStep p J M dg h ys) (hJ : J.IsQuadNonpos) (hM : M.IsSymm)
    (hh : 0 ≤ h) (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) :
    polarizedEnergy p M Ubar (ys ∘ Fin.succ) ≤ polarizedEnergy p M Ubar (ys ∘ Fin.castSucc) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact le_of_eq (congrArg (polarizedEnergy 0 M Ubar) (funext fun i ↦ i.elim0))
  · apply sub_nonpos.mp
    rw [polarizedEnergy_succ_sub_castSucc_of_pos hp hdg ys,
      isHigherLIEEPStep_iff_expPhiAffineFlow.mp hstep]
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (Nat.cast_nonneg p))
      (quadLinearEnergy_expPhiAffineFlow_le_of_isQuadNonpos hJ hM (ys 0) (dg ys)
        (mul_nonneg (Nat.cast_nonneg p) hh))

/-- $p$-step polarized Lyapunov dissipation for `IsHigherLIEEPStep` when $-J$ is positive
semidefinite, $M$ is symmetric, and $0 \le h$. -/
theorem IsHigherLIEEPStep.polarizedEnergy_le_of_posSemidef_neg {p : ℕ} {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {ys : Fin (p + 1) → n → ℝ}
    (hstep : IsHigherLIEEPStep p J M dg h ys) (hJ : (-J).PosSemidef) (hM : M.IsSymm)
    (hh : 0 ≤ h) (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) :
    polarizedEnergy p M Ubar (ys ∘ Fin.succ) ≤ polarizedEnergy p M Ubar (ys ∘ Fin.castSucc) :=
  hstep.polarizedEnergy_le_of_isQuadNonpos (Matrix.PosSemidef.isQuadNonpos_of_neg hJ) hM hh hdg

/-- Monotonicity (`Antitone`) of the $p$-step polarized Lyapunov functional along any trajectory
satisfying `IsHigherLIEEPStep` when $J$ is quadratically nonpositive, $M$ is symmetric, and
$0 \le h$. -/
theorem polarizedEnergy_trajectory_antitone_of_isQuadNonpos {p : ℕ} {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin p → n → ℝ) → ℝ}
    {dg : (Fin (p + 1) → n → ℝ) → (n → ℝ)} {h : ℝ} {y : ℕ → n → ℝ}
    (hstep : ∀ k : ℕ, IsHigherLIEEPStep p J M dg h (fun i ↦ y (k + i)))
    (hJ : J.IsQuadNonpos) (hM : M.IsSymm) (hh : 0 ≤ h)
    (hdg : IsPolarizedDiscreteGradient p gradU Ubar dg) :
    Antitone fun k : ℕ ↦ polarizedEnergy p M Ubar (fun i ↦ y (k + i)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk := (hstep k).polarizedEnergy_le_of_isQuadNonpos hJ hM hh hdg
  have hsucc : ((fun i : Fin (p + 1) ↦ y (k + i)) ∘ Fin.succ) = fun i : Fin p ↦ y (k + 1 + i) :=
    funext fun i ↦ congrArg y (by simp only [Fin.val_succ]; omega)
  have hcast : ((fun i : Fin (p + 1) ↦ y (k + i)) ∘ Fin.castSucc) = fun i : Fin p ↦ y (k + i) :=
    funext fun i ↦ congrArg y (by simp only [Fin.val_castSucc])
  rwa [hsucc, hcast] at hk

/-- Exact two-step polarized Lyapunov dissipation
$\overline{H}(y_1, y_2) \le \overline{H}(y_0, y_1)$ for `IsLIEEPStep` whenever $J$ is quadratically
nonpositive, $M$ is symmetric, $0 \le h$, and `dg` is a 2-step polarized discrete gradient. -/
theorem IsLIEEPStep.polarizedEnergyTwo_le_of_isQuadNonpos {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ y₂ : n → ℝ}
    (hstep : IsLIEEPStep J M dg h y₀ y₁ y₂) (hJ : J.IsQuadNonpos) (hM : M.IsSymm)
    (hh : 0 ≤ h) (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) :
    polarizedEnergyTwo M Ubar y₁ y₂ ≤ polarizedEnergyTwo M Ubar y₀ y₁ := by
  have hp :=
    ((isHigherLIEEPStep_two_vec_iff J M dg h y₀ y₁ y₂).mpr hstep).polarizedEnergy_le_of_isQuadNonpos
      hJ hM hh hdg
  have hsucc : (![y₀, y₁, y₂] ∘ Fin.succ) = ![y₁, y₂] := by ext k; fin_cases k <;> rfl
  have hcast : (![y₀, y₁, y₂] ∘ Fin.castSucc) = ![y₀, y₁] := by ext k; fin_cases k <;> rfl
  rwa [hsucc, hcast, polarizedEnergy_two_eq, polarizedEnergy_two_eq] at hp

/-- Argument-swapped form $\overline{H}(y_1, y_2) \le \overline{H}(y_1, y_0)$ of two-step polarized
Lyapunov dissipation for `IsLIEEPStep`. -/
theorem IsLIEEPStep.polarizedEnergyTwo_le_swap_of_isQuadNonpos {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ y₂ : n → ℝ}
    (hstep : IsLIEEPStep J M dg h y₀ y₁ y₂) (hJ : J.IsQuadNonpos) (hM : M.IsSymm)
    (hh : 0 ≤ h) (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) :
    polarizedEnergyTwo M Ubar y₁ y₂ ≤ polarizedEnergyTwo M Ubar y₁ y₀ := by
  rw [polarizedEnergyTwo_swap_of_isPolarizedDiscreteGradient hdg y₀ y₁]
  exact hstep.polarizedEnergyTwo_le_of_isQuadNonpos hJ hM hh hdg

/-- Two-step polarized Lyapunov dissipation for `IsLIEEPStep` when $-J$ is positive semidefinite,
$M$ is symmetric, and $0 \le h$. -/
theorem IsLIEEPStep.polarizedEnergyTwo_le_of_posSemidef_neg {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ} {y₀ y₁ y₂ : n → ℝ}
    (hstep : IsLIEEPStep J M dg h y₀ y₁ y₂) (hJ : (-J).PosSemidef) (hM : M.IsSymm)
    (hh : 0 ≤ h) (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) :
    polarizedEnergyTwo M Ubar y₁ y₂ ≤ polarizedEnergyTwo M Ubar y₀ y₁ :=
  hstep.polarizedEnergyTwo_le_of_isQuadNonpos (Matrix.PosSemidef.isQuadNonpos_of_neg hJ) hM hh hdg

/-- Monotonicity (`Antitone`) of `polarizedEnergyTwo` along any trajectory satisfying `IsLIEEPStep`
when $J$ is quadratically nonpositive, $M$ is symmetric, and $0 \le h$. -/
theorem polarizedEnergyTwo_trajectory_antitone_of_isQuadNonpos {J M : Matrix n n ℝ}
    {gradU : (n → ℝ) → (n → ℝ)} {Ubar : (Fin 2 → n → ℝ) → ℝ}
    {dg : (Fin 3 → n → ℝ) → (n → ℝ)} {h : ℝ} {y : ℕ → n → ℝ}
    (hstep : ∀ k : ℕ, IsLIEEPStep J M dg h (y k) (y (k + 1)) (y (k + 2)))
    (hJ : J.IsQuadNonpos) (hM : M.IsSymm) (hh : 0 ≤ h)
    (hdg : IsPolarizedDiscreteGradient 2 gradU Ubar dg) :
    Antitone fun k : ℕ ↦ polarizedEnergyTwo M Ubar (y k) (y (k + 1)) :=
  antitone_nat_of_succ_le fun k ↦ (hstep k).polarizedEnergyTwo_le_of_isQuadNonpos hJ hM hh hdg

end CongruenceAndConservation

end Papers.arxiv_2104_12118
