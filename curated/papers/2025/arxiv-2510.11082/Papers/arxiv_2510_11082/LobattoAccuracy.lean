module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2510_11082.FractionalVariationalIntegrator

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Accuracy of 2-Stage Lobatto IIIC FVI, Bagley–Torvik Benchmark, and MIDCQ

Formalization of Sections 4.3, 4.4, and 4.5 of Belgacem, Ober-Blöbaum, and Jiménez
(`arXiv:2510.11082v1`), covering:

* **Section 4.3 ("Approximation Order")**:
  * Restricted Hamiltonian system `\label{eq:xpart_frac_hamiltonian_sys}` and its reduction to
    linear velocity damping at `α = 1 / 2`.
  * Discrete Legendre transform / discrete momenta `(45)`–`(46)` for 2-stage Lobatto IIIC, the
    mechanical discrete Lagrangian `(47)`, the explicit weight matrices `W_0`, `W_1` at
    `α = 1 / 2`, and the resulting `qp`-map `\label{eq:mumentum}` and explicit update `(49)`–`(50)`.
  * **Theorem 4.3** (lines 743–774): second-order local truncation error `O(h^3)` in both `x` and
    `p` for the 2-stage Lobatto IIIC FVI at `α = 1 / 2`.
* **Section 4.4 ("Numerical Experiment")**:
  * Coupled damped oscillator `\label{eq:damped-oscillator}` energy dissipation law.
  * Exact analytical solution `x(t) = t^3` to the fractional Bagley–Torvik equation
    `\label{eq:Torfik}` (`ρ = 1`, `2α = 1 / 2`, `f(t) = t^3 + 6t + 3.2 t^{2.5} / Γ(0.5)`).
* **Section 4.5 ("Note on RKCQ based on Gauss methods")**:
  * Implicit midpoint RKCQ generating function `γ_mid(z) = 2(1 - z)/(1 + z)`, Modified Midpoint
    Convolution Quadrature (`MIDCQ`) operator, asymmetric discrete summation by parts, and
    **Algorithm 3 (`\label{alg:FractionalAlgorithm2}`)**.
-/

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2510_11082

@[expose] public section

/-! ### 1. Restricted Hamiltonian System and Discrete Legendre Transform (Section 4.3) -/

section HamiltonianAndLobatto2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_norm_sq_comp {g : E → E} {g' : E →L[ℝ] E} {x : E}
    (hg : HasFDerivAt g g' x) :
    HasGradientAt (fun y ↦ ‖g y‖ ^ 2) ((2 : ℝ) • g'.adjoint (g x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hg.norm_sq.congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

private lemma hasGradientAt_const_mul {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x)
    (c : ℝ) : HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  have hf' : HasFDerivAt f (toDual ℝ E f') x := hf
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hf'.const_mul c

/-- **Restricted Hamiltonian system (`\label{eq:xpart_frac_hamiltonian_sys}`)**:
`x'(t) = p(t)`, `p'(t) = -∇U(x(t)) - ρ D_-^{(2α)} x(t)` for `t > 0` with fractional ceiling
`n - 1 ≤ 2α < n`. -/
def IsRestrictedHamiltonianSolution (U : E → ℝ) (n : ℕ) (α ρ : ℝ) (x p : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 < t →
    HasDerivAt x (p t) t ∧
      HasDerivAt p (-gradient U (x t) - ρ • leftFracDeriv n (2 * α) x t) t

/-- Unfolding lemma for `IsRestrictedHamiltonianSolution`. -/
theorem isRestrictedHamiltonianSolution_def (U : E → ℝ) (n : ℕ) (α ρ : ℝ) (x p : ℝ → E) :
    IsRestrictedHamiltonianSolution U n α ρ x p =
      ∀ t : ℝ, 0 < t →
        HasDerivAt x (p t) t ∧
          HasDerivAt p (-gradient U (x t) - ρ • leftFracDeriv n (2 * α) x t) t := rfl

/-- At `α = 1 / 2` (`2α = 1`, ceiling `n = 2`), `D_-^{(1)} x(t) = x'(t) = p(t)` for `t > 0`,
so the restricted Hamiltonian system `\label{eq:xpart_frac_hamiltonian_sys}` reduces to
`x'(t) = p(t)`, `p'(t) = -∇U(x(t)) - ρ p(t)`. -/
theorem isRestrictedHamiltonianSolution_half_iff (U : E → ℝ) (ρ : ℝ) {x p : ℝ → E}
    (hx0 : ContinuousAt x 0) :
    IsRestrictedHamiltonianSolution U 2 (1 / 2) ρ x p ↔
      ∀ t : ℝ, 0 < t →
        HasDerivAt x (p t) t ∧ HasDerivAt p (-gradient U (x t) - ρ • p t) t := by
  have mk_cont : (∀ s > 0, HasDerivAt x (p s) s) → ∀ t > 0, ContinuousOn x (Icc 0 (t + 1)) := by
    intro hder t _ s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hx0.continuousWithinAt
    · exact (hder s hs0).continuousAt.continuousWithinAt
  have h2a : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  constructor
  · intro h
    have hx_cont := mk_cont (fun s hs ↦ (h s hs).1)
    intro t ht
    obtain ⟨hx, hp⟩ := h t ht
    have h1_nat : leftFracDeriv 2 (1 : ℝ) x t = iteratedDeriv 1 x t := by
      simpa using leftFracDeriv_nat (n := 1) (hx_cont t ht) ⟨ht, by linarith⟩
    rw [h2a, h1_nat, iteratedDeriv_one, hx.deriv] at hp
    exact ⟨hx, hp⟩
  · intro h
    have hx_cont := mk_cont (fun s hs ↦ (h s hs).1)
    intro t ht
    obtain ⟨hx, hp⟩ := h t ht
    refine ⟨hx, ?_⟩
    have h1_nat : leftFracDeriv 2 (1 : ℝ) x t = iteratedDeriv 1 x t := by
      simpa using leftFracDeriv_nat (n := 1) (hx_cont t ht) ⟨ht, by linarith⟩
    rw [h2a, h1_nat, iteratedDeriv_one, hx.deriv]
    exact hp

/-- Discrete Legendre transform left momentum `p_k^-` for 2-stage Lobatto IIIC (eq. `(45)`):
`p_k^- = -D_1 L_d(x_k, x_{k+1}) + (ρ h / 2) [𝒟_-^{(2α)} x_k]^1`. -/
noncomputable def lobatto2DiscreteMomentumMinus (Ld : (Fin 2 → E) → ℝ)
    (W2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (ρ h : ℝ) (x : ℕ → Fin 2 → E) (k : ℕ) : E :=
  -galerkinPartialGrad Ld (x k) 0 + ((ρ * h / 2) • rkcqRetarded W2 x k 0)

/-- Discrete Legendre transform right momentum `p_{k+1}^+` for 2-stage Lobatto IIIC (eq. `(46)`):
`p_{k+1}^+ = D_2 L_d(x_k, x_{k+1}) - (ρ h / 2) [𝒟_-^{(2α)} x_k]^2`. -/
noncomputable def lobatto2DiscreteMomentumPlus (Ld : (Fin 2 → E) → ℝ)
    (W2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (ρ h : ℝ) (x : ℕ → Fin 2 → E) (k : ℕ) : E :=
  galerkinPartialGrad Ld (x k) 1 - ((ρ * h / 2) • rkcqRetarded W2 x k 1)

/-- Mechanical discrete Lagrangian for 2-stage Lobatto IIIC (eq. `(47)`):
`L_d(q_0, q_1) = (1 / (2h)) ‖q_1 - q_0‖^2 - (h / 2) U(q_0) - (h / 2) U(q_1)`. -/
noncomputable def lobatto2MechanicalDiscreteLagrangian (U : E → ℝ) (h : ℝ)
    (q : Fin 2 → E) : ℝ :=
  (1 / (2 * h)) * ‖q 1 - q 0‖ ^ 2 - (h / 2) * U (q 0) - (h / 2) * U (q 1)

/-- First-slot Riesz gradient of `lobatto2MechanicalDiscreteLagrangian`:
`D_1 L_d(q_0, q_1) = -(1 / h)(q_1 - q_0) - (h / 2) ∇U(q_0)` for `h ≠ 0`. -/
theorem galerkinPartialGrad_lobatto2Mechanical_zero {U : E → ℝ} {h : ℝ} (hh : h ≠ 0)
    (q : Fin 2 → E) (hU : DifferentiableAt ℝ U (q 0)) :
    galerkinPartialGrad (lobatto2MechanicalDiscreteLagrangian U h) q 0 =
      -(1 / h) • (q 1 - q 0) - (h / 2) • gradient U (q 0) := by
  have hnorm : HasGradientAt (fun x : E ↦ (1 / (2 * h)) * ‖q 1 - x‖ ^ 2)
      (-(1 / h) • (q 1 - q 0)) (q 0) := by
    have hsub : HasFDerivAt (fun x : E ↦ q 1 - x)
        (-ContinuousLinearMap.id ℝ E) (q 0) := by
      simpa using (hasFDerivAt_id (q 0)).const_sub (q 1)
    have hsq : HasGradientAt (fun x : E ↦ ‖q 1 - x‖ ^ 2)
        ((2 : ℝ) • ((-ContinuousLinearMap.id ℝ E).adjoint (q 1 - q 0))) (q 0) :=
      hasGradientAt_norm_sq_comp hsub
    have hadj : (-ContinuousLinearMap.id ℝ E).adjoint (q 1 - q 0) = -(q 1 - q 0) := by
      simp [ContinuousLinearMap.adjoint_id]
    rw [hadj] at hsq
    have hsmul := hasGradientAt_const_mul hsq (1 / (2 * h))
    have hcoeff : (1 / (2 * h)) • (2 : ℝ) • -(q 1 - q 0) = -(1 / h) • (q 1 - q 0) := by
      rw [smul_smul, smul_neg, ← neg_smul]
      congr 1
      field_simp [hh]
    rwa [hcoeff] at hsmul
  have hpot : HasGradientAt (fun x : E ↦ (h / 2) * U x)
      ((h / 2) • gradient U (q 0)) (q 0) :=
    hasGradientAt_const_mul (hU.hasGradientAt) (h / 2)
  have htot : HasGradientAt (fun x : E ↦ lobatto2MechanicalDiscreteLagrangian U h
      (Function.update q 0 x))
      (-(1 / h) • (q 1 - q 0) - (h / 2) • gradient U (q 0)) (q 0) := by
    have hsum : HasFDerivAt
        (fun x : E ↦ (1 / (2 * h)) * ‖q 1 - x‖ ^ 2 - (h / 2) * U x - (h / 2) * U (q 1))
        (toDual ℝ E (-(1 / h) • (q 1 - q 0) - (h / 2) • gradient U (q 0))) (q 0) := by
      rw [map_sub]
      exact (hnorm.sub hpot).sub_const ((h / 2) * U (q 1))
    exact HasFDerivAt.congr_of_eventuallyEq hsum
      (Eventually.of_forall fun x ↦ by simp [lobatto2MechanicalDiscreteLagrangian])
  exact htot.gradient

/-- Second-slot Riesz gradient of `lobatto2MechanicalDiscreteLagrangian`:
`D_2 L_d(q_0, q_1) = (1 / h)(q_1 - q_0) - (h / 2) ∇U(q_1)` for `h ≠ 0`. -/
theorem galerkinPartialGrad_lobatto2Mechanical_one {U : E → ℝ} {h : ℝ} (hh : h ≠ 0)
    (q : Fin 2 → E) (hU : DifferentiableAt ℝ U (q 1)) :
    galerkinPartialGrad (lobatto2MechanicalDiscreteLagrangian U h) q 1 =
      (1 / h) • (q 1 - q 0) - (h / 2) • gradient U (q 1) := by
  have hnorm : HasGradientAt (fun x : E ↦ (1 / (2 * h)) * ‖x - q 0‖ ^ 2)
      ((1 / h) • (q 1 - q 0)) (q 1) := by
    have hsub : HasFDerivAt (fun x : E ↦ x - q 0)
        (ContinuousLinearMap.id ℝ E) (q 1) :=
      (hasFDerivAt_id (q 1)).sub_const (q 0)
    have hsq : HasGradientAt (fun x : E ↦ ‖x - q 0‖ ^ 2)
        ((2 : ℝ) • ((ContinuousLinearMap.id ℝ E).adjoint (q 1 - q 0))) (q 1) :=
      hasGradientAt_norm_sq_comp hsub
    have hadj : (ContinuousLinearMap.id ℝ E).adjoint (q 1 - q 0) = q 1 - q 0 := by
      simp [ContinuousLinearMap.adjoint_id]
    rw [hadj] at hsq
    have hsmul := hasGradientAt_const_mul hsq (1 / (2 * h))
    have hcoeff : (1 / (2 * h)) • (2 : ℝ) • (q 1 - q 0) = (1 / h) • (q 1 - q 0) := by
      rw [smul_smul]
      congr 1
      field_simp [hh]
    rwa [hcoeff] at hsmul
  have hpot : HasGradientAt (fun x : E ↦ (h / 2) * U x)
      ((h / 2) • gradient U (q 1)) (q 1) :=
    hasGradientAt_const_mul (hU.hasGradientAt) (h / 2)
  have htot : HasGradientAt (fun x : E ↦ lobatto2MechanicalDiscreteLagrangian U h
      (Function.update q 1 x))
      ((1 / h) • (q 1 - q 0) - (h / 2) • gradient U (q 1)) (q 1) := by
    have hsum : HasFDerivAt
        (fun x : E ↦ (1 / (2 * h)) * ‖x - q 0‖ ^ 2 - (h / 2) * U (q 0) - (h / 2) * U x)
        (toDual ℝ E ((1 / h) • (q 1 - q 0) - (h / 2) • gradient U (q 1))) (q 1) := by
      rw [map_sub]
      exact (hnorm.sub_const ((h / 2) * U (q 0))).sub hpot
    exact HasFDerivAt.congr_of_eventuallyEq hsum
      (Eventually.of_forall fun x ↦ by simp [lobatto2MechanicalDiscreteLagrangian])
  exact htot.gradient

end HamiltonianAndLobatto2

/-! ### 2. Explicit 2-Stage Lobatto IIIC Weights at `α = 1 / 2` and `qp`-Map -/

/-- Explicit RKCQ convolution weight sequence `W_n^{(1)}` for 2-stage Lobatto IIIC at `α = 1 / 2`
(`2α = 1`, lines 723–730): `W_0 = [[1, 1], [-1, 1]]`, `W_1 = [[0, -2], [0, 0]]`, and `W_n = 0` for
`n ≥ 2`. -/
def lobatto2HalfDerivWeights : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![1, 1; -1, 1]
  | 1 => !![0, -2; 0, 0]
  | _ + 2 => 0

/-- For `z ≠ 1`, the RKCQ generating function `γ(z)` of 2-stage Lobatto IIIC equals
`W_0 + z W_1`, confirming that `W_0` and `W_1` are the sole nonzero coefficients of
`K^{(1)}(s) = s^{-1}` (`2α = 1`). -/
theorem rkcqGeneratingFun_lobattoIIIC2_eq {z : ℂ} (hz : z ≠ 1) :
    rkcqGeneratingFun lobattoIIIC2Tableau z =
      (lobatto2HalfDerivWeights 0).map Complex.ofRealHom +
        z • (lobatto2HalfDerivWeights 1).map Complex.ofRealHom := by
  rw [rkcqGeneratingFun_eq_sub_of_stifflyAccurate lobattoIIIC2Tableau
    lobattoIIIC2Tableau_stifflyAccurate.1 lobattoIIIC2Tableau_stifflyAccurate.2 hz]
  have hinv_c : lobattoIIIC2Tableau.complexMatrix⁻¹ =
      lobattoIIIC2Tableau.matrix⁻¹.map Complex.ofRealHom := by
    refine Matrix.inv_eq_right_inv ?_
    have hmap : lobattoIIIC2Tableau.complexMatrix =
        lobattoIIIC2Tableau.matrix.map Complex.ofRealHom := rfl
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ lobattoIIIC2Tableau_stifflyAccurate.1]
    simp
  rw [hinv_c, lobattoIIIC2Tableau_matrix_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobatto2HalfDerivWeights, ButcherTableau.complexWeights_apply,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- For `0 < R < 1` and `h > 0`, the Cauchy-integral RKCQ fractional-derivative weights
`rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h n` equal `(1 / h) • lobatto2HalfDerivWeights n`,
matching the explicit `W_0, W_1` matrices of Section 4.3 (lines 723–730). -/
theorem rkcqFracWeightReal_neg_one_lobattoIIIC2_eq {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hh : 0 < h) (n : ℕ) :
    rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h n = (1 / h) • lobatto2HalfDerivWeights n := by
  have hinf : ‖lobattoIIIC2Tableau.stabilityAtInfinity‖ < 1 := by
    rw [lobattoIIIC2Tableau_stabilityAtInfinity]
    norm_num
  rw [rkcqFracWeightReal_neg_one lobattoIIIC2Tableau lobattoIIIC2Tableau_stifflyAccurate.1
    lobattoIIIC2Tableau_isAStable hinf hR0 hR1 hh n]
  rcases n with _ | _ | n
  · simp only [↓reduceIte, lobattoIIIC2Tableau_matrix_inv, one_div]
    rfl
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, pow_zero, mul_one]
    have hM : lobattoIIIC2Tableau.matrix⁻¹ *
        Matrix.vecMulVec (fun _ ↦ 1) lobattoIIIC2Tableau.weights *
        lobattoIIIC2Tableau.matrix⁻¹ = !![(0 : ℝ), 2; 0, 0] := by
      rw [lobattoIIIC2Tableau_matrix_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
          lobattoIIIC2Tableau_weights_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue] <;> norm_num
    rw [hM, one_div]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lobatto2HalfDerivWeights]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, lobattoIIIC2Tableau_stabilityAtInfinity]
    rw [zero_pow (by omega), mul_zero, neg_zero, zero_smul, lobatto2HalfDerivWeights, smul_zero]

section Lobatto2HalfDeriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For `k ≥ 1` and continuous stage nodes (`x (k - 1) 1 = x k 0`), the 2-stage Lobatto IIIC
RKCQ fractional derivative `(1 / h) ∑_{n=0}^k W_n x_{k-n}` at `α = 1 / 2` evaluates to
`((x k 1 - x k 0) / h, (x k 1 - x k 0) / h)` (lines 731–735). -/
theorem lobatto2HalfDeriv_eq_of_pos (h : ℝ) (x : ℕ → Fin 2 → E) {k : ℕ} (hk : 1 ≤ k)
    (hcont : x (k - 1) 1 = x k 0) (i : Fin 2) :
    (1 / h) • rkcqRetarded lobatto2HalfDerivWeights x k i = (1 / h) • (x k 1 - x k 0) := by
  have hk2 : k + 1 = (k - 1) + 2 := by omega
  rw [rkcqRetarded_def, hk2, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : (∑ m ∈ Finset.range (k - 1), ∑ j : Fin 2,
      lobatto2HalfDerivWeights (m + 1 + 1) i j • x (k - (m + 1 + 1)) j) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp [lobatto2HalfDerivWeights]
  rw [htail, zero_add]
  have hk0 : k - 0 = k := Nat.sub_zero k
  have hk1 : k - (0 + 1) = k - 1 := rfl
  rw [hk0, hk1]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, lobatto2HalfDerivWeights, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_smul, zero_smul, neg_smul, add_zero, zero_add]
  · rw [hcont]; module
  · module

/-- **Discrete `qp`-formula (`\label{eq:mumentum}`, eq. `(51)`)**:
`p_k = (1 / h)(x_{k+1} - x_k) + (h / 2) ∇U(x_k) + (ρ / 2)(x_{k+1} - x_k)`,
`p_{k+1} = (1 / h)(x_{k+1} - x_k) - (h / 2) ∇U(x_{k+1}) - (ρ / 2)(x_{k+1} - x_k)`. -/
def IsLobatto2QPMap (U : E → ℝ) (ρ h : ℝ) (x₀ p₀ x₁ p₁ : E) : Prop :=
  p₀ = (1 / h) • (x₁ - x₀) + (h / 2) • gradient U x₀ + (ρ / 2) • (x₁ - x₀) ∧
    p₁ = (1 / h) • (x₁ - x₀) - (h / 2) • gradient U x₁ - (ρ / 2) • (x₁ - x₀)

/-- Explicit 1-step Lobatto IIIC FVI position-momentum update (eqs. `(52)`–`(53)`, lines 750–751):
`x_{k+1} = x_k + (2h / (2 + ρ h))(p_k - (h / 2) ∇U(x_k))`,
`p_{k+1} = ((2 - ρ h) / (2 + ρ h))(p_k - (h / 2) ∇U(x_k)) - (h / 2) ∇U(x_{k+1})`. -/
noncomputable def lobatto2FVIStep (U : E → ℝ) (ρ h : ℝ) (x₀ p₀ : E) : E × E :=
  let v₀ : E := p₀ - (h / 2) • gradient U x₀
  let x₁ : E := x₀ + (2 * h / (2 + ρ * h)) • v₀
  let p₁ : E := ((2 - ρ * h) / (2 + ρ * h)) • v₀ - (h / 2) • gradient U x₁
  (x₁, p₁)

/-- Equivalence between the implicit `qp`-formula `\label{eq:mumentum}` and the explicit 1-step
update `lobatto2FVIStep` whenever `h ≠ 0` and `2 + ρ h ≠ 0`. -/
theorem isLobatto2QPMap_iff_lobatto2FVIStep (U : E → ℝ) {ρ h : ℝ} (hh : h ≠ 0)
    (hden : 2 + ρ * h ≠ 0) (x₀ p₀ x₁ p₁ : E) :
    IsLobatto2QPMap U ρ h x₀ p₀ x₁ p₁ ↔ (x₁, p₁) = lobatto2FVIStep U ρ h x₀ p₀ := by
  have hden' : 2 + h * ρ ≠ 0 := by rwa [mul_comm]
  constructor
  · rintro ⟨hp₀, hp₁⟩
    have hv₀ : p₀ - (h / 2) • gradient U x₀ = ((2 + ρ * h) / (2 * h)) • (x₁ - x₀) := by
      have hlin : (1 / h) • (x₁ - x₀) + (h / 2) • gradient U x₀ + (ρ / 2) • (x₁ - x₀) -
          (h / 2) • gradient U x₀ = (1 / h + ρ / 2) • (x₁ - x₀) := by
        rw [add_smul]; abel
      rw [hp₀, hlin]
      congr 1; field_simp [hh]
    have hx₁ : x₁ = x₀ + (2 * h / (2 + ρ * h)) • (p₀ - (h / 2) • gradient U x₀) := by
      rw [hv₀, smul_smul]
      have h1 : 2 * h / (2 + ρ * h) * ((2 + ρ * h) / (2 * h)) = 1 := by
        field_simp [hh, hden, hden']
      rw [congrArg (fun c : ℝ ↦ c • (x₁ - x₀)) h1, one_smul, add_sub_cancel]
    have hp₁' : p₁ = ((2 - ρ * h) / (2 + ρ * h)) • (p₀ - (h / 2) • gradient U x₀) -
        (h / 2) • gradient U x₁ := by
      rw [hv₀, smul_smul, hp₁]
      have h2 : (2 - ρ * h) / (2 + ρ * h) * ((2 + ρ * h) / (2 * h)) = 1 / h - ρ / 2 := by
        field_simp [hh, hden, hden']
      rw [h2, sub_smul]
      abel
    simp only [lobatto2FVIStep, Prod.mk.injEq]
    rw [← hx₁]
    exact ⟨rfl, hp₁'⟩
  · intro heq
    simp only [lobatto2FVIStep, Prod.mk.injEq] at heq
    obtain ⟨hx₁, hp₁⟩ := heq
    have hdiff : x₁ - x₀ = (2 * h / (2 + ρ * h)) • (p₀ - (h / 2) • gradient U x₀) := by
      rw [hx₁, add_sub_cancel_left]
    let v₀ : E := p₀ - (h / 2) • gradient U x₀
    constructor
    · have h1 : (1 / h) * (2 * h / (2 + ρ * h)) + (ρ / 2) * (2 * h / (2 + ρ * h)) = 1 := by
        field_simp [hh, hden, hden']
      calc p₀ = v₀ + (h / 2) • gradient U x₀ := by
              dsimp only [v₀]; abel
        _ = (1 : ℝ) • v₀ + (h / 2) • gradient U x₀ := by rw [one_smul]
        _ = (1 / h) • (x₁ - x₀) + (h / 2) • gradient U x₀ + (ρ / 2) • (x₁ - x₀) := by
              rw [← congrArg (fun c : ℝ ↦ c • v₀) h1, hdiff, add_smul, smul_smul, smul_smul]; abel
    · have h2 : (1 / h) * (2 * h / (2 + ρ * h)) - (ρ / 2) * (2 * h / (2 + ρ * h)) =
          (2 - ρ * h) / (2 + ρ * h) := by
        field_simp [hh, hden, hden']
      calc p₁ = ((2 - ρ * h) / (2 + ρ * h)) • v₀ - (h / 2) • gradient U x₁ := by
              rw [hx₁]; exact hp₁
        _ = ((1 / h) * (2 * h / (2 + ρ * h)) - (ρ / 2) * (2 * h / (2 + ρ * h))) • v₀ -
              (h / 2) • gradient U x₁ := by rw [congrArg (fun c : ℝ ↦ c • v₀) h2]
        _ = (1 / h) • (x₁ - x₀) - (h / 2) • gradient U x₁ - (ρ / 2) • (x₁ - x₀) := by
              rw [hdiff, sub_smul, smul_smul, smul_smul]; abel

/-- **Bridge from Discrete Legendre Transform (45)–(46) to the `qp`-Map (51)**:
for `0 < R < 1`, `h > 0`, and either a continuous panel transition `x_{k-1}^2 = x_k^1` (`k ≥ 1`)
or vanishing initial position `x_0^1 = 0` (`k = 0`), the 2-stage Lobatto IIIC discrete momenta
`(p_k^-, p_{k+1}^+)` formed with `W2 = rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h` and
`lobatto2MechanicalDiscreteLagrangian U h` satisfy
`IsLobatto2QPMap U ρ h (x k 0) p_k^- (x k 1) p_{k+1}^+`. -/
theorem lobatto2DiscreteMomentum_eq_qpMap {U : E → ℝ} {ρ R h : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (x : ℕ → Fin 2 → E) (k : ℕ)
    (hU0 : DifferentiableAt ℝ U (x k 0)) (hU1 : DifferentiableAt ℝ U (x k 1))
    (hcont : (1 ≤ k ∧ x (k - 1) 1 = x k 0) ∨ (k = 0 ∧ x 0 0 = 0)) :
    let Ld := lobatto2MechanicalDiscreteLagrangian U h
    let W2 := rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h
    IsLobatto2QPMap U ρ h (x k 0) (lobatto2DiscreteMomentumMinus Ld W2 ρ h x k)
      (x k 1) (lobatto2DiscreteMomentumPlus Ld W2 ρ h x k) := by
  have hW_eq : rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h =
      fun n ↦ (1 / h) • lobatto2HalfDerivWeights n :=
    funext (rkcqFracWeightReal_neg_one_lobattoIIIC2_eq hR0 hR1 hh)
  have hrkcq : ∀ i : Fin 2,
      rkcqRetarded (rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h) x k i =
        (1 / h) • (x k 1 - x k 0) := by
    intro i
    have hscale :
        rkcqRetarded (rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h) x k i =
          (1 / h) • rkcqRetarded lobatto2HalfDerivWeights x k i := by
      rw [hW_eq]
      simp only [rkcqRetarded_def, Matrix.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]
    rw [hscale]
    rcases hcont with ⟨hk1, hc⟩ | ⟨rfl, hx00⟩
    · exact lobatto2HalfDeriv_eq_of_pos h x hk1 hc i
    · rw [rkcqRetarded_def, Finset.sum_range_one, Nat.sub_zero, Fin.sum_univ_two]
      fin_cases i
      · simp [lobatto2HalfDerivWeights, hx00]
      · simp [lobatto2HalfDerivWeights, sub_eq_neg_add]
  have hcoeff : (ρ * h / 2) * (1 / h) = ρ / 2 := by field_simp [hh.ne']
  constructor
  · simp only [lobatto2DiscreteMomentumMinus,
      galerkinPartialGrad_lobatto2Mechanical_zero hh.ne' (x k) hU0,
      hrkcq 0, smul_smul, hcoeff]
    module
  · simp only [lobatto2DiscreteMomentumPlus,
      galerkinPartialGrad_lobatto2Mechanical_one hh.ne' (x k) hU1,
      hrkcq 1, smul_smul, hcoeff]

/-- Explicit `lobatto2FVIStep` form of `lobatto2DiscreteMomentum_eq_qpMap` when `2 + ρ * h ≠ 0`. -/
theorem lobatto2DiscreteMomentum_fviStep_eq {U : E → ℝ} {ρ R h : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (hden : 2 + ρ * h ≠ 0)
    (x : ℕ → Fin 2 → E) (k : ℕ)
    (hU0 : DifferentiableAt ℝ U (x k 0)) (hU1 : DifferentiableAt ℝ U (x k 1))
    (hcont : (1 ≤ k ∧ x (k - 1) 1 = x k 0) ∨ (k = 0 ∧ x 0 0 = 0)) :
    let Ld := lobatto2MechanicalDiscreteLagrangian U h
    let W2 := rkcqFracWeightReal lobattoIIIC2Tableau (-1) R h
    (x k 1, lobatto2DiscreteMomentumPlus Ld W2 ρ h x k) =
      lobatto2FVIStep U ρ h (x k 0) (lobatto2DiscreteMomentumMinus Ld W2 ρ h x k) :=
  (isLobatto2QPMap_iff_lobatto2FVIStep U hh.ne' hden _ _ _ _).mp
    (lobatto2DiscreteMomentum_eq_qpMap hR0 hR1 hh x k hU0 hU1 hcont)

/-! ### 3. Theorem 4.3: Second-Order Local Truncation Error `O(h^3)` -/

omit [CompleteSpace E] in
/-- Exact rational remainder identity for the position update in eq. `(55)` (`\label{xnum}`):
`(2h / (2 + ρ h))(p - (h / 2) g) - (h p - (h^2 / 2)(g + ρ p)) =
 (ρ h^3 / (2 (2 + ρ h))) • (g + ρ p)`. -/
private lemma lobatto2_pos_algebraic_remainder {ρ h : ℝ} (hden : 2 + ρ * h ≠ 0) (p g : E) :
    (2 * h / (2 + ρ * h)) • (p - (h / 2) • g) -
        (h • p - (h ^ 2 / 2) • (g + ρ • p)) =
      (ρ * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p) := by
  have hden' : 2 + h * ρ ≠ 0 := by rwa [mul_comm]
  have hc1 : 2 * h / (2 + ρ * h) - h = -(ρ * h ^ 2 / (2 + ρ * h)) := by
    field_simp [hden, hden']; ring
  have hc2 : -(2 * h / (2 + ρ * h) * (h / 2)) + h ^ 2 / 2 =
      ρ * h ^ 3 / (2 * (2 + ρ * h)) := by
    field_simp [hden, hden']; ring
  have hc3 : -(ρ * h ^ 2 / (2 + ρ * h)) + (h ^ 2 / 2) * ρ =
      (ρ * h ^ 3 / (2 * (2 + ρ * h))) * ρ := by
    field_simp [hden, hden']; ring
  calc (2 * h / (2 + ρ * h)) • (p - (h / 2) • g) - (h • p - (h ^ 2 / 2) • (g + ρ • p))
      = (2 * h / (2 + ρ * h) - h) • p +
          (-(2 * h / (2 + ρ * h) * (h / 2)) + h ^ 2 / 2) • g +
          ((h ^ 2 / 2) * ρ) • p := by
        simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul, neg_smul]
        abel
    _ = (-(ρ * h ^ 2 / (2 + ρ * h)) + (h ^ 2 / 2) * ρ) • p +
          (ρ * h ^ 3 / (2 * (2 + ρ * h))) • g := by
        rw [hc1, hc2, add_smul]
        abel
    _ = (ρ * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p) := by
        rw [hc3, smul_add, smul_smul]
        abel

omit [CompleteSpace E] in
/-- Exact rational remainder identity for the momentum update in eq. `(56)` (`\label{pnum}`):
`((2 - ρ h)/(2 + ρ h))(p - (h / 2) g) - (h / 2) g -
 (p - h(g + ρ p) + (h^2 / 2)(ρ g + ρ^2 p)) = -(ρ^2 h^3 / (2(2 + ρ h))) • (g + ρ p)`. -/
private lemma lobatto2_mom_algebraic_remainder {ρ h : ℝ} (hden : 2 + ρ * h ≠ 0) (p g : E) :
    ((2 - ρ * h) / (2 + ρ * h)) • (p - (h / 2) • g) - (h / 2) • g -
        (p - h • (g + ρ • p) + (h ^ 2 / 2) • (ρ • g + ρ ^ 2 • p)) =
      -(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p) := by
  have hden' : 2 + h * ρ ≠ 0 := by rwa [mul_comm]
  have hc1 : (2 - ρ * h) / (2 + ρ * h) - 1 + h * ρ - (h ^ 2 / 2) * ρ ^ 2 =
      -(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) * ρ := by
    field_simp [hden, hden']; ring
  have hc2 : -((2 - ρ * h) / (2 + ρ * h) * (h / 2)) - h / 2 + h - (h ^ 2 / 2) * ρ =
      -(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) := by
    field_simp [hden, hden']; ring
  calc ((2 - ρ * h) / (2 + ρ * h)) • (p - (h / 2) • g) - (h / 2) • g -
          (p - h • (g + ρ • p) + (h ^ 2 / 2) • (ρ • g + ρ ^ 2 • p))
      = ((2 - ρ * h) / (2 + ρ * h) - 1 + h * ρ - (h ^ 2 / 2) * ρ ^ 2) • p +
          (-((2 - ρ * h) / (2 + ρ * h) * (h / 2)) - h / 2 + h - (h ^ 2 / 2) * ρ) • g := by
        simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul, neg_smul, one_smul]
        abel
    _ = -(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p) := by
        rw [hc1, hc2]
        simp only [smul_add, smul_smul, neg_smul]
        abel

/-- **Theorem 4.3 (Second-order accuracy of 2-stage Lobatto IIIC FVI, lines 743–774)**:
for `α = 1 / 2`, let `(x_ex, p_ex)` be a smooth (`C^3`) solution on `(0, ∞)` of the restricted
Hamiltonian system `\label{eq:xpart_frac_hamiltonian_sys}` with `C^3` potential `U` (so `∇U` is
`C^2`). Starting from `(x_ex(t), p_ex(t))` at any `t > 0`, the 1-step 2-stage Lobatto IIIC FVI
update `(x₁, p₁) = lobatto2FVIStep U ρ h (x_ex t) (p_ex t)` has `O(h^3)` local truncation error
in both position and momentum:
`‖x₁ - x_ex(t + h)‖ ≤ C_x h^3` and `‖p₁ - p_ex(t + h)‖ ≤ C_p h^3` for all `h ∈ (0, h₀]`. -/
theorem lobatto2FVI_local_error_order_three {U : E → ℝ} {ρ t : ℝ} (ht : 0 < t)
    (hU : ContDiff ℝ 3 U) {x_ex p_ex : ℝ → E}
    (hx : ContDiff ℝ 3 x_ex) (hp : ContDiff ℝ 3 p_ex)
    (hsol : IsRestrictedHamiltonianSolution U 2 (1 / 2) ρ x_ex p_ex) :
    ∃ h₀ > 0, ∃ Cx Cp : ℝ, ∀ h ∈ Set.Ioc 0 h₀,
      ‖(lobatto2FVIStep U ρ h (x_ex t) (p_ex t)).1 - x_ex (t + h)‖ ≤ Cx * h ^ 3 ∧
      ‖(lobatto2FVIStep U ρ h (x_ex t) (p_ex t)).2 - p_ex (t + h)‖ ≤ Cp * h ^ 3 := by
  have hsol_half :=
    (isRestrictedHamiltonianSolution_half_iff U ρ hx.continuous.continuousAt).mp hsol
  -- Step 1: Local Lipschitz neighborhood of `∇U` at `x_ex t` and admissible step size `h₀`.
  have hgradU_c2 : ContDiff ℝ 2 (gradient U) := by
    have hge : gradient U = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ U x) := rfl
    rw [hge]
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hU.fderiv_right (by norm_num))
  have hgradU_c1 : ContDiff ℝ 1 (gradient U) := hgradU_c2.of_le (by norm_num)
  let g : E := gradient U (x_ex t)
  let p : E := p_ex t
  let x : E := x_ex t
  obtain ⟨L_grad, U_lip, hU_lip_nhds, hL_grad⟩ := hgradU_c1.contDiffAt.exists_lipschitzOnWith
  obtain ⟨r_lip, hr_lip_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_lip_nhds
  let R_ball : ℝ := 2 * (‖p‖ + ‖g‖) + 1
  let h₀ : ℝ := min 1 (min (1 / (|ρ| + 1)) (r_lip / R_ball))
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hh₀_le_one : h₀ ≤ 1 := min_le_left _ _
  have hh₀_rho : |ρ| * h₀ ≤ 1 := by
    calc |ρ| * h₀ ≤ |ρ| * (1 / (|ρ| + 1)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (abs_nonneg _)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
  have hh₀_lip : h₀ * R_ball ≤ r_lip := by
    have hle : h₀ ≤ r_lip / R_ball := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (by positivity)).mp hle
  have hden_ge_one : ∀ h ∈ Set.Ioc 0 h₀, 1 ≤ 2 + ρ * h := by
    intro h hh
    have habs : |ρ * h| ≤ 1 := by
      rw [abs_mul, abs_of_pos hh.1]
      exact (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _)).trans hh₀_rho
    have hlow : -1 ≤ ρ * h := (abs_le.mp habs).1
    linarith
  -- Step 2: Taylor remainder bounds for `x_ex` and `p_ex` of order `2` on `[t, t + h₀]`.
  obtain ⟨Cx_tay, hCx_tay⟩ := exists_taylor_mean_remainder_bound (hx.contDiffOn (n := 3))
  obtain ⟨Cp_tay, hCp_tay⟩ := exists_taylor_mean_remainder_bound (hp.contDiffOn (n := 3))
  -- Step 3: Exact derivatives of `x_ex` and `p_ex` up to order `2`.
  have hdx1 : deriv x_ex t = p_ex t := (hsol_half t ht).1.deriv
  have hdp1_fn : ∀ s ∈ Ioi (0 : ℝ),
      deriv p_ex s = -gradient U (x_ex s) - ρ • p_ex s :=
    fun s hs ↦ (hsol_half s hs).2.deriv
  have hdx2 : iteratedDeriv 2 x_ex t = -gradient U (x_ex t) - ρ • p_ex t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv x_ex =ᶠ[𝓝 t] p_ex := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hsol_half s hs).1.deriv
    rw [hev.deriv_eq, hdp1_fn t ht]
  have hdp2 : iteratedDeriv 2 p_ex t =
      -(fderiv ℝ (gradient U) (x_ex t) (p_ex t)) +
        ρ • gradient U (x_ex t) + ρ ^ 2 • p_ex t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv p_ex =ᶠ[𝓝 t] fun s ↦ -gradient U (x_ex s) - ρ • p_ex s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hdp1_fn s hs
    rw [hev.deriv_eq]
    have hd_comp : HasDerivAt (fun s ↦ gradient U (x_ex s))
        (fderiv ℝ (gradient U) (x_ex t) (p_ex t)) t :=
      (hgradU_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
        t (hsol_half t ht).1
    have hd_tot : HasDerivAt (fun s ↦ -gradient U (x_ex s) - ρ • p_ex s)
        (-(fderiv ℝ (gradient U) (x_ex t) (p_ex t)) -
          ρ • (-gradient U (x_ex t) - ρ • p_ex t)) t :=
      hd_comp.neg.sub ((hsol_half t ht).2.const_smul ρ)
    rw [hd_tot.deriv, smul_sub, smul_neg, smul_smul, sq]
    abel
  -- Step 4: Order-1 Taylor remainder for `s ↦ gradient U (x + s • p)`.
  let φ : ℝ → E := fun s ↦ gradient U (x + s • p)
  have hφ_c2 : ContDiff ℝ 2 φ :=
    hgradU_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨Cφ_tay, hCφ_tay⟩ := exists_taylor_mean_remainder_bound (hφ_c2.contDiffOn (n := 2))
  -- Step 5: Explicit constants `Cx` and `Cp`.
  let C_x_alg : ℝ := |ρ| * ‖g + ρ • p‖ / 2
  let Cx : ℝ := C_x_alg + Cx_tay
  let C_p_alg : ℝ := ρ ^ 2 * ‖g + ρ • p‖ / 2
  let C_x_step2 : ℝ := ‖g + ρ • p‖ / 2 + C_x_alg
  let Cp : ℝ := C_p_alg + (L_grad : ℝ) * C_x_step2 / 2 + Cφ_tay / 2 + Cp_tay
  refine ⟨h₀, hh₀_pos, Cx, Cp, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ h₀ := hh.2
  have hh_le_one : h ≤ 1 := hh_le.trans hh₀_le_one
  have hden_one : 1 ≤ 2 + ρ * h := hden_ge_one h hh
  have hden_ne : 2 + ρ * h ≠ 0 := by linarith
  have hth_mem : t + h ∈ Icc t (t + h₀) := ⟨by linarith, by linarith⟩
  have h_uniq : UniqueDiffOn ℝ (Icc t (t + h₀)) := uniqueDiffOn_Icc (by linarith)
  have ht_mem : t ∈ Icc t (t + h₀) := left_mem_Icc.mpr (by linarith)
  -- Expand `taylorWithinEval x_ex 2` and `taylorWithinEval p_ex 2`.
  have htay_x : taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h) =
      x + h • p - (h ^ 2 / 2) • (g + ρ • p) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv h_uniq (hx.contDiffAt.of_le (by norm_num)) ht_mem,
      iteratedDerivWithin_eq_iteratedDeriv h_uniq (hx.contDiffAt.of_le (by norm_num)) ht_mem,
      iteratedDeriv_one, hdx1, hdx2]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_sub_cancel_left, pow_one,
      Nat.reduceAdd, Nat.factorial_one, smul_sub, smul_neg]
    norm_num [x, p, g]
    simp only [one_div, inv_mul_eq_div]
    abel
  have htay_p : taylorWithinEval p_ex 2 (Icc t (t + h₀)) t (t + h) =
      p - h • (g + ρ • p) +
        (h ^ 2 / 2) • (-(fderiv ℝ (gradient U) x p) + ρ • g + ρ ^ 2 • p) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv h_uniq (hp.contDiffAt.of_le (by norm_num)) ht_mem,
      iteratedDerivWithin_eq_iteratedDeriv h_uniq (hp.contDiffAt.of_le (by norm_num)) ht_mem,
      iteratedDeriv_one, (hsol_half t ht).2.deriv, hdp2]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_sub_cancel_left, pow_one,
      Nat.reduceAdd, Nat.factorial_one, smul_sub, smul_add, smul_smul, smul_neg]
    norm_num [x, p, g]
    simp only [one_div, inv_mul_eq_div]
    abel
  -- Position local error bound.
  have hx_alg_bound :
      ‖(lobatto2FVIStep U ρ h x p).1 -
        taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h)‖ ≤ C_x_alg * h ^ 3 := by
    rw [htay_x]
    have hsub_x : (lobatto2FVIStep U ρ h x p).1 - (x + h • p - (h ^ 2 / 2) • (g + ρ • p)) =
        (2 * h / (2 + ρ * h)) • (p - (h / 2) • g) - (h • p - (h ^ 2 / 2) • (g + ρ • p)) := by
      dsimp only [lobatto2FVIStep, g]; abel
    rw [hsub_x, lobatto2_pos_algebraic_remainder hden_ne p g, norm_smul, Real.norm_eq_abs,
      abs_div, abs_mul, abs_pow, abs_of_pos hh_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith : 0 < 2 + ρ * h)]
    have hdiv_le : |ρ| * h ^ 3 / (2 * (2 + ρ * h)) ≤ |ρ| * h ^ 3 / 2 := by
      gcongr
      linarith
    calc |ρ| * h ^ 3 / (2 * (2 + ρ * h)) * ‖g + ρ • p‖
        ≤ (|ρ| * h ^ 3 / 2) * ‖g + ρ • p‖ :=
          mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
      _ = C_x_alg * h ^ 3 := by dsimp only [C_x_alg]; ring
  have hx_tay_bound :
      ‖taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h) - x_ex (t + h)‖ ≤
        Cx_tay * h ^ 3 := by
    rw [norm_sub_rev]
    simpa using hCx_tay (t + h) hth_mem
  have hx_err : ‖(lobatto2FVIStep U ρ h x p).1 - x_ex (t + h)‖ ≤ Cx * h ^ 3 := by
    calc ‖(lobatto2FVIStep U ρ h x p).1 - x_ex (t + h)‖
        ≤ ‖(lobatto2FVIStep U ρ h x p).1 -
              taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h)‖ +
            ‖taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h) - x_ex (t + h)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C_x_alg * h ^ 3 + Cx_tay * h ^ 3 := add_le_add hx_alg_bound hx_tay_bound
      _ = Cx * h ^ 3 := by dsimp only [Cx]; ring
  -- Auxiliary `O(h^2)` bound on `‖(lobatto2FVIStep U ρ h x p).1 - (x + h • p)‖` and ball inclusion.
  have hx_step2 : ‖(lobatto2FVIStep U ρ h x p).1 - (x + h • p)‖ ≤ C_x_step2 * h ^ 2 := by
    have hdecomp : (lobatto2FVIStep U ρ h x p).1 - (x + h • p) =
        ((lobatto2FVIStep U ρ h x p).1 -
          taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h)) -
          (h ^ 2 / 2) • (g + ρ • p) := by
      rw [htay_x]; abel
    rw [hdecomp]
    calc ‖((lobatto2FVIStep U ρ h x p).1 -
            taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h)) -
            (h ^ 2 / 2) • (g + ρ • p)‖
        ≤ ‖(lobatto2FVIStep U ρ h x p).1 -
            taylorWithinEval x_ex 2 (Icc t (t + h₀)) t (t + h)‖ +
          ‖(h ^ 2 / 2) • (g + ρ • p)‖ := norm_sub_le _ _
      _ ≤ C_x_alg * h ^ 3 + (h ^ 2 / 2) * ‖g + ρ • p‖ := by
          refine add_le_add hx_alg_bound ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ C_x_alg * h ^ 2 + (h ^ 2 / 2) * ‖g + ρ • p‖ := by
          have hh32 : h ^ 3 ≤ h ^ 2 := by nlinarith
          have hCnn : 0 ≤ C_x_alg := by dsimp only [C_x_alg]; positivity
          gcongr
      _ = C_x_step2 * h ^ 2 := by dsimp only [C_x_step2]; ring
  have hx1_in_ball : (lobatto2FVIStep U ρ h x p).1 ∈ Metric.ball x r_lip := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [lobatto2FVIStep]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh_pos,
      abs_of_pos (by linarith : 0 < 2 + ρ * h)]
    have hcoeff_le : 2 * h / (2 + ρ * h) ≤ 2 * h := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hv_le : ‖p - (h / 2) • g‖ ≤ ‖p‖ + ‖g‖ := by
      calc ‖p - (h / 2) • g‖ ≤ ‖p‖ + ‖(h / 2) • g‖ := norm_sub_le _ _
        _ = ‖p‖ + (h / 2) * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ ‖p‖ + 1 * ‖g‖ := by gcongr; linarith
        _ = ‖p‖ + ‖g‖ := by ring
    calc 2 * h / (2 + ρ * h) * ‖p - (h / 2) • g‖
        ≤ (2 * h) * (‖p‖ + ‖g‖) := mul_le_mul hcoeff_le hv_le (norm_nonneg _) (by positivity)
      _ < h * R_ball := by dsimp only [R_ball]; nlinarith
      _ ≤ h₀ * R_ball := mul_le_mul_of_nonneg_right hh_le (by dsimp only [R_ball]; positivity)
      _ ≤ r_lip := hh₀_lip
  have hxh_in_ball : x + h • p ∈ Metric.ball x r_lip := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hh_pos]
    calc h * ‖p‖ < h * R_ball := by
          dsimp only [R_ball]; nlinarith [norm_nonneg p, norm_nonneg g]
      _ ≤ h₀ * R_ball := mul_le_mul_of_nonneg_right hh_le (by dsimp only [R_ball]; positivity)
      _ ≤ r_lip := hh₀_lip
  -- Momentum local error bound.
  have hgrad_diff1 : ‖gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p)‖ ≤
      (L_grad : ℝ) * C_x_step2 * h ^ 2 := by
    calc ‖gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p)‖
        ≤ (L_grad : ℝ) * ‖(lobatto2FVIStep U ρ h x p).1 - (x + h • p)‖ :=
          hL_grad.norm_sub_le (hball_sub hx1_in_ball) (hball_sub hxh_in_ball)
      _ ≤ (L_grad : ℝ) * (C_x_step2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hx_step2 (NNReal.coe_nonneg _)
      _ = (L_grad : ℝ) * C_x_step2 * h ^ 2 := by ring
  have hgrad_diff2 : ‖gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p‖ ≤
      Cφ_tay * h ^ 2 := by
    have h_uniq0 : UniqueDiffOn ℝ (Icc (0 : ℝ) h₀) := uniqueDiffOn_Icc hh₀_pos
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) h₀ := left_mem_Icc.mpr hh₀_pos.le
    have hdφ0 : deriv φ 0 = fderiv ℝ (gradient U) x p := by
      have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • p) p 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
      have hd := (hgradU_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
        0 hline
      have h := hd.deriv
      rwa [zero_smul, add_zero] at h
    have htay_φ : taylorWithinEval φ 1 (Icc 0 h₀) 0 h =
        g + h • fderiv ℝ (gradient U) x p := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval,
        iteratedDerivWithin_eq_iteratedDeriv h_uniq0 (hφ_c2.contDiffAt.of_le (by norm_num)) h0_mem,
        iteratedDeriv_one, hdφ0]
      simp [φ, g, x]
    have hb := hCφ_tay h ⟨hh_pos.le, hh_le⟩
    rw [htay_φ] at hb
    simpa [φ, Nat.factorial, sub_sub] using hb
  have hp_alg_bound :
      ‖(lobatto2FVIStep U ρ h x p).2 -
        taylorWithinEval p_ex 2 (Icc t (t + h₀)) t (t + h)‖ ≤
        (C_p_alg + (L_grad : ℝ) * C_x_step2 / 2 + Cφ_tay / 2) * h ^ 3 := by
    rw [htay_p]
    have hsplit_p : (lobatto2FVIStep U ρ h x p).2 -
        (p - h • (g + ρ • p) +
          (h ^ 2 / 2) • (-(fderiv ℝ (gradient U) x p) + ρ • g + ρ ^ 2 • p)) =
        (((2 - ρ * h) / (2 + ρ * h)) • (p - (h / 2) • g) - (h / 2) • g -
          (p - h • (g + ρ • p) + (h ^ 2 / 2) • (ρ • g + ρ ^ 2 • p))) -
          (h / 2) • (gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p)) -
          (h / 2) • (gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p) := by
      dsimp only [lobatto2FVIStep, g]
      have hh2 : (h / 2) * h = h ^ 2 / 2 := by ring
      simp only [smul_sub, smul_add, smul_smul, smul_neg, hh2]
      abel
    rw [hsplit_p, lobatto2_mom_algebraic_remainder hden_ne p g]
    have hterm1 : ‖-(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p)‖ ≤ C_p_alg * h ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_pow, sq_abs, abs_pow,
        abs_of_pos hh_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : 0 < 2 + ρ * h)]
      have hdiv_le : ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h)) ≤ ρ ^ 2 * h ^ 3 / 2 := by
        gcongr; linarith
      calc ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h)) * ‖g + ρ • p‖
          ≤ (ρ ^ 2 * h ^ 3 / 2) * ‖g + ρ • p‖ :=
            mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
        _ = C_p_alg * h ^ 3 := by dsimp only [C_p_alg]; ring
    have hterm2 : ‖(h / 2) • (gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p))‖ ≤
        ((L_grad : ℝ) * C_x_step2 / 2) * h ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (h / 2) * ‖gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p)‖
          ≤ (h / 2) * ((L_grad : ℝ) * C_x_step2 * h ^ 2) :=
            mul_le_mul_of_nonneg_left hgrad_diff1 (by positivity)
        _ = ((L_grad : ℝ) * C_x_step2 / 2) * h ^ 3 := by ring
    have hterm3 : ‖(h / 2) • (gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p)‖ ≤
        (Cφ_tay / 2) * h ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (h / 2) * ‖gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p‖
          ≤ (h / 2) * (Cφ_tay * h ^ 2) :=
            mul_le_mul_of_nonneg_left hgrad_diff2 (by positivity)
        _ = (Cφ_tay / 2) * h ^ 3 := by ring
    calc ‖-(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p) -
            (h / 2) • (gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p)) -
            (h / 2) • (gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p)‖
        ≤ ‖-(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p) -
              (h / 2) • (gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p))‖ +
            ‖(h / 2) • (gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p)‖ :=
          norm_sub_le _ _
      _ ≤ ‖-(ρ ^ 2 * h ^ 3 / (2 * (2 + ρ * h))) • (g + ρ • p)‖ +
            ‖(h / 2) • (gradient U (lobatto2FVIStep U ρ h x p).1 - gradient U (x + h • p))‖ +
            ‖(h / 2) • (gradient U (x + h • p) - g - h • fderiv ℝ (gradient U) x p)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ C_p_alg * h ^ 3 + ((L_grad : ℝ) * C_x_step2 / 2) * h ^ 3 + (Cφ_tay / 2) * h ^ 3 :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = (C_p_alg + (L_grad : ℝ) * C_x_step2 / 2 + Cφ_tay / 2) * h ^ 3 := by ring
  have hp_tay_bound :
      ‖taylorWithinEval p_ex 2 (Icc t (t + h₀)) t (t + h) - p_ex (t + h)‖ ≤
        Cp_tay * h ^ 3 := by
    rw [norm_sub_rev]
    simpa using hCp_tay (t + h) hth_mem
  have hp_err : ‖(lobatto2FVIStep U ρ h x p).2 - p_ex (t + h)‖ ≤ Cp * h ^ 3 := by
    calc ‖(lobatto2FVIStep U ρ h x p).2 - p_ex (t + h)‖
        ≤ ‖(lobatto2FVIStep U ρ h x p).2 -
              taylorWithinEval p_ex 2 (Icc t (t + h₀)) t (t + h)‖ +
            ‖taylorWithinEval p_ex 2 (Icc t (t + h₀)) t (t + h) - p_ex (t + h)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (C_p_alg + (L_grad : ℝ) * C_x_step2 / 2 + Cφ_tay / 2) * h ^ 3 +
            Cp_tay * h ^ 3 :=
          add_le_add hp_alg_bound hp_tay_bound
      _ = Cp * h ^ 3 := by dsimp only [Cp]; ring
  exact ⟨hx_err, hp_err⟩

end Lobatto2HalfDeriv

/-- **Non-vacuity witness for Theorem 4.3 (`lobatto2FVI_local_error_order_three`)**:
on `E = ℝ` with the harmonic potential `U(q) = q^2 / 2`, damping `ρ = 2`, and `t = 1`, the pair
`x_ex(s) = e^{-s}`, `p_ex(s) = -e^{-s}` solves the restricted Hamiltonian system
`IsRestrictedHamiltonianSolution U 2 (1 / 2) 2 x_ex p_ex` identically (`-q - 2 p = p'`), satisfies
all `C^3` regularity and non-degeneracy conditions, and exhibits `O(h^3)` local truncation error
for `lobatto2FVIStep`. -/
theorem exists_lobatto2FVI_local_error_witness :
    ∃ (U : ℝ → ℝ) (ρ t : ℝ) (x_ex p_ex : ℝ → ℝ),
      0 < t ∧ ρ ≠ 0 ∧ U (x_ex t) ≠ 0 ∧ x_ex t ≠ 0 ∧ p_ex t ≠ 0 ∧
        ContDiff ℝ 3 U ∧ ContDiff ℝ 3 x_ex ∧ ContDiff ℝ 3 p_ex ∧
        IsRestrictedHamiltonianSolution U 2 (1 / 2) ρ x_ex p_ex ∧
        ∃ h₀ > 0, ∃ Cx Cp : ℝ, ∀ h ∈ Set.Ioc 0 h₀,
          ‖(lobatto2FVIStep U ρ h (x_ex t) (p_ex t)).1 - x_ex (t + h)‖ ≤ Cx * h ^ 3 ∧
          ‖(lobatto2FVIStep U ρ h (x_ex t) (p_ex t)).2 - p_ex (t + h)‖ ≤ Cp * h ^ 3 := by
  let U : ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * q ^ 2
  let x_ex : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let p_ex : ℝ → ℝ := fun s ↦ -Real.exp (-s)
  have hU : ContDiff ℝ 3 U := contDiff_const.mul (contDiff_id.pow 2)
  have hx_ex : ContDiff ℝ 3 x_ex := Real.contDiff_exp.comp contDiff_neg
  have hp_ex : ContDiff ℝ 3 p_ex := (Real.contDiff_exp.comp contDiff_neg).neg
  have hgradU : ∀ q : ℝ, gradient U q = q := fun q ↦ by
    apply ext_inner_right ℝ
    intro w
    have hd : HasDerivAt U q q := by
      convert (hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ) using 1
      norm_num; ring
    rw [gradient, InnerProductSpace.toDual_symm_apply, hd.hasFDerivAt.fderiv]
    simp
  have hsol : IsRestrictedHamiltonianSolution U 2 (1 / 2) 2 x_ex p_ex := by
    refine (isRestrictedHamiltonianSolution_half_iff U 2 hx_ex.continuous.continuousAt).mpr ?_
    intro s _
    refine ⟨?_, ?_⟩
    · exact (((hasDerivAt_id' s).neg).exp).congr_deriv (by simp [p_ex])
    · exact ((((hasDerivAt_id' s).neg).exp).neg).congr_deriv (by
        rw [hgradU]; simp [x_ex, p_ex]; ring)
  refine ⟨U, 2, 1, x_ex, p_ex, by norm_num, by norm_num, ?_, Real.exp_ne_zero (-1),
    neg_ne_zero.mpr (Real.exp_ne_zero (-1)), hU, hx_ex, hp_ex, hsol,
    lobatto2FVI_local_error_order_three (by norm_num) hU hx_ex hp_ex hsol⟩
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.exp_ne_zero (-1)))

/-! ### 4. Coupled Oscillator Dissipation and Bagley–Torvik Exact Solution (Section 4.4) -/

/-- Conservative Lagrangian of the bidimensional coupled damped oscillator
(`\label{eq:damped-oscillator}`, line 785):
`L(x, v) = (1 / 2)(v₁^2 + v₂^2) - (1 / 2)(η₁ x₁^2 + η₂ x₂^2)`. -/
noncomputable def coupledOscillatorLagrangian (η₁ η₂ : ℝ) (x v : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (v 0 ^ 2 + v 1 ^ 2) - (1 / 2) * (η₁ * x 0 ^ 2 + η₂ * x 1 ^ 2)

/-- Isotropic potential `U(x) = (η / 2) ‖x‖^2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coupledOscillatorPotential (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (η / 2) * ‖x‖ ^ 2

/-- Hamiltonian energy `H(x, p) = (1 / 2) ‖p‖^2 + (η / 2) ‖x‖^2` (line 787). -/
noncomputable def coupledOscillatorHamiltonian (η : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ‖p‖ ^ 2 + (η / 2) * ‖x‖ ^ 2

/-- Along any solution of the restricted Hamiltonian system `\label{eq:xpart_frac_hamiltonian_sys}`
with `α = 1 / 2` and isotropic potential `U(x) = (η / 2) ‖x‖^2`, the energy satisfies
`d/dt H(x(t), p(t)) = -ρ ‖p(t)‖^2 ≤ 0` for `ρ ≥ 0` (Figure 1, lines 794–803). -/
theorem hasDerivAt_coupledOscillatorHamiltonian {η ρ t : ℝ} (ht : 0 < t)
    {x p : ℝ → EuclideanSpace ℝ (Fin 2)} (hx0 : ContinuousAt x 0)
    (hsol : IsRestrictedHamiltonianSolution (coupledOscillatorPotential η) 2 (1 / 2) ρ x p) :
    HasDerivAt (fun s ↦ coupledOscillatorHamiltonian η (x s) (p s)) (-ρ * ‖p t‖ ^ 2) t := by
  have hsol_half := (isRestrictedHamiltonianSolution_half_iff
    (coupledOscillatorPotential η) ρ hx0).mp hsol
  obtain ⟨hx, hp⟩ := hsol_half t ht
  have hgradU : gradient (coupledOscillatorPotential η) (x t) = η • x t := by
    have hsq : HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q‖ ^ 2)
        ((2 : ℝ) • x t) (x t) := by
      simpa [ContinuousLinearMap.adjoint_id] using hasGradientAt_norm_sq_comp (hasFDerivAt_id (x t))
    have hpot : HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (η / 2) * ‖q‖ ^ 2)
        ((η / 2) • ((2 : ℝ) • x t)) (x t) := hasGradientAt_const_mul hsq (η / 2)
    have hgrad_eq : gradient (coupledOscillatorPotential η) (x t) =
        (η / 2) • ((2 : ℝ) • x t) := hpot.gradient
    rw [hgrad_eq, smul_smul]
    congr 1; ring
  have hd_p : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖p s‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪p t, -gradient (coupledOscillatorPotential η) (x t) - ρ • p t⟫_ℝ)) t :=
    (hp.norm_sq).const_mul (1 / 2 : ℝ)
  have hd_x : HasDerivAt (fun s ↦ (η / 2 : ℝ) * ‖x s‖ ^ 2)
      ((η / 2 : ℝ) * (2 * ⟪x t, p t⟫_ℝ)) t :=
    (hx.norm_sq).const_mul (η / 2 : ℝ)
  refine (hd_p.add hd_x).congr_deriv ?_
  rw [hgradU, inner_sub_right, inner_neg_right, inner_smul_right, inner_smul_right,
    real_inner_comm (x t) (p t), real_inner_self_eq_norm_sq]
  ring

/-- Fractional Bagley–Torvik initial value problem (`\label{eq:Torfik}`, eq. `(56)`, line 820):
`x''(t) + ρ D_-^{(2α)} x(t) + x(t) = f(t)` for `t > 0` with `x(0) = x'(0) = 0` and ceiling
`n - 1 ≤ 2α < n`. -/
def IsBagleyTorvikSolution (n : ℕ) (ρ α : ℝ) (f x : ℝ → ℝ) : Prop :=
  x 0 = 0 ∧ deriv x 0 = 0 ∧
    ∀ t : ℝ, 0 < t → iteratedDeriv 2 x t + ρ * leftFracDeriv n (2 * α) x t + x t = f t

/-- Forcing term `f(t) = t^3 + 6t + (3.2 / Γ(1 / 2)) t^{5 / 2}` of the Bagley–Torvik benchmark
(`ρ = 1`, `2α = 1 / 2`, line 822). -/
noncomputable def bagleyTorvikForcing (t : ℝ) : ℝ :=
  t ^ 3 + 6 * t + (3.2 / Real.Gamma (1 / 2)) * t ^ ((5 : ℝ) / 2)

/-- **Exact cubic analytical solution of the fractional Bagley–Torvik equation (`\label{eq:Torfik}`,
line 822)**: for `ρ = 1` and `α = 1 / 4` (`2α = 1 / 2`, ceiling `n = 1`), `x(t) = t^3` solves
`x''(t) + D_-^{(1/2)} x(t) + x(t) = t^3 + 6t + 3.2 t^{2.5} / Γ(0.5)` with `x(0) = x'(0) = 0`. -/
theorem bagleyTorvik_exact_cubic :
    IsBagleyTorvikSolution 1 1 (1 / 4) bagleyTorvikForcing (fun t : ℝ ↦ t ^ 3) := by
  refine ⟨by norm_num, by simp, fun t ht ↦ ?_⟩
  -- Second derivative `(t^3)'' = 6t`.
  have hd1_fn : deriv (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ 3 * s ^ 2 := by
    ext s
    simp
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3) t = 6 * t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fn]
    have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul 3
    rw [hd.deriv]
    norm_num
    ring
  -- Half-derivative `D_-^{(1/2)} (t^3) = (3.2 / Γ(1 / 2)) t^{5 / 2}`.
  have h2a : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
  let c : ℝ := (Real.Gamma (1 / 2) * Real.Gamma 4 / Real.Gamma (9 / 2)) / Real.Gamma (1 / 2)
  have hint_eq : ∀ y ∈ Ioi (0 : ℝ),
      leftFracIntegral (1 - 1 / 2) (fun s : ℝ ↦ s ^ 3) y = c * y ^ ((7 : ℝ) / 2) := by
    intro y hy
    have hy_pos : 0 < y := hy
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, leftFracIntegral_of_ne_zero (by norm_num)]
    have hrpow_eq : riemannLiouvilleIntegral (1 / 2) 0 (fun s : ℝ ↦ s ^ 3) y =
        riemannLiouvilleIntegral (1 / 2) 0 (fun s : ℝ ↦ (s - 0) ^ (3 : ℝ)) y := by
      refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      simp
    rw [hrpow_eq, riemannLiouvilleIntegral_sub_rpow (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 3) hy_pos]
    have ha1 : (3 : ℝ) + 1 = 4 := by norm_num
    have ha2 : (1 : ℝ) / 2 + 3 + 1 = 9 / 2 := by norm_num
    have ha3 : (1 : ℝ) / 2 + 3 = 7 / 2 := by norm_num
    have hG12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [ha1, ha2, ha3, sub_zero]
    dsimp only [c]
    field_simp [hG12]
  have hfrac : leftFracDeriv 1 (1 / 2) (fun s : ℝ ↦ s ^ 3) t =
      (3.2 / Real.Gamma (1 / 2)) * t ^ ((5 : ℝ) / 2) := by
    rw [leftFracDeriv_def, riemannLiouvilleDerivOrder_def, Nat.cast_one]
    have hev : leftFracIntegral (1 - 1 / 2) (fun s : ℝ ↦ s ^ 3) =ᶠ[𝓝 t]
        fun y : ℝ ↦ c * y ^ ((7 : ℝ) / 2) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact hint_eq y hy
    have hev' : riemannLiouvilleIntegral (1 - 1 / 2) 0 (fun s : ℝ ↦ s ^ 3) =ᶠ[𝓝 t]
        fun y : ℝ ↦ c * y ^ ((7 : ℝ) / 2) := by
      filter_upwards [hev] with y hy
      have h12 : (1 : ℝ) - 1 / 2 ≠ 0 := by norm_num
      rwa [leftFracIntegral_of_ne_zero h12] at hy
    rw [iteratedDeriv_one, hev'.deriv_eq]
    have hd_rpow : HasDerivAt (fun y : ℝ ↦ c * y ^ ((7 : ℝ) / 2))
        (c * (1 * ((7 : ℝ) / 2) * t ^ ((7 : ℝ) / 2 - 1))) t :=
      ((hasDerivAt_id' t).rpow_const (p := (7 : ℝ) / 2) (Or.inl ht.ne')).const_mul c
    rw [hd_rpow.deriv]
    have h52 : (7 : ℝ) / 2 - 1 = 5 / 2 := by norm_num
    rw [h52]
    have hG12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG4 : Real.Gamma 4 = 6 := by
      have g4 : Real.Gamma 4 = 3 * Real.Gamma 3 := by
        have h := Real.Gamma_add_one (s := (3 : ℝ)) (by norm_num)
        rw [show (3 : ℝ) + 1 = 4 by norm_num] at h; exact h
      have g3 : Real.Gamma 3 = 2 * Real.Gamma 2 := by
        have h := Real.Gamma_add_one (s := (2 : ℝ)) (by norm_num)
        rw [show (2 : ℝ) + 1 = 3 by norm_num] at h; exact h
      have g2 : Real.Gamma 2 = 1 * Real.Gamma 1 := by
        have h := Real.Gamma_add_one (s := (1 : ℝ)) (by norm_num)
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h; exact h
      rw [g4, g3, g2, Real.Gamma_one]
      ring
    have hG92 : Real.Gamma (9 / 2) = (105 / 16) * Real.Gamma (1 / 2) := by
      have g9 : Real.Gamma (9 / 2) = (7 / 2) * Real.Gamma (7 / 2) := by
        have := Real.Gamma_add_one (s := (7 : ℝ) / 2) (by norm_num)
        convert this using 2; norm_num
      have g7 : Real.Gamma (7 / 2) = (5 / 2) * Real.Gamma (5 / 2) := by
        have := Real.Gamma_add_one (s := (5 : ℝ) / 2) (by norm_num)
        convert this using 2; norm_num
      have g5 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
        have := Real.Gamma_add_one (s := (3 : ℝ) / 2) (by norm_num)
        convert this using 2; norm_num
      have g3 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
        have h := Real.Gamma_add_one (s := (1 : ℝ) / 2) (by norm_num)
        rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num] at h
        exact h
      rw [g9, g7, g5, g3]
      ring
    have hc_val : c * (1 * ((7 : ℝ) / 2)) = 3.2 / Real.Gamma (1 / 2) := by
      dsimp only [c]
      rw [hG4, hG92]
      field_simp [hG12]
      norm_num
    rw [← mul_assoc, hc_val]
  rw [hd2, h2a, hfrac, one_mul, bagleyTorvikForcing]
  ring

/-! ### 5. Implicit Midpoint Generating Function, MIDCQ, and Algorithm 3 (Section 4.5) -/

/-- **Implicit midpoint RKCQ generating function (`\label{sec:gauss}`, eq. `(57)`, line 853)**:
for `z ≠ 1` and `z ≠ -1`, `γ_mid(z) = 2(1 - z) / (1 + z)`, coinciding with the generating
function of the trapezoidal rule. -/
theorem rkcqGeneratingFun_implicitMidpoint_eq {z : ℂ} (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    rkcqGeneratingFun implicitMidpointTableau z 0 0 = 2 * (1 - z) / (1 + z) := by
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1pz : (1 : ℂ) + z ≠ 0 := by
    intro h0; apply hzm1; linear_combination h0
  have hpencil : rkcqGeneratingPencil implicitMidpointTableau z =
      !![(1 + z) / (2 * (1 - z))] := by
    ext i j; fin_cases i; fin_cases j
    simp only [rkcqGeneratingPencil_def, Matrix.add_apply, ButcherTableau.complexMatrix_apply,
      implicitMidpointTableau_matrix_apply, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Matrix.smul_apply, Matrix.vecMulVec_apply,
      ButcherTableau.complexWeights_apply, implicitMidpointTableau_weights_apply, smul_eq_mul,
      mul_one, Matrix.of_apply, Matrix.cons_val_fin_one]
    field_simp [h1z]
    ring
  have hinv : (rkcqGeneratingPencil implicitMidpointTableau z)⁻¹ =
      !![2 * (1 - z) / (1 + z)] := by
    rw [hpencil]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    exact (div_mul_div_cancel₀ (mul_ne_zero two_ne_zero h1z)).trans (div_self h1pz)
  rw [rkcqGeneratingFun_def, hinv]
  rfl

section MIDCQSection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Modified Midpoint Convolution Quadrature (MIDCQ) operator (eq. `(58)`, line 856)**:
`(𝒟_-^α f)_k^{mid} = ∑_{j=0}^k w_{k-j}^{(α)} ((f_j + f_{j+1}) / 2)`. -/
noncomputable def midcqOp (w : ℕ → ℝ) (f : ℕ → E) (k : ℕ) : E :=
  ∑ j ∈ Finset.range (k + 1), w (k - j) • ((1 / 2 : ℝ) • (f j + f (j + 1)))

omit [CompleteSpace E] in
/-- Unfolding lemma for `midcqOp`. -/
theorem midcqOp_def (w : ℕ → ℝ) (f : ℕ → E) (k : ℕ) :
    midcqOp w f k =
      ∑ j ∈ Finset.range (k + 1), w (k - j) • ((1 / 2 : ℝ) • (f j + f (j + 1))) := rfl

omit [CompleteSpace E] in
/-- Discrete asymmetric summation by parts for `midcqOp`:
`∑_{k=0}^{N-1} ⟨g_k, (𝒟_-^{(2α)} x)_k^{mid}⟩ =
 ∑_{j=0}^{N-1} ⟨∑_{k=j}^{N-1} w_{k-j} g_k, (x_j + x_{j+1}) / 2⟩`. -/
theorem midcqOp_asymmetric_ibp (w : ℕ → ℝ) (N : ℕ) (f g : ℕ → E) :
    (∑ k ∈ Finset.range N, ⟪g k, midcqOp w f k⟫_ℝ) =
      ∑ j ∈ Finset.range N,
        ⟪∑ k ∈ Finset.Ico j N, w (k - j) • g k, (1 / 2 : ℝ) • (f j + f (j + 1))⟫_ℝ := by
  have hL : (∑ k ∈ Finset.range N, ⟪g k, midcqOp w f k⟫_ℝ) =
      ∑ kj ∈ (Finset.range N).sigma (fun k ↦ Finset.range (k + 1)),
        w (kj.1 - kj.2) * ⟪g kj.1, (1 / 2 : ℝ) • (f kj.2 + f (kj.2 + 1))⟫_ℝ := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [midcqOp_def, inner_sum, real_inner_smul_right]
  have hR : (∑ j ∈ Finset.range N,
        ⟪∑ k ∈ Finset.Ico j N, w (k - j) • g k, (1 / 2 : ℝ) • (f j + f (j + 1))⟫_ℝ) =
      ∑ jk ∈ (Finset.range N).sigma (fun j ↦ Finset.Ico j N),
        w (jk.2 - jk.1) * ⟪g jk.2, (1 / 2 : ℝ) • (f jk.1 + f (jk.1 + 1))⟫_ℝ := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sum_inner, real_inner_smul_left]
  rw [hL, hR]
  refine Finset.sum_bij (fun kj _ ↦ ⟨kj.2, kj.1⟩) ?_ ?_ ?_ ?_
  · intro kj hkj
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hkj ⊢
    omega
  · intro kj₁ _ kj₂ _ heq
    have h1' : kj₁.2 = kj₂.2 := congrArg Sigma.fst heq
    have h2' : kj₁.1 = kj₂.1 := congrArg Sigma.snd heq
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  · intro jk hjk
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hjk
    refine ⟨⟨jk.2, jk.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext rfl HEq.rfl
  · intro _ _
    rfl

/-- **Algorithm 3 (`\label{alg:FractionalAlgorithm2}`, lines 858–877)**:
FVI with MIDCQ stepping equations for `(x_0, x_1, ..., x_N)` given initial data `(x_0, p_0)`:
1. `p_0 = -D_1 L_d(x_0, x_1) + ρ h w_0 ((x_1 - x_0) / 2)`,
2. `0 = D_2 L_d(x_{k-1}, x_k) + D_1 L_d(x_k, x_{k+1}) -
        ρ h ((𝒟_-^{(2α)} x)_k^{mid} + (𝒟_-^{(2α)} x)_{k-1}^{mid})` for `k = 1, ..., N - 1`. -/
def IsAlgorithm3Step (Ld : (Fin 2 → E) → ℝ) (w : ℕ → ℝ) (ρ h : ℝ)
    (N : ℕ) (p₀ : E) (x : ℕ → E) : Prop :=
  p₀ = -galerkinPartialGrad Ld ![x 0, x 1] 0 +
      (ρ * h * w 0) • ((1 / 2 : ℝ) • (x 1 - x 0)) ∧
    ∀ k ∈ Finset.Ico 1 N,
      galerkinPartialGrad Ld ![x (k - 1), x k] 1 +
        galerkinPartialGrad Ld ![x k, x (k + 1)] 0 -
        (ρ * h) • (midcqOp w x k + midcqOp w x (k - 1)) = 0

/-- Unfolding lemma for `IsAlgorithm3Step`. -/
theorem isAlgorithm3Step_def (Ld : (Fin 2 → E) → ℝ) (w : ℕ → ℝ) (ρ h : ℝ)
    (N : ℕ) (p₀ : E) (x : ℕ → E) :
    IsAlgorithm3Step Ld w ρ h N p₀ x =
      (p₀ = -galerkinPartialGrad Ld ![x 0, x 1] 0 +
          (ρ * h * w 0) • ((1 / 2 : ℝ) • (x 1 - x 0)) ∧
        ∀ k ∈ Finset.Ico 1 N,
          galerkinPartialGrad Ld ![x (k - 1), x k] 1 +
            galerkinPartialGrad Ld ![x k, x (k + 1)] 0 -
            (ρ * h) • (midcqOp w x k + midcqOp w x (k - 1)) = 0) := rfl

end MIDCQSection

end

end Papers.arxiv_2510_11082
