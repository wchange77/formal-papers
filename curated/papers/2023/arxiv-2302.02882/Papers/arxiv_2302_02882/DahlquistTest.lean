module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Chouchoulis, Jochen Schütz,
   "Jacobian-free implicit MDRK methods for stiff systems of ODEs", arXiv:2302.02882 (v1),
   https://arxiv.org/abs/2302.02882v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02882.ApproximateTaylor
public import Papers.arxiv_2302_02882.ButcherTableaux
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.Module

/-!
# Recursive Derivative Dependency Operators and the `ε`-Scaled Dahlquist Test Equation

This module formalizes the opening Direct derivative-operator analysis of Section 4
(`sec_DerSol.tex`, lines 1–35) and Subsection 4.1 (*"`ε`-scaled Dahlquist test equation"*,
`sec_DerSol.tex`, lines 37–59) of Chouchoulis and Schütz (`arXiv:2302.02882v1`):

1. **Recursive derivative dependency operators, Example 2 (Part 1), and Direct chain rule**
   ( – ): recursive operator unfolding
   `evalDerOperators`, Exact-Jacobian Faà di Bruno operators `ejPsi2`, `ejPsi3`, `ejPsi4` and their
   agreement with `ODE.autonomousJet`, recursive operator `recPsi`, Example 2 (Part 1) single-stage
   Taylor-3 residual `implicitTaylor3DirectResidual` and equivalence with
   `implicitTaylorTableau 3`, and the recursive Jacobian chain rule `fderiv_comp_jet_tuple` /
   `fderiv_comp_jet_tuple_partials`.
2. **Subsection 4.1: `ε`-scaled Dahlquist test equation and Lemma 4**: `dahlquistFlux`,
   `dahlquistExactSol`, exactness of `approxTimeDeriv` and AMDRK stage/readout operators on
   `dahlquistFlux` (`A-Direct = EJ-Direct`), Lemma 4 exact formulas and `O(ε⁻ᵏ)` / `Θ(ε⁻ᵏ)` bounds,
   and comparison of `dahlquistEJPsi` (`Θ(ε⁻¹)`) vs. `dahlquistRecPsi` (`Θ(ε⁻⁽ᵏ⁻¹⁾)`).

## Main declarations

* `evalDerOperators`, `ejPsi2`, `ejPsi3`, `ejPsi4`, `ejPsi2_eq_autonomousJet`,
  `ejPsi3_eq_autonomousJet`, `ejPsi4_eq_autonomousJet`, `recPsi`, `recPsi_eq_autonomousJet_succ`,
  `implicitTaylor3DirectResidual`, `implicitTaylor3DirectResidual_eq_zero_iff`,
  `fderiv_comp_jet_tuple`, `fderiv_comp_jet_tuple_partials`.
* `dahlquistFlux`, `dahlquistExactSol`, `hasDerivAt_dahlquistExactSol`,
  `approxTimeDeriv_dahlquistFlux`, `amdrkStageMap_dahlquist_eq_exact`,
  `amdrkStageOut_dahlquist_eq_exact`, `dahlquist_autonomousJet_eq`,
  `dahlquist_deriv_autonomousJet_eq`, `dahlquist_autonomousJet_isBigO`,
  `dahlquist_autonomousJet_isTheta`, `dahlquist_deriv_autonomousJet_isBigO`,
  `dahlquist_deriv_autonomousJet_isTheta`, `dahlquistEJPsi`, `dahlquistRecPsi`,
  `dahlquistEJPsi_and_recPsi_agree`, `deriv_dahlquistEJPsi_eq_and_isTheta`,
  `deriv_dahlquistRecPsi_eq_and_isTheta`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_DerSol.tex` (,
  , , Example 2
  Part 1 , , lines 1–35):
  Section 1 declarations.
* `arXiv:2302.02882v1`, `sec_DerSol.tex` (Subsection 4.1, , Lemma 4,
  , , lines 37–59): Section 2 declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset NumericalAnalysis Set
open scoped ContDiff Nat Topology

private lemma sum_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    (∑ i : Fin 3, f i) = f 0 + f (Fin.succ 0) + f (Fin.succ (Fin.succ 0)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  abel

/-! ### 1. Recursive Derivative Dependency Operators, Taylor-3 Residual, and Chain Rule -/

section RecursiveDependencyOperators

/-- Recursive unfolding of a hierarchy of derivative dependency operators
`Ψ : (k : ℕ) → (Fin (k + 1) → E) → E`, setting order `0` to `id` and order `k + 1` to
`y ↦ Ψ k (y, y^{(1)}, ..., y^{(k)})`. -/
def evalDerOperators {E : Type*} (Ψ : (k : ℕ) → (Fin (k + 1) → E) → E) : ℕ → E → E
  | 0 => fun y ↦ y
  | k + 1 => fun y ↦ Ψ k (fun m : Fin (k + 1) ↦ evalDerOperators Ψ m.1 y)
termination_by k => k
decreasing_by exact m.2

@[simp, grind =]
theorem evalDerOperators_zero {E : Type*} (Ψ : (k : ℕ) → (Fin (k + 1) → E) → E) (y : E) :
    evalDerOperators Ψ 0 y = y := by rw [evalDerOperators]

/-- Recursive unfolding step of `evalDerOperators` at order `k + 1`. -/
theorem evalDerOperators_succ {E : Type*} (Ψ : (k : ℕ) → (Fin (k + 1) → E) → E) (k : ℕ) (y : E) :
    evalDerOperators Ψ (k + 1) y = Ψ k (fun m : Fin (k + 1) ↦ evalDerOperators Ψ m.1 y) := by
  rw [evalDerOperators]

/-- When `Ψ 0` evaluates the ODE flux `Φ (z 0)`, `evalDerOperators Ψ 1` equals `Φ`. -/
theorem evalDerOperators_one_of_zero {E : Type*} {Ψ : (k : ℕ) → (Fin (k + 1) → E) → E}
    {Φ : E → E} (h0 : ∀ z : Fin 1 → E, Ψ 0 z = Φ (z 0)) (y : E) :
    evalDerOperators Ψ 1 y = Φ y := by
  rw [evalDerOperators_succ, h0, Fin.val_zero, evalDerOperators_zero]

section NormedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If each `Ψ k` (`k < r`) reproduces `ODE.autonomousJet Φ (k + 1) y` on the exact jet tuple,
then `evalDerOperators Ψ k y = ODE.autonomousJet Φ k y` for all `k ≤ r`. -/
theorem evalDerOperators_eq_autonomousJet {Ψ : (k : ℕ) → (Fin (k + 1) → E) → E} {Φ : E → E}
    {r : ℕ} {y : E}
    (hΨ : ∀ k < r,
      Ψ k (fun m : Fin (k + 1) ↦ ODE.autonomousJet Φ m.1 y) = ODE.autonomousJet Φ (k + 1) y) :
    ∀ k ≤ r, evalDerOperators Ψ k y = ODE.autonomousJet Φ k y := by
  intro k hkr
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp
    · rw [evalDerOperators_succ]
      have harg : (fun m : Fin (k + 1) ↦ evalDerOperators Ψ m.1 y) =
          fun m : Fin (k + 1) ↦ ODE.autonomousJet Φ m.1 y :=
        funext fun m ↦ ih m.1 m.2 (by omega)
      rw [harg]
      exact hΨ k (by omega)

/-- Exact-Jacobian (EJ) second-derivative Faà di Bruno operator `Ψ₂(z₀, z₁) = Φ'(z₀) z₁`. -/
noncomputable def ejPsi2 (Φ : E → E) (z : Fin 2 → E) : E := fderiv ℝ Φ (z 0) (z 1)

/-- Definitional unfolding of `ejPsi2`. -/
theorem ejPsi2_def (Φ : E → E) : ejPsi2 Φ = fun z : Fin 2 → E ↦ fderiv ℝ Φ (z 0) (z 1) := rfl

@[simp, grind =]
theorem ejPsi2_apply (Φ : E → E) (z : Fin 2 → E) : ejPsi2 Φ z = fderiv ℝ Φ (z 0) (z 1) := rfl

/-- Exact-Jacobian (EJ) third-derivative Faà di Bruno operator
`Ψ₃(z₀, z₁, z₂) = Φ''(z₀)[z₁, z₁] + Φ'(z₀) z₂`. -/
noncomputable def ejPsi3 (Φ : E → E) (z : Fin 3 → E) : E :=
  iteratedFDeriv ℝ 2 Φ (z 0) ![z 1, z 1] + fderiv ℝ Φ (z 0) (z 2)

/-- Definitional unfolding of `ejPsi3`. -/
theorem ejPsi3_def (Φ : E → E) :
    ejPsi3 Φ = fun z : Fin 3 → E ↦
      iteratedFDeriv ℝ 2 Φ (z 0) ![z 1, z 1] + fderiv ℝ Φ (z 0) (z 2) := rfl

@[simp, grind =]
theorem ejPsi3_apply (Φ : E → E) (z : Fin 3 → E) :
    ejPsi3 Φ z = iteratedFDeriv ℝ 2 Φ (z 0) ![z 1, z 1] + fderiv ℝ Φ (z 0) (z 2) := rfl

/-- Exact-Jacobian (EJ) fourth-derivative Faà di Bruno operator
`Ψ₄(z₀, z₁, z₂, z₃) = Φ'''(z₀)[z₁, z₁, z₁] + 3 Φ''(z₀)[z₁, z₂] + Φ'(z₀) z₃`. -/
noncomputable def ejPsi4 (Φ : E → E) (z : Fin 4 → E) : E :=
  iteratedFDeriv ℝ 3 Φ (z 0) ![z 1, z 1, z 1] +
    (3 : ℝ) • iteratedFDeriv ℝ 2 Φ (z 0) ![z 1, z 2] + fderiv ℝ Φ (z 0) (z 3)

/-- Definitional unfolding of `ejPsi4`. -/
theorem ejPsi4_def (Φ : E → E) :
    ejPsi4 Φ = fun z : Fin 4 → E ↦
      iteratedFDeriv ℝ 3 Φ (z 0) ![z 1, z 1, z 1] +
        (3 : ℝ) • iteratedFDeriv ℝ 2 Φ (z 0) ![z 1, z 2] + fderiv ℝ Φ (z 0) (z 3) := rfl

@[simp, grind =]
theorem ejPsi4_apply (Φ : E → E) (z : Fin 4 → E) :
    ejPsi4 Φ z =
      iteratedFDeriv ℝ 3 Φ (z 0) ![z 1, z 1, z 1] +
        (3 : ℝ) • iteratedFDeriv ℝ 2 Φ (z 0) ![z 1, z 2] + fderiv ℝ Φ (z 0) (z 3) := rfl

/-- `ejPsi2 Φ` agrees with `ODE.autonomousJet Φ 2` on exact autonomous jets. -/
theorem ejPsi2_eq_autonomousJet (Φ : E → E) (y : E) :
    ejPsi2 Φ (fun m : Fin 2 ↦ ODE.autonomousJet Φ m.1 y) = ODE.autonomousJet Φ 2 y := by
  rw [ejPsi2_apply, Fin.val_zero, Fin.val_one, ODE.autonomousJet_zero,
    ← autonomousJet_two_eq_faaDiBruno]

/-- `ejPsi3 Φ` agrees with `ODE.autonomousJet Φ 3` on exact autonomous jets for `C²` flux `Φ`. -/
theorem ejPsi3_eq_autonomousJet {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) (y : E) :
    ejPsi3 Φ (fun m : Fin 3 ↦ ODE.autonomousJet Φ m.1 y) = ODE.autonomousJet Φ 3 y := by
  rw [ejPsi3_apply, autonomousJet_three_eq_faaDiBruno hΦ y, tensorBullet_apply, jacobianTensor_def]
  rfl

/-- `ejPsi4 Φ` agrees with `ODE.autonomousJet Φ 4` on exact autonomous jets for `C³` flux `Φ`. -/
theorem ejPsi4_eq_autonomousJet {Φ : E → E} (hΦ : ContDiff ℝ 3 Φ) (y : E) :
    ejPsi4 Φ (fun m : Fin 4 ↦ ODE.autonomousJet Φ m.1 y) = ODE.autonomousJet Φ 4 y := by
  rw [ejPsi4_apply, autonomousJet_four_eq_faaDiBruno hΦ y, tensorBullet_apply, tensorBullet_apply,
    jacobianTensor_def, jacobianTensor_def]
  rfl

/-- Recursive Direct derivative operator `Ψ_{k+1}(z₀, z₁) = [(d^{k-1} Φ(z₀)/dt^{k-1})]'(z₀) z₁`
modeled on `ODE.autonomousJet Φ k`. -/
noncomputable def recPsi (Φ : E → E) (k : ℕ) (z0 z1 : E) : E :=
  fderiv ℝ (ODE.autonomousJet Φ k) z0 z1

/-- Definitional unfolding of `recPsi`. -/
theorem recPsi_def (Φ : E → E) (k : ℕ) :
    recPsi Φ k = fun z0 z1 : E ↦ fderiv ℝ (ODE.autonomousJet Φ k) z0 z1 := rfl

@[simp, grind =]
theorem recPsi_apply (Φ : E → E) (k : ℕ) (z0 z1 : E) :
    recPsi Φ k z0 z1 = fderiv ℝ (ODE.autonomousJet Φ k) z0 z1 := rfl

/-- Evaluating `recPsi Φ k` at `(y, Φ y)` reproduces `ODE.autonomousJet Φ (k + 1) y`. -/
theorem recPsi_eq_autonomousJet_succ (Φ : E → E) (k : ℕ) (y : E) :
    recPsi Φ k y (Φ y) = ODE.autonomousJet Φ (k + 1) y :=
  (ODE.autonomousJet_succ Φ k y).symm

/-- Direct-form nonlinear residual
`y - Δt • Φ(y) + (Δt² / 2) • Ψ₂ - (Δt³ / 6) • Ψ₃ - yⁿ` of the third-order implicit Taylor
scheme. -/
noncomputable def implicitTaylor3DirectResidual (Φ : E → E) (Ψ2 : E → E → E)
    (Ψ3 : E → E → E → E) (Δt : ℝ) (yn y : E) : E :=
  y - Δt • Φ y + (Δt ^ 2 / 2) • Ψ2 y (Φ y) - (Δt ^ 3 / 6) • Ψ3 y (Φ y) (Ψ2 y (Φ y)) - yn

/-- Definitional unfolding of `implicitTaylor3DirectResidual`. -/
theorem implicitTaylor3DirectResidual_def (Φ : E → E) (Ψ2 : E → E → E) (Ψ3 : E → E → E → E)
    (Δt : ℝ) (yn : E) :
    implicitTaylor3DirectResidual Φ Ψ2 Ψ3 Δt yn = fun y ↦
      y - Δt • Φ y + (Δt ^ 2 / 2) • Ψ2 y (Φ y) - (Δt ^ 3 / 6) • Ψ3 y (Φ y) (Ψ2 y (Φ y)) - yn :=
  rfl

@[simp, grind =]
theorem implicitTaylor3DirectResidual_apply (Φ : E → E) (Ψ2 : E → E → E) (Ψ3 : E → E → E → E)
    (Δt : ℝ) (yn y : E) :
    implicitTaylor3DirectResidual Φ Ψ2 Ψ3 Δt yn y =
      y - Δt • Φ y + (Δt ^ 2 / 2) • Ψ2 y (Φ y) - (Δt ^ 3 / 6) • Ψ3 y (Φ y) (Ψ2 y (Φ y)) - yn :=
  rfl

/-- When `Ψ2` and `Ψ3` evaluate the second and third autonomous jets at `y`,
`implicitTaylor3DirectResidual` vanishes iff `fun _ ↦ y` solves the exact stage equation of
`implicitTaylorTableau 3`. -/
theorem implicitTaylor3DirectResidual_eq_zero_iff {Φ : E → E} {Ψ2 : E → E → E}
    {Ψ3 : E → E → E → E} (Δt : ℝ) (yn y : E)
    (hΨ2 : Ψ2 y (Φ y) = ODE.autonomousJet Φ 2 y)
    (hΨ3 : Ψ3 y (Φ y) (Ψ2 y (Φ y)) = ODE.autonomousJet Φ 3 y) :
    implicitTaylor3DirectResidual Φ Ψ2 Ψ3 Δt yn y = 0 ↔
      (implicitTaylorTableau 3).IsExactStageSolution Φ Δt yn (fun _ ↦ y) := by
  rw [ExtendedButcherTableau.isExactStageSolution_iff]
  have h1 : ((implicitTaylorTableau 3).exactStageMap Φ Δt yn (fun _ ↦ y) = fun _ ↦ y) ↔
      y - (implicitTaylorTableau 3).exactStageMap Φ Δt yn (fun _ ↦ y) 0 = 0 := by
    rw [funext_iff, Fin.forall_fin_one, eq_comm, sub_eq_zero]
  rw [h1, ExtendedButcherTableau.exactStageMap_apply, sum_fin3]
  simp only [Fin.sum_univ_one, implicitTaylorTableau_matrix_apply, Fin.val_zero, Fin.val_succ,
    zero_add, ODE.autonomousJet_one, implicitTaylor3DirectResidual_apply]
  rw [hΨ3, hΨ2]
  norm_num [Nat.factorial]
  rw [show y - Δt • Φ y + (Δt ^ 2 / 2) • ODE.autonomousJet Φ 2 y -
        (Δt ^ 3 / 6) • ODE.autonomousJet Φ 3 y - yn =
      y - (yn + (Δt • Φ y + -(Δt ^ 2 • (1 / 2 : ℝ) • ODE.autonomousJet Φ 2 y) +
        Δt ^ 3 • (1 / 6 : ℝ) • ODE.autonomousJet Φ 3 y)) by module]

/-- Directional evaluation of `fderiv ℝ Ψ z` along `Pi.single m u` equals the partial Fréchet
derivative with respect to slot `m` via `Function.update`. -/
theorem fderiv_pi_single_eq_partial {n : ℕ} {Ψ : (Fin n → E) → E} {z : Fin n → E}
    (hΨ : DifferentiableAt ℝ Ψ z) (m : Fin n) (u : E) :
    fderiv ℝ Ψ z (Pi.single m u) =
      fderiv ℝ (fun x : E ↦ Ψ (Function.update z m x)) (z m) u := by
  let sm : E →L[ℝ] (Fin n → E) := ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) m
  have hupd : (fun x : E ↦ Ψ (Function.update z m x)) =
      Ψ ∘ fun x : E ↦ z + sm (x - z m) := by
    ext x
    congr 1
    ext i
    by_cases him : i = m
    · subst him; simp [sm]
    · simp [sm, Function.update_of_ne him, Pi.single_eq_of_ne him]
  have hinner : HasFDerivAt (fun x : E ↦ z + sm (x - z m)) sm (z m) := by
    simpa using (sm.hasFDerivAt.comp (z m) ((hasFDerivAt_id (z m)).sub_const (z m))).const_add z
  have hbase : z + sm (z m - z m) = z := by simp [sm]
  have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ z) (z + sm (z m - z m)) := hbase.symm ▸ hΨ.hasFDerivAt
  have hcomp : HasFDerivAt (Ψ ∘ fun x : E ↦ z + sm (x - z m))
      ((fderiv ℝ Ψ z).comp sm) (z m) := hΨ'.comp (z m) hinner
  rw [hupd, hcomp.fderiv]
  rfl

/-- Recursive Jacobian chain rule (continuous-linear-map form): Fréchet derivative of
`y ↦ Ψ(Y₀(y), ..., Y_k(y))` as composition with `ContinuousLinearMap.pi`. -/
theorem fderiv_comp_jet_tuple {k : ℕ} {Ψ : (Fin (k + 1) → E) → E} {Y : Fin (k + 1) → E → E}
    {y : E} (hΨ : DifferentiableAt ℝ Ψ (fun m ↦ Y m y))
    (hY : ∀ m : Fin (k + 1), DifferentiableAt ℝ (Y m) y) :
    fderiv ℝ (fun z ↦ Ψ (fun m ↦ Y m z)) y =
      (fderiv ℝ Ψ (fun m ↦ Y m y)).comp
        (ContinuousLinearMap.pi fun m ↦ fderiv ℝ (Y m) y) :=
  (hΨ.hasFDerivAt.comp y (hasFDerivAt_pi.mpr fun m ↦ (hY m).hasFDerivAt)).fderiv

/-- Recursive Jacobian chain rule (partial-sum expansion): when `Y 0 = id`,
`∂_y(Ψ(y, Y₁(y), ..., Y_k(y)))(v)` expands into the direct partial derivative with respect to `y`
plus the sum over `m = 1, ..., k` of `∂_{y^{(m)}} Ψ · ∂_y Y_m(y)(v)`. -/
theorem fderiv_comp_jet_tuple_partials {k : ℕ} {Ψ : (Fin (k + 1) → E) → E}
    {Y : Fin (k + 1) → E → E} {y : E} (hΨ : DifferentiableAt ℝ Ψ (fun m ↦ Y m y))
    (hY : ∀ m : Fin (k + 1), DifferentiableAt ℝ (Y m) y) (hY0 : Y 0 = id) (v : E) :
    fderiv ℝ (fun z ↦ Ψ (fun m ↦ Y m z)) y v =
      fderiv ℝ (fun x ↦ Ψ (Function.update (fun j ↦ Y j y) 0 x)) y v +
        ∑ m : Fin k,
          fderiv ℝ (fun x ↦ Ψ (Function.update (fun j ↦ Y j y) m.succ x)) (Y m.succ y)
            (fderiv ℝ (Y m.succ) y v) := by
  rw [fderiv_comp_jet_tuple hΨ hY, ContinuousLinearMap.comp_apply]
  set w : Fin (k + 1) → E := fun m ↦ fderiv ℝ (Y m) y v
  have hw_eq : ContinuousLinearMap.pi (fun m ↦ fderiv ℝ (Y m) y) v =
      ∑ m : Fin (k + 1), Pi.single m (w m) := by
    ext i; simp [w, Finset.sum_apply, Pi.single_apply]
  have hw0 : w 0 = v := by simp [w, hY0]
  have hY0y : Y 0 y = y := by rw [hY0]; rfl
  rw [hw_eq, map_sum, Fin.sum_univ_succ, hw0, fderiv_pi_single_eq_partial hΨ 0 v, hY0y]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ fderiv_pi_single_eq_partial hΨ m.succ (w m.succ)

end NormedOperators

end RecursiveDependencyOperators

/-! ### 2. Subsection 4.1: `ε`-Scaled Dahlquist Test Equation and Stiff Jet Scaling -/

section DahlquistTest

/-- Scalar `ε`-scaled Dahlquist test flux `Φ(y) = (λ / ε) y`. -/
noncomputable def dahlquistFlux (lam ε y : ℝ) : ℝ := (lam / ε) * y

/-- Definitional unfolding of `dahlquistFlux`. -/
theorem dahlquistFlux_def (lam ε : ℝ) : dahlquistFlux lam ε = fun y : ℝ ↦ (lam / ε) * y := rfl

@[simp, grind =]
theorem dahlquistFlux_apply (lam ε y : ℝ) : dahlquistFlux lam ε y = (lam / ε) * y := rfl

/-- `dahlquistFlux lam ε` is an instance of `stiffFlux` with zero non-stiff part and linear stiff
part `y ↦ lam * y`. -/
theorem dahlquistFlux_eq_stiffFlux (lam ε : ℝ) :
    dahlquistFlux lam ε = stiffFlux 0 (fun y : ℝ ↦ lam * y) ε := by
  ext y; simp [dahlquistFlux_apply, stiffFlux_apply]; ring

/-- Exact analytical solution `y(t) = exp((λ / ε) t)` of the `ε`-scaled Dahlquist initial-value
problem `y' = (λ / ε) y`, `y(0) = 1`. -/
noncomputable def dahlquistExactSol (lam ε t : ℝ) : ℝ := Real.exp ((lam / ε) * t)

/-- Definitional unfolding of `dahlquistExactSol`. -/
theorem dahlquistExactSol_def (lam ε : ℝ) :
    dahlquistExactSol lam ε = fun t : ℝ ↦ Real.exp ((lam / ε) * t) := rfl

@[simp, grind =]
theorem dahlquistExactSol_apply (lam ε t : ℝ) :
    dahlquistExactSol lam ε t = Real.exp ((lam / ε) * t) := rfl

/-- Initial value `y(0) = 1` of `dahlquistExactSol`. -/
theorem dahlquistExactSol_zero (lam ε : ℝ) : dahlquistExactSol lam ε 0 = 1 := by
  simp [dahlquistExactSol_apply]

/-- `dahlquistExactSol lam ε` satisfies `y'(t) = dahlquistFlux lam ε (y(t))` at every `t : ℝ`. -/
theorem hasDerivAt_dahlquistExactSol (lam ε t : ℝ) :
    HasDerivAt (dahlquistExactSol lam ε) (dahlquistFlux lam ε (dahlquistExactSol lam ε t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (lam / ε) * s) (lam / ε) t := by
    simpa using (hasDerivAt_id t).const_mul (lam / ε)
  simpa [dahlquistExactSol_def, dahlquistFlux_apply, mul_comm] using hlin.exp

/-- `dahlquistExactSol lam ε` solves the autonomous ODE `y' = dahlquistFlux lam ε y` on any `s`. -/
theorem isAutonomousODESolution_dahlquistExactSol (lam ε : ℝ) (s : Set ℝ) :
    IsAutonomousODESolution (dahlquistFlux lam ε) (dahlquistExactSol lam ε) s :=
  fun t _ ↦ hasDerivAt_dahlquistExactSol lam ε t

private noncomputable def dahlquistCLM (lam ε : ℝ) : ℝ →L[ℝ] ℝ :=
  (lam / ε) • ContinuousLinearMap.id ℝ ℝ

private lemma dahlquistCLM_pow_apply (lam ε : ℝ) (k : ℕ) (y : ℝ) :
    ((dahlquistCLM lam ε) ^ k) y = (lam / ε) ^ k * y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    change (dahlquistCLM lam ε ^ k) (dahlquistCLM lam ε y) = (lam / ε) ^ (k + 1) * y
    rw [ih, dahlquistCLM, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, pow_succ,
      mul_assoc]

/-- For every order `k : ℕ`, the `k`-th autonomous jet of `dahlquistFlux lam ε` at `y` equals
`(lam / ε) ^ k * y`. -/
theorem dahlquist_autonomousJet_eq (lam ε : ℝ) (k : ℕ) (y : ℝ) :
    ODE.autonomousJet (dahlquistFlux lam ε) k y = (lam / ε) ^ k * y := by
  have hfun : dahlquistFlux lam ε = fun z : ℝ ↦ dahlquistCLM lam ε z := by
    ext z; simp [dahlquistFlux_apply, dahlquistCLM]
  rw [hfun, ODE.autonomousJet_clm, dahlquistCLM_pow_apply]

/-- Exact trajectory derivative formula `y^{(k)}(t) = (lam / ε) ^ k * y(t)` along
`dahlquistExactSol lam ε`. -/
theorem dahlquist_iteratedDeriv_exactSol_eq (lam ε : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (dahlquistExactSol lam ε) t = (lam / ε) ^ k * dahlquistExactSol lam ε t := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞ω) (dahlquistFlux lam ε) := contDiff_const.mul contDiff_id
  rw [ODE.iteratedDeriv_eq_autonomousJet (hasDerivAt_dahlquistExactSol lam ε) hΦ le_top t,
    dahlquist_autonomousJet_eq]

/-- Exact jet Jacobian formula `∂_y y^{(k)} = (lam / ε) ^ k` on `dahlquistFlux`. -/
theorem dahlquist_deriv_autonomousJet_eq (lam ε : ℝ) (k : ℕ) (y : ℝ) :
    deriv (ODE.autonomousJet (dahlquistFlux lam ε) k) y = (lam / ε) ^ k := by
  rw [show ODE.autonomousJet (dahlquistFlux lam ε) k = fun z : ℝ ↦ (lam / ε) ^ k * z from
    funext (dahlquist_autonomousJet_eq lam ε k)]
  simp

/-- Linear exactness of `approxTimeDeriv` on `dahlquistFlux` (`A-Direct = EJ-Direct` on linear
problems): for `1 ≤ k`, `k - 1 ≤ 2 * p`, and `Δt ≠ 0`, `approxTimeDeriv` coincides identically with
`ODE.autonomousJet` and equals `(lam / ε) ^ k * y`. -/
theorem approxTimeDeriv_dahlquistFlux (p : ℕ) (lam ε : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k - 1 ≤ 2 * p) (y : ℝ) :
    approxTimeDeriv p (dahlquistFlux lam ε) Δt k y =
      ODE.autonomousJet (dahlquistFlux lam ε) k y ∧
      ODE.autonomousJet (dahlquistFlux lam ε) k y = (lam / ε) ^ k * y := by
  have hfun : dahlquistFlux lam ε = fun z : ℝ ↦ dahlquistCLM lam ε z := by
    ext z; simp [dahlquistFlux_apply, dahlquistCLM]
  refine ⟨?_, dahlquist_autonomousJet_eq lam ε k y⟩
  rw [hfun]
  exact approxTimeDeriv_clm_eq_autonomousJet p (dahlquistCLM lam ε) hΔt hk1 hkp y

/-- Coincidence of AMDRK and exact MDRK stage maps on `dahlquistFlux`: whenever `r ≤ 2 * p + 1` and
`Δt ≠ 0`, the approximate-jet stage map equals `T.exactStageMap`. -/
theorem amdrkStageMap_dahlquist_eq_exact {r s : ℕ} (p : ℕ) (T : ExtendedButcherTableau r s)
    (lam ε : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (hrp : r ≤ 2 * p + 1) (yn : ℝ) (Y : Fin s → ℝ) :
    T.stageMap (fun k : Fin r ↦ approxTimeDeriv p (dahlquistFlux lam ε) Δt (k.1 + 1)) Δt yn Y =
      T.exactStageMap (dahlquistFlux lam ε) Δt yn Y := by
  ext l
  simp only [ExtendedButcherTableau.stageMap_apply, ExtendedButcherTableau.exactStageMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [(approxTimeDeriv_dahlquistFlux p lam ε hΔt (Nat.succ_pos k.1) (by omega) (Y ν)).1]

/-- Coincidence of AMDRK and exact MDRK update readouts on `dahlquistFlux`: whenever `r ≤ 2 * p + 1`
and `Δt ≠ 0`, the approximate-jet readout map equals `T.exactStageOut`. -/
theorem amdrkStageOut_dahlquist_eq_exact {r s : ℕ} (p : ℕ) (T : ExtendedButcherTableau r s)
    (lam ε : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (hrp : r ≤ 2 * p + 1) (yn : ℝ) (Y : Fin s → ℝ) :
    T.stageOut (fun k : Fin r ↦ approxTimeDeriv p (dahlquistFlux lam ε) Δt (k.1 + 1)) Δt yn Y =
      T.exactStageOut (dahlquistFlux lam ε) Δt yn Y := by
  simp only [ExtendedButcherTableau.stageOut_apply, ExtendedButcherTableau.exactStageOut_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [exactJets_apply,
    (approxTimeDeriv_dahlquistFlux p lam ε hΔt (Nat.succ_pos k.1) (by omega) (Y l)).1]

private lemma const_mul_inv_pow_isBigO (c : ℝ) (k : ℕ) :
    (fun ε : ℝ ↦ c * ε⁻¹ ^ k) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ k := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards with ε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]

private lemma const_mul_inv_pow_isTheta {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    (fun ε : ℝ ↦ c * ε⁻¹ ^ k) =Θ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ ^ k := by
  refine ⟨const_mul_inv_pow_isBigO c k, IsBigO.of_bound |c|⁻¹ ?_⟩
  filter_upwards with ε
  have hpos : 0 < |c| := abs_pos.mpr hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Asymptotic `O(ε⁻ᵏ)` bound on the `k`-th autonomous jet of `dahlquistFlux` as `ε → 0⁺`. -/
theorem dahlquist_autonomousJet_isBigO (lam y : ℝ) (k : ℕ) :
    (fun ε : ℝ ↦ ODE.autonomousJet (dahlquistFlux lam ε) k y) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε⁻¹ ^ k := by
  refine (const_mul_inv_pow_isBigO (lam ^ k * y) k).congr' (Eventually.of_forall fun ε ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  rw [dahlquist_autonomousJet_eq, div_eq_mul_inv, mul_pow]
  ring

/-- Sharp `Θ(ε⁻ᵏ)` jet scaling: for `lam ≠ 0` and `y ≠ 0`,
`ODE.autonomousJet (dahlquistFlux lam ε) k y = Θ(ε⁻ᵏ)` as `ε → 0⁺`. -/
theorem dahlquist_autonomousJet_isTheta {lam y : ℝ} (hlam : lam ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    (fun ε : ℝ ↦ ODE.autonomousJet (dahlquistFlux lam ε) k y) =Θ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε⁻¹ ^ k := by
  have hc : lam ^ k * y ≠ 0 := mul_ne_zero (pow_ne_zero k hlam) hy
  have heq : (fun ε : ℝ ↦ ODE.autonomousJet (dahlquistFlux lam ε) k y) =
      fun ε : ℝ ↦ (lam ^ k * y) * ε⁻¹ ^ k := by
    ext ε; rw [dahlquist_autonomousJet_eq, div_eq_mul_inv, mul_pow]; ring
  rw [heq]
  exact const_mul_inv_pow_isTheta hc k

/-- Asymptotic `O(ε⁻ᵏ)` bound on the Jacobian `∂_y y^{(k)}` on `dahlquistFlux` as `ε → 0⁺`. -/
theorem dahlquist_deriv_autonomousJet_isBigO (lam y : ℝ) (k : ℕ) :
    (fun ε : ℝ ↦ deriv (ODE.autonomousJet (dahlquistFlux lam ε) k) y) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε⁻¹ ^ k := by
  refine (const_mul_inv_pow_isBigO (lam ^ k) k).congr' (Eventually.of_forall fun ε ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  rw [dahlquist_deriv_autonomousJet_eq, div_eq_mul_inv, mul_pow]

/-- Sharp `Θ(ε⁻ᵏ)` Jacobian scaling: for `lam ≠ 0`,
`deriv (ODE.autonomousJet (dahlquistFlux lam ε) k) y = Θ(ε⁻ᵏ)` as `ε → 0⁺`. -/
theorem dahlquist_deriv_autonomousJet_isTheta {lam : ℝ} (hlam : lam ≠ 0) (y : ℝ) (k : ℕ) :
    (fun ε : ℝ ↦ deriv (ODE.autonomousJet (dahlquistFlux lam ε) k) y) =Θ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε⁻¹ ^ k := by
  have heq : (fun ε : ℝ ↦ deriv (ODE.autonomousJet (dahlquistFlux lam ε) k) y) =
      fun ε : ℝ ↦ lam ^ k * ε⁻¹ ^ k := by
    ext ε; rw [dahlquist_deriv_autonomousJet_eq, div_eq_mul_inv, mul_pow]
  rw [heq]
  exact const_mul_inv_pow_isTheta (pow_ne_zero k hlam) k

/-- Exact-Jacobian (and AMDRK) Dahlquist dependency operator
`Ψ_k(y^{(k-1)}) = (λ / ε) y^{(k-1)}`. -/
noncomputable def dahlquistEJPsi (lam ε yPrev : ℝ) : ℝ := (lam / ε) * yPrev

/-- Definitional unfolding of `dahlquistEJPsi`. -/
theorem dahlquistEJPsi_def (lam ε : ℝ) : dahlquistEJPsi lam ε = fun yPrev ↦ (lam / ε) * yPrev :=
  rfl

@[simp, grind =]
theorem dahlquistEJPsi_apply (lam ε yPrev : ℝ) :
    dahlquistEJPsi lam ε yPrev = (lam / ε) * yPrev := rfl

/-- Recursive (rec-Direct) Dahlquist dependency operator `Ψ_k(y^{(1)}) = (λ / ε)^{k-1} y^{(1)}`. -/
noncomputable def dahlquistRecPsi (lam ε : ℝ) (k : ℕ) (y1 : ℝ) : ℝ := (lam / ε) ^ (k - 1) * y1

/-- Definitional unfolding of `dahlquistRecPsi`. -/
theorem dahlquistRecPsi_def (lam ε : ℝ) (k : ℕ) :
    dahlquistRecPsi lam ε k = fun y1 ↦ (lam / ε) ^ (k - 1) * y1 := rfl

@[simp, grind =]
theorem dahlquistRecPsi_apply (lam ε : ℝ) (k : ℕ) (y1 : ℝ) :
    dahlquistRecPsi lam ε k y1 = (lam / ε) ^ (k - 1) * y1 := rfl

/-- Both `dahlquistEJPsi` and `dahlquistRecPsi` evaluate to the exact `k`-th Dahlquist jet for
`1 ≤ k`, and `recPsi` on `dahlquistFlux` reduces identically to `dahlquistRecPsi`. -/
theorem dahlquistEJPsi_and_recPsi_agree (lam ε : ℝ) {k : ℕ} (hk : 1 ≤ k) (y y1 : ℝ) :
    dahlquistEJPsi lam ε (ODE.autonomousJet (dahlquistFlux lam ε) (k - 1) y) =
        ODE.autonomousJet (dahlquistFlux lam ε) k y ∧
      dahlquistRecPsi lam ε k (ODE.autonomousJet (dahlquistFlux lam ε) 1 y) =
        ODE.autonomousJet (dahlquistFlux lam ε) k y ∧
      recPsi (dahlquistFlux lam ε) (k - 1) y y1 = dahlquistRecPsi lam ε k y1 := by
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  refine ⟨?_, ?_, ?_⟩
  · rw [dahlquistEJPsi_apply, dahlquist_autonomousJet_eq, dahlquist_autonomousJet_eq, ← mul_assoc,
      ← pow_succ', hk_eq]
  · rw [dahlquistRecPsi_apply, ODE.autonomousJet_one, dahlquistFlux_apply,
      dahlquist_autonomousJet_eq, ← mul_assoc, ← pow_succ, hk_eq]
  · rw [recPsi_apply, show ODE.autonomousJet (dahlquistFlux lam ε) (k - 1) =
        fun z : ℝ ↦ (lam / ε) ^ (k - 1) * z from
          funext (dahlquist_autonomousJet_eq lam ε (k - 1))]
    rw [fderiv_eq_smul_deriv]
    simp [dahlquistRecPsi_apply, mul_comm]

/-- Derivative of `dahlquistEJPsi` is `λ / ε = Θ(ε⁻¹)` (independent of derivative order `k`). -/
theorem deriv_dahlquistEJPsi_eq_and_isTheta {lam : ℝ} (hlam : lam ≠ 0) (yPrev : ℝ) :
    (∀ ε : ℝ, deriv (dahlquistEJPsi lam ε) yPrev = lam / ε) ∧
      ((fun ε : ℝ ↦ deriv (dahlquistEJPsi lam ε) yPrev) =Θ[𝓝[>] (0 : ℝ)] fun ε ↦ ε⁻¹) := by
  have hderiv : ∀ ε : ℝ, deriv (dahlquistEJPsi lam ε) yPrev = lam / ε := fun ε ↦ by
    rw [dahlquistEJPsi_def]
    simp
  have hΘ := const_mul_inv_pow_isTheta hlam 1
  refine ⟨hderiv, ⟨hΘ.1.congr' (Eventually.of_forall fun ε ↦ ?_)
    (Eventually.of_forall fun ε ↦ pow_one ε⁻¹),
    hΘ.2.congr' (Eventually.of_forall fun ε ↦ pow_one ε⁻¹)
      (Eventually.of_forall fun ε ↦ ?_)⟩⟩ <;>
    simp [hderiv, div_eq_mul_inv]

/-- Derivative of `dahlquistRecPsi` is `(λ / ε)^{k-1} = Θ(ε^{-(k-1)})` (growing with `k`). -/
theorem deriv_dahlquistRecPsi_eq_and_isTheta {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (y1 : ℝ) :
    (∀ ε : ℝ, deriv (dahlquistRecPsi lam ε k) y1 = (lam / ε) ^ (k - 1)) ∧
      ((fun ε : ℝ ↦ deriv (dahlquistRecPsi lam ε k) y1) =Θ[𝓝[>] (0 : ℝ)]
        fun ε ↦ ε⁻¹ ^ (k - 1)) := by
  have hderiv : ∀ ε : ℝ, deriv (dahlquistRecPsi lam ε k) y1 = (lam / ε) ^ (k - 1) := fun ε ↦ by
    rw [dahlquistRecPsi_def]
    simp
  refine ⟨hderiv, ?_⟩
  have heq : (fun ε : ℝ ↦ deriv (dahlquistRecPsi lam ε k) y1) =
      fun ε : ℝ ↦ lam ^ (k - 1) * ε⁻¹ ^ (k - 1) := by
    ext ε; rw [hderiv, div_eq_mul_inv, mul_pow]
  rw [heq]
  exact const_mul_inv_pow_isTheta (pow_ne_zero (k - 1) hlam) (k - 1)

end DahlquistTest

end Papers.arxiv_2302_02882
