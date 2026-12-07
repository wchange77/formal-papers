module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExtra
public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQConvergence
public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQWeights
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2510_11082.FractionalCalculus

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Runge–Kutta Convolution Quadratures

Formalization of Section 3.2 ("Runge–Kutta Convolution Quadratures") and Table 1 of Belgacem,
Ober-Blöbaum, and Jiménez (`arXiv:2510.11082v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), covering:

* Convolution integrals, the Riemann–Liouville kernel `κ^{(α)}(t) = t^{α - 1} / Γ(α)`, and
  its Laplace transform `K^{(α)}(s) = s^{-α}` (`\label{ContConv}`, `\label{ConvKer}`,
  `\label{LaplaceTrans}`).
* Runge–Kutta stage equations (`\label{eq:RKmethod}`), stability function `R(z)`
  (`\label{StabFunc}`), and Assumption 3.1 (`\label{assumption}`).
* The RKCQ generating matrix pencil `γ(z) = (A + (z / (1 - z)) 𝟙 bᵀ)⁻¹`, identifications with
  `ButcherTableau.rkcqPencil` / `ButcherTableau.rkcqSymbol`, the Sherman–Morrison identity
  `γ(z) = A⁻¹ - z A⁻¹ 𝟙 bᵀ A⁻¹` for stiffly accurate methods with `bᵀ A⁻¹ 𝟙 = 1`, and a
  counterexample showing the identity fails for the implicit midpoint rule.
* Cauchy-integral and `(0..1)`-integral fractional RKCQ convolution weights (`rkcqFracWeight`,
  `rkcqFracWeightReal`, eq. `(28)`), radius independence, entry reality, semigroup Cauchy-product
  multiplicativity, `α = 0, -1` specializations, and trapezoidal FFT diagonalization
  (Algorithm 1, `\label{TR}`).
* Verified Lobatto IIIC Butcher tableaux for `r = 2, 3, 4` (Table 1, `\label{tab:Lobatto}`),
  including stiff accuracy, `B`/`C`/`D` simplifying assumptions, classical orders `2, 4, 6`,
  algebraic stability, `A`-stability, Assumption 3.1, and retarded/advanced RKCQ operators
  (`\label{RKConQua}`, `\label{RKConQua2}`, `\label{RKConQuaPlus}`).
-/

open MeasureTheory Set Filter Matrix
open scoped Topology

namespace Papers.arxiv_2510_11082

@[expose] public section

/-! ### 1. Convolution Integral, Fractional Kernel, and Laplace Transform -/

section ConvolutionKernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution integral `(κ * f)(t) = ∫_0^t κ(t - τ) f(τ) dτ` (`\label{ContConv}`). -/
noncomputable def convIntegral (κ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ τ in (0 : ℝ)..t, κ (t - τ) • f τ

/-- Unfolding lemma for `convIntegral`. -/
theorem convIntegral_def (κ : ℝ → ℝ) (f : ℝ → E) (t : ℝ) :
    convIntegral κ f t = ∫ τ in (0 : ℝ)..t, κ (t - τ) • f τ := rfl

/-- Riemann–Liouville convolution kernel `κ^{(α)}(t) = t^{α - 1} / Γ(α)` (`\label{ConvKer}`). -/
noncomputable def fracKernel (α t : ℝ) : ℝ :=
  t ^ (α - 1) / Real.Gamma α

/-- Unfolding lemma for `fracKernel`. -/
theorem fracKernel_def (α t : ℝ) :
    fracKernel α t = t ^ (α - 1) / Real.Gamma α := rfl

/-- Laplace-domain transfer function `K^{(α)}(s) = s^{-α}` (`\label{LaplaceTrans}`). -/
noncomputable def fracLaplace (α : ℝ) (s : ℂ) : ℂ :=
  s ^ (-α : ℂ)

/-- Unfolding lemma for `fracLaplace`. -/
theorem fracLaplace_def (α : ℝ) (s : ℂ) :
    fracLaplace α s = s ^ (-α : ℂ) := rfl

/-- For `α > 0` and `t > 0`, `(κ^{(α)} * f)(t) = J^α_- f(t)`. -/
theorem convIntegral_fracKernel_eq_leftFracIntegral {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (f : ℝ → E) :
    convIntegral (fracKernel α) f t = leftFracIntegral α f t := by
  rw [convIntegral_def, leftFracIntegral_of_ne_zero hα.ne', riemannLiouvilleIntegral_def,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  rfl

/-- Real Laplace transform identity (`\label{LaplaceTrans}`): for `α > 0` and `s > 0`,
`∫_0^∞ (t^{α - 1} / Γ(α)) e^{-s t} dt = s^{-α}`. -/
theorem fracKernel_laplace_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), fracKernel α t * Real.exp (-s * t)) = s ^ (-α) := by
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hsub : (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x)) =
      s ^ α * ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-s * t) := by
    have hsmul := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-x)) (0 : ℝ) hs
    rw [mul_zero, smul_eq_mul] at hsmul
    have hmul : s * ∫ t in Ioi (0 : ℝ), (s * t) ^ (α - 1) * Real.exp (-(s * t)) =
        ∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x) := by
      rw [hsmul, mul_inv_cancel_left₀ hs.ne']
    rw [← hmul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    rw [Real.mul_rpow hs.le ht0.le]
    have hexp : -(s * t) = -s * t := by ring
    rw [hexp, Real.rpow_sub hs, Real.rpow_one]
    field_simp [hs.ne']
  have hgamma : (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x)) = Real.Gamma α := by
    simpa only [mul_comm] using (Real.Gamma_eq_integral hα).symm
  have h1 : (∫ t in Ioi (0 : ℝ), fracKernel α t * Real.exp (-s * t)) =
      (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-s * t)) / Real.Gamma α := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [fracKernel_def]
    ring
  rw [h1, div_eq_iff hΓ]
  have hsα : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs α).ne'
  have hint_eq : (∫ t in Ioi (0 : ℝ), t ^ (α - 1) * Real.exp (-s * t)) =
      s ^ (-α) * Real.Gamma α := by
    rw [← hgamma, hsub, Real.rpow_neg hs.le, inv_mul_cancel_left₀ hsα]
  rw [hint_eq]

end ConvolutionKernel

/-! ### 2. Runge–Kutta Methods, Stability Function, and Assumption 3.1 -/

section RungeKuttaSetup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stage and step equations of an `r`-stage Runge–Kutta method applied to `u' = f(t, u)`
(`\label{eq:RKmethod}`). -/
def IsRKStageStep {r : ℕ} (T : ButcherTableau r) (f : ℝ → E → E)
    (t₀ h : ℝ) (u₀ u₁ : E) (U : Fin r → E) : Prop :=
  (∀ i : Fin r,
    U i = u₀ + h • ∑ j : Fin r, T.matrix i j • f (t₀ + T.nodes j * h) (U j)) ∧
  u₁ = u₀ + h • ∑ j : Fin r, T.weights j • f (t₀ + T.nodes j * h) (U j)

/-- Unfolding lemma for `IsRKStageStep`. -/
theorem isRKStageStep_def {r : ℕ} (T : ButcherTableau r) (f : ℝ → E → E)
    (t₀ h : ℝ) (u₀ u₁ : E) (U : Fin r → E) :
    IsRKStageStep T f t₀ h u₀ u₁ U =
      ((∀ i : Fin r,
        U i = u₀ + h • ∑ j : Fin r, T.matrix i j • f (t₀ + T.nodes j * h) (U j)) ∧
      u₁ = u₀ + h • ∑ j : Fin r, T.weights j • f (t₀ + T.nodes j * h) (U j)) := rfl

end RungeKuttaSetup

/-- **Assumption 3.1 (`\label{assumption}`)**:
1. `A` is invertible (`IsUnit T.matrix.det`),
2. `‖R(i y)‖ ≤ 1` for all `y : ℝ`,
3. `R(z)` has no poles in `{z : ℂ | z.re < 1}`, i.e., `det(I - z A) ≠ 0` for `z.re < 1`. -/
def SatisfiesRKCQAssumption {r : ℕ} (T : ButcherTableau r) : Prop :=
  IsUnit T.matrix.det ∧
  (∀ y : ℝ, ‖T.stabilityFunction (Complex.I * y)‖ ≤ 1) ∧
  (∀ z : ℂ, z.re < 1 → (T.stabilityPencil z).det ≠ 0)

/-- Unfolding lemma for `SatisfiesRKCQAssumption`. -/
theorem satisfiesRKCQAssumption_def {r : ℕ} (T : ButcherTableau r) :
    SatisfiesRKCQAssumption T =
      (IsUnit T.matrix.det ∧
      (∀ y : ℝ, ‖T.stabilityFunction (Complex.I * y)‖ ≤ 1) ∧
      (∀ z : ℂ, z.re < 1 → (T.stabilityPencil z).det ≠ 0)) := rfl

/-- Any A-stable Runge–Kutta method with invertible `A` and no poles in `Re(z) < 1` satisfies
Assumption 3.1 (`\label{assumption}`). -/
theorem ButcherTableau.IsAStable.satisfiesRKCQAssumption_of_poleFree {r : ℕ} {T : ButcherTableau r}
    (hast : T.IsAStable) (hA : IsUnit T.matrix.det)
    (hpole : ∀ z : ℂ, z.re < 1 → (T.stabilityPencil z).det ≠ 0) :
    SatisfiesRKCQAssumption T := by
  refine ⟨hA, fun y ↦ ?_, hpole⟩
  rw [ButcherTableau.isAStable_iff] at hast
  exact (hast (Complex.I * y) (by simp)).2

/-- The 1-stage implicit midpoint rule satisfies Assumption 3.1 (`\label{assumption}`). -/
theorem implicitMidpointTableau_satisfiesRKCQAssumption :
    SatisfiesRKCQAssumption implicitMidpointTableau := by
  refine ButcherTableau.IsAStable.satisfiesRKCQAssumption_of_poleFree
    implicitMidpointTableau_isAStable ?_ ?_
  · rw [isUnit_iff_ne_zero, det_fin_one]
    simp
  · intro z hz
    rw [det_implicitMidpointTableau_stabilityPencil]
    intro h0
    have hz2 : z = 2 := by linear_combination -2 * h0
    rw [hz2] at hz
    norm_num at hz

/-! ### 3. Generating Matrix Function `γ(z)` and Sherman–Morrison Identity -/

/-- The RKCQ generating pencil `A + (z / (1 - z)) 𝟙 bᵀ` in `Matrix (Fin r) (Fin r) ℂ`. -/
noncomputable def rkcqGeneratingPencil {r : ℕ} (T : ButcherTableau r) (z : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  T.complexMatrix + (z / (1 - z)) • Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights

/-- Unfolding lemma for `rkcqGeneratingPencil`. -/
theorem rkcqGeneratingPencil_def {r : ℕ} (T : ButcherTableau r) (z : ℂ) :
    rkcqGeneratingPencil T z =
      T.complexMatrix + (z / (1 - z)) • Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights := rfl

/-- The RKCQ generating matrix function `γ(z) = (A + (z / (1 - z)) 𝟙 bᵀ)⁻¹` (Section 3.2). -/
noncomputable def rkcqGeneratingFun {r : ℕ} (T : ButcherTableau r) (z : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (rkcqGeneratingPencil T z)⁻¹

/-- Unfolding lemma for `rkcqGeneratingFun`. -/
theorem rkcqGeneratingFun_def {r : ℕ} (T : ButcherTableau r) (z : ℂ) :
    rkcqGeneratingFun T z = (rkcqGeneratingPencil T z)⁻¹ := rfl

/-- Identification of `rkcqGeneratingPencil` with `ButcherTableau.rkcqPencil`. -/
theorem rkcqGeneratingPencil_eq_rkcqPencil {r : ℕ} (T : ButcherTableau r) (z : ℂ) :
    rkcqGeneratingPencil T z = T.rkcqPencil z := by
  rw [rkcqGeneratingPencil_def, ButcherTableau.rkcqPencil_def]

/-- Identification of `rkcqGeneratingFun` with `ButcherTableau.rkcqSymbol`. -/
theorem rkcqGeneratingFun_eq_rkcqSymbol {r : ℕ} (T : ButcherTableau r) (z : ℂ) :
    rkcqGeneratingFun T z = T.rkcqSymbol z := by
  rw [rkcqGeneratingFun_def, ButcherTableau.rkcqSymbol_def, rkcqGeneratingPencil_eq_rkcqPencil]

private lemma vecMulVec_mul_inv_mul_vecMulVec_of_dotProduct_eq_one {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℂ} {b : Fin r → ℂ}
    (hunit : dotProduct b (A⁻¹ *ᵥ fun _ : Fin r ↦ (1 : ℂ)) = 1) :
    Matrix.vecMulVec (fun _ : Fin r ↦ (1 : ℂ)) b * A⁻¹ *
        Matrix.vecMulVec (fun _ : Fin r ↦ (1 : ℂ)) b =
      Matrix.vecMulVec (fun _ : Fin r ↦ (1 : ℂ)) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct] at hunit ⊢
  calc ∑ k : Fin r, (∑ l : Fin r, 1 * b l * A⁻¹ l k) * (1 * b j)
      = (∑ l : Fin r, b l * ∑ k : Fin r, A⁻¹ l k * 1) * b j := by
        simp only [one_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 * b j := by rw [hunit]

/-- **Sherman–Morrison generating function identity (Section 3.2, line 393)**:
when `A` is invertible, `bᵀ A⁻¹ 𝟙 = 1` (satisfied by every stiffly accurate method whose last row
of `A` equals `bᵀ`), and `z ≠ 1`,
`γ(z) = (A + (z / (1 - z)) 𝟙 bᵀ)⁻¹ = A⁻¹ - z A⁻¹ 𝟙 bᵀ A⁻¹`. -/
theorem rkcqGeneratingFun_eq_sub_of_stifflyAccurate {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det)
    (hunit : dotProduct T.weights (T.matrix⁻¹ *ᵥ fun _ ↦ 1) = 1)
    {z : ℂ} (hz : z ≠ 1) :
    rkcqGeneratingFun T z =
      T.complexMatrix⁻¹ -
        z • (T.complexMatrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights *
          T.complexMatrix⁻¹) := by
  have hAc : IsUnit T.complexMatrix.det := by
    have hmap : T.complexMatrix = RingHom.mapMatrix Complex.ofRealHom T.matrix := rfl
    rw [hmap, ← RingHom.map_det]
    exact hA.map Complex.ofRealHom
  have hAAinv : T.complexMatrix * T.complexMatrix⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAc
  have hunit_c : dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ fun _ ↦ 1) = 1 := by
    have hinv_c : T.complexMatrix⁻¹ = T.matrix⁻¹.map Complex.ofRealHom := by
      refine Matrix.inv_eq_right_inv ?_
      have hmap : T.complexMatrix = T.matrix.map Complex.ofRealHom := rfl
      rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hA]
      simp
    rw [hinv_c]
    have h1 : ((T.matrix⁻¹.map Complex.ofRealHom) *ᵥ fun _ ↦ (1 : ℂ)) =
        fun i ↦ ((T.matrix⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i : ℂ) := by
      ext i; simp [mulVec, dotProduct]
    rw [h1]
    have h2 : dotProduct T.complexWeights (fun i ↦ ((T.matrix⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) i : ℂ)) =
        ((dotProduct T.weights (T.matrix⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) : ℝ) : ℂ) := by
      simp [dotProduct, ButcherTableau.complexWeights_apply]
    rw [h2, hunit, Complex.ofReal_one]
  set U : Matrix (Fin r) (Fin r) ℂ := Matrix.vecMulVec (fun _ : Fin r ↦ (1 : ℂ)) T.complexWeights
  set c : ℂ := z / (1 - z)
  have hU2 : U * T.complexMatrix⁻¹ * U = U :=
    vecMulVec_mul_inv_mul_vecMulVec_of_dotProduct_eq_one hunit_c
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hcoeff : c - z - c * z = 0 := by
    dsimp only [c]
    field_simp [h1z]
    ring
  rw [rkcqGeneratingFun_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [rkcqGeneratingPencil_def]
  calc (T.complexMatrix + c • U) *
        (T.complexMatrix⁻¹ - z • (T.complexMatrix⁻¹ * U * T.complexMatrix⁻¹))
      = T.complexMatrix * T.complexMatrix⁻¹ -
          z • (T.complexMatrix * T.complexMatrix⁻¹ * U * T.complexMatrix⁻¹) +
          c • (U * T.complexMatrix⁻¹) -
          (c * z) • (U * T.complexMatrix⁻¹ * U * T.complexMatrix⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm z c, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        abel
    _ = 1 - z • (U * T.complexMatrix⁻¹) + c • (U * T.complexMatrix⁻¹) -
          (c * z) • (U * T.complexMatrix⁻¹) := by
        rw [hAAinv, Matrix.one_mul, hU2]
    _ = 1 + (c - z - c * z) • (U * T.complexMatrix⁻¹) := by
        rw [sub_smul, sub_smul]; abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- Counterexample showing that the simplified Sherman–Morrison formula
`γ(z) = A⁻¹ - z A⁻¹ 𝟙 bᵀ A⁻¹` fails for the implicit midpoint rule (where `bᵀ A⁻¹ 𝟙 = 2 ≠ 1`):
at `z = 1 / 2`, `γ_mid(1 / 2) = 2 / 3` whereas `A⁻¹ - (1 / 2) A⁻¹ 𝟙 bᵀ A⁻¹ = 0`. -/
theorem rkcqGeneratingFun_implicitMidpoint_ne_shermanMorrison :
    rkcqGeneratingFun implicitMidpointTableau (1 / 2) 0 0 ≠
      ((implicitMidpointTableau.complexMatrix⁻¹ -
        (1 / 2 : ℂ) • (implicitMidpointTableau.complexMatrix⁻¹ *
          Matrix.vecMulVec (fun _ ↦ 1) implicitMidpointTableau.complexWeights *
          implicitMidpointTableau.complexMatrix⁻¹)) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
  have hpencil : rkcqGeneratingPencil implicitMidpointTableau (1 / 2) =
      !![(3 / 2 : ℂ)] := by
    ext i j; fin_cases i; fin_cases j
    simp [rkcqGeneratingPencil_def, ButcherTableau.complexMatrix_apply,
      ButcherTableau.complexWeights_apply, Matrix.vecMulVec_apply]
    norm_num
  have hinv_p : (rkcqGeneratingPencil implicitMidpointTableau (1 / 2))⁻¹ =
      !![(2 / 3 : ℂ)] := by
    rw [hpencil]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp
  have hAinv : implicitMidpointTableau.complexMatrix⁻¹ = !![(2 : ℂ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [ButcherTableau.complexMatrix_apply, Matrix.mul_apply]
  rw [rkcqGeneratingFun_def, hinv_p, hAinv]
  simp [ButcherTableau.complexWeights_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, vecMul]

/-! ### 4. Cauchy-Integral and Unit-Interval Fractional RKCQ Weights -/

section FracWeights

open scoped Real Matrix.Norms.Operator

/-- The open right half-plane `{w : ℂ | 0 < w.re}`. -/
def rightHalfPlaneOpen : TopologicalSpace.Opens ℂ :=
  ⟨{w : ℂ | (0 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩

/-- Unfolding lemma for `rightHalfPlaneOpen`. -/
theorem rightHalfPlaneOpen_def :
    rightHalfPlaneOpen =
      ⟨{w : ℂ | (0 : ℝ) < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩ := rfl

/-- Membership characterization for `rightHalfPlaneOpen`. -/
@[simp] theorem mem_rightHalfPlaneOpen (w : ℂ) :
    w ∈ rightHalfPlaneOpen ↔ (0 : ℝ) < w.re := Iff.rfl

/-- Holomorphicity of `fracLaplace α s = s ^ (-α : ℂ)` on `rightHalfPlaneOpen`. -/
theorem differentiableOn_fracLaplace_rightHalfPlane (α : ℝ) :
    DifferentiableOn ℂ (fracLaplace α) (rightHalfPlaneOpen : Set ℂ) := by
  intro w hw
  have hw_re : (0 : ℝ) < w.re := hw
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  exact (differentiableAt_id.cpow (differentiableAt_const (-α : ℂ)) hslit).differentiableWithinAt

/-- Schwarz conjugate symmetry of `fracLaplace α` on the open right half-plane. -/
theorem fracLaplace_conj (α : ℝ) {w : ℂ} (hw : 0 < w.re) :
    fracLaplace α (star w) = star (fracLaplace α w) := by
  have hw_arg : Complex.arg w ≠ Real.pi := fun hpi ↦ by
    have h := Complex.norm_mul_cos_arg w
    rw [hpi, Real.cos_pi, mul_neg_one] at h
    linarith [norm_nonneg w]
  simpa [fracLaplace_def, Complex.star_def] using
    congrArg star (Complex.cpow_conj w (-α : ℂ) hw_arg).symm

/-- Complex RKCQ convolution weights for `K^{(α)}(s) = s^{-α}` on `rightHalfPlaneOpen`. -/
noncomputable def rkcqFracWeight {r : ℕ} (T : ButcherTableau r) (α R h : ℝ) (n : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  NumericalAnalysis.rkcqWeight T (fracLaplace α) rightHalfPlaneOpen
    (differentiableOn_fracLaplace_rightHalfPlane α) R h n

/-- Unfolding lemma for `rkcqFracWeight`. -/
theorem rkcqFracWeight_def {r : ℕ} (T : ButcherTableau r) (α R h : ℝ) (n : ℕ) :
    rkcqFracWeight T α R h n =
      NumericalAnalysis.rkcqWeight T (fracLaplace α) rightHalfPlaneOpen
        (differentiableOn_fracLaplace_rightHalfPlane α) R h n := rfl

/-- Real RKCQ convolution weights for `K^{(α)}(s) = s^{-α}` on `rightHalfPlaneOpen`. -/
noncomputable def rkcqFracWeightReal {r : ℕ} (T : ButcherTableau r) (α R h : ℝ) (n : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  NumericalAnalysis.rkcqWeightReal T (fracLaplace α) rightHalfPlaneOpen
    (differentiableOn_fracLaplace_rightHalfPlane α) R h n

/-- Unfolding lemma for `rkcqFracWeightReal`. -/
theorem rkcqFracWeightReal_def {r : ℕ} (T : ButcherTableau r) (α R h : ℝ) (n : ℕ) :
    rkcqFracWeightReal T α R h n =
      NumericalAnalysis.rkcqWeightReal T (fracLaplace α) rightHalfPlaneOpen
        (differentiableOn_fracLaplace_rightHalfPlane α) R h n := rfl

/-- Entrywise evaluation of `rkcqFracWeightReal` as the real part of `rkcqFracWeight`. -/
@[simp] theorem rkcqFracWeightReal_apply {r : ℕ} (T : ButcherTableau r) (α R h : ℝ)
    (n : ℕ) (i j : Fin r) :
    rkcqFracWeightReal T α R h n i j = (rkcqFracWeight T α R h n i j).re := by
  rw [rkcqFracWeightReal_def, NumericalAnalysis.rkcqWeightReal_apply, rkcqFracWeight_def]

/-- **Unit-interval integral formula for fractional RKCQ weights (eq. (28), lines 408–409)**:
for `0 < R`,
`W_n^{(α)} = R^{-n} ∫_0^1 e^{2 π i θ n} K^{(α)}(γ(R e^{-2 π i θ}) / h) dθ`. -/
theorem rkcqFracWeight_eq_unitIntervalIntegral {r : ℕ} (T : ButcherTableau r) (α : ℝ)
    {R : ℝ} (hR : 0 < R) (h : ℝ) (n : ℕ) :
    rkcqFracWeight T α R h n =
      ((R : ℂ) ^ (-(n : ℤ))) •
        ∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * θ * n) •
            NumericalAnalysis.rkcqKernelSymbol T (fracLaplace α) rightHalfPlaneOpen
              (differentiableOn_fracLaplace_rightHalfPlane α) h
              (R * Complex.exp (-2 * Real.pi * Complex.I * θ)) := by
  let F : ℂ → Matrix (Fin r) (Fin r) ℂ :=
    NumericalAnalysis.rkcqKernelSymbol T (fracLaplace α) rightHalfPlaneOpen
      (differentiableOn_fracLaplace_rightHalfPlane α) h
  let G : ℝ → Matrix (Fin r) (Fin r) ℂ := fun t ↦
    Complex.exp (-(t : ℂ) * Complex.I * n) • F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hcircle : (∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • F z) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (Complex.I * (R : ℂ) ^ (-(n : ℤ))) • G t := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hz_eq : circleMap 0 R t = (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) :=
      circleMap_zero R t
    have hz_ne : circleMap 0 R t ≠ 0 := hz_eq ▸ mul_ne_zero hR_ne (Complex.exp_ne_zero _)
    rw [deriv_circleMap 0 R t, smul_smul, smul_smul]
    congr 1
    · calc circleMap 0 R t * Complex.I * (1 / (circleMap 0 R t - 0) ^ (n + 1))
          = Complex.I * ((circleMap 0 R t) ^ n)⁻¹ := by
            rw [sub_zero, pow_succ', one_div]; field_simp [hz_ne]
        _ = Complex.I * (R : ℂ) ^ (-(n : ℤ)) * Complex.exp (-(t : ℂ) * Complex.I * n) := by
            rw [hz_eq, mul_pow, mul_inv, ← zpow_natCast (R : ℂ) n, ← _root_.zpow_neg (R : ℂ) n,
              ← Complex.exp_nat_mul, ← Complex.exp_neg]; ring
    · rw [hz_eq]
  have hmul : (∫ t in (0 : ℝ)..(2 * Real.pi), G t) =
      ((2 * Real.pi : ℂ) • ∫ u in (0 : ℝ)..1, G (2 * Real.pi * u)) := by
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hcomp := intervalIntegral.integral_comp_mul_left G (a := (0 : ℝ)) (b := 1) h2pi_ne
    rw [mul_zero, mul_one] at hcomp
    have hsmul := congrArg ((2 * Real.pi : ℝ) • ·) hcomp.symm
    rw [smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul, ← Complex.coe_smul] at hsmul
    push_cast at hsmul; exact hsmul
  have hsub : (∫ u in (0 : ℝ)..1, G (2 * Real.pi * u)) =
      ∫ θ in (0 : ℝ)..1, G (2 * Real.pi * (1 - θ)) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ G (2 * Real.pi * u)) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    rw [sub_self, sub_zero] at hc; exact hc.symm
  have hG_eq : ∀ θ : ℝ, G (2 * Real.pi * (1 - θ)) =
      Complex.exp (2 * Real.pi * Complex.I * θ * n) •
        F (R * Complex.exp (-2 * Real.pi * Complex.I * θ)) := fun θ ↦ by
    dsimp only [G]
    have hexp1 : Complex.exp (((2 * Real.pi * (1 - θ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * Complex.I * θ) := by
      rw [show ((2 * Real.pi * (1 - θ) : ℝ) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I * θ) by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    have hexp2 : Complex.exp (-((2 * Real.pi * (1 - θ) : ℝ) : ℂ) * Complex.I * n) =
        Complex.exp (2 * Real.pi * Complex.I * θ * n) := by
      rw [show -((2 * Real.pi * (1 - θ) : ℝ) : ℂ) * Complex.I * n =
          -((n : ℕ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I * θ * n by
          push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
        one_pow, inv_one, one_mul]
    rw [hexp1, hexp2]
  rw [rkcqFracWeight_def, NumericalAnalysis.rkcqWeight_def]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(0, R), (1 / (z - 0) ^ (n + 1)) • F z) = _
  rw [hcircle, intervalIntegral.integral_smul, hmul, hsub, smul_smul, smul_smul]
  have hcoeff : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (Complex.I * (R : ℂ) ^ (-(n : ℤ))) * (2 * Real.pi : ℂ) = (R : ℂ) ^ (-(n : ℤ)) := by
    have h1 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2, h1]
  rw [hcoeff]; congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ hG_eq θ

private lemma rkcq_rightHalfPlane_spec {r : ℕ} {T : ButcherTableau r}
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {r₀ h : ℝ} (hr₀ : r₀ < 1) (hh : 0 < h) :
    ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (rightHalfPlaneOpen : Set ℂ) := fun _ hz ↦
  ButcherTableau.spectrum_rkcqSymbol_subset_of_nonpos hA hast hinf hr₀ le_rfl hh
    (Metric.ball_subset_closedBall hz)

/-- Radius independence of `rkcqFracWeightReal` for `0 < R₁, R₂ < 1`. -/
theorem rkcqFracWeightReal_eq_of_radius {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R₁ R₂ h : ℝ} (hR1_pos : 0 < R₁) (hR1_lt : R₁ < 1) (hR2_pos : 0 < R₂) (hR2_lt : R₂ < 1)
    (hh : 0 < h) (α : ℝ) (n : ℕ) :
    rkcqFracWeightReal T α R₁ h n = rkcqFracWeightReal T α R₂ h n := by
  let r₀ : ℝ := (max R₁ R₂ + 1) / 2
  have hR1r : R₁ < r₀ := by dsimp [r₀]; linarith [le_max_left R₁ R₂, max_lt hR1_lt hR2_lt]
  have hR2r : R₂ < r₀ := by dsimp [r₀]; linarith [le_max_right R₁ R₂, max_lt hR1_lt hR2_lt]
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith [max_lt hR1_lt hR2_lt]
  rw [rkcqFracWeightReal_def, rkcqFracWeightReal_def, NumericalAnalysis.rkcqWeightReal_def,
    NumericalAnalysis.rkcqWeightReal_def, NumericalAnalysis.rkcqWeight_eq_of_radius hA hinf
      (differentiableOn_fracLaplace_rightHalfPlane α) hR1_pos hR2_pos hR1r hR2r hr₀_lt.le
      (rkcq_rightHalfPlane_spec hA hast hinf hr₀_lt hh) n]

/-- Every fractional RKCQ weight matrix `rkcqFracWeight` has purely real entries. -/
theorem im_rkcqFracWeight_eq_zero {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (α : ℝ) (n : ℕ) (i j : Fin r) :
    (rkcqFracWeight T α R h n i j).im = 0 :=
  NumericalAnalysis.im_rkcqWeight_eq_zero hA hinf
    (differentiableOn_fracLaplace_rightHalfPlane α) (fun _ hw ↦ by simpa using hw)
    (fun _ hw ↦ fracLaplace_conj α hw) hR0 (by linarith : R < (R + 1) / 2)
    (by linarith : (R + 1) / 2 ≤ 1)
    (rkcq_rightHalfPlane_spec hA hast hinf (by linarith : (R + 1) / 2 < 1) hh) n i j

/-- Lifting `rkcqFracWeightReal` back to `ℂ` recovers `rkcqFracWeight`. -/
theorem ofReal_rkcqFracWeightReal_eq {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (α : ℝ) (n : ℕ) :
    (rkcqFracWeightReal T α R h n).map Complex.ofRealHom = rkcqFracWeight T α R h n :=
  NumericalAnalysis.ofReal_rkcqWeightReal_eq hA hinf
    (differentiableOn_fracLaplace_rightHalfPlane α) (fun _ hw ↦ by simpa using hw)
    (fun _ hw ↦ fracLaplace_conj α hw) hR0 (by linarith : R < (R + 1) / 2)
    (by linarith : (R + 1) / 2 ≤ 1)
    (rkcq_rightHalfPlane_spec hA hast hinf (by linarith : (R + 1) / 2 < 1) hh) n

private lemma rkcqWeight_congr_fun {r : ℕ} {T : ButcherTableau r}
    {K₁ K₂ : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ}
    (hU₁ : DifferentiableOn ℂ K₁ (U : Set ℂ)) (hU₂ : DifferentiableOn ℂ K₂ (U : Set ℂ))
    (hK : ∀ w ∈ (U : Set ℂ), K₁ w = K₂ w)
    {R r₀ h : ℝ} (hR0 : 0 < R) (hRr : R < r₀)
    (hspec : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol z) ⊆ (U : Set ℂ)) (n : ℕ) :
    NumericalAnalysis.rkcqWeight T K₁ U hU₁ R h n =
      NumericalAnalysis.rkcqWeight T K₂ U hU₂ R h n := by
  rw [NumericalAnalysis.rkcqWeight_def, NumericalAnalysis.rkcqWeight_def]
  congr 1; rw [circleIntegral, circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hs := circleMap_mem_sphere (0 : ℂ) hR0.le θ
  have hz : circleMap 0 R θ ∈ Metric.ball (0 : ℂ) r₀ :=
    Metric.mem_ball.mpr (by rw [Metric.mem_sphere.mp hs]; exact hRr)
  congr 1
  rw [NumericalAnalysis.rkcqKernelSymbol_eq_of_subset (hspec _ hz),
    NumericalAnalysis.rkcqKernelSymbol_eq_of_subset (hspec _ hz)]
  have hfun : TauCeti.HolomorphicFunctions.of U K₁ hU₁ =
      TauCeti.HolomorphicFunctions.of U K₂ hU₂ := by
    ext w; simp [TauCeti.HolomorphicFunctions.of_apply, hK w.1 w.2]
  rw [hfun]

/-- **Semigroup / Cauchy-product property of fractional RKCQ weights**:
`∑_{m=0}^n W_m^{(α)} W_{n-m}^{(β)} = W_n^{(α + β)}` for `0 < R < 1` and `h > 0`. -/
theorem rkcqFracWeightReal_add {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (α β : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        rkcqFracWeightReal T α R h m * rkcqFracWeightReal T β R h (n - m) =
      rkcqFracWeightReal T (α + β) R h n := by
  have hspec := rkcq_rightHalfPlane_spec hA hast hinf (by linarith : (R + 1) / 2 < 1) hh
  have hU₁ := differentiableOn_fracLaplace_rightHalfPlane α
  have hU₂ := differentiableOn_fracLaplace_rightHalfPlane β
  have hU₁₂ : DifferentiableOn ℂ (fun w ↦ fracLaplace α w * fracLaplace β w)
      (rightHalfPlaneOpen : Set ℂ) := hU₁.mul hU₂
  have hmul := NumericalAnalysis.rkcqWeightReal_mul hA hinf hU₁ hU₂ hU₁₂
    (fun _ hw ↦ by simpa using hw) (fun _ hw ↦ fracLaplace_conj α hw)
    (fun _ hw ↦ fracLaplace_conj β hw) hR0 (by linarith : R < (R + 1) / 2)
    (by linarith : (R + 1) / 2 ≤ 1) hspec n
  simp only [rkcqFracWeightReal_def] at *; rw [← hmul]
  simp only [NumericalAnalysis.rkcqWeightReal_def]; congr 1
  refine rkcqWeight_congr_fun hU₁₂ (differentiableOn_fracLaplace_rightHalfPlane (α + β))
    (fun w hw ↦ ?_) hR0 (by linarith : R < (R + 1) / 2) hspec n
  have hw0 : w ≠ 0 := fun h0 ↦ absurd (h0 ▸ hw : (0 : ℝ) < (0 : ℂ).re) (by norm_num)
  simp only [fracLaplace_def]
  rw [show (-(α + β : ℝ) : ℂ) = (-α : ℂ) + (-β : ℂ) by push_cast; ring, Complex.cpow_add _ _ hw0]

/-- At `α = 0`, `K^{(0)}(s) = 1`, so `W_0^{(0)} = I` and `W_n^{(0)} = 0` for `n ≥ 1`. -/
theorem rkcqFracWeightReal_zero {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (n : ℕ) :
    rkcqFracWeightReal T 0 R h n = if n = 0 then 1 else 0 := by
  have hspec := rkcq_rightHalfPlane_spec hA hast hinf (by linarith : (R + 1) / 2 < 1) hh
  have hU1 : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (rightHalfPlaneOpen : Set ℂ) :=
    differentiableOn_const 1
  rw [show rkcqFracWeightReal T 0 R h n =
      NumericalAnalysis.rkcqWeightReal T (fun _ : ℂ ↦ (1 : ℂ)) rightHalfPlaneOpen hU1 R h n by
    simp only [rkcqFracWeightReal_def, NumericalAnalysis.rkcqWeightReal_def]; congr 1
    exact rkcqWeight_congr_fun (differentiableOn_fracLaplace_rightHalfPlane 0) hU1
      (fun _ _ ↦ by simp [fracLaplace_def]) hR0 (by linarith : R < (R + 1) / 2) hspec n]
  exact NumericalAnalysis.rkcqWeightReal_one hA hinf hU1 hR0 (by linarith : R < (R + 1) / 2)
    (by linarith : (R + 1) / 2 ≤ 1) hspec n

/-- At `α = -1`, `K^{(-1)}(s) = s`, so `W_0^{(-1)} = h⁻¹ A⁻¹` and
`W_n^{(-1)} = -(h⁻¹ R(∞)^{n-1}) A⁻¹ 𝟙 bᵀ A⁻¹` for `n ≥ 1`. -/
theorem rkcqFracWeightReal_neg_one {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (n : ℕ) :
    rkcqFracWeightReal T (-1) R h n =
      if n = 0 then (h⁻¹ : ℝ) • T.matrix⁻¹
      else -(h⁻¹ * T.stabilityAtInfinity ^ (n - 1)) •
        (T.matrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.weights * T.matrix⁻¹) := by
  have hspec := rkcq_rightHalfPlane_spec hA hast hinf (by linarith : (R + 1) / 2 < 1) hh
  have hUid : DifferentiableOn ℂ (id : ℂ → ℂ) (rightHalfPlaneOpen : Set ℂ) := differentiableOn_id
  rw [show rkcqFracWeightReal T (-1) R h n =
      NumericalAnalysis.rkcqWeightReal T id rightHalfPlaneOpen hUid R h n by
    simp only [rkcqFracWeightReal_def, NumericalAnalysis.rkcqWeightReal_def]; congr 1
    exact rkcqWeight_congr_fun (differentiableOn_fracLaplace_rightHalfPlane (-1)) hUid
      (fun _ _ ↦ by simp [fracLaplace_def]) hR0 (by linarith : R < (R + 1) / 2) hspec n]
  exact NumericalAnalysis.rkcqWeightReal_id hA hinf hUid hR0 (by linarith : R < (R + 1) / 2)
    (by linarith : (R + 1) / 2 ≤ 1) hspec n

end FracWeights

/-! ### 5. Lobatto IIIC Tableaux (Table 1) and RKCQ Operators -/

private lemma posSemidef_smul_vecMulVec {s : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin s → ℝ) :
    (c • Matrix.vecMulVec v v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hdot : dotProduct (star x) ((c • Matrix.vecMulVec v v) *ᵥ x) =
        c * (dotProduct v x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot]
    exact mul_nonneg hc (sq_nonneg _)

/-- 2-stage Lobatto IIIC Butcher tableau (`r = 2`, Table 1, `\label{tab:Lobatto}`). -/
noncomputable def lobattoIIIC2Tableau : ButcherTableau 2 :=
  ButcherTableau.lobattoIIIC2Tableau

/-- Unfolding lemma for `lobattoIIIC2Tableau`. -/
theorem lobattoIIIC2Tableau_def :
    lobattoIIIC2Tableau = ButcherTableau.lobattoIIIC2Tableau := rfl

/-- Node `0` of `lobattoIIIC2Tableau`. -/
@[simp] theorem lobattoIIIC2Tableau_nodes_zero : lobattoIIIC2Tableau.nodes 0 = 0 :=
  ButcherTableau.lobattoIIIC2Tableau_nodes_zero

/-- Node `1` of `lobattoIIIC2Tableau`. -/
@[simp] theorem lobattoIIIC2Tableau_nodes_one : lobattoIIIC2Tableau.nodes 1 = 1 :=
  ButcherTableau.lobattoIIIC2Tableau_nodes_one

/-- Weight entry formula for `lobattoIIIC2Tableau`. -/
@[simp] theorem lobattoIIIC2Tableau_weights_apply (i : Fin 2) :
    lobattoIIIC2Tableau.weights i = 1 / 2 :=
  ButcherTableau.lobattoIIIC2Tableau_weights_apply i

/-- Node bounds `c_j ∈ [0, 1]` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_nodes_mem_Icc (j : Fin 2) :
    lobattoIIIC2Tableau.nodes j ∈ Set.Icc (0 : ℝ) 1 :=
  ButcherTableau.lobattoIIIC2Tableau_nodes_mem_Icc j

/-- Explicit inverse of the 2-stage Lobatto IIIC coefficient matrix:
`A_2⁻¹ = [[1, 1], [-1, 1]]`. -/
theorem lobattoIIIC2Tableau_matrix_inv :
    lobattoIIIC2Tableau.matrix⁻¹ = !![(1 : ℝ), 1; -1, 1] :=
  ButcherTableau.lobattoIIIC2Tableau_matrix_inv

/-- `lobattoIIIC2Tableau` has invertible `A` and satisfies `bᵀ A⁻¹ 𝟙 = 1`. -/
theorem lobattoIIIC2Tableau_stifflyAccurate :
    IsUnit lobattoIIIC2Tableau.matrix.det ∧
      dotProduct lobattoIIIC2Tableau.weights (lobattoIIIC2Tableau.matrix⁻¹ *ᵥ fun _ ↦ 1) = 1 := by
  refine ⟨ButcherTableau.lobattoIIIC2Tableau_isUnit_det, ?_⟩
  rw [lobattoIIIC2Tableau_matrix_inv]
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  norm_num

/-- Stiff accuracy (`R(∞) = 0`) for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_stabilityAtInfinity :
    lobattoIIIC2Tableau.stabilityAtInfinity = 0 :=
  ButcherTableau.lobattoIIIC2Tableau_stabilityAtInfinity

/-- Explicit stability function of 2-stage Lobatto IIIC:
`R(z) = (1 - z + z² / 2)⁻¹` for `1 - z + z² / 2 ≠ 0`. -/
theorem lobattoIIIC2Tableau_stabilityFunction {z : ℂ} (hz : 1 - z + z ^ 2 / 2 ≠ 0) :
    lobattoIIIC2Tableau.stabilityFunction z = (1 - z + z ^ 2 / 2)⁻¹ :=
  ButcherTableau.lobattoIIIC2Tableau_stabilityFunction hz

/-- A-stability of 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_isAStable : lobattoIIIC2Tableau.IsAStable :=
  ButcherTableau.lobattoIIIC2Tableau_isAStable

/-- Strict imaginary-axis bound `‖R(i y)‖ < 1` for `y ≠ 0` on 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_norm_stabilityFunction_imag_lt {y : ℝ} (hy : y ≠ 0) :
    ‖lobattoIIIC2Tableau.stabilityFunction (Complex.I * y)‖ < 1 :=
  ButcherTableau.lobattoIIIC2Tableau_norm_stabilityFunction_imag_lt hy

/-- Quadrature order `B(2)` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_hasQuadratureOrder_two :
    lobattoIIIC2Tableau.HasQuadratureOrder 2 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk2
  interval_cases k <;> simp [Fin.sum_univ_two]

/-- Stage order `C(1)` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_hasStageOrder_one : lobattoIIIC2Tableau.HasStageOrder 1 :=
  ButcherTableau.lobattoIIIC2Tableau_hasStageOrder_one

/-- Classical order `2` for 2-stage Lobatto IIIC. -/
theorem lobattoIIIC2Tableau_isOrder_two : lobattoIIIC2Tableau.IsOrder 2 :=
  ButcherTableau.lobattoIIIC2Tableau_isOrder_two

/-- 2-stage Lobatto IIIC satisfies Assumption 3.1 (`\label{assumption}`). -/
theorem lobattoIIIC2Tableau_satisfiesRKCQAssumption :
    SatisfiesRKCQAssumption lobattoIIIC2Tableau := by
  refine ButcherTableau.IsAStable.satisfiesRKCQAssumption_of_poleFree
    lobattoIIIC2Tableau_isAStable lobattoIIIC2Tableau_stifflyAccurate.1 fun z hz h0 ↦ ?_
  have hdet : (lobattoIIIC2Tableau.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
    rw [lobattoIIIC2Tableau_def, ButcherTableau.lobattoIIIC2Tableau_def, Matrix.det_fin_two]
    simp [ButcherTableau.stabilityPencil_apply]
    ring
  rw [hdet] at h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im,
    sq, Complex.mul_im, Complex.zero_im, Complex.sub_re, Complex.add_re, Complex.one_re,
    Complex.div_ofNat_re, Complex.mul_re, Complex.zero_re] at him hre
  have hy0 : z.im = 0 := by
    rcases mul_eq_zero.mp (by linarith : z.im * (z.re - 1) = 0) with hy | hx
    · exact hy
    · linarith
  rw [hy0] at hre
  nlinarith [sq_nonneg (z.re - 1)]

/-- 3-stage Lobatto IIIC Butcher tableau (`r = 3`, Table 1, `\label{tab:Lobatto}`). -/
noncomputable def lobattoIIIC3Tableau : ButcherTableau 3 where
  nodes := ![0, 1 / 2, 1]
  matrix := !![1 / 6, -1 / 3, 1 / 6; 1 / 6, 5 / 12, -1 / 12; 1 / 6, 2 / 3, 1 / 6]
  weights := ![1 / 6, 2 / 3, 1 / 6]

/-- Unfolding lemma for `lobattoIIIC3Tableau`. -/
theorem lobattoIIIC3Tableau_def :
    lobattoIIIC3Tableau =
      { nodes := ![0, 1 / 2, 1]
        matrix := !![1 / 6, -1 / 3, 1 / 6; 1 / 6, 5 / 12, -1 / 12; 1 / 6, 2 / 3, 1 / 6]
        weights := ![1 / 6, 2 / 3, 1 / 6] } := rfl

/-- Weight entry formula for `lobattoIIIC3Tableau`. -/
@[simp] theorem lobattoIIIC3Tableau_weights_apply (i : Fin 3) :
    lobattoIIIC3Tableau.weights i = (![1 / 6, 2 / 3, 1 / 6] : Fin 3 → ℝ) i := rfl

/-- Node bounds `c_j ∈ [0, 1]` for 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_nodes_mem_Icc (j : Fin 3) :
    lobattoIIIC3Tableau.nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> simp [lobattoIIIC3Tableau]
  norm_num

/-- Stiff accuracy row identity `A_{3,·} = bᵀ` for 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_stifflyAccurate_row :
    lobattoIIIC3Tableau.matrix 2 = lobattoIIIC3Tableau.weights := by
  ext j; fin_cases j <;> rfl

/-- Explicit inverse of the 3-stage Lobatto IIIC coefficient matrix. -/
theorem lobattoIIIC3Tableau_matrix_inv :
    lobattoIIIC3Tableau.matrix⁻¹ =
      !![(3 : ℝ), 4, -1; -1, 0, 1; 1, -4, 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobattoIIIC3Tableau, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- `lobattoIIIC3Tableau` has invertible `A` and satisfies `bᵀ A⁻¹ 𝟙 = 1`. -/
theorem lobattoIIIC3Tableau_stifflyAccurate :
    IsUnit lobattoIIIC3Tableau.matrix.det ∧
      dotProduct lobattoIIIC3Tableau.weights (lobattoIIIC3Tableau.matrix⁻¹ *ᵥ fun _ ↦ 1) = 1 := by
  constructor
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp [lobattoIIIC3Tableau]; norm_num
  · rw [lobattoIIIC3Tableau_matrix_inv]
    simp [lobattoIIIC3Tableau, dotProduct, mulVec, Fin.sum_univ_three]
    norm_num

/-- Stiff accuracy (`R(∞) = 0`) for 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_stabilityAtInfinity :
    lobattoIIIC3Tableau.stabilityAtInfinity = 0 :=
  ButcherTableau.stabilityAtInfinity_eq_zero _ lobattoIIIC3Tableau_stifflyAccurate.1
    ⟨2, lobattoIIIC3Tableau_stifflyAccurate_row⟩

/-- Quadrature order `B(4)` for 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_hasQuadratureOrder_four :
    lobattoIIIC3Tableau.HasQuadratureOrder 4 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk4
  interval_cases k <;> simp [lobattoIIIC3Tableau, Fin.sum_univ_three] <;> norm_num

/-- Stage order `C(2)` for 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_hasStageOrder_two :
    lobattoIIIC3Tableau.HasStageOrder 2 := by
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk2
  interval_cases k <;> fin_cases i <;>
    simp [lobattoIIIC3Tableau, Fin.sum_univ_three] <;> norm_num

/-- Adjoint order `D(2)` for 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_hasAdjointOrder_two :
    lobattoIIIC3Tableau.HasAdjointOrder 2 := by
  rw [ButcherTableau.hasAdjointOrder_iff]
  intro j k hk1 hk2
  interval_cases k <;> fin_cases j <;>
    simp [lobattoIIIC3Tableau, Fin.sum_univ_three] <;> norm_num

/-- Classical order `4` for 3-stage Lobatto IIIC (`p ≤ q + r + 1`, `p ≤ 2q + 2`). -/
theorem lobattoIIIC3Tableau_isOrder_four :
    lobattoIIIC3Tableau.IsOrder 4 :=
  ButcherTableau.isOrder_of_simplifyingAssumptions
    lobattoIIIC3Tableau_hasQuadratureOrder_four
    lobattoIIIC3Tableau_hasStageOrder_two
    lobattoIIIC3Tableau_hasAdjointOrder_two (by omega) (by omega)

/-- Rank-one factorization `M_3 = (1 / 36) [1, -2, 1] [1, -2, 1]ᵀ` of the Burrage–Butcher
matrix of 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_burrageButcherMatrix_eq :
    lobattoIIIC3Tableau.burrageButcherMatrix =
      (1 / 36 : ℝ) • Matrix.vecMulVec ![1, -2, 1] ![1, -2, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobattoIIIC3Tableau, ButcherTableau.burrageButcherMatrix_apply] <;> norm_num

/-- Algebraic `B`-stability of 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_isAlgebraicallyStable :
    lobattoIIIC3Tableau.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff, lobattoIIIC3Tableau_burrageButcherMatrix_eq]
  refine ⟨fun i ↦ ?_, posSemidef_smul_vecMulVec (by norm_num) _⟩
  fin_cases i <;> simp
  norm_num

/-- Stability denominator polynomial `det(I - z A_3) = 1 - 3 z / 4 + z² / 4 - z³ / 24`. -/
theorem det_lobattoIIIC3Tableau_stabilityPencil (z : ℂ) :
    (lobattoIIIC3Tableau.stabilityPencil z).det =
      1 - 3 * z / 4 + z ^ 2 / 4 - z ^ 3 / 24 := by
  rw [Matrix.det_fin_three]
  simp [lobattoIIIC3Tableau, ButcherTableau.stabilityPencil_apply]
  ring

/-- Pole-freeness of 3-stage Lobatto IIIC on `{z : ℂ | z.re < 1}`. -/
theorem lobattoIIIC3Tableau_det_stabilityPencil_ne_zero {z : ℂ} (hz : z.re < 1) :
    (lobattoIIIC3Tableau.stabilityPencil z).det ≠ 0 := by
  rw [det_lobattoIIIC3Tableau_stabilityPencil]
  intro h0
  let w : ℝ := 1 - z.re
  let y : ℝ := z.im
  have hw : 0 < w := sub_pos.mpr hz
  have hz_eq : z = ((1 - w : ℝ) : ℂ) + (y : ℂ) * Complex.I :=
    Complex.ext (by simp [w]) (by simp [y])
  have h24 : 24 * (1 - 3 * z / 4 + z ^ 2 / 4 - z ^ 3 / 24) = 0 := by rw [h0, mul_zero]
  rw [hz_eq] at h24
  have hre := congrArg Complex.re h24
  have him := congrArg Complex.im h24
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.div_ofNat_im, Complex.zero_re, Complex.zero_im,
    pow_succ, pow_zero] at hre him
  have him_fac : y * (y ^ 2 - (3 * w ^ 2 + 6 * w + 9)) = 0 := by linarith
  rcases mul_eq_zero.mp him_fac with hy0 | hy2
  · rw [hy0] at hre
    nlinarith [sq_nonneg w]
  · have hy2' : y ^ 2 = 3 * w ^ 2 + 6 * w + 9 := sub_eq_zero.mp hy2
    nlinarith [sq_nonneg w, mul_pos hw (sq_pos_of_pos hw)]

/-- A-stability of 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_isAStable : lobattoIIIC3Tableau.IsAStable :=
  lobattoIIIC3Tableau_isAlgebraicallyStable.isAStable fun _ hz ↦
    lobattoIIIC3Tableau_det_stabilityPencil_ne_zero (lt_of_le_of_lt hz zero_lt_one)

/-- 3-stage Lobatto IIIC satisfies Assumption 3.1 (`\label{assumption}`). -/
theorem lobattoIIIC3Tableau_satisfiesRKCQAssumption :
    SatisfiesRKCQAssumption lobattoIIIC3Tableau :=
  ButcherTableau.IsAStable.satisfiesRKCQAssumption_of_poleFree
    lobattoIIIC3Tableau_isAStable lobattoIIIC3Tableau_stifflyAccurate.1
    fun _ hz ↦ lobattoIIIC3Tableau_det_stabilityPencil_ne_zero hz

/-- Explicit stability function of 3-stage Lobatto IIIC:
`R(z) = (1 + z / 4) / (1 - 3 z / 4 + z² / 4 - z³ / 24)`. -/
theorem lobattoIIIC3Tableau_stabilityFunction {z : ℂ}
    (hz : 1 - 3 * z / 4 + z ^ 2 / 4 - z ^ 3 / 24 ≠ 0) :
    lobattoIIIC3Tableau.stabilityFunction z =
      (1 + z / 4) / (1 - 3 * z / 4 + z ^ 2 / 4 - z ^ 3 / 24) := by
  have hz_det : (lobattoIIIC3Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_lobattoIIIC3Tableau_stabilityPencil]; exact hz
  rw [ButcherTableau.stabilityFunction_eq_det_div _ hz_det,
    det_lobattoIIIC3Tableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_three]
  simp [lobattoIIIC3Tableau, ButcherTableau.stabilityPencil_apply,
    ButcherTableau.complexWeights_apply]
  ring

/-- Strict imaginary-axis bound `‖R(i y)‖ < 1` for `y ≠ 0` on 3-stage Lobatto IIIC. -/
theorem lobattoIIIC3Tableau_norm_stabilityFunction_imag_lt {y : ℝ} (hy : y ≠ 0) :
    ‖lobattoIIIC3Tableau.stabilityFunction (Complex.I * y)‖ < 1 := by
  have hden : 1 - 3 * (Complex.I * y) / 4 + (Complex.I * y) ^ 2 / 4 -
      (Complex.I * y) ^ 3 / 24 ≠ 0 := by
    rw [← det_lobattoIIIC3Tableau_stabilityPencil]
    exact lobattoIIIC3Tableau_det_stabilityPencil_ne_zero (by simp)
  rw [lobattoIIIC3Tableau_stabilityFunction hden, norm_div,
    div_lt_one (norm_pos_iff.mpr hden), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.sub_im, Complex.one_im,
    Complex.div_ofNat_im, Complex.mul_im, pow_succ, pow_zero]
  have hy6 : 0 < y ^ 6 := pow_pos (sq_pos_iff.mpr hy) 3 |>.trans_eq (by ring)
  linarith

/-- 4-stage Lobatto IIIC Butcher tableau (`r = 4`, Table 1, `\label{tab:Lobatto}`). -/
noncomputable def lobattoIIIC4Tableau : ButcherTableau 4 where
  nodes := ![0, (5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, 1]
  matrix :=
    !![1 / 12, -Real.sqrt 5 / 12, Real.sqrt 5 / 12, -1 / 12;
       1 / 12, 1 / 4, (10 - 7 * Real.sqrt 5) / 60, Real.sqrt 5 / 60;
       1 / 12, (10 + 7 * Real.sqrt 5) / 60, 1 / 4, -Real.sqrt 5 / 60;
       1 / 12, 5 / 12, 5 / 12, 1 / 12]
  weights := ![1 / 12, 5 / 12, 5 / 12, 1 / 12]

/-- Unfolding lemma for `lobattoIIIC4Tableau`. -/
theorem lobattoIIIC4Tableau_def :
    lobattoIIIC4Tableau =
      { nodes := ![0, (5 - Real.sqrt 5) / 10, (5 + Real.sqrt 5) / 10, 1]
        matrix :=
          !![1 / 12, -Real.sqrt 5 / 12, Real.sqrt 5 / 12, -1 / 12;
             1 / 12, 1 / 4, (10 - 7 * Real.sqrt 5) / 60, Real.sqrt 5 / 60;
             1 / 12, (10 + 7 * Real.sqrt 5) / 60, 1 / 4, -Real.sqrt 5 / 60;
             1 / 12, 5 / 12, 5 / 12, 1 / 12]
        weights := ![1 / 12, 5 / 12, 5 / 12, 1 / 12] } := rfl

@[simp] theorem lobattoIIIC4Tableau_nodes_zero : lobattoIIIC4Tableau.nodes 0 = 0 := rfl
@[simp] theorem lobattoIIIC4Tableau_nodes_one :
    lobattoIIIC4Tableau.nodes 1 = (5 - Real.sqrt 5) / 10 := rfl
@[simp] theorem lobattoIIIC4Tableau_nodes_two :
    lobattoIIIC4Tableau.nodes 2 = (5 + Real.sqrt 5) / 10 := rfl
@[simp] theorem lobattoIIIC4Tableau_nodes_three : lobattoIIIC4Tableau.nodes 3 = 1 := rfl
@[simp] theorem lobattoIIIC4Tableau_weights_zero : lobattoIIIC4Tableau.weights 0 = 1 / 12 := rfl
@[simp] theorem lobattoIIIC4Tableau_weights_one : lobattoIIIC4Tableau.weights 1 = 5 / 12 := rfl
@[simp] theorem lobattoIIIC4Tableau_weights_two : lobattoIIIC4Tableau.weights 2 = 5 / 12 := rfl
@[simp] theorem lobattoIIIC4Tableau_weights_three : lobattoIIIC4Tableau.weights 3 = 1 / 12 := rfl

@[simp] theorem lobattoIIIC4Tableau_matrix_apply (i j : Fin 4) :
    lobattoIIIC4Tableau.matrix i j =
      (!![1 / 12, -Real.sqrt 5 / 12, Real.sqrt 5 / 12, -1 / 12;
          1 / 12, 1 / 4, (10 - 7 * Real.sqrt 5) / 60, Real.sqrt 5 / 60;
          1 / 12, (10 + 7 * Real.sqrt 5) / 60, 1 / 4, -Real.sqrt 5 / 60;
          1 / 12, 5 / 12, 5 / 12, 1 / 12] : Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

/-- Node bounds `c_j ∈ [0, 1]` for 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_nodes_mem_Icc (j : Fin 4) :
    lobattoIIIC4Tableau.nodes j ∈ Set.Icc (0 : ℝ) 1 := by
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs5 : Real.sqrt 5 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  fin_cases j <;> simp
  · constructor <;> linarith
  · constructor <;> linarith

/-- Stiff accuracy row identity `A_{4,·} = bᵀ` for 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_stifflyAccurate_row :
    lobattoIIIC4Tableau.matrix 3 = lobattoIIIC4Tableau.weights := by
  ext j; fin_cases j <;> rfl

private noncomputable def lobatto4Ainv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(6 : ℝ), (5 + 5 * Real.sqrt 5) / 2, (5 - 5 * Real.sqrt 5) / 2, 1;
     -(1 + Real.sqrt 5) / 2, 0, Real.sqrt 5, (1 - Real.sqrt 5) / 2;
     (-1 + Real.sqrt 5) / 2, -Real.sqrt 5, 0, (1 + Real.sqrt 5) / 2;
     -1, (-5 + 5 * Real.sqrt 5) / 2, (-5 - 5 * Real.sqrt 5) / 2, 6]

private lemma lobatto4_mul_inv : lobattoIIIC4Tableau.matrix * lobatto4Ainv = 1 := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobattoIIIC4Tableau, lobatto4Ainv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hs2] <;> norm_num

/-- Explicit inverse of the 4-stage Lobatto IIIC coefficient matrix. -/
theorem lobattoIIIC4Tableau_matrix_inv :
    lobattoIIIC4Tableau.matrix⁻¹ =
      !![(6 : ℝ), (5 + 5 * Real.sqrt 5) / 2, (5 - 5 * Real.sqrt 5) / 2, 1;
         -(1 + Real.sqrt 5) / 2, 0, Real.sqrt 5, (1 - Real.sqrt 5) / 2;
         (-1 + Real.sqrt 5) / 2, -Real.sqrt 5, 0, (1 + Real.sqrt 5) / 2;
         -1, (-5 + 5 * Real.sqrt 5) / 2, (-5 - 5 * Real.sqrt 5) / 2, 6] :=
  Matrix.inv_eq_right_inv lobatto4_mul_inv

/-- `lobattoIIIC4Tableau` has invertible `A` and satisfies `bᵀ A⁻¹ 𝟙 = 1`. -/
theorem lobattoIIIC4Tableau_stifflyAccurate :
    IsUnit lobattoIIIC4Tableau.matrix.det ∧
      dotProduct lobattoIIIC4Tableau.weights (lobattoIIIC4Tableau.matrix⁻¹ *ᵥ fun _ ↦ 1) = 1 := by
  have hdet : lobattoIIIC4Tableau.matrix.det * lobatto4Ainv.det = 1 := by
    rw [← Matrix.det_mul, lobatto4_mul_inv, Matrix.det_one]
  refine ⟨IsUnit.of_mul_eq_one _ hdet, ?_⟩
  rw [lobattoIIIC4Tableau_matrix_inv]
  simp [lobattoIIIC4Tableau, dotProduct, mulVec, Fin.sum_univ_four]; ring

/-- Stiff accuracy (`R(∞) = 0`) for 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_stabilityAtInfinity :
    lobattoIIIC4Tableau.stabilityAtInfinity = 0 :=
  ButcherTableau.stabilityAtInfinity_eq_zero _ lobattoIIIC4Tableau_stifflyAccurate.1
    ⟨3, lobattoIIIC4Tableau_stifflyAccurate_row⟩

/-- Quadrature order `B(6)` for 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_hasQuadratureOrder_six :
    lobattoIIIC4Tableau.HasQuadratureOrder 6 := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 5 ^ 4 = 25 := by linear_combination (Real.sqrt 5 ^ 2 + 5) * hs2
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk6
  interval_cases k <;> simp [lobattoIIIC4Tableau, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hs2, hs4] <;> norm_num

/-- Stage order `C(3)` for 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_hasStageOrder_three :
    lobattoIIIC4Tableau.HasStageOrder 3 := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs2]
  rw [ButcherTableau.hasStageOrder_iff]
  intro i k hk1 hk3
  interval_cases k <;> fin_cases i <;> simp [lobattoIIIC4Tableau, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hs2, hs3] <;> ring

/-- Adjoint order `D(3)` for 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_hasAdjointOrder_three :
    lobattoIIIC4Tableau.HasAdjointOrder 3 := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs2]
  rw [ButcherTableau.hasAdjointOrder_iff]
  intro j k hk1 hk3
  interval_cases k <;> fin_cases j <;> simp [lobattoIIIC4Tableau, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hs2, hs3] <;> ring

/-- Classical order `6` for 4-stage Lobatto IIIC (`p ≤ q + r + 1`, `p ≤ 2q + 2`). -/
theorem lobattoIIIC4Tableau_isOrder_six :
    lobattoIIIC4Tableau.IsOrder 6 :=
  ButcherTableau.isOrder_of_simplifyingAssumptions
    lobattoIIIC4Tableau_hasQuadratureOrder_six
    lobattoIIIC4Tableau_hasStageOrder_three
    lobattoIIIC4Tableau_hasAdjointOrder_three (by omega) (by omega)

/-- Rank-one factorization `M_4 = (1 / 144) v vᵀ` with `v = [1, -√5, √5, -1]` of the
Burrage–Butcher matrix of 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_burrageButcherMatrix_eq :
    lobattoIIIC4Tableau.burrageButcherMatrix =
      (1 / 144 : ℝ) • Matrix.vecMulVec ![1, -Real.sqrt 5, Real.sqrt 5, -1]
        ![1, -Real.sqrt 5, Real.sqrt 5, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobattoIIIC4Tableau, ButcherTableau.burrageButcherMatrix_apply] <;> ring_nf

/-- Algebraic `B`-stability of 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_isAlgebraicallyStable :
    lobattoIIIC4Tableau.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff, lobattoIIIC4Tableau_burrageButcherMatrix_eq]
  refine ⟨fun i ↦ ?_, posSemidef_smul_vecMulVec (by norm_num) _⟩
  fin_cases i <;> simp <;> norm_num

private noncomputable def lobatto4S : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 1, 0; 0, 1, 0, (Real.sqrt 5 : ℂ); 0, 1, 0, -(Real.sqrt 5 : ℂ); 1, 0, -1, 0]

private noncomputable def lobatto4SInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 0, 0, 1 / 2; 0, 1 / 2, 1 / 2, 0;
     1 / 2, 0, 0, -1 / 2; 0, (Real.sqrt 5 : ℂ) / 10, -(Real.sqrt 5 : ℂ) / 10, 0]

private noncomputable def lobatto4Arat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 12, 5 / 12, 1 / 12, -5 / 12; 1 / 12, 5 / 12, 1 / 12, 7 / 12;
     -1 / 12, -5 / 12, 1 / 12, -5 / 12; 1 / 60, -7 / 60, -1 / 60, 1 / 12]

private noncomputable def lobatto4Brat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 6, 5 / 6, 0, 0; 1 / 6, 5 / 6, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private lemma lobatto4SInv_mul_lobatto4S : lobatto4SInv * lobatto4S = 1 := by
  have hs2 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobatto4SInv, lobatto4S, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf
  simp only [hs2]; norm_num

private lemma det_conj_lobatto4S (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (lobatto4SInv * M * lobatto4S).det = M.det := by
  have h1 : lobatto4SInv.det * lobatto4S.det = 1 := by
    rw [← Matrix.det_mul, lobatto4SInv_mul_lobatto4S, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]; linear_combination M.det * h1

private lemma lobatto4_conj_matrix :
    lobatto4SInv * lobattoIIIC4Tableau.complexMatrix * lobatto4S = lobatto4Arat := by
  have hs2 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobatto4SInv, lobatto4S, lobatto4Arat, lobattoIIIC4Tableau,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hs2] <;> ring

private lemma lobatto4_conj_rankOne :
    lobatto4SInv * Matrix.vecMulVec (1 : Fin 4 → ℂ) lobattoIIIC4Tableau.complexWeights *
        lobatto4S =
      lobatto4Brat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lobatto4SInv, lobatto4S, lobatto4Brat, lobattoIIIC4Tableau,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> ring

/-- Stability denominator polynomial
`det(I - z A_4) = 1 - 2 z / 3 + z² / 5 - z³ / 30 + z⁴ / 360`. -/
theorem det_lobattoIIIC4Tableau_stabilityPencil (z : ℂ) :
    (lobattoIIIC4Tableau.stabilityPencil z).det =
      1 - 2 * z / 3 + z ^ 2 / 5 - z ^ 3 / 30 + z ^ 4 / 360 := by
  have hconj : lobatto4SInv * lobattoIIIC4Tableau.stabilityPencil z * lobatto4S =
      1 - z • lobatto4Arat := by
    rw [ButcherTableau.stabilityPencil_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      lobatto4SInv_mul_lobatto4S, Matrix.mul_smul, Matrix.smul_mul, lobatto4_conj_matrix]
  rw [← det_conj_lobatto4S, hconj, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [lobatto4Arat, Matrix.det_fin_three, Fin.succAbove]; ring

/-- Explicit stability function of 4-stage Lobatto IIIC:
`R(z) = (1 + z / 3 + z² / 30) / (1 - 2 z / 3 + z² / 5 - z³ / 30 + z⁴ / 360)`. -/
theorem lobattoIIIC4Tableau_stabilityFunction {z : ℂ}
    (hz : 1 - 2 * z / 3 + z ^ 2 / 5 - z ^ 3 / 30 + z ^ 4 / 360 ≠ 0) :
    lobattoIIIC4Tableau.stabilityFunction z =
      (1 + z / 3 + z ^ 2 / 30) /
        (1 - 2 * z / 3 + z ^ 2 / 5 - z ^ 3 / 30 + z ^ 4 / 360) := by
  have hz_det : (lobattoIIIC4Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_lobattoIIIC4Tableau_stabilityPencil]; exact hz
  rw [ButcherTableau.stabilityFunction_eq_det_div _ hz_det,
    det_lobattoIIIC4Tableau_stabilityPencil]
  congr 1
  have hconj : lobatto4SInv * (lobattoIIIC4Tableau.stabilityPencil z +
        z • Matrix.vecMulVec 1 lobattoIIIC4Tableau.complexWeights) * lobatto4S =
      1 - z • lobatto4Arat + z • lobatto4Brat := by
    rw [ButcherTableau.stabilityPencil_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, lobatto4SInv_mul_lobatto4S,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      lobatto4_conj_matrix, lobatto4_conj_rankOne]
  rw [← det_conj_lobatto4S, hconj, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [lobatto4Arat, lobatto4Brat, Matrix.det_fin_three, Fin.succAbove]; ring

/-- Pole-freeness of 4-stage Lobatto IIIC on `{z : ℂ | z.re < 1}`. -/
theorem lobattoIIIC4Tableau_det_stabilityPencil_ne_zero {z : ℂ} (hz : z.re < 1) :
    (lobattoIIIC4Tableau.stabilityPencil z).det ≠ 0 := by
  rw [det_lobattoIIIC4Tableau_stabilityPencil]
  intro h0
  let w : ℝ := 1 - z.re
  let y : ℝ := z.im
  have hw : 0 < w := sub_pos.mpr hz
  have hz_eq : z = ((1 - w : ℝ) : ℂ) + (y : ℂ) * Complex.I :=
    Complex.ext (by simp [w]) (by simp [y])
  have h360 : 360 * (1 - 2 * z / 3 + z ^ 2 / 5 - z ^ 3 / 30 + z ^ 4 / 360) = 0 := by
    rw [h0, mul_zero]
  rw [hz_eq] at h360
  have hre := congrArg Complex.re h360
  have him := congrArg Complex.im h360
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.div_ofNat_im, Complex.zero_re, Complex.zero_im,
    pow_succ, pow_zero] at hre him
  have him_fac : 4 * y * ((w + 2) * y ^ 2 - (w ^ 3 + 6 * w ^ 2 + 21 * w + 32)) = 0 := by linarith
  have hre_val : w ^ 4 + 8 * w ^ 3 - 6 * w ^ 2 * y ^ 2 + 42 * w ^ 2 -
      24 * w * y ^ 2 + 128 * w + y ^ 4 - 42 * y ^ 2 + 181 = 0 := by linarith
  rcases mul_eq_zero.mp him_fac with h4y | hy2
  · have hy0 : y = 0 := by linarith only [h4y]
    rw [hy0] at hre_val
    have hw4 : 0 < w ^ 4 + 8 * w ^ 3 + 42 * w ^ 2 + 128 * w + 181 := by positivity
    linarith only [hre_val, hw4]
  · have hid : (w + 2) ^ 2 * (w ^ 4 + 8 * w ^ 3 - 6 * w ^ 2 * y ^ 2 + 42 * w ^ 2 -
        24 * w * y ^ 2 + 128 * w + y ^ 4 - 42 * y ^ 2 + 181) =
        ((w + 2) * y ^ 2 - (w ^ 3 + 6 * w ^ 2 + 21 * w + 32)) *
          (w * y ^ 2 + 2 * y ^ 2 - 5 * w ^ 3 - 30 * w ^ 2 - 69 * w - 52) -
        4 * (w ^ 6 + 12 * w ^ 5 + 69 * w ^ 4 + 232 * w ^ 3 + 465 * w ^ 2 +
          516 * w + 235) := by ring
    rw [hre_val, hy2, mul_zero, zero_mul, zero_sub] at hid
    have hw_poly : 0 < w ^ 6 + 12 * w ^ 5 + 69 * w ^ 4 + 232 * w ^ 3 + 465 * w ^ 2 +
        516 * w + 235 := by positivity
    linarith only [hid, hw_poly]

/-- A-stability of 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_isAStable : lobattoIIIC4Tableau.IsAStable :=
  lobattoIIIC4Tableau_isAlgebraicallyStable.isAStable fun _ hz ↦
    lobattoIIIC4Tableau_det_stabilityPencil_ne_zero (lt_of_le_of_lt hz zero_lt_one)

/-- 4-stage Lobatto IIIC satisfies Assumption 3.1 (`\label{assumption}`). -/
theorem lobattoIIIC4Tableau_satisfiesRKCQAssumption :
    SatisfiesRKCQAssumption lobattoIIIC4Tableau :=
  ButcherTableau.IsAStable.satisfiesRKCQAssumption_of_poleFree
    lobattoIIIC4Tableau_isAStable lobattoIIIC4Tableau_stifflyAccurate.1
    fun _ hz ↦ lobattoIIIC4Tableau_det_stabilityPencil_ne_zero hz

/-- Strict imaginary-axis bound `‖R(i y)‖ < 1` for `y ≠ 0` on 4-stage Lobatto IIIC. -/
theorem lobattoIIIC4Tableau_norm_stabilityFunction_imag_lt {y : ℝ} (hy : y ≠ 0) :
    ‖lobattoIIIC4Tableau.stabilityFunction (Complex.I * y)‖ < 1 := by
  have hden_ne : 1 - 2 * (Complex.I * y) / 3 + (Complex.I * y) ^ 2 / 5 -
      (Complex.I * y) ^ 3 / 30 + (Complex.I * y) ^ 4 / 360 ≠ 0 := by
    rw [← det_lobattoIIIC4Tableau_stabilityPencil]
    exact lobattoIIIC4Tableau_det_stabilityPencil_ne_zero (by simp)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hI2]; ring
  have hnum : 1 + Complex.I * y / 3 + (Complex.I * y) ^ 2 / 30 =
      ((1 - y ^ 2 / 30 : ℝ) : ℂ) + ((y / 3 : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, hI2]; push_cast; ring
  have hden : 1 - 2 * (Complex.I * y) / 3 + (Complex.I * y) ^ 2 / 5 -
      (Complex.I * y) ^ 3 / 30 + (Complex.I * y) ^ 4 / 360 =
      ((1 - y ^ 2 / 5 + y ^ 4 / 360 : ℝ) : ℂ) +
        ((-2 * y / 3 + y ^ 3 / 30 : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, mul_pow, mul_pow, hI2, hI3, hI4]; push_cast; ring
  rw [lobattoIIIC4Tableau_stabilityFunction hden_ne, hnum, hden, norm_div,
    div_lt_one (norm_pos_iff.mpr (hden ▸ hden_ne)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add]
  have hy8 : 0 < y ^ 8 := pow_pos (sq_pos_iff.mpr hy) 4 |>.trans_eq (by ring)
  linarith

section RKCQOperators
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Retarded RKCQ operator `(𝓙^α_- f)_k^i = ∑_{n=0}^k ∑_{j=1}^r [W_n^{(α)}]_{ij} f_{k-n}^j`
(`\label{RKConQua}`, `\label{RKConQua2}`). -/
def rkcqRetarded {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) : E :=
  ∑ n ∈ Finset.range (k + 1), ∑ j : Fin r, W n i j • f (k - n) j

/-- Unfolding lemma for `rkcqRetarded`. -/
theorem rkcqRetarded_def {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    rkcqRetarded W f k i =
      ∑ n ∈ Finset.range (k + 1), ∑ j : Fin r, W n i j • f (k - n) j := rfl

/-- Advanced RKCQ operator `(𝓙^α_+ f)_k^i = ∑_{n=0}^{N-k} ∑_{j=1}^r ([W_n^{(α)}]ᵀ)_{ij} f_{k+n}^j`
(`\label{RKConQuaPlus}`). -/
def rkcqAdvanced {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ) (N : ℕ)
    (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) : E :=
  ∑ n ∈ Finset.range (N + 1 - k), ∑ j : Fin r, W n j i • f (k + n) j

/-- Unfolding lemma for `rkcqAdvanced`. -/
theorem rkcqAdvanced_def {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ) (N : ℕ)
    (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    rkcqAdvanced W N f k i =
      ∑ n ∈ Finset.range (N + 1 - k), ∑ j : Fin r, W n j i • f (k + n) j := rfl

end RKCQOperators

/-- Trapezoidal FFT approximation of the RKCQ convolution weights (`\label{TR}`, Algorithm 1):
given diagonalizations `γ(z_ℓ) = V_ℓ diag(d_ℓ) V_ℓ⁻¹` at `z_ℓ = λ e^{-2 π i ℓ / (N + 1)}`,
computes `W_n^{(α)} ≈ (λ^{-n} / (N + 1)) ∑_{ℓ=0}^N z_ℓ^{-n} V_ℓ K^{(α)}(diag(d_ℓ)/h) V_ℓ⁻¹`. -/
noncomputable def rkcqTrapezoidalWeight {r : ℕ} (α h lam : ℝ) (N n : ℕ)
    (V : Fin (N + 1) → Matrix (Fin r) (Fin r) ℂ)
    (d : Fin (N + 1) → Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  ((lam : ℂ) ^ (-(n : ℤ)) / ((N + 1 : ℕ) : ℂ)) •
    ∑ l : Fin (N + 1),
      let zl : ℂ := (lam : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
      (zl ^ (-(n : ℤ))) •
        (V l * Matrix.diagonal (fun i ↦ fracLaplace α (d l i / (h : ℂ))) * (V l)⁻¹)

/-- Unfolding lemma for `rkcqTrapezoidalWeight`. -/
theorem rkcqTrapezoidalWeight_def {r : ℕ} (α h lam : ℝ) (N n : ℕ)
    (V : Fin (N + 1) → Matrix (Fin r) (Fin r) ℂ)
    (d : Fin (N + 1) → Fin r → ℂ) :
    rkcqTrapezoidalWeight α h lam N n V d =
      ((lam : ℂ) ^ (-(n : ℤ)) / ((N + 1 : ℕ) : ℂ)) •
        ∑ l : Fin (N + 1),
          let zl : ℂ := (lam : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
          (zl ^ (-(n : ℤ))) •
            (V l * Matrix.diagonal (fun i ↦ fracLaplace α (d l i / (h : ℂ))) * (V l)⁻¹) := rfl

section TrapezoidalFFT

open scoped Matrix.Norms.Operator

private lemma aeval_conj_eq {r : ℕ} {V M : Matrix (Fin r) (Fin r) ℂ}
    (hV1 : V * V⁻¹ = 1) (hV2 : V⁻¹ * V = 1) (p : Polynomial ℂ) :
    Polynomial.aeval (V * M * V⁻¹) p = V * Polynomial.aeval M p * V⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.mul_smul]
      congr 1
      induction n with
      | zero => simp [hV1]
      | succ k hk =>
          rw [pow_succ, pow_succ, hk]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V⁻¹ V, hV2, Matrix.one_mul]

private lemma aeval_diagonal_eq {r : ℕ} (e : Fin r → ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal e) p = Matrix.diagonal (fun i ↦ p.eval (e i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq, Matrix.diagonal_add]
  | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.diagonal_pow]
      rw [← Matrix.diagonal_smul]; rfl

private lemma dslope_poly_remainder_list {U : TopologicalSpace.Opens ℂ} (L : List ℂ)
    (hL : ∀ μ ∈ L, μ ∈ (U : Set ℂ)) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U : Set ℂ)) :
    ∃ (Q : Polynomial ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (U : Set ℂ) ∧
        ∀ z ∈ (U : Set ℂ),
          f z = Q.eval z + (L.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.eval z * g z := by
  induction L generalizing f with
  | nil => exact ⟨0, f, hf, fun z _ ↦ by simp⟩
  | cons μ L' ih =>
      have hμU : μ ∈ (U : Set ℂ) := hL μ (List.mem_cons.mpr (Or.inl rfl))
      have hdf : DifferentiableOn ℂ (dslope f μ) (U : Set ℂ) :=
        (Complex.differentiableOn_dslope (U.isOpen.mem_nhds hμU)).mpr hf
      obtain ⟨Q', g, hg, hdecomp⟩ := ih (fun ν hν ↦ hL ν (List.mem_cons.mpr (Or.inr hν))) hdf
      refine ⟨Polynomial.C (f μ) + (Polynomial.X - Polynomial.C μ) * Q', g, hg, fun z hz ↦ ?_⟩
      have hslope : (z - μ) * dslope f μ z = f z - f μ := sub_smul_dslope f μ z
      have hz_eq : f z = f μ + (z - μ) * dslope f μ z := by linear_combination -hslope
      rw [hz_eq, hdecomp z hz]
      simp only [List.map_cons, List.prod_cons, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring

private lemma spectrum_conj_diagonal_subset {r : ℕ} {V : Matrix (Fin r) (Fin r) ℂ}
    (hV : IsUnit V.det) (e : Fin r → ℂ) :
    spectrum ℂ (V * Matrix.diagonal e * V⁻¹) ⊆ Set.range e := by
  have hV1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  have hV2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  intro μ hμ; by_contra hnot
  have hne : ∀ i : Fin r, μ - e i ≠ 0 := fun i h0 ↦ hnot ⟨i, (sub_eq_zero.mp h0).symm⟩
  let D1 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ μ - e i)
  let D2 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (μ - e i)⁻¹)
  have hdiag12 : D1 * D2 = 1 ∧ D2 * D1 = 1 := by
    constructor <;>
    · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      first | exact mul_inv_cancel₀ (hne i) | exact inv_mul_cancel₀ (hne i)
  have halg : algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) μ - V * Matrix.diagonal e * V⁻¹ =
      V * D1 * V⁻¹ := by
    calc algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) μ - V * Matrix.diagonal e * V⁻¹
        = V * (μ • (1 : Matrix (Fin r) (Fin r) ℂ)) * V⁻¹ - V * Matrix.diagonal e * V⁻¹ := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV1]
      _ = V * D1 * V⁻¹ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j; by_cases hij : i = j <;> simp [D1, hij]
  have h1 : (V * D1 * V⁻¹) * (V * D2 * V⁻¹) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V, hV2, Matrix.one_mul, ← Matrix.mul_assoc D1 D2, hdiag12.1,
      Matrix.one_mul]
    exact hV1
  have h2 : (V * D2 * V⁻¹) * (V * D1 * V⁻¹) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V, hV2, Matrix.one_mul, ← Matrix.mul_assoc D2 D1, hdiag12.2,
      Matrix.one_mul]
    exact hV1
  exact (spectrum.notMem_iff.mpr ⟨Units.mk _ (V * D2 * V⁻¹) (halg ▸ h1) (halg ▸ h2), rfl⟩) hμ

private lemma holomorphicCalculusOn_conj_diagonal {r : ℕ} {V : Matrix (Fin r) (Fin r) ℂ}
    (hV : IsUnit V.det) (e : Fin r → ℂ) {K : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ}
    (hK : DifferentiableOn ℂ K (U : Set ℂ)) (heU : ∀ i : Fin r, e i ∈ (U : Set ℂ))
    (hspec : spectrum ℂ (V * Matrix.diagonal e * V⁻¹) ⊆ (U : Set ℂ)) :
    TauCeti.holomorphicCalculusOn (V * Matrix.diagonal e * V⁻¹) U hspec
        (TauCeti.HolomorphicFunctions.of U K hK) =
      V * Matrix.diagonal (fun i ↦ K (e i)) * V⁻¹ := by
  let M : Matrix (Fin r) (Fin r) ℂ := V * Matrix.diagonal e * V⁻¹
  let L : List ℂ := List.ofFn e
  let P : Polynomial ℂ := (L.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod
  have hLU : ∀ μ ∈ L, μ ∈ (U : Set ℂ) := fun μ hμ ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hμ; exact heU i
  obtain ⟨Q, g, hg, hdecomp⟩ := dslope_poly_remainder_list L hLU hK
  have hP_eval : ∀ i : Fin r, P.eval (e i) = 0 := fun i ↦ by
    have hfac : Polynomial.X - Polynomial.C (e i) ∈
        L.map (fun μ ↦ Polynomial.X - Polynomial.C μ) :=
      List.mem_map.mpr ⟨e i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
    simp only [P, Polynomial.eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨_, hfac, by simp⟩)
  have hV1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  have hV2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have hPM : Polynomial.aeval M P = 0 := by
    dsimp [M]; rw [aeval_conj_eq hV1 hV2, aeval_diagonal_eq]; simp [hP_eval]
  have hfun : TauCeti.HolomorphicFunctions.of U K hK =
      TauCeti.HolomorphicFunctions.of U (fun z ↦ Q.eval z) Q.differentiable.differentiableOn +
        TauCeti.HolomorphicFunctions.of U (fun z ↦ P.eval z) P.differentiable.differentiableOn *
          TauCeti.HolomorphicFunctions.of U g hg := by
    ext w; simp [TauCeti.HolomorphicFunctions.of_apply, P, hdecomp w.1 w.2]
  rw [hfun, map_add, map_mul, TauCeti.holomorphicCalculusOn_polynomial,
    TauCeti.holomorphicCalculusOn_polynomial, hPM, zero_mul, add_zero,
    aeval_conj_eq hV1 hV2, aeval_diagonal_eq]
  rw [show (fun i ↦ Q.eval (e i)) = (fun i ↦ K (e i)) from funext fun i ↦ by
    have hi := hdecomp (e i) (heU i)
    rw [hP_eval i, zero_mul, add_zero] at hi
    exact hi.symm]

/-- **Diagonalized RKCQ trapezoidal FFT identity (`\label{TR}`, Algorithm 1)**:
when `γ(z_ℓ) = V_ℓ diag(d_ℓ) V_ℓ⁻¹` with `Re(d_{ℓ,i} / h) > 0`, `rkcqTrapezoidalWeight`
evaluates the exact RKCQ kernel symbol `(λ^{-n} / (N + 1)) ∑_{ℓ=0}^N z_ℓ^{-n} K^{(α)}(γ(z_ℓ)/h)`. -/
theorem rkcqTrapezoidalWeight_eq_diagonalized_sum {r : ℕ} (T : ButcherTableau r) (α h lam : ℝ)
    (N n : ℕ) (V : Fin (N + 1) → Matrix (Fin r) (Fin r) ℂ) (d : Fin (N + 1) → Fin r → ℂ)
    (hV : ∀ l : Fin (N + 1), IsUnit (V l).det)
    (hdiag : ∀ l : Fin (N + 1),
      let zl : ℂ := (lam : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
      T.rkcqSymbol zl = V l * Matrix.diagonal (d l) * (V l)⁻¹)
    (hd_re : ∀ l : Fin (N + 1), ∀ i : Fin r, 0 < (d l i / (h : ℂ)).re) :
    rkcqTrapezoidalWeight α h lam N n V d =
      ((lam : ℂ) ^ (-(n : ℤ)) / ((N + 1 : ℕ) : ℂ)) •
        ∑ l : Fin (N + 1),
          let zl : ℂ := (lam : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
          (zl ^ (-(n : ℤ))) •
            NumericalAnalysis.rkcqKernelSymbol T (fracLaplace α) rightHalfPlaneOpen
              (differentiableOn_fracLaplace_rightHalfPlane α) h zl := by
  rw [rkcqTrapezoidalWeight_def]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only; congr 1
  set zl : ℂ := (lam : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
  have hscaled : (h⁻¹ : ℂ) • T.rkcqSymbol zl =
      V l * Matrix.diagonal (fun i ↦ d l i / (h : ℂ)) * (V l)⁻¹ := by
    rw [hdiag l, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    simp only [Pi.smul_def, smul_eq_mul, inv_mul_eq_div]
  have hspec : spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol zl) ⊆ (rightHalfPlaneOpen : Set ℂ) := by
    rw [hscaled]
    refine (spectrum_conj_diagonal_subset (hV l) _).trans ?_
    rintro w ⟨i, rfl⟩; exact hd_re l i
  rw [NumericalAnalysis.rkcqKernelSymbol_eq_of_subset hspec]; simp_rw [hscaled]
  exact (holomorphicCalculusOn_conj_diagonal (hV l) _
    (differentiableOn_fracLaplace_rightHalfPlane α) (fun i ↦ hd_re l i) _).symm

/-- **Exponential-node form of Algorithm 1 (`\label{TR}`)**:
writing `θ_ℓ = ℓ / (N + 1)` and `z_ℓ = λ e^{-2 π i θ_ℓ}` for `λ ≠ 0`, `rkcqTrapezoidalWeight`
evaluates to `(λ^{-2n} / (N + 1)) ∑_{ℓ=0}^N e^{2 π i θ_ℓ n} K^{(α)}(γ(λ e^{-2 π i θ_ℓ}) / h)`,
matching the printed double `λ^{-n}` and `z_ℓ^{-n}` scaling of eq. `(28)` (line 410). -/
theorem rkcqTrapezoidalWeight_eq_exp_sum {r : ℕ} (T : ButcherTableau r) (α h : ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (N n : ℕ)
    (V : Fin (N + 1) → Matrix (Fin r) (Fin r) ℂ) (d : Fin (N + 1) → Fin r → ℂ)
    (hV : ∀ l : Fin (N + 1), IsUnit (V l).det)
    (hdiag : ∀ l : Fin (N + 1),
      let θl : ℝ := ((l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
      T.rkcqSymbol ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * θl)) =
        V l * Matrix.diagonal (d l) * (V l)⁻¹)
    (hd_re : ∀ l : Fin (N + 1), ∀ i : Fin r, 0 < (d l i / (h : ℂ)).re) :
    rkcqTrapezoidalWeight α h lam N n V d =
      ((lam : ℂ) ^ (-(2 * (n : ℤ))) / ((N + 1 : ℕ) : ℂ)) •
        ∑ l : Fin (N + 1),
          let θl : ℝ := ((l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
          Complex.exp (2 * Real.pi * Complex.I * θl * n) •
            NumericalAnalysis.rkcqKernelSymbol T (fracLaplace α) rightHalfPlaneOpen
              (differentiableOn_fracLaplace_rightHalfPlane α) h
              ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * θl)) := by
  have hdiag' : ∀ l : Fin (N + 1),
      T.rkcqSymbol ((lam : ℂ) * Complex.exp
        (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))) =
        V l * Matrix.diagonal (d l) * (V l)⁻¹ := fun l ↦ by
    convert hdiag l using 3; push_cast; ring
  rw [rkcqTrapezoidalWeight_eq_diagonalized_sum T α h lam N n V d hV hdiag' hd_re]
  set K := NumericalAnalysis.rkcqKernelSymbol T (fracLaplace α) rightHalfPlaneOpen
    (differentiableOn_fracLaplace_rightHalfPlane α) h
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hsum : (∑ l : Fin (N + 1),
        let zl : ℂ := (lam : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
        (zl ^ (-(n : ℤ))) • K zl) =
      (lam : ℂ) ^ (-(n : ℤ)) • ∑ l : Fin (N + 1),
        let θl : ℝ := ((l : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
        Complex.exp (2 * Real.pi * Complex.I * θl * n) •
          K ((lam : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * θl)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only
    rw [mul_zpow, ← Complex.exp_int_mul, smul_smul]
    congr 1 <;> [congr 2; congr 3] <;> (push_cast; ring)
  rw [hsum, smul_smul]
  congr 1
  rw [show -(2 * (n : ℤ)) = -(n : ℤ) + -(n : ℤ) by omega, zpow_add₀ hlam_c]; ring

end TrapezoidalFFT

end

end Papers.arxiv_2510_11082
