module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_09076.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Worked Nonlinear PEBO Example (Section 6)

Formalization of Section 6 (Eqs. (24)–(26)) of `arXiv:2603.09076` (v2):
`ẋ = (-x₁, -x₂ + x₁²)`, `y = x₂ + x₁³`.

## Main declarations

- `exF`, `exH`, `exF_contDiff`, `exH_contDiff`, `exLieDerivH`, `exObsJac`, `exSingularSet`,
  `exObsJac_det_eq_zero_iff`: dynamics (Eq. (24)), observability Jacobian, and singular set `Ω_l`.
- `exLieDeriv2H`, `exLieDeriv2H_eq`, `exObsMap2`, `exObsMap2_comb`, `exObsMap2_injective`,
  `exObsMap2_fderiv_injective_iff`: second-order Lie derivative `L_f^2 h`, observability map
  `𝒪₂`, global injectivity on `ℝ²`, and full-column-rank Jacobian characterization `x₁ ≠ 0`.
- `exFlow`, `exFlow_isCompleteFlow`, `exFlow_isForwardBoundedIn`, `ex_isBackwardDistinguishable`:
  closed-form flow, forward boundedness, and global backward distinguishability on `ℝ²`.
- `exMatrixP`, `exPhi`, `exBeta`, `exPhi_eq_integral`, `exMatrixP_det_pos`, `exMatrixP_isUnit`,
  `exMatrixP_zero`, `exPhi_solvesPeboPDE`, `exPhi_injective`: transformation `P(t)` and `φ(x, t)`,
  KKL integral identity, invertibility for `t > 0`, PDE solvability, and injectivity.
- `exLeftInverse`, `exLeftInverse_leftInv`, `exLeftInverse_isLeftInverseOn`,
  `exRegressor_linear`, `exRegressor_eq`, `ex_single_instant_nonidentifiable`,
  `ex_single_instant_nonidentifiable_fixed_third`: global signed-cube-root left inverse
  (Eq. (25)), linear regressor (Eq. (26)), and unconditional single-instant non-identifiability
  on `ℝ³` (including with `θ₃` fixed).

## Source correspondence

Corresponds to Section 6 (`sec:6`, Eqs. (24)–(26), Fig. `fig:J`) of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open Set Matrix

/-! ### System Dynamics and Observability Jacobian (Eq. (24)) -/

/-- Nonlinear vector field `f(x, t) = (-x₁, -x₂ + x₁²)` from Section 6, Eq. (24). -/
def exF (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -x 0 else -x 1 + (x 0) ^ 2

theorem exF_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exF x t = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -x 0 else -x 1 + (x 0) ^ 2 := by rfl

@[simp] theorem exF_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : exF x t 0 = -x 0 := by rfl

@[simp] theorem exF_apply_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exF x t 1 = -x 1 + (x 0) ^ 2 := by rfl

/-- Scalar output function `h(x) = x₂ + x₁³` from Section 6, Eq. (24). -/
def exH (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1 + (x 0) ^ 3

theorem exH_def (x : EuclideanSpace ℝ (Fin 2)) : exH x = x 1 + (x 0) ^ 3 := by rfl

/-- Smoothness (`C^∞`) of the joint vector field `(x, t) ↦ exF x t`. -/
theorem exF_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ exF p.1 p.2) := by
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2))).comp contDiff_fst
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 2))).comp contDiff_fst
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ exF p.1 p.2) = fun p ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -(p.1 0) else -(p.1 1) + (p.1 0) ^ 2
    from funext fun p ↦ exF_def p.1 p.2]
  refine contDiff_piLp' (p := 2) fun i ↦ ?_
  fin_cases i <;> [simpa using hx0.neg; simpa using hx1.neg.add (hx0.pow 2)]

/-- Smoothness (`C^∞`) of the output function `exH`. -/
theorem exH_contDiff : ContDiff ℝ (⊤ : ℕ∞) exH := by
  rw [show exH = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + (x 0) ^ 3 from funext exH_def]
  exact (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 2))).add
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2))).pow 3)

/-- Directional/Lie derivative `L_f h(x) = Dh(x) f(x, 0)`. -/
noncomputable def exLieDerivH (x : EuclideanSpace ℝ (Fin 2)) : ℝ := fderiv ℝ exH x (exF x 0)

theorem exLieDerivH_def (x : EuclideanSpace ℝ (Fin 2)) :
    exLieDerivH x = fderiv ℝ exH x (exF x 0) := by rfl

private lemma hasFDerivAt_exH (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exH (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 +
      (3 * (x 0) ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := PiLp.hasFDerivAt_apply 2 x 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := PiLp.hasFDerivAt_apply 2 x 1
  rw [show exH = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + (y 0) ^ 3 from funext exH_def]
  convert h1.add (h0.pow 3) using 1
  ext v; simp [add_apply, smul_apply, smul_eq_mul]

/-- Closed-form expression `L_f h(x) = -3 x₁³ + x₁² - x₂`. -/
theorem exLieDerivH_eq (x : EuclideanSpace ℝ (Fin 2)) :
    exLieDerivH x = -3 * (x 0) ^ 3 + (x 0) ^ 2 - x 1 := by
  rw [exLieDerivH_def, (hasFDerivAt_exH x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, exF_apply_zero, exF_apply_one, smul_eq_mul]
  ring

private lemma hasFDerivAt_exLieDerivH (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exLieDerivH ((-9 * (x 0) ^ 2 + 2 * x 0) •
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := PiLp.hasFDerivAt_apply 2 x 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := PiLp.hasFDerivAt_apply 2 x 1
  rw [show exLieDerivH = fun y ↦ -3 * (y 0) ^ 3 + (y 0) ^ 2 - y 1 from funext exLieDerivH_eq]
  convert ((((h0.pow 3).const_mul (-3 : ℝ)).add (h0.pow 2)).sub h1) using 1
  ext v; simp only [sub_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- Observability Jacobian matrix `[∇_x h, ∇_x(L_f h)]` from Section 6. -/
def exObsJac (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 3 * (x 0) ^ 2 else -9 * (x 0) ^ 2 + 2 * x 0)
    else (if j = 0 then 1 else -1)

theorem exObsJac_def (x : EuclideanSpace ℝ (Fin 2)) :
    exObsJac x = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 3 * (x 0) ^ 2 else -9 * (x 0) ^ 2 + 2 * x 0)
      else (if j = 0 then 1 else -1) := by rfl

/-- Column 0 of `exObsJac x` is `∇_x h(x)` and column 1 is `∇_x (L_f h)(x)`. -/
theorem exObsJac_eq_grad (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    exObsJac x i 0 = fderiv ℝ exH x (EuclideanSpace.basisFun (Fin 2) ℝ i) ∧
    exObsJac x i 1 = fderiv ℝ exLieDerivH x (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [(hasFDerivAt_exH x).fderiv, (hasFDerivAt_exLieDerivH x).fderiv]
  fin_cases i <;> simp [exObsJac_def, EuclideanSpace.basisFun_apply]

/-- Singular locus `Ω_l = {x ∈ ℝ² : x₁ = 0 ∨ x₁ = 1/3}` where `exObsJac` loses rank. -/
def exSingularSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∨ x 0 = 1 / 3}

theorem exSingularSet_def :
    exSingularSet = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 0 = 1 / 3} := by rfl

@[simp] theorem mem_exSingularSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exSingularSet ↔ x 0 = 0 ∨ x 0 = 1 / 3 := by rfl

/-- Determinant of `exObsJac x`: `det = 2 x₁ (3 x₁ - 1)`. -/
theorem exObsJac_det (x : EuclideanSpace ℝ (Fin 2)) :
    (exObsJac x).det = 2 * x 0 * (3 * x 0 - 1) := by
  rw [exObsJac_def, Matrix.det_fin_two]; simp only [Matrix.of_apply]; norm_num; ring

/-- `exObsJac x` is singular if and only if `x ∈ exSingularSet`. -/
theorem exObsJac_det_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (exObsJac x).det = 0 ↔ x ∈ exSingularSet := by
  rw [exObsJac_det, mem_exSingularSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h0 | h1 <;> [simp [h0]; simp [h1]]⟩
  rcases mul_eq_zero.mp h with h0 | h1 <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- Second-order Lie derivative `L_f^2 h(x) = D(L_f h)(x) f(x, 0)`. -/
noncomputable def exLieDeriv2H (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ exLieDerivH x (exF x 0)

theorem exLieDeriv2H_def (x : EuclideanSpace ℝ (Fin 2)) :
    exLieDeriv2H x = fderiv ℝ exLieDerivH x (exF x 0) := by rfl

/-- Closed-form expression `L_f^2 h(x) = x₂ - 3 x₁² + 9 x₁³`. -/
theorem exLieDeriv2H_eq (x : EuclideanSpace ℝ (Fin 2)) :
    exLieDeriv2H x = x 1 - 3 * (x 0) ^ 2 + 9 * (x 0) ^ 3 := by
  rw [exLieDeriv2H_def, (hasFDerivAt_exLieDerivH x).fderiv]
  simp only [sub_apply, smul_apply, PiLp.proj_apply, exF_apply_zero, exF_apply_one, smul_eq_mul]
  ring

private lemma hasFDerivAt_exLieDeriv2H (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exLieDeriv2H (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 +
      (27 * (x 0) ^ 2 - 6 * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := PiLp.hasFDerivAt_apply 2 x 0
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := PiLp.hasFDerivAt_apply 2 x 1
  rw [show exLieDeriv2H = fun y ↦ y 1 - 3 * (y 0) ^ 2 + 9 * (y 0) ^ 3 from
    funext exLieDeriv2H_eq]
  convert (h1.sub ((h0.pow 2).const_mul (3 : ℝ))).add ((h0.pow 3).const_mul (9 : ℝ)) using 1
  ext v; simp only [add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- Second-order differential observability map `𝒪₂(x) = [h(x), L_f h(x), L_f^2 h(x)]ᵀ`. -/
noncomputable def exObsMap2 (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![exH x, exLieDerivH x, exLieDeriv2H x]

theorem exObsMap2_def (x : EuclideanSpace ℝ (Fin 2)) :
    exObsMap2 x = ![exH x, exLieDerivH x, exLieDeriv2H x] := by rfl

@[simp] theorem exObsMap2_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    exObsMap2 x i = ![exH x, exLieDerivH x, exLieDeriv2H x] i := by rfl

/-- Linear elimination identity `2 h(x) + 3 L_f h(x) + L_f^2 h(x) = 2 x₁³`. -/
theorem exObsMap2_comb (x : EuclideanSpace ℝ (Fin 2)) :
    2 * exObsMap2 x 0 + 3 * exObsMap2 x 1 + exObsMap2 x 2 = 2 * (x 0) ^ 3 := by
  simp only [exObsMap2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    exH_def, exLieDerivH_eq, exLieDeriv2H_eq]
  ring

/-- Global injectivity of `𝒪₂` on all of `ℝ²`. -/
theorem exObsMap2_injective : Function.Injective exObsMap2 := by
  intro x y hEq
  have hcomb : 2 * (x 0) ^ 3 = 2 * (y 0) ^ 3 := by
    calc 2 * (x 0) ^ 3 = 2 * exObsMap2 x 0 + 3 * exObsMap2 x 1 + exObsMap2 x 2 :=
          (exObsMap2_comb x).symm
      _ = 2 * exObsMap2 y 0 + 3 * exObsMap2 y 1 + exObsMap2 y 2 := by rw [hEq]
      _ = 2 * (y 0) ^ 3 := exObsMap2_comb y
  have hx0 : x 0 = y 0 := (by decide : Odd 3).pow_injective (by linarith)
  have h0 : exH x = exH y := by simpa [exObsMap2_apply] using congrFun hEq 0
  have hx1 : x 1 = y 1 := by rw [exH_def, exH_def, hx0] at h0; linarith
  ext i; fin_cases i <;> [exact hx0; exact hx1]

private noncomputable def exObsMap2Deriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 3 ↦
    match i with
    | 0 => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 +
        (3 * (x 0) ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    | 1 => (-9 * (x 0) ^ 2 + 2 * x 0) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    | 2 => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 +
        (27 * (x 0) ^ 2 - 6 * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma hasFDerivAt_exObsMap2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exObsMap2 (exObsMap2Deriv x) x := by
  rw [show exObsMap2 = fun y ↦ ![exH y, exLieDerivH y, exLieDeriv2H y] from
    funext exObsMap2_def]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hasFDerivAt_exH x
  · exact hasFDerivAt_exLieDerivH x
  · exact hasFDerivAt_exLieDeriv2H x

/-- `D 𝒪₂(x)` is injective (full column rank) if and only if `x₁ ≠ 0`. -/
theorem exObsMap2_fderiv_injective_iff (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ exObsMap2 x) ↔ x 0 ≠ 0 := by
  rw [(hasFDerivAt_exObsMap2 x).fderiv]
  constructor
  · intro hinj hx0
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hker : exObsMap2Deriv x e0 = 0 := by
      ext i; fin_cases i <;> simp [exObsMap2Deriv, e0, hx0, EuclideanSpace.basisFun_apply]
    have he0_zero : e0 = 0 := hinj (by simpa only [map_zero] using hker)
    have h1 : (1 : ℝ) = 0 := by
      simpa [e0, EuclideanSpace.basisFun_apply] using congrArg (fun v ↦ v 0) he0_zero
    norm_num at h1
  · intro hx0 v₁ v₂ hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    have h2 := congrFun hEq 2
    simp only [exObsMap2Deriv, ContinuousLinearMap.coe_pi', add_apply, sub_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul] at h0 h1 h2
    have hcomb : 6 * (x 0) ^ 2 * v₁ 0 = 6 * (x 0) ^ 2 * v₂ 0 := by
      calc 6 * (x 0) ^ 2 * v₁ 0
          = 2 * (v₁ 1 + 3 * (x 0) ^ 2 * v₁ 0) +
              3 * ((-9 * (x 0) ^ 2 + 2 * x 0) * v₁ 0 - v₁ 1) +
              (v₁ 1 + (27 * (x 0) ^ 2 - 6 * x 0) * v₁ 0) := by ring
        _ = 2 * (v₂ 1 + 3 * (x 0) ^ 2 * v₂ 0) +
              3 * ((-9 * (x 0) ^ 2 + 2 * x 0) * v₂ 0 - v₂ 1) +
              (v₂ 1 + (27 * (x 0) ^ 2 - 6 * x 0) * v₂ 0) := by rw [h0, h1, h2]
        _ = 6 * (x 0) ^ 2 * v₂ 0 := by ring
    have hv0 : v₁ 0 = v₂ 0 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)) hcomb
    have hv1 : v₁ 1 = v₂ 1 := by rw [hv0] at h0; linarith
    ext i; fin_cases i <;> [exact hv0; exact hv1]

/-! ### Closed-Form Flow, Boundedness, and Backward Distinguishability -/

/-- Closed-form complete flow `X(x, t; s)` for Eq. (24). -/
noncomputable def exFlow (x : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then Real.exp (-(s - t)) * x 0
    else Real.exp (-(s - t)) * x 1 + (x 0) ^ 2 * (Real.exp (-(s - t)) - Real.exp (-2 * (s - t)))

theorem exFlow_def (x : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    exFlow x t s = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then Real.exp (-(s - t)) * x 0
      else Real.exp (-(s - t)) * x 1 +
        (x 0) ^ 2 * (Real.exp (-(s - t)) - Real.exp (-2 * (s - t))) := by rfl

@[simp] theorem exFlow_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    exFlow x t s 0 = Real.exp (-(s - t)) * x 0 := by rfl

@[simp] theorem exFlow_apply_one (x : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    exFlow x t s 1 = Real.exp (-(s - t)) * x 1 +
      (x 0) ^ 2 * (Real.exp (-(s - t)) - Real.exp (-2 * (s - t))) := by rfl

private lemma hasDerivAt_exp_linear (c t s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * (u - t))) (c * Real.exp (c * (s - t))) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ c * (u - t)) c s := by
    simpa using ((hasDerivAt_id s).sub_const t).const_mul c
  exact ((Real.hasDerivAt_exp (c * (s - t))).comp s hlin).congr_deriv (mul_comm _ c)

/-- Verification that `exFlow` is a complete flow for `exF`. -/
theorem exFlow_isCompleteFlow : IsCompleteFlow exF exFlow := by
  rw [isCompleteFlow_iff]
  refine ⟨fun x t ↦ by ext i; fin_cases i <;> simp, fun x t s ↦ ?_⟩
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - t))) (-Real.exp (-(s - t))) s := by
    have hc := (Real.hasDerivAt_exp (-(s - t))).comp s ((hasDerivAt_id s).sub_const t).neg
    exact hc.congr_deriv (by simp)
  have h2 := hasDerivAt_exp_linear (-2) t s
  have hd0 : HasDerivAt (fun u : ℝ ↦ exFlow x t u 0) (exF (exFlow x t s) s 0) s :=
    (h1.mul_const (x 0)).congr_deriv (by simp)
  have hd1 : HasDerivAt (fun u : ℝ ↦ exFlow x t u 1) (exF (exFlow x t s) s 1) s := by
    have hexp2 : Real.exp (-2 * (s - t)) = (Real.exp (-(s - t))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine ((h1.mul_const (x 1)).add ((h1.sub h2).const_mul ((x 0) ^ 2))).congr_deriv ?_
    simp only [exF_apply_one, exFlow_apply_zero, exFlow_apply_one, hexp2]; ring
  have hpi : HasDerivAt (fun u : ℝ ↦ (exFlow x t u).ofLp) (exF (exFlow x t s) s).ofLp s :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hd0; exact hd1]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hpi

/-- Forward trajectory boundedness on `ℝ²` (Assumption 1). -/
theorem exFlow_isForwardBoundedIn (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsForwardBoundedIn exFlow Set.univ x₀ := by
  rw [isForwardBoundedIn_iff]
  refine ⟨Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mpr
    ⟨‖x₀ 0‖ + ‖x₀ 1‖ + 2 * (x₀ 0) ^ 2, ?_⟩, fun _ _ ↦ trivial⟩
  rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 : ‖exFlow x₀ 0 t 0‖ ≤ ‖x₀ 0‖ := by
    simp only [exFlow_apply_zero, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos (-t))]
    nlinarith [abs_nonneg (x₀ 0)]
  have h1 : ‖exFlow x₀ 0 t 1‖ ≤ ‖x₀ 1‖ + 2 * (x₀ 0) ^ 2 := by
    simp only [exFlow_apply_one, sub_zero, Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [he1, he2, Real.exp_pos (-t),
      Real.exp_pos (-2 * t), neg_abs_le (x₀ 1), le_abs_self (x₀ 1), abs_nonneg (x₀ 1),
      sq_nonneg (x₀ 0)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h0 2, pow_le_pow_left₀ (norm_nonneg _) h1 2,
    norm_nonneg (x₀ 0), norm_nonneg (x₀ 1), sq_nonneg (x₀ 0)]

private lemma exH_exFlow (x : EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    exH (exFlow x t s) = (x 1 + (x 0) ^ 2) * Real.exp (-(s - t)) -
      (x 0) ^ 2 * Real.exp (-2 * (s - t)) + (x 0) ^ 3 * Real.exp (-3 * (s - t)) := by
  rw [exH_def, exFlow_apply_zero, exFlow_apply_one]
  have h2 : Real.exp (-2 * (s - t)) = (Real.exp (-(s - t))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-3 * (s - t)) = (Real.exp (-(s - t))) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h2, h3]; ring

private lemma exp_basis_linear_comb_eq_zero {a b : ℝ} (hab : a < b) (c : Fin 3 → ℝ)
    (hc : ∀ s ∈ Icc a b, c 0 * Real.exp s + c 1 * Real.exp (2 * s) +
      c 2 * Real.exp (3 * s) = 0) : c = 0 := by
  let pts : Fin 3 → ℝ := ![a, (a + b) / 2, b]
  let r : Fin 3 → ℝ := fun i ↦ Real.exp (pts i)
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    have hp := Real.exp_injective hij
    fin_cases i <;> fin_cases j <;> dsimp [pts] at hp <;> first | rfl | linarith
  refine Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj) ?_
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Fin.sum_univ_three,
    Pi.zero_apply, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
  have hi := hc (pts i) (by fin_cases i <;> exact ⟨by dsimp [pts]; linarith,
    by dsimp [pts]; linarith⟩)
  have he2 : Real.exp (2 * pts i) = r i * Real.exp (pts i) := by
    dsimp [r]; rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (3 * pts i) = (r i) ^ 2 * Real.exp (pts i) := by
    dsimp [r]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [he2, he3] at hi
  exact (mul_eq_zero.mp (show (1 * c 0 + r i * c 1 + (r i) ^ 2 * c 2) * Real.exp (pts i) = 0 by
    linarith)).resolve_right (Real.exp_pos (pts i)).ne'

/-- Global backward distinguishability on `ℝ²` for every `tStar > 0` (Assumption 2). -/
theorem ex_isBackwardDistinguishable {tStar : ℝ} (ht : 0 < tStar) :
    IsBackwardDistinguishable exH exFlow Set.univ tStar := by
  rw [isBackwardDistinguishable_iff]
  intro t _ xₐ _ x_b _ hOut
  let c : Fin 3 → ℝ := ![(xₐ 1 + (xₐ 0) ^ 2) - (x_b 1 + (x_b 0) ^ 2),
    -((xₐ 0) ^ 2 - (x_b 0) ^ 2), (xₐ 0) ^ 3 - (x_b 0) ^ 3]
  have hc0 : c = 0 := exp_basis_linear_comb_eq_zero ht c fun u hu ↦ by
    have hEq := hOut (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [outputEvolution_apply, exH_exFlow] at hEq
    rw [show -((t - u) - t) = u by ring, show -2 * ((t - u) - t) = 2 * u by ring,
      show -3 * ((t - u) - t) = 3 * u by ring] at hEq
    dsimp [c]; linarith
  have hx0 : xₐ 0 = x_b 0 := (by decide : Odd 3).pow_injective (sub_eq_zero.mp (congrFun hc0 2))
  have hx1 : xₐ 1 = x_b 1 := by
    have h0 := congrFun hc0 0; have h1 := congrFun hc0 1; dsimp [c] at h0 h1; linarith [hx0]
  ext i; fin_cases i <;> [exact hx0; exact hx1]

/-! ### Transformation Matrix `P(t)`, KKL Coordinate Map `φ(x, t)`, and PEBO PDE -/

/-- Closed-form matrix `P(t) ∈ ℝ^{3×3}` from Section 6 (after Eq. (24)). -/
noncomputable def exMatrixP (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => t * Real.exp t | 0, 1 => Real.exp t + t * Real.exp t - Real.exp (2 * t)
    | 0, 2 => (Real.exp (3 * t) - Real.exp t) / 2
    | 1, 0 => Real.exp (2 * t) - Real.exp t
    | 1, 1 => Real.exp (2 * t) - Real.exp t - t * Real.exp (2 * t)
    | 1, 2 => Real.exp (3 * t) - Real.exp (2 * t)
    | 2, 0 => (Real.exp (3 * t) - Real.exp t) / 2
    | 2, 1 => (Real.exp (3 * t) - Real.exp t) / 2 - Real.exp (3 * t) + Real.exp (2 * t)
    | 2, 2 => t * Real.exp (3 * t)

theorem exMatrixP_def (t : ℝ) :
    exMatrixP t = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => t * Real.exp t | 0, 1 => Real.exp t + t * Real.exp t - Real.exp (2 * t)
      | 0, 2 => (Real.exp (3 * t) - Real.exp t) / 2
      | 1, 0 => Real.exp (2 * t) - Real.exp t
      | 1, 1 => Real.exp (2 * t) - Real.exp t - t * Real.exp (2 * t)
      | 1, 2 => Real.exp (3 * t) - Real.exp (2 * t)
      | 2, 0 => (Real.exp (3 * t) - Real.exp t) / 2
      | 2, 1 => (Real.exp (3 * t) - Real.exp t) / 2 - Real.exp (3 * t) + Real.exp (2 * t)
      | 2, 2 => t * Real.exp (3 * t) := by rfl

/-- Coordinate transformation `φ(x, t) = P(t) [x₂, x₁², x₁³]ᵀ` from Section 6. -/
noncomputable def exPhi (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (exMatrixP t) (WithLp.toLp 2 ![x 1, (x 0) ^ 2, (x 0) ^ 3])

theorem exPhi_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exPhi x t =
      Matrix.toEuclideanLin (exMatrixP t) (WithLp.toLp 2 ![x 1, (x 0) ^ 2, (x 0) ^ 3]) := by rfl

/-- Driver `β(y, t) = e^{-At} B y` with `A = diag(-1, -2, -3)`, `B = 1₃`, `H(y, t) = y`. -/
noncomputable def exBeta (y t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ Real.exp ((j.1 + 1 : ℝ) * t) * y

theorem exBeta_def (y t : ℝ) :
    exBeta y t = WithLp.toLp 2 fun j : Fin 3 ↦ Real.exp ((j.1 + 1 : ℝ) * t) * y := by rfl

@[simp] theorem exBeta_apply (y t : ℝ) (j : Fin 3) :
    exBeta y t j = Real.exp ((j.1 + 1 : ℝ) * t) * y := by rfl

private lemma exp_mul_integral_exp (a b t : ℝ) (hb : b ≠ 0) :
    Real.exp (a * t) * (∫ s in (0 : ℝ)..t, Real.exp (b * s)) =
      (Real.exp ((a + b) * t) - Real.exp (a * t)) / b := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (b * u) / b) (Real.exp (b * s)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ b * u) b s := by simpa using (hasDerivAt_id s).const_mul b
    simpa [mul_div_cancel_right₀ _ hb] using ((Real.hasDerivAt_exp (b * s)).comp s hlin).div_const b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  simp only [mul_zero, Real.exp_zero, one_div]
  rw [show Real.exp (b * t) / b - b⁻¹ = (Real.exp (b * t) - 1) / b by ring,
    mul_div_assoc', mul_sub, ← Real.exp_add, mul_one, show a * t + b * t = (a + b) * t by ring]

private noncomputable def exGramG (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k : Fin 3 ↦
    ∫ s in (0 : ℝ)..t, Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-((k.1 + 1 : ℝ) * s))

private noncomputable def exFactorU (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k m : Fin 3 ↦
    match k, m with
    | 0, 0 => Real.exp t | 0, 1 => Real.exp t | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => -Real.exp (2 * t) | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => Real.exp (3 * t)

private lemma exMatrixP_entry_formula (t : ℝ) (j : Fin 3) :
    exMatrixP t j 0 = Real.exp t * (∫ s in (0 : ℝ)..t, Real.exp ((j.1 : ℝ) * s)) ∧
    exMatrixP t j 1 = Real.exp t * (∫ s in (0 : ℝ)..t, Real.exp ((j.1 : ℝ) * s)) -
      Real.exp (2 * t) * (∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 1) * s)) ∧
    exMatrixP t j 2 = Real.exp (3 * t) * (∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 2) * s)) := by
  have hI0 : ∫ s in (0 : ℝ)..t, Real.exp (0 * s) = t := by simp
  have he1 : Real.exp t = Real.exp (1 * t) := by rw [one_mul]
  fin_cases j <;> simp only [exMatrixP_def, Matrix.of_apply, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  · refine ⟨by rw [hI0]; ring, ?_, ?_⟩
    · rw [show (0 : ℝ) - 1 = -1 by norm_num, hI0, exp_mul_integral_exp 2 (-1) t (by norm_num)]
      norm_num; ring
    · rw [show (0 : ℝ) - 2 = -2 by norm_num, exp_mul_integral_exp 3 (-2) t (by norm_num)]
      norm_num; ring
  · refine ⟨by rw [he1, exp_mul_integral_exp 1 1 t (by norm_num)]; norm_num, ?_, ?_⟩
    · rw [show (1 : ℝ) - 1 = 0 by norm_num, hI0, he1, exp_mul_integral_exp 1 1 t (by norm_num)]
      norm_num; ring
    · rw [show (1 : ℝ) - 2 = -1 by norm_num, exp_mul_integral_exp 3 (-1) t (by norm_num)]
      norm_num; ring
  · refine ⟨by rw [he1, exp_mul_integral_exp 1 2 t (by norm_num)]; norm_num, ?_,
      by rw [show (2 : ℝ) - 2 = 0 by norm_num, hI0]; ring⟩
    rw [show (2 : ℝ) - 1 = 1 by norm_num, exp_mul_integral_exp 2 1 t (by norm_num),
      he1, exp_mul_integral_exp 1 2 t (by norm_num)]
    norm_num; ring

/-- `exPhi` coincides with the Proposition 1 KKL integral `∫₀ᵗ e^{-As} B h(X(x, t; s)) ds`
for `A = diag(-1, -2, -3)`, `B = 1₃`, and `H(y, t) = y`. -/
theorem exPhi_eq_integral (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (j : Fin 3) :
    exPhi x t j =
      ∫ s in (0 : ℝ)..t, Real.exp ((j.1 + 1 : ℝ) * s) * exH (exFlow x t s) := by
  have hsh (k : Fin 3) :
      ∫ s in (0 : ℝ)..t, Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-((k.1 + 1 : ℝ) * (s - t))) =
        Real.exp ((k.1 + 1 : ℝ) * t) *
          (∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - (k.1 : ℝ)) * s)) := by
    rw [show (fun s : ℝ ↦ Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-((k.1 + 1 : ℝ) * (s - t)))) =
      fun s : ℝ ↦ Real.exp ((k.1 + 1 : ℝ) * t) * Real.exp (((j.1 : ℝ) - (k.1 : ℝ)) * s) by
      ext s; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      intervalIntegral.integral_const_mul]
  have hint (k : Fin 3) : IntervalIntegrable (fun s : ℝ ↦
      Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-((k.1 + 1 : ℝ) * (s - t))))
      MeasureTheory.volume 0 t := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hfun : (fun s : ℝ ↦ Real.exp ((j.1 + 1 : ℝ) * s) * exH (exFlow x t s)) = fun s : ℝ ↦
      (x 1 + (x 0) ^ 2) *
        (Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-(((0 : Fin 3).1 + 1 : ℝ) * (s - t)))) -
      (x 0) ^ 2 *
        (Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-(((1 : Fin 3).1 + 1 : ℝ) * (s - t)))) +
      (x 0) ^ 3 *
        (Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-(((2 : Fin 3).1 + 1 : ℝ) * (s - t)))) := by
    ext s; rw [exH_exFlow x t s]; norm_num; ring
  have hint0 := (hint 0).const_mul (x 1 + (x 0) ^ 2)
  have hint1 := (hint 1).const_mul ((x 0) ^ 2)
  rw [hfun, intervalIntegral.integral_add (hint0.sub hint1) ((hint 2).const_mul ((x 0) ^ 3)),
    intervalIntegral.integral_sub hint0 hint1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    exPhi_def, Matrix.toLpLin_apply, PiLp.toLp_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hs0 : ∫ s in (0 : ℝ)..t,
      Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-(((0 : Fin 3).1 + 1 : ℝ) * (s - t))) =
      Real.exp t * (∫ s in (0 : ℝ)..t, Real.exp ((j.1 : ℝ) * s)) := by simpa using hsh 0
  have hs1 : ∫ s in (0 : ℝ)..t,
      Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-(((1 : Fin 3).1 + 1 : ℝ) * (s - t))) =
      Real.exp (2 * t) * (∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 1) * s)) := by
    convert hsh 1 using 2 <;> norm_num
  have hs2 : ∫ s in (0 : ℝ)..t,
      Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-(((2 : Fin 3).1 + 1 : ℝ) * (s - t))) =
      Real.exp (3 * t) * (∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 2) * s)) := by
    convert hsh 2 using 2 <;> norm_num
  rcases exMatrixP_entry_formula t j with ⟨hm0, hm1, hm2⟩
  rw [hs0, hs1, hs2, hm0, hm1, hm2]
  exact (fun a b c x0 x1 : ℝ ↦ by ring : ∀ a b c x0 x1 : ℝ,
      a * x1 + (a - b) * x0 ^ 2 + c * x0 ^ 3 = (x1 + x0 ^ 2) * a - x0 ^ 2 * b + x0 ^ 3 * c)
    (Real.exp t * ∫ s in (0 : ℝ)..t, Real.exp ((j.1 : ℝ) * s))
    (Real.exp (2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 1) * s))
    (Real.exp (3 * t) * ∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 2) * s)) (x 0) (x 1)

private lemma exMatrixP_eq_mul (t : ℝ) : exMatrixP t = exGramG t * exFactorU t := by
  ext j m; rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hG (k : Fin 3) :
      exGramG t j k = ∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - (k.1 : ℝ)) * s) := by
    dsimp [exGramG]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring
  have hG0 : exGramG t j 0 = ∫ s in (0 : ℝ)..t, Real.exp ((j.1 : ℝ) * s) := by simpa using hG 0
  have hG1 : exGramG t j 1 = ∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 1) * s) := by
    simpa using hG 1
  have hG2 : exGramG t j 2 = ∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 2) * s) := by
    simpa using hG 2
  rcases exMatrixP_entry_formula t j with ⟨hp0, hp1, hp2⟩
  fin_cases m <;> simp only [exFactorU, Matrix.of_apply, mul_zero, add_zero, zero_add]
  · change exMatrixP t j 0 = _; rw [hp0, hG0]; ring
  · change exMatrixP t j 1 = _; rw [hp1, hG0, hG1]
    exact (fun e1 e2 i0 i1 : ℝ ↦ by ring : ∀ e1 e2 i0 i1 : ℝ,
        e1 * i0 - e2 * i1 = i0 * e1 + i1 * -e2)
      (Real.exp t) (Real.exp (2 * t)) (∫ s in (0 : ℝ)..t, Real.exp ((j.1 : ℝ) * s))
      (∫ s in (0 : ℝ)..t, Real.exp (((j.1 : ℝ) - 1) * s))
  · change exMatrixP t j 2 = _; rw [hp2, hG2]; ring

private lemma exFactorU_det (t : ℝ) : (exFactorU t).det = -Real.exp (6 * t) := by
  rw [exFactorU, Matrix.det_fin_three]
  simp only [Matrix.of_apply, mul_zero, zero_mul, sub_zero, add_zero]
  rw [show Real.exp t * -Real.exp (2 * t) * Real.exp (3 * t) =
      -(Real.exp t * Real.exp (2 * t) * Real.exp (3 * t)) by ring, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

private noncomputable def revPermMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k m : Fin 3 ↦ if k.1 + m.1 = 2 then 1 else 0

private lemma exGramG_mul_rev_posDef {t : ℝ} (ht : 0 < t) :
    (exGramG t * revPermMat).PosDef := by
  have hEntry (j m : Fin 3) : (exGramG t * revPermMat) j m = ∫ s in (0 : ℝ)..t,
      (Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp ((m.1 + 1 : ℝ) * s)) * Real.exp (-4 * s) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; dsimp [exGramG, revPermMat]
    have hcongr (k : Fin 3) (hk : k.1 + m.1 = 2) :
        (∫ s in (0 : ℝ)..t, Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp (-((k.1 + 1 : ℝ) * s))) =
          ∫ s in (0 : ℝ)..t,
            (Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp ((m.1 + 1 : ℝ) * s)) * Real.exp (-4 * s) := by
      congr 1; ext s
      have hkm : (k.1 : ℝ) + (m.1 : ℝ) = 2 := by exact_mod_cast hk
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
      calc (j.1 + 1 : ℝ) * s + -((k.1 + 1 : ℝ) * s)
          = (j.1 + 1 : ℝ) * s + (m.1 + 1 : ℝ) * s + (-4) * s + (2 - (k.1 + m.1 : ℝ)) * s := by ring
        _ = (j.1 + 1 : ℝ) * s + (m.1 + 1 : ℝ) * s + -4 * s := by rw [hkm]; ring
    fin_cases m <;> [simpa using hcongr 2 rfl; simpa using hcongr 1 rfl; simpa using hcongr 0 rfl]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext j m; simp only [Matrix.conjTranspose_apply, star_trivial, hEntry]; congr 1
             ext s; ring, fun c hc ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦
    (c 0 * Real.exp s + c 1 * Real.exp (2 * s) + c 2 * Real.exp (3 * s)) ^ 2 * Real.exp (-4 * s)
  have hquad : star c ⬝ᵥ (exGramG t * revPermMat) *ᵥ c = ∫ s in (0 : ℝ)..t, g s := by
    have hint (j m : Fin 3) : IntervalIntegrable (fun s : ℝ ↦ (c j * c m) *
        ((Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp ((m.1 + 1 : ℝ) * s)) * Real.exp (-4 * s)))
        MeasureTheory.volume 0 t := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    simp only [dotProduct, Matrix.mulVec, star_trivial, hEntry, Fin.sum_univ_three]
    have hg : g = fun s ↦ ∑ j : Fin 3, ∑ m : Fin 3, (c j * c m) *
        ((Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp ((m.1 + 1 : ℝ) * s)) * Real.exp (-4 * s)) := by
      ext s; simp only [Fin.sum_univ_three, g]; norm_num; ring
    have hsum : ∫ s in (0 : ℝ)..t, g s = ∑ j : Fin 3, ∑ m : Fin 3, (c j * c m) *
        ∫ s in (0 : ℝ)..t,
          (Real.exp ((j.1 + 1 : ℝ) * s) * Real.exp ((m.1 + 1 : ℝ) * s)) * Real.exp (-4 * s) := by
      rw [hg, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
        · exact fun m _ ↦ hint j m
      · exact fun j _ ↦ IntervalIntegrable.sum Finset.univ fun m _ ↦ hint j m
    rw [hsum]; simp only [Fin.sum_univ_three]; ring
  rw [hquad]
  refine intervalIntegral.integral_pos ht (Continuous.continuousOn (by fun_prop))
    (fun s _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
  by_contra hno; push Not at hno
  refine hc (exp_basis_linear_comb_eq_zero ht c fun s hs ↦ ?_)
  have hgs0 : g s = 0 := le_antisymm (hno s hs) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  exact (mul_eq_zero.mp hgs0).elim sq_eq_zero_iff.mp fun h ↦ absurd h (Real.exp_pos _).ne'

/-- Invertibility via positive determinant: `det P(t) > 0` for all `t > 0`. -/
theorem exMatrixP_det_pos {t : ℝ} (ht : 0 < t) : 0 < (exMatrixP t).det := by
  have hG_pos : 0 < (exGramG t * revPermMat).det := (exGramG_mul_rev_posDef ht).det_pos
  have hr : revPermMat.det = -1 := by rw [revPermMat, Matrix.det_fin_three]; norm_num
  have hG_neg : (exGramG t).det < 0 := by rw [Matrix.det_mul, hr] at hG_pos; linarith
  rw [exMatrixP_eq_mul, Matrix.det_mul, exFactorU_det]
  exact mul_pos_of_neg_of_neg hG_neg (neg_lt_zero.mpr (Real.exp_pos (6 * t)))

/-- `P(t)` is invertible (`IsUnit`) for every `t > 0`. -/
theorem exMatrixP_isUnit {t : ℝ} (ht : 0 < t) : IsUnit (exMatrixP t) :=
  (Matrix.isUnit_iff_isUnit_det (exMatrixP t)).mpr (Ne.isUnit (exMatrixP_det_pos ht).ne')

/-- At `t = 0`, `P(0) = 0`. -/
theorem exMatrixP_zero : exMatrixP 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exMatrixP_def]

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by simpa using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_exp (c * t)).comp t hlin).congr_deriv (mul_comm _ c)

private lemma hasDerivAt_mul_exp (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ * Real.exp (c * τ))
      (Real.exp (c * t) + t * (c * Real.exp (c * t))) t :=
  ((hasDerivAt_id t).mul (hasDerivAt_exp_mul c t)).congr_deriv (by simp)

private lemma exMatrixP_deriv_eq (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ exMatrixP τ i 0)
        (exMatrixP t i 0 + Real.exp ((i.1 + 1 : ℝ) * t)) t ∧
    HasDerivAt (fun τ : ℝ ↦ exMatrixP τ i 1)
        (2 * exMatrixP t i 1 - exMatrixP t i 0) t ∧
    HasDerivAt (fun τ : ℝ ↦ exMatrixP τ i 2)
        (3 * exMatrixP t i 2 + Real.exp ((i.1 + 1 : ℝ) * t)) t := by
  have he1 : HasDerivAt (fun τ : ℝ ↦ Real.exp τ) (Real.exp t) t := Real.hasDerivAt_exp t
  have hte1 : HasDerivAt (fun τ : ℝ ↦ τ * Real.exp τ) (Real.exp t + t * Real.exp t) t := by
    simpa using hasDerivAt_mul_exp 1 t
  have he2 := hasDerivAt_exp_mul 2 t; have hte2 := hasDerivAt_mul_exp 2 t
  have he3 := hasDerivAt_exp_mul 3 t; have hte3 := hasDerivAt_mul_exp 3 t
  fin_cases i <;> simp only [exMatrixP_def, Matrix.of_apply, Nat.cast_zero, zero_add,
    one_mul, Nat.cast_one, Nat.cast_ofNat]
  · exact ⟨hte1.congr_deriv (by ring), ((he1.add hte1).sub he2).congr_deriv (by ring),
      ((he3.sub he1).div_const 2).congr_deriv (by ring)⟩
  · exact ⟨(he2.sub he1).congr_deriv (by norm_num; ring),
      ((he2.sub he1).sub hte2).congr_deriv (by ring),
      (he3.sub he2).congr_deriv (by norm_num; ring)⟩
  · exact ⟨((he3.sub he1).div_const 2).congr_deriv (by norm_num; ring),
      ((((he3.sub he1).div_const 2).sub he3).add he2).congr_deriv (by ring),
      hte3.congr_deriv (by norm_num; ring)⟩

private lemma exPhi_hasFDerivAt_joint (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ exPhi p.1 p.2)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ exPhi p.1 p.2) (x, t)) (x, t) := by
  have hcd_P (i j : Fin 3) : ContDiff ℝ 1 (fun τ : ℝ ↦ exMatrixP τ i j) := by
    fin_cases i <;> fin_cases j <;> simp only [exMatrixP_def, Matrix.of_apply] <;> fun_prop
  have hcd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ exPhi p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ exPhi p.1 p.2) = fun p ↦
        WithLp.toLp 2 fun i : Fin 3 ↦ exMatrixP p.2 i 0 * p.1 1 +
          exMatrixP p.2 i 1 * (p.1 0) ^ 2 + exMatrixP p.2 i 2 * (p.1 0) ^ 3 := by
      ext p i; rw [exPhi_def, Matrix.toLpLin_apply, PiLp.toLp_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [heq]; refine contDiff_piLp' (p := 2) fun i ↦ ?_
    have hsnd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2) := contDiff_snd
    have hx0 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 2))).comp contDiff_fst
    have hx1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 2))).comp contDiff_fst
    exact (((hcd_P i 0).comp hsnd).mul hx1).add
      (((hcd_P i 1).comp hsnd).mul (hx0.pow 2)) |>.add (((hcd_P i 2).comp hsnd).mul (hx0.pow 3))
  exact (hcd.differentiable one_ne_zero (x, t)).hasFDerivAt

/-- `exPhi` solves the PEBO PDE on all of `ℝ² × [0, ∞)` with driver `exBeta`. -/
theorem exPhi_solvesPeboPDE : SolvesPeboPDE exF exH exBeta exPhi Set.univ := by
  rw [solvesPeboPDE_iff]; intro x _ t _
  refine ⟨(exPhi_hasFDerivAt_joint x t).differentiableAt, ?_⟩
  let dtVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i : Fin 3 ↦
    (exMatrixP t i 0 + Real.exp ((i.1 + 1 : ℝ) * t)) * x 1 +
      (2 * exMatrixP t i 1 - exMatrixP t i 0) * (x 0) ^ 2 +
      (3 * exMatrixP t i 2 + Real.exp ((i.1 + 1 : ℝ) * t)) * (x 0) ^ 3
  have hdt : HasDerivAt (fun τ : ℝ ↦ exPhi x τ) dtVec t := by
    have hpi : HasDerivAt (fun τ : ℝ ↦ (exPhi x τ).ofLp) dtVec.ofLp t :=
      hasDerivAt_pi.mpr fun i ↦ by
        have heq : (fun τ : ℝ ↦ exPhi x τ i) = fun τ ↦ exMatrixP τ i 0 * x 1 +
            exMatrixP τ i 1 * (x 0) ^ 2 + exMatrixP τ i 2 * (x 0) ^ 3 := by
          ext τ; rw [exPhi_def, Matrix.toLpLin_apply, PiLp.toLp_apply]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
        rw [heq]; rcases exMatrixP_deriv_eq i t with ⟨hP0, hP1, hP2⟩
        exact (((hP0.mul_const (x 1)).add (hP1.mul_const ((x 0) ^ 2))).add
          (hP2.mul_const ((x 0) ^ 3))).congr_deriv (by simp [dtVec])
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      t hpi
  let dxCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 3 ↦
      match j with
      | 0 => PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
      | 1 => (2 * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
      | 2 => (3 * (x 0) ^ 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let dxMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin (exMatrixP t)).toContinuousLinearMap.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        dxCoord)
  have hdx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ exPhi y t) dxMap x := by
    have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := PiLp.hasFDerivAt_apply 2 x 0
    have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ![y 1, (y 0) ^ 2, (y 0) ^ 3])
        dxCoord x := hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j <;> [exact PiLp.hasFDerivAt_apply 2 x 1; simpa using hx0.pow 2;
        simpa using hx0.pow 3]
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ exPhi y t) = fun y ↦
        Matrix.toEuclideanLin (exMatrixP t) (WithLp.toLp 2 ![y 1, (y 0) ^ 2, (y 0) ^ 3])
      from funext fun y ↦ exPhi_def y t]
    exact (Matrix.toEuclideanLin (exMatrixP t)).toContinuousLinearMap.hasFDerivAt.comp x
      ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp x hpi)
  rw [hdt.deriv, hdx.fderiv]; ext i
  simp only [PiLp.add_apply, dtVec, dxMap, dxCoord, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', exBeta_apply, exH_def, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- Global injectivity of `x ↦ exPhi x t` on all of `ℝ²` for every `t > 0`. -/
theorem exPhi_injective {t : ℝ} (ht : 0 < t) :
    Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) ↦ exPhi x t) := by
  intro x₁ x₂ hEq
  have hmul : Matrix.toEuclideanLin (exMatrixP t) (WithLp.toLp 2 ![x₁ 1, (x₁ 0) ^ 2, (x₁ 0) ^ 3]) =
      Matrix.toEuclideanLin (exMatrixP t) (WithLp.toLp 2 ![x₂ 1, (x₂ 0) ^ 2, (x₂ 0) ^ 3]) := by
    simpa [exPhi_def] using hEq
  have hdet : IsUnit (exMatrixP t).det :=
    (Matrix.isUnit_iff_isUnit_det (exMatrixP t)).mp (exMatrixP_isUnit ht)
  have hv_eq : ![x₁ 1, (x₁ 0) ^ 2, (x₁ 0) ^ 3] = ![x₂ 1, (x₂ 0) ^ 2, (x₂ 0) ^ 3] := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using
      congrArg (fun v ↦ (exMatrixP t)⁻¹ *ᵥ v) (congrArg WithLp.ofLp hmul)
  ext i
  fin_cases i <;> [exact (by decide : Odd 3).pow_injective (congrFun hv_eq 2);
    exact congrFun hv_eq 0]

/-! ### Left Inverse, Regressor Formula, and Single-Instant Non-Identifiability (Eqs. (25)–(26)) -/

/-- Explicit global left inverse `φ_L(z, t) = [(e₃ᵀ P⁻¹(t) z)^{1/3}, e₁ᵀ P⁻¹(t) z]ᵀ`
(Eq. (25)) using the signed real cube root `Real.signedCbrt`. -/
noncomputable def exLeftInverse (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.signedCbrt (((exMatrixP t)⁻¹ *ᵥ z.ofLp) 2), ((exMatrixP t)⁻¹ *ᵥ z.ofLp) 0]

theorem exLeftInverse_def (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    exLeftInverse z t = WithLp.toLp 2
      ![Real.signedCbrt (((exMatrixP t)⁻¹ *ᵥ z.ofLp) 2), ((exMatrixP t)⁻¹ *ᵥ z.ofLp) 0] := by rfl

@[simp] theorem exLeftInverse_apply_zero (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    exLeftInverse z t 0 = Real.signedCbrt (((exMatrixP t)⁻¹ *ᵥ z.ofLp) 2) := by rfl

@[simp] theorem exLeftInverse_apply_one (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    exLeftInverse z t 1 = ((exMatrixP t)⁻¹ *ᵥ z.ofLp) 0 := by rfl

/-- Global left-inversion identity `exLeftInverse (exPhi x t) t = x` for all `t > 0` and all
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem exLeftInverse_leftInv {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    exLeftInverse (exPhi x t) t = x := by
  have hdet : IsUnit (exMatrixP t).det :=
    (Matrix.isUnit_iff_isUnit_det (exMatrixP t)).mp (exMatrixP_isUnit ht)
  have hv : (exMatrixP t)⁻¹ *ᵥ (exPhi x t).ofLp = ![x 1, (x 0) ^ 2, (x 0) ^ 3] := by
    rw [exPhi_def, Matrix.toLpLin_apply]; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
  ext i; fin_cases i
  · change exLeftInverse (exPhi x t) t 0 = x 0
    rw [exLeftInverse_apply_zero, hv]
    exact Real.signedCbrt_cube (x 0)
  · change exLeftInverse (exPhi x t) t 1 = x 1; rw [exLeftInverse_apply_one, hv]; rfl

/-- `exLeftInverse` is a global time-indexed left inverse of `exPhi` on `ℝ²` over `(0, ∞)`. -/
theorem exLeftInverse_isLeftInverseOn :
    IsLeftInverseOn exPhi exLeftInverse Set.univ (Ioi (0 : ℝ)) :=
  isLeftInverseOn_iff.mpr fun _ ht x _ ↦ exLeftInverse_leftInv ht x

/-- Linear regressor identity `Φ(θ, t) = (e₁ + e₃)ᵀ P⁻¹(t) (ζ(t) + θ)` (Eq. (26)). -/
theorem exRegressor_linear (ζ : ℝ → EuclideanSpace ℝ (Fin 3)) (θ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    peboRegressor exH exLeftInverse ζ θ t =
      ((exMatrixP t)⁻¹ *ᵥ (ζ t + θ).ofLp) 0 + ((exMatrixP t)⁻¹ *ᵥ (ζ t + θ).ofLp) 2 := by
  rw [peboRegressor_apply, exH_def, exLeftInverse_apply_one, exLeftInverse_apply_zero,
    Real.signedCbrt_pow_three]

/-- Parameterized linear regression identity (Eq. (26)) along any trajectory initialized at
`t₀ ≥ 0` and dynamic extension `ζ̇ = β(h(x), t)` on `[t₀, ∞)`, holding for all `t > 0` with
`t₀ ≤ t` without singular-locus restrictions. -/
theorem exRegressor_eq {x : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hx_deriv : ∀ τ ≥ t₀, HasDerivAt x (exF (x τ) τ) τ)
    (hζ : ∀ τ ≥ t₀, HasDerivAt ζ (exBeta (exH (x τ)) τ) τ)
    {t : ℝ} (ht_pos : 0 < t) (htt₀ : t₀ ≤ t) :
    peboRegressor exH exLeftInverse ζ (exPhi (x t₀) t₀ - ζ t₀) t = exH (x t) ∧
    peboRegressor exH exLeftInverse ζ (exPhi (x t₀) t₀ - ζ t₀) t =
      ((exMatrixP t)⁻¹ *ᵥ (ζ t + (exPhi (x t₀) t₀ - ζ t₀)).ofLp) 0 +
        ((exMatrixP t)⁻¹ *ᵥ (ζ t + (exPhi (x t₀) t₀ - ζ t₀)).ofLp) 2 := by
  have hfol : exPhi (x t) t = ζ t + (exPhi (x t₀) t₀ - ζ t₀) :=
    invariant_foliation_from exPhi_solvesPeboPDE ht₀ (fun _ _ ↦ trivial) hx_deriv
      (isDynamicExtensionFrom_iff.mpr hζ) t htt₀
  exact ⟨by rw [peboRegressor_apply, ← hfol, exLeftInverse_leftInv ht_pos],
    exRegressor_linear ζ (exPhi (x t₀) t₀ - ζ t₀) t⟩

/-- At any single instant `t' > 0`, even with `θ₃` fixed to `θ⋆₃`, there exists `θ ≠ θ⋆`
achieving the exact same regressor value `Φ(θ, t') = Φ(θ⋆, t')` (`fig:J`). -/
theorem ex_single_instant_nonidentifiable_fixed_third {t' : ℝ} (ht' : 0 < t')
    (ζ : ℝ → EuclideanSpace ℝ (Fin 3)) (θStar : EuclideanSpace ℝ (Fin 3)) :
    ∃ θ : EuclideanSpace ℝ (Fin 3), θ ≠ θStar ∧ θ 2 = θStar 2 ∧
      peboRegressor exH exLeftInverse ζ θ t' = peboRegressor exH exLeftInverse ζ θStar t' := by
  let Pinv : Matrix (Fin 3) (Fin 3) ℝ := (exMatrixP t')⁻¹
  let L : (Fin 3 → ℝ) → ℝ := fun v ↦ (Pinv *ᵥ v) 0 + (Pinv *ᵥ v) 2
  have hL_decomp (v : Fin 3 → ℝ) :
      L v = v 0 * L ![1, 0, 0] + v 1 * L ![0, 1, 0] + v 2 * L ![0, 0, 1] := by
    have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [L, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hL_add (u v : Fin 3 → ℝ) : L (u + v) = L u + L v := by
    simp only [L, Matrix.mulVec_add, Pi.add_apply]; ring
  let a : ℝ := L ![1, 0, 0]
  let b : ℝ := L ![0, 1, 0]
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨ha, hb⟩
    have hdet : IsUnit (exMatrixP t').det :=
      (Matrix.isUnit_iff_isUnit_det (exMatrixP t')).mp (exMatrixP_isUnit ht')
    have hL_mul (u : Fin 3 → ℝ) : L (exMatrixP t' *ᵥ u) = u 0 + u 2 := by
      simp only [L, Pinv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have h0 := hL_mul ![1, 0, 0]
    have h1 := hL_mul ![0, 1, 0]
    have ha' : L ![1, 0, 0] = 0 := ha
    have hb' : L ![0, 1, 0] = 0 := hb
    rw [hL_decomp, ha', hb'] at h0 h1
    simp only [mul_zero, zero_add] at h0 h1
    have h20 : (exMatrixP t' *ᵥ ![1, 0, 0]) 2 * L ![0, 0, 1] = 1 := by simpa using h0
    have h21 : (exMatrixP t' *ᵥ ![0, 1, 0]) 2 * L ![0, 0, 1] = 0 := by simpa using h1
    have hL2_ne : L ![0, 0, 1] ≠ 0 := right_ne_zero_of_mul_eq_one h20
    have hP21 : exMatrixP t' 2 1 = 0 := by
      have hp : (exMatrixP t' *ᵥ ![0, 1, 0]) 2 = exMatrixP t' 2 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hp] at h21
      exact (mul_eq_zero.mp h21).resolve_right hL2_ne
    have hP21_neg : exMatrixP t' 2 1 < 0 := by
      rw [exMatrixP_def]; simp only [Matrix.of_apply]
      have hexp1 : 1 < Real.exp t' := Real.one_lt_exp_iff.mpr ht'
      have he2 : Real.exp (2 * t') = (Real.exp t') ^ 2 := by rw [← Real.exp_nat_mul]; norm_cast
      have he3 : Real.exp (3 * t') = (Real.exp t') ^ 3 := by rw [← Real.exp_nat_mul]; norm_cast
      have hfactor : (Real.exp (3 * t') - Real.exp t') / 2 - Real.exp (3 * t') + Real.exp (2 * t') =
          -(Real.exp t' * (Real.exp t' - 1) ^ 2) / 2 := by
        rw [he2, he3]; ring
      rw [hfactor]
      have hpos : 0 < Real.exp t' * (Real.exp t' - 1) ^ 2 :=
        mul_pos (Real.exp_pos t') (sq_pos_of_pos (sub_pos.mpr hexp1))
      linarith
    exact hP21_neg.ne hP21
  let δ : Fin 3 → ℝ := ![-b, a, 0]
  refine ⟨θStar + WithLp.toLp 2 δ, ?_, ?_, ?_⟩
  · intro hEq
    have hδ0 : WithLp.toLp 2 δ = 0 := add_eq_left.mp hEq
    have hb0 : b = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hδ0
      simpa [δ] using this
    have ha0 : a = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hδ0
      simpa [δ] using this
    exact hab ⟨ha0, hb0⟩
  · simp [δ]
  · rw [exRegressor_linear, exRegressor_linear]
    change L (ζ t' + (θStar + WithLp.toLp 2 δ)).ofLp = L (ζ t' + θStar).ofLp
    have hsplit : (ζ t' + (θStar + WithLp.toLp 2 δ)).ofLp = (ζ t' + θStar).ofLp + δ := by
      ext i; simp [add_assoc]
    have hLδ : L δ = 0 := by
      rw [hL_decomp]
      change (-b) * a + a * b + 0 * L ![0, 0, 1] = 0
      ring
    rw [hsplit, hL_add, hLδ, add_zero]

/-- At any single instant `t' > 0`, `θ` is unconditionally not globally identifiable on `ℝ³` from
`Φ(θ, t')`. -/
theorem ex_single_instant_nonidentifiable {t' : ℝ} (ht' : 0 < t')
    (ζ : ℝ → EuclideanSpace ℝ (Fin 3)) (θStar : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsGloballyIdentifiableAt (peboRegressor exH exLeftInverse ζ) θStar {t'} := by
  intro hid; rw [isGloballyIdentifiableAt_iff] at hid
  obtain ⟨θ, hne, _, hreg⟩ := ex_single_instant_nonidentifiable_fixed_third ht' ζ θStar
  exact hne (hid θ fun t ht ↦ by
    rcases Set.mem_singleton_iff.mp ht with rfl
    exact hreg).symm

end Papers.arxiv_2603_09076

end
