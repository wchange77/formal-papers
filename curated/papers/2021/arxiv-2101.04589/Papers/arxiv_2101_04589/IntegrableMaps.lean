module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2101_04589.ReversibilityError
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Lyapunov and Reversibility Errors for Rotations and Integrable Twist Maps

Analytical formulas and asymptotic bounds for the Lyapunov and reversibility errors of 2D
rotations, linearly conjugated rotations, integrable 2D twist maps (`eq25`), and conjugated twist
maps (`eq26`) from Section 4.3 of Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under
standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 4.3 (`eq25`–`eq26`, lines 737–783).

## Formalization Notes

* Line 744 prints `cos(ω n)` in `E_{L,n}^2` for `M = T R(ω) T⁻¹`; the true frequency is `2 ω n`
  (`lyapunovErrorSq_conj_rotation`, `l744_paper_freq_counterexample`).
* Line 745 states that `E_{R,n}` has linear growth with oscillations for `M = T R(ω) T⁻¹`; it is
  `E_{R,n}^2` that grows linearly in `n`, whereas `E_{R,n} = O(√n)` satisfies `E_{R,n} / n → 0`
  (`reversibilityErrorSq_conj_rotation_bounds`, `tendsto_sqrt_reversibilityErrorSq_conj_rot_div`).
-/

namespace Papers.arxiv_2101_04589

public section

open Matrix Filter
open scoped InnerProductSpace Topology

private lemma quad_sum_step (a b c : ℝ) (n : ℕ) :
    2 * a * (((n : ℝ) + 1) ^ 3 / 3 + ((n : ℝ) + 1) / 6) + b * ((n : ℝ) + 1) ^ 2 +
        2 * c * ((n : ℝ) + 1) =
      2 * a * ((n : ℝ) ^ 3 / 3 + (n : ℝ) / 6) + b * (n : ℝ) ^ 2 + 2 * c * (n : ℝ) +
        (a * ((n : ℝ) + 1) ^ 2 + b * ((n : ℝ) + 1) + c) + (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) := by
  ring

private lemma reversibilityErrorSq_quad_bounds {ι : Type*} [Fintype ι] (L : ℕ → Matrix ι ι ℝ)
    {a b c : ℝ} :
    ((∀ k : ℕ, lyapunovErrorSq (L k) ≤ a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) → ∀ n : ℕ,
      reversibilityErrorSq L n ≤
        2 * a * ((n : ℝ) ^ 3 / 3 + (n : ℝ) / 6) + b * (n : ℝ) ^ 2 + 2 * c * (n : ℝ)) ∧
    ((∀ k : ℕ, a * (k : ℝ) ^ 2 + b * (k : ℝ) + c ≤ lyapunovErrorSq (L k)) → ∀ n : ℕ,
      2 * a * ((n : ℝ) ^ 3 / 3 + (n : ℝ) / 6) + b * (n : ℝ) ^ 2 + 2 * c * (n : ℝ) ≤
        reversibilityErrorSq L n) := by
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩ <;> induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ]; have h1 := h (n + 1); have h2 := h n; push_cast at h1 ⊢
    linarith only [ih, h1, h2, quad_sum_step a b c n]

section LinearAndConjugatedRotation

/-- Powers of the 2D rotation matrix satisfy `R(ω)^n = R(n * ω)`. -/
theorem rotation_pow (ω : ℝ) (n : ℕ) :
    (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ n =
      (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * ω) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← Matrix.SpecialLinearGroup.coe_pow]; congr 1
  induction n with
  | zero => simp [Matrix.SpecialLinearGroup.rotation_zero]; rfl
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Matrix.SpecialLinearGroup.rotation_add]

/-- Exact squared Lyapunov error `E_{L,n}^2 = 2` for any pure 2D rotation `R(θ)`. -/
theorem lyapunovErrorSq_rotation (θ : ℝ) :
    lyapunovErrorSq (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  rw [lyapunovErrorSq_eq_sum_sq, Matrix.SpecialLinearGroup.coe_rotation]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [Real.sin_sq_add_cos_sq θ, show (-Real.sin θ) ^ 2 = Real.sin θ ^ 2 by ring]

/-- Exact squared reversibility error `E_{R,n}^2 = 4 n` for any 2D rotation `R(ω)`. -/
theorem reversibilityErrorSq_rotation (ω : ℝ) (n : ℕ) :
    reversibilityErrorSq
        (fun k ↦ (Matrix.SpecialLinearGroup.rotation ((k : ℝ) * ω) : Matrix (Fin 2) (Fin 2) ℝ))
        n = 4 * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ, ih, lyapunovErrorSq_rotation, lyapunovErrorSq_rotation]
    push_cast; ring

/-- Oscillation amplitude coefficient `A_T` for a linearly conjugated 2D rotation `T R(ω) T⁻¹`. -/
noncomputable def conjRotCoeff (T : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let P := Tᵀ * T
  1 + (P 0 0 ^ 2 + 2 * P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * P.det)

theorem conjRotCoeff_def (T : Matrix (Fin 2) (Fin 2) ℝ) :
    conjRotCoeff T =
      let P := Tᵀ * T
      1 + (P 0 0 ^ 2 + 2 * P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * P.det) := by rw [conjRotCoeff]

private lemma gram_symm (T : Matrix (Fin 2) (Fin 2) ℝ) : (Tᵀ * T) 1 0 = (Tᵀ * T) 0 1 := by
  simp [Matrix.mul_apply, mul_comm]

private lemma gram_det_pos {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.det ≠ 0) : 0 < (Tᵀ * T).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq]; exact sq_pos_of_ne_zero hT

/-- Lower bound `2 ≤ A_T` for the oscillation coefficient of any invertible `T ∈ GL(2, ℝ)`. -/
theorem two_le_conjRotCoeff {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.det ≠ 0) :
    2 ≤ conjRotCoeff T := by
  rw [conjRotCoeff_def]; set P := Tᵀ * T
  have hPpos := gram_det_pos hT; have hsym : P 1 0 = P 0 1 := gram_symm T
  have hdet : P.det = P 0 0 * P 1 1 - P 0 1 ^ 2 := by rw [Matrix.det_fin_two, hsym, sq]
  have hnum : 2 * P.det ≤ P 0 0 ^ 2 + 2 * P 0 1 ^ 2 + P 1 1 ^ 2 := by
    nlinarith [sq_nonneg (P 0 0 - P 1 1), sq_nonneg (P 0 1)]
  linarith [(one_le_div (by linarith)).mpr hnum]

/-- Exact squared Lyapunov error for `T R(ω)^n T⁻¹`, repairing the doubled frequency `2 n ω`. -/
theorem lyapunovErrorSq_conj_rotation {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.det ≠ 0)
    (ω : ℝ) (n : ℕ) :
    lyapunovErrorSq
        (T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ n * T⁻¹) =
      conjRotCoeff T + (2 - conjRotCoeff T) * Real.cos (2 * (n : ℝ) * ω) := by
  rw [rotation_pow, lyapunovErrorSq_def, conjRotCoeff_def]
  set R : Matrix (Fin 2) (Fin 2) ℝ :=
    (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * ω) : Matrix (Fin 2) (Fin 2) ℝ)
  set P := Tᵀ * T; have hPpos := gram_det_pos hT; have hsym : P 1 0 = P 0 1 := gram_symm T
  have hPinv : T⁻¹ * (T⁻¹)ᵀ = P⁻¹ := (Matrix.inv_eq_right_inv (by
    calc P * (T⁻¹ * (T⁻¹)ᵀ) = Tᵀ * ((T * T⁻¹) * (Tᵀ)⁻¹) := by
          simp only [P, Matrix.mul_assoc, Matrix.transpose_nonsing_inv]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT), Matrix.one_mul,
            Matrix.mul_nonsing_inv Tᵀ (isUnit_iff_ne_zero.mpr (by simpa using hT))])).symm
  have htr : Matrix.trace ((T * R * T⁻¹)ᵀ * (T * R * T⁻¹)) =
      Matrix.trace (Rᵀ * P * R * P⁻¹) := by
    calc Matrix.trace ((T * R * T⁻¹)ᵀ * (T * R * T⁻¹))
        = Matrix.trace ((T⁻¹)ᵀ * (Rᵀ * P * R) * T⁻¹) := by
            simp only [Matrix.transpose_mul, P, Matrix.mul_assoc]
      _ = Matrix.trace (T⁻¹ * ((T⁻¹)ᵀ * (Rᵀ * P * R))) := by
            simpa [Matrix.mul_assoc] using Matrix.trace_mul_cycle (T⁻¹)ᵀ (Rᵀ * P * R) T⁻¹
      _ = Matrix.trace (Rᵀ * P * R * P⁻¹) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, hPinv]
  rw [htr, Matrix.inv_def P, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Ring.inverse_eq_inv]
  have hdet : P.det = P 0 0 * P 1 1 - P 0 1 ^ 2 := by rw [Matrix.det_fin_two, hsym, sq]
  have hadj : P.adjugate = !![P 1 1, -P 0 1; -P 0 1, P 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hsym]
  rw [show R = !![Real.cos ((n : ℝ) * ω), Real.sin ((n : ℝ) * ω);
      -Real.sin ((n : ℝ) * ω), Real.cos ((n : ℝ) * ω)] from
    Matrix.SpecialLinearGroup.coe_rotation _, hadj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsym, show 2 * (n : ℝ) * ω = 2 * ((n : ℝ) * ω) by ring, Real.cos_two_mul, hdet]
  have hdet' : P 0 0 * P 1 1 - P 0 1 ^ 2 ≠ 0 := by linarith [hPpos, hdet]
  field_simp [hdet']
  ring_nf
  rw [show Real.sin ((n : ℝ) * ω) ^ 2 = 1 - Real.cos ((n : ℝ) * ω) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * ω)]]
  ring

/-- Linear-in-`n` sandwich bounds `4 n ≤ E_{R,n}^2 ≤ 4 (A_T - 1) n` for a linearly conjugated 2D
rotation `T R(ω) T⁻¹`. -/
theorem reversibilityErrorSq_conj_rotation_bounds {T : Matrix (Fin 2) (Fin 2) ℝ} (hT : T.det ≠ 0)
    (ω : ℝ) (n : ℕ) :
    4 * (n : ℝ) ≤ reversibilityErrorSq
        (fun k ↦ T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k * T⁻¹)
        n ∧
      reversibilityErrorSq
        (fun k ↦ T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k * T⁻¹)
        n ≤ 4 * (conjRotCoeff T - 1) * (n : ℝ) := by
  let L : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k * T⁻¹
  have hA := two_le_conjRotCoeff hT
  have hstep : ∀ k : ℕ, 2 ≤ lyapunovErrorSq (L k) ∧
      lyapunovErrorSq (L k) ≤ 2 * conjRotCoeff T - 2 := fun k ↦ by
    dsimp only [L]; rw [lyapunovErrorSq_conj_rotation hT]
    constructor <;> nlinarith [Real.neg_one_le_cos (2 * (k : ℝ) * ω),
      Real.cos_le_one (2 * (k : ℝ) * ω)]
  have hlb := (reversibilityErrorSq_quad_bounds L (a := 0) (b := 0) (c := 2)).2
    (fun k ↦ by linarith only [(hstep k).1]) n
  have hub := (reversibilityErrorSq_quad_bounds L (a := 0) (b := 0) (c := 2 * conjRotCoeff T - 2)).1
    (fun k ↦ by linarith only [(hstep k).2]) n
  exact ⟨by linarith only [hlb], by linarith only [hub]⟩

/-- For any linearly conjugated 2D rotation, `E_{R,n} = O(√n)` so `E_{R,n} / n → 0` (witnessing
that `E_{R,n}^2` grows linearly in `n`, whereas `E_{R,n}` itself grows as `√n`). -/
theorem tendsto_sqrt_reversibilityErrorSq_conj_rot_div {T : Matrix (Fin 2) (Fin 2) ℝ}
    (hT : T.det ≠ 0) (ω : ℝ) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (reversibilityErrorSq
        (fun k ↦ T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k * T⁻¹)
        n) / (n : ℝ)) atTop (𝓝 0) := by
  let L : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ k * T⁻¹
  have hC : 0 ≤ 4 * (conjRotCoeff T - 1) := by linarith [two_le_conjRotCoeff hT]
  have hup : Tendsto (fun n : ℕ ↦ Real.sqrt (4 * (conjRotCoeff T - 1)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop |>.const_mul (Real.sqrt (4 * (conjRotCoeff T - 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (eventually_atTop.mpr ⟨1, fun n _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle := (reversibilityErrorSq_conj_rotation_bounds hT ω n).2
  have hsq : Real.sqrt (reversibilityErrorSq L n) ≤
      Real.sqrt (4 * (conjRotCoeff T - 1)) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt (by linarith)
  calc
    Real.sqrt (reversibilityErrorSq L n) / (n : ℝ)
        ≤ (Real.sqrt (4 * (conjRotCoeff T - 1)) * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hsq hn_pos.le
    _ = Real.sqrt (4 * (conjRotCoeff T - 1)) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow (n : ℝ), mul_div_assoc,
            show (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ) by
              rw [Real.rpow_neg_one, div_eq_mul_inv],
            ← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + (-1 : ℝ) = -(1 / 2 : ℝ) by norm_num]

/-- Counterexample showing printed `cos (ω n)` on L744 fails for `T = !![2, 0; 0, 1]`, `ω = π/2`,
`n = 1` (`17/4 ≠ 25/8`), and `E_{R,n} / n → 0` even at `T = I` (L745). -/
theorem l744_paper_freq_counterexample :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let ω : ℝ := Real.pi / 2
    let n : ℕ := 1
    T.det ≠ 0 ∧
      lyapunovErrorSq
          (T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ n * T⁻¹) =
        17 / 4 ∧
      conjRotCoeff T + (2 - conjRotCoeff T) * Real.cos ((n : ℝ) * ω) = 25 / 8 ∧
      lyapunovErrorSq
          (T * (Matrix.SpecialLinearGroup.rotation ω : Matrix (Fin 2) (Fin 2) ℝ) ^ n * T⁻¹) ≠
        conjRotCoeff T + (2 - conjRotCoeff T) * Real.cos ((n : ℝ) * ω) := by
  dsimp only
  have hTdet : (!![(2 : ℝ), 0; 0, 1]).det ≠ 0 := by norm_num [Matrix.det_fin_two]
  have hA : conjRotCoeff !![(2 : ℝ), 0; 0, 1] = 25 / 8 := by
    rw [conjRotCoeff_def]; simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_two,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have htrue : lyapunovErrorSq (!![(2 : ℝ), 0; 0, 1] *
      (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ) ^ 1 *
      (!![(2 : ℝ), 0; 0, 1])⁻¹) = 17 / 4 := by
    rw [lyapunovErrorSq_conj_rotation hTdet, hA,
      show 2 * ((1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; norm_num
  have hpaper : conjRotCoeff !![(2 : ℝ), 0; 0, 1] +
      (2 - conjRotCoeff !![(2 : ℝ), 0; 0, 1]) * Real.cos ((1 : ℕ) * (Real.pi / 2)) = 25 / 8 := by
    rw [hA]; simp [Real.cos_pi_div_two]
  exact ⟨hTdet, htrue, hpaper, by rw [htrue, hpaper]; norm_num⟩

end LinearAndConjugatedRotation

section IntegrableTwistMap

/-- Action variable `J(X) = (1 / 2) ‖X‖²` for the 2D integrable twist map. -/
noncomputable def twistAction (X : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖X‖ ^ 2

theorem twistAction_def (X : EuclideanSpace ℝ (Fin 2)) :
    twistAction X = (1 / 2 : ℝ) * ‖X‖ ^ 2 := by rw [twistAction]

/-- Nonnegativity `0 ≤ J(X)` of the twist action variable. -/
theorem twistAction_nonneg (X : EuclideanSpace ℝ (Fin 2)) : 0 ≤ twistAction X := by
  rw [twistAction_def]; positivity

/-- Coordinate form `J(X) = (X_0² + X_1²) / 2` of the twist action. -/
theorem twistAction_eq (X : EuclideanSpace ℝ (Fin 2)) :
    twistAction X = (X 0 ^ 2 + X 1 ^ 2) / 2 := by
  rw [twistAction_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Integrable 2D twist map `N(X) = R(Ω(J(X))) X` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def integrableTwistMap (Ω : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.SpecialLinearGroup.rotation (Ω (twistAction X)) : Matrix (Fin 2) (Fin 2) ℝ) X

theorem integrableTwistMap_def (Ω : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    integrableTwistMap Ω X = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.SpecialLinearGroup.rotation (Ω (twistAction X)) : Matrix (Fin 2) (Fin 2) ℝ) X := by
  rw [integrableTwistMap]

private lemma norm_rotation_toEuclideanCLM (θ : ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) X‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.SpecialLinearGroup.coe_rotation,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination (X 0 ^ 2 + X 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Norm preservation `‖N(X)‖ = ‖X‖` of the integrable twist map. -/
theorem norm_integrableTwistMap (Ω : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    ‖integrableTwistMap Ω X‖ = ‖X‖ := by
  rw [integrableTwistMap_def]; exact norm_rotation_toEuclideanCLM _ X

@[simp] theorem twistAction_integrableTwistMap (Ω : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    twistAction (integrableTwistMap Ω X) = twistAction X := by
  rw [twistAction_def, twistAction_def, norm_integrableTwistMap]

/-- Exact `n`-step iterate `N^[n](X) = R(n * Ω(J(X))) X` of the integrable twist map. -/
theorem integrableTwistMap_iterate (Ω : ℝ → ℝ) (n : ℕ) (X : EuclideanSpace ℝ (Fin 2)) :
    (integrableTwistMap Ω)^[n] X = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * Ω (twistAction X)) :
        Matrix (Fin 2) (Fin 2) ℝ) X := by
  induction n with
  | zero => simp [Matrix.SpecialLinearGroup.rotation_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, integrableTwistMap_def]
    have hact : twistAction (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * Ω (twistAction X)) :
          Matrix (Fin 2) (Fin 2) ℝ) X) = twistAction X := by
      rw [twistAction_def, twistAction_def, norm_rotation_toEuclideanCLM]
    rw [hact]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.SpecialLinearGroup.rotation (Ω (twistAction X)) : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * Ω (twistAction X)) :
          Matrix (Fin 2) (Fin 2) ℝ)) X = _
    rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)), ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.rotation_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (Ω _)]

/-- Nilpotent rank-one shear matrix `(K X) Xᵀ` appearing in `DN^n(X)`. -/
def twistShearMat (X : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X 1 * X 0, X 1 * X 1; -(X 0 * X 0), -(X 0 * X 1)]

theorem twistShearMat_def (X : EuclideanSpace ℝ (Fin 2)) :
    twistShearMat X = !![X 1 * X 0, X 1 * X 1; -(X 0 * X 0), -(X 0 * X 1)] := by
  rw [twistShearMat]

/-- Exact Jacobian `DN^n(X) = R(n Ω(J)) (I + n Ω'(J) (K X) Xᵀ)` of the integrable twist map. -/
noncomputable def twistMapJacobian (Ω Ω' : ℝ → ℝ) (n : ℕ) (X : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * Ω (twistAction X)) : Matrix (Fin 2) (Fin 2) ℝ) *
    (1 + ((n : ℝ) * Ω' (twistAction X)) • twistShearMat X)

theorem twistMapJacobian_def (Ω Ω' : ℝ → ℝ) (n : ℕ) (X : EuclideanSpace ℝ (Fin 2)) :
    twistMapJacobian Ω Ω' n X =
      (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * Ω (twistAction X)) :
          Matrix (Fin 2) (Fin 2) ℝ) *
        (1 + ((n : ℝ) * Ω' (twistAction X)) • twistShearMat X) := by rw [twistMapJacobian]

/-- Area preservation `det (DN^n(X)) = 1` of the integrable twist map. -/
theorem twistMapJacobian_det_eq_one (Ω Ω' : ℝ → ℝ) (n : ℕ) (X : EuclideanSpace ℝ (Fin 2)) :
    (twistMapJacobian Ω Ω' n X).det = 1 := by
  rw [twistMapJacobian_def, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul,
    Matrix.det_fin_two, twistShearMat_def]; simp [Matrix.of_apply]; ring

private lemma rotation_toEuclideanCLM_eq (θ : ℝ) (Y : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) Y =
      (Real.cos θ * Y 0 + Real.sin θ * Y 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (-Real.sin θ * Y 0 + Real.cos θ * Y 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;>
    simp only [EuclideanSpace.basisFun_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.SpecialLinearGroup.coe_rotation, Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] <;> norm_num

private lemma hasFDerivAt_twistAction (X : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt twistAction (innerSL ℝ X) X := by
  rw [show twistAction = fun Y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2 from
    funext twistAction_def]
  refine (((hasFDerivAt_id X).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ by simp [nsmul_eq_mul])

/-- Exact Fréchet derivative `DN^n(X) = twistMapJacobian Ω Ω' n X` of the `n`-th iterate. -/
theorem hasFDerivAt_integrableTwistMap_iterate {Ω Ω' : ℝ → ℝ} {X : EuclideanSpace ℝ (Fin 2)}
    (hΩ : HasDerivAt Ω (Ω' (twistAction X)) (twistAction X)) (n : ℕ) :
    HasFDerivAt (fun Y ↦ (integrableTwistMap Ω)^[n] Y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (twistMapJacobian Ω Ω' n X)) X := by
  have hfun : (fun Y ↦ (integrableTwistMap Ω)^[n] Y) = fun Y ↦
      (Real.cos ((n : ℝ) * Ω (twistAction Y)) * Y 0 +
        Real.sin ((n : ℝ) * Ω (twistAction Y)) * Y 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (-Real.sin ((n : ℝ) * Ω (twistAction Y)) * Y 0 +
        Real.cos ((n : ℝ) * Ω (twistAction Y)) * Y 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
    funext fun Y ↦ (integrableTwistMap_iterate Ω n Y).trans (rotation_toEuclideanCLM_eq _ Y)
  rw [hfun]
  set dθ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ((n : ℝ) * Ω' (twistAction X)) • innerSL ℝ X
  have hdθ : HasFDerivAt (fun Y ↦ (n : ℝ) * Ω (twistAction Y)) dθ X :=
    ((hΩ.comp_hasFDerivAt X (hasFDerivAt_twistAction X)).const_mul (n : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ by simp [dθ, smul_eq_mul]; ring)
  have hcos := (Real.hasDerivAt_cos _).comp_hasFDerivAt X hdθ
  have hsin := (Real.hasDerivAt_sin _).comp_hasFDerivAt X hdθ
  have hy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := X)
  have hy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := X)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ((((hcos.fun_mul hy0).fun_add (hsin.fun_mul hy1)).smul_const (b 0)).fun_add
      (((hsin.neg.fun_mul hy0).fun_add (hcos.fun_mul hy1)).smul_const (b 1))).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  have hdJh : (innerSL ℝ X) h = X 0 * h 0 + X 1 * h 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  ext i; fin_cases i <;>
    simp only [b, add_apply, smul_apply, neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, Function.comp_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, PiLp.proj_apply, Matrix.toEuclideanCLM_apply_apply,
      twistMapJacobian_def, twistShearMat_def, Matrix.SpecialLinearGroup.coe_rotation,
      Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dθ, hdJh] <;>
    norm_num <;> ring

/-- Identification of the matrix tangent cocycle with `twistMapJacobian`. -/
theorem matrixCocycle_integrableTwistMap {Ω Ω' : ℝ → ℝ}
    (hΩ : ∀ j, HasDerivAt Ω (Ω' j) j) (X : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    matrixCocycle (integrableTwistMap Ω) (fun Y ↦ twistMapJacobian Ω Ω' 1 Y) X n =
      twistMapJacobian Ω Ω' n X := by
  have h1 : ∀ Y, HasFDerivAt (integrableTwistMap Ω)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (twistMapJacobian Ω Ω' 1 Y)) Y := fun Y ↦ by
    simpa using hasFDerivAt_integrableTwistMap_iterate (hΩ (twistAction Y)) 1
  have hcoc := hasFDerivAt_iterate h1 X n; rw [← toEuclideanCLM_matrixCocycle] at hcoc
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
    (hcoc.unique (hasFDerivAt_integrableTwistMap_iterate (hΩ (twistAction X)) n))

/-- Exact `eq25` squared Lyapunov error `E_{L,n}^2 = 2 + (2 J Ω'(J) n)^2` for the integrable 2D
twist map in normal coordinates. -/
theorem lyapunovErrorSq_twistMapJacobian (Ω Ω' : ℝ → ℝ) (n : ℕ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    lyapunovErrorSq (twistMapJacobian Ω Ω' n X) =
      2 + (2 * twistAction X * Ω' (twistAction X) * (n : ℝ)) ^ 2 := by
  rw [twistMapJacobian_def, lyapunovErrorSq_def]
  set R : Matrix (Fin 2) (Fin 2) ℝ :=
    (Matrix.SpecialLinearGroup.rotation ((n : ℝ) * Ω (twistAction X)) : Matrix (Fin 2) (Fin 2) ℝ)
  set A := 1 + ((n : ℝ) * Ω' (twistAction X)) • twistShearMat X
  have hRorth : Rᵀ * R = 1 := by
    ext i j; have hs := Real.sin_sq_add_cos_sq ((n : ℝ) * Ω (twistAction X))
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  have hmul : (R * A)ᵀ * (R * A) = Aᵀ * A := by
    calc (R * A)ᵀ * (R * A) = Aᵀ * (Rᵀ * R) * A := by simp [Matrix.mul_assoc]
      _ = Aᵀ * A := by rw [hRorth, Matrix.mul_one]
  rw [hmul, ← lyapunovErrorSq_def, lyapunovErrorSq_eq_sum_sq]
  simp only [A, twistShearMat_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [twistAction_eq]; norm_num; ring

/-- Exact `eq25` squared reversibility error `E_{R,n}^2 = 4 n + 2 (2 J Ω'(J))^2 (n^3 / 3 + n / 6)`
for the integrable 2D twist map in normal coordinates. -/
theorem reversibilityErrorSq_twistMapJacobian (Ω Ω' : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 2))
    (n : ℕ) :
    reversibilityErrorSq (fun k ↦ twistMapJacobian Ω Ω' k X) n =
      4 * (n : ℝ) +
        2 * (2 * twistAction X * Ω' (twistAction X)) ^ 2 * ((n : ℝ) ^ 3 / 3 + (n : ℝ) / 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reversibilityErrorSq_succ, ih, lyapunovErrorSq_twistMapJacobian,
      lyapunovErrorSq_twistMapJacobian]; push_cast; ring

/-- Normalized shear matrix `S₀(X) = J(X)⁻¹ (K X) Xᵀ` appearing in `eq26`. -/
noncomputable def conjTwistShearNorm (X : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if X = 0 then 0 else (twistAction X)⁻¹ • twistShearMat X

theorem conjTwistShearNorm_def (X : EuclideanSpace ℝ (Fin 2)) :
    conjTwistShearNorm X = if X = 0 then 0 else (twistAction X)⁻¹ • twistShearMat X := by
  rw [conjTwistShearNorm]

private lemma twistAction_smul_conjTwistShearNorm (X : EuclideanSpace ℝ (Fin 2)) :
    twistAction X • conjTwistShearNorm X = twistShearMat X := by
  rw [conjTwistShearNorm_def]; split_ifs with hX
  · subst hX; ext i j; fin_cases i <;> fin_cases j <;> simp [twistShearMat_def]
  · have hpos : twistAction X ≠ 0 := by
      rw [twistAction_def]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hX))
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- Zero-order matrix factor `P₀(θ) = DT(R(θ) X) R(θ) B₀` for `eq26`. -/
noncomputable def conjTwistMat0 (X : EuclideanSpace ℝ (Fin 2))
    (DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let R := (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)
  DT (Matrix.toEuclideanCLM (𝕜 := ℝ) R X) * R * B₀

/-- First-order shear matrix factor `P₁(θ) = DT(R(θ) X) R(θ) S₀(X) B₀` for `eq26`. -/
noncomputable def conjTwistMat1 (X : EuclideanSpace ℝ (Fin 2))
    (DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let R := (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)
  DT (Matrix.toEuclideanCLM (𝕜 := ℝ) R X) * R * conjTwistShearNorm X * B₀

theorem conjTwistMat0_def (X DT B₀ θ) : conjTwistMat0 X DT B₀ θ =
    let R := (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)
    DT (Matrix.toEuclideanCLM (𝕜 := ℝ) R X) * R * B₀ := by rw [conjTwistMat0]

theorem conjTwistMat1_def (X DT B₀ θ) : conjTwistMat1 X DT B₀ θ =
    let R := (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)
    DT (Matrix.toEuclideanCLM (𝕜 := ℝ) R X) * R * conjTwistShearNorm X * B₀ := by rw [conjTwistMat1]

/-- Periodic coefficient `α₀(θ) = Tr(P₀(θ)ᵀ P₀(θ))` in `eq26`. -/
noncomputable def conjTwistAlpha0 (X : EuclideanSpace ℝ (Fin 2))
    (DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ := lyapunovErrorSq (conjTwistMat0 X DT B₀ θ)

/-- Periodic coefficient `α₁(θ) = 2 Tr(P₀(θ)ᵀ P₁(θ))` in `eq26`. -/
noncomputable def conjTwistAlpha1 (X : EuclideanSpace ℝ (Fin 2))
    (DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ :=
  2 * Matrix.trace ((conjTwistMat0 X DT B₀ θ)ᵀ * conjTwistMat1 X DT B₀ θ)

/-- Periodic coefficient `α₂(θ) = Tr(P₁(θ)ᵀ P₁(θ))` in `eq26`. -/
noncomputable def conjTwistAlpha2 (X : EuclideanSpace ℝ (Fin 2))
    (DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : ℝ := lyapunovErrorSq (conjTwistMat1 X DT B₀ θ)

theorem conjTwistAlpha0_def (X DT B₀ θ) :
    conjTwistAlpha0 X DT B₀ θ = lyapunovErrorSq (conjTwistMat0 X DT B₀ θ) := by rw [conjTwistAlpha0]

theorem conjTwistAlpha1_def (X DT B₀ θ) :
    conjTwistAlpha1 X DT B₀ θ =
      2 * Matrix.trace ((conjTwistMat0 X DT B₀ θ)ᵀ * conjTwistMat1 X DT B₀ θ) := by
  rw [conjTwistAlpha1]

theorem conjTwistAlpha2_def (X DT B₀ θ) :
    conjTwistAlpha2 X DT B₀ θ = lyapunovErrorSq (conjTwistMat1 X DT B₀ θ) := by rw [conjTwistAlpha2]

private lemma rotation_add_two_pi (θ : ℝ) :
    (Matrix.SpecialLinearGroup.rotation (θ + 2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `2π`-periodicity of `conjTwistAlpha0`. -/
theorem conjTwistAlpha0_periodic (X DT B₀ θ) :
    conjTwistAlpha0 X DT B₀ (θ + 2 * Real.pi) = conjTwistAlpha0 X DT B₀ θ := by
  simp only [conjTwistAlpha0_def, conjTwistMat0_def, rotation_add_two_pi]

/-- `2π`-periodicity of `conjTwistAlpha1`. -/
theorem conjTwistAlpha1_periodic (X DT B₀ θ) :
    conjTwistAlpha1 X DT B₀ (θ + 2 * Real.pi) = conjTwistAlpha1 X DT B₀ θ := by
  simp only [conjTwistAlpha1_def, conjTwistMat0_def, conjTwistMat1_def, rotation_add_two_pi]

/-- `2π`-periodicity of `conjTwistAlpha2`. -/
theorem conjTwistAlpha2_periodic (X DT B₀ θ) :
    conjTwistAlpha2 X DT B₀ (θ + 2 * Real.pi) = conjTwistAlpha2 X DT B₀ θ := by
  simp only [conjTwistAlpha2_def, conjTwistMat1_def, rotation_add_two_pi]

/-- Nonnegativity of `conjTwistAlpha2`. -/
theorem conjTwistAlpha2_nonneg (X DT B₀ θ) : 0 ≤ conjTwistAlpha2 X DT B₀ θ :=
  lyapunovErrorSq_nonneg _

/-- Lower bound `2 ≤ α₀(θ)` for any volume-preserving conjugacy `T`. -/
theorem two_le_conjTwistAlpha0 {X : EuclideanSpace ℝ (Fin 2)}
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hinv : DT X * B₀ = 1) (harea : ∀ y, |(DT y).det| = |(DT X).det|) (θ : ℝ) :
    2 ≤ conjTwistAlpha0 X DT B₀ θ := by
  rw [conjTwistAlpha0_def]; set A := conjTwistMat0 X DT B₀ θ
  have hdet_eq : |A.det| = 1 := by
    dsimp only [A]; rw [conjTwistMat0_def, Matrix.det_mul, Matrix.det_mul,
      Matrix.SpecialLinearGroup.det_coe, mul_one, abs_mul, harea, ← abs_mul, ← Matrix.det_mul,
      hinv, Matrix.det_one, abs_one]
  have hlb : 2 * |A.det| ≤ lyapunovErrorSq A := by
    rw [lyapunovErrorSq_eq_sum_sq, Matrix.det_fin_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    rcases abs_choice (A 0 0 * A 1 1 - A 0 1 * A 1 0) with h | h <;> rw [h]
    · nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
    · nlinarith [sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]
  simpa [hdet_eq] using hlb

/-- Exact Fréchet derivative and `eq26` expansion for `M = T ∘ integrableTwistMap Ω ∘ T⁻¹`. -/
theorem hasFDerivAt_conjTwist_iterate {Ω Ω' : ℝ → ℝ}
    {T Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hinvL : ∀ y, Tinv (T y) = y) (hinvR : ∀ y, T (Tinv y) = y)
    (hT : ∀ y, HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) (DT y)) y)
    (hTinv : HasFDerivAt Tinv (Matrix.toEuclideanCLM (𝕜 := ℝ) B₀) x)
    (hΩ : HasDerivAt Ω (Ω' (twistAction (Tinv x))) (twistAction (Tinv x))) (n : ℕ) :
    let M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := T ∘ integrableTwistMap Ω ∘ Tinv
    let X : EuclideanSpace ℝ (Fin 2) := Tinv x
    let J : ℝ := twistAction X
    let DM_n : Matrix (Fin 2) (Fin 2) ℝ :=
      DT ((integrableTwistMap Ω)^[n] X) * twistMapJacobian Ω Ω' n X * B₀
    HasFDerivAt (fun y ↦ M^[n] y) (Matrix.toEuclideanCLM (𝕜 := ℝ) DM_n) x ∧
      lyapunovErrorSq DM_n =
        conjTwistAlpha0 X DT B₀ ((n : ℝ) * Ω J) +
          (n : ℝ) * (J * Ω' J) * conjTwistAlpha1 X DT B₀ ((n : ℝ) * Ω J) +
          (J * Ω' J * (n : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ ((n : ℝ) * Ω J) := by
  dsimp only; set M := T ∘ integrableTwistMap Ω ∘ Tinv; set X := Tinv x; set J := twistAction X
  set DM_n := DT ((integrableTwistMap Ω)^[n] X) * twistMapJacobian Ω Ω' n X * B₀
  have hiter : ∀ y, M^[n] y = T ((integrableTwistMap Ω)^[n] (Tinv y)) := fun y ↦ by
    induction n with
    | zero => exact (hinvR y).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [M, hinvL]
  have hcomp := (hT _).comp x ((hasFDerivAt_integrableTwistMap_iterate hΩ n).comp x hTinv)
  have hclm : ((Matrix.toEuclideanCLM (𝕜 := ℝ) (DT ((integrableTwistMap Ω)^[n] X))).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (twistMapJacobian Ω Ω' n X)).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ) B₀))) = Matrix.toEuclideanCLM (𝕜 := ℝ) DM_n := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) _ *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) _ * Matrix.toEuclideanCLM (𝕜 := ℝ) B₀) = _
    rw [← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)), ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)),
      ← Matrix.mul_assoc]
  refine ⟨hclm ▸ (funext hiter ▸ hcomp), ?_⟩
  set s := (n : ℝ) * (J * Ω' J); set P₀ := conjTwistMat0 X DT B₀ ((n : ℝ) * Ω J)
  set P₁ := conjTwistMat1 X DT B₀ ((n : ℝ) * Ω J)
  have hDM : DM_n = P₀ + s • P₁ := by
    have hs : ((n : ℝ) * Ω' J) • twistShearMat X = s • conjTwistShearNorm X := by
      rw [← twistAction_smul_conjTwistShearNorm X, smul_smul]; congr 1
      change (n : ℝ) * Ω' J * twistAction X = s; dsimp only [J, s]; ring
    dsimp only [DM_n, P₀, P₁]
    rw [integrableTwistMap_iterate Ω n X, conjTwistMat0_def, conjTwistMat1_def,
      twistMapJacobian_def]
    change _ * (_ * (1 + ((n : ℝ) * Ω' J) • twistShearMat X)) * B₀ = _
    rw [hs]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc]; rfl
  rw [hDM, lyapunovErrorSq_def, conjTwistAlpha0_def, conjTwistAlpha1_def, conjTwistAlpha2_def,
    lyapunovErrorSq_def, lyapunovErrorSq_def]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hsym : Matrix.trace (P₁ᵀ * P₀) = Matrix.trace (P₀ᵀ * P₁) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  change _ = (P₀ᵀ * P₀).trace + s * (2 * (P₀ᵀ * P₁).trace) +
    (J * Ω' J * ↑n) ^ 2 * (P₁ᵀ * P₁).trace
  rw [hsym]; dsimp only [s]; ring

private lemma periodic_reduce_Icc {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (θ : ℝ) : ∃ r ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g θ = g r := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩,
    (hper.sub_int_mul_eq _).symm⟩
  · nlinarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))]
  · nlinarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]

private lemma continuous_conjTwist_mats (X : EuclideanSpace ℝ (Fin 2))
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hDT : Continuous DT)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (conjTwistMat0 X DT B₀) ∧ Continuous (conjTwistMat1 X DT B₀) := by
  have hR : Continuous (fun θ : ℝ ↦
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) :=
    continuous_subtype_val.comp Matrix.SpecialLinearGroup.continuous_rotation
  have hRX : Continuous (fun θ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) X) := by
    rw [show (fun θ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ) X) = fun θ ↦
        (Real.cos θ * X 0 + Real.sin θ * X 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (-Real.sin θ * X 0 + Real.cos θ * X 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 from
      funext fun θ ↦ rotation_toEuclideanCLM_eq θ X]
    fun_prop
  have hDT_R := hDT.comp hRX
  have h0 : conjTwistMat0 X DT B₀ = _ := funext (conjTwistMat0_def X DT B₀)
  have h1 : conjTwistMat1 X DT B₀ = _ := funext (conjTwistMat1_def X DT B₀)
  exact ⟨h0 ▸ (hDT_R.mul hR).mul continuous_const,
    h1 ▸ ((hDT_R.mul hR).mul continuous_const).mul continuous_const⟩

/-- Uniform bounds on the periodic coefficients `α₀, α₁, α₂` in `eq26` whenever `DT` is
continuous. -/
theorem conjTwistAlphas_bounded (X : EuclideanSpace ℝ (Fin 2))
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} (hDT : Continuous DT)
    (B₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ θ : ℝ,
      |conjTwistAlpha0 X DT B₀ θ| ≤ C₀ ∧ |conjTwistAlpha1 X DT B₀ θ| ≤ C₁ ∧
      |conjTwistAlpha2 X DT B₀ θ| ≤ C₂ := by
  rcases continuous_conjTwist_mats X hDT B₀ with ⟨hP0, hP1⟩
  have bnd : ∀ {g : ℝ → ℝ}, Continuous g → Function.Periodic g (2 * Real.pi) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, |g θ| ≤ C := fun hg hper ↦ by
    rcases isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun θ ↦ ?_⟩
    rcases periodic_reduce_Icc hper θ with ⟨r, hr, hgr⟩
    rw [hgr]; exact (hC r hr).trans (le_max_left _ _)
  have e0 : conjTwistAlpha0 X DT B₀ = fun θ ↦
      Matrix.trace ((conjTwistMat0 X DT B₀ θ)ᵀ * conjTwistMat0 X DT B₀ θ) :=
    funext fun θ ↦ by rw [conjTwistAlpha0_def, lyapunovErrorSq_def]
  have e1 : conjTwistAlpha1 X DT B₀ = _ := funext (conjTwistAlpha1_def X DT B₀)
  have e2 : conjTwistAlpha2 X DT B₀ = fun θ ↦
      Matrix.trace ((conjTwistMat1 X DT B₀ θ)ᵀ * conjTwistMat1 X DT B₀ θ) :=
    funext fun θ ↦ by rw [conjTwistAlpha2_def, lyapunovErrorSq_def]
  rcases bnd (e0 ▸ (hP0.matrix_transpose.mul hP0).matrix_trace)
      (conjTwistAlpha0_periodic X DT B₀) with ⟨C₀, hC₀, h0⟩
  rcases bnd (e1 ▸ continuous_const.mul (hP0.matrix_transpose.mul hP1).matrix_trace)
      (conjTwistAlpha1_periodic X DT B₀) with ⟨C₁, hC₁, h1⟩
  rcases bnd (e2 ▸ (hP1.matrix_transpose.mul hP1).matrix_trace)
      (conjTwistAlpha2_periodic X DT B₀) with ⟨C₂, hC₂, h2⟩
  exact ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, fun θ ↦ ⟨h0 θ, h1 θ, h2 θ⟩⟩

/-- Cubic upper bound `E_{R,n}^2 = O(n^3)` for a smoothly conjugated integrable 2D twist map. -/
theorem reversibilityErrorSq_conjTwist_isBigO {Ω Ω' : ℝ → ℝ}
    {T Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hinvL : ∀ y, Tinv (T y) = y) (hinvR : ∀ y, T (Tinv y) = y)
    (hT : ∀ y, HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) (DT y)) y) (hDT : Continuous DT)
    (hTinv : HasFDerivAt Tinv (Matrix.toEuclideanCLM (𝕜 := ℝ) B₀) x)
    (hΩ : HasDerivAt Ω (Ω' (twistAction (Tinv x))) (twistAction (Tinv x))) :
    let X : EuclideanSpace ℝ (Fin 2) := Tinv x
    let DM : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      DT ((integrableTwistMap Ω)^[k] X) * twistMapJacobian Ω Ω' k X * B₀
    (fun n : ℕ ↦ reversibilityErrorSq DM n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  dsimp only; set X := Tinv x; set J := twistAction X; set c := |J * Ω' J|
  set DM : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    DT ((integrableTwistMap Ω)^[k] X) * twistMapJacobian Ω Ω' k X * B₀
  rcases conjTwistAlphas_bounded X hDT B₀ with ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hbnd⟩
  have hEL : ∀ k : ℕ, lyapunovErrorSq (DM k) ≤ c ^ 2 * C₂ * (k : ℝ) ^ 2 + c * C₁ * (k : ℝ) + C₀ :=
    fun k ↦ by
    have hE := (hasFDerivAt_conjTwist_iterate hinvL hinvR hT hTinv hΩ k).2
    rcases hbnd ((k : ℝ) * Ω J) with ⟨h0, h1, h2⟩
    have h1' : (k : ℝ) * (J * Ω' J) * conjTwistAlpha1 X DT B₀ ((k : ℝ) * Ω J) ≤ c * C₁ * (k : ℝ) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * c * |conjTwistAlpha1 X DT B₀ _| ≤ (k : ℝ) * c * C₁ := by gcongr
          _ = c * C₁ * (k : ℝ) := by ring)
    have h2' : (J * Ω' J * (k : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ ((k : ℝ) * Ω J) ≤
        c ^ 2 * C₂ * (k : ℝ) ^ 2 := by
      rw [mul_pow, ← sq_abs (J * Ω' J)]
      calc c ^ 2 * (k : ℝ) ^ 2 * conjTwistAlpha2 X DT B₀ _ ≤ c ^ 2 * (k : ℝ) ^ 2 * C₂ :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (by positivity)
        _ = c ^ 2 * C₂ * (k : ℝ) ^ 2 := by ring
    linarith only [hE, (le_abs_self _).trans h0, h1', h2']
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C₀ + c * C₁ + 2 * c ^ 2 * C₂, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hER := (reversibilityErrorSq_quad_bounds DM).1 hEL n
  rw [Real.norm_of_nonneg (reversibilityErrorSq_nonneg DM n), Real.norm_of_nonneg (by positivity)]
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  linarith only [hER, mul_le_mul_of_nonneg_left hn_le (by positivity : 0 ≤ 2 * C₀),
    mul_le_mul_of_nonneg_left hn2_le (by positivity : 0 ≤ c * C₁),
    mul_le_mul_of_nonneg_left hn_le (by positivity : 0 ≤ c ^ 2 * C₂),
    show 0 ≤ c ^ 2 * C₂ * (n : ℝ) ^ 3 by positivity]

private lemma conjTwistAlpha2_pos {X : EuclideanSpace ℝ (Fin 2)}
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hDTdet : ∀ y, (DT y).det ≠ 0) (hBdet : B₀.det ≠ 0) (hX : X ≠ 0) (θ : ℝ) :
    0 < conjTwistAlpha2 X DT B₀ θ := by
  refine lt_of_le_of_ne (conjTwistAlpha2_nonneg X DT B₀ θ) (fun hzero ↦ ?_)
  have hP1 : conjTwistMat1 X DT B₀ θ = 0 := by
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, (conjTwistMat1 X DT B₀ θ i j) ^ 2 = 0 := by
      simpa [conjTwistAlpha2_def, lyapunovErrorSq_eq_sum_sq] using hzero.symm
    ext i j; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg
        fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)) j (Finset.mem_univ j))
  set R := (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)
  set D := DT (Matrix.toEuclideanCLM (𝕜 := ℝ) R X)
  have hS0 : conjTwistShearNorm X = 0 := by
    calc conjTwistShearNorm X = R⁻¹ * D⁻¹ * (D * R * conjTwistShearNorm X * B₀) * B₀⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv B₀ (isUnit_iff_ne_zero.mpr hBdet), Matrix.mul_one]
          simp only [← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr (hDTdet _)), Matrix.one_mul,
            Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr
              (by rw [Matrix.SpecialLinearGroup.det_coe]; norm_num)), Matrix.one_mul]
      _ = R⁻¹ * D⁻¹ * conjTwistMat1 X DT B₀ θ * B₀⁻¹ := by rw [conjTwistMat1_def]
      _ = 0 := by rw [hP1]; simp
  have hShear : twistShearMat X = 0 := by
    rw [← twistAction_smul_conjTwistShearNorm X, hS0, smul_zero]
  have h0 : X 0 = 0 := by
    simpa [twistShearMat_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hShear
  have h1 : X 1 = 0 := by
    simpa [twistShearMat_def] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hShear
  exact hX (by ext i; fin_cases i <;> simp [h0, h1])

/-- Cubic lower bound `c * n^3 ≤ E_{R,n}^2` for a nondegenerate conjugated twist map (`X ≠ 0`,
`Ω'(J) ≠ 0`). -/
theorem reversibilityErrorSq_conjTwist_eventually_ge {Ω Ω' : ℝ → ℝ}
    {T Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hinvL : ∀ y, Tinv (T y) = y) (hinvR : ∀ y, T (Tinv y) = y)
    (hT : ∀ y, HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) (DT y)) y) (hDT : Continuous DT)
    (hDTdet : ∀ y, (DT y).det ≠ 0) (hBdet : B₀.det ≠ 0)
    (hTinv : HasFDerivAt Tinv (Matrix.toEuclideanCLM (𝕜 := ℝ) B₀) x)
    (hΩ : HasDerivAt Ω (Ω' (twistAction (Tinv x))) (twistAction (Tinv x)))
    (hX : Tinv x ≠ 0) (hΩ' : Ω' (twistAction (Tinv x)) ≠ 0) :
    let X : EuclideanSpace ℝ (Fin 2) := Tinv x
    let DM : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      DT ((integrableTwistMap Ω)^[k] X) * twistMapJacobian Ω Ω' k X * B₀
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 3 ≤ reversibilityErrorSq DM n := by
  dsimp only; set X := Tinv x; set J := twistAction X
  set DM : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    DT ((integrableTwistMap Ω)^[k] X) * twistMapJacobian Ω Ω' k X * B₀
  have hP1c := (continuous_conjTwist_mats X hDT B₀).2
  have hc2 : Continuous (conjTwistAlpha2 X DT B₀) := by
    rw [show conjTwistAlpha2 X DT B₀ = fun θ ↦
        Matrix.trace ((conjTwistMat1 X DT B₀ θ)ᵀ * conjTwistMat1 X DT B₀ θ) from
      funext fun θ ↦ by rw [conjTwistAlpha2_def, lyapunovErrorSq_def]]
    exact (hP1c.matrix_transpose.mul hP1c).matrix_trace
  rcases isCompact_Icc.exists_isMinOn
      (⟨0, ⟨le_rfl, by positivity⟩⟩ : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty)
      hc2.continuousOn with
    ⟨θ₀, _, hmin⟩
  set m₂ := conjTwistAlpha2 X DT B₀ θ₀
  have hm₂_pos : 0 < m₂ := conjTwistAlpha2_pos hDTdet hBdet hX θ₀
  have hm₂_le : ∀ θ : ℝ, m₂ ≤ conjTwistAlpha2 X DT B₀ θ := fun θ ↦ by
    rcases periodic_reduce_Icc (conjTwistAlpha2_periodic X DT B₀) θ with ⟨r, hr, hgr⟩
    rw [hgr]; exact hmin hr
  rcases conjTwistAlphas_bounded X hDT B₀ with ⟨C₀, C₁, _, hC₀, hC₁, _, hbnd⟩
  have hJ_pos : 0 < J := by
    dsimp only [J]; rw [twistAction_def]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hX))
  set a := J * Ω' J; have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hJ_pos.ne' hΩ')
  have hEL_lb : ∀ k : ℕ, a ^ 2 * m₂ * (k : ℝ) ^ 2 + (-|a| * C₁) * (k : ℝ) + (-C₀) ≤
      lyapunovErrorSq (DM k) := fun k ↦ by
    have hE := (hasFDerivAt_conjTwist_iterate hinvL hinvR hT hTinv hΩ k).2
    rcases hbnd ((k : ℝ) * Ω J) with ⟨h0, h1, _⟩
    have h1' : -(|a| * C₁ * (k : ℝ)) ≤ (k : ℝ) * a * conjTwistAlpha1 X DT B₀ ((k : ℝ) * Ω J) :=
      neg_le_of_abs_le (by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |a| * |conjTwistAlpha1 X DT B₀ _| ≤ (k : ℝ) * |a| * C₁ := by gcongr
          _ = |a| * C₁ * (k : ℝ) := by ring)
    have h2' : a ^ 2 * m₂ * (k : ℝ) ^ 2 ≤
        (a * (k : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ ((k : ℝ) * Ω J) :=
      calc a ^ 2 * m₂ * (k : ℝ) ^ 2 = (a * (k : ℝ)) ^ 2 * m₂ := by ring
        _ ≤ (a * (k : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ _ :=
          mul_le_mul_of_nonneg_left (hm₂_le _) (by positivity)
    change _ ≤ _ at h1' h2'
    dsimp only [a] at hE h1' h2' ⊢; linarith only [hE, neg_le_of_abs_le h0, h1', h2']
  set c := a ^ 2 * m₂ / 3; have hc_pos : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((|a| * C₁ + 2 * C₀) / c)
  refine ⟨c, hc_pos, eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩⟩
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hER_lb := (reversibilityErrorSq_quad_bounds DM).2 hEL_lb n
  have hgap : |a| * C₁ + 2 * C₀ ≤ c * (n : ℝ) := by
    have := (div_lt_iff₀ hc_pos).mp hN; nlinarith [this, hnN, hc_pos]
  have hrem : |a| * C₁ * (n : ℝ) ^ 2 + 2 * C₀ * (n : ℝ) ≤ c * (n : ℝ) ^ 3 :=
    calc |a| * C₁ * (n : ℝ) ^ 2 + 2 * C₀ * (n : ℝ)
        ≤ |a| * C₁ * (n : ℝ) ^ 2 + 2 * C₀ * (n : ℝ) ^ 2 := by
          gcongr; exact le_self_pow₀ hn1 (by norm_num)
      _ = (|a| * C₁ + 2 * C₀) * (n : ℝ) ^ 2 := by ring
      _ ≤ (c * (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
      _ = c * (n : ℝ) ^ 3 := by ring
  have hlead : 2 * c * (n : ℝ) ^ 3 ≤ 2 * (a ^ 2 * m₂) * ((n : ℝ) ^ 3 / 3 + (n : ℝ) / 6) := by
    have : 0 ≤ a ^ 2 * m₂ * (n : ℝ) / 3 := by positivity
    dsimp only [c] at *; linarith only [this]
  linarith only [hER_lb, hrem, hlead]

/-- Subleading remainder bound (L777–778): after subtracting the quadratic-in-`k` sum
`2 (J Ω'(J))^2 ∑_{k < n} k^2 α₂(k Ω(J))` (plus endpoint `(n J Ω'(J))^2 α₂`), the oscillation
difference in `E_{R,n}^2` grows at most as `O(n^2)`. -/
theorem reversibilityErrorSq_conjTwist_sub_quad_isBigO {Ω Ω' : ℝ → ℝ}
    {T Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {DT : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {B₀ : Matrix (Fin 2) (Fin 2) ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hinvL : ∀ y, Tinv (T y) = y) (hinvR : ∀ y, T (Tinv y) = y)
    (hT : ∀ y, HasFDerivAt T (Matrix.toEuclideanCLM (𝕜 := ℝ) (DT y)) y) (hDT : Continuous DT)
    (hTinv : HasFDerivAt Tinv (Matrix.toEuclideanCLM (𝕜 := ℝ) B₀) x)
    (hΩ : HasDerivAt Ω (Ω' (twistAction (Tinv x))) (twistAction (Tinv x))) :
    let X : EuclideanSpace ℝ (Fin 2) := Tinv x
    let J : ℝ := twistAction X
    let DM : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      DT ((integrableTwistMap Ω)^[k] X) * twistMapJacobian Ω Ω' k X * B₀
    let Q : ℕ → ℝ := fun n ↦
      (J * Ω' J * (n : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ ((n : ℝ) * Ω J) +
        2 * ∑ k ∈ Finset.range n,
          (J * Ω' J * (k : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ ((k : ℝ) * Ω J)
    (fun n : ℕ ↦ reversibilityErrorSq DM n - Q n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  dsimp only; set X := Tinv x; set J := twistAction X; set a := |J * Ω' J|
  set DM : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    DT ((integrableTwistMap Ω)^[k] X) * twistMapJacobian Ω Ω' k X * B₀
  let q : ℕ → ℝ := fun k ↦
    (J * Ω' J * (k : ℝ)) ^ 2 * conjTwistAlpha2 X DT B₀ ((k : ℝ) * Ω J)
  let Q : ℕ → ℝ := fun n ↦ q n + 2 * ∑ k ∈ Finset.range n, q k
  have hQ_eq (n : ℕ) (hn : 1 ≤ n) : reversibilityErrorSq DM n - Q n =
      (lyapunovErrorSq (DM n) - q n) - lyapunovErrorSq (DM 0) +
        2 * ∑ k ∈ Finset.range n, (lyapunovErrorSq (DM k) - q k) := by
    have hsum : reversibilityErrorSq DM n =
        lyapunovErrorSq (DM n) - lyapunovErrorSq (DM 0) +
          2 * ∑ k ∈ Finset.range n, lyapunovErrorSq (DM k) := by
      induction n, hn using Nat.le_induction with
      | base => simp [reversibilityErrorSq_succ]; ring
      | succ n _ ih => rw [reversibilityErrorSq_succ, ih, Finset.sum_range_succ]; ring
    rw [hsum]; dsimp only [Q]; simp_rw [Finset.sum_sub_distrib]; ring
  rcases conjTwistAlphas_bounded X hDT B₀ with ⟨C₀, C₁, _, hC₀, hC₁, _, hbnd⟩
  have hrem (k : ℕ) : |lyapunovErrorSq (DM k) - q k| ≤ C₀ + a * C₁ * (k : ℝ) := by
    have hE := (hasFDerivAt_conjTwist_iterate hinvL hinvR hT hTinv hΩ k).2
    rcases hbnd ((k : ℝ) * Ω J) with ⟨h0, h1, _⟩
    have hdiff : lyapunovErrorSq (DM k) - q k =
        conjTwistAlpha0 X DT B₀ ((k : ℝ) * Ω J) +
          (k : ℝ) * (J * Ω' J) * conjTwistAlpha1 X DT B₀ ((k : ℝ) * Ω J) := by
      dsimp only [q]; linarith only [hE]
    rw [hdiff]
    refine (abs_add_le _ _).trans (add_le_add h0 ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    calc (k : ℝ) * a * |conjTwistAlpha1 X DT B₀ _| ≤ (k : ℝ) * a * C₁ := by gcongr
      _ = a * C₁ * (k : ℝ) := by ring
  have hDM0 : |lyapunovErrorSq (DM 0)| ≤ C₀ := by
    have h0 := hrem 0
    simpa only [q, Nat.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero,
      add_zero] using h0
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * C₀ + 3 * a * C₁, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : |reversibilityErrorSq DM n - Q n| ≤
      |lyapunovErrorSq (DM n) - q n| + |lyapunovErrorSq (DM 0)| +
        2 * ∑ k ∈ Finset.range n, |lyapunovErrorSq (DM k) - q k| := by
    rw [hQ_eq n hn]
    have htri1 := abs_add_le ((lyapunovErrorSq (DM n) - q n) - lyapunovErrorSq (DM 0))
      (2 * ∑ k ∈ Finset.range n, (lyapunovErrorSq (DM k) - q k))
    have htri2 := abs_sub (lyapunovErrorSq (DM n) - q n) (lyapunovErrorSq (DM 0))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
    linarith only [htri1, htri2,
      Finset.abs_sum_le_sum_abs (fun k ↦ lyapunovErrorSq (DM k) - q k) (Finset.range n)]
  have hsum_le : ∑ k ∈ Finset.range n, |lyapunovErrorSq (DM k) - q k| ≤
      (n : ℝ) * (C₀ + a * C₁ * (n : ℝ)) := by
    calc ∑ k ∈ Finset.range n, |lyapunovErrorSq (DM k) - q k|
        ≤ ∑ _k ∈ Finset.range n, (C₀ + a * C₁ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ (hrem k).trans ?_
          have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
          gcongr
      _ = (n : ℝ) * (C₀ + a * C₁ * (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have haC1 : 0 ≤ a * C₁ := mul_nonneg (abs_nonneg _) hC₁
  calc |reversibilityErrorSq DM n - Q n|
      ≤ (C₀ + a * C₁ * (n : ℝ)) + C₀ + 2 * ((n : ℝ) * (C₀ + a * C₁ * (n : ℝ))) :=
        h1.trans (add_le_add (add_le_add (hrem n) hDM0)
          (mul_le_mul_of_nonneg_left hsum_le (by norm_num)))
    _ = 2 * C₀ * 1 + 2 * C₀ * (n : ℝ) + a * C₁ * (n : ℝ) + 2 * (a * C₁) * (n : ℝ) ^ 2 := by ring
    _ ≤ 2 * C₀ * (n : ℝ) ^ 2 + 2 * C₀ * (n : ℝ) ^ 2 + a * C₁ * (n : ℝ) ^ 2 +
          2 * (a * C₁) * (n : ℝ) ^ 2 := by gcongr
    _ = (4 * C₀ + 3 * a * C₁) * (n : ℝ) ^ 2 := by ring

end IntegrableTwistMap

end

end Papers.arxiv_2101_04589
