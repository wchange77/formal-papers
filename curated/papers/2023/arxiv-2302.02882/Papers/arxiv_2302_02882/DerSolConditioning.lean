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

public import Papers.arxiv_2302_02882.DahlquistTest
public import Papers.arxiv_2302_02882.DirectJacobian

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Single-Stage DerSol Formulation and Analytical Dahlquist Conditioning Comparison

This module formalizes the single-stage DerSol formulation and Example 2 (Part 2) conditioning
analysis of Subsection 4.2 (`sec_DerSol.tex`, lines 60–113, 150–156, and 369–378) of Chouchoulis
and Schütz (`arXiv:2302.02882v1`):

1. **Single-stage DerSol formulation and Example 2 (Part 2)**: bounded recursive operator
   evaluation `evalFinDerOperators`, single-stage DerSol residual `derSolSingleStageResidual` and
   exact root equivalence `derSolSingleStageResidual_eq_zero_iff`, scalar third-order implicit
   Taylor DerSol residual `taylor3DerSolResidual`, and its `4 × 4` Jacobian matrix
   `taylor3DerSolJacobian` (`fderiv_taylor3DerSolResidual_eq`).
2. **Analytical `4 × 4` Dahlquist conditioning separation** (`sec_DerSol.tex` lines 98–112,
   155–156, and 369–374): closed-form `4 × 4` Jacobians `dahlquistTaylor3EJJacobian` and
   `dahlquistTaylor3RecJacobian`, strict structural distinctness at `r = 3`
   (`dahlquistTaylor3EJJacobian_ne_rec`), exact determinants, and sharp asymptotic conditioning
   rates `cond₁(𝓕'_EJ) = Θ(ε⁻¹)` (`l1CondNumber_dahlquistTaylor3EJJacobian_isTheta`) versus
   `cond₁(𝓕'_rec) = Θ(ε⁻²)` (`l1CondNumber_dahlquistTaylor3RecJacobian_isTheta`,
   `not_l1CondNumber_dahlquistTaylor3RecJacobian_isBigO_inv`).

## Main declarations

* `evalFinDerOperators`, `eq_evalFinDerOperators_of_forall_succ`, `derSolSingleStageResidual`,
  `derSolSingleStageResidual_eq_zero_iff`, `taylor3DerSolResidual`,
  `taylor3DerSolResidual_eq_derSolSingleStageResidual`, `taylor3DerSolJacobian`,
  `fderiv_taylor3DerSolResidual_eq`.
* `dahlquistTaylor3EJJacobian`, `dahlquistTaylor3RecJacobian`,
  `taylor3DerSolJacobian_dahlquist_ej`, `taylor3DerSolJacobian_dahlquist_rec`,
  `dahlquistTaylor3EJJacobian_ne_rec`, `det_dahlquistTaylor3EJJacobian`,
  `det_dahlquistTaylor3RecJacobian`, `l1CondNumber_dahlquistTaylor3EJJacobian_isTheta`,
  `l1CondNumber_dahlquistTaylor3RecJacobian_isTheta`,
  `not_l1CondNumber_dahlquistTaylor3RecJacobian_isBigO_inv`.

## Source correspondence

* `arXiv:2302.02882v1`, `sec_DerSol.tex` (Subsection 4.2, ,
  Example 2 Part 2 , , lines 60–113,
  155–156, and 369–374): Sections 1–2 declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02882

open Asymptotics Filter Finset Matrix NumericalAnalysis Set
open scoped ContDiff Nat Topology

private lemma sum_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    (∑ i : Fin 3, f i) = f 0 + f (Fin.succ 0) + f (Fin.succ (Fin.succ 0)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  abel

private lemma sum_fin4 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ i : Fin 4, f i) =
      f 0 + f (Fin.succ 0) + f (Fin.succ (Fin.succ 0)) + f (Fin.succ (Fin.succ (Fin.succ 0))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  abel

private lemma forall_fin4 {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P (Fin.succ 0) ∧ P (Fin.succ (Fin.succ 0)) ∧
      P (Fin.succ (Fin.succ (Fin.succ 0))) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]

/-! ### 1. Single-Stage DerSol Formulation and Third-Order Taylor Residual -/

section DerSolSingleStage

/-- Recursive evaluation of a bounded `Fin r`-indexed family of derivative dependency operators
`Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E` at orders `0, ..., r`. -/
def evalFinDerOperators {r : ℕ} {E : Type*} (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E)
    (j : Fin (r + 1)) (y : E) : E :=
  if hj : j.1 = 0 then y
  else
    let k : Fin r := ⟨j.1 - 1, by omega⟩
    Ψ k (fun m : Fin (k.1 + 1) ↦ evalFinDerOperators Ψ ⟨m.1, by omega⟩ y)
termination_by j.1
decreasing_by exact Nat.lt_of_lt_of_eq m.2 (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj))

@[simp, grind =]
theorem evalFinDerOperators_zero {r : ℕ} {E : Type*}
    (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E) (y : E) :
    evalFinDerOperators Ψ 0 y = y := by
  rw [evalFinDerOperators]; simp

@[simp, grind =]
theorem evalFinDerOperators_succ {r : ℕ} {E : Type*}
    (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E) (k : Fin r) (y : E) :
    evalFinDerOperators Ψ k.succ y =
      Ψ k (fun m : Fin (k.1 + 1) ↦
        evalFinDerOperators Ψ (Fin.castLE (by omega) m) y) := by
  conv_lhs => rw [evalFinDerOperators]
  simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte]
  rfl

/-- Any tuple `z : Fin (r + 1) → E` satisfying the recursive equations
`z k.succ = Ψ k (z 0, ..., z k)` agrees at every index `j` with `evalFinDerOperators Ψ j (z 0)`. -/
theorem eq_evalFinDerOperators_of_forall_succ {r : ℕ} {E : Type*}
    {Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E} {z : Fin (r + 1) → E}
    (hz : ∀ k : Fin r, z k.succ = Ψ k (fun m : Fin (k.1 + 1) ↦ z (Fin.castLE (by omega) m))) :
    ∀ j : Fin (r + 1), z j = evalFinDerOperators Ψ j (z 0) := by
  intro ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · let k : Fin r := ⟨n, by omega⟩
      change z k.succ = evalFinDerOperators Ψ k.succ (z 0)
      rw [hz k, evalFinDerOperators_succ]
      congr 1
      ext m
      exact ih m.1 (Nat.lt_succ_of_le (Nat.le_of_lt_succ m.2)) (by omega)

/-- Single-stage DerSol residual `𝓕(z)` (`z = (z_0, z_1, ..., z_r)`) combining stage equation `0`
with the `r` derivative dependency equations `Ψ_k(z_0, ..., z_{k-1}) - z_k = 0`. -/
def derSolSingleStageResidual {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin r → ℝ) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E) (Δt : ℝ) (yn : E)
    (z : Fin (r + 1) → E) : Fin (r + 1) → E :=
  Fin.cons
    (z 0 - yn - ∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • z k.succ)
    (fun k : Fin r ↦ Ψ k (fun m : Fin (k.1 + 1) ↦ z (Fin.castLE (by omega) m)) - z k.succ)

@[simp, grind =]
theorem derSolSingleStageResidual_zero {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin r → ℝ) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E) (Δt : ℝ) (yn : E)
    (z : Fin (r + 1) → E) :
    derSolSingleStageResidual a Ψ Δt yn z 0 =
      z 0 - yn - ∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • z k.succ := by
  simp [derSolSingleStageResidual]

@[simp, grind =]
theorem derSolSingleStageResidual_succ {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin r → ℝ) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E) (Δt : ℝ) (yn : E)
    (z : Fin (r + 1) → E) (k : Fin r) :
    derSolSingleStageResidual a Ψ Δt yn z k.succ =
      Ψ k (fun m : Fin (k.1 + 1) ↦ z (Fin.castLE (by omega) m)) - z k.succ := by
  simp [derSolSingleStageResidual]

/-- Exact algebraic root equivalence for single-stage DerSol: `derSolSingleStageResidual` vanishes
iff each `z_{k+1}` equals the recursively unfolded derivative operator at `z_0` and `z_0` solves the
corresponding single-stage Direct equation. -/
theorem derSolSingleStageResidual_eq_zero_iff {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Fin r → ℝ) (Ψ : (k : Fin r) → (Fin (k.1 + 1) → E) → E) (Δt : ℝ) (yn : E)
    (z : Fin (r + 1) → E) :
    derSolSingleStageResidual a Ψ Δt yn z = 0 ↔
      (∀ k : Fin r, z k.succ = evalFinDerOperators Ψ k.succ (z 0)) ∧
        z 0 = yn + ∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • evalFinDerOperators Ψ k.succ (z 0) := by
  constructor
  · intro h0
    have hsucc : ∀ k : Fin r,
        z k.succ = Ψ k (fun m : Fin (k.1 + 1) ↦ z (Fin.castLE (by omega) m)) := fun k ↦ by
      have hk := congrFun h0 k.succ
      rw [derSolSingleStageResidual_succ, Pi.zero_apply, sub_eq_zero] at hk
      exact hk.symm
    have hall := eq_evalFinDerOperators_of_forall_succ hsucc
    have hsum : (∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • z k.succ) =
        ∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • evalFinDerOperators Ψ k.succ (z 0) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hall k.succ]
    refine ⟨fun k ↦ hall k.succ, ?_⟩
    have hz0 := congrFun h0 0
    rw [derSolSingleStageResidual_zero, Pi.zero_apply, hsum, sub_eq_zero] at hz0
    exact sub_eq_iff_eq_add'.mp hz0
  · rintro ⟨hjets, hz0⟩
    have hall : ∀ j : Fin (r + 1), z j = evalFinDerOperators Ψ j (z 0) :=
      Fin.cases (by simp) hjets
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [derSolSingleStageResidual_zero, Pi.zero_apply]
      have hsum : (∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • z k.succ) =
          ∑ k : Fin r, (Δt ^ (k.1 + 1) * a k) • evalFinDerOperators Ψ k.succ (z 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hjets k]
      rw [hsum]
      conv_lhs => enter [1, 1]; rw [hz0]
      abel
    · rw [derSolSingleStageResidual_succ, Pi.zero_apply, hjets k, evalFinDerOperators_succ]
      have harg : (fun m : Fin (k.1 + 1) ↦ z (Fin.castLE (by omega) m)) =
          fun m : Fin (k.1 + 1) ↦ evalFinDerOperators Ψ (Fin.castLE (by omega) m) (z 0) :=
        funext fun m ↦ hall (Fin.castLE (by omega) m)
      rw [harg, sub_self]

/-- Four-component DerSol nonlinear residual `𝓕(z)` for the scalar third-order implicit Taylor
scheme. -/
noncomputable def taylor3DerSolResidual (Φ : ℝ → ℝ) (Ψ2 : ℝ × ℝ → ℝ) (Ψ3 : ℝ × ℝ × ℝ → ℝ)
    (Δt yn : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 - Δt * z 1 + (Δt ^ 2 / 2) * z 2 - (Δt ^ 3 / 6) * z 3 - yn,
    Φ (z 0) - z 1,
    Ψ2 (z 0, z 1) - z 2,
    Ψ3 (z 0, z 1, z 2) - z 3]

/-- Definitional unfolding of `taylor3DerSolResidual`. -/
theorem taylor3DerSolResidual_def (Φ : ℝ → ℝ) (Ψ2 : ℝ × ℝ → ℝ) (Ψ3 : ℝ × ℝ × ℝ → ℝ)
    (Δt yn : ℝ) (z : Fin 4 → ℝ) :
    taylor3DerSolResidual Φ Ψ2 Ψ3 Δt yn z =
      ![z 0 - Δt * z 1 + (Δt ^ 2 / 2) * z 2 - (Δt ^ 3 / 6) * z 3 - yn,
        Φ (z 0) - z 1,
        Ψ2 (z 0, z 1) - z 2,
        Ψ3 (z 0, z 1, z 2) - z 3] := rfl

/-- `taylor3DerSolResidual` is the specialization of `derSolSingleStageResidual` to
`implicitTaylorTableau 3`. -/
theorem taylor3DerSolResidual_eq_derSolSingleStageResidual (Φ : ℝ → ℝ) (Ψ2 : ℝ × ℝ → ℝ)
    (Ψ3 : ℝ × ℝ × ℝ → ℝ) (Δt yn : ℝ) (z : Fin 4 → ℝ) :
    taylor3DerSolResidual Φ Ψ2 Ψ3 Δt yn z =
      derSolSingleStageResidual (fun k : Fin 3 ↦ (implicitTaylorTableau 3).matrix k 0 0)
        (fun k : Fin 3 ↦
          match k with
          | ⟨0, _⟩ => fun w ↦ Φ (w 0)
          | ⟨1, _⟩ => fun w ↦ Ψ2 (w 0, w 1)
          | ⟨2, _⟩ => fun w ↦ Ψ3 (w 0, w 1, w 2))
        Δt yn z := by
  ext i
  revert i
  rw [forall_fin4]
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [taylor3DerSolResidual, Matrix.cons_val_zero, derSolSingleStageResidual_zero, sum_fin3]
  simp only [implicitTaylorTableau_matrix_apply, Fin.val_zero, Fin.val_succ, zero_add, smul_eq_mul,
    show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ (Fin.succ 0) : Fin 4) = 2 from rfl,
    show (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 4) = 3 from rfl]
  norm_num [Nat.factorial]
  ring

/-- General `4 × 4` DerSol Jacobian matrix `𝓕'(z)` of `taylor3DerSolResidual`. -/
noncomputable def taylor3DerSolJacobian (Φ : ℝ → ℝ) (Ψ2 : ℝ × ℝ → ℝ)
    (Ψ3 : ℝ × ℝ × ℝ → ℝ) (Δt : ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, -Δt, Δt ^ 2 / 2, -(Δt ^ 3 / 6)],
      ![deriv Φ (z 0), -1, 0, 0],
      ![deriv (fun x ↦ Ψ2 (x, z 1)) (z 0), deriv (fun x ↦ Ψ2 (z 0, x)) (z 1), -1, 0],
      ![deriv (fun x ↦ Ψ3 (x, z 1, z 2)) (z 0), deriv (fun x ↦ Ψ3 (z 0, x, z 2)) (z 1),
        deriv (fun x ↦ Ψ3 (z 0, z 1, x)) (z 2), -1]]

private lemma fderiv_pair_apply {Ψ2 : ℝ × ℝ → ℝ} {a b : ℝ}
    (h : DifferentiableAt ℝ Ψ2 (a, b)) (u v : ℝ) :
    fderiv ℝ Ψ2 (a, b) (u, v) =
      deriv (fun x ↦ Ψ2 (x, b)) a * u + deriv (fun x ↦ Ψ2 (a, x)) b * v := by
  have hf1 : HasDerivAt (fun x ↦ Ψ2 (x, b)) (fderiv ℝ Ψ2 (a, b) (1, 0)) a := by
    simpa [Function.comp_def] using (h.hasFDerivAt.comp a
      (((hasDerivAt_id a).hasFDerivAt).prodMk (hasDerivAt_const a b).hasFDerivAt)).hasDerivAt
  have hf2 : HasDerivAt (fun x ↦ Ψ2 (a, x)) (fderiv ℝ Ψ2 (a, b) (0, 1)) b := by
    simpa [Function.comp_def] using (h.hasFDerivAt.comp b
      (((hasDerivAt_const b a).hasFDerivAt).prodMk (hasDerivAt_id b).hasFDerivAt)).hasDerivAt
  have hdec : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdec, map_add, map_smul, map_smul, hf1.deriv, hf2.deriv]
  simp [smul_eq_mul, mul_comm]

private lemma fderiv_triple_apply {Ψ3 : ℝ × ℝ × ℝ → ℝ} {a b c : ℝ}
    (h : DifferentiableAt ℝ Ψ3 (a, b, c)) (u v w : ℝ) :
    fderiv ℝ Ψ3 (a, b, c) (u, v, w) =
      deriv (fun x ↦ Ψ3 (x, b, c)) a * u + deriv (fun x ↦ Ψ3 (a, x, c)) b * v +
        deriv (fun x ↦ Ψ3 (a, b, x)) c * w := by
  have hf1 : HasDerivAt (fun x ↦ Ψ3 (x, b, c)) (fderiv ℝ Ψ3 (a, b, c) (1, (0, 0))) a := by
    simpa [Function.comp_def] using (h.hasFDerivAt.comp a
      (((hasDerivAt_id a).hasFDerivAt).prodMk
        (((hasDerivAt_const a b).hasFDerivAt).prodMk
          (hasDerivAt_const a c).hasFDerivAt))).hasDerivAt
  have hf2 : HasDerivAt (fun x ↦ Ψ3 (a, x, c)) (fderiv ℝ Ψ3 (a, b, c) (0, (1, 0))) b := by
    simpa [Function.comp_def] using (h.hasFDerivAt.comp b
      (((hasDerivAt_const b a).hasFDerivAt).prodMk
        (((hasDerivAt_id b).hasFDerivAt).prodMk
          (hasDerivAt_const b c).hasFDerivAt))).hasDerivAt
  have hf3 : HasDerivAt (fun x ↦ Ψ3 (a, b, x)) (fderiv ℝ Ψ3 (a, b, c) (0, (0, 1))) c := by
    simpa [Function.comp_def] using (h.hasFDerivAt.comp c
      (((hasDerivAt_const c a).hasFDerivAt).prodMk
        (((hasDerivAt_const c b).hasFDerivAt).prodMk
          (hasDerivAt_id c).hasFDerivAt))).hasDerivAt
  have hdec : (u, (v, w)) =
      u • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + v • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        w • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
  rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, hf1.deriv, hf2.deriv, hf3.deriv]
  simp [smul_eq_mul, mul_comm]

/-- For differentiable `Φ`, `Ψ2`, and `Ψ3`, the Fréchet derivative of `taylor3DerSolResidual` at
`z` equals matrix-vector multiplication by `taylor3DerSolJacobian`. -/
theorem fderiv_taylor3DerSolResidual_eq {Φ : ℝ → ℝ} {Ψ2 : ℝ × ℝ → ℝ}
    {Ψ3 : ℝ × ℝ × ℝ → ℝ} (Δt yn : ℝ) {z : Fin 4 → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (z 0)) (hΨ2 : DifferentiableAt ℝ Ψ2 (z 0, z 1))
    (hΨ3 : DifferentiableAt ℝ Ψ3 (z 0, z 1, z 2)) (v : Fin 4 → ℝ) :
    fderiv ℝ (taylor3DerSolResidual Φ Ψ2 Ψ3 Δt yn) z v =
      (taylor3DerSolJacobian Φ Ψ2 Ψ3 Δt z).mulVec v := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  let pair01 : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ := (p 0).prod (p 1)
  let triple012 : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ × ℝ := (p 0).prod ((p 1).prod (p 2))
  let F := taylor3DerSolResidual Φ Ψ2 Ψ3 Δt yn
  have hd0 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ F w 0)
      (p 0 - Δt • p 1 + (Δt ^ 2 / 2) • p 2 - (Δt ^ 3 / 6) • p 3) z :=
    (((((p 0).hasFDerivAt.sub ((p 1).hasFDerivAt.const_mul Δt)).add
      ((p 2).hasFDerivAt.const_mul (Δt ^ 2 / 2))).sub
      ((p 3).hasFDerivAt.const_mul (Δt ^ 3 / 6))).sub_const yn).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [F, taylor3DerSolResidual, p])
  have hd1 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ F w 1)
      ((fderiv ℝ Φ (z 0)).comp (p 0) - p 1) z :=
    ((hΦ.hasFDerivAt.comp z (p 0).hasFDerivAt).sub (p 1).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [F, taylor3DerSolResidual, p])
  have hd2 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ F w 2)
      ((fderiv ℝ Ψ2 (z 0, z 1)).comp pair01 - p 2) z :=
    ((hΨ2.hasFDerivAt.comp z pair01.hasFDerivAt).sub (p 2).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [F, taylor3DerSolResidual, p, pair01])
  have hd3 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ F w 3)
      ((fderiv ℝ Ψ3 (z 0, z 1, z 2)).comp triple012 - p 3) z :=
    ((hΨ3.hasFDerivAt.comp z triple012.hasFDerivAt).sub (p 3).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [F, taylor3DerSolResidual, p, triple012])
  let rowCLM : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ![p 0 - Δt • p 1 + (Δt ^ 2 / 2) • p 2 - (Δt ^ 3 / 6) • p 3,
      (fderiv ℝ Φ (z 0)).comp (p 0) - p 1,
      (fderiv ℝ Ψ2 (z 0, z 1)).comp pair01 - p 2,
      (fderiv ℝ Ψ3 (z 0, z 1, z 2)).comp triple012 - p 3]
  have hdF : HasFDerivAt F (ContinuousLinearMap.pi rowCLM) z := by
    rw [hasFDerivAt_pi, forall_fin4]
    exact ⟨hd0, hd1, hd2, hd3⟩
  rw [hdF.fderiv]
  ext i
  fin_cases i
  · simp [rowCLM, taylor3DerSolJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p]
    ring
  · simp [rowCLM, taylor3DerSolJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p,
      fderiv_eq_smul_deriv]
    ring
  · simp [rowCLM, taylor3DerSolJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p, pair01,
      fderiv_pair_apply hΨ2]
    ring
  · simp [rowCLM, taylor3DerSolJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_four, p, triple012,
      fderiv_triple_apply hΨ3]
    ring

end DerSolSingleStage

/-! ### 2. Analytical `4 × 4` Dahlquist Conditioning Separation (`Θ(ε⁻¹)` vs. `Θ(ε⁻²)`) -/

section DahlquistConditioning

/-- Dahlquist `4 × 4` EJ-DerSol (and A-DerSol) Jacobian `𝓕'_EJ`: lower-bidiagonal derivative block
filled along the subdiagonal with `λ / ε`. -/
noncomputable def dahlquistTaylor3EJJacobian (lam Δt ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, -Δt, Δt ^ 2 / 2, -(Δt ^ 3 / 6)],
      ![lam / ε, -1, 0, 0],
      ![0, lam / ε, -1, 0],
      ![0, 0, lam / ε, -1]]

/-- Dahlquist `4 × 4` rec-DerSol Jacobian `𝓕'_rec`: column `1` accumulates `(λ / ε)²` in row `3`
while entry `(3, 2)` vanishes. -/
noncomputable def dahlquistTaylor3RecJacobian (lam Δt ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, -Δt, Δt ^ 2 / 2, -(Δt ^ 3 / 6)],
      ![lam / ε, -1, 0, 0],
      ![0, lam / ε, -1, 0],
      ![0, (lam / ε) ^ 2, 0, -1]]

/-- Specializing `taylor3DerSolJacobian` to `dahlquistFlux` with `dahlquistEJPsi` yields
`dahlquistTaylor3EJJacobian` identically. -/
theorem taylor3DerSolJacobian_dahlquist_ej (lam Δt ε : ℝ) (z : Fin 4 → ℝ) :
    taylor3DerSolJacobian (dahlquistFlux lam ε) (fun p ↦ dahlquistEJPsi lam ε p.2)
        (fun p ↦ dahlquistEJPsi lam ε p.2.2) Δt z =
      dahlquistTaylor3EJJacobian lam Δt ε := by
  have hd_lin : deriv (fun x : ℝ ↦ (lam / ε) * x) = fun _ ↦ lam / ε := by
    ext x; simp
  rw [← Matrix.ext_iff, forall_fin4]
  simp [taylor3DerSolJacobian, dahlquistTaylor3EJJacobian, dahlquistFlux_def,
    dahlquistEJPsi_apply, hd_lin]

/-- Specializing `taylor3DerSolJacobian` to `dahlquistFlux` with `dahlquistRecPsi` yields
`dahlquistTaylor3RecJacobian` identically, and at `lam = -1` has `(3, 1)`-entry `1 / ε ^ 2`. -/
theorem taylor3DerSolJacobian_dahlquist_rec (lam Δt ε : ℝ) (z : Fin 4 → ℝ) :
    taylor3DerSolJacobian (dahlquistFlux lam ε) (fun p ↦ dahlquistRecPsi lam ε 2 p.2)
        (fun p ↦ dahlquistRecPsi lam ε 3 p.2.1) Δt z =
      dahlquistTaylor3RecJacobian lam Δt ε ∧
      dahlquistTaylor3RecJacobian (-1) Δt ε 3 1 = 1 / ε ^ 2 := by
  have hd1 : deriv (fun x : ℝ ↦ (lam / ε) * x) = fun _ ↦ lam / ε := by
    ext x; simp
  have hd2 : deriv (fun x : ℝ ↦ (lam / ε) ^ 2 * x) = fun _ ↦ (lam / ε) ^ 2 := by
    ext x; simp
  refine ⟨?_, by simp [dahlquistTaylor3RecJacobian]; ring⟩
  rw [← Matrix.ext_iff, forall_fin4]
  simp [taylor3DerSolJacobian, dahlquistTaylor3RecJacobian, dahlquistFlux_def,
    dahlquistRecPsi_apply, hd1, hd2]

/-- At `r = 3` derivatives, `𝓕'_EJ` and `𝓕'_rec` are distinct matrices whenever `lam ≠ 0` and
`ε ≠ 0`. -/
theorem dahlquistTaylor3EJJacobian_ne_rec {lam : ℝ} (hlam : lam ≠ 0) (Δt : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    dahlquistTaylor3EJJacobian lam Δt ε ≠ dahlquistTaylor3RecJacobian lam Δt ε := by
  intro heq
  have h32 := congr_fun (congr_fun heq 3) 2
  simp only [dahlquistTaylor3EJJacobian, dahlquistTaylor3RecJacobian, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val] at h32
  exact div_ne_zero hlam hε h32

/-- Exact determinant of `dahlquistTaylor3EJJacobian lam Δt ε`. -/
theorem det_dahlquistTaylor3EJJacobian (lam Δt ε : ℝ) :
    (dahlquistTaylor3EJJacobian lam Δt ε).det =
      -(1 - (lam / ε) * Δt + (lam / ε) ^ 2 * (Δt ^ 2 / 2) -
        (lam / ε) ^ 3 * (Δt ^ 3 / 6)) := by
  rw [Matrix.det_fin_four]
  simp [dahlquistTaylor3EJJacobian]
  ring

/-- Exact determinant of `dahlquistTaylor3RecJacobian lam Δt ε` (equal to `det(𝓕'_EJ)`). -/
theorem det_dahlquistTaylor3RecJacobian (lam Δt ε : ℝ) :
    (dahlquistTaylor3RecJacobian lam Δt ε).det =
      -(1 - (lam / ε) * Δt + (lam / ε) ^ 2 * (Δt ^ 2 / 2) -
        (lam / ε) ^ 3 * (Δt ^ 3 / 6)) := by
  rw [Matrix.det_fin_four]
  simp [dahlquistTaylor3RecJacobian]
  ring

private noncomputable def dahlquistPolyS (Δt ε : ℝ) : ℝ :=
  let μ := Δt / ε
  1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6

private lemma dahlquistPolyS_pos {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε) :
    0 < dahlquistPolyS Δt ε := by
  dsimp only [dahlquistPolyS]; positivity

private noncomputable def dahlquistTaylor3EJCore (Δt ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let μ := Δt / ε
  Matrix.of
    ![![1, -Δt * (1 + μ / 2 + μ ^ 2 / 6), Δt ^ 2 * (1 / 2 + μ / 6), -(Δt ^ 3 / 6)],
      ![-ε⁻¹, -1, -Δt * (μ / 2 + μ ^ 2 / 6), (Δt ^ 2 / 6) * μ],
      ![ε⁻¹ ^ 2, ε⁻¹, -(1 + μ), -(Δt / 6) * μ ^ 2],
      ![-(ε⁻¹ ^ 3), -(ε⁻¹ ^ 2), ε⁻¹ * (1 + μ), -(1 + μ + μ ^ 2 / 2)]]

private noncomputable def dahlquistTaylor3RecCore (Δt ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let μ := Δt / ε
  Matrix.of
    ![![1, -Δt * (1 + μ / 2 + μ ^ 2 / 6), Δt ^ 2 / 2, -(Δt ^ 3 / 6)],
      ![-ε⁻¹, -1, -(Δt / 2) * μ, (Δt ^ 2 / 6) * μ],
      ![ε⁻¹ ^ 2, ε⁻¹, -(1 + μ + μ ^ 3 / 6), -(Δt / 6) * μ ^ 2],
      ![-(ε⁻¹ ^ 3), -(ε⁻¹ ^ 2), -ε⁻¹ * (μ ^ 2 / 2), -(1 + μ + μ ^ 2 / 2)]]

private lemma mul_dahlquistTaylor3EJCore {Δt ε : ℝ} (hε : ε ≠ 0) :
    dahlquistTaylor3EJJacobian (-1) Δt ε * dahlquistTaylor3EJCore Δt ε =
      dahlquistPolyS Δt ε • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [← Matrix.ext_iff, forall_fin4]
  simp only [forall_fin4, Matrix.mul_apply, sum_fin4, dahlquistTaylor3EJJacobian,
    dahlquistTaylor3EJCore, dahlquistPolyS, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_zero,
    Fin.val_succ, smul_eq_mul]
  norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    field_simp [hε] <;> ring

private lemma mul_dahlquistTaylor3RecCore {Δt ε : ℝ} (hε : ε ≠ 0) :
    dahlquistTaylor3RecJacobian (-1) Δt ε * dahlquistTaylor3RecCore Δt ε =
      dahlquistPolyS Δt ε • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [← Matrix.ext_iff, forall_fin4]
  simp only [forall_fin4, Matrix.mul_apply, sum_fin4, dahlquistTaylor3RecJacobian,
    dahlquistTaylor3RecCore, dahlquistPolyS, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_zero,
    Fin.val_succ, smul_eq_mul]
  norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    field_simp [hε] <;> ring

private lemma inv_dahlquistTaylor3EJJacobian {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε) :
    (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹ =
      (dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3EJCore Δt ε := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, mul_dahlquistTaylor3EJCore hε.ne', smul_smul,
    inv_mul_cancel₀ (dahlquistPolyS_pos hΔt hε).ne', one_smul]

private lemma inv_dahlquistTaylor3RecJacobian {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε) :
    (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹ =
      (dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3RecCore Δt ε := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, mul_dahlquistTaylor3RecCore hε.ne', smul_smul,
    inv_mul_cancel₀ (dahlquistPolyS_pos hΔt hε).ne', one_smul]

private lemma abs_entry_le_maxColL1Norm (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    |A i j| ≤ Matrix.maxColL1Norm A := by
  calc |A i j| = ‖A i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑ r : Fin 4, ‖A r j‖ :=
        Finset.single_le_sum (f := fun r : Fin 4 ↦ ‖A r j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    _ = Matrix.colL1Norm A j := (Matrix.colL1Norm_def A j).symm
    _ ≤ Matrix.maxColL1Norm A := Matrix.colL1Norm_le_maxColL1Norm A j

private lemma maxColL1Norm_fin4_le_of_entry_le {A : Matrix (Fin 4) (Fin 4) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j : Fin 4, |A i j| ≤ B) :
    Matrix.maxColL1Norm A ≤ 4 * B := by
  refine (Matrix.maxColL1Norm_le_iff A).mpr ⟨by positivity, fun j ↦ ?_⟩
  rw [Matrix.colL1Norm_def, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs]
  linarith [hA 0 j, hA 1 j, hA 2 j, hA 3 j]

private noncomputable def dahlquistInvEntryBound (Δt : ℝ) : ℝ :=
  1 + Δt + Δt ^ 2 + Δt ^ 3 + 3 / Δt + 2 / Δt ^ 2 + 6 / Δt ^ 3

private lemma inv_mul_abs_le_of_le_mul {S x c B : ℝ} (hS : 0 < S) (hx : |x| ≤ S * c)
    (hc : c ≤ B) : |S⁻¹ * x| ≤ B := by
  rw [abs_mul, abs_inv, abs_of_pos hS, inv_mul_le_iff₀ hS]
  exact hx.trans (mul_le_mul_of_nonneg_left hc hS.le)

private lemma abs_dahlquistEJInv_entry_le {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε) (i j : Fin 4) :
    |((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3EJCore Δt ε) i j| ≤
      dahlquistInvEntryBound Δt := by
  set μ := Δt / ε with hμ_def
  set S := dahlquistPolyS Δt ε
  have hμ_pos : 0 < μ := div_pos hΔt hε
  have hμ3 : 0 ≤ μ ^ 3 := pow_nonneg hμ_pos.le 3
  have hS_pos : 0 < S := dahlquistPolyS_pos hΔt hε
  have hS_eq : S = 1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 := rfl
  have hinv_ε : ε⁻¹ = μ / Δt := by rw [hμ_def]; field_simp [hε.ne', hΔt.ne']
  have hpos : 0 < Δt ^ 2 ∧ 0 < Δt ^ 3 ∧ 0 < 3 / Δt ∧ 0 < 2 / Δt ^ 2 ∧ 0 < 6 / Δt ^ 3 :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hdiv1 : μ / Δt ≤ S * (3 / Δt) := by
    rw [div_le_iff₀ hΔt, show S * (3 / Δt) * Δt = 3 * S by field_simp [hΔt.ne']]
    nlinarith [sq_nonneg μ]
  have hdiv2 : μ ^ 2 / Δt ^ 2 ≤ S * (2 / Δt ^ 2) := by
    rw [div_le_iff₀ (pow_pos hΔt 2), show S * (2 / Δt ^ 2) * Δt ^ 2 = 2 * S by field_simp [hΔt.ne']]
    nlinarith
  have hdiv3 : μ ^ 3 / Δt ^ 3 ≤ S * (6 / Δt ^ 3) := by
    rw [div_le_iff₀ (pow_pos hΔt 3), show S * (6 / Δt ^ 3) * Δt ^ 3 = 6 * S by field_simp [hΔt.ne']]
    nlinarith [sq_nonneg μ]
  have hdiv12 : μ / Δt * (1 + μ) ≤ S * (3 / Δt) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΔt,
      show S * (3 / Δt) * Δt = 3 * S by field_simp [hΔt.ne']]
    nlinarith
  revert i j
  rw [forall_fin4]
  simp only [forall_fin4, Matrix.smul_apply, dahlquistTaylor3EJCore, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_eq_mul, ← hμ_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 1)
      (by rw [abs_one]; nlinarith [sq_nonneg μ]) (by dsimp [dahlquistInvEntryBound]; linarith)
  · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt) ?_
      (by dsimp [dahlquistInvEntryBound]; linarith)
    rw [abs_mul, abs_neg, abs_of_pos hΔt, abs_of_pos (by positivity : 0 < 1 + μ / 2 + μ ^ 2 / 6),
      mul_comm S Δt]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hΔt.le
  · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt ^ 2) ?_
      (by dsimp [dahlquistInvEntryBound]; linarith)
    rw [abs_mul, abs_pow, abs_of_pos hΔt, abs_of_pos (by positivity : 0 < 1 / 2 + μ / 6),
      mul_comm S (Δt ^ 2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg μ]) (sq_nonneg Δt)
  · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt ^ 3) ?_
      (by dsimp [dahlquistInvEntryBound]; linarith)
    rw [abs_neg, abs_div, abs_pow, abs_of_pos hΔt, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith [sq_nonneg μ, pow_pos hΔt 3]
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 3 / Δt)
      (by rw [hinv_ε, abs_neg, abs_of_pos (div_pos hμ_pos hΔt)]; exact hdiv1)
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 1)
      (by rw [abs_neg, abs_one]; nlinarith [sq_nonneg μ])
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt) ?_
      (by dsimp [dahlquistInvEntryBound]; linarith)
    rw [abs_mul, abs_neg, abs_of_pos hΔt, abs_of_pos (by positivity : 0 < μ / 2 + μ ^ 2 / 6),
      mul_comm S Δt]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg μ]) hΔt.le
  · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt ^ 2) ?_
      (by dsimp [dahlquistInvEntryBound]; linarith)
    rw [abs_mul, abs_div, abs_pow, abs_of_pos hΔt, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos hμ_pos, mul_comm S (Δt ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show μ / 6 ≤ S by nlinarith [sq_nonneg μ]) (sq_nonneg Δt)]
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 2 / Δt ^ 2)
      (by rw [hinv_ε, div_pow, abs_of_pos (div_pos (pow_pos hμ_pos 2) (pow_pos hΔt 2))]
          exact hdiv2)
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 3 / Δt)
      (by rw [hinv_ε, abs_of_pos (div_pos hμ_pos hΔt)]; exact hdiv1)
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 1)
      (by rw [abs_neg, abs_of_pos (by positivity : 0 < 1 + μ)]; nlinarith [sq_nonneg μ])
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt) ?_
      (by dsimp [dahlquistInvEntryBound]; linarith)
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hΔt, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_pow, abs_of_pos hμ_pos, mul_comm S Δt]
    nlinarith [mul_le_mul_of_nonneg_left (show μ ^ 2 / 6 ≤ S by nlinarith) hΔt.le]
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 6 / Δt ^ 3)
      (by rw [hinv_ε, div_pow, abs_neg, abs_of_pos (div_pos (pow_pos hμ_pos 3) (pow_pos hΔt 3))]
          exact hdiv3)
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 2 / Δt ^ 2)
      (by rw [hinv_ε, div_pow, abs_neg, abs_of_pos (div_pos (pow_pos hμ_pos 2) (pow_pos hΔt 2))]
          exact hdiv2)
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 3 / Δt)
      (by rw [hinv_ε, abs_of_pos (mul_pos (div_pos hμ_pos hΔt) (by positivity))]; exact hdiv12)
      (by dsimp [dahlquistInvEntryBound]; linarith)
  · exact inv_mul_abs_le_of_le_mul hS_pos (c := 1)
      (by rw [abs_neg, abs_of_pos (by positivity : 0 < 1 + μ + μ ^ 2 / 2)]; nlinarith)
      (by dsimp [dahlquistInvEntryBound]; linarith)

private lemma maxColL1Norm_inv_dahlquistEJ_bounds {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε)
    (hε_le : ε ≤ Δt) :
    1 / (3 * Δt ^ 3) ≤ Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹ ∧
      Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹ ≤
        4 * dahlquistInvEntryBound Δt := by
  rw [inv_dahlquistTaylor3EJJacobian hΔt hε]
  set μ := Δt / ε with hμ_def
  set S := dahlquistPolyS Δt ε
  have hμ1 : 1 ≤ μ := (one_le_div hε).mpr hε_le
  have hS_pos : 0 < S := dahlquistPolyS_pos hΔt hε
  have hB_nn : 0 ≤ dahlquistInvEntryBound Δt := by dsimp [dahlquistInvEntryBound]; positivity
  refine ⟨le_trans ?_ (abs_entry_le_maxColL1Norm _ (Fin.succ (Fin.succ (Fin.succ 0))) 0),
    maxColL1Norm_fin4_le_of_entry_le hB_nn (abs_dahlquistEJInv_entry_le hΔt hε)⟩
  simp only [Matrix.smul_apply, dahlquistTaylor3EJCore, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_pow, abs_of_pos hS_pos,
    abs_of_pos hε]
  have hS_le : S ≤ 3 * μ ^ 3 := by
    have hS_eq : S = 1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 := rfl
    nlinarith [show μ ≤ μ ^ 3 by nlinarith, show μ ^ 2 ≤ μ ^ 3 by nlinarith]
  have hrew : S⁻¹ * ε⁻¹ ^ 3 = μ ^ 3 / (S * Δt ^ 3) := by
    rw [hμ_def]; field_simp [hS_pos.ne', hε.ne', hΔt.ne']
  rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hΔt 3]

private lemma maxColL1Norm_inv_dahlquistRec_bounds {Δt ε : ℝ} (hΔt : 0 < Δt) (hε : 0 < ε)
    (hε_le : ε ≤ Δt) :
    1 / (3 * Δt ^ 3) ≤ Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹ ∧
      Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹ ≤
        4 * dahlquistInvEntryBound Δt := by
  rw [inv_dahlquistTaylor3RecJacobian hΔt hε]
  set μ := Δt / ε with hμ_def
  set S := dahlquistPolyS Δt ε
  have hμ_pos : 0 < μ := div_pos hΔt hε
  have hμ3 : 0 ≤ μ ^ 3 := pow_nonneg hμ_pos.le 3
  have hS_pos : 0 < S := dahlquistPolyS_pos hΔt hε
  have hS_eq : S = 1 + μ + μ ^ 2 / 2 + μ ^ 3 / 6 := rfl
  have hB_nn : 0 ≤ dahlquistInvEntryBound Δt := by dsimp [dahlquistInvEntryBound]; positivity
  refine ⟨le_trans ?_ (abs_entry_le_maxColL1Norm _ (Fin.succ (Fin.succ (Fin.succ 0))) 0),
    maxColL1Norm_fin4_le_of_entry_le hB_nn fun i j ↦ ?_⟩
  · have hsame : ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3RecCore Δt ε)
        (Fin.succ (Fin.succ (Fin.succ 0))) 0 =
        ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3EJCore Δt ε)
          (Fin.succ (Fin.succ (Fin.succ 0))) 0 := rfl
    rw [hsame]
    have hμ1 : 1 ≤ μ := (one_le_div hε).mpr hε_le
    simp only [Matrix.smul_apply, dahlquistTaylor3EJCore, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_pow,
      abs_of_pos (dahlquistPolyS_pos hΔt hε), abs_of_pos hε]
    have hS_le : S ≤ 3 * μ ^ 3 := by
      nlinarith [show μ ≤ μ ^ 3 by nlinarith, show μ ^ 2 ≤ μ ^ 3 by nlinarith]
    have hrew : (dahlquistPolyS Δt ε)⁻¹ * ε⁻¹ ^ 3 = μ ^ 3 / (S * Δt ^ 3) := by
      change S⁻¹ * ε⁻¹ ^ 3 = μ ^ 3 / (S * Δt ^ 3)
      rw [hμ_def]; field_simp [hS_pos.ne', hε.ne', hΔt.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hΔt 3]
  · revert j
    rw [forall_fin4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3RecCore Δt ε) i 0 =
          ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3EJCore Δt ε) i 0 := by
        revert i; rw [forall_fin4]
        simp [dahlquistTaylor3RecCore, dahlquistTaylor3EJCore]
      rw [hc]; exact abs_dahlquistEJInv_entry_le hΔt hε i 0
    · have hc : ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3RecCore Δt ε) i (Fin.succ 0) =
          ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3EJCore Δt ε) i (Fin.succ 0) := by
        revert i; rw [forall_fin4]
        simp [dahlquistTaylor3RecCore, dahlquistTaylor3EJCore]
      rw [hc]; exact abs_dahlquistEJInv_entry_le hΔt hε i (Fin.succ 0)
    · have hinv_ε : ε⁻¹ = μ / Δt := by rw [hμ_def]; field_simp [hε.ne', hΔt.ne']
      have hpos : 0 < Δt ^ 2 ∧ 0 < Δt ^ 3 ∧ 0 < 3 / Δt ∧ 0 < 2 / Δt ^ 2 ∧ 0 < 6 / Δt ^ 3 :=
        ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
      revert i
      rw [forall_fin4]
      simp only [Matrix.smul_apply, dahlquistTaylor3RecCore, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_succ, smul_eq_mul, ← hμ_def]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact inv_mul_abs_le_of_le_mul hS_pos (c := Δt ^ 2)
          (by rw [abs_of_pos (div_pos (pow_pos hΔt 2) two_pos)]
              nlinarith [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ S by
                nlinarith [sq_nonneg μ]) (sq_nonneg Δt)])
          (by dsimp [dahlquistInvEntryBound]; linarith)
      · refine inv_mul_abs_le_of_le_mul hS_pos (c := Δt) ?_
          (by dsimp [dahlquistInvEntryBound]; linarith)
        rw [abs_mul, abs_neg, abs_div, abs_of_pos hΔt, abs_of_pos two_pos, abs_of_pos hμ_pos,
          mul_comm S Δt]
        nlinarith [mul_le_mul_of_nonneg_left (show μ / 2 ≤ S by nlinarith [sq_nonneg μ]) hΔt.le]
      · exact inv_mul_abs_le_of_le_mul hS_pos (c := 1)
          (by rw [abs_neg, abs_of_pos (by positivity : 0 < 1 + μ + μ ^ 3 / 6)]
              nlinarith [sq_nonneg μ])
          (by dsimp [dahlquistInvEntryBound]; linarith)
      · refine inv_mul_abs_le_of_le_mul hS_pos (c := 3 / Δt) ?_
          (by dsimp [dahlquistInvEntryBound]; linarith)
        rw [hinv_ε, abs_mul, abs_neg, abs_of_pos (div_pos hμ_pos hΔt),
          abs_of_pos (div_pos (pow_pos hμ_pos 2) two_pos),
          show μ / Δt * (μ ^ 2 / 2) = (μ ^ 3 / 2) / Δt by ring, div_le_iff₀ hΔt,
          show S * (3 / Δt) * Δt = 3 * S by field_simp [hΔt.ne']]
        nlinarith [sq_nonneg μ]
    · have hc : ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3RecCore Δt ε)
          i (Fin.succ (Fin.succ (Fin.succ 0))) =
          ((dahlquistPolyS Δt ε)⁻¹ • dahlquistTaylor3EJCore Δt ε)
            i (Fin.succ (Fin.succ (Fin.succ 0))) := by
        revert i; rw [forall_fin4]
        simp [dahlquistTaylor3RecCore, dahlquistTaylor3EJCore]
      rw [hc]; exact abs_dahlquistEJInv_entry_le hΔt hε i (Fin.succ (Fin.succ (Fin.succ 0)))

/-- Analytical `Θ(ε⁻¹)` conditioning of EJ-DerSol (and A-DerSol) on Taylor-3 Dahlquist: for any
fixed step `Δt > 0` and dissipative rate `λ = -1`, `cond₁(𝓕'_EJ) = Θ(ε⁻¹)` as `ε → 0⁺`. -/
theorem l1CondNumber_dahlquistTaylor3EJJacobian_isTheta {Δt : ℝ} (hΔt : 0 < Δt) :
    (fun ε : ℝ ↦ (dahlquistTaylor3EJJacobian (-1) Δt ε).l1CondNumber) =Θ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε⁻¹ := by
  let K : ℝ := 1 + Δt + Δt ^ 2 + Δt ^ 3
  let C_hi : ℝ := (4 * K) * (4 * dahlquistInvEntryBound Δt)
  let C_lo : ℝ := 1 / (3 * Δt ^ 3)
  have hδ : 0 < min 1 Δt := lt_min zero_lt_one hΔt
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ε ≤ Δt := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact ⟨hε.1, hε.2.le.trans (min_le_left _ _), hε.2.le.trans (min_le_right _ _)⟩
  refine ⟨IsBigO.of_bound C_hi ?_, IsBigO.of_bound C_lo⁻¹ ?_⟩
  · filter_upwards [hev] with ε ⟨hε, hε1, hεΔt⟩
    have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hJ_le : Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε) ≤ (4 * K) * ε⁻¹ := by
      rw [mul_assoc]
      refine maxColL1Norm_fin4_le_of_entry_le (by dsimp [K]; positivity) ?_
      rw [forall_fin4]
      simp only [forall_fin4, dahlquistTaylor3EJJacobian, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_succ, neg_div, one_div, abs_neg, abs_one, abs_zero, abs_inv, abs_div,
        abs_pow, abs_of_pos hε, abs_of_pos hΔt, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        { dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3] }
    have hinv_bd := (maxColL1Norm_inv_dahlquistEJ_bounds hΔt hε hεΔt).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Matrix.l1CondNumber_nonneg _),
      abs_of_pos (inv_pos.mpr hε), Matrix.l1CondNumber_def]
    calc Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε) *
          Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹
        ≤ ((4 * K) * ε⁻¹) * (4 * dahlquistInvEntryBound Δt) :=
          mul_le_mul hJ_le hinv_bd (Matrix.maxColL1Norm_nonneg _) (by dsimp [K]; positivity)
      _ = C_hi * ε⁻¹ := by dsimp [C_hi]; ring
  · filter_upwards [hev] with ε ⟨hε, _, hεΔt⟩
    have hJ_ge : ε⁻¹ ≤ Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε) := by
      refine le_trans ?_ (abs_entry_le_maxColL1Norm _ (Fin.succ 0) 0)
      simp [dahlquistTaylor3EJJacobian, neg_div, one_div, abs_of_pos hε]
    have hinv_ge := (maxColL1Norm_inv_dahlquistEJ_bounds hΔt hε hεΔt).1
    have hClo_pos : 0 < C_lo := by dsimp [C_lo]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε),
      abs_of_nonneg (Matrix.l1CondNumber_nonneg _), Matrix.l1CondNumber_def]
    have hprod : C_lo * ε⁻¹ ≤
        Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε) *
          Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹ := by
      calc C_lo * ε⁻¹ = ε⁻¹ * C_lo := mul_comm _ _
        _ ≤ Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε) *
              Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹ :=
            mul_le_mul hJ_ge hinv_ge hClo_pos.le (Matrix.maxColL1Norm_nonneg _)
    calc ε⁻¹ = C_lo⁻¹ * (C_lo * ε⁻¹) := by field_simp [hClo_pos.ne']
      _ ≤ C_lo⁻¹ * (Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε) *
            Matrix.maxColL1Norm (dahlquistTaylor3EJJacobian (-1) Δt ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hClo_pos.le)

/-- Analytical `Θ(ε⁻²)` conditioning of rec-DerSol on Taylor-3 Dahlquist (`r = 3`,
`O(ε^{-r+1}) = Θ(ε⁻²)`): for any fixed `Δt > 0`, `cond₁(𝓕'_rec) = Θ(ε⁻²)` as `ε → 0⁺`. -/
theorem l1CondNumber_dahlquistTaylor3RecJacobian_isTheta {Δt : ℝ} (hΔt : 0 < Δt) :
    (fun ε : ℝ ↦ (dahlquistTaylor3RecJacobian (-1) Δt ε).l1CondNumber) =Θ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε⁻¹ ^ 2 := by
  let K : ℝ := 1 + Δt + Δt ^ 2 + Δt ^ 3
  let C_hi : ℝ := (4 * K) * (4 * dahlquistInvEntryBound Δt)
  let C_lo : ℝ := 1 / (3 * Δt ^ 3)
  have hδ : 0 < min 1 Δt := lt_min zero_lt_one hΔt
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ ε ≤ Δt := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact ⟨hε.1, hε.2.le.trans (min_le_left _ _), hε.2.le.trans (min_le_right _ _)⟩
  refine ⟨IsBigO.of_bound C_hi ?_, IsBigO.of_bound C_lo⁻¹ ?_⟩
  · filter_upwards [hev] with ε ⟨hε, hε1, hεΔt⟩
    have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hinv_sq : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
    have h1_sq : 1 ≤ ε⁻¹ ^ 2 := hinv1.trans hinv_sq
    have hK_ge : ∀ {x : ℝ}, x ≤ K → x ≤ K * ε⁻¹ ^ 2 := fun {x} hx ↦
      hx.trans (le_mul_of_one_le_right (by dsimp [K]; positivity) h1_sq)
    have hJ_le : Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε) ≤
        (4 * K) * ε⁻¹ ^ 2 := by
      rw [mul_assoc]
      refine maxColL1Norm_fin4_le_of_entry_le (by dsimp [K]; positivity) ?_
      rw [forall_fin4]
      simp only [forall_fin4, dahlquistTaylor3RecJacobian, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_succ, neg_div, one_div, neg_sq, abs_neg, abs_one, abs_zero, abs_inv,
        abs_div, abs_pow, abs_of_pos hε, abs_of_pos hΔt, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      refine ⟨⟨hK_ge ?_, hK_ge ?_, hK_ge ?_, hK_ge ?_⟩,
        ⟨?_, hK_ge ?_, hK_ge ?_, hK_ge ?_⟩,
        ⟨hK_ge ?_, ?_, hK_ge ?_, hK_ge ?_⟩,
        ⟨hK_ge ?_, ?_, hK_ge ?_, hK_ge ?_⟩⟩
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3, inv_pos.mpr hε]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3, inv_pos.mpr hε]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3, sq_nonneg ε⁻¹]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
      · dsimp [K]; nlinarith [pow_pos hΔt 2, pow_pos hΔt 3]
    have hinv_bd := (maxColL1Norm_inv_dahlquistRec_bounds hΔt hε hεΔt).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Matrix.l1CondNumber_nonneg _),
      abs_pow, abs_of_pos (inv_pos.mpr hε), Matrix.l1CondNumber_def]
    calc Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε) *
          Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹
        ≤ ((4 * K) * ε⁻¹ ^ 2) * (4 * dahlquistInvEntryBound Δt) :=
          mul_le_mul hJ_le hinv_bd (Matrix.maxColL1Norm_nonneg _) (by dsimp [K]; positivity)
      _ = C_hi * ε⁻¹ ^ 2 := by dsimp [C_hi]; ring
  · filter_upwards [hev] with ε ⟨hε, _, hεΔt⟩
    have hJ_ge : ε⁻¹ ^ 2 ≤ Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε) := by
      refine le_trans ?_ (abs_entry_le_maxColL1Norm _ (Fin.succ (Fin.succ (Fin.succ 0)))
        (Fin.succ 0))
      simp [dahlquistTaylor3RecJacobian, neg_div, one_div]
    have hinv_ge := (maxColL1Norm_inv_dahlquistRec_bounds hΔt hε hεΔt).1
    have hClo_pos : 0 < C_lo := by dsimp [C_lo]; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hε),
      abs_of_nonneg (Matrix.l1CondNumber_nonneg _), Matrix.l1CondNumber_def]
    have hprod : C_lo * ε⁻¹ ^ 2 ≤
        Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε) *
          Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹ := by
      calc C_lo * ε⁻¹ ^ 2 = ε⁻¹ ^ 2 * C_lo := mul_comm _ _
        _ ≤ Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε) *
              Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹ :=
            mul_le_mul hJ_ge hinv_ge hClo_pos.le (Matrix.maxColL1Norm_nonneg _)
    calc ε⁻¹ ^ 2 = C_lo⁻¹ * (C_lo * ε⁻¹ ^ 2) := by field_simp [hClo_pos.ne']
      _ ≤ C_lo⁻¹ * (Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε) *
            Matrix.maxColL1Norm (dahlquistTaylor3RecJacobian (-1) Δt ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hClo_pos.le)

/-- Strict conditioning separation: for `Δt > 0`, `cond₁(𝓕'_rec)` fails to be `O(ε⁻¹)` as
`ε → 0⁺`. -/
theorem not_l1CondNumber_dahlquistTaylor3RecJacobian_isBigO_inv {Δt : ℝ} (hΔt : 0 < Δt) :
    ¬ ((fun ε : ℝ ↦ (dahlquistTaylor3RecJacobian (-1) Δt ε).l1CondNumber) =O[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε⁻¹) := by
  intro hO
  have hsq : (fun ε : ℝ ↦ ε⁻¹ ^ 2) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε⁻¹ :=
    (l1CondNumber_dahlquistTaylor3RecJacobian_isTheta hΔt).2.trans hO
  obtain ⟨C, hC⟩ := isBigO_iff.mp hsq
  obtain ⟨δ, hδ_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hC
  let M : ℝ := max C 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let ε₀ : ℝ := min (δ / 2) M⁻¹
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ_pos) (inv_pos.mpr hM_pos)
  have hmem : ε₀ ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) := by
    refine ⟨?_, hε₀_pos⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hbd : ‖ε₀⁻¹ ^ 2‖ ≤ C * ‖ε₀⁻¹‖ := hsub hmem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hε₀_pos)] at hbd
  have hge : M ≤ ε₀⁻¹ := (le_inv_comm₀ hM_pos hε₀_pos).mpr (min_le_right _ _)
  have hMC : C < M := by dsimp [M]; linarith [le_max_left C 1]
  nlinarith [inv_pos.mpr hε₀_pos]

end DahlquistConditioning

end Papers.arxiv_2302_02882
