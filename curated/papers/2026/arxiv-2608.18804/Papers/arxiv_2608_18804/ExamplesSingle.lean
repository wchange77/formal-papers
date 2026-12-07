module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Haotian, Xinquan Shao, Liu Shuai,
   "Simple Verification and Implementation of Observer Error Dynamics Linearization: A Pascal's
   Triangle--Hessian Matrix Criterion", arXiv:2608.18804 (v1), https://arxiv.org/abs/2608.18804.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18804.LieBracketEquiv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 5.1 Single-Output Computational Example

Formalizes Section 5.1 of `arXiv:2608.18804v1`, plus a compiling counterexample
for the printed Frobenius vector fields `τ₃, τ₄` at `FMCF_arXiv.tex:798--800`:

- Fourth-order single-output nonlinear system (`exampleSingleP`, `FMCF_arXiv.tex` `(788)`).
- Recursive Lie-bracket frame `τ₁, ..., τ₄` (`observerTauVec 4 exampleSingleP 0..3`), pairwise
  commutativity (`exampleSingleP_tau_commute`), and pointwise linear independence
  (`exampleSingleP_tau_linearIndependent`), plus `erratum_exampleSingleTau_counterexample`.
- Exact entries of the `4 × 4` Hessian matrix `ℋ(p)` (`(811)`--`(829)`).
- Verification of `SatisfiesPascalHessian 4 exampleSingleP Set.univ` (`(831)`).
- Explicit integral generators `B₀(x₁) = x₁³`, `B₁(x₁) = 0`, `B₂(x₁) = B₃(x₁) = x₁² / 2`
  (`(834)`), high-order fully measured representation (`IsFullyMeasuredSingleOutput`), and
  FMS decomposition `p(x) = ∑_{r=0}^3 D^r B_r(x₁)`.
- Explicit FMS-to-OCF coordinate transformation `(837)`--`(840)`, global pushforward of
  `observerVectorField 4 exampleSingleP` into Observer Canonical Form `(842)`--`(846)`,
  `IsTransformableToOCF`, and observer error dynamics (`exampleSingle_observer_error_dynamics`).

## Source correspondence

- `FMCF_arXiv.tex` §5.1 (`eq:ex-ss1`--`eq:ex-ss2`, `eq:ex-PDE`, `eq:ex-H`, `eq:ex-OCF`,
  `eq:ex-observer`).
-/

public section

namespace Papers.arxiv_2608_18804

open scoped Matrix

/-! ### Coordinate Derivative Helper -/

private lemma partialCoord_eq_of_hasDerivAt {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hdiff : DifferentiableAt ℝ g x) (i : Fin n) {c : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ g (x + t • (Pi.single i 1 : Fin n → ℝ))) c 0) :
    partialCoord i g x = c := by
  rw [partialCoord_def]
  let ei : Fin n → ℝ := Pi.single i 1
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • ei) ei 0 := by
    simpa [ei] using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
  have h0 : HasFDerivAt g (fderiv ℝ g (x + (0 : ℝ) • ei)) (x + (0 : ℝ) • ei) := by
    rw [zero_smul, add_zero]
    exact hdiff.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ ↦ g (x + t • ei)) (fderiv ℝ g x ei) 0 := by
    have hcomp := h0.comp_hasDerivAt 0 hl
    rw [zero_smul, add_zero] at hcomp
    exact hcomp
  exact hc.unique hd

private lemma contDiff_coord_fin {n : ℕ} (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ x i) :=
  contDiff_pi.mp contDiff_id i

/-! ### Section 5.1: Fourth-Order Single-Output Numerical System -/

/-- Nonlinear function `p(x) = x₁ x₃ + x₁ x₄ + x₂² + 3 x₂ x₃ + x₁³` in observer coordinates
`(x₀, x₁, x₂, x₃) = (x₁, x₂, x₃, x₄)` (`FMCF_arXiv.tex` `(788)`). -/
def exampleSingleP (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 2 + x 0 * x 3 + x 1 ^ 2 + 3 * x 1 * x 2 + x 0 ^ 3

@[simp]
theorem exampleSingleP_apply (x : Fin 4 → ℝ) :
    exampleSingleP x = x 0 * x 2 + x 0 * x 3 + x 1 ^ 2 + 3 * x 1 * x 2 + x 0 ^ 3 := by
  unfold exampleSingleP
  rfl

/-- `exampleSingleP` is globally `C^∞` on `ℝ⁴`. -/
theorem exampleSingleP_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) exampleSingleP := by
  have h0 := contDiff_coord_fin (0 : Fin 4)
  have h1 := contDiff_coord_fin (1 : Fin 4)
  have h2 := contDiff_coord_fin (2 : Fin 4)
  have h3 := contDiff_coord_fin (3 : Fin 4)
  have hfn : exampleSingleP = fun x : Fin 4 → ℝ ↦
      x 0 * x 2 + x 0 * x 3 + x 1 ^ 2 + 3 * x 1 * x 2 + x 0 ^ 3 := by
    ext x
    exact exampleSingleP_apply x
  rw [hfn]
  exact ((((h0.mul h2).add (h0.mul h3)).add (h1.pow 2)).add
    ((contDiff_const.mul h1).mul h2)).add (h0.pow 3)

private lemma exampleSingleP_differentiableAt (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ exampleSingleP x :=
  (exampleSingleP_contDiff.contDiffAt (x := x)).differentiableAt (by simp)

private lemma partialCoord_exampleSingleP_zero (x : Fin 4 → ℝ) :
    partialCoord 0 exampleSingleP x = x 2 + x 3 + 3 * x 0 ^ 2 := by
  refine partialCoord_eq_of_hasDerivAt (exampleSingleP_differentiableAt x) 0 ?_
  have hfun : (fun t : ℝ ↦ exampleSingleP (x + t • (Pi.single 0 1 : Fin 4 → ℝ))) =
      fun t : ℝ ↦ (x 0 + t) * x 2 + (x 0 + t) * x 3 + x 1 ^ 2 +
        3 * x 1 * x 2 + (x 0 + t) ^ 3 := by
    ext t
    simp [exampleSingleP_apply]
  rw [hfun]
  have hd0 : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
  have hd : HasDerivAt
      (fun t : ℝ ↦ (x 0 + t) * x 2 + (x 0 + t) * x 3 + x 1 ^ 2 +
        3 * x 1 * x 2 + (x 0 + t) ^ 3)
      (1 * x 2 + 1 * x 3 + 0 + 0 + (3 : ℕ) * (x 0 + 0) ^ 2 * 1) 0 :=
    ((((hd0.mul_const (x 2)).add (hd0.mul_const (x 3))).add
      (hasDerivAt_const 0 (x 1 ^ 2))).add
      (hasDerivAt_const 0 (3 * x 1 * x 2))).add (hd0.pow 3)
  convert hd using 1
  norm_num

private lemma partialCoord_exampleSingleP_one (x : Fin 4 → ℝ) :
    partialCoord 1 exampleSingleP x = 2 * x 1 + 3 * x 2 := by
  refine partialCoord_eq_of_hasDerivAt (exampleSingleP_differentiableAt x) 1 ?_
  have hfun : (fun t : ℝ ↦ exampleSingleP (x + t • (Pi.single 1 1 : Fin 4 → ℝ))) =
      fun t : ℝ ↦ x 0 * x 2 + x 0 * x 3 + (x 1 + t) ^ 2 +
        3 * (x 1 + t) * x 2 + x 0 ^ 3 := by
    ext t
    simp [exampleSingleP_apply]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hd : HasDerivAt
      (fun t : ℝ ↦ x 0 * x 2 + x 0 * x 3 + (x 1 + t) ^ 2 +
        3 * (x 1 + t) * x 2 + x 0 ^ 3)
      (0 + 0 + (2 : ℕ) * (x 1 + 0) ^ 1 * 1 + (3 * 1) * x 2 + 0) 0 :=
    ((((hasDerivAt_const 0 (x 0 * x 2)).add (hasDerivAt_const 0 (x 0 * x 3))).add
      (hd1.pow 2)).add ((hd1.const_mul 3).mul_const (x 2))).add
      (hasDerivAt_const 0 (x 0 ^ 3))
  convert hd using 1
  norm_num

private lemma partialCoord_exampleSingleP_two (x : Fin 4 → ℝ) :
    partialCoord 2 exampleSingleP x = x 0 + 3 * x 1 := by
  refine partialCoord_eq_of_hasDerivAt (exampleSingleP_differentiableAt x) 2 ?_
  have hfun : (fun t : ℝ ↦ exampleSingleP (x + t • (Pi.single 2 1 : Fin 4 → ℝ))) =
      fun t : ℝ ↦ x 0 * (x 2 + t) + x 0 * x 3 + x 1 ^ 2 +
        3 * x 1 * (x 2 + t) + x 0 ^ 3 := by
    ext t
    simp [exampleSingleP_apply]
  rw [hfun]
  have hd2 : HasDerivAt (fun t : ℝ ↦ x 2 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
  have hd : HasDerivAt
      (fun t : ℝ ↦ x 0 * (x 2 + t) + x 0 * x 3 + x 1 ^ 2 +
        3 * x 1 * (x 2 + t) + x 0 ^ 3)
      (x 0 * 1 + 0 + 0 + 3 * x 1 * 1 + 0) 0 :=
    ((((hd2.const_mul (x 0)).add (hasDerivAt_const 0 (x 0 * x 3))).add
      (hasDerivAt_const 0 (x 1 ^ 2))).add (hd2.const_mul (3 * x 1))).add
      (hasDerivAt_const 0 (x 0 ^ 3))
  convert hd using 1
  ring

private lemma partialCoord_exampleSingleP_three (x : Fin 4 → ℝ) :
    partialCoord 3 exampleSingleP x = x 0 := by
  refine partialCoord_eq_of_hasDerivAt (exampleSingleP_differentiableAt x) 3 ?_
  have hfun : (fun t : ℝ ↦ exampleSingleP (x + t • (Pi.single 3 1 : Fin 4 → ℝ))) =
      fun t : ℝ ↦ x 0 * x 2 + x 0 * (x 3 + t) + x 1 ^ 2 +
        3 * x 1 * x 2 + x 0 ^ 3 := by
    ext t
    simp [exampleSingleP_apply]
  rw [hfun]
  have hd3 : HasDerivAt (fun t : ℝ ↦ x 3 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 3)
  have hd : HasDerivAt
      (fun t : ℝ ↦ x 0 * x 2 + x 0 * (x 3 + t) + x 1 ^ 2 +
        3 * x 1 * x 2 + x 0 ^ 3)
      (0 + x 0 * 1 + 0 + 0 + 0) 0 :=
    ((((hasDerivAt_const 0 (x 0 * x 2)).add (hd3.const_mul (x 0))).add
      (hasDerivAt_const 0 (x 1 ^ 2))).add (hasDerivAt_const 0 (3 * x 1 * x 2))).add
      (hasDerivAt_const 0 (x 0 ^ 3))
  convert hd using 1
  ring

private lemma partialCoord_linear4 {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialCoord i (fun y : Fin n → ℝ ↦ ∑ k : Fin n, c k * y k) x = c i := by
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin n → ℝ ↦ ∑ k : Fin n, c k * y k) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_coord_fin k)
  refine partialCoord_eq_of_hasDerivAt
    ((hsmooth.contDiffAt (x := x)).differentiableAt (by simp)) i ?_
  have hfun : (fun t : ℝ ↦ ∑ k : Fin n, c k * (x + t • (Pi.single i 1 : Fin n → ℝ)) k) =
      fun t : ℝ ↦ (∑ k : Fin n, c k * x k) + c i * t := by
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ (∑ k : Fin n, c k * x k) + c i * t) (c i * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (c i)).const_add _
  simpa using hd

/-- Exact entries of the `4 × 4` Hessian matrix `ℋ(p)` (`FMCF_arXiv.tex` `(811)`--`(829)`). -/
theorem exampleSingleP_secondPartialCoord (i j : Fin 4) (x : Fin 4 → ℝ) :
    secondPartialCoord i j exampleSingleP x =
      match i.val, j.val with
      | 0, 0 => 6 * x 0
      | 0, 2 => 1
      | 0, 3 => 1
      | 1, 1 => 2
      | 1, 2 => 3
      | 2, 0 => 1
      | 2, 1 => 3
      | 3, 0 => 1
      | _, _ => 0 := by
  rw [secondPartialCoord_def]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : partialCoord 0 exampleSingleP = fun y : Fin 4 → ℝ ↦
        (∑ k : Fin 4, ![0, 0, 1, 1] k * y k) + 3 * y 0 ^ 2 := by
      ext y
      rw [partialCoord_exampleSingleP_zero, Fin.sum_univ_four]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfn]
    have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin 4 → ℝ ↦ (∑ k : Fin 4, ![0, 0, 1, 1] k * y k) + 3 * y 0 ^ 2) :=
      (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_coord_fin k)).add
        (contDiff_const.mul ((contDiff_coord_fin 0).pow 2))
    have hdiff := (hsmooth.contDiffAt (x := x)).differentiableAt (by simp)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · refine partialCoord_eq_of_hasDerivAt hdiff 0 ?_
      have hline : (fun t : ℝ ↦
          (∑ k : Fin 4, ![0, 0, 1, 1] k * (x + t • (Pi.single 0 1 : Fin 4 → ℝ)) k) +
          3 * (x + t • (Pi.single 0 1 : Fin 4 → ℝ)) 0 ^ 2) =
          fun t : ℝ ↦ (x 2 + x 3) + 3 * (x 0 + t) ^ 2 := by
        ext t
        rw [Fin.sum_univ_four]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hline]
      have hd0 : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have hd := ((hd0.pow 2).const_mul 3).const_add (x 2 + x 3)
      convert hd using 1
      norm_num
      ring
    · refine partialCoord_eq_of_hasDerivAt hdiff 1 ?_
      have hline : (fun t : ℝ ↦
          (∑ k : Fin 4, ![0, 0, 1, 1] k * (x + t • (Pi.single 1 1 : Fin 4 → ℝ)) k) +
          3 * (x + t • (Pi.single 1 1 : Fin 4 → ℝ)) 0 ^ 2) =
          fun _ : ℝ ↦ (x 2 + x 3) + 3 * x 0 ^ 2 := by
        ext t
        rw [Fin.sum_univ_four]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hline]
      exact hasDerivAt_const 0 _
    · refine partialCoord_eq_of_hasDerivAt hdiff 2 ?_
      have hline : (fun t : ℝ ↦
          (∑ k : Fin 4, ![0, 0, 1, 1] k * (x + t • (Pi.single 2 1 : Fin 4 → ℝ)) k) +
          3 * (x + t • (Pi.single 2 1 : Fin 4 → ℝ)) 0 ^ 2) =
          fun t : ℝ ↦ ((x 2 + t) + x 3) + 3 * x 0 ^ 2 := by
        ext t
        rw [Fin.sum_univ_four]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hline]
      have hd2 : HasDerivAt (fun t : ℝ ↦ x 2 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
      have hd := (hd2.add_const (x 3)).add_const (3 * x 0 ^ 2)
      convert hd using 1
    · refine partialCoord_eq_of_hasDerivAt hdiff 3 ?_
      have hline : (fun t : ℝ ↦
          (∑ k : Fin 4, ![0, 0, 1, 1] k * (x + t • (Pi.single 3 1 : Fin 4 → ℝ)) k) +
          3 * (x + t • (Pi.single 3 1 : Fin 4 → ℝ)) 0 ^ 2) =
          fun t : ℝ ↦ (x 2 + (x 3 + t)) + 3 * x 0 ^ 2 := by
        ext t
        rw [Fin.sum_univ_four]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hline]
      have hd3 : HasDerivAt (fun t : ℝ ↦ x 3 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 3)
      have hd := (hd3.const_add (x 2)).add_const (3 * x 0 ^ 2)
      convert hd using 1
  · have hfn : partialCoord 1 exampleSingleP =
        fun y : Fin 4 → ℝ ↦ ∑ k : Fin 4, ![0, 2, 3, 0] k * y k := by
      ext y
      rw [partialCoord_exampleSingleP_one, Fin.sum_univ_four]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfn, partialCoord_linear4]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hfn : partialCoord 2 exampleSingleP =
        fun y : Fin 4 → ℝ ↦ ∑ k : Fin 4, ![1, 3, 0, 0] k * y k := by
      ext y
      rw [partialCoord_exampleSingleP_two, Fin.sum_univ_four]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfn, partialCoord_linear4]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hfn : partialCoord 3 exampleSingleP =
        fun y : Fin 4 → ℝ ↦ ∑ k : Fin 4, ![1, 0, 0, 0] k * y k := by
      ext y
      rw [partialCoord_exampleSingleP_three, Fin.sum_univ_four]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfn, partialCoord_linear4]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- `exampleSingleP` satisfies the single-output Pascal--Hessian condition on `ℝ⁴`
(`FMCF_arXiv.tex` `(831)`). -/
theorem exampleSingleP_satisfiesPascalHessian :
    SatisfiesPascalHessian 4 exampleSingleP Set.univ := by
  rw [satisfiesPascalHessian_def]
  intro x _ i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleSingleP_secondPartialCoord]

/-- Explicit integral generator `B₀(x₁) = x₁³` (`FMCF_arXiv.tex` `(834)`). -/
theorem pascalHessianB_exampleSingleP_zero (x₁ : ℝ) :
    pascalHessianB 4 exampleSingleP ⟨0, by decide⟩ x₁ = x₁ ^ 3 := by
  rw [pascalHessianB_zero (by decide)]
  simp [exampleSingleP_apply]

/-- Explicit integral generator `B₁(x₁) = 0` (`FMCF_arXiv.tex` `(834)`). -/
theorem pascalHessianB_exampleSingleP_one (x₁ : ℝ) :
    pascalHessianB 4 exampleSingleP ⟨1, by decide⟩ x₁ = 0 := by
  rw [pascalHessianB_pos exampleSingleP ⟨1, by decide⟩ (by decide)]
  have hfn : (fun s : ℝ ↦ partialCoord ⟨1, by decide⟩ exampleSingleP
      (Pi.single ⟨0, by decide⟩ s)) = fun _ ↦ (0 : ℝ) := by
    ext s
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    rw [h1, h0, partialCoord_exampleSingleP_one]
    simp
  rw [hfn, intervalIntegral.integral_zero]

/-- Explicit integral generator `B₂(x₁) = x₁² / 2` (`FMCF_arXiv.tex` `(834)`). -/
theorem pascalHessianB_exampleSingleP_two (x₁ : ℝ) :
    pascalHessianB 4 exampleSingleP ⟨2, by decide⟩ x₁ = x₁ ^ 2 / 2 := by
  rw [pascalHessianB_pos exampleSingleP ⟨2, by decide⟩ (by decide)]
  have hfn : (fun s : ℝ ↦ partialCoord ⟨2, by decide⟩ exampleSingleP
      (Pi.single ⟨0, by decide⟩ s)) = fun s ↦ s := by
    ext s
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    rw [h2, h0, partialCoord_exampleSingleP_two]
    simp
  rw [hfn, integral_id]
  ring

/-- Explicit integral generator `B₃(x₁) = x₁² / 2` (`FMCF_arXiv.tex` `(834)`). -/
theorem pascalHessianB_exampleSingleP_three (x₁ : ℝ) :
    pascalHessianB 4 exampleSingleP ⟨3, by decide⟩ x₁ = x₁ ^ 2 / 2 := by
  rw [pascalHessianB_pos exampleSingleP ⟨3, by decide⟩ (by decide)]
  have hfn : (fun s : ℝ ↦ partialCoord ⟨3, by decide⟩ exampleSingleP
      (Pi.single ⟨0, by decide⟩ s)) = fun s ↦ s := by
    ext s
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    rw [h3, h0, partialCoord_exampleSingleP_three]
    simp
  rw [hfn, integral_id]
  ring

/-- By Theorem 1 (`thm_pascalHessian_iff_fullyMeasured`), `exampleSingleP` admits the high-order
fully measured representation on `ℝ⁴`. -/
theorem exampleSingleP_isFullyMeasured :
    IsFullyMeasuredSingleOutput 4 exampleSingleP Set.univ :=
  (thm_pascalHessian_iff_fullyMeasured (by decide) isOpen_univ
    (fun _ _ _ _ ↦ Set.mem_univ _) exampleSingleP_contDiff.contDiffOn).mpr
    exampleSingleP_satisfiesPascalHessian

/-- Explicit FMS decomposition `p(x) = ∑_{r=0}^3 D^r B_r(x₁)` for `exampleSingleP`. -/
theorem exampleSingleP_decomposition (x : Fin 4 → ℝ) :
    exampleSingleP x = ∑ r : Fin 4,
      iterTotalDeriv 4 r.val (fun y ↦ pascalHessianB 4 exampleSingleP r (y ⟨0, r.pos⟩)) x :=
  (pascalHessian_decomposition_eq (by decide) isOpen_univ
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)
    exampleSingleP_contDiff.contDiffOn exampleSingleP_satisfiesPascalHessian).2
    x (Set.mem_univ x)

private lemma iterTotalDeriv4_half_sq_one (x : Fin 4 → ℝ) :
    iterTotalDeriv 4 1 (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) x = x 0 * x 1 := by
  rw [iterTotalDeriv_succ, iterTotalDeriv_zero, totalDerivOp_def, Fin.sum_univ_three]
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) :=
    ((contDiff_coord_fin 0).pow 2).div_const 2
  have hdiff := (hsmooth.contDiffAt (x := x)).differentiableAt (by simp)
  have h0 : partialCoord 0 (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) x = x 0 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 0 ?_
    have hline : (fun t : ℝ ↦ (x + t • (Pi.single 0 1 : Fin 4 → ℝ)) 0 ^ 2 / 2) =
        fun t : ℝ ↦ (x 0 + t) ^ 2 / 2 := by
      ext t
      simp
    rw [hline]
    have hd0 : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hd := (hd0.pow 2).div_const 2
    convert hd using 1
    norm_num
  have h1 : partialCoord 1 (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) x = 0 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 1 ?_
    have hline : (fun t : ℝ ↦ (x + t • (Pi.single 1 1 : Fin 4 → ℝ)) 0 ^ 2 / 2) =
        fun _ : ℝ ↦ x 0 ^ 2 / 2 := by
      ext t
      simp
    rw [hline]
    exact hasDerivAt_const 0 _
  have h2 : partialCoord 2 (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) x = 0 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 2 ?_
    have hline : (fun t : ℝ ↦ (x + t • (Pi.single 2 1 : Fin 4 → ℝ)) 0 ^ 2 / 2) =
        fun _ : ℝ ↦ x 0 ^ 2 / 2 := by
      ext t
      simp
    rw [hline]
    exact hasDerivAt_const 0 _
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hidx0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have hidx1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have hidx2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have hidx3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  simp only [hidx0, hidx1, hidx2, hidx3, h0, h1, h2]
  ring

private lemma iterTotalDeriv4_half_sq_two (x : Fin 4 → ℝ) :
    iterTotalDeriv 4 2 (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) x = x 1 ^ 2 + x 0 * x 2 := by
  have hstep : iterTotalDeriv 4 1 (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 / 2) =
      fun y : Fin 4 → ℝ ↦ y 0 * y 1 :=
    funext iterTotalDeriv4_half_sq_one
  rw [show (2 : ℕ) = 1 + 1 from rfl, iterTotalDeriv_succ, hstep, totalDerivOp_def,
    Fin.sum_univ_three]
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin 4 → ℝ ↦ y 0 * y 1) :=
    (contDiff_coord_fin 0).mul (contDiff_coord_fin 1)
  have hdiff := (hsmooth.contDiffAt (x := x)).differentiableAt (by simp)
  have h0 : partialCoord 0 (fun y : Fin 4 → ℝ ↦ y 0 * y 1) x = x 1 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 0 ?_
    have hline : (fun t : ℝ ↦
        (x + t • (Pi.single 0 1 : Fin 4 → ℝ)) 0 *
          (x + t • (Pi.single 0 1 : Fin 4 → ℝ)) 1) =
        fun t : ℝ ↦ (x 0 + t) * x 1 := by
      ext t
      simp
    rw [hline]
    have hd0 : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    simpa using hd0.mul_const (x 1)
  have h1 : partialCoord 1 (fun y : Fin 4 → ℝ ↦ y 0 * y 1) x = x 0 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 1 ?_
    have hline : (fun t : ℝ ↦
        (x + t • (Pi.single 1 1 : Fin 4 → ℝ)) 0 *
          (x + t • (Pi.single 1 1 : Fin 4 → ℝ)) 1) =
        fun t : ℝ ↦ x 0 * (x 1 + t) := by
      ext t
      simp
    rw [hline]
    have hd1 : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    simpa using hd1.const_mul (x 0)
  have h2 : partialCoord 2 (fun y : Fin 4 → ℝ ↦ y 0 * y 1) x = 0 := by
    refine partialCoord_eq_of_hasDerivAt hdiff 2 ?_
    have hline : (fun t : ℝ ↦
        (x + t • (Pi.single 2 1 : Fin 4 → ℝ)) 0 *
          (x + t • (Pi.single 2 1 : Fin 4 → ℝ)) 1) =
        fun _ : ℝ ↦ x 0 * x 1 := by
      ext t
      simp
    rw [hline]
    exact hasDerivAt_const 0 _
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hidx0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have hidx1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have hidx2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have hidx3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  simp only [hidx0, hidx1, hidx2, hidx3, h0, h1, h2]
  ring

/-- Explicit OCF coordinate `z₄ = x₁` (`FMCF_arXiv.tex` `(837)`). -/
theorem fmsToOcfCoord_exampleSingleP_three (x : Fin 4 → ℝ) :
    fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) x ⟨3, by decide⟩ = x 0 :=
  fmsToOcfCoord_last (by decide) (pascalHessianB 4 exampleSingleP) x

/-- Explicit OCF coordinate `z₃ = x₂ - x₁² / 2` (`FMCF_arXiv.tex` `(838)`). -/
theorem fmsToOcfCoord_exampleSingleP_two (x : Fin 4 → ℝ) :
    fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) x ⟨2, by decide⟩ = x 1 - x 0 ^ 2 / 2 := by
  rw [fmsToOcfCoord_lt (pascalHessianB 4 exampleSingleP) x ⟨2, by decide⟩ (by decide)]
  dsimp only
  rw [Finset.sum_eq_single ⟨3, Finset.mem_Ico.mpr ⟨by decide, by decide⟩⟩]
  · simp only [Nat.sub_self, iterTotalDeriv_zero]
    rw [pascalHessianB_exampleSingleP_three]
    have hidx1 : (⟨4 - 1 - 2, by omega⟩ : Fin 4) = 1 := rfl
    have hidx0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    rw [hidx1, hidx0]
  · intro r _ hne
    exfalso
    apply hne
    ext
    have hr := Finset.mem_Ico.mp r.property
    dsimp only
    omega
  · intro hmem
    exact False.elim (hmem (Finset.mem_attach _ _))

/-- Explicit OCF coordinate `z₂ = x₃ - x₁² / 2 - x₁ x₂` (`FMCF_arXiv.tex` `(839)`). -/
theorem fmsToOcfCoord_exampleSingleP_one (x : Fin 4 → ℝ) :
    fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) x ⟨1, by decide⟩ =
      x 2 - x 0 ^ 2 / 2 - x 0 * x 1 := by
  rw [fmsToOcfCoord_lt (pascalHessianB 4 exampleSingleP) x ⟨1, by decide⟩ (by decide)]
  dsimp only
  have hsum :
      (∑ r ∈ (Finset.Ico (1 + 1) 4).attach,
        iterTotalDeriv 4 (r.val - (1 + 1))
          (fun y ↦ pascalHessianB 4 exampleSingleP ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
            (y ⟨0, by decide⟩)) x) =
      iterTotalDeriv 4 0 (fun y ↦ pascalHessianB 4 exampleSingleP ⟨2, by decide⟩ (y 0)) x +
      iterTotalDeriv 4 1 (fun y ↦ pascalHessianB 4 exampleSingleP ⟨3, by decide⟩ (y 0)) x := by
    let r2 : Finset.Ico (1 + 1) 4 := ⟨2, by decide⟩
    let r3 : Finset.Ico (1 + 1) 4 := ⟨3, by decide⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ r2)]
    congr 1
    rw [Finset.sum_eq_single r3]
    · rfl
    · intro r hr hne
      exfalso
      have hr2 : r ≠ r2 := (Finset.mem_erase.mp hr).1
      have hmem := Finset.mem_Ico.mp r.property
      have hcases : r.val = 2 ∨ r.val = 3 := by omega
      rcases hcases with h | h
      · exact hr2 (Subtype.ext h)
      · exact hne (Subtype.ext h)
    · intro hmem
      exact False.elim (hmem (Finset.mem_erase.mpr ⟨by decide, Finset.mem_attach _ _⟩))
  have hB2 : (fun y : Fin 4 → ℝ ↦ pascalHessianB 4 exampleSingleP ⟨2, by decide⟩ (y 0)) =
      fun y ↦ y 0 ^ 2 / 2 :=
    funext fun y ↦ pascalHessianB_exampleSingleP_two (y 0)
  have hB3 : (fun y : Fin 4 → ℝ ↦ pascalHessianB 4 exampleSingleP ⟨3, by decide⟩ (y 0)) =
      fun y ↦ y 0 ^ 2 / 2 :=
    funext fun y ↦ pascalHessianB_exampleSingleP_three (y 0)
  rw [hsum, hB2, hB3, iterTotalDeriv_zero, iterTotalDeriv4_half_sq_one]
  have hidx2 : (⟨4 - 1 - 1, by omega⟩ : Fin 4) = 2 := rfl
  rw [hidx2]
  ring

/-- Explicit OCF coordinate `z₁ = x₄ - x₁ x₂ - x₂² - x₁ x₃` (`FMCF_arXiv.tex` `(840)`). -/
theorem fmsToOcfCoord_exampleSingleP_zero (x : Fin 4 → ℝ) :
    fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) x ⟨0, by decide⟩ =
      x 3 - x 0 * x 1 - x 1 ^ 2 - x 0 * x 2 := by
  rw [fmsToOcfCoord_lt (pascalHessianB 4 exampleSingleP) x ⟨0, by decide⟩ (by decide)]
  dsimp only
  have hsum :
      (∑ r ∈ (Finset.Ico (0 + 1) 4).attach,
        iterTotalDeriv 4 (r.val - (0 + 1))
          (fun y ↦ pascalHessianB 4 exampleSingleP ⟨r.val, (Finset.mem_Ico.mp r.property).2⟩
            (y ⟨0, by decide⟩)) x) =
      iterTotalDeriv 4 0 (fun y ↦ pascalHessianB 4 exampleSingleP ⟨1, by decide⟩ (y 0)) x +
      (iterTotalDeriv 4 1 (fun y ↦ pascalHessianB 4 exampleSingleP ⟨2, by decide⟩ (y 0)) x +
       iterTotalDeriv 4 2 (fun y ↦ pascalHessianB 4 exampleSingleP ⟨3, by decide⟩ (y 0)) x) := by
    let r1 : Finset.Ico (0 + 1) 4 := ⟨1, by decide⟩
    let r2 : Finset.Ico (0 + 1) 4 := ⟨2, by decide⟩
    let r3 : Finset.Ico (0 + 1) 4 := ⟨3, by decide⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ r1)]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_attach _ r2⟩)]
    congr 1
    rw [Finset.sum_eq_single r3]
    · rfl
    · intro r hr hne
      exfalso
      have hr2 : r ≠ r2 := (Finset.mem_erase.mp hr).1
      have hr1 : r ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hmem := Finset.mem_Ico.mp r.property
      have hcases : r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by omega
      rcases hcases with h | h | h
      · exact hr1 (Subtype.ext h)
      · exact hr2 (Subtype.ext h)
      · exact hne (Subtype.ext h)
    · intro hmem
      exact False.elim (hmem (Finset.mem_erase.mpr
        ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_attach _ _⟩⟩))
  rw [hsum, iterTotalDeriv_zero, pascalHessianB_exampleSingleP_one]
  have hB2 : (fun y : Fin 4 → ℝ ↦ pascalHessianB 4 exampleSingleP ⟨2, by decide⟩ (y 0)) =
      fun y ↦ y 0 ^ 2 / 2 :=
    funext fun y ↦ pascalHessianB_exampleSingleP_two (y 0)
  have hB3 : (fun y : Fin 4 → ℝ ↦ pascalHessianB 4 exampleSingleP ⟨3, by decide⟩ (y 0)) =
      fun y ↦ y 0 ^ 2 / 2 :=
    funext fun y ↦ pascalHessianB_exampleSingleP_three (y 0)
  rw [hB2, hB3, iterTotalDeriv4_half_sq_one, iterTotalDeriv4_half_sq_two]
  have hidx3 : (⟨4 - 1 - 0, by omega⟩ : Fin 4) = 3 := rfl
  rw [hidx3]
  ring

/-- Global pushforward of `observerVectorField 4 exampleSingleP` into Observer Canonical Form
(`FMCF_arXiv.tex` `(842)`--`(846)`). -/
theorem exampleSingleP_fmsToOcf_pushforward (x : Fin 4 → ℝ) :
    fderiv ℝ (fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP)) x
        (observerVectorField 4 exampleSingleP x) =
      ocfVectorField 4 (fun y r ↦ pascalHessianB 4 exampleSingleP r y)
        (fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) x) ∧
    x ⟨0, by decide⟩ =
      ocfRowC 4 ⬝ᵥ fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) x := by
  have himg : ((fun y : Fin 4 → ℝ ↦ y ⟨0, by decide⟩) '' Set.univ) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ⟨fun _ ↦ y, Set.mem_univ _, rfl⟩
  have hB : ∀ r : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pascalHessianB 4 exampleSingleP r) :=
    fun r ↦ contDiffOn_univ.mp (himg ▸ (pascalHessian_decomposition_eq (by decide) isOpen_univ
      (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)
      exampleSingleP_contDiff.contDiffOn exampleSingleP_satisfiesPascalHessian).1 r)
  exact fmsToOcf_pushforward_eq (by decide) hB exampleSingleP_decomposition x

/-- Global transformability of the Section 5.1 observer system into Observer Canonical Form
(`IsTransformableToOCF`) via the FMS-to-OCF diffeomorphism `fmsToOcfHomeomorph`. -/
theorem exampleSingleP_isTransformableToOCF :
    IsTransformableToOCF 4 (observerVectorField 4 exampleSingleP)
      (fun x ↦ x ⟨0, by decide⟩) Set.univ := by
  rw [isTransformableToOCF_def]
  have himg : ((fun y : Fin 4 → ℝ ↦ y ⟨0, by decide⟩) '' Set.univ) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ⟨fun _ ↦ y, Set.mem_univ _, rfl⟩
  have hB : ∀ r : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pascalHessianB 4 exampleSingleP r) :=
    fun r ↦ contDiffOn_univ.mp (himg ▸ (pascalHessian_decomposition_eq (by decide) isOpen_univ
      (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)
      exampleSingleP_contDiff.contDiffOn exampleSingleP_satisfiesPascalHessian).1 r)
  have hcongr : (fmsToOcfHomeomorph 4 (pascalHessianB 4 exampleSingleP) hB :
      (Fin 4 → ℝ) → (Fin 4 → ℝ)) =
      fmsToOcfCoord 4 (pascalHessianB 4 exampleSingleP) :=
    funext (fmsToOcfHomeomorph_apply 4 (pascalHessianB 4 exampleSingleP) hB)
  intro χ₀ _
  refine ⟨fmsToOcfHomeomorph 4 (pascalHessianB 4 exampleSingleP) hB,
    fun y r ↦ pascalHessianB 4 exampleSingleP r y,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact contDiffOn_fmsToOcfHomeomorph 4 (pascalHessianB 4 exampleSingleP) hB
  · exact contDiffOn_fmsToOcfHomeomorph_symm 4 (pascalHessianB 4 exampleSingleP) hB
  · exact (contDiff_pi' fun r ↦ hB r).contDiffOn
  · intro χ _
    rw [hcongr]
    exact (exampleSingleP_fmsToOcf_pushforward χ).1
  · intro χ _
    rw [hcongr]
    exact (exampleSingleP_fmsToOcf_pushforward χ).2

/-! ### §5.1 Recursive Lie-Bracket Frame, Erratum Counterexample, and Observer Error Dynamics -/

private lemma fderiv_pi_eval {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hg : DifferentiableAt ℝ g x) (i : Fin n) (u : Fin n → ℝ) :
    (fderiv ℝ g x u) i = fderiv ℝ (fun y ↦ g y i) x u := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  exact (DFunLike.congr_fun (proj.hasFDerivAt.comp x hg.hasFDerivAt).fderiv u).symm

private lemma fderiv_observerVectorField_exampleSingleP (x u : Fin 4 → ℝ) :
    fderiv ℝ (observerVectorField 4 exampleSingleP) x u =
      ![u 1, u 2, u 3,
        u 0 * (x 2 + x 3 + 3 * x 0 ^ 2) + u 1 * (2 * x 1 + 3 * x 2) +
          u 2 * (x 0 + 3 * x 1) + u 3 * x 0] := by
  have hY_diff : DifferentiableAt ℝ (observerVectorField 4 exampleSingleP) x :=
    (contDiff_observerVectorField exampleSingleP_contDiff).contDiffAt.differentiableAt (by simp)
  ext i
  rw [fderiv_pi_eval hY_diff i u]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun y : Fin 4 → ℝ ↦ observerVectorField 4 exampleSingleP y 0) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 := by
      ext y
      exact observerVectorField_apply_lt exampleSingleP y 0 (by decide)
    rw [hfn, ContinuousLinearMap.fderiv]
    simp
  · have hfn : (fun y : Fin 4 → ℝ ↦ observerVectorField 4 exampleSingleP y 1) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 := by
      ext y
      exact observerVectorField_apply_lt exampleSingleP y 1 (by decide)
    rw [hfn, ContinuousLinearMap.fderiv]
    simp
  · have hfn : (fun y : Fin 4 → ℝ ↦ observerVectorField 4 exampleSingleP y 2) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3 := by
      ext y
      exact observerVectorField_apply_lt exampleSingleP y 2 (by decide)
    rw [hfn, ContinuousLinearMap.fderiv]
    simp
  · have hfn : (fun y : Fin 4 → ℝ ↦ observerVectorField 4 exampleSingleP y 3) =
        exampleSingleP := by
      ext y
      exact observerVectorField_apply_last (by decide) exampleSingleP y
    have hu : u = ∑ j : Fin 4, u j • (Pi.single j 1 : Fin 4 → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hfn]
    conv_lhs => rw [hu]
    rw [map_sum, Fin.sum_univ_four]
    simp only [map_smul, smul_eq_mul, ← partialCoord_def,
      partialCoord_exampleSingleP_zero, partialCoord_exampleSingleP_one,
      partialCoord_exampleSingleP_two, partialCoord_exampleSingleP_three,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

/-- First Lie-bracket frame field `τ₁(x) = [0, 0, 0, 1]ᵀ` (`FMCF_arXiv.tex:796`). -/
theorem observerTauVec_exampleSingleP_zero (x : Fin 4 → ℝ) :
    observerTauVec 4 exampleSingleP 0 x = ![0, 0, 0, 1] := by
  rw [observerTauVec_zero, dite_eq_left (by decide)]
  ext i
  fin_cases i <;> simp

/-- Second Lie-bracket frame field `τ₂(x) = [0, 0, 1, x₁]ᵀ` (`FMCF_arXiv.tex:797`). -/
theorem observerTauVec_exampleSingleP_one (x : Fin 4 → ℝ) :
    observerTauVec 4 exampleSingleP 1 x = ![0, 0, 1, x 0] := by
  rw [observerTauVec_succ, VectorField.lieBracket_eq]
  dsimp only
  have h0 : observerTauVec 4 exampleSingleP 0 = fun _ ↦ ![0, 0, 0, 1] :=
    funext observerTauVec_exampleSingleP_zero
  have hfd0 : fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (![0, 0, 0, 1] : Fin 4 → ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  rw [h0, hfd0, zero_apply, sub_zero, fderiv_observerVectorField_exampleSingleP]
  ext i
  fin_cases i <;> simp

/-- Exact third Lie-bracket frame field `τ₃(x) = [0, 1, x₁, x₁ + 2 x₂ + x₁²]ᵀ`
(correcting the omitted `1` and shifted indices at `FMCF_arXiv.tex:798`). -/
theorem observerTauVec_exampleSingleP_two (x : Fin 4 → ℝ) :
    observerTauVec 4 exampleSingleP 2 x = ![0, 1, x 0, x 0 + 2 * x 1 + x 0 ^ 2] := by
  rw [observerTauVec_succ, VectorField.lieBracket_eq]
  dsimp only
  have h1 : observerTauVec 4 exampleSingleP 1 = fun y : Fin 4 → ℝ ↦ ![0, 0, 1, y 0] :=
    funext observerTauVec_exampleSingleP_one
  have h1_diff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (![0, 0, 1, y 0] : Fin 4 → ℝ)) x := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  rw [h1, fderiv_observerVectorField_exampleSingleP]
  ext i
  rw [Pi.sub_apply, fderiv_pi_eval h1_diff i (observerVectorField 4 exampleSingleP x)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change (0 : ℝ) - fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) x _ = 0
    simp
  · change (1 : ℝ) - fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) x _ = 1
    simp
  · change (x 0 : ℝ) - fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (1 : ℝ)) x _ = x 0
    simp
  · have hfn : (fun y : Fin 4 → ℝ ↦ (![0, 0, 1, y 0] : Fin 4 → ℝ) 3) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 := rfl
    rw [hfn, ContinuousLinearMap.fderiv]
    simp [observerVectorField_apply_lt exampleSingleP x 0 (by decide)]
    ring

/-- Exact fourth Lie-bracket frame field
`τ₄(x) = [1, x₁, x₁ + x₂ + x₁², 2 x₁² + 3 x₁ x₂ + x₁³ + x₂ + x₃]ᵀ`
(correcting `FMCF_arXiv.tex:799--800`). -/
theorem observerTauVec_exampleSingleP_three (x : Fin 4 → ℝ) :
    observerTauVec 4 exampleSingleP 3 x =
      ![1, x 0, x 0 + x 1 + x 0 ^ 2,
        2 * x 0 ^ 2 + 3 * x 0 * x 1 + x 0 ^ 3 + x 1 + x 2] := by
  rw [observerTauVec_succ, VectorField.lieBracket_eq]
  dsimp only
  have h2 : observerTauVec 4 exampleSingleP 2 =
      fun y : Fin 4 → ℝ ↦ ![0, 1, y 0, y 0 + 2 * y 1 + y 0 ^ 2] :=
    funext observerTauVec_exampleSingleP_two
  have hp0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt
  have h2_diff : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ (![0, 1, y 0, y 0 + 2 * y 1 + y 0 ^ 2] : Fin 4 → ℝ)) x := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact hp0
    · exact (hp0.add (hp1.const_mul 2)).add (hp0.pow 2)
  rw [h2, fderiv_observerVectorField_exampleSingleP]
  ext i
  rw [Pi.sub_apply, fderiv_pi_eval h2_diff i (observerVectorField 4 exampleSingleP x)]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change (1 : ℝ) - fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)) x _ = 1
    simp
  · change x 0 - fderiv ℝ (fun _ : Fin 4 → ℝ ↦ (1 : ℝ)) x _ = x 0
    simp
  · have hfn : (fun y : Fin 4 → ℝ ↦ (![0, 1, y 0, y 0 + 2 * y 1 + y 0 ^ 2] : Fin 4 → ℝ) 2) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 := rfl
    rw [hfn, ContinuousLinearMap.fderiv]
    simp [observerVectorField_apply_lt exampleSingleP x 0 (by decide)]
    ring
  · have hd0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt (x := x)
    have hd1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt (x := x)
    let L0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    let L1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
    have hfd3 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 0 + 2 * y 1 + y 0 ^ 2) x =
        L0 + (2 : ℝ) • L1 + (2 • x 0 ^ (2 - 1)) • L0 :=
      ((hd0.add (hd1.const_mul 2)).add (hd0.pow 2)).fderiv
    change _ - fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 0 + 2 * y 1 + y 0 ^ 2) x
        (observerVectorField 4 exampleSingleP x) = _
    rw [hfd3]
    simp [L0, L1, observerVectorField_apply_lt exampleSingleP x 0 (by decide),
      observerVectorField_apply_lt exampleSingleP x 1 (by decide)]
    ring

/-- The true recursive Lie-bracket fields `τ₁, ..., τ₄` of `exampleSingleP` commute pairwise on
`ℝ⁴` (`FMCF_arXiv.tex:802`). -/
theorem exampleSingleP_tau_commute (i j : Fin 4) (x : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ (observerTauVec 4 exampleSingleP i.val)
      (observerTauVec 4 exampleSingleP j.val) x = 0 :=
  (thm_lieBracket_commute_iff_pascalHessian (by decide) isOpen_univ
    exampleSingleP_contDiff.contDiffOn).mpr exampleSingleP_satisfiesPascalHessian
    i j x (Set.mem_univ x)

/-- The true recursive Lie-bracket fields `τ₁, ..., τ₄` are pointwise linearly independent
everywhere on `ℝ⁴`. -/
theorem exampleSingleP_tau_linearIndependent (x : Fin 4 → ℝ) :
    LinearIndependent ℝ (fun k : Fin 4 ↦ observerTauVec 4 exampleSingleP k.val x) :=
  linearIndependent_observerTauVec exampleSingleP_contDiff x

/-- Algebraic error-dynamics linearization `(844)`--`(846)` for the Section 5.1 observer
`ẑ' = A ẑ + α(y) + L(y - ẑ₄)`: output-injection cancellation yields `ė = (A - L C) e` for
`e = z - ẑ`. -/
theorem exampleSingle_observer_error_dynamics (L z zHat : Fin 4 → ℝ) :
    let α : ℝ → Fin 4 → ℝ := fun y r ↦ pascalHessianB 4 exampleSingleP r y
    let y : ℝ := ocfRowC 4 ⬝ᵥ z
    let LC : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ L i * ocfRowC 4 j
    ocfVectorField 4 α z -
        (ocfMatrixA 4 *ᵥ zHat + α y + (y - zHat ⟨3, by decide⟩) • L) =
      (ocfMatrixA 4 - LC) *ᵥ (z - zHat) := by
  intro α y LC
  have hyHat : ocfRowC 4 ⬝ᵥ zHat = zHat ⟨3, by decide⟩ := by
    rw [dotProduct, Fin.sum_univ_four]
    simp [ocfRowC_apply]
  have hLC : LC *ᵥ (z - zHat) = (y - zHat ⟨3, by decide⟩) • L := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hyHat]
    dsimp only [y, LC, Matrix.of_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change L i * (ocfRowC 4 ⬝ᵥ (z - zHat)) = (ocfRowC 4 ⬝ᵥ z - ocfRowC 4 ⬝ᵥ zHat) * L i
    rw [dotProduct_sub, mul_comm]
  rw [ocfVectorField_def]
  change ocfMatrixA 4 *ᵥ z + α y - (ocfMatrixA 4 *ᵥ zHat + α y + (y - zHat ⟨3, by decide⟩) • L) =
    (ocfMatrixA 4 - LC) *ᵥ (z - zHat)
  rw [Matrix.sub_mulVec, hLC, Matrix.mulVec_sub]
  abel

/-- Printed formulas for `τ₁, ..., τ₄` in `FMCF_arXiv.tex:796--800`, where `τ₃` omits its second
component `1` and `τ₄` omits its first two components `1, x₁` and reverses signs on `-x₂ - 2 x₃`.
-/
def paperPrintedExampleSingleTau (k : Fin 4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match k.val with
  | 0 => ![0, 0, 0, 1]
  | 1 => ![0, 0, 1, x 0]
  | 2 => ![0, 0, x 0, x 0 + 2 * x 1 + x 0 ^ 2]
  | _ => ![0, 0, x 0 + x 1 + x 0 ^ 2,
    2 * x 0 ^ 2 + 3 * x 0 * x 1 + x 0 ^ 3 - x 1 - 2 * x 2]

@[simp]
theorem paperPrintedExampleSingleTau_apply (k : Fin 4) (x : Fin 4 → ℝ) :
    paperPrintedExampleSingleTau k x =
      match k.val with
      | 0 => ![0, 0, 0, 1]
      | 1 => ![0, 0, 1, x 0]
      | 2 => ![0, 0, x 0, x 0 + 2 * x 1 + x 0 ^ 2]
      | _ => ![0, 0, x 0 + x 1 + x 0 ^ 2,
        2 * x 0 ^ 2 + 3 * x 0 * x 1 + x 0 ^ 3 - x 1 - 2 * x 2] := by
  unfold paperPrintedExampleSingleTau
  rfl

/-- Compiling counterexample for `FMCF_arXiv.tex:798--800`:
1. The printed `τ₃` (`paperPrintedExampleSingleTau 2 x`) differs from `observerTauVec 4 ... 2 x`
   at every `x ∈ ℝ⁴` (its second coordinate is `0 ≠ 1`),
2. The printed `τ₄` (`paperPrintedExampleSingleTau 3 x`) differs from `observerTauVec 4 ... 3 x`
   at every `x ∈ ℝ⁴` (its first coordinate is `0 ≠ 1`),
3. At `x = (0, 1, 0, 0)`, the fourth coordinate also differs (`-1 ≠ 1`),
4. The printed frame `{τ₁, ..., τ₄}` fails linear independence everywhere on `ℝ⁴` (violating
   invertibility of the right-hand side of PDE `(804)`). -/
theorem erratum_exampleSingleTau_counterexample :
    (∀ x : Fin 4 → ℝ, paperPrintedExampleSingleTau 2 x ≠ observerTauVec 4 exampleSingleP 2 x) ∧
    (∀ x : Fin 4 → ℝ, paperPrintedExampleSingleTau 3 x ≠ observerTauVec 4 exampleSingleP 3 x) ∧
    (paperPrintedExampleSingleTau 3 ![0, 1, 0, 0] 3 = -1 ∧
      observerTauVec 4 exampleSingleP 3 ![0, 1, 0, 0] 3 = 1) ∧
    (∀ x : Fin 4 → ℝ,
      ¬ LinearIndependent ℝ (fun k : Fin 4 ↦ paperPrintedExampleSingleTau k x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x h
    have he := congrFun h 1
    rw [paperPrintedExampleSingleTau_apply, observerTauVec_exampleSingleP_two] at he
    simp at he
  · intro x h
    have he := congrFun h 0
    rw [paperPrintedExampleSingleTau_apply, observerTauVec_exampleSingleP_three] at he
    simp at he
  · constructor
    · rw [paperPrintedExampleSingleTau_apply]
      norm_num
    · rw [observerTauVec_exampleSingleP_three]
      norm_num
  · intro x hlin
    let c : Fin 4 → ℝ := ![x 0 + 2 * x 1, x 0, -1, 0]
    have hsum : ∑ k : Fin 4, c k • paperPrintedExampleSingleTau k x = 0 := by
      ext i
      rw [Finset.sum_apply, Fin.sum_univ_four]
      fin_cases i
      · simp [c, paperPrintedExampleSingleTau_apply]
      · simp [c, paperPrintedExampleSingleTau_apply]
      · simp [c, paperPrintedExampleSingleTau_apply, smul_eq_mul]
      · simp [c, paperPrintedExampleSingleTau_apply, smul_eq_mul]
        ring
    have hc := (Fintype.linearIndependent_iff.mp hlin c hsum) 2
    norm_num [c] at hc

end Papers.arxiv_2608_18804
