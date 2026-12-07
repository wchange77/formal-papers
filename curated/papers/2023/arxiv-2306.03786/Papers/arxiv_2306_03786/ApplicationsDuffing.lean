module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuheng Liu, Xiyue Huang, Pavlos
   Protopapas, "Residual-based error bound for physics-informed neural networks",
   arXiv:2306.03786 (v1), https://arxiv.org/abs/2306.03786v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2306_03786.Operators
public import Papers.arxiv_2306_03786.LinearODE
public import Papers.arxiv_2306_03786.NonlinearODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 7.3: Duffing Oscillator Verification

This module formalizes the manufactured-solution Duffing oscillator experiment in Section 7.3
(`section:experiment-duffing`, `eq:duffing`, `ms.tex:629–651`) of Shuheng Liu, Xiyue Huang, and
Pavlos Protopapas, *Residual-Based Error Bound for Physics-Informed Neural Networks*
(`arXiv:2306.03786v1`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03786.duffingOrderZeroSol`,
  `Papers.arxiv_2306_03786.duffingOrderZeroSol_def`,
  `Papers.arxiv_2306_03786.duffingOrderZeroSol_apply`,
  `Papers.arxiv_2306_03786.duffing_orderZero_ode`,
  `Papers.arxiv_2306_03786.duffing_orderZero_physicsResidual`,
  `Papers.arxiv_2306_03786.duffing_perturbation_bound`, and
  `Papers.arxiv_2306_03786.duffing_perturbation_witness`.

## Formalization Notes

None in this module (see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`)
for paper-level errata).
-/

public section

namespace Papers.arxiv_2306_03786

open Polynomial Set
open scoped ContDiff

/-! ### 4. Section 7.3: Duffing Oscillator Verification -/

/-- Exact order-$0$ perturbation mode
$v_0(t) = \frac{1}{10}\cos t + \frac{3}{10}\sin t + \frac{5}{2}e^{-t} - \frac{8}{5}e^{-2t}$
solving $v_0'' + 3v_0' + 2v_0 = \cos t$ with $v_0(0) = v_0'(0) = 1$ (`eq:duffing`,
`ms.tex:632–634`). -/
@[nolint defsWithUnderscore]
noncomputable def duffingOrderZeroSol (t : ℝ) : ℝ :=
  (1 / 10) * Real.cos t + (3 / 10) * Real.sin t +
    (5 / 2) * Real.exp (-t) - (8 / 5) * Real.exp (-2 * t)

/-- Function-level defining formula for `duffingOrderZeroSol`. -/
theorem duffingOrderZeroSol_def :
    duffingOrderZeroSol = fun t : ℝ ↦
      (1 / 10) * Real.cos t + (3 / 10) * Real.sin t +
        (5 / 2) * Real.exp (-t) - (8 / 5) * Real.exp (-2 * t) := by
  rfl

/-- Pointwise evaluation of `duffingOrderZeroSol`. -/
@[simp, grind =]
theorem duffingOrderZeroSol_apply (t : ℝ) :
    duffingOrderZeroSol t =
      (1 / 10) * Real.cos t + (3 / 10) * Real.sin t +
        (5 / 2) * Real.exp (-t) - (8 / 5) * Real.exp (-2 * t) := by
  rfl

private lemma duffingOrderZeroSol_contDiff (m : WithTop ℕ∞) :
    ContDiff ℝ m duffingOrderZeroSol := by
  rw [duffingOrderZeroSol_def]
  have hcos : ContDiff ℝ m Real.cos := Real.contDiff_cos.of_le (by exact_mod_cast le_top)
  have hsin : ContDiff ℝ m Real.sin := Real.contDiff_sin.of_le (by exact_mod_cast le_top)
  have he1 : ContDiff ℝ m (fun t : ℝ ↦ Real.exp (-t)) := Real.contDiff_exp.comp contDiff_neg
  have he2 : ContDiff ℝ m (fun t : ℝ ↦ Real.exp (-2 * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact (((contDiff_const.mul hcos).add (contDiff_const.mul hsin)).add
    (contDiff_const.mul he1)).sub (contDiff_const.mul he2)

private lemma duffingOrderZeroSol_deriv1 (t : ℝ) :
    deriv duffingOrderZeroSol t =
      -(1 / 10) * Real.sin t + (3 / 10) * Real.cos t -
        (5 / 2) * Real.exp (-t) + (16 / 5) * Real.exp (-2 * t) := by
  have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_neg t).exp using 1
    ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2)
    convert hlin.exp using 1
    ring
  have hd : HasDerivAt duffingOrderZeroSol
      ((1 / 10) * (-Real.sin t) + (3 / 10) * Real.cos t +
        (5 / 2) * (-Real.exp (-t)) - (8 / 5) * (-2 * Real.exp (-2 * t))) t :=
    ((((Real.hasDerivAt_cos t).const_mul (1 / 10)).add
      ((Real.hasDerivAt_sin t).const_mul (3 / 10))).add
      (he1.const_mul (5 / 2))).sub (he2.const_mul (8 / 5))
  convert hd.deriv using 1
  ring

private lemma duffingOrderZeroSol_deriv2 (t : ℝ) :
    iteratedDeriv 2 duffingOrderZeroSol t =
      -(1 / 10) * Real.cos t - (3 / 10) * Real.sin t +
        (5 / 2) * Real.exp (-t) - (32 / 5) * Real.exp (-2 * t) := by
  have h1 : deriv duffingOrderZeroSol = fun s : ℝ ↦
      -(1 / 10) * Real.sin s + (3 / 10) * Real.cos s -
        (5 / 2) * Real.exp (-s) + (16 / 5) * Real.exp (-2 * s) :=
    funext duffingOrderZeroSol_deriv1
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_neg t).exp using 1
    ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2)
    convert hlin.exp using 1
    ring
  have hd : HasDerivAt
      (fun s : ℝ ↦ -(1 / 10) * Real.sin s + (3 / 10) * Real.cos s -
        (5 / 2) * Real.exp (-s) + (16 / 5) * Real.exp (-2 * s))
      (-(1 / 10) * Real.cos t + (3 / 10) * (-Real.sin t) -
        (5 / 2) * (-Real.exp (-t)) + (16 / 5) * (-2 * Real.exp (-2 * t))) t :=
    ((((Real.hasDerivAt_sin t).const_mul (-(1 / 10))).add
      ((Real.hasDerivAt_cos t).const_mul (3 / 10))).sub
      (he1.const_mul (5 / 2))).add (he2.const_mul (16 / 5))
  convert hd.deriv using 1
  ring

/-- Order-$0$ Duffing equation verification (`eq:duffing`, `ms.tex:632–634`):
$v_0(0) = 1$, $v_0'(0) = 1$, and $v_0''(t) + 3v_0'(t) + 2v_0(t) = \cos t$. -/
theorem duffing_orderZero_ode :
    duffingOrderZeroSol 0 = 1 ∧
      iteratedDeriv 1 duffingOrderZeroSol 0 = 1 ∧
      ∀ t : ℝ,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) duffingOrderZeroSol t = Real.cos t := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [duffingOrderZeroSol_apply, Real.cos_zero, Real.sin_zero, neg_zero, mul_zero,
      Real.exp_zero]
    norm_num
  · rw [iteratedDeriv_one, duffingOrderZeroSol_deriv1]
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, Real.exp_zero]
    norm_num
  · intro t
    have hP_eq : (X ^ 2 + 3 * X + 2 : ℝ[X]) = X ^ 2 + C 3 * X + C 2 := by
      simp [map_ofNat]
    rw [hP_eq]
    simp only [PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_C_mul, PaperLib.ODE.realPolyDiffOp_X,
      PaperLib.ODE.realPolyDiffOp_C, duffingOrderZeroSol_deriv2, duffingOrderZeroSol_deriv1,
      duffingOrderZeroSol_apply]
    ring

/-- Identification of the order-$0$ Duffing ODE error operator with `NeuralNetwork.physicsResidual`
(`eq:duffing`, `ms.tex:632–634`): for any $C^2$ candidate $u_0$ at $t$,
$(u_0 - v_0)''(t) + 3(u_0 - v_0)'(t) + 2(u_0 - v_0)(t) =
\mathcal{R}_{\mathrm{PINN}}(\mathcal{L}_{\mathrm{Duff}, 0}, \cos)(u_0)(t)$. -/
theorem duffing_orderZero_physicsResidual {u₀ : ℝ → ℝ} {t : ℝ} (hu₀ : ContDiffAt ℝ 2 u₀ t) :
    PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (errFun u₀ duffingOrderZeroSol) t =
      NeuralNetwork.physicsResidual
        (PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2)) Real.cos u₀ t := by
  have hdeg : (X ^ 2 + 3 * X + 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hu₀' : ContDiffAt ℝ (X ^ 2 + 3 * X + 2 : ℝ[X]).natDegree u₀ t := by
    rw [hdeg]; exact hu₀
  have hv₀' : ContDiffAt ℝ (X ^ 2 + 3 * X + 2 : ℝ[X]).natDegree duffingOrderZeroSol t := by
    rw [hdeg]; exact (duffingOrderZeroSol_contDiff 2).contDiffAt
  exact realPolyDiffOp_err_eq_physicsResidual (X ^ 2 + 3 * X + 2) hu₀' hv₀'
    (duffing_orderZero_ode.2.2 t)

/-- Section 7.3 Duffing oscillator perturbation error bound ($k = 3$, $J = 6$, $I = [0, 2]$,
roots $\{-1, -2\}$, `eq:duffing`, `ms.tex:632–638`). -/
theorem duffing_perturbation_bound {u v r : ℕ → ℝ → ℝ}
    (hu_cd : ∀ j ≤ 6, ∀ t ∈ Icc (0 : ℝ) 2, ContDiffAt ℝ 2 (u j) t)
    (hv_cd : ∀ j ≤ 6, ∀ t ∈ Icc (0 : ℝ) 2, ContDiffAt ℝ 2 (v j) t)
    (hic0 : ∀ m < 2, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0)
    (hicu_succ : ∀ j < 6, ∀ m < 2, iteratedDeriv m (u (j + 1)) 0 = 0)
    (hicv_succ : ∀ j < 6, ∀ m < 2, iteratedDeriv m (v (j + 1)) 0 = 0)
    (hr_cont : ∀ j ≤ 6, ContinuousOn (r j) (Icc 0 2))
    (hv0 : ∀ t ∈ Icc (0 : ℝ) 2,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (v 0) t = Real.cos t)
    (hu0 : ∀ t ∈ Icc (0 : ℝ) 2,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (u 0) t = Real.cos t + r 0 t)
    (hv_succ : ∀ j < 6, ∀ t ∈ Icc (0 : ℝ) 2,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (v (j + 1)) t +
        nlCoeff 3 j (fun m ↦ v m t) = 0)
    (hu_succ : ∀ j < 6, ∀ t ∈ Icc (0 : ℝ) 2,
      PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (u (j + 1)) t + nlCoeff 3 j (fun m ↦ u m t) =
        r (j + 1) t)
    {t eps : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (hv_sum : Summable (fun j ↦ eps ^ j * v j t)) :
    let roots : Fin 2 → ℂ := ![(-1 : ℂ), (-2 : ℂ)]
    |pertApprox u 6 t eps - ∑' j, eps ^ j * v j t| ≤
      (∑ j ∈ Finset.range 7, nonlinearCompBound roots r u 3 j t * |eps| ^ j) +
        |∑' m, eps ^ (7 + m) * v (7 + m) t| := by
  intro roots
  let P : ℝ[X] := X ^ 2 + 3 * X + 2
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j)) := by
    rw [Fin.prod_univ_two]
    simp only [P, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, map_neg, map_one, map_ofNat]
    ring
  exact abs_pertApprox_sub_le_nonlinearCompBound roots hP_fac 3 6 zero_le_two
    hu_cd hv_cd hic0 hicu_succ hicv_succ hr_cont hv0 hu0 hv_succ hu_succ ht hv_sum

private noncomputable def duffingRightInv (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((List.ofFn ![(-1 : ℂ), (-2 : ℂ)]).foldl (fun acc lam ↦ intOp lam acc)
    (fun s ↦ (g s : ℂ)) t).re

private lemma duffingRightInv_eq (g : ℝ → ℝ) (t : ℝ) :
    ((List.ofFn ![(-1 : ℂ), (-2 : ℂ)]).foldl (fun acc lam ↦ intOp lam acc)
      (fun s ↦ (g s : ℂ)) t) = (duffingRightInv g t : ℂ) := by
  have hlist : List.ofFn ![(-1 : ℂ), (-2 : ℂ)] = [((-1 : ℝ) : ℂ), ((-2 : ℝ) : ℂ)] := by
    simp [List.ofFn_succ]
  have hfold : (List.ofFn ![(-1 : ℂ), (-2 : ℂ)]).foldl (fun acc lam ↦ intOp lam acc)
      (fun s ↦ (g s : ℂ)) t = (realIntOp (-2) (realIntOp (-1) g) t : ℂ) := by
    rw [hlist, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    have h1 : intOp ((-1 : ℝ) : ℂ) (fun s ↦ (g s : ℂ)) = fun s ↦ (realIntOp (-1) g s : ℂ) :=
      funext fun s ↦ intOp_ofReal (-1) g s
    rw [h1, intOp_ofReal]
  rw [duffingRightInv, hfold, Complex.ofReal_re]

private noncomputable def duffingPertMode : ℕ → ℝ → ℝ :=
  WellFounded.fix (C := fun _ : ℕ ↦ ℝ → ℝ) Nat.lt_wfRel.wf
    fun m ih ↦ match m, ih with
      | 0, _ => duffingOrderZeroSol
      | j + 1, ih' => duffingRightInv fun t ↦ -nlCoeff 3 j fun l ↦
          if hl : l ≤ j then ih' l (Nat.lt_succ_of_le hl) t else 0

private lemma duffingPertMode_zero : duffingPertMode 0 = duffingOrderZeroSol := by
  rw [duffingPertMode, WellFounded.fix_eq]

private lemma duffingPertMode_succ (j : ℕ) :
    duffingPertMode (j + 1) =
      duffingRightInv (fun t ↦ -nlCoeff 3 j (fun m ↦ duffingPertMode m t)) := by
  have hfun : (fun t ↦ -nlCoeff 3 j (fun l ↦
      if hl : l ≤ j then duffingPertMode l t else 0)) =
      (fun t ↦ -nlCoeff 3 j (fun m ↦ duffingPertMode m t)) := by
    ext t; congr 1; simp only [nlCoeff_eq_sum]
    refine Finset.sum_congr rfl fun c hc ↦ Finset.prod_congr rfl fun i hi ↦ ?_
    have hci : c i ≤ j :=
      (Finset.mem_finsuppAntidiag.mp hc).1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    simp [hci]
  conv_lhs => rw [duffingPertMode, WellFounded.fix_eq]
  exact congrArg duffingRightInv hfun

private lemma inv_sq_sum_le (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 7 / 4 := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num [Finset.sum_range_succ]
  · have hsplit : ∑ i ∈ Finset.range (m + 3), (1 : ℝ) / ((i : ℝ) + 1) ^ 2 =
        (1 : ℝ) + 1 / 4 + ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / (((i + 2 : ℕ) : ℝ) + 1) ^ 2 := by
      rw [show m + 3 = 2 + (m + 1) by omega, Finset.sum_range_add]
      have h2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 = 1 + 1 / 4 := by
        norm_num [Finset.sum_range_succ]
      rw [h2]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring_nf
    have htele : ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / (((i + 2 : ℕ) : ℝ) + 1) ^ 2 ≤
        ∑ i ∈ Finset.range (m + 1), ((1 : ℝ) / ((i : ℝ) + 2) - 1 / ((i + 1 : ℕ) + 2)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      push_cast
      have hi1 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hi2 : (0 : ℝ) < (i : ℝ) + 1 + 2 := by positivity
      have hnum : (1 : ℝ) * ((i : ℝ) + 1 + 2) - ((i : ℝ) + 2) * 1 = 1 := by ring
      rw [div_sub_div _ _ hi1.ne' hi2.ne', hnum]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      nlinarith
    have hsum_sub :
        ∑ i ∈ Finset.range (m + 1), ((1 : ℝ) / ((i : ℝ) + 2) - 1 / ((i + 1 : ℕ) + 2)) =
          1 / 2 - 1 / ((m + 1 : ℕ) + 2 : ℝ) := by
      simpa using Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 2)) (m + 1)
    have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) + 2 : ℝ) := by positivity
    linarith

private lemma inv_sq_conv_le (n : ℕ) :
    ∑ ab ∈ Finset.antidiagonal n,
        ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * (1 / ((ab.2 : ℝ) + 1) ^ 2) ≤
      14 / ((n : ℝ) + 2) ^ 2 := by
  have hterm : ∀ ab ∈ Finset.antidiagonal n,
      ((1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2) * (1 / ((ab.2 : ℝ) + 1) ^ 2) ≤
        (4 / ((n : ℝ) + 2) ^ 2) *
          (1 / ((ab.1 : ℝ) + 1) ^ 2 + 1 / ((ab.2 : ℝ) + 1) ^ 2) := by
    intro ab hab
    have hsum : (ab.1 : ℝ) + ab.2 = n := by exact_mod_cast Finset.mem_antidiagonal.mp hab
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rcases le_total ab.1 ab.2 with hle | hle
    · have h2 : (n : ℝ) + 2 ≤ 2 * ((ab.2 : ℝ) + 1) := by
        linarith [(by exact_mod_cast hle : (ab.1 : ℝ) ≤ ab.2)]
      have hsq : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((ab.2 : ℝ) + 1) ^ 2 := by nlinarith
      have hinv : (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2 ≤ 4 / ((n : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hnn1 : 0 ≤ (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2 := by positivity
      have hnn2 : 0 ≤ (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2 := by positivity
      nlinarith
    · have h1 : (n : ℝ) + 2 ≤ 2 * ((ab.1 : ℝ) + 1) := by
        linarith [(by exact_mod_cast hle : (ab.2 : ℝ) ≤ ab.1)]
      have hsq : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((ab.1 : ℝ) + 1) ^ 2 := by nlinarith
      have hinv : (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2 ≤ 4 / ((n : ℝ) + 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hnn1 : 0 ≤ (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2 := by positivity
      have hnn2 : 0 ≤ (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2 := by positivity
      nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ ab ∈ Finset.antidiagonal n, (1 : ℝ) / ((ab.1 : ℝ) + 1) ^ 2 ≤ 7 / 4 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ (1 : ℝ) / ((i : ℝ) + 1) ^ 2)]
    exact inv_sq_sum_le n
  have hs2 : ∑ ab ∈ Finset.antidiagonal n, (1 : ℝ) / ((ab.2 : ℝ) + 1) ^ 2 ≤ 7 / 4 := by
    have h := inv_sq_sum_le n
    rw [← Finset.sum_range_reflect (fun j ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2) (n + 1)] at h
    simp only [Nat.add_sub_cancel] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2),
      Nat.succ_eq_add_one]
    exact h
  have hpos : (0 : ℝ) ≤ 4 / ((n : ℝ) + 2) ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hpos).trans_eq (by ring)

/-- Non-vacuity witness for Section 7.3 (`eq:duffing`, `ms.tex:629–651`): constructs an explicit
non-degenerate $C^2$ hierarchy $u_0, \dots, u_6, v_0, \dots, v_6, r_0, \dots, r_6$ with
$v_0 = \mathrm{duffingOrderZeroSol}$, $u_0(t) = v_0(t) + t^2$, and $\varepsilon = 1/400 \ne 0$,
verifying all hypotheses and the error bound of `duffing_perturbation_bound` on $[0, 2]$. -/
theorem duffing_perturbation_witness :
    ∃ (u v r : ℕ → ℝ → ℝ) (eps : ℝ),
      eps ≠ 0 ∧ r 0 0 ≠ 0 ∧ v 0 = duffingOrderZeroSol ∧
      (∀ j ≤ 6, ∀ t ∈ Icc (0 : ℝ) 2, ContDiffAt ℝ 2 (u j) t) ∧
      (∀ j ≤ 6, ∀ t ∈ Icc (0 : ℝ) 2, ContDiffAt ℝ 2 (v j) t) ∧
      (∀ m < 2, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0) ∧
      (∀ j < 6, ∀ m < 2, iteratedDeriv m (u (j + 1)) 0 = 0) ∧
      (∀ j < 6, ∀ m < 2, iteratedDeriv m (v (j + 1)) 0 = 0) ∧
      (∀ j ≤ 6, ContinuousOn (r j) (Icc 0 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (v 0) t = Real.cos t) ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (u 0) t = Real.cos t + r 0 t) ∧
      (∀ j < 6, ∀ t ∈ Icc (0 : ℝ) 2,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (v (j + 1)) t +
          nlCoeff 3 j (fun m ↦ v m t) = 0) ∧
      (∀ j < 6, ∀ t ∈ Icc (0 : ℝ) 2,
        PaperLib.ODE.realPolyDiffOp (X ^ 2 + 3 * X + 2) (u (j + 1)) t +
          nlCoeff 3 j (fun m ↦ u m t) = r (j + 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, Summable (fun j ↦ eps ^ j * v j t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 2,
        |pertApprox u 6 t eps - ∑' j, eps ^ j * v j t| ≤
          (∑ j ∈ Finset.range 7,
            nonlinearCompBound ![(-1 : ℂ), (-2 : ℂ)] r u 3 j t * |eps| ^ j) +
          |∑' m, eps ^ (7 + m) * v (7 + m) t| := by
  let roots : Fin 2 → ℂ := ![(-1 : ℂ), (-2 : ℂ)]
  let P : ℝ[X] := X ^ 2 + 3 * X + 2
  have hP_fac : P.map (algebraMap ℝ ℂ) = ∏ j : Fin 2, (X - C (roots j)) := by
    rw [Fin.prod_univ_two]
    simp only [P, roots, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
      map_neg, map_one, map_ofNat]
    ring
  have hsemi : ∀ j : Fin 2, (roots j).re ≤ 0 := fun j ↦ by fin_cases j <;> norm_num [roots]
  have hz0 : zeroRealPartCount roots = 0 := by
    rw [zeroRealPartCount_apply]
    have hemp : Finset.univ.filter (fun j : Fin 2 ↦ (roots j).re = 0) = ∅ := by
      ext j; fin_cases j <;> norm_num [roots]
    simp [hemp]
  have hc_val : looseConstCoeff roots = 1 / 2 := by
    have huniv : Finset.univ.filter (fun j : Fin 2 ↦ (roots j).re ≠ 0) = Finset.univ := by
      ext j; fin_cases j <;> norm_num [roots]
    simp only [looseConstCoeff_apply, hz0, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      huniv, Fin.prod_univ_two, roots, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.neg_re, Complex.one_re]
    norm_num
  have hinv_props : ∀ (g : ℝ → ℝ), Continuous g →
      ContDiff ℝ 2 (duffingRightInv g) ∧
      (∀ m < 2, iteratedDeriv m (duffingRightInv g) 0 = 0) ∧
      (∀ t : ℝ, PaperLib.ODE.realPolyDiffOp P (duffingRightInv g) t = g t) := fun g hg ↦ by
    let F : ℝ → ℂ := (List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) (fun s ↦ (g s : ℂ))
    have hF_eq : ∀ s : ℝ, F s = (duffingRightInv g s : ℂ) := duffingRightInv_eq g
    have hg_c : Continuous (fun s : ℝ ↦ (g s : ℂ)) := Complex.continuous_ofReal.comp hg
    have hF_cd : ContDiff ℝ 2 F := contDiff_foldl_intOp roots hg_c
    have hre_cd : ContDiff ℝ 2 (duffingRightInv g) := by
      have hfun : duffingRightInv g = fun s ↦ Complex.reCLM (F s) := rfl
      rw [hfun]
      exact (Complex.reCLM.contDiff.of_le le_top).comp hF_cd
    have hic_g : ∀ m < 2, iteratedDeriv m (duffingRightInv g) 0 = 0 := fun m hm ↦ by
      have hm0 : iteratedDeriv m F 0 = 0 := iteratedDeriv_foldl_intOp_zero roots hg_c m hm
      interval_cases m
      · rw [iteratedDeriv_zero] at hm0 ⊢
        exact (congrArg Complex.re hm0).trans Complex.zero_re
      · rw [iteratedDeriv_one] at hm0 ⊢
        have hF_diff : DifferentiableAt ℝ F 0 := (hF_cd.contDiffAt).differentiableAt (by simp)
        have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hF_diff.hasDerivAt).deriv
        change deriv (Complex.reCLM ∘ F) 0 = 0
        rw [hd, Complex.reCLM_apply]
        exact (congrArg Complex.re hm0).trans Complex.zero_re
    have hode_g : ∀ t : ℝ, PaperLib.ODE.realPolyDiffOp P (duffingRightInv g) t = g t := fun t ↦ by
      have hdeg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
      have hcd_P : ContDiffAt ℝ P.natDegree (duffingRightInv g) t := by
        rw [hdeg]; exact hre_cd.contDiffAt
      have hc := polyDiffOp_map_ofReal_at P hcd_P
      have hfun : (fun s ↦ (duffingRightInv g s : ℂ)) = F := funext fun s ↦ (hF_eq s).symm
      rw [hfun, hP_fac, polyDiffOp_prod_foldl_intOp roots hg_c t] at hc
      exact Complex.ofReal_inj.mp hc.symm
    exact ⟨hre_cd, hic_g, hode_g⟩
  have hinv_bd : ∀ (g : ℝ → ℝ) (G : ℝ), ContinuousOn g (Icc 0 2) → 0 ≤ G →
      (∀ s ∈ Icc (0 : ℝ) 2, |g s| ≤ G) →
      ∀ t ∈ Icc (0 : ℝ) 2, |duffingRightInv g t| ≤ (1 / 2) * G := by
    intro g G hg hG hle t ht
    have h1 := Complex.abs_re_le_norm
      ((List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) (fun s ↦ (g s : ℂ)) t)
    have hmap : (List.ofFn roots).map Complex.re = List.ofFn (fun j ↦ (roots j).re) :=
      List.map_ofFn
    have h2 : ‖(List.ofFn roots).foldl (fun acc lam ↦ intOp lam acc) (fun s ↦ (g s : ℂ)) t‖ ≤
        tightConstBound roots (fun s ↦ (g s : ℂ)) t := by
      have h2' := norm_foldl_intOp_le_tightConstBound (List.ofFn roots) zero_le_two
        (Complex.continuous_ofReal.comp_continuousOn hg) t ht
      rw [hmap] at h2'
      simpa [Function.comp_def, tightConstBound_apply] using h2'
    have h3 : tightConstBound roots (fun s ↦ (g s : ℂ)) t = realTightConstBound roots g t :=
      realTightConstBound_ofReal roots g t
    have h4 := realTightConstBound_le_looseConstBound hsemi hG zero_le_two hg hle t ht
    have h5 : looseConstBound roots G t = (1 / 2) * G := by
      rw [looseConstBound_apply, hc_val, hz0, pow_zero, mul_one]
    exact h1.trans (h2.trans (h3 ▸ h4.trans_eq h5))
  have hv_props : ∀ j : ℕ, ContDiff ℝ 2 (duffingPertMode j) ∧
      ∀ t ∈ Icc (0 : ℝ) 2,
        |duffingPertMode j t| ≤ (3 / 2 : ℝ) * (300 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j'
      · refine ⟨duffingPertMode_zero ▸ duffingOrderZeroSol_contDiff 2, fun t ht ↦ ?_⟩
        rw [duffingPertMode_zero, duffingOrderZeroSol_apply]
        have htrig : |(1 / 10 : ℝ) * Real.cos t + (3 / 10 : ℝ) * Real.sin t| ≤ 2 / 5 := by
          calc |(1 / 10 : ℝ) * Real.cos t + (3 / 10 : ℝ) * Real.sin t|
              ≤ |(1 / 10 : ℝ) * Real.cos t| + |(3 / 10 : ℝ) * Real.sin t| := abs_add_le _ _
            _ ≤ (1 / 10 : ℝ) * 1 + (3 / 10 : ℝ) * 1 := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
                  abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by norm_num))
                  (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by norm_num))
            _ = 2 / 5 := by norm_num
        have hexp : |(5 / 2 : ℝ) * Real.exp (-t) - (8 / 5 : ℝ) * Real.exp (-2 * t)| ≤ 1 := by
          set x : ℝ := Real.exp (-t)
          have hx_pos : 0 < x := Real.exp_pos (-t)
          have hx_le : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have hx2 : Real.exp (-2 * t) = x ^ 2 := by
            dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hx2, abs_le]
          constructor <;> nlinarith [sq_nonneg (x - 25 / 32)]
        have hsum0 :
            |(1 / 10 : ℝ) * Real.cos t + (3 / 10 : ℝ) * Real.sin t +
              (5 / 2 : ℝ) * Real.exp (-t) - (8 / 5 : ℝ) * Real.exp (-2 * t)| ≤ 7 / 5 := by
          rw [add_sub_assoc]
          exact (abs_add_le _ _).trans (add_le_add htrig hexp) |>.trans (by norm_num)
        have hbd0 : (7 / 5 : ℝ) ≤ (3 / 2 : ℝ) * (300 : ℝ) ^ 0 / ((0 : ℕ) + 1) ^ 2 := by norm_num
        exact hsum0.trans hbd0
      · have ih_le : ∀ m ≤ j', ContDiff ℝ 2 (duffingPertMode m) ∧
            ∀ t ∈ Icc (0 : ℝ) 2,
              |duffingPertMode m t| ≤ (3 / 2 : ℝ) * (300 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 :=
          fun m hm ↦ ih m (Nat.lt_succ_of_le hm)
        let g : ℝ → ℝ := fun t ↦ -nlCoeff 3 j' (fun m ↦ duffingPertMode m t)
        have hg_cont : Continuous g := by
          simp only [g, nlCoeff_eq_sum]
          refine (continuous_finsetSum _ fun c hc ↦ continuous_finsetProd _ fun i hi ↦ ?_).neg
          have hci : c i ≤ j' :=
            (Finset.mem_finsuppAntidiag.mp hc).1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          exact (ih_le (c i) hci).1.continuous
        have hg_le : ∀ t ∈ Icc (0 : ℝ) 2,
            |g t| ≤ 196 * (3 / 2 : ℝ) ^ 3 * (300 : ℝ) ^ j' / ((j' : ℝ) + 2) ^ 2 := by
          intro t ht
          dsimp only [g]; rw [abs_neg, nlCoeff_apply]
          have hpow3 : (PowerSeries.mk (fun m ↦ duffingPertMode m t) ^ 3).coeff j' =
              ∑ kl ∈ Finset.antidiagonal j',
                (∑ ab ∈ Finset.antidiagonal kl.1,
                  duffingPertMode ab.1 t * duffingPertMode ab.2 t) * duffingPertMode kl.2 t := by
            rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, PowerSeries.coeff_mul]
            refine Finset.sum_congr rfl fun kl _ ↦ ?_
            rw [sq, PowerSeries.coeff_mul]; simp
          rw [hpow3]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hconv1 : ∀ kl ∈ Finset.antidiagonal j',
              |(∑ ab ∈ Finset.antidiagonal kl.1,
                  duffingPertMode ab.1 t * duffingPertMode ab.2 t) * duffingPertMode kl.2 t| ≤
                14 * (3 / 2 : ℝ) ^ 3 * (300 : ℝ) ^ j' *
                  ((1 / ((kl.1 : ℝ) + 1) ^ 2) * (1 / ((kl.2 : ℝ) + 1) ^ 2)) := by
            intro kl hkl
            have hkl_sum : kl.1 + kl.2 = j' := Finset.mem_antidiagonal.mp hkl
            have hkl1_le : kl.1 ≤ j' := by omega
            have hkl2_le : kl.2 ≤ j' := by omega
            have hab_bd : |∑ ab ∈ Finset.antidiagonal kl.1,
                duffingPertMode ab.1 t * duffingPertMode ab.2 t| ≤
                14 * (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1 / ((kl.1 : ℝ) + 1) ^ 2 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hterm : ∀ ab ∈ Finset.antidiagonal kl.1,
                  |duffingPertMode ab.1 t * duffingPertMode ab.2 t| ≤
                    (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1 *
                      ((1 / ((ab.1 : ℝ) + 1) ^ 2) * (1 / ((ab.2 : ℝ) + 1) ^ 2)) := by
                intro ab hab
                have hab_sum : ab.1 + ab.2 = kl.1 := Finset.mem_antidiagonal.mp hab
                rw [abs_mul]
                have h1 := (ih_le ab.1 (by omega)).2 t ht
                have h2 := (ih_le ab.2 (by omega)).2 t ht
                calc |duffingPertMode ab.1 t| * |duffingPertMode ab.2 t|
                    ≤ ((3 / 2 : ℝ) * (300 : ℝ) ^ ab.1 / ((ab.1 : ℝ) + 1) ^ 2) *
                        ((3 / 2 : ℝ) * (300 : ℝ) ^ ab.2 / ((ab.2 : ℝ) + 1) ^ 2) :=
                      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                  _ = (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ (ab.1 + ab.2) *
                        ((1 / ((ab.1 : ℝ) + 1) ^ 2) * (1 / ((ab.2 : ℝ) + 1) ^ 2)) := by
                      rw [pow_add]; ring
                  _ = _ := by rw [hab_sum]
              refine (Finset.sum_le_sum hterm).trans ?_
              rw [← Finset.mul_sum]
              have hc := mul_le_mul_of_nonneg_left (inv_sq_conv_le kl.1)
                (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1)
              have hden : ((kl.1 : ℝ) + 1) ^ 2 ≤ ((kl.1 : ℝ) + 2) ^ 2 := by
                have : (0 : ℝ) ≤ kl.1 := Nat.cast_nonneg _
                nlinarith
              have hdiv : 14 / ((kl.1 : ℝ) + 2) ^ 2 ≤ 14 / ((kl.1 : ℝ) + 1) ^ 2 :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
              exact hc.trans (by
                calc (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1 * (14 / ((kl.1 : ℝ) + 2) ^ 2)
                    ≤ (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1 * (14 / ((kl.1 : ℝ) + 1) ^ 2) :=
                      mul_le_mul_of_nonneg_left hdiv (by positivity)
                  _ = 14 * (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1 / ((kl.1 : ℝ) + 1) ^ 2 := by ring)
            rw [abs_mul]
            have h2 := (ih_le kl.2 hkl2_le).2 t ht
            calc |∑ ab ∈ Finset.antidiagonal kl.1,
                    duffingPertMode ab.1 t * duffingPertMode ab.2 t| * |duffingPertMode kl.2 t|
                ≤ (14 * (3 / 2 : ℝ) ^ 2 * (300 : ℝ) ^ kl.1 / ((kl.1 : ℝ) + 1) ^ 2) *
                    ((3 / 2 : ℝ) * (300 : ℝ) ^ kl.2 / ((kl.2 : ℝ) + 1) ^ 2) :=
                  mul_le_mul hab_bd h2 (abs_nonneg _) (by positivity)
              _ = 14 * (3 / 2 : ℝ) ^ 3 * (300 : ℝ) ^ (kl.1 + kl.2) *
                    ((1 / ((kl.1 : ℝ) + 1) ^ 2) * (1 / ((kl.2 : ℝ) + 1) ^ 2)) := by
                  rw [pow_add]; ring
              _ = _ := by rw [hkl_sum]
          refine (Finset.sum_le_sum hconv1).trans ?_
          rw [← Finset.mul_sum]
          have hc := mul_le_mul_of_nonneg_left (inv_sq_conv_le j')
            (by positivity : (0 : ℝ) ≤ 14 * (3 / 2 : ℝ) ^ 3 * (300 : ℝ) ^ j')
          exact hc.trans_eq (by ring)
        refine ⟨(duffingPertMode_succ j').symm ▸ (hinv_props g hg_cont).1, fun t ht ↦ ?_⟩
        rw [duffingPertMode_succ]
        have hb := hinv_bd g (196 * (3 / 2 : ℝ) ^ 3 * (300 : ℝ) ^ j' / ((j' : ℝ) + 2) ^ 2)
          hg_cont.continuousOn (by positivity) hg_le t ht
        refine hb.trans ?_
        push_cast
        have hden : (0 : ℝ) < ((j' : ℝ) + 1 + 1) ^ 2 := by positivity
        rw [show (j' : ℝ) + 1 + 1 = (j' : ℝ) + 2 by ring]
        calc (1 / 2 : ℝ) * (196 * (3 / 2 : ℝ) ^ 3 * (300 : ℝ) ^ j' / ((j' : ℝ) + 2) ^ 2)
            = (1323 / 4 : ℝ) * (300 : ℝ) ^ j' / ((j' : ℝ) + 2) ^ 2 := by ring
          _ ≤ (450 : ℝ) * (300 : ℝ) ^ j' / ((j' : ℝ) + 2) ^ 2 := by gcongr; norm_num
          _ = (3 / 2 : ℝ) * (300 : ℝ) ^ (j' + 1) / ((j' : ℝ) + 2) ^ 2 := by
              rw [pow_succ]; ring
  let u : ℕ → ℝ → ℝ := fun j t ↦ if j = 0 then duffingOrderZeroSol t + t ^ 2 else 0
  let v : ℕ → ℝ → ℝ := duffingPertMode
  let r : ℕ → ℝ → ℝ := fun j t ↦
    if j = 0 then 2 * t ^ 2 + 6 * t + 2 else nlCoeff 3 (j - 1) (fun m ↦ u m t)
  have hu_cd_all : ∀ j : ℕ, ContDiff ℝ 2 (u j) := fun j ↦ by
    rcases j with _ | j
    · exact (duffingOrderZeroSol_contDiff 2).add ((contDiff_id.pow 2).of_le le_top)
    · exact contDiff_const
  have hv_cd : ∀ j ≤ 6, ∀ t ∈ Icc (0 : ℝ) 2, ContDiffAt ℝ 2 (v j) t :=
    fun j _ _ _ ↦ (hv_props j).1.contDiffAt
  have hic0 : ∀ m < 2, iteratedDeriv m (u 0) 0 = iteratedDeriv m (v 0) 0 := fun m hm ↦ by
    have hu0_fun : u 0 = fun t ↦ duffingOrderZeroSol t + t ^ 2 := rfl
    dsimp only [v]
    rw [hu0_fun, duffingPertMode_zero]
    interval_cases m
    · simp [iteratedDeriv_zero]
    · rw [iteratedDeriv_one, iteratedDeriv_one]
      have hd1 : DifferentiableAt ℝ duffingOrderZeroSol 0 :=
        (duffingOrderZeroSol_contDiff 2).contDiffAt.differentiableAt (by simp)
      exact (hd1.hasDerivAt.add (hasDerivAt_pow 2 (0 : ℝ))).deriv.trans (by simp)
  have hicu : ∀ j < 6, ∀ m < 2, iteratedDeriv m (u (j + 1)) 0 = 0 := fun j _ m _ ↦ by
    have hfun : u (j + 1) = 0 := rfl
    rw [hfun, iteratedDeriv_const_zero]
  have hicv : ∀ j < 6, ∀ m < 2, iteratedDeriv m (v (j + 1)) 0 = 0 := fun j _ ↦ by
    dsimp only [v]; rw [duffingPertMode_succ]
    refine (hinv_props _ ?_).2.1
    simp only [nlCoeff_eq_sum]
    refine (continuous_finsetSum _ fun c hc ↦ continuous_finsetProd _ fun i hi ↦ ?_).neg
    have hci : c i ≤ j :=
      (Finset.mem_finsuppAntidiag.mp hc).1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    exact (hv_props (c i)).1.continuous
  have hr_cont : ∀ j ≤ 6, ContinuousOn (r j) (Icc 0 2) := fun j _ ↦ by
    rcases j with _ | j
    · exact ((continuous_const.mul (continuous_pow 2)).add
        (continuous_const.mul continuous_id) |>.add continuous_const).continuousOn
    · exact continuousOn_nlCoeff 3 j fun m _ ↦ (hu_cd_all m).continuous.continuousOn
  have hv0 : ∀ t ∈ Icc (0 : ℝ) 2, PaperLib.ODE.realPolyDiffOp P (v 0) t = Real.cos t := fun t _ ↦ by
    dsimp only [v]; rw [duffingPertMode_zero]; exact duffing_orderZero_ode.2.2 t
  have hu0 : ∀ t ∈ Icc (0 : ℝ) 2, PaperLib.ODE.realPolyDiffOp P (u 0) t = Real.cos t + r 0 t := by
    intro t _
    have hu0_fun : u 0 = duffingOrderZeroSol + fun s ↦ s ^ 2 := rfl
    have hdeg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
    have hcd1 : ContDiffAt ℝ P.natDegree duffingOrderZeroSol t := by
      rw [hdeg]; exact (duffingOrderZeroSol_contDiff 2).contDiffAt
    have hcd2 : ContDiffAt ℝ P.natDegree (fun s : ℝ ↦ s ^ 2) t := by
      rw [hdeg]; exact ((contDiff_id.pow 2).of_le le_top).contDiffAt
    rw [hu0_fun, PaperLib.ODE.realPolyDiffOp_add P hcd1 hcd2, duffing_orderZero_ode.2.2 t]
    have hP_eq : P = X ^ 2 + C 3 * X + C 2 := by simp [P, map_ofNat]
    have hsq_d1 : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by
      simp
    have hsq_d2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 2) t = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s
        from funext fun s ↦ by simp]
      simp
    rw [hP_eq]
    simp only [PaperLib.ODE.realPolyDiffOp_add_left, PaperLib.ODE.realPolyDiffOp_X_pow 2,
      PaperLib.ODE.realPolyDiffOp_C_mul, PaperLib.ODE.realPolyDiffOp_X,
      PaperLib.ODE.realPolyDiffOp_C, hsq_d2, hsq_d1, r, ↓reduceIte]
    ring
  have hv_succ : ∀ j < 6, ∀ t ∈ Icc (0 : ℝ) 2,
      PaperLib.ODE.realPolyDiffOp P (v (j + 1)) t + nlCoeff 3 j (fun m ↦ v m t) = 0 := by
    intro j _ t _
    dsimp only [v]; rw [duffingPertMode_succ]
    have hode := (hinv_props (fun s ↦ -nlCoeff 3 j (fun m ↦ duffingPertMode m s)) (by
      simp only [nlCoeff_eq_sum]
      refine (continuous_finsetSum _ fun c hc ↦ continuous_finsetProd _ fun i hi ↦ ?_).neg
      have hci : c i ≤ j :=
        (Finset.mem_finsuppAntidiag.mp hc).1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      exact (hv_props (c i)).1.continuous)).2.2 t
    linarith
  have hu_succ : ∀ j < 6, ∀ t ∈ Icc (0 : ℝ) 2,
      PaperLib.ODE.realPolyDiffOp P (u (j + 1)) t + nlCoeff 3 j (fun m ↦ u m t) = r (j + 1) t := by
    intro j _ t _
    have hfun : u (j + 1) = 0 := rfl
    rw [hfun, PaperLib.ODE.realPolyDiffOp_zero_fun, zero_add]
    rfl
  have hv_sum : ∀ t ∈ Icc (0 : ℝ) 2, Summable (fun j ↦ (1 / 400 : ℝ) ^ j * v j t) := by
    intro t ht
    have hgeo : Summable (fun j : ℕ ↦ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 2)
    refine Summable.of_norm_bounded hgeo fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 400)]
    have hbd := (hv_props j).2 t ht
    have hden : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      nlinarith
    have hv_le : |v j t| ≤ (3 / 2 : ℝ) * (300 : ℝ) ^ j :=
      hbd.trans (div_le_self (by positivity) hden)
    calc (1 / 400 : ℝ) ^ j * |v j t| ≤ (1 / 400 : ℝ) ^ j * ((3 / 2 : ℝ) * (300 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ j := by
          rw [mul_left_comm, ← mul_pow]; norm_num
  refine ⟨u, v, r, 1 / 400, by norm_num, by simp [r], duffingPertMode_zero,
    fun j _ _ _ ↦ (hu_cd_all j).contDiffAt, hv_cd, hic0, hicu, hicv, hr_cont,
    hv0, hu0, hv_succ, hu_succ, hv_sum, fun t ht ↦ ?_⟩
  exact duffing_perturbation_bound (fun j _ _ _ ↦ (hu_cd_all j).contDiffAt) hv_cd
    hic0 hicu hicv hr_cont hv0 hu0 hv_succ hu_succ ht (hv_sum t ht)


end Papers.arxiv_2306_03786
