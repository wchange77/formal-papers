module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2006_03176.FilterModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relaxed PLBF Optimization, KKT Derivation, and KL-Divergence Space Savings

This module formalizes Section 3.3.1 (`main.tex:330–405`) and Appendix A (`main.tex:555–606`)
of Vaidya, Knorr, Kraska, and Mitzenmacher, *Partitioned Learned Bloom Filters*
(`arXiv:2006.03176`):

- The Lagrangian of the relaxed optimization problem (Eq. `appendix:eq:lag`, `main.tex:564`),
  its exact partial derivatives with respect to each `f_i` (Eqs. `appendix:eq:lag_der` and
  `appendix:eq:kkt`, `main.tex:571, 579`), and uniqueness of the KKT stationary solution
  `f_i = F · g_i / h_i` with multiplier `λ = c / (F · ln 2)` (Eqs. `eq:fpr`, `appendix:eq:fpr`,
  `main.tex:356, 601`).
- Formalization note & compiling counterexample (`appendix_eq_lambda_counterexample`):
  in Appendix A, Eqs. `appendix:eq:lambda` and `appendix:eq:lambda_val` (`main.tex:587, 594`)
  invert both `ln 2` and `λ`, writing `f_i = c ln(2) g_i λ / h_i` and `λ = F / (c ln 2)`
  instead of `f_i = c g_i / (λ ln(2) h_i)` and `λ = c / (F ln 2)`. The two inversions cancel
  so Eq. `appendix:eq:fpr` (`f_i = F g_i / h_i`) is exact; we prove both the repaired KKT
  characterization and a concrete counterexample to the literal intermediate equations.
- Direct global optimality and uniqueness of `relaxedOptimalFPR` for Eq. `eq:relaxed`
  (and for the general problem Eq. `eq:general`–`eq:cons_2` whenever `∀ i, F g_i / h_i ≤ 1`,
  `main.tex:441–442`).
- Substitution of `f_i = F g_i / h_i` into the space objective, showing that the backup-filter
  space is `c · (|S| log₂(1/F) - |S| D_KL(ĝ, ĥ))` and the space saved over a baseline Bloom
  filter is `c · |S| D_KL(ĝ, ĥ) - modelSize` (Eqs. `eq:div`, `eq:space_used_1`, `eq:div_save`,
  `main.tex:373, 386, 398`).

## Main definitions

- `relaxedLagrangian`, `fullRelaxedLagrangian`: Lagrangian of Eq. `appendix:eq:lag`.
- `relaxedOptimalFPR`: `f_i = F · (g_i / h_i)` (Eqs. `eq:fpr`, `appendix:eq:fpr`).
- `relaxedOptimalMultiplier`: repaired KKT multiplier `λ = c / (F · ln 2)`.
- `literalAppendixLambdaVal`, `literalAppendixFPR`: literal intermediate formulas of
  Eqs. `appendix:eq:lambda` and `appendix:eq:lambda_val` (`main.tex:587, 594`).

## Main results

- `hasDerivAt_relaxedLagrangian`, `kkt_stationarity_iff`, `kkt_unique_solution`:
  complete KKT derivation of `f_i = F g_i / h_i`.
- `appendix_eq_lambda_counterexample`: concrete `k = 2` counterexample showing literal
  Eqs. `appendix:eq:lambda` and `appendix:eq:lambda_val` fail KKT stationarity.
- `backupSpace_relaxedOptimalFPR_le`, `backupSpace_relaxedOptimalFPR_eq_iff`:
  global optimality and uniqueness of `relaxedOptimalFPR` for Eq. `eq:relaxed`.
- `relaxedOptimalFPR_general_optimal_of_le_one`: optimality for the general problem when
  all `F g_i / h_i ≤ 1`.
- `backupSpace_relaxedOptimalFPR_eq`, `totalSpace_relaxedOptimalFPR_eq`,
  `spaceSaved_relaxedOptimalFPR_eq`: KL-divergence space and space-savings identities.
-/

public section

namespace Papers.arxiv_2006_03176

open scoped BigOperators

/-! ### Lagrangian and KKT Conditions (Appendix A, `main.tex:555–606`) -/

/-- The Lagrangian of the relaxed optimization problem for fixed region densities `g, h`
(Eq. `appendix:eq:lag`, `main.tex:564`, dropping the threshold terms independent of `f`). -/
noncomputable def relaxedLagrangian {k : ℕ} (c F : ℝ) (g h f : Fin k → ℝ) (lam : ℝ) : ℝ :=
  (∑ i : Fin k, g i * (c * Real.logb 2 (1 / f i))) + lam * ((∑ i : Fin k, h i * f i) - F)

/-- The full Lagrangian of Eq. `appendix:eq:lag` (`main.tex:564`), including the threshold
monotonicity multipliers `ν_i · (t_{i-1} - t_i)`. -/
noncomputable def fullRelaxedLagrangian {k : ℕ} (c F : ℝ) (G H : ℝ → ℝ)
    (t : Fin (k + 1) → ℝ) (f : Fin k → ℝ) (lam : ℝ) (ν : Fin k → ℝ) : ℝ :=
  relaxedLagrangian c F
    (fun i ↦ G (t i.succ) - G (t i.castSucc))
    (fun i ↦ H (t i.succ) - H (t i.castSucc)) f lam +
    ∑ i : Fin k, ν i * (t i.castSucc - t i.succ)

/-- Optimal per-region false positive rates for the relaxed problem:
`f_i = F · (g_i / h_i)` (Eqs. `eq:fpr`, `appendix:eq:fpr`, `main.tex:356, 601`). -/
noncomputable def relaxedOptimalFPR {k : ℕ} (F : ℝ) (g h : Fin k → ℝ) (i : Fin k) : ℝ :=
  F * (g i / h i)

/-- Pointwise formula for `relaxedOptimalFPR`. -/
theorem relaxedOptimalFPR_apply {k : ℕ} (F : ℝ) (g h : Fin k → ℝ) (i : Fin k) :
    relaxedOptimalFPR F g h i = F * (g i / h i) := by rfl

/-- The repaired KKT Lagrange multiplier `λ = c / (F · ln 2)` solving Eq. `appendix:eq:kkt`
together with `∑_i h_i f_i = F` (`main.tex:579, 594`). -/
noncomputable def relaxedOptimalMultiplier (c F : ℝ) : ℝ :=
  c / (F * Real.log 2)

/-- Literal formula written in Eq. `appendix:eq:lambda_val` (`main.tex:594`): `F / (c · ln 2)`. -/
noncomputable def literalAppendixLambdaVal (c F : ℝ) : ℝ :=
  F / (c * Real.log 2)

/-- Literal formula written in Eq. `appendix:eq:lambda` (`main.tex:587`):
`c · ln 2 · g_i · λ / h_i`. -/
noncomputable def literalAppendixFPR {k : ℕ} (c : ℝ) (g h : Fin k → ℝ) (lam : ℝ)
    (i : Fin k) : ℝ :=
  c * Real.log 2 * g i * lam / h i

private theorem hasDerivAt_logb_one_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.logb 2 (1 / y)) (-(1 / (x * Real.log 2))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -Real.log y / Real.log 2) (-(x⁻¹) / Real.log 2) x :=
    ((Real.hasDerivAt_log hx).neg).div_const (Real.log 2)
  have hfun : (fun y : ℝ ↦ Real.logb 2 (1 / y)) = (fun y : ℝ ↦ -Real.log y / Real.log 2) := by
    funext y
    rw [Real.logb, one_div, Real.log_inv]
  have hval : -(x⁻¹) / Real.log 2 = -(1 / (x * Real.log 2)) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  rw [hfun, ← hval]
  exact h1

/-- Exact partial derivative of `relaxedLagrangian` with respect to `f_i`
(Eqs. `appendix:eq:lag_der` and `appendix:eq:kkt`, `main.tex:571, 579`). -/
theorem hasDerivAt_relaxedLagrangian {k : ℕ} (c F : ℝ) (g h f : Fin k → ℝ) (lam : ℝ)
    (i : Fin k) (hfi : f i ≠ 0) :
    HasDerivAt (fun x ↦ relaxedLagrangian c F g h (Function.update f i x) lam)
      (-(g i * c / (f i * Real.log 2)) + lam * h i) (f i) := by
  have hsum1 : HasDerivAt
      (fun x ↦ ∑ j : Fin k, g j * (c * Real.logb 2 (1 / Function.update f i x j)))
      (-(g i * c / (f i * Real.log 2))) (f i) := by
    have hrewrite :
        (fun x ↦ ∑ j : Fin k, g j * (c * Real.logb 2 (1 / Function.update f i x j))) =
        (fun x ↦ g i * (c * Real.logb 2 (1 / x)) +
          ∑ j ∈ Finset.univ.erase i, g j * (c * Real.logb 2 (1 / f j))) := by
      funext x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrewrite]
    have hterm := ((hasDerivAt_logb_one_div hfi).const_mul c).const_mul (g i)
    have hderiv := hterm.add_const
      (∑ j ∈ Finset.univ.erase i, g j * (c * Real.logb 2 (1 / f j)))
    convert hderiv using 1
    ring
  have hsum2 : HasDerivAt
      (fun x ↦ lam * ((∑ j : Fin k, h j * Function.update f i x j) - F))
      (lam * h i) (f i) := by
    have hrewrite :
        (fun x ↦ lam * ((∑ j : Fin k, h j * Function.update f i x j) - F)) =
        (fun x ↦ lam * (h i * x + ((∑ j ∈ Finset.univ.erase i, h j * f j) - F))) := by
      funext x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      have hcongr : ∑ j ∈ Finset.univ.erase i, h j * Function.update f i x j =
          ∑ j ∈ Finset.univ.erase i, h j * f j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr]
      ring
    rw [hrewrite]
    have hterm : HasDerivAt (fun x ↦ h i * x) (h i * 1) (f i) :=
      (hasDerivAt_id (f i)).const_mul (h i)
    have hderiv := (hterm.add_const ((∑ j ∈ Finset.univ.erase i, h j * f j) - F)).const_mul lam
    convert hderiv using 1
    ring
  exact hsum1.add hsum2

/-- Exact partial derivative of `fullRelaxedLagrangian` with respect to `f_i` coincides with that
of `relaxedLagrangian` (the threshold terms are constant in `f_i`, `main.tex:564–579`). -/
theorem hasDerivAt_fullRelaxedLagrangian {k : ℕ} (c F : ℝ) (G H : ℝ → ℝ)
    (t : Fin (k + 1) → ℝ) (f : Fin k → ℝ) (lam : ℝ) (ν : Fin k → ℝ)
    (i : Fin k) (hfi : f i ≠ 0) :
    HasDerivAt (fun x ↦ fullRelaxedLagrangian c F G H t (Function.update f i x) lam ν)
      (-((G (t i.succ) - G (t i.castSucc)) * c / (f i * Real.log 2)) +
        lam * (H (t i.succ) - H (t i.castSucc))) (f i) := by
  exact (hasDerivAt_relaxedLagrangian c F
    (fun j ↦ G (t j.succ) - G (t j.castSucc))
    (fun j ↦ H (t j.succ) - H (t j.castSucc)) f lam i hfi).add_const _

/-- Value of the partial derivative `∂L / ∂f_i` at `f_i ≠ 0`. -/
theorem deriv_relaxedLagrangian_eq {k : ℕ} (c F : ℝ) (g h f : Fin k → ℝ) (lam : ℝ)
    (i : Fin k) (hfi : f i ≠ 0) :
    deriv (fun x ↦ relaxedLagrangian c F g h (Function.update f i x) lam) (f i) =
      -(g i * c / (f i * Real.log 2)) + lam * h i :=
  (hasDerivAt_relaxedLagrangian c F g h f lam i hfi).deriv

/-- Repaired Eq. `appendix:eq:lambda` (`main.tex:587`): KKT stationarity `∂L / ∂f_i = 0` holds
if and only if `f_i = c · g_i / (λ · ln 2 · h_i)`. -/
theorem kkt_stationarity_iff {k : ℕ} {c F : ℝ} {g h f : Fin k → ℝ} {lam : ℝ}
    {i : Fin k} (hhi : 0 < h i) (hfi : 0 < f i) (hlam : 0 < lam) :
    deriv (fun x ↦ relaxedLagrangian c F g h (Function.update f i x) lam) (f i) = 0 ↔
      f i = c * g i / (lam * Real.log 2 * h i) := by
  rw [deriv_relaxedLagrangian_eq c F g h f lam i (ne_of_gt hfi)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hfi_ne : f i ≠ 0 := ne_of_gt hfi
  have hhi_ne : h i ≠ 0 := ne_of_gt hhi
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  constructor
  · intro hstat
    have heq : g i * c / (f i * Real.log 2) = lam * h i := by linarith
    have hmul : g i * c = lam * h i * (f i * Real.log 2) := (div_eq_iff (by positivity)).mp heq
    rw [eq_div_iff (by positivity)]
    linarith
  · intro hf_eq
    have hcg_ne : c * g i ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hf_eq
      exact hfi_ne hf_eq
    have hc_ne : c ≠ 0 := left_ne_zero_of_mul hcg_ne
    have hgi_ne : g i ≠ 0 := right_ne_zero_of_mul hcg_ne
    rw [hf_eq]
    field_simp [hlog2_ne, hhi_ne, hlam_ne, hc_ne, hgi_ne]
    ring

/-- Uniqueness of the KKT stationary solution (Appendix A, `main.tex:571–606`): any strictly
positive `(f, λ)` satisfying `∂L / ∂f_i = 0` for all `i` and `overallFPR h f = F` must equal
`(relaxedOptimalFPR F g h, relaxedOptimalMultiplier c F)`. -/
theorem kkt_unique_solution {k : ℕ} {c F : ℝ} {g h f : Fin k → ℝ} {lam : ℝ}
    (hc : 0 < c) (hF : 0 < F) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1)
    (hf : ∀ i, 0 < f i) (hlam : 0 < lam)
    (hbudget : overallFPR h f = F)
    (hstat : ∀ i,
      deriv (fun x ↦ relaxedLagrangian c F g h (Function.update f i x) lam) (f i) = 0) :
    lam = relaxedOptimalMultiplier c F ∧ f = relaxedOptimalFPR F g h := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfi : ∀ i, f i = c * g i / (lam * Real.log 2 * h i) := fun i ↦
    (kkt_stationarity_iff (hh i) (hf i) hlam).mp (hstat i)
  have hsum : overallFPR h f = c / (lam * Real.log 2) := by
    rw [overallFPR_eq_sum]
    have hterm : ∀ i : Fin k, h i * f i = (c / (lam * Real.log 2)) * g i := by
      intro i
      rw [hfi i]
      have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, hsumg, mul_one]
  have hlam_eq : lam = relaxedOptimalMultiplier c F := by
    have heq : c / (lam * Real.log 2) = F := hsum.symm.trans hbudget
    unfold relaxedOptimalMultiplier
    have hmul : c = F * (lam * Real.log 2) := (div_eq_iff (by positivity)).mp heq
    rw [eq_div_iff (by positivity)]
    linarith
  refine ⟨hlam_eq, ?_⟩
  funext i
  rw [hfi i, hlam_eq]
  unfold relaxedOptimalMultiplier relaxedOptimalFPR
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hF_ne : F ≠ 0 := ne_of_gt hF
  have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  field_simp

/-- Conversely, `(relaxedOptimalFPR F g h, relaxedOptimalMultiplier c F)` satisfies all KKT
stationarity equations and the FPR budget constraint. -/
theorem kkt_satisfied_by_relaxedOptimalFPR {k : ℕ} {c F : ℝ} {g h : Fin k → ℝ}
    (hc : 0 < c) (hF : 0 < F) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i)
    (hsumg : ∑ i : Fin k, g i = 1) :
    overallFPR h (relaxedOptimalFPR F g h) = F ∧
      ∀ i, deriv (fun x ↦ relaxedLagrangian c F g h
        (Function.update (relaxedOptimalFPR F g h) i x) (relaxedOptimalMultiplier c F))
        (relaxedOptimalFPR F g h i) = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [overallFPR_eq_sum]
    unfold relaxedOptimalFPR
    have hterm : ∀ i : Fin k, h i * (F * (g i / h i)) = F * g i := by
      intro i
      have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, hsumg, mul_one]
  · intro i
    have hfi : 0 < relaxedOptimalFPR F g h i := mul_pos hF (div_pos (hg i) (hh i))
    have hlam : 0 < relaxedOptimalMultiplier c F := div_pos hc (mul_pos hF hlog2)
    rw [kkt_stationarity_iff (hh i) hfi hlam]
    unfold relaxedOptimalFPR relaxedOptimalMultiplier
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hF_ne : F ≠ 0 := ne_of_gt hF
    have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
    field_simp

/-- Compiling counterexample to the literal intermediate Appendix A formulas
Eqs. `appendix:eq:lambda` and `appendix:eq:lambda_val` (`main.tex:587, 594`).
For `k = 2`, `c = 1`, `F = 1/2`, and uniform `g = h = (1/2, 1/2)`:
1. The true KKT multiplier `λ^* = 2 / ln 2` differs from the literal `F / (c ln 2) = 1 / (2 ln 2)`.
2. Evaluating `∂L / ∂f_i` at `(f^*, λ_lit)` is strictly nonzero.
3. Plugging the true multiplier `λ^*` into the literal formula `c ln(2) g_i λ / h_i` gives
   `f_lit = (2, 2)`, which violates both `f_i = F g_i / h_i = 1/2` and `overallFPR h f_lit = 1/2`.
-/
theorem appendix_eq_lambda_counterexample :
    let g : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let h : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let fStar := relaxedOptimalFPR (1 / 2) g h
    let lamStar := relaxedOptimalMultiplier 1 (1 / 2)
    let lamLit := literalAppendixLambdaVal 1 (1 / 2)
    (∀ i, 0 < g i) ∧ (∀ i, 0 < h i) ∧ (∑ i, g i = 1) ∧ (∑ i, h i = 1) ∧
    lamStar ≠ lamLit ∧
    (∀ i : Fin 2, deriv (fun x ↦ relaxedLagrangian 1 (1 / 2) g h
      (Function.update fStar i x) lamLit) (fStar i) ≠ 0) ∧
    (∀ i : Fin 2, literalAppendixFPR 1 g h lamStar i = 2) ∧
    overallFPR h (literalAppendixFPR 1 g h lamStar) ≠ 1 / 2 := by
  intro g h fStar lamStar lamLit
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hfStar_val : ∀ i : Fin 2, fStar i = 1 / 2 := by
    intro i
    simp only [fStar, relaxedOptimalFPR, g, h]
    norm_num
  have hlamStar_val : lamStar = 2 / Real.log 2 := by
    simp only [lamStar, relaxedOptimalMultiplier]
    field_simp
  have hlamLit_val : lamLit = 1 / (2 * Real.log 2) := by
    simp only [lamLit, literalAppendixLambdaVal]
    field_simp
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [g, Fin.sum_univ_two]; norm_num
  · simp only [h, Fin.sum_univ_two]; norm_num
  · rw [hlamStar_val, hlamLit_val]
    intro heq
    have : (2 : ℝ) * (2 * Real.log 2) = 1 * Real.log 2 := by
      have h1 := (div_eq_div_iff hlog2_ne (by positivity)).mp heq
      linarith
    linarith
  · intro i
    have hfi_ne : fStar i ≠ 0 := by rw [hfStar_val i]; norm_num
    rw [deriv_relaxedLagrangian_eq 1 (1 / 2) g h fStar lamLit i hfi_ne, hfStar_val i, hlamLit_val]
    simp only [g, h]
    have hval : -((1 / 2 : ℝ) * 1 / (1 / 2 * Real.log 2)) + 1 / (2 * Real.log 2) * (1 / 2) =
        -(3 / (4 * Real.log 2)) := by
      field_simp
      ring
    rw [hval]
    exact neg_ne_zero.mpr (by positivity)
  · intro i
    simp only [literalAppendixFPR, g, h, hlamStar_val]
    field_simp
  · rw [overallFPR_eq_sum]
    have hlit : ∀ i : Fin 2, literalAppendixFPR 1 g h lamStar i = 2 := by
      intro i
      simp only [literalAppendixFPR, g, h, hlamStar_val]
      field_simp
    simp only [hlit, h, Fin.sum_univ_two]
    norm_num

/-! ### Global Optimality of the Relaxed Solution (Section 3.3.1, Eq. `eq:relaxed`–`eq:fpr`) -/

/-- `overallFPR h (relaxedOptimalFPR F g h) = F` whenever `∀ i, h i ≠ 0` and `∑ i, g i = 1`. -/
theorem overallFPR_relaxedOptimalFPR {k : ℕ} {F : ℝ} {g h : Fin k → ℝ}
    (hh : ∀ i, h i ≠ 0) (hsumg : ∑ i : Fin k, g i = 1) :
    overallFPR h (relaxedOptimalFPR F g h) = F := by
  rw [overallFPR_eq_sum]
  unfold relaxedOptimalFPR
  have hterm : ∀ i : Fin k, h i * (F * (g i / h i)) = F * g i := fun i ↦ by
    have := hh i
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, hsumg, mul_one]

/-- `relaxedOptimalFPR F g h` is feasible for the relaxed problem Eq. `eq:relaxed`. -/
theorem relaxedOptimalFPR_feasible {k : ℕ} {F : ℝ} {g h : Fin k → ℝ}
    (hF : 0 < F) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1) :
    IsRelaxedFeasible h F (relaxedOptimalFPR F g h) := by
  refine ⟨fun i ↦ mul_pos hF (div_pos (hg i) (hh i)), ?_⟩
  rw [overallFPR_relaxedOptimalFPR (fun i ↦ ne_of_gt (hh i)) hsumg]

/-- Global optimality of `relaxedOptimalFPR F g h` for the relaxed optimization problem
Eq. `eq:relaxed` (`main.tex:339–356`): every relaxed-feasible `f` uses at least as much
backup Bloom filter space. -/
theorem backupSpace_relaxedOptimalFPR_le {k : ℕ} {S_size c F : ℝ} {g h f : Fin k → ℝ}
    (hS : 0 ≤ S_size) (hc : 0 < c) (hF : 0 < F)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1)
    (hf : IsRelaxedFeasible h F f) :
    backupSpace S_size c g (relaxedOptimalFPR F g h) ≤ backupSpace S_size c g f := by
  rw [backupSpace_eq_mul_sum_log, backupSpace_eq_mul_sum_log]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 ≤ S_size * c / Real.log 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  have hdiff :
      (∑ i : Fin k, g i * Real.log (1 / f i)) -
        ∑ i : Fin k, g i * Real.log (1 / relaxedOptimalFPR F g h i) =
      ∑ i : Fin k, -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi : 0 < f i := hf.pos i
    have hfstar : 0 < relaxedOptimalFPR F g h i := mul_pos hF (div_pos (hg i) (hh i))
    rw [one_div, Real.log_inv, one_div, Real.log_inv,
      Real.log_div (ne_of_gt hfi) (ne_of_gt hfstar)]
    ring
  have hbound : 0 ≤ ∑ i : Fin k, -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) := by
    have hterm : ∀ i : Fin k,
        g i - h i * f i / F ≤ -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) := by
      intro i
      have hfi : 0 < f i := hf.pos i
      have hfstar : 0 < relaxedOptimalFPR F g h i := mul_pos hF (div_pos (hg i) (hh i))
      have hle := Real.log_le_sub_one_of_pos (div_pos hfi hfstar)
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hg i))
      have hcancel : g i * (f i / relaxedOptimalFPR F g h i - 1) = h i * f i / F - g i := by
        unfold relaxedOptimalFPR
        have hF_ne : F ≠ 0 := ne_of_gt hF
        have hgi_ne : g i ≠ 0 := ne_of_gt (hg i)
        have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
        field_simp
      rw [hcancel] at hmul
      linarith
    calc
      0 ≤ 1 - overallFPR h f / F := by
        have : overallFPR h f / F ≤ 1 := (div_le_one hF).mpr hf.fpr_le
        linarith
      _ = ∑ i : Fin k, (g i - h i * f i / F) := by
        rw [Finset.sum_sub_distrib, hsumg, ← Finset.sum_div, ← overallFPR_eq_sum]
      _ ≤ ∑ i : Fin k, -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
  linarith

/-- Strict uniqueness of the global minimizer of Eq. `eq:relaxed`: when `|S| > 0` and `c > 0`,
a relaxed-feasible `f` achieves the optimal backup space if and only if
`f = relaxedOptimalFPR F g h`. -/
theorem backupSpace_relaxedOptimalFPR_eq_iff {k : ℕ} {S_size c F : ℝ} {g h f : Fin k → ℝ}
    (hS : 0 < S_size) (hc : 0 < c) (hF : 0 < F)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1)
    (hf : IsRelaxedFeasible h F f) :
    backupSpace S_size c g f = backupSpace S_size c g (relaxedOptimalFPR F g h) ↔
      f = relaxedOptimalFPR F g h := by
  constructor
  · intro heq
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcoeff : 0 < S_size * c / Real.log 2 := by positivity
    rw [backupSpace_eq_mul_sum_log, backupSpace_eq_mul_sum_log] at heq
    have hsum_eq : ∑ i : Fin k, g i * Real.log (1 / f i) =
        ∑ i : Fin k, g i * Real.log (1 / relaxedOptimalFPR F g h i) :=
      mul_left_cancel₀ (ne_of_gt hcoeff) heq
    by_contra hne
    have hex : ∃ j : Fin k, f j ≠ relaxedOptimalFPR F g h j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hjne⟩ := hex
    have hle_all : ∀ i : Fin k,
        g i - h i * f i / F ≤ -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) := by
      intro i
      have hfi : 0 < f i := hf.pos i
      have hfstar : 0 < relaxedOptimalFPR F g h i := mul_pos hF (div_pos (hg i) (hh i))
      have hle := Real.log_le_sub_one_of_pos (div_pos hfi hfstar)
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hg i))
      have hcancel : g i * (f i / relaxedOptimalFPR F g h i - 1) = h i * f i / F - g i := by
        unfold relaxedOptimalFPR
        have hF_ne : F ≠ 0 := ne_of_gt hF
        have hgi_ne : g i ≠ 0 := ne_of_gt (hg i)
        have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
        field_simp
      rw [hcancel] at hmul
      linarith
    have hlt_j :
        g j - h j * f j / F < -(g j * Real.log (f j / relaxedOptimalFPR F g h j)) := by
      have hfj : 0 < f j := hf.pos j
      have hfstar : 0 < relaxedOptimalFPR F g h j := mul_pos hF (div_pos (hg j) (hh j))
      have hratio_ne : f j / relaxedOptimalFPR F g h j ≠ 1 := by
        intro h1
        exact hjne ((div_eq_one_iff_eq (ne_of_gt hfstar)).mp h1)
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hfj hfstar) hratio_ne
      have hmul := mul_lt_mul_of_pos_left hlt (hg j)
      have hcancel : g j * (f j / relaxedOptimalFPR F g h j - 1) = h j * f j / F - g j := by
        unfold relaxedOptimalFPR
        have hF_ne : F ≠ 0 := ne_of_gt hF
        have hgj_ne : g j ≠ 0 := ne_of_gt (hg j)
        have hhj_ne : h j ≠ 0 := ne_of_gt (hh j)
        field_simp
      rw [hcancel] at hmul
      linarith
    have hstrict :
        0 < ∑ i : Fin k, -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) := by
      calc
        0 ≤ 1 - overallFPR h f / F := by
          have : overallFPR h f / F ≤ 1 := (div_le_one hF).mpr hf.fpr_le
          linarith
        _ = ∑ i : Fin k, (g i - h i * f i / F) := by
          rw [Finset.sum_sub_distrib, hsumg, ← Finset.sum_div, ← overallFPR_eq_sum]
        _ < ∑ i : Fin k, -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) :=
          Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨j, Finset.mem_univ j, hlt_j⟩
    have hdiff :
        (∑ i : Fin k, g i * Real.log (1 / f i)) -
          ∑ i : Fin k, g i * Real.log (1 / relaxedOptimalFPR F g h i) =
        ∑ i : Fin k, -(g i * Real.log (f i / relaxedOptimalFPR F g h i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi : 0 < f i := hf.pos i
      have hfstar : 0 < relaxedOptimalFPR F g h i := mul_pos hF (div_pos (hg i) (hh i))
      rw [one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_div (ne_of_gt hfi) (ne_of_gt hfstar)]
      ring
    linarith
  · intro heq
    rw [heq]

/-- When all relaxed optimal FPRs satisfy `F · (g_i / h_i) ≤ 1`, the relaxed solution is feasible
and globally optimal for the general constrained problem Eq. `eq:general`–`eq:cons_2`
(`main.tex:441–442`). -/
theorem relaxedOptimalFPR_general_optimal_of_le_one {k : ℕ} {S_size c F : ℝ} {g h : Fin k → ℝ}
    (hS : 0 ≤ S_size) (hc : 0 < c) (hF : 0 < F)
    (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1)
    (hle1 : ∀ i, relaxedOptimalFPR F g h i ≤ 1) :
    IsGeneralFeasible h F (relaxedOptimalFPR F g h) ∧
      ∀ f : Fin k → ℝ, IsGeneralFeasible h F f →
        backupSpace S_size c g (relaxedOptimalFPR F g h) ≤ backupSpace S_size c g f := by
  have hrel := relaxedOptimalFPR_feasible hF hg hh hsumg
  refine ⟨⟨hrel.pos, hle1, hrel.fpr_le⟩, fun f hf ↦ ?_⟩
  exact backupSpace_relaxedOptimalFPR_le hS hc hF hg hh hsumg hf.toRelaxed

/-! ### KL Divergence Space and Space-Savings Formulas (Eqs. `eq:div`–`eq:div_save`) -/

/-- Rearrangement of the backup Bloom filter space at `f_i = F · g_i / h_i` in terms of KL
divergence (Eq. `eq:div`, `main.tex:371–373`):
`backupSpace |S| c g (relaxedOptimalFPR F g h) = c · (|S| · log₂(1 / F) - |S| · D_KL(ĝ, ĥ))`.
-/
theorem backupSpace_relaxedOptimalFPR_eq {k : ℕ} {S_size c F : ℝ} {g h : Fin k → ℝ}
    (hF : 0 < F) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1) :
    backupSpace S_size c g (relaxedOptimalFPR F g h) =
      c * (S_size * Real.logb 2 (1 / F) - S_size * klDivBits g h) := by
  rw [backupSpace_eq_sum, klDivBits_eq_sum]
  unfold relaxedOptimalFPR
  have hterm : ∀ i : Fin k,
      S_size * g i * (c * Real.logb 2 (1 / (F * (g i / h i)))) =
        c * S_size * Real.logb 2 (1 / F) * g i - c * S_size * (g i * Real.logb 2 (g i / h i)) := by
    intro i
    have hF_ne : F ≠ 0 := ne_of_gt hF
    have hgi_ne : g i ≠ 0 := ne_of_gt (hg i)
    have hhi_ne : h i ≠ 0 := ne_of_gt (hh i)
    have hdiv : 1 / (F * (g i / h i)) = (1 / F) / (g i / h i) := by field_simp
    rw [hdiv, Real.logb_div (by positivity) (by positivity)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumg, mul_one]
  ring

/-- Total space of the relaxed PLBF solution including model size
(Eq. `eq:space_used_1`, `main.tex:386`). -/
theorem totalSpace_relaxedOptimalFPR_eq {k : ℕ} {S_size c modelSize F : ℝ} {g h : Fin k → ℝ}
    (hF : 0 < F) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1) :
    totalSpace S_size c modelSize g (relaxedOptimalFPR F g h) =
      c * (S_size * Real.logb 2 (1 / F) - S_size * klDivBits g h) + modelSize := by
  rw [totalSpace_eq_add, backupSpace_relaxedOptimalFPR_eq hF hg hh hsumg]

/-- Space saved by the relaxed PLBF solution compared to a baseline Bloom filter of size
`c · |S| · log₂(1 / F)` (Eq. `eq:div_save`, `main.tex:398`):
`baselineBloomSpace - totalSpace = c · (|S| · D_KL(ĝ, ĥ)) - modelSize`. -/
theorem spaceSaved_relaxedOptimalFPR_eq {k : ℕ} {S_size c modelSize F : ℝ} {g h : Fin k → ℝ}
    (hF : 0 < F) (hg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) (hsumg : ∑ i : Fin k, g i = 1) :
    baselineBloomSpace S_size c F - totalSpace S_size c modelSize g (relaxedOptimalFPR F g h) =
      c * (S_size * klDivBits g h) - modelSize := by
  rw [baselineBloomSpace_eq_mul, totalSpace_relaxedOptimalFPR_eq hF hg hh hsumg]
  ring

/-- Minimizing the relaxed backup-filter space over threshold partitions is equivalent to
maximizing the KL divergence `klDivBits g h` (`main.tex:411–412`). -/
theorem relaxedSpace_le_iff_klDivBits_ge {k₁ k₂ : ℕ} {S_size c F : ℝ}
    {g₁ h₁ : Fin k₁ → ℝ} {g₂ h₂ : Fin k₂ → ℝ}
    (hS : 0 < S_size) (hc : 0 < c) (hF : 0 < F)
    (hg₁ : ∀ i, 0 < g₁ i) (hh₁ : ∀ i, 0 < h₁ i) (hsumg₁ : ∑ i, g₁ i = 1)
    (hg₂ : ∀ i, 0 < g₂ i) (hh₂ : ∀ i, 0 < h₂ i) (hsumg₂ : ∑ i, g₂ i = 1) :
    backupSpace S_size c g₁ (relaxedOptimalFPR F g₁ h₁) ≤
      backupSpace S_size c g₂ (relaxedOptimalFPR F g₂ h₂) ↔
      klDivBits g₂ h₂ ≤ klDivBits g₁ h₁ := by
  rw [backupSpace_relaxedOptimalFPR_eq hF hg₁ hh₁ hsumg₁,
    backupSpace_relaxedOptimalFPR_eq hF hg₂ hh₂ hsumg₂]
  have hpos : 0 < c * S_size := mul_pos hc hS
  constructor
  · intro hle
    have : c * S_size * klDivBits g₂ h₂ ≤ c * S_size * klDivBits g₁ h₁ := by linarith
    exact le_of_mul_le_mul_left this hpos
  · intro hkl
    have : c * S_size * klDivBits g₂ h₂ ≤ c * S_size * klDivBits g₁ h₁ :=
      mul_le_mul_of_nonneg_left hkl (le_of_lt hpos)
    linarith

end Papers.arxiv_2006_03176
