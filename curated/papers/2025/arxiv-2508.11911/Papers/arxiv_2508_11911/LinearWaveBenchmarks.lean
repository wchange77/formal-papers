module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Wei Guo, Qi Tang, Xinghui
   Zhong, "Reduced-Order Modeling of Hamiltonian Dynamics Based on Symplectic Neural Networks",
   arXiv:2508.11911, https://arxiv.org/abs/2508.11911, DOI: https://doi.org/10.1137/25m1791238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient

/-!
# Linear and Parametric Wave Benchmark PDEs, Discretizations, and Discrete Hamiltonians

Formalization of Section 5 (`\label{sec:results}`, lines 1450–1455, 1463–1466; Example 5.1
`\label{ex:linear-wave}`, lines 1475–1653; and Example 5.2 `\label{ex:param-linear}`, lines
1655–1810) of Yongsheng Chen, Wei Guo, Qi Tang, and Xinghui Zhong, *Reduced-Order Modeling of
Hamiltonian Dynamics Based on Symplectic Neural Networks* (`arXiv:2508.11911`,
`ex_article.tex`) under standard Lean axioms.

## Main declarations

- **Snapshot MSE & ELU activation**: `Papers.arxiv_2508_11911.snapshotMSE`,
  `Papers.arxiv_2508_11911.snapshotMSE_nonneg`, `Papers.arxiv_2508_11911.snapshotMSE_comm`,
  `Papers.arxiv_2508_11911.snapshotMSE_eq_zero_iff`, `Papers.arxiv_2508_11911.eluActivation`,
  `Papers.arxiv_2508_11911.continuous_eluActivation`,
  `Papers.arxiv_2508_11911.differentiableAt_zero_eluActivation_iff`,
  `Papers.arxiv_2508_11911.contDiff_one_eluActivation_iff`,
  `Papers.arxiv_2508_11911.not_contDiffAt_two_eluActivation_one`.
- **1D linear wave**: `Papers.arxiv_2508_11911.cubicSplineH`,
  `Papers.arxiv_2508_11911.cubicSplineAbs`,
  `Papers.arxiv_2508_11911.contDiff_two_cubicSplineAbs`,
  `Papers.arxiv_2508_11911.waveInitProfile`, `Papers.arxiv_2508_11911.waveTravelingSol`,
  `Papers.arxiv_2508_11911.deriv_time_two_waveTravelingSol`,
  `Papers.arxiv_2508_11911.not_forall_waveTravelingSol_boundary_eq_zero`,
  `Papers.arxiv_2508_11911.waveContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.waveContinuousHamiltonian_conserved`,
  `Papers.arxiv_2508_11911.standingWave_solves_linearWave`,
  `Papers.arxiv_2508_11911.dirichletLaplacianMatrix`,
  `Papers.arxiv_2508_11911.printedWaveMatrixL`,
  `Papers.arxiv_2508_11911.printedWaveDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.not_forall_poissonMatrix_mul_printedWaveMatrixL`,
  `Papers.arxiv_2508_11911.gradient_printedWaveDiscreteHamiltonian_two_ne`,
  `Papers.arxiv_2508_11911.repairedWaveMatrixL`,
  `Papers.arxiv_2508_11911.repairedWaveDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.poissonMatrix_gradient_repairedWaveDiscreteHamiltonian`.
- **Parametric 1D linear wave**: `Papers.arxiv_2508_11911.parametricWaveSpeed`,
  `Papers.arxiv_2508_11911.parametricWaveInitProfile`,
  `Papers.arxiv_2508_11911.parametricWaveContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.hasDerivAt_parametricWaveContinuousHamiltonian_zero`,
  `Papers.arxiv_2508_11911.parametricWaveDiscreteHamiltonian`,
  `Papers.arxiv_2508_11911.poissonMatrix_gradient_parametricWaveDiscreteHamiltonian`.

## Source correspondence

- Lines 1450–1455, 1463–1466: `Papers.arxiv_2508_11911.snapshotMSE`,
  `Papers.arxiv_2508_11911.eluActivation`.
- Lines 1475–1541:
  `Papers.arxiv_2508_11911.cubicSplineH`, `Papers.arxiv_2508_11911.waveInitProfile`,
  `Papers.arxiv_2508_11911.waveTravelingSol`,
  `Papers.arxiv_2508_11911.waveContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.dirichletLaplacianMatrix`,
  `Papers.arxiv_2508_11911.repairedWaveDiscreteHamiltonian`.
- Lines 1655–1711: `Papers.arxiv_2508_11911.parametricWaveSpeed`,
  `Papers.arxiv_2508_11911.parametricWaveInitProfile`,
  `Papers.arxiv_2508_11911.parametricWaveContinuousHamiltonian`,
  `Papers.arxiv_2508_11911.parametricWaveDiscreteHamiltonian`.

## Formalization Notes

- **Traveling-wave reflection (lines 1481, 1498–1501)**: `u^0(x - ω t)` vanishes at `x = 0, 1` at
  `t = 0` for `(a₀, x₀) ∈ [7, 9] × [-0.2, 0.2]`, whereas at `a₀ = 8, x₀ = 0, ω = 0.1, t = 5` it
  evaluates to `u(1, 5) = 1 ≠ 0` (`Papers.arxiv_2508_11911.waveTravelingSol_one_five_eq_one`).
- **Discrete linear wave block order & boundary stiffness (lines 1517–1529 & 1699–1711)**:
  `L = diag(I_N, κ D_{xx})` yields `J_{2N} L (q, p) = (κ D_{xx} p, -q)`, and the printed discrete
  Hamiltonian sum halves the boundary stiffness coefficients (`3 / 2 ≠ 2` at `N = 2, κ = 1, Δx = 1`;
  `Papers.arxiv_2508_11911.gradient_printedWaveDiscreteHamiltonian_two_ne`).
-/

public section

namespace Papers.arxiv_2508_11911

open Dynamics Filter Function InnerProductSpace Matrix MeasureTheory Metric Set
open scoped Gradient Interval RealInnerProductSpace Topology

/-! ### Snapshot reconstruction MSE and ELU activation regularity -/

section SnapshotMSEAndELU
/-- Mean squared reconstruction error `(1 / (N + 1)) * ∑_{i=0}^N ‖x_i - xHat_i‖^2`. -/
noncomputable def snapshotMSE {d : ℕ} (N : ℕ) (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    ℝ := (1 / ((N : ℝ) + 1)) * ∑ i : Fin (N + 1), ‖x i - xHat i‖ ^ 2
theorem snapshotMSE_def {d : ℕ} (N : ℕ) (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    snapshotMSE N x xHat = (1 / ((N : ℝ) + 1)) * ∑ i : Fin (N + 1), ‖x i - xHat i‖ ^ 2 := by rfl
@[simp, grind =] theorem snapshotMSE_zero {d : ℕ} (x xHat : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    snapshotMSE 0 x xHat = ‖x 0 - xHat 0‖ ^ 2 := by simp [snapshotMSE_def]
/-- `snapshotMSE` is nonnegative for all snapshot sequences `x` and `xHat`. -/
theorem snapshotMSE_nonneg {d : ℕ} (N : ℕ) (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ snapshotMSE N x xHat := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp, grind =] theorem snapshotMSE_self {d : ℕ} (N : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) : snapshotMSE N x x = 0 := by
  simp [snapshotMSE_def]
/-- Symmetry `snapshotMSE N x xHat = snapshotMSE N xHat x` of snapshot reconstruction MSE. -/
theorem snapshotMSE_comm {d : ℕ} (N : ℕ) (x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) :
    snapshotMSE N x xHat = snapshotMSE N xHat x := by
  rw [snapshotMSE_def, snapshotMSE_def]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev])
/-- `snapshotMSE N x xHat` vanishes if and only if `x = xHat`. -/
@[simp, grind =] theorem snapshotMSE_eq_zero_iff {d : ℕ} {N : ℕ}
    {x xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} : snapshotMSE N x xHat = 0 ↔ x = xHat := by
  rw [snapshotMSE_def, mul_eq_zero, or_iff_right (one_div_ne_zero (by positivity)),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))),
    fun h i _ ↦ by rw [h, sub_self, norm_zero, sq, mul_zero]⟩
private lemma hasDerivAt_of_Iic_of_Ici {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hL : HasDerivWithinAt f f' (Iic x₀) x₀) (hR : HasDerivWithinAt f f' (Ici x₀) x₀) :
    HasDerivAt f f' x₀ := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x₀)]; exact hL.union hR
/-- Exponential Linear Unit: `s ↦ s` for `0 ≤ s` and `s ↦ α * (exp s - 1)` for `s < 0`. -/
noncomputable def eluActivation (α s : ℝ) : ℝ := if 0 ≤ s then s else α * (Real.exp s - 1)
theorem eluActivation_def (α s : ℝ) :
    eluActivation α s = if 0 ≤ s then s else α * (Real.exp s - 1) := by rfl
theorem eluActivation_of_nonneg {α s : ℝ} (hs : 0 ≤ s) : eluActivation α s = s := by
  simp [eluActivation_def, hs]
theorem eluActivation_of_neg {α s : ℝ} (hs : s < 0) : eluActivation α s = α * (Real.exp s - 1) := by
  simp [eluActivation_def, not_le.mpr hs]
@[simp, grind =] theorem eluActivation_zero (α : ℝ) : eluActivation α 0 = 0 := by
  simp [eluActivation_def]
private lemma eqOn_eluActivation_Iic (α : ℝ) :
    Set.EqOn (eluActivation α) (fun s ↦ α * (Real.exp s - 1)) (Iic 0) := fun s hs ↦ by
  rcases lt_or_eq_of_le hs with hlt | rfl <;> [exact eluActivation_of_neg hlt; simp]
/-- `eluActivation α` is continuous on `ℝ` for every parameter `α : ℝ`. -/
theorem continuous_eluActivation (α : ℝ) : Continuous (eluActivation α) :=
  continuous_if_le continuous_const continuous_id continuousOn_id (by fun_prop)
    (fun s hs ↦ by subst hs; simp)
private lemma hasDerivWithinAt_eluActivation_Iic (α : ℝ) :
    HasDerivWithinAt (eluActivation α) α (Iic 0) 0 := by
  have hbase : HasDerivAt (fun s ↦ α * (Real.exp s - 1)) α 0 := by
    simpa [Real.exp_zero] using ((Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)).const_mul α
  exact hbase.hasDerivWithinAt.congr (eqOn_eluActivation_Iic α) (by simp)
private lemma hasDerivWithinAt_eluActivation_Ici (α : ℝ) :
    HasDerivWithinAt (eluActivation α) 1 (Ici 0) 0 :=
  (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hs ↦ eluActivation_of_nonneg hs) (by simp)
/-- `eluActivation α` is differentiable at `0` if and only if `α = 1`. -/
theorem differentiableAt_zero_eluActivation_iff {α : ℝ} :
    DifferentiableAt ℝ (eluActivation α) 0 ↔ α = 1 := by
  refine ⟨fun hd ↦ ?_, fun hα ↦ hα ▸ (hasDerivAt_of_Iic_of_Ici
    (hasDerivWithinAt_eluActivation_Iic 1)
    (hasDerivWithinAt_eluActivation_Ici 1)).differentiableAt⟩
  linarith [(hasDerivWithinAt_eluActivation_Iic α).derivWithin (uniqueDiffWithinAt_Iic 0),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),
    (hasDerivWithinAt_eluActivation_Ici α).derivWithin (uniqueDiffWithinAt_Ici 0),
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
private lemma hasDerivAt_eluActivation_one (s : ℝ) :
    HasDerivAt (eluActivation 1) (if 0 ≤ s then 1 else Real.exp s) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · simp only [not_le.mpr hlt, ↓reduceIte]
    refine (((Real.hasDerivAt_exp s).sub (hasDerivAt_const s 1)).const_mul 1
      |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu using eluActivation_of_neg hu
  · simp only [le_refl, ↓reduceIte]
    exact hasDerivAt_of_Iic_of_Ici (hasDerivWithinAt_eluActivation_Iic 1)
      (hasDerivWithinAt_eluActivation_Ici 1)
  · simp only [hgt.le, ↓reduceIte]
    refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u hu using eluActivation_of_nonneg hu.le
/-- `eluActivation α` is `C¹` on `ℝ` if and only if `α = 1`. -/
theorem contDiff_one_eluActivation_iff {α : ℝ} : ContDiff ℝ 1 (eluActivation α) ↔ α = 1 := by
  refine ⟨fun h ↦ differentiableAt_zero_eluActivation_iff.mp
    ((h.differentiable one_ne_zero) 0), fun hα ↦ ?_⟩
  subst hα; rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_eluActivation_one s).differentiableAt, ?_⟩
  rw [show deriv (eluActivation 1) = fun s ↦ if 0 ≤ s then 1 else Real.exp s from
    funext fun s ↦ (hasDerivAt_eluActivation_one s).deriv]
  exact continuous_if_le continuous_const continuous_id continuousOn_const
    Real.continuous_exp.continuousOn fun s hs ↦ by subst hs; simp
/-- At `α = 1`, `eluActivation 1` fails to be `C²` at `0` because its second derivative jumps from
`1` on `(-∞, 0)` to `0` on `(0, ∞)`. -/
theorem not_contDiffAt_two_eluActivation_one : ¬ ContDiffAt ℝ 2 (eluActivation 1) 0 := by
  intro h2
  have hd1 : DifferentiableAt ℝ (deriv (eluActivation 1)) 0 :=
    (h2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hderiv : deriv (eluActivation 1) = fun s ↦ if 0 ≤ s then 1 else Real.exp s :=
    funext fun s ↦ (hasDerivAt_eluActivation_one s).deriv
  have hR : HasDerivWithinAt (deriv (eluActivation 1)) 0 (Ici 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ by rw [hderiv]; simp [mem_Ici.mp hs]) (by rw [hderiv]; simp)
  have hL : HasDerivWithinAt (deriv (eluActivation 1)) 1 (Iic 0) 0 :=
    (by simpa using Real.hasDerivAt_exp 0 : HasDerivAt Real.exp 1 0).hasDerivWithinAt.congr
      (fun s hs ↦ by
        rw [hderiv]
        rcases lt_or_eq_of_le (mem_Iic.mp hs) with hlt | rfl
        · simp [not_le.mpr hlt]
        · simp)
      (by rw [hderiv]; simp)
  linarith [hR.derivWithin (uniqueDiffWithinAt_Ici 0),
    hd1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
    hL.derivWithin (uniqueDiffWithinAt_Iic 0),
    hd1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
end SnapshotMSEAndELU

/-! ### Cubic B-spline initial profile, traveling wave, and continuous linear wave energy -/

section ContinuousLinearWave
/-- Compactly supported cubic B-spline profile `h(s)` on `[0, ∞)`. -/
noncomputable def cubicSplineH (s : ℝ) : ℝ :=
  if s ≤ 1 then 1 - (3 / 2) * s ^ 2 + (3 / 4) * s ^ 3
  else if s ≤ 2 then (1 / 4) * (2 - s) ^ 3 else 0
theorem cubicSplineH_def (s : ℝ) :
    cubicSplineH s = if s ≤ 1 then 1 - (3 / 2) * s ^ 2 + (3 / 4) * s ^ 3
      else if s ≤ 2 then (1 / 4) * (2 - s) ^ 3 else 0 := by rfl
@[simp, grind =] theorem cubicSplineH_zero : cubicSplineH 0 = 1 := by norm_num [cubicSplineH_def]
@[simp, grind =] theorem cubicSplineH_one : cubicSplineH 1 = 1 / 4 := by norm_num [cubicSplineH_def]
@[simp, grind =] theorem cubicSplineH_two : cubicSplineH 2 = 0 := by norm_num [cubicSplineH_def]
/-- `cubicSplineH s` vanishes identically for `2 ≤ s`. -/
theorem cubicSplineH_of_two_le {s : ℝ} (hs : 2 ≤ s) : cubicSplineH s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · exact cubicSplineH_two
  · simp [cubicSplineH_def, show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith]
/-- Even radial extension `u ↦ cubicSplineH |u|` on `ℝ` (centered cubic B-spline). -/
noncomputable def cubicSplineAbs (u : ℝ) : ℝ := cubicSplineH |u|
theorem cubicSplineAbs_def (u : ℝ) : cubicSplineAbs u = cubicSplineH |u| := by rfl
@[simp, grind =] theorem cubicSplineAbs_zero : cubicSplineAbs 0 = 1 := by simp [cubicSplineAbs_def]
@[simp, grind =] theorem cubicSplineAbs_neg (u : ℝ) :
    cubicSplineAbs (-u) = cubicSplineAbs u := by simp [cubicSplineAbs_def]
private lemma hasDerivAt_max_zero_pow {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max 0 u) ^ n) ((n : ℝ) * (max 0 t) ^ (n - 1)) t := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [max_eq_left hlt.le, zero_pow hn1, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu using by rw [max_eq_left hu.le, zero_pow hn0]
  · rw [max_self, zero_pow hn1, mul_zero]
    have hL : HasDerivWithinAt (fun u : ℝ ↦ (max 0 u) ^ n) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun u hu ↦ by rw [max_eq_left hu, zero_pow hn0]) (by rw [max_self, zero_pow hn0])
    have hR : HasDerivWithinAt (fun u : ℝ ↦ (max 0 u) ^ n) 0 (Ici 0) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).fun_pow n).congr_deriv
        (by simp [zero_pow hn1])).hasDerivWithinAt.congr
        (fun u hu ↦ by simp [max_eq_right hu]) (by simp)
    exact hasDerivAt_of_Iic_of_Ici hL hR
  · rw [max_eq_right hgt.le]
    refine (((hasDerivAt_id' t).fun_pow n).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u hu using by simp [max_eq_right hu.le]
private lemma contDiff_two_max_zero_cube : ContDiff ℝ 2 (fun u : ℝ ↦ (max 0 u) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  have hd1 := fun t ↦ hasDerivAt_max_zero_pow (n := 3) (by omega) t
  refine ⟨fun t ↦ (hd1 t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun u : ℝ ↦ (max 0 u) ^ 3) = fun t ↦ 3 * (max 0 t) ^ 2 from
    funext fun t ↦ by simpa using (hd1 t).deriv, contDiff_one_iff_deriv]
  have hd2 : ∀ t, HasDerivAt (fun u : ℝ ↦ 3 * (max 0 u) ^ 2) (6 * max 0 t) t := fun t ↦
    ((hasDerivAt_max_zero_pow (n := 2) (by omega) t).const_mul 3).congr_deriv (by norm_num; ring)
  refine ⟨fun t ↦ (hd2 t).differentiableAt, ?_⟩
  rw [show deriv (fun u : ℝ ↦ 3 * (max 0 u) ^ 2) = fun t ↦ 6 * max 0 t from
    funext fun t ↦ (hd2 t).deriv]
  exact continuous_const.mul (continuous_const.max continuous_id)
private lemma cubicSplineAbs_eq_truncated_power_sum (u : ℝ) :
    cubicSplineAbs u = (1 / 4) * ((max 0 (u + 2)) ^ 3 - 4 * (max 0 (u + 1)) ^ 3 +
      6 * (max 0 u) ^ 3 - 4 * (max 0 (u - 1)) ^ 3 + (max 0 (u - 2)) ^ 3) := by
  rw [cubicSplineAbs_def, cubicSplineH_def]
  rcases lt_or_ge u (-2) with h1 | h1
  · simp only [show ¬ |u| ≤ 1 by rw [abs_of_neg (by linarith)]; linarith,
      show ¬ |u| ≤ 2 by rw [abs_of_neg (by linarith)]; linarith, ↓reduceIte]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rcases lt_or_ge u (-1) with h2 | h2
    · simp only [show ¬ |u| ≤ 1 by rw [abs_of_neg (by linarith)]; linarith,
        show |u| ≤ 2 by rw [abs_of_neg (by linarith)]; linarith, ↓reduceIte]
      rw [abs_of_neg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rcases le_or_gt u 0 with h3 | h3
      · simp only [show |u| ≤ 1 by rw [abs_of_nonpos h3]; linarith, ↓reduceIte]
        rw [abs_of_nonpos h3, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left h3, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      · rcases le_or_gt u 1 with h4 | h4
        · simp only [show |u| ≤ 1 by rw [abs_of_pos h3]; exact h4, ↓reduceIte]
          rw [abs_of_pos h3, max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right h3.le, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rcases le_or_gt u 2 with h5 | h5
          · simp only [show ¬ |u| ≤ 1 by rw [abs_of_pos h3]; linarith,
              show |u| ≤ 2 by rw [abs_of_pos h3]; exact h5, ↓reduceIte]
            rw [abs_of_pos h3, max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_right h3.le, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · simp only [show ¬ |u| ≤ 1 by rw [abs_of_pos h3]; linarith,
              show ¬ |u| ≤ 2 by rw [abs_of_pos h3]; linarith, ↓reduceIte]
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_right h3.le, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
/-- The symmetric cubic B-spline `cubicSplineAbs` (`u ↦ cubicSplineH |u|`) is `C²` on `ℝ`. -/
theorem contDiff_two_cubicSplineAbs : ContDiff ℝ 2 cubicSplineAbs := by
  rw [funext cubicSplineAbs_eq_truncated_power_sum]
  have hp : ∀ c : ℝ, ContDiff ℝ 2 (fun u : ℝ ↦ (max 0 (u + c)) ^ 3) :=
    fun c ↦ contDiff_two_max_zero_cube.comp (contDiff_id.add contDiff_const)
  have hm : ∀ c : ℝ, ContDiff ℝ 2 (fun u : ℝ ↦ (max 0 (u - c)) ^ 3) :=
    fun c ↦ contDiff_two_max_zero_cube.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul (((((hp 2).sub (contDiff_const.mul (hp 1))).add
    (contDiff_const.mul contDiff_two_max_zero_cube)).sub (contDiff_const.mul (hm 1))).add (hm 2))
/-- Initial displacement profile `u^0(x) = cubicSplineH (a₀ * |x - 1/2 - x₀|)`. -/
noncomputable def waveInitProfile (a₀ x₀ x : ℝ) : ℝ := cubicSplineH (a₀ * |x - 1 / 2 - x₀|)
theorem waveInitProfile_def (a₀ x₀ x : ℝ) :
    waveInitProfile a₀ x₀ x = cubicSplineH (a₀ * |x - 1 / 2 - x₀|) := by rfl
/-- For `0 ≤ a₀`, `waveInitProfile a₀ x₀` equals `x ↦ cubicSplineAbs (a₀ * (x - 1/2 - x₀))`. -/
theorem waveInitProfile_eq_cubicSplineAbs {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (x₀ x : ℝ) :
    waveInitProfile a₀ x₀ x = cubicSplineAbs (a₀ * (x - 1 / 2 - x₀)) := by
  rw [waveInitProfile_def, cubicSplineAbs_def, abs_mul, abs_of_nonneg ha₀]
/-- For `0 ≤ a₀`, `waveInitProfile a₀ x₀` is globally `C²` on `ℝ`. -/
theorem contDiff_two_waveInitProfile {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (x₀ : ℝ) :
    ContDiff ℝ 2 (waveInitProfile a₀ x₀) := by
  rw [funext (waveInitProfile_eq_cubicSplineAbs ha₀ x₀)]
  exact contDiff_two_cubicSplineAbs.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const))
/-- Unreflected traveling-wave profile `u(x, t) = waveInitProfile a₀ x₀ (x - ω * t)`. -/
noncomputable def waveTravelingSol (a₀ x₀ ω x t : ℝ) : ℝ := waveInitProfile a₀ x₀ (x - ω * t)
theorem waveTravelingSol_def (a₀ x₀ ω x t : ℝ) :
    waveTravelingSol a₀ x₀ ω x t = waveInitProfile a₀ x₀ (x - ω * t) := by rfl
@[simp, grind =] theorem waveTravelingSol_zero (a₀ x₀ ω x : ℝ) :
    waveTravelingSol a₀ x₀ ω x 0 = waveInitProfile a₀ x₀ x := by simp [waveTravelingSol_def]
private lemma hasDerivAt_time_waveTravelingSol {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (x₀ ω x t : ℝ) :
    HasDerivAt (fun s ↦ waveTravelingSol a₀ x₀ ω x s)
      (-ω * deriv (waveInitProfile a₀ x₀) (x - ω * t)) t := by
  have hf := ((contDiff_two_waveInitProfile ha₀ x₀).differentiable (by decide)
    (x - ω * t)).hasDerivAt
  have hinner : HasDerivAt (fun s : ℝ ↦ x - ω * s) (-ω) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul ω)
  have hc := hf.comp t hinner; rw [Function.comp_def] at hc; exact hc.congr_deriv (by ring)
private lemma hasDerivAt_space_waveTravelingSol {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (x₀ ω x t : ℝ) :
    HasDerivAt (fun y ↦ waveTravelingSol a₀ x₀ ω y t)
      (deriv (waveInitProfile a₀ x₀) (x - ω * t)) x := by
  have hf := ((contDiff_two_waveInitProfile ha₀ x₀).differentiable (by decide)
    (x - ω * t)).hasDerivAt
  have hc := hf.comp x ((hasDerivAt_id' x).sub_const (ω * t)); rw [Function.comp_def] at hc
  exact hc.congr_deriv (by ring)
/-- Initial velocity of `waveTravelingSol`: `u_t(x, 0) = -ω * (u^0)_x(x)` for `0 ≤ a₀`. -/
theorem deriv_time_waveTravelingSol_zero {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (x₀ ω x : ℝ) :
    deriv (fun s ↦ waveTravelingSol a₀ x₀ ω x s) 0 = -ω * deriv (waveInitProfile a₀ x₀) x := by
  simpa using (hasDerivAt_time_waveTravelingSol ha₀ x₀ ω x 0).deriv
/-- For `0 ≤ a₀`, `waveTravelingSol a₀ x₀ ω` globally solves `u_{tt}(x, t) = ω^2 u_{xx}(x, t)`. -/
theorem deriv_time_two_waveTravelingSol {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (x₀ ω x t : ℝ) :
    deriv (fun t' ↦ deriv (fun s ↦ waveTravelingSol a₀ x₀ ω x s) t') t =
      ω ^ 2 * deriv (fun x' ↦ deriv (fun y ↦ waveTravelingSol a₀ x₀ ω y t) x') x := by
  have hdf := (contDiff_two_waveInitProfile ha₀ x₀).differentiable_deriv_two (x - ω * t)
  have ht1 : (fun t' ↦ deriv (fun s ↦ waveTravelingSol a₀ x₀ ω x s) t') =
      fun t' ↦ -ω * deriv (waveInitProfile a₀ x₀) (x - ω * t') :=
    funext fun t' ↦ (hasDerivAt_time_waveTravelingSol ha₀ x₀ ω x t').deriv
  have hx1 : (fun x' ↦ deriv (fun y ↦ waveTravelingSol a₀ x₀ ω y t) x') =
      fun x' ↦ deriv (waveInitProfile a₀ x₀) (x' - ω * t) :=
    funext fun x' ↦ (hasDerivAt_space_waveTravelingSol ha₀ x₀ ω x' t).deriv
  have hinner_t : HasDerivAt (fun t' : ℝ ↦ x - ω * t') (-ω) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul ω)
  have hct := hdf.hasDerivAt.comp t hinner_t; rw [Function.comp_def] at hct
  have hx2 := hdf.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (ω * t))
  rw [Function.comp_def] at hx2; rw [ht1, hx1, (hct.const_mul (-ω)).deriv, hx2.deriv]; ring
/-- Boundary vanishing whenever `2 ≤ a₀ * |x - ω * t - 1 / 2 - x₀|` at `x = 0, 1`. -/
theorem waveTravelingSol_boundary_eq_zero_of_two_le {a₀ x₀ ω t : ℝ}
    (h0 : 2 ≤ a₀ * |0 - ω * t - 1 / 2 - x₀|) (h1 : 2 ≤ a₀ * |1 - ω * t - 1 / 2 - x₀|) :
    waveTravelingSol a₀ x₀ ω 0 t = 0 ∧ waveTravelingSol a₀ x₀ ω 1 t = 0 :=
  ⟨cubicSplineH_of_two_le h0, cubicSplineH_of_two_le h1⟩
/-- At `t = 0`, `waveTravelingSol a₀ x₀ ω` vanishes at `0` and `1` on `[7, 9] × [-1/5, 1/5]`. -/
theorem waveTravelingSol_boundary_zero_of_mem_Icc {a₀ x₀ ω : ℝ}
    (ha₀ : a₀ ∈ Icc (7 : ℝ) 9) (hx₀ : x₀ ∈ Icc (-1 / 5 : ℝ) (1 / 5)) :
    waveTravelingSol a₀ x₀ ω 0 0 = 0 ∧ waveTravelingSol a₀ x₀ ω 1 0 = 0 := by
  refine waveTravelingSol_boundary_eq_zero_of_two_le ?_ ?_
  · rw [abs_of_neg (by linarith [hx₀.1])]; nlinarith [ha₀.1, hx₀.1]
  · rw [abs_of_pos (by linarith [hx₀.2])]; nlinarith [ha₀.1, hx₀.2]
/-- **Traveling-wave reflection witness**: `waveTravelingSol 8 0 (1 / 10) 1 5 = 1`. -/
theorem waveTravelingSol_one_five_eq_one : waveTravelingSol 8 0 (1 / 10) 1 5 = 1 := by
  rw [waveTravelingSol_def, waveInitProfile_def]; norm_num
/-- Disproof of global homogeneous Dirichlet boundary vanishing for `waveTravelingSol` on
`[7, 9] × [-1/5, 1/5]` across all `t ≥ 0`. -/
theorem not_forall_waveTravelingSol_boundary_eq_zero :
    ¬ ∀ a₀ ∈ Icc (7 : ℝ) 9, ∀ x₀ ∈ Icc (-1 / 5 : ℝ) (1 / 5), ∀ t ≥ 0,
      waveTravelingSol a₀ x₀ (1 / 10) 0 t = 0 ∧ waveTravelingSol a₀ x₀ (1 / 10) 1 t = 0 := by
  intro h; have h1 := (h 8 (by norm_num) 0 (by norm_num) 5 (by norm_num)).2
  rw [waveTravelingSol_one_five_eq_one] at h1; exact one_ne_zero h1
/-- Continuous wave Hamiltonian `(1 / 2) * ∫_{0}^{1} (p(x)^2 + ω^2 (q'(x))^2) dx`. -/
noncomputable def waveContinuousHamiltonian (ω : ℝ) (q p : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..1, (p x ^ 2 + ω ^ 2 * deriv q x ^ 2)
theorem waveContinuousHamiltonian_def (ω : ℝ) (q p : ℝ → ℝ) :
    waveContinuousHamiltonian ω q p =
      (1 / 2) * ∫ x in (0 : ℝ)..1, (p x ^ 2 + ω ^ 2 * deriv q x ^ 2) := by rfl
private lemma hasDerivAt_waveEnergy_zero {κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      deriv (fun s ↦ deriv (u x) s) t = κ * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hbc : ∀ t : ℝ, u 0 t = 0 ∧ u 1 t = 0) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (1 / 2) * ∫ x in (0 : ℝ)..1, (deriv (u x) s ^ 2 + κ * deriv (fun y ↦ u y s) x ^ 2))
      0 t := by
  set U : ℝ × ℝ → ℝ := Function.uncurry u
  let ex : ℝ × ℝ := (1, 0); let et : ℝ × ℝ := (0, 1)
  have hdU : Differentiable ℝ U := hu.differentiable (by decide)
  have hDU_c1 : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (m := 1) (by norm_num)
  have hdDU : Differentiable ℝ (fderiv ℝ U) := hDU_c1.differentiable one_ne_zero
  have hslice_t : ∀ x s : ℝ, HasDerivAt (fun τ ↦ (x, τ)) et s :=
    fun x s ↦ (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  have hslice_x : ∀ x s : ℝ, HasDerivAt (fun y ↦ (y, s)) ex x :=
    fun x s ↦ (hasDerivAt_id' x).prodMk (hasDerivAt_const x s)
  have hut_eq : ∀ x s, deriv (u x) s = fderiv ℝ U (x, s) et := fun x s ↦
    ((hdU (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s) :
      HasDerivAt (U ∘ fun τ ↦ (x, τ)) _ s).deriv
  have hux_eq : ∀ x s, deriv (fun y ↦ u y s) x = fderiv ℝ U (x, s) ex := fun x s ↦
    ((hdU (x, s)).hasFDerivAt.comp_hasDerivAt x (hslice_x x s) :
      HasDerivAt (U ∘ fun y ↦ (y, s)) _ x).deriv
  have h2t : ∀ v x s, HasDerivAt (fun τ ↦ fderiv ℝ U (x, τ) v)
      (fderiv ℝ (fderiv ℝ U) (x, s) et v) s := fun v x s ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
      ((hdDU (x, s)).hasFDerivAt.comp_hasDerivAt s (hslice_t x s))
  have h2x : ∀ v x s, HasDerivAt (fun y ↦ fderiv ℝ U (y, s) v)
      (fderiv ℝ (fderiv ℝ U) (x, s) ex v) x := fun v x s ↦
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt x
      ((hdDU (x, s)).hasFDerivAt.comp_hasDerivAt x (hslice_x x s))
  let F : ℝ → ℝ → ℝ := fun s x ↦ (fderiv ℝ U (x, s) et) ^ 2 + κ * (fderiv ℝ U (x, s) ex) ^ 2
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    2 * fderiv ℝ U (x, s) et * fderiv ℝ (fderiv ℝ U) (x, s) et et +
      κ * (2 * fderiv ℝ U (x, s) ex * fderiv ℝ (fderiv ℝ U) (x, s) et ex)
  have hF_diff : ∀ x s, HasDerivAt (fun τ ↦ F τ x) (F' s x) s := fun x s ↦
    (by simpa [pow_one, mul_assoc] using (h2t et x s).fun_pow 2 : HasDerivAt _ _ s).add
      ((by simpa [pow_one, mul_assoc] using (h2t ex x s).fun_pow 2 : HasDerivAt _ _ s).const_mul κ)
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ U)) := hDU_c1.continuous_fderiv one_ne_zero
  have hev_cont : ∀ v₁ v₂ : ℝ × ℝ,
      Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ U) p v₁ v₂) := fun v₁ v₂ ↦
    ((ContinuousLinearMap.apply ℝ ℝ v₂).comp
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v₁)).continuous.comp hD2_cont
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hp : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
    exact ((continuous_const.mul ((hDU_c1.clm_apply contDiff_const).continuous.comp hp)).mul
        ((hev_cont et et).comp hp)).add
      (continuous_const.mul ((continuous_const.mul
        ((hDU_c1.clm_apply contDiff_const).continuous.comp hp)).mul ((hev_cont et ex).comp hp)))
  obtain ⟨B, hB⟩ := (isCompact_closedBall t 1 |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_cont : ∀ s, Continuous (F s) := fun s ↦ by
    have hx : Continuous (fun x : ℝ ↦ (x, s)) := continuous_id.prodMk continuous_const
    exact (((hDU_c1.clm_apply contDiff_const).continuous.comp hx).pow 2).add
      (continuous_const.mul (((hDU_c1.clm_apply contDiff_const).continuous.comp hx).pow 2))
  have hint_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall t 1) (bound := fun _ ↦ B) (a := (0 : ℝ)) (b := 1) (μ := volume)
    (closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    ((hF_cont t).intervalIntegrable 0 1)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hx; exact hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩)
    intervalIntegrable_const (Eventually.of_forall fun x _ s _ ↦ hF_diff x s)).2
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ ↦ h2x et x t) (fun x _ ↦ h2x ex x t)
    (((hev_cont ex et).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
    (((hev_cont ex ex).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
  have hbc0 : fderiv ℝ U (0, t) et = 0 := by
    rw [← hut_eq 0 t, show u 0 = fun _ ↦ (0 : ℝ) from funext fun s ↦ (hbc s).1]
    exact deriv_const t 0
  have hbc1 : fderiv ℝ U (1, t) et = 0 := by
    rw [← hut_eq 1 t, show u 1 = fun _ ↦ (0 : ℝ) from funext fun s ↦ (hbc s).2]
    exact deriv_const t 0
  rw [hbc0, hbc1, zero_mul, zero_mul, sub_self] at hibp
  have hint_zero : ∫ x in (0 : ℝ)..1, F' t x = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..1, F' t x = (2 * κ) * ∫ x in (0 : ℝ)..1,
        (fderiv ℝ (fderiv ℝ U) (x, t) ex et * fderiv ℝ U (x, t) ex +
          fderiv ℝ U (x, t) et * fderiv ℝ (fderiv ℝ U) (x, t) ex ex) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      have hpde' : fderiv ℝ (fderiv ℝ U) (x, t) et et = κ * fderiv ℝ (fderiv ℝ U) (x, t) ex ex := by
        have h := hpde x hx t; simp only [hut_eq, hux_eq] at h
        rwa [(h2t et x t).deriv, (h2x ex x t).deriv] at h
      have hsymm := (hu.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp) et ex
      dsimp only [F']; rw [hpde', hsymm]; ring
    rw [hcongr, hibp, mul_zero]
  rw [hint_zero] at hint_deriv
  have hgoal_eq : (fun s ↦ (1 / 2) * ∫ x in (0 : ℝ)..1,
      (deriv (u x) s ^ 2 + κ * deriv (fun y ↦ u y s) x ^ 2)) =
      fun s ↦ (1 / 2) * ∫ x in (0 : ℝ)..1, F s x := by ext s; simp only [F, hut_eq, hux_eq]
  rw [hgoal_eq]; simpa using hint_deriv.const_mul (1 / 2 : ℝ)
/-- **Exact conservation of continuous wave energy** along `C²` Dirichlet wave solutions. -/
theorem hasDerivAt_waveContinuousHamiltonian_zero {ω : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      deriv (fun s ↦ deriv (u x) s) t = ω ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hbc : ∀ t : ℝ, u 0 t = 0 ∧ u 1 t = 0) (t : ℝ) :
    HasDerivAt
      (fun s ↦ waveContinuousHamiltonian ω (fun x ↦ u x s) (fun x ↦ deriv (u x) s)) 0 t :=
  hasDerivAt_waveEnergy_zero hu hpde hbc t
/-- Time-invariance of `waveContinuousHamiltonian` along `C²` Dirichlet solutions. -/
theorem waveContinuousHamiltonian_conserved {ω : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      deriv (fun s ↦ deriv (u x) s) t = ω ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hbc : ∀ t : ℝ, u 0 t = 0 ∧ u 1 t = 0) (t₁ t₂ : ℝ) :
    waveContinuousHamiltonian ω (fun x ↦ u x t₁) (fun x ↦ deriv (u x) t₁) =
      waveContinuousHamiltonian ω (fun x ↦ u x t₂) (fun x ↦ deriv (u x) t₂) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_waveContinuousHamiltonian_zero hu hpde hbc s).differentiableAt)
    (fun s ↦ (hasDerivAt_waveContinuousHamiltonian_zero hu hpde hbc s).deriv) t₁ t₂
/-- Intended-domain joint non-vacuity witness `u(x, t) = sin(π x) cos(π ω t)`. -/
theorem standingWave_solves_linearWave (ω : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ Real.sin (Real.pi * x) * Real.cos (Real.pi * ω * t)
    ContDiff ℝ 2 (Function.uncurry u) ∧ u (1 / 2) 0 = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
        deriv (fun s ↦ deriv (u x) s) t = ω ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) ∧
      (∀ t : ℝ, u 0 t = 0 ∧ u 1 t = 0) := by
  intro u
  refine ⟨by change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      Real.sin (Real.pi * p.1) * Real.cos (Real.pi * ω * p.2)); fun_prop,
    by dsimp only [u]; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; simp,
    fun x _ t ↦ ?_, fun t ↦ by simp [u]⟩
  have hlt : ∀ s, HasDerivAt (fun τ : ℝ ↦ Real.pi * ω * τ) (Real.pi * ω) s :=
    fun s ↦ by simpa using (hasDerivAt_id' s).const_mul (Real.pi * ω)
  have hlx : ∀ y, HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y :=
    fun y ↦ by simpa using (hasDerivAt_id' y).const_mul Real.pi
  have ht1 : ∀ s, HasDerivAt (u x)
      ((-Real.sin (Real.pi * x) * (Real.pi * ω)) * Real.sin (Real.pi * ω * s)) s := fun s ↦
    ((hlt s).cos.const_mul (Real.sin (Real.pi * x))).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun s ↦ deriv (u x) s)
      (-(Real.pi * ω) ^ 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * ω * t)) t := by
    rw [funext fun s ↦ (ht1 s).deriv]
    exact ((hlt t).sin.const_mul (-Real.sin (Real.pi * x) * (Real.pi * ω))).congr_deriv (by ring)
  have hx1 : ∀ y, HasDerivAt (fun z ↦ u z t)
      ((Real.pi * Real.cos (Real.pi * ω * t)) * Real.cos (Real.pi * y)) y := fun y ↦
    ((hlx y).sin.mul_const (Real.cos (Real.pi * ω * t))).congr_deriv (by ring)
  have hx2 : HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y)
      (-Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * ω * t)) x := by
    rw [funext fun y ↦ (hx1 y).deriv]
    exact ((hlx x).cos.const_mul (Real.pi * Real.cos (Real.pi * ω * t))).congr_deriv (by ring)
  rw [ht2.deriv, hx2.deriv]; ring
end ContinuousLinearWave

/-! ### Discrete Dirichlet Laplacian, statement counterexamples, and repaired wave Hamiltonian -/

section DiscreteLinearWave
private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]; simp [dotProduct, Matrix.toLpLin_apply, mul_comm]
private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm v (Matrix.toEuclideanLin A u),
    inner_toEuclideanLin_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    hA.eq]
private lemma hasGradientAt_quadraticForm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ (1 / 2) * ⟪y, Matrix.toEuclideanLin A y⟫_ℝ)
      (Matrix.toEuclideanLin A x) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).const_mul (1 / 2)).congr_fderiv ?_
  ext v
  have hsym : ⟪x, L v⟫_ℝ = ⟪Matrix.toEuclideanLin A x, v⟫_ℝ := inner_toEuclideanLin_symm hA x v
  have hcomm : ⟪v, L x⟫_ℝ = ⟪Matrix.toEuclideanLin A x, v⟫_ℝ := real_inner_comm (L x) v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul, toDual_apply_apply]
  linarith
/-- Dirichlet finite-difference Laplacian `D_{xx}` of size `N × N` with mesh width `Δx`. -/
noncomputable def dirichletLaplacianMatrix (N : ℕ) (Δx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    if i = j then -2 / Δx ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 / Δx ^ 2 else 0
theorem dirichletLaplacianMatrix_def (N : ℕ) (Δx : ℝ) :
    dirichletLaplacianMatrix N Δx = Matrix.of fun i j : Fin N ↦
      if i = j then -2 / Δx ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 / Δx ^ 2 else 0 := by rfl
@[simp, grind =] theorem dirichletLaplacianMatrix_apply (N : ℕ) (Δx : ℝ) (i j : Fin N) :
    dirichletLaplacianMatrix N Δx i j = if i = j then -2 / Δx ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 / Δx ^ 2 else 0 := by rfl
/-- `dirichletLaplacianMatrix N Δx` is symmetric for every `N` and `Δx`. -/
theorem isSymm_dirichletLaplacianMatrix (N : ℕ) (Δx : ℝ) :
    (dirichletLaplacianMatrix N Δx).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dirichletLaplacianMatrix_apply]
  by_cases hij : i = j; · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]
/-- Exact sum-of-squares quadratic-form identity for `dirichletLaplacianMatrix (m + 1) Δx`. -/
theorem dotProduct_dirichletLaplacianMatrix_mulVec_succ (m : ℕ) (Δx : ℝ) :
    ∀ q : Fin (m + 1) → ℝ, q ⬝ᵥ (dirichletLaplacianMatrix (m + 1) Δx *ᵥ q) =
      -(1 / Δx ^ 2) * (q 0 ^ 2 + (∑ k : Fin m, (q k.succ - q k.castSucc) ^ 2) +
        q (Fin.last m) ^ 2) := by
  induction m with
  | zero =>
    intro q; simp only [dotProduct, mulVec, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.isValue, Fin.last_zero, dirichletLaplacianMatrix_apply,
      ↓reduceIte]; ring
  | succ m ih =>
    intro q
    have hsub : ∀ i j : Fin (m + 1), dirichletLaplacianMatrix (m + 2) Δx i.castSucc j.castSucc =
        dirichletLaplacianMatrix (m + 1) Δx i j := fun i j ↦ by simp [Fin.castSucc_inj]
    have hright : ∀ i : Fin (m + 1),
        dirichletLaplacianMatrix (m + 2) Δx i.castSucc (Fin.last (m + 1)) =
          if i = Fin.last m then 1 / Δx ^ 2 else 0 := fun i ↦ by
      have hne : i.castSucc ≠ Fin.last (m + 1) := ne_of_lt (Fin.castSucc_lt_last i)
      by_cases hi : i = Fin.last m; · subst hi; simp [hne]
      · simp [hne, hi,
          show (i : ℕ) ≠ m from fun hc ↦ hi (Fin.ext (by simpa [Fin.val_last] using hc)),
          show m + 1 + 1 ≠ (i : ℕ) by omega]
    have hleft : ∀ j : Fin (m + 1),
        dirichletLaplacianMatrix (m + 2) Δx (Fin.last (m + 1)) j.castSucc =
          if j = Fin.last m then 1 / Δx ^ 2 else 0 := fun j ↦ by
      rw [← (isSymm_dirichletLaplacianMatrix (m + 2) Δx).apply, hright]
    have hcorner : dirichletLaplacianMatrix (m + 2) Δx (Fin.last (m + 1)) (Fin.last (m + 1)) =
        -2 / Δx ^ 2 := by simp
    have hstep1 : q ⬝ᵥ (dirichletLaplacianMatrix (m + 2) Δx *ᵥ q) =
        (∑ i : Fin (m + 1), q i.castSucc *
            ((∑ j : Fin (m + 1), dirichletLaplacianMatrix (m + 1) Δx i j * q j.castSucc) +
              (if i = Fin.last m then 1 / Δx ^ 2 else 0) * q (Fin.last (m + 1)))) +
          q (Fin.last (m + 1)) *
            ((∑ j : Fin (m + 1), (if j = Fin.last m then 1 / Δx ^ 2 else 0) * q j.castSucc) +
              (-2 / Δx ^ 2) * q (Fin.last (m + 1))) := by
      simp only [dotProduct, mulVec]; rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc]; simp only [hsub, hright]
      · rw [Fin.sum_univ_castSucc]; simp only [hleft, hcorner]
    have hstep2 : q ⬝ᵥ (dirichletLaplacianMatrix (m + 2) Δx *ᵥ q) =
        (fun i : Fin (m + 1) ↦ q i.castSucc) ⬝ᵥ
            (dirichletLaplacianMatrix (m + 1) Δx *ᵥ fun j : Fin (m + 1) ↦ q j.castSucc) +
          (∑ i : Fin (m + 1),
            if i = Fin.last m then q i.castSucc * ((1 / Δx ^ 2) * q (Fin.last (m + 1))) else 0) +
          q (Fin.last (m + 1)) *
            ((∑ j : Fin (m + 1), if j = Fin.last m then (1 / Δx ^ 2) * q j.castSucc else 0) +
              (-2 / Δx ^ 2) * q (Fin.last (m + 1))) := by
      rw [hstep1]; simp only [dotProduct, mulVec, mul_add, Finset.sum_add_distrib, ite_mul,
        zero_mul, mul_ite, mul_zero]
    rw [hstep2, ih (fun i ↦ q i.castSucc), Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Fin.castSucc_zero]
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc, Fin.succ_last]; ring
/-- `dirichletLaplacianMatrix N Δx` is negative semi-definite (`q ⬝ᵥ (D_{xx} *ᵥ q) ≤ 0`). -/
theorem dotProduct_dirichletLaplacianMatrix_mulVec_nonpos (N : ℕ) (Δx : ℝ) (q : Fin N → ℝ) :
    q ⬝ᵥ (dirichletLaplacianMatrix N Δx *ᵥ q) ≤ 0 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [dotProduct_dirichletLaplacianMatrix_mulVec_succ]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (add_nonneg
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
/-- Printed block-diagonal matrix `L = diag(I_N, κ D_{xx})`. -/
noncomputable def printedWaveMatrixL (N : ℕ) (κ Δx : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 1 0 0 (κ • dirichletLaplacianMatrix N Δx)
theorem printedWaveMatrixL_def (N : ℕ) (κ Δx : ℝ) :
    printedWaveMatrixL N κ Δx =
      Matrix.fromBlocks 1 0 0 (κ • dirichletLaplacianMatrix N Δx) := by rfl
/-- Action `(poissonMatrix N * printedWaveMatrixL N κ Δx) *ᵥ (q, p) = (κ D_{xx} p, -q)`. -/
theorem poissonMatrix_mul_printedWaveMatrixL_mulVec (N : ℕ) (κ Δx : ℝ)
    (q p : EuclideanSpace ℝ (Fin N)) :
    (poissonMatrix N * printedWaveMatrixL N κ Δx) *ᵥ (phasePair q p).ofLp =
      (phasePair (Matrix.toEuclideanLin (κ • dirichletLaplacianMatrix N Δx) p) (-q)).ofLp := by
  have h := congrArg WithLp.ofLp (show Matrix.toEuclideanLin (poissonMatrix N)
      (Matrix.toEuclideanLin (printedWaveMatrixL N κ Δx) (phasePair q p)) =
      phasePair (Matrix.toEuclideanLin (κ • dirichletLaplacianMatrix N Δx) p) (-q) by
    rw [printedWaveMatrixL_def, toEuclideanLin_fromBlocks_phasePair,
      toEuclideanLin_poissonMatrix_phasePair]; simp)
  simpa [Matrix.toLpLin_apply, mulVec_mulVec] using h
/-- Concrete `N = 1, κ = 1, Δx = 1` witness refuting `J_{2N} L (q, p) = (p, κ D_{xx} q)`. -/
theorem not_forall_poissonMatrix_mul_printedWaveMatrixL :
    (poissonMatrix 1 * printedWaveMatrixL 1 1 1) *ᵥ
        (phasePair (EuclideanSpace.single 0 1) 0).ofLp ≠
      (phasePair 0 (Matrix.toEuclideanLin ((1 : ℝ) • dirichletLaplacianMatrix 1 1)
        (EuclideanSpace.single 0 1))).ofLp := by
  rw [poissonMatrix_mul_printedWaveMatrixL_mulVec]; intro h
  have h1 := congrFun h (Sum.inr 0)
  simp [phasePair_def, Matrix.toLpLin_apply, EuclideanSpace.single] at h1
/-- Printed discrete wave Hamiltonian sum with zero Dirichlet ghost values `q_0 = q_{N+1} = 0`. -/
noncomputable def printedWaveDiscreteHamiltonian (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  (Δx / 2) * ∑ i : Fin N, (((phaseP z).ofLp i) ^ 2 +
    κ * (((if h : (i : ℕ) + 1 < N then (phaseQ z).ofLp ⟨(i : ℕ) + 1, h⟩ else 0) -
        (phaseQ z).ofLp i) ^ 2 / (2 * Δx ^ 2)) +
    κ * (((phaseQ z).ofLp i -
        (if h : 0 < (i : ℕ) then (phaseQ z).ofLp ⟨(i : ℕ) - 1, by omega⟩ else 0)) ^ 2 /
        (2 * Δx ^ 2)))
theorem printedWaveDiscreteHamiltonian_def (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    printedWaveDiscreteHamiltonian N κ Δx z =
      (Δx / 2) * ∑ i : Fin N, (((phaseP z).ofLp i) ^ 2 +
        κ * (((if h : (i : ℕ) + 1 < N then (phaseQ z).ofLp ⟨(i : ℕ) + 1, h⟩ else 0) -
            (phaseQ z).ofLp i) ^ 2 / (2 * Δx ^ 2)) +
        κ * (((phaseQ z).ofLp i -
            (if h : 0 < (i : ℕ) then (phaseQ z).ofLp ⟨(i : ℕ) - 1, by omega⟩ else 0)) ^ 2 /
            (2 * Δx ^ 2))) := by rfl
/-- Repaired linear wave Hessian block matrix `L_corr = diag(-κ D_{xx}, I_N)`. -/
noncomputable def repairedWaveMatrixL (N : ℕ) (κ Δx : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (-(κ • dirichletLaplacianMatrix N Δx)) 0 0 1
theorem repairedWaveMatrixL_def (N : ℕ) (κ Δx : ℝ) :
    repairedWaveMatrixL N κ Δx =
      Matrix.fromBlocks (-(κ • dirichletLaplacianMatrix N Δx)) 0 0 1 := by rfl
/-- `repairedWaveMatrixL N κ Δx` is symmetric. -/
theorem isSymm_repairedWaveMatrixL (N : ℕ) (κ Δx : ℝ) :
    (repairedWaveMatrixL N κ Δx).IsSymm := by
  rw [Matrix.IsSymm, repairedWaveMatrixL_def, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_smul, (isSymm_dirichletLaplacianMatrix N Δx).eq]; simp
/-- **Boundary stiffness halving witness**: at `N = 2, κ = 1, Δx = 1` and `z = (e_0, 0)`,
`∇(printedWaveDiscreteHamiltonian 2 1 1)` has `q_0`-component `3 / 2 ≠ 2`. -/
theorem gradient_printedWaveDiscreteHamiltonian_two_ne :
    let z₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := phasePair (EuclideanSpace.single 0 1) 0
    (phaseQ (gradient (printedWaveDiscreteHamiltonian 2 1 1) z₀)).ofLp 0 = 3 / 2 ∧
      (phaseQ (Matrix.toEuclideanLin (repairedWaveMatrixL 2 1 1) z₀)).ofLp 0 = 2 ∧
      gradient (printedWaveDiscreteHamiltonian 2 1 1) z₀ ≠
        Matrix.toEuclideanLin (repairedWaveMatrixL 2 1 1) z₀ := by
  intro z₀
  let B_print : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 2 : ℝ) else -1
  let A_print : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks B_print 0 0 1
  have hA_symm : A_print.IsSymm := by
    ext (i | i) (j | j) <;>
      simp only [A_print, B_print, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  have b00 : B_print 0 0 = 3 / 2 := by rfl
  have b01 : B_print 0 1 = -1 := by rfl
  have b10 : B_print 1 0 = -1 := by rfl
  have b11 : B_print 1 1 = 3 / 2 := by rfl
  have hH_eq : printedWaveDiscreteHamiltonian 2 1 1 =
      fun w ↦ (1 / 2) * ⟪w, Matrix.toEuclideanLin A_print w⟫_ℝ := by
    ext w; rw [printedWaveDiscreteHamiltonian_def]
    conv_rhs => rw [← phasePair_phaseQ_phaseP w]
    rw [show A_print = Matrix.fromBlocks B_print 0 0 1 from rfl,
      toEuclideanLin_fromBlocks_phasePair, inner_phasePair]
    simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, Matrix.toLpLin_one,
      LinearMap.id_apply]
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec,
      Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceLT,
      ↓reduceDIte, Nat.lt_irrefl, Nat.zero_lt_one, Nat.sub_self, Fin.zero_eta, Fin.mk_one,
      b00, b01, b10, b11]; ring
  have hv1 : (phaseQ (gradient (printedWaveDiscreteHamiltonian 2 1 1) z₀)).ofLp 0 = 3 / 2 := by
    rw [hH_eq, (hasGradientAt_quadraticForm_of_isSymm hA_symm z₀).gradient,
      show A_print = Matrix.fromBlocks B_print 0 0 1 from rfl]
    dsimp only [z₀]; rw [toEuclideanLin_fromBlocks_phasePair, phaseQ_phasePair]
    simp only [map_zero, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same,
      Pi.single_eq_of_ne one_ne_zero, b00, b01]; ring
  have hv2 : (phaseQ (Matrix.toEuclideanLin (repairedWaveMatrixL 2 1 1) z₀)).ofLp 0 = 2 := by
    rw [repairedWaveMatrixL_def]; dsimp only [z₀]
    rw [toEuclideanLin_fromBlocks_phasePair, phaseQ_phasePair]
    simp only [map_zero, add_zero, one_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.neg_apply, dirichletLaplacianMatrix_apply,
      ↓reduceIte, zero_ne_one, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same,
      Pi.single_eq_of_ne one_ne_zero]; norm_num
  refine ⟨hv1, hv2, fun heq ↦ ?_⟩
  have hc := congrArg (fun v ↦ (phaseQ v).ofLp 0) heq; rw [hv1, hv2] at hc; norm_num at hc
/-- **Sharp repaired discrete linear wave Hamiltonian** `(1 / 2) (‖p‖^2 - κ ⟪q, D_{xx} q⟫)`. -/
noncomputable def repairedWaveDiscreteHamiltonian (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  (1 / 2) * (‖phaseP z‖ ^ 2 -
    κ * ⟪phaseQ z, Matrix.toEuclideanLin (dirichletLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ)
theorem repairedWaveDiscreteHamiltonian_def (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    repairedWaveDiscreteHamiltonian N κ Δx z = (1 / 2) * (‖phaseP z‖ ^ 2 -
      κ * ⟪phaseQ z, Matrix.toEuclideanLin (dirichletLaplacianMatrix N Δx) (phaseQ z)⟫_ℝ) := by rfl
/-- Explicit finite-difference sum-of-squares expansion of
`repairedWaveDiscreteHamiltonian (m + 1)`. -/
theorem repairedWaveDiscreteHamiltonian_eq_sum_sq (m : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1) ⊕ Fin (m + 1))) :
    repairedWaveDiscreteHamiltonian (m + 1) κ Δx z =
      (1 / 2) * (∑ i : Fin (m + 1), ((phaseP z).ofLp i) ^ 2) +
        (κ / (2 * Δx ^ 2)) * (((phaseQ z).ofLp 0) ^ 2 +
          (∑ k : Fin m, ((phaseQ z).ofLp k.succ - (phaseQ z).ofLp k.castSucc) ^ 2) +
          ((phaseQ z).ofLp (Fin.last m)) ^ 2) := by
  rw [repairedWaveDiscreteHamiltonian_def, PiLp.norm_sq_eq_of_L2,
    inner_toEuclideanLin_eq_dotProduct, dotProduct_dirichletLaplacianMatrix_mulVec_succ]
  simp only [Real.norm_eq_abs, sq_abs]; ring
/-- For `0 ≤ κ`, `repairedWaveDiscreteHamiltonian N κ Δx z` is nonnegative on phase space. -/
theorem repairedWaveDiscreteHamiltonian_nonneg {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : 0 ≤ repairedWaveDiscreteHamiltonian N κ Δx z := by
  rw [repairedWaveDiscreteHamiltonian_def, inner_toEuclideanLin_eq_dotProduct]
  linarith [sq_nonneg ‖phaseP z‖, mul_nonpos_of_nonneg_of_nonpos hκ
    (dotProduct_dirichletLaplacianMatrix_mulVec_nonpos N Δx (phaseQ z).ofLp)]
private lemma repairedWaveDiscreteHamiltonian_eq_quadraticForm (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    repairedWaveDiscreteHamiltonian N κ Δx z =
      (1 / 2) * ⟪z, Matrix.toEuclideanLin (repairedWaveMatrixL N κ Δx) z⟫_ℝ := by
  rw [repairedWaveDiscreteHamiltonian_def]; conv_rhs => rw [← phasePair_phaseQ_phaseP z]
  rw [repairedWaveMatrixL_def, toEuclideanLin_fromBlocks_phasePair, inner_phasePair]
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, inner_neg_right, real_inner_smul_right,
    Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]; ring
/-- Gradient of `repairedWaveDiscreteHamiltonian`: `∇H(z) = L_corr z`. -/
@[simp, grind =] theorem gradient_repairedWaveDiscreteHamiltonian (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    gradient (repairedWaveDiscreteHamiltonian N κ Δx) z =
      Matrix.toEuclideanLin (repairedWaveMatrixL N κ Δx) z := by
  rw [funext (repairedWaveDiscreteHamiltonian_eq_quadraticForm N κ Δx)]
  exact (hasGradientAt_quadraticForm_of_isSymm (isSymm_repairedWaveMatrixL N κ Δx) z).gradient
/-- `J_{2N} ∇(repairedWaveDiscreteHamiltonian N κ Δx)(z)` generates `(p, κ D_{xx} q)`. -/
theorem poissonMatrix_gradient_repairedWaveDiscreteHamiltonian (N : ℕ) (κ Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    Matrix.toEuclideanLin (poissonMatrix N)
        (gradient (repairedWaveDiscreteHamiltonian N κ Δx) z) =
      phasePair (phaseP z)
        (Matrix.toEuclideanLin (κ • dirichletLaplacianMatrix N Δx) (phaseQ z)) := by
  rw [gradient_repairedWaveDiscreteHamiltonian]; conv_lhs => rw [← phasePair_phaseQ_phaseP z]
  rw [repairedWaveMatrixL_def, toEuclideanLin_fromBlocks_phasePair,
    toEuclideanLin_poissonMatrix_phasePair]; simp
end DiscreteLinearWave

/-! ### Parametric one-dimensional linear wave equation -/

section ParametricLinearWave
/-- Four-parameter wave speed `κ(ω) = c^2 ∑_{l=0}^3 ω_l / (l + 1)^2`. -/
noncomputable def parametricWaveSpeed (c : ℝ) (ω : Fin 4 → ℝ) : ℝ :=
  c ^ 2 * ∑ l : Fin 4, (1 / (((l : ℕ) + 1 : ℝ) ^ 2)) * ω l
theorem parametricWaveSpeed_def (c : ℝ) (ω : Fin 4 → ℝ) :
    parametricWaveSpeed c ω = c ^ 2 * ∑ l : Fin 4, (1 / (((l : ℕ) + 1 : ℝ) ^ 2)) * ω l := by rfl
/-- Explicit four-term expansion `κ(ω) = c^2 (ω_0 + ω_1 / 4 + ω_2 / 9 + ω_3 / 16)`. -/
theorem parametricWaveSpeed_eq (c : ℝ) (ω : Fin 4 → ℝ) :
    parametricWaveSpeed c ω = c ^ 2 * (ω 0 + (1 / 4) * ω 1 + (1 / 9) * ω 2 + (1 / 16) * ω 3) :=
  by rw [parametricWaveSpeed_def, Fin.sum_univ_four]; norm_num
/-- `parametricWaveSpeed c ω` is nonnegative whenever `∀ l, 0 ≤ ω l`. -/
theorem parametricWaveSpeed_nonneg {c : ℝ} {ω : Fin 4 → ℝ} (hω : ∀ l, 0 ≤ ω l) :
    0 ≤ parametricWaveSpeed c ω :=
  mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (hω l))
/-- `parametricWaveSpeed c ω` is positive when `c ≠ 0`, `∀ l, 0 ≤ ω l`, and `∃ l, 0 < ω l`. -/
theorem parametricWaveSpeed_pos {c : ℝ} {ω : Fin 4 → ℝ} (hc : c ≠ 0) (hω : ∀ l, 0 ≤ ω l)
    (hpos : ∃ l, 0 < ω l) : 0 < parametricWaveSpeed c ω := by
  rcases hpos with ⟨l₀, hl₀⟩
  exact mul_pos (sq_pos_of_ne_zero hc) (Finset.sum_pos'
    (fun l _ ↦ mul_nonneg (by positivity) (hω l))
    ⟨l₀, Finset.mem_univ l₀, mul_pos (by positivity) hl₀⟩)
/-- Initial displacement profile `x ↦ cubicSplineH (10 * |x - 1 / 2|)` for the parametric wave. -/
noncomputable def parametricWaveInitProfile (x : ℝ) : ℝ := waveInitProfile 10 0 x
theorem parametricWaveInitProfile_def (x : ℝ) :
    parametricWaveInitProfile x = waveInitProfile 10 0 x := by rfl
@[simp, grind =] theorem parametricWaveInitProfile_apply (x : ℝ) :
    parametricWaveInitProfile x = cubicSplineH (10 * |x - 1 / 2|) := by
  simp [parametricWaveInitProfile_def, waveInitProfile_def]
/-- `parametricWaveInitProfile` is globally `C²` on `ℝ`. -/
theorem contDiff_two_parametricWaveInitProfile : ContDiff ℝ 2 parametricWaveInitProfile :=
  contDiff_two_waveInitProfile (by norm_num) 0
/-- `parametricWaveInitProfile` vanishes at `0` and `1` and takes value `1` at `1 / 2`. -/
theorem parametricWaveInitProfile_boundary : parametricWaveInitProfile 0 = 0 ∧
    parametricWaveInitProfile 1 = 0 ∧ parametricWaveInitProfile (1 / 2) = 1 :=
  ⟨by rw [parametricWaveInitProfile_apply]; exact cubicSplineH_of_two_le (by norm_num),
    by rw [parametricWaveInitProfile_apply]; exact cubicSplineH_of_two_le (by norm_num),
    by rw [parametricWaveInitProfile_apply]; norm_num⟩
/-- Continuous Hamiltonian `(1 / 2) * ∫_0^1 (p(x)^2 + κ(ω) (q'(x))^2) dx`. -/
noncomputable def parametricWaveContinuousHamiltonian (c : ℝ) (ω : Fin 4 → ℝ) (q p : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..1, (p x ^ 2 + parametricWaveSpeed c ω * deriv q x ^ 2)
theorem parametricWaveContinuousHamiltonian_def (c : ℝ) (ω : Fin 4 → ℝ) (q p : ℝ → ℝ) :
    parametricWaveContinuousHamiltonian c ω q p =
      (1 / 2) * ∫ x in (0 : ℝ)..1, (p x ^ 2 + parametricWaveSpeed c ω * deriv q x ^ 2) := by rfl
/-- Conservation of `parametricWaveContinuousHamiltonian` along `C²` Dirichlet solutions. -/
theorem hasDerivAt_parametricWaveContinuousHamiltonian_zero {c : ℝ} {ω : Fin 4 → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      deriv (fun s ↦ deriv (u x) s) t =
        parametricWaveSpeed c ω * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hbc : ∀ t : ℝ, u 0 t = 0 ∧ u 1 t = 0) (t : ℝ) :
    HasDerivAt
      (fun s ↦ parametricWaveContinuousHamiltonian c ω (fun x ↦ u x s) (fun x ↦ deriv (u x) s))
      0 t := hasDerivAt_waveEnergy_zero hu hpde hbc t
/-- Sharp repaired discrete Hamiltonian of the parametric linear wave equation. -/
noncomputable def parametricWaveDiscreteHamiltonian (N : ℕ) (c : ℝ) (ω : Fin 4 → ℝ) (Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  repairedWaveDiscreteHamiltonian N (parametricWaveSpeed c ω) Δx z
theorem parametricWaveDiscreteHamiltonian_def (N : ℕ) (c : ℝ) (ω : Fin 4 → ℝ) (Δx : ℝ)
    (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    parametricWaveDiscreteHamiltonian N c ω Δx z =
      repairedWaveDiscreteHamiltonian N (parametricWaveSpeed c ω) Δx z := by rfl
/-- Nonnegativity of `parametricWaveDiscreteHamiltonian` whenever `∀ l, 0 ≤ ω l`. -/
theorem parametricWaveDiscreteHamiltonian_nonneg {N : ℕ} {c : ℝ} {ω : Fin 4 → ℝ}
    (hω : ∀ l, 0 ≤ ω l) (Δx : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    0 ≤ parametricWaveDiscreteHamiltonian N c ω Δx z :=
  repairedWaveDiscreteHamiltonian_nonneg (parametricWaveSpeed_nonneg hω) Δx z
@[simp, grind =] theorem gradient_parametricWaveDiscreteHamiltonian (N : ℕ) (c : ℝ) (ω : Fin 4 → ℝ)
    (Δx : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    gradient (parametricWaveDiscreteHamiltonian N c ω Δx) z =
      Matrix.toEuclideanLin (repairedWaveMatrixL N (parametricWaveSpeed c ω) Δx) z :=
  gradient_repairedWaveDiscreteHamiltonian N (parametricWaveSpeed c ω) Δx z
/-- `J_{2N} ∇(parametricWaveDiscreteHamiltonian N c ω Δx)(z)` generates `(p, κ(ω) D_{xx} q)`. -/
theorem poissonMatrix_gradient_parametricWaveDiscreteHamiltonian (N : ℕ) (c : ℝ) (ω : Fin 4 → ℝ)
    (Δx : ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    Matrix.toEuclideanLin (poissonMatrix N)
        (gradient (parametricWaveDiscreteHamiltonian N c ω Δx) z) =
      phasePair (phaseP z)
        (Matrix.toEuclideanLin (parametricWaveSpeed c ω • dirichletLaplacianMatrix N Δx)
          (phaseQ z)) :=
  poissonMatrix_gradient_repairedWaveDiscreteHamiltonian N (parametricWaveSpeed c ω) Δx z
end ParametricLinearWave

end Papers.arxiv_2508_11911
end
