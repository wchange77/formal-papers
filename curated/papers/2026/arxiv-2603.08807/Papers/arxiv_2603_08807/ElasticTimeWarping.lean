module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Time warping with Hellinger
   elasticity", arXiv:2603.08807 (v1), https://arxiv.org/abs/2603.08807. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2603_08807.WarpingLocalOpt

/-!
# Elastic Time Warping Algorithm

This module completes the formalization of Section 4 (`\label{algorithm}`, lines 321–364) of
Yuly Billig, *"Time warping with Hellinger elasticity"* (`arXiv:2603.08807v1`), in Lean with
standard axioms, building on `Papers.arxiv_2603_08807.Defs` (time grids, time series, and
`InterlacingPath`) and `Papers.arxiv_2603_08807.WarpingLocalOpt` (Propositions 8 and 9).

## Main declarations

* `Papers.arxiv_2603_08807.caseA_subinterval_sum_le`,
  `Papers.arxiv_2603_08807.caseAOptimalSubinterval`,
  `Papers.arxiv_2603_08807.caseA_optimal_integral_le`,
  `caseA_nonuniform_subinterval_discrepancy`: Proposition 10, optimal subinterval placement and
  integral bound when matching
  $f_i, \dots, f_{i+k-1}$ to $g_j$ on $[t_j, t_{j+1}]$, including the uniform-grid reduction and
  non-uniform grid counterexample.
* `Papers.arxiv_2603_08807.etwF`, `Papers.arxiv_2603_08807.etwG`,
  `Papers.arxiv_2603_08807.etwF_one_eq_etwG_one`, `Papers.arxiv_2603_08807.etwF_succ_sq`,
  `Papers.arxiv_2603_08807.etwG_succ_sq`: closed-form block weights $F_k(i, j)$ and $G_p(i, j)$
  with $O(1)$ incremental square updates.
* `Papers.arxiv_2603_08807.InterlacingPath.score`, `Papers.arxiv_2603_08807.etwV`,
  `Papers.arxiv_2603_08807.etwV_recurrence`,
  `Papers.arxiv_2603_08807.etwV_recurrence_j_eq_two`,
  `Papers.arxiv_2603_08807.etwV_recurrence_two_le_p`,
  `Papers.arxiv_2603_08807.InterlacingPath.score_le_etwV`,
  `Papers.arxiv_2603_08807.exists_interlacingPath_score_eq_etwV`: dynamic programming table
  $V(i, j)$, boundary and reduced recurrences, and dynamic programming optimality over admissible
  interlacing paths.
* `Papers.arxiv_2603_08807.etwCellOpCount`, `Papers.arxiv_2603_08807.etwCellOpCount_le`,
  `Papers.arxiv_2603_08807.etwV_transition_count_le`: $O(n m (n + m))$ transition count bound.

## Source correspondence

* Section 4, Proposition 10 (`\label{caseA}`, lines 321–333): `caseA_subinterval_sum_le`,
  `caseAOptimalSubinterval`, `caseA_optimal_subintervals_sum`,
  `caseA_optimal_subintervals_attain`, `caseA_optimal_subinterval_uniform_proportional`,
  `caseA_optimal_integral_le`, `caseA_nonuniform_subinterval_discrepancy`.
* Section 4, ETW recurrence and complexity (`\label{integral}`, lines 335–364): `etwF`, `etwG`,
  `etwF_one_eq_etwG_one`, `etwF_succ_sq`, `etwG_succ_sq`, `InterlacingPath.score`, `etwV`,
  `etwV_zero_zero`, `etwV_of_right_one`, `etwV_of_left_one`, `etwV_recurrence`,
  `etwV_recurrence_j_eq_two`, `etwV_recurrence_two_le_p`, `InterlacingPath.score_le_etwV`,
  `exists_interlacingPath_score_eq_etwV`, `etwCellOpCount`, `etwCellOpCount_le`,
  `etwV_transition_count_le`, `etwV_benchmarkSeriesTwo_unit`.
-/

public section

namespace Papers.arxiv_2603_08807

open MeasureTheory intervalIntegral

private lemma intervalIntegrable_of_eq_on_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (heq : ∀ τ ∈ Set.Ioo a b, f τ = g τ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hg_int : IntegrableOn g (Set.Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (hg.intervalIntegrable_of_Icc hab)
  exact hg_int.congr_fun (fun τ hτ => (heq τ hτ).symm) measurableSet_Ioo

private lemma intervalIntegrable_trans_range (τ : ℕ → ℝ) (f : ℝ → ℝ) :
    ∀ k : ℕ, (∀ l < k, IntervalIntegrable f volume (τ l) (τ (l + 1))) →
      IntervalIntegrable f volume (τ 0) (τ k)
  | 0, _ => IntervalIntegrable.refl
  | k + 1, hint =>
    (intervalIntegrable_trans_range τ f k (fun l hl => hint l (Nat.lt_succ_of_lt hl))).trans
      (hint k (Nat.lt_succ_self k))

private lemma integral_eq_sum_adjacent (τ : ℕ → ℝ) (f : ℝ → ℝ) :
    ∀ k : ℕ, (∀ l < k, IntervalIntegrable f volume (τ l) (τ (l + 1))) →
      ∫ u in τ 0..τ k, f u = ∑ l ∈ Finset.range k, ∫ u in τ l..τ (l + 1), f u
  | 0, _ => by simp
  | k + 1, hint => by
    have hk := intervalIntegrable_trans_range τ f k (fun l hl => hint l (Nat.lt_succ_of_lt hl))
    rw [Finset.sum_range_succ,
      ← integral_eq_sum_adjacent τ f k (fun l hl => hint l (Nat.lt_succ_of_lt hl)),
      intervalIntegral.integral_add_adjacent_intervals hk (hint k (Nat.lt_succ_self k))]

/-! ### Matching Multiple $f$-Subintervals to a Single $g$-Subinterval -/

/-- Discrete subinterval Cauchy-Schwarz bound for matching $f_i, \dots, f_{i+k-1}$ to $g_j$ across
subintervals of lengths $\Delta \tau_\ell \ge 0$ summing to $\Delta t = t_{j+1} - t_j$:
$$\sum_{\ell = 0}^{k-1} c_\ell \sqrt{\Delta s_\ell \, \Delta \tau_\ell}
  \le \sqrt{\Delta t \sum_{\ell = 0}^{k-1} \Delta s_\ell \, c_\ell^2}.$$ -/
theorem caseA_subinterval_sum_le {dt : ℝ} (ds dτ c : ℕ → ℝ) (k : ℕ)
    (hds : ∀ l < k, 0 ≤ ds l) (hdτ : ∀ l < k, 0 ≤ dτ l)
    (hsum : ∑ l ∈ Finset.range k, dτ l = dt) :
    ∑ l ∈ Finset.range k, c l * Real.sqrt (ds l * dτ l) ≤
      Real.sqrt (dt * ∑ l ∈ Finset.range k, ds l * c l ^ 2) := by
  have hrew : ∑ l ∈ Finset.range k, c l * Real.sqrt (ds l * dτ l) =
      ∑ l ∈ Finset.range k, (Real.sqrt (dτ l)) * (Real.sqrt (ds l) * c l) :=
    Finset.sum_congr rfl fun l hl => by
      rw [Real.sqrt_mul (hds l (Finset.mem_range.mp hl))]; ring
  have h1 : ∑ l ∈ Finset.range k, (Real.sqrt (dτ l)) ^ 2 = dt := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun l hl => Real.sq_sqrt (hdτ l (Finset.mem_range.mp hl))
  have h2 : ∑ l ∈ Finset.range k, (Real.sqrt (ds l) * c l) ^ 2 =
      ∑ l ∈ Finset.range k, ds l * c l ^ 2 :=
    Finset.sum_congr rfl fun l hl => by
      rw [mul_pow, Real.sq_sqrt (hds l (Finset.mem_range.mp hl))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun l => Real.sqrt (dτ l)) (fun l => Real.sqrt (ds l) * c l)
  rw [← hrew, h1, h2] at hcs; exact Real.le_sqrt_of_sq_le hcs

/-- Optimal subinterval length $\Delta \tau_\ell = \tau_{i+\ell+1} - \tau_{i+\ell}$ when matching
$f_i, \dots, f_{i+k-1}$ to $g_j$ on $[t_j, t_{j+1}]$, chosen proportional to
$\Delta s_\ell \, c_\ell^2 = (s_{i+\ell+1} - s_{i+\ell}) C(f_{i+\ell}, g_j)^2$. -/
noncomputable def caseAOptimalSubinterval (dt : ℝ) (ds c : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if (∑ m ∈ Finset.range k, ds m * c m ^ 2) = 0 then dt / k
  else dt * (ds l * c l ^ 2) / (∑ m ∈ Finset.range k, ds m * c m ^ 2)

/-- Unfolding lemma for `caseAOptimalSubinterval`. -/
theorem caseAOptimalSubinterval_def (dt : ℝ) (ds c : ℕ → ℝ) (k l : ℕ) :
    caseAOptimalSubinterval dt ds c k l =
      if (∑ m ∈ Finset.range k, ds m * c m ^ 2) = 0 then dt / k
      else dt * (ds l * c l ^ 2) / (∑ m ∈ Finset.range k, ds m * c m ^ 2) := by rfl

/-- Nonnegativity of `caseAOptimalSubinterval` when $0 \le \Delta t$ and $0 \le \Delta s_m$. -/
theorem caseA_optimal_subintervals_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (ds c : ℕ → ℝ) {k l : ℕ}
    (hl : l < k) (hds : ∀ m < k, 0 ≤ ds m) : 0 ≤ caseAOptimalSubinterval dt ds c k l := by
  rw [caseAOptimalSubinterval_def]
  have hS : 0 ≤ ∑ m ∈ Finset.range k, ds m * c m ^ 2 :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hds m (Finset.mem_range.mp hm)) (sq_nonneg _)
  split_ifs
  · exact div_nonneg hdt (Nat.cast_nonneg k)
  · exact div_nonneg (mul_nonneg hdt (mul_nonneg (hds l hl) (sq_nonneg _))) hS

/-- The optimal subinterval lengths $\Delta \tau_\ell$ sum to $\Delta t = t_{j+1} - t_j$. -/
theorem caseA_optimal_subintervals_sum (dt : ℝ) (ds c : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ l ∈ Finset.range k, caseAOptimalSubinterval dt ds c k l = dt := by
  simp only [caseAOptimalSubinterval_def]
  set S := ∑ m ∈ Finset.range k, ds m * c m ^ 2
  by_cases hS : S = 0
  · simp only [hS, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel₀ dt (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk))
  · simp only [hS, ↓reduceIte]
    have hrew : ∑ l ∈ Finset.range k, dt * (ds l * c l ^ 2) / S = S * (dt / S) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hrew, mul_div_cancel₀ dt hS]

/-- The optimal subinterval lengths $\Delta \tau_\ell$ proportional to $\Delta s_\ell \, c_\ell^2$
attain the Cauchy-Schwarz upper bound:
$$\sum_{\ell = 0}^{k-1} c_\ell \sqrt{\Delta s_\ell \, \Delta \tau_\ell}
  = \sqrt{\Delta t \sum_{\ell = 0}^{k-1} \Delta s_\ell \, c_\ell^2}.$$ -/
theorem caseA_optimal_subintervals_attain {dt : ℝ} (hdt : 0 ≤ dt) (ds c : ℕ → ℝ) (k : ℕ)
    (hds : ∀ m < k, 0 ≤ ds m) (hc : ∀ m < k, 0 ≤ c m) :
    ∑ l ∈ Finset.range k, c l * Real.sqrt (ds l * caseAOptimalSubinterval dt ds c k l) =
      Real.sqrt (dt * ∑ l ∈ Finset.range k, ds l * c l ^ 2) := by
  simp only [caseAOptimalSubinterval_def]
  set S := ∑ m ∈ Finset.range k, ds m * c m ^ 2
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hds m (Finset.mem_range.mp hm)) (sq_nonneg _)
  by_cases hS : S = 0
  · simp only [hS, ↓reduceIte, mul_zero, Real.sqrt_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun m hm =>
      mul_nonneg (hds m (Finset.mem_range.mp hm)) (sq_nonneg _)).mp hS
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases mul_eq_zero.mp (hz l hl) with h | h <;> [simp [h]; simp [sq_eq_zero_iff.mp h]]
  · simp only [hS, ↓reduceIte]
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
    have hrew : ∑ l ∈ Finset.range k, c l * Real.sqrt (ds l * (dt * (ds l * c l ^ 2) / S)) =
        ∑ l ∈ Finset.range k, (ds l * c l ^ 2) * (Real.sqrt dt / Real.sqrt S) :=
      Finset.sum_congr rfl fun l hl => by
        have hrad : ds l * (dt * (ds l * c l ^ 2) / S) = (dt * (ds l * c l) ^ 2) / S := by ring
        rw [hrad, Real.sqrt_div (mul_nonneg hdt (sq_nonneg _)), Real.sqrt_mul hdt,
          Real.sqrt_sq (mul_nonneg (hds l (Finset.mem_range.mp hl))
            (hc l (Finset.mem_range.mp hl)))]; ring
    rw [hrew, ← Finset.sum_mul]
    calc S * (Real.sqrt dt / Real.sqrt S)
      _ = (Real.sqrt S * Real.sqrt S) * (Real.sqrt dt / Real.sqrt S) := by
        rw [Real.mul_self_sqrt hS_nonneg]
      _ = Real.sqrt dt * Real.sqrt S := by field_simp [(Real.sqrt_pos.mpr hS_pos).ne']
      _ = Real.sqrt (dt * S) := (Real.sqrt_mul hdt S).symm

/-- On a uniform $s$-grid where $\Delta s_\ell = s_{i+\ell+1} - s_{i+\ell} = \Delta s > 0$ is
constant for $0 \le \ell < k$ (and $\sum_{m=0}^{k-1} c_m^2 \ne 0$), the optimal subinterval length
$\Delta \tau_\ell$ simplifies to $(t_{j+1} - t_j) \frac{c_\ell^2}{\sum_{m=0}^{k-1} c_m^2}$, i.e.,
proportional to $C(f_{i+\ell}, g_j)^2$. -/
theorem caseA_optimal_subinterval_uniform_proportional (dt ds₀ : ℝ) (ds c : ℕ → ℝ)
    {k l : ℕ} (hl : l < k) (hds₀ : 0 < ds₀) (hunif : ∀ m < k, ds m = ds₀)
    (hC_sum : ∑ m ∈ Finset.range k, c m ^ 2 ≠ 0) :
    caseAOptimalSubinterval dt ds c k l =
      (dt / (∑ m ∈ Finset.range k, c m ^ 2)) * c l ^ 2 := by
  rw [caseAOptimalSubinterval_def]
  have hS_eq : ∑ m ∈ Finset.range k, ds m * c m ^ 2 = ds₀ * ∑ m ∈ Finset.range k, c m ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => by rw [hunif m (Finset.mem_range.mp hm)]
  have hS_ne : ∑ m ∈ Finset.range k, ds m * c m ^ 2 ≠ 0 := by
    rw [hS_eq]; exact mul_ne_zero hds₀.ne' hC_sum
  simp only [hS_ne, ↓reduceIte]; rw [hS_eq, hunif l hl]
  have hds_ne : ds₀ ≠ 0 := hds₀.ne'; field_simp [hds_ne, hC_sum]

/-- When $\tau_i = t_j$ and $\tau_{i+k} = t_{j+1}$ ($k \ge 1$) with intermediate points
$t_j = \tau_0 \le \tau_1 \le \dots \le \tau_k = t_{j+1}$ and $\alpha(\tau_\ell) = s_{i+\ell}$, any
piecewise-$C^1$ parametrization $\alpha$ on $[t_j, t_{j+1}]$ satisfies
$$\int_{t_j}^{t_{j+1}} C(f(\alpha(\tau)), g(\tau)) \sqrt{\alpha'(\tau)} \, d\tau
  \le \sum_{\ell = 0}^{k-1} C(f_{i+\ell}, g_j)
    \sqrt{(s_{i+\ell+1} - s_{i+\ell})(\tau_{\ell+1} - \tau_\ell)}
  \le \sqrt{(t_{j+1} - t_j)
    \sum_{\ell = 0}^{k-1} (s_{i+\ell+1} - s_{i+\ell}) C(f_{i+\ell}, g_j)^2}.$$ -/
theorem caseA_optimal_integral_le {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j k : ℕ} (hik : i + k ≤ n) (hj : j < m) (τ : ℕ → ℝ)
    (hτ_start : τ 0 = tsG.grid.pt j) (hτ_end : τ k = tsG.grid.pt (j + 1))
    (hτ_mono : ∀ l < k, τ l ≤ τ (l + 1)) {α α' : ℝ → ℝ}
    (hα_pts : ∀ l ≤ k, α (τ l) = tsF.grid.pt (i + l))
    (hcont' : ∀ l < k, ContinuousOn α' (Set.Icc (τ l) (τ (l + 1))))
    (hderiv : ∀ l < k, ∀ u ∈ Set.Icc (τ l) (τ (l + 1)),
      HasDerivWithinAt α (α' u) (Set.Icc (τ l) (τ (l + 1))) u)
    (hnonneg : ∀ l < k, ∀ u ∈ Set.Icc (τ l) (τ (l + 1)), 0 ≤ α' u)
    (hα_range : ∀ l < k, ∀ u ∈ Set.Ioo (τ l) (τ (l + 1)),
      α u ∈ Set.Ico (tsF.grid.pt (i + l)) (tsF.grid.pt (i + l + 1)))
    (hC : ∀ l < k, 0 ≤ C (tsF.valAt (i + l)) (tsG.valAt j)) :
    ∫ u in tsG.grid.pt j..tsG.grid.pt (j + 1),
        C (tsF.eval (α u)) (tsG.eval u) * Real.sqrt (α' u) ≤
      Real.sqrt ((tsG.grid.pt (j + 1) - tsG.grid.pt j) * ∑ l ∈ Finset.range k,
        (tsF.grid.pt (i + l + 1) - tsF.grid.pt (i + l)) *
          (C (tsF.valAt (i + l)) (tsG.valAt j)) ^ 2) := by
  have hτ_mono_le : ∀ a b, a ≤ b → b ≤ k → τ a ≤ τ b := by
    intro a b hab hbk; induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hbk)).trans (hτ_mono b hbk)
  let f : ℝ → ℝ := fun u => C (tsF.eval (α u)) (tsG.eval u) * Real.sqrt (α' u)
  have hint : ∀ l < k, IntervalIntegrable f volume (τ l) (τ (l + 1)) := fun l hl => by
    refine intervalIntegrable_of_eq_on_Ioo (hτ_mono l hl)
      (g := fun u => C (tsF.valAt (i + l)) (tsG.valAt j) * Real.sqrt (α' u))
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (hcont' l hl)))
      fun u hu => ?_
    have hu_g : u ∈ Set.Ioo (tsG.grid.pt j) (tsG.grid.pt (j + 1)) :=
      ⟨lt_of_le_of_lt (hτ_start ▸ hτ_mono_le 0 l (Nat.zero_le l) hl.le) hu.1,
        lt_of_lt_of_le hu.2 (hτ_end ▸ hτ_mono_le (l + 1) k hl le_rfl)⟩
    dsimp [f]
    rw [tsF.eval_of_mem_Ico_pt (by omega) (hα_range l hl u hu), tsG.eval_of_mem_Ioo_pt hj hu_g]
  have hdecomp : ∫ u in tsG.grid.pt j..tsG.grid.pt (j + 1), f u =
      ∑ l ∈ Finset.range k, ∫ u in τ l..τ (l + 1), f u := by
    rw [← hτ_start, ← hτ_end]; exact integral_eq_sum_adjacent τ f k hint
  rw [hdecomp]
  let ds : ℕ → ℝ := fun l => tsF.grid.pt (i + l + 1) - tsF.grid.pt (i + l)
  let dτ : ℕ → ℝ := fun l => τ (l + 1) - τ l
  let c : ℕ → ℝ := fun l => C (tsF.valAt (i + l)) (tsG.valAt j)
  have hstep_le : ∑ l ∈ Finset.range k, ∫ u in τ l..τ (l + 1), f u ≤
      ∑ l ∈ Finset.range k, c l * Real.sqrt (ds l * dτ l) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hlk := Finset.mem_range.mp hl
    have hopt := linear_parametrization_optimal tsF tsG C (by omega) hj (hτ_mono l hlk)
      (hτ_start ▸ hτ_mono_le 0 l (Nat.zero_le l) hlk.le)
      (hτ_end ▸ hτ_mono_le (l + 1) k hlk le_rfl)
      (hcont' l hlk) (hderiv l hlk) (hnonneg l hlk) (hα_range l hlk) (hC l hlk)
    rw [hα_pts (l + 1) (Nat.succ_le_of_lt hlk), hα_pts l (Nat.le_of_lt hlk)] at hopt
    have hcomm : (τ (l + 1) - τ l) * (tsF.grid.pt (i + (l + 1)) - tsF.grid.pt (i + l)) =
        ds l * dτ l := by dsimp [ds, dτ]; rw [← Nat.add_assoc]; ring
    simpa [f, c, hcomm] using hopt
  have hsum_dτ : ∑ l ∈ Finset.range k, dτ l = tsG.grid.pt (j + 1) - tsG.grid.pt j := by
    rw [show ∑ l ∈ Finset.range k, dτ l = τ k - τ 0 from Finset.sum_range_sub τ k,
      hτ_start, hτ_end]
  exact hstep_le.trans (caseA_subinterval_sum_le ds dτ c k
    (fun l _ => tsF.grid.step_nonneg (i + l))
    (fun l hl => sub_nonneg.mpr (hτ_mono l hl)) hsum_dτ)

/-- Concrete non-uniform grid counterexample ($k = 2$, $\Delta s_0 = 1/4$, $\Delta s_1 = 3/4$,
$\Delta t = 1$, $c_0 = c_1 = 1$): on a non-uniform $s$-grid, choosing $\Delta \tau_\ell$
proportional purely to $c_\ell^2$ ($\Delta \tau_0 = \Delta \tau_1 = 1/2$) yields strictly less
than the true maximum $1 = \sqrt{\Delta t \sum_{\ell=0}^1 \Delta s_\ell c_\ell^2}$, whereas
choosing $\Delta \tau_\ell$ proportional to $\Delta s_\ell c_\ell^2$ ($\Delta \tau_0 = 1/4$,
$\Delta \tau_1 = 3/4$) attains the exact maximum $1$. -/
theorem caseA_nonuniform_subinterval_discrepancy :
    let ds : ℕ → ℝ := fun l => if l = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
    let c : ℕ → ℝ := fun _ => (1 : ℝ)
    let dτ_unweighted : ℕ → ℝ := fun _ => (1 / 2 : ℝ)
    (∑ l ∈ Finset.range 2, c l * Real.sqrt (ds l * dτ_unweighted l) <
      Real.sqrt (1 * ∑ l ∈ Finset.range 2, ds l * c l ^ 2)) ∧
    (∑ l ∈ Finset.range 2, c l * Real.sqrt (ds l * caseAOptimalSubinterval 1 ds c 2 l) =
      Real.sqrt (1 * ∑ l ∈ Finset.range 2, ds l * c l ^ 2)) := by
  intro ds c dτ_unweighted
  have hRHS : Real.sqrt (1 * ∑ l ∈ Finset.range 2, ds l * c l ^ 2) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; dsimp [ds, c]; norm_num
  constructor
  · rw [hRHS, Finset.sum_range_succ, Finset.sum_range_one]; dsimp [ds, c, dτ_unweighted]
    have hlt1 : Real.sqrt ((1 / 4 : ℝ) * (1 / 2)) < 9 / 25 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlt2 : Real.sqrt ((3 / 4 : ℝ) * (1 / 2)) < 16 / 25 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [one_mul]; linarith
  · exact caseA_optimal_subintervals_attain zero_le_one ds c 2
      (fun m _ => by dsimp [ds]; split_ifs <;> norm_num) (fun _ _ => zero_le_one)

/-! ### Elastic Time Warping Dynamic Programming Algorithm -/

/-- Block weight $F_k(i, j)$ matching $f_{i-k}, \dots, f_{i-1}$ to $g_{j-1}$ on $[t_{j-1}, t_j]$:
$$F_k(i, j) = \sqrt{(t_j - t_{j-1})
  \sum_{\ell = 0}^{k-1} (s_{i-\ell} - s_{i-\ell-1}) C(f_{i-\ell-1}, g_{j-1})^2}.$$ -/
noncomputable def etwF {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (k i j : ℕ) : ℝ :=
  Real.sqrt ((tsG.grid.pt j - tsG.grid.pt (j - 1)) * ∑ l ∈ Finset.range k,
    (tsF.grid.pt (i - l) - tsF.grid.pt (i - l - 1)) *
      (C (tsF.valAt (i - l - 1)) (tsG.valAt (j - 1))) ^ 2)

/-- Unfolding lemma for `etwF`. -/
theorem etwF_def {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (k i j : ℕ) :
    etwF tsF tsG C k i j =
      Real.sqrt ((tsG.grid.pt j - tsG.grid.pt (j - 1)) * ∑ l ∈ Finset.range k,
        (tsF.grid.pt (i - l) - tsF.grid.pt (i - l - 1)) *
          (C (tsF.valAt (i - l - 1)) (tsG.valAt (j - 1))) ^ 2) := by rfl

/-- Block weight $G_p(i, j)$ matching $g_{j-p}, \dots, g_{j-1}$ to $f_{i-1}$ on $[t_{j-p}, t_j]$:
$$G_p(i, j) = \sqrt{(s_i - s_{i-1})
  \sum_{\ell = 0}^{p-1} (t_{j-\ell} - t_{j-\ell-1}) C(f_{i-1}, g_{j-\ell-1})^2}.$$ -/
noncomputable def etwG {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (p i j : ℕ) : ℝ :=
  Real.sqrt ((tsF.grid.pt i - tsF.grid.pt (i - 1)) * ∑ l ∈ Finset.range p,
    (tsG.grid.pt (j - l) - tsG.grid.pt (j - l - 1)) *
      (C (tsF.valAt (i - 1)) (tsG.valAt (j - l - 1))) ^ 2)

/-- Unfolding lemma for `etwG`. -/
theorem etwG_def {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (p i j : ℕ) :
    etwG tsF tsG C p i j =
      Real.sqrt ((tsF.grid.pt i - tsF.grid.pt (i - 1)) * ∑ l ∈ Finset.range p,
        (tsG.grid.pt (j - l) - tsG.grid.pt (j - l - 1)) *
          (C (tsF.valAt (i - 1)) (tsG.valAt (j - l - 1))) ^ 2) := by rfl

/-- For unit block sizes $k = 1, p = 1$, the block weights coincide: $F_1(i, j) = G_1(i, j)$. -/
theorem etwF_one_eq_etwG_one {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (i j : ℕ) :
    etwF tsF tsG C 1 i j = etwG tsF tsG C 1 i j := by
  rw [etwF_def, etwG_def]; congr 1; simp only [Finset.sum_range_one, Nat.sub_zero]; ring

/-- Incremental $O(1)$ update relation for $F_{k+1}(i, j)^2$ from $F_k(i, j)^2$:
$$F_{k+1}(i, j)^2 = F_k(i, j)^2
  + (t_j - t_{j-1})(s_{i-k} - s_{i-k-1}) C(f_{i-k-1}, g_{j-1})^2.$$ -/
theorem etwF_succ_sq {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (k i j : ℕ) :
    etwF tsF tsG C (k + 1) i j ^ 2 = etwF tsF tsG C k i j ^ 2 +
      (tsG.grid.pt j - tsG.grid.pt (j - 1)) * (tsF.grid.pt (i - k) - tsF.grid.pt (i - k - 1)) *
        (C (tsF.valAt (i - k - 1)) (tsG.valAt (j - 1))) ^ 2 := by
  simp only [etwF_def]
  have hdt : 0 ≤ tsG.grid.pt j - tsG.grid.pt (j - 1) :=
    sub_nonneg.mpr (tsG.grid.pt_mono (Nat.sub_le j 1))
  have hterm : ∀ l : ℕ, 0 ≤ (tsF.grid.pt (i - l) - tsF.grid.pt (i - l - 1)) *
      (C (tsF.valAt (i - l - 1)) (tsG.valAt (j - 1))) ^ 2 := fun l =>
    mul_nonneg (sub_nonneg.mpr (tsF.grid.pt_mono (Nat.sub_le (i - l) 1))) (sq_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg hdt (Finset.sum_nonneg fun l _ => hterm l)),
    Real.sq_sqrt (mul_nonneg hdt (Finset.sum_nonneg fun l _ => hterm l)),
    Finset.sum_range_succ]; ring

/-- Incremental $O(1)$ update relation for $G_{p+1}(i, j)^2$ from $G_p(i, j)^2$:
$$G_{p+1}(i, j)^2 = G_p(i, j)^2
  + (s_i - s_{i-1})(t_{j-p} - t_{j-p-1}) C(f_{i-1}, g_{j-p-1})^2.$$ -/
theorem etwG_succ_sq {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (p i j : ℕ) :
    etwG tsF tsG C (p + 1) i j ^ 2 = etwG tsF tsG C p i j ^ 2 +
      (tsF.grid.pt i - tsF.grid.pt (i - 1)) * (tsG.grid.pt (j - p) - tsG.grid.pt (j - p - 1)) *
        (C (tsF.valAt (i - 1)) (tsG.valAt (j - p - 1))) ^ 2 := by
  simp only [etwG_def]
  have hds : 0 ≤ tsF.grid.pt i - tsF.grid.pt (i - 1) :=
    sub_nonneg.mpr (tsF.grid.pt_mono (Nat.sub_le i 1))
  have hterm : ∀ l : ℕ, 0 ≤ (tsG.grid.pt (j - l) - tsG.grid.pt (j - l - 1)) *
      (C (tsF.valAt (i - 1)) (tsG.valAt (j - l - 1))) ^ 2 := fun l =>
    mul_nonneg (sub_nonneg.mpr (tsG.grid.pt_mono (Nat.sub_le (j - l) 1))) (sq_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg hds (Finset.sum_nonneg fun l _ => hterm l)),
    Real.sq_sqrt (mul_nonneg hds (Finset.sum_nonneg fun l _ => hterm l)),
    Finset.sum_range_succ]; ring

/-- Total similarity score accumulated along an admissible interlacing block path. -/
noncomputable def InterlacingPath.score {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) :
    {i j : ℕ} → InterlacingPath i j → ℝ
  | _, _, .nil => 0
  | i, j, .stepA (k := k) _ _ _ prev => prev.score tsF tsG C + etwF tsF tsG C k i j
  | i, j, .stepB (p := p) _ _ _ prev => prev.score tsF tsG C + etwG tsF tsG C p i j

/-- Score of the empty interlacing path `.nil`. -/
@[simp]
theorem InterlacingPath.score_nil {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) :
    (InterlacingPath.nil).score tsF tsG C = 0 := by rfl

/-- Score of a `stepA` extension of an interlacing path. -/
@[simp]
theorem InterlacingPath.score_stepA {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i₀ j₀ k i j : ℕ} (hk : 1 ≤ k) (hi : i₀ + k = i) (hj : j₀ + 1 = j)
    (prev : InterlacingPath i₀ j₀) :
    (InterlacingPath.stepA hk hi hj prev).score tsF tsG C =
      prev.score tsF tsG C + etwF tsF tsG C k i j := by rfl

/-- Score of a `stepB` extension of an interlacing path. -/
@[simp]
theorem InterlacingPath.score_stepB {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i₀ j₀ p i j : ℕ} (hp : 1 ≤ p) (hi : i₀ + 1 = i) (hj : j₀ + p = j)
    (prev : InterlacingPath i₀ j₀) :
    (InterlacingPath.stepB hp hi hj prev).score tsF tsG C =
      prev.score tsF tsG C + etwG tsF tsG C p i j := by rfl

/-- Unfolding lemma for `InterlacingPath.score`. -/
theorem InterlacingPath.score_def {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) :
    ∀ {i j : ℕ} (P : InterlacingPath i j),
      P.score tsF tsG C = match P with
        | .nil => 0
        | .stepA (i := i') (j := j') (k := k) _ _ _ prev =>
            prev.score tsF tsG C + etwF tsF tsG C k i' j'
        | .stepB (i := i') (j := j') (p := p) _ _ _ prev =>
            prev.score tsF tsG C + etwG tsF tsG C p i' j'
  | _, _, .nil | _, _, .stepA _ _ _ _ | _, _, .stepB _ _ _ _ => rfl

/-- Dynamic programming value $V(i, j)$ of the Elastic Time Warping algorithm, giving the
maximum similarity integral on $[0, t_j]$ over admissible interlacing parametrizations with
$\alpha(t_j) = s_i$. -/
noncomputable def etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (i j : ℕ) : ℝ :=
  if h0 : i = 0 ∨ j = 0 then 0
  else if hj1 : j = 1 then etwF tsF tsG C i i 1
  else if hi1 : i = 1 then etwG tsF tsG C j 1 j
  else
    max
      ((Finset.Ico 1 i).sup' (by rw [Finset.nonempty_Ico]; omega)
        (fun k => etwV tsF tsG C (i - k) (j - 1) + etwF tsF tsG C k i j))
      ((Finset.Ico 1 j).sup' (by rw [Finset.nonempty_Ico]; omega)
        (fun p => etwV tsF tsG C (i - 1) (j - p) + etwG tsF tsG C p i j))
termination_by i + j

/-- Basis of the Elastic Time Warping recurrence: $V(0, 0) = 0$. -/
@[simp]
theorem etwV_zero_zero {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) :
    etwV tsF tsG C 0 0 = 0 := by rw [etwV]; simp

/-- Boundary case $j = 1$ ($i \ge 1$) of the ETW recurrence:
$V(i, 1) = V(0, 0) + F_i(i, 1) = F_i(i, 1)$. -/
theorem etwV_of_right_one {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    etwV tsF tsG C i 1 = etwF tsF tsG C i i 1 := by
  rw [etwV]; simp [show i ≠ 0 by omega]

/-- Boundary case $i = 1$ ($j \ge 1$) of the ETW recurrence:
$V(1, j) = V(0, 0) + G_j(1, j) = G_j(1, j)$. -/
theorem etwV_of_left_one {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    etwV tsF tsG C 1 j = etwG tsF tsG C j 1 j := by
  rw [etwV]; by_cases hj1 : j = 1
  · subst hj1; simp [etwF_one_eq_etwG_one]
  · simp [show j ≠ 0 by omega, hj1]

/-- Interior recurrence relation of the Elastic Time Warping algorithm for $i > 1$ and $j > 1$:
$$V(i, j) = \max\left(
  \max_{1 \le k < i} \{V(i - k, j - 1) + F_k(i, j)\},
  \max_{1 \le p < j} \{V(i - 1, j - p) + G_p(i, j)\}\right).$$ -/
theorem etwV_recurrence {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j : ℕ} (hi : 1 < i) (hj : 1 < j) :
    etwV tsF tsG C i j =
      max
        ((Finset.Ico 1 i).sup' (by rw [Finset.nonempty_Ico]; omega)
          (fun k => etwV tsF tsG C (i - k) (j - 1) + etwF tsF tsG C k i j))
        ((Finset.Ico 1 j).sup' (by rw [Finset.nonempty_Ico]; omega)
          (fun p => etwV tsF tsG C (i - 1) (j - p) + etwG tsF tsG C p i j)) := by
  rw [etwV]
  simp [show i ≠ 0 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega, show i ≠ 1 by omega]

/-- Boundary case $j = 2$ ($i > 1$) of the reduced ETW recurrence: since $2 \le p < 2$ is empty
and $G_1(i, 2) = F_1(i, 2)$, only the $F_k$ branch ($1 \le k < i$) remains. -/
theorem etwV_recurrence_j_eq_two {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i : ℕ} (hi : 1 < i) :
    etwV tsF tsG C i 2 =
      (Finset.Ico 1 i).sup' (by rw [Finset.nonempty_Ico]; exact hi)
        (fun k => etwV tsF tsG C (i - k) 1 + etwF tsF tsG C k i 2) := by
  rw [etwV_recurrence tsF tsG C hi (by decide)]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  simp only [hIco, Finset.sup'_singleton]
  have hle : etwV tsF tsG C (i - 1) (2 - 1) + etwG tsF tsG C 1 i 2 ≤
      (Finset.Ico 1 i).sup' (by rw [Finset.nonempty_Ico]; exact hi)
        (fun k => etwV tsF tsG C (i - k) 1 + etwF tsF tsG C k i 2) := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, ← etwF_one_eq_etwG_one]
    exact Finset.le_sup' (f := fun k => etwV tsF tsG C (i - k) 1 + etwF tsF tsG C k i 2)
      (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩)
  exact max_eq_left hle

/-- Because $F_1(i, j) = G_1(i, j)$, the $p = 1$ transition in `etwV_recurrence` is already
covered by the $k = 1$ transition, so for $i > 1$ and $j > 2$ the second maximum may be
restricted to $2 \le p < j$. -/
theorem etwV_recurrence_two_le_p {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j : ℕ} (hi : 1 < i) (hj : 2 < j) :
    etwV tsF tsG C i j =
      max
        ((Finset.Ico 1 i).sup' (by rw [Finset.nonempty_Ico]; omega)
          (fun k => etwV tsF tsG C (i - k) (j - 1) + etwF tsF tsG C k i j))
        ((Finset.Ico 2 j).sup' (by rw [Finset.nonempty_Ico]; omega)
          (fun p => etwV tsF tsG C (i - 1) (j - p) + etwG tsF tsG C p i j)) := by
  rw [etwV_recurrence tsF tsG C hi (by omega)]
  refine le_antisymm (max_le (le_max_left _ _) (Finset.sup'_le _ _ fun p hp => ?_))
    (max_le (le_max_left _ _) (le_trans (Finset.sup'_le _ _ fun p hp => ?_) (le_max_right _ _)))
  · rw [Finset.mem_Ico] at hp; rcases eq_or_lt_of_le hp.1 with rfl | hp2
    · refine le_trans ?_ (le_max_left _ _); rw [← etwF_one_eq_etwG_one]
      exact Finset.le_sup' (f := fun k => etwV tsF tsG C (i - k) (j - 1) + etwF tsF tsG C k i j)
        (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩)
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup'
        (f := fun p' => etwV tsF tsG C (i - 1) (j - p') + etwG tsF tsG C p' i j)
        (Finset.mem_Ico.mpr ⟨hp2, hp.2⟩)
  · rw [Finset.mem_Ico] at hp
    exact Finset.le_sup'
      (f := fun p' => etwV tsF tsG C (i - 1) (j - p') + etwG tsF tsG C p' i j)
      (Finset.mem_Ico.mpr ⟨by omega, hp.2⟩)

/-- Every admissible interlacing path `P : InterlacingPath i j` has score bounded above by the
dynamic programming value `etwV tsF tsG C i j`. -/
theorem InterlacingPath.score_le_etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ)
    {i j : ℕ} (P : InterlacingPath i j) : P.score tsF tsG C ≤ etwV tsF tsG C i j := by
  induction P with
  | nil => simp
  | @stepA i₀ j₀ k i j hk hi hj prev ih =>
    subst hi; subst hj; rcases prev.zero_or_pos with ⟨rfl, rfl⟩ | ⟨hi₀, hj₀⟩
    · cases prev <;> [simp [etwV_of_right_one tsF tsG C hk]; omega; omega]
    · rw [InterlacingPath.score_stepA, etwV_recurrence tsF tsG C (by omega) (by omega)]
      refine le_trans (add_le_add_left ih _) (le_trans ?_ (le_max_left _ _))
      have hk_mem : k ∈ Finset.Ico 1 (i₀ + k) := Finset.mem_Ico.mpr ⟨hk, by omega⟩
      have hterm := Finset.le_sup' (f := fun k' =>
        etwV tsF tsG C (i₀ + k - k') (j₀ + 1 - 1) + etwF tsF tsG C k' (i₀ + k) (j₀ + 1)) hk_mem
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hterm; exact hterm
  | @stepB i₀ j₀ p i j hp hi hj prev ih =>
    subst hi; subst hj; rcases prev.zero_or_pos with ⟨rfl, rfl⟩ | ⟨hi₀, hj₀⟩
    · cases prev <;> [simp [etwV_of_left_one tsF tsG C hp]; omega; omega]
    · rw [InterlacingPath.score_stepB, etwV_recurrence tsF tsG C (by omega) (by omega)]
      refine le_trans (add_le_add_left ih _) (le_trans ?_ (le_max_right _ _))
      have hp_mem : p ∈ Finset.Ico 1 (j₀ + p) := Finset.mem_Ico.mpr ⟨hp, by omega⟩
      have hterm := Finset.le_sup' (f := fun p' =>
        etwV tsF tsG C (i₀ + 1 - 1) (j₀ + p - p') + etwG tsF tsG C p' (i₀ + 1) (j₀ + p)) hp_mem
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hterm; exact hterm

private lemma exists_interlacingPath_aux {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) :
    ∀ s i j : ℕ, i + j ≤ s → ((i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ 1 ≤ j)) →
      ∃ P : InterlacingPath i j, P.score tsF tsG C = etwV tsF tsG C i j
  | 0, i, j, hs, hij => by
    rcases hij with ⟨rfl, rfl⟩ | ⟨hi, _⟩ <;> [exact ⟨.nil, by simp⟩; omega]
  | s + 1, i, j, hs, hij => by
    rcases hij with ⟨rfl, rfl⟩ | ⟨hi, hj⟩
    · exact ⟨.nil, by simp⟩
    · by_cases hj1 : j = 1
      · subst hj1
        exact ⟨.stepA hi (Nat.zero_add i) rfl .nil, by simp [etwV_of_right_one tsF tsG C hi]⟩
      · by_cases hi1 : i = 1
        · subst hi1
          exact ⟨.stepB hj rfl (Nat.zero_add j) .nil, by simp [etwV_of_left_one tsF tsG C hj]⟩
        · obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup'
            (Finset.nonempty_Ico.mpr (by omega : 1 < i))
            (fun k' => etwV tsF tsG C (i - k') (j - 1) + etwF tsF tsG C k' i j)
          obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup'
            (Finset.nonempty_Ico.mpr (by omega : 1 < j))
            (fun p' => etwV tsF tsG C (i - 1) (j - p') + etwG tsF tsG C p' i j)
          rw [Finset.mem_Ico] at hk_mem hp_mem
          rw [etwV_recurrence tsF tsG C (by omega) (by omega), hk_eq, hp_eq]
          rcases le_total (etwV tsF tsG C (i - k) (j - 1) + etwF tsF tsG C k i j)
              (etwV tsF tsG C (i - 1) (j - p) + etwG tsF tsG C p i j) with hle | hle
          · rw [max_eq_right hle]
            obtain ⟨prev, hprev⟩ := exists_interlacingPath_aux tsF tsG C s (i - 1) (j - p)
              (by omega) (Or.inr ⟨by omega, by omega⟩)
            exact ⟨.stepB hp_mem.1 (by omega) (by omega) prev, by simp [hprev]⟩
          · rw [max_eq_left hle]
            obtain ⟨prev, hprev⟩ := exists_interlacingPath_aux tsF tsG C s (i - k) (j - 1)
              (by omega) (Or.inr ⟨by omega, by omega⟩)
            exact ⟨.stepA hk_mem.1 (by omega) (by omega) prev, by simp [hprev]⟩

/-- Dynamic programming optimality: for every reachable grid state $(i, j)$
(either $(0, 0)$ or $i \ge 1 \wedge j \ge 1$), there exists an admissible interlacing path
`P : InterlacingPath i j` whose score attains `etwV tsF tsG C i j`. -/
theorem exists_interlacingPath_score_eq_etwV {X : Type*} {n m : ℕ}
    (tsF : TimeSeries X n) (tsG : TimeSeries X m) (C : X → X → ℝ) (i j : ℕ)
    (hij : (i = 0 ∧ j = 0) ∨ (1 ≤ i ∧ 1 ≤ j)) :
    ∃ P : InterlacingPath i j, P.score tsF tsG C = etwV tsF tsG C i j :=
  exists_interlacingPath_aux tsF tsG C (i + j) i j le_rfl hij

/-- Number of transition / incremental-weight operations evaluated at dynamic programming cell
$(i, j)$: $i$ updates when $j = 1$ (resp. $1 \le k < i$ when $j > 1$) plus $j$ updates when
$i = 1$ (resp. $2 \le p < j$ when $i > 1$). -/
def etwCellOpCount (i j : ℕ) : ℕ :=
  (if j = 1 then i else (Finset.Ico 1 i).card) + (if i = 1 then j else (Finset.Ico 2 j).card)

/-- Unfolding lemma for `etwCellOpCount`. -/
theorem etwCellOpCount_def (i j : ℕ) :
    etwCellOpCount i j =
      (if j = 1 then i else (Finset.Ico 1 i).card) +
        (if i = 1 then j else (Finset.Ico 2 j).card) := by rfl

/-- Per-cell complexity bound: for $i \le n$ and $j \le m$, cell $(i, j)$ evaluates at most
$n + m$ transitions and incremental weight updates. -/
theorem etwCellOpCount_le {i j n m : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    etwCellOpCount i j ≤ n + m := by
  rw [etwCellOpCount_def]
  have h1 : (if j = 1 then i else (Finset.Ico 1 i).card) ≤ i := by split_ifs <;> simp
  have h2 : (if i = 1 then j else (Finset.Ico 2 j).card) ≤ j := by split_ifs <;> simp
  omega

/-- Cubic time complexity of the Elastic Time Warping algorithm: summing the per-cell transition
counts over all $1 \le i \le n$ and $1 \le j \le m$ yields at most $n m (n + m)$ operations. -/
theorem etwV_transition_count_le (n m : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, etwCellOpCount i j ≤ n * m * (n + m) := by
  calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, etwCellOpCount i j
    _ ≤ ∑ _ ∈ Finset.Icc 1 n, ∑ _ ∈ Finset.Icc 1 m, (n + m) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        etwCellOpCount_le (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hj).2
    _ = n * m * (n + m) := by simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_assoc]

/-! ### Concrete Benchmark Example ($n = 2, m = 2$) -/

/-- Explicit uniform 2-step partition $0 < 1/2 < 1$ of $[0, 1]$. -/
noncomputable def uniformGridTwo : TimeGrid 2 where
  pts := ![0, (1 / 2 : ℝ), 1]
  pts_zero := rfl
  pts_last := rfl
  strictMono := by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ ; norm_num

/-- Grid point vector of `uniformGridTwo`. -/
theorem uniformGridTwo_pts : uniformGridTwo.pts = ![0, (1 / 2 : ℝ), 1] := by rfl

/-- Concrete benchmark time series of length $n = 2$ on `uniformGridTwo`. -/
noncomputable def benchmarkSeriesTwo (v₀ v₁ : ℝ) : TimeSeries ℝ 2 where
  grid := uniformGridTwo
  val := ![v₀, v₁]

/-- Underlying grid of `benchmarkSeriesTwo`. -/
theorem benchmarkSeriesTwo_grid (v₀ v₁ : ℝ) :
    (benchmarkSeriesTwo v₀ v₁).grid = uniformGridTwo := by rfl

/-- Underlying value vector of `benchmarkSeriesTwo`. -/
theorem benchmarkSeriesTwo_val (v₀ v₁ : ℝ) :
    (benchmarkSeriesTwo v₀ v₁).val = ![v₀, v₁] := by rfl

/-- Non-vacuity benchmark: on two 2-step time series over $0 < 1/2 < 1$ with unit similarity
kernel $C \equiv 1$, the Elastic Time Warping dynamic program evaluates to $V(2, 2) = 1$. -/
theorem etwV_benchmarkSeriesTwo_unit :
    etwV (benchmarkSeriesTwo 0 1) (benchmarkSeriesTwo 0 1) (fun _ _ => (1 : ℝ)) 2 2 = 1 := by
  let ts := benchmarkSeriesTwo 0 1
  let C1 : ℝ → ℝ → ℝ := fun _ _ => 1
  have hpt1 : ts.grid.pt 1 = 1 / 2 := by
    change ts.grid.pt (1 : Fin 3).val = 1 / 2; rw [TimeGrid.pt_coe]
    simp [ts, benchmarkSeriesTwo_grid, uniformGridTwo_pts]
  have hF111 : etwF ts ts C1 1 1 1 = 1 / 2 := by
    rw [etwF_def, Finset.sum_range_one]
    simp only [C1, Nat.sub_zero, Nat.sub_self, ts.grid.pt_zero, hpt1, sub_zero, one_pow,
      mul_one]
    rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hF122 : etwF ts ts C1 1 2 2 = 1 / 2 := by
    rw [etwF_def, Finset.sum_range_one]
    simp only [C1, Nat.sub_zero, hpt1, ts.grid.pt_last, one_pow, mul_one]
    rw [show (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hV11 : etwV ts ts C1 1 1 = 1 / 2 := by rw [etwV_of_right_one _ _ _ le_rfl, hF111]
  change etwV ts ts C1 2 2 = 1; rw [etwV_recurrence _ _ _ (by decide) (by decide)]
  simp only [show Finset.Ico 1 2 = {1} from rfl, Finset.sup'_singleton, hV11,
    ← etwF_one_eq_etwG_one, hF122]
  norm_num

end Papers.arxiv_2603_08807
