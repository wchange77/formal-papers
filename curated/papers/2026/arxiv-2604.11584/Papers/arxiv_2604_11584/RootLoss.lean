module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11584.Relaxation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Closed-Form Root Perspective Loss, Full Cut Redundancy, and $C^1$ Derivative

This module formalizes the three-piece closed-form expression $\bar{\phi}(r; d)$ of the root-node
perspective subproblem, its comparison against the capped quadratic loss $\phi_{\mathrm{cap}}$,
the characterization of all 1D unconstrained-cut minimizers, the full $n$-dimensional redundancy of
both the linear threshold cuts `(9a)` and the residual band cuts `(9b)` at the root node
(`prop:relaxationHA`), and the continuous differentiability ($C^1$ regularity) of $\bar{\phi}$ on
$\mathbb{R}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.phiBar`, `Papers.arxiv_2604_11584.phiBarDeriv`,
  `Papers.arxiv_2604_11584.phiBar_le_cappedLoss`,
  `Papers.arxiv_2604_11584.phiBar_lt_cappedLoss_iff`: explicit three-piece closed-form root loss
  $\bar{\phi}(r; \mu, d)$, its derivative $\bar{\phi}'(r; \mu, d)$, and comparison with
  `cappedLoss`.
* `Papers.arxiv_2604_11584.prop_perspectiveLoss`,
  `Papers.arxiv_2604_11584.IsPhi1DNoCutsFeasible`,
  `Papers.arxiv_2604_11584.prop_relaxationHA_noCuts`,
  `Papers.arxiv_2604_11584.phi1D_noCuts_opt_characterization`,
  `Papers.arxiv_2604_11584.isPhi1DFeasible_of_noCuts_opt`: closed-form identity
  $\phi(r; 0, 0, 1, 1, d) = \bar{\phi}(r; \mu, d)$ and characterization of all 1D unconstrained-cut
  minimizers.
* `Papers.arxiv_2604_11584.prop_relaxationHA`,
  `Papers.arxiv_2604_11584.IsPerspHANoCutsRelaxFeasible`,
  `Papers.arxiv_2604_11584.IsPerspHARelaxOptimal`,
  `Papers.arxiv_2604_11584.IsPerspHANoCutsRelaxOptimal`,
  `Papers.arxiv_2604_11584.prop_relaxationHA_full`: 1D and full $n$-dimensional redundancy of
  `(9a)` and `(9b)` at the root node (`prop:relaxationHA`), including optimal-value and
  optimal-solution-set coincidence.
* `Papers.arxiv_2604_11584.hasDerivAt_phiBar`,
  `Papers.arxiv_2604_11584.continuous_phiBarDeriv`: global differentiability of $\bar{\phi}$ with
  continuous derivative $\bar{\phi}'$ on $\mathbb{R}$.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
216–222), `Sections/Optimization.tex` (lines 72–81), and
`Sections/appendix.tex` (lines 106–208):
* `Optimization.tex`, `prop:perspectiveLoss` (Proposition 7, lines 72–81) and
  `Mathemetical_Formulation.tex`, `prop:relaxationHA` (Proposition 4, lines 216–222):
  `phiBar`, `phiBarDeriv`, `phiBar_le_cappedLoss`, `phiBar_lt_cappedLoss_iff`,
  `prop_perspectiveLoss`, `IsPhi1DNoCutsFeasible`, `prop_relaxationHA_noCuts`,
  `phi1D_noCuts_opt_characterization`, `isPhi1DFeasible_of_noCuts_opt`, `prop_relaxationHA`,
  `IsPerspHANoCutsRelaxFeasible`, `IsPerspHARelaxOptimal`, `IsPerspHANoCutsRelaxOptimal`,
  `prop_relaxationHA_full`, `hasDerivAt_phiBar`, `continuous_phiBarDeriv`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2604_11584

/-- Explicit closed-form root perspective loss `phiBar μ d r`. -/
def phiBar (μ d r : ℝ) : ℝ :=
  if |r| ≤ 2 * Real.sqrt (μ * d) then (1 / 2 : ℝ) * r ^ 2
  else if |r| ≤ Real.sqrt (μ / d) then
    (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)
  else μ

theorem phiBar_def (μ d r : ℝ) :
    phiBar μ d r =
      if |r| ≤ 2 * Real.sqrt (μ * d) then (1 / 2 : ℝ) * r ^ 2
      else if |r| ≤ Real.sqrt (μ / d) then
        (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)
      else μ := by rfl

/-- Explicit derivative `phiBarDeriv(r; μ, d)` of `phiBar` on `ℝ`. -/
def phiBarDeriv (μ d r : ℝ) : ℝ :=
  if |r| ≤ 2 * Real.sqrt (μ * d) then r
  else if |r| ≤ Real.sqrt (μ / d) then
    (-2 * d * r + 2 * Real.sqrt (μ * d) * (if 0 ≤ r then (1 : ℝ) else -1)) / (1 - 2 * d)
  else 0

lemma phiBar_real_lower {μ d r wM wP zM zP : ℝ} (hμ : 0 < μ) (hd0 : 0 < d)
    (hd1 : d < 1 / 2) (hzM : 0 ≤ zM) (hzP : 0 ≤ zP)
    (hzsum : zM + zP ≤ 1) (hP : zP = 0 → wP = 0) (hM : zM = 0 → wM = 0) :
    phiBar μ d r ≤
      (1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 +
        d * (if zP = 0 then 0 else wP ^ 2 / zP) +
        d * (if zM = 0 then 0 else wM ^ 2 / zM) := by
  let w := wP - wM
  let z := zM + zP
  let tP := if zP = 0 then 0 else wP ^ 2 / zP
  let tM := if zM = 0 then 0 else wM ^ 2 / zM
  have htP_nn : 0 ≤ tP := by dsimp only [tP]; split_ifs <;> first | exact le_rfl | positivity
  have htM_nn : 0 ≤ tM := by dsimp only [tM]; split_ifs <;> first | exact le_rfl | positivity
  have hsqP : wP ^ 2 ≤ tP * zP := by
    rcases eq_or_lt_of_le hzP with h0 | hp
    · simp [← h0, hP h0.symm]
    · dsimp only [tP]; simp [hp.ne']
  have hsqM : wM ^ 2 ≤ tM * zM := by
    rcases eq_or_lt_of_le hzM with h0 | hp
    · simp [← h0, hM h0.symm]
    · dsimp only [tM]; simp [hp.ne']
  rcases eq_or_lt_of_le (add_nonneg hzM hzP) with hz0 | hz_pos
  · have hzM0 : zM = 0 := by linarith
    have hzP0 : zP = 0 := by linarith
    have hwM0 : wM = 0 := hM hzM0
    have hwP0 : wP = 0 := hP hzP0
    simp only [hzM0, hzP0, hwM0, hwP0, sub_zero, add_zero, mul_zero, ↓reduceIte,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    dsimp only [phiBar]
    split_ifs with h1 h2
    · linarith
    · have h1d_pos : 0 < 1 - 2 * d := by linarith
      have hnum : (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) ≤
          (1 / 2 : ℝ) * r ^ 2 * (1 - 2 * d) := by
        have hsq : 0 ≤ (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 := by positivity
        have hrt : Real.sqrt (μ * d) ^ 2 = μ * d := Real.sq_sqrt (by positivity)
        have habs : |r| ^ 2 = r ^ 2 := sq_abs r
        linarith [show (1 / 2 : ℝ) * r ^ 2 * (1 - 2 * d) -
            (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) =
            (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 by
          calc (1 / 2 : ℝ) * r ^ 2 * (1 - 2 * d) -
                (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d)
              = (1 / 2 : ℝ) * |r| ^ 2 - 2 * Real.sqrt (μ * d) * |r| + 2 * (μ * d) := by
                rw [habs]; ring
            _ = (1 / 2 : ℝ) * |r| ^ 2 - 2 * Real.sqrt (μ * d) * |r| +
                2 * Real.sqrt (μ * d) ^ 2 := by rw [hrt]
            _ = (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 := by ring]
      exact (div_le_iff₀ h1d_pos).mpr hnum
    · have hgt : Real.sqrt (μ / d) < |r| := lt_of_not_ge h2
      have hr2 : μ / d < r ^ 2 := by
        have h1 : (Real.sqrt (μ / d)) ^ 2 < |r| ^ 2 := by nlinarith [Real.sqrt_nonneg (μ / d)]
        rw [Real.sq_sqrt (by positivity), sq_abs] at h1
        exact h1
      have h2d : μ ≤ μ / (2 * d) :=
        (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr (by nlinarith)
      have hr2' : μ < d * r ^ 2 := by
        have := (div_lt_iff₀ hd0).mp hr2; linarith
      nlinarith [show (1 / 2 : ℝ) * r ^ 2 = μ / (2 * d) + (d * r ^ 2 - μ) / (2 * d) by
        have hd_ne : d ≠ 0 := hd0.ne'; field_simp; ring,
        show (0 : ℝ) < (d * r ^ 2 - μ) / (2 * d) by positivity]
  · have hcs : w ^ 2 / z ≤ tP + tM := by
      have h1 : (wP - wM) ^ 2 ≤ (tP + tM) * (zP + zM) := by
        have hsub : 0 ≤ tP * zM + tM * zP - 2 * |wP * wM| := by
          have hmul : (wP * wM) ^ 2 ≤ (tP * zM) * (tM * zP) := by
            calc (wP * wM) ^ 2 = wP ^ 2 * wM ^ 2 := by ring
              _ ≤ (tP * zP) * (tM * zM) := mul_le_mul hsqP hsqM (sq_nonneg _)
                  (mul_nonneg htP_nn hzP)
              _ = (tP * zM) * (tM * zP) := by ring
          have habs : |wP * wM| ≤ Real.sqrt ((tP * zM) * (tM * zP)) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hmul
          have ham : 2 * Real.sqrt ((tP * zM) * (tM * zP)) ≤ tP * zM + tM * zP := by
            calc 2 * Real.sqrt ((tP * zM) * (tM * zP))
                = 2 * (Real.sqrt (tP * zM) * Real.sqrt (tM * zP)) := by
                  rw [Real.sqrt_mul (mul_nonneg htP_nn hzM)]
              _ = 2 * Real.sqrt (tP * zM) * Real.sqrt (tM * zP) := by ring
              _ ≤ tP * zM + tM * zP := by
                  have := two_mul_le_add_sq (Real.sqrt (tP * zM)) (Real.sqrt (tM * zP))
                  rwa [Real.sq_sqrt (mul_nonneg htP_nn hzM),
                    Real.sq_sqrt (mul_nonneg htM_nn hzP)] at this
          linarith
        have hneg : -2 * (wP * wM) ≤ 2 * |wP * wM| := by linarith [neg_abs_le (wP * wM)]
        calc (wP - wM) ^ 2 = wP ^ 2 - 2 * (wP * wM) + wM ^ 2 := by ring
          _ ≤ tP * zP + 2 * |wP * wM| + tM * zM := by linarith [hsqP, hsqM, hneg]
          _ ≤ tP * zP + (tP * zM + tM * zP) + tM * zM := by linarith [hsub]
          _ = (tP + tM) * (zP + zM) := by ring
      exact (div_le_iff₀ hz_pos).mpr (by simpa [w, z, add_comm] using h1)
    let N : ℝ := (1 - 2 * d) * z + 2 * d
    have hN_pos : 0 < N := by
      have : 0 < 1 - 2 * d := by linarith
      positivity
    have hN_le1 : N ≤ 1 := by
      have : 0 < 1 - 2 * d := by linarith
      dsimp only [N]; nlinarith
    have hmin_w : μ * z + d * (1 - z) * r ^ 2 / N ≤
        (1 / 2 : ℝ) * (r - w) ^ 2 + μ * z + d * (w ^ 2 / z - w ^ 2) := by
      have hpos_den : 0 < 2 * z * N := by positivity
      have hmul_id : ((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z + d * (w ^ 2 / z - w ^ 2) -
          (μ * z + d * (1 - z) * r ^ 2 / N)) * (2 * z * N) =
          (N * w - z * r) ^ 2 := by
        have hz_ne : z ≠ 0 := hz_pos.ne'
        have hN_ne : N ≠ 0 := hN_pos.ne'
        calc ((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z + d * (w ^ 2 / z - w ^ 2) -
              (μ * z + d * (1 - z) * r ^ 2 / N)) * (2 * z * N)
            = ((1 / 2 : ℝ) * (r - w) ^ 2 - d * w ^ 2) * (2 * z * N) +
                2 * d * N * (w ^ 2 / z * z) - 2 * z * d * (1 - z) * (r ^ 2 / N * N) := by ring
          _ = ((1 / 2 : ℝ) * (r - w) ^ 2 - d * w ^ 2) * (2 * z * N) +
                2 * d * N * w ^ 2 - 2 * z * d * (1 - z) * r ^ 2 := by
              rw [div_mul_cancel₀ _ hz_ne, div_mul_cancel₀ _ hN_ne]
          _ = (N * w - z * r) ^ 2 := by dsimp only [N]; ring
      have hmul_nn : 0 ≤ ((1 / 2 : ℝ) * (r - w) ^ 2 + μ * z + d * (w ^ 2 / z - w ^ 2) -
          (μ * z + d * (1 - z) * r ^ 2 / N)) * (2 * z * N) := by
        rw [hmul_id]; positivity
      linarith [nonneg_of_mul_nonneg_left hmul_nn hpos_den]
    have hle_rhs : μ * z + d * (1 - z) * r ^ 2 / N ≤
        (1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 + d * tP + d * tM := by
      have h1 : (r - w) ^ 2 = (r - wP + wM) ^ 2 := by dsimp [w]; ring
      nlinarith [hmin_w, h1, hcs, hd0]
    refine le_trans ?_ hle_rhs
    dsimp only [phiBar]
    split_ifs with h1 h2
    · have hr2 : r ^ 2 ≤ 4 * μ * d := by
        have hsq : |r| ^ 2 ≤ (2 * Real.sqrt (μ * d)) ^ 2 := by
          nlinarith [abs_nonneg r, Real.sqrt_nonneg (μ * d)]
        rw [sq_abs] at hsq
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ μ * d)]
      have hmul_nn : 0 ≤ (μ * z + d * (1 - z) * r ^ 2 / N - (1 / 2 : ℝ) * r ^ 2) * (2 * N) := by
        have hN_ne : N ≠ 0 := hN_pos.ne'
        have hid : (μ * z + d * (1 - z) * r ^ 2 / N - (1 / 2 : ℝ) * r ^ 2) * (2 * N) =
            z * (2 * μ * N - r ^ 2) := by
          calc (μ * z + d * (1 - z) * r ^ 2 / N - (1 / 2 : ℝ) * r ^ 2) * (2 * N)
              = (μ * z - (1 / 2 : ℝ) * r ^ 2) * (2 * N) +
                  2 * d * (1 - z) * (r ^ 2 / N * N) := by ring
            _ = (μ * z - (1 / 2 : ℝ) * r ^ 2) * (2 * N) +
                  2 * d * (1 - z) * r ^ 2 := by rw [div_mul_cancel₀ _ hN_ne]
            _ = z * (2 * μ * N - r ^ 2) := by dsimp only [N]; ring
        have h1d : 0 < 1 - 2 * d := by linarith
        have hnum : 0 ≤ 2 * μ * N - r ^ 2 := by
          dsimp only [N]; nlinarith [hr2, mul_nonneg h1d.le hz_pos.le]
        rw [hid]; positivity
      linarith [nonneg_of_mul_nonneg_left hmul_nn (by positivity : 0 < 2 * N)]
    · have h1d : 0 < 1 - 2 * d := by linarith
      have hsq_abs : |r| ^ 2 = r ^ 2 := sq_abs r
      have hsq_mu : (Real.sqrt μ) ^ 2 = μ := Real.sq_sqrt hμ.le
      have hsq_d : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd0.le
      have hrt_md : Real.sqrt μ * Real.sqrt d = Real.sqrt (μ * d) :=
        (Real.sqrt_mul hμ.le d).symm
      have hsq_exp : (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2 =
          μ * N ^ 2 - 2 * Real.sqrt (μ * d) * N * |r| + r ^ 2 * d := by
        calc (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2
            = (Real.sqrt μ) ^ 2 * N ^ 2 - 2 * (Real.sqrt μ * Real.sqrt d) * N * |r| +
                |r| ^ 2 * (Real.sqrt d) ^ 2 := by ring
          _ = μ * N ^ 2 - 2 * Real.sqrt (μ * d) * N * |r| + r ^ 2 * d := by
              rw [hsq_mu, hsq_d, hrt_md, hsq_abs]
      have hmul_nn : 0 ≤ (μ * z + d * (1 - z) * r ^ 2 / N -
          (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)) *
          ((1 - 2 * d) * N) := by
        have hN_ne : N ≠ 0 := hN_pos.ne'
        have h1d_ne : 1 - 2 * d ≠ 0 := h1d.ne'
        have hsub1 : (μ * z + d * (1 - z) * r ^ 2 / N) * ((1 - 2 * d) * N) =
            μ * z * (1 - 2 * d) * N + (1 - 2 * d) * d * (1 - z) * r ^ 2 := by
          calc (μ * z + d * (1 - z) * r ^ 2 / N) * ((1 - 2 * d) * N)
              = μ * z * (1 - 2 * d) * N +
                  (1 - 2 * d) * (d * (1 - z) * r ^ 2 / N * N) := by ring
            _ = μ * z * (1 - 2 * d) * N + (1 - 2 * d) * d * (1 - z) * r ^ 2 := by
                rw [div_mul_cancel₀ _ hN_ne]; ring
        have hsub2 : ((-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)) *
            ((1 - 2 * d) * N) =
            N * (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) := by
          rw [← mul_assoc, div_mul_cancel₀ _ h1d_ne]; ring
        have hid : (μ * z + d * (1 - z) * r ^ 2 / N -
            (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)) *
            ((1 - 2 * d) * N) = (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2 := by
          rw [sub_mul, hsub1, hsub2, hsq_exp]
          dsimp only [N]; ring
        rw [hid]; positivity
      have hsub_nn := nonneg_of_mul_nonneg_left hmul_nn (mul_pos h1d hN_pos)
      exact sub_nonneg.mp hsub_nn
    · have hgt : Real.sqrt (μ / d) < |r| := lt_of_not_ge h2
      have hr2 : μ < d * r ^ 2 := by
        have h1 : (Real.sqrt (μ / d)) ^ 2 < |r| ^ 2 := by nlinarith [Real.sqrt_nonneg (μ / d)]
        rw [Real.sq_sqrt (by positivity), sq_abs] at h1
        have := (div_lt_iff₀ hd0).mp h1; linarith
      have hmul_nn : 0 ≤ (μ * z + d * (1 - z) * r ^ 2 / N - μ) * N := by
        have hN_ne : N ≠ 0 := hN_pos.ne'
        have hid : (μ * z + d * (1 - z) * r ^ 2 / N - μ) * N =
            (1 - z) * (d * r ^ 2 - μ * N) := by
          rw [sub_mul, add_mul, div_mul_cancel₀ _ hN_ne]; ring
        have h1z : 0 ≤ 1 - z := by linarith
        have hdn : 0 ≤ d * r ^ 2 - μ * N := by
          linarith [mul_le_of_le_one_right hμ.le hN_le1]
        rw [hid]; positivity
      have hsub_nn := nonneg_of_mul_nonneg_left hmul_nn hN_pos
      exact sub_nonneg.mp hsub_nn

private lemma phi1DObj_ne_top_imp_zero {r μ d wM wP zM zP : ℝ} (hd0 : 0 < d)
    (hfin : phi1DObj r μ d wM wP zM zP ≠ ⊤) :
    (zP = 0 → wP = 0) ∧ (zM = 0 → wM = 0) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne; apply hfin
    rw [phi1DObj_def, h0, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos hd0,
      EReal.coe_add_top, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
        (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg _ _)))]
  · by_contra hne; apply hfin
    rw [phi1DObj_def, h0, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos hd0,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
        ne_bot_of_le_ne_bot EReal.zero_ne_bot
          (EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg _ _))⟩)]

private lemma phiBar_le_phi1DObj_of_simplex {r μ d wM wP zM zP : ℝ}
    (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hzM : 0 ≤ zM) (hzP : 0 ≤ zP) (hzsum : zM + zP ≤ 1) :
    (phiBar μ d r : EReal) ≤ phi1DObj r μ d wM wP zM zP := by
  by_cases hfin : phi1DObj r μ d wM wP zM zP = ⊤
  · rw [hfin]; exact le_top
  obtain ⟨hP0, hM0⟩ := phi1DObj_ne_top_imp_zero hd0 hfin
  have htP_eq : perspSq wP zP = ((if zP = 0 then 0 else wP ^ 2 / zP : ℝ) : EReal) := by
    rcases eq_or_lt_of_le hzP with h0 | hp
    · simp [← h0, hP0 h0.symm]
    · simp [hp.ne', perspSq_of_pos hp]
  have htM_eq : perspSq wM zM = ((if zM = 0 then 0 else wM ^ 2 / zM : ℝ) : EReal) := by
    rcases eq_or_lt_of_le hzM with h0 | hp
    · simp [← h0, hM0 h0.symm]
    · simp [hp.ne', perspSq_of_pos hp]
  rw [phi1DObj_def, htP_eq, htM_eq]; norm_cast
  exact phiBar_real_lower hμ hd0 hd1 hzM hzP hzsum hP0 hM0

private lemma two_sqrt_mul_lt_sqrt_div {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    2 * Real.sqrt (μ * d) < Real.sqrt (μ / d) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (μ * d))]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hsq : (2 * Real.sqrt (μ * d)) ^ 2 = 4 * μ * d := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ μ * d)]
  rw [hsq, lt_div_iff₀ hd0]
  nlinarith [mul_lt_mul_of_pos_left (show 4 * d ^ 2 < 1 by nlinarith) hμ]

private lemma phiBar_eq_mu_of_ge {μ d r : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hr : Real.sqrt (μ / d) ≤ |r|) :
    phiBar μ d r = μ := by
  have h1d : 0 < 1 - 2 * d := by linarith
  have hn1 : ¬ |r| ≤ 2 * Real.sqrt (μ * d) :=
    not_le.mpr ((two_sqrt_mul_lt_sqrt_div hμ hd0 hd1).trans_le hr)
  by_cases h2 : |r| ≤ Real.sqrt (μ / d)
  · rw [phiBar_def, ite_eq_right hn1, ite_eq_left h2, ← sq_abs r, le_antisymm h2 hr]
    have hsq : Real.sqrt (μ / d) ^ 2 = μ / d := Real.sq_sqrt (by positivity)
    have hprod : Real.sqrt (μ * d) * Real.sqrt (μ / d) = μ := by
      rw [← Real.sqrt_mul (by positivity), show (μ * d) * (μ / d) = μ ^ 2 by
        field_simp [hd0.ne'], Real.sqrt_sq hμ.le]
    have hnum : -d * (Real.sqrt (μ / d)) ^ 2 +
        2 * Real.sqrt (μ * d) * Real.sqrt (μ / d) - 2 * μ * d = μ * (1 - 2 * d) := by
      rw [mul_assoc 2, hsq, hprod]; field_simp [hd0.ne']; ring
    rw [hnum, mul_div_cancel_right₀ _ h1d.ne']
  · rw [phiBar_def, ite_eq_right hn1, ite_eq_right h2]

theorem hasDerivAt_phiBar {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) (r : ℝ) :
    HasDerivAt (phiBar μ d) (phiBarDeriv μ d r) r := by
  let a := 2 * Real.sqrt (μ * d)
  let b := Real.sqrt (μ / d)
  have ha_pos : 0 < a := by positivity
  have hab_lt : a < b := two_sqrt_mul_lt_sqrt_div hμ hd0 hd1
  have h1d : 0 < 1 - 2 * d := by linarith
  let f1 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let f2p : ℝ → ℝ := fun x ↦ (-d * x ^ 2 + a * x - 2 * μ * d) / (1 - 2 * d)
  let f2n : ℝ → ℝ := fun x ↦ (-d * x ^ 2 - a * x - 2 * μ * d) / (1 - 2 * d)
  let f3 : ℝ → ℝ := fun _ ↦ μ
  have hf1_d : ∀ x, HasDerivAt f1 x x := fun x ↦ by
    simpa [f1] using ((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)
  have hf2p_d : ∀ x, HasDerivAt f2p ((-2 * d * x + a) / (1 - 2 * d)) x := fun x ↦
    (((((hasDerivAt_id x).pow 2).const_mul (-d)).add
      ((hasDerivAt_id x).const_mul a)).sub_const (2 * μ * d)).div_const (1 - 2 * d) |>.congr_deriv
      (by simp; ring)
  have hf2n_d : ∀ x, HasDerivAt f2n ((-2 * d * x - a) / (1 - 2 * d)) x := fun x ↦
    (((((hasDerivAt_id x).pow 2).const_mul (-d)).sub
      ((hasDerivAt_id x).const_mul a)).sub_const (2 * μ * d)).div_const (1 - 2 * d) |>.congr_deriv
      (by simp; ring)
  have hf3_d : ∀ x, HasDerivAt f3 0 x := fun x ↦ hasDerivAt_const x μ
  have hsq_a : a ^ 2 = 4 * μ * d := by
    dsimp only [a]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ μ * d)]
  have hsq_b : b ^ 2 = μ / d := Real.sq_sqrt (by positivity)
  have heq_Icc : ∀ x, |x| ≤ a → phiBar μ d x = f1 x := fun x hx ↦ by
    simp only [phiBar, f1, a] at hx ⊢; simp [hx]
  have heq_mid_p : ∀ x, a ≤ x → x ≤ b → phiBar μ d x = f2p x := fun x hax hxb ↦ by
    have habs : |x| = x := abs_of_nonneg (ha_pos.le.trans hax)
    dsimp only [phiBar, f2p]; split_ifs with hx0 hx2
    · rw [le_antisymm (by linarith) hax]; field_simp; linarith [hsq_a]
    · rw [habs]
    · exact absurd (by rw [habs]; exact hxb) hx2
  have heq_mid_n : ∀ x, -b ≤ x → x ≤ -a → phiBar μ d x = f2n x := fun x hbx hxa ↦ by
    have habs : |x| = -x := abs_of_nonpos (hxa.trans (by linarith))
    dsimp only [phiBar, f2n]; split_ifs with hx0 hx2
    · rw [le_antisymm hxa (by linarith)]; field_simp; linarith [hsq_a]
    · rw [habs]; ring
    · exact absurd (by rw [habs]; linarith) hx2
  have heq_hi_p : ∀ x, b ≤ x → phiBar μ d x = f3 x := fun x hbx ↦
    phiBar_eq_mu_of_ge hμ hd0 hd1 (hbx.trans (le_abs_self x))
  have heq_hi_n : ∀ x, x ≤ -b → phiBar μ d x = f3 x := fun x hxb ↦
    phiBar_eq_mu_of_ge hμ hd0 hd1 (by linarith [neg_le_abs x])
  rcases lt_trichotomy r (-b) with hlt_nb | rfl | hgt_nb
  · have hev : phiBar μ d =ᶠ[𝓝 r] f3 := by
      filter_upwards [eventually_lt_nhds hlt_nb] with x hx; exact heq_hi_n x hx.le
    have hd_val : phiBarDeriv μ d r = 0 := by
      have h1 : ¬ |r| ≤ 2 * Real.sqrt (μ * d) := by
        rw [abs_of_neg (by linarith [ha_pos.trans hab_lt])]; linarith [hab_lt]
      have h2 : ¬ |r| ≤ Real.sqrt (μ / d) := by
        rw [abs_of_neg (by linarith [ha_pos.trans hab_lt])]; linarith
      simp only [phiBarDeriv, h1, h2, ↓reduceIte]
    rw [hd_val]; exact (hf3_d r).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (phiBar μ d) 0 (Set.Iic (-b)) (-b) :=
      (hf3_d (-b)).hasDerivWithinAt.congr (fun x hx ↦ heq_hi_n x hx) (heq_hi_n _ le_rfl)
    have hright : HasDerivWithinAt (phiBar μ d) ((-2 * d * (-b) - a) / (1 - 2 * d))
        (Set.Ici (-b)) (-b) := by
      have hsub := ((hf2n_d (-b)).hasDerivWithinAt (s := Set.Ico (-b) (-a))).congr
        (fun x hx ↦ heq_mid_n x hx.1 hx.2.le) (heq_mid_n _ le_rfl (by linarith))
      exact hsub.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE (by linarith : (-b) < (-a)))
    have h2db : 2 * d * b = a := by
      have h : (2 * d * b) ^ 2 = a ^ 2 := by
        rw [mul_pow, hsq_b, hsq_a]; field_simp; ring
      exact (sq_eq_sq₀ (by positivity) ha_pos.le).mp h
    have hmatch : (-2 * d * (-b) - a) / (1 - 2 * d) = 0 := by
      field_simp; linarith [h2db]
    have hzero : phiBarDeriv μ d (-b) = 0 := by
      have hn : ¬ |-b| ≤ 2 * Real.sqrt (μ * d) := by
        rw [abs_neg, abs_of_pos (ha_pos.trans hab_lt)]; linarith
      have hb_le : |-b| ≤ Real.sqrt (μ / d) := by
        rw [abs_neg, abs_of_pos (ha_pos.trans hab_lt)]
      have hneg_b : ¬ 0 ≤ -b := by linarith [ha_pos.trans hab_lt]
      have hnum_eq : (-2 * d * (-b) + 2 * Real.sqrt (μ * d) * -1) / (1 - 2 * d) = 0 := by
        rw [← hmatch]; dsimp only [a]; ring
      rw [phiBarDeriv, ite_eq_right hn, ite_eq_left hb_le, ite_eq_right hneg_b]
      exact hnum_eq
    rw [hzero]
    rw [hmatch] at hright
    exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hleft.union hright)
  · rcases lt_trichotomy r (-a) with hlt_na | rfl | hgt_na
    · have hev : phiBar μ d =ᶠ[𝓝 r] f2n := by
        filter_upwards [eventually_gt_nhds hgt_nb, eventually_lt_nhds hlt_na] with x h1 h2
        exact heq_mid_n x h1.le h2.le
      have hneg_r : ¬ 0 ≤ r := by linarith
      have h1 : ¬ |r| ≤ 2 * Real.sqrt (μ * d) := by rw [abs_of_neg (by linarith)]; linarith
      have h2 : |r| ≤ Real.sqrt (μ / d) := by rw [abs_of_neg (by linarith)]; linarith
      have hd_val : phiBarDeriv μ d r = (-2 * d * r - a) / (1 - 2 * d) := by
        simp only [phiBarDeriv, h1, h2, hneg_r, ↓reduceIte, a]; ring
      rw [hd_val]; exact (hf2n_d r).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt (phiBar μ d) ((-2 * d * (-a) - a) / (1 - 2 * d))
          (Set.Iic (-a)) (-a) := by
        have hsub := ((hf2n_d (-a)).hasDerivWithinAt (s := Set.Ioc (-b) (-a))).congr
          (fun x hx ↦ heq_mid_n x hx.1.le hx.2) (heq_mid_n _ (by linarith) le_rfl)
        exact hsub.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE (by linarith : (-b) < (-a)))
      have hright : HasDerivWithinAt (phiBar μ d) (-a) (Set.Ici (-a)) (-a) := by
        have hsub := ((hf1_d (-a)).hasDerivWithinAt (s := Set.Ico (-a) a)).congr
          (fun x hx ↦ heq_Icc x (abs_le.mpr ⟨hx.1, hx.2.le⟩))
          (heq_Icc _ (by rw [abs_neg, abs_of_pos ha_pos]))
        exact hsub.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE (by linarith : (-a) < a))
      have hmatch : (-2 * d * (-a) - a) / (1 - 2 * d) = -a := by
        field_simp; ring
      have hd_val : phiBarDeriv μ d (-a) = -a := by
        have h1 : |-a| ≤ 2 * Real.sqrt (μ * d) := by rw [abs_neg, abs_of_pos ha_pos]
        simp only [phiBarDeriv, h1, ↓reduceIte]
      rw [hd_val]; rw [hmatch] at hleft
      exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hleft.union hright)
    · rcases lt_trichotomy r a with hlt_a | rfl | hgt_a
      · have hev : phiBar μ d =ᶠ[𝓝 r] f1 := by
          filter_upwards [eventually_gt_nhds hgt_na, eventually_lt_nhds hlt_a] with x h1 h2
          exact heq_Icc x (abs_le.mpr ⟨h1.le, h2.le⟩)
        have h1 : |r| ≤ 2 * Real.sqrt (μ * d) := abs_le.mpr ⟨hgt_na.le, hlt_a.le⟩
        have hd_val : phiBarDeriv μ d r = r := by
          simp only [phiBarDeriv, h1, ↓reduceIte]
        rw [hd_val]; exact (hf1_d r).congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt (phiBar μ d) a (Set.Iic a) a := by
          have hsub := ((hf1_d a).hasDerivWithinAt (s := Set.Ioc (-a) a)).congr
            (fun x hx ↦ heq_Icc x (abs_le.mpr ⟨hx.1.le, hx.2⟩))
            (heq_Icc _ (by rw [abs_of_pos ha_pos]))
          exact hsub.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE (by linarith : (-a) < a))
        have hright : HasDerivWithinAt (phiBar μ d) ((-2 * d * a + a) / (1 - 2 * d))
            (Set.Ici a) a := by
          have hsub := ((hf2p_d a).hasDerivWithinAt (s := Set.Ico a b)).congr
            (fun x hx ↦ heq_mid_p x hx.1 hx.2.le) (heq_mid_p _ le_rfl hab_lt.le)
          exact hsub.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hab_lt)
        have hmatch : (-2 * d * a + a) / (1 - 2 * d) = a := by
          field_simp; ring
        have hd_val : phiBarDeriv μ d a = a := by
          have h1 : |a| ≤ 2 * Real.sqrt (μ * d) := by rw [abs_of_pos ha_pos]
          simp only [phiBarDeriv, h1, ↓reduceIte]
        rw [hd_val]; rw [hmatch] at hright
        exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hleft.union hright)
      · rcases lt_trichotomy r b with hlt_b | rfl | hgt_b
        · have hev : phiBar μ d =ᶠ[𝓝 r] f2p := by
            filter_upwards [eventually_gt_nhds hgt_a, eventually_lt_nhds hlt_b] with x h1 h2
            exact heq_mid_p x h1.le h2.le
          have hpos_r : 0 ≤ r := ha_pos.le.trans hgt_a.le
          have h1 : ¬ |r| ≤ 2 * Real.sqrt (μ * d) := by rw [abs_of_nonneg hpos_r]; linarith
          have h2 : |r| ≤ Real.sqrt (μ / d) := by rw [abs_of_nonneg hpos_r]; linarith
          have hd_val : phiBarDeriv μ d r = (-2 * d * r + a) / (1 - 2 * d) := by
            simp only [phiBarDeriv, h1, h2, hpos_r, ↓reduceIte, a]; ring
          rw [hd_val]; exact (hf2p_d r).congr_of_eventuallyEq hev
        · have hleft : HasDerivWithinAt (phiBar μ d) ((-2 * d * b + a) / (1 - 2 * d))
              (Set.Iic b) b := by
            have hsub := ((hf2p_d b).hasDerivWithinAt (s := Set.Ioc a b)).congr
              (fun x hx ↦ heq_mid_p x hx.1.le hx.2) (heq_mid_p _ hab_lt.le le_rfl)
            exact hsub.mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hab_lt)
          have hright : HasDerivWithinAt (phiBar μ d) 0 (Set.Ici b) b :=
            (hf3_d b).hasDerivWithinAt.congr (fun x hx ↦ heq_hi_p x hx) (heq_hi_p _ le_rfl)
          have h2db : 2 * d * b = a := by
            have h : (2 * d * b) ^ 2 = a ^ 2 := by
              rw [mul_pow, hsq_b, hsq_a]; field_simp; ring
            exact (sq_eq_sq₀ (by positivity) ha_pos.le).mp h
          have hmatch : (-2 * d * b + a) / (1 - 2 * d) = 0 := by
            field_simp; linarith [h2db]
          have hd_val : phiBarDeriv μ d b = 0 := by
            have hn : ¬ |b| ≤ 2 * Real.sqrt (μ * d) := by
              rw [abs_of_pos (ha_pos.trans hab_lt)]; linarith
            have hb_le : |b| ≤ Real.sqrt (μ / d) := by
              rw [abs_of_pos (ha_pos.trans hab_lt)]
            have hpos_b : 0 ≤ b := (ha_pos.trans hab_lt).le
            have hnum_eq : (-2 * d * b + 2 * Real.sqrt (μ * d) * 1) / (1 - 2 * d) = 0 := by
              rw [← hmatch]; dsimp only [a]; ring
            rw [phiBarDeriv, ite_eq_right hn, ite_eq_left hb_le, ite_eq_left hpos_b]
            exact hnum_eq
          rw [hd_val]; rw [hmatch] at hleft
          exact hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hleft.union hright)
        · have hev : phiBar μ d =ᶠ[𝓝 r] f3 := by
            filter_upwards [eventually_gt_nhds hgt_b] with x hx; exact heq_hi_p x hx.le
          have hd_val : phiBarDeriv μ d r = 0 := by
            have h1 : ¬ |r| ≤ 2 * Real.sqrt (μ * d) := by
              rw [abs_of_pos (by linarith [ha_pos.trans hab_lt])]; linarith [hab_lt]
            have h2 : ¬ |r| ≤ Real.sqrt (μ / d) := by
              rw [abs_of_pos (by linarith [ha_pos.trans hab_lt])]; linarith
            simp only [phiBarDeriv, h1, h2, ↓reduceIte]
          rw [hd_val]; exact (hf3_d r).congr_of_eventuallyEq hev

theorem continuous_phiBarDeriv {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    Continuous (phiBarDeriv μ d) := by
  let a := 2 * Real.sqrt (μ * d)
  let b := Real.sqrt (μ / d)
  have ha_pos : 0 < a := by positivity
  have hab_lt : a < b := two_sqrt_mul_lt_sqrt_div hμ hd0 hd1
  have h1d : 0 < 1 - 2 * d := by linarith
  have hsq_a : a ^ 2 = 4 * μ * d := by
    dsimp only [a]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ μ * d)]
  have hsq_b : b ^ 2 = μ / d := Real.sq_sqrt (by positivity)
  have h2db : 2 * d * b = a := by
    have h : (2 * d * b) ^ 2 = a ^ 2 := by
      rw [mul_pow, hsq_b, hsq_a]; field_simp; ring
    exact (sq_eq_sq₀ (by positivity) ha_pos.le).mp h
  have hid : ∀ r, phiBarDeriv μ d r =
      if 0 ≤ r then max 0 (min r ((-2 * d * r + a) / (1 - 2 * d)))
      else min 0 (max r ((-2 * d * r - a) / (1 - 2 * d))) := fun r ↦ by
    by_cases hr : 0 ≤ r
    · simp only [hr, ↓reduceIte]
      have h1 : (r ≤ (-2 * d * r + a) / (1 - 2 * d)) ↔ r ≤ a := by
        rw [le_div_iff₀ h1d]; constructor <;> intro h <;> linarith
      have h2 : (0 ≤ (-2 * d * r + a) / (1 - 2 * d)) ↔ r ≤ b := by
        rw [le_div_iff₀ h1d, zero_mul, ← h2db,
          show -2 * d * r + 2 * d * b = 2 * d * (b - r) by ring,
          mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * d), sub_nonneg]
      dsimp only [phiBarDeriv]
      rw [abs_of_nonneg hr]
      split_ifs with ha_c hb_c
      · rw [min_eq_left (h1.mpr ha_c), max_eq_right hr]
      · rw [min_eq_right (not_le.mp (fun h ↦ ha_c (h1.mp h))).le, max_eq_right (h2.mpr hb_c)]
        dsimp only [a]; ring
      · rw [min_eq_right (not_le.mp (fun h ↦ ha_c (h1.mp h))).le,
          max_eq_left (not_le.mp (fun h ↦ hb_c (h2.mp h))).le]
    · have hr_neg : r < 0 := lt_of_not_ge hr
      simp only [hr, ↓reduceIte]
      have h1 : ((-2 * d * r - a) / (1 - 2 * d) ≤ r) ↔ -a ≤ r := by
        rw [div_le_iff₀ h1d]; constructor <;> intro h <;> linarith
      have h2 : ((-2 * d * r - a) / (1 - 2 * d) ≤ 0) ↔ -b ≤ r := by
        rw [div_le_iff₀ h1d, zero_mul, ← h2db,
          show -2 * d * r - 2 * d * b = -(2 * d * (r - (-b))) by ring, neg_nonpos,
          mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * d), sub_nonneg]
      dsimp only [phiBarDeriv]
      rw [abs_of_neg hr_neg]
      split_ifs with ha_c hb_c
      · rw [max_eq_left (h1.mpr (by linarith)), min_eq_right hr_neg.le]
      · have hle_r : r ≤ (-2 * d * r - a) / (1 - 2 * d) :=
          (not_le.mp (fun h ↦ ha_c (by linarith [h1.mp h]))).le
        have hle_0 : (-2 * d * r - a) / (1 - 2 * d) ≤ 0 := h2.mpr (by linarith)
        rw [max_eq_right hle_r, min_eq_right hle_0]
        dsimp only [a]; ring
      · rw [max_eq_right (not_le.mp (fun h ↦ ha_c (by linarith [h1.mp h]))).le,
          min_eq_left (not_le.mp (fun h ↦ hb_c (by linarith [h2.mp h]))).le]
  have heq_comb : phiBarDeriv μ d = fun r ↦
      max 0 (min r ((-2 * d * r + a) / (1 - 2 * d))) +
        min 0 (max r ((-2 * d * r - a) / (1 - 2 * d))) := by
    ext r; rw [hid r]; split_ifs with hr
    · have hzero : min 0 (max r ((-2 * d * r - a) / (1 - 2 * d))) = 0 :=
        min_eq_left (le_max_of_le_left hr)
      rw [hzero, add_zero]
    · have hzero : max 0 (min r ((-2 * d * r + a) / (1 - 2 * d))) = 0 :=
        max_eq_left (min_le_of_left_le (le_of_not_ge hr))
      rw [hzero, zero_add]
  rw [heq_comb]
  refine Continuous.add (continuous_const.max (continuous_id.min
    (((continuous_const.mul continuous_id).add continuous_const).div_const _)))
    (continuous_const.min (continuous_id.max
      (((continuous_const.mul continuous_id).sub continuous_const).div_const _)))

/-! ### Capped-loss comparison, 1D minimizer characterization, and full Proposition 4 -/

private lemma phiBar_cappedLoss_trichotomy {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d)
    (hd1 : d < 1 / 2) (r : ℝ) :
    (|r| ≤ 2 * Real.sqrt (μ * d) → phiBar μ d r = cappedLoss μ r) ∧
      (Real.sqrt (μ / d) ≤ |r| → phiBar μ d r = cappedLoss μ r) ∧
      (2 * Real.sqrt (μ * d) < |r| ∧ |r| < Real.sqrt (μ / d) →
        phiBar μ d r < cappedLoss μ r) := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hr2 : r ^ 2 ≤ 4 * μ * d := by
      have hsq : |r| ^ 2 ≤ (2 * Real.sqrt (μ * d)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg r) hle 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
    rw [phiBar_def, ite_eq_left hle, cappedLoss_def, min_eq_left (by nlinarith)]
  · have hr2 : 2 * μ ≤ r ^ 2 := by
      have hsq : (Real.sqrt (μ / d)) ^ 2 ≤ |r| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
      rw [Real.sq_sqrt (by positivity), sq_abs, div_le_iff₀ hd0] at hsq; nlinarith
    rw [phiBar_eq_mu_of_ge hμ hd0 hd1 hge, cappedLoss_def, min_eq_right (by linarith)]
  · have h1d : 0 < 1 - 2 * d := by linarith
    have hn1 : ¬ |r| ≤ 2 * Real.sqrt (μ * d) := not_le.mpr ha
    rw [phiBar_def, ite_eq_right hn1, ite_eq_left hb.le, cappedLoss_def]
    refine lt_min ?_ ?_ <;> rw [div_lt_iff₀ h1d]
    · have hid : (1 / 2 : ℝ) * r ^ 2 * (1 - 2 * d) -
          (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) =
          (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 := by
        have hrt : Real.sqrt (μ * d) ^ 2 = μ * d := Real.sq_sqrt (by positivity)
        rw [← sq_abs r]; nlinarith [hrt]
      linarith [mul_pos (by positivity : (0 : ℝ) < 1 / 2) (sq_pos_of_pos (sub_pos.mpr ha))]
    · have hrt_prod : Real.sqrt μ * Real.sqrt d = Real.sqrt (μ * d) :=
        (Real.sqrt_mul hμ.le d).symm
      have hid : μ * (1 - 2 * d) - (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) =
          (Real.sqrt μ - Real.sqrt d * |r|) ^ 2 := by
        calc μ * (1 - 2 * d) - (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d)
            = Real.sqrt μ ^ 2 - 2 * (Real.sqrt μ * Real.sqrt d) * |r| +
                Real.sqrt d ^ 2 * |r| ^ 2 := by
              rw [Real.sq_sqrt hμ.le, Real.sq_sqrt hd0.le, hrt_prod, sq_abs]; ring
          _ = (Real.sqrt μ - Real.sqrt d * |r|) ^ 2 := by ring
      have hlt_rt : Real.sqrt d * |r| < Real.sqrt μ := by
        calc Real.sqrt d * |r| < Real.sqrt d * Real.sqrt (μ / d) :=
              mul_lt_mul_of_pos_left hb (Real.sqrt_pos.mpr hd0)
          _ = Real.sqrt μ := by rw [← Real.sqrt_mul hd0.le, mul_div_cancel₀ _ hd0.ne']
      linarith [sq_pos_of_pos (sub_pos.mpr hlt_rt)]

/-- Root perspective loss `phiBar μ d r` is bounded above by `cappedLoss μ r` everywhere. -/
theorem phiBar_le_cappedLoss {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) (r : ℝ) :
    phiBar μ d r ≤ cappedLoss μ r := by
  obtain ⟨h1, h2, h3⟩ := phiBar_cappedLoss_trichotomy hμ hd0 hd1 r
  by_cases ha : |r| ≤ 2 * Real.sqrt (μ * d)
  · exact (h1 ha).le
  · by_cases hb : Real.sqrt (μ / d) ≤ |r|
    · exact (h2 hb).le
    · exact (h3 ⟨not_le.mp ha, not_le.mp hb⟩).le

/-- Strict gap `phiBar μ d r < cappedLoss μ r` occurs if and only if `|r|` lies strictly in the
fractional transition interval `(2 * √(μ * d), √(μ / d))`. -/
theorem phiBar_lt_cappedLoss_iff {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (r : ℝ) :
    phiBar μ d r < cappedLoss μ r ↔
      2 * Real.sqrt (μ * d) < |r| ∧ |r| < Real.sqrt (μ / d) := by
  obtain ⟨h1, h2, h3⟩ := phiBar_cappedLoss_trichotomy hμ hd0 hd1 r
  refine ⟨fun hlt ↦ ⟨?_, ?_⟩, h3⟩
  · by_contra ha; exact hlt.ne (h1 (not_lt.mp ha))
  · by_contra hb; exact hlt.ne (h2 (not_lt.mp hb))

/-- Unconstrained-cut 1D feasibility predicate at the root box `[0, 1]`, dropping both
the linear threshold cuts `(9a)` and the residual band cut `(9b)`. -/
@[expose]
def IsPhi1DNoCutsFeasible (wM wP zM zP : ℝ) : Prop :=
  0 ≤ wM ∧ 0 ≤ wP ∧ 0 ≤ zM ∧ 0 ≤ zP ∧ zM + zP ≤ 1

theorem IsPhi1DFeasible.noCuts {r μ lM lP uM uP wM wP zM zP : ℝ}
    (h : IsPhi1DFeasible r μ lM lP uM uP wM wP zM zP) :
    IsPhi1DNoCutsFeasible wM wP zM zP :=
  ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma phi1D_w_sq_id {μ d r z u : ℝ} (hz_ne : z ≠ 0)
    (hN_ne : (1 - 2 * d) * z + 2 * d ≠ 0) :
    ((1 / 2 : ℝ) * (r - u) ^ 2 + μ * z + d * (u ^ 2 / z - u ^ 2) -
        (μ * z + d * (1 - z) * r ^ 2 / ((1 - 2 * d) * z + 2 * d))) *
      (2 * z * ((1 - 2 * d) * z + 2 * d)) =
      (((1 - 2 * d) * z + 2 * d) * u - z * r) ^ 2 := by
  set N := (1 - 2 * d) * z + 2 * d
  calc ((1 / 2 : ℝ) * (r - u) ^ 2 + μ * z + d * (u ^ 2 / z - u ^ 2) -
        (μ * z + d * (1 - z) * r ^ 2 / N)) * (2 * z * N)
      = ((1 / 2 : ℝ) * (r - u) ^ 2 - d * u ^ 2) * (2 * z * N) +
          2 * d * N * (u ^ 2 / z * z) - 2 * z * d * (1 - z) * (r ^ 2 / N * N) := by ring
    _ = ((1 / 2 : ℝ) * (r - u) ^ 2 - d * u ^ 2) * (2 * z * N) +
          2 * d * N * u ^ 2 - 2 * z * d * (1 - z) * r ^ 2 := by
        rw [div_mul_cancel₀ _ hz_ne, div_mul_cancel₀ _ hN_ne]
    _ = (N * u - z * r) ^ 2 := by dsimp [N]; ring

private lemma phi1D_mid_sq_id {μ d r z : ℝ} (hμ : 0 ≤ μ) (hd0 : 0 ≤ d)
    (h1d_ne : 1 - 2 * d ≠ 0) (hN_ne : (1 - 2 * d) * z + 2 * d ≠ 0) :
    (μ * z + d * (1 - z) * r ^ 2 / ((1 - 2 * d) * z + 2 * d) -
        (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)) *
      ((1 - 2 * d) * ((1 - 2 * d) * z + 2 * d)) =
      (Real.sqrt μ * ((1 - 2 * d) * z + 2 * d) - |r| * Real.sqrt d) ^ 2 := by
  set N := (1 - 2 * d) * z + 2 * d
  have hsq_exp : (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2 =
      μ * N ^ 2 - 2 * Real.sqrt (μ * d) * N * |r| + d * r ^ 2 := by
    calc (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2
        = Real.sqrt μ ^ 2 * N ^ 2 - 2 * (Real.sqrt μ * Real.sqrt d) * N * |r| +
            Real.sqrt d ^ 2 * |r| ^ 2 := by ring
      _ = μ * N ^ 2 - 2 * Real.sqrt (μ * d) * N * |r| + d * r ^ 2 := by
          rw [Real.sq_sqrt hμ, Real.sq_sqrt hd0, (Real.sqrt_mul hμ d).symm, sq_abs]
  have h1 : (μ * z + d * (1 - z) * r ^ 2 / N) * ((1 - 2 * d) * N) =
      μ * z * (1 - 2 * d) * N + (1 - 2 * d) * d * (1 - z) * r ^ 2 := by
    calc (μ * z + d * (1 - z) * r ^ 2 / N) * ((1 - 2 * d) * N)
        = μ * z * (1 - 2 * d) * N + (1 - 2 * d) * (d * (1 - z) * r ^ 2 / N * N) := by ring
      _ = μ * z * (1 - 2 * d) * N + (1 - 2 * d) * d * (1 - z) * r ^ 2 := by
          rw [div_mul_cancel₀ _ hN_ne]; ring
  have h2 : ((-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d)) *
      ((1 - 2 * d) * N) = N * (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) := by
    rw [← mul_assoc, div_mul_cancel₀ _ h1d_ne]; ring
  rw [sub_mul, h1, h2, hsq_exp]; dsimp [N]; ring

private lemma phi1D_noCuts_opt_comp {r μ d wM wP zM zP : ℝ}
    (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hwM : 0 ≤ wM) (hwP : 0 ≤ wP) (hzM : 0 ≤ zM) (hzP : 0 ≤ zP) (hzsum : zM + zP ≤ 1)
    (hP0 : zP = 0 → wP = 0) (hM0 : zM = 0 → wM = 0)
    (hval : (1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 +
      d * (if zP = 0 then 0 else wP ^ 2 / zP) +
      d * (if zM = 0 then 0 else wM ^ 2 / zM) = phiBar μ d r) :
    wM * wP = 0 ∧ zM * zP = 0 := by
  let tP := if zP = 0 then 0 else wP ^ 2 / zP
  let tM := if zM = 0 then 0 else wM ^ 2 / zM
  have hw_comp : wM * wP = 0 := by
    by_contra hne
    have hwM_pos : 0 < wM := lt_of_le_of_ne hwM (Ne.symm (left_ne_zero_of_mul hne))
    have hwP_pos : 0 < wP := lt_of_le_of_ne hwP (Ne.symm (right_ne_zero_of_mul hne))
    have hzM_pos : 0 < zM := lt_of_le_of_ne hzM (Ne.symm fun h0 ↦ hwM_pos.ne' (hM0 h0))
    have hzP_pos : 0 < zP := lt_of_le_of_ne hzP (Ne.symm fun h0 ↦ hwP_pos.ne' (hP0 h0))
    let δ := min wM wP
    have hδ_pos : 0 < δ := lt_min hwM_pos hwP_pos
    have hδM : δ ≤ wM := min_le_left _ _
    have hδP : δ ≤ wP := min_le_right _ _
    have hlb := phiBar_real_lower (r := r) (wM := wM - δ) (wP := wP - δ) hμ hd0 hd1 hzM hzP
      hzsum (fun h ↦ absurd h hzP_pos.ne') (fun h ↦ absurd h hzM_pos.ne')
    simp only [hzP_pos.ne', hzM_pos.ne', ↓reduceIte] at hlb
    have htP_v : tP = wP ^ 2 / zP := ite_eq_right hzP_pos.ne'
    have htM_v : tM = wM ^ 2 / zM := ite_eq_right hzM_pos.ne'
    have hltP : (wP - δ) ^ 2 / zP < wP ^ 2 / zP :=
      div_lt_div_of_pos_right (by nlinarith) hzP_pos
    have hltM : (wM - δ) ^ 2 / zM < wM ^ 2 / zM :=
      div_lt_div_of_pos_right (by nlinarith) hzM_pos
    have h1 : r - (wP - δ) + (wM - δ) = r - wP + wM := by ring
    have h2 : (wP - δ) - (wM - δ) = wP - wM := by ring
    rw [h1, h2] at hlb
    change _ + d * tP + d * tM = _ at hval
    rw [htP_v, htM_v] at hval; nlinarith
  have hz_comp : zM * zP = 0 := by
    by_contra hne
    have hzM_pos : 0 < zM := lt_of_le_of_ne hzM (Ne.symm (left_ne_zero_of_mul hne))
    have hzP_pos : 0 < zP := lt_of_le_of_ne hzP (Ne.symm (right_ne_zero_of_mul hne))
    rcases mul_eq_zero.mp hw_comp with hwM0 | hwP0
    · have htM0 : tM = 0 := by simp [tM, hwM0]
      have hlb := phiBar_real_lower (r := r) (wM := 0) (wP := wP) (zM := 0) hμ hd0 hd1 le_rfl
        hzP (by linarith) hP0 (fun _ ↦ rfl)
      simp only [↓reduceIte, mul_zero, add_zero, zero_add, sub_zero] at hlb
      change _ + d * tP + d * tM = _ at hval
      rw [hwM0, htM0] at hval; nlinarith [hlb, hval]
    · have htP0 : tP = 0 := by simp [tP, hwP0]
      have hlb := phiBar_real_lower (r := r) (wM := wM) (wP := 0) (zP := 0) hμ hd0 hd1 hzM
        le_rfl (by linarith) (fun _ ↦ rfl) hM0
      simp only [↓reduceIte, mul_zero, add_zero, sub_zero, zero_sub] at hlb
      change _ + d * tP + d * tM = _ at hval
      rw [hwP0, htP0] at hval; nlinarith [hlb, hval]
  exact ⟨hw_comp, hz_comp⟩

private lemma phi1D_noCuts_pos_eq {r μ d w z : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hzp : 0 < z) (hz1 : z ≤ 1)
    (hval_zw : (1 / 2 : ℝ) * (r - w) ^ 2 + μ * z + d * (w ^ 2 / z - w ^ 2) = phiBar μ d r) :
    ((1 - 2 * d) * z + 2 * d) * w = z * r ∧
      μ * z + d * (1 - z) * r ^ 2 / ((1 - 2 * d) * z + 2 * d) = phiBar μ d r := by
  let N := (1 - 2 * d) * z + 2 * d
  have h1d : 0 < 1 - 2 * d := by linarith
  have hN_pos : 0 < N := by positivity
  have hg_ge : phiBar μ d r ≤ μ * z + d * (1 - z) * r ^ 2 / N := by
    let u₀ := z * r / N
    have hlb := phiBar_real_lower (r := r) (wM := 0) (wP := u₀) (zM := 0) (zP := z)
      hμ hd0 hd1 le_rfl hzp.le (by linarith) (fun h ↦ absurd h hzp.ne') (fun _ ↦ rfl)
    simp only [hzp.ne', ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero] at hlb
    have hid0 := phi1D_w_sq_id (μ := μ) (r := r) (u := u₀) hzp.ne' hN_pos.ne'
    have hu₀ : N * u₀ - z * r = 0 := by
      dsimp [u₀]; rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
    rw [hu₀, zero_pow two_ne_zero] at hid0
    have heq0 := sub_eq_zero.mp ((mul_eq_zero.mp hid0).resolve_right (by positivity))
    linarith
  have hg_le : μ * z + d * (1 - z) * r ^ 2 / N ≤ phiBar μ d r := by
    have hidw := phi1D_w_sq_id (μ := μ) (r := r) (u := w) hzp.ne' hN_pos.ne'
    have hnn : 0 ≤ (N * w - z * r) ^ 2 := sq_nonneg _
    rw [← hidw, hval_zw] at hnn
    linarith [nonneg_of_mul_nonneg_left hnn (by positivity : 0 < 2 * z * N)]
  have hg_eq : μ * z + d * (1 - z) * r ^ 2 / N = phiBar μ d r := le_antisymm hg_le hg_ge
  have hidw := phi1D_w_sq_id (μ := μ) (r := r) (u := w) hzp.ne' hN_pos.ne'
  rw [hval_zw, hg_eq, sub_self, zero_mul] at hidw
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hidw.symm), hg_eq⟩

/-- Characterization of all 1D unconstrained-cut minimizers attaining `phiBar μ d r` when
`0 < μ` and `0 < d < 1 / 2`: strict complementarity `wM * wP = 0 ∧ zM * zP = 0` holds, and
`(zM + zP, wP - wM)` is uniquely determined in each of the three `|r|` regimes. -/
theorem phi1D_noCuts_opt_characterization {r μ d wM wP zM zP : ℝ}
    (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hfeas : IsPhi1DNoCutsFeasible wM wP zM zP)
    (hopt : phi1DObj r μ d wM wP zM zP ≤ (phiBar μ d r : EReal)) :
    (wM * wP = 0 ∧ zM * zP = 0) ∧
      (|r| ≤ 2 * Real.sqrt (μ * d) → zM + zP = 0 ∧ wP - wM = 0) ∧
      (2 * Real.sqrt (μ * d) < |r| ∧ |r| < Real.sqrt (μ / d) →
        zM + zP = (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) ∧
          wP - wM = (if 0 ≤ r then 1 else -1) * Real.sqrt (μ / d) * (zM + zP)) ∧
      (Real.sqrt (μ / d) ≤ |r| → zM + zP = 1 ∧ wP - wM = r) := by
  rcases hfeas with ⟨hwM, hwP, hzM, hzP, hzsum⟩
  have hfin : phi1DObj r μ d wM wP zM zP ≠ ⊤ := (hopt.trans_lt (EReal.coe_lt_top _)).ne
  obtain ⟨hP0, hM0⟩ := phi1DObj_ne_top_imp_zero hd0 hfin
  let tP := if zP = 0 then 0 else wP ^ 2 / zP
  let tM := if zM = 0 then 0 else wM ^ 2 / zM
  have htP_eq : perspSq wP zP = (tP : EReal) := by
    rcases eq_or_lt_of_le hzP with h0 | hp
    · simp [tP, ← h0, hP0 h0.symm]
    · simp [tP, hp.ne', perspSq_of_pos hp]
  have htM_eq : perspSq wM zM = (tM : EReal) := by
    rcases eq_or_lt_of_le hzM with h0 | hp
    · simp [tM, ← h0, hM0 h0.symm]
    · simp [tM, hp.ne', perspSq_of_pos hp]
  have hval : (1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 +
      d * tP + d * tM = phiBar μ d r := by
    have hle_r : (1 / 2 : ℝ) * (r - wP + wM) ^ 2 + μ * (zM + zP) - d * (wP - wM) ^ 2 +
        d * tP + d * tM ≤ phiBar μ d r := by
      have h1 := hopt; rw [phi1DObj_def, htP_eq, htM_eq] at h1; norm_cast at h1
    exact le_antisymm hle_r (phiBar_real_lower hμ hd0 hd1 hzM hzP hzsum hP0 hM0)
  obtain ⟨hw_comp, hz_comp⟩ := phi1D_noCuts_opt_comp hμ hd0 hd1 hwM hwP hzM hzP hzsum hP0 hM0 hval
  let z := zM + zP
  let w := wP - wM
  have hz_pos_of_gt : 2 * Real.sqrt (μ * d) < |r| → 0 < z := fun hgt ↦ by
    rcases eq_or_lt_of_le (add_nonneg hzM hzP) with hz0 | hzp
    · exfalso
      have hzM0 : zM = 0 := by linarith
      have hzP0 : zP = 0 := by linarith
      have hphi_eq : (1 / 2 : ℝ) * r ^ 2 = phiBar μ d r := by
        simpa [hzM0, hzP0, hM0 hzM0, hP0 hzP0, tP, tM] using hval
      by_cases hb : |r| < Real.sqrt (μ / d)
      · have hlt := ((phiBar_lt_cappedLoss_iff hμ hd0 hd1 r).mpr ⟨hgt, hb⟩).trans_le
          (cappedLoss_le_half_sq μ r)
        linarith
      · have hmu := phiBar_eq_mu_of_ge hμ hd0 hd1 (not_lt.mp hb)
        have hsq : (Real.sqrt (μ / d)) ^ 2 ≤ |r| ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (not_lt.mp hb) 2
        rw [Real.sq_sqrt (by positivity), sq_abs] at hsq
        have : μ / d > 2 * μ := (lt_div_iff₀ hd0).mpr (by nlinarith)
        linarith
    · exact hzp
  have hpos_opt : 0 < z →
      ((1 - 2 * d) * z + 2 * d) * w = z * r ∧
        μ * z + d * (1 - z) * r ^ 2 / ((1 - 2 * d) * z + 2 * d) = phiBar μ d r := fun hzp ↦ by
    have hsum_t : tP + tM = w ^ 2 / z := by
      rcases mul_eq_zero.mp hz_comp with hzM0 | hzP0
      · simp [tP, tM, hzM0, hzp.ne', show zP = z by dsimp [z]; linarith,
          show w = wP by dsimp [w]; linarith [hM0 hzM0]]
      · simp [tP, tM, hzP0, hzp.ne', show zM = z by dsimp [z]; linarith,
          show w = -wM by dsimp [w]; linarith [hP0 hzP0]]
    have hval_zw : (1 / 2 : ℝ) * (r - w) ^ 2 + μ * z + d * (w ^ 2 / z - w ^ 2) =
        phiBar μ d r := by
      have h1 : (r - w) ^ 2 = (r - wP + wM) ^ 2 := by dsimp [w]; ring
      nlinarith [hval, hsum_t, h1]
    exact phi1D_noCuts_pos_eq hμ hd0 hd1 hzp hzsum hval_zw
  refine ⟨⟨hw_comp, hz_comp⟩, fun h1 ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_, fun hge ↦ ?_⟩
  · rcases eq_or_lt_of_le (add_nonneg hzM hzP) with hz0 | hzp
    · have hzM0 : zM = 0 := by linarith
      have hzP0 : zP = 0 := by linarith
      exact ⟨by linarith, by simp [hM0 hzM0, hP0 hzP0]⟩
    · exfalso
      obtain ⟨_, hg_eq⟩ := hpos_opt hzp
      let N := (1 - 2 * d) * z + 2 * d
      have h1d : 0 < 1 - 2 * d := by linarith
      have hN_pos : 0 < N := by positivity
      rw [phiBar_def, ite_eq_left h1] at hg_eq
      have hr2 : r ^ 2 ≤ 4 * μ * d := by
        have hsq : |r| ^ 2 ≤ (2 * Real.sqrt (μ * d)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg r) h1 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
      have hid : (μ * z + d * (1 - z) * r ^ 2 / N - (1 / 2 : ℝ) * r ^ 2) * (2 * N) =
          z * (2 * μ * N - r ^ 2) := by
        calc (μ * z + d * (1 - z) * r ^ 2 / N - (1 / 2 : ℝ) * r ^ 2) * (2 * N)
            = (μ * z - (1 / 2 : ℝ) * r ^ 2) * (2 * N) +
                2 * d * (1 - z) * (r ^ 2 / N * N) := by ring
          _ = (μ * z - (1 / 2 : ℝ) * r ^ 2) * (2 * N) +
                2 * d * (1 - z) * r ^ 2 := by rw [div_mul_cancel₀ _ hN_pos.ne']
          _ = z * (2 * μ * N - r ^ 2) := by dsimp only [N]; ring
      rw [hg_eq, sub_self, zero_mul] at hid
      linarith [mul_pos hzp (by dsimp [N]; nlinarith [mul_pos h1d hzp] : 0 < 2 * μ * N - r ^ 2)]
  · have hzp := hz_pos_of_gt ha
    obtain ⟨hw_eq, hg_eq⟩ := hpos_opt hzp
    let N := (1 - 2 * d) * z + 2 * d
    have h1d : 0 < 1 - 2 * d := by linarith
    have hN_pos : 0 < N := by positivity
    rw [phiBar_def, ite_eq_right (not_le.mpr ha), ite_eq_left hb.le] at hg_eq
    have hid := phi1D_mid_sq_id hμ.le hd0.le h1d.ne' hN_pos.ne' (r := r) (z := z)
    change _ = (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2 at hid
    rw [hg_eq, sub_self, zero_mul] at hid
    have hN_rt : Real.sqrt μ * N = |r| * Real.sqrt d :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hid.symm)
    have hN_val : N = Real.sqrt (d / μ) * |r| := by
      rw [Real.sqrt_div hd0.le, div_mul_eq_mul_div, eq_div_iff (Real.sqrt_pos.mpr hμ).ne']
      linarith [hN_rt]
    have hz_val : z = (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) :=
      (eq_div_iff h1d.ne').mpr (by linarith [hN_val])
    let s : ℝ := if 0 ≤ r then 1 else -1
    have hs_abs : s * |r| = r := by
      dsimp [s]; split_ifs with hr
      · simp [abs_of_nonneg hr]
      · simp [abs_of_neg (not_le.mp hr)]
    have hrt_inv : Real.sqrt (d / μ) * Real.sqrt (μ / d) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (d / μ) * (μ / d) = 1 by
        field_simp [hμ.ne', hd0.ne'], Real.sqrt_one]
    have hw_val : w = s * Real.sqrt (μ / d) * z := by
      refine mul_left_cancel₀ hN_pos.ne' ?_
      calc N * w = z * r := hw_eq
        _ = (Real.sqrt (d / μ) * Real.sqrt (μ / d)) * (s * |r|) * z := by
            rw [hrt_inv, hs_abs]; ring
        _ = N * (s * Real.sqrt (μ / d) * z) := by rw [hN_val]; ring
    exact ⟨hz_val, hw_val⟩
  · have hzp := hz_pos_of_gt ((two_sqrt_mul_lt_sqrt_div hμ hd0 hd1).trans_le hge)
    obtain ⟨hw_eq, hg_eq⟩ := hpos_opt hzp
    let N := (1 - 2 * d) * z + 2 * d
    have h1d : 0 < 1 - 2 * d := by linarith
    have hN_pos : 0 < N := by positivity
    rw [phiBar_eq_mu_of_ge hμ hd0 hd1 hge] at hg_eq
    have hid : (μ * z + d * (1 - z) * r ^ 2 / N - μ) * N = (1 - z) * (d * r ^ 2 - μ * N) := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hN_pos.ne']; ring
    rw [hg_eq, sub_self, zero_mul] at hid
    have hr2 : μ ≤ d * r ^ 2 := by
      have hsq : (Real.sqrt (μ / d)) ^ 2 ≤ |r| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
      rw [Real.sq_sqrt (by positivity), sq_abs, div_le_iff₀ hd0] at hsq; linarith
    have hz1 : z = 1 := by
      by_contra hne1
      have h1z : 0 < 1 - z :=
        lt_of_le_of_ne (by dsimp [z]; linarith) (sub_ne_zero.mpr (Ne.symm hne1)).symm
      have hpos_f : 0 < d * r ^ 2 - μ * N := by
        have h1N : 1 - N = (1 - 2 * d) * (1 - z) := by dsimp [N]; ring
        nlinarith [mul_pos hμ (mul_pos h1d h1z)]
      linarith [mul_pos h1z hpos_f]
    have hw_r : w = r := by
      rw [hz1] at hw_eq; linarith
    exact ⟨hz1, hw_r⟩

/-- Every unconstrained-cut 1D tuple `(wM, wP, zM, zP)` achieving `phiBar μ d r` automatically
satisfies the full root-box HA-perspective constraints `IsPhi1DFeasible r μ 0 0 1 1 wM wP zM zP`
(both the linear threshold cuts `(9a)` and the band cut `(9b)`). -/
theorem isPhi1DFeasible_of_noCuts_opt {r μ d wM wP zM zP : ℝ}
    (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hfeas : IsPhi1DNoCutsFeasible wM wP zM zP)
    (hopt : phi1DObj r μ d wM wP zM zP ≤ (phiBar μ d r : EReal)) :
    IsPhi1DFeasible r μ 0 0 1 1 wM wP zM zP := by
  obtain ⟨⟨_, hz_comp⟩, hreg1, hreg2, hreg3⟩ :=
    phi1D_noCuts_opt_characterization hμ hd0 hd1 hfeas hopt
  rcases hfeas with ⟨hwM, hwP, hzM, hzP, hzsum⟩
  have hfin : phi1DObj r μ d wM wP zM zP ≠ ⊤ := (hopt.trans_lt (EReal.coe_lt_top _)).ne
  obtain ⟨hP0, hM0⟩ := phi1DObj_ne_top_imp_zero hd0 hfin
  have hrt_lo : 2 * Real.sqrt (μ * d) ≤ Real.sqrt (2 * μ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (μ * d))]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ μ * d)])
  have hrt_hi : Real.sqrt (2 * μ) ≤ Real.sqrt (μ / d) :=
    Real.sqrt_le_sqrt ((le_div_iff₀ hd0).mpr (by nlinarith))
  have hcuts : Real.sqrt (2 * μ) * (zM + zP) ≤ |wP - wM| ∧
      |r - (wP - wM)| ≤ Real.sqrt (2 * μ) * (1 - (zM + zP)) := by
    by_cases h1 : |r| ≤ 2 * Real.sqrt (μ * d)
    · obtain ⟨hz0, hw0⟩ := hreg1 h1
      rw [hz0, hw0]; simp only [mul_zero, abs_zero, le_refl, sub_zero, mul_one, true_and]
      exact h1.trans hrt_lo
    · by_cases h2 : Real.sqrt (μ / d) ≤ |r|
      · obtain ⟨hz1, hw_r⟩ := hreg3 h2
        rw [hz1, hw_r, mul_one, sub_self, abs_zero, sub_self, mul_zero]
        exact ⟨hrt_hi.trans h2, le_rfl⟩
      · obtain ⟨hz_val, hw_val⟩ := hreg2 ⟨not_le.mp h1, not_le.mp h2⟩
        let s : ℝ := if 0 ≤ r then 1 else -1
        have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> simp
        have hs_r : s * |r| = r := by
          dsimp [s]; split_ifs with hr
          · simp [abs_of_nonneg hr]
          · simp [abs_of_neg (not_le.mp hr)]
        have hz_nn : 0 ≤ zM + zP := add_nonneg hzM hzP
        constructor
        · rw [hw_val, mul_assoc, abs_mul, hs_abs, one_mul,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hz_nn)]
          exact mul_le_mul_of_nonneg_right hrt_hi hz_nn
        · have h1d : 0 < 1 - 2 * d := by linarith
          have hid1 : Real.sqrt (μ / d) * Real.sqrt (d / μ) = 1 := by
            rw [← Real.sqrt_mul (by positivity), show (μ / d) * (d / μ) = 1 by
              field_simp [hμ.ne', hd0.ne'], Real.sqrt_one]
          have hid2 : Real.sqrt (μ * d) * Real.sqrt (d / μ) = d := by
            rw [← Real.sqrt_mul (by positivity), show (μ * d) * (d / μ) = d ^ 2 by
              field_simp [hμ.ne'], Real.sqrt_sq hd0.le]
          have hid3 : Real.sqrt (μ / d) * d = Real.sqrt (μ * d) := by
            calc Real.sqrt (μ / d) * d = Real.sqrt (μ / d) * Real.sqrt (d ^ 2) := by
                  rw [Real.sqrt_sq hd0.le]
              _ = Real.sqrt ((μ / d) * d ^ 2) := (Real.sqrt_mul (by positivity) _).symm
              _ = Real.sqrt (μ * d) := by congr 1; field_simp [hd0.ne']
          have hsub_eq : |r| - Real.sqrt (μ / d) * (zM + zP) =
              2 * Real.sqrt (μ * d) * (1 - (zM + zP)) := by
            refine mul_right_cancel₀ h1d.ne' ?_
            rw [hz_val]
            have hL : (|r| - Real.sqrt (μ / d) *
                  ((Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d))) * (1 - 2 * d) =
                |r| * (1 - 2 * d) - (Real.sqrt (μ / d) * Real.sqrt (d / μ)) * |r| +
                  2 * (Real.sqrt (μ / d) * d) := by
              rw [sub_mul, mul_assoc (Real.sqrt (μ / d)), div_mul_cancel₀ _ h1d.ne']; ring
            have hR : 2 * Real.sqrt (μ * d) *
                  (1 - (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d)) * (1 - 2 * d) =
                2 * Real.sqrt (μ * d) - 2 * (Real.sqrt (μ * d) * Real.sqrt (d / μ)) * |r| := by
              rw [mul_assoc (2 * Real.sqrt (μ * d)), sub_mul, one_mul, div_mul_cancel₀ _ h1d.ne']
              ring
            rw [hL, hR, hid1, hid2, hid3]; ring
          have hr_sub : r - (wP - wM) = s * (2 * Real.sqrt (μ * d) * (1 - (zM + zP))) := by
            calc r - (wP - wM) = s * |r| - s * Real.sqrt (μ / d) * (zM + zP) := by
                  rw [hs_r, hw_val]
              _ = s * (|r| - Real.sqrt (μ / d) * (zM + zP)) := by ring
              _ = s * (2 * Real.sqrt (μ * d) * (1 - (zM + zP))) := by rw [hsub_eq]
          have h1z_nn : 0 ≤ 1 - (zM + zP) := by linarith
          rw [hr_sub, abs_mul, hs_abs, one_mul,
            abs_of_nonneg (mul_nonneg (by positivity) h1z_nn)]
          exact mul_le_mul_of_nonneg_right hrt_lo h1z_nn
  have hlin : Real.sqrt (2 * μ) * zM ≤ wM ∧ Real.sqrt (2 * μ) * zP ≤ wP := by
    rcases mul_eq_zero.mp hz_comp with hzM0 | hzP0
    · refine ⟨by rw [hzM0, hM0 hzM0, mul_zero], ?_⟩
      simpa [hzM0, hM0 hzM0, abs_of_nonneg hwP] using hcuts.1
    · refine ⟨?_, by rw [hzP0, hP0 hzP0, mul_zero]⟩
      simpa [hzP0, hP0 hzP0, abs_of_nonneg hwM] using hcuts.1
  exact ⟨hwM, hwP, hlin.1, hlin.2,
    by rw [show r - wP + wM = r - (wP - wM) by ring,
      show 1 - zM - zP = 1 - (zM + zP) by ring]; exact hcuts.2,
    hzM, by linarith, hzP, by linarith, hzM, hzP, hzsum⟩

private lemma exists_isPhi1DFeasible_le_phiBar (r : ℝ) {μ d : ℝ}
    (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    ∃ wM wP zM zP, IsPhi1DFeasible r μ 0 0 1 1 wM wP zM zP ∧
      phi1DObj r μ d wM wP zM zP ≤ (phiBar μ d r : EReal) := by
  suffices hnc : ∃ wM wP zM zP, IsPhi1DNoCutsFeasible wM wP zM zP ∧
      phi1DObj r μ d wM wP zM zP ≤ (phiBar μ d r : EReal) by
    obtain ⟨wM, wP, zM, zP, hf, hle⟩ := hnc
    exact ⟨wM, wP, zM, zP, isPhi1DFeasible_of_noCuts_opt hμ hd0 hd1 hf hle, hle⟩
  by_cases h1 : |r| ≤ 2 * Real.sqrt (μ * d)
  · refine ⟨0, 0, 0, 0, ⟨le_rfl, le_rfl, le_rfl, le_rfl, by norm_num⟩, ?_⟩
    simp [phi1DObj_def, phiBar_def, h1]
  · by_cases h2 : |r| ≤ Real.sqrt (μ / d)
    · have h1d : 0 < 1 - 2 * d := by linarith
      let z : ℝ := (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d)
      have hz_pos : 0 < z := by
        have hlt := mul_lt_mul_of_pos_left (not_le.mp h1)
          (Real.sqrt_pos.mpr (by positivity : 0 < d / μ))
        have hid : Real.sqrt (d / μ) * Real.sqrt (μ * d) = d := by
          rw [← Real.sqrt_mul (by positivity), show (d / μ) * (μ * d) = d ^ 2 by
            field_simp [hμ.ne'], Real.sqrt_sq hd0.le]
        exact div_pos (by linarith) h1d
      have hz_le1 : z ≤ 1 := by
        have hle := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (d / μ))
        have hid : Real.sqrt (d / μ) * Real.sqrt (μ / d) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show (d / μ) * (μ / d) = 1 by
            field_simp [hμ.ne', hd0.ne'], Real.sqrt_one]
        exact (div_le_one h1d).mpr (by linarith)
      let N : ℝ := (1 - 2 * d) * z + 2 * d
      have hN_pos : 0 < N := by positivity
      have hN_val : N = Real.sqrt (d / μ) * |r| := by
        dsimp [N, z]; rw [mul_div_cancel₀ _ h1d.ne']; ring
      let u : ℝ := z * |r| / N
      have hu_nn : 0 ≤ u := by positivity
      have hval1 : (1 / 2 : ℝ) * (|r| - u) ^ 2 + μ * z + d * (u ^ 2 / z - u ^ 2) =
          μ * z + d * (1 - z) * r ^ 2 / N := by
        have hid := phi1D_w_sq_id (μ := μ) (d := d) (r := |r|) (z := z) (u := u)
          hz_pos.ne' hN_pos.ne'
        have hu0 : N * u - z * |r| = 0 := by
          dsimp [u]; rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
        rw [hu0, zero_pow two_ne_zero] at hid
        have heq := sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right (by positivity))
        rw [sq_abs] at heq; exact heq
      have hval2 : μ * z + d * (1 - z) * r ^ 2 / N =
          (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d) := by
        have hid := phi1D_mid_sq_id hμ.le hd0.le h1d.ne' hN_pos.ne' (r := r) (z := z)
        have hN_rt : Real.sqrt μ * N - |r| * Real.sqrt d = 0 := by
          rw [hN_val, ← mul_assoc, ← Real.sqrt_mul hμ.le, mul_div_cancel₀ _ hμ.ne']; ring
        change _ = (Real.sqrt μ * N - |r| * Real.sqrt d) ^ 2 at hid
        rw [hN_rt, zero_pow two_ne_zero] at hid
        exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right (mul_pos h1d hN_pos).ne')
      by_cases hr : 0 ≤ r
      · refine ⟨0, u, 0, z, ⟨le_rfl, hu_nn, le_rfl, hz_pos.le, by simpa using hz_le1⟩, ?_⟩
        rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos hz_pos, phiBar_def,
          ite_eq_right h1, ite_eq_left h2, mul_zero, add_zero]
        norm_cast
        have hsq : (r - u + 0) ^ 2 = (|r| - u) ^ 2 := by rw [add_zero, abs_of_nonneg hr]
        linarith [hval1, hval2, hsq]
      · refine ⟨u, 0, z, 0, ⟨hu_nn, le_rfl, hz_pos.le, le_rfl, by simpa using hz_le1⟩, ?_⟩
        rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos hz_pos, phiBar_def,
          ite_eq_right h1, ite_eq_left h2, mul_zero, add_zero]
        norm_cast
        have hsq : (r - 0 + u) ^ 2 = (|r| - u) ^ 2 := by
          rw [sub_zero, abs_of_neg (not_le.mp hr)]; ring
        linarith [hval1, hval2, hsq, show (0 - u) ^ 2 = u ^ 2 by ring]
    · by_cases hr : 0 ≤ r
      · refine ⟨0, r, 0, 1, ⟨le_rfl, hr, le_rfl, zero_le_one, by norm_num⟩, ?_⟩
        rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos zero_lt_one, phiBar_def,
          ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero]
        norm_cast; ring_nf; exact le_rfl
      · refine ⟨-r, 0, 1, 0, ⟨by linarith, le_rfl, zero_le_one, le_rfl, by norm_num⟩, ?_⟩
        rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos zero_lt_one, phiBar_def,
          ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero]
        norm_cast; ring_nf; exact le_rfl

/-- Root-node closed-form identity: `phi1D r μ 0 0 1 1 d = phiBar μ d r`. -/
theorem prop_perspectiveLoss {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    phi1D r μ 0 0 1 1 d = (phiBar μ d r : EReal) := by
  rw [phi1D_def]
  apply le_antisymm
  · obtain ⟨wM, wP, zM, zP, hf, hle⟩ := exists_isPhi1DFeasible_le_phiBar r hμ hd0 hd1
    have hmem : phi1DObj r μ d wM wP zM zP ∈
        {v : EReal | ∃ wM wP zM zP,
          IsPhi1DFeasible r μ 0 0 1 1 wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} :=
      ⟨wM, wP, zM, zP, hf, rfl⟩
    exact (sInf_le hmem).trans hle
  · refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ hv ▸ ?_
    exact phiBar_le_phi1DObj_of_simplex hμ hd0 hd1 hf.2.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2

/-- Removing the hyperplane-arrangement band constraint `|r - wP + wM| ≤ √(2μ)(1 - zM - zP)` at
the root node yields the exact same optimal value `phiBar μ d r`. -/
theorem prop_relaxationHA {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    sInf {v : EReal | ∃ wM wP zM zP,
      IsPhi1DNoBandFeasible μ 0 0 1 1 wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} =
      (phiBar μ d r : EReal) := by
  apply le_antisymm
  · rw [← prop_perspectiveLoss hμ hd0 hd1, phi1D_def]
    refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hmem : v ∈ {v : EReal | ∃ wM wP zM zP,
        IsPhi1DNoBandFeasible μ 0 0 1 1 wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} :=
      ⟨wM, wP, zM, zP, hf.noBand, hv⟩
    exact sInf_le hmem
  · refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ hv ▸ ?_
    exact phiBar_le_phi1DObj_of_simplex hμ hd0 hd1 hf.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2

/-- Removing both the linear threshold cuts `(9a)` and the band cut `(9b)` at the root box `[0, 1]`
yields the exact same 1D optimal value `phiBar μ d r`. -/
theorem prop_relaxationHA_noCuts {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    sInf {v : EReal | ∃ wM wP zM zP,
      IsPhi1DNoCutsFeasible wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} =
      (phiBar μ d r : EReal) := by
  apply le_antisymm
  · rw [← prop_perspectiveLoss hμ hd0 hd1, phi1D_def]
    refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ ?_
    have hmem : v ∈ {v : EReal | ∃ wM wP zM zP,
        IsPhi1DNoCutsFeasible wM wP zM zP ∧ v = phi1DObj r μ d wM wP zM zP} :=
      ⟨wM, wP, zM, zP, hf.noCuts, hv⟩
    exact sInf_le hmem
  · refine le_sInf fun v ⟨wM, wP, zM, zP, hf, hv⟩ ↦ hv ▸ ?_
    exact phiBar_le_phi1DObj_of_simplex hμ hd0 hd1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2

/-- Continuous interval relaxation feasibility of `(9)` (`eq:LTS_perspHA`) with both the linear
threshold cuts `(9a)` (`eq:LTS_perspHA_linear`) and the residual band cuts `(9b)`
(`eq:LTS_perspHA_abs`) removed. -/
@[expose]
def IsPerspHANoCutsRelaxFeasible {n : ℕ} (z w wM wP zM zP : Fin n → ℝ) : Prop :=
  (∀ i, (0 ≤ z i ∧ z i ≤ 1) ∧ (0 ≤ zM i ∧ zM i ≤ 1) ∧ (0 ≤ zP i ∧ zP i ≤ 1)) ∧
    (∀ i, 0 ≤ wM i ∧ 0 ≤ wP i) ∧
    (∀ i, z i = zP i + zM i ∧ w i = wP i - wM i)

theorem IsPerspHARelaxFeasible.noCuts {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {y : Fin n → ℝ}
    {μ : ℝ} {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ}
    (h : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP) :
    IsPerspHANoCutsRelaxFeasible z w wM wP zM zP :=
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- Global optimality predicate for the continuous interval relaxation of `(9)` (`eq:LTS_perspHA`).
-/
@[expose]
def IsPerspHARelaxOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) : Prop :=
  IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
    perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤ ∧
    ∀ β' w' z' wM' wP' zM' zP',
      IsPerspHARelaxFeasible X y μ β' w' z' wM' wP' zM' zP' →
        perspHAObj X y lam μ d β w z wM wP zM zP ≤
          perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP'

/-- Global optimality predicate for the unconstrained-cut continuous relaxation of `(9)`
(`eq:LTS_perspHA`), where both `(9a)` and `(9b)` are removed. -/
@[expose]
def IsPerspHANoCutsRelaxOptimal {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) : Prop :=
  IsPerspHANoCutsRelaxFeasible z w wM wP zM zP ∧
    perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤ ∧
    ∀ β' w' z' wM' wP' zM' zP',
      IsPerspHANoCutsRelaxFeasible z' w' wM' wP' zM' zP' →
        perspHAObj X y lam μ d β w z wM wP zM zP ≤
          perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP'

private lemma ereal_coe_sum_rl {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma perspHAObj_eq_sum_phi1DObj_rl {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (d : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (w z wM wP zM zP : Fin n → ℝ) (hz : ∀ i, z i = zP i + zM i)
    (hw : ∀ i, w i = wP i - wM i) :
    perspHAObj X y lam μ d β w z wM wP zM zP =
      (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
        ∑ i, phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) := by
  have hreal : tildeQuadPart X y lam d β w + ∑ i, μ * z i =
      (lam / 2) * ‖β‖ ^ 2 +
        ∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
          μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) := by
    have hq := tildeQuadPart_add_sum_sq X y lam d β w
    have hzw : ∑ i, μ * z i = ∑ i, μ * (zM i + zP i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hz i, add_comm]
    have hsw : ∑ i, d i * (w i) ^ 2 = ∑ i, d i * (wP i - wM i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hw i]
    have hres : (1 / 2 : ℝ) * ∑ i, (residual X y β i - w i) ^ 2 =
        ∑ i, (1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hw i]; ring
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [hq, hzw, hsw, hres]
  have hsum_persp : ∑ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
        (d i : EReal) * perspSq (wM i) (zM i)) =
      ((∑ i, μ * z i : ℝ) : EReal) +
        ∑ i, ((d i : EReal) * perspSq (wP i) (zP i) + (d i : EReal) * perspSq (wM i) (zM i)) := by
    simp only [add_assoc]; rw [Finset.sum_add_distrib, ereal_coe_sum_rl]
  have hsum_phi : ∑ i, phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) =
      ((∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
        μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) : ℝ) : EReal) +
        ∑ i, ((d i : EReal) * perspSq (wP i) (zP i) + (d i : EReal) * perspSq (wM i) (zM i)) := by
    simp only [phi1DObj_def, add_assoc]; rw [Finset.sum_add_distrib, ereal_coe_sum_rl]
  rw [perspHAObj_def, hsum_persp, hsum_phi]
  have h1 : (tildeQuadPart X y lam d β w : EReal) + ((∑ i, μ * z i : ℝ) : EReal) =
      (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
        ((∑ i, ((1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 +
          μ * (zM i + zP i) - d i * (wP i - wM i) ^ 2) : ℝ) : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]; exact hreal
  simp only [← add_assoc, h1]

/-- Full $n$-dimensional Proposition 4 (`prop:relaxationHA`): when `0 < μ` and
`∀ i, 0 < d i ∧ d i < 1 / 2`, removing both the linear threshold cuts `(9a)` and the residual band
cuts `(9b)` from the continuous interval relaxation of `(9)` preserves:
1. the fixed-`β` projected objective `fR X y lam μ 0 0 1 1 d β` at every `β`,
2. the global optimal relaxation value, and
3. the exact set of global optimal solutions `(β, w, z, wM, wP, zM, zP)`. -/
theorem prop_relaxationHA_full {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) {d : Fin n → ℝ} (hd0 : ∀ i, 0 < d i)
    (hd1 : ∀ i, d i < 1 / 2) :
    (∀ β : EuclideanSpace ℝ (Fin p),
      sInf {v : EReal | ∃ w z wM wP zM zP,
        IsPerspHANoCutsRelaxFeasible z w wM wP zM zP ∧
          v = perspHAObj X y lam μ d β w z wM wP zM zP} =
        fR X y lam μ 0 0 1 1 d β) ∧
    (sInf {v : EReal | ∃ β w z wM wP zM zP,
        IsPerspHANoCutsRelaxFeasible z w wM wP zM zP ∧
          v = perspHAObj X y lam μ d β w z wM wP zM zP} =
      sInf {v : EReal | ∃ β w z wM wP zM zP,
        IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
          v = perspHAObj X y lam μ d β w z wM wP zM zP}) ∧
    (∀ β w z wM wP zM zP,
      IsPerspHANoCutsRelaxOptimal X y lam μ d β w z wM wP zM zP ↔
        IsPerspHARelaxOptimal X y lam μ d β w z wM wP zM zP) := by
  classical
  have hfR_eq : ∀ β, fR X y lam μ 0 0 1 1 d β =
      (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
        ∑ i, (phiBar μ (d i) (residual X y β i) : EReal) := fun β ↦ by
    rw [fR_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ prop_perspectiveLoss hμ (hd0 i) (hd1 i)
  have hlb_noCuts : ∀ β w z wM wP zM zP,
      IsPerspHANoCutsRelaxFeasible z w wM wP zM zP →
        fR X y lam μ 0 0 1 1 d β ≤ perspHAObj X y lam μ d β w z wM wP zM zP := by
    intro β w z wM wP zM zP hf
    rw [hfR_eq β, perspHAObj_eq_sum_phi1DObj_rl X y lam μ d β w z wM wP zM zP
      (fun i ↦ (hf.2.2 i).1) (fun i ↦ (hf.2.2 i).2)]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    exact phiBar_le_phi1DObj_of_simplex hμ (hd0 i) (hd1 i) (hf.1 i).2.1.1 (hf.1 i).2.2.1
      (by linarith [(hf.2.2 i).1, (hf.1 i).1.2])
  have hatt : ∀ β, ∃ w z wM wP zM zP,
      IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
        perspHAObj X y lam μ d β w z wM wP zM zP = fR X y lam μ 0 0 1 1 d β := fun β ↦ by
    have hex : ∀ i, ∃ wMi wPi zMi zPi,
        IsPhi1DFeasible (residual X y β i) μ 0 0 1 1 wMi wPi zMi zPi ∧
          phi1DObj (residual X y β i) μ (d i) wMi wPi zMi zPi =
            (phiBar μ (d i) (residual X y β i) : EReal) := fun i ↦ by
      obtain ⟨wMi, wPi, zMi, zPi, hfi, hlei⟩ :=
        exists_isPhi1DFeasible_le_phiBar (residual X y β i) hμ (hd0 i) (hd1 i)
      exact ⟨wMi, wPi, zMi, zPi, hfi, le_antisymm hlei (phiBar_le_phi1DObj_of_simplex hμ (hd0 i)
        (hd1 i) hfi.2.2.2.2.2.2.2.2.2.1 hfi.2.2.2.2.2.2.2.2.2.2.1 hfi.2.2.2.2.2.2.2.2.2.2.2)⟩
    choose wM wP zM zP hfi heqi using hex
    let z : Fin n → ℝ := fun i ↦ zP i + zM i
    let w : Fin n → ℝ := fun i ↦ wP i - wM i
    refine ⟨w, z, wM, wP, zM, zP, ⟨fun i ↦ ?_, fun i ↦ ⟨(hfi i).1, (hfi i).2.1⟩,
      fun i ↦ ⟨(hfi i).2.2.1, (hfi i).2.2.2.1⟩, fun i ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩, ?_⟩
    · exact ⟨⟨by linarith [(hfi i).2.2.2.2.2.2.2.2.2.1, (hfi i).2.2.2.2.2.2.2.2.2.2.1],
        by linarith [(hfi i).2.2.2.2.2.2.2.2.2.2.2]⟩,
        ⟨(hfi i).2.2.2.2.2.2.2.2.2.1, (hfi i).2.2.2.2.2.2.1⟩,
        ⟨(hfi i).2.2.2.2.2.2.2.2.2.2.1, (hfi i).2.2.2.2.2.2.2.2.1⟩⟩
    · simpa [w, sub_eq_add_neg, add_assoc, add_comm] using (hfi i).2.2.2.2.1
    · rw [hfR_eq β, perspHAObj_eq_sum_phi1DObj_rl X y lam μ d β w z wM wP zM zP
        (fun _ ↦ rfl) (fun _ ↦ rfl)]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ heqi i
  refine ⟨fun β ↦ ?_, ?_, fun β w z wM wP zM zP ↦ ?_⟩
  · apply le_antisymm
    · obtain ⟨w, z, wM, wP, zM, zP, hf, heq⟩ := hatt β
      have hmem : perspHAObj X y lam μ d β w z wM wP zM zP ∈
          {v : EReal | ∃ w z wM wP zM zP,
            IsPerspHANoCutsRelaxFeasible z w wM wP zM zP ∧
              v = perspHAObj X y lam μ d β w z wM wP zM zP} :=
        ⟨w, z, wM, wP, zM, zP, hf.noCuts, rfl⟩
      exact (sInf_le hmem).trans_eq heq
    · refine le_sInf fun v ⟨w, z, wM, wP, zM, zP, hf, hv⟩ ↦ hv ▸ hlb_noCuts β w z wM wP zM zP hf
  · apply le_antisymm
    · refine le_sInf fun v ⟨β, w, z, wM, wP, zM, zP, hf, hv⟩ ↦ ?_
      have hmem : v ∈ {v : EReal | ∃ β w z wM wP zM zP,
          IsPerspHANoCutsRelaxFeasible z w wM wP zM zP ∧
            v = perspHAObj X y lam μ d β w z wM wP zM zP} :=
        ⟨β, w, z, wM, wP, zM, zP, hf.noCuts, hv⟩
      exact sInf_le hmem
    · refine le_sInf fun v ⟨β, w, z, wM, wP, zM, zP, hf, hv⟩ ↦ ?_
      obtain ⟨w₀, z₀, wM₀, wP₀, zM₀, zP₀, hf₀, heq₀⟩ := hatt β
      have hmem : perspHAObj X y lam μ d β w₀ z₀ wM₀ wP₀ zM₀ zP₀ ∈
          {v : EReal | ∃ β w z wM wP zM zP,
            IsPerspHARelaxFeasible X y μ β w z wM wP zM zP ∧
              v = perspHAObj X y lam μ d β w z wM wP zM zP} :=
        ⟨β, w₀, z₀, wM₀, wP₀, zM₀, zP₀, hf₀, rfl⟩
      exact (sInf_le hmem).trans (heq₀.trans_le (hv ▸ hlb_noCuts β w z wM wP zM zP hf))
  · constructor
    · rintro ⟨hf, hfin, hopt⟩
      refine ⟨?_, hfin, fun β' w' z' wM' wP' zM' zP' hf' ↦
        hopt β' w' z' wM' wP' zM' zP' hf'.noCuts⟩
      obtain ⟨w₀, z₀, wM₀, wP₀, zM₀, zP₀, hf₀, heq₀⟩ := hatt β
      have hle_fR : perspHAObj X y lam μ d β w z wM wP zM zP ≤ fR X y lam μ 0 0 1 1 d β :=
        (hopt β w₀ z₀ wM₀ wP₀ zM₀ zP₀ hf₀.noCuts).trans_eq heq₀
      have hphi_nn : ∀ j, 0 ≤ phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) :=
        fun j ↦ phi1DObj_nonneg hμ.le (hd0 j).le (hf.1 j).2.1.1 (hf.1 j).2.2.1
          (by linarith [(hf.2.2 j).1, (hf.1 j).1.2])
      have hphi_fin : ∀ j,
          phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j) ≠ ⊤ := by
        intro j htop; apply hfin
        rw [perspHAObj_eq_sum_phi1DObj_rl X y lam μ d β w z wM wP zM zP
          (fun k ↦ (hf.2.2 k).1) (fun k ↦ (hf.2.2 k).2)]
        have hs : ∑ k, phi1DObj (residual X y β k) μ (d k) (wM k) (wP k) (zM k) (zP k) = ⊤ :=
          top_le_iff.mp (htop ▸ Finset.single_le_sum (fun k _ ↦ hphi_nn k) (Finset.mem_univ j))
        rw [hs, EReal.coe_add_top]
      let F : Fin n → EReal := fun j ↦
        phi1DObj (residual X y β j) μ (d j) (wM j) (wP j) (zM j) (zP j)
      have hF_coe : ∀ j, F j = ((F j).toReal : EReal) := fun j ↦
        (EReal.coe_toReal (hphi_fin j) (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hphi_nn j))).symm
      have hF_ge : ∀ j, phiBar μ (d j) (residual X y β j) ≤ (F j).toReal := fun j ↦ by
        have h1 : (phiBar μ (d j) (residual X y β j) : EReal) ≤ F j :=
          phiBar_le_phi1DObj_of_simplex hμ (hd0 j) (hd1 j) (hf.1 j).2.1.1 (hf.1 j).2.2.1
            (by linarith [(hf.2.2 j).1, (hf.1 j).1.2])
        rwa [hF_coe j, EReal.coe_le_coe_iff] at h1
      rw [perspHAObj_eq_sum_phi1DObj_rl X y lam μ d β w z wM wP zM zP
          (fun k ↦ (hf.2.2 k).1) (fun k ↦ (hf.2.2 k).2), hfR_eq β] at hle_fR
      change (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) + ∑ j, F j ≤
        (((lam / 2) * ‖β‖ ^ 2 : ℝ) : EReal) +
          ∑ j, (phiBar μ (d j) (residual X y β j) : EReal) at hle_fR
      rw [Finset.sum_congr rfl fun j _ ↦ hF_coe j, ereal_coe_sum_rl, ereal_coe_sum_rl,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_fR
      have h1d_feas : ∀ i,
          IsPhi1DFeasible (residual X y β i) μ 0 0 1 1 (wM i) (wP i) (zM i) (zP i) := fun i ↦ by
        have hi_le : (F i).toReal ≤ phiBar μ (d i) (residual X y β i) := by
          by_contra! hgt
          have hsum_gt : ∑ j, phiBar μ (d j) (residual X y β j) < ∑ j, (F j).toReal :=
            Finset.sum_lt_sum (fun j _ ↦ hF_ge j) ⟨i, Finset.mem_univ i, hgt⟩
          linarith
        have hi_er : F i ≤ (phiBar μ (d i) (residual X y β i) : EReal) := by
          rw [hF_coe i, EReal.coe_le_coe_iff]; exact hi_le
        exact isPhi1DFeasible_of_noCuts_opt hμ (hd0 i) (hd1 i)
          ⟨(hf.2.1 i).1, (hf.2.1 i).2, (hf.1 i).2.1.1, (hf.1 i).2.2.1,
            by linarith [(hf.2.2 i).1, (hf.1 i).1.2]⟩ hi_er
      refine ⟨hf.1, hf.2.1, fun i ↦ ⟨(h1d_feas i).2.2.1, (h1d_feas i).2.2.2.1⟩, fun i ↦ ?_,
        hf.2.2⟩
      have h5 := (h1d_feas i).2.2.2.2.1
      rwa [show residual X y β i - wP i + wM i = residual X y β i - w i by
        rw [(hf.2.2 i).2]; ring] at h5
    · rintro ⟨hf, hfin, hopt⟩
      refine ⟨hf.noCuts, hfin, fun β' w' z' wM' wP' zM' zP' hf' ↦ ?_⟩
      obtain ⟨w₀, z₀, wM₀, wP₀, zM₀, zP₀, hf₀, heq₀⟩ := hatt β'
      exact (hopt β' w₀ z₀ wM₀ wP₀ zM₀ zP₀ hf₀).trans
        (heq₀.trans_le (hlb_noCuts β' w' z' wM' wP' zM' zP' hf'))

attribute [nolint defsWithUnderscore] phiBar phiBarDeriv IsPhi1DNoCutsFeasible
  IsPerspHANoCutsRelaxFeasible IsPerspHARelaxOptimal IsPerspHANoCutsRelaxOptimal

end Papers.arxiv_2604_11584
