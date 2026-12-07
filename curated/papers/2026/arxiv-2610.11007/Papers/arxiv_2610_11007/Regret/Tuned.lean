module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_11007.Regret.Upper
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuned Exploration, Edit-Cap Regret Rates, Remark Bounds, and Errata Witnesses

Formalizes the tuned exploration schedule and $O(T^{2/3}(\ln N T)^{1/3})$ learning-term
bounds (`cor:tuned` and its $\bar\Delta$ tuning remark), the edit-capped rate bound (`thm:etc`),
upper bounds on $\Delta_{\max}$ for signed and nonnegative item values, the two errata
counterexamples for Corollary C.12 and its remark, and a concrete non-vacuity benchmark witness
from Section 4.4 and Appendix C.5 of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *Curating
Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback*
(`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `tunedC1`, `minExploreN0`, `tunedExploreN0`, `etc_lambdaTerm_tuned_of_bound_le`,
  `etc_lambdaTerm_tuned_le`, `etc_regret_tuned_of_bound_le`, `etc_regret_tuned`: Corollary C.12
  (`cor:tuned`) tuned exploration lengths and $O(T^{2/3}(\ln NT)^{1/3})$ learning-term bounds.
- `etc_regret_thm`: Theorem 4.4 (`thm:etc`) regret and $O((N/m) L \Delta_{\max})$ edit-cap
  rate bound.
- `maxSessionLoss_le_maxCard_add_pool`, `maxSessionLoss_le_card_add_cost`: valid upper bounds
  on $\Delta_{\max}$ for the tuning remark under general signed vs. nonnegative item values.
- `cor_tuned_deltaMax_zero_counterexample`, `signedRemark_deltaMax_counterexample`,
  `etc_benchmark_witness`: explicit errata counterexamples and non-vacuity witness.

## Source correspondence

- Edit-cap rate theorem: Section 4.4 (`\label{sec:editcap}`, `\label{thm:etc}`).
- Tuned exploration corollary and $\bar\Delta$ tuning remark: Appendix C.5 (`\label{app:regret}`,
  `\label{cor:tuned}`).

## Formalization notes

Two discrepancies in Corollary C.12 (`\label{cor:tuned}`) and its remark (`main.tex`, lines
1784--1820) are recorded and formalized explicitly:

1. When $\Delta_{\max} = 0$, the literal displayed bound for $\Lambda_T(n_0)$ in Corollary C.12 has
   right-hand side $0$ while $\Lambda_T(n_0) > 0$ (`cor_tuned_deltaMax_zero_counterexample`),
   whereas the regret inequality $\mathrm{Reg}_T \le \dots$ still holds unconditionally
   (`etc_regret_tuned`).
2. In the subsequent tuning remark (`main.tex`, lines 1817--1818), $\bar\Delta = n_B + \kappa B$
   fails as a general upper bound on $\Delta_{\max}$ when item values $w_i$ may be negative or
   $B' < B$ (`signedRemark_deltaMax_counterexample`); under `MagnitudeCondition`, the unconditional
   bound $\Delta_{\max} \le n_B + N + \kappa B$ holds (`maxSessionLoss_le_maxCard_add_pool`), and
   $\Delta_{\max} \le n_B + \kappa B$ holds when $w_i \ge 0$ (`maxSessionLoss_le_card_add_cost`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Tuned Exploration Coefficients and Arithmetic Balance (`cor:tuned`) -/

/-- Tuning coefficient
$C_1 = 2 n_B \bigl((2 + K_g)/g_s + (1 + K_g) L_{1/g} s / (\lambda \gamma_s)\bigr)
\sqrt{\ln(6 N T) / p_{\min}}$ satisfying $2 n_B \varepsilon_{\mathrm{SD}}(n_0) = C_1 n_0^{-1/2}$. -/
noncomputable def tunedC1 {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin : ℝ) : ℝ :=
  2 * (nB : ℝ) *
    ((2 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) / gMinBatch hT +
      (1 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) * invGLipschitz hT * (s : ℝ) /
        (hT.lambda * gammaBatch hT)) *
    Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin)

/-- Definitional unfolding lemma for `tunedC1`. -/
theorem tunedC1_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin : ℝ) :
    tunedC1 hT N T nB pMin =
      2 * (nB : ℝ) *
        ((2 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) / gMinBatch hT +
          (1 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) * invGLipschitz hT * (s : ℝ) /
            (hT.lambda * gammaBatch hT)) *
        Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin) := by
  unfold tunedC1; rfl

/-- Nonnegativity $0 \le C_1$. -/
theorem tunedC1_nonneg {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin : ℝ) : 0 ≤ tunedC1 hT N T nB pMin := by
  rw [tunedC1_def]
  have hKg := nonneg_scaledGLipschitz M ((nB : ℝ) * hT.aMax)
  have hL := nonneg_invGLipschitz hT
  have hgs := (gMinBatch_pos hT).le
  have hLam := hT.lambda_pos.le
  have hGam := (gammaBatch_pos hT).le
  positivity

/-- Strict positivity $0 < C_1$ when $N, T, n_B \ge 1$ and $p_{\min} > 0$. -/
theorem tunedC1_pos {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    {N T nB : ℕ} {pMin : ℝ} (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hnB : 1 ≤ nB) (hpMin : 0 < pMin) :
    0 < tunedC1 hT N T nB pMin := by
  rw [tunedC1_def]
  have h6NT : (1 : ℝ) < 6 * (N : ℝ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith
  have hLog : 0 < Real.log (6 * (N : ℝ) * (T : ℝ)) := Real.log_pos h6NT
  have hSqrt : 0 < Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin) :=
    Real.sqrt_pos.mpr (div_pos hLog hpMin)
  have hKg := nonneg_scaledGLipschitz M ((nB : ℝ) * hT.aMax)
  have hL := nonneg_invGLipschitz hT
  have hgs := gMinBatch_pos hT
  have hLam := hT.lambda_pos
  have hGam := gammaBatch_pos hT
  have hTerm1 : 0 < (2 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) / gMinBatch hT := by positivity
  have hTerm2 : 0 ≤ (1 + scaledGLipschitz M ((nB : ℝ) * hT.aMax)) * invGLipschitz hT * (s : ℝ) /
      (hT.lambda * gammaBatch hT) := by positivity
  have hnBPos : (0 : ℝ) < (nB : ℝ) := by exact_mod_cast hnB
  positivity

/-- Identity $2 n_B \varepsilon_{\mathrm{SD}}(n_0) = C_1 n_0^{-1/2}$ for $N, T \ge 1$ and
$p_{\min} > 0$. -/
theorem two_mul_card_mul_epsSD_eq_tunedC1_rpow {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {N T nB n0 : ℕ} {pMin : ℝ}
    (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hpMin : 0 < pMin) :
    2 * (nB : ℝ) * epsSD hT N T nB pMin n0 =
      tunedC1 hT N T nB pMin * (n0 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h6NT : (1 : ℝ) < 6 * (N : ℝ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    nlinarith
  have hLog : 0 ≤ Real.log (6 * (N : ℝ) * (T : ℝ)) := (Real.log_pos h6NT).le
  have hn0Nonneg : 0 ≤ (n0 : ℝ) := Nat.cast_nonneg n0
  have hSplit :
      Real.log (6 * (N : ℝ) * (T : ℝ)) / ((n0 : ℝ) * pMin) =
        (Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin) * (n0 : ℝ)⁻¹ := by
    ring
  have hSqrt :
      Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / ((n0 : ℝ) * pMin)) =
        Real.sqrt (Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin) * (n0 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hInvSqrt : Real.sqrt (n0 : ℝ)⁻¹ = (n0 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hn0Nonneg (1 / 2 : ℝ),
        ← Real.rpow_neg hn0Nonneg (1 / 2 : ℝ)]
    rw [hSplit, Real.sqrt_mul (div_nonneg hLog hpMin.le), hInvSqrt]
  rw [epsSD_def, epsZero_def, hSqrt, tunedC1_def]
  ring

/-- Minimum exploration threshold $n_{\min} = \lceil 8 \ln(6 N T) / p_{\min} \rceil$. -/
noncomputable def minExploreN0 (N T : ℕ) (pMin : ℝ) : ℕ :=
  ⌈8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin⌉₊

/-- Definitional unfolding lemma for `minExploreN0`. -/
theorem minExploreN0_def (N T : ℕ) (pMin : ℝ) :
    minExploreN0 N T pMin = ⌈8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin⌉₊ := by
  unfold minExploreN0; rfl

/-- Threshold inequality $8 \ln(6 N T) / p_{\min} \le n_{\min}$. -/
theorem le_minExploreN0 (N T : ℕ) (pMin : ℝ) :
    8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin ≤ (minExploreN0 N T pMin : ℝ) := by
  rw [minExploreN0_def]; exact Nat.le_ceil _

/-- Positivity $1 \le n_{\min}$ when $N, T \ge 1$ and $0 < p_{\min} \le 1$. -/
theorem one_le_minExploreN0 {N T : ℕ} {pMin : ℝ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hpPos : 0 < pMin) (hpLe : pMin ≤ 1) : 1 ≤ minExploreN0 N T pMin := by
  have h6NT : (6 : ℝ) ≤ 6 * (N : ℝ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hExpLt6 : Real.exp 1 < 6 := by
    have hBnd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 1) one_pos
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, abs_one, Nat.factorial_one, one_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.cast_ofNat] at hBnd
    linarith [(abs_le.mp hBnd).2]
  have hLogGt1 : 1 < Real.log (6 * (N : ℝ) * (T : ℝ)) := by
    have hLog := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hExpLt6 h6NT)
    rwa [Real.log_exp] at hLog
  have hGt1 : 1 < 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin := by
    have h8 : 8 < 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) := by linarith
    have hDiv : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) ≤
        8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin :=
      le_div_self (by linarith) hpPos hpLe
    linarith
  have hCast : (1 : ℝ) < (minExploreN0 N T pMin : ℝ) :=
    lt_of_lt_of_le hGt1 (le_minExploreN0 N T pMin)
  exact_mod_cast hCast.le

/-- Tuned exploration length
$n_0 = \max\bigl(n_{\min},\, \lceil (T C_1 / (2 J \bar\Delta))^{2/3} \rceil\bigr)$
(where Lean division sets $y / 0 = 0$). -/
noncomputable def tunedExploreN0 {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin ΔBar : ℝ) : ℕ :=
  max (minExploreN0 N T pMin)
    ⌈((T : ℝ) * tunedC1 hT N T nB pMin / (2 * (etcBatchCount N s : ℝ) * ΔBar)) ^
      (2 / 3 : ℝ)⌉₊

/-- Definitional unfolding lemma for `tunedExploreN0`. -/
theorem tunedExploreN0_def {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin ΔBar : ℝ) :
    tunedExploreN0 hT N T nB pMin ΔBar =
      max (minExploreN0 N T pMin)
        ⌈((T : ℝ) * tunedC1 hT N T nB pMin / (2 * (etcBatchCount N s : ℝ) * ΔBar)) ^
          (2 / 3 : ℝ)⌉₊ := by
  unfold tunedExploreN0; rfl

/-- Monotonicity $n_{\min} \le n_0$. -/
theorem minExploreN0_le_tunedExploreN0 {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) (N T nB : ℕ) (pMin ΔBar : ℝ) :
    minExploreN0 N T pMin ≤ tunedExploreN0 hT N T nB pMin ΔBar := by
  rw [tunedExploreN0_def]; exact le_max_left _ _

/-- Threshold inequality $8 \ln(6 N T) / p_{\min} \le n_0$. -/
theorem le_tunedExploreN0 {M : SharedDilutionModel} {s : ℕ} (hT : TiedLoadsCondition M s)
    (N T nB : ℕ) (pMin ΔBar : ℝ) :
    8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / pMin ≤
      (tunedExploreN0 hT N T nB pMin ΔBar : ℝ) :=
  (le_minExploreN0 N T pMin).trans
    (Nat.cast_le.mpr (minExploreN0_le_tunedExploreN0 hT N T nB pMin ΔBar))

private lemma three_mul_two_rpow_le : (3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 19 / 10 := by
  have hNonneg : 0 ≤ (3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  refine (pow_le_pow_iff_left₀ hNonneg (by norm_num) (by norm_num : 3 ≠ 0)).mp ?_
  have hPow : ((3 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = (27 : ℝ) / 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 / 3 : ℝ))) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hPow]
  norm_num

private lemma tuned_balance_ineq {aAct aTune b : ℝ} {nMin : ℕ}
    (haLe : aAct ≤ aTune) (haPos : 0 < aTune) (hb0 : 0 ≤ b) :
    let n0 := max nMin ⌈(b / (2 * aTune)) ^ (2 / 3 : ℝ)⌉₊
    aAct * (n0 : ℝ) + b * (n0 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (19 / 10 : ℝ) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) + aTune * ((nMin : ℝ) + 1) := by
  intro n0
  rcases eq_or_lt_of_le hb0 with rfl | hbPos
  · have hn0Eq : n0 = nMin := by simp [n0, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    have h0Pow : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [hn0Eq, zero_mul, add_zero, h0Pow, mul_zero, zero_add]
    have hnMinLe : (nMin : ℝ) ≤ (nMin : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    exact (mul_le_mul_of_nonneg_right haLe (Nat.cast_nonneg nMin)).trans
      (mul_le_mul_of_nonneg_left hnMinLe haPos.le)
  · let nStar : ℝ := (b / (2 * aTune)) ^ (2 / 3 : ℝ)
    have hnStarPos : 0 < nStar := Real.rpow_pos_of_pos (div_pos hbPos (by linarith)) _
    have hnStarLe : nStar ≤ (n0 : ℝ) :=
      (Nat.le_ceil nStar).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hPowLe : (n0 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ nStar ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hnStarPos hnStarLe (by norm_num)
    have h2Pos : (0 : ℝ) < 2 := by norm_num
    have h2PowPos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos h2Pos _
    have haPowPos : 0 < aTune ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos haPos _
    have hb13Pos : 0 < b ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hbPos _
    have hTermA : aTune * nStar =
        (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
      have haSplit : aTune = aTune ^ (1 / 3 : ℝ) * aTune ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add haPos]; norm_num
      have h2Mul : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add h2Pos]; norm_num
      dsimp only [nStar]
      rw [Real.div_rpow hbPos.le (by positivity : 0 ≤ 2 * aTune),
        Real.mul_rpow h2Pos.le haPos.le]
      calc
        aTune * (b ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (2 / 3 : ℝ) * aTune ^ (2 / 3 : ℝ)))
            = (aTune ^ (1 / 3 : ℝ) * aTune ^ (2 / 3 : ℝ)) *
                (b ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (2 / 3 : ℝ) * aTune ^ (2 / 3 : ℝ))) := by
              rw [← haSplit]
        _ = (1 / (2 : ℝ) ^ (2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
            field_simp [h2PowPos.ne', haPowPos.ne']
        _ = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ)) *
              aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by rw [h2Mul]
        _ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
            field_simp [h2PowPos.ne']
    have hTermB : b * nStar ^ (-(1 / 2 : ℝ)) =
        2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
      have hbSplit : b = b ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hbPos]; norm_num
      have h2Split : (2 : ℝ) ^ (1 / 3 : ℝ) = 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [show (1 / 3 : ℝ) = 1 + -(2 / 3 : ℝ) by norm_num, Real.rpow_add h2Pos, Real.rpow_one]
      have hStarPow : nStar ^ (-(1 / 2 : ℝ)) =
          ((2 : ℝ) ^ (1 / 3 : ℝ) * aTune ^ (1 / 3 : ℝ)) / b ^ (1 / 3 : ℝ) := by
        dsimp only [nStar]
        rw [← Real.rpow_mul (div_pos hbPos (by linarith)).le]
        norm_num
        rw [Real.rpow_neg (div_pos hbPos (by linarith)).le,
          Real.div_rpow hbPos.le (by positivity : 0 ≤ 2 * aTune), inv_div,
          Real.mul_rpow h2Pos.le haPos.le]
      rw [hStarPow, h2Split]
      calc
        b * (2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) / b ^ (1 / 3 : ℝ))
            = (b ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ)) *
                (2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) / b ^ (1 / 3 : ℝ)) := by
              rw [← hbSplit]
        _ = 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
            field_simp [hb13Pos.ne']
    have hBnd2 : b * (n0 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) :=
      (mul_le_mul_of_nonneg_left hPowLe hbPos.le).trans_eq hTermB
    have hCoefNonneg : 0 ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
      positivity
    have hSum3 :
        3 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ)) ≤
          (19 / 10 : ℝ) * aTune ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) := by
      have ha13 : 0 ≤ aTune ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos haPos (1 / 3 : ℝ)).le
      have hb23 : 0 ≤ b ^ (2 / 3 : ℝ) := (Real.rpow_pos_of_pos hbPos (2 / 3 : ℝ)).le
      have hMul := mul_le_mul_of_nonneg_right three_mul_two_rpow_le (mul_nonneg ha13 hb23)
      linarith
    by_cases hMax : ⌈nStar⌉₊ ≤ nMin
    · have hn0Eq : n0 = nMin := max_eq_left hMax
      have hActLe : aAct * (n0 : ℝ) ≤ aTune * ((nMin : ℝ) + 1) := by
        rw [hn0Eq]
        exact (mul_le_mul_of_nonneg_right haLe (Nat.cast_nonneg nMin)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) haPos.le)
      linarith
    · have hn0Eq : n0 = ⌈nStar⌉₊ := max_eq_right (not_le.mp hMax).le
      have hCeilLt : (n0 : ℝ) < nStar + 1 := by
        rw [hn0Eq]; exact Nat.ceil_lt_add_one hnStarPos.le
      have hActLe : aAct * (n0 : ℝ) ≤ aTune * nStar + aTune * ((nMin : ℝ) + 1) := by
        have h1 : aAct * (n0 : ℝ) ≤ aTune * (nStar + 1) :=
          (mul_le_mul_of_nonneg_right haLe (Nat.cast_nonneg n0)).trans
            (mul_le_mul_of_nonneg_left hCeilLt.le haPos.le)
        have h2 : aTune ≤ aTune * ((nMin : ℝ) + 1) :=
          le_mul_of_one_le_right haPos.le (by linarith [Nat.cast_nonneg (α := ℝ) nMin])
        linarith
      linarith

/-! ### Tuned Regret Bounds (`cor:tuned`) and Edit-Cap Rate (`thm:etc`) -/

/-- Tuned learning regret bound (`cor:tuned` and tuning remark) for any known upper bound
$\bar\Delta \ge \Delta_{\max}$ with $\bar\Delta > 0$. -/
theorem etc_lambdaTerm_tuned_of_bound_le {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {N T nB : ℕ} {pMin ΔMax ΔBar : ℝ}
    (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hJ : 1 ≤ etcBatchCount N s) (hpMin : 0 < pMin)
    (hDeltaLe : ΔMax ≤ ΔBar) (hDeltaBar : 0 < ΔBar) :
    let n0 := tunedExploreN0 hT N T nB pMin ΔBar
    let J := etcBatchCount N s
    let C1 := tunedC1 hT N T nB pMin
    etcLambdaTerm hT N T n0 nB pMin ΔMax ≤
      (19 / 10 : ℝ) * ((J : ℝ) * ΔBar) ^ (1 / 3 : ℝ) * (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
        (J : ℝ) * ΔBar * ((minExploreN0 N T pMin : ℝ) + 1) + ΔMax := by
  intro n0 J C1
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have haLe : (J : ℝ) * ΔMax ≤ (J : ℝ) * ΔBar := mul_le_mul_of_nonneg_left hDeltaLe hJPos.le
  have haPos : 0 < (J : ℝ) * ΔBar := mul_pos hJPos hDeltaBar
  have hb0 : 0 ≤ C1 * (T : ℝ) := mul_nonneg (tunedC1_nonneg hT N T nB pMin) (Nat.cast_nonneg T)
  have hBal := tuned_balance_ineq (nMin := minExploreN0 N T pMin) haLe haPos hb0
  have hn0Eq :
      n0 = max (minExploreN0 N T pMin)
        ⌈(C1 * (T : ℝ) / (2 * ((J : ℝ) * ΔBar))) ^ (2 / 3 : ℝ)⌉₊ := by
    dsimp only [n0, J, C1]
    rw [tunedExploreN0_def]
    congr 2
    ring
  rw [etcLambdaTerm_def]
  by_cases hn0 : 1 ≤ n0
  · have hSD : 2 * (nB : ℝ) * (T : ℝ) * epsSD hT N T nB pMin n0 =
        C1 * (T : ℝ) * (n0 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hMul := two_mul_card_mul_epsSD_eq_tunedC1_rpow hT (nB := nB) (n0 := n0) hN hT1 hpMin
      calc
        2 * (nB : ℝ) * (T : ℝ) * epsSD hT N T nB pMin n0
            = (T : ℝ) * (2 * (nB : ℝ) * epsSD hT N T nB pMin n0) := by ring
        _ = (T : ℝ) * (C1 * (n0 : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hMul]
        _ = C1 * (T : ℝ) * (n0 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    rw [hSD, show ΔMax * (J : ℝ) * (n0 : ℝ) = ((J : ℝ) * ΔMax) * (n0 : ℝ) by ring]
    rw [← hn0Eq] at hBal
    linarith
  · have hn0Zero : n0 = 0 := by omega
    have hEps0 : epsSD hT N T nB pMin 0 = 0 := by
      rw [epsSD_def, epsZero_def]
      simp
    rw [hn0Zero, Nat.cast_zero, mul_zero, hEps0, mul_zero, zero_add, zero_add]
    have hRHSNonneg :
        0 ≤ (19 / 10 : ℝ) * ((J : ℝ) * ΔBar) ^ (1 / 3 : ℝ) * (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
          (J : ℝ) * ΔBar * ((minExploreN0 N T pMin : ℝ) + 1) := by
      have hPow1 : 0 ≤ ((J : ℝ) * ΔBar) ^ (1 / 3 : ℝ) := Real.rpow_nonneg haPos.le _
      have hPow2 : 0 ≤ (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hb0 _
      have hnMin : 0 ≤ (minExploreN0 N T pMin : ℝ) := Nat.cast_nonneg _
      positivity
    linarith

/-- Literal learning-term bound of Corollary C.12 (`cor:tuned`) when $\Delta_{\max} > 0$. -/
theorem etc_lambdaTerm_tuned_le {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {N T nB : ℕ} {pMin ΔMax : ℝ}
    (hN : 1 ≤ N) (hT1 : 1 ≤ T) (hJ : 1 ≤ etcBatchCount N s) (hpMin : 0 < pMin)
    (hDeltaPos : 0 < ΔMax) :
    let n0 := tunedExploreN0 hT N T nB pMin ΔMax
    let J := etcBatchCount N s
    let C1 := tunedC1 hT N T nB pMin
    etcLambdaTerm hT N T n0 nB pMin ΔMax ≤
      (19 / 10 : ℝ) * ((J : ℝ) * ΔMax) ^ (1 / 3 : ℝ) * (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
        (J : ℝ) * ΔMax * ((minExploreN0 N T pMin : ℝ) + 1) + ΔMax :=
  etc_lambdaTerm_tuned_of_bound_le hT hN hT1 hJ hpMin le_rfl hDeltaPos

/-- Corollary C.12 (`cor:tuned`) tuned with any known upper bound $\bar\Delta \ge \Delta_{\max}$
with $\bar\Delta > 0$ (tuning remark in Appendix C.5). -/
theorem etc_regret_tuned_of_bound_le (M : SharedDilutionModel) (ϖ : FeedbackChannel)
    (laws : GainLaws ϖ) (hMag : MagnitudeCondition ϖ laws)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N m L T : ℕ} {B ΔBar : ℝ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hcPos : ∀ i, 0 < M.tokenCost i) (hB : maxPoolCost M.tokenCost N ≤ B)
    (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N)))
    (hDeltaLe : maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice B N ≤ ΔBar)
    (hDeltaBar : 0 < ΔBar) :
    let s := etcBatchSize m B (maxPoolCost M.tokenCost N)
    let B' := effectiveBudget M hTied.lambda B
    let nB := maxFeasibleCard M.tokenCost B' N
    let n0 := tunedExploreN0 hTied N T nB hMag.pMin ΔBar
    let π := etcPolicy hTied B' N m n0 L
    let ΔMax := maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice B N
    let C1 := tunedC1 hTied N T nB hMag.pMin
    (∀ u < T, ∀ᵐ ω ∂trajMeasure π (magSessionKernel ϖ laws) T,
      IsFeasibleFile M.tokenCost B N (playedFile T u ω)) ∧
    (∀ᵐ ω ∂trajMeasure π (magSessionKernel ϖ laws) T,
      IsEpochEditCapped L T m (fun u ↦ playedFile T u ω)) ∧
    policyRegret M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N T π (magSessionKernel ϖ laws) ≤
      ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ)) +
        ((19 / 10 : ℝ) * ((etcBatchCount N s : ℝ) * ΔBar) ^ (1 / 3 : ℝ) *
          (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
          (etcBatchCount N s : ℝ) * ΔBar * ((minExploreN0 N T hMag.pMin : ℝ) + 1) + ΔMax) := by
  intro s B' nB n0 π ΔMax C1
  have hcMaxPos : 0 < maxPoolCost M.tokenCost N :=
    maxPoolCost_pos hN fun i _ ↦ hcPos i
  have hsPos : 1 ≤ s := one_le_etcBatchSize hm hcMaxPos hB
  have hJPos : 1 ≤ etcBatchCount N s := etcBatchCount_pos hN hsPos
  have hFull := etc_regret_full M ϖ laws hMag hComp hVal hm hN hL hT hcPos hB hTied
    (le_tunedExploreN0 hTied N T nB hMag.pMin ΔBar)
  have hLam := etc_lambdaTerm_tuned_of_bound_le hTied (nB := nB) hN hT hJPos hMag.pMin_pos
    hDeltaLe hDeltaBar
  refine ⟨hFull.1, hFull.2.1, hFull.2.2.trans ?_⟩
  linarith

/-- Corollary C.12 (`cor:tuned`, tuned exploration): setting $n_0 = \max(n_{\min}, \lceil \dots
\rceil)$ yields feasibility, per-epoch $m$-edit cap, and $O(T^{2/3}(\ln N T)^{1/3})$ regret
for all $\Delta_{\max} \ge 0$. -/
theorem etc_regret_tuned (M : SharedDilutionModel) (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N m L T : ℕ} {B : ℝ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hcPos : ∀ i, 0 < M.tokenCost i) (hB : maxPoolCost M.tokenCost N ≤ B)
    (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N))) :
    let s := etcBatchSize m B (maxPoolCost M.tokenCost N)
    let B' := effectiveBudget M hTied.lambda B
    let nB := maxFeasibleCard M.tokenCost B' N
    let n0 := tunedExploreN0 hTied N T nB hMag.pMin
      (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice B N)
    let π := etcPolicy hTied B' N m n0 L
    let ΔMax := maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice B N
    let C1 := tunedC1 hTied N T nB hMag.pMin
    (∀ u < T, ∀ᵐ ω ∂trajMeasure π (magSessionKernel ϖ laws) T,
      IsFeasibleFile M.tokenCost B N (playedFile T u ω)) ∧
    (∀ᵐ ω ∂trajMeasure π (magSessionKernel ϖ laws) T,
      IsEpochEditCapped L T m (fun u ↦ playedFile T u ω)) ∧
    policyRegret M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N T π (magSessionKernel ϖ laws) ≤
      ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ)) +
        ((19 / 10 : ℝ) * ((etcBatchCount N s : ℝ) * ΔMax) ^ (1 / 3 : ℝ) *
          (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
          (etcBatchCount N s : ℝ) * ΔMax * ((minExploreN0 N T hMag.pMin : ℝ) + 1) + ΔMax) := by
  intro s B' nB n0 π ΔMax C1
  have hcMaxPos : 0 < maxPoolCost M.tokenCost N :=
    maxPoolCost_pos hN fun i _ ↦ hcPos i
  have hBNonneg : 0 ≤ B := (lt_of_lt_of_le hcMaxPos hB).le
  have hDelta0 : 0 ≤ ΔMax :=
    nonneg_maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice hBNonneg N
  rcases eq_or_lt_of_le hDelta0 with hZero | hPos
  · have hFull := etc_regret_full M ϖ laws hMag hComp hVal hm hN hL hT hcPos hB hTied
      (le_tunedExploreN0 hTied N T nB hMag.pMin ΔMax)
    refine ⟨hFull.1, hFull.2.1, ?_⟩
    let μ := trajMeasure π (magSessionKernel ϖ laws) T
    have hTermZero : ∀ u < T,
        optValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
            M.tokenPrice B N -
          ∫ ω, netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
            M.tokenPrice (playedFile T u ω) ∂μ ≤ 0 := by
      intro u hu
      have hIntPlayed : Integrable (fun ω ↦ netValue M.tokenCost M.toAssortmentModel.itemValue
          M.toAssortmentModel.compliance M.tokenPrice (playedFile T u ω)) μ :=
        integrable_netValue_playedFile _ _ _ _ N T u ((hFull.1 u hu).mono fun _ h ↦ h.1)
      have hAe : ∀ᵐ ω ∂μ,
          optValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
              M.tokenPrice B N -
            netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
              M.tokenPrice (playedFile T u ω) ≤ 0 :=
        (hFull.1 u hu).mono fun ω hFeas ↦
          (optValue_sub_netValue_le_maxSessionLoss hBNonneg hFeas).trans_eq hZero.symm
      have hMono := integral_mono_ae ((integrable_const _).sub hIntPlayed) (integrable_const 0) hAe
      have hDiffEq :
          ∫ ω, (optValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
              M.tokenPrice B N -
            netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
              M.tokenPrice (playedFile T u ω)) ∂μ =
            optValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
              M.tokenPrice B N -
            ∫ ω, netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
              M.tokenPrice (playedFile T u ω) ∂μ := by
        rw [integral_sub (integrable_const _) hIntPlayed]
        simp
      have hZeroInt : ∫ _ω : Trajectory (ℕ → ObsSymbol × (Unit ⊕ ℝ)) T, (0 : ℝ) ∂μ = 0 := by simp
      change ∫ ω, (optValue _ _ _ _ _ _ - netValue _ _ _ _ (playedFile T u ω)) ∂μ ≤ _ at hMono
      linarith
    have hReg0 : policyRegret M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice B N T π (magSessionKernel ϖ laws) ≤ 0 := by
      rw [policyRegret_def]
      exact (Finset.sum_le_sum fun u hu ↦ hTermZero u (Finset.mem_range.mp hu)).trans_eq (by simp)
    have hZeroEq : ΔMax = 0 := hZero.symm
    have hRhs0 :
        ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ)) +
          ((19 / 10 : ℝ) * ((etcBatchCount N s : ℝ) * ΔMax) ^ (1 / 3 : ℝ) *
            (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
            (etcBatchCount N s : ℝ) * ΔMax * ((minExploreN0 N T hMag.pMin : ℝ) + 1) +
            ΔMax) = 0 := by
      rw [hZeroEq, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
      ring
    exact hReg0.trans_eq hRhs0.symm
  · exact etc_regret_tuned_of_bound_le M ϖ laws hMag hComp hVal hm hN hL hT hcPos hB hTied
      le_rfl hPos

private lemma etcBatchSize_eq_div_two_of_le {m : ℕ} {B cMax : ℝ}
    (hmLe : (m : ℝ) ≤ 2 * B / cMax) : etcBatchSize m B cMax = m / 2 := by
  rw [etcBatchSize_def]
  refine min_eq_left (Nat.le_floor ?_)
  have hDiv : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : m / 2 * 2 ≤ m)
  linarith [show 2 * B / cMax = 2 * (B / cMax) by ring]

/-- Theorem 4.4 (`thm:etc`): ETC-$m$ achieves the regret bound of `thm:etcfull`, and whenever
$m \le 2 B / c_{\max}$ the edit-cap overhead satisfies
$\Delta_{\max} L (J + \lceil (s + n_B)/m \rceil) \le \Delta_{\max} L (4 N / m + 3)$. -/
theorem etc_regret_thm (M : SharedDilutionModel) (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (hMag : MagnitudeCondition ϖ laws)
    (hComp : ∀ S i, ϖ.compliance S i = M.compliance S i)
    (hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i)
    {N m n0 L T : ℕ} {B : ℝ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hcPos : ∀ i, 0 < M.tokenCost i) (hB : maxPoolCost M.tokenCost N ≤ B)
    (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N)))
    (hn0 : 8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ)) :
    let s := etcBatchSize m B (maxPoolCost M.tokenCost N)
    let B' := effectiveBudget M hTied.lambda B
    let nB := maxFeasibleCard M.tokenCost B' N
    let π := etcPolicy hTied B' N m n0 L
    let ΔMax := maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice B N
    policyRegret M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N T π (magSessionKernel ϖ laws) ≤
      ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ)) +
        etcLambdaTerm hTied N T n0 nB hMag.pMin ΔMax ∧
    ((m : ℝ) ≤ 2 * B / maxPoolCost M.tokenCost N →
      ΔMax * (L : ℝ) * ((etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ)) ≤
        ΔMax * (L : ℝ) * (4 * (N : ℝ) / (m : ℝ) + 3)) := by
  intro s B' nB π ΔMax
  have hFull := etc_regret_full M ϖ laws hMag hComp hVal hm hN hL hT hcPos hB hTied hn0
  refine ⟨hFull.2.2, fun hmLe ↦ ?_⟩
  have hcMaxPos : 0 < maxPoolCost M.tokenCost N := maxPoolCost_pos hN fun i _ ↦ hcPos i
  have hBNonneg : 0 ≤ B := (lt_of_lt_of_le hcMaxPos hB).le
  have hDelta0 : 0 ≤ ΔMax :=
    nonneg_maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice hBNonneg N
  have hsEq : s = m / 2 := etcBatchSize_eq_div_two_of_le hmLe
  have hsPos : 1 ≤ s := by omega
  have hm3 : (m : ℝ) / 3 ≤ (s : ℝ) := by
    have hNat : m ≤ 3 * s := by omega
    have : (m : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hNat
    linarith
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsRPos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hsPos
  have hJLe : (etcBatchCount N s : ℝ) ≤ 3 * (N : ℝ) / (m : ℝ) + 1 := by
    have hDivNat : ((N / s : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hsRPos]
      exact_mod_cast Nat.div_mul_le_self N s
    have hInv : (N : ℝ) / (s : ℝ) ≤ (N : ℝ) / ((m : ℝ) / 3) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hm3
    have hJNat : (etcBatchCount N s : ℝ) ≤ ((N / s : ℕ) : ℝ) + 1 := by
      exact_mod_cast etcBatchCount_le_div_add_one N s
    have h3 : (N : ℝ) / ((m : ℝ) / 3) = 3 * (N : ℝ) / (m : ℝ) := by ring
    linarith
  have hMoveLe : (moveEpochs s nB m : ℝ) ≤ (N : ℝ) / (m : ℝ) + 2 := by
    have hsLeM : s ≤ m := by omega
    have hnBLeN : nB ≤ N := maxFeasibleCard_le_pool M.tokenCost B' N
    have hDivNat : (((s + nB) / m : ℕ) : ℝ) ≤ ((s + nB : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmPos]
      exact_mod_cast Nat.div_mul_le_self (s + nB) m
    have hMoveNat : (moveEpochs s nB m : ℝ) ≤ (((s + nB) / m : ℕ) : ℝ) + 1 := by
      exact_mod_cast moveEpochs_le_div_add_one s nB m
    have hSumLe : ((s + nB : ℕ) : ℝ) / (m : ℝ) ≤ ((m : ℝ) + (N : ℝ)) / (m : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hmPos.le
      exact_mod_cast Nat.add_le_add hsLeM hnBLeN
    have hSplit : ((m : ℝ) + (N : ℝ)) / (m : ℝ) = 1 + (N : ℝ) / (m : ℝ) := by
      field_simp [hmPos.ne']
    linarith
  have hSum : (etcBatchCount N s : ℝ) + (moveEpochs s nB m : ℝ) ≤ 4 * (N : ℝ) / (m : ℝ) + 3 := by
    linarith [show 3 * (N : ℝ) / (m : ℝ) + (N : ℝ) / (m : ℝ) = 4 * (N : ℝ) / (m : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left hSum (mul_nonneg hDelta0 (Nat.cast_nonneg L))

/-! ### Upper Bounds on $\Delta_{\max}$ for the Tuning Remark -/

/-- Unconditional upper bound $\Delta_{\max} \le n_B + N + \kappa B$ under $|w_i| \le 1$ and
tied loads (`maxSessionLoss_le_maxCard_add_pool`). -/
theorem maxSessionLoss_le_maxCard_add_pool {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, |M.toAssortmentModel.itemValue i| ≤ 1) (N : ℕ) :
    let B' := effectiveBudget M hT.lambda B
    let nB := maxFeasibleCard M.tokenCost B' N
    maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N ≤ (nB : ℝ) + (N : ℝ) + M.tokenPrice * B := by
  intro B' nB
  obtain ⟨SStar, hOpt, hMem⟩ :=
    exists_isOptimalFile_mem_effectiveFeasibleFinset M hB hT.lambda_pos hT.tied_eq hw N
  have hOptLe : optValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N ≤ (nB : ℝ) := by
    have hOpt' : IsOptimalFile M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice B N SStar := hOpt
    rw [optValue_eq_of_isOptimalFile hB hOpt', netValue_def, grossValue_def]
    have hGross : ∑ i ∈ SStar, M.toAssortmentModel.itemValue i *
        M.toAssortmentModel.compliance SStar i ≤ (SStar.card : ℝ) := by
      calc
        ∑ i ∈ SStar, M.toAssortmentModel.itemValue i *
            M.toAssortmentModel.compliance SStar i
            ≤ ∑ _i ∈ SStar, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hwi := (abs_le.mp (hw i)).2
              have hq0 := M.toAssortmentModel.compliance_nonneg SStar i
              have hq1 := M.toAssortmentModel.compliance_le_one SStar i
              nlinarith
        _ = (SStar.card : ℝ) := by simp
    have hCost0 : 0 ≤ M.tokenPrice * fileCost M.tokenCost SStar :=
      mul_nonneg M.tokenPrice_pos.le (fileCost_nonneg M.toAssortmentModel.tokenCost_nonneg SStar)
    have hCardLe : (SStar.card : ℝ) ≤ (nB : ℝ) :=
      Nat.cast_le.mpr (card_le_maxFeasibleCard hMem)
    linarith
  refine maxSessionLoss_le_of_forall hB fun S hFeas ↦ ?_
  rw [netValue_def, grossValue_def]
  have hGrossGe : -(N : ℝ) ≤ ∑ i ∈ S, M.toAssortmentModel.itemValue i *
      M.toAssortmentModel.compliance S i := by
    have hSum : -(S.card : ℝ) ≤ ∑ i ∈ S, M.toAssortmentModel.itemValue i *
        M.toAssortmentModel.compliance S i := by
      calc
        -(S.card : ℝ) = ∑ _i ∈ S, (-1 : ℝ) := by simp
        _ ≤ ∑ i ∈ S, M.toAssortmentModel.itemValue i *
              M.toAssortmentModel.compliance S i := Finset.sum_le_sum fun i _ ↦ by
            have hwi := (abs_le.mp (hw i)).1
            have hq0 := M.toAssortmentModel.compliance_nonneg S i
            have hq1 := M.toAssortmentModel.compliance_le_one S i
            nlinarith
    have hCardN : (S.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hFeas.1).trans_eq (card_pool N)
    linarith
  have hCostLe : M.tokenPrice * fileCost M.tokenCost S ≤ M.tokenPrice * B :=
    mul_le_mul_of_nonneg_left hFeas.2 M.tokenPrice_pos.le
  linarith

/-- Sharp upper bound $\Delta_{\max} \le n_B + \kappa B$ under nonnegative item values
$w_i \ge 0$ (`|w_i| \le 1`) and tied loads. -/
theorem maxSessionLoss_le_card_add_cost {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, |M.toAssortmentModel.itemValue i| ≤ 1)
    {N : ℕ} (hwNonneg : ∀ i ∈ pool N, 0 ≤ M.toAssortmentModel.itemValue i) :
    let B' := effectiveBudget M hT.lambda B
    let nB := maxFeasibleCard M.tokenCost B' N
    maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N ≤ (nB : ℝ) + M.tokenPrice * B := by
  intro B' nB
  obtain ⟨SStar, hOpt, hMem⟩ :=
    exists_isOptimalFile_mem_effectiveFeasibleFinset M hB hT.lambda_pos hT.tied_eq hw N
  have hOptLe : optValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice B N ≤ (nB : ℝ) := by
    have hOpt' : IsOptimalFile M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice B N SStar := hOpt
    rw [optValue_eq_of_isOptimalFile hB hOpt', netValue_def, grossValue_def]
    have hGross : ∑ i ∈ SStar, M.toAssortmentModel.itemValue i *
        M.toAssortmentModel.compliance SStar i ≤ (SStar.card : ℝ) := by
      calc
        ∑ i ∈ SStar, M.toAssortmentModel.itemValue i *
            M.toAssortmentModel.compliance SStar i
            ≤ ∑ _i ∈ SStar, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hwi := (abs_le.mp (hw i)).2
              have hq0 := M.toAssortmentModel.compliance_nonneg SStar i
              have hq1 := M.toAssortmentModel.compliance_le_one SStar i
              nlinarith
        _ = (SStar.card : ℝ) := by simp
    have hCost0 : 0 ≤ M.tokenPrice * fileCost M.tokenCost SStar :=
      mul_nonneg M.tokenPrice_pos.le (fileCost_nonneg M.toAssortmentModel.tokenCost_nonneg SStar)
    have hCardLe : (SStar.card : ℝ) ≤ (nB : ℝ) :=
      Nat.cast_le.mpr (card_le_maxFeasibleCard hMem)
    linarith
  refine maxSessionLoss_le_of_forall hB fun S hFeas ↦ ?_
  rw [netValue_def, grossValue_def]
  have hGross0 : 0 ≤ ∑ i ∈ S, M.toAssortmentModel.itemValue i *
      M.toAssortmentModel.compliance S i :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hwNonneg i (hFeas.1 hi)) (M.toAssortmentModel.compliance_nonneg S i)
  have hCostLe : M.tokenPrice * fileCost M.tokenCost S ≤ M.tokenPrice * B :=
    mul_le_mul_of_nonneg_left hFeas.2 M.tokenPrice_pos.le
  linarith

/-! ### Errata Counterexamples and Non-Vacuity Benchmark Witness -/

private noncomputable def invLinearModel (k p κ θ a : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hκ : 0 < κ) (hθ : 0 < θ) (ha : 0 < a) (hk : 0 ≤ k)
    (hSing : θ * (1 / (1 + k * a)) < 1) (helpful : ℕ → Bool) : SharedDilutionModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ p
  conditionalGain := fun i ↦ if helpful i then 1 else -1
  tokenPrice := κ
  intrinsicCompliance := fun _ ↦ θ
  attentionLoad := fun _ ↦ a
  dilutionCurve := fun x ↦ 1 / (1 + k * x)
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ hp0
  relevanceProb_le_one := fun _ ↦ hp1
  tokenPrice_pos := hκ
  bddAbove_itemValue := ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp; split_ifs <;> linarith⟩
  intrinsicCompliance_pos := fun _ ↦ hθ
  attentionLoad_pos := fun _ ↦ ha
  dilutionCurve_pos := fun x hx ↦ by positivity
  dilutionCurve_le_one := fun x hx ↦ div_le_one_of_le₀ (by nlinarith) (by positivity)
  dilutionCurve_antitone := fun x hx y hy hxy ↦
    one_div_le_one_div_of_le (by linarith [mul_nonneg hk hx]) (by nlinarith)
  dilutionCurve_zero := by simp
  singleton_compliance_lt_one := fun _ ↦ hSing

private noncomputable def invLinearChannel (M : SharedDilutionModel) (helpful : ℕ → Bool)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1) : FeedbackChannel :=
  FeedbackChannel.ofSharedDilutionModel M (fun i ↦ if helpful i then 0 else 1)
    (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i ↦ by split_ifs <;> norm_num) (fun i ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    eta heta0 heta1 (fun _ ↦ eta) (fun _ ↦ heta0) (fun _ ↦ heta1)

private noncomputable def invLinearTied (k p κ θ a : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hκ : 0 < κ) (hθ : 0 < θ) (ha : 0 < a) (hk : 0 < k)
    (hSing : θ * (1 / (1 + k * a)) < 1) (helpful : ℕ → Bool) (s : ℕ) :
    TiedLoadsCondition (invLinearModel k p κ θ a hp0 hp1 hκ hθ ha hk.le hSing helpful) s where
  lambda := θ / a
  aMax := a
  gDeriv := fun x ↦ -k / (1 + k * x) ^ 2
  lambda_pos := div_pos hθ ha
  tied_eq := fun _ ↦ by simp [invLinearModel, div_mul_cancel₀ _ ha.ne']
  attentionLoad_le_aMax := fun _ ↦ le_rfl
  hasDerivWithinAt_g := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx
    have hDenNe : 1 + k * x ≠ 0 := by positivity
    have hLin : HasDerivWithinAt (fun y : ℝ ↦ 1 + k * y) (0 + k * 1) (Set.Ici 0) x :=
      (hasDerivWithinAt_const x (Set.Ici (0 : ℝ)) (1 : ℝ)).fun_add
        ((hasDerivWithinAt_id x (Set.Ici (0 : ℝ))).const_mul k)
    change HasDerivWithinAt (fun y : ℝ ↦ 1 / (1 + k * y)) (-k / (1 + k * x) ^ 2) (Set.Ici 0) x
    rw [show (fun y : ℝ ↦ 1 / (1 + k * y)) = (fun y : ℝ ↦ (1 + k * y)⁻¹) from
      funext fun _ ↦ one_div _]
    exact (hLin.fun_inv hDenNe).congr_deriv (by ring)
  continuousOn_gDeriv := by
    refine continuousOn_const.div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx
    positivity
  GDeriv_pos := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx.1
    have hDen : 0 < 1 + k * x := by positivity
    dsimp [invLinearModel]
    rw [show 1 / (1 + k * x) + x * (-k / (1 + k * x) ^ 2) = 1 / (1 + k * x) ^ 2 by
      field_simp; ring]
    positivity

private lemma invLinear_bddAbove {k : ℝ} (hk : 0 < k) :
    BddAbove ((fun x : ℝ ↦ x * (1 / (1 + k * x))) '' Set.Ici 0) := by
  refine ⟨1 / k, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := hx
  have hDen : 0 < 1 + k * x := by positivity
  dsimp only
  rw [mul_one_div, div_le_div_iff₀ hDen hk]
  nlinarith

private lemma invLinear_GBar_ge {k : ℝ} (hk : 0 < k) :
    1 / (2 * k) ≤ sSup ((fun x : ℝ ↦ x * (1 / (1 + k * x))) '' Set.Ici 0) := by
  refine le_csSup (invLinear_bddAbove hk) ⟨1 / k, (div_pos one_pos hk).le, ?_⟩
  field_simp
  ring

private lemma invLinear_itemValue_eq (M : SharedDilutionModel) (helpful : ℕ → Bool) (eta : ℝ)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hCG : ∀ i, M.conditionalGain i = if helpful i then 1 else -1) (i : ℕ) :
    (invLinearChannel M helpful eta heta0 heta1).itemValue i =
      M.toAssortmentModel.itemValue i := by
  apply FeedbackChannel.itemValue_ofSharedDilutionModel
  intro j
  rw [hCG j]
  cases helpful j <;> norm_num

private noncomputable def invLinearMagnitude (M : SharedDilutionModel) (helpful : ℕ → Bool)
    (eta pMin : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hpPos : 0 < pMin) (hpLe : ∀ i, pMin ≤ M.relevanceProb i) :
    MagnitudeCondition (invLinearChannel M helpful eta heta0 heta1)
      (diracGainLaws (invLinearChannel M helpful eta heta0 heta1)) where
  pMin := pMin
  pMin_pos := hpPos
  pMin_le := fun i ↦ hpLe i
  posLaw_mem_Icc := fun i ↦ by simp [invLinearChannel]
  negLaw_mem_Icc := fun i ↦ by simp [invLinearChannel]

private lemma maxPoolCost_const_one {N : ℕ} (hN : 1 ≤ N) :
    maxPoolCost (fun _ : ℕ ↦ (1 : ℝ)) N = 1 := by
  have hNe : (pool N).Nonempty := ⟨1, mem_pool_iff.mpr ⟨le_rfl, hN⟩⟩
  simp only [maxPoolCost_def, hNe, ↓reduceDIte]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : ℕ ↦ (1 : ℝ)) (mem_pool_iff.mpr ⟨le_rfl, hN⟩))

/-- Erratum counterexample for Corollary C.12 (`cor:tuned`, `main.tex` lines 1784--1814):
when $\Delta_{\max} = 0$, the literal displayed right-hand side of `cor:tuned` equals $0$ whereas
$\Lambda_T(n_0) > 0$. -/
theorem cor_tuned_deltaMax_zero_counterexample :
    ∃ (M : SharedDilutionModel) (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
      (hMag : MagnitudeCondition ϖ laws)
      (N m L T : ℕ) (B : ℝ)
      (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N))),
      (∀ S i, ϖ.compliance S i = M.compliance S i) ∧
      (∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i) ∧
      2 ≤ m ∧ 1 ≤ N ∧ 1 ≤ L ∧ 1 ≤ T ∧ (∀ i, 0 < M.tokenCost i) ∧
        maxPoolCost M.tokenCost N ≤ B ∧
        let s := etcBatchSize m B (maxPoolCost M.tokenCost N)
        let B' := effectiveBudget M hTied.lambda B
        let nB := maxFeasibleCard M.tokenCost B' N
        let n0 := tunedExploreN0 hTied N T nB hMag.pMin
          (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
            M.toAssortmentModel.compliance M.tokenPrice B N)
        let ΔMax := maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
          M.toAssortmentModel.compliance M.tokenPrice B N
        let C1 := tunedC1 hTied N T nB hMag.pMin
        ΔMax = 0 ∧
        (19 / 10 : ℝ) * ((etcBatchCount N s : ℝ) * ΔMax) ^ (1 / 3 : ℝ) *
            (C1 * (T : ℝ)) ^ (2 / 3 : ℝ) +
          (etcBatchCount N s : ℝ) * ΔMax * ((minExploreN0 N T hMag.pMin : ℝ) + 1) + ΔMax <
          etcLambdaTerm hTied N T n0 nB hMag.pMin ΔMax := by
  let M := invLinearModel 1 1 (1 / 4) (1 / 2) 1 zero_le_one le_rfl (by norm_num)
    (by norm_num) one_pos zero_le_one (by norm_num) (fun _ ↦ true)
  let ϖ := invLinearChannel M (fun _ ↦ true) 1 one_pos le_rfl
  let laws := diracGainLaws ϖ
  let hMag := invLinearMagnitude M (fun _ ↦ true) 1 1 one_pos le_rfl one_pos (fun _ ↦ le_rfl)
  have hComp : ∀ S i, ϖ.compliance S i = M.compliance S i := fun _ _ ↦ rfl
  have hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i :=
    invLinear_itemValue_eq M (fun _ ↦ true) 1 one_pos le_rfl (fun _ ↦ rfl)
  let hTied := invLinearTied 1 1 (1 / 4) (1 / 2) 1 zero_le_one le_rfl (by norm_num)
    (by norm_num) one_pos one_pos (by norm_num) (fun _ ↦ true)
    (etcBatchSize 2 (1 : ℝ) (maxPoolCost M.tokenCost 1))
  have hcMax : maxPoolCost M.tokenCost 1 = 1 := maxPoolCost_const_one le_rfl
  refine ⟨M, ϖ, laws, hMag, 1, 2, 1, 1, 1, hTied,
    hComp, hVal, le_rfl, le_rfl, le_rfl, le_rfl, fun _ ↦ by norm_num [M, invLinearModel],
    by linarith, ?_⟩
  dsimp only
  have hNetAll : ∀ S, IsFeasibleFile M.tokenCost 1 1 S →
      netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
        M.tokenPrice S = 0 := by
    intro S hFeas
    have hPool1 : pool 1 = ({1} : Finset ℕ) := by
      ext i; simp only [mem_pool_iff, Finset.mem_singleton]; omega
    have hSub : S = ∅ ∨ S = {1} := Finset.subset_singleton_iff.mp (hPool1 ▸ hFeas.1)
    rcases hSub with rfl | rfl
    · simp
    · rw [netValue_singleton, soloValue_def, SharedDilutionModel.toAssortmentModel_compliance,
        M.singleton_compliance_eq, AssortmentModel.itemValue_def]
      simp only [SharedDilutionModel.toAssortmentModel_relevanceProb,
        SharedDilutionModel.toAssortmentModel_conditionalGain, M, invLinearModel]
      norm_num
  have hOptZero : optValue M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice 1 1 = 0 := by
    have hOptEmpty : IsOptimalFile M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice 1 1 ∅ :=
      ⟨isFeasibleFile_empty _ zero_le_one 1, fun S hS ↦ by rw [hNetAll S hS, netValue_empty]⟩
    simpa using optValue_eq_of_isOptimalFile zero_le_one hOptEmpty
  have hDeltaZero : maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice 1 1 = 0 := by
    refine le_antisymm (maxSessionLoss_le_of_forall zero_le_one fun S hS ↦ ?_)
      (nonneg_maxSessionLoss _ _ _ _ zero_le_one 1)
    rw [hOptZero, hNetAll S hS, sub_zero]
  have hBdd : BddAbove ((fun x ↦ x * M.dilutionCurve x) '' Set.Ici 0) := by
    simpa [M, invLinearModel] using invLinear_bddAbove (k := 1) one_pos
  have hGBarGe : 1 / 2 ≤ M.GBar := by
    rw [SharedDilutionModel.GBar_def]
    simpa [M, invLinearModel] using invLinear_GBar_ge (k := 1) one_pos
  have hB'Eq : effectiveBudget M hTied.lambda 1 = 1 := by
    rw [effectiveBudget_of_bddAbove hTied.lambda 1 hBdd]
    have hLamEq : hTied.lambda = 1 / 2 := by norm_num [hTied, invLinearTied]
    have hKappa : M.tokenPrice = 1 / 4 := rfl
    exact min_eq_left (by rw [hLamEq, hKappa]; linarith)
  have hnBGe1 : 1 ≤ maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1 := by
    have hMem1 : ({1} : Finset ℕ) ∈
        feasibleFinset M.tokenCost (effectiveBudget M hTied.lambda 1) 1 := by
      rw [mem_feasibleFinset_iff, hB'Eq]
      refine ⟨Finset.singleton_subset_iff.mpr (mem_pool_iff.mpr ⟨le_rfl, le_rfl⟩), ?_⟩
      simp [M, invLinearModel, fileCost_singleton]
    simpa using card_le_maxFeasibleCard hMem1
  have hnMinGe1 : 1 ≤ minExploreN0 1 1 hMag.pMin :=
    one_le_minExploreN0 le_rfl le_rfl hMag.pMin_pos (by simp [hMag, invLinearMagnitude])
  have hn0Ge1 : 1 ≤ tunedExploreN0 hTied 1 1
      (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1) hMag.pMin
      (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice 1 1) :=
    hnMinGe1.trans (minExploreN0_le_tunedExploreN0 _ _ _ _ _ _)
  have hC1Pos : 0 < tunedC1 hTied 1 1
      (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1) hMag.pMin :=
    tunedC1_pos hTied le_rfl le_rfl hnBGe1 hMag.pMin_pos
  have hn0Pos : (0 : ℝ) < (tunedExploreN0 hTied 1 1
      (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1) hMag.pMin
      (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice 1 1) : ℝ) := by
    exact_mod_cast hn0Ge1
  have hEpsTermPos : 0 < 2 *
      (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1 : ℝ) *
      (1 : ℕ) * epsSD hTied 1 1
        (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1) hMag.pMin
        (tunedExploreN0 hTied 1 1
          (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1) hMag.pMin
          (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
            M.toAssortmentModel.compliance M.tokenPrice 1 1)) := by
    have hEq := two_mul_card_mul_epsSD_eq_tunedC1_rpow hTied le_rfl le_rfl hMag.pMin_pos
      (nB := maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1)
      (n0 := tunedExploreN0 hTied 1 1
        (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 1) 1) hMag.pMin
        (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
          M.toAssortmentModel.compliance M.tokenPrice 1 1))
    rw [Nat.cast_one, mul_one, hEq]
    exact mul_pos hC1Pos (Real.rpow_pos_of_pos hn0Pos _)
  refine ⟨hDeltaZero, ?_⟩
  rw [hDeltaZero] at hEpsTermPos
  rw [hDeltaZero, mul_zero, zero_mul, Real.zero_rpow (by norm_num), mul_zero, zero_mul,
    add_zero, zero_add, etcLambdaTerm_def]
  simp only [zero_mul, zero_add, add_zero]
  exact hEpsTermPos

/-- Erratum counterexample for the tuning remark after Corollary C.12 (`main.tex` lines
1816--1820): when item values $w_i$ may be negative under `MagnitudeCondition`, the claimed bound
$\bar\Delta = n_B + \kappa B$ can fail strictly below $\Delta_{\max}$. -/
theorem signedRemark_deltaMax_counterexample :
    ∃ (M : SharedDilutionModel) (ϖ : FeedbackChannel) (laws : GainLaws ϖ),
      Nonempty (MagnitudeCondition ϖ laws) ∧
      (∀ S i, ϖ.compliance S i = M.compliance S i) ∧
      (∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i) ∧
      ∃ (N m : ℕ) (B : ℝ)
        (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N))),
        2 ≤ m ∧ 1 ≤ N ∧ (∀ i, 0 < M.tokenCost i) ∧ maxPoolCost M.tokenCost N ≤ B ∧
          let B' := effectiveBudget M hTied.lambda B
          let nB := maxFeasibleCard M.tokenCost B' N
          (nB : ℝ) + M.tokenPrice * B <
            maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
              M.toAssortmentModel.compliance M.tokenPrice B N := by
  let helpful : ℕ → Bool := fun i ↦ decide (i ≤ 2)
  have hkPos : (0 : ℝ) < 1 / 10 := by norm_num
  let M := invLinearModel (1 / 10) 1 (1 / 100) 1 1 zero_le_one le_rfl (by norm_num)
    one_pos one_pos hkPos.le (by norm_num) helpful
  let ϖ := invLinearChannel M helpful 1 one_pos le_rfl
  let laws := diracGainLaws ϖ
  let hMag := invLinearMagnitude M helpful 1 1 one_pos le_rfl one_pos (fun _ ↦ le_rfl)
  have hComp : ∀ S i, ϖ.compliance S i = M.compliance S i := fun _ _ ↦ rfl
  have hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i :=
    invLinear_itemValue_eq M helpful 1 one_pos le_rfl (fun _ ↦ rfl)
  let hTied := invLinearTied (1 / 10) 1 (1 / 100) 1 1 zero_le_one le_rfl (by norm_num)
    one_pos one_pos hkPos (by norm_num) helpful
    (etcBatchSize 2 (2 : ℝ) (maxPoolCost M.tokenCost 4))
  have hcMax : maxPoolCost M.tokenCost 4 = 1 := maxPoolCost_const_one (by omega)
  refine ⟨M, ϖ, laws, ⟨hMag⟩, hComp, hVal, 4, 2, 2, hTied,
    le_rfl, by omega, fun _ ↦ by norm_num [M, invLinearModel], by linarith, ?_⟩
  dsimp only
  have hnBLe2 : maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 2) 4 ≤ 2 := by
    rw [maxFeasibleCard_def]
    refine Finset.sup_le fun S hS ↦ ?_
    have hCostLe : fileCost M.tokenCost S ≤ 2 :=
      ((mem_feasibleFinset_iff.mp hS).2).trans (effectiveBudget_le M hTied.lambda 2)
    have hCostEq : fileCost M.tokenCost S = (S.card : ℝ) := by
      simp [fileCost_def, M, invLinearModel]
    rw [hCostEq] at hCostLe
    exact_mod_cast hCostLe
  let SPos : Finset ℕ := {1, 2}
  let SNeg : Finset ℕ := {3, 4}
  have hSPosFeas : IsFeasibleFile M.tokenCost 2 4 SPos := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [SPos, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_pool_iff]; omega
    · simp [SPos, fileCost_def, M, invLinearModel]
  have hSNegFeas : IsFeasibleFile M.tokenCost 2 4 SNeg := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [SNeg, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_pool_iff]; omega
    · simp [SNeg, fileCost_def, M, invLinearModel]
  have hValPos : netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice SPos = 5 / 3 - 1 / 50 := by
    rw [netValue_def, grossValue_def, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2),
      SharedDilutionModel.toAssortmentModel_compliance,
      M.compliance_of_mem (by simp [SPos]), M.compliance_of_mem (by simp [SPos])]
    simp only [SPos, fileCost_def, SharedDilutionModel.fileLoad_def,
      Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), AssortmentModel.itemValue_def,
      SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain, M, invLinearModel, helpful]
    norm_num
  have hValNeg : netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice SNeg = -5 / 3 - 1 / 50 := by
    rw [netValue_def, grossValue_def, Finset.sum_pair (by omega : (3 : ℕ) ≠ 4),
      SharedDilutionModel.toAssortmentModel_compliance,
      M.compliance_of_mem (by simp [SNeg]), M.compliance_of_mem (by simp [SNeg])]
    simp only [SNeg, fileCost_def, SharedDilutionModel.fileLoad_def,
      Finset.sum_pair (by omega : (3 : ℕ) ≠ 4), AssortmentModel.itemValue_def,
      SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain, M, invLinearModel, helpful]
    norm_num
  have hOptGe : 5 / 3 - 1 / 50 ≤ optValue M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice 2 4 :=
    hValPos ▸ netValue_le_optValue (by norm_num) hSPosFeas
  have hLossGe : 10 / 3 ≤ maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice 2 4 := by
    have hDiff := optValue_sub_netValue_le_maxSessionLoss (by norm_num) hSNegFeas
      (w := M.toAssortmentModel.itemValue) (q := M.toAssortmentModel.compliance)
      (κ := M.tokenPrice)
    linarith
  have hnBR : (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 2) 4 : ℝ) ≤ 2 := by
    exact_mod_cast hnBLe2
  have hPrice : M.tokenPrice * 2 = 1 / 50 := by norm_num [M, invLinearModel]
  calc
    (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda 2) 4 : ℝ) + M.tokenPrice * 2
        ≤ 2 + 1 / 50 := by rw [hPrice]; linarith
    _ < 10 / 3 := by norm_num
    _ ≤ maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
          M.toAssortmentModel.compliance M.tokenPrice 2 4 := hLossGe

/-- Concrete non-vacuity witness satisfying every hypothesis of `etc_regret_full`,
`etc_regret_tuned`, and `etc_regret_thm` jointly, with $0 < \Delta_{\max}$ and
$m \le 2 B / c_{\max}$. -/
theorem etc_benchmark_witness :
    ∃ (M : SharedDilutionModel) (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
      (hMag : MagnitudeCondition ϖ laws)
      (N m n0 L T : ℕ) (B : ℝ)
      (hTied : TiedLoadsCondition M (etcBatchSize m B (maxPoolCost M.tokenCost N))),
      (∀ S i, ϖ.compliance S i = M.compliance S i) ∧
      (∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i) ∧
      2 ≤ m ∧ 1 ≤ N ∧ 1 ≤ L ∧ 1 ≤ T ∧ (∀ i, 0 < M.tokenCost i) ∧
        maxPoolCost M.tokenCost N ≤ B ∧
        (m : ℝ) ≤ 2 * B / maxPoolCost M.tokenCost N ∧
        8 * Real.log (6 * (N : ℝ) * (T : ℝ)) / hMag.pMin ≤ (n0 : ℝ) ∧
        0 < maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
          M.toAssortmentModel.compliance M.tokenPrice B N ∧
        policyRegret M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
          M.tokenPrice B N T
          (etcPolicy hTied (effectiveBudget M hTied.lambda B) N m n0 L)
          (magSessionKernel ϖ laws) ≤
          maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
            M.toAssortmentModel.compliance M.tokenPrice B N * (L : ℝ) *
              (4 * (N : ℝ) / (m : ℝ) + 3) +
            etcLambdaTerm hTied N T n0
              (maxFeasibleCard M.tokenCost (effectiveBudget M hTied.lambda B) N)
              hMag.pMin
              (maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
                M.toAssortmentModel.compliance M.tokenPrice B N) := by
  let helpful : ℕ → Bool := fun i ↦ decide (i = 1)
  let M := invLinearModel 1 (1 / 2) (1 / 16) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos zero_le_one (by norm_num) helpful
  let ϖ := invLinearChannel M helpful (1 / 2) (by norm_num) (by norm_num)
  let laws := diracGainLaws ϖ
  let hMag := invLinearMagnitude M helpful (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ le_rfl)
  have hComp : ∀ S i, ϖ.compliance S i = M.compliance S i := fun _ _ ↦ rfl
  have hVal : ∀ i, ϖ.itemValue i = M.toAssortmentModel.itemValue i :=
    invLinear_itemValue_eq M helpful (1 / 2) (by norm_num) (by norm_num) (fun _ ↦ rfl)
  let hTied := invLinearTied 1 (1 / 2) (1 / 16) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos one_pos (by norm_num) helpful
    (etcBatchSize 2 (1 : ℝ) (maxPoolCost M.tokenCost 2))
  have hcMax : maxPoolCost M.tokenCost 2 = 1 := maxPoolCost_const_one (by omega)
  have hB : maxPoolCost M.tokenCost 2 ≤ (1 : ℝ) := by linarith
  have hmLe : (2 : ℝ) ≤ 2 * (1 : ℝ) / maxPoolCost M.tokenCost 2 := by
    rw [hcMax]; norm_num
  have hn0 : 8 * Real.log (6 * (2 : ℝ) * (500 : ℝ)) / hMag.pMin ≤ (210 : ℝ) := by
    have hExp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hPow : (6000 : ℝ) < Real.exp 13 := by
      have hPow13 : (6000 : ℝ) < (2 : ℝ) ^ (13 : ℕ) := by norm_num
      have hExpPow : (2 : ℝ) ^ (13 : ℕ) < (Real.exp 1) ^ (13 : ℕ) :=
        pow_lt_pow_left₀ hExp1 (by norm_num) (by norm_num)
      have hExpEq : (Real.exp 1) ^ (13 : ℕ) = Real.exp 13 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hLogLt : Real.log (6 * (2 : ℝ) * (500 : ℝ)) < 13 := by
      have hMul : 6 * (2 : ℝ) * (500 : ℝ) = 6000 := by norm_num
      rw [hMul, ← Real.log_exp 13]
      exact Real.log_lt_log (by norm_num) hPow
    have hpEq : hMag.pMin = 1 / 2 := rfl
    rw [hpEq, show 8 * Real.log (6 * (2 : ℝ) * (500 : ℝ)) / (1 / 2) =
      16 * Real.log (6 * (2 : ℝ) * (500 : ℝ)) by ring]
    linarith
  have hFeas1 : IsFeasibleFile M.tokenCost 1 2 ({1} : Finset ℕ) := by
    refine ⟨Finset.singleton_subset_iff.mpr (mem_pool_iff.mpr ⟨by omega, by omega⟩), ?_⟩
    simp [fileCost_singleton, M, invLinearModel]
  have hVal1 : netValue M.tokenCost M.toAssortmentModel.itemValue M.toAssortmentModel.compliance
      M.tokenPrice ({1} : Finset ℕ) = 1 / 16 := by
    rw [netValue_singleton, soloValue_def, SharedDilutionModel.toAssortmentModel_compliance,
      M.singleton_compliance_eq, AssortmentModel.itemValue_def]
    simp only [SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain, M, invLinearModel, helpful]
    norm_num
  have hDeltaPos : 0 < maxSessionLoss M.tokenCost M.toAssortmentModel.itemValue
      M.toAssortmentModel.compliance M.tokenPrice 1 2 := by
    have hOptGe : 1 / 16 ≤ optValue M.tokenCost M.toAssortmentModel.itemValue
        M.toAssortmentModel.compliance M.tokenPrice 1 2 :=
      hVal1 ▸ netValue_le_optValue zero_le_one hFeas1
    have hDiff := optValue_sub_netValue_le_maxSessionLoss zero_le_one
      (isFeasibleFile_empty M.tokenCost zero_le_one 2)
      (w := M.toAssortmentModel.itemValue) (q := M.toAssortmentModel.compliance)
      (κ := M.tokenPrice)
    simp only [netValue_empty, sub_zero] at hDiff
    linarith
  have hThm := etc_regret_thm M ϖ laws hMag hComp hVal (m := 2) (N := 2) (L := 1) (T := 500)
    (n0 := 210) (B := 1) le_rfl (by omega) le_rfl (by omega)
    (fun _ ↦ by norm_num [M, invLinearModel]) hB hTied hn0
  refine ⟨M, ϖ, laws, hMag, 2, 2, 210, 1, 500, 1, hTied,
    hComp, hVal, le_rfl, by omega, le_rfl, by omega, fun _ ↦ by norm_num [M, invLinearModel],
    hB, hmLe, hn0, hDeltaPos, ?_⟩
  exact hThm.1.trans (add_le_add (hThm.2 hmLe) le_rfl)

end Papers.arxiv_2610_11007
