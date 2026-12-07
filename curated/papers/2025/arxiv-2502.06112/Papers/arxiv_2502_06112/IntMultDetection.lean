module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Loncaric, Niels Jeppesen, Ben
   Zinberg, "Pcodec: Better Compression for Numerical Sequences", arXiv:2502.06112 (v1),
   https://arxiv.org/abs/2502.06112v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Int.ModEq

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pcodec `IntMult` Mode Detection and Residual Collision Entropy

Formalization of Pcodec's automatic `IntMult` parameter detection and worst-case residual
entropy estimation (Section 2.1.1 and Appendix B of `arXiv:2502.06112v1`):

1. **Triple GCD Congruence Property**: For any integer triple `(x₁, x₂, x₃)`, letting
   `m = gcd(x₂ - x₁, x₃ - x₁)`, all three values are congruent modulo `m`:
   `x₁ ≡ x₂ ≡ x₃ (mod m)` (`triple_gcd_modEq`).
2. **Quotient Relative Bit Cost Estimate**: The estimated quotient bit-cost difference
   `intMultQuotBitCostDiff nInfreq m = -nInfreq * log₂(m)`, nonpositivity for `1 ≤ m`
   (`intMultQuotBitCostDiff_nonpos`), and representation as a sample sum
   (`intMultQuotBitCostDiff_eq_sum`).
3. **Appendix B Residual Collision Entropy Erratum**: Formal counterexamples showing that
   assigning unnormalized weights `(p, 1 - p, ..., 1 - p)` (`paperResidualWeights`) yields
   total mass `1 + (m - 2) * (1 - p) > 1` for `3 ≤ m` and `p < 1`
   (`appendixB_residual_weights_sum_eq`, `appendixB_residual_weights_sum_gt_one`), and that for
   `m = 10` the unnormalized cubic `p ^ 3 + (m - 1) * (1 - p) ^ 3` is bounded below by `9 / 16`
   on `p ≤ 1` (`appendixB_cubic_ge_nine_sixteenths`), so the target `α = 1 / 2` has no root in
   `[0, 1]` (`appendixB_cubic_no_root`).
4. **Repaired Residual Distribution & Global Maximum-Entropy Optimality**: Construction of the
   normalized residual `PMF (Fin m)` (`repairedResidualPMF`) assigning `p` to residue `0` and
   `(1 - p) / (m - 1)` to each nonzero residue, exact cubic collision-probability identity
   `p ^ 3 + (1 - p) ^ 3 / (m - 1) ^ 2` (`sum_cube_repairedResidualPMF`), base-2 Shannon entropy
   formulas (`pmfEntropyBase_repairedResidualPMF`, `pmfEntropyBase_repairedResidualPMF_eq_logb`),
   existence and uniqueness of the root `p ∈ [1 / m, 1]` for `α ∈ [1 / m ^ 2, 1]`
   (`existsUnique_repairedResidual_root`), and global maximum-entropy optimality over all
   `q : PMF (Fin m)` sharing the same cubic collision probability
   (`pmfEntropyBase_le_repairedResidualPMF`).

## Main declarations

- `Papers.arxiv_2502_06112.triple_gcd_modEq`
- `Papers.arxiv_2502_06112.intMultQuotBitCostDiff`
- `Papers.arxiv_2502_06112.intMultQuotBitCostDiff_nonpos`
- `Papers.arxiv_2502_06112.intMultQuotBitCostDiff_eq_sum`
- `Papers.arxiv_2502_06112.paperResidualWeights`
- `Papers.arxiv_2502_06112.appendixB_residual_weights_sum_eq`
- `Papers.arxiv_2502_06112.appendixB_residual_weights_sum_gt_one`
- `Papers.arxiv_2502_06112.appendixB_cubic_ge_nine_sixteenths`
- `Papers.arxiv_2502_06112.appendixB_cubic_no_root`
- `Papers.arxiv_2502_06112.repairedResidualPMF`
- `Papers.arxiv_2502_06112.repairedResidualPMF_apply_zero`
- `Papers.arxiv_2502_06112.repairedResidualPMF_apply_ne_zero`
- `Papers.arxiv_2502_06112.sum_cube_repairedResidualPMF`
- `Papers.arxiv_2502_06112.pmfEntropyBase_repairedResidualPMF`
- `Papers.arxiv_2502_06112.pmfEntropyBase_repairedResidualPMF_eq_logb`
- `Papers.arxiv_2502_06112.existsUnique_repairedResidual_root`
- `Papers.arxiv_2502_06112.pmfEntropyBase_le_repairedResidualPMF`

## Source correspondence

Formalizes Section 2.1.1 (`\subsubsection{Automatic Detection}`) and Appendix B
(`\section{Derivation of \texttt{IntMult} Bit Cost Approximation}`) of Martin Loncaric, Niels
Jeppesen, and Ben Zinberg,
*Pcodec: Better Compression for Numerical Sequences* (`arXiv:2502.06112v1`), under standard
Lean axioms.

## Formalization Notes

In Appendix B of `arXiv:2502.06112v1`, when maximizing
the residual Shannon entropy subject to the collision-probability constraint
$\sum_{r=0}^{m-1} P(R_m' = r)^3 = \alpha$, the secondary residues $r \neq 0$ should each receive
normalized probability $(1 - p) / (m - 1)$ rather than $1 - p$. Using unnormalized weights
$(p, 1 - p, \ldots, 1 - p)$ causes total probability mass $1 + (m - 2)(1 - p) > 1$ whenever
$m \ge 3$ and $p < 1$ (`appendixB_residual_weights_sum_gt_one`), omits the factor $(m - 1)^{-1}$
inside $\log_2$ in the entropy expression (`pmfEntropyBase_repairedResidualPMF_eq_logb`), and
turns the cubic constraint into $p^3 + (m - 1)(1 - p)^3 = \alpha$, which for $m = 10$ is bounded
below by $9 / 16$ (`appendixB_cubic_ge_nine_sixteenths`) and has no root $p \in [0, 1]$ at
$\alpha = 1 / 2$ (`appendixB_cubic_no_root`). Normalizing the $m - 1$ secondary probabilities to
$(1 - p) / (m - 1)$ yields the true cubic constraint $p^3 + (1 - p)^3 / (m - 1)^2 = \alpha$,
which admits a unique root $p \in [1 / m, 1]$ for all $\alpha \in [1 / m^2, 1]$
(`existsUnique_repairedResidual_root`) and uniquely maximizes base-2 Shannon entropy
(`pmfEntropyBase_le_repairedResidualPMF`).
-/

@[expose] public section

namespace Papers.arxiv_2502_06112

open scoped BigOperators ENNReal
open Set

/-! ### Section 2.1.1 & Appendix B: Triple GCD Congruence -/

/-- For any triple `(x₁, x₂, x₃)` of integers, letting `m = gcd(x₂ - x₁, x₃ - x₁)`, the three
integers are pairwise congruent modulo `m`: `x₁ ≡ x₂ ≡ x₃ (mod m)`. -/
theorem triple_gcd_modEq (x₁ x₂ x₃ : ℤ) :
    let m : ℤ := Int.gcd (x₂ - x₁) (x₃ - x₁)
    x₁ ≡ x₂ [ZMOD m] ∧ x₂ ≡ x₃ [ZMOD m] ∧ x₁ ≡ x₃ [ZMOD m] := by
  intro m
  have h12 : x₁ ≡ x₂ [ZMOD m] :=
    Int.modEq_iff_dvd.mpr (Int.gcd_dvd_left (x₂ - x₁) (x₃ - x₁))
  have h13 : x₁ ≡ x₃ [ZMOD m] :=
    Int.modEq_iff_dvd.mpr (Int.gcd_dvd_right (x₂ - x₁) (x₃ - x₁))
  exact ⟨h12, h12.symm.trans h13, h13⟩

/-! ### Section 2.1.1 & Appendix B: Quotient Relative Bit Cost Estimate -/

/-- Estimated quotient relative bit-cost difference `-nInfreq * log₂(m)` for `nInfreq` infrequent
samples under integer multiplier `m`. -/
noncomputable def intMultQuotBitCostDiff (nInfreq m : ℕ) : ℝ :=
  -(nInfreq : ℝ) * Real.logb 2 m

/-- Definitional unfolding of `intMultQuotBitCostDiff`. -/
theorem intMultQuotBitCostDiff_def (nInfreq m : ℕ) :
    intMultQuotBitCostDiff nInfreq m = -(nInfreq : ℝ) * Real.logb 2 m := rfl

/-- For `1 ≤ m`, the estimated quotient relative bit cost `intMultQuotBitCostDiff nInfreq m` is
nonpositive. -/
theorem intMultQuotBitCostDiff_nonpos (nInfreq : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    intMultQuotBitCostDiff nInfreq m ≤ 0 := by
  rw [intMultQuotBitCostDiff_def]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hlogb : 0 ≤ Real.logb 2 m := div_nonneg hlog hlog2
  nlinarith

/-- The quotient relative bit-cost difference `-nInfreq * log₂(m)` equals the sum of `-log₂(m)`
over `nInfreq` infrequent samples. -/
theorem intMultQuotBitCostDiff_eq_sum (nInfreq m : ℕ) :
    intMultQuotBitCostDiff nInfreq m = ∑ _ : Fin nInfreq, -Real.logb 2 m := by
  rw [intMultQuotBitCostDiff_def]
  simp

/-! ### Summation Helper over `Fin m` -/

private lemma sum_fin_ite_zero {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    (∑ r : Fin m, if r.1 = 0 then a else b) = a + ((m : ℝ) - 1) * b := by
  let r₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
  rw [← Finset.add_sum_erase Finset.univ (fun r : Fin m ↦ if r.1 = 0 then a else b)
    (Finset.mem_univ r₀)]
  have hr₀ : (if r₀.1 = 0 then a else b) = a := by simp [r₀]
  have hrest : ∀ r ∈ Finset.univ.erase r₀, (if r.1 = 0 then a else b) = b := by
    intro r hr
    have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
    have hval : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [hval]
  rw [hr₀, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin, nsmul_eq_mul,
    Nat.cast_sub hm, Nat.cast_one]

/-! ### Appendix B: Residual Collision Entropy Erratum Counterexamples -/

/-- Literal residual weight profile `(p, 1 - p, ..., 1 - p)` written in Appendix B of
`arXiv:2502.06112v1` before dividing the `m - 1` secondary weights by `m - 1`. -/
def paperResidualWeights (m : ℕ) (p : ℝ) : Fin m → ℝ :=
  fun r ↦ if r.1 = 0 then p else 1 - p

@[simp]
theorem paperResidualWeights_apply (m : ℕ) (p : ℝ) (r : Fin m) :
    paperResidualWeights m p r = if r.1 = 0 then p else 1 - p := rfl

/-- For `1 ≤ m`, the literal Appendix B weights `paperResidualWeights m p` sum to
`1 + (m - 2) * (1 - p)`. -/
theorem appendixB_residual_weights_sum_eq {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    ∑ r : Fin m, paperResidualWeights m p r = 1 + ((m : ℝ) - 2) * (1 - p) := by
  simp only [paperResidualWeights]
  rw [sum_fin_ite_zero hm]
  ring

/-- Counterexample showing that for `3 ≤ m` and `p < 1`, the literal Appendix B weights
`paperResidualWeights m p` have total sum strictly greater than `1`. -/
theorem appendixB_residual_weights_sum_gt_one {m : ℕ} (hm : 3 ≤ m) {p : ℝ} (hp : p < 1) :
    1 < ∑ r : Fin m, paperResidualWeights m p r := by
  rw [appendixB_residual_weights_sum_eq (by omega) p]
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hp1 : 0 < 1 - p := sub_pos.mpr hp
  nlinarith

/-- For `m = 10` and `p ≤ 1`, the unnormalized Appendix B cubic `p ^ 3 + (m - 1) * (1 - p) ^ 3`
is bounded below by `9 / 16`. -/
theorem appendixB_cubic_ge_nine_sixteenths {p : ℝ} (hp : p ≤ 1) :
    let m : ℕ := 10
    (9 : ℝ) / 16 ≤ p ^ 3 + ((m : ℝ) - 1) * (1 - p) ^ 3 := by
  intro m
  have hid : 16 * (p ^ 3 + 9 * (1 - p) ^ 3) - 9 = (4 * p - 3) ^ 2 * (15 - 8 * p) := by ring
  have hnonneg : 0 ≤ (4 * p - 3) ^ 2 * (15 - 8 * p) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  change (9 : ℝ) / 16 ≤ p ^ 3 + ((10 : ℝ) - 1) * (1 - p) ^ 3
  linarith

/-- Counterexample showing that for `m = 10` and target `α = 1 / 2`, the unnormalized Appendix B
cubic equation `p ^ 3 + (m - 1) * (1 - p) ^ 3 = α` has no solution `p ∈ [0, 1]`. -/
theorem appendixB_cubic_no_root :
    let m : ℕ := 10
    let α : ℝ := 1 / 2
    ¬ ∃ p ∈ Set.Icc (0 : ℝ) 1, p ^ 3 + ((m : ℝ) - 1) * (1 - p) ^ 3 = α := by
  intro m α ⟨p, hp, heq⟩
  have hge := appendixB_cubic_ge_nine_sixteenths hp.2
  dsimp only [m] at hge
  dsimp only [m, α] at heq
  linarith

/-! ### Repaired Residual Distribution, Cubic Constraint, and Maximum-Entropy Optimality -/

private lemma repairedResidual_nonneg {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin m) : 0 ≤ if r.1 = 0 then p else (1 - p) / ((m : ℝ) - 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  split_ifs
  · exact hp0
  · exact div_nonneg (sub_nonneg.mpr hp1) hm1.le

/-- Repaired worst-case residual `PMF (Fin m)` (`2 ≤ m`) assigning probability `p` to residue `0`
and uniform probability `(1 - p) / (m - 1)` to each of the `m - 1` nonzero residues. -/
noncomputable def repairedResidualPMF (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin m) :=
  PMF.ofFintype
    (fun r : Fin m ↦ ENNReal.ofReal (if r.1 = 0 then p else (1 - p) / ((m : ℝ) - 1)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ repairedResidual_nonneg hm hp0 hp1 r,
        sum_fin_ite_zero (by omega)]
      have hm1 : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [mul_div_cancel₀ _ hm1, add_sub_cancel, ENNReal.ofReal_one])

@[simp]
theorem repairedResidualPMF_apply_zero (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    repairedResidualPMF m hm p hp0 hp1 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ =
      ENNReal.ofReal p := by
  simp [repairedResidualPMF]

@[simp]
theorem repairedResidualPMF_apply_zero_of_neZero (m : ℕ) (hm : 2 ≤ m) [NeZero m] (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    repairedResidualPMF m hm p hp0 hp1 0 = ENNReal.ofReal p := by
  simp [repairedResidualPMF]

@[simp]
theorem repairedResidualPMF_apply_ne_zero (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Fin m) (hr : r.1 ≠ 0) :
    repairedResidualPMF m hm p hp0 hp1 r =
      ENNReal.ofReal ((1 - p) / ((m : ℝ) - 1)) := by
  simp [repairedResidualPMF, hr]

private theorem toReal_repairedResidualPMF (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Fin m) :
    (repairedResidualPMF m hm p hp0 hp1 r).toReal =
      if r.1 = 0 then p else (1 - p) / ((m : ℝ) - 1) := by
  simp only [repairedResidualPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (repairedResidual_nonneg hm hp0 hp1 r)

/-- Exact cubic collision-probability identity for `repairedResidualPMF`:
`∑ r, P(R = r) ^ 3 = p ^ 3 + (1 - p) ^ 3 / (m - 1) ^ 2`. -/
theorem sum_cube_repairedResidualPMF (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ r : Fin m, ((repairedResidualPMF m hm p hp0 hp1 r).toReal) ^ 3 =
      p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2 := by
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hterm : ∀ r : Fin m, ((repairedResidualPMF m hm p hp0 hp1 r).toReal) ^ 3 =
      if r.1 = 0 then p ^ 3 else ((1 - p) / ((m : ℝ) - 1)) ^ 3 := by
    intro r
    rw [toReal_repairedResidualPMF]
    split_ifs <;> rfl
  simp_rw [hterm]
  rw [sum_fin_ite_zero (by omega)]
  field_simp

/-- Base-2 Shannon entropy of `repairedResidualPMF m hm p hp0 hp1` expressed via
`Real.negMulLog`. -/
theorem pmfEntropyBase_repairedResidualPMF (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (repairedResidualPMF m hm p hp0 hp1) =
      (Real.negMulLog p + ((m : ℝ) - 1) * Real.negMulLog ((1 - p) / ((m : ℝ) - 1))) /
        Real.log 2 := by
  rw [InformationTheory.pmfEntropyBase_def]
  have hterm : ∀ r : Fin m,
      Real.negMulLog (repairedResidualPMF m hm p hp0 hp1 r).toReal =
        if r.1 = 0 then Real.negMulLog p else Real.negMulLog ((1 - p) / ((m : ℝ) - 1)) := by
    intro r
    rw [toReal_repairedResidualPMF]
    split_ifs <;> rfl
  simp_rw [hterm]
  rw [sum_fin_ite_zero (by omega)]
  norm_num

/-- Base-2 Shannon entropy of `repairedResidualPMF m hm p hp0 hp1` expressed directly in
base-2 logarithms as `-p * log₂(p) - (1 - p) * log₂((1 - p) / (m - 1))`. -/
theorem pmfEntropyBase_repairedResidualPMF_eq_logb (m : ℕ) (hm : 2 ≤ m) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (repairedResidualPMF m hm p hp0 hp1) =
      -p * Real.logb 2 p - (1 - p) * Real.logb 2 ((1 - p) / ((m : ℝ) - 1)) := by
  rw [pmfEntropyBase_repairedResidualPMF]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Real.negMulLog, Real.logb]
  field_simp
  ring

private lemma repairedCubic_strictMonoOn {m : ℕ} (hm : 2 ≤ m) :
    StrictMonoOn (fun p : ℝ ↦ p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2)
      (Set.Icc (1 / (m : ℝ)) 1) := by
  intro x hx y hy hxy
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  set c : ℝ := 1 / (m : ℝ)
  set d : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  have hc_pos : 0 < c := by positivity
  have hcx : c ≤ x := hx.1
  have hcy : c < y := lt_of_le_of_lt hx.1 hxy
  have h1y_nn : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1x_pos : 0 < 1 - x := by linarith
  have hdc : d = 1 - c := by
    simp only [c, d]
    field_simp
  have h1y_lt : 1 - y < d := by linarith
  have h1x_le : 1 - x ≤ d := by linarith
  have hx2 : c ^ 2 ≤ x ^ 2 := by nlinarith
  have hxy2 : c ^ 2 < x * y := by nlinarith
  have hy2 : c ^ 2 < y ^ 2 := by nlinarith
  have hsum1 : 3 * c ^ 2 < x ^ 2 + x * y + y ^ 2 := by linarith
  have h1y2 : (1 - y) ^ 2 < d ^ 2 := by nlinarith
  have h1yx : (1 - y) * (1 - x) < d ^ 2 := by nlinarith
  have h1x2 : (1 - x) ^ 2 ≤ d ^ 2 := by nlinarith
  have hsum2 : (1 - y) ^ 2 + (1 - y) * (1 - x) + (1 - x) ^ 2 < 3 * d ^ 2 := by linarith
  have hcd : 3 * d ^ 2 / ((m : ℝ) - 1) ^ 2 = 3 * c ^ 2 := by
    simp only [c, d]
    field_simp
  have hdiv : ((1 - y) ^ 2 + (1 - y) * (1 - x) + (1 - x) ^ 2) / ((m : ℝ) - 1) ^ 2 <
      x ^ 2 + x * y + y ^ 2 := by
    have hlt : ((1 - y) ^ 2 + (1 - y) * (1 - x) + (1 - x) ^ 2) / ((m : ℝ) - 1) ^ 2 <
        3 * d ^ 2 / ((m : ℝ) - 1) ^ 2 :=
      div_lt_div_of_pos_right hsum2 (sq_pos_of_pos hm1_pos)
    linarith
  have hdiff : (y ^ 3 + (1 - y) ^ 3 / ((m : ℝ) - 1) ^ 2) -
      (x ^ 3 + (1 - x) ^ 3 / ((m : ℝ) - 1) ^ 2) =
      (y - x) * ((x ^ 2 + x * y + y ^ 2) -
        ((1 - y) ^ 2 + (1 - y) * (1 - x) + (1 - x) ^ 2) / ((m : ℝ) - 1) ^ 2) := by
    field_simp
    ring
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hfac_pos : 0 < (x ^ 2 + x * y + y ^ 2) -
      ((1 - y) ^ 2 + (1 - y) * (1 - x) + (1 - x) ^ 2) / ((m : ℝ) - 1) ^ 2 := sub_pos.mpr hdiv
  linarith [mul_pos hyx_pos hfac_pos]

/-- For `2 ≤ m` and `1 / m ^ 2 ≤ α ≤ 1`, there exists a unique `p ∈ [1 / m, 1]` solving
`p ^ 3 + (1 - p) ^ 3 / (m - 1) ^ 2 = α`. -/
theorem existsUnique_repairedResidual_root {m : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (hα0 : 1 / (m : ℝ) ^ 2 ≤ α) (hα1 : α ≤ 1) :
    ∃! p, p ∈ Set.Icc (1 / (m : ℝ)) 1 ∧
      p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2 = α := by
  let f : ℝ → ℝ := fun p ↦ p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast (by omega : 1 ≤ m)
  have hcont : ContinuousOn f (Set.Icc (1 / (m : ℝ)) 1) := by
    fun_prop
  have hf0 : f (1 / (m : ℝ)) = 1 / (m : ℝ) ^ 2 := by
    simp only [f]
    field_simp
    ring
  have hf1 : f 1 = 1 := by
    simp [f]
  have hmem : α ∈ Set.Icc (f (1 / (m : ℝ))) (f 1) := by
    rw [hf0, hf1]
    exact ⟨hα0, hα1⟩
  obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc hle hcont hmem
  refine ⟨p, ⟨hp_mem, hp_eq⟩, fun q ⟨hq_mem, hq_eq⟩ ↦ ?_⟩
  exact (repairedCubic_strictMonoOn hm).injOn hq_mem hp_mem (hq_eq.trans hp_eq.symm)

private lemma coord_le_of_sum_cube_eq {m : ℕ} (hm : 2 ≤ m) (q : PMF (Fin m)) {p : ℝ}
    (hp : p ∈ Set.Icc (1 / (m : ℝ)) 1)
    (hcube : ∑ r : Fin m, (q r).toReal ^ 3 = p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2)
    (r : Fin m) : (q r).toReal ≤ p := by
  by_cases hle : (q r).toReal ≤ 1 / (m : ℝ)
  · exact le_trans hle hp.1
  · have hlt_m : 1 / (m : ℝ) < (q r).toReal := lt_of_not_ge hle
    have hle_one : (q r).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one r)
    have hr_mem : (q r).toReal ∈ Set.Icc (1 / (m : ℝ)) 1 := ⟨hlt_m.le, hle_one⟩
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    let S : Finset (Fin m) := Finset.univ.erase r
    have hcard : (S.card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hsum_q : (q r).toReal + ∑ j ∈ S, (q j).toReal = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ (q j).toReal) (Finset.mem_univ r)]
      exact q.sum_toReal_eq_one
    have hsum_S : ∑ j ∈ S, (q j).toReal = 1 - (q r).toReal := by linarith
    let w : Fin m → ℝ := fun _ ↦ 1 / ((m : ℝ) - 1)
    have hw_nn : ∀ j ∈ S, 0 ≤ w j := fun _ _ ↦ by positivity
    have hw_sum : ∑ j ∈ S, w j = 1 := by
      simp only [w, Finset.sum_const, nsmul_eq_mul, hcard]
      exact mul_one_div_cancel hm1_pos.ne'
    have hq_mem : ∀ j ∈ S, (q j).toReal ∈ Set.Ici (0 : ℝ) := fun _ _ ↦ ENNReal.toReal_nonneg
    have hjensen := (convexOn_pow 3).map_sum_le hw_nn hw_sum hq_mem
    have havg : ∑ j ∈ S, w j • (q j).toReal = (1 - (q r).toReal) / ((m : ℝ) - 1) := by
      simp only [w, smul_eq_mul]
      rw [← Finset.mul_sum, hsum_S, one_div_mul_eq_div]
    have hrhs : ∑ j ∈ S, w j • ((q j).toReal ^ 3) =
        (∑ j ∈ S, (q j).toReal ^ 3) / ((m : ℝ) - 1) := by
      simp only [w, smul_eq_mul]
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    rw [havg, hrhs] at hjensen
    have hdiv_le : (1 - (q r).toReal) ^ 3 / ((m : ℝ) - 1) ^ 2 ≤ ∑ j ∈ S, (q j).toReal ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hjensen hm1_pos.le
      have h1 : ((m : ℝ) - 1) * ((1 - (q r).toReal) / ((m : ℝ) - 1)) ^ 3 =
          (1 - (q r).toReal) ^ 3 / ((m : ℝ) - 1) ^ 2 := by
        field_simp
      have h2 : ((m : ℝ) - 1) * ((∑ j ∈ S, (q j).toReal ^ 3) / ((m : ℝ) - 1)) =
          ∑ j ∈ S, (q j).toReal ^ 3 :=
        mul_div_cancel₀ _ hm1_pos.ne'
      linarith
    have hcube_qr : (q r).toReal ^ 3 + (1 - (q r).toReal) ^ 3 / ((m : ℝ) - 1) ^ 2 ≤
        p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2 := by
      have hsplit : (q r).toReal ^ 3 + ∑ j ∈ S, (q j).toReal ^ 3 =
          ∑ j : Fin m, (q j).toReal ^ 3 :=
        Finset.add_sum_erase Finset.univ (fun j ↦ (q j).toReal ^ 3) (Finset.mem_univ r)
      linarith
    by_contra! hgt
    have hlt := repairedCubic_strictMonoOn hm hp hr_mem hgt
    linarith

private lemma negMulLog_le_cubic_on_Icc {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) :
    ∃ a b c : ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) x₂, Real.negMulLog x ≤ a + b * x - c * x ^ 3) ∧
      Real.negMulLog x₁ = a + b * x₁ - c * x₁ ^ 3 ∧
      Real.negMulLog x₂ = a + b * x₂ - c * x₂ ^ 3 := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  let d₁ : ℝ := -Real.log x₁ - 1
  let denom : ℝ := (x₂ - x₁) ^ 2 * (x₂ + 2 * x₁)
  have hdenom_pos : 0 < denom := by
    have h1 : 0 < (x₂ - x₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx₁₂)
    have h2 : 0 < x₂ + 2 * x₁ := by linarith
    exact mul_pos h1 h2
  let c : ℝ := (Real.negMulLog x₁ + d₁ * (x₂ - x₁) - Real.negMulLog x₂) / denom
  let a : ℝ := Real.negMulLog x₁ - x₁ * d₁ - 2 * c * x₁ ^ 3
  let b : ℝ := d₁ + 3 * c * x₁ ^ 2
  have hc_pos : 0 < c := by
    have hratio_pos : 0 < x₁ / x₂ := div_pos hx₁ hx₂
    have hratio_lt : x₁ / x₂ < 1 := (div_lt_one hx₂).mpr hx₁₂
    have hlog_lt : Real.log (x₁ / x₂) < x₁ / x₂ - 1 :=
      Real.log_lt_sub_one_of_pos hratio_pos hratio_lt.ne
    have hlog_div : Real.log (x₁ / x₂) = Real.log x₁ - Real.log x₂ :=
      Real.log_div hx₁.ne' hx₂.ne'
    have hmul : x₂ * (Real.log x₁ - Real.log x₂) < x₂ * (x₁ / x₂ - 1) := by
      rw [← hlog_div]
      exact mul_lt_mul_of_pos_left hlog_lt hx₂
    have hx₂_mul : x₂ * (x₁ / x₂ - 1) = x₁ - x₂ := by
      field_simp
    have hnum_pos : 0 < Real.negMulLog x₁ + d₁ * (x₂ - x₁) - Real.negMulLog x₂ := by
      simp only [Real.negMulLog, d₁]
      linarith
    exact div_pos hnum_pos hdenom_pos
  have hx₁_eq : Real.negMulLog x₁ = a + b * x₁ - c * x₁ ^ 3 := by
    simp only [a, b]
    ring
  have hx₂_eq : Real.negMulLog x₂ = a + b * x₂ - c * x₂ ^ 3 := by
    have hpoly : a + b * x₂ - c * x₂ ^ 3 =
        Real.negMulLog x₁ + d₁ * (x₂ - x₁) - c * denom := by
      simp only [a, b, denom]
      ring
    have hc_denom : c * denom = Real.negMulLog x₁ + d₁ * (x₂ - x₁) - Real.negMulLog x₂ :=
      div_mul_cancel₀ _ hdenom_pos.ne'
    linarith
  refine ⟨a, b, c, ?_, hx₁_eq, hx₂_eq⟩
  let h : ℝ → ℝ := fun x ↦ Real.negMulLog x - (a + b * x - c * x ^ 3)
  let h' : ℝ → ℝ := fun x ↦ -Real.log x - 1 - (b - 3 * c * x ^ 2)
  let h'' : ℝ → ℝ := fun x ↦ -x⁻¹ + 6 * c * x
  have h_cont : Continuous h := Real.continuous_negMulLog.sub (by fun_prop)
  have h_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h (h' x) x := by
    intro x hx
    have h1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x := Real.hasDerivAt_negMulLog hx.ne'
    have h2' := ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).sub
      ((hasDerivAt_pow 3 x).const_mul c)
    have h2 : HasDerivAt (fun t : ℝ ↦ a + b * t - c * t ^ 3) (b - 3 * c * x ^ 2) x := by
      refine (h2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, Pi.sub_apply, id_eq]
      · norm_num
        ring
    exact h1.sub h2
  have h'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h' (h'' x) x := by
    intro x hx
    have h1' := (Real.hasDerivAt_log hx.ne').neg.sub_const 1
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t - 1) (-x⁻¹) x :=
      h1'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ rfl)
    have h2' := (hasDerivAt_const x b).sub ((hasDerivAt_pow 2 x).const_mul (3 * c))
    have h2 : HasDerivAt (fun t : ℝ ↦ b - 3 * c * t ^ 2) (-6 * c * x) x := by
      refine (h2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp only [Pi.sub_apply]
      · norm_num
        ring
    exact (h1.sub h2).congr_deriv (by ring)
  have h'x₁ : h' x₁ = 0 := by
    simp only [h', b, d₁]
    ring
  have hx₁_h : h x₁ = 0 := by
    simp only [h, hx₁_eq, sub_self]
  have hx₂_h : h x₂ = 0 := by
    simp only [h, hx₂_eq, sub_self]
  obtain ⟨ξ₁, hξ₁, h'ξ₁⟩ := exists_hasDerivAt_eq_zero hx₁₂ h_cont.continuousOn
    (hx₁_h.trans hx₂_h.symm) (fun x hx ↦ h_deriv x (lt_trans hx₁ hx.1))
  have h'_cont : ContinuousOn h' (Set.Ioi 0) := by
    intro x hx
    exact (h'_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ₂, hξ₂, h''ξ₂⟩ := exists_hasDerivAt_eq_zero hξ₁.1
    (h'_cont.mono fun x hx ↦ lt_of_lt_of_le hx₁ hx.1) (h'x₁.trans h'ξ₁.symm)
    (fun x hx ↦ h'_deriv x (lt_trans hx₁ hx.1))
  have hξ₂_pos : 0 < ξ₂ := lt_trans hx₁ hξ₂.1
  have h6c : 6 * c * ξ₂ ^ 2 = 1 := by
    have h0 : -ξ₂⁻¹ + 6 * c * ξ₂ = 0 := h''ξ₂
    field_simp at h0
    linarith
  have h''_neg : ∀ x : ℝ, 0 < x → x < ξ₂ → h'' x < 0 := by
    intro x hx hxξ
    have hx2_lt : x ^ 2 < ξ₂ ^ 2 := by nlinarith
    have hmul : 6 * c * x ^ 2 < 1 := by nlinarith
    have hnum : -1 + 6 * c * x ^ 2 < 0 := by linarith
    have heq : h'' x = (-1 + 6 * c * x ^ 2) / x := by
      simp only [h'']
      field_simp
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hx
  have h''_pos : ∀ x : ℝ, ξ₂ < x → 0 < h'' x := by
    intro x hξx
    have hx_pos : 0 < x := lt_trans hξ₂_pos hξx
    have hx2_gt : ξ₂ ^ 2 < x ^ 2 := by nlinarith
    have hmul : 1 < 6 * c * x ^ 2 := by nlinarith
    have hnum : 0 < -1 + 6 * c * x ^ 2 := by linarith
    have heq : h'' x = (-1 + 6 * c * x ^ 2) / x := by
      simp only [h'']
      field_simp
    rw [heq]
    exact div_pos hnum hx_pos
  have h'_anti : StrictAntiOn h' (Set.Ioc 0 ξ₂) := by
    intro u hu v hv huv
    have huv_sub : Set.Icc u v ⊆ Set.Ioc 0 ξ₂ :=
      fun z hz ↦ ⟨lt_of_lt_of_le hu.1 hz.1, le_trans hz.2 hv.2⟩
    have hanti : StrictAntiOn h' (Set.Icc u v) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc u v)
        (h'_cont.mono (huv_sub.trans Set.Ioc_subset_Ioi_self))
        (fun z hz ↦ by
          rw [interior_Icc] at hz
          exact (h'_deriv z (lt_of_lt_of_le hu.1 hz.1.le)).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [interior_Icc] at hz
          exact h''_neg z (lt_of_lt_of_le hu.1 hz.1.le) (lt_of_lt_of_le hz.2 hv.2))
    exact hanti (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  have h'_mono : StrictMonoOn h' (Set.Ici ξ₂) := by
    intro u hu v hv huv
    have huv_sub : Set.Icc u v ⊆ Set.Ici ξ₂ := fun z hz ↦ le_trans hu hz.1
    have hmono : StrictMonoOn h' (Set.Icc u v) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc u v)
        (h'_cont.mono fun z hz ↦ lt_of_lt_of_le hξ₂_pos (huv_sub hz))
        (fun z hz ↦ by
          rw [interior_Icc] at hz
          exact (h'_deriv z (lt_of_lt_of_le hξ₂_pos (le_trans hu hz.1.le))).hasDerivWithinAt)
        (fun z hz ↦ by
          rw [interior_Icc] at hz
          exact h''_pos z (lt_of_le_of_lt hu hz.1))
    exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  have h'_nonneg_1 : ∀ x ∈ Set.Ioo 0 x₁, 0 ≤ h' x := by
    intro x hx
    have hlt := h'_anti ⟨hx.1, le_trans hx.2.le hξ₂.1.le⟩ ⟨hx₁, hξ₂.1.le⟩ hx.2
    linarith
  have h'_nonpos_2 : ∀ x ∈ Set.Ioo x₁ ξ₁, h' x ≤ 0 := by
    intro x hx
    rcases le_total x ξ₂ with hxξ | hξx
    · have hlt := h'_anti ⟨hx₁, hξ₂.1.le⟩ ⟨lt_trans hx₁ hx.1, hxξ⟩ hx.1
      linarith
    · have hlt := h'_mono hξx hξ₂.2.le hx.2
      linarith
  have h'_nonneg_3 : ∀ x ∈ Set.Ioo ξ₁ x₂, 0 ≤ h' x := by
    intro x hx
    have hlt := h'_mono hξ₂.2.le (le_trans hξ₂.2.le hx.1.le) hx.1
    linarith
  have h_mono_1 : MonotoneOn h (Set.Icc 0 x₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x₁) h_cont.continuousOn
      (fun x hx ↦ by rw [interior_Icc] at hx; exact (h_deriv x hx.1).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact h'_nonneg_1 x hx)
  have h_anti_2 : AntitoneOn h (Set.Icc x₁ ξ₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₁ ξ₁) h_cont.continuousOn
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (h_deriv x (lt_trans hx₁ hx.1)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact h'_nonpos_2 x hx)
  have h_mono_3 : MonotoneOn h (Set.Icc ξ₁ x₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ξ₁ x₂) h_cont.continuousOn
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (h_deriv x (lt_trans (lt_trans hx₁ hξ₁.1) hx.1)).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; exact h'_nonneg_3 x hx)
  intro x hx
  have hx_le : h x ≤ 0 := by
    rcases le_total x x₁ with hxx₁ | hx₁x
    · have hle := h_mono_1 ⟨hx.1, hxx₁⟩ ⟨hx₁.le, le_rfl⟩ hxx₁
      linarith
    · rcases le_total x ξ₁ with hxξ₁ | hξ₁x
      · have hle := h_anti_2 ⟨le_rfl, hξ₁.1.le⟩ ⟨hx₁x, hxξ₁⟩ hx₁x
        linarith
      · have hle := h_mono_3 ⟨hξ₁x, hx.2⟩ ⟨hξ₁.2.le, le_rfl⟩ hx.2
        linarith
  change Real.negMulLog x - (a + b * x - c * x ^ 3) ≤ 0 at hx_le
  linarith

/-- Global maximum-entropy optimality of `repairedResidualPMF`: among all probability mass
functions `q : PMF (Fin m)` (`2 ≤ m`) satisfying the cubic collision-probability constraint
`∑ r, (q r).toReal ^ 3 = p ^ 3 + (1 - p) ^ 3 / (m - 1) ^ 2` for `p ∈ [1 / m, 1]`,
`repairedResidualPMF m hm p hp0 hp1` maximizes base-2 Shannon entropy. -/
theorem pmfEntropyBase_le_repairedResidualPMF {m : ℕ} (hm : 2 ≤ m)
    (q : PMF (Fin m)) {p : ℝ} (hp : p ∈ Set.Icc (1 / (m : ℝ)) 1)
    (hcube : ∑ r : Fin m, (q r).toReal ^ 3 = p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2) :
    InformationTheory.pmfEntropyBase 2 q ≤
      InformationTheory.pmfEntropyBase 2
        (repairedResidualPMF m hm p (le_trans (by positivity) hp.1) hp.2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp.1
  have hp1 : p ≤ 1 := hp.2
  rw [pmfEntropyBase_repairedResidualPMF, InformationTheory.pmfEntropyBase_def]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases eq_or_lt_of_le hp.1 with hp_low | hp_gt
  · have hx₁ : (1 - p) / ((m : ℝ) - 1) = 1 / (m : ℝ) := by
      rw [← hp_low]
      field_simp
    rw [hx₁, ← hp_low]
    let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
    have hw_nn : ∀ r ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w r := fun _ _ ↦ by positivity
    have hw_sum : ∑ r : Fin m, w r = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hm_pos.ne'
    have hq_mem : ∀ r ∈ (Finset.univ : Finset (Fin m)), (q r).toReal ∈ Set.Ici (0 : ℝ) :=
      fun _ _ ↦ ENNReal.toReal_nonneg
    have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum hq_mem
    have havg : ∑ r : Fin m, w r • (q r).toReal = 1 / (m : ℝ) := by
      simp only [w, smul_eq_mul]
      rw [← Finset.mul_sum, q.sum_toReal_eq_one, mul_one]
    have hlhs : ∑ r : Fin m, w r • Real.negMulLog (q r).toReal =
        (∑ r : Fin m, Real.negMulLog (q r).toReal) / (m : ℝ) := by
      simp only [w, smul_eq_mul]
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    rw [havg, hlhs] at hjensen
    have hmul : ∑ r : Fin m, Real.negMulLog (q r).toReal ≤
        (m : ℝ) * Real.negMulLog (1 / (m : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hjensen hm_pos.le
      rwa [mul_div_cancel₀ _ hm_pos.ne'] at h
    have hrhs : Real.negMulLog (1 / (m : ℝ)) + ((m : ℝ) - 1) * Real.negMulLog (1 / (m : ℝ)) =
        (m : ℝ) * Real.negMulLog (1 / (m : ℝ)) := by ring
    linarith
  · rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · have hrhs : Real.negMulLog 1 + ((m : ℝ) - 1) * Real.negMulLog ((1 - 1) / ((m : ℝ) - 1)) =
          0 := by simp
      rw [hrhs]
      have hdiff_nn : ∀ r : Fin m, 0 ≤ (q r).toReal - (q r).toReal ^ 3 := fun r ↦ by
        have h0 : 0 ≤ (q r).toReal := ENNReal.toReal_nonneg
        have h1 : (q r).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one r)
        have hfac : (q r).toReal - (q r).toReal ^ 3 =
            (q r).toReal * (1 - (q r).toReal) * (1 + (q r).toReal) := by ring
        rw [hfac]
        positivity
      have hsum_diff : ∑ r : Fin m, ((q r).toReal - (q r).toReal ^ 3) = 0 := by
        rw [Finset.sum_sub_distrib, q.sum_toReal_eq_one, hcube]
        simp
      have hzero : ∀ r ∈ (Finset.univ : Finset (Fin m)), (q r).toReal - (q r).toReal ^ 3 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hdiff_nn r).mp hsum_diff
      refine Finset.sum_nonpos fun r hr ↦ ?_
      have hq01 : (q r).toReal = 0 ∨ (q r).toReal = 1 := by
        have heq : (q r).toReal - (q r).toReal ^ 3 = 0 := hzero r hr
        have h1 : 0 ≤ (q r).toReal := ENNReal.toReal_nonneg
        have hfac : (q r).toReal * (1 - (q r).toReal) * (1 + (q r).toReal) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h12 | h3
        · rcases mul_eq_zero.mp h12 with hq0 | hq1
          · exact Or.inl hq0
          · exact Or.inr (by linarith)
        · linarith
      rcases hq01 with h | h <;> simp [h]
    · set x₁ : ℝ := (1 - p) / ((m : ℝ) - 1)
      have hx₁_pos : 0 < x₁ := div_pos (sub_pos.mpr hp_lt) hm1_pos
      have hx₁_lt : x₁ < p := by
        have h1 : x₁ < 1 / (m : ℝ) := by
          rw [div_lt_div_iff₀ hm1_pos hm_pos]
          have hmp : 1 < (m : ℝ) * p := by linarith [(div_lt_iff₀ hm_pos).mp hp_gt]
          linarith
        exact lt_trans h1 hp_gt
      obtain ⟨a, b, c, hle_poly, hx₁_eq, hp_eq⟩ := negMulLog_le_cubic_on_Icc hx₁_pos hx₁_lt
      have hcoord : ∀ r : Fin m, (q r).toReal ∈ Set.Icc (0 : ℝ) p := fun r ↦
        ⟨ENNReal.toReal_nonneg, coord_le_of_sum_cube_eq hm q hp hcube r⟩
      have hsum_le : ∑ r : Fin m, Real.negMulLog (q r).toReal ≤
          ∑ r : Fin m, (a + b * (q r).toReal - c * (q r).toReal ^ 3) :=
        Finset.sum_le_sum fun r _ ↦ hle_poly (q r).toReal (hcoord r)
      have hsum_eval : ∑ r : Fin m, (a + b * (q r).toReal - c * (q r).toReal ^ 3) =
          (m : ℝ) * a + b * 1 - c * (p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          q.sum_toReal_eq_one, hcube]
      have hrhs_eval : Real.negMulLog p + ((m : ℝ) - 1) * Real.negMulLog x₁ =
          (m : ℝ) * a + b * 1 - c * (p ^ 3 + (1 - p) ^ 3 / ((m : ℝ) - 1) ^ 2) := by
        rw [hp_eq, hx₁_eq]
        have hx₁_def : x₁ = (1 - p) / ((m : ℝ) - 1) := rfl
        rw [hx₁_def]
        field_simp
        ring
      linarith

end Papers.arxiv_2502_06112
