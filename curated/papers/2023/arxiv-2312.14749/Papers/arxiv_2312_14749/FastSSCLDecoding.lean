module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Zunker, Marvin Geiselhart, Lucas
   Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn, "Row-Merged Polar Codes:
   Analysis, Design and Decoder Implementation", arXiv:2312.14749 (v1),
   https://arxiv.org/abs/2312.14749v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarCode.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2312_14749.AwgnUnionBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Simplified Successive Cancellation List Decoding with Dynamic Frozen Bits

This module formalizes Section IV (`sec:fastSSCLdf`) and Section V (`sec:hardware`) of
`arXiv:2312.14749v1`, together with the worked $\mathcal{C}(16, 7)$ row-merged polar code example
of Figures 2 and 3, proved under standard Lean axioms:

1. **Channel LLRs, Polar Factor Tree $f/g/h$ Kernels, Hard Decision, and SCL Path Metrics**:
   channel log-likelihood ratios and AWGN-BPSK Gaussian conditional density LLR evaluation,
   hardware-friendly min-sum $f$-function (`pftLeftMinSum`), $g$-function (`pftRightLlr`),
   partial-sum $h$-function (`pftCombinePartialSums`) and its recursive Kronecker compatibility
   with `polarTransformMatrix`, hard decision (`hardDecision`), SC leaf bit estimation
   (`scLeafEstimate`), and bit-level LLR-based SCL path-metric update (`sclPathMetricStep`).
2. **Polar Factor Tree Node-to-Bit Indexing, Erratum 3 Counterexample, and Repaired Bijection**:
   the literal unparenthesized formula `literalNodeToBitIdx` from Eq. `eq:node2bitIdx`, the
   counterexample `erratum3_literalNodeToBitIdx_neg` showing that it evaluates to $-2 < 0$ at the
   leftmost leaf of every layer-$s$ leftmost node (including node $v = 3$ in Figure 2(b)), and the
   repaired parenthesized bijection `pftNodeBitEquiv` between `PftLayerNode n s × Fin (2 ^ s)` and
   `Fin (2 ^ n)`.
3. **Constituent Node Codes, Path-Split Bounds, and Node-Level Path Metric**:
   node-local information sets `nodeInfoSet`, `IsRate0Node`, `IsRepNode`, `IsSpcNode`, and
   `IsRate1Node` predicates and their constituent code identifications with $\bot$,
   `TauCeti.repetitionCode`, `TauCeti.singleParityCheckCode`, and $\top$, Rate-1 and SPC
   path-split bounds (`rate1PathSplits`, `spcPathSplits`), and the node-level path metric update
   (`nodePathMetricUpdate`), its equivalence to folding bit-level `sclPathMetricStep`, and its
   soft-correlation representation.
4. **FSSCL Dynamic-Frozen Kernels and Section V Hardware Identities**:
   information bit extraction (`ibeExtract`), multiplexer origin-path back-tracking
   (`backtrackOriginPath`), dynamic frozen vector recovery (`dynamicFrozenVector` and general PTPC
   `ptpcDynamicFrozenVector`), dynamic frozen partial sums (`dynamicFrozenPartialSum`), the
   constituent affine coset characterization, Rate-0 dynamic-frozen decoding
   (`rate0DynFrozenDecode`), REP dynamic-frozen decoding (`repDecisionLlr`,
   `repDynFrozenPrimary`, `repDynFrozenSecondary`) with exact coset enumeration and path-metric
   optimality, and SPC dynamic-frozen decoding (`spcDynFrozenParity`, `spcDynFrozenDecode`) with
   hardware $\chi$-elimination, parity-coset characterization, and global Wagner ML optimality.
5. **Worked $\mathcal{C}(16, 7)$ Example (Figures 2 and 3)**:
   complete verification of rate profile `fig2Profile`, row merges `fig2RowMerges = {(5, 10),
   (6, 12)}`, dimension, dynamic/static frozen sets, constituent node types at layers $s = 2$ and
   $s = 1$, and the Figure 3 node-4 IBE XOR-gate circuit identities.

## Main declarations

* `Papers.arxiv_2312_14749.channelLlr`, `Papers.arxiv_2312_14749.awgnBpskChannelLlr`,
  `Papers.arxiv_2312_14749.pftLeftMinSum`, `Papers.arxiv_2312_14749.pftRightLlr`,
  `Papers.arxiv_2312_14749.pftCombinePartialSums`,
  `Papers.arxiv_2312_14749.pftCombinePartialSums_eq_polarTransform`,
  `Papers.arxiv_2312_14749.hardDecision`, `Papers.arxiv_2312_14749.scLeafEstimate`,
  `Papers.arxiv_2312_14749.sclPathMetricStep`.
* `Papers.arxiv_2312_14749.literalNodeToBitIdx`,
  `Papers.arxiv_2312_14749.erratum3_literalNodeToBitIdx_neg`,
  `Papers.arxiv_2312_14749.pftNodeToBitNat`, `Papers.arxiv_2312_14749.PftLayerNode`,
  `Papers.arxiv_2312_14749.pftNodeToBitIdx`, `Papers.arxiv_2312_14749.pftNodeBitEquiv`.
* `Papers.arxiv_2312_14749.nodeInfoSet`, `Papers.arxiv_2312_14749.IsRate0Node`,
  `Papers.arxiv_2312_14749.IsRepNode`, `Papers.arxiv_2312_14749.IsSpcNode`,
  `Papers.arxiv_2312_14749.IsRate1Node`, `Papers.arxiv_2312_14749.rate1PathSplits`,
  `Papers.arxiv_2312_14749.spcPathSplits`, `Papers.arxiv_2312_14749.nodePathMetricUpdate`,
  `Papers.arxiv_2312_14749.nodePathMetricUpdate_eq_foldl_sclPathMetricStep`,
  `Papers.arxiv_2312_14749.nodePathMetricUpdate_eq_softCorrelation`.
* `Papers.arxiv_2312_14749.ibeExtract`, `Papers.arxiv_2312_14749.backtrackOriginPath`,
  `Papers.arxiv_2312_14749.dynamicFrozenVector`,
  `Papers.arxiv_2312_14749.ptpcDynamicFrozenVector`,
  `Papers.arxiv_2312_14749.dynamicFrozenPartialSum`,
  `Papers.arxiv_2312_14749.constituentAffineCoset_iff`,
  `Papers.arxiv_2312_14749.rate0DynFrozenDecode`,
  `Papers.arxiv_2312_14749.repDecisionLlr`, `Papers.arxiv_2312_14749.repDynFrozenPrimary`,
  `Papers.arxiv_2312_14749.repDynFrozenSecondary`,
  `Papers.arxiv_2312_14749.spcDynFrozenParity`, `Papers.arxiv_2312_14749.spcDynFrozenDecode`.
* `Papers.arxiv_2312_14749.fig2Profile`, `Papers.arxiv_2312_14749.fig2RowMerges`,
  `Papers.arxiv_2312_14749.fig2_and_fig3_verified_example`.

## Source correspondence

* `sec_decoding.tex`: lines 1–290 (Figure `fig:polarGraphTree`,
  Eqs. `eq:u_i`, `eq:pm`, `eq:hdd`, `eq:node2bitIdx`, `eq:pm_new`, `eq:repeatedinformation`,
  `eq:dynamicfrozenvector`, `eq:dynamicfrozenpartialsum`, `eq:rate0DynFrozen`, `eq:repDynFrozen`,
  `eq:repCandDynFrozen`, `eq:parity_dynfrozen`)
* `sec_hardware.tex`: lines 1–106 (Figure `fig:scl_architecture`,
  IBE, DR multiplexer back-tracking, Rate-0 / REP / SPC dynamic-frozen hardware kernels)
* `figures/polar_factor_tree.tex`: lines 52–145
* `figures/unrolled_scl.tex`: lines 124–316
* `sec_results.tex`: lines 239–240 (min-sum $f$-function)

## Formalization Notes

* `sec_decoding.tex:122-127` (Eq. `eq:node2bitIdx`): writes
  $i(i_v) = i_v + 2^s \cdot v + \sum_{j=0}^{s-1} 2^j - N - 1$ without parentheses around $N - 1$,
  which evaluates to $-2 < 0$ at $i_v = 0$ for the leftmost node $v = 2^{n-s} - 1$ of every layer
  $s \le n$ (`erratum3_literalNodeToBitIdx_neg`, `erratum3_literalNodeToBitIdx_fig2`). Replacing
  $- N - 1$ by $- (N - 1)$ yields `pftNodeToBitNat` and the exact bijection `pftNodeBitEquiv`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_14749

open Finset Matrix TauCeti InformationTheory
open scoped BigOperators Kronecker

private theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private theorem zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = (a + b) + b := by ring
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private theorem zmod_two_eq_add_one_of_add_eq_one {a b : ZMod 2} (h : a + b = 1) :
    a = b + 1 := by
  calc
    a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = (a + b) + b := by ring
    _ = 1 + b := by rw [h]
    _ = b + 1 := add_comm 1 b

/-! ### 1. Channel LLRs, PFT Internal Kernels, Hard Decision, and Bit-Level Path Metrics -/

/-- Log-likelihood ratio $\log(p_0 / p_1)$ of binary conditional channel likelihoods $p_0$ and
$p_1$. -/
noncomputable def channelLlr (p0 p1 : ℝ) : ℝ := Real.log (p0 / p1)

theorem channelLlr_def (p0 p1 : ℝ) : channelLlr p0 p1 = Real.log (p0 / p1) := (rfl)

/-- Multiplying both conditional likelihoods by a common positive normalizing constant leaves
`channelLlr` invariant. -/
theorem channelLlr_mul_left {c p0 p1 : ℝ} (hc : 0 < c) (hp0 : 0 < p0) (hp1 : 0 < p1) :
    channelLlr (c * p0) (c * p1) = channelLlr p0 p1 := by
  rw [channelLlr_def, channelLlr_def, Real.log_div (mul_ne_zero hc.ne' hp0.ne')
    (mul_ne_zero hc.ne' hp1.ne'), Real.log_mul hc.ne' hp0.ne', Real.log_mul hc.ne' hp1.ne',
    Real.log_div hp0.ne' hp1.ne']
  ring

/-- For a scalar BPSK observation $y \in \mathbb{R}$ at nonnegative symbol SNR parameter
$\gamma_s \ge 0$, the Gaussian conditional log-likelihood ratio between symbol $0$
($+\sqrt{2\gamma_s}$) and symbol $1$ ($-\sqrt{2\gamma_s}$) equals $2\sqrt{2\gamma_s}\, y$. -/
theorem awgnBpskChannelLlr {γs : ℝ} (hγs : 0 ≤ γs) (y : ℝ) :
    Real.log
      (Real.exp (-(y - bpskModulate γs (0 : Fin 1 → ZMod 2) 0) ^ 2 / 2) /
        Real.exp (-(y - bpskModulate γs (fun _ : Fin 1 ↦ (1 : ZMod 2)) 0) ^ 2 / 2)) =
      2 * Real.sqrt (2 * γs) * y := by
  have hsq : Real.sqrt (2 * γs) ^ 2 = 2 * γs := Real.sq_sqrt (by linarith)
  rw [← Real.exp_sub, Real.log_exp, bpskModulate_zero, bpskModulate_apply]
  simp only [ZMod.val_one, Nat.cast_one]
  linarith [hsq]

/-- Normalized Gaussian density log-likelihood ratio for unit-variance AWGN-BPSK transmission. -/
theorem channelLlr_awgnBpsk_gaussianDensity {γs : ℝ} (hγs : 0 ≤ γs) (y : ℝ) :
    channelLlr
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(y - bpskModulate γs (0 : Fin 1 → ZMod 2) 0) ^ 2 / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(y - bpskModulate γs (fun _ : Fin 1 ↦ (1 : ZMod 2)) 0) ^ 2 / 2)) =
      2 * Real.sqrt (2 * γs) * y := by
  have hpi : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [Real.pi_pos]))
  rw [channelLlr_mul_left hpi (Real.exp_pos _) (Real.exp_pos _), channelLlr_def,
    awgnBpskChannelLlr hγs]

/-- Hardware-friendly min-sum $f$-function computing the left-child LLR message at layer $s$ from
a parent LLR vector $\alpha \in \mathbb{R}^{2^{s+1}}$. -/
noncomputable def pftLeftMinSum {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ) (j : Fin (2 ^ s)) : ℝ :=
  let a := α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩
  let b := α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩
  Real.sign a * Real.sign b * min |a| |b|

theorem pftLeftMinSum_def {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ) :
    pftLeftMinSum α = fun j : Fin (2 ^ s) ↦
      Real.sign (α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩) *
        Real.sign (α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩) *
        min |α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩|
          |α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩| := (rfl)

@[simp, grind =] theorem pftLeftMinSum_apply {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ)
    (j : Fin (2 ^ s)) :
    pftLeftMinSum α j =
      Real.sign (α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩) *
        Real.sign (α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩) *
        min |α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩|
          |α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩| := (rfl)

private theorem abs_real_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_neg, abs_one]
  · rw [Real.sign_of_pos hgt, abs_one]

/-- The magnitude of `pftLeftMinSum α j` equals the minimum of the magnitudes of the two paired
parent LLRs. -/
theorem abs_pftLeftMinSum {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ) (j : Fin (2 ^ s)) :
    |pftLeftMinSum α j| =
      min |α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩|
        |α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩| := by
  rw [pftLeftMinSum_apply]
  set a := α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩
  set b := α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩
  by_cases ha : a = 0
  · rw [ha, Real.sign_zero, abs_zero, zero_mul, zero_mul, abs_zero, min_eq_left (abs_nonneg b)]
  · by_cases hb : b = 0
    · rw [hb, Real.sign_zero, abs_zero, mul_zero, zero_mul, abs_zero, min_eq_right (abs_nonneg a)]
    · rw [abs_mul, abs_mul, abs_real_sign_of_ne_zero ha, abs_real_sign_of_ne_zero hb,
        one_mul, one_mul, abs_of_nonneg (le_min (abs_nonneg a) (abs_nonneg b))]

/-- Polar factor tree $g$-function computing the right-child LLR message at layer $s$ from parent
LLRs $\alpha \in \mathbb{R}^{2^{s+1}}$ and left-child partial sums $\beta^l \in \mathbb{F}_2^{2^s}$.
-/
noncomputable def pftRightLlr {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ)
    (βl : Fin (2 ^ s) → ZMod 2) (j : Fin (2 ^ s)) : ℝ :=
  α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩ +
    (1 - 2 * ((βl j).val : ℝ)) *
      α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩

theorem pftRightLlr_def {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ) (βl : Fin (2 ^ s) → ZMod 2) :
    pftRightLlr α βl = fun j : Fin (2 ^ s) ↦
      α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩ +
        (1 - 2 * ((βl j).val : ℝ)) *
          α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩ := (rfl)

@[simp, grind =] theorem pftRightLlr_apply {s : ℕ} (α : Fin (2 ^ (s + 1)) → ℝ)
    (βl : Fin (2 ^ s) → ZMod 2) (j : Fin (2 ^ s)) :
    pftRightLlr α βl j =
      α ⟨j.1 + 2 ^ s, by have := j.2; rw [pow_succ]; omega⟩ +
        (1 - 2 * ((βl j).val : ℝ)) *
          α ⟨j.1, j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))⟩ := (rfl)

/-- Polar factor tree $h$-function combining left and right child partial-sum vectors
$\beta^l, \beta^r \in \mathbb{F}_2^{2^s}$ into the parent partial-sum vector in
$\mathbb{F}_2^{2^{s+1}}$. -/
def pftCombinePartialSums {s : ℕ} (βl βr : Fin (2 ^ s) → ZMod 2)
    (k : Fin (2 ^ (s + 1))) : ZMod 2 :=
  if h : k.1 < 2 ^ s then βl ⟨k.1, h⟩ + βr ⟨k.1, h⟩
  else βr ⟨k.1 - 2 ^ s, by have : k.1 < 2 ^ s * 2 := k.2.trans_eq (pow_succ 2 s); omega⟩

theorem pftCombinePartialSums_def {s : ℕ} (βl βr : Fin (2 ^ s) → ZMod 2) :
    pftCombinePartialSums βl βr = fun k : Fin (2 ^ (s + 1)) ↦
      if h : k.1 < 2 ^ s then βl ⟨k.1, h⟩ + βr ⟨k.1, h⟩
      else βr ⟨k.1 - 2 ^ s, by have : k.1 < 2 ^ s * 2 := k.2.trans_eq (pow_succ 2 s); omega⟩ :=
  (rfl)

@[simp, grind =] theorem pftCombinePartialSums_apply {s : ℕ} (βl βr : Fin (2 ^ s) → ZMod 2)
    (k : Fin (2 ^ (s + 1))) :
    pftCombinePartialSums βl βr k =
      if h : k.1 < 2 ^ s then βl ⟨k.1, h⟩ + βr ⟨k.1, h⟩
      else βr ⟨k.1 - 2 ^ s, by have : k.1 < 2 ^ s * 2 := k.2.trans_eq (pow_succ 2 s); omega⟩ :=
  (rfl)

/-- Combining child partial sums $\beta^l = u^l G_{2^s}$ and $\beta^r = u^r G_{2^s}$ via the
$h$-function yields the polar transform $(u^l \mathbin{\|} u^r) G_{2^{s+1}}$ of the concatenated
message vector. -/
theorem pftCombinePartialSums_eq_polarTransform {s : ℕ} (ul ur : Fin (2 ^ s) → ZMod 2) :
    pftCombinePartialSums (ul ᵥ* polarTransformMatrix s) (ur ᵥ* polarTransformMatrix s) =
      (fun k : Fin (2 ^ (s + 1)) ↦
        if h : k.1 < 2 ^ s then ul ⟨k.1, h⟩
        else ur ⟨k.1 - 2 ^ s,
          by have : k.1 < 2 ^ s * 2 := k.2.trans_eq (pow_succ 2 s); omega⟩) ᵥ*
        polarTransformMatrix (s + 1) := by
  set u : Fin (2 ^ (s + 1)) → ZMod 2 := fun k ↦
    if h : k.1 < 2 ^ s then ul ⟨k.1, h⟩
    else ur ⟨k.1 - 2 ^ s, by have : k.1 < 2 ^ s * 2 := k.2.trans_eq (pow_succ 2 s); omega⟩
  have hu0 : ∀ i : Fin (2 ^ s), u (twoProdFinEquiv s (0, i)) = ul i := fun i ↦ by
    simp [u, twoProdFinEquiv_apply, i.2]
  have hu1 : ∀ i : Fin (2 ^ s), u (twoProdFinEquiv s (1, i)) = ur i := fun i ↦ by
    have hnot : ¬ (2 ^ s + i.1 < 2 ^ s) := by omega
    simp [u, twoProdFinEquiv_apply, hnot]
  ext k
  obtain ⟨⟨b, j⟩, rfl⟩ := (twoProdFinEquiv s).surjective k
  change pftCombinePartialSums _ _ (twoProdFinEquiv s (b, j)) =
    ∑ m : Fin (2 ^ (s + 1)), u m * polarTransformMatrix (s + 1) m (twoProdFinEquiv s (b, j))
  rw [← Equiv.sum_comp (twoProdFinEquiv s), Fintype.sum_prod_type, Fin.sum_univ_two]
  have hsub := polarTransformMatrix_succ_submatrix_twoProdFinEquiv s
  have hentry : ∀ (a : Fin 2) (i : Fin (2 ^ s)),
      polarTransformMatrix (s + 1) (twoProdFinEquiv s (a, i)) (twoProdFinEquiv s (b, j)) =
        arikanKernel a b * polarTransformMatrix s i j := fun a i ↦ by
    simpa [submatrix_apply, kroneckerMap_apply] using congrFun (congrFun hsub (a, i)) (b, j)
  simp_rw [hentry, hu0, hu1]
  fin_cases b
  · simp [pftCombinePartialSums_apply, twoProdFinEquiv_apply, j.2, vecMul, dotProduct]
  · have hnot : ¬ (2 ^ s + j.1 < 2 ^ s) := by omega
    simp [pftCombinePartialSums_apply, twoProdFinEquiv_apply, hnot, vecMul, dotProduct]

/-- Binary hard-decision function mapping nonnegative LLRs $\alpha \ge 0$ to $0 \in \mathbb{F}_2$
and negative LLRs $\alpha < 0$ to $1 \in \mathbb{F}_2$. -/
noncomputable def hardDecision (α : ℝ) : ZMod 2 := if 0 ≤ α then 0 else 1

theorem hardDecision_def (α : ℝ) : hardDecision α = if 0 ≤ α then 0 else 1 := (rfl)

theorem hardDecision_of_nonneg {α : ℝ} (hα : 0 ≤ α) : hardDecision α = 0 := by
  simp [hardDecision_def, hα]

theorem hardDecision_of_neg {α : ℝ} (hα : α < 0) : hardDecision α = 1 := by
  simp [hardDecision_def, not_le.mpr hα]

@[simp] theorem hardDecision_zero : hardDecision 0 = 0 := by
  simp [hardDecision_def]

/-- Successive-cancellation leaf bit estimator returning $0$ on frozen coordinates
$i \in \mathcal{F}$ or when $\alpha \ge 0$, and $1$ otherwise. -/
noncomputable def scLeafEstimate {n : ℕ} (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n))
    (α : ℝ) : ZMod 2 :=
  if i ∈ frozenSet I ∨ 0 ≤ α then 0 else 1

theorem scLeafEstimate_def {n : ℕ} (I : Finset (Fin (2 ^ n))) (i : Fin (2 ^ n)) (α : ℝ) :
    scLeafEstimate I i α = if i ∈ frozenSet I ∨ 0 ≤ α then 0 else 1 := (rfl)

/-- On information indices $i \in \mathcal{I}$, `scLeafEstimate` coincides with `hardDecision α`,
while on frozen indices $i \notin \mathcal{I}$ it is identically $0$. -/
theorem scLeafEstimate_eq_ite_hardDecision {n : ℕ} (I : Finset (Fin (2 ^ n)))
    (i : Fin (2 ^ n)) (α : ℝ) :
    scLeafEstimate I i α = if i ∈ I then hardDecision α else 0 := by
  by_cases hi : i ∈ I <;> by_cases hα : 0 ≤ α <;>
    simp [scLeafEstimate_def, hardDecision_def, hi, hα]

/-- Bit-level LLR-based SCL path-metric update adding penalty $\lvert\alpha\rvert$ whenever
candidate bit $\beta$ disagrees with `hardDecision α`. -/
noncomputable def sclPathMetricStep (pm α : ℝ) (β : ZMod 2) : ℝ :=
  if β ≠ hardDecision α then pm + |α| else pm

theorem sclPathMetricStep_def (pm α : ℝ) (β : ZMod 2) :
    sclPathMetricStep pm α β = if β ≠ hardDecision α then pm + |α| else pm := (rfl)

@[simp] theorem sclPathMetricStep_hardDecision (pm α : ℝ) :
    sclPathMetricStep pm α (hardDecision α) = pm := by
  simp [sclPathMetricStep_def]

/-- Every bit-level SCL path-metric update is non-decreasing. -/
theorem le_sclPathMetricStep (pm α : ℝ) (β : ZMod 2) :
    pm ≤ sclPathMetricStep pm α β := by
  rw [sclPathMetricStep_def]
  split_ifs
  · linarith [abs_nonneg α]
  · exact le_rfl

/-- Choosing `hardDecision α` minimizes `sclPathMetricStep pm α β` over $\beta \in \mathbb{F}_2$. -/
theorem sclPathMetricStep_hardDecision_le (pm α : ℝ) (β : ZMod 2) :
    sclPathMetricStep pm α (hardDecision α) ≤ sclPathMetricStep pm α β := by
  rw [sclPathMetricStep_hardDecision]
  exact le_sclPathMetricStep pm α β

/-! ### 2. PFT Node-to-Bit Indexing, Counterexample, and Repaired Bijection -/

/-- Literal unparenthesized node-to-bit index formula
$i_v + (2^s v + \sum_{j=0}^{s-1} 2^j) - 2^n - 1$ over $\mathbb{Z}$. -/
def literalNodeToBitIdx (n s v i_v : ℕ) : ℤ :=
  (i_v : ℤ) + ((2 : ℤ) ^ s * (v : ℤ) + ∑ j ∈ Finset.range s, (2 : ℤ) ^ j) - (2 : ℤ) ^ n - 1

theorem literalNodeToBitIdx_def (n s v i_v : ℕ) :
    literalNodeToBitIdx n s v i_v =
      (i_v : ℤ) + ((2 : ℤ) ^ s * (v : ℤ) + ∑ j ∈ Finset.range s, (2 : ℤ) ^ j) -
        (2 : ℤ) ^ n - 1 := (rfl)

private theorem sum_range_two_pow_add_one (s : ℕ) :
    (∑ j ∈ Finset.range s, 2 ^ j) + 1 = 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    omega

private theorem zsum_range_two_pow_add_one (s : ℕ) :
    (∑ j ∈ Finset.range s, (2 : ℤ) ^ j) + 1 = (2 : ℤ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Counterexample to the unparenthesized `- N - 1` term: for every $s \le n$, evaluating
`literalNodeToBitIdx` at the leftmost node $v = 2^{n-s} - 1$ of layer $s$ and local bit $i_v = 0$
yields $-2 < 0$ rather than $0$. -/
theorem erratum3_literalNodeToBitIdx_neg {n s : ℕ} (hs : s ≤ n) :
    literalNodeToBitIdx n s (2 ^ (n - s) - 1) 0 = -2 ∧
      literalNodeToBitIdx n s (2 ^ (n - s) - 1) 0 < 0 := by
  have hpos : 1 ≤ 2 ^ (n - s) := Nat.one_le_two_pow
  have hcast : ((2 ^ (n - s) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (n - s) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow : (2 : ℤ) ^ s * (2 : ℤ) ^ (n - s) = (2 : ℤ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  have hgeom := zsum_range_two_pow_add_one s
  have hval : literalNodeToBitIdx n s (2 ^ (n - s) - 1) 0 = -2 := by
    rw [literalNodeToBitIdx_def, hcast]
    simp only [Nat.cast_zero, zero_add]
    calc
      (2 : ℤ) ^ s * ((2 : ℤ) ^ (n - s) - 1) + (∑ j ∈ Finset.range s, (2 : ℤ) ^ j) -
          (2 : ℤ) ^ n - 1
        = (2 : ℤ) ^ s * (2 : ℤ) ^ (n - s) - (2 : ℤ) ^ s +
            (∑ j ∈ Finset.range s, (2 : ℤ) ^ j) - (2 : ℤ) ^ n - 1 := by ring
      _ = (2 : ℤ) ^ n - (2 : ℤ) ^ s + ((2 : ℤ) ^ s - 1) - (2 : ℤ) ^ n - 1 := by
          rw [hpow]
          linarith
      _ = -2 := by ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Concrete instance of `erratum3_literalNodeToBitIdx_neg` at $n = 4, s = 2, v = 3, i_v = 0$. -/
theorem erratum3_literalNodeToBitIdx_fig2 : literalNodeToBitIdx 4 2 3 0 = -2 := by
  decide

/-- Repaired node-to-bit index formula $i_v + (2^s v + \sum_{j=0}^{s-1} 2^j) - (2^n - 1)$ over
$\mathbb{N}$. -/
def pftNodeToBitNat (n s v i_v : ℕ) : ℕ :=
  i_v + (2 ^ s * v + ∑ j ∈ Finset.range s, 2 ^ j) - (2 ^ n - 1)

theorem pftNodeToBitNat_def (n s v i_v : ℕ) :
    pftNodeToBitNat n s v i_v =
      i_v + (2 ^ s * v + ∑ j ∈ Finset.range s, 2 ^ j) - (2 ^ n - 1) := (rfl)

/-- Closed-form offset simplification of `pftNodeToBitNat`: for $s \le n$ and
$v \ge 2^{n-s} - 1$, `pftNodeToBitNat n s v i_v = i_v + 2 ^ s * (v - (2 ^ (n - s) - 1))`. -/
theorem pftNodeToBitNat_eq {n s v : ℕ} (hs : s ≤ n) (hv : 2 ^ (n - s) - 1 ≤ v) (i_v : ℕ) :
    pftNodeToBitNat n s v i_v = i_v + 2 ^ s * (v - (2 ^ (n - s) - 1)) := by
  rw [pftNodeToBitNat_def]
  have hgeom := sum_range_two_pow_add_one s
  have hpos_ns : 1 ≤ 2 ^ (n - s) := Nat.one_le_two_pow
  have hpos_n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow : 2 ^ s * 2 ^ (n - s) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hs]
  have hv_decomp : v = (2 ^ (n - s) - 1) + (v - (2 ^ (n - s) - 1)) := by omega
  have hbase : 2 ^ s * (2 ^ (n - s) - 1) + (∑ j ∈ Finset.range s, 2 ^ j) = 2 ^ n - 1 := by
    have hmul : 2 ^ s * (2 ^ (n - s) - 1) + 2 ^ s = 2 ^ n := by
      calc
        2 ^ s * (2 ^ (n - s) - 1) + 2 ^ s
          = 2 ^ s * ((2 ^ (n - s) - 1) + 1) := by ring
        _ = 2 ^ s * 2 ^ (n - s) := by rw [Nat.sub_add_cancel hpos_ns]
        _ = 2 ^ n := hpow
    omega
  have hmul_v : 2 ^ s * v =
      2 ^ s * (2 ^ (n - s) - 1) + 2 ^ s * (v - (2 ^ (n - s) - 1)) := by
    conv_lhs => rw [hv_decomp]
    ring
  omega

/-- Type of Polar Factor Tree node indices at layer $s$ of a block-length-$2^n$ tree:
$\mathbb{Z}_{2^{n-s}-1 : 2^{n-s+1}-1}$. -/
abbrev PftLayerNode (n s : ℕ) : Type :=
  {v : ℕ // 2 ^ (n - s) - 1 ≤ v ∧ v < 2 ^ (n - s + 1) - 1}

/-- Every valid node-local bit coordinate $(v, i_v)$ at layer $s \le n$ maps into
$\{0, \dots, 2^n - 1\}$. -/
theorem pftNodeToBitNat_lt_two_pow {n s : ℕ} (hs : s ≤ n) (v : PftLayerNode n s)
    (i_v : Fin (2 ^ s)) :
    pftNodeToBitNat n s v.1 i_v.1 < 2 ^ n := by
  rw [pftNodeToBitNat_eq hs v.2.1]
  have hpos : 1 ≤ 2 ^ (n - s) := Nat.one_le_two_pow
  have hv2 : v.1 < 2 * 2 ^ (n - s) - 1 := v.2.2.trans_eq (by rw [pow_succ'])
  have hv_lt : v.1 - (2 ^ (n - s) - 1) < 2 ^ (n - s) := by omega
  have hle : v.1 - (2 ^ (n - s) - 1) + 1 ≤ 2 ^ (n - s) := hv_lt
  calc
    i_v.1 + 2 ^ s * (v.1 - (2 ^ (n - s) - 1))
      < 2 ^ s + 2 ^ s * (v.1 - (2 ^ (n - s) - 1)) := by omega
    _ = 2 ^ s * (v.1 - (2 ^ (n - s) - 1) + 1) := by ring
    _ ≤ 2 ^ s * 2 ^ (n - s) := Nat.mul_le_mul_left (2 ^ s) hle
    _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hs]

/-- Global bit index $i(i_v) \in \mathrm{Fin}(2^n)$ associated with local coordinate
$i_v \in \mathrm{Fin}(2^s)$ of layer-$s$ PFT node $v$. -/
def pftNodeToBitIdx {n s : ℕ} (hs : s ≤ n) (v : PftLayerNode n s)
    (i_v : Fin (2 ^ s)) : Fin (2 ^ n) :=
  ⟨pftNodeToBitNat n s v.1 i_v.1, pftNodeToBitNat_lt_two_pow hs v i_v⟩

theorem pftNodeToBitIdx_def {n s : ℕ} (hs : s ≤ n) (v : PftLayerNode n s)
    (i_v : Fin (2 ^ s)) :
    pftNodeToBitIdx hs v i_v =
      ⟨pftNodeToBitNat n s v.1 i_v.1, pftNodeToBitNat_lt_two_pow hs v i_v⟩ := (rfl)

@[simp, grind =] theorem pftNodeToBitIdx_val {n s : ℕ} (hs : s ≤ n) (v : PftLayerNode n s)
    (i_v : Fin (2 ^ s)) :
    (pftNodeToBitIdx hs v i_v).1 = pftNodeToBitNat n s v.1 i_v.1 := (rfl)

/-- Exact bijection between node-local coordinates $(v, i_v) \in \mathrm{PftLayerNode}(n, s) \times
\mathrm{Fin}(2^s)$ at layer $s \le n$ and global bit indices $i \in \mathrm{Fin}(2^n)$. -/
def pftNodeBitEquiv {n s : ℕ} (hs : s ≤ n) : PftLayerNode n s × Fin (2 ^ s) ≃ Fin (2 ^ n) where
  toFun p := pftNodeToBitIdx hs p.1 p.2
  invFun i :=
    (⟨(2 ^ (n - s) - 1) + i.1 / 2 ^ s, by
        have hpos_ns : 1 ≤ 2 ^ (n - s) := Nat.one_le_two_pow
        have hi_lt : i.1 < 2 ^ s * 2 ^ (n - s) := by
          rw [← pow_add, Nat.add_sub_of_le hs]
          exact i.2
        have hdiv : i.1 / 2 ^ s < 2 ^ (n - s) := Nat.div_lt_of_lt_mul hi_lt
        refine ⟨Nat.le_add_right _ _, ?_⟩
        rw [pow_succ']
        omega⟩,
      ⟨i.1 % 2 ^ s, Nat.mod_lt i.1 (Nat.two_pow_pos s)⟩)
  left_inv := fun ⟨v, i_v⟩ ↦ by
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hval : (pftNodeToBitIdx hs v i_v).1 = i_v.1 + 2 ^ s * (v.1 - (2 ^ (n - s) - 1)) := by
      rw [pftNodeToBitIdx_val, pftNodeToBitNat_eq hs v.2.1]
    have hdiv : (i_v.1 + 2 ^ s * (v.1 - (2 ^ (n - s) - 1))) / 2 ^ s =
        v.1 - (2 ^ (n - s) - 1) := by
      rw [add_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt i_v.2, add_zero]
    have hmod : (i_v.1 + 2 ^ s * (v.1 - (2 ^ (n - s) - 1))) % 2 ^ s = i_v.1 := by
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i_v.2]
    ext
    · dsimp only
      rw [hval, hdiv, Nat.add_sub_of_le v.2.1]
    · dsimp only
      rw [hval, hmod]
  right_inv i := by
    ext
    dsimp only
    rw [pftNodeToBitIdx_val, pftNodeToBitNat_eq hs (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, add_comm]
    exact Nat.div_add_mod i.1 (2 ^ s)

@[simp] theorem pftNodeBitEquiv_apply {n s : ℕ} (hs : s ≤ n)
    (p : PftLayerNode n s × Fin (2 ^ s)) :
    pftNodeBitEquiv hs p = pftNodeToBitIdx hs p.1 p.2 := (rfl)

@[simp] theorem pftNodeBitEquiv_symm_fst_val {n s : ℕ} (hs : s ≤ n) (i : Fin (2 ^ n)) :
    ((pftNodeBitEquiv hs).symm i).1.1 = (2 ^ (n - s) - 1) + i.1 / 2 ^ s := (rfl)

@[simp] theorem pftNodeBitEquiv_symm_snd_val {n s : ℕ} (hs : s ≤ n) (i : Fin (2 ^ n)) :
    ((pftNodeBitEquiv hs).symm i).2.1 = i.1 % 2 ^ s := (rfl)

/-! ### 3. Node Constituent Codes, Path-Split Counts, and Node-Level Path Metric -/

/-- Node-local information index set $\mathcal{I}_v \subseteq \mathrm{Fin}(2^s)$ of a layer-$s$
PFT node $v$. -/
def nodeInfoSet {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) : Finset (Fin (2 ^ s)) :=
  Finset.univ.filter fun i_v ↦ pftNodeToBitIdx hs v i_v ∈ I

theorem nodeInfoSet_def {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) :
    nodeInfoSet hs I v = Finset.univ.filter fun i_v ↦ pftNodeToBitIdx hs v i_v ∈ I := (rfl)

@[simp, grind =] theorem mem_nodeInfoSet {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} {i_v : Fin (2 ^ s)} :
    i_v ∈ nodeInfoSet hs I v ↔ pftNodeToBitIdx hs v i_v ∈ I := by
  simp [nodeInfoSet_def]

/-- The number of information bits $\lvert\mathcal{I}_v\rvert$ in a layer-$s$ node is at most
$N_v = 2^s$. -/
theorem card_nodeInfoSet_le {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) :
    (nodeInfoSet hs I v).card ≤ 2 ^ s :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 ^ s))

/-- Predicate characterizing a Rate-0 PFT node ($\mathcal{I}_v = \emptyset$, all bits frozen). -/
def IsRate0Node {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n))) (v : PftLayerNode n s) : Prop :=
  nodeInfoSet hs I v = ∅

theorem isRate0Node_def {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) :
    IsRate0Node hs I v = (nodeInfoSet hs I v = ∅) := (rfl)

@[grind =] theorem isRate0Node_iff {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} :
    IsRate0Node hs I v ↔ nodeInfoSet hs I v = ∅ := Iff.rfl

/-- Predicate characterizing a repetition (REP) PFT node ($\mathcal{I}_v = \{2^s - 1\}$, all bits
frozen except the rightmost coordinate). -/
def IsRepNode {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n))) (v : PftLayerNode n s) : Prop :=
  nodeInfoSet hs I v = {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩}

theorem isRepNode_def {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) :
    IsRepNode hs I v =
      (nodeInfoSet hs I v = {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩}) := (rfl)

@[grind =] theorem isRepNode_iff {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} :
    IsRepNode hs I v ↔
      nodeInfoSet hs I v = {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩} := Iff.rfl

/-- Predicate characterizing a single-parity-check (SPC) PFT node at positive layer $s > 0$
($\mathcal{I}_v = \mathrm{univ} \setminus \{0\}$, all bits information except the leftmost
coordinate). -/
def IsSpcNode {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n))) (v : PftLayerNode n s) : Prop :=
  0 < s ∧ nodeInfoSet hs I v = Finset.univ.erase 0

theorem isSpcNode_def {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) :
    IsSpcNode hs I v = (0 < s ∧ nodeInfoSet hs I v = Finset.univ.erase 0) := (rfl)

@[grind =] theorem isSpcNode_iff {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} :
    IsSpcNode hs I v ↔ 0 < s ∧ nodeInfoSet hs I v = Finset.univ.erase 0 := Iff.rfl

/-- Predicate characterizing a Rate-1 PFT node ($\mathcal{I}_v = \mathrm{univ}$, all bits
information). -/
def IsRate1Node {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n))) (v : PftLayerNode n s) : Prop :=
  nodeInfoSet hs I v = Finset.univ

theorem isRate1Node_def {n s : ℕ} (hs : s ≤ n) (I : Finset (Fin (2 ^ n)))
    (v : PftLayerNode n s) :
    IsRate1Node hs I v = (nodeInfoSet hs I v = Finset.univ) := (rfl)

@[grind =] theorem isRate1Node_iff {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} :
    IsRate1Node hs I v ↔ nodeInfoSet hs I v = Finset.univ := Iff.rfl

/-- The constituent polar code of a Rate-0 node is the zero code $\bot$. -/
theorem polarCode_of_isRate0Node {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} (h : IsRate0Node hs I v) :
    polarCode s (nodeInfoSet hs I v) = ⊥ := by
  rw [h, polarCode_empty]

/-- The constituent polar code of a REP node equals `TauCeti.repetitionCode`. -/
theorem polarCode_of_isRepNode {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} (h : IsRepNode hs I v) :
    polarCode s (nodeInfoSet hs I v) = repetitionCode (ZMod 2) (Fin (2 ^ s)) := by
  rw [h, polarCode_singleton_last_eq_repetitionCode]

/-- The constituent polar code of an SPC node equals `TauCeti.singleParityCheckCode` and has
positive dimension $2^s - 1 \ge 1$. -/
theorem polarCode_of_isSpcNode {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} (h : IsSpcNode hs I v) :
    polarCode s (nodeInfoSet hs I v) = singleParityCheckCode (ZMod 2) (Fin (2 ^ s)) ∧
      Module.finrank (ZMod 2) (polarCode s (nodeInfoSet hs I v)) = 2 ^ s - 1 ∧
      0 < Module.finrank (ZMod 2) (polarCode s (nodeInfoSet hs I v)) := by
  have htwo : 2 ≤ 2 ^ s := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) h.1
  have hrank : Module.finrank (ZMod 2) (polarCode s (nodeInfoSet hs I v)) = 2 ^ s - 1 := by
    rw [finrank_polarCode, h.2, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
  exact ⟨by rw [h.2, polarCode_erase_zero_eq_singleParityCheckCode], hrank, by omega⟩

/-- The constituent polar code of a Rate-1 node is the full ambient space $\top$. -/
theorem polarCode_of_isRate1Node {n s : ℕ} {hs : s ≤ n} {I : Finset (Fin (2 ^ n))}
    {v : PftLayerNode n s} (h : IsRate1Node hs I v) :
    polarCode s (nodeInfoSet hs I v) = ⊤ := by
  rw [h, polarCode_univ]

/-- Number of path splits $P_{\mathrm{Rate\text{-}1}} = \min(L - 1, 2^s)$ required in a layer-$s$
Rate-1 node at list size $L$. -/
def rate1PathSplits (L s : ℕ) : ℕ := min (L - 1) (2 ^ s)

theorem rate1PathSplits_def (L s : ℕ) : rate1PathSplits L s = min (L - 1) (2 ^ s) := (rfl)

/-- Number of path splits $P_{\mathrm{SPC}} = \min(L, 2^s)$ required in a layer-$s$ SPC node at
list size $L$. -/
def spcPathSplits (L s : ℕ) : ℕ := min L (2 ^ s)

theorem spcPathSplits_def (L s : ℕ) : spcPathSplits L s = min L (2 ^ s) := (rfl)

/-- Rate-1 path splits never exceed SPC path splits, which never exceed node size $2^s$. -/
theorem rate1PathSplits_le_spcPathSplits_le_two_pow {L : ℕ} (hL : 1 ≤ L) (s : ℕ) :
    rate1PathSplits L s ≤ spcPathSplits L s ∧ spcPathSplits L s ≤ 2 ^ s := by
  rw [rate1PathSplits_def, spcPathSplits_def]
  omega

/-- Node-level LLR-based path-metric update accumulating $\lvert\alpha_{i_v}\rvert$ across all
coordinates $i_v \in \mathrm{Fin}(2^s)$ where $\beta_{i_v} \neq \mathrm{HD}(\alpha_{i_v})$. -/
noncomputable def nodePathMetricUpdate {s : ℕ} (pm : ℝ) (α : Fin (2 ^ s) → ℝ)
    (β : Fin (2 ^ s) → ZMod 2) : ℝ :=
  pm + ∑ i_v : Fin (2 ^ s), if β i_v ≠ hardDecision (α i_v) then |α i_v| else 0

theorem nodePathMetricUpdate_def {s : ℕ} (pm : ℝ) (α : Fin (2 ^ s) → ℝ)
    (β : Fin (2 ^ s) → ZMod 2) :
    nodePathMetricUpdate pm α β =
      pm + ∑ i_v : Fin (2 ^ s), if β i_v ≠ hardDecision (α i_v) then |α i_v| else 0 := (rfl)

private theorem foldl_sclPathMetricStep_eq_add_sum {ι : Type*} (l : List ι) (pm : ℝ)
    (α : ι → ℝ) (β : ι → ZMod 2) :
    l.foldl (fun acc i ↦ sclPathMetricStep acc (α i) (β i)) pm =
      pm + (l.map fun i ↦ if β i ≠ hardDecision (α i) then |α i| else 0).sum := by
  induction l generalizing pm with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    rw [sclPathMetricStep_def]
    split_ifs <;> ring

/-- Iterating the bit-level path-metric update `sclPathMetricStep` across `List.finRange (2 ^ s)`
equals the single-shot node-level path-metric update `nodePathMetricUpdate`. -/
theorem nodePathMetricUpdate_eq_foldl_sclPathMetricStep {s : ℕ} (pm : ℝ)
    (α : Fin (2 ^ s) → ℝ) (β : Fin (2 ^ s) → ZMod 2) :
    (List.finRange (2 ^ s)).foldl
        (fun acc i_v ↦ sclPathMetricStep acc (α i_v) (β i_v)) pm =
      nodePathMetricUpdate pm α β := by
  rw [foldl_sclPathMetricStep_eq_add_sum, nodePathMetricUpdate_def, Fin.sum_univ_def]

private theorem penalty_eq_half_abs_sub_signed (a : ℝ) (b : ZMod 2) :
    (if b ≠ hardDecision a then |a| else 0) =
      (1 / 2 : ℝ) * (|a| - (1 - 2 * (b.val : ℝ)) * a) := by
  rcases zmod_two_cases b with rfl | rfl <;> by_cases ha : 0 ≤ a
  · rw [hardDecision_of_nonneg ha, abs_of_nonneg ha]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, ZMod.val_zero, Nat.cast_zero]
    ring
  · have hneg : a < 0 := not_le.mp ha
    rw [hardDecision_of_neg hneg, abs_of_neg hneg]
    simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte, ZMod.val_zero, Nat.cast_zero]
    ring
  · rw [hardDecision_of_nonneg ha, abs_of_nonneg ha]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, ZMod.val_one, Nat.cast_one]
    ring
  · have hneg : a < 0 := not_le.mp ha
    rw [hardDecision_of_neg hneg, abs_of_neg hneg]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, ZMod.val_one, Nat.cast_one]
    ring

/-- Soft-correlation identity for the node-level path metric:
$$\mathrm{PM}^v_p = \mathrm{PM}^v_l + \frac{1}{2}\left(\sum_{i_v} \lvert\alpha_{i_v}\rvert -
  \sum_{i_v} (1 - 2\beta_{i_v})\,\alpha_{i_v}\right).$$ -/
theorem nodePathMetricUpdate_eq_softCorrelation {s : ℕ} (pm : ℝ)
    (α : Fin (2 ^ s) → ℝ) (β : Fin (2 ^ s) → ZMod 2) :
    nodePathMetricUpdate pm α β =
      pm + (1 / 2 : ℝ) *
        (∑ i_v : Fin (2 ^ s), |α i_v| -
          ∑ i_v : Fin (2 ^ s), (1 - 2 * ((β i_v).val : ℝ)) * α i_v) := by
  rw [nodePathMetricUpdate_def]
  simp_rw [penalty_eq_half_abs_sub_signed]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-! ### 4. FSSCL Dynamic-Frozen Kernels and Hardware Identities -/

/-- Information Bit Extraction (IBE) kernel computing $\hat{u}_{i_v} = (\beta G_{2^s})_{i_v}$ from
a node partial-sum vector $\beta \in \mathbb{F}_2^{2^s}$. -/
def ibeExtract {s : ℕ} (β : Fin (2 ^ s) → ZMod 2) (i_v : Fin (2 ^ s)) : ZMod 2 :=
  (β ᵥ* polarTransformMatrix s) i_v

theorem ibeExtract_def {s : ℕ} (β : Fin (2 ^ s) → ZMod 2) :
    ibeExtract β = β ᵥ* polarTransformMatrix s := (rfl)

@[simp, grind =] theorem ibeExtract_apply {s : ℕ} (β : Fin (2 ^ s) → ZMod 2)
    (i_v : Fin (2 ^ s)) :
    ibeExtract β i_v = (β ᵥ* polarTransformMatrix s) i_v := (rfl)

/-- Because $G_{2^s}$ is an involution over $\mathbb{F}_2$, applying `ibeExtract` to an encoded
partial sum $u_v G_{2^s}$ recovers $u_v$ exactly. -/
theorem ibeExtract_vecMul_polarTransformMatrix {s : ℕ}
    (u_v : Fin (2 ^ s) → ZMod 2) (i_v : Fin (2 ^ s)) :
    ibeExtract (u_v ᵥ* polarTransformMatrix s) i_v = u_v i_v := by
  rw [ibeExtract_apply, vecMul_polarTransformMatrix_vecMul]

/-- Multiplexer cascade origin-path back-tracking $o_r(l)$ through a chronological list of
intermediate sorter pointer maps from an information bit stage back to a dynamic frozen node. -/
def backtrackOriginPath {L : ℕ} (sorters : List (Fin L → Fin L)) (l : Fin L) : Fin L :=
  sorters.foldr (fun o acc ↦ o acc) l

theorem backtrackOriginPath_def {L : ℕ} (sorters : List (Fin L → Fin L)) (l : Fin L) :
    backtrackOriginPath sorters l = sorters.foldr (fun o acc ↦ o acc) l := (rfl)

@[simp] theorem backtrackOriginPath_nil {L : ℕ} (l : Fin L) :
    backtrackOriginPath [] l = l := (rfl)

@[simp] theorem backtrackOriginPath_cons {L : ℕ} (o : Fin L → Fin L)
    (sorters : List (Fin L → Fin L)) (l : Fin L) :
    backtrackOriginPath (o :: sorters) l = o (backtrackOriginPath sorters l) := (rfl)

@[simp] theorem backtrackOriginPath_append {L : ℕ} (s₁ s₂ : List (Fin L → Fin L)) (l : Fin L) :
    backtrackOriginPath (s₁ ++ s₂) l = backtrackOriginPath s₁ (backtrackOriginPath s₂ l) :=
  List.foldr_append

/-- Dynamic frozen bit recovery (DR) vector $\delta^v_l \in \mathbb{F}_2^{2^s}$ for row-merged
polar codes at node $v$ and path $l$. -/
def dynamicFrozenVector {n s L : ℕ} (hs : s ≤ n)
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) (i_v : Fin (2 ^ s)) : ZMod 2 :=
  ∑ p ∈ R.filter (fun p ↦ p.2 = pftNodeToBitIdx hs v i_v), uHat (origin p.1 l) p.1

theorem dynamicFrozenVector_def {n s L : ℕ} (hs : s ≤ n)
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) :
    dynamicFrozenVector hs R uHat origin v l = fun i_v ↦
      ∑ p ∈ R.filter (fun p ↦ p.2 = pftNodeToBitIdx hs v i_v), uHat (origin p.1 l) p.1 := (rfl)

@[simp, grind =] theorem dynamicFrozenVector_apply {n s L : ℕ} (hs : s ≤ n)
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) (i_v : Fin (2 ^ s)) :
    dynamicFrozenVector hs R uHat origin v l i_v =
      ∑ p ∈ R.filter (fun p ↦ p.2 = pftNodeToBitIdx hs v i_v), uHat (origin p.1 l) p.1 := (rfl)

/-- Under `DisjointFrozenTargets R`, if $(r, i(i_v)) \in \mathcal{R}$ then
$\delta^v_{l, i_v} = \hat{u}_{o_r(l), r}$. -/
theorem dynamicFrozenVector_of_mem {n s L : ℕ} (hs : s ≤ n)
    {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))} (hdisj : DisjointFrozenTargets R)
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) (i_v : Fin (2 ^ s))
    {r : Fin (2 ^ n)} (hr : (r, pftNodeToBitIdx hs v i_v) ∈ R) :
    dynamicFrozenVector hs R uHat origin v l i_v = uHat (origin r l) r := by
  rw [disjointFrozenTargets_iff] at hdisj
  rw [dynamicFrozenVector_apply]
  have hsing : R.filter (fun p ↦ p.2 = pftNodeToBitIdx hs v i_v) =
      {(r, pftNodeToBitIdx hs v i_v)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hpR, hp2⟩ ↦ Prod.ext (hdisj p hpR _ hr hp2) hp2, ?_⟩
    rintro rfl
    exact ⟨hr, rfl⟩
  rw [hsing, Finset.sum_singleton]

/-- Whenever no row-merge pair targets $i(i_v)$, $\delta^v_{l, i_v} = 0$. -/
theorem dynamicFrozenVector_of_forall_notMem {n s L : ℕ} (hs : s ≤ n)
    (R : Finset (Fin (2 ^ n) × Fin (2 ^ n)))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) (i_v : Fin (2 ^ s))
    (hnot : ∀ r : Fin (2 ^ n), (r, pftNodeToBitIdx hs v i_v) ∉ R) :
    dynamicFrozenVector hs R uHat origin v l i_v = 0 := by
  rw [dynamicFrozenVector_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hp' : (p.1, pftNodeToBitIdx hs v i_v) ∈ R := by
    rw [← hp.2]
    exact hp.1
  exact (hnot p.1 hp').elim

/-- Under `ValidRowMerges I R`, `dynamicFrozenVector` vanishes on every node-local information
coordinate $i_v \in \mathcal{I}_v$. -/
theorem dynamicFrozenVector_eq_zero_of_mem_nodeInfoSet {n s L : ℕ} (hs : s ≤ n)
    {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hR : ValidRowMerges I R)
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) {i_v : Fin (2 ^ s)}
    (hi : i_v ∈ nodeInfoSet hs I v) :
    dynamicFrozenVector hs R uHat origin v l i_v = 0 := by
  rw [validRowMerges_iff] at hR
  exact dynamicFrozenVector_of_forall_notMem hs R uHat origin v l i_v fun r hr ↦
    (hR _ hr).2.1 (mem_nodeInfoSet.mp hi)

/-- General PTPC dynamic frozen vector $\delta^v_l \in \mathbb{F}_2^{2^s}$ summing causal
pre-transformation contributions $\sum_{r \in \mathcal{I},\, r < d} \hat{u}_{o_r(l), r} T_{r, d}$
at frozen coordinates $d = i(i_v) \notin \mathcal{I}$ and vanishing on $\mathcal{I}_v$. -/
def ptpcDynamicFrozenVector {n s L : ℕ} (hs : s ≤ n)
    (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) (i_v : Fin (2 ^ s)) : ZMod 2 :=
  let d := pftNodeToBitIdx hs v i_v
  if d ∈ I then 0 else ∑ r ∈ I.filter (· < d), uHat (origin r l) r * T r d

theorem ptpcDynamicFrozenVector_def {n s L : ℕ} (hs : s ≤ n)
    (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) :
    ptpcDynamicFrozenVector hs I T uHat origin v l = fun i_v ↦
      let d := pftNodeToBitIdx hs v i_v
      if d ∈ I then 0 else ∑ r ∈ I.filter (· < d), uHat (origin r l) r * T r d := (rfl)

@[simp, grind =] theorem ptpcDynamicFrozenVector_apply {n s L : ℕ} (hs : s ≤ n)
    (I : Finset (Fin (2 ^ n)))
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) (i_v : Fin (2 ^ s)) :
    ptpcDynamicFrozenVector hs I T uHat origin v l i_v =
      if pftNodeToBitIdx hs v i_v ∈ I then 0
      else ∑ r ∈ I.filter (· < pftNodeToBitIdx hs v i_v),
        uHat (origin r l) r * T r (pftNodeToBitIdx hs v i_v) := (rfl)

/-- Specializing `ptpcDynamicFrozenVector` to `rowMergeMatrix I R` under `ValidRowMerges I R`
recovers `dynamicFrozenVector` identically. -/
theorem ptpcDynamicFrozenVector_rowMergeMatrix {n s L : ℕ} (hs : s ≤ n)
    {I : Finset (Fin (2 ^ n))} {R : Finset (Fin (2 ^ n) × Fin (2 ^ n))}
    (hR : ValidRowMerges I R)
    (uHat : Fin L → Fin (2 ^ n) → ZMod 2)
    (origin : Fin (2 ^ n) → Fin L → Fin L)
    (v : PftLayerNode n s) (l : Fin L) :
    ptpcDynamicFrozenVector hs I (rowMergeMatrix I R) uHat origin v l =
      dynamicFrozenVector hs R uHat origin v l := by
  rw [validRowMerges_iff] at hR
  ext i_v
  rw [ptpcDynamicFrozenVector_apply, dynamicFrozenVector_apply]
  set d := pftNodeToBitIdx hs v i_v
  split_ifs with hd
  · symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hpR := hR p hp.1
    rw [hp.2] at hpR
    exact (hpR.2.1 hd).elim
  · have hterm : ∀ r ∈ I.filter (· < d),
        uHat (origin r l) r * rowMergeMatrix I R r d =
          if (r, d) ∈ R then uHat (origin r l) r else 0 := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      rw [rowMergeMatrix_apply]
      have hne : r ≠ d := hr.2.ne
      simp only [hne, and_false, false_or]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ (r, d)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.2, True.intro⟩
    · intro r₁ _ r₂ _ heq
      exact (Prod.mk.inj heq).1
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hpR := hR p hp.1
      have hp_eq : (p.1, d) = p := Prod.ext rfl hp.2.symm
      refine ⟨p.1, ?_, hp_eq⟩
      simp only [Finset.mem_filter]
      have hlt : p.1 < d := by rw [← hp.2]; exact hpR.2.2
      have hmem : (p.1, d) ∈ R := by rw [hp_eq]; exact hp.1
      exact ⟨⟨hpR.1, hlt⟩, hmem⟩
    · intro r _; rfl

/-- Dynamic frozen partial-sum vector $\chi^v_l = \delta^v_l G_{2^s} \in \mathbb{F}_2^{2^s}$. -/
def dynamicFrozenPartialSum {s : ℕ} (δ : Fin (2 ^ s) → ZMod 2) : Fin (2 ^ s) → ZMod 2 :=
  δ ᵥ* polarTransformMatrix s

theorem dynamicFrozenPartialSum_def {s : ℕ} (δ : Fin (2 ^ s) → ZMod 2) :
    dynamicFrozenPartialSum δ = δ ᵥ* polarTransformMatrix s := (rfl)

@[simp, grind =] theorem dynamicFrozenPartialSum_apply {s : ℕ} (δ : Fin (2 ^ s) → ZMod 2)
    (j : Fin (2 ^ s)) :
    dynamicFrozenPartialSum δ j = (δ ᵥ* polarTransformMatrix s) j := (rfl)

@[simp] theorem dynamicFrozenPartialSum_zero (s : ℕ) :
    dynamicFrozenPartialSum (0 : Fin (2 ^ s) → ZMod 2) = 0 :=
  zero_vecMul _

/-- **Constituent Affine Coset Theorem**: a partial sum $\beta \in \mathbb{F}_2^{2^s}$ equals
$u_v G_{2^s}$ for some message vector $u_v$ matching $\delta$ on all frozen coordinates
$i_v \notin \mathcal{I}_v$ if and only if $\beta - \chi \in \mathcal{P}(s, \mathcal{I}_v)$, where
$\chi = \delta G_{2^s}$. -/
theorem constituentAffineCoset_iff {s : ℕ} (Iv : Finset (Fin (2 ^ s)))
    (δ β : Fin (2 ^ s) → ZMod 2) :
    (∃ u_v : Fin (2 ^ s) → ZMod 2,
      (∀ i_v ∉ Iv, u_v i_v = δ i_v) ∧ u_v ᵥ* polarTransformMatrix s = β) ↔
      β - dynamicFrozenPartialSum δ ∈ polarCode s Iv := by
  rw [mem_polarCode_iff_exists_vecMul, dynamicFrozenPartialSum_def]
  constructor
  · rintro ⟨u_v, huv, rfl⟩
    refine ⟨u_v - δ, fun i_v hi ↦ by rw [Pi.sub_apply, huv i_v hi, sub_self], ?_⟩
    exact sub_vecMul (polarTransformMatrix s) u_v δ
  · rintro ⟨w, hw, hw_eq⟩
    refine ⟨δ + w, fun i_v hi ↦ by rw [Pi.add_apply, hw i_v hi, add_zero], ?_⟩
    rw [add_vecMul, hw_eq, add_sub_cancel]

/-- Coset-addition restatement of `constituentAffineCoset_iff`: when $\delta$ vanishes on
$\mathcal{I}_v$, valid dynamic-frozen partial sums form the affine coset
$\{\chi + c \mid c \in \mathcal{P}(s, \mathcal{I}_v)\}$ and leave `ibeExtract` invariant on
$\mathcal{I}_v$. -/
theorem constituentAffineCoset_exists_add_iff {s : ℕ} {Iv : Finset (Fin (2 ^ s))}
    {δ : Fin (2 ^ s) → ZMod 2} (hδ : ∀ i_v ∈ Iv, δ i_v = 0) (β : Fin (2 ^ s) → ZMod 2) :
    (∃ u_v : Fin (2 ^ s) → ZMod 2,
      (∀ i_v ∉ Iv, u_v i_v = δ i_v) ∧ u_v ᵥ* polarTransformMatrix s = β ∧
        ∀ i_v ∈ Iv, ibeExtract β i_v = ibeExtract (β - dynamicFrozenPartialSum δ) i_v) ↔
      ∃ c ∈ polarCode s Iv, β = dynamicFrozenPartialSum δ + c := by
  have hibe : ∀ i_v ∈ Iv, ibeExtract β i_v = ibeExtract (β - dynamicFrozenPartialSum δ) i_v := by
    intro i_v hi
    rw [ibeExtract_apply, ibeExtract_apply, dynamicFrozenPartialSum_def,
      sub_vecMul (polarTransformMatrix s), Pi.sub_apply, vecMul_polarTransformMatrix_vecMul,
      hδ i_v hi, sub_zero]
  constructor
  · rintro ⟨u_v, huv, hmul, _⟩
    have hmem := (constituentAffineCoset_iff Iv δ β).mp ⟨u_v, huv, hmul⟩
    exact ⟨β - dynamicFrozenPartialSum δ, hmem, (add_sub_cancel _ _).symm⟩
  · rintro ⟨c, hc, rfl⟩
    have hc' : (dynamicFrozenPartialSum δ + c) - dynamicFrozenPartialSum δ ∈ polarCode s Iv := by
      rwa [add_sub_cancel_left]
    obtain ⟨u_v, huv, hmul⟩ :=
      (constituentAffineCoset_iff Iv δ (dynamicFrozenPartialSum δ + c)).mpr hc'
    exact ⟨u_v, huv, hmul, hibe⟩

/-- Rate-0 dynamic-frozen node decoder returning $\beta^v_l = \chi^v_l$. -/
def rate0DynFrozenDecode {s : ℕ} (χ : Fin (2 ^ s) → ZMod 2) : Fin (2 ^ s) → ZMod 2 := χ

theorem rate0DynFrozenDecode_def {s : ℕ} (χ : Fin (2 ^ s) → ZMod 2) :
    rate0DynFrozenDecode χ = χ := (rfl)

@[simp, grind =] theorem rate0DynFrozenDecode_apply {s : ℕ} (χ : Fin (2 ^ s) → ZMod 2)
    (i : Fin (2 ^ s)) :
    rate0DynFrozenDecode χ i = χ i := (rfl)

/-- For $\mathcal{I}_v = \emptyset$, the dynamic-frozen affine coset is the singleton
`{rate0DynFrozenDecode (dynamicFrozenPartialSum δ)}`, and reduces to `0` when $\delta = 0$. -/
theorem rate0DynFrozen_coset_eq_singleton {s : ℕ} (δ : Fin (2 ^ s) → ZMod 2) :
    {β : Fin (2 ^ s) → ZMod 2 |
      ∃ c ∈ polarCode s ∅, β = dynamicFrozenPartialSum δ + c} =
      {rate0DynFrozenDecode (dynamicFrozenPartialSum δ)} ∧
      rate0DynFrozenDecode (dynamicFrozenPartialSum (0 : Fin (2 ^ s) → ZMod 2)) = 0 := by
  refine ⟨?_, by simp [rate0DynFrozenDecode_def]⟩
  ext β
  simp only [Set.mem_ofPred_eq, polarCode_empty, Submodule.mem_bot, exists_eq_left, add_zero,
    Set.mem_singleton_iff, rate0DynFrozenDecode_def]

/-- Signed decision LLR $\sum_{j=0}^{2^s - 1} \alpha_j (-1)^{\chi_j}$ of the single information
bit in a dynamic-frozen REP node. -/
noncomputable def repDecisionLlr {s : ℕ} (α : Fin (2 ^ s) → ℝ)
    (χ : Fin (2 ^ s) → ZMod 2) : ℝ :=
  ∑ j : Fin (2 ^ s), α j * (-1 : ℝ) ^ (χ j).val

theorem repDecisionLlr_def {s : ℕ} (α : Fin (2 ^ s) → ℝ) (χ : Fin (2 ^ s) → ZMod 2) :
    repDecisionLlr α χ = ∑ j : Fin (2 ^ s), α j * (-1 : ℝ) ^ (χ j).val := (rfl)

/-- Primary candidate partial sum $\beta^v_{l, i} = \mathrm{HD}(\sum_j \alpha_j (-1)^{\chi_j}) +
\chi_i$ of a dynamic-frozen REP node. -/
noncomputable def repDynFrozenPrimary {s : ℕ} (α : Fin (2 ^ s) → ℝ)
    (χ : Fin (2 ^ s) → ZMod 2) (i : Fin (2 ^ s)) : ZMod 2 :=
  hardDecision (repDecisionLlr α χ) + χ i

theorem repDynFrozenPrimary_def {s : ℕ} (α : Fin (2 ^ s) → ℝ) (χ : Fin (2 ^ s) → ZMod 2) :
    repDynFrozenPrimary α χ = fun i ↦ hardDecision (repDecisionLlr α χ) + χ i := (rfl)

@[simp, grind =] theorem repDynFrozenPrimary_apply {s : ℕ} (α : Fin (2 ^ s) → ℝ)
    (χ : Fin (2 ^ s) → ZMod 2) (i : Fin (2 ^ s)) :
    repDynFrozenPrimary α χ i = hardDecision (repDecisionLlr α χ) + χ i := (rfl)

/-- Secondary path-split candidate partial sum $\beta^v_{l + L, i} = \beta^v_{l, i} + 1$ of a
dynamic-frozen REP node. -/
noncomputable def repDynFrozenSecondary {s : ℕ} (α : Fin (2 ^ s) → ℝ)
    (χ : Fin (2 ^ s) → ZMod 2) (i : Fin (2 ^ s)) : ZMod 2 :=
  repDynFrozenPrimary α χ i + 1

theorem repDynFrozenSecondary_def {s : ℕ} (α : Fin (2 ^ s) → ℝ) (χ : Fin (2 ^ s) → ZMod 2) :
    repDynFrozenSecondary α χ = fun i ↦ repDynFrozenPrimary α χ i + 1 := (rfl)

@[simp, grind =] theorem repDynFrozenSecondary_apply {s : ℕ} (α : Fin (2 ^ s) → ℝ)
    (χ : Fin (2 ^ s) → ZMod 2) (i : Fin (2 ^ s)) :
    repDynFrozenSecondary α χ i = repDynFrozenPrimary α χ i + 1 := (rfl)

/-- **REP Dynamic-Frozen Coset Enumeration**: the affine coset
$\{\chi + c \mid c \in \mathcal{P}(s, \{2^s - 1\})\}$ consists of the two candidates
`repDynFrozenPrimary α χ` and `repDynFrozenSecondary α χ`. -/
theorem repDynFrozen_coset_eq_pair {s : ℕ} (α : Fin (2 ^ s) → ℝ)
    (χ : Fin (2 ^ s) → ZMod 2) :
    {β : Fin (2 ^ s) → ZMod 2 |
      ∃ c ∈ polarCode s {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩},
        β = χ + c} =
      {repDynFrozenPrimary α χ, repDynFrozenSecondary α χ} := by
  ext β
  simp only [Set.mem_ofPred_eq, polarCode_singleton_last_eq_repetitionCode, mem_repetitionCode,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  set b := hardDecision (repDecisionLlr α χ)
  constructor
  · rintro ⟨c, ⟨a, rfl⟩, rfl⟩
    rcases zmod_two_cases (a + b) with hab | hab
    · left
      ext i
      rw [Pi.add_apply, Function.const_apply, repDynFrozenPrimary_apply,
        zmod_two_eq_of_add_eq_zero hab]
      ring
    · right
      ext i
      rw [Pi.add_apply, Function.const_apply, repDynFrozenSecondary_apply,
        repDynFrozenPrimary_apply, zmod_two_eq_add_one_of_add_eq_one hab]
      ring
  · rintro (rfl | rfl)
    · refine ⟨Function.const _ b, ⟨b, rfl⟩, ?_⟩
      ext i
      rw [repDynFrozenPrimary_apply, Pi.add_apply, Function.const_apply]
      ring
    · refine ⟨Function.const _ (b + 1), ⟨b + 1, rfl⟩, ?_⟩
      ext i
      rw [repDynFrozenSecondary_apply, repDynFrozenPrimary_apply, Pi.add_apply,
        Function.const_apply]
      ring

private theorem zmod_two_sign_add_pow (b x : ZMod 2) :
    (1 - 2 * ((b + x).val : ℝ)) = (1 - 2 * (b.val : ℝ)) * (-1 : ℝ) ^ x.val := by
  rcases zmod_two_cases b with rfl | rfl <;> rcases zmod_two_cases x with rfl | rfl <;>
    simp only [zero_add, add_zero, CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one,
      Nat.cast_zero, Nat.cast_one, pow_zero, pow_one] <;> ring

private theorem zmod_two_sign_hardDecision_mul (x : ℝ) :
    (1 - 2 * ((hardDecision x).val : ℝ)) * x = |x| := by
  by_cases hx : 0 ≤ x
  · rw [hardDecision_of_nonneg hx, abs_of_nonneg hx]
    simp
  · have hneg : x < 0 := not_le.mp hx
    rw [hardDecision_of_neg hneg, abs_of_neg hneg]
    simp only [ZMod.val_one, Nat.cast_one]
    ring

private theorem zmod_two_sign_add_one (b : ZMod 2) :
    (1 - 2 * ((b + 1).val : ℝ)) = -(1 - 2 * (b.val : ℝ)) := by
  rcases zmod_two_cases b with rfl | rfl <;>
    simp only [zero_add, CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one,
      Nat.cast_zero, Nat.cast_one] <;> ring

/-- Exact path-metric gap between the secondary and primary dynamic-frozen REP candidates:
$\mathrm{PM}(\beta^v_{l+L}) - \mathrm{PM}(\beta^v_l) = \lvert\sum_j \alpha_j (-1)^{\chi_j}\rvert$.
-/
theorem nodePathMetricUpdate_repDynFrozenSecondary_sub_primary {s : ℕ} (pm : ℝ)
    (α : Fin (2 ^ s) → ℝ) (χ : Fin (2 ^ s) → ZMod 2) :
    nodePathMetricUpdate pm α (repDynFrozenSecondary α χ) -
      nodePathMetricUpdate pm α (repDynFrozenPrimary α χ) =
      |repDecisionLlr α χ| := by
  rw [nodePathMetricUpdate_eq_softCorrelation pm α (repDynFrozenSecondary α χ),
    nodePathMetricUpdate_eq_softCorrelation pm α (repDynFrozenPrimary α χ)]
  set b := hardDecision (repDecisionLlr α χ)
  have hprim : ∑ j : Fin (2 ^ s), (1 - 2 * ((repDynFrozenPrimary α χ j).val : ℝ)) * α j =
      |repDecisionLlr α χ| := by
    calc
      ∑ j : Fin (2 ^ s), (1 - 2 * ((b + χ j).val : ℝ)) * α j
        = ∑ j : Fin (2 ^ s), (1 - 2 * (b.val : ℝ)) * (α j * (-1 : ℝ) ^ (χ j).val) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [zmod_two_sign_add_pow]; ring
      _ = (1 - 2 * (b.val : ℝ)) * repDecisionLlr α χ := by
          rw [← Finset.mul_sum, repDecisionLlr_def]
      _ = |repDecisionLlr α χ| := zmod_two_sign_hardDecision_mul (repDecisionLlr α χ)
  have hsec : ∑ j : Fin (2 ^ s), (1 - 2 * ((repDynFrozenSecondary α χ j).val : ℝ)) * α j =
      -|repDecisionLlr α χ| := by
    calc
      ∑ j : Fin (2 ^ s), (1 - 2 * ((b + χ j + 1).val : ℝ)) * α j
        = ∑ j : Fin (2 ^ s), -((1 - 2 * ((repDynFrozenPrimary α χ j).val : ℝ)) * α j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [repDynFrozenPrimary_apply, zmod_two_sign_add_one]; ring
      _ = -(∑ j : Fin (2 ^ s), (1 - 2 * ((repDynFrozenPrimary α χ j).val : ℝ)) * α j) := by
          rw [Finset.sum_neg_distrib]
      _ = -|repDecisionLlr α χ| := by rw [hprim]
  linarith

/-- `repDynFrozenPrimary α χ` has path metric no larger than `repDynFrozenSecondary α χ`. -/
theorem nodePathMetricUpdate_repDynFrozenPrimary_le_secondary {s : ℕ} (pm : ℝ)
    (α : Fin (2 ^ s) → ℝ) (χ : Fin (2 ^ s) → ZMod 2) :
    nodePathMetricUpdate pm α (repDynFrozenPrimary α χ) ≤
      nodePathMetricUpdate pm α (repDynFrozenSecondary α χ) := by
  have hgap := nodePathMetricUpdate_repDynFrozenSecondary_sub_primary pm α χ
  have hnonneg : 0 ≤ |repDecisionLlr α χ| := abs_nonneg _
  linarith

/-- **REP Dynamic-Frozen ML Optimality**: `repDynFrozenPrimary α χ` minimizes
`nodePathMetricUpdate pm α` over the entire dynamic-frozen REP coset. -/
theorem nodePathMetricUpdate_repDynFrozenPrimary_le_of_mem_coset {s : ℕ} (pm : ℝ)
    (α : Fin (2 ^ s) → ℝ) (χ β : Fin (2 ^ s) → ZMod 2)
    (hβ : ∃ c ∈ polarCode s {⟨2 ^ s - 1, Nat.sub_lt (Nat.two_pow_pos s) Nat.one_pos⟩},
      β = χ + c) :
    nodePathMetricUpdate pm α (repDynFrozenPrimary α χ) ≤ nodePathMetricUpdate pm α β := by
  have hmem : β ∈ ({repDynFrozenPrimary α χ, repDynFrozenSecondary α χ} :
      Set (Fin (2 ^ s) → ZMod 2)) := by
    rw [← repDynFrozen_coset_eq_pair α χ]
    exact hβ
  rcases hmem with rfl | rfl
  · exact le_rfl
  · exact nodePathMetricUpdate_repDynFrozenPrimary_le_secondary pm α χ

/-- Dynamic-frozen parity check $\gamma^v_l = (\bigoplus_{i=0}^{2^s - 1} \mathrm{HD}(\alpha_i))
\oplus u_d$ of a dynamic-frozen SPC node. -/
noncomputable def spcDynFrozenParity {s : ℕ} (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2) : ZMod 2 :=
  (∑ i : Fin (2 ^ s), hardDecision (α i)) + u_d

theorem spcDynFrozenParity_def {s : ℕ} (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2) :
    spcDynFrozenParity α u_d = (∑ i : Fin (2 ^ s), hardDecision (α i)) + u_d := (rfl)

/-- **Hardware $\chi$-Elimination for SPC Nodes**: when only coordinate $0$ is frozen to $u_d$
($\delta = e_0 u_d$), encoding $\delta$ by $G_{2^s}$ leaves $\delta$ unchanged:
$\chi = \delta G_{2^s} = e_0 u_d$. -/
theorem dynamicFrozenPartialSum_single_zero {s : ℕ} (u_d : ZMod 2) :
    dynamicFrozenPartialSum (Pi.single (0 : Fin (2 ^ s)) u_d) = Pi.single 0 u_d := by
  ext j
  rw [dynamicFrozenPartialSum_apply]
  simp only [vecMul, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ s))]
  · have hrow := congrFun (polarTransformRow_zero s) j
    rw [polarTransformRow_apply] at hrow
    rw [Pi.single_eq_same, hrow]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ 0)).elim

/-- **SPC Dynamic-Frozen Parity Coset Theorem**: for $\delta = e_0 u_d$, a vector
$\beta \in \mathbb{F}_2^{2^s}$ belongs to the dynamic-frozen SPC coset
$\{\chi + c \mid c \in \mathcal{P}(s, \mathrm{univ} \setminus \{0\})\}$ if and only if its
coordinate parity satisfies $\sum_{j=0}^{2^s - 1} \beta_j = u_d$. -/
theorem mem_spcDynFrozenCoset_iff_sum_eq {s : ℕ} (u_d : ZMod 2)
    (β : Fin (2 ^ s) → ZMod 2) :
    (∃ c ∈ polarCode s (Finset.univ.erase 0),
      β = dynamicFrozenPartialSum (Pi.single (0 : Fin (2 ^ s)) u_d) + c) ↔
      ∑ j : Fin (2 ^ s), β j = u_d := by
  simp only [polarCode_erase_zero_eq_singleParityCheckCode, mem_singleParityCheckCode]
  have hsum_chi :
      ∑ j : Fin (2 ^ s), dynamicFrozenPartialSum (Pi.single (0 : Fin (2 ^ s)) u_d) j = u_d := by
    rw [dynamicFrozenPartialSum_def, sum_vecMul_polarTransformMatrix, Pi.single_eq_same]
  constructor
  · rintro ⟨c, hc, rfl⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsum_chi, hc, add_zero]
  · intro hsum
    refine ⟨β - dynamicFrozenPartialSum (Pi.single 0 u_d), ?_, (add_sub_cancel _ _).symm⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, hsum_chi, sub_self]

/-- Coordinate $i^* \in \mathrm{Fin}(2^s)$ minimizing reliability $\lvert\alpha_i\rvert$ in
Wagner dynamic-frozen SPC decoding. -/
noncomputable def spcLeastReliableIdx {s : ℕ} (α : Fin (2 ^ s) → ℝ) : Fin (2 ^ s) :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun i : Fin (2 ^ s) ↦ |α i|) Finset.univ_nonempty)

/-- `spcLeastReliableIdx α` attains the minimum magnitude $\lvert\alpha_{i^*}\rvert \le
\lvert\alpha_j\rvert$ over all coordinates $j \in \mathrm{Fin}(2^s)$. -/
theorem abs_spcLeastReliableIdx_le {s : ℕ} (α : Fin (2 ^ s) → ℝ) (j : Fin (2 ^ s)) :
    |α (spcLeastReliableIdx α)| ≤ |α j| :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun i : Fin (2 ^ s) ↦ |α i|) Finset.univ_nonempty)).2
    j (Finset.mem_univ j)

/-- Wagner maximum-likelihood dynamic-frozen SPC node decoder: returns `hardDecision ∘ α` when
`spcDynFrozenParity α u_d = 0`, and flips the least reliable coordinate `spcLeastReliableIdx α`
when `spcDynFrozenParity α u_d ≠ 0`. -/
noncomputable def spcDynFrozenDecode {s : ℕ} (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2)
    (j : Fin (2 ^ s)) : ZMod 2 :=
  if spcDynFrozenParity α u_d = 0 then hardDecision (α j)
  else hardDecision (α j) + if j = spcLeastReliableIdx α then 1 else 0

theorem spcDynFrozenDecode_def {s : ℕ} (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2) :
    spcDynFrozenDecode α u_d = fun j ↦
      if spcDynFrozenParity α u_d = 0 then hardDecision (α j)
      else hardDecision (α j) + if j = spcLeastReliableIdx α then 1 else 0 := (rfl)

@[simp, grind =] theorem spcDynFrozenDecode_apply {s : ℕ} (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2)
    (j : Fin (2 ^ s)) :
    spcDynFrozenDecode α u_d j =
      if spcDynFrozenParity α u_d = 0 then hardDecision (α j)
      else hardDecision (α j) + if j = spcLeastReliableIdx α then 1 else 0 := (rfl)

/-- `spcDynFrozenDecode α u_d` always satisfies the dynamic-frozen parity constraint
$\sum_j \beta_j = u_d$ (and hence belongs to the dynamic-frozen SPC coset). -/
theorem sum_spcDynFrozenDecode {s : ℕ} (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2) :
    ∑ j : Fin (2 ^ s), spcDynFrozenDecode α u_d j = u_d := by
  by_cases hpar : spcDynFrozenParity α u_d = 0
  · simp only [spcDynFrozenDecode_apply, hpar, ↓reduceIte]
    rw [spcDynFrozenParity_def] at hpar
    exact zmod_two_eq_of_add_eq_zero hpar
  · simp only [spcDynFrozenDecode_apply, hpar, ↓reduceIte, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    have hpar1 : spcDynFrozenParity α u_d = 1 :=
      (zmod_two_cases _).resolve_left hpar
    rw [spcDynFrozenParity_def] at hpar1
    rw [zmod_two_eq_add_one_of_add_eq_one hpar1]
    calc
      (u_d + 1) + 1 = u_d + (1 + 1) := by ring
      _ = u_d + 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide]
      _ = u_d := add_zero u_d

/-- **Wagner Global ML Coset Optimality for Dynamic-Frozen SPC Nodes**: for every vector
$\beta \in \mathbb{F}_2^{2^s}$ satisfying the parity constraint $\sum_j \beta_j = u_d$,
`spcDynFrozenDecode α u_d` achieves minimum `nodePathMetricUpdate pm α`. -/
theorem nodePathMetricUpdate_spcDynFrozenDecode_le {s : ℕ} (pm : ℝ)
    (α : Fin (2 ^ s) → ℝ) (u_d : ZMod 2) {β : Fin (2 ^ s) → ZMod 2}
    (hβ : ∑ j : Fin (2 ^ s), β j = u_d) :
    nodePathMetricUpdate pm α (spcDynFrozenDecode α u_d) ≤ nodePathMetricUpdate pm α β := by
  classical
  let f : Fin (2 ^ s) → ℝ := fun i_v ↦ if β i_v ≠ hardDecision (α i_v) then |α i_v| else 0
  have hf_nonneg : ∀ i_v ∈ (Finset.univ : Finset (Fin (2 ^ s))), 0 ≤ f i_v :=
    fun i_v _ ↦ by dsimp [f]; split_ifs <;> positivity
  by_cases hpar : spcDynFrozenParity α u_d = 0
  · have hzero : nodePathMetricUpdate pm α (spcDynFrozenDecode α u_d) = pm := by
      rw [nodePathMetricUpdate_def]
      simp [spcDynFrozenDecode_apply, hpar]
    rw [hzero, nodePathMetricUpdate_def]
    have hsum_nonneg : 0 ≤ ∑ i_v : Fin (2 ^ s), f i_v := Finset.sum_nonneg hf_nonneg
    dsimp [f] at hsum_nonneg
    linarith
  · have hdec :
        nodePathMetricUpdate pm α (spcDynFrozenDecode α u_d) =
          pm + |α (spcLeastReliableIdx α)| := by
      rw [nodePathMetricUpdate_def]
      congr 1
      rw [Finset.sum_eq_single (spcLeastReliableIdx α)]
      · have hne : hardDecision (α (spcLeastReliableIdx α)) + 1 ≠
            hardDecision (α (spcLeastReliableIdx α)) := by
          rcases zmod_two_cases (hardDecision (α (spcLeastReliableIdx α))) with h0 | h0 <;>
            rw [h0] <;> decide
        simp [spcDynFrozenDecode_apply, hpar, hne]
      · intro j _ hj
        simp [spcDynFrozenDecode_apply, hpar, hj]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    have hex_diff : ∃ j₀ : Fin (2 ^ s), β j₀ ≠ hardDecision (α j₀) := by
      by_contra hall
      push Not at hall
      apply hpar
      rw [spcDynFrozenParity_def, ← Finset.sum_congr rfl fun i _ ↦ hall i, hβ]
      exact CharTwo.add_self_eq_zero u_d
    obtain ⟨j₀, hj₀⟩ := hex_diff
    rw [hdec, nodePathMetricUpdate_def]
    have hterm_le : |α (spcLeastReliableIdx α)| ≤ ∑ i_v : Fin (2 ^ s), f i_v := by
      calc
        |α (spcLeastReliableIdx α)|
          ≤ |α j₀| := abs_spcLeastReliableIdx_le α j₀
        _ = f j₀ := by simp [f, hj₀]
        _ ≤ ∑ i_v : Fin (2 ^ s), f i_v :=
            Finset.single_le_sum hf_nonneg (Finset.mem_univ j₀)
    dsimp [f] at hterm_le
    linarith

/-! ### 5. Worked $\mathcal{C}(16, 7)$ Example with $\mathcal{R} = \{(5, 10), (6, 12)\}$ -/

/-- Rate profile $\mathcal{I} = \{5, 6, 7, 11, 13, 14, 15\} \subseteq \mathrm{Fin}(2^4)$ of the
$\mathcal{C}(16, 7)$ example polar code. -/
def fig2Profile : Finset (Fin (2 ^ 4)) := {5, 6, 7, 11, 13, 14, 15}

theorem fig2Profile_def :
    fig2Profile = ({5, 6, 7, 11, 13, 14, 15} : Finset (Fin (2 ^ 4))) := (rfl)

/-- Row-merge pair set $\mathcal{R} = \{(5, 10), (6, 12)\}$ of the $\mathcal{C}(16, 7)$ example
row-merged polar code. -/
def fig2RowMerges : Finset (Fin (2 ^ 4) × Fin (2 ^ 4)) := {(5, 10), (6, 12)}

theorem fig2RowMerges_def :
    fig2RowMerges = ({(5, 10), (6, 12)} : Finset (Fin (2 ^ 4) × Fin (2 ^ 4))) := (rfl)

/-- Complete formal verification of the $\mathcal{C}(16, 7)$ row-merged polar code example:
validity, disjoint frozen targets, code dimension $7$, dynamic frozen set $\{10, 12\}$, static
frozen set $\{0, 1, 2, 3, 4, 8, 9\}$, layer-$2$ and layer-$1$ constituent node classifications,
and the node-$4$ IBE XOR-gate circuit identities extracting $\hat{u}_5 = \beta_1 + \beta_3$ and
$\hat{u}_6 = \beta_2 + \beta_3$. -/
theorem fig2_and_fig3_verified_example :
    ValidRowMerges fig2Profile fig2RowMerges ∧
      DisjointFrozenTargets fig2RowMerges ∧
      Module.finrank (ZMod 2) (rowMergedPolarCode 4 fig2Profile fig2RowMerges) = 7 ∧
      dynamicFrozenSet fig2Profile (rowMergeMatrix fig2Profile fig2RowMerges) = {10, 12} ∧
      staticFrozenSet fig2Profile (rowMergeMatrix fig2Profile fig2RowMerges) =
        {0, 1, 2, 3, 4, 8, 9} ∧
      IsRate0Node (by decide : 2 ≤ 4) fig2Profile ⟨3, by decide⟩ ∧
      IsSpcNode (by decide : 2 ≤ 4) fig2Profile ⟨4, by decide⟩ ∧
      IsRepNode (by decide : 2 ≤ 4) fig2Profile ⟨5, by decide⟩ ∧
      IsSpcNode (by decide : 2 ≤ 4) fig2Profile ⟨6, by decide⟩ ∧
      IsRate1Node (by decide : 1 ≤ 4) fig2Profile ⟨14, by decide⟩ ∧
      pftNodeToBitIdx (by decide : 2 ≤ 4) ⟨4, by decide⟩ 1 = 5 ∧
      pftNodeToBitIdx (by decide : 2 ≤ 4) ⟨4, by decide⟩ 2 = 6 ∧
      (∀ β : Fin (2 ^ 2) → ZMod 2,
        ibeExtract β 1 = β 1 + β 3 ∧ ibeExtract β 2 = β 2 + β 3) := by
  have hvalid : ValidRowMerges fig2Profile fig2RowMerges := by
    rw [validRowMerges_iff, fig2RowMerges_def, fig2Profile_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    decide
  have hdisj : DisjointFrozenTargets fig2RowMerges := by
    rw [disjointFrozenTargets_iff, fig2RowMerges_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    decide
  have hrank : Module.finrank (ZMod 2) (rowMergedPolarCode 4 fig2Profile fig2RowMerges) = 7 := by
    rw [finrank_rowMergedPolarCode hvalid, fig2Profile_def]
    decide
  have hdyn :
      dynamicFrozenSet fig2Profile (rowMergeMatrix fig2Profile fig2RowMerges) = {10, 12} := by
    rw [dynamicFrozenSet_rowMergeMatrix hvalid, fig2RowMerges_def]
    ext x
    fin_cases x <;> decide
  have hstat :
      staticFrozenSet fig2Profile (rowMergeMatrix fig2Profile fig2RowMerges) =
        {0, 1, 2, 3, 4, 8, 9} := by
    rw [staticFrozenSet_def, hdyn, frozenSet_def, fig2Profile_def]
    ext x
    fin_cases x <;> decide
  refine ⟨hvalid, hdisj, hrank, hdyn, hstat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isRate0Node_iff, nodeInfoSet_def, fig2Profile_def]; decide
  · rw [isSpcNode_iff, nodeInfoSet_def, fig2Profile_def]; decide
  · rw [isRepNode_iff, nodeInfoSet_def, fig2Profile_def]; decide
  · rw [isSpcNode_iff, nodeInfoSet_def, fig2Profile_def]; decide
  · rw [isRate1Node_iff, nodeInfoSet_def, fig2Profile_def]; decide
  · decide
  · decide
  · intro β
    constructor
    · rw [ibeExtract_apply]
      change ∑ i : Fin 4, β i * polarTransformMatrix 2 i 1 = β 1 + β 3
      rw [Fin.sum_univ_four]
      have h0 : polarTransformMatrix 2 0 1 = 0 :=
        polarTransformMatrix_isLowerTriangular 2 (by decide)
      have h1 : polarTransformMatrix 2 1 1 = 1 := polarTransformMatrix_diag 2 1
      have h2 : polarTransformMatrix 2 2 1 = 0 := by
        rw [polarTransformMatrix_eq_zero_iff]
        intro hsub
        have hmem : 0 ∈ Finset.equivBitIndices (1 : Fin (2 ^ 2)).1 := by decide
        have := hsub hmem
        revert this
        decide
      have h3 : polarTransformMatrix 2 3 1 = 1 := by
        have h := congrFun (polarTransformRow_last 2) 1
        rwa [polarTransformRow_apply] at h
      rw [h0, h1, h2, h3]
      ring
    · rw [ibeExtract_apply]
      change ∑ i : Fin 4, β i * polarTransformMatrix 2 i 2 = β 2 + β 3
      rw [Fin.sum_univ_four]
      have h0 : polarTransformMatrix 2 0 2 = 0 :=
        polarTransformMatrix_isLowerTriangular 2 (by decide)
      have h1 : polarTransformMatrix 2 1 2 = 0 :=
        polarTransformMatrix_isLowerTriangular 2 (by decide)
      have h2 : polarTransformMatrix 2 2 2 = 1 := polarTransformMatrix_diag 2 2
      have h3 : polarTransformMatrix 2 3 2 = 1 := by
        have h := congrFun (polarTransformRow_last 2) 2
        rwa [polarTransformRow_apply] at h
      rw [h0, h1, h2, h3]
      ring

end Papers.arxiv_2312_14749
