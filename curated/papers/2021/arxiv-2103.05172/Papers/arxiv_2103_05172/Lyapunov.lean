module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Christoforos N.
   Hadjicostis, Karl H. Johansson, "Fast Quantized Average Consensus over Static and Dynamic
   Directed Graphs", arXiv:2103.05172 (v1), https://arxiv.org/abs/2103.05172. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05172.Defs
import Papers.arxiv_2103_05172.Example1

/-!
# Token and Node Lyapunov Functions and Zero-Lyapunov Token Distribution

This module formalizes the token-level and node-level Lyapunov functions $Y_1[k], Y_2[k], Y[k]$
(equations (8)–(10)), the strict Lyapunov decrease analysis for Cases (i)–(iii) in the proof of
Theorem 1, and the zero-Lyapunov token distribution (equations (15)–(17)) from Rikos,
Hadjicostis, and Johansson (*Fast Quantized Average Consensus over Static and Dynamic Directed
Graphs*, arXiv:2103.05172v1):

1. **Token and node Lyapunov functions (equations (8)–(10)) and Cases (i)–(iii)**:
   - Threshold excess `tokenExcessAbove M s` and deficit `tokenDeficitBelow m s`, token Lyapunov
     components `tokenLyapunov1`, `tokenLyapunov2`, and total `tokenLyapunov`.
   - Node ceiling quotient `AlgState.nodeCeilQuotient` ($\lceil y_j[k] / z_j[k] \rceil$) and node
     Lyapunov functions `nodeLyapunov1`, `nodeLyapunov2`, and `nodeLyapunov`, with initial values
     `nodeLyapunov_initState` ($y^{\mathrm{init}}$) and `tokenLyapunov_initState`
     ($2 y^{\mathrm{init}}$) and comparison `nodeLyapunov_le_tokenLyapunov`.
   - Local node split subadditivity and strict local decrease whenever two tokens at a node
     straddle a threshold `M`, yielding global one-step and multi-step monotonicity
     (`tokenLyapunov_stepState_le`, `tokenLyapunov_runSteps_le_two_mul_initialError`) and strict
     decrease in Cases (i), (ii), and (iii), together with a sharpness witness
     `exists_ceil_eq_floor_case1_no_decrease` when $\lceil q \rceil = \lfloor q \rfloor$.
2. **Zero-Lyapunov token distribution (equations (15)–(17))**:
   - Characterization `tokenLyapunov_eq_zero_iff`, token value confinement to
     $\{\lfloor q \rfloor, \lceil q \rceil\}$ (`yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero`,
     `yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero`), and exact cardinality counts
     `card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero` ($2n - 2R$ tokens equal to
     $\lfloor q \rfloor$) and `card_ceilAverage_tokens_eq_of_tokenLyapunov_eq_zero` ($2R$ tokens
     equal to $\lceil q \rceil$).

## Main declarations

- `Papers.arxiv_2103_05172.tokenExcessAbove`, `Papers.arxiv_2103_05172.tokenDeficitBelow`,
  `Papers.arxiv_2103_05172.tokenLyapunov1`, `Papers.arxiv_2103_05172.tokenLyapunov2`,
  `Papers.arxiv_2103_05172.tokenLyapunov`
- `Papers.arxiv_2103_05172.AlgState.nodeCeilQuotient`,
  `Papers.arxiv_2103_05172.nodeLyapunov1`, `Papers.arxiv_2103_05172.nodeLyapunov2`,
  `Papers.arxiv_2103_05172.nodeLyapunov`,
  `Papers.arxiv_2103_05172.nodeLyapunov_le_tokenLyapunov`
- `Papers.arxiv_2103_05172.tokenLyapunov_stepState_le`,
  `Papers.arxiv_2103_05172.tokenLyapunov_runSteps_le_two_mul_initialError`,
  `Papers.arxiv_2103_05172.tokenLyapunov1_stepState_lt_of_case1`,
  `Papers.arxiv_2103_05172.tokenLyapunov2_stepState_lt_of_case2`,
  `Papers.arxiv_2103_05172.tokenLyapunov_stepState_lt_of_case3`,
  `Papers.arxiv_2103_05172.errata_nodeLyapunov_step_increase`
- `Papers.arxiv_2103_05172.tokenLyapunov_eq_zero_iff`,
  `Papers.arxiv_2103_05172.yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero`,
  `Papers.arxiv_2103_05172.yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero`,
  `Papers.arxiv_2103_05172.card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero`,
  `Papers.arxiv_2103_05172.card_ceilAverage_tokens_eq_of_tokenLyapunov_eq_zero`

## Source correspondence

- `Quant_Journal_MassSplitting_20_AUTO_v05.tex`:
  - Section 4.1, Proof of Theorem 1 (``, eqs. (8)–(10),
    ``, ``, ``, Cases
    (i)–(iii), lines 1189–1223): `tokenLyapunov1`, `tokenLyapunov2`, `tokenLyapunov`,
    `nodeLyapunov1`, `nodeLyapunov2`, `nodeLyapunov`, `tokenLyapunov_stepState_le`,
    `tokenLyapunov_runSteps_le_two_mul_initialError`, `tokenLyapunov1_stepState_lt_of_case1`,
    `tokenLyapunov2_stepState_lt_of_case2`, `tokenLyapunov_stepState_lt_of_case3`,
    `exists_ceil_eq_floor_case1_no_decrease`.
  - Section 4.1, Proof of Theorem 1 (eqs. (15)–(17), ``,
    ``, ``, lines 1255–1271):
    `tokenLyapunov_eq_zero_iff`, `yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero`,
    `yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero`,
    `card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero`,
    `card_ceilAverage_tokens_eq_of_tokenLyapunov_eq_zero`.

## Formalization Notes

- In Section 4.1, Proof of Theorem 1
  (`Quant_Journal_MassSplitting_20_AUTO_v05.tex`, eqs. (9)–(10)
  lines 1195–1199 and line 1219, arXiv:2103.05172v1), equations (9)–(10) write $Y_1[k]$ and
  $Y_2[k]$ in terms of the pre-split node quotients $\lceil y_j[k] / z_j[k] \rceil$ and
  $\lfloor y_j[k] / z_j[k] \rfloor$, while the surrounding prose (lines 1202–1203) describes them
  as the token-level threshold excesses and deficits and line 1219 asserts $0 \le Y[k+1] \le
  Y[k] \le y^{\mathrm{init}}$. For the literal pre-split node-quotient sum `nodeLyapunov`, a
  single valid step on a 3-node strongly connected loopless digraph with $y[0] = (2, 0, -2)$
  ($y^{\mathrm{init}} = 4$) and routing $\sigma = (1, 1, 2)$ yields `nodeLyapunov` equal to $5 >
  4 = y^{\mathrm{init}}$ (`errata_nodeLyapunov_step_increase`). By contrast, the token-level sum
  `tokenLyapunov` is monotonically non-increasing at every step (`tokenLyapunov_stepState_le`),
  dominates `nodeLyapunov` (`nodeLyapunov_le_tokenLyapunov`), and satisfies `tokenLyapunov y₀
  (initState y₀) = 2 * initialError y₀` (`tokenLyapunov_initState`,
  `tokenLyapunov_runSteps_le_two_mul_initialError`).
-/

public section

open Finset Function Matrix Relation

namespace Papers.arxiv_2103_05172

/-! ### 1. Token and Node Lyapunov Functions (Equations (8)–(10)) and Cases (i)–(iii) -/

section LyapunovFunctions
variable {V : Type*} [Fintype V]

/-- Total token excess above an integer threshold `M : ℤ`:
$\sum_{j \in V} (\max(y_j^{\mathrm{ins}} - M, 0) + \max(y_j^{\mathrm{out}} - M, 0))$. -/
def tokenExcessAbove (M : ℤ) (s : AlgState V) : ℕ :=
  ∑ j : V, ((s.yIns j - M).toNat + (s.yOut j - M).toNat)

/-- Definitional unfolding of `tokenExcessAbove`. -/
lemma tokenExcessAbove_def (M : ℤ) (s : AlgState V) :
    tokenExcessAbove M s = ∑ j : V, ((s.yIns j - M).toNat + (s.yOut j - M).toNat) := by rfl

/-- Total token deficit below an integer threshold `m : ℤ`:
$\sum_{j \in V} (\max(m - y_j^{\mathrm{ins}}, 0) + \max(m - y_j^{\mathrm{out}}, 0))$. -/
def tokenDeficitBelow (m : ℤ) (s : AlgState V) : ℕ :=
  ∑ j : V, ((m - s.yIns j).toNat + (m - s.yOut j).toNat)

/-- Definitional unfolding of `tokenDeficitBelow`. -/
lemma tokenDeficitBelow_def (m : ℤ) (s : AlgState V) :
    tokenDeficitBelow m s = ∑ j : V, ((m - s.yIns j).toNat + (m - s.yOut j).toNat) := by rfl

/-- Upper token Lyapunov function $Y_1[k]$ measuring total token excess above $\lceil q \rceil$. -/
noncomputable def tokenLyapunov1 (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  tokenExcessAbove (ceilAverage y₀) s

/-- Definitional unfolding of `tokenLyapunov1`. -/
lemma tokenLyapunov1_def (y₀ : V → ℤ) (s : AlgState V) :
    tokenLyapunov1 y₀ s = tokenExcessAbove (ceilAverage y₀) s := by rfl

/-- Lower token Lyapunov function $Y_2[k]$ measuring total token deficit below $\lfloor q \rfloor$.
-/
noncomputable def tokenLyapunov2 (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  tokenDeficitBelow (floorAverage y₀) s

/-- Definitional unfolding of `tokenLyapunov2`. -/
lemma tokenLyapunov2_def (y₀ : V → ℤ) (s : AlgState V) :
    tokenLyapunov2 y₀ s = tokenDeficitBelow (floorAverage y₀) s := by rfl

/-- Combined token Lyapunov function $Y[k] = Y_1[k] + Y_2[k]$ (equation (8)). -/
noncomputable def tokenLyapunov (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  tokenLyapunov1 y₀ s + tokenLyapunov2 y₀ s

/-- Definitional unfolding of `tokenLyapunov`. -/
lemma tokenLyapunov_def (y₀ : V → ℤ) (s : AlgState V) :
    tokenLyapunov y₀ s = tokenLyapunov1 y₀ s + tokenLyapunov2 y₀ s := by rfl

/-- The ceiling quotient $\lceil y_j[k] / z_j[k] \rceil = -((-y_j[k]) / z_j[k])$ of pre-split node
mass variables at node `j`. -/
noncomputable def AlgState.nodeCeilQuotient (s : AlgState V) (j : V) : ℤ :=
  -((-s.massY j) / (s.massZ j : ℤ))

export AlgState (nodeCeilQuotient)

/-- Definitional unfolding of `AlgState.nodeCeilQuotient`. -/
lemma AlgState.nodeCeilQuotient_def (s : AlgState V) (j : V) :
    s.nodeCeilQuotient j = -((-s.massY j) / (s.massZ j : ℤ)) := by rfl

/-- The integer formula `s.nodeCeilQuotient j` agrees with the real ceiling
`⌈(s.massY j : ℝ) / (s.massZ j : ℝ)⌉`. -/
theorem nodeCeilQuotient_eq_ceil_div (s : AlgState V) (j : V) :
    s.nodeCeilQuotient j = ⌈(s.massY j : ℝ) / (s.massZ j : ℝ)⌉ := by
  rw [AlgState.nodeCeilQuotient_def, ← floor_intCast_div_natCast (massZ_pos s j), Int.cast_neg,
    neg_div, Int.floor_neg, neg_neg]

/-- Characterization of `s.nodeCeilQuotient j` in terms of `s.splitDelta j` and `s.splitRem j`:
`s.nodeCeilQuotient j` equals `s.splitDelta j` when `s.splitRem j = 0` and `s.splitDelta j + 1`
otherwise. -/
theorem nodeCeilQuotient_eq_ite (s : AlgState V) (j : V) :
    s.nodeCeilQuotient j =
      if s.splitRem j = 0 then s.splitDelta j else s.splitDelta j + 1 := by
  have hz_pos : (0 : ℤ) < (s.massZ j : ℤ) := by exact_mod_cast massZ_pos s j
  have hmass := massY_eq_splitDelta_mul_add_splitRem s j
  have hrem_lt : (s.splitRem j : ℤ) < (s.massZ j : ℤ) := by
    exact_mod_cast splitRem_lt_massZ s j
  rw [AlgState.nodeCeilQuotient_def]
  split_ifs with hrem
  · have hEq : -s.massY j = (-s.splitDelta j) * (s.massZ j : ℤ) := by
      rw [hmass, hrem, Nat.cast_zero, add_zero, neg_mul]
    rw [hEq, Int.mul_ediv_cancel _ (ne_of_gt hz_pos), neg_neg]
  · have hrem_pos : (0 : ℤ) < (s.splitRem j : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero hrem
    have hEq :
        -s.massY j =
          ((s.massZ j : ℤ) - (s.splitRem j : ℤ)) + (-(s.splitDelta j + 1)) * (s.massZ j : ℤ) := by
      linarith
    rw [hEq, Int.add_mul_ediv_right _ _ (ne_of_gt hz_pos),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, neg_neg]

/-- Node-level upper Lyapunov sum $\sum_{j \in V} \max(\lceil y_j[k] / z_j[k] \rceil -
\lceil q \rceil, 0)$ from equation (9) (``). -/
noncomputable def nodeLyapunov1 (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  ∑ j : V, (s.nodeCeilQuotient j - ceilAverage y₀).toNat

/-- Definitional unfolding of `nodeLyapunov1`. -/
lemma nodeLyapunov1_def (y₀ : V → ℤ) (s : AlgState V) :
    nodeLyapunov1 y₀ s = ∑ j : V, (s.nodeCeilQuotient j - ceilAverage y₀).toNat := by rfl

/-- Node-level lower Lyapunov sum $\sum_{j \in V} \max(\lfloor q \rfloor -
\lfloor y_j[k] / z_j[k] \rfloor, 0)$ from equation (10) (``). -/
noncomputable def nodeLyapunov2 (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  ∑ j : V, (floorAverage y₀ - s.splitDelta j).toNat

/-- Definitional unfolding of `nodeLyapunov2`. -/
lemma nodeLyapunov2_def (y₀ : V → ℤ) (s : AlgState V) :
    nodeLyapunov2 y₀ s = ∑ j : V, (floorAverage y₀ - s.splitDelta j).toNat := by rfl

/-- Combined node-level Lyapunov function $Y^{\mathrm{node}}[k] = Y_1^{\mathrm{node}}[k] +
Y_2^{\mathrm{node}}[k]$ from equations (8)–(10). -/
noncomputable def nodeLyapunov (y₀ : V → ℤ) (s : AlgState V) : ℕ :=
  nodeLyapunov1 y₀ s + nodeLyapunov2 y₀ s

/-- Definitional unfolding of `nodeLyapunov`. -/
lemma nodeLyapunov_def (y₀ : V → ℤ) (s : AlgState V) :
    nodeLyapunov y₀ s = nodeLyapunov1 y₀ s + nodeLyapunov2 y₀ s := by rfl

/-- At `initState y₀`, every node `j` has `splitDelta j = y₀ j`. -/
@[simp] theorem initState_splitDelta (y₀ : V → ℤ) (j : V) :
    (initState y₀).splitDelta j = y₀ j := by
  rw [AlgState.splitDelta_def, initState_massY, initState_massZ]; omega

/-- At `initState y₀`, every node `j` has `splitRem j = 0`. -/
@[simp] theorem initState_splitRem (y₀ : V → ℤ) (j : V) :
    (initState y₀).splitRem j = 0 := by
  rw [AlgState.splitRem_def, initState_massY, initState_massZ]; omega

/-- At `initState y₀`, every node `j` has `nodeCeilQuotient j = y₀ j`. -/
@[simp] theorem initState_nodeCeilQuotient (y₀ : V → ℤ) (j : V) :
    (initState y₀).nodeCeilQuotient j = y₀ j := by
  simp [nodeCeilQuotient_eq_ite]

/-- At `initState y₀`, the node Lyapunov function `nodeLyapunov y₀ (initState y₀)` equals
`initialError y₀` ($y^{\mathrm{init}}$). -/
theorem nodeLyapunov_initState (y₀ : V → ℤ) :
    nodeLyapunov y₀ (initState y₀) = initialError y₀ := by
  rw [nodeLyapunov_def, nodeLyapunov1_def, nodeLyapunov2_def, initialError_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [initState_nodeCeilQuotient, initState_splitDelta]

/-- At `initState y₀`, the token Lyapunov function `tokenLyapunov y₀ (initState y₀)` equals
`2 * initialError y₀` (since each node holds two tokens initialized to `y₀ j`). -/
theorem tokenLyapunov_initState (y₀ : V → ℤ) :
    tokenLyapunov y₀ (initState y₀) = 2 * initialError y₀ := by
  rw [tokenLyapunov_def, tokenLyapunov1_def, tokenLyapunov2_def, tokenExcessAbove_def,
    tokenDeficitBelow_def, initialError_def, two_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [initState_yIns, initState_yOut]; omega

/-- Fiberwise decomposition of `tokenExcessAbove M s` across nodes `j : V`. -/
theorem tokenExcessAbove_eq_sum_nodes (M : ℤ) (s : AlgState V) :
    tokenExcessAbove M s =
      ∑ j : V, ((s.yIns j - M).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat) := by
  rw [tokenExcessAbove_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_univ_eq_sum_tokensAt s (fun l ↦ (s.yOut l - M).toNat)]

/-- Fiberwise decomposition of `tokenDeficitBelow m s` across nodes `j : V`. -/
theorem tokenDeficitBelow_eq_sum_nodes (m : ℤ) (s : AlgState V) :
    tokenDeficitBelow m s =
      ∑ j : V, ((m - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (m - s.yOut l).toNat) := by
  rw [tokenDeficitBelow_def, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_univ_eq_sum_tokensAt s (fun l ↦ (m - s.yOut l).toNat)]

/-- Post-split decomposition of `tokenExcessAbove M (s.stepState ord σ)` across the pre-split node
locations `s.tokensAt j`. -/
theorem tokenExcessAbove_stepState_eq_sum_nodes (ord : V ≃ Fin (Fintype.card V)) (M : ℤ)
    (s : AlgState V) (σ : V → V) :
    tokenExcessAbove M (s.stepState ord σ) =
      ∑ j : V,
        ((s.splitDelta j - M).toNat + ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat) := by
  rw [tokenExcessAbove_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [stepState_yIns, stepState_yOut]
  rw [sum_univ_eq_sum_tokensAt s (fun l ↦ (s.nextYOut ord l - M).toNat)]

/-- Post-split decomposition of `tokenDeficitBelow m (s.stepState ord σ)` across the pre-split node
locations `s.tokensAt j`. -/
theorem tokenDeficitBelow_stepState_eq_sum_nodes (ord : V ≃ Fin (Fintype.card V)) (m : ℤ)
    (s : AlgState V) (σ : V → V) :
    tokenDeficitBelow m (s.stepState ord σ) =
      ∑ j : V,
        ((m - s.splitDelta j).toNat + ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat) := by
  rw [tokenDeficitBelow_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [stepState_yIns, stepState_yOut]
  rw [sum_univ_eq_sum_tokensAt s (fun l ↦ (m - s.nextYOut ord l).toNat)]

/-- Every post-split moving token `l` satisfies `s.splitDelta (s.loc l) ≤ s.nextYOut ord l` and
`s.nextYOut ord l ≤ s.splitDelta (s.loc l) + 1`. -/
theorem splitDelta_le_nextYOut_and_le_add_one (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (l : V) :
    s.splitDelta (s.loc l) ≤ s.nextYOut ord l ∧
      s.nextYOut ord l ≤ s.splitDelta (s.loc l) + 1 := by
  rcases nextYOut_eq_splitDelta_or_add_one ord s l with h | ⟨_, h⟩ <;> omega

/-- Exact local excess identity when `M ≤ s.splitDelta j`: the pre-split token excess above `M` at
node `j` equals the post-split token excess above `M` plus the pre-split token deficit below `M` at
node `j`. -/
theorem local_excess_eq_add_deficit_of_le_splitDelta (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) (j : V) {M : ℤ} (hM : M ≤ s.splitDelta j) :
    (s.yIns j - M).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat =
      ((s.splitDelta j - M).toNat + ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat) +
        ((M - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (M - s.yOut l).toNat) := by
  have hcast :
      (((s.yIns j - M).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat : ℕ) : ℤ) =
        ((((s.splitDelta j - M).toNat + ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat) +
          ((M - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (M - s.yOut l).toNat) : ℕ) : ℤ) := by
    push_cast
    have hpost1 : ((s.splitDelta j - M).toNat : ℤ) = s.splitDelta j - M :=
      Int.toNat_of_nonneg (by omega)
    have hpost2 :
        ∑ l ∈ s.tokensAt j, ((s.nextYOut ord l - M).toNat : ℤ) =
          ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
      have hbounds := splitDelta_le_nextYOut_and_le_add_one ord s l
      rw [hloc] at hbounds; exact Int.toNat_of_nonneg (by omega)
    have hpre1 : ((s.yIns j - M).toNat : ℤ) - ((M - s.yIns j).toNat : ℤ) = s.yIns j - M := by
      omega
    have hpre2 :
        (∑ l ∈ s.tokensAt j, ((s.yOut l - M).toNat : ℤ)) -
            (∑ l ∈ s.tokensAt j, ((M - s.yOut l).toNat : ℤ)) =
          ∑ l ∈ s.tokensAt j, (s.yOut l - M) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ by omega
    have hcons := splitDelta_add_sum_nextYOut_eq_massY ord s j
    rw [AlgState.massY_def] at hcons
    rw [hpost1, hpost2, Finset.sum_sub_distrib]
    have hpre2' :
        ∑ l ∈ s.tokensAt j, (s.yOut l - M) =
          (∑ l ∈ s.tokensAt j, s.yOut l) - ∑ l ∈ s.tokensAt j, M :=
      Finset.sum_sub_distrib _ _
    linarith
  exact_mod_cast hcast

/-- When `s.splitDelta j < M`, every post-split token at node `j` has value at most `M`, so the
post-split token excess above `M` at node `j` is `0`. -/
theorem local_post_excess_eq_zero_of_splitDelta_lt (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) (j : V) {M : ℤ} (hM : s.splitDelta j < M) :
    (s.splitDelta j - M).toNat + ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat = 0 := by
  have h1 : (s.splitDelta j - M).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  have h2 : ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
    have hbounds := splitDelta_le_nextYOut_and_le_add_one ord s l
    rw [hloc] at hbounds; exact Int.toNat_eq_zero.mpr (by omega)
  omega

/-- Local node split subadditivity for token excess above any threshold `M : ℤ`. -/
theorem local_excess_split_le (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (j : V)
    (M : ℤ) :
    (s.splitDelta j - M).toNat + ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat ≤
      (s.yIns j - M).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat := by
  rcases lt_or_ge (s.splitDelta j) M with hlt | hge
  · rw [local_post_excess_eq_zero_of_splitDelta_lt ord s j hlt]; exact Nat.zero_le _
  · rw [local_excess_eq_add_deficit_of_le_splitDelta ord s j hge]; exact Nat.le_add_right _ _

/-- Strict local decrease of token excess above `M : ℤ` at node `j : V` whenever at least one
pre-split token at `j` has value strictly above `M` and at least one pre-split token at `j` has
value strictly below `M`. -/
theorem local_excess_split_lt_of_gt_and_lt (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (j : V) (M : ℤ)
    (hgt : M < s.yIns j ∨ ∃ l ∈ s.tokensAt j, M < s.yOut l)
    (hlt : s.yIns j < M ∨ ∃ l ∈ s.tokensAt j, s.yOut l < M) :
    (s.splitDelta j - M).toNat + ∑ l ∈ s.tokensAt j, (s.nextYOut ord l - M).toNat + 1 ≤
      (s.yIns j - M).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - M).toNat := by
  rcases lt_or_ge (s.splitDelta j) M with hdelta_lt | hdelta_ge
  · rw [local_post_excess_eq_zero_of_splitDelta_lt ord s j hdelta_lt, zero_add]
    rcases hgt with hins | ⟨l, hl, hout⟩
    · omega
    · have hl_le : (s.yOut l - M).toNat ≤ ∑ m ∈ s.tokensAt j, (s.yOut m - M).toNat :=
        Finset.single_le_sum (f := fun m ↦ (s.yOut m - M).toNat) (fun _ _ ↦ Nat.zero_le _) hl
      omega
  · rw [local_excess_eq_add_deficit_of_le_splitDelta ord s j hdelta_ge]
    rcases hlt with hins | ⟨l, hl, hout⟩
    · omega
    · have hl_le : (M - s.yOut l).toNat ≤ ∑ m ∈ s.tokensAt j, (M - s.yOut m).toNat :=
        Finset.single_le_sum (f := fun m ↦ (M - s.yOut m).toNat) (fun _ _ ↦ Nat.zero_le _) hl
      omega

/-- Exact local deficit identity when `s.splitDelta j < m`: the pre-split token deficit below `m`
at node `j` equals the post-split token deficit below `m` plus the pre-split token excess above `m`
at node `j`. -/
theorem local_deficit_eq_add_excess_of_splitDelta_lt (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) (j : V) {m : ℤ} (hm : s.splitDelta j < m) :
    (m - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (m - s.yOut l).toNat =
      ((m - s.splitDelta j).toNat + ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat) +
        ((s.yIns j - m).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - m).toNat) := by
  have hcast :
      (((m - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (m - s.yOut l).toNat : ℕ) : ℤ) =
        ((((m - s.splitDelta j).toNat + ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat) +
          ((s.yIns j - m).toNat + ∑ l ∈ s.tokensAt j, (s.yOut l - m).toNat) : ℕ) : ℤ) := by
    push_cast
    have hpost1 : ((m - s.splitDelta j).toNat : ℤ) = m - s.splitDelta j :=
      Int.toNat_of_nonneg (by omega)
    have hpost2 :
        ∑ l ∈ s.tokensAt j, ((m - s.nextYOut ord l).toNat : ℤ) =
          ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
      have hbounds := splitDelta_le_nextYOut_and_le_add_one ord s l
      rw [hloc] at hbounds; exact Int.toNat_of_nonneg (by omega)
    have hpre1 : ((m - s.yIns j).toNat : ℤ) - ((s.yIns j - m).toNat : ℤ) = m - s.yIns j := by
      omega
    have hpre2 :
        (∑ l ∈ s.tokensAt j, ((m - s.yOut l).toNat : ℤ)) -
            (∑ l ∈ s.tokensAt j, ((s.yOut l - m).toNat : ℤ)) =
          ∑ l ∈ s.tokensAt j, (m - s.yOut l) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ by omega
    have hcons := splitDelta_add_sum_nextYOut_eq_massY ord s j
    rw [AlgState.massY_def] at hcons
    rw [hpost1, hpost2, Finset.sum_sub_distrib]
    have hpre2' :
        ∑ l ∈ s.tokensAt j, (m - s.yOut l) =
          (∑ l ∈ s.tokensAt j, m) - ∑ l ∈ s.tokensAt j, s.yOut l :=
      Finset.sum_sub_distrib _ _
    linarith
  exact_mod_cast hcast

/-- When `m ≤ s.splitDelta j`, every post-split token at node `j` has value at least `m`, so the
post-split token deficit below `m` at node `j` is `0`. -/
theorem local_post_deficit_eq_zero_of_le_splitDelta (ord : V ≃ Fin (Fintype.card V))
    (s : AlgState V) (j : V) {m : ℤ} (hm : m ≤ s.splitDelta j) :
    (m - s.splitDelta j).toNat + ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat = 0 := by
  have h1 : (m - s.splitDelta j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  have h2 : ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl
    have hbounds := splitDelta_le_nextYOut_and_le_add_one ord s l
    rw [hloc] at hbounds; exact Int.toNat_eq_zero.mpr (by omega)
  omega

/-- Local node split subadditivity for token deficit below any threshold `m : ℤ`. -/
theorem local_deficit_split_le (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V) (j : V)
    (m : ℤ) :
    (m - s.splitDelta j).toNat + ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat ≤
      (m - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (m - s.yOut l).toNat := by
  rcases lt_or_ge (s.splitDelta j) m with hlt | hge
  · rw [local_deficit_eq_add_excess_of_splitDelta_lt ord s j hlt]; exact Nat.le_add_right _ _
  · rw [local_post_deficit_eq_zero_of_le_splitDelta ord s j hge]; exact Nat.zero_le _

/-- Strict local decrease of token deficit below `m : ℤ` at node `j : V` whenever at least one
pre-split token at `j` has value strictly below `m` and at least one pre-split token at `j` has
value strictly above `m`. -/
theorem local_deficit_split_lt_of_lt_and_gt (ord : V ≃ Fin (Fintype.card V)) (s : AlgState V)
    (j : V) (m : ℤ)
    (hlt : s.yIns j < m ∨ ∃ l ∈ s.tokensAt j, s.yOut l < m)
    (hgt : m < s.yIns j ∨ ∃ l ∈ s.tokensAt j, m < s.yOut l) :
    (m - s.splitDelta j).toNat + ∑ l ∈ s.tokensAt j, (m - s.nextYOut ord l).toNat + 1 ≤
      (m - s.yIns j).toNat + ∑ l ∈ s.tokensAt j, (m - s.yOut l).toNat := by
  rcases lt_or_ge (s.splitDelta j) m with hdelta_lt | hdelta_ge
  · rw [local_deficit_eq_add_excess_of_splitDelta_lt ord s j hdelta_lt]
    rcases hgt with hins | ⟨l, hl, hout⟩
    · omega
    · have hl_le : (s.yOut l - m).toNat ≤ ∑ u ∈ s.tokensAt j, (s.yOut u - m).toNat :=
        Finset.single_le_sum (f := fun u ↦ (s.yOut u - m).toNat) (fun _ _ ↦ Nat.zero_le _) hl
      omega
  · rw [local_post_deficit_eq_zero_of_le_splitDelta ord s j hdelta_ge, zero_add]
    rcases hlt with hins | ⟨l, hl, hout⟩
    · omega
    · have hl_le : (m - s.yOut l).toNat ≤ ∑ u ∈ s.tokensAt j, (m - s.yOut u).toNat :=
        Finset.single_le_sum (f := fun u ↦ (m - s.yOut u).toNat) (fun _ _ ↦ Nat.zero_le _) hl
      omega

/-- Global one-step monotonicity of `tokenExcessAbove M`. -/
theorem tokenExcessAbove_stepState_le (ord : V ≃ Fin (Fintype.card V)) (M : ℤ) (s : AlgState V)
    (σ : V → V) :
    tokenExcessAbove M (s.stepState ord σ) ≤ tokenExcessAbove M s := by
  rw [tokenExcessAbove_stepState_eq_sum_nodes, tokenExcessAbove_eq_sum_nodes]
  exact Finset.sum_le_sum fun j _ ↦ local_excess_split_le ord s j M

/-- Global one-step monotonicity of `tokenDeficitBelow m`. -/
theorem tokenDeficitBelow_stepState_le (ord : V ≃ Fin (Fintype.card V)) (m : ℤ) (s : AlgState V)
    (σ : V → V) :
    tokenDeficitBelow m (s.stepState ord σ) ≤ tokenDeficitBelow m s := by
  rw [tokenDeficitBelow_stepState_eq_sum_nodes, tokenDeficitBelow_eq_sum_nodes]
  exact Finset.sum_le_sum fun j _ ↦ local_deficit_split_le ord s j m

/-- Global one-step monotonicity of `tokenLyapunov1`. -/
theorem tokenLyapunov1_stepState_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (s : AlgState V)
    (σ : V → V) :
    tokenLyapunov1 y₀ (s.stepState ord σ) ≤ tokenLyapunov1 y₀ s :=
  tokenExcessAbove_stepState_le ord (ceilAverage y₀) s σ

/-- Global one-step monotonicity of `tokenLyapunov2`. -/
theorem tokenLyapunov2_stepState_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (s : AlgState V)
    (σ : V → V) :
    tokenLyapunov2 y₀ (s.stepState ord σ) ≤ tokenLyapunov2 y₀ s :=
  tokenDeficitBelow_stepState_le ord (floorAverage y₀) s σ

/-- Global one-step monotonicity of `tokenLyapunov`. -/
theorem tokenLyapunov_stepState_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ) (s : AlgState V)
    (σ : V → V) :
    tokenLyapunov y₀ (s.stepState ord σ) ≤ tokenLyapunov y₀ s :=
  Nat.add_le_add (tokenLyapunov1_stepState_le ord y₀ s σ)
    (tokenLyapunov2_stepState_le ord y₀ s σ)

/-- Multi-step monotonicity of `tokenLyapunov` along `runSteps`: for `k₁ ≤ k₂`,
`tokenLyapunov y₀ (runSteps ord y₀ ω k₂) ≤ tokenLyapunov y₀ (runSteps ord y₀ ω k₁)`. -/
theorem tokenLyapunov_runSteps_le (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (ω : ℕ → V → V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    tokenLyapunov y₀ (runSteps ord y₀ ω k₂) ≤ tokenLyapunov y₀ (runSteps ord y₀ ω k₁) := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact (tokenLyapunov_stepState_le ord y₀ _ _).trans ih

/-- Multi-step upper bound on `tokenLyapunov` along `runSteps`: at every time step `k : ℕ`,
`tokenLyapunov y₀ (runSteps ord y₀ ω k) ≤ 2 * initialError y₀`. -/
theorem tokenLyapunov_runSteps_le_two_mul_initialError (ord : V ≃ Fin (Fintype.card V))
    (y₀ : V → ℤ) (ω : ℕ → V → V) (k : ℕ) :
    tokenLyapunov y₀ (runSteps ord y₀ ω k) ≤ 2 * initialError y₀ :=
  (tokenLyapunov_runSteps_le ord y₀ ω (Nat.zero_le k)).trans
    (le_of_eq (tokenLyapunov_initState y₀))

/-- The node-level upper Lyapunov sum `nodeLyapunov1 y₀ s` is bounded above by the token-level
upper Lyapunov sum `tokenLyapunov1 y₀ s`. -/
theorem nodeLyapunov1_le_tokenLyapunov1 (y₀ : V → ℤ) (s : AlgState V) :
    nodeLyapunov1 y₀ s ≤ tokenLyapunov1 y₀ s := by
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [nodeLyapunov1_def, tokenLyapunov1_def, tokenExcessAbove_eq_sum_nodes]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine le_trans ?_ (local_excess_split_le ord s j (ceilAverage y₀))
  rw [nodeCeilQuotient_eq_ite]
  split_ifs with hrem
  · exact Nat.le_add_right _ _
  · have hpos : 0 < s.splitRem j := Nat.pos_of_ne_zero hrem
    have h1 :
        ((s.tokensAt j).filter
          (fun l ↦
            ((s.tokensAt j).filter (fun m ↦ ord m < ord l)).card < s.splitRem j)).Nonempty := by
      rw [← Finset.card_pos,
        card_filter_card_lt_of_le ord (s.tokensAt j) (splitRem_le_card_tokensAt s j)]
      exact hpos
    obtain ⟨l, hl⟩ := h1
    rw [Finset.mem_filter] at hl
    have hloc : s.loc l = j := AlgState.mem_tokensAt_iff.mp hl.1
    have hnext : s.nextYOut ord l = s.splitDelta j + 1 := by
      simp [AlgState.nextYOut_def, AlgState.tokenRank_def, hloc, hl.2]
    have hle :
        (s.splitDelta j + 1 - ceilAverage y₀).toNat ≤
          ∑ m ∈ s.tokensAt j, (s.nextYOut ord m - ceilAverage y₀).toNat := by
      rw [← hnext]
      exact Finset.single_le_sum (f := fun m ↦ (s.nextYOut ord m - ceilAverage y₀).toNat)
        (fun _ _ ↦ Nat.zero_le _) hl.1
    exact le_trans hle (Nat.le_add_left _ _)

/-- The node-level lower Lyapunov sum `nodeLyapunov2 y₀ s` is bounded above by the token-level
lower Lyapunov sum `tokenLyapunov2 y₀ s`. -/
theorem nodeLyapunov2_le_tokenLyapunov2 (y₀ : V → ℤ) (s : AlgState V) :
    nodeLyapunov2 y₀ s ≤ tokenLyapunov2 y₀ s := by
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [nodeLyapunov2_def, tokenLyapunov2_def, tokenDeficitBelow_eq_sum_nodes]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact le_trans (Nat.le_add_right _ _) (local_deficit_split_le ord s j (floorAverage y₀))

/-- The combined node Lyapunov function `nodeLyapunov y₀ s` is bounded above by
`tokenLyapunov y₀ s`. -/
theorem nodeLyapunov_le_tokenLyapunov (y₀ : V → ℤ) (s : AlgState V) :
    nodeLyapunov y₀ s ≤ tokenLyapunov y₀ s :=
  Nat.add_le_add (nodeLyapunov1_le_tokenLyapunov1 y₀ s) (nodeLyapunov2_le_tokenLyapunov2 y₀ s)

/-- Global strict decrease of `tokenExcessAbove M` when at some node `j : V`, at least one token at
`j` exceeds `M` and at least one token at `j` is strictly below `M`. -/
theorem tokenExcessAbove_stepState_lt_of_gt_and_lt (ord : V ≃ Fin (Fintype.card V)) (M : ℤ)
    (s : AlgState V) (σ : V → V) (j : V)
    (hgt : M < s.yIns j ∨ ∃ l ∈ s.tokensAt j, M < s.yOut l)
    (hlt : s.yIns j < M ∨ ∃ l ∈ s.tokensAt j, s.yOut l < M) :
    tokenExcessAbove M (s.stepState ord σ) + 1 ≤ tokenExcessAbove M s := by
  classical
  rw [tokenExcessAbove_stepState_eq_sum_nodes, tokenExcessAbove_eq_sum_nodes,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj := local_excess_split_lt_of_gt_and_lt ord s j M hgt hlt
  have hrest :
      ∑ u ∈ Finset.univ.erase j,
          ((s.splitDelta u - M).toNat + ∑ l ∈ s.tokensAt u, (s.nextYOut ord l - M).toNat) ≤
        ∑ u ∈ Finset.univ.erase j,
          ((s.yIns u - M).toNat + ∑ l ∈ s.tokensAt u, (s.yOut l - M).toNat) :=
    Finset.sum_le_sum fun u _ ↦ local_excess_split_le ord s u M
  omega

/-- Global strict decrease of `tokenDeficitBelow m` when at some node `j : V`, at least one token
at `j` is strictly below `m` and at least one token at `j` exceeds `m`. -/
theorem tokenDeficitBelow_stepState_lt_of_lt_and_gt (ord : V ≃ Fin (Fintype.card V)) (m : ℤ)
    (s : AlgState V) (σ : V → V) (j : V)
    (hlt : s.yIns j < m ∨ ∃ l ∈ s.tokensAt j, s.yOut l < m)
    (hgt : m < s.yIns j ∨ ∃ l ∈ s.tokensAt j, m < s.yOut l) :
    tokenDeficitBelow m (s.stepState ord σ) + 1 ≤ tokenDeficitBelow m s := by
  classical
  rw [tokenDeficitBelow_stepState_eq_sum_nodes, tokenDeficitBelow_eq_sum_nodes,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj := local_deficit_split_lt_of_lt_and_gt ord s j m hlt hgt
  have hrest :
      ∑ u ∈ Finset.univ.erase j,
          ((m - s.splitDelta u).toNat + ∑ l ∈ s.tokensAt u, (m - s.nextYOut ord l).toNat) ≤
        ∑ u ∈ Finset.univ.erase j,
          ((m - s.yIns u).toNat + ∑ l ∈ s.tokensAt u, (m - s.yOut l).toNat) :=
    Finset.sum_le_sum fun u _ ↦ local_deficit_split_le ord s u m
  omega

/-- **Case (i) of Theorem 1**: When `floorAverage y₀ < ceilAverage y₀` and at some node `j : V` a
token at `j` has value `> ceilAverage y₀` while a token at `j` has value `≤ floorAverage y₀`, the
upper Lyapunov function `tokenLyapunov1` (and hence `tokenLyapunov`) decreases by at least `1`. -/
theorem tokenLyapunov1_stepState_lt_of_case1 (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (s : AlgState V) (σ : V → V) (hfc : floorAverage y₀ < ceilAverage y₀) (j : V)
    (hgt : ceilAverage y₀ < s.yIns j ∨ ∃ l ∈ s.tokensAt j, ceilAverage y₀ < s.yOut l)
    (hle : s.yIns j ≤ floorAverage y₀ ∨ ∃ l ∈ s.tokensAt j, s.yOut l ≤ floorAverage y₀) :
    tokenLyapunov1 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov1 y₀ s ∧
      tokenLyapunov y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov y₀ s := by
  have hlt : s.yIns j < ceilAverage y₀ ∨ ∃ l ∈ s.tokensAt j, s.yOut l < ceilAverage y₀ :=
    hle.imp (fun h ↦ lt_of_le_of_lt h hfc) (fun ⟨l, hl, h⟩ ↦ ⟨l, hl, lt_of_le_of_lt h hfc⟩)
  have h1 : tokenLyapunov1 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov1 y₀ s :=
    tokenExcessAbove_stepState_lt_of_gt_and_lt ord (ceilAverage y₀) s σ j hgt hlt
  have h2 := tokenLyapunov2_stepState_le ord y₀ s σ
  rw [tokenLyapunov_def, tokenLyapunov_def]
  exact ⟨h1, by omega⟩

/-- **Case (ii) of Theorem 1**: When `floorAverage y₀ < ceilAverage y₀` and at some node `j : V` a
token at `j` has value `< floorAverage y₀` while a token at `j` has value `≥ ceilAverage y₀`, the
lower Lyapunov function `tokenLyapunov2` (and hence `tokenLyapunov`) decreases by at least `1`. -/
theorem tokenLyapunov2_stepState_lt_of_case2 (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (s : AlgState V) (σ : V → V) (hfc : floorAverage y₀ < ceilAverage y₀) (j : V)
    (hlt : s.yIns j < floorAverage y₀ ∨ ∃ l ∈ s.tokensAt j, s.yOut l < floorAverage y₀)
    (hge : ceilAverage y₀ ≤ s.yIns j ∨ ∃ l ∈ s.tokensAt j, ceilAverage y₀ ≤ s.yOut l) :
    tokenLyapunov2 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov2 y₀ s ∧
      tokenLyapunov y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov y₀ s := by
  have hgt : floorAverage y₀ < s.yIns j ∨ ∃ l ∈ s.tokensAt j, floorAverage y₀ < s.yOut l :=
    hge.imp (fun h ↦ lt_of_lt_of_le hfc h) (fun ⟨l, hl, h⟩ ↦ ⟨l, hl, lt_of_lt_of_le hfc h⟩)
  have h2 : tokenLyapunov2 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov2 y₀ s :=
    tokenDeficitBelow_stepState_lt_of_lt_and_gt ord (floorAverage y₀) s σ j hlt hgt
  have h1 := tokenLyapunov1_stepState_le ord y₀ s σ
  rw [tokenLyapunov_def, tokenLyapunov_def]
  exact ⟨h2, by omega⟩

/-- **Case (iii) of Theorem 1**: Whenever at some node `j : V` a token at `j` has value
`> ceilAverage y₀` and a token at `j` has value `< floorAverage y₀` (holding whether
`floorAverage y₀ < ceilAverage y₀` or `floorAverage y₀ = ceilAverage y₀`), both `tokenLyapunov1`
and `tokenLyapunov2` decrease by at least `1`, so `tokenLyapunov` decreases by at least `2`. -/
theorem tokenLyapunov_stepState_lt_of_case3 (ord : V ≃ Fin (Fintype.card V)) (y₀ : V → ℤ)
    (s : AlgState V) (σ : V → V) (j : V)
    (hgt : ceilAverage y₀ < s.yIns j ∨ ∃ l ∈ s.tokensAt j, ceilAverage y₀ < s.yOut l)
    (hlt : s.yIns j < floorAverage y₀ ∨ ∃ l ∈ s.tokensAt j, s.yOut l < floorAverage y₀) :
    tokenLyapunov1 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov1 y₀ s ∧
      tokenLyapunov2 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov2 y₀ s ∧
        tokenLyapunov y₀ (s.stepState ord σ) + 2 ≤ tokenLyapunov y₀ s := by
  have hfc : floorAverage y₀ ≤ ceilAverage y₀ := floorAverage_le_ceilAverage y₀
  have hlt_ceil : s.yIns j < ceilAverage y₀ ∨ ∃ l ∈ s.tokensAt j, s.yOut l < ceilAverage y₀ :=
    hlt.imp (fun h ↦ lt_of_lt_of_le h hfc) (fun ⟨l, hl, h⟩ ↦ ⟨l, hl, lt_of_lt_of_le h hfc⟩)
  have hgt_floor : floorAverage y₀ < s.yIns j ∨ ∃ l ∈ s.tokensAt j, floorAverage y₀ < s.yOut l :=
    hgt.imp (fun h ↦ lt_of_le_of_lt hfc h) (fun ⟨l, hl, h⟩ ↦ ⟨l, hl, lt_of_le_of_lt hfc h⟩)
  have h1 : tokenLyapunov1 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov1 y₀ s :=
    tokenExcessAbove_stepState_lt_of_gt_and_lt ord (ceilAverage y₀) s σ j hgt hlt_ceil
  have h2 : tokenLyapunov2 y₀ (s.stepState ord σ) + 1 ≤ tokenLyapunov2 y₀ s :=
    tokenDeficitBelow_stepState_lt_of_lt_and_gt ord (floorAverage y₀) s σ j hlt hgt_floor
  rw [tokenLyapunov_def, tokenLyapunov_def]
  exact ⟨h1, h2, by omega⟩

/-- Sharpness witness for Cases (i) and (ii) when `ceilAverage y₀ = floorAverage y₀`: on `Fin 2`
with `y₀ = ![0, 0]` (`floorAverage y₀ = ceilAverage y₀ = 0`), a token of value `1 > ceilAverage y₀`
meeting a stationary token of value `0 ≤ floorAverage y₀` at node `0` leaves `tokenLyapunov1`
unchanged (`1`), confirming the remark in the proof of Theorem 1 that only Case (iii) guarantees
strict decrease when `ceilAverage y₀ = floorAverage y₀`. -/
theorem exists_ceil_eq_floor_case1_no_decrease :
    ∃ (y₀ : Fin 2 → ℤ) (s : AlgState (Fin 2)),
      floorAverage y₀ = ceilAverage y₀ ∧
        s.yIns 0 ≤ floorAverage y₀ ∧
          0 ∈ s.tokensAt 0 ∧
            ceilAverage y₀ < s.yOut 0 ∧
              tokenLyapunov1 y₀ (s.stepState (Fintype.equivFin (Fin 2)) id) =
                tokenLyapunov1 y₀ s := by
  let y₀ : Fin 2 → ℤ := ![0, 0]
  let s : AlgState (Fin 2) := ⟨![0, 0], ![1, -1], id, ![0, 0], ![2, 2], ![0, 0]⟩
  have hfloor : floorAverage y₀ = 0 := by
    rw [floorAverage_eq_initialQuotient, initialQuotient_def]; decide
  have hceil : ceilAverage y₀ = 0 := by
    rw [ceilAverage_eq_ite, initialQuotient_def, initialRemainder_def]; decide
  have hmass : ∀ j : Fin 2, s.massY j = ![1, -1] j ∧ s.massZ j = 2 := by
    intro j
    rw [AlgState.massY_def, AlgState.massZ_def, sum_tokensAt_eq_sum, card_tokensAt_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases j <;> simp [s]
  have hdelta : ∀ j : Fin 2, s.splitDelta j = ![0, -1] j ∧ s.splitRem j = 1 := by
    intro j
    rw [AlgState.splitDelta_def, AlgState.splitRem_def, (hmass j).1, (hmass j).2]
    fin_cases j <;> decide
  have hnext : ∀ l : Fin 2, s.nextYOut (Fintype.equivFin (Fin 2)) l = ![1, 0] l := by
    intro l
    rw [AlgState.nextYOut_def, tokenRank_eq_sum, Fin.sum_univ_two, (hdelta (s.loc l)).1,
      (hdelta (s.loc l)).2]
    fin_cases l <;> simp [s]
  refine ⟨y₀, s, by omega, by simp [s, hfloor], by simp [s, AlgState.mem_tokensAt_iff],
    by simp [s, hceil], ?_⟩
  rw [tokenLyapunov1_def, tokenLyapunov1_def, tokenExcessAbove_def, tokenExcessAbove_def,
    Fin.sum_univ_two, Fin.sum_univ_two, hceil]
  simp only [stepState_yIns, stepState_yOut]
  simp [(hdelta _).1, hnext, s]

/-- Concrete 3-node witness showing that the literal pre-split node-quotient Lyapunov sum
`nodeLyapunov` of equations (9)–(10) can strictly increase after a single valid Algorithm 1 step
on a loopless strongly connected digraph: for `y₀ = ![2, 0, -2]` and `σ = ![1, 1, 2]`,
`initialError y₀ = 4` and `nodeLyapunov y₀ (initState y₀) = 4`, whereas
`nodeLyapunov y₀ ((initState y₀).stepState (Fintype.equivFin (Fin 3)) σ) = 5`. -/
theorem errata_nodeLyapunov_step_increase :
    let y₀ : Fin 3 → ℤ := ![2, 0, -2]
    let σ : Fin 3 → Fin 3 := ![1, 1, 2]
    (∃ G : Digraph (Fin 3),
      G.IsLoopless ∧ G.IsStronglyConnected ∧
        ∀ m : Fin 3, σ m = (initState y₀).loc m ∨ G.Adj ((initState y₀).loc m) (σ m)) ∧
      initialError y₀ = 4 ∧
        nodeLyapunov y₀ (initState y₀) = 4 ∧
          nodeLyapunov y₀ ((initState y₀).stepState (Fintype.equivFin (Fin 3)) σ) = 5 ∧
            initialError y₀ <
              nodeLyapunov y₀ ((initState y₀).stepState (Fintype.equivFin (Fin 3)) σ) := by
  intro y₀ σ
  let G : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hG_loop : G.IsLoopless := fun u ↦ by fin_cases u <;> decide
  have hG_sc : G.IsStronglyConnected := by
    have h01 : G.Adj 0 1 := rfl
    have h12 : G.Adj 1 2 := rfl
    have h20 : G.Adj 2 0 := rfl
    have hto0 : ∀ u : Fin 3, ReflTransGen G.Adj u 0 := by
      intro u; fin_cases u
      exacts [.refl, (ReflTransGen.single h12).tail h20, ReflTransGen.single h20]
    have hfrom0 : ∀ v : Fin 3, ReflTransGen G.Adj 0 v := by
      intro v; fin_cases v
      exacts [.refl, ReflTransGen.single h01, (ReflTransGen.single h01).tail h12]
    exact fun u v ↦ (hto0 u).trans (hfrom0 v)
  have hσ_valid : ∀ m : Fin 3, σ m = (initState y₀).loc m ∨ G.Adj ((initState y₀).loc m) (σ m) := by
    intro m; fin_cases m <;> simp [σ, G]
  have hfloor : floorAverage y₀ = 0 := by
    rw [floorAverage_eq_initialQuotient, initialQuotient_def]; decide
  have hceil : ceilAverage y₀ = 0 := by
    rw [ceilAverage_eq_ite, initialQuotient_def, initialRemainder_def]; decide
  have herr : initialError y₀ = 4 := by
    rw [initialError_def, hceil, hfloor]; decide
  have hinit : nodeLyapunov y₀ (initState y₀) = 4 :=
    (nodeLyapunov_initState y₀).trans herr
  let s₁ := (initState y₀).stepState (Fintype.equivFin (Fin 3)) σ
  have hnext : ∀ l : Fin 3, (initState y₀).nextYOut (Fintype.equivFin (Fin 3)) l = y₀ l := by
    intro l
    rw [AlgState.nextYOut_def, initState_splitDelta, initState_splitRem, initState_loc]
    simp
  have hmass : ∀ j : Fin 3, s₁.massY j = ![2, 2, -4] j ∧ s₁.massZ j = ![1, 3, 2] j := by
    intro j
    rw [AlgState.massY_def, AlgState.massZ_def, sum_tokensAt_eq_sum, card_tokensAt_eq_sum,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [s₁, stepState_yIns, stepState_yOut, stepState_loc, initState_splitDelta, hnext]
    fin_cases j <;> decide
  have hdelta : ∀ j : Fin 3, s₁.splitDelta j = ![2, 0, -2] j ∧ s₁.splitRem j = ![0, 2, 0] j := by
    intro j
    rw [AlgState.splitDelta_def, AlgState.splitRem_def, (hmass j).1, (hmass j).2]
    fin_cases j <;> decide
  have hnc : ∀ j : Fin 3, s₁.nodeCeilQuotient j = ![2, 1, -2] j := by
    intro j
    rw [nodeCeilQuotient_eq_ite, (hdelta j).1, (hdelta j).2]
    fin_cases j <;> decide
  have hs₁_lyap : nodeLyapunov y₀ s₁ = 5 := by
    rw [nodeLyapunov_def, nodeLyapunov1_def, nodeLyapunov2_def, Fin.sum_univ_three,
      Fin.sum_univ_three, hceil, hfloor]
    simp only [hnc, (hdelta _).1]
    decide
  exact ⟨⟨G, hG_loop, hG_sc, hσ_valid⟩, herr, hinit, hs₁_lyap, by rw [herr, hs₁_lyap]; decide⟩

end LyapunovFunctions

/-! ### 2. Zero-Lyapunov Token Distribution (Equations (15)–(17)) -/

section ZeroLyapunovDistribution
variable {V : Type*} [Fintype V]

/-- `tokenLyapunov1 y₀ s = 0` holds if and only if every stationary and moving token has value at
most `ceilAverage y₀`. -/
theorem tokenLyapunov1_eq_zero_iff (y₀ : V → ℤ) (s : AlgState V) :
    tokenLyapunov1 y₀ s = 0 ↔
      ∀ j : V, s.yIns j ≤ ceilAverage y₀ ∧ s.yOut j ≤ ceilAverage y₀ := by
  rw [tokenLyapunov1_def, tokenExcessAbove_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j); omega
  · have hj := h j; omega

/-- `tokenLyapunov2 y₀ s = 0` holds if and only if every stationary and moving token has value at
least `floorAverage y₀`. -/
theorem tokenLyapunov2_eq_zero_iff (y₀ : V → ℤ) (s : AlgState V) :
    tokenLyapunov2 y₀ s = 0 ↔
      ∀ j : V, floorAverage y₀ ≤ s.yIns j ∧ floorAverage y₀ ≤ s.yOut j := by
  rw [tokenLyapunov2_def, tokenDeficitBelow_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j); omega
  · have hj := h j; omega

/-- `tokenLyapunov y₀ s = 0` holds if and only if every stationary and moving token lies in the
closed interval `[floorAverage y₀, ceilAverage y₀]`. -/
theorem tokenLyapunov_eq_zero_iff (y₀ : V → ℤ) (s : AlgState V) :
    tokenLyapunov y₀ s = 0 ↔
      ∀ j : V,
        (floorAverage y₀ ≤ s.yIns j ∧ s.yIns j ≤ ceilAverage y₀) ∧
          (floorAverage y₀ ≤ s.yOut j ∧ s.yOut j ≤ ceilAverage y₀) := by
  rw [tokenLyapunov_def, Nat.add_eq_zero_iff, tokenLyapunov1_eq_zero_iff,
    tokenLyapunov2_eq_zero_iff]
  exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨⟨(h2 j).1, (h1 j).1⟩, ⟨(h2 j).2, (h1 j).2⟩⟩,
    fun h ↦ ⟨fun j ↦ ⟨(h j).1.2, (h j).2.2⟩, fun j ↦ ⟨(h j).1.1, (h j).2.1⟩⟩⟩

/-- **Equation (15) (``)**: On a nonempty network, when
`tokenLyapunov y₀ s = 0`, every moving token `s.yOut j` equals `floorAverage y₀` or
`ceilAverage y₀`. -/
theorem yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero [Nonempty V] {y₀ : V → ℤ}
    {s : AlgState V} (h : tokenLyapunov y₀ s = 0) (j : V) :
    s.yOut j = floorAverage y₀ ∨ s.yOut j = ceilAverage y₀ := by
  have hj := ((tokenLyapunov_eq_zero_iff y₀ s).mp h j).2
  have hle := ceilAverage_le_floorAverage_add_one y₀
  omega

/-- **Equation (16) (``)**: On a nonempty network, when
`tokenLyapunov y₀ s = 0`, every stationary token `s.yIns j` equals `floorAverage y₀` or
`ceilAverage y₀`. -/
theorem yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero [Nonempty V] {y₀ : V → ℤ}
    {s : AlgState V} (h : tokenLyapunov y₀ s = 0) (j : V) :
    s.yIns j = floorAverage y₀ ∨ s.yIns j = ceilAverage y₀ := by
  have hj := ((tokenLyapunov_eq_zero_iff y₀ s).mp h j).1
  have hle := ceilAverage_le_floorAverage_add_one y₀
  omega

/-- When `tokenLyapunov y₀ s = 0` and `initialRemainder y₀ = 0`, every stationary and moving token
equals `floorAverage y₀`. -/
theorem yIns_and_yOut_eq_floorAverage_of_tokenLyapunov_eq_zero_of_rem_eq_zero [Nonempty V]
    {y₀ : V → ℤ} {s : AlgState V} (hY : tokenLyapunov y₀ s = 0) (hR : initialRemainder y₀ = 0)
    (j : V) :
    s.yIns j = floorAverage y₀ ∧ s.yOut j = floorAverage y₀ := by
  have hj := (tokenLyapunov_eq_zero_iff y₀ s).mp hY j
  have hceq : ceilAverage y₀ = floorAverage y₀ := (ceilAverage_eq_floorAverage_iff y₀).mpr hR
  omega

/-- **Equation (17) (``)**: On a nonempty network, if
`tokenLyapunov y₀ s = 0`, global token mass conservation
`(∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) = 2 * initialSum y₀` holds, and
`initialRemainder y₀ ≠ 0`, then the total number of stationary and moving tokens with value
`floorAverage y₀` ($\lfloor q \rfloor$) is `2 * Fintype.card V - 2 * initialRemainder y₀`. -/
theorem card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero [Nonempty V] {y₀ : V → ℤ}
    {s : AlgState V} (hY : tokenLyapunov y₀ s = 0)
    (hsum : (∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) = 2 * initialSum y₀)
    (hR : initialRemainder y₀ ≠ 0) :
    ((Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card +
        (Finset.univ.filter (fun l ↦ s.yOut l = floorAverage y₀)).card : ℤ) =
      2 * (Fintype.card V : ℤ) - 2 * initialRemainder y₀ := by
  have hceil : ceilAverage y₀ = floorAverage y₀ + 1 :=
    (ceilAverage_eq_floorAverage_add_one_iff y₀).mpr hR
  have hfloor : floorAverage y₀ = initialQuotient y₀ := floorAverage_eq_initialQuotient y₀
  have hins_sum :
      ∑ j : V, s.yIns j =
        (Fintype.card V : ℤ) * (floorAverage y₀ + 1) -
          ((Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hcongr :
        ∑ j : V, s.yIns j =
          ∑ j : V,
            ((floorAverage y₀ + 1) -
              ((if s.yIns j = floorAverage y₀ then 1 else 0 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY j with hj | hj
      · simp [hj]
      · simp [hj, hceil]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hout_sum :
      ∑ l : V, s.yOut l =
        (Fintype.card V : ℤ) * (floorAverage y₀ + 1) -
          ((Finset.univ.filter (fun l ↦ s.yOut l = floorAverage y₀)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hcongr :
        ∑ l : V, s.yOut l =
          ∑ l : V,
            ((floorAverage y₀ + 1) -
              ((if s.yOut l = floorAverage y₀ then 1 else 0 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rcases yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY l with hl | hl
      · simp [hl]
      · simp [hl, hceil]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS := initialSum_eq_card_mul_add_remainder y₀
  rw [← hfloor] at hS
  linarith

/-- Complementary token count at `tokenLyapunov y₀ s = 0` when `initialRemainder y₀ ≠ 0`: the total
number of stationary and moving tokens with value `ceilAverage y₀` ($\lceil q \rceil$) is
`2 * initialRemainder y₀`. -/
theorem card_ceilAverage_tokens_eq_of_tokenLyapunov_eq_zero [Nonempty V] {y₀ : V → ℤ}
    {s : AlgState V} (hY : tokenLyapunov y₀ s = 0)
    (hsum : (∑ l : V, s.yOut l) + (∑ j : V, s.yIns j) = 2 * initialSum y₀)
    (hR : initialRemainder y₀ ≠ 0) :
    ((Finset.univ.filter (fun j ↦ s.yIns j = ceilAverage y₀)).card +
        (Finset.univ.filter (fun l ↦ s.yOut l = ceilAverage y₀)).card : ℤ) =
      2 * initialRemainder y₀ := by
  have hceil : ceilAverage y₀ = floorAverage y₀ + 1 :=
    (ceilAverage_eq_floorAverage_add_one_iff y₀).mpr hR
  have hins_part :
      (Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card +
        (Finset.univ.filter (fun j ↦ s.yIns j = ceilAverage y₀)).card = Fintype.card V := by
    have hcomp :
        Finset.univ.filter (fun j ↦ s.yIns j = ceilAverage y₀) =
          Finset.univ.filter (fun j ↦ ¬ s.yIns j = floorAverage y₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases yIns_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY j with hj | hj <;> omega
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hout_part :
      (Finset.univ.filter (fun l ↦ s.yOut l = floorAverage y₀)).card +
        (Finset.univ.filter (fun l ↦ s.yOut l = ceilAverage y₀)).card = Fintype.card V := by
    have hcomp :
        Finset.univ.filter (fun l ↦ s.yOut l = ceilAverage y₀) =
          Finset.univ.filter (fun l ↦ ¬ s.yOut l = floorAverage y₀) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases yOut_eq_floor_or_ceil_of_tokenLyapunov_eq_zero hY l with hl | hl <;> omega
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hfloor_cnt := card_floorAverage_tokens_eq_of_tokenLyapunov_eq_zero hY hsum hR
  have hins_cast :
      ((Finset.univ.filter (fun j ↦ s.yIns j = floorAverage y₀)).card : ℤ) +
        ((Finset.univ.filter (fun j ↦ s.yIns j = ceilAverage y₀)).card : ℤ) =
          (Fintype.card V : ℤ) := by exact_mod_cast hins_part
  have hout_cast :
      ((Finset.univ.filter (fun l ↦ s.yOut l = floorAverage y₀)).card : ℤ) +
        ((Finset.univ.filter (fun l ↦ s.yOut l = ceilAverage y₀)).card : ℤ) =
          (Fintype.card V : ℤ) := by exact_mod_cast hout_part
  linarith

end ZeroLyapunovDistribution

end Papers.arxiv_2103_05172
