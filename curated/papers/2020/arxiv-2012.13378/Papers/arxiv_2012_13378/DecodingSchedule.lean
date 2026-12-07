module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SC Decoding LLR Recursions, Edge Weights, and Latency with Limited Parallelism

This module formalizes the successive-cancellation (SC) log-likelihood ratio (LLR) and bit-estimate
recursions, processing-element (PE) edge decoding weights, and full-tree SC decoding latency
formulas from Section II-B of Hashemi, Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith,
*Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*
(`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.scCheckLLR`, `Papers.arxiv_2012_13378.scBitLLR`: the SC check-node
  update $f(a,b) = 2\,\mathrm{artanh}(\tanh(a/2)\tanh(b/2))$ (via `Real.artanh`) and bit-node
  update $g(a,b,c)$.
- `Papers.arxiv_2012_13378.scStageLLRStep`, `Papers.arxiv_2012_13378.scStageBitStep`,
  `Papers.arxiv_2012_13378.scBitStages`, `Papers.arxiv_2012_13378.scHardDecision`: stage-$s$
  LLR recursion, bit-estimate stage recursion, iterated bit transform, and level-$0$ hard decision.
- `Papers.arxiv_2012_13378.decodingEdgeWeight`: the $P$-parallel edge decoding weight
  $\lceil 2^s / P \rceil$.
- `Papers.arxiv_2012_13378.scLatency`, `Papers.arxiv_2012_13378.lerouxSCLatency`: total SC
  decoding latency on the depth-$n$ binary decoding tree and the Leroux et al. closed-form
  expression.
- `Papers.arxiv_2012_13378.scLatency_fullyParallel`,
  `Papers.arxiv_2012_13378.scLatency_fullySerial`,
  `Papers.arxiv_2012_13378.scLatency_two_pow`: exact closed-form SC latency formulas for
  fully-parallel ($P = 2^{n-1}$), fully-serial ($P = 1$), and power-of-two semi-parallel
  ($P = 2^p$) schedules, together with the $N = 8$ schedules ($P \in \{4, 2, 1\}$).

## Source correspondence

- `Papers.arxiv_2012_13378.scStageLLRStep` ↔ `\eqref{eq:alpha}` (Equation (10), Section II-B).
- `Papers.arxiv_2012_13378.scStageBitStep`, `Papers.arxiv_2012_13378.scBitStages` ↔
  `\eqref{eq:beta}` (Equation (11), Section II-B) and Figure 1(b).
- `Papers.arxiv_2012_13378.scHardDecision` ↔ Equation (12) (Section II-B).
- `Papers.arxiv_2012_13378.lerouxSCLatency`, `Papers.arxiv_2012_13378.scLatency_two_pow`,
  `Papers.arxiv_2012_13378.scLatency_two_pow_eq_lerouxSCLatency` ↔ Equation (13) (Section II-B).
- `Papers.arxiv_2012_13378.decodingEdgeWeight`, `Papers.arxiv_2012_13378.scLatency`,
  `Papers.arxiv_2012_13378.scLatency_fullyParallel`,
  `Papers.arxiv_2012_13378.scLatency_fullySerial`,
  `Papers.arxiv_2012_13378.scLatency_three_four`,
  `Papers.arxiv_2012_13378.scLatency_three_two`,
  `Papers.arxiv_2012_13378.scLatency_three_one` ↔ Section II-B (page 5) and Figure 4.

## Formalization notes

In `main.tex`, Equation (11) (`\eqref{eq:beta}`) writes stride
$2^s$ instead of $2^{s-1}$ for computing $\beta_s^i$ from $\beta_{s-1}$ ($1 \le s \le n$), which
disagrees with Figure 1(b) at $s = 1$ (`literalEqBetaStep_stageOne_ne_pcEnc8`) and reads index
$i + 2^n \ge N$ at $s = n$ (`literalEqBetaStep_stageThree_outOfBounds`). Shifting the step index
(`s - 1`, i.e., `scStageBitStep` for `s = 0, ..., n - 1`) restores agreement with Figure 1(b).
Also, the prose in Section II-B (`main.tex:236`) refers to LLRs received from level $s - 1$ when
Eq. (10) and Figures 1(a)/2 pass LLRs from level $s + 1$ to level $s$
(`scStageLLRStep_proseLevelPred_discrepancy`).
-/

public section

namespace Papers.arxiv_2012_13378

/-! ### Section II-B: SC Decoding LLR and Bit-Estimate Updates -/

/-- The SC decoding check-node LLR update
$f(a, b) = 2\,\mathrm{artanh}(\tanh(a/2)\tanh(b/2))$. -/
noncomputable def scCheckLLR (a b : ℝ) : ℝ :=
  2 * Real.artanh (Real.tanh (a / 2) * Real.tanh (b / 2))

lemma scCheckLLR_def (a b : ℝ) :
    scCheckLLR a b = 2 * Real.artanh (Real.tanh (a / 2) * Real.tanh (b / 2)) := by rfl

/-- The SC check-node LLR update $f(a, b)$ is symmetric in its two inputs. -/
theorem scCheckLLR_comm (a b : ℝ) : scCheckLLR a b = scCheckLLR b a := by
  simp only [scCheckLLR, mul_comm (Real.tanh (a / 2))]

@[simp]
lemma scCheckLLR_zero_left (b : ℝ) : scCheckLLR 0 b = 0 := by
  simp [scCheckLLR, Real.artanh_zero]

@[simp]
lemma scCheckLLR_zero_right (a : ℝ) : scCheckLLR a 0 = 0 := by
  simp [scCheckLLR, Real.artanh_zero]

/-- The SC decoding bit-node LLR update $g(a, b, c) = a + (1 - 2c)b$, where the bit estimate
$c \in \mathrm{Bool}$ represents $0$ (`false`) or $1$ (`true`). -/
def scBitLLR (a b : ℝ) (c : Bool) : ℝ :=
  a + (1 - 2 * if c then (1 : ℝ) else 0) * b

lemma scBitLLR_def (a b : ℝ) (c : Bool) :
    scBitLLR a b c = a + (1 - 2 * if c then (1 : ℝ) else 0) * b := by rfl

@[simp]
lemma scBitLLR_false (a b : ℝ) : scBitLLR a b false = a + b := by
  simp [scBitLLR]

@[simp]
lemma scBitLLR_true (a b : ℝ) : scBitLLR a b true = a - b := by
  simp [scBitLLR]
  ring

/-- Stage-$s$ LLR recursion step $\alpha_s^i$ in SC decoding: uses `scCheckLLR` when
$\lfloor i / 2^s \rfloor \bmod 2 = 0$ and `scBitLLR` when
$\lfloor i / 2^s \rfloor \bmod 2 = 1$. -/
noncomputable def scStageLLRStep (s : ℕ) (αNext : ℕ → ℝ) (βCurr : ℕ → Bool) (i : ℕ) : ℝ :=
  if (i / 2 ^ s) % 2 == 0 then
    scCheckLLR (αNext i) (αNext (i + 2 ^ s))
  else
    scBitLLR (αNext i) (αNext (i - 2 ^ s)) (βCurr (i - 2 ^ s))

lemma scStageLLRStep_def (s : ℕ) (αNext : ℕ → ℝ) (βCurr : ℕ → Bool) (i : ℕ) :
    scStageLLRStep s αNext βCurr i =
      if (i / 2 ^ s) % 2 == 0 then
        scCheckLLR (αNext i) (αNext (i + 2 ^ s))
      else
        scBitLLR (αNext i) (αNext (i - 2 ^ s)) (βCurr (i - 2 ^ s)) := by rfl

lemma scStageLLRStep_of_mod_eq_zero {s i : ℕ} (αNext : ℕ → ℝ) (βCurr : ℕ → Bool)
    (h : (i / 2 ^ s) % 2 = 0) :
    scStageLLRStep s αNext βCurr i = scCheckLLR (αNext i) (αNext (i + 2 ^ s)) := by
  simp [scStageLLRStep, h]

lemma scStageLLRStep_of_mod_ne_zero {s i : ℕ} (αNext : ℕ → ℝ) (βCurr : ℕ → Bool)
    (h : (i / 2 ^ s) % 2 ≠ 0) :
    scStageLLRStep s αNext βCurr i =
      scBitLLR (αNext i) (αNext (i - 2 ^ s)) (βCurr (i - 2 ^ s)) := by
  simp [scStageLLRStep, h]

/-- Statement-discrepancy witness for the Section II-B prose (`main.tex:236`), which writes that
$\alpha_s^i$ depends on LLR values received from level $s - 1$: in Equation (10)
(`\eqref{eq:alpha}`) and Figures 1(a)/2 (`figures/pc-dec8.tex`, `figures/sc-dec.tex`),
LLR values flow downward from
level $s + 1$ to level $s$. At $s = 0$, level $(s : \mathbb{Z}) - 1 = -1$ falls outside the tree
levels $\{0, \dots, n\}$; and at $s = 1, i = 0$ on positive level-$2$ LLRs $\alpha_2 \equiv 2$,
`scStageLLRStep 1` produces a strictly positive value, whereas zero level-$0$ inputs give `0`. -/
theorem scStageLLRStep_proseLevelPred_discrepancy :
    ((0 : ℤ) - 1 < 0) ∧
    (let αLvl2 : ℕ → ℝ := fun _ ↦ 2
     let αLvl0 : ℕ → ℝ := fun _ ↦ 0
     let β₁ : ℕ → Bool := fun _ ↦ false
     0 < scStageLLRStep 1 αLvl2 β₁ 0 ∧
     scStageLLRStep 1 αLvl0 β₁ 0 = 0 ∧
     scStageLLRStep 1 αLvl2 β₁ 0 ≠ scStageLLRStep 1 αLvl0 β₁ 0) := by
  refine ⟨by norm_num, ?_⟩
  dsimp
  rw [scStageLLRStep_of_mod_eq_zero _ _ rfl, scStageLLRStep_of_mod_eq_zero _ _ rfl,
    scCheckLLR_zero_left]
  have hpos : 0 < scCheckLLR 2 2 := by
    rw [scCheckLLR_def]
    set t : ℝ := Real.tanh (2 / 2 : ℝ)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      have ht_eq : t = Real.sinh 1 / Real.cosh 1 := by
        dsimp [t]; norm_num [Real.tanh_eq_sinh_div_cosh]
      have hsinh : 0 < Real.sinh 1 := by
        rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
      have hcosh : 0 < Real.cosh 1 := Real.cosh_pos 1
      have hlt : t < 1 := by
        rw [ht_eq, div_lt_one hcosh]
        nlinarith [Real.cosh_sq_sub_sinh_sq 1]
      exact ⟨by rw [ht_eq]; positivity, hlt⟩
    have hprod : t * t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos ht_mem.1 ht_mem.1, by nlinarith [ht_mem.1, ht_mem.2]⟩
    exact mul_pos two_pos (Real.artanh_pos hprod)
  exact ⟨hpos, rfl, hpos.ne'⟩

/-- Bit-estimate recursion step from stage $s$ to stage $s + 1$ in SC decoding (equivalently,
computing $\beta_{s'}$ from $\beta_{s'-1}$ for $s' = s + 1$ with stride $2^{s'-1} = 2^s$, repairing
the off-by-one stride typo in `\eqref{eq:beta}`): computes $\beta_s^i \oplus \beta_s^{i+2^s}$
when $\lfloor i / 2^s \rfloor \bmod 2 = 0$ and passes $\beta_s^i$ unchanged otherwise. -/
def scStageBitStep (s : ℕ) (βPrev : ℕ → Bool) (i : ℕ) : Bool :=
  if (i / 2 ^ s) % 2 == 0 then
    xor (βPrev i) (βPrev (i + 2 ^ s))
  else
    βPrev i

lemma scStageBitStep_def (s : ℕ) (βPrev : ℕ → Bool) (i : ℕ) :
    scStageBitStep s βPrev i =
      if (i / 2 ^ s) % 2 == 0 then
        xor (βPrev i) (βPrev (i + 2 ^ s))
      else
        βPrev i := by rfl

lemma scStageBitStep_of_mod_eq_zero {s i : ℕ} (βPrev : ℕ → Bool)
    (h : (i / 2 ^ s) % 2 = 0) :
    scStageBitStep s βPrev i = xor (βPrev i) (βPrev (i + 2 ^ s)) := by
  simp [scStageBitStep, h]

lemma scStageBitStep_of_mod_ne_zero {s i : ℕ} (βPrev : ℕ → Bool)
    (h : (i / 2 ^ s) % 2 ≠ 0) :
    scStageBitStep s βPrev i = βPrev i := by
  simp [scStageBitStep, h]

/-- Iterated SC bit-estimate transform across stages $0, \dots, s - 1$, producing stage $s$ from
level-$0$ bit decisions `β₀ : ℕ → Bool`. -/
def scBitStages : ℕ → (ℕ → Bool) → (ℕ → Bool)
  | 0, β₀ => β₀
  | s + 1, β₀ => scStageBitStep s (scBitStages s β₀)

lemma scBitStages_zero (β₀ : ℕ → Bool) : scBitStages 0 β₀ = β₀ := by rfl

lemma scBitStages_succ (s : ℕ) (β₀ : ℕ → Bool) :
    scBitStages (s + 1) β₀ = scStageBitStep s (scBitStages s β₀) := by rfl

/-- Literal unshifted formula of `\eqref{eq:beta}` in `main.tex`, computing stage $s$ from stage
$s - 1$ using stride $2^s$ instead of $2^{s-1}$. -/
def literalEqBetaStep (s : ℕ) (βPrev : ℕ → Bool) (i : ℕ) : Bool :=
  if (i / 2 ^ s) % 2 == 0 then
    xor (βPrev i) (βPrev (i + 2 ^ s))
  else
    βPrev i

lemma literalEqBetaStep_def (s : ℕ) (βPrev : ℕ → Bool) (i : ℕ) :
    literalEqBetaStep s βPrev i =
      if (i / 2 ^ s) % 2 == 0 then
        xor (βPrev i) (βPrev (i + 2 ^ s))
      else
        βPrev i := by rfl

/-- Statement-discrepancy counterexample (1) for `\eqref{eq:beta}`: for block length $N = 8$,
Figure 1(b) (`figures/pc-enc8.tex`) gives $\beta_1^0 = \beta_0^0 \oplus \beta_0^1$, whereas the
literal unshifted formula at $s = 1, i = 0$ evaluates
$\beta_0^0 \oplus \beta_0^2 \ne \beta_0^0 \oplus \beta_0^1$ on `β₀ i = decide (i = 1)`. -/
theorem literalEqBetaStep_stageOne_ne_pcEnc8 :
    let β₀ : ℕ → Bool := fun i ↦ decide (i = 1)
    literalEqBetaStep 1 β₀ 0 ≠ xor (β₀ 0) (β₀ 1) := by decide

/-- Statement-discrepancy counterexample (2) for `\eqref{eq:beta}`: for block length $N = 8$
($n = 3$), the literal unshifted formula at target stage $s = 3$ and $i = 0$ depends on the
out-of-bounds index $0 + 2^3 = 8 \notin \{0, \dots, 7\}$, distinguishing two sequences that agree
on $\{0, \dots, 7\}$. -/
theorem literalEqBetaStep_stageThree_outOfBounds :
    let β₂a : ℕ → Bool := fun _ ↦ false
    let β₂b : ℕ → Bool := fun i ↦ decide (i = 8)
    (∀ i < 8, β₂a i = β₂b i) ∧ literalEqBetaStep 3 β₂a 0 ≠ literalEqBetaStep 3 β₂b 0 := by
  decide

/-- Figure 1(b) (`figures/pc-enc8.tex`) verification for $N = 8$: with the repaired stride
$2^{s-1}$ (`scBitStages 3`), the root stage $\beta_3$ computes all $8$ outputs of the $8$-point
polar transform of $\beta_0$ using only indices in $\{0, \dots, 7\}$. -/
theorem scBitStages_three_eq_pcEnc8 (β₀ : ℕ → Bool) :
    scBitStages 3 β₀ 0 =
      xor (xor (xor (β₀ 0) (β₀ 1)) (xor (β₀ 2) (β₀ 3)))
        (xor (xor (β₀ 4) (β₀ 5)) (xor (β₀ 6) (β₀ 7))) ∧
    scBitStages 3 β₀ 1 = xor (xor (β₀ 1) (β₀ 3)) (xor (β₀ 5) (β₀ 7)) ∧
    scBitStages 3 β₀ 2 = xor (xor (β₀ 2) (β₀ 3)) (xor (β₀ 6) (β₀ 7)) ∧
    scBitStages 3 β₀ 3 = xor (β₀ 3) (β₀ 7) ∧
    scBitStages 3 β₀ 4 = xor (xor (β₀ 4) (β₀ 5)) (xor (β₀ 6) (β₀ 7)) ∧
    scBitStages 3 β₀ 5 = xor (β₀ 5) (β₀ 7) ∧
    scBitStages 3 β₀ 6 = xor (β₀ 6) (β₀ 7) ∧
    scBitStages 3 β₀ 7 = β₀ 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Level-$0$ hard-decision rule $\hat{u}_i = \beta_0^i$ in SC decoding: returns `false` ($0$) if
the bit is frozen or $\alpha_0^i > 0$, and `true` ($1$) otherwise. -/
noncomputable def scHardDecision (isFrozen : Bool) (α₀ : ℝ) : Bool :=
  if isFrozen ∨ 0 < α₀ then false else true

lemma scHardDecision_def (isFrozen : Bool) (α₀ : ℝ) :
    scHardDecision isFrozen α₀ = if isFrozen ∨ 0 < α₀ then false else true := by rfl

@[simp]
lemma scHardDecision_true (α₀ : ℝ) : scHardDecision true α₀ = false := by
  simp [scHardDecision]

lemma scHardDecision_false_of_pos {α₀ : ℝ} (h : 0 < α₀) :
    scHardDecision false α₀ = false := by
  simp [scHardDecision, h]

lemma scHardDecision_false_of_nonpos {α₀ : ℝ} (h : α₀ ≤ 0) :
    scHardDecision false α₀ = true := by
  have hnot : ¬(0 < α₀) := not_lt.mpr h
  simp [scHardDecision, hnot]

/-! ### Section II-B: Decoding Edge Weights and SC Decoding Latency -/

/-- The decoding weight $\lceil 2^s / P \rceil = \lfloor (2^s + P - 1) / P \rfloor$ of an edge
connecting a node at level $s + 1$ to a node at level $s$ in a decoder with $P$ processing
elements. -/
def decodingEdgeWeight (s P : ℕ) : ℕ :=
  (2 ^ s + P - 1) / P

lemma decodingEdgeWeight_def (s P : ℕ) :
    decodingEdgeWeight s P = (2 ^ s + P - 1) / P := by rfl

/-- In a fully-serial implementation ($P = 1$), an edge at level $s$ has decoding weight $2^s$. -/
@[simp]
theorem decodingEdgeWeight_one (s : ℕ) : decodingEdgeWeight s 1 = 2 ^ s := by
  simp [decodingEdgeWeight]

/-- For $P \ge 1$, every edge decoding weight is at least $1$. -/
theorem decodingEdgeWeight_pos {s P : ℕ} (hP : 1 ≤ P) :
    1 ≤ decodingEdgeWeight s P := by
  rw [decodingEdgeWeight_def, Nat.le_div_iff_mul_le (by omega)]
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

/-- When $1 \le P$ and $2^s \le P$, all $2^s$ operations on an edge at level $s$ execute in a
single time step, so the edge decoding weight equals $1$. -/
theorem decodingEdgeWeight_eq_one_of_le {s P : ℕ} (hP : 1 ≤ P) (hs : 2 ^ s ≤ P) :
    decodingEdgeWeight s P = 1 := by
  have h1 : 1 ≤ decodingEdgeWeight s P := decodingEdgeWeight_pos hP
  have h2 : decodingEdgeWeight s P < 2 := by
    rw [decodingEdgeWeight_def, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  omega

/-- When $P = 2^p$ with $p \le s$, the edge decoding weight at level $s$ is $2^{s - p}$. -/
theorem decodingEdgeWeight_two_pow_of_le {s p : ℕ} (hsp : p ≤ s) :
    decodingEdgeWeight s (2 ^ p) = 2 ^ (s - p) := by
  rw [decodingEdgeWeight_def]
  have hpow_pos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hdecomp : 2 ^ s = 2 ^ (s - p) * 2 ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hsp]
  have hrewrite : 2 ^ s + 2 ^ p - 1 = (2 ^ p - 1) + 2 ^ (s - p) * 2 ^ p := by omega
  rw [hrewrite, Nat.add_mul_div_right _ _ hpow_pos]
  have hsmall : (2 ^ p - 1) / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Real ceiling upper bound $\lceil 2^s / P \rceil \le 2^s / P + 1$ for $P \ge 1$. -/
theorem decodingEdgeWeight_cast_le {s P : ℕ} (hP : 1 ≤ P) :
    (decodingEdgeWeight s P : ℝ) ≤ (2 : ℝ) ^ s / (P : ℝ) + 1 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hmul_nat : decodingEdgeWeight s P * P ≤ 2 ^ s + P := by
    dsimp [decodingEdgeWeight]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hmul_real : (decodingEdgeWeight s P : ℝ) * (P : ℝ) ≤ (2 : ℝ) ^ s + (P : ℝ) := by
    exact_mod_cast hmul_nat
  rw [← div_le_div_iff_of_pos_right hP_pos] at hmul_real
  calc
    (decodingEdgeWeight s P : ℝ)
      = (decodingEdgeWeight s P : ℝ) * (P : ℝ) / (P : ℝ) := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hP_pos)]
    _ ≤ ((2 : ℝ) ^ s + (P : ℝ)) / (P : ℝ) := hmul_real
    _ = (2 : ℝ) ^ s / (P : ℝ) + 1 := by
          rw [add_div, div_self (ne_of_gt hP_pos)]

/-- Total latency of SC decoding on a binary decoding tree of depth $n$ (block length $N = 2^n$)
with $P$ processing elements, defined as the sum of the decoding weights over all edges of the
tree. At level $s \in \{0, \dots, n - 1\}$, there are $2^{n - s}$ edges, each of weight
`decodingEdgeWeight s P`. -/
def scLatency (n P : ℕ) : ℕ :=
  ∑ s ∈ Finset.range n, 2 ^ (n - s) * decodingEdgeWeight s P

lemma scLatency_def (n P : ℕ) :
    scLatency n P = ∑ s ∈ Finset.range n, 2 ^ (n - s) * decodingEdgeWeight s P := by rfl

@[simp]
lemma scLatency_zero (P : ℕ) : scLatency 0 P = 0 := by
  simp [scLatency]

/-- Closed-form SC decoding latency expression
$\mathcal{L} = 2N + \frac{N}{P}\log_2\left(\frac{N}{4P}\right)$ for block length $N$ and $P$
processing elements. -/
noncomputable def lerouxSCLatency (N P : ℝ) : ℝ :=
  2 * N + (N / P) * Real.logb 2 (N / (4 * P))

lemma lerouxSCLatency_def (N P : ℝ) :
    lerouxSCLatency N P = 2 * N + (N / P) * Real.logb 2 (N / (4 * P)) := by rfl

private lemma sum_range_two_pow_sub (n p : ℕ) (hp : p < n) :
    (∑ s ∈ Finset.range (p + 1), 2 ^ (n - s)) = 2 * 2 ^ n - 2 ^ (n - p) := by
  induction p with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    omega
  | succ p ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hpow : 2 ^ (n - p) = 2 ^ (n - (p + 1)) + 2 ^ (n - (p + 1)) := by
      have hsub : n - p = (n - (p + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    have hle : 2 ^ (n - p) ≤ 2 * 2 ^ n := by
      have : 2 ^ (n - p) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega

/-- Exact natural-number formula for the SC decoding latency with $P = 2^p$ processing elements
($p < n$): the bottom $p + 1$ edge layers contribute $2 \cdot 2^n - 2^{n - p}$ and the top
$n - p - 1$ edge layers each contribute $2^{n - p}$. -/
theorem scLatency_two_pow_nat {n p : ℕ} (hp : p < n) :
    scLatency n (2 ^ p) = 2 * 2 ^ n - 2 ^ (n - p) + (n - 1 - p) * 2 ^ (n - p) := by
  rw [scLatency_def]
  have hrange : Finset.range n = Finset.range ((p + 1) + (n - 1 - p)) := by
    congr 1
    omega
  rw [hrange, Finset.sum_range_add]
  have hbot :
      (∑ s ∈ Finset.range (p + 1), 2 ^ (n - s) * decodingEdgeWeight s (2 ^ p)) =
        2 * 2 ^ n - 2 ^ (n - p) := by
    have hcongr :
        (∑ s ∈ Finset.range (p + 1), 2 ^ (n - s) * decodingEdgeWeight s (2 ^ p)) =
          ∑ s ∈ Finset.range (p + 1), 2 ^ (n - s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hsp : s ≤ p := by omega
      rw [decodingEdgeWeight_eq_one_of_le Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by omega) hsp), mul_one]
    rw [hcongr, sum_range_two_pow_sub n p hp]
  have htop :
      (∑ j ∈ Finset.range (n - 1 - p),
          2 ^ (n - (p + 1 + j)) * decodingEdgeWeight (p + 1 + j) (2 ^ p)) =
        (n - 1 - p) * 2 ^ (n - p) := by
    have hcongr :
        (∑ j ∈ Finset.range (n - 1 - p),
            2 ^ (n - (p + 1 + j)) * decodingEdgeWeight (p + 1 + j) (2 ^ p)) =
          ∑ _j ∈ Finset.range (n - 1 - p), 2 ^ (n - p) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [decodingEdgeWeight_two_pow_of_le (by omega), ← pow_add]
      congr 1
      omega
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hbot, htop]

/-- In a fully-parallel SC decoder ($P = N / 2 = 2^{n - 1}$), every edge has decoding weight $1$
and the total latency is $\mathcal{L} = 2N - 2 = 2 \cdot 2^n - 2$. -/
theorem scLatency_fullyParallel {n : ℕ} (hn : 1 ≤ n) :
    scLatency n (2 ^ (n - 1)) = 2 * 2 ^ n - 2 := by
  have hp : n - 1 < n := by omega
  rw [scLatency_two_pow_nat hp]
  have hsub : n - (n - 1) = 1 := by omega
  have hzero : n - 1 - (n - 1) = 0 := by omega
  rw [hsub, hzero]
  simp

/-- In a fully-serial SC decoder ($P = 1$), the total latency is
$\mathcal{L} = N \log_2 N = n 2^n$. -/
theorem scLatency_fullySerial (n : ℕ) :
    scLatency n 1 = n * 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := scLatency_two_pow_nat (n := n) (p := 0) hn
    simp only [pow_zero, Nat.sub_zero] at h
    have hle : 2 ^ n ≤ 2 * 2 ^ n := by omega
    have hmul : (n - 1) * 2 ^ n + 2 ^ n = n * 2 ^ n := by
      calc
        (n - 1) * 2 ^ n + 2 ^ n = ((n - 1) + 1) * 2 ^ n := by ring
        _ = n * 2 ^ n := by rw [Nat.sub_add_cancel hn]
    omega

/-- For any power-of-two parallelism $P = 2^p$ with $p < n$ ($P \le N / 2$), the tree sum
`scLatency n (2 ^ p)` coincides with the closed-form formula
$2N + \frac{N}{P}\log_2\left(\frac{N}{4P}\right)$ for $N = 2^n$. -/
theorem scLatency_two_pow {n p : ℕ} (hp : p < n) :
    (scLatency n (2 ^ p) : ℝ) =
      2 * (2 : ℝ) ^ n +
        ((2 : ℝ) ^ n / (2 : ℝ) ^ p) *
          Real.logb 2 ((2 : ℝ) ^ n / (4 * (2 : ℝ) ^ p)) := by
  rw [scLatency_two_pow_nat hp]
  have hle : 2 ^ (n - p) ≤ 2 * 2 ^ n := by
    have : 2 ^ (n - p) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul]
  push_cast
  have hdiv_pow : (2 : ℝ) ^ (n - p) = (2 : ℝ) ^ n / (2 : ℝ) ^ p := by
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ n / (4 * (2 : ℝ) ^ p)) = (n : ℝ) - (p : ℝ) - 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog2 : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num)).ne'
    rw [h4, ← pow_add, Real.logb_div (by positivity) (by positivity)]
    rw [Real.logb_pow, Real.logb_pow, hlog2]
    push_cast
    ring
  have hcast : ((n - 1 - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) - 1 := by
    have h1 : 1 + p ≤ n := by omega
    have h2 : n - 1 - p + (1 + p) = n := by omega
    have h2_real : ((n - 1 - p : ℕ) : ℝ) + ((1 : ℝ) + (p : ℝ)) = (n : ℝ) := by
      exact_mod_cast h2
    linarith
  rw [hlog, hdiv_pow, hcast]
  ring

/-- Equivalence between `scLatency` and `lerouxSCLatency` for $N = 2^n$ and $P = 2^p$ ($p < n$). -/
theorem scLatency_two_pow_eq_lerouxSCLatency {n p : ℕ} (hp : p < n) :
    (scLatency n (2 ^ p) : ℝ) = lerouxSCLatency ((2 : ℝ) ^ n) ((2 : ℝ) ^ p) := by
  rw [lerouxSCLatency_def]
  exact scLatency_two_pow hp

/-- The SC decoding latency for block length $N = 8$ ($n = 3$) and $P = 4$ (fully-parallel) is
$14$. -/
theorem scLatency_three_four : scLatency 3 4 = 14 := by decide

/-- The SC decoding latency for block length $N = 8$ ($n = 3$) and $P = 2$ (semi-parallel) is
$16$. -/
theorem scLatency_three_two : scLatency 3 2 = 16 := by decide

/-- The SC decoding latency for block length $N = 8$ ($n = 3$) and $P = 1$ (fully-serial) is
$24$. -/
theorem scLatency_three_one : scLatency 3 1 = 24 := by decide

end Papers.arxiv_2012_13378
