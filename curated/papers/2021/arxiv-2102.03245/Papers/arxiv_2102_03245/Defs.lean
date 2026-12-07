module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Probability.Control.MarkovExpectation
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Core Definitions, Markov Kernels, Costs, and Threshold Policies

Core objects and elementary properties for Saad Kriouile and Mohamad Assaad, *Minimizing the Age
of Incorrect Information for Real-time Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`),
Section II and Section IV-B:

* Symmetric $N$-state source Markov chain `sourcePMF` and `sourceKernel`, plus Bernoulli channel
  `channelPMF`.
* Belief sequence `beliefSeq`, closed form, and bounds.
* Age of Information `aoiCost` and Mean Age of Incorrect Information `maoiiCost` with exact
  geometric-sum representation, closed forms, strict monotonicity, and limit `maoiiCostLimit`.
* Controlled one-slot kernel `slotKernel` and `slotExpectationOp` (`IsMarkovExpectationOp`).
* Threshold policy predicates `IsThresholdPolicy`, `IsIncreasingThresholdPolicy`, `thresholdPolicy`,
  and `thresholdKernel`.

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * Sec. II-A (`\label{subsec:Net_descrip}`, Eq. `\ref{eq:relation_p_r}`): `sourcePMF`,
    `sourceKernel`, `channelPMF`.
  * Sec. II-C (`\label{subsec:metrics_evolution}`): `beliefSeq`, `aoiCost`, `maoiiCost`.
  * Sec. IV-B (Definition 1): `IsThresholdPolicy`, `IsIncreasingThresholdPolicy`,
    `thresholdPolicy`, `slotKernel`, `slotExpectationOp`, `thresholdKernel`.
  * App. C (`\label{lem:MAoII_increasing}`, Lemma 3): `maoiiCost_eq_paper_closed`,
    `maoiiCost_eq_sum_diff`, `maoiiCost_succ_sub`, `strictMono_maoiiCost`.

## Formalization notes

* In `age_belief.tex` App. C (`\label{lem:MAoII_increasing}`, line 1065), `b^{j+1} - b^j` is
  printed as `N r [(1 - r)^{j+1} - (p - r)^{j+1}]`, whereas the true step difference is
  `(1 - r)^{j+1} - (p - r)^{j+1}` (proved in `maoiiCost_succ_sub`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_03245

/-- Scoped discrete measurable space on `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Scoped discrete measurable space predicate on `ℕ+`. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ :=
  ⟨fun _ ↦ trivial⟩

/-! ### 1. Symmetric Source Kernel and Bernoulli Channel -/

section SourceAndChannel

/-- One-step transition PMF of the symmetric $N$-state source Markov chain: self-transition
probability $p$ and distinct-state transition probability $r$. -/
noncomputable def sourcePMF (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x : Fin N) : PMF (Fin N) :=
  PMF.ofFintype (fun y : Fin N ↦ ENNReal.ofReal (if y = x then p else r)) (by
    have hsplit : (∑ y : Fin N, ENNReal.ofReal (if y = x then p else r)) =
        ENNReal.ofReal p + ∑ y ∈ Finset.univ.erase x, ENNReal.ofReal r := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hy)]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add hp (mul_nonneg (Nat.cast_nonneg _) hr)]
    have hN1 : 1 ≤ N := Fin.pos x
    rw [Nat.cast_sub hN1, Nat.cast_one, hsum, ENNReal.ofReal_one])

/-- Pointwise mass of `sourcePMF`. -/
@[simp, grind =]
lemma sourcePMF_apply (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x y : Fin N) :
    sourcePMF N p r hp hr hsum x y = ENNReal.ofReal (if y = x then p else r) :=
  PMF.ofFintype_apply _ _

/-- Transition kernel of the symmetric $N$-state Markov source. -/
noncomputable def sourceKernel (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) : Kernel (Fin N) (Fin N) :=
  Kernel.ofPMF (sourcePMF N p r hp hr hsum)

/-- Singleton mass of `sourceKernel`. -/
@[simp, grind =]
lemma sourceKernel_apply_singleton (N : ℕ) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (x y : Fin N) :
    sourceKernel N p r hp hr hsum x {y} = ENNReal.ofReal (if y = x then p else r) := by
  simp [sourceKernel]

/-- Bernoulli channel realization PMF with success probability $\rho \in [0, 1]$. -/
noncomputable def channelPMF (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then ρ else 1 - ρ)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hρ₀ (sub_nonneg.mpr hρ₁)]
    simp)

/-- Channel success probability mass `channelPMF ρ hρ₀ hρ₁ true`. -/
@[simp, grind =]
lemma channelPMF_true {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    channelPMF ρ hρ₀ hρ₁ true = ENNReal.ofReal ρ := by
  simp [channelPMF]

/-- Channel failure probability mass `channelPMF ρ hρ₀ hρ₁ false`. -/
@[simp, grind =]
lemma channelPMF_false {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    channelPMF ρ hρ₀ hρ₁ false = ENNReal.ofReal (1 - ρ) := by
  simp [channelPMF]

end SourceAndChannel

/-! ### 2. Belief Sequence and Penalty Functions (`AoI` and `MAoII`) -/

section BeliefAndPenalties

/-- Inductive belief sequence $\pi^k$ giving $\Pr(X(g + k) = X(g))$: $\pi^0 = 1$ and
$\pi^{k+1} = p \pi^k + r (1 - \pi^k)$. -/
def beliefSeq (p r : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => p * beliefSeq p r k + r * (1 - beliefSeq p r k)

@[simp, grind =]
lemma beliefSeq_zero (p r : ℝ) : beliefSeq p r 0 = 1 := rfl

@[simp, grind =]
lemma beliefSeq_succ (p r : ℝ) (k : ℕ) :
    beliefSeq p r (k + 1) = p * beliefSeq p r k + r * (1 - beliefSeq p r k) := rfl

lemma beliefSeq_one (p r : ℝ) : beliefSeq p r 1 = p := by simp

/-- Closed form $\pi^k = (1 + (N - 1)(p - r)^k) / N$ whenever $p + (N - 1) r = 1$ and $N \ne 0$.
-/
theorem beliefSeq_eq_closed {N : ℕ} (hN : N ≠ 0) {p r : ℝ} (hsum : p + ((N : ℝ) - 1) * r = 1)
    (k : ℕ) :
    beliefSeq p r k = (1 + ((N : ℝ) - 1) * (p - r) ^ k) / (N : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  induction k with
  | zero =>
    rw [beliefSeq_zero]
    field_simp [hNr]
    ring
  | succ k ih =>
    rw [beliefSeq_succ, ih, pow_succ]
    have hp : p = 1 - ((N : ℝ) - 1) * r := by linarith
    rw [hp]
    field_simp [hNr]
    ring

/-- Bounds $1 / N \le \pi^k \le 1$ when $2 \le N$, $0 \le r \le p$, and $p + (N - 1) r = 1$. -/
theorem beliefSeq_mem_Icc {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (k : ℕ) :
    1 / (N : ℝ) ≤ beliefSeq p r k ∧ beliefSeq p r k ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hpr0 : 0 ≤ p - r := sub_nonneg.mpr hrp
  have hpr1 : p - r ≤ 1 := by
    have hN2 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    nlinarith
  rw [beliefSeq_eq_closed (by omega) hsum k]
  constructor
  · rw [div_le_div_iff_of_pos_right hNpos]
    have : 0 ≤ ((N : ℝ) - 1) * (p - r) ^ k := mul_nonneg hN1 (pow_nonneg hpr0 k)
    linarith
  · rw [div_le_one hNpos]
    have : (p - r) ^ k ≤ 1 := pow_le_one₀ hpr0 hpr1
    nlinarith

/-- Instantaneous Age of Information penalty $a^j = j$ for $j \in \mathbb{N}^*$. -/
def aoiCost (j : ℕ+) : ℝ := (j : ℝ)

lemma aoiCost_def (j : ℕ+) : aoiCost j = (j : ℝ) := rfl

@[simp, grind =]
lemma aoiCost_apply (j : ℕ+) : aoiCost j = (j : ℝ) := rfl

theorem strictMono_aoiCost : StrictMono aoiCost := fun _ _ hij ↦
  Nat.cast_lt.mpr hij

theorem aoiCost_pos (j : ℕ+) : 0 < aoiCost j :=
  Nat.cast_pos.mpr j.pos

/-- Expected Mean Age of Incorrect Information penalty $b^j$ at elapsed time $j \in \mathbb{N}^*$.
-/
def maoiiCost (p r : ℝ) (j : ℕ+) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (j : ℕ), (k : ℝ) * (1 - p) * (1 - r) ^ (k - 1) *
    beliefSeq p r ((j : ℕ) - k) + (j : ℝ) * (1 - p) * (1 - r) ^ ((j : ℕ) - 1)

lemma maoiiCost_def (p r : ℝ) (j : ℕ+) :
    maoiiCost p r j = ∑ k ∈ Finset.Ico 1 (j : ℕ), (k : ℝ) * (1 - p) * (1 - r) ^ (k - 1) *
      beliefSeq p r ((j : ℕ) - k) + (j : ℝ) * (1 - p) * (1 - r) ^ ((j : ℕ) - 1) := rfl

@[simp]
lemma maoiiCost_one (p r : ℝ) : maoiiCost p r 1 = 1 - p := by
  simp [maoiiCost_def]

/-- Equivalent indexing of `maoiiCost` summing over `k ∈ [0, j)`. -/
theorem maoiiCost_eq_sum_from_zero (p r : ℝ) (j : ℕ+) :
    maoiiCost p r j = ∑ k ∈ Finset.range (j : ℕ),
      ((j : ℝ) - k) * (1 - p) * (1 - r) ^ ((j : ℕ) - k - 1) * beliefSeq p r k := by
  rw [maoiiCost_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot j.pos,
    beliefSeq_zero, mul_one, Nat.cast_zero, sub_zero, Nat.sub_zero, add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ (j : ℕ) - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨(j : ℕ) - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hkj : k ≤ (j : ℕ) := hk.2.le
    rw [Nat.cast_sub hkj, show (j : ℕ) - ((j : ℕ) - k) = k by omega]
    ring_nf

private lemma sum_belief_tail_identity {N : ℕ} (hN : N ≠ 0) {p r : ℝ}
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), (1 - p) * (1 - r) ^ (j - k) * beliefSeq p r k =
      (((N : ℝ) - 1) / (N : ℝ)) * (1 - (p - r) ^ (j + 1)) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1p : 1 - p = ((N : ℝ) - 1) * r := by linarith
  have h1r : (1 - r) - (p - r) = 1 - p := by ring
  have hgeom1 : r * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k) = 1 - (1 - r) ^ (j + 1) := by
    have hrev : ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k) =
        ∑ k ∈ Finset.range (j + 1), (1 - r) ^ k := by
      refine Finset.sum_bij (fun k _ ↦ j - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨j - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have hpow : r * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ k = 1 - (1 - r) ^ (j + 1) := by
      clear hrev
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [hrev, hpow]
  have hgeom2 : (1 - p) * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k) * (p - r) ^ k =
      (1 - r) ^ (j + 1) - (p - r) ^ (j + 1) := by
    rw [← h1r]
    clear hgeom1
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j + 1 - k) * (p - r) ^ k =
          (1 - r) * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k) * (p - r) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ']
        ring
      rw [mul_add, hsplit, show j + 1 - (j + 1) = 0 by omega, pow_zero, one_mul]
      have hmul : ((1 - r) - (p - r)) * ((1 - r) *
            ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k) * (p - r) ^ k) =
          (1 - r) * (((1 - r) - (p - r)) *
            ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k) * (p - r) ^ k) := by ring
      rw [hmul, ih]
      ring
  have hsum_terms : (N : ℝ) * ∑ k ∈ Finset.range (j + 1),
        (1 - p) * (1 - r) ^ (j - k) * beliefSeq p r k =
      ((N : ℝ) - 1) * (1 - (p - r) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    have hsplit : ∑ k ∈ Finset.range (j + 1),
          (N : ℝ) * ((1 - p) * (1 - r) ^ (j - k) * beliefSeq p r k) =
        ∑ k ∈ Finset.range (j + 1),
          (((N : ℝ) - 1) * (r * (1 - r) ^ (j - k)) +
            ((N : ℝ) - 1) * ((1 - p) * ((1 - r) ^ (j - k) * (p - r) ^ k))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [beliefSeq_eq_closed hN hsum k]
      have hmul : (N : ℝ) * ((1 - p) * (1 - r) ^ (j - k) *
            ((1 + ((N : ℝ) - 1) * (p - r) ^ k) / (N : ℝ))) =
          (1 - p) * (1 - r) ^ (j - k) * (1 + ((N : ℝ) - 1) * (p - r) ^ k) := by
        field_simp [hNpos]
      rw [hmul]
      linear_combination (1 - r) ^ (j - k) * h1p
    have hfactor1 : ∑ k ∈ Finset.range (j + 1), ((N : ℝ) - 1) * (r * (1 - r) ^ (j - k)) =
        ((N : ℝ) - 1) * (r * ∑ k ∈ Finset.range (j + 1), (1 - r) ^ (j - k)) := by
      simp_rw [← Finset.mul_sum]
    have hfactor2 : ∑ k ∈ Finset.range (j + 1),
          ((N : ℝ) - 1) * ((1 - p) * ((1 - r) ^ (j - k) * (p - r) ^ k)) =
        ((N : ℝ) - 1) * ((1 - p) * ∑ k ∈ Finset.range (j + 1),
          (1 - r) ^ (j - k) * (p - r) ^ k) := by
      simp_rw [← Finset.mul_sum]
    rw [hsplit, Finset.sum_add_distrib, hfactor1, hfactor2, hgeom1, hgeom2]
    ring
  apply mul_left_cancel₀ hNpos
  rw [hsum_terms]
  field_simp [hNpos]

/-- One-step recurrence for `maoiiCost`:
`b^{j+1} = (1 - r) b^j + ((N - 1) / N)(1 - (p - r)^{j+1})`. -/
theorem maoiiCost_succ_recurrence {N : ℕ} (hN : N ≠ 0) {p r : ℝ}
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiCost p r (j + 1) =
      (1 - r) * maoiiCost p r j + (((N : ℝ) - 1) / (N : ℝ)) * (1 - (p - r) ^ ((j : ℕ) + 1)) := by
  have h1 : maoiiCost p r (j + 1) =
      ∑ k ∈ Finset.range ((j : ℕ) + 1),
        (((j : ℝ) + 1) - k) * (1 - p) * (1 - r) ^ ((j : ℕ) + 1 - k - 1) * beliefSeq p r k := by
    simpa [PNat.add_coe] using maoiiCost_eq_sum_from_zero p r (j + 1)
  have h0 : maoiiCost p r j =
      ∑ k ∈ Finset.range (j : ℕ),
        ((j : ℝ) - k) * (1 - p) * (1 - r) ^ ((j : ℕ) - k - 1) * beliefSeq p r k :=
    maoiiCost_eq_sum_from_zero p r j
  have hsplit : ∑ k ∈ Finset.range ((j : ℕ) + 1),
        (((j : ℝ) + 1) - k) * (1 - p) * (1 - r) ^ ((j : ℕ) + 1 - k - 1) * beliefSeq p r k =
      (1 - r) * (∑ k ∈ Finset.range (j : ℕ),
          ((j : ℝ) - k) * (1 - p) * (1 - r) ^ ((j : ℕ) - k - 1) * beliefSeq p r k) +
        ∑ k ∈ Finset.range ((j : ℕ) + 1), (1 - p) * (1 - r) ^ ((j : ℕ) - k) * beliefSeq p r k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun k ↦
      (1 - p) * (1 - r) ^ ((j : ℕ) - k) * beliefSeq p r k), Finset.mul_sum,
      ← add_assoc, ← Finset.sum_add_distrib]
    have hlast : (((j : ℝ) + 1) - (j : ℕ)) * (1 - p) *
          (1 - r) ^ ((j : ℕ) + 1 - (j : ℕ) - 1) * beliefSeq p r (j : ℕ) =
        (1 - p) * (1 - r) ^ ((j : ℕ) - (j : ℕ)) * beliefSeq p r (j : ℕ) := by
      rw [show (j : ℕ) + 1 - (j : ℕ) - 1 = 0 by omega, Nat.sub_self, pow_zero]
      ring
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow1 : (1 - r) ^ ((j : ℕ) + 1 - k - 1) = (1 - r) * (1 - r) ^ ((j : ℕ) - k - 1) := by
      rw [show (j : ℕ) + 1 - k - 1 = ((j : ℕ) - k - 1) + 1 by omega, pow_succ']
    have hpow2 : (1 - r) ^ ((j : ℕ) - k) = (1 - r) * (1 - r) ^ ((j : ℕ) - k - 1) := by
      have hexp : (j : ℕ) - k = ((j : ℕ) - k - 1) + 1 := by omega
      nth_rw 1 [hexp]
      rw [pow_succ']
    rw [hpow1, hpow2]
    ring
  rw [h1, hsplit, h0, sum_belief_tail_identity hN hsum (j : ℕ)]

/-- Geometric-difference sum representation $b^j = \sum_{k=1}^{j} ((1 - r)^k - (p - r)^k)$. -/
theorem maoiiCost_eq_sum_diff {N : ℕ} (hN : N ≠ 0) {p r : ℝ}
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiCost p r j = ∑ k ∈ Finset.range (j : ℕ), ((1 - r) ^ (k + 1) - (p - r) ^ (k + 1)) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hgeom_one_sub : ∀ n : ℕ,
      r * ∑ k ∈ Finset.range n, (1 - r) ^ (k + 1) = (1 - r) - (1 - r) ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom_p_sub : ∀ n : ℕ,
      ((N : ℝ) * r) * ∑ k ∈ Finset.range n, (p - r) ^ (k + 1) = (p - r) - (p - r) ^ (n + 1) :=
    fun n ↦ by
      have hNr : (N : ℝ) * r = 1 - (p - r) := by linarith
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        linear_combination (p - r) ^ (n + 1) * hNr
  let mkP : ℕ → ℕ+ := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
  have hmain : ∀ n : ℕ, maoiiCost p r (mkP n) =
      ∑ k ∈ Finset.range (n + 1), ((1 - r) ^ (k + 1) - (p - r) ^ (k + 1)) := fun n ↦ by
    induction n with
    | zero =>
      change maoiiCost p r 1 = _
      simp
    | succ n ih =>
      have hsucc : mkP (n + 1) = mkP n + 1 := Subtype.ext rfl
      rw [hsucc, maoiiCost_succ_recurrence hN hsum (mkP n), ih]
      nth_rw 2 [Finset.sum_range_succ]
      have hval : ((mkP n : ℕ+) : ℕ) = n + 1 := rfl
      rw [hval]
      have hstep1 : r * ∑ k ∈ Finset.range (n + 1), ((1 - r) ^ (k + 1) - (p - r) ^ (k + 1)) =
          ((1 - r) - (1 - r) ^ (n + 2)) - r * ∑ k ∈ Finset.range (n + 1), (p - r) ^ (k + 1) := by
        rw [Finset.sum_sub_distrib, mul_sub, hgeom_one_sub (n + 1)]
      have hstep2 := hgeom_p_sub (n + 1)
      rw [show n + 1 + 1 = n + 2 by omega] at hstep2 ⊢
      field_simp [hNpos]
      linear_combination -(N : ℝ) * hstep1 + hstep2 + hsum
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
  have hj : j = mkP m := Subtype.ext hm
  rw [hj]
  simpa [mkP] using hmain m

/-- Exact step difference $b^{j+1} - b^j = (1 - r)^{j+1} - (p - r)^{j+1}$. -/
theorem maoiiCost_succ_sub {N : ℕ} (hN : N ≠ 0) {p r : ℝ}
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiCost p r (j + 1) - maoiiCost p r j =
      (1 - r) ^ ((j : ℕ) + 1) - (p - r) ^ ((j : ℕ) + 1) := by
  rw [maoiiCost_eq_sum_diff hN hsum (j + 1), maoiiCost_eq_sum_diff hN hsum j, PNat.add_coe,
    PNat.val_ofNat, Finset.sum_range_succ]
  ring

/-- Simplified fractional closed form
`b^j = (N - 1 - N (1 - r)^{j+1} + (p - r)^{j+1}) / (N r)`. -/
theorem maoiiCost_eq_div {N : ℕ} (hN : N ≠ 0) {p r : ℝ} (hr : r ≠ 0)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiCost p r j =
      (((N : ℝ) - 1) - (N : ℝ) * (1 - r) ^ ((j : ℕ) + 1) + (p - r) ^ ((j : ℕ) + 1)) /
        ((N : ℝ) * r) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNr : (N : ℝ) * r ≠ 0 := mul_ne_zero hNpos hr
  have h1r : r * ∑ k ∈ Finset.range (j : ℕ), (1 - r) ^ (k + 1) =
      (1 - r) - (1 - r) ^ ((j : ℕ) + 1) := by
    induction (j : ℕ) with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hpr : ((N : ℝ) * r) * ∑ k ∈ Finset.range (j : ℕ), (p - r) ^ (k + 1) =
      (p - r) - (p - r) ^ ((j : ℕ) + 1) := by
    have hdiff : (N : ℝ) * r = 1 - (p - r) := by linarith
    induction (j : ℕ) with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      linear_combination (p - r) ^ (n + 1) * hdiff
  rw [maoiiCost_eq_sum_diff hN hsum j, Finset.sum_sub_distrib]
  apply mul_left_cancel₀ hNr
  field_simp [hNr]
  linear_combination (N : ℝ) * h1r - hpr - hsum

/-- Explicit closed form for $b^j$ from Appendix C (`\label{lem:MAoII_increasing}`). -/
theorem maoiiCost_eq_paper_closed {N : ℕ} (hN : N ≠ 0) {p r : ℝ} (hr : r ≠ 0)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiCost p r j =
      (((N : ℝ) - 1) / (1 + r - p)) *
          (1 - ((j : ℝ) + 1) * (1 - r) ^ (j : ℕ) + (j : ℝ) * (1 - r) ^ ((j : ℕ) + 1)) +
        (1 / (1 + r - p)) *
          ((p - r) ^ ((j : ℕ) + 1) - ((j : ℝ) + 1) * (1 - r) ^ (j : ℕ) * (p - r) +
            (j : ℝ) * (1 - r) ^ ((j : ℕ) + 1)) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hden : 1 + r - p = (N : ℝ) * r := by linarith
  have hNr : (N : ℝ) * r ≠ 0 := mul_ne_zero hNpos hr
  rw [maoiiCost_eq_div hN hr hsum j, hden]
  apply mul_left_cancel₀ hNr
  field_simp [hNr]
  have hpow : (1 - r) ^ ((j : ℕ) + 1) = (1 - r) ^ (j : ℕ) * (1 - r) := pow_succ _ _
  linear_combination (((j : ℝ) + 1) * (1 - r) ^ (j : ℕ)) * hsum + (N : ℝ) * hpow - hpow

/-- Strict monotonicity $b^1 < b^2 < \dots$ under the standing assumptions. -/
theorem strictMono_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) : StrictMono (maoiiCost p r) := by
  have hpr0 : 0 ≤ p - r := sub_nonneg.mpr hrp
  have hpr_lt : p - r < 1 - r := by
    have hp_lt_one : p < 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      nlinarith
    linarith
  have hstep : ∀ j : ℕ+, maoiiCost p r j < maoiiCost p r (j + 1) := fun j ↦ by
    rw [← sub_pos, maoiiCost_succ_sub (by omega) hsum j]
    exact sub_pos.mpr (pow_lt_pow_left₀ hpr_lt hpr0 (Nat.succ_ne_zero (j : ℕ)))
  have hnat : StrictMono fun n : ℕ ↦ maoiiCost p r ⟨n + 1, Nat.succ_pos n⟩ :=
    strictMono_nat_of_lt_succ fun n ↦ hstep ⟨n + 1, Nat.succ_pos n⟩
  intro a b hab
  have ha : a = ⟨(a : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (a : ℕ) = (a : ℕ) - 1 + 1; have := a.pos; omega)
  have hb : b = ⟨(b : ℕ) - 1 + 1, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (b : ℕ) = (b : ℕ) - 1 + 1; have := b.pos; omega)
  rw [ha, hb]
  exact hnat (by have : (a : ℕ) < (b : ℕ) := hab; have := a.pos; omega)

/-- Strict positivity $0 < b^j$ under the standing assumptions. -/
theorem maoiiCost_pos {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) : 0 < maoiiCost p r j := by
  have h1 : 0 < maoiiCost p r 1 := by
    rw [maoiiCost_one]
    have hp : 1 - p = ((N : ℝ) - 1) * r := by linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [hp]
    nlinarith
  have hle : (1 : ℕ+) ≤ j := j.pos
  rcases eq_or_lt_of_le hle with h1j | hj
  · exact h1j ▸ h1
  · exact h1.trans (strictMono_maoiiCost hN hr hrp hsum hj)

/-- Limiting MAoII cost $b^\infty = (N - 1) / (N r)$. -/
noncomputable def maoiiCostLimit (N : ℕ) (r : ℝ) : ℝ := ((N : ℝ) - 1) / ((N : ℝ) * r)

lemma maoiiCostLimit_def (N : ℕ) (r : ℝ) :
    maoiiCostLimit N r = ((N : ℝ) - 1) / ((N : ℝ) * r) := rfl

/-- Auxiliary standing-parameter bounds: `N * r ≤ 1`, `0 ≤ p - r`, `p - r < 1 - r`, and
`0 < 1 - r < 1`. -/
lemma source_param_bounds {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) :
    (N : ℝ) * r ≤ 1 ∧ 0 ≤ p - r ∧ p - r < 1 - r ∧ 0 < 1 - r ∧ 1 - r < 1 := by
  have hNr_le : (N : ℝ) * r ≤ 1 := by
    have : (N : ℝ) * r = r + ((N : ℝ) - 1) * r := by ring
    linarith
  have h2r : 2 * r ≤ 1 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  refine ⟨hNr_le, sub_nonneg.mpr hrp, ?_, by linarith, by linarith⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  nlinarith

/-- Strict upper bound $b^j < b^\infty$ for every $j \in \mathbb{N}^*$. -/
theorem maoiiCost_lt_limit {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) (j : ℕ+) :
    maoiiCost p r j < maoiiCostLimit N r := by
  have ⟨_, hpr0, hpr_lt, h1r0, _⟩ := source_param_bounds hN hr hrp hsum
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNrpos : 0 < (N : ℝ) * r := mul_pos hNpos hr
  rw [maoiiCost_eq_div (by omega) hr.ne' hsum j, maoiiCostLimit_def,
    div_lt_div_iff_of_pos_right hNrpos]
  have hpow_lt : (p - r) ^ ((j : ℕ) + 1) < (1 - r) ^ ((j : ℕ) + 1) :=
    pow_lt_pow_left₀ hpr_lt hpr0 (Nat.succ_ne_zero (j : ℕ))
  have h1r_pos : 0 < (1 - r) ^ ((j : ℕ) + 1) := pow_pos h1r0 _
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- Asymptotic convergence $\lim_{j \to \infty} b^j = b^\infty = (N - 1) / (N r)$. -/
theorem tendsto_maoiiCost {N : ℕ} (hN : 2 ≤ N) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (hsum : p + ((N : ℝ) - 1) * r = 1) :
    Tendsto (maoiiCost p r) atTop (𝓝 (maoiiCostLimit N r)) := by
  have ⟨_, hpr0, hpr_lt, h1r0, h1r1⟩ := source_param_bounds hN hr hrp hsum
  have hpr1 : p - r < 1 := hpr_lt.trans h1r1
  have hfun : maoiiCost p r = fun j : ℕ+ ↦
      (((N : ℝ) - 1) - (N : ℝ) * (1 - r) ^ ((j : ℕ) + 1) + (p - r) ^ ((j : ℕ) + 1)) /
        ((N : ℝ) * r) := funext (maoiiCost_eq_div (by omega) hr.ne' hsum)
  rw [hfun, maoiiCostLimit_def]
  have hnat : Tendsto (fun k : ℕ ↦
      (((N : ℝ) - 1) - (N : ℝ) * (1 - r) ^ (k + 1) + (p - r) ^ (k + 1)) / ((N : ℝ) * r))
      atTop (𝓝 (((N : ℝ) - 1) / ((N : ℝ) * r))) := by
    have hlim1 : Tendsto (fun k : ℕ ↦ (1 - r) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1r0.le h1r1).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun k : ℕ ↦ (p - r) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hpr0 hpr1).comp (tendsto_add_atTop_nat 1)
    have hnum : Tendsto (fun k : ℕ ↦
        ((N : ℝ) - 1) - (N : ℝ) * (1 - r) ^ (k + 1) + (p - r) ^ (k + 1))
        atTop (𝓝 ((N : ℝ) - 1)) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlim1)).add hlim2
    exact hnum.div_const ((N : ℝ) * r)
  exact PNat.tendsto_comp_val_iff.mpr hnat

end BeliefAndPenalties

/-! ### 3. Controlled One-Slot Kernel and Expectation Operator -/

section SlotKernelAndExpectation

/-- Real indicator $1_{\{b = \mathrm{true}\}} \in \{0, 1\}$. -/
def boolInd (b : Bool) : ℝ := if b then 1 else 0

@[simp, grind =] lemma boolInd_true : boolInd true = 1 := rfl
@[simp, grind =] lemma boolInd_false : boolInd false = 0 := rfl

lemma boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by cases b <;> norm_num

lemma boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by cases b <;> norm_num

/-- One-slot state transition PMF on `ℕ+` given current state `j : ℕ+`, action `d : Bool`, and
channel success probability `ρ ∈ [0, 1]`. -/
noncomputable def slotPMF (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) (d : Bool) : PMF ℕ+ :=
  (channelPMF ρ hρ₀ hρ₁).bind fun c ↦ PMF.pure (if d && c then 1 else j + 1)

lemma slotPMF_def (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) (d : Bool) :
    slotPMF ρ hρ₀ hρ₁ j d =
      (channelPMF ρ hρ₀ hρ₁).bind fun c ↦ PMF.pure (if d && c then 1 else j + 1) := rfl

@[simp, grind =]
lemma slotPMF_false (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    slotPMF ρ hρ₀ hρ₁ j false = PMF.pure (j + 1) := by
  ext y
  simp [slotPMF_def]

private lemma one_ne_pnat_add_one (j : ℕ+) : (1 : ℕ+) ≠ j + 1 := by
  intro h
  have := congr_arg PNat.val h
  simp only [PNat.val_ofNat, PNat.add_coe] at this
  have := j.pos
  omega

@[simp, grind =]
lemma slotPMF_true_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    slotPMF ρ hρ₀ hρ₁ j true 1 = ENNReal.ofReal ρ := by
  have hne := one_ne_pnat_add_one j
  rw [slotPMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [channelPMF_true hρ₀ hρ₁, hne]

@[simp, grind =]
lemma slotPMF_true_succ {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (j : ℕ+) :
    slotPMF ρ hρ₀ hρ₁ j true (j + 1) = ENNReal.ofReal (1 - ρ) := by
  have hne := (one_ne_pnat_add_one j).symm
  rw [slotPMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [channelPMF_false hρ₀ hρ₁, hne]

lemma slotPMF_apply_of_ne (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {j y : ℕ+} (d : Bool)
    (hy1 : y ≠ 1) (hys : y ≠ j + 1) : slotPMF ρ hρ₀ hρ₁ j d y = 0 := by
  rw [slotPMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases d <;> simp [hy1, hys]

/-- One-slot Markov transition kernel `slotKernel ρ hρ₀ hρ₁ d : Kernel ℕ+ ℕ+`. -/
noncomputable def slotKernel (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool) : Kernel ℕ+ ℕ+ :=
  Kernel.ofPMF fun j ↦ slotPMF ρ hρ₀ hρ₁ j d

lemma slotKernel_def (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool) :
    slotKernel ρ hρ₀ hρ₁ d = Kernel.ofPMF fun j ↦ slotPMF ρ hρ₀ hρ₁ j d := rfl

@[simp, grind =]
lemma slotKernel_apply_singleton (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool) (j y : ℕ+) :
    slotKernel ρ hρ₀ hρ₁ d j {y} = slotPMF ρ hρ₀ hρ₁ j d y := by
  simp [slotKernel_def]

/-- Linear one-step Markov expectation operator
`f ↦ (fun j ↦ if d then ρ * f 1 + (1 - ρ) * f (j + 1) else f (j + 1))`. -/
def slotExpectationOp (ρ : ℝ) (d : Bool) : (ℕ+ → ℝ) →ₗ[ℝ] (ℕ+ → ℝ) where
  toFun f j := if d then ρ * f 1 + (1 - ρ) * f (j + 1) else f (j + 1)
  map_add' f g := by
    ext j
    cases d
    · simp
    · simp; ring
  map_smul' c f := by
    ext j
    cases d
    · simp
    · simp; ring

lemma slotExpectationOp_def (ρ : ℝ) (d : Bool) (f : ℕ+ → ℝ) :
    slotExpectationOp ρ d f = fun j ↦
      if d then ρ * f 1 + (1 - ρ) * f (j + 1) else f (j + 1) := rfl

@[simp, grind =]
lemma slotExpectationOp_apply (ρ : ℝ) (d : Bool) (f : ℕ+ → ℝ) (j : ℕ+) :
    slotExpectationOp ρ d f j =
      if d then ρ * f 1 + (1 - ρ) * f (j + 1) else f (j + 1) := rfl

/-- For `0 ≤ ρ ≤ 1`, `slotExpectationOp ρ d` is a `ProbabilityTheory.IsMarkovExpectationOp`. -/
theorem isMarkovExpectationOp_slotExpectationOp {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool) :
    IsMarkovExpectationOp (slotExpectationOp ρ d) := by
  refine ⟨fun f g hfg j ↦ ?_, fun j ↦ ?_⟩
  · cases d
    · simpa using hfg (j + 1)
    · simp only [slotExpectationOp_apply, ↓reduceIte]
      exact add_le_add (mul_le_mul_of_nonneg_left (hfg 1) hρ₀)
        (mul_le_mul_of_nonneg_left (hfg (j + 1)) (sub_nonneg.mpr hρ₁))
  · cases d <;> simp

private lemma slotKernel_apply_measure {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool) (j : ℕ+) :
    slotKernel ρ hρ₀ hρ₁ d j =
      if d then ENNReal.ofReal ρ • Measure.dirac 1 + ENNReal.ofReal (1 - ρ) • Measure.dirac (j + 1)
      else Measure.dirac (j + 1) := by
  rw [slotKernel_def, Kernel.ofPMF_apply]
  cases d
  · rw [slotPMF_false, PMF.toMeasure_pure]
    rfl
  · refine Measure.ext_of_singleton fun y ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [↓reduceIte, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hy1 : y = 1
    · subst hy1
      have hne := one_ne_pnat_add_one j
      simp [slotPMF_true_one hρ₀ hρ₁, hne]
    · by_cases hys : y = j + 1
      · subst hys
        simp [slotPMF_true_succ hρ₀ hρ₁, hy1]
      · simp [slotPMF_apply_of_ne ρ hρ₀ hρ₁ true hy1 hys, hy1, hys]

/-- Every function `f : ℕ+ → ℝ` is integrable against `slotKernel ρ hρ₀ hρ₁ d j`. -/
theorem integrable_slotKernel {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool) (j : ℕ+)
    (f : ℕ+ → ℝ) : Integrable f (slotKernel ρ hρ₀ hρ₁ d j) := by
  rw [slotKernel_apply_measure hρ₀ hρ₁]
  cases d
  · exact integrable_dirac eNorm_lt_top
  · refine integrable_add_measure.mpr ⟨?_, ?_⟩
    · exact (integrable_dirac (a := (1 : ℕ+)) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (a := j + 1) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Single-step Bochner integration against `slotKernel` equals `slotExpectationOp`. -/
theorem integral_slotKernel_eq_slotExpectationOp {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (d : Bool)
    (j : ℕ+) (f : ℕ+ → ℝ) :
    ∫ y, f y ∂(slotKernel ρ hρ₀ hρ₁ d j) = slotExpectationOp ρ d f j := by
  rw [slotKernel_apply_measure hρ₀ hρ₁]
  cases d
  · simp [integral_dirac]
  · simp only [↓reduceIte, slotExpectationOp_apply]
    have h1 : Integrable f (ENNReal.ofReal ρ • Measure.dirac (1 : ℕ+)) :=
      (integrable_dirac (a := (1 : ℕ+)) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (1 - ρ) • Measure.dirac (j + 1)) :=
      (integrable_dirac (a := j + 1) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hρ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ₁)]

end SlotKernelAndExpectation

/-! ### 4. Threshold Policy Predicates -/

section ThresholdDefinitions

/-- Increasing threshold policy `n`: passive (`false`) for `j < n` and active (`true`) for
`n ≤ j`. -/
def thresholdPolicy (n : ℕ+) (j : ℕ+) : Bool := decide (n ≤ j)

lemma thresholdPolicy_def (n j : ℕ+) : thresholdPolicy n j = decide (n ≤ j) := rfl

@[simp, grind =]
lemma thresholdPolicy_of_lt {n j : ℕ+} (hj : j < n) : thresholdPolicy n j = false := by
  simp [thresholdPolicy_def, not_le.mpr hj]

@[simp, grind =]
lemma thresholdPolicy_of_le {n j : ℕ+} (hj : n ≤ j) : thresholdPolicy n j = true := by
  simp [thresholdPolicy_def, hj]

/-- General threshold policy predicate on stationary policies `π : ℕ+ → Bool` matching
Definition 1: there exists `n : ℕ+` and distinct actions `dLo ≠ dHi` on `j < n` vs `n ≤ j`. -/
def IsThresholdPolicy (π : ℕ+ → Bool) : Prop :=
  ∃ n : ℕ+, ∃ dLo dHi : Bool, dLo ≠ dHi ∧ (∀ j, j < n → π j = dLo) ∧ (∀ j, n ≤ j → π j = dHi)

/-- Increasing threshold policy predicate (`π = thresholdPolicy n` for some `n : ℕ+`). -/
def IsIncreasingThresholdPolicy (π : ℕ+ → Bool) : Prop :=
  ∃ n : ℕ+, π = thresholdPolicy n

lemma isIncreasingThresholdPolicy_iff {π : ℕ+ → Bool} :
    IsIncreasingThresholdPolicy π ↔ ∃ n : ℕ+, π = thresholdPolicy n := Iff.rfl

theorem IsIncreasingThresholdPolicy.isThresholdPolicy {π : ℕ+ → Bool}
    (hπ : IsIncreasingThresholdPolicy π) : IsThresholdPolicy π := by
  obtain ⟨n, rfl⟩ := hπ
  exact ⟨n, false, true, by decide, fun _ hj ↦ thresholdPolicy_of_lt hj,
    fun _ hj ↦ thresholdPolicy_of_le hj⟩

/-- Transition kernel under increasing threshold policy `thresholdPolicy n`. -/
noncomputable def thresholdKernel (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (n : ℕ+) : Kernel ℕ+ ℕ+ :=
  Kernel.ofPMF fun j ↦ slotPMF ρ hρ₀ hρ₁ j (thresholdPolicy n j)

end ThresholdDefinitions

end Papers.arxiv_2102_03245
