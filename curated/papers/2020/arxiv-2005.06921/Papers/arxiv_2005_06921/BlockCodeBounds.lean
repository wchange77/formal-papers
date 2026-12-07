module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myna Vajha, Vinayak Ramkumar, Mayank
   Jhamtani, P. Vijay Kumar, "On the Performance Analysis of Streaming Codes over the
   Gilbert-Elliott Channel", arXiv:2005.06921 (v1), https://arxiv.org/abs/2005.06921v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06921.Defs
public import Papers.arxiv_2005_06921.StateCounts
public import Papers.arxiv_2005_06921.WindowProbabilities
public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.GaloisCyclic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Code BEP Expressions and Bounds over the Gilbert–Elliott Channel (`arXiv:2005.06921v1`)

Formalization of Section 4 (, lines 459–535) of Myna Vajha,
Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay Kumar, *On the Performance Analysis of Streaming
Codes over the Gilbert-Elliott Channel* (`arXiv:2005.06921v1`,
`GE_rev_v11_full.tex`):

- **Section 4.1 (Random erasure correcting code)**: `randErasureSet`, `randBlockErasureProb`
  ($P_{\mathrm{rand}}(n, a)$), the count-sum formula `randBlockErasureProb_eq_sum`
  (`\eqref{eq:prand}`), and exact equality `bep_mdsCode_eq_randBlockErasureProb` for $[n, n - a]$
  MDS linear block codes (`TauCeti.IsMDS`).
- **Section 4.2 (Burst erasure correcting code)**: `burstErasureSet`, `burstBlockErasureProb`
  ($P_{\mathrm{burst}}(n, b)$), `burstStartSet`, `burstStartProb` ($b_i$), disjoint partition by
  first erasure index, matrix-product formulas `burstStartProb_eq_stepMatrix_pow`
  (`\eqref{eq:burstpart0}`) and `burstStartProb_eq_windowMat` (`\eqref{eq:burstpart}`), the
  burst BEP identity `burstBlockErasureProb_eq` (`\eqref{eq:pburst}`), upper bound
  `bep_le_burstBlockErasureProb_of_burstCorrecting`, and the Yee–Weldon transition-power form
  `transMatrix_pow_eq_yeeWeldon`.
- **Section 4.3 (Burst or random erasure correcting code)**: `randOrBurstSet`,
  `randBurstBlockErasureProb` ($P_{\mathrm{rand,burst}}(n, a, b)$), inclusion–exclusion
  `randBurstBlockErasureProb_eq` (`\eqref{eq:randburst}`), `randInterBurstStartSet`,
  `randInterBurstStartProb` ($a_i$), window-matrix formula `randInterBurstStartProb_eq_windowMat`,
  intersection probability `measureReal_rand_inter_burst_eq` (`\eqref{eq:paintb}`), boundary
  identities and orderings, and the cyclic-code BEP upper bound
  `bep_cyclicCode_le_randBurstBlockErasureProb`.

## Source correspondence

In `GE_rev_v11_full.tex` (Section 4, lines 459–535):
- `\eqref{eq:prand}`: `randErasureSet`, `randBlockErasureProb`, `randBlockErasureProb_eq_sum`,
  `bep_mdsCode_eq_randBlockErasureProb`.
- `\eqref{eq:burstpart0}`, `\eqref{eq:burstpart}`, `\eqref{eq:Qdefn}`, `\eqref{eq:pburst}`:
  `burstErasureSet`, `burstBlockErasureProb`, `burstStartSet`, `burstStartProb`,
  `burstStartProb_eq_stepMatrix_pow`, `burstStartProb_eq_windowMat`, `burstBlockErasureProb_eq`,
  `bep_le_burstBlockErasureProb_of_burstCorrecting`.
- : `transMatrix_pow_eq_yeeWeldon`.
- `\eqref{eq:randburst}`, `\eqref{eq:paintb}`, and Section 4.3 inequalities/cyclic-code bound:
  `randOrBurstSet`, `randBurstBlockErasureProb`, `randBurstBlockErasureProb_eq`,
  `randInterBurstStartSet`, `randInterBurstStartProb`, `randInterBurstStartProb_eq_windowMat`,
  `measureReal_rand_inter_burst_eq`, `randBurstBlockErasureProb_one_left`,
  `randBurstBlockErasureProb_self`, `randBlockErasureProb_le_randBurstBlockErasureProb`,
  `randBurstBlockErasureProb_le_burstBlockErasureProb`,
  `bep_cyclicCode_le_randBurstBlockErasureProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_06921

open scoped BigOperators ENNReal Matrix Polynomial
open InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.InformationTheory

/-! ### Private partition and window-matrix helpers -/

private def firstErasureStartSet {n : ℕ} (P : (Fin n → Fin 2) → Prop) (i : Fin n) :
    Set (Fin n → Fin 2) :=
  {e | windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ P e}

private lemma mem_firstErasureStartSet_iff {n : ℕ} {P : (Fin n → Fin 2) → Prop} {i : Fin n}
    {e : Fin n → Fin 2} :
    e ∈ firstErasureStartSet P i ↔ windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ P e :=
  Iff.rfl

private lemma setOf_eq_zero_union_iUnion_firstErasureStartSet {n : ℕ}
    {P : (Fin n → Fin 2) → Prop} (hP0 : P 0) :
    {e : Fin n → Fin 2 | P e} = {0} ∪ ⋃ i : Fin n, firstErasureStartSet P i := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    mem_firstErasureStartSet_iff]
  constructor
  · intro he
    by_cases h0 : e = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < patternWeight e :=
        Nat.pos_of_ne_zero (mt (patternWeight_eq_zero_iff e).mp h0)
      have hne : (windowErasureFinset e 0 n).Nonempty := by
        rwa [← Finset.card_pos, ← windowWeight_def, ← patternWeight_def]
      let i := (windowErasureFinset e 0 n).min' hne
      have hi := (windowErasureFinset e 0 n).min'_mem hne
      rw [mem_windowErasureFinset_iff] at hi
      refine ⟨i, (windowWeight_eq_zero_iff e 0 i.1).mpr fun j _ hji hj1 ↦ ?_, hi.2.2, he⟩
      have hj_mem : j ∈ windowErasureFinset e 0 n :=
        (mem_windowErasureFinset_iff e 0 n j).mpr ⟨Nat.zero_le _, j.2, hj1⟩
      have hle := Fin.le_def.mp ((windowErasureFinset e 0 n).min'_le j hj_mem)
      omega
  · rintro (rfl | ⟨_, _, _, he⟩)
    · exact hP0
    · exact he

private lemma disjoint_singleton_zero_iUnion_firstErasureStartSet {n : ℕ}
    (P : (Fin n → Fin 2) → Prop) :
    Disjoint ({0} : Set (Fin n → Fin 2)) (⋃ i : Fin n, firstErasureStartSet P i) := by
  rw [Set.disjoint_left]
  intro e he0 hei
  simp only [Set.mem_singleton_iff] at he0
  simp only [Set.mem_iUnion, mem_firstErasureStartSet_iff] at hei
  rcases hei with ⟨i, _, hi, _⟩
  rw [he0, Pi.zero_apply] at hi
  exact absurd hi (by decide)

private lemma pairwise_disjoint_firstErasureStartSet {n : ℕ} (P : (Fin n → Fin 2) → Prop) :
    Pairwise (Function.onFun Disjoint (firstErasureStartSet P)) := by
  intro i j hij
  change Disjoint (firstErasureStartSet P i) (firstErasureStartSet P j)
  rw [Set.disjoint_left]
  intro e hi hj
  rw [mem_firstErasureStartSet_iff] at hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact (windowWeight_eq_zero_iff e 0 j.1).mp hj.1 i (Nat.zero_le _) hlt hi.2.1
  · exact (windowWeight_eq_zero_iff e 0 i.1).mp hi.1 j (Nat.zero_le _) hlt hj.2.1

private lemma measureReal_setOf_eq_zero_add_sum {n : ℕ} (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {P : (Fin n → Fin 2) → Prop} (hP0 : P 0) :
    (ch.stationaryErasureWindowMeasure hαβ n).real {e | P e} =
      goodErasureCountProb ch ch.stationaryGoodProb n 0 +
        badErasureCountProb ch ch.stationaryGoodProb n 0 +
        ∑ i : Fin n,
          (ch.stationaryErasureWindowMeasure hαβ n).real (firstErasureStartSet P i) := by
  have hpart := setOf_eq_zero_union_iUnion_firstErasureStartSet hP0
  have hdisj0 := disjoint_singleton_zero_iUnion_firstErasureStartSet P
  have hdisj_i := pairwise_disjoint_firstErasureStartSet P
  rw [hpart, measureReal_union hdisj0 MeasurableSet.of_discrete]
  have h0_eq : ({0} : Set (Fin n → Fin 2)) = {e | patternWeight e = 0} := by
    ext e
    simp [patternWeight_eq_zero_iff]
  have h0_prob :
      (ch.stationaryErasureWindowMeasure hαβ n).real {0} =
        goodErasureCountProb ch ch.stationaryGoodProb n 0 +
          badErasureCountProb ch ch.stationaryGoodProb n 0 := by
    rw [h0_eq, ← erasureCountProb_eq_measureReal, erasureCountProb_def]
  have hsum :
      (ch.stationaryErasureWindowMeasure hαβ n).real
          (⋃ i : Fin n, firstErasureStartSet P i) =
        ∑ i : Fin n,
          (ch.stationaryErasureWindowMeasure hαβ n).real (firstErasureStartSet P i) := by
    rw [Measure.real, measure_iUnion hdisj_i (fun _ ↦ MeasurableSet.of_discrete),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  rw [h0_prob, hsum]

private def burstPartition (n b : ℕ) (i : Fin n) : Fin 5 → ℕ
  | 0 => 0
  | 1 => i.1
  | 2 => i.1 + 1
  | 3 => i.1 + min b (n - i.1)
  | 4 => n

private lemma burstPartition_monotone {n b : ℕ} (hb : 1 ≤ b) (i : Fin n) :
    Monotone (burstPartition n b i) := by
  have hle : 1 ≤ min b (n - i.1) := le_min hb (by omega)
  have hadd : i.1 + min b (n - i.1) ≤ n := by omega
  intro j k hjk
  fin_cases j <;> fin_cases k <;> simp_all [burstPartition]

private lemma windowWeight_singleton_eq_one_iff {n : ℕ} (e : Fin n → Fin 2) (i : Fin n) :
    windowWeight e i.1 (i.1 + 1) = 1 ↔ e i = 1 := by
  rw [windowWeight_succ_right e (le_refl i.1) i.2, windowWeight_zero_of_ge e (le_refl i.1),
    zero_add, Fin.eta]
  split_ifs with h <;> simp [h]

private lemma burst_start_iff_windowWeights {n b : ℕ} (hb : 1 ≤ b) (i : Fin n)
    (e : Fin n → Fin 2) :
    (windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternSpan e ≤ b) ↔
      (windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ windowWeight e (i.1 + min b (n - i.1)) n = 0) := by
  let b' := min b (n - i.1)
  constructor
  · rintro ⟨hw0, hei, hspan⟩
    refine ⟨hw0, hei, (windowWeight_eq_zero_iff e (i.1 + b') n).mpr fun j hj1 _ hj_er ↦ ?_⟩
    have hb'_lt : b' = b := by
      change min b (n - i.1) = b
      have := j.2
      omega
    have hne : (windowErasureFinset e 0 n).Nonempty :=
      ⟨i, (mem_windowErasureFinset_iff e 0 n i).mpr ⟨Nat.zero_le _, i.2, hei⟩⟩
    have hi_mem : i ∈ windowErasureFinset e 0 n :=
      (mem_windowErasureFinset_iff e 0 n i).mpr ⟨Nat.zero_le _, i.2, hei⟩
    have hj_mem : j ∈ windowErasureFinset e 0 n :=
      (mem_windowErasureFinset_iff e 0 n j).mpr ⟨Nat.zero_le _, j.2, hj_er⟩
    have hmin_le := Fin.le_def.mp ((windowErasureFinset e 0 n).min'_le i hi_mem)
    have hle_max := Fin.le_def.mp ((windowErasureFinset e 0 n).le_max' j hj_mem)
    rw [patternSpan_def, windowSpan_def, dite_eq_left_of_eq_true (eq_true hne)] at hspan
    omega
  · rintro ⟨hw0, hei, htail⟩
    refine ⟨hw0, hei, ?_⟩
    rw [patternSpan_def]
    refine windowSpan_le_of_subset_Ico e (s₀ := i.1) fun j _ _ hj_er ↦ ?_
    have hge : i.1 ≤ j.1 := by
      by_contra hlt
      exact (windowWeight_eq_zero_iff e 0 i.1).mp hw0 j (Nat.zero_le _) (by omega) hj_er
    have hlt : j.1 < i.1 + b' := by
      by_contra hge'
      exact (windowWeight_eq_zero_iff e (i.1 + b') n).mp htail j (by omega) j.2 hj_er
    exact ⟨hge, by omega⟩

private lemma prob_burst_partition_window {n b : ℕ} (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (hb : 1 ≤ b) (i : Fin n) (W2 : Finset ℕ) :
    (ch.stationaryErasureWindowMeasure hαβ n).real
        {e : Fin n → Fin 2 |
          windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧
            windowWeight e (i.1 + 1) (i.1 + min b (n - i.1)) ∈ W2 ∧
            windowWeight e (i.1 + min b (n - i.1)) n = 0} =
      ![1, 1] ⬝ᵥ
        ((windowErasureCountMat ch (n - i.1 - min b (n - i.1)) 0 *
          (∑ k ∈ W2, windowErasureCountMat ch (min b (n - i.1) - 1) k) *
          ch.stepMatrix 1 * windowErasureCountMat ch i.1 0) *ᵥ ch.stationaryVec) := by
  let b' := min b (n - i.1)
  let p := burstPartition n b i
  let W : Fin 4 → Finset ℕ := ![{0}, {1}, W2, {0}]
  have hset :
      {e : Fin n → Fin 2 |
        windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧
          windowWeight e (i.1 + 1) (i.1 + b') ∈ W2 ∧ windowWeight e (i.1 + b') n = 0} =
      {e : Fin n → Fin 2 |
        ∀ j : Fin 4, windowWeight e (p j.castSucc) (p j.succ) ∈ W j} := by
    ext e
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ j
      fin_cases j
      · simpa [p, W, burstPartition] using h0
      · simpa [p, W, burstPartition, windowWeight_singleton_eq_one_iff] using h1
      · simpa [p, W, burstPartition] using h2
      · simpa [p, W, burstPartition] using h3
    · intro h
      have hj0 : windowWeight e 0 i.1 = 0 := by simpa [p, W, burstPartition] using h 0
      have hj1 : e i = 1 := by
        simpa [p, W, burstPartition, windowWeight_singleton_eq_one_iff] using h 1
      have hj2 : windowWeight e (i.1 + 1) (i.1 + b') ∈ W2 := by
        simpa [p, W, burstPartition] using h 2
      have hj3 : windowWeight e (i.1 + b') n = 0 := by
        simpa [p, W, burstPartition] using h 3
      exact ⟨hj0, hj1, hj2, hj3⟩
  have hprob := prob_forall_windowWeight_mem_eq_prod ch hαβ (n := n) p
    (burstPartition_monotone hb i) rfl rfl W
  rw [← hset] at hprob
  rw [hprob]
  have hb'1 : 1 ≤ b' := le_min hb (by omega)
  have hdiff0 : p 1 - p 0 = i.1 := by simp [p, burstPartition]
  have hdiff1 : p 2 - p 1 = 1 := by simp [p, burstPartition]
  have hdiff2 : p 3 - p 2 = b' - 1 := by
    change (i.1 + b') - (i.1 + 1) = b' - 1
    omega
  have hdiff3 : p 4 - p 3 = n - i.1 - b' := by
    change n - (i.1 + b') = n - i.1 - b'
    omega
  have hfold :
      Fin.foldl 4 (fun acc j ↦ (∑ k ∈ W j, windowErasureCountMat ch (p j.succ - p j.castSucc) k) *
        acc) 1 =
      windowErasureCountMat ch (n - i.1 - b') 0 *
        (∑ k ∈ W2, windowErasureCountMat ch (b' - 1) k) * ch.stepMatrix 1 *
        windowErasureCountMat ch i.1 0 := by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last,
      Fin.foldl_zero]
    change (∑ k ∈ W 3, windowErasureCountMat ch (p 4 - p 3) k) *
        ((∑ k ∈ W 2, windowErasureCountMat ch (p 3 - p 2) k) *
          ((∑ k ∈ W 1, windowErasureCountMat ch (p 2 - p 1) k) *
            ((∑ k ∈ W 0, windowErasureCountMat ch (p 1 - p 0) k) * 1))) = _
    have hW0 : (∑ k ∈ W 0, windowErasureCountMat ch (p 1 - p 0) k) =
        windowErasureCountMat ch i.1 0 := by
      rw [show W 0 = {0} from rfl, Finset.sum_singleton, hdiff0]
    have hW1 : (∑ k ∈ W 1, windowErasureCountMat ch (p 2 - p 1) k) = ch.stepMatrix 1 := by
      rw [show W 1 = {1} from rfl, Finset.sum_singleton, hdiff1]
      exact windowErasureCountMat_one ch 1
    have hW2 : (∑ k ∈ W 2, windowErasureCountMat ch (p 3 - p 2) k) =
        ∑ k ∈ W2, windowErasureCountMat ch (b' - 1) k := by
      rw [show W 2 = W2 from rfl, hdiff2]
    have hW3 : (∑ k ∈ W 3, windowErasureCountMat ch (p 4 - p 3) k) =
        windowErasureCountMat ch (n - i.1 - b') 0 := by
      rw [show W 3 = {0} from rfl, Finset.sum_singleton, hdiff3]
    rw [hW0, hW1, hW2, hW3, mul_one, mul_assoc, mul_assoc]
  rw [hfold]

/-! ### Section 4.1: Random erasure correcting block codes (`\eqref{eq:prand}`) -/

section RandomErasureCode

/-- Set `{e | a < patternWeight e}` of uncorrectable length-`n` erasure patterns for an
`a`-random-erasure correcting code. -/
def randErasureSet (n a : ℕ) : Set (Fin n → Fin 2) :=
  {e | a < patternWeight e}

/-- Definitional unfolding of `randErasureSet`. -/
lemma randErasureSet_def (n a : ℕ) :
    randErasureSet n a = {e | a < patternWeight e} := by rfl

@[simp]
theorem mem_randErasureSet_iff {n a : ℕ} {e : Fin n → Fin 2} :
    e ∈ randErasureSet n a ↔ a < patternWeight e := Iff.rfl

/-- Random-erasure block-erasure probability $P_{\mathrm{rand}}(n, a)$ over the stationary
Gilbert–Elliott channel `ch`. -/
def randBlockErasureProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a : ℕ) : ℝ :=
  blockErasureProb ch hαβ {e : Fin n → Fin 2 | patternWeight e ≤ a}

/-- Definitional unfolding of `randBlockErasureProb`. -/
lemma randBlockErasureProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a : ℕ) :
    randBlockErasureProb ch hαβ n a =
      blockErasureProb ch hαβ {e : Fin n → Fin 2 | patternWeight e ≤ a} := by rfl

/-- Measure representation $P_{\mathrm{rand}}(n, a) = \mathbb{P}(w(E_1^n) > a)$. -/
theorem randBlockErasureProb_eq_measureReal (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n a : ℕ) :
    randBlockErasureProb ch hαβ n a =
      (ch.stationaryErasureWindowMeasure hαβ n).real (randErasureSet n a) := by
  rw [randBlockErasureProb_def, blockErasureProb_compl_eq]
  congr 1
  ext e
  simp [randErasureSet_def]

/-- Exact sum representation (`\eqref{eq:prand}`):
$P_{\mathrm{rand}}(n, a) = \sum_{i=a+1}^n P(n, i)$. -/
theorem randBlockErasureProb_eq_sum (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a : ℕ) :
    randBlockErasureProb ch hαβ n a =
      ∑ i ∈ Finset.Icc (a + 1) n, erasureCountProb ch n i := by
  rw [randBlockErasureProb_eq_measureReal]
  have hunion : randErasureSet n a = ⋃ i ∈ Finset.Icc (a + 1) n, {e | patternWeight e = i} := by
    ext e
    simp only [mem_randErasureSet_iff, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq,
      exists_prop, exists_eq_right']
    have hle : patternWeight e ≤ n := by
      rw [patternWeight_def]
      exact windowWeight_le_card e 0 n
    omega
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc (a + 1) n : Set ℕ) fun i ↦
        {e : Fin n → Fin 2 | patternWeight e = i} := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro e hi hj
    rw [Set.mem_ofPred_eq] at hi hj
    exact hij (hi.symm.trans hj)
  rw [hunion, Measure.real,
    measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (erasureCountProb_eq_measureReal ch hαβ n i).symm

/-- Good/bad-state sum expansion (`\eqref{eq:prand}`):
$P_{\mathrm{rand}}(n, a) = \sum_{i=a+1}^n (g(n, i, \pi_g) + b(n, i, \pi_g))$. -/
theorem randBlockErasureProb_eq_sum_good_add_bad (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n a : ℕ) :
    randBlockErasureProb ch hαβ n a =
      ∑ i ∈ Finset.Icc (a + 1) n,
        (goodErasureCountProb ch ch.stationaryGoodProb n i +
          badErasureCountProb ch ch.stationaryGoodProb n i) := by
  rw [randBlockErasureProb_eq_sum]
  simp_rw [erasureCountProb_def]

/-- An $[n, n - a]$ MDS linear block code recovers an erasure pattern `e` from its complement
if and only if `patternWeight e ≤ a`. -/
theorem isSubsetRecoverableFromCompl_iff_patternWeight_le_of_isMDS {F : Type*} [Field F]
    [DecidableEq F] {n a : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C) (hdim : Module.finrank F C = n - a) (e : Fin n → Fin 2) :
    IsSubsetRecoverableFromCompl C (erasureSupport e) ↔ patternWeight e ≤ a := by
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hpos : 0 < Module.finrank F C := Module.finrank_pos
  have han : a < n := by omega
  constructor
  · intro hrec
    let S : Set (Fin n) := (erasureSupport e)ᶜ
    let _ := Fintype.ofFinite S
    let res : C →ₗ[F] (S → F) :=
      { toFun := fun c i ↦ c.1 i.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective res := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      apply Subtype.ext
      refine hrec.eq_zero c.2 fun i hi ↦ ?_
      exact congr_fun hc ⟨i, hi⟩
    have hfin_le : Module.finrank F C ≤ Module.finrank F (S → F) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at hfin_le
    have hsum := Set.ncard_add_ncard_compl (erasureSupport e)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← patternWeight_eq_ncard_erasureSupport]
      at hsum
    have hScard : S.ncard = (erasureSupport e)ᶜ.ncard := rfl
    omega
  · intro hw
    have hsub_card : (erasureSupport e).ncard ≤ a := by
      rwa [← patternWeight_eq_ncard_erasureSupport]
    have ha_card : a ≤ (Set.univ : Set (Fin n)).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    obtain ⟨t, hsub, _, ht_card⟩ :=
      Set.exists_subsuperset_card_eq (Set.subset_univ (erasureSupport e)) hsub_card ha_card
    have ht_eq : t.ncard = Fintype.card (Fin n) - Module.finrank F C := by
      rw [ht_card, Fintype.card_fin, hdim]
      omega
    have hbot := (TauCeti.isMDS_iff_forall_shorten_eq_bot hMDS.ne_bot).mp hMDS t ht_eq
    exact (isSubsetRecoverableFromCompl_iff_shorten_eq_bot.mpr hbot).anti hsub

/-- Exact BEP of an $[n, n - a]$ MDS linear block code over the stationary Gilbert–Elliott channel
`ch` equals $P_{\mathrm{rand}}(n, a)$. -/
theorem bep_mdsCode_eq_randBlockErasureProb (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {F : Type*} [Field F] [DecidableEq F] {n a : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = n - a) :
    blockErasureProb ch hαβ {e | IsSubsetRecoverableFromCompl C (erasureSupport e)} =
      randBlockErasureProb ch hαβ n a := by
  rw [randBlockErasureProb_def]
  congr 1
  ext e
  exact isSubsetRecoverableFromCompl_iff_patternWeight_le_of_isMDS hMDS hdim e

end RandomErasureCode

/-! ### Section 4.2: Burst erasure correcting block codes (`\eqref{eq:pburst}`) -/

section BurstErasureCode

/-- Set `{e | patternSpan e ≤ b}` of length-`n` erasure patterns with burst span at most `b`. -/
def burstErasureSet (n b : ℕ) : Set (Fin n → Fin 2) :=
  {e | patternSpan e ≤ b}

/-- Definitional unfolding of `burstErasureSet`. -/
lemma burstErasureSet_def (n b : ℕ) :
    burstErasureSet n b = {e | patternSpan e ≤ b} := by rfl

@[simp]
theorem mem_burstErasureSet_iff {n b : ℕ} {e : Fin n → Fin 2} :
    e ∈ burstErasureSet n b ↔ patternSpan e ≤ b := Iff.rfl

/-- Burst-erasure block-erasure probability $P_{\mathrm{burst}}(n, b)$ over the stationary
Gilbert–Elliott channel `ch`. -/
def burstBlockErasureProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n b : ℕ) : ℝ :=
  blockErasureProb ch hαβ (burstErasureSet n b)

/-- Definitional unfolding of `burstBlockErasureProb`. -/
lemma burstBlockErasureProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n b : ℕ) :
    burstBlockErasureProb ch hαβ n b = blockErasureProb ch hαβ (burstErasureSet n b) := by rfl

/-- Subset of length-`n` erasure patterns with span at most `b` whose first erasure occurs at
coordinate `i : Fin n`. -/
def burstStartSet (n b : ℕ) (i : Fin n) : Set (Fin n → Fin 2) :=
  {e | windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternSpan e ≤ b}

/-- Definitional unfolding of `burstStartSet`. -/
lemma burstStartSet_def (n b : ℕ) (i : Fin n) :
    burstStartSet n b i = {e | windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternSpan e ≤ b} := by rfl

@[simp]
theorem mem_burstStartSet_iff {n b : ℕ} {i : Fin n} {e : Fin n → Fin 2} :
    e ∈ burstStartSet n b i ↔ windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternSpan e ≤ b := Iff.rfl

/-- Probability $b_i$ that the first erasure occurs at index `i` and the pattern has span at most
`b`. -/
def burstStartProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) (n b : ℕ)
    (i : Fin n) : ℝ :=
  (ch.stationaryErasureWindowMeasure hαβ n).real (burstStartSet n b i)

/-- Definitional unfolding of `burstStartProb`. -/
lemma burstStartProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) (n b : ℕ)
    (i : Fin n) :
    burstStartProb ch hαβ n b i =
      (ch.stationaryErasureWindowMeasure hαβ n).real (burstStartSet n b i) := by rfl

/-- Partition of `burstErasureSet n b` by the index `i : Fin n` of the first erasure. -/
theorem burstErasureSet_eq_zero_union_iUnion_burstStartSet (n b : ℕ) :
    burstErasureSet n b = {0} ∪ ⋃ i : Fin n, burstStartSet n b i :=
  setOf_eq_zero_union_iUnion_firstErasureStartSet (by simp)

/-- `{0}` is disjoint from `⋃ i : Fin n, burstStartSet n b i`. -/
theorem disjoint_singleton_zero_iUnion_burstStartSet (n b : ℕ) :
    Disjoint ({0} : Set (Fin n → Fin 2)) (⋃ i : Fin n, burstStartSet n b i) :=
  disjoint_singleton_zero_iUnion_firstErasureStartSet _

/-- Distinct first-erasure sets `burstStartSet n b i` are pairwise disjoint. -/
theorem pairwise_disjoint_burstStartSet (n b : ℕ) :
    Pairwise (Function.onFun Disjoint (burstStartSet n b)) :=
  pairwise_disjoint_firstErasureStartSet _

/-- Window-matrix formula (`\eqref{eq:burstpart}`) for $b_i$ when `1 ≤ b`. -/
theorem burstStartProb_eq_windowMat (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    {n b : ℕ} (hb : 1 ≤ b) (i : Fin n) :
    let b' := min b (n - i.1)
    burstStartProb ch hαβ n b i =
      ![1, 1] ⬝ᵥ
        ((windowErasureCountMat ch (n - i.1 - b') 0 * ch.transMatrix ^ (b' - 1) *
          ch.stepMatrix 1 * windowErasureCountMat ch i.1 0) *ᵥ ch.stationaryVec) := by
  dsimp only
  let b' := min b (n - i.1)
  have hset :
      burstStartSet n b i =
        {e : Fin n → Fin 2 |
          windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧
            windowWeight e (i.1 + 1) (i.1 + b') ∈ Finset.Icc 0 (b' - 1) ∧
            windowWeight e (i.1 + b') n = 0} := by
    ext e
    simp only [mem_burstStartSet_iff, Set.mem_ofPred_eq, Finset.mem_Icc, Nat.zero_le, true_and]
    rw [burst_start_iff_windowWeights hb i]
    have hle : windowWeight e (i.1 + 1) (i.1 + b') ≤ b' - 1 := by
      have h1 : 1 ≤ b' := le_min hb (by omega)
      calc
        windowWeight e (i.1 + 1) (i.1 + b') ≤ (i.1 + b') - (i.1 + 1) := windowWeight_le_sub _ _ _
        _ = b' - 1 := by omega
    tauto
  have hsum_trans :
      (∑ k ∈ Finset.Icc 0 (b' - 1), windowErasureCountMat ch (b' - 1) k) =
        ch.transMatrix ^ (b' - 1) := by
    rw [← GilbertElliottChannel.sum_stepProd_eq_transMatrix_pow]
    simp_rw [windowErasureCountMat_eq_sum_stepProd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hw_le : patternWeight e ≤ b' - 1 := by
      rw [patternWeight_def]
      exact windowWeight_le_card e 0 (b' - 1)
    rw [Finset.sum_eq_single (patternWeight e)]
    · simp
    · intro k _ hk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw_le⟩) h
  rw [burstStartProb_def, hset, prob_burst_partition_window ch hαβ hb i (Finset.Icc 0 (b' - 1)),
    hsum_trans]

/-- Step-matrix power formula (`\eqref{eq:burstpart0}`) for $b_i$ when `1 ≤ b`. -/
theorem burstStartProb_eq_stepMatrix_pow (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n b : ℕ} (hb : 1 ≤ b) (i : Fin n) :
    let b' := min b (n - i.1)
    burstStartProb ch hαβ n b i =
      ![1, 1] ⬝ᵥ
        ((ch.stepMatrix 0 ^ (n - i.1 - b') * ch.transMatrix ^ (b' - 1) *
          ch.stepMatrix 1 * ch.stepMatrix 0 ^ i.1) *ᵥ ch.stationaryVec) := by
  dsimp only
  rw [burstStartProb_eq_windowMat ch hαβ hb i, windowErasureCountMat_zero_erasure,
    windowErasureCountMat_zero_erasure]

/-- Burst BEP identity (`\eqref{eq:pburst}`):
$P_{\mathrm{burst}}(n, b) = 1 - g(n, 0, \pi_g) - b(n, 0, \pi_g) - \sum_{i=1}^n b_i$. -/
theorem burstBlockErasureProb_eq (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n b : ℕ) :
    burstBlockErasureProb ch hαβ n b =
      1 - goodErasureCountProb ch ch.stationaryGoodProb n 0 -
        badErasureCountProb ch ch.stationaryGoodProb n 0 -
        ∑ i : Fin n, burstStartProb ch hαβ n b i := by
  rw [burstBlockErasureProb_def, blockErasureProb_def]
  have hmeas := measureReal_setOf_eq_zero_add_sum ch hαβ
    (P := fun e : Fin n → Fin 2 ↦ patternSpan e ≤ b) (by simp)
  change 1 - (ch.stationaryErasureWindowMeasure hαβ n).real {e | patternSpan e ≤ b} = _
  rw [hmeas]
  simp only [burstStartProb_def, burstStartSet_def, firstErasureStartSet]
  ring

/-- BEP of any `b`-burst erasure correcting linear code is upper bounded by
$P_{\mathrm{burst}}(n, b)$. -/
theorem bep_le_burstBlockErasureProb_of_burstCorrecting (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {F : Type*} [Field F] {n b : ℕ}
    {C : TauCeti.LinearCode F (Fin n)}
    (hburst : ∀ e : Fin n → Fin 2, patternSpan e ≤ b →
      IsSubsetRecoverableFromCompl C (erasureSupport e)) :
    blockErasureProb ch hαβ {e | IsSubsetRecoverableFromCompl C (erasureSupport e)} ≤
      burstBlockErasureProb ch hαβ n b :=
  blockErasureProb_anti ch hαβ fun _ he ↦ hburst _ he

/-- Yee–Weldon transition matrix power form. -/
theorem transMatrix_pow_eq_yeeWeldon (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (i : ℕ) :
    let ρ := 1 - ch.alpha - ch.beta
    let μ := ch.alpha / (ch.alpha + ch.beta)
    ch.transMatrix ^ i =
      Matrix.of ![![1 - μ * (1 - ρ ^ i), (1 - μ) * (1 - ρ ^ i)],
        ![μ * (1 - ρ ^ i), 1 - (1 - μ) * (1 - ρ ^ i)]] :=
  ch.transMatrix_pow hαβ i

end BurstErasureCode

/-! ### Section 4.3: Burst or random erasure correcting block codes (`\eqref{eq:randburst}`) -/

section RandOrBurstCode

/-- Set `{e | patternWeight e ≤ a} ∪ {e | patternSpan e ≤ b}` of length-`n` erasure patterns
with weight at most `a` or burst span at most `b`. -/
def randOrBurstSet (n a b : ℕ) : Set (Fin n → Fin 2) :=
  {e | patternWeight e ≤ a} ∪ {e | patternSpan e ≤ b}

/-- Definitional unfolding of `randOrBurstSet`. -/
lemma randOrBurstSet_def (n a b : ℕ) :
    randOrBurstSet n a b = {e | patternWeight e ≤ a} ∪ {e | patternSpan e ≤ b} := by rfl

@[simp]
theorem mem_randOrBurstSet_iff {n a b : ℕ} {e : Fin n → Fin 2} :
    e ∈ randOrBurstSet n a b ↔ patternWeight e ≤ a ∨ patternSpan e ≤ b := Iff.rfl

/-- Block-erasure probability $P_{\mathrm{rand,burst}}(n, a, b)$ of a code correcting all patterns
of weight at most `a` or burst span at most `b`. -/
def randBurstBlockErasureProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b : ℕ) : ℝ :=
  blockErasureProb ch hαβ (randOrBurstSet n a b)

/-- Definitional unfolding of `randBurstBlockErasureProb`. -/
lemma randBurstBlockErasureProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b : ℕ) :
    randBurstBlockErasureProb ch hαβ n a b = blockErasureProb ch hαβ (randOrBurstSet n a b) := by
  rfl

/-- Inclusion–exclusion identity (`\eqref{eq:randburst}`):
$P_{\mathrm{rand,burst}}(n, a, b) = P_{\mathrm{rand}}(n, a) + P_{\mathrm{burst}}(n, b) - 1 +
\mathbb{P}(A \cap B)$. -/
theorem randBurstBlockErasureProb_eq (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b : ℕ) :
    randBurstBlockErasureProb ch hαβ n a b =
      randBlockErasureProb ch hαβ n a + burstBlockErasureProb ch hαβ n b - 1 +
        (ch.stationaryErasureWindowMeasure hαβ n).real
          ({e | patternWeight e ≤ a} ∩ {e | patternSpan e ≤ b}) := by
  rw [randBurstBlockErasureProb_def, randOrBurstSet_def, randBlockErasureProb_def,
    burstBlockErasureProb_def, burstErasureSet_def, blockErasureProb_def, blockErasureProb_def,
    blockErasureProb_def]
  have hie := measureReal_union_add_inter
    (μ := ch.stationaryErasureWindowMeasure hαβ n)
    (s := ({e : Fin n → Fin 2 | patternWeight e ≤ a}))
    (t := ({e : Fin n → Fin 2 | patternSpan e ≤ b}))
    MeasurableSet.of_discrete
  linarith

/-- Subset of `{e | patternWeight e ≤ a} ∩ {e | patternSpan e ≤ b}` whose first erasure occurs at
coordinate `i : Fin n`. -/
def randInterBurstStartSet (n a b : ℕ) (i : Fin n) : Set (Fin n → Fin 2) :=
  {e | windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternWeight e ≤ a ∧ patternSpan e ≤ b}

/-- Definitional unfolding of `randInterBurstStartSet`. -/
lemma randInterBurstStartSet_def (n a b : ℕ) (i : Fin n) :
    randInterBurstStartSet n a b i =
      {e | windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternWeight e ≤ a ∧ patternSpan e ≤ b} := by
  rfl

@[simp]
theorem mem_randInterBurstStartSet_iff {n a b : ℕ} {i : Fin n} {e : Fin n → Fin 2} :
    e ∈ randInterBurstStartSet n a b i ↔
      windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternWeight e ≤ a ∧ patternSpan e ≤ b := Iff.rfl

/-- Probability $a_i$ that the first erasure occurs at index `i`, total weight is at most `a`, and
burst span is at most `b`. -/
def randInterBurstStartProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b : ℕ) (i : Fin n) : ℝ :=
  (ch.stationaryErasureWindowMeasure hαβ n).real (randInterBurstStartSet n a b i)

/-- Definitional unfolding of `randInterBurstStartProb`. -/
lemma randInterBurstStartProb_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta)
    (n a b : ℕ) (i : Fin n) :
    randInterBurstStartProb ch hαβ n a b i =
      (ch.stationaryErasureWindowMeasure hαβ n).real (randInterBurstStartSet n a b i) := by rfl

/-- Window-matrix formula for $a_i$ (`randInterBurstStartProb`) when `1 ≤ a` and `1 ≤ b`. -/
theorem randInterBurstStartProb_eq_windowMat (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin n) :
    let b' := min b (n - i.1)
    let M := ∑ i3 ∈ Finset.Icc 0 (min (a - 1) (b' - 1)), windowErasureCountMat ch (b' - 1) i3
    randInterBurstStartProb ch hαβ n a b i =
      ![1, 1] ⬝ᵥ
        ((windowErasureCountMat ch (n - i.1 - b') 0 * M * ch.stepMatrix 1 *
          windowErasureCountMat ch i.1 0) *ᵥ ch.stationaryVec) := by
  dsimp only
  let b' := min b (n - i.1)
  let W2 := Finset.Icc 0 (min (a - 1) (b' - 1))
  have hb'1 : 1 ≤ b' := le_min hb (by omega)
  have hb'_le : b' ≤ n - i.1 := min_le_right _ _
  have hadd : i.1 + b' ≤ n := by omega
  have hset :
      randInterBurstStartSet n a b i =
        {e : Fin n → Fin 2 |
          windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧
            windowWeight e (i.1 + 1) (i.1 + b') ∈ W2 ∧ windowWeight e (i.1 + b') n = 0} := by
    ext e
    simp only [mem_randInterBurstStartSet_iff, Set.mem_ofPred_eq, Finset.mem_Icc, Nat.zero_le,
      true_and, le_min_iff, W2]
    have hsplit :
        (windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧ patternWeight e ≤ a ∧ patternSpan e ≤ b) ↔
          (windowWeight e 0 i.1 = 0 ∧ e i = 1 ∧
            windowWeight e (i.1 + 1) (i.1 + b') ≤ a - 1 ∧
            windowWeight e (i.1 + b') n = 0) := by
      have hwt_eq : windowWeight e 0 i.1 = 0 → e i = 1 → windowWeight e (i.1 + b') n = 0 →
          patternWeight e = 1 + windowWeight e (i.1 + 1) (i.1 + b') := by
        intro hw0 hei htail
        rw [patternWeight_def, windowWeight_split e (Nat.zero_le _) hadd, htail, add_zero,
          windowWeight_split e (Nat.zero_le (i.1 + 1)) (by omega),
          windowWeight_split e (Nat.zero_le i.1) (Nat.le_succ i.1), hw0, zero_add,
          (windowWeight_singleton_eq_one_iff e i).mpr hei]
      constructor
      · rintro ⟨hw0, hei, hwa, hspan⟩
        have htail : windowWeight e (i.1 + b') n = 0 :=
          ((burst_start_iff_windowWeights hb i e).mp ⟨hw0, hei, hspan⟩).2.2
        have hw_eq := hwt_eq hw0 hei htail
        exact ⟨hw0, hei, by omega, htail⟩
      · rintro ⟨hw0, hei, hwa', htail⟩
        have hspan : patternSpan e ≤ b :=
          ((burst_start_iff_windowWeights hb i e).mpr ⟨hw0, hei, htail⟩).2.2
        have hw_eq := hwt_eq hw0 hei htail
        exact ⟨hw0, hei, by omega, hspan⟩
    rw [hsplit]
    have hw_le_b' : windowWeight e (i.1 + 1) (i.1 + b') ≤ b' - 1 := by
      calc
        windowWeight e (i.1 + 1) (i.1 + b') ≤ (i.1 + b') - (i.1 + 1) := windowWeight_le_sub _ _ _
        _ = b' - 1 := by omega
    tauto
  rw [randInterBurstStartProb_def, hset, prob_burst_partition_window ch hαβ hb i W2]

/-- Partition formula (`\eqref{eq:paintb}`) for $\mathbb{P}(A \cap B)$. -/
theorem measureReal_rand_inter_burst_eq (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n a b : ℕ) :
    (ch.stationaryErasureWindowMeasure hαβ n).real
        ({e | patternWeight e ≤ a} ∩ {e | patternSpan e ≤ b}) =
      goodErasureCountProb ch ch.stationaryGoodProb n 0 +
        badErasureCountProb ch ch.stationaryGoodProb n 0 +
        ∑ i : Fin n, randInterBurstStartProb ch hαβ n a b i := by
  have hP0 : (patternWeight (0 : Fin n → Fin 2) ≤ a ∧ patternSpan (0 : Fin n → Fin 2) ≤ b) := by
    simp
  have hmeas := measureReal_setOf_eq_zero_add_sum ch hαβ
    (P := fun e : Fin n → Fin 2 ↦ patternWeight e ≤ a ∧ patternSpan e ≤ b) hP0
  have hinter :
      ({e : Fin n → Fin 2 | patternWeight e ≤ a} ∩ {e | patternSpan e ≤ b}) =
        {e | patternWeight e ≤ a ∧ patternSpan e ≤ b} := rfl
  rw [hinter, hmeas]
  rfl

/-- Boundary identity $P_{\mathrm{rand,burst}}(n, 1, b) = P_{\mathrm{burst}}(n, b)$ for
`1 ≤ b`. -/
theorem randBurstBlockErasureProb_one_left (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n b : ℕ} (hb : 1 ≤ b) :
    randBurstBlockErasureProb ch hαβ n 1 b = burstBlockErasureProb ch hαβ n b := by
  rw [randBurstBlockErasureProb_def, burstBlockErasureProb_def]
  congr 1
  ext e
  simp only [mem_randOrBurstSet_iff, mem_burstErasureSet_iff, or_iff_right_iff_imp]
  intro hw
  by_cases h0 : e = 0
  · subst h0
    simp
  · have hpos : 0 < patternWeight e :=
      Nat.pos_of_ne_zero (mt (patternWeight_eq_zero_iff e).mp h0)
    have hw1 : patternWeight e = 1 := by omega
    have hne : (windowErasureFinset e 0 n).Nonempty := by
      rwa [← Finset.card_pos, ← windowWeight_def, ← patternWeight_def]
    have hcard : (windowErasureFinset e 0 n).card = 1 := by
      rwa [← windowWeight_def, ← patternWeight_def]
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard
    have hmax_mem : (windowErasureFinset e 0 n).max' hne ∈ ({i} : Finset (Fin n)) :=
      hi_eq ▸ (windowErasureFinset e 0 n).max'_mem hne
    have hmin_mem : (windowErasureFinset e 0 n).min' hne ∈ ({i} : Finset (Fin n)) :=
      hi_eq ▸ (windowErasureFinset e 0 n).min'_mem hne
    simp only [Finset.mem_singleton] at hmax_mem hmin_mem
    rw [patternSpan_def, windowSpan_def, dite_eq_left_of_eq_true (eq_true hne),
      hmax_mem, hmin_mem]
    omega

/-- Boundary identity $P_{\mathrm{rand,burst}}(n, b, b) = P_{\mathrm{rand}}(n, b)$. -/
theorem randBurstBlockErasureProb_self (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n b : ℕ) :
    randBurstBlockErasureProb ch hαβ n b b = randBlockErasureProb ch hαβ n b := by
  rw [randBurstBlockErasureProb_def, randBlockErasureProb_def]
  congr 1
  ext e
  simp only [mem_randOrBurstSet_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
  intro hspan
  rw [patternWeight_def, patternSpan_def] at *
  exact (windowWeight_le_windowSpan e 0 n).trans hspan

/-- Lower comparison $P_{\mathrm{rand}}(n, b) \le P_{\mathrm{rand,burst}}(n, a, b)$ for
`a ≤ b`. -/
theorem randBlockErasureProb_le_randBurstBlockErasureProb (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    randBlockErasureProb ch hαβ n b ≤ randBurstBlockErasureProb ch hαβ n a b := by
  rw [randBlockErasureProb_def, randBurstBlockErasureProb_def]
  refine blockErasureProb_anti ch hαβ fun e he ↦ ?_
  rcases he with hw | hspan
  · exact hw.trans hab
  · simp only [Set.mem_ofPred_eq] at hspan ⊢
    rw [patternWeight_def, patternSpan_def] at *
    exact (windowWeight_le_windowSpan e 0 n).trans hspan

/-- Upper comparison $P_{\mathrm{rand,burst}}(n, a, b) \le P_{\mathrm{burst}}(n, b)$. -/
theorem randBurstBlockErasureProb_le_burstBlockErasureProb (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n a b : ℕ) :
    randBurstBlockErasureProb ch hαβ n a b ≤ burstBlockErasureProb ch hαβ n b := by
  rw [randBurstBlockErasureProb_def, burstBlockErasureProb_def]
  exact blockErasureProb_anti ch hαβ fun _ hspan ↦ Or.inr hspan

private lemma cyclicShiftEquiv_symm_mem_of_isCyclic {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {C : TauCeti.LinearCode F (Fin n)} (hcyc : TauCeti.IsCyclicCode C) {v : Fin n → F}
    (hv : v ∈ C) :
    (TauCeti.cyclicShiftEquiv F n).symm v ∈ C := by
  have hpow : ∀ (k : ℕ) {u : Fin n → F}, u ∈ C → ((TauCeti.cyclicShiftEquiv F n) ^ k) u ∈ C := by
    intro k
    induction k with
    | zero =>
      intro u hu
      simpa using hu
    | succ k ih =>
      intro u hu
      rw [pow_succ', mul_apply_eq_comp]
      exact hcyc _ (ih hu)
  have hsymm :
      (TauCeti.cyclicShiftEquiv F n).symm v =
        ((TauCeti.cyclicShiftEquiv F n) ^ (n - 1)) v := by
    apply (TauCeti.cyclicShiftEquiv F n).injective
    rw [LinearEquiv.apply_symm_apply, ← mul_apply_eq_comp, ← pow_succ']
    have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [hn, TauCeti.cyclicShiftEquiv_pow_self]
    rfl
  rw [hsymm]
  exact hpow (n - 1) hv

private lemma cyclicShiftEquiv_symm_pow_apply {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (k : ℕ) (v : Fin n → F) (j : Fin n) :
    ((TauCeti.cyclicShiftEquiv F n).symm ^ k) v j =
      v ⟨(j.1 + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction k generalizing j with
  | zero =>
    simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_symm_apply, ih,
      TauCeti.cyclicShiftPerm_apply_val]
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [Nat.mod_add_mod]
    ring_nf

/-- Any linear block code with minimum Hamming distance at least `a + 1` recovers every erasure
pattern of weight at most `a`. -/
theorem isSubsetRecoverableFromCompl_of_patternWeight_le_of_le_hammingMinDist
    {F : Type*} [Field F] [DecidableEq F] {n a : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (hdist : a + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) {e : Fin n → Fin 2}
    (hw : patternWeight e ≤ a) :
    IsSubsetRecoverableFromCompl C (erasureSupport e) := by
  let s : Set (Fin n) := (erasureSupport e)ᶜ
  have hsc : sᶜ.ncard < (C : Set (Fin n → F)).hammingMinDist := by
    rw [compl_compl, ← patternWeight_eq_ncard_erasureSupport]
    omega
  have hinj := Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hsc
  rw [isSubsetRecoverableFromCompl_iff_ker]
  intro c hc hcompl
  have heq : (⟨c, hc⟩ : C) = (0 : C) := hinj (funext fun i ↦ hcompl i.1 i.2)
  exact congrArg Subtype.val heq

/-- Any cyclic linear code of length `n ≠ 0` and dimension `n - b` recovers every erasure pattern
of burst span at most `b`. -/
theorem isSubsetRecoverableFromCompl_of_patternSpan_le_of_isCyclicCode {F : Type*} [Field F]
    {n b : ℕ} [NeZero n] {C : TauCeti.LinearCode F (Fin n)}
    (hcyc : TauCeti.IsCyclicCode C) (hdim : Module.finrank F C = n - b)
    {e : Fin n → Fin 2} (hspan : patternSpan e ≤ b) :
    IsSubsetRecoverableFromCompl C (erasureSupport e) := by
  by_cases hbot : C = ⊥
  · rw [hbot]
    exact isSubsetRecoverableFromCompl_bot _
  · obtain ⟨g, ⟨_, hg_dvd, rfl⟩, -⟩ :=
      InformationTheory.existsUnique_monic_dvd_cyclicCodeOfGenPoly hcyc
    have hfin := TauCeti.finrank_cyclicCodeOfGenPoly hg_dvd
    have hgn := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg_dvd
    have hnt : Nontrivial (TauCeti.cyclicCodeOfGenPoly n g) :=
      Submodule.nontrivial_iff_ne_bot.mpr hbot
    have hpos : 0 < Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) := Module.finrank_pos
    have hgb : g.natDegree = b := by omega
    rw [isSubsetRecoverableFromCompl_iff_ker]
    intro c hc hcompl
    by_cases he0 : e = 0
    · ext i
      exact hcompl i (by simp [he0])
    · have hpos_wt : 0 < patternWeight e :=
        Nat.pos_of_ne_zero (mt (patternWeight_eq_zero_iff e).mp he0)
      have hne : (windowErasureFinset e 0 n).Nonempty := by
        rwa [← Finset.card_pos, ← windowWeight_def, ← patternWeight_def]
      let imin := (windowErasureFinset e 0 n).min' hne
      let c' : Fin n → F := ((TauCeti.cyclicShiftEquiv F n).symm ^ imin.1) c
      have hc'mem : c' ∈ TauCeti.cyclicCodeOfGenPoly n g := by
        have hpow_symm : ∀ (k : ℕ) {u : Fin n → F},
            u ∈ TauCeti.cyclicCodeOfGenPoly n g →
              ((TauCeti.cyclicShiftEquiv F n).symm ^ k) u ∈ TauCeti.cyclicCodeOfGenPoly n g := by
          intro k
          induction k with
          | zero =>
            intro u hu
            simpa using hu
          | succ k ih =>
            intro u hu
            rw [pow_succ', mul_apply_eq_comp]
            exact cyclicShiftEquiv_symm_mem_of_isCyclic hcyc (ih hu)
        exact hpow_symm imin.1 hc
      have hsupp_c' : ∀ j : Fin n, b ≤ j.1 → c' j = 0 := by
        intro j hjb
        have hval : c' j = c ⟨(j.1 + imin.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
          cyclicShiftEquiv_symm_pow_apply imin.1 c j
        rw [hval]
        refine hcompl _ ?_
        rw [mem_erasureSupport_iff]
        intro her
        have hmem :
            (⟨(j.1 + imin.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) ∈
              windowErasureFinset e 0 n :=
          (mem_windowErasureFinset_iff e 0 n _).mpr
            ⟨Nat.zero_le _, Nat.mod_lt _ (NeZero.pos n), her⟩
        have hmin_le : imin.1 ≤ (j.1 + imin.1) % n :=
          Fin.le_def.mp ((windowErasureFinset e 0 n).min'_le _ hmem)
        have hle_max : (j.1 + imin.1) % n ≤ ((windowErasureFinset e 0 n).max' hne).1 :=
          Fin.le_def.mp ((windowErasureFinset e 0 n).le_max' _ hmem)
        rw [patternSpan_def, windowSpan_def, dite_eq_left_of_eq_true (eq_true hne)] at hspan
        have hlt_b : (j.1 + imin.1) % n < imin.1 + b := by omega
        by_cases hwrap : j.1 + imin.1 < n
        · rw [Nat.mod_eq_of_lt hwrap] at hlt_b
          omega
        · have hj_lt := j.2
          have hi_lt := imin.2
          have hlt_imin : j.1 + imin.1 - n < imin.1 := by omega
          have hmod : (j.1 + imin.1) % n = j.1 + imin.1 - n := by
            rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hwrap), Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hmin_le
          exact absurd hmin_le (not_le_of_gt hlt_imin)
      have hc'0 : c' = 0 := by
        by_contra hc'ne
        have hpoly_ne : TauCeti.codewordToPoly c' ≠ 0 := fun h ↦
          hc'ne (TauCeti.codewordToPoly_injective (by simpa using h))
        have hcoeff0 : ∀ k : ℕ, b ≤ k → (TauCeti.codewordToPoly c').coeff k = 0 := by
          intro k hkb
          by_cases hkn : k < n
          · exact (TauCeti.coeff_codewordToPoly c' ⟨k, hkn⟩).trans (hsupp_c' ⟨k, hkn⟩ hkb)
          · exact TauCeti.coeff_codewordToPoly_of_ge c' (Nat.le_of_not_lt hkn)
        have hlt_deg : (TauCeti.codewordToPoly c').natDegree < b := by
          by_contra hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hpoly_ne
            (hcoeff0 _ (Nat.le_of_not_lt hge))
        have hdvd_deg : g.natDegree ≤ (TauCeti.codewordToPoly c').natDegree :=
          Polynomial.natDegree_le_of_dvd (TauCeti.mem_cyclicCodeOfGenPoly.mp hc'mem) hpoly_ne
        omega
      exact ((TauCeti.cyclicShiftEquiv F n).symm ^ imin.1).injective (by simpa [c'] using hc'0)

/-- BEP upper bound for cyclic codes with parameters `[n, n - b, d_min ≥ a + 1]`:
$\mathrm{BEP}(\mathcal{C}) \le P_{\mathrm{rand,burst}}(n, a, b)$. -/
theorem bep_cyclicCode_le_randBurstBlockErasureProb (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {F : Type*} [Field F] [DecidableEq F] {n a b : ℕ}
    [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hcyc : TauCeti.IsCyclicCode C)
    (hdim : Module.finrank F C = n - b)
    (hdist : a + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    blockErasureProb ch hαβ {e | IsSubsetRecoverableFromCompl C (erasureSupport e)} ≤
      randBurstBlockErasureProb ch hαβ n a b := by
  rw [randBurstBlockErasureProb_def]
  refine blockErasureProb_anti ch hαβ fun e he ↦ ?_
  rcases he with hw | hspan
  · exact isSubsetRecoverableFromCompl_of_patternWeight_le_of_le_hammingMinDist hdist hw
  · exact isSubsetRecoverableFromCompl_of_patternSpan_le_of_isCyclicCode hcyc hdim hspan

end RandOrBurstCode

end Papers.arxiv_2005_06921
