module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2510_07867.Defs

import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Randomized Uniform-Outlier Attack, Block-Hit Concentration, and MoM Lower-Bound Core

This module constructs the canonical product probability space for the randomized uniform-$s$
adversarial contamination attack and proves the combinatorial and probabilistic lower-bound lemmas
from Appendix B of Xabier de Juan and Santiago Mazuelas, *"On the Optimality of the Median-of-Means
Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS 2025).

## Main declarations

- `Papers.«arxiv-2510.07867».UniformAttackSpace`,
  `Papers.«arxiv-2510.07867».uniformAttackMeasure`,
  `Papers.«arxiv-2510.07867».cleanEvalLB`,
  `Papers.«arxiv-2510.07867».attackShiftSample`,
  `Papers.«arxiv-2510.07867».isAlphaContaminated_attackShiftSample`: product probability carrier
  pairing i.i.d. clean samples with a uniformly chosen $s$-subset of outlier coordinates shifted
  above the clean $\ell_1$ norm.
- `Papers.«arxiv-2510.07867».lowCleanBlockHitCount`,
  `Papers.«arxiv-2510.07867».contaminated_low_blocks_prob_pos_of_dvd`,
  `Papers.«arxiv-2510.07867».contaminated_low_blocks_prob_pos`: count $Z_\alpha$ of outlier-hit
  blocks among the $\lceil k / 2 \rceil$ lowest clean-mean blocks and constant-probability lower
  bounds under both exact divisibility ($C_1 > 3$) and arbitrary integer block partitions
  ($C_1 > 4 / (1 - e^{-1/2})$).
- `Papers.«arxiv-2510.07867».lt_medianOfMeans_attackShiftSample_of_hit_and_clean_le`: deterministic
  order-statistic shift lemma connecting `lowCleanBlockHitCount` to the post-attack MoM estimator.

## Source correspondence

- Lemma B.1 (`\label{lemma:blocks}`, `apendice.tex:340-408`) -> `lowCleanBlockHitCount`,
  `contaminated_low_blocks_prob_pos_of_dvd`, `contaminated_low_blocks_prob_pos`

## Formalization notes

- Lemma B.1 (`apendice.tex:340-408`) writes $\binom{n - \alpha n}{m} / \binom{n}{m}$ and uses
  $m < 1 / (2 \alpha)$ (`apendice.tex:390`) without stating $2 \alpha n < k$ in the lemma header;
  when $k \nmid n$ or $\alpha n \notin \mathbb{N}$, integer rounding $s = \lfloor \alpha n \rfloor$
  and $m = \lfloor n / k \rfloor$ introduces at most a factor of $4$, yielding the sharp threshold
  $C_1 > 4 / (1 - e^{-1/2})$ alongside $C_1 > 3$ in the exact-divisibility case. Both forms are
  proved here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Randomized Uniform-$s$ Adversarial Attack Carrier -/

/-- Product sample space pairing a clean sample tuple `x : Fin n → ℝ` with a subset `S ⊆ Fin n` of
exact cardinality `s` representing the outlier coordinates selected by the adversary. -/
abbrev UniformAttackSpace (n s : ℕ) : Type :=
  (Fin n → ℝ) × {S : Finset (Fin n) // S.card = s}

/-- Product probability measure `(Measure.pi fun _ ↦ p).prod (uniformOn Set.univ)` drawing $n$
i.i.d. clean samples from `p` independently of a uniformly random $s$-subset of `Fin n`. -/
noncomputable def uniformAttackMeasure (p : Measure ℝ) (n s : ℕ) :
    Measure (UniformAttackSpace n s) :=
  (Measure.pi fun _ : Fin n ↦ p).prod (uniformOn Set.univ)

lemma uniformAttackMeasure_def (p : Measure ℝ) (n s : ℕ) :
    uniformAttackMeasure p n s = (Measure.pi fun _ : Fin n ↦ p).prod (uniformOn Set.univ) := by
  rfl

/-- Coordinate projection extracting the $j$-th clean observation on `UniformAttackSpace n s`. -/
def cleanEvalLB {n s : ℕ} (j : Fin n) (ω : UniformAttackSpace n s) : ℝ :=
  ω.1 j

@[simp]
lemma cleanEvalLB_apply {n s : ℕ} (j : Fin n) (ω : UniformAttackSpace n s) :
    cleanEvalLB j ω = ω.1 j := by
  rfl

/-- Adversarial sample modification replacing every selected outlier coordinate $j \in S$ by
$(\sum_{l=1}^n |x_l|) + \mathrm{shift}$ while leaving all coordinates $j \notin S$ unchanged. -/
noncomputable def attackShiftSample {n s : ℕ} (shift : ℝ) (ω : UniformAttackSpace n s)
    (j : Fin n) : ℝ :=
  if j ∈ ω.2.1 then (∑ l : Fin n, |ω.1 l|) + shift else ω.1 j

lemma attackShiftSample_def {n s : ℕ} (shift : ℝ) (ω : UniformAttackSpace n s) (j : Fin n) :
    attackShiftSample shift ω j =
      if j ∈ ω.2.1 then (∑ l : Fin n, |ω.1 l|) + shift else ω.1 j := by
  rfl

private def equivSubtypeCardPowerset {n s : ℕ} :
    {S : Finset (Fin n) // S.card = s} ≃
      {S : Finset (Fin n) // S ∈ Finset.univ.powersetCard s} where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_subtype_card_eq_choose (n s : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = s} = n.choose s := by
  rw [Fintype.card_congr equivSubtypeCardPowerset, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Whenever `s ≤ n`, `{S : Finset (Fin n) // S.card = s}` is nonempty. -/
lemma nonempty_subtype_card_of_le {n s : ℕ} (hs : s ≤ n) :
    Nonempty {S : Finset (Fin n) // S.card = s} := by
  rw [← Fintype.card_pos_iff, card_subtype_card_eq_choose]
  exact Nat.choose_pos hs

lemma isProbabilityMeasure_uniformOn_subtype_card {n s : ℕ} (hs : s ≤ n) :
    IsProbabilityMeasure (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})) := by
  have _ : Nonempty {S : Finset (Fin n) // S.card = s} := nonempty_subtype_card_of_le hs
  exact ⟨uniformOn_self Set.finite_univ Set.univ_nonempty⟩

/-- Whenever `p` is a probability measure and `s ≤ n`, `uniformAttackMeasure p n s` is a
probability measure. -/
lemma isProbabilityMeasure_uniformAttackMeasure (p : Measure ℝ) [IsProbabilityMeasure p]
    {n s : ℕ} (hs : s ≤ n) :
    IsProbabilityMeasure (uniformAttackMeasure p n s) := by
  rw [uniformAttackMeasure_def]
  have _ := isProbabilityMeasure_uniformOn_subtype_card hs
  infer_instance

/-- The uniform-$s$ shift attack produces a valid $\alpha$-contaminated sample whenever
$s \le n$ and $s \le \alpha n$. -/
theorem isAlphaContaminated_attackShiftSample (p : Measure ℝ) [IsProbabilityMeasure p]
    {n s : ℕ} {α : ℝ} (hs : s ≤ n) (hsα : (s : ℝ) ≤ α * (n : ℝ)) (shift : ℝ) :
    IsAlphaContaminated p α cleanEvalLB (fun j ω ↦ attackShiftSample shift ω j)
      (uniformAttackMeasure p n s) := by
  classical
  have _ := isProbabilityMeasure_uniformOn_subtype_card hs
  have hmp_fst : MeasurePreserving Prod.fst (uniformAttackMeasure p n s)
      (Measure.pi fun _ : Fin n ↦ p) := by
    rw [uniformAttackMeasure_def]; exact measurePreserving_fst
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hind_pi : iIndepFun (fun (j : Fin n) (x : Fin n → ℝ) ↦ x j)
        (Measure.pi fun _ : Fin n ↦ p) := iIndepFun_pi fun _ ↦ aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_pi ⊢
    intro idxSet sets hsets
    have hinter : (⋂ i ∈ idxSet, cleanEvalLB (s := s) i ⁻¹' sets i) =
        (Prod.fst : UniformAttackSpace n s → Fin n → ℝ) ⁻¹'
          (⋂ i ∈ idxSet, (fun x : Fin n → ℝ ↦ x i) ⁻¹' sets i) := by ext ω; simp
    rw [hinter, hmp_fst.measure_preimage
      (idxSet.measurableSet_biInter fun i hi ↦
        measurable_pi_apply i (hsets i hi)).nullMeasurableSet,
      hind_pi idxSet hsets]
    exact Finset.prod_congr rfl fun i hi ↦
      (hmp_fst.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm
  · exact fun j ↦ ((measurePreserving_eval _ j).comp hmp_fst).hasLaw
  · intro j
    have hmem : MeasurableSet {ω : UniformAttackSpace n s | j ∈ ω.2.1} :=
      (MeasurableSet.of_discrete (s := {S : {S : Finset (Fin n) // S.card = s} | j ∈ S.1})).preimage
        measurable_snd
    exact Measurable.ite hmem (by fun_prop) ((measurable_pi_apply j).comp measurable_fst)
  · intro ω
    rw [isSampleAlphaContaminated_iff_card_ne_le]
    have hsub :
        (Finset.univ.filter fun j : Fin n ↦ attackShiftSample shift ω j ≠ cleanEvalLB j ω) ⊆
          ω.2.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, attackShiftSample_def,
        cleanEvalLB_apply] at hj
      by_contra hnot; simp [hnot] at hj
    have hle : ((Finset.univ.filter fun j : Fin n ↦
        attackShiftSample shift ω j ≠ cleanEvalLB j ω).card : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq ω.2.2
    exact hle.trans hsα

/-- For nonnegative `shift`, `attackShiftSample` dominates the clean sample coordinatewise. -/
lemma le_attackShiftSample_of_nonneg {n s : ℕ} {shift : ℝ} (hshift : 0 ≤ shift)
    (ω : UniformAttackSpace n s) (j : Fin n) :
    ω.1 j ≤ attackShiftSample shift ω j := by
  rw [attackShiftSample_def]
  split_ifs with hj
  · linarith [le_abs_self (ω.1 j),
      Finset.single_le_sum (fun l _ ↦ abs_nonneg (ω.1 l)) (Finset.mem_univ j)]
  · exact le_rfl

/-- Monotonicity of `medianOfMeans` under `attackShiftSample` when `0 ≤ shift`. -/
lemma medianOfMeans_clean_le_attackShiftSample {n k s : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) {shift : ℝ} (hshift : 0 ≤ shift)
    (ω : UniformAttackSpace n s) :
    medianOfMeans blocks ω.1 ≤ medianOfMeans blocks (attackShiftSample shift ω) :=
  medianOfMeans_mono blocks (le_attackShiftSample_of_nonneg hshift ω)

/-- Measurability of `ω ↦ medianOfMeans blocks (attackShiftSample shift ω)`. -/
lemma measurable_medianOfMeans_attackShiftSample {n k s : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) (shift : ℝ) :
    Measurable
      (fun ω : UniformAttackSpace n s ↦ medianOfMeans blocks (attackShiftSample shift ω)) := by
  refine (measurable_medianOfMeans blocks).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hmem : MeasurableSet {ω : UniformAttackSpace n s | j ∈ ω.2.1} :=
    (MeasurableSet.of_discrete (s := {S : {S : Finset (Fin n) // S.card = s} | j ∈ S.1})).preimage
      measurable_snd
  exact Measurable.ite hmem (by fun_prop) ((measurable_pi_apply j).comp measurable_fst)

/-- Any block intersecting the outlier set has post-attack sample mean strictly exceeding `U`
whenever `0 ≤ shift` and `(B.card : ℝ) * U < shift`. -/
lemma lt_blockSampleMean_attackShiftSample_of_inter_nonempty {n s : ℕ} {B : Finset (Fin n)}
    {ω : UniformAttackSpace n s} (hinter : (B ∩ ω.2.1).Nonempty) {shift U : ℝ}
    (hshift : 0 ≤ shift) (hU : (B.card : ℝ) * U < shift) :
    U < blockSampleMean B (attackShiftSample shift ω) := by
  classical
  rcases hinter with ⟨j₀, hj₀⟩
  have hj₀B : j₀ ∈ B := (Finset.mem_inter.mp hj₀).1
  have hj₀S : j₀ ∈ ω.2.1 := (Finset.mem_inter.mp hj₀).2
  have hBpos : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j₀, hj₀B⟩
  have hrest : -(∑ j ∈ B.erase j₀, |ω.1 j|) ≤
      ∑ j ∈ B.erase j₀, attackShiftSample shift ω j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦
      (neg_abs_le (ω.1 j)).trans (le_attackShiftSample_of_nonneg hshift ω j)
  have herase_le : ∑ j ∈ B.erase j₀, |ω.1 j| ≤ ∑ l : Fin n, |ω.1 l| :=
    Finset.sum_le_univ_sum_of_nonneg fun l ↦ abs_nonneg (ω.1 l)
  have hsum_ge : shift ≤ ∑ j ∈ B, attackShiftSample shift ω j := by
    rw [← Finset.add_sum_erase B _ hj₀B, attackShiftSample_def]
    simp only [hj₀S, ↓reduceIte]; linarith
  rw [blockSampleMean_def, inv_mul_eq_div, lt_div_iff₀ hBpos, mul_comm]
  exact hU.trans_le hsum_ge

/-! ### Block-Hit Concentration Under Uniform-$s$ Outlier Selection -/

/-- Index of the $r$-th lowest clean-mean block (`0 ≤ r < (k + 1) / 2`) in the permutation
`Tuple.sort` ordering the clean block sample means from smallest to largest. -/
noncomputable def lowCleanBlockIndex {n k : ℕ} [NeZero k] (blocks : Fin k → Finset (Fin n))
    (x : Fin n → ℝ) (r : Fin ((k + 1) / 2)) : Fin k :=
  Tuple.sort (fun i : Fin k ↦ blockSampleMean (blocks i) x)
    ⟨r.1, by have := NeZero.pos k; omega⟩

private lemma injective_lowCleanBlockIndex {n k : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) (x : Fin n → ℝ) :
    Function.Injective (lowCleanBlockIndex blocks x) := fun _ _ h ↦
  Fin.ext (Fin.mk.inj ((Tuple.sort (fun i : Fin k ↦ blockSampleMean (blocks i) x)).injective h))

/-- Number $Z_\alpha$ of blocks containing at least one outlier coordinate among the
$\lceil k / 2 \rceil = (k + 1) / 2$ blocks with smallest clean empirical means. -/
noncomputable def lowCleanBlockHitCount {n k : ℕ} [NeZero k] (blocks : Fin k → Finset (Fin n))
    (x : Fin n → ℝ) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun r : Fin ((k + 1) / 2) ↦
    (blocks (lowCleanBlockIndex blocks x r) ∩ S).Nonempty).card

lemma lowCleanBlockHitCount_def {n k : ℕ} [NeZero k] (blocks : Fin k → Finset (Fin n))
    (x : Fin n → ℝ) (S : Finset (Fin n)) :
    lowCleanBlockHitCount blocks x S =
      (Finset.univ.filter fun r : Fin ((k + 1) / 2) ↦
        (blocks (lowCleanBlockIndex blocks x r) ∩ S).Nonempty).card := by
  rfl

private lemma tupleSort_eq_iff_card_lt {k : ℕ} (y : Fin k → ℝ) (r i : Fin k) :
    Tuple.sort y r = i ↔
      (Finset.univ.filter fun j : Fin k ↦ y j < y i ∨ (y j = y i ∧ j < i)).card = (r : ℕ) := by
  let φ := Tuple.graphEquiv₂ y
  let ψ := Tuple.graphEquiv₁ y
  have hlex : ∀ j : Fin k, (y j < y i ∨ (y j = y i ∧ j < i)) ↔ ψ j < ψ i := fun j ↦
    (Prod.Lex.lt_iff (x := toLex (y j, j)) (y := toLex (y i, i))).symm
  let t : Fin k := (Tuple.sort y).symm i
  have hφt : φ t = ψ i := by
    dsimp [t, φ, ψ]; rw [Tuple.graphEquiv₂_apply, Equiv.apply_symm_apply]
  have hcard_eq : (Finset.univ.filter fun j : Fin k ↦ ψ j < ψ i).card = (t : ℕ) := by
    rw [← hφt]
    have hbij : (Finset.univ.filter fun j : Fin k ↦ ψ j < φ t).card =
        (Finset.univ.filter fun s : Fin k ↦ s < t).card := by
      refine Finset.card_bij (fun j _ ↦ (Tuple.sort y).symm j) ?_
        (fun _ _ _ _ h ↦ (Tuple.sort y).symm.injective h) ?_
      · intro j hj
        have hlt : ψ j < φ t := (Finset.mem_filter.mp hj).2
        have hφs : φ ((Tuple.sort y).symm j) = ψ j := by
          dsimp [φ, ψ]; rw [Tuple.graphEquiv₂_apply, Equiv.apply_symm_apply]
        rw [← hφs, φ.lt_iff_lt] at hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · intro s hs
        refine ⟨Tuple.sort y s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (Tuple.sort y).symm_apply_apply s⟩
        rw [(Tuple.graphEquiv₂_apply y s).symm, φ.lt_iff_lt]
        exact (Finset.mem_filter.mp hs).2
    rw [hbij, show (Finset.univ.filter fun s : Fin k ↦ s < t) = Finset.Iio t by ext; simp,
      Fin.card_Iio]
  simp_rw [hlex, hcard_eq]
  exact ⟨fun h ↦ by dsimp [t]; rw [← h, Equiv.symm_apply_apply],
    fun h ↦ by have ht : t = r := Fin.ext h; dsimp [t] at ht; rw [← ht, Equiv.apply_symm_apply]⟩

private lemma measurable_tupleSort_apply {k : ℕ} (r : Fin k) :
    Measurable (fun y : Fin k → ℝ ↦ Tuple.sort y r) := by
  intro A _
  rw [show (fun y : Fin k → ℝ ↦ Tuple.sort y r) ⁻¹' A =
      ⋃ i ∈ A, {y : Fin k → ℝ | Tuple.sort y r = i} by ext; simp]
  refine MeasurableSet.biUnion (Set.to_countable A) fun i _ ↦ ?_
  simp_rw [tupleSort_eq_iff_card_lt, Finset.card_filter]
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_) (MeasurableSet.singleton (r : ℕ))
  have hor : MeasurableSet {y : Fin k → ℝ | y j < y i ∨ (y j = y i ∧ j < i)} :=
    (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).union
      ((measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).inter
        (MeasurableSet.const (j < i)))
  exact Measurable.ite hor measurable_const measurable_const

private lemma measurable_lowCleanBlockHitCount_left {n k : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) (S : Finset (Fin n)) :
    Measurable (fun x : Fin n → ℝ ↦ lowCleanBlockHitCount blocks x S) := by
  classical
  have hm_means : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin k ↦ blockSampleMean (blocks i) x) :=
    measurable_pi_iff.mpr fun i ↦ measurable_blockSampleMean (blocks i)
  rw [show (fun x : Fin n → ℝ ↦ lowCleanBlockHitCount blocks x S) = fun x : Fin n → ℝ ↦
      ∑ r : Fin ((k + 1) / 2),
        if (blocks (lowCleanBlockIndex blocks x r) ∩ S).Nonempty then 1 else 0 by
    ext x; rw [lowCleanBlockHitCount_def, Finset.card_filter]]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  have hm_idx : Measurable (fun x : Fin n → ℝ ↦ lowCleanBlockIndex blocks x r) :=
    (measurable_tupleSort_apply ⟨r.1, by have := NeZero.pos k; omega⟩).comp hm_means
  exact Measurable.ite
    (hm_idx (MeasurableSet.of_discrete (s := {i : Fin k | (blocks i ∩ S).Nonempty})))
    measurable_const measurable_const

/-- Measurability of `(x, S) ↦ lowCleanBlockHitCount blocks x S.1` on `UniformAttackSpace n s`. -/
lemma measurable_lowCleanBlockHitCount {n k s : ℕ} [NeZero k]
    (blocks : Fin k → Finset (Fin n)) :
    Measurable (fun ω : UniformAttackSpace n s ↦ lowCleanBlockHitCount blocks ω.1 ω.2.1) := by
  classical
  rw [show (fun ω : UniformAttackSpace n s ↦ lowCleanBlockHitCount blocks ω.1 ω.2.1) =
      fun ω : UniformAttackSpace n s ↦ ∑ S₀ : {S : Finset (Fin n) // S.card = s},
        if ω.2 = S₀ then lowCleanBlockHitCount blocks ω.1 S₀.1 else 0 by ext ω; simp]
  exact Finset.measurable_sum Finset.univ fun S₀ _ ↦
    Measurable.ite (measurable_snd (MeasurableSet.singleton S₀))
      ((measurable_lowCleanBlockHitCount_left blocks S₀.1).comp measurable_fst) measurable_const

lemma uniformAttackMeasure_real_ge_mul {p : Measure ℝ} [IsProbabilityMeasure p]
    {n s : ℕ} (hs : s ≤ n) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    {E : Set (UniformAttackSpace n s)} (hE : MeasurableSet E)
    (H : (Fin n → ℝ) → Set {S : Finset (Fin n) // S.card = s}) {c : ℝ} (hc : 0 ≤ c)
    (hsub : ∀ x ∈ A, ∀ S ∈ H x, (x, S) ∈ E)
    (hcond : ∀ x ∈ A, c ≤
      (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real (H x)) :
    c * (Measure.pi fun _ : Fin n ↦ p).real A ≤ (uniformAttackMeasure p n s).real E := by
  have _ := isProbabilityMeasure_uniformOn_subtype_card hs
  have _ := isProbabilityMeasure_uniformAttackMeasure p hs
  let μ₁ := Measure.pi fun _ : Fin n ↦ p
  let μ₂ := uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})
  have hprod : uniformAttackMeasure p n s E = ∫⁻ x, μ₂ (Prod.mk x ⁻¹' E) ∂μ₁ := by
    rw [uniformAttackMeasure_def]; exact Measure.prod_apply hE
  have hslice : ∀ x ∈ A, ENNReal.ofReal c ≤ μ₂ (Prod.mk x ⁻¹' E) := fun x hx ↦ by
    have hH := ENNReal.ofReal_le_ofReal (hcond x hx)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₂ (H x))] at hH
    exact hH.trans (measure_mono fun S hS ↦ hsub x hx S hS)
  have hlintegral : ENNReal.ofReal c * μ₁ A ≤ uniformAttackMeasure p n s E :=
    calc
      ENNReal.ofReal c * μ₁ A = ∫⁻ _ in A, ENNReal.ofReal c ∂μ₁ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in A, μ₂ (Prod.mk x ⁻¹' E) ∂μ₁ := setLIntegral_mono' hA hslice
      _ ≤ ∫⁻ x, μ₂ (Prod.mk x ⁻¹' E) ∂μ₁ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = uniformAttackMeasure p n s E := hprod.symm
  have htoReal := ENNReal.toReal_mono (measure_ne_top (uniformAttackMeasure p n s) E) hlintegral
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def, ← measureReal_def]
    at htoReal

lemma card_subtype_disjoint_eq_choose {n s : ℕ} (A : Finset (Fin n)) :
    (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = s} ↦ Disjoint A S.1).card =
      (n - A.card).choose s := by
  classical
  have hbij :
      (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = s} ↦ Disjoint A S.1).card =
        ((Finset.univ \ A).powersetCard s).card := by
    refine Finset.card_bij (fun S _ ↦ S.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro S hS
      exact Finset.mem_powersetCard.mpr ⟨fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
        Finset.disjoint_right.mp (Finset.mem_filter.mp hS).2 hj⟩, S.2⟩
    · intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
      exact ⟨⟨U, hUcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mpr
        fun j hjA hjU ↦ (Finset.mem_sdiff.mp (hUsub hjU)).2 hjA⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
    Finset.card_univ, Fintype.card_fin]

private lemma choose_two_mul_le {n m : ℕ} (h2m : 2 * m ≤ n) (s : ℕ) :
    (n - 2 * m).choose s * n.choose s ≤ ((n - m).choose s) ^ 2 := by
  have hdesc : ∀ k : ℕ, (n - 2 * m).descFactorial k * n.descFactorial k ≤
      ((n - m).descFactorial k) ^ 2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
      rcases le_or_gt (n - 2 * m) k with hle | hlt
      · simp [Nat.sub_eq_zero_of_le hle]
      · have hfac : (n - 2 * m - k) * (n - k) ≤ (n - m - k) ^ 2 := by
          zify [show k ≤ n - 2 * m by omega, h2m, show k ≤ n - m by omega,
            show m ≤ n by omega, show k ≤ n by omega]; nlinarith
        calc
          ((n - 2 * m - k) * (n - 2 * m).descFactorial k) * ((n - k) * n.descFactorial k)
              = ((n - 2 * m - k) * (n - k)) * ((n - 2 * m).descFactorial k * n.descFactorial k) :=
            by ring
          _ ≤ (n - m - k) ^ 2 * ((n - m).descFactorial k) ^ 2 := Nat.mul_le_mul hfac ih
          _ = ((n - m - k) * (n - m).descFactorial k) ^ 2 := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos s.factorial_pos s.factorial_pos)
  calc
    (s.factorial * s.factorial) * ((n - 2 * m).choose s * n.choose s)
        = (s.factorial * (n - 2 * m).choose s) * (s.factorial * n.choose s) := by ring
    _ = (n - 2 * m).descFactorial s * n.descFactorial s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ ((n - m).descFactorial s) ^ 2 := hdesc s
    _ = (s.factorial * (n - m).choose s) ^ 2 := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (s.factorial * s.factorial) * ((n - m).choose s) ^ 2 := by ring

private lemma choose_sub_mul_pow_le {n s : ℕ} (hs : s ≤ n) :
    ∀ m : ℕ, m ≤ n → (n - m).choose s * n ^ m ≤ n.choose s * (n - s) ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    rcases lt_or_ge (n - (m + 1)) s with hlt | hge
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · set r := n - (m + 1)
      have hr1 : n - m = r + 1 := by omega
      have hid : (r + 1) * r.choose s = (r + 1).choose s * (r + 1 - s) := by
        have := Nat.add_one_mul_choose_eq r s
        have := Nat.choose_succ_right_eq (r + 1) s
        omega
      have hstep : r.choose s * n ≤ (r + 1).choose s * (n - s) := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos r)
        calc
          (r + 1) * (r.choose s * n) = ((r + 1) * r.choose s) * n := by ring
          _ = (r + 1).choose s * ((r + 1 - s) * n) := by rw [hid]; ring
          _ ≤ (r + 1).choose s * ((r + 1) * (n - s)) := by
            refine Nat.mul_le_mul_left _ ?_
            have hs_r : s ≤ r + 1 := by omega
            have hr_n : r + 1 ≤ n := by omega
            zify [hs_r, hs] at hr_n ⊢
            nlinarith
          _ = (r + 1) * ((r + 1).choose s * (n - s)) := by ring
      have hih := choose_sub_mul_pow_le hs m (by omega)
      rw [hr1] at hih
      calc
        r.choose s * n ^ (m + 1) = (r.choose s * n) * n ^ m := by ring
        _ ≤ ((r + 1).choose s * (n - s)) * n ^ m := Nat.mul_le_mul_right _ hstep
        _ = ((r + 1).choose s * n ^ m) * (n - s) := by ring
        _ ≤ (n.choose s * (n - s) ^ m) * (n - s) := Nat.mul_le_mul_right _ hih
        _ = n.choose s * (n - s) ^ (m + 1) := by ring

lemma choose_sub_div_choose_le_exp {n m s : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (hs : s ≤ n) :
    ((n - m).choose s : ℝ) / (n.choose s : ℝ) ≤ Real.exp (-(s : ℝ) * (m : ℝ) / (n : ℝ)) := by
  have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnat : ((n - m).choose s : ℝ) * (n : ℝ) ^ m ≤
      (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ m := by
    exact_mod_cast choose_sub_mul_pow_le hs m hm
  have hdiv : ((n - m).choose s : ℝ) / (n.choose s : ℝ) ≤ (1 - (s : ℝ) / (n : ℝ)) ^ m := by
    rw [div_le_iff₀ hchoose_pos]
    refine le_of_mul_le_mul_right ?_ (pow_pos hn_pos m)
    have hsub : (1 - (s : ℝ) / (n : ℝ)) * (n : ℝ) = ((n - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs]; field_simp [hn_pos.ne']
    have hrhs : (1 - (s : ℝ) / (n : ℝ)) ^ m * (n.choose s : ℝ) * (n : ℝ) ^ m =
        (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ m := by
      calc
        (1 - (s : ℝ) / (n : ℝ)) ^ m * (n.choose s : ℝ) * (n : ℝ) ^ m
            = (n.choose s : ℝ) * ((1 - (s : ℝ) / (n : ℝ)) * (n : ℝ)) ^ m := by rw [mul_pow]; ring
        _ = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) ^ m := by rw [hsub]
    linarith
  have hnn : 0 ≤ 1 - (s : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hs
  have hexp1 : 1 - (s : ℝ) / (n : ℝ) ≤ Real.exp (-((s : ℝ) / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-((s : ℝ) / (n : ℝ)))]
  refine hdiv.trans ?_
  calc
    (1 - (s : ℝ) / (n : ℝ)) ^ m ≤ (Real.exp (-((s : ℝ) / (n : ℝ)))) ^ m :=
      pow_le_pow_left₀ hnn hexp1 m
    _ = Real.exp ((m : ℝ) * (-((s : ℝ) / (n : ℝ)))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (-(s : ℝ) * (m : ℝ) / (n : ℝ)) := by ring_nf

private lemma uniformOn_univ_paley_zygmund {β : Type*} [Fintype β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : β → ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam < (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f b) :
    (((Fintype.card β : ℝ)⁻¹ * ∑ b : β, f b) - lam) ^ 2 /
        ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, (f b) ^ 2) ≤
      (uniformOn (Set.univ : Set β)).real {b : β | lam < f b} := by
  classical
  let N : ℝ := (Fintype.card β : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := β))
  let A : Finset β := Finset.univ.filter fun b : β ↦ lam < f b
  have hsum_le : ∑ b : β, (f b - lam) ≤ ∑ b ∈ A, f b := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : β ↦ lam < f b)]
    have h1 : ∑ b ∈ A, (f b - lam) ≤ ∑ b ∈ A, f b := Finset.sum_le_sum fun _ _ ↦ by linarith
    have h2 : ∑ b ∈ Finset.univ.filter (fun b : β ↦ ¬lam < f b), (f b - lam) ≤ 0 :=
      Finset.sum_nonpos fun b hb ↦ by linarith [not_lt.mp (Finset.mem_filter.mp hb).2]
    linarith
  have hdiff_pos : 0 < N * (N⁻¹ * (∑ b : β, f b) - lam) := mul_pos hNpos (sub_pos.mpr hlam)
  have hsum_diff : N * (N⁻¹ * (∑ b : β, f b) - lam) = ∑ b : β, (f b - lam) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [N]; field_simp [hNpos.ne']
  have hcs' : (N * (N⁻¹ * (∑ b : β, f b) - lam)) ^ 2 ≤ (∑ b : β, (f b) ^ 2) * (A.card : ℝ) := by
    have hle1 : N * (N⁻¹ * (∑ b : β, f b) - lam) ≤ ∑ b ∈ A, f b * 1 := by
      simpa using hsum_diff.le.trans hsum_le
    calc
      (N * (N⁻¹ * (∑ b : β, f b) - lam)) ^ 2 ≤ (∑ b ∈ A, f b * 1) ^ 2 :=
        pow_le_pow_left₀ hdiff_pos.le hle1 2
      _ ≤ (∑ b ∈ A, (f b) ^ 2) * (∑ b ∈ A, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq A f (fun _ ↦ (1 : ℝ))
      _ ≤ (∑ b : β, (f b) ^ 2) * (A.card : ℝ) := by
        rw [show ∑ b ∈ A, (1 : ℝ) ^ 2 = (A.card : ℝ) by simp]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_univ_sum_of_nonneg fun b ↦ sq_nonneg (f b)) (Nat.cast_nonneg _)
  have hsq_pos : 0 < ∑ b : β, (f b) ^ 2 := by
    by_contra hnp; push Not at hnp
    have hall0 : ∑ b : β, (f b) ^ 2 = 0 :=
      le_antisymm hnp (Finset.sum_nonneg fun b _ ↦ sq_nonneg (f b))
    rw [hall0, zero_mul] at hcs'
    linarith [sq_pos_of_pos hdiff_pos]
  have hE2_pos : 0 < N⁻¹ * ∑ b : β, (f b) ^ 2 := mul_pos (inv_pos.mpr hNpos) hsq_pos
  rw [show {b : β | lam < f b} = (A : Set β) by ext b; simp [A], Finset.uniformOn_univ_real_finset]
  change (N⁻¹ * ∑ b : β, f b - lam) ^ 2 / (N⁻¹ * ∑ b : β, (f b) ^ 2) ≤ (A.card : ℝ) / N
  rw [div_le_div_iff₀ hE2_pos hNpos]
  have hmul : ((N⁻¹ * ∑ b : β, f b - lam) ^ 2) * N =
      N⁻¹ * (N * (N⁻¹ * ∑ b : β, f b - lam)) ^ 2 := by field_simp [hNpos.ne']
  rw [hmul]
  calc
    N⁻¹ * (N * (N⁻¹ * ∑ b : β, f b - lam)) ^ 2 ≤ N⁻¹ * ((∑ b : β, (f b) ^ 2) * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs' (inv_nonneg.mpr hNpos.le)
    _ = (A.card : ℝ) * (N⁻¹ * ∑ b : β, (f b) ^ 2) := by ring

/-- Conditional Paley–Zygmund lower bound on `lowCleanBlockHitCount` for any fixed clean sample
`x`: under uniform $s$-outlier selection, $\mathbb{P}(Z_\alpha > \lambda) \ge (\mu_{\mathrm{lb}} -
\lambda)^2 / (\mu_{\mathrm{lb}} + \mu_{\mathrm{lb}}^2)$ whenever $0 \le \lambda < \mu_{\mathrm{lb}}
\le \lceil k / 2 \rceil (1 - \exp(-s m / n))$. -/
lemma uniformOn_lowCleanBlockHitCount_gt_ge {n k s : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hs : s ≤ n) {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    (x : Fin n → ℝ) {μ_lb lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_lt : lam < μ_lb)
    (hμ_lb : μ_lb ≤ (((k + 1) / 2 : ℕ) : ℝ) *
      (1 - Real.exp (-(s : ℝ) * ((n / k : ℕ) : ℝ) / (n : ℝ)))) :
    (μ_lb - lam) ^ 2 / (μ_lb + μ_lb ^ 2) ≤
      (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real
        {S | lam < (lowCleanBlockHitCount blocks x S.1 : ℝ)} := by
  classical
  have _ : Nonempty {S : Finset (Fin n) // S.card = s} := nonempty_subtype_card_of_le hs
  set M := (k + 1) / 2
  set m := n / k
  let B : Fin M → Finset (Fin n) := fun r ↦ blocks (lowCleanBlockIndex blocks x r)
  have hB_disj : Pairwise (Disjoint on B) := fun _ _ hne ↦
    hblocks.pairwise_disjoint (injective_lowCleanBlockIndex blocks x |>.ne hne)
  have hB_card : ∀ r : Fin M, (B r).card = m := fun _ ↦ hblocks.card_eq _
  let N : ℝ := Fintype.card {S : Finset (Fin n) // S.card = s}
  have hN_eq : N = (n.choose s : ℝ) := by dsimp [N]; exact_mod_cast card_subtype_card_eq_choose n s
  have hN_pos : 0 < N := by rw [hN_eq]; exact_mod_cast Nat.choose_pos hs
  let Y : Fin M → {S : Finset (Fin n) // S.card = s} → ℝ :=
    fun r S ↦ if (B r ∩ S.1).Nonempty then 1 else 0
  let f : {S : Finset (Fin n) // S.card = s} → ℝ :=
    fun S ↦ (lowCleanBlockHitCount blocks x S.1 : ℝ)
  have hf_eq : ∀ S, f S = ∑ r : Fin M, Y r S := fun S ↦ by
    dsimp [f, Y]; rw [lowCleanBlockHitCount_def, Finset.card_filter]; push_cast; rfl
  let u : ℝ := ((n - m).choose s : ℝ) / N
  have hY_compl : ∀ (r : Fin M) (S : {S : Finset (Fin n) // S.card = s}),
      1 - Y r S = if Disjoint (B r) S.1 then 1 else 0 := fun r S ↦ by
    dsimp [Y]
    by_cases h : Disjoint (B r) S.1
    · have hn : ¬(B r ∩ S.1).Nonempty :=
        fun hne ↦ (Finset.not_disjoint_iff_nonempty_inter.mpr hne) h
      simp [h, hn]
    · have hn : (B r ∩ S.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp h
      simp [h, hn]
  have hEY : ∀ r : Fin M, N⁻¹ * (∑ S, Y r S) = 1 - u := fun r ↦ by
    have hsum_c : ∑ S, (1 - Y r S) = ((n - m).choose s : ℝ) := by
      simp_rw [hY_compl r, Finset.sum_boole]
      have hcard := card_subtype_disjoint_eq_choose (s := s) (B r)
      rw [hB_card r] at hcard; exact_mod_cast hcard
    have hsplit : ∑ S, (1 - Y r S) = N - ∑ S, Y r S := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    dsimp [u]; field_simp [hN_pos.ne']; linarith
  have hEY_pair : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      N⁻¹ * (∑ S, Y r₁ S * Y r₂ S) ≤ (1 - u) ^ 2 := fun r₁ r₂ hne ↦ by
    have hcard12 : (B r₁ ∪ B r₂).card = 2 * m := by
      rw [Finset.card_union_of_disjoint (hB_disj hne), hB_card r₁, hB_card r₂, two_mul]
    have h2m_le : 2 * m ≤ n := by
      calc
        2 * m = (B r₁ ∪ B r₂).card := hcard12.symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hsum_cc : ∑ S, (1 - Y r₁ S) * (1 - Y r₂ S) = ((n - 2 * m).choose s : ℝ) := by
      have hprod_c : ∀ S, (1 - Y r₁ S) * (1 - Y r₂ S) =
          if Disjoint (B r₁ ∪ B r₂) S.1 then 1 else 0 := fun S ↦ by
        rw [hY_compl r₁ S, hY_compl r₂ S]
        simp only [Finset.disjoint_union_left]
        by_cases h1 : Disjoint (B r₁) S.1 <;> by_cases h2 : Disjoint (B r₂) S.1 <;> simp [h1, h2]
      simp_rw [hprod_c, Finset.sum_boole]
      have hcard := card_subtype_disjoint_eq_choose (s := s) (B r₁ ∪ B r₂)
      rw [hcard12] at hcard; exact_mod_cast hcard
    have hcc_le : N⁻¹ * (∑ S, (1 - Y r₁ S) * (1 - Y r₂ S)) ≤ u ^ 2 := by
      rw [hsum_cc]; dsimp [u]
      rw [inv_mul_eq_div, div_pow, div_le_div_iff₀ hN_pos (sq_pos_of_pos hN_pos)]
      have hch : ((n - 2 * m).choose s : ℝ) * (n.choose s : ℝ) ≤ (((n - m).choose s : ℝ)) ^ 2 := by
        exact_mod_cast choose_two_mul_le h2m_le s
      calc
        ((n - 2 * m).choose s : ℝ) * N ^ 2 =
            N * (((n - 2 * m).choose s : ℝ) * (n.choose s : ℝ)) := by rw [hN_eq]; ring
        _ ≤ N * (((n - m).choose s : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hch hN_pos.le
        _ = ((n - m).choose s : ℝ) ^ 2 * N := by ring
    have hexp : N⁻¹ * (∑ S, (1 - Y r₁ S) * (1 - Y r₂ S)) =
        1 - (N⁻¹ * ∑ S, Y r₁ S) - (N⁻¹ * ∑ S, Y r₂ S) + N⁻¹ * (∑ S, Y r₁ S * Y r₂ S) := by
      simp_rw [show ∀ S, (1 - Y r₁ S) * (1 - Y r₂ S) = 1 - Y r₁ S - Y r₂ S + Y r₁ S * Y r₂ S from
        fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hN_pos.ne']; ring
    rw [hexp, hEY r₁, hEY r₂] at hcc_le; linarith
  set μZ := N⁻¹ * ∑ S, f S
  have hμZ_eq : μZ = (M : ℝ) * (1 - u) := by
    dsimp [μZ]; simp_rw [hf_eq]; rw [Finset.sum_comm, Finset.mul_sum]; simp_rw [hEY]; simp; ring
  have hu_le : u ≤ Real.exp (-(s : ℝ) * (m : ℝ) / (n : ℝ)) := by
    dsimp [u]; rw [hN_eq]; exact choose_sub_div_choose_le_exp hn (Nat.div_le_self n k) hs
  have hμ_le_μZ : μ_lb ≤ μZ := by
    rw [hμZ_eq]; exact hμ_lb.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M))
  have hμ_lb_pos : 0 < μ_lb := hlam0.trans_lt hlam_lt
  have hμZ_pos : 0 < μZ := hμ_lb_pos.trans_le hμ_le_μZ
  have hEZ2 : N⁻¹ * (∑ S, (f S) ^ 2) ≤ μZ + μZ ^ 2 := by
    have hY_sq : ∀ r S, (Y r S) ^ 2 = Y r S := fun r S ↦ by dsimp [Y]; split_ifs <;> norm_num
    have hsq_sum : ∀ S, (f S) ^ 2 = (∑ r : Fin M, (Y r S) ^ 2) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2),
          Y p.1 S * Y p.2 S := fun S ↦ by
      rw [hf_eq S, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product',
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
          (fun p : Fin M × Fin M ↦ p.1 = p.2)]
      congr 1
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
          (h.trans (Finset.mem_filter.mp hp₂).2)))
        (fun r _ ↦ ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩)
        (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, sq])
    simp_rw [hsq_sum, hY_sq, Finset.sum_add_distrib, mul_add]
    rw [show N⁻¹ * ∑ x, ∑ r : Fin M, Y r x = μZ by dsimp [μZ]; simp_rw [hf_eq]]
    refine add_le_add_right ?_ μZ
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2),
          N⁻¹ * (∑ S, Y p.1 S * Y p.2 S)
          ≤ ∑ _p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2),
              (1 - u) ^ 2 :=
        Finset.sum_le_sum fun p hp ↦ hEY_pair p.1 p.2 (Finset.mem_filter.mp hp).2
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)), (1 - u) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = μZ ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hμZ_eq]; push_cast; ring
  have hpz := uniformOn_univ_paley_zygmund f hlam0 (hlam_lt.trans_le hμ_le_μZ)
  refine le_trans ?_ hpz
  have hEZ2_pos : 0 < N⁻¹ * ∑ S, (f S) ^ 2 := by
    by_contra hnp; push Not at hnp
    have hall0 : ∑ S, (f S) ^ 2 = 0 :=
      le_antisymm (by nlinarith [inv_pos.mpr hN_pos]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hf0 : ∑ S, f S = 0 := Finset.sum_eq_zero fun S hS ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hall0 S hS)
    have : μZ = 0 := by dsimp [μZ]; rw [hf0, mul_zero]
    linarith
  have hmon : (μ_lb - lam) ^ 2 / (μ_lb + μ_lb ^ 2) ≤ (μZ - lam) ^ 2 / (μZ + μZ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (μZ - lam) ^ 2 * (μ_lb + μ_lb ^ 2) - (μ_lb - lam) ^ 2 * (μZ + μZ ^ 2) =
        (μZ - μ_lb) ^ 2 * (μ_lb + lam * (2 * μ_lb - lam)) +
        (μZ - μ_lb) * (μ_lb - lam) * (μ_lb + lam + 2 * μ_lb * lam) := by ring
    have h1 : 0 ≤ (μZ - μ_lb) ^ 2 * (μ_lb + lam * (2 * μ_lb - lam)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg hμ_lb_pos.le (mul_nonneg hlam0 (by linarith)))
    have h2 : 0 ≤ (μZ - μ_lb) * (μ_lb - lam) * (μ_lb + lam + 2 * μ_lb * lam) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  exact hmon.trans (div_le_div_of_nonneg_left (sq_nonneg _) hEZ2_pos hEZ2)

lemma one_sub_exp_neg_ge_linear {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * (1 - Real.exp (-(1 / 2 : ℝ))) * x ≤ 1 - Real.exp (-x) := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-t)) := by
    have hlin : IsLinearMap ℝ (fun t : ℝ ↦ -t) :=
      ⟨fun _ _ ↦ neg_add _ _, fun _ _ ↦ (smul_neg _ _).symm⟩
    exact convexOn_exp.comp_linearMap hlin.mk'
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one] at hineq
  rw [show 2 * x * (1 / 2 : ℝ) = x by ring] at hineq
  linarith

/-- Numerical bound $5 / 13 \le 1 - \exp(-1 / 2)$. -/
lemma one_sub_exp_neg_one_half_ge : 5 / 13 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by positivity) 3
  have h13 : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by
    norm_num [Finset.sum_range_succ] at hsum; linarith
  have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 8 / 13 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
  linarith

lemma uniformOn_lowCleanBlockHitCount_gt_of_dvd {C₁ : ℝ} (hC₁ : 3 < C₁) :
    ∃ C₂ > 0, ∀ {n k s : ℕ} [NeZero k] {α : ℝ},
      1 ≤ n → k ≤ n → k ∣ n → (s : ℝ) = α * (n : ℝ) →
      1 / (n : ℝ) ≤ α → 2 * α * (n : ℝ) < (k : ℝ) →
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
      ∀ x : Fin n → ℝ,
        (9 / 8 : ℝ) * C₂ ≤ (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real
          {S | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks x S.1 : ℝ)} := by
  let δ : ℝ := 5 / 13 - 1 / C₁
  have hδ_pos : 0 < δ := by
    dsimp [δ]; linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 3) hC₁]
  refine ⟨δ ^ 2 / 5, by positivity, ?_⟩
  intro n k s _ α hn hk hdvd hs_eq hα_ge h2αn blocks hblocks x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hαn_ge_one : 1 ≤ α * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hα_ge hn_pos.le
    rwa [one_div_mul_cancel hn_pos.ne'] at this
  have hs_le : s ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (s : ℝ) < (n : ℝ) by linarith).le
  set m := n / k
  have hkm : (k : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have hsm_div : (s : ℝ) * (m : ℝ) / (n : ℝ) = α * (m : ℝ) := by
    rw [hs_eq]; field_simp [hn_pos.ne']
  have hαm_nn : 0 ≤ α * (m : ℝ) := by positivity
  have hαm_le : α * (m : ℝ) ≤ 1 / 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
    have : 2 * (α * (m : ℝ)) * (k : ℝ) < (k : ℝ) := by
      calc 2 * (α * (m : ℝ)) * (k : ℝ) = 2 * α * ((k : ℝ) * (m : ℝ)) := by ring
        _ = 2 * α * (n : ℝ) := by rw [hkm]
        _ < (k : ℝ) := h2αn
    nlinarith
  have hexp_lb : 2 * (5 / 13 : ℝ) * (α * (m : ℝ)) ≤ 1 - Real.exp (-(α * (m : ℝ))) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one_sub_exp_neg_one_half_ge
      (by positivity)) hαm_nn).trans (one_sub_exp_neg_ge_linear hαm_nn hαm_le)
  have hM_ge : (k : ℝ) / 2 ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * ((k + 1) / 2) by omega)
    linarith
  set μ_lb : ℝ := (5 / 13 : ℝ) * (α * (n : ℝ))
  have hμ_lb : μ_lb ≤ (((k + 1) / 2 : ℕ) : ℝ) *
      (1 - Real.exp (-(s : ℝ) * (m : ℝ) / (n : ℝ))) := by
    rw [show -(s : ℝ) * (m : ℝ) / (n : ℝ) = -(α * (m : ℝ)) by rw [← hsm_div]; ring]
    calc
      μ_lb = ((k : ℝ) / 2) * (2 * (5 / 13 : ℝ) * (α * (m : ℝ))) := by
        dsimp [μ_lb]; rw [← hkm]; ring
      _ ≤ (((k + 1) / 2 : ℕ) : ℝ) * (1 - Real.exp (-(α * (m : ℝ)))) :=
        mul_le_mul hM_ge hexp_lb (by positivity)
          (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hαm_nn)])
  have hlam_lt : α * (n : ℝ) / C₁ < μ_lb := by
    dsimp [μ_lb]; rw [div_eq_mul_one_div, mul_comm (5 / 13 : ℝ)]
    exact mul_lt_mul_of_pos_left (by dsimp [δ] at hδ_pos; linarith) (by positivity)
  refine le_trans ?_ (uniformOn_lowCleanBlockHitCount_gt_ge hn hs_le hblocks x
    (by positivity) hlam_lt hμ_lb)
  rw [show μ_lb - α * (n : ℝ) / C₁ = δ * (α * (n : ℝ)) by dsimp [μ_lb, δ]; ring,
    le_div_iff₀ (by positivity)]
  have hquad : (9 / 8 : ℝ) * (1 / 5 : ℝ) * (μ_lb + μ_lb ^ 2) ≤ (α * (n : ℝ)) ^ 2 := by
    dsimp [μ_lb]; nlinarith [hαn_ge_one]
  nlinarith [sq_nonneg δ]

lemma uniformOn_lowCleanBlockHitCount_gt_general {C₁ : ℝ}
    (hC₁ : 4 / (1 - Real.exp (-(1 / 2 : ℝ))) < C₁) :
    ∃ C₂ > 0, ∀ {n k : ℕ} [NeZero k] {α : ℝ},
      1 ≤ n → k ≤ n → 1 / (n : ℝ) ≤ α → 2 * α * (n : ℝ) < (k : ℝ) →
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
      ∀ x : Fin n → ℝ,
        (9 / 8 : ℝ) * C₂ ≤
          (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = ⌊α * (n : ℝ)⌋₊})).real
            {S | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks x S.1 : ℝ)} := by
  have h1e_pos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith [one_sub_exp_neg_one_half_ge]
  have h4div_pos : 0 < 4 / (1 - Real.exp (-(1 / 2 : ℝ))) := div_pos (by positivity) h1e_pos
  let c₀ : ℝ := (1 - Real.exp (-(1 / 2 : ℝ))) / 4
  have hc₀_pos : 0 < c₀ := div_pos h1e_pos (by positivity)
  have hc₀_le : c₀ ≤ 1 / 4 := by dsimp [c₀]; linarith [Real.exp_pos (-(1 / 2 : ℝ))]
  let δ : ℝ := c₀ - 1 / C₁
  have hC₁_pos : 0 < C₁ := h4div_pos.trans hC₁
  have hδ_pos : 0 < δ := by
    dsimp [δ, c₀]
    have hdiv := one_div_lt_one_div_of_lt h4div_pos hC₁
    have hsimp : 1 / (4 / (1 - Real.exp (-(1 / 2 : ℝ)))) = (1 - Real.exp (-(1 / 2 : ℝ))) / 4 := by
      field_simp
    linarith
  refine ⟨δ ^ 2 / 2, by positivity, ?_⟩
  intro n k _ α hn hk hα_ge h2αn blocks hblocks x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hαn_ge_one : 1 ≤ α * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hα_ge hn_pos.le
    rwa [one_div_mul_cancel hn_pos.ne'] at this
  set s := ⌊α * (n : ℝ)⌋₊
  have hs_le_αn : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_le : s ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (s : ℝ) < (n : ℝ) by linarith).le
  have hs_gt_half : α * (n : ℝ) / 2 < (s : ℝ) := by
    rcases lt_or_ge (α * (n : ℝ)) 2 with hlt2 | hge2
    · have : (1 : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hαn_ge_one).ne'
      linarith
    · linarith [Nat.lt_floor_add_one (α * (n : ℝ))]
  set m := n / k
  have hm_pos : 1 ≤ m := Nat.div_pos hk (NeZero.pos k)
  have hkm_gt : (n : ℝ) / 2 < (k : ℝ) * (m : ℝ) := by
    have hdiv_lt : n < m * k + k := Nat.lt_div_mul_add (NeZero.pos k)
    have h2m : m * k + k ≤ 2 * (k * m) := by nlinarith
    have hR : (n : ℝ) < 2 * ((k : ℝ) * (m : ℝ)) := by exact_mod_cast hdiv_lt.trans_le h2m
    linarith
  set u := (s : ℝ) * (m : ℝ) / (n : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_iff₀ hn_pos]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
    have hm_div : (m : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]; exact_mod_cast Nat.mul_div_le n k
    have hsm : (s : ℝ) * (m : ℝ) ≤ α * (n : ℝ) * ((n : ℝ) / (k : ℝ)) :=
      mul_le_mul hs_le_αn hm_div (Nat.cast_nonneg _) (by positivity)
    have h2 : α * (n : ℝ) * ((n : ℝ) / (k : ℝ)) < (1 / 2 : ℝ) * (n : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hk_pos]; nlinarith
    linarith
  have hexp_lb := one_sub_exp_neg_ge_linear hu_nn hu_le
  have hM_ge : (k : ℝ) / 2 ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2 * ((k + 1) / 2) by omega)
    linarith
  set μ_lb : ℝ := c₀ * (α * (n : ℝ))
  have hμ_lb : μ_lb ≤ (((k + 1) / 2 : ℕ) : ℝ) *
      (1 - Real.exp (-(s : ℝ) * (m : ℝ) / (n : ℝ))) := by
    rw [show -(s : ℝ) * (m : ℝ) / (n : ℝ) = -u by dsimp [u]; ring]
    have hku : α * (n : ℝ) / 4 ≤ (k : ℝ) * u := by
      dsimp [u]; rw [div_le_iff₀ (by positivity),
        show (k : ℝ) * ((s : ℝ) * (m : ℝ) / (n : ℝ)) * 4 =
          4 * (s : ℝ) * ((k : ℝ) * (m : ℝ)) / (n : ℝ) by ring, le_div_iff₀ hn_pos]
      nlinarith [mul_le_mul hs_gt_half.le hkm_gt.le (by positivity) (Nat.cast_nonneg _)]
    have hprod_lb : μ_lb ≤ ((k : ℝ) / 2) * (2 * (1 - Real.exp (-(1 / 2 : ℝ))) * u) := by
      calc μ_lb = (1 - Real.exp (-(1 / 2 : ℝ))) * (α * (n : ℝ) / 4) := by dsimp [μ_lb, c₀]; ring
        _ ≤ (1 - Real.exp (-(1 / 2 : ℝ))) * ((k : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hku h1e_pos.le
        _ = ((k : ℝ) / 2) * (2 * (1 - Real.exp (-(1 / 2 : ℝ))) * u) := by ring
    exact hprod_lb.trans (mul_le_mul hM_ge hexp_lb (by positivity)
      (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_nn)]))
  have hlam_lt : α * (n : ℝ) / C₁ < μ_lb := by
    dsimp [μ_lb]; rw [div_eq_mul_one_div, mul_comm c₀]
    exact mul_lt_mul_of_pos_left (by dsimp [δ] at hδ_pos; linarith) (by positivity)
  have hμ_lb_pos : 0 < μ_lb := mul_pos hc₀_pos (by positivity)
  refine le_trans ?_ (uniformOn_lowCleanBlockHitCount_gt_ge hn hs_le hblocks x
    (by positivity) hlam_lt hμ_lb)
  rw [show μ_lb - α * (n : ℝ) / C₁ = δ * (α * (n : ℝ)) by dsimp [μ_lb, δ]; ring,
    le_div_iff₀ (by positivity)]
  have hquad : (9 / 8 : ℝ) * (1 / 2 : ℝ) * (μ_lb + μ_lb ^ 2) ≤ (α * (n : ℝ)) ^ 2 := by
    dsimp [μ_lb]
    have h1 : c₀ * (α * (n : ℝ)) ≤ (1 / 4 : ℝ) * (α * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hc₀_le (by positivity)
    have h2 : (c₀ * (α * (n : ℝ))) ^ 2 ≤ ((1 / 4 : ℝ) * (α * (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hμ_lb_pos.le h1 2
    nlinarith [hαn_ge_one]
  nlinarith [sq_nonneg δ]

/-- Exact-divisibility block-hit lower bound: for every $C_1 > 3$, there exists $C_2 > 0$ such that
whenever $k \mid n$, $\alpha n \in \mathbb{N}$, $\alpha \ge 1 / n$, and $2 \alpha n < k \le n$, the
uniform-$(\alpha n)$ outlier attack hits strictly more than $\alpha n / C_1$ of the $\lceil k / 2
\rceil$ lowest clean-mean blocks with probability $> C_2$. -/
theorem contaminated_low_blocks_prob_pos_of_dvd {C₁ : ℝ} (hC₁ : 3 < C₁) :
    ∃ C₂ > 0, ∀ {n k s : ℕ} [NeZero k] (p : Measure ℝ) [IsProbabilityMeasure p] {α : ℝ},
      1 ≤ n → k ≤ n → k ∣ n → (s : ℝ) = α * (n : ℝ) →
      1 / (n : ℝ) ≤ α → 2 * α * (n : ℝ) < (k : ℝ) →
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        C₂ < (uniformAttackMeasure p n s).real
          {ω | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} := by
  rcases uniformOn_lowCleanBlockHitCount_gt_of_dvd hC₁ with ⟨C₂, hC₂_pos, hcond⟩
  refine ⟨C₂, hC₂_pos, ?_⟩
  intro n k s _ p _ α hn hk hdvd hs_eq hα_ge h2αn blocks hblocks
  have hs_le : s ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (s : ℝ) < (n : ℝ) by linarith).le
  have hE : MeasurableSet
      {ω : UniformAttackSpace n s |
        α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} :=
    measurableSet_lt measurable_const
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_lowCleanBlockHitCount blocks))
  have hge := uniformAttackMeasure_real_ge_mul (p := p) hs_le MeasurableSet.univ hE
    (fun x ↦ {S | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks x S.1 : ℝ)})
    (by positivity : 0 ≤ (9 / 8 : ℝ) * C₂) (fun _ _ _ hS ↦ hS)
    (fun x _ ↦ hcond hn hk hdvd hs_eq hα_ge h2αn hblocks x)
  rw [probReal_univ, mul_one] at hge; linarith

/-- General block-hit lower bound without divisibility or integrality assumptions: for every
$C_1 > 4 / (1 - e^{-1/2})$, there exists $C_2 > 0$ such that for all $n \ge 1$, $1 \le k \le n$,
and real $\alpha \ge 1 / n$ with $2 \alpha n < k$, the uniform-$\lfloor \alpha n \rfloor$ outlier
attack hits strictly more than $\alpha n / C_1$ of the $\lceil k / 2 \rceil$ lowest clean-mean
blocks with probability $> C_2$. -/
theorem contaminated_low_blocks_prob_pos {C₁ : ℝ}
    (hC₁ : 4 / (1 - Real.exp (-(1 / 2 : ℝ))) < C₁) :
    ∃ C₂ > 0, ∀ {n k : ℕ} [NeZero k] (p : Measure ℝ) [IsProbabilityMeasure p] {α : ℝ},
      1 ≤ n → k ≤ n → 1 / (n : ℝ) ≤ α → 2 * α * (n : ℝ) < (k : ℝ) →
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        C₂ < (uniformAttackMeasure p n ⌊α * (n : ℝ)⌋₊).real
          {ω | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} := by
  rcases uniformOn_lowCleanBlockHitCount_gt_general hC₁ with ⟨C₂, hC₂_pos, hcond⟩
  refine ⟨C₂, hC₂_pos, ?_⟩
  intro n k _ p _ α hn hk hα_ge h2αn blocks hblocks
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hs_le_αn : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_le : ⌊α * (n : ℝ)⌋₊ ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (⌊α * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) by linarith).le
  have hE : MeasurableSet
      {ω : UniformAttackSpace n ⌊α * (n : ℝ)⌋₊ |
        α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks ω.1 ω.2.1 : ℝ)} :=
    measurableSet_lt measurable_const
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_lowCleanBlockHitCount blocks))
  have hge := uniformAttackMeasure_real_ge_mul (p := p) hs_le MeasurableSet.univ hE
    (fun x ↦ {S | α * (n : ℝ) / C₁ < (lowCleanBlockHitCount blocks x S.1 : ℝ)})
    (by positivity : 0 ≤ (9 / 8 : ℝ) * C₂) (fun _ _ _ hS ↦ hS)
    (fun x _ ↦ hcond hn hk hα_ge h2αn hblocks x)
  rw [probReal_univ, mul_one] at hge; linarith

/-! ### Clean Block-Mean Law, Binomial Tail Lower Bounds, and Order-Statistic Shift -/

/-- Under `(Measure.pi fun _ : Fin n ↦ p)`, the $k$ centered clean block sample means of a disjoint
equal-size block family are mutually independent with common marginal
`centeredMeanLaw p (n / k)`. -/
lemma measurePreserving_cleanBlockCenteredMeans (p : Measure ℝ) [IsProbabilityMeasure p]
    {n k : ℕ} {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks) :
    MeasurePreserving
      (fun (x : Fin n → ℝ) (i : Fin k) ↦ blockSampleMean (blocks i) x - distMean p)
      (Measure.pi fun _ : Fin n ↦ p)
      (Measure.pi fun _ : Fin k ↦ centeredMeanLaw p (n / k)) := by
  classical
  set m := n / k
  let e : ∀ i : Fin k, Fin m ≃ blocks i := fun i ↦
    (Fintype.equivFinOfCardEq (by simp [hblocks.card_eq i, m])).symm
  let emb : ((_ : Fin k) × Fin m) ↪ Fin n :=
    { toFun := fun q ↦ (e q.1 q.2).1
      inj' := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        by_cases hi : i₁ = i₂
        · subst hi; congr 1; exact (e i₁).injective (Subtype.ext h)
        · have hval : ((e i₁ j₁) : Fin n) = ((e i₂ j₂) : Fin n) := h
          have hmem₂ : ((e i₁ j₁) : Fin n) ∈ blocks i₂ := by rw [hval]; exact (e i₂ j₂).2
          exact False.elim (Finset.disjoint_left.mp (hblocks.pairwise_disjoint hi)
            (e i₁ j₁).2 hmem₂) }
  have hmp12 : MeasurePreserving
      (fun (x : Fin n → ℝ) (i : Fin k) (j : Fin m) ↦ x (e i j).1)
      (Measure.pi fun _ : Fin n ↦ p)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ p) :=
    (TauCeti.measurePreserving_piCurry (fun (_ : Fin k) (_ : Fin m) ↦ p)).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ p) emb)
  let Φ : (Fin k → Fin m → ℝ) → (Fin k → ℝ) := fun z i ↦ centeredBlockAvg m (distMean p) (z i)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    (measurable_centeredBlockAvg m (distMean p)).comp (measurable_pi_apply i)
  have hmp3 : MeasurePreserving Φ
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ p)
      (Measure.pi fun _ : Fin k ↦ centeredMeanLaw p m) := by
    refine ⟨hΦ_meas, ?_⟩
    have hind : iIndepFun (fun (i : Fin k) (z : Fin k → Fin m → ℝ) ↦
        centeredBlockAvg m (distMean p) (z i))
        (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ p) :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ centeredBlockAvg m (distMean p))
        (fun _ ↦ measurable_centeredBlockAvg m (distMean p))
    have hmap := hind.map_fun_eq_pi_map fun i ↦
      ((measurable_centeredBlockAvg m (distMean p)).comp (measurable_pi_apply i)).aemeasurable
    refine hmap.trans ?_
    congr 1; funext i
    rw [← Measure.map_map (measurable_centeredBlockAvg m (distMean p)) (measurable_pi_apply i)]
    have heval := (measurePreserving_eval (fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ p) i).map_eq
    change Measure.map (centeredBlockAvg m (distMean p))
        (Measure.map (Function.eval i) (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ p)) =
      centeredMeanLaw p m
    rw [heval, ← centeredMeanLaw_def]
  convert hmp3.comp hmp12 using 1
  ext x i; dsimp [Φ]
  rw [centeredBlockAvg_def, blockSampleMean_def, hblocks.card_eq i]
  congr 2
  rw [Equiv.sum_comp (e i) (fun u : blocks i ↦ x u.1), Finset.sum_coe_sort (blocks i) x]

lemma measurable_card_cleanBlockMean_le {n k : ℕ}
    (blocks : Fin k → Finset (Fin n)) (U : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦
      (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) x ≤ U).card) := by
  rw [show (fun x : Fin n → ℝ ↦
      (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) x ≤ U).card) =
    fun x : Fin n → ℝ ↦ ∑ i : Fin k, if blockSampleMean (blocks i) x ≤ U then 1 else 0 by
    ext x; exact Finset.card_filter _ _]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (measurableSet_le (measurable_blockSampleMean (blocks i)) measurable_const)
      measurable_const measurable_const

lemma hasLaw_card_cleanBlockMean_le (p : Measure ℝ) [IsProbabilityMeasure p]
    {n k : ℕ} {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    (t : ℝ) :
    HasLaw
      (fun x : Fin n → ℝ ↦
        (Finset.univ.filter fun i : Fin k ↦
          blockSampleMean (blocks i) x ≤ distMean p + t).card)
      (Bin(k, ⟨centeredMeanCdf p (n / k) t,
        ⟨by rw [centeredMeanCdf_def]; exact cdf_nonneg _ t,
         by rw [centeredMeanCdf_def]; exact cdf_le_one _ t⟩⟩))
      (Measure.pi fun _ : Fin n ↦ p) := by
  set m := n / k
  let p₀ : unitInterval := ⟨centeredMeanCdf p m t,
    ⟨by rw [centeredMeanCdf_def]; exact cdf_nonneg _ t,
     by rw [centeredMeanCdf_def]; exact cdf_le_one _ t⟩⟩
  let Q := Measure.pi fun _ : Fin k ↦ centeredMeanLaw p m
  let ind : Fin k → (Fin k → ℝ) → ℕ := fun i z ↦
    if z i ≤ t then 1 else 0
  have hind_indep : iIndepFun ind Q :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ fun y : ℝ ↦ if y ≤ t then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hind_law : ∀ i : Fin k, HasLaw (ind i) Ber((1 : ℕ), 0, p₀) Q := fun i ↦ by
    have heval := (measurePreserving_eval (fun _ : Fin k ↦ centeredMeanLaw p m) i).hasLaw
    have h1 := hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := centeredMeanLaw p m)
      (s := Set.Iic t) measurableSet_Iic.nullMeasurableSet
    have hp₀ : (⟨(centeredMeanLaw p m).real (Set.Iic t), by simp⟩ : unitInterval) = p₀ := by
      ext; dsimp [p₀]; rw [centeredMeanCdf_def, cdf_eq_real]
    rw [hp₀] at h1
    refine (h1.comp heval).congr (Eventually.of_forall fun z ↦ ?_)
    dsimp [Function.comp_def, ind]
    by_cases h : z i ≤ t <;> simp [Set.indicator, h]
  have hsum_law : HasLaw (fun z : Fin k → ℝ ↦ ∑ i : Fin k, ind i z) Bin(k, p₀) Q := by
    simpa [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_indep hind_law
  refine (hsum_law.comp (measurePreserving_cleanBlockCenteredMeans p hblocks).hasLaw).congr ?_
  filter_upwards with x
  dsimp [Function.comp_def, ind]; rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : blockSampleMean (blocks i) x ≤ distMean p + t
  · have h' : blockSampleMean (blocks i) x - distMean p ≤ t := by linarith
    simp [h, h']
  · have h' : ¬(blockSampleMean (blocks i) x - distMean p ≤ t) := by linarith
    simp [h, h']

lemma binomial_real_Iic_antitone (k r : ℕ) {q₁ q₂ : unitInterval}
    (hq : (q₁ : ℝ) ≤ (q₂ : ℝ)) :
    Bin(k, q₂).real (Set.Iic r) ≤ Bin(k, q₁).real (Set.Iic r) := by
  rw [TauCeti.Probability.binomial_real_Iic, TauCeti.Probability.binomial_real_Iic]
  split_ifs
  · exact le_rfl
  · exact TauCeti.regularizedIncompleteBeta_monotone _ _ (by linarith)

/-- Deterministic order-statistic shift under `attackShiftSample`: if at least `r` of the
$\lceil k / 2 \rceil$ lowest clean-mean blocks are hit by outliers, `0 ≤ shift`, `m * U < shift`,
and at most `(k - 1) / 2 + r` clean block means are `≤ U`, then the post-attack MoM exceeds `U`. -/
lemma lt_medianOfMeans_attackShiftSample_of_hit_and_clean_le {n k s : ℕ} [NeZero k]
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {ω : UniformAttackSpace n s} {shift U : ℝ} (hshift : 0 ≤ shift)
    (hU : ((n / k : ℕ) : ℝ) * U < shift) {r : ℕ}
    (hhit : r ≤ lowCleanBlockHitCount blocks ω.1 ω.2.1)
    (hclean : (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) ω.1 ≤ U).card ≤
      (k - 1) / 2 + r) :
    U < medianOfMeans blocks (attackShiftSample shift ω) := by
  rw [medianOfMeans_def]
  by_contra hle; push Not at hle
  rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hle
  let cleanLe := Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) ω.1 ≤ U
  let postLe := Finset.univ.filter fun i : Fin k ↦
    blockSampleMean (blocks i) (attackShiftSample shift ω) ≤ U
  have hclean_card : cleanLe.card ≤ (k - 1) / 2 + r := hclean
  have hpost_gt : (k - 1) / 2 < postLe.card := hle
  have hpost_sub : postLe ⊆ cleanLe := fun i hi ↦ by
    have hmono : blockSampleMean (blocks i) ω.1 ≤
        blockSampleMean (blocks i) (attackShiftSample shift ω) := by
      rw [blockSampleMean_def, blockSampleMean_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ le_attackShiftSample_of_nonneg hshift ω j) (by positivity)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono.trans (Finset.mem_filter.mp hi).2⟩
  have hpost_unhit : ∀ i ∈ postLe, ¬(blocks i ∩ ω.2.1).Nonempty := fun i hi hinter ↦
    not_lt_of_ge (Finset.mem_filter.mp hi).2
      (lt_blockSampleMean_attackShiftSample_of_inter_nonempty hinter hshift
        (by rwa [hblocks.card_eq i]))
  rcases le_or_gt cleanLe.card ((k - 1) / 2) with hsmall | hlarge
  · exact not_lt_of_ge ((Finset.card_le_card hpost_sub).trans hsmall) hpost_gt
  · have hM_le : (k + 1) / 2 ≤ cleanLe.card := by omega
    have hlow_in_clean : ∀ r₀ : Fin ((k + 1) / 2), lowCleanBlockIndex blocks ω.1 r₀ ∈ cleanLe := by
      intro r₀; by_contra hnot
      have hgt : U < blockSampleMean (blocks (lowCleanBlockIndex blocks ω.1 r₀)) ω.1 :=
        lt_of_not_ge fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      let perm := Tuple.sort (fun i : Fin k ↦ blockSampleMean (blocks i) ω.1)
      have hmap_sub : cleanLe.map perm.symm.toEmbedding ⊆
          Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (r₀ : ℕ)) := by
        intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hj_ge; push Not at hj_ge
        have hmono : blockSampleMean (blocks (lowCleanBlockIndex blocks ω.1 r₀)) ω.1 ≤
            blockSampleMean (blocks (perm (perm.symm i))) ω.1 :=
          Tuple.monotone_sort (fun l : Fin k ↦ blockSampleMean (blocks l) ω.1)
            (show (⟨r₀.1, by have := NeZero.pos k; omega⟩ : Fin k) ≤ perm.symm i from hj_ge)
        rw [Equiv.apply_symm_apply] at hmono
        exact not_lt_of_ge (Finset.mem_filter.mp hi).2 (hgt.trans_le hmono)
      have hcard_lt : cleanLe.card < (k + 1) / 2 := by
        calc
          cleanLe.card = (cleanLe.map perm.symm.toEmbedding).card := (Finset.card_map _).symm
          _ ≤ (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (r₀ : ℕ)).card :=
            Finset.card_le_card hmap_sub
          _ = (Finset.Iio (⟨r₀.1, by have := NeZero.pos k; omega⟩ : Fin k)).card := by
            congr 1; ext j; simp [Fin.lt_def]
          _ = (r₀ : ℕ) := Fin.card_Iio _
          _ < (k + 1) / 2 := r₀.2
      omega
    classical
    let hitLow := (Finset.univ.filter fun r₀ : Fin ((k + 1) / 2) ↦
      (blocks (lowCleanBlockIndex blocks ω.1 r₀) ∩ ω.2.1).Nonempty).image
        (lowCleanBlockIndex blocks ω.1)
    have hhitLow_card : r ≤ hitLow.card := by
      rwa [Finset.card_image_of_injective _ (injective_lowCleanBlockIndex blocks ω.1),
        ← lowCleanBlockHitCount_def]
    have hhitLow_sub : hitLow ⊆ cleanLe := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨r₀, _, rfl⟩
      exact hlow_in_clean r₀
    have hpost_sdiff : postLe ⊆ cleanLe \ hitLow := fun i hi ↦
      Finset.mem_sdiff.mpr ⟨hpost_sub hi, fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨r₀, hr₀, rfl⟩
        exact hpost_unhit _ hi (Finset.mem_filter.mp hr₀).2⟩
    have hsdiff_card : (cleanLe \ hitLow).card = cleanLe.card - hitLow.card :=
      Finset.card_sdiff_of_subset hhitLow_sub
    have h1 : postLe.card ≤ (cleanLe \ hitLow).card := Finset.card_le_card hpost_sdiff
    have h2 : hitLow.card ≤ cleanLe.card := Finset.card_le_card hhitLow_sub
    omega

end Papers.arxiv_2510_07867
