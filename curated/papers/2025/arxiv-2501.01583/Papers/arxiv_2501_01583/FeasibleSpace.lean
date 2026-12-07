module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keziban Saloglu, Ehsan Taheri,
   "Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
   Trajectories", arXiv:2501.01583 (v1), https://arxiv.org/abs/2501.01583v1. Original paper
   copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2501_01583.BaseSelection

/-!
# Multi-Anchor Feasible Revolution-Sum Spaces, Solution-Family Combinatorics, and Open Feasibility

Formalization of the multi-anchor solution-family classification, feasible revolution-sum spaces,
necessary and sufficient open time-feasibility criterion, continuum-versus-singleton period-space
dichotomy, Earth-to-Dionysus benchmark family counts, and statement-discrepancy counterexamples of
Keziban Saloglu and Ehsan Taheri, *"Classification and Feasibility Assessment of Infinitely Many
Iso-Impulse Three-Dimensional Trajectories"* (`arXiv:2501.01583v1`), under standard Lean axioms.

## Main declarations

- `MultiAPFamily`, `MultiAPFamily.numPhasing` (`MultiAPFamily.numPhasing_def`),
  `MultiAPFamily.revCount` (`MultiAPFamily.revCount_def`), `MultiAPFamily.revCount_pos`,
  `MultiAPFamily.sum_revCount`, `MultiAPFamily.sum_revCount_real`, `MultiAPFamily.numPhasing_pos`,
  `card_multiAPFamily`: canonical representation of multi-anchor solution families via positive
  integer compositions `Composition (M i)` and the exact $K = \prod_{i=1}^{n_i} 2^{M_i - 1}$
  family-cardinality formula.
- `earthDionysusNumPhasingPair` (`earthDionysusNumPhasingPair_def`), `card_multiAPFamily_two_one`,
  `card_multiAPFamily_three_one`, `card_earthDionysusFamilies`, `card_earthDionysus_one_one`,
  `card_earthDionysus_two_one`, `card_earthDionysus_three_one`, `sum_card_earthDionysus_partition`:
  exact $2 + 4 = 6$ total family count and $2 + 3 + 1 = 6$ phasing-orbit-count partition across
  $(M_1, M_2) \in \{(2, 1), (3, 1)\}$ for the two-anchor Earth-to-Dionysus benchmark.
- `IsOpenRevSumFeasible` (`isOpenRevSumFeasible_def`, `isOpenRevSumFeasible_iff`),
  `IsValidFamilyPeriods` (`isValidFamilyPeriods_def`, `isValidFamilyPeriods_iff`),
  `IsValidFamilyPeriods.sum_lt_tofP_lt_sum`, `IsValidFamilyPeriods.isOpenRevSumFeasible`,
  `exists_validFamilyPeriods_of_isOpenRevSumFeasible`,
  `nonempty_validFamilyPeriods_iff_isOpenRevSumFeasible`: repaired necessary and sufficient strict
  open-interval multi-anchor time-feasibility criterion valid uniformly across all solution families
  of a given revolution-sum vector $M$.
- `feasibleRevSumSet` (`feasibleRevSumSet_def`, `mem_feasibleRevSumSet_iff`),
  `finite_feasibleRevSumSet`, `IsOpenRevSumFeasible.mul_lower_lt_sub_erase`,
  `IsOpenRevSumFeasible.sub_erase_upper_lt_mul_upper`: finiteness and coordinate bounds of the
  integer revolution-sum feasible set.
- `subsingleton_validFamilyPeriods_of_sum_numPhasing_eq_one`,
  `exists_injOn_Ioo_validFamilyPeriods_of_two_le_sum`,
  `infinite_validFamilyPeriods_of_two_le_sum`: sharp singleton-versus-continuum dichotomy governed
  by the total phasing-orbit count $\sum_i n_{p,i}$.
- `PaperLiteralEqFeas2` (`paperLiteralEqFeas2_def`, `paperLiteralEqFeas2_iff`),
  `PaperLiteralEqFeas3` (`paperLiteralEqFeas3_def`, `paperLiteralEqFeas3_iff`),
  `isBoundKeplerChain_hohmann_one_four`, `anchorPeriod_strictChain_hohmann_one_four`,
  `discrepancy1_false_negative_twoImpulse`, `discrepancy1_false_positive_boundary_twoImpulse`,
  `discrepancy1_false_negative_hohmann`, `discrepancy1_false_positive_boundary_hohmann`: literal
  single-anchor-quotient feasibility predicates and separating false-negative and boundary
  false-positive counterexamples on bound two-impulse Keplerian chains and `hohmannChain3D 1 1 4`.

## Source correspondence

From `arXiv:2501.01583v1`:
- `Methods.tex` Sec. I.A (line 33) & Sec. III (lines 193–205): `MultiAPFamily`,
  `MultiAPFamily.numPhasing`, `MultiAPFamily.revCount`, `card_multiAPFamily`,
  `subsingleton_validFamilyPeriods_of_sum_numPhasing_eq_one`,
  `exists_injOn_Ioo_validFamilyPeriods_of_two_le_sum`,
  `infinite_validFamilyPeriods_of_two_le_sum`.
- `Methods.tex` Sec. III.B (lines 229–256), Eqs. `\eqref{eq:feas2}` (13), `\eqref{eq:feas1}` (14),
  `\eqref{eq:feas3}` (15): `IsOpenRevSumFeasible`, `IsValidFamilyPeriods`,
  `IsValidFamilyPeriods.sum_lt_tofP_lt_sum`, `exists_validFamilyPeriods_of_isOpenRevSumFeasible`,
  `nonempty_validFamilyPeriods_iff_isOpenRevSumFeasible`, `feasibleRevSumSet`,
  `finite_feasibleRevSumSet`, `IsOpenRevSumFeasible.mul_lower_lt_sub_erase`,
  `IsOpenRevSumFeasible.sub_erase_upper_lt_mul_upper`, `PaperLiteralEqFeas2`,
  `PaperLiteralEqFeas3`, `discrepancy1_false_negative_hohmann`,
  `discrepancy1_false_positive_boundary_hohmann`.
- `Results.tex` Sec. IV.A (lines 110–135): `earthDionysusNumPhasingPair`,
  `card_multiAPFamily_two_one`, `card_multiAPFamily_three_one`, `card_earthDionysusFamilies`,
  `card_earthDionysus_one_one`, `card_earthDionysus_two_one`, `card_earthDionysus_three_one`,
  `sum_card_earthDionysus_partition`, `feasibleRevSumSet_earthDionysus_eq`.

## Formalization notes

In `arXiv:2501.01583v1`, `Methods.tex` Sec. III.B Eqs. `\eqref{eq:feas2}` (line 236) and
`\eqref{eq:feas3}` (line 249) subtract the minimum-period contributions $\sum_{i \ge 2} M_i L_i$
when testing the upper bound against $T_{k,1}(\alpha_{k,1} = 1)$ (instead of the maximum-period
contributions $\sum_{i \ge 2} M_i U_i$) and use non-strict inequalities $\le$ despite open
impulse-ratio intervals $\alpha_{k,i} \in (0, 1)$. Consequently, Eq. `\eqref{eq:feas2}` exhibits
both false negatives on interior multi-anchor time budgets with infinitely many valid solutions and
false positives at boundary equality; `IsOpenRevSumFeasible` provides the sharp repaired criterion
(see `Papers/arxiv_2501_01583/README.md`).
-/

public section

namespace Papers.arxiv_2501_01583

open scoped BigOperators

/-! ### Canonical multi-anchor solution families and exact cardinality -/

/-- Multi-anchor solution family for prescribed total phasing-orbit revolution counts
`M : Fin n_i → ℕ`, assigning to each impulse anchor `i` an ordered positive integer composition of
`M i`. -/
abbrev MultiAPFamily {n_i : ℕ} (M : Fin n_i → ℕ) : Type :=
  (i : Fin n_i) → Composition (M i)

namespace MultiAPFamily

/-- Number of distinct intermediate phasing orbits $n_{p,i}$ introduced at anchor `i` in solution
family `c`. -/
@[expose]
def numPhasing {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i) : ℕ :=
  (c i).length

lemma numPhasing_def {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i) :
    c.numPhasing i = (c i).length := by rfl

/-- Positive integer revolution multiplicity $N_{k,i}$ on the `k`-th intermediate phasing orbit at
anchor `i` in solution family `c`. -/
@[expose]
def revCount {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i)
    (k : Fin (c.numPhasing i)) : ℕ :=
  (c i).blocksFun k

lemma revCount_def {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i)
    (k : Fin (c.numPhasing i)) : c.revCount i k = (c i).blocksFun k := by rfl

/-- Every intermediate phasing orbit in a `MultiAPFamily` carries at least one full revolution. -/
theorem revCount_pos {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i)
    (k : Fin (c.numPhasing i)) : 1 ≤ c.revCount i k :=
  (c i).one_le_blocksFun k

/-- The phasing-orbit revolution multiplicities at anchor `i` sum to the prescribed anchor total
`M i`. -/
@[simp, grind =]
theorem sum_revCount {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i) :
    ∑ k : Fin (c.numPhasing i), c.revCount i k = M i :=
  (c i).sum_blocksFun

/-- Real-cast version of `MultiAPFamily.sum_revCount`: the real revolution weights at anchor `i`
sum to `(M i : ℝ)`. -/
@[simp]
theorem sum_revCount_real {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i) :
    ∑ k : Fin (c.numPhasing i), (c.revCount i k : ℝ) = (M i : ℝ) := by
  exact_mod_cast c.sum_revCount i

/-- Whenever `1 ≤ M i`, anchor `i` has at least one intermediate phasing orbit in `c`. -/
theorem numPhasing_pos {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) {i : Fin n_i}
    (hM : 1 ≤ M i) : 1 ≤ c.numPhasing i :=
  (c i).length_pos_of_pos hM

/-- The number of distinct phasing orbits at anchor `i` never exceeds the revolution sum `M i`. -/
theorem numPhasing_le {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M) (i : Fin n_i) :
    c.numPhasing i ≤ M i :=
  (c i).length_le

end MultiAPFamily

/-- **Exact Multi-Anchor Family Cardinality**: a revolution-sum vector `M : Fin n_i → ℕ` generates
exactly $K = \prod_{i=1}^{n_i} 2^{M_i - 1}$ distinct solution families. -/
theorem card_multiAPFamily {n_i : ℕ} (M : Fin n_i → ℕ) :
    Fintype.card (MultiAPFamily M) = ∏ i : Fin n_i, 2 ^ (M i - 1) := by
  rw [Fintype.card_pi]
  simp only [composition_card]

/-! ### Earth-to-Dionysus two-anchor benchmark family partition -/

/-- Pair `(n_{p,1}, n_{p,2})` of phasing-orbit counts across the two feasible revolution-sum vectors
`![2, 1]` and `![3, 1]` of the two-anchor Earth-to-Dionysus benchmark. -/
def earthDionysusNumPhasingPair (fam : MultiAPFamily ![2, 1] ⊕ MultiAPFamily ![3, 1]) : ℕ × ℕ :=
  Sum.elim (fun c ↦ (c.numPhasing 0, c.numPhasing 1)) (fun c ↦ (c.numPhasing 0, c.numPhasing 1)) fam

lemma earthDionysusNumPhasingPair_def
    (fam : MultiAPFamily ![2, 1] ⊕ MultiAPFamily ![3, 1]) :
    earthDionysusNumPhasingPair fam =
      Sum.elim (fun c ↦ (c.numPhasing 0, c.numPhasing 1))
        (fun c ↦ (c.numPhasing 0, c.numPhasing 1)) fam := by rfl

@[simp, grind =]
lemma earthDionysusNumPhasingPair_inl (c : MultiAPFamily ![2, 1]) :
    earthDionysusNumPhasingPair (Sum.inl c) = (c.numPhasing 0, c.numPhasing 1) := by rfl

@[simp, grind =]
lemma earthDionysusNumPhasingPair_inr (c : MultiAPFamily ![3, 1]) :
    earthDionysusNumPhasingPair (Sum.inr c) = (c.numPhasing 0, c.numPhasing 1) := by rfl

/-- Revolution-sum vector `![2, 1]` generates exactly $2^{2-1} \cdot 2^{1-1} = 2$ solution
families. -/
theorem card_multiAPFamily_two_one : Fintype.card (MultiAPFamily ![2, 1]) = 2 := by
  rw [card_multiAPFamily, Fin.prod_univ_two]
  norm_num

/-- Revolution-sum vector `![3, 1]` generates exactly $2^{3-1} \cdot 2^{1-1} = 4$ solution
families. -/
theorem card_multiAPFamily_three_one : Fintype.card (MultiAPFamily ![3, 1]) = 4 := by
  rw [card_multiAPFamily, Fin.prod_univ_two]
  norm_num

/-- Across `![2, 1]` and `![3, 1]`, the two-anchor Earth-to-Dionysus benchmark has $2 + 4 = 6$
total solution families. -/
theorem card_earthDionysusFamilies :
    Fintype.card (MultiAPFamily ![2, 1] ⊕ MultiAPFamily ![3, 1]) = 6 := by
  rw [Fintype.card_sum, card_multiAPFamily_two_one, card_multiAPFamily_three_one]

/-- Exactly `2` Earth-to-Dionysus benchmark families have `(n_{p,1}, n_{p,2}) = (1, 1)` (one
phasing orbit at each anchor). -/
theorem card_earthDionysus_one_one :
    (Finset.univ.filter fun fam ↦ earthDionysusNumPhasingPair fam = (1, 1)).card = 2 := by
  decide

/-- Exactly `3` Earth-to-Dionysus benchmark families have `(n_{p,1}, n_{p,2}) = (2, 1)` (two
phasing orbits at the first anchor and one at the second). -/
theorem card_earthDionysus_two_one :
    (Finset.univ.filter fun fam ↦ earthDionysusNumPhasingPair fam = (2, 1)).card = 3 := by
  decide

/-- Exactly `1` Earth-to-Dionysus benchmark family has `(n_{p,1}, n_{p,2}) = (3, 1)` (three
phasing orbits at the first anchor and one at the second). -/
theorem card_earthDionysus_three_one :
    (Finset.univ.filter fun fam ↦ earthDionysusNumPhasingPair fam = (3, 1)).card = 1 := by
  decide

/-- Exhaustive $2 + 3 + 1 = 6$ partition of the Earth-to-Dionysus benchmark solution families by
phasing-orbit count pairs `(1, 1)`, `(2, 1)`, and `(3, 1)`. -/
theorem sum_card_earthDionysus_partition :
    (Finset.univ.filter fun fam ↦ earthDionysusNumPhasingPair fam = (1, 1)).card +
      (Finset.univ.filter fun fam ↦ earthDionysusNumPhasingPair fam = (2, 1)).card +
      (Finset.univ.filter fun fam ↦ earthDionysusNumPhasingPair fam = (3, 1)).card =
      Fintype.card (MultiAPFamily ![2, 1] ⊕ MultiAPFamily ![3, 1]) := by
  rw [card_earthDionysus_one_one, card_earthDionysus_two_one, card_earthDionysus_three_one,
    card_earthDionysusFamilies]

/-! ### Necessary and sufficient multi-anchor open time-feasibility criterion -/

/-- Repaired multi-anchor open time-feasibility predicate for revolution-sum vector `M`, strict
endpoint period bounds `(L i, U i)`, and phasing-only available time of flight `tofP`:
$\sum_i M_i L_i < \mathrm{tofP} < \sum_i M_i U_i$ with $L_i < U_i$ and $M_i \ge 1$ at every
anchor. -/
def IsOpenRevSumFeasible {n_i : ℕ} (L U : Fin n_i → ℝ) (M : Fin n_i → ℕ) (tofP : ℝ) : Prop :=
  (∀ i, L i < U i) ∧ (∀ i, 1 ≤ M i) ∧
    (∑ i, (M i : ℝ) * L i) < tofP ∧ tofP < ∑ i, (M i : ℝ) * U i

lemma isOpenRevSumFeasible_def {n_i : ℕ} (L U : Fin n_i → ℝ) (M : Fin n_i → ℕ) (tofP : ℝ) :
    IsOpenRevSumFeasible L U M tofP =
      ((∀ i, L i < U i) ∧ (∀ i, 1 ≤ M i) ∧
        (∑ i, (M i : ℝ) * L i) < tofP ∧ tofP < ∑ i, (M i : ℝ) * U i) := by rfl

@[simp, grind =]
lemma isOpenRevSumFeasible_iff {n_i : ℕ} {L U : Fin n_i → ℝ} {M : Fin n_i → ℕ} {tofP : ℝ} :
    IsOpenRevSumFeasible L U M tofP ↔
      (∀ i, L i < U i) ∧ (∀ i, 1 ≤ M i) ∧
        (∑ i, (M i : ℝ) * L i) < tofP ∧ tofP < ∑ i, (M i : ℝ) * U i := Iff.rfl

/-- `IsOpenRevSumFeasible` forces at least one impulse anchor (`0 < n_i`), since at `n_i = 0` both
weighted period sums vanish. -/
theorem IsOpenRevSumFeasible.n_pos {n_i : ℕ} {L U : Fin n_i → ℝ} {M : Fin n_i → ℕ} {tofP : ℝ}
    (h : IsOpenRevSumFeasible L U M tofP) : 0 < n_i := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  subst h0
  rcases h with ⟨_, _, hlo, hhi⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlo hhi
  linarith

/-- Validity of an assignment `T` of strictly increasing intermediate phasing orbital periods inside
`(L i, U i)` summing with revolution multiplicities `c.revCount` to `tofP`. -/
def IsValidFamilyPeriods {n_i : ℕ} (L U : Fin n_i → ℝ) {M : Fin n_i → ℕ} (c : MultiAPFamily M)
    (tofP : ℝ) (T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ) : Prop :=
  (∀ i, StrictMono (T i)) ∧ (∀ i k, T i k ∈ Set.Ioo (L i) (U i)) ∧
    (∑ i, ∑ k, (c.revCount i k : ℝ) * T i k) = tofP

lemma isValidFamilyPeriods_def {n_i : ℕ} (L U : Fin n_i → ℝ) {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) (tofP : ℝ) (T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ) :
    IsValidFamilyPeriods L U c tofP T =
      ((∀ i, StrictMono (T i)) ∧ (∀ i k, T i k ∈ Set.Ioo (L i) (U i)) ∧
        (∑ i, ∑ k, (c.revCount i k : ℝ) * T i k) = tofP) := by rfl

@[simp, grind =]
lemma isValidFamilyPeriods_iff {n_i : ℕ} {L U : Fin n_i → ℝ} {M : Fin n_i → ℕ}
    {c : MultiAPFamily M} {tofP : ℝ} {T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ} :
    IsValidFamilyPeriods L U c tofP T ↔
      (∀ i, StrictMono (T i)) ∧ (∀ i k, T i k ∈ Set.Ioo (L i) (U i)) ∧
        (∑ i, ∑ k, (c.revCount i k : ℝ) * T i k) = tofP := Iff.rfl

/-- **Forward Necessity of Open Time-Feasibility**: if `0 < n_i`, `∀ i, 1 ≤ M i`, and a valid
strictly increasing open-interval period assignment `T` exists for `c : MultiAPFamily M`, then
`L i < U i` at every anchor and $\sum_i M_i L_i < \mathrm{tofP} < \sum_i M_i U_i$. -/
theorem IsValidFamilyPeriods.sum_lt_tofP_lt_sum {n_i : ℕ} {L U : Fin n_i → ℝ} {M : Fin n_i → ℕ}
    {c : MultiAPFamily M} {tofP : ℝ} {T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ}
    (hn : 0 < n_i) (hM : ∀ i, 1 ≤ M i) (hT : IsValidFamilyPeriods L U c tofP T) :
    (∀ i, L i < U i) ∧ (∑ i, (M i : ℝ) * L i) < tofP ∧ tofP < ∑ i, (M i : ℝ) * U i := by
  rcases hT with ⟨_, hmem, hsum⟩
  have hLU : ∀ i, L i < U i := fun i ↦ by
    let k₀ : Fin (c.numPhasing i) := ⟨0, c.numPhasing_pos (hM i)⟩
    exact (hmem i k₀).1.trans (hmem i k₀).2
  have hne_i : (Finset.univ : Finset (Fin n_i)).Nonempty :=
    @Finset.univ_nonempty (Fin n_i) _ (Fin.pos_iff_nonempty.mp hn)
  have hlo_i : ∀ i : Fin n_i, (M i : ℝ) * L i < ∑ k, (c.revCount i k : ℝ) * T i k := fun i ↦ by
    have hne_k : (Finset.univ : Finset (Fin (c.numPhasing i))).Nonempty :=
      @Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp (c.numPhasing_pos (hM i)))
    rw [← c.sum_revCount_real i, Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty hne_k fun k _ ↦ ?_
    have hpos : (0 : ℝ) < (c.revCount i k : ℝ) := by exact_mod_cast c.revCount_pos i k
    exact mul_lt_mul_of_pos_left (hmem i k).1 hpos
  have hhi_i : ∀ i : Fin n_i, ∑ k, (c.revCount i k : ℝ) * T i k < (M i : ℝ) * U i := fun i ↦ by
    have hne_k : (Finset.univ : Finset (Fin (c.numPhasing i))).Nonempty :=
      @Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp (c.numPhasing_pos (hM i)))
    rw [← c.sum_revCount_real i, Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty hne_k fun k _ ↦ ?_
    have hpos : (0 : ℝ) < (c.revCount i k : ℝ) := by exact_mod_cast c.revCount_pos i k
    exact mul_lt_mul_of_pos_left (hmem i k).2 hpos
  refine ⟨hLU, ?_, ?_⟩
  · rw [← hsum]
    exact Finset.sum_lt_sum_of_nonempty hne_i fun i _ ↦ hlo_i i
  · rw [← hsum]
    exact Finset.sum_lt_sum_of_nonempty hne_i fun i _ ↦ hhi_i i

/-- Any valid period assignment `IsValidFamilyPeriods L U c tofP T` with `0 < n_i` and
`∀ i, 1 ≤ M i` implies `IsOpenRevSumFeasible L U M tofP`. -/
theorem IsValidFamilyPeriods.isOpenRevSumFeasible {n_i : ℕ} {L U : Fin n_i → ℝ} {M : Fin n_i → ℕ}
    {c : MultiAPFamily M} {tofP : ℝ} {T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ}
    (hn : 0 < n_i) (hM : ∀ i, 1 ≤ M i) (hT : IsValidFamilyPeriods L U c tofP T) :
    IsOpenRevSumFeasible L U M tofP := by
  obtain ⟨hLU, hlo, hhi⟩ := hT.sum_lt_tofP_lt_sum hn hM
  exact ⟨hLU, hM, hlo, hhi⟩

/-- Revolution-weighted mean phasing index
$\mu_i = (\sum_k N_{k,i} k) / M_i$ used to construct zero-sum strictly monotone period
perturbations at anchor `i`. -/
private noncomputable def meanPhasingIdx {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M)
    (i : Fin n_i) : ℝ :=
  (∑ k : Fin (c.numPhasing i), (c.revCount i k : ℝ) * (k.val : ℝ)) / (M i : ℝ)

/-- Centered linear period perturbation $T_{0,i} + \varepsilon (k - \mu_i)$ around anchor baseline
periods `T0`. -/
private noncomputable def perturbedPeriods {n_i : ℕ} (T0 : Fin n_i → ℝ) {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) (ε : ℝ) (i : Fin n_i) (k : Fin (c.numPhasing i)) : ℝ :=
  T0 i + ε * ((k.val : ℝ) - meanPhasingIdx c i)

private lemma sum_revCount_mul_sub_meanPhasingIdx {n_i : ℕ} {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) {i : Fin n_i} (hM : 1 ≤ M i) :
    ∑ k : Fin (c.numPhasing i), (c.revCount i k : ℝ) * ((k.val : ℝ) - meanPhasingIdx c i) = 0 := by
  have hM_ne : (M i : ℝ) ≠ 0 := by exact_mod_cast ( Nat.pos_of_ne_zero (by omega) ).ne'
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c.sum_revCount_real i,
    meanPhasingIdx]
  rw [mul_div_cancel₀ _ hM_ne, sub_self]

private lemma abs_sub_meanPhasingIdx_le {n_i : ℕ} {M : Fin n_i → ℕ} (c : MultiAPFamily M)
    {i : Fin n_i} (hM : 1 ≤ M i) (k : Fin (c.numPhasing i)) :
    |(k.val : ℝ) - meanPhasingIdx c i| ≤ (M i : ℝ) := by
  have hM_pos : (0 : ℝ) < (M i : ℝ) := by exact_mod_cast hM
  have hk_le : (k.val : ℝ) ≤ (M i : ℝ) := by
    exact_mod_cast k.isLt.le.trans (c.numPhasing_le i)
  have hμ_nonneg : 0 ≤ meanPhasingIdx c i :=
    div_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity) hM_pos.le
  have hμ_le : meanPhasingIdx c i ≤ (M i : ℝ) := by
    rw [meanPhasingIdx, div_le_iff₀ hM_pos]
    calc ∑ j : Fin (c.numPhasing i), (c.revCount i j : ℝ) * (j.val : ℝ)
        ≤ ∑ j : Fin (c.numPhasing i), (c.revCount i j : ℝ) * (M i : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast j.isLt.le.trans (c.numPhasing_le i)) (Nat.cast_nonneg _)
      _ = (M i : ℝ) * (M i : ℝ) := by rw [← Finset.sum_mul, c.sum_revCount_real]
  have hk_nonneg : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma exists_baseline_and_perturbed_valid {n_i : ℕ} {L U : Fin n_i → ℝ}
    {M : Fin n_i → ℕ} {tofP : ℝ} (h : IsOpenRevSumFeasible L U M tofP) (c : MultiAPFamily M) :
    ∃ (T0 : Fin n_i → ℝ) (δ : ℝ),
      (∀ i, T0 i ∈ Set.Ioo (L i) (U i)) ∧
      (∑ i, (M i : ℝ) * T0 i = tofP) ∧
      0 < δ ∧
      ∀ ε ∈ Set.Ioo 0 δ, IsValidFamilyPeriods L U c tofP (perturbedPeriods T0 c ε) := by
  have hn : 0 < n_i := h.n_pos
  rcases h with ⟨hLU, hM, hlo, hhi⟩
  set S_L : ℝ := ∑ i, (M i : ℝ) * L i
  set S_U : ℝ := ∑ i, (M i : ℝ) * U i
  have hdiff : 0 < S_U - S_L := sub_pos.mpr (hlo.trans hhi)
  set θ : ℝ := (tofP - S_L) / (S_U - S_L)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hlo) hdiff
  have hθ1 : θ < 1 := (div_lt_one hdiff).mpr (by linarith)
  let T0 : Fin n_i → ℝ := fun i ↦ (1 - θ) * L i + θ * U i
  have hT0_mem : ∀ i, T0 i ∈ Set.Ioo (L i) (U i) := fun i ↦ by
    dsimp [T0]
    exact ⟨by nlinarith [hLU i], by nlinarith [hLU i]⟩
  have hT0_sum : ∑ i, (M i : ℝ) * T0 i = tofP := by
    have hlin : ∀ i, (M i : ℝ) * T0 i = (1 - θ) * ((M i : ℝ) * L i) + θ * ((M i : ℝ) * U i) :=
      fun i ↦ by dsimp [T0]; ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1 - θ) * S_L + θ * S_U = tofP
    have hcancel : θ * (S_U - S_L) = tofP - S_L := div_mul_cancel₀ _ hdiff.ne'
    linarith
  have hne : (Finset.univ : Finset (Fin n_i)).Nonempty :=
    @Finset.univ_nonempty (Fin n_i) _ (Fin.pos_iff_nonempty.mp hn)
  let margin : Fin n_i → ℝ := fun i ↦ min (T0 i - L i) (U i - T0 i) / ((M i : ℝ) + 1)
  have hmargin_pos : ∀ i, 0 < margin i := fun i ↦
    div_pos (lt_min (sub_pos.mpr (hT0_mem i).1) (sub_pos.mpr (hT0_mem i).2)) (by positivity)
  let δ : ℝ := Finset.univ.inf' hne margin
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hmargin_pos i
  refine ⟨T0, δ, hT0_mem, hT0_sum, hδ_pos, fun ε hε ↦ ⟨fun i a b hab ↦ ?_, fun i k ↦ ?_, ?_⟩⟩
  · dsimp [perturbedPeriods]
    have hab_real : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
    nlinarith [hε.1]
  · have hε_lt : ε < margin i := lt_of_lt_of_le hε.2 (Finset.inf'_le margin (Finset.mem_univ i))
    have hprod_lt : ε * ((M i : ℝ) + 1) < min (T0 i - L i) (U i - T0 i) :=
      (lt_div_iff₀ (by positivity)).mp hε_lt
    have habs : |ε * ((k.val : ℝ) - meanPhasingIdx c i)| ≤ ε * (M i : ℝ) := by
      rw [abs_mul, abs_of_pos hε.1]
      exact mul_le_mul_of_nonneg_left (abs_sub_meanPhasingIdx_le c (hM i) k) hε.1.le
    have habs_lt : |perturbedPeriods T0 c ε i k - T0 i| < min (T0 i - L i) (U i - T0 i) := by
      dsimp [perturbedPeriods]
      rw [add_sub_cancel_left]
      exact lt_of_le_of_lt habs (by nlinarith [hε.1])
    obtain ⟨h1, h2⟩ := abs_lt.mp habs_lt
    exact ⟨by linarith [min_le_left (T0 i - L i) (U i - T0 i)],
      by linarith [min_le_right (T0 i - L i) (U i - T0 i)]⟩
  · have hsum_i : ∀ i : Fin n_i,
        ∑ k, (c.revCount i k : ℝ) * perturbedPeriods T0 c ε i k = (M i : ℝ) * T0 i := fun i ↦ by
      have hterm : ∀ k : Fin (c.numPhasing i),
          (c.revCount i k : ℝ) * perturbedPeriods T0 c ε i k =
            (c.revCount i k : ℝ) * T0 i +
              ε * ((c.revCount i k : ℝ) * ((k.val : ℝ) - meanPhasingIdx c i)) := fun k ↦ by
        dsimp [perturbedPeriods]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        c.sum_revCount_real i, sum_revCount_mul_sub_meanPhasingIdx c (hM i), mul_zero, add_zero]
    simp_rw [hsum_i, hT0_sum]

/-- **Converse Sufficiency of Open Time-Feasibility**: whenever `IsOpenRevSumFeasible L U M tofP`
holds, *every* solution family `c : MultiAPFamily M` admits a valid strictly increasing
open-interval period assignment summing to `tofP`. -/
theorem exists_validFamilyPeriods_of_isOpenRevSumFeasible {n_i : ℕ} {L U : Fin n_i → ℝ}
    {M : Fin n_i → ℕ} {tofP : ℝ} (h : IsOpenRevSumFeasible L U M tofP) (c : MultiAPFamily M) :
    ∃ T, IsValidFamilyPeriods L U c tofP T := by
  obtain ⟨T0, δ, _, _, hδ, hvalid⟩ := exists_baseline_and_perturbed_valid h c
  exact ⟨perturbedPeriods T0 c (δ / 2), hvalid (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩

/-- **Exact Open Time-Feasibility Characterization**: for `0 < n_i` and `∀ i, 1 ≤ M i`, a solution
family `c : MultiAPFamily M` admits at least one valid period vector iff
`IsOpenRevSumFeasible L U M tofP` holds. -/
theorem nonempty_validFamilyPeriods_iff_isOpenRevSumFeasible {n_i : ℕ} {L U : Fin n_i → ℝ}
    {M : Fin n_i → ℕ} (hn : 0 < n_i) (hM : ∀ i, 1 ≤ M i) (c : MultiAPFamily M) (tofP : ℝ) :
    {T | IsValidFamilyPeriods L U c tofP T}.Nonempty ↔ IsOpenRevSumFeasible L U M tofP :=
  ⟨fun ⟨_, hT⟩ ↦ hT.isOpenRevSumFeasible hn hM, fun h ↦
    exists_validFamilyPeriods_of_isOpenRevSumFeasible h c⟩

/-! ### Finiteness and coordinate bounds of the feasible revolution-sum space -/

/-- Set of integer revolution-sum vectors `M : Fin n_i → ℕ` satisfying
`IsOpenRevSumFeasible L U M tofP`. -/
def feasibleRevSumSet {n_i : ℕ} (L U : Fin n_i → ℝ) (tofP : ℝ) : Set (Fin n_i → ℕ) :=
  {M | IsOpenRevSumFeasible L U M tofP}

lemma feasibleRevSumSet_def {n_i : ℕ} (L U : Fin n_i → ℝ) (tofP : ℝ) :
    feasibleRevSumSet L U tofP = {M | IsOpenRevSumFeasible L U M tofP} := by rfl

@[simp, grind =]
lemma mem_feasibleRevSumSet_iff {n_i : ℕ} {L U : Fin n_i → ℝ} {tofP : ℝ} {M : Fin n_i → ℕ} :
    M ∈ feasibleRevSumSet L U tofP ↔ IsOpenRevSumFeasible L U M tofP := Iff.rfl

/-- **Coordinate Upper Bound on Feasible Revolution Sums**: when `∀ j, 0 ≤ L j` and
`IsOpenRevSumFeasible L U M tofP` holds, every coordinate `i` satisfies
$(M_i : \mathbb{R}) L_i < \mathrm{tofP} - \sum_{j \ne i} L_j$. -/
theorem IsOpenRevSumFeasible.mul_lower_lt_sub_erase {n_i : ℕ} {L U : Fin n_i → ℝ}
    {M : Fin n_i → ℕ} {tofP : ℝ} (h : IsOpenRevSumFeasible L U M tofP) (hL : ∀ j, 0 ≤ L j)
    (i : Fin n_i) :
    (M i : ℝ) * L i < tofP - ∑ j ∈ Finset.univ.erase i, L j := by
  rcases h with ⟨_, hM, hlo, _⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (M j : ℝ) * L j) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, L j ≤ ∑ j ∈ Finset.univ.erase i, (M j : ℝ) * L j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (M j : ℝ) := by exact_mod_cast hM j
    nlinarith [hL j]
  linarith

/-- **Coordinate Lower Bound at Unit Complement Multiplicity**: when `IsOpenRevSumFeasible` holds
and `M j = 1` for every `j ≠ i`, coordinate `i` satisfies
$\mathrm{tofP} - \sum_{j \ne i} U_j < (M_i : \mathbb{R}) U_i$. -/
theorem IsOpenRevSumFeasible.sub_erase_upper_lt_mul_upper {n_i : ℕ} {L U : Fin n_i → ℝ}
    {M : Fin n_i → ℕ} {tofP : ℝ} (h : IsOpenRevSumFeasible L U M tofP) {i : Fin n_i}
    (hM₁ : ∀ j, j ≠ i → M j = 1) :
    tofP - ∑ j ∈ Finset.univ.erase i, U j < (M i : ℝ) * U i := by
  rcases h with ⟨_, _, _, hhi⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (M j : ℝ) * U j) (Finset.mem_univ i)
  have herase : ∑ j ∈ Finset.univ.erase i, (M j : ℝ) * U j = ∑ j ∈ Finset.univ.erase i, U j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hM₁ j (Finset.ne_of_mem_erase hj), Nat.cast_one, one_mul]
  linarith

/-- **Finiteness of the Feasible Revolution-Sum Space**: when every lower period bound `L i` is
strictly positive, `feasibleRevSumSet L U tofP` is finite. -/
theorem finite_feasibleRevSumSet {n_i : ℕ} {L U : Fin n_i → ℝ} (hL : ∀ i, 0 < L i) (tofP : ℝ) :
    (feasibleRevSumSet L U tofP).Finite := by
  refine (Set.Finite.pi fun i : Fin n_i ↦ Set.finite_Iic ⌊tofP / L i⌋₊).subset fun M hM i _ ↦ ?_
  have hlt := hM.mul_lower_lt_sub_erase (fun j ↦ (hL j).le) i
  have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, L j := Finset.sum_nonneg fun j _ ↦ (hL j).le
  have hdiv : (M i : ℝ) ≤ tofP / L i :=
    ((lt_div_iff₀ (hL i)).mpr (by linarith)).le
  exact Nat.le_floor hdiv

/-! ### Singleton-versus-continuum dichotomy for family period spaces -/

/-- **Singleton Period-Space Degeneracy**: when the total number of intermediate phasing orbits
across all anchors satisfies $\sum_i n_{p,i} = 1$, at most one period vector `T` can satisfy
`IsValidFamilyPeriods L U c tofP T`. -/
theorem subsingleton_validFamilyPeriods_of_sum_numPhasing_eq_one {n_i : ℕ} (L U : Fin n_i → ℝ)
    {M : Fin n_i → ℕ} (c : MultiAPFamily M) (tofP : ℝ) (hsum : ∑ i, c.numPhasing i = 1) :
    {T | IsValidFamilyPeriods L U c tofP T}.Subsingleton := by
  intro T₁ hT₁ T₂ hT₂
  have hex : ∃ i₀ : Fin n_i, c.numPhasing i₀ ≠ 0 := by
    by_contra! hall
    simp [hall] at hsum
  obtain ⟨i₀, hi₀_ne⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ c.numPhasing i) (Finset.mem_univ i₀)
  rw [hsum] at hsplit
  have hi₀_eq : c.numPhasing i₀ = 1 := by omega
  have hother_zero : ∀ i : Fin n_i, i ≠ i₀ → c.numPhasing i = 0 := fun i hi ↦ by
    have hle := Finset.single_le_sum (f := fun j : Fin n_i ↦ c.numPhasing j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    omega
  have hcollapse : ∀ T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ,
      ∑ i, ∑ k, (c.revCount i k : ℝ) * T i k =
        (c.revCount i₀ ⟨0, by omega⟩ : ℝ) * T i₀ ⟨0, by omega⟩ := fun T ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have herase_zero : ∑ i ∈ Finset.univ.erase i₀, ∑ k, (c.revCount i k : ℝ) * T i k = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hz := hother_zero i (Finset.ne_of_mem_erase hi)
      exact Finset.sum_eq_zero fun k _ ↦ by exfalso; have := k.isLt; omega
    have huniv_i₀ : (Finset.univ : Finset (Fin (c.numPhasing i₀))) = {⟨0, by omega⟩} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun k _ ↦ Fin.ext (by omega)⟩
    rw [herase_zero, add_zero, huniv_i₀, Finset.sum_singleton]
  have heq_prod : (c.revCount i₀ ⟨0, by omega⟩ : ℝ) * T₁ i₀ ⟨0, by omega⟩ =
      (c.revCount i₀ ⟨0, by omega⟩ : ℝ) * T₂ i₀ ⟨0, by omega⟩ := by
    rw [← hcollapse T₁, ← hcollapse T₂, hT₁.2.2, hT₂.2.2]
  have hrev_ne : (c.revCount i₀ ⟨0, by omega⟩ : ℝ) ≠ 0 := by
    have hpos := c.revCount_pos i₀ ⟨0, by omega⟩
    exact_mod_cast (show 0 < c.revCount i₀ ⟨0, by omega⟩ by omega).ne'
  have heq₀ : T₁ i₀ ⟨0, by omega⟩ = T₂ i₀ ⟨0, by omega⟩ := mul_left_cancel₀ hrev_ne heq_prod
  funext i k
  by_cases hi : i = i₀
  · subst hi
    have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hk, heq₀]
  · exfalso
    have hz := hother_zero i hi
    have := k.isLt
    omega

/-- **Continuum Curve of Valid Family Periods**: whenever `IsOpenRevSumFeasible L U M tofP` holds
and $\sum_i n_{p,i} \ge 2$, there exists an injective real-interval curve
`γ : ℝ → (i : Fin n_i) → Fin (c.numPhasing i) → ℝ` on `(0, δ)` (`δ > 0`) consisting entirely of
valid strictly increasing period vectors for `c`. -/
theorem exists_injOn_Ioo_validFamilyPeriods_of_two_le_sum {n_i : ℕ} {L U : Fin n_i → ℝ}
    {M : Fin n_i → ℕ} {c : MultiAPFamily M} {tofP : ℝ} (h : IsOpenRevSumFeasible L U M tofP)
    (hsum : 2 ≤ ∑ i, c.numPhasing i) :
    ∃ δ > 0, ∃ γ : ℝ → (i : Fin n_i) → Fin (c.numPhasing i) → ℝ,
      Set.InjOn γ (Set.Ioo 0 δ) ∧ ∀ s ∈ Set.Ioo 0 δ, IsValidFamilyPeriods L U c tofP (γ s) := by
  obtain ⟨T0, δ₀, hT0_mem, hT0_sum, hδ₀, hpert⟩ := exists_baseline_and_perturbed_valid h c
  by_cases htwo : ∃ i₀ : Fin n_i, 2 ≤ c.numPhasing i₀
  · obtain ⟨i₀, hi₀⟩ := htwo
    refine ⟨δ₀, hδ₀, perturbedPeriods T0 c, fun s₁ _ s₂ _ hγ ↦ ?_, hpert⟩
    let k₀ : Fin (c.numPhasing i₀) := ⟨0, by omega⟩
    let k₁ : Fin (c.numPhasing i₀) := ⟨1, hi₀⟩
    have hμ_pos : 0 < meanPhasingIdx c i₀ := by
      have hM_pos : (0 : ℝ) < (M i₀ : ℝ) := by exact_mod_cast h.2.1 i₀
      refine div_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun j _ ↦ by positivity) (Finset.mem_univ k₁))) hM_pos
      have hr : (1 : ℝ) ≤ (c.revCount i₀ k₁ : ℝ) := by exact_mod_cast c.revCount_pos i₀ k₁
      simp only [k₁, Nat.cast_one, mul_one] at hr ⊢
      linarith
    have heval := congrFun (congrFun hγ i₀) k₀
    simp only [perturbedPeriods, k₀, Nat.cast_zero, zero_sub] at heval
    nlinarith
  · push Not at htwo
    have hone : ∀ i : Fin n_i, c.numPhasing i = 1 := fun i ↦
      le_antisymm (Nat.lt_succ_iff.mp (htwo i)) (c.numPhasing_pos (h.2.1 i))
    have hn₂ : 2 ≤ n_i := by
      simpa [hone] using hsum
    let i₁ : Fin n_i := ⟨0, by omega⟩
    let i₂ : Fin n_i := ⟨1, by omega⟩
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have hM₁_pos : (0 : ℝ) < (M i₁ : ℝ) := by exact_mod_cast h.2.1 i₁
    have hM₂_pos : (0 : ℝ) < (M i₂ : ℝ) := by exact_mod_cast h.2.1 i₂
    let δ : ℝ := min ((U i₁ - T0 i₁) * (M i₁ : ℝ)) ((T0 i₂ - L i₂) * (M i₂ : ℝ))
    have hδ_pos : 0 < δ := lt_min
      (mul_pos (sub_pos.mpr (hT0_mem i₁).2) hM₁_pos)
      (mul_pos (sub_pos.mpr (hT0_mem i₂).1) hM₂_pos)
    let γ : ℝ → (i : Fin n_i) → Fin (c.numPhasing i) → ℝ := fun s i _ ↦
      if i = i₁ then T0 i₁ + s / (M i₁ : ℝ)
      else if i = i₂ then T0 i₂ - s / (M i₂ : ℝ)
      else T0 i
    refine ⟨δ, hδ_pos, γ, fun s₁ _ s₂ _ hγ ↦ ?_, fun s hs ↦ ⟨fun i a b hab ↦ ?_, fun i k ↦ ?_, ?_⟩⟩
    · let k₁ : Fin (c.numPhasing i₁) := ⟨0, by rw [hone i₁]; exact zero_lt_one⟩
      have heval := congrFun (congrFun hγ i₁) k₁
      simp only [γ, ↓reduceIte] at heval
      have hdiv_eq : s₁ / (M i₁ : ℝ) = s₂ / (M i₁ : ℝ) := by linarith
      exact (div_left_inj₀ hM₁_pos.ne').mp hdiv_eq
    · exfalso
      have ha := a.isLt; have hb := b.isLt; have hi := hone i
      omega
    · dsimp [γ]
      split_ifs with h₁ h₂
      · subst h₁
        have hs_lt : s < (U i₁ - T0 i₁) * (M i₁ : ℝ) :=
          lt_of_lt_of_le hs.2 (min_le_left _ _)
        exact ⟨lt_add_of_lt_of_pos (hT0_mem i₁).1 (div_pos hs.1 hM₁_pos),
          by linarith [(div_lt_iff₀ hM₁_pos).mpr hs_lt]⟩
      · subst h₂
        have hs_lt : s < (T0 i₂ - L i₂) * (M i₂ : ℝ) :=
          lt_of_lt_of_le hs.2 (min_le_right _ _)
        exact ⟨by linarith [(div_lt_iff₀ hM₂_pos).mpr hs_lt],
          (sub_lt_self _ (div_pos hs.1 hM₂_pos)).trans (hT0_mem i₂).2⟩
      · exact hT0_mem i
    · have hinner : ∀ i : Fin n_i,
          ∑ k, (c.revCount i k : ℝ) * γ s i k =
            (M i : ℝ) * T0 i + (if i = i₁ then s else if i = i₂ then -s else 0) := fun i ↦ by
        dsimp [γ]
        rw [← Finset.sum_mul, c.sum_revCount_real i]
        split_ifs with h₁ h₂
        · subst h₁
          rw [mul_add, mul_div_cancel₀ _ hM₁_pos.ne']
        · subst h₂
          rw [mul_sub, mul_div_cancel₀ _ hM₂_pos.ne', sub_eq_add_neg]
        · rw [add_zero]
      simp_rw [hinner, Finset.sum_add_distrib, hT0_sum]
      have hzero : ∑ i : Fin n_i, (if i = i₁ then s else if i = i₂ then -s else 0) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _
            (Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
            (if i = i₁ then s else if i = i₂ then -s else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
          have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hi₁, hi₂]
        simp [hi₁₂.symm, hrest]
      rw [hzero, add_zero]

/-- **Infinitely Many Family Solutions**: whenever `IsOpenRevSumFeasible L U M tofP` holds and
$\sum_i n_{p,i} \ge 2$, the set `{T | IsValidFamilyPeriods L U c tofP T}` is infinite. -/
theorem infinite_validFamilyPeriods_of_two_le_sum {n_i : ℕ} {L U : Fin n_i → ℝ} {M : Fin n_i → ℕ}
    {c : MultiAPFamily M} {tofP : ℝ} (h : IsOpenRevSumFeasible L U M tofP)
    (hsum : 2 ≤ ∑ i, c.numPhasing i) :
    {T | IsValidFamilyPeriods L U c tofP T}.Infinite := by
  obtain ⟨δ, hδ, γ, hinj, hvalid⟩ := exists_injOn_Ioo_validFamilyPeriods_of_two_le_sum h hsum
  have hinf_Ioo : (Set.Ioo 0 δ).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ δ / ((n : ℝ) + 2))
      (fun m n hmn ↦ ?_) (fun n ↦ ?_)
    · have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have hcross := (div_eq_div_iff hm.ne' hn.ne').mp hmn
        nlinarith [hδ]
      have hmn_real : (m : ℝ) = (n : ℝ) := by linarith
      exact Nat.cast_injective hmn_real
    · have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos hδ (by positivity), div_lt_self hδ hn⟩
  refine (hinf_Ioo.image hinj).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hvalid s hs

/-! ### Statement-discrepancy predicates and bound-chain counterexamples -/

/-- Literal multi-anchor two-sided quotient inequality subtracting lower period bounds `L_rest` at
anchors $i \ge 2$ on both sides and using non-strict inequalities $\le$. -/
def PaperLiteralEqFeas2 {m : ℕ} (T₀ U₁ : ℝ) (L_rest : Fin m → ℝ) (M₁ : ℕ) (M_rest : Fin m → ℕ)
    (tofP : ℝ) : Prop :=
  T₀ ≤ (tofP - ∑ j, (M_rest j : ℝ) * L_rest j) / (M₁ : ℝ) ∧
    (tofP - ∑ j, (M_rest j : ℝ) * L_rest j) / (M₁ : ℝ) ≤ U₁

lemma paperLiteralEqFeas2_def {m : ℕ} (T₀ U₁ : ℝ) (L_rest : Fin m → ℝ) (M₁ : ℕ)
    (M_rest : Fin m → ℕ) (tofP : ℝ) :
    PaperLiteralEqFeas2 T₀ U₁ L_rest M₁ M_rest tofP =
      (T₀ ≤ (tofP - ∑ j, (M_rest j : ℝ) * L_rest j) / (M₁ : ℝ) ∧
        (tofP - ∑ j, (M_rest j : ℝ) * L_rest j) / (M₁ : ℝ) ≤ U₁) := by rfl

@[simp, grind =]
lemma paperLiteralEqFeas2_iff {m : ℕ} {T₀ U₁ : ℝ} {L_rest : Fin m → ℝ} {M₁ : ℕ}
    {M_rest : Fin m → ℕ} {tofP : ℝ} :
    PaperLiteralEqFeas2 T₀ U₁ L_rest M₁ M_rest tofP ↔
      T₀ ≤ (tofP - ∑ j, (M_rest j : ℝ) * L_rest j) / (M₁ : ℝ) ∧
        (tofP - ∑ j, (M_rest j : ℝ) * L_rest j) / (M₁ : ℝ) ≤ U₁ := Iff.rfl

/-- Literal lower-bound companion inequality testing $\mathrm{tofP} - \sum_{j} M_{\mathrm{rest},j}
L_{\mathrm{rest},j} \le U_1$ at $M_1 = 1$. -/
def PaperLiteralEqFeas3 {m : ℕ} (U₁ : ℝ) (L_rest : Fin m → ℝ) (M_rest : Fin m → ℕ)
    (tofP : ℝ) : Prop :=
  tofP - ∑ j, (M_rest j : ℝ) * L_rest j ≤ U₁

lemma paperLiteralEqFeas3_def {m : ℕ} (U₁ : ℝ) (L_rest : Fin m → ℝ) (M_rest : Fin m → ℕ)
    (tofP : ℝ) :
    PaperLiteralEqFeas3 U₁ L_rest M_rest tofP =
      (tofP - ∑ j, (M_rest j : ℝ) * L_rest j ≤ U₁) := by rfl

@[simp, grind =]
lemma paperLiteralEqFeas3_iff {m : ℕ} {U₁ : ℝ} {L_rest : Fin m → ℝ} {M_rest : Fin m → ℕ}
    {tofP : ℝ} :
    PaperLiteralEqFeas3 U₁ L_rest M_rest tofP ↔
      tofP - ∑ j, (M_rest j : ℝ) * L_rest j ≤ U₁ := Iff.rfl

/-- The explicit 3D coaxial Hohmann two-impulse base chain `hohmannChain3D 1 1 4` is a bound
elliptic non-collinear Keplerian chain. -/
theorem isBoundKeplerChain_hohmann_one_four :
    IsBoundKeplerChain 1 (hohmannChain3D 1 1 4) :=
  isBoundKeplerChain_hohmannChain3D zero_lt_one zero_lt_one (by norm_num)

/-- **False Negative of Literal Single-Anchor Quotient Inequality**: on any bound two-impulse
Keplerian chain `c` with strictly increasing periods $T_0 < T_{\mathrm{pf}} < T_f$ across both
anchors, the interior time budget
$\mathrm{tofP} = T_{\mathrm{pf}} + (T_{\mathrm{pf}} + T_f) / 2$ at `M = ![1, 1]` satisfies
`IsOpenRevSumFeasible` and admits infinitely many valid period vectors for every family, yet
violates both `PaperLiteralEqFeas2` and `PaperLiteralEqFeas3`. -/
theorem discrepancy1_false_negative_twoImpulse {mu : ℝ} {c : TwoImpulseBaseTrajectory}
    (hc : IsBoundKeplerChain mu c) (h0 : c.anchorPeriodZero mu 0 < c.anchorPeriodOne mu 0)
    (h1 : c.anchorPeriodZero mu 1 < c.anchorPeriodOne mu 1) :
    let tofP := c.anchorPeriodOne mu 0 + (c.anchorPeriodZero mu 1 + c.anchorPeriodOne mu 1) / 2
    IsOpenRevSumFeasible (fun i ↦ c.anchorPeriodZero mu i) (fun i ↦ c.anchorPeriodOne mu i)
        ![1, 1] tofP ∧
      (∀ fam : MultiAPFamily ![1, 1],
        {T | IsValidFamilyPeriods (fun i ↦ c.anchorPeriodZero mu i)
          (fun i ↦ c.anchorPeriodOne mu i) fam tofP T}.Infinite) ∧
      ¬ PaperLiteralEqFeas2 (c.initialPeriod mu) (c.anchorPeriodOne mu 0)
        ![c.anchorPeriodZero mu 1] 1 ![1] tofP ∧
      ¬ PaperLiteralEqFeas3 (c.anchorPeriodOne mu 0) ![c.anchorPeriodZero mu 1] ![1] tofP := by
  intro tofP
  have hcont : c.anchorPeriodOne mu 0 = c.anchorPeriodZero mu 1 :=
    hc.anchorPeriodOne_eq_anchorPeriodZero_succ 0
  have hfeas : IsOpenRevSumFeasible (fun i ↦ c.anchorPeriodZero mu i)
      (fun i ↦ c.anchorPeriodOne mu i) ![1, 1] tofP := by
    refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul, tofP]
      linarith
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul, tofP]
      linarith
  refine ⟨hfeas, fun fam ↦ infinite_validFamilyPeriods_of_two_le_sum hfeas ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    have hp0 : 1 ≤ fam.numPhasing 0 := fam.numPhasing_pos (by decide)
    have hp1 : 1 ≤ fam.numPhasing 1 := fam.numPhasing_pos (by decide)
    omega
  · rw [paperLiteralEqFeas2_iff, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Nat.cast_one, one_mul, div_one, tofP]
    rintro ⟨_, hhi⟩
    linarith
  · rw [paperLiteralEqFeas3_iff, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Nat.cast_one, one_mul, tofP]
    intro hhi
    linarith

/-- **False Positive at Boundary Equality**: on any bound two-impulse Keplerian chain `c` with
$T_0 < T_{\mathrm{pf}} < T_f$, the lower-boundary time budget
$\mathrm{tofP} = T_0 + T_{\mathrm{pf}}$ at `M = ![1, 1]` satisfies `PaperLiteralEqFeas2`, yet
admits *zero* valid open-interval period vectors in any solution family
`fam : MultiAPFamily ![1, 1]`. -/
theorem discrepancy1_false_positive_boundary_twoImpulse {mu : ℝ} {c : TwoImpulseBaseTrajectory}
    (hc : IsBoundKeplerChain mu c) (h0 : c.anchorPeriodZero mu 0 < c.anchorPeriodOne mu 0) :
    let tofP := c.anchorPeriodZero mu 0 + c.anchorPeriodZero mu 1
    PaperLiteralEqFeas2 (c.initialPeriod mu) (c.anchorPeriodOne mu 0)
        ![c.anchorPeriodZero mu 1] 1 ![1] tofP ∧
      ∀ fam : MultiAPFamily ![1, 1],
        ¬ ∃ T, IsValidFamilyPeriods (fun i ↦ c.anchorPeriodZero mu i)
          (fun i ↦ c.anchorPeriodOne mu i) fam tofP T := by
  intro tofP
  have hinit : c.anchorPeriodZero mu 0 = c.initialPeriod mu :=
    hc.anchorPeriodZero_zero_eq_initialPeriod
  refine ⟨?_, fun fam ⟨T, hT⟩ ↦ ?_⟩
  · rw [paperLiteralEqFeas2_iff, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Nat.cast_one, one_mul, div_one, tofP]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨_, hlo, _⟩ := hT.sum_lt_tofP_lt_sum (by decide) (fun i ↦ by fin_cases i <;> decide)
    rw [Fin.sum_univ_two] at hlo
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul, tofP] at hlo
    linarith

/-- Strict prograde period ordering $T_0 < T_{\mathrm{pf}} < T_f$ and junction continuity
$T_0(1) = T_1(0)$ on the explicit 3D coaxial Hohmann base chain `hohmannChain3D 1 1 4`. -/
theorem anchorPeriod_strictChain_hohmann_one_four :
    let c := hohmannChain3D 1 1 4
    c.anchorPeriodZero 1 0 < c.anchorPeriodOne 1 0 ∧
      c.anchorPeriodZero 1 1 < c.anchorPeriodOne 1 1 ∧
      c.anchorPeriodOne 1 0 = c.anchorPeriodZero 1 1 := by
  intro c
  obtain ⟨h0, h1⟩ :=
    anchorPeriod_lt_hohmannChain3D zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 4)
  exact ⟨h0, h1, isBoundKeplerChain_hohmann_one_four.anchorPeriodOne_eq_anchorPeriodZero_succ 0⟩

/-- **Concrete 3D Hohmann False Negative**: on the bound 3D coaxial Hohmann base chain
`c := hohmannChain3D 1 1 4` at `M = ![1, 1]` and
`tofP = c.anchorPeriodOne 1 0 + (c.anchorPeriodZero 1 1 + c.anchorPeriodOne 1 1) / 2`,
`IsOpenRevSumFeasible` holds and every family `fam : MultiAPFamily ![1, 1]` admits infinitely many
valid period assignments, yet both `PaperLiteralEqFeas2` and `PaperLiteralEqFeas3` fail. -/
theorem discrepancy1_false_negative_hohmann :
    let c := hohmannChain3D 1 1 4
    let tofP := c.anchorPeriodOne 1 0 + (c.anchorPeriodZero 1 1 + c.anchorPeriodOne 1 1) / 2
    IsOpenRevSumFeasible (fun i ↦ c.anchorPeriodZero 1 i) (fun i ↦ c.anchorPeriodOne 1 i)
        ![1, 1] tofP ∧
      (∀ fam : MultiAPFamily ![1, 1],
        {T | IsValidFamilyPeriods (fun i ↦ c.anchorPeriodZero 1 i)
          (fun i ↦ c.anchorPeriodOne 1 i) fam tofP T}.Infinite) ∧
      ¬ PaperLiteralEqFeas2 (c.initialPeriod 1) (c.anchorPeriodOne 1 0)
        ![c.anchorPeriodZero 1 1] 1 ![1] tofP ∧
      ¬ PaperLiteralEqFeas3 (c.anchorPeriodOne 1 0) ![c.anchorPeriodZero 1 1] ![1] tofP := by
  obtain ⟨h0, h1, _⟩ := anchorPeriod_strictChain_hohmann_one_four
  exact discrepancy1_false_negative_twoImpulse isBoundKeplerChain_hohmann_one_four h0 h1

/-- **Concrete 3D Hohmann Boundary False Positive**: on the bound 3D coaxial Hohmann base chain
`c := hohmannChain3D 1 1 4` at `M = ![1, 1]` and
`tofP = c.anchorPeriodZero 1 0 + c.anchorPeriodZero 1 1`, `PaperLiteralEqFeas2` holds, yet no
solution family `fam : MultiAPFamily ![1, 1]` admits any valid open-interval period assignment. -/
theorem discrepancy1_false_positive_boundary_hohmann :
    let c := hohmannChain3D 1 1 4
    let tofP := c.anchorPeriodZero 1 0 + c.anchorPeriodZero 1 1
    PaperLiteralEqFeas2 (c.initialPeriod 1) (c.anchorPeriodOne 1 0)
        ![c.anchorPeriodZero 1 1] 1 ![1] tofP ∧
      ∀ fam : MultiAPFamily ![1, 1],
        ¬ ∃ T, IsValidFamilyPeriods (fun i ↦ c.anchorPeriodZero 1 i)
          (fun i ↦ c.anchorPeriodOne 1 i) fam tofP T :=
  discrepancy1_false_positive_boundary_twoImpulse isBoundKeplerChain_hohmann_one_four
    anchorPeriod_strictChain_hohmann_one_four.1

/-- **Earth-to-Dionysus Feasible Revolution-Sum Classification** (`Results.tex` lines 112–114,
Fig. 11): with benchmark orbital period bounds $L = (365.25, 1161.47)$ days,
$U = (1161.47, 1191.88)$ days, and phasing time budget $\mathrm{tofP} = 2490.48$ days, the exact
feasible revolution-sum set is $\{![2, 1], ![3, 1]\}$. -/
theorem feasibleRevSumSet_earthDionysus_eq :
    feasibleRevSumSet ![365.25, 1161.47] ![1161.47, 1191.88] 2490.48 =
      ({![2, 1], ![3, 1]} : Set (Fin 2 → ℕ)) := by
  ext M
  rw [mem_feasibleRevSumSet_iff, isOpenRevSumFeasible_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hM, hlo, hhi⟩
    rw [Fin.sum_univ_two] at hlo hhi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlo hhi
    have hM0_ge : 1 ≤ M 0 := hM 0
    have hM1_ge : 1 ≤ M 1 := hM 1
    have hM1_eq : M 1 = 1 := by
      by_contra hne
      have h2 : (2 : ℝ) ≤ (M 1 : ℝ) := by exact_mod_cast show 2 ≤ M 1 by omega
      have h1 : (1 : ℝ) ≤ (M 0 : ℝ) := by exact_mod_cast hM0_ge
      nlinarith
    have hM0_le : M 0 ≤ 3 := by
      by_contra hgt
      have h4 : (4 : ℝ) ≤ (M 0 : ℝ) := by exact_mod_cast show 4 ≤ M 0 by omega
      have h1 : (1 : ℝ) ≤ (M 1 : ℝ) := by exact_mod_cast hM1_ge
      nlinarith
    have hM0_ge2 : 2 ≤ M 0 := by
      by_contra hlt
      have hM0_eq : M 0 = 1 := by omega
      rw [hM0_eq, hM1_eq] at hhi
      norm_num at hhi
    have hcases : M 0 = 2 ∨ M 0 = 3 := by omega
    rcases hcases with h0 | h0
    · left
      ext i
      fin_cases i <;> simp [h0, hM1_eq]
    · right
      ext i
      fin_cases i <;> simp [h0, hM1_eq]
  · rintro (rfl | rfl)
    · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
      · rw [Fin.sum_univ_two]; norm_num
      · rw [Fin.sum_univ_two]; norm_num
    · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
      · rw [Fin.sum_univ_two]; norm_num
      · rw [Fin.sum_univ_two]; norm_num

end Papers.arxiv_2501_01583

