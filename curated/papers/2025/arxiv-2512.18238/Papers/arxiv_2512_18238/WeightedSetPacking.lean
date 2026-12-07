module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ding Jia, Jingyu Zhu, Yu Sun, Aoqian Zhang,
   Shaoxu Song, Haiwei Zhang, Xiaojie Yuan, "Sync Without Guesswork: Incomplete Time Series
   Alignment", arXiv:2512.18238, https://arxiv.org/abs/2512.18238. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18238.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Set Packing Approximation (`BestImp`) and Proposition 1 (`arXiv:2512.18238`)

Formalization of Section 4 (`main.tex:259-270`) and Appendix A.1 (`main.tex:733-734`) of
*"Sync Without Guesswork: Incomplete Time Series Alignment"* (`arXiv:2512.18238`).

We formalize the greedy-initialized local improvement algorithm (`BestImp`, following
Chandra–Halldórsson 2001) on the conflict graph of `m`-column aligned tuples and prove
Proposition 1 unconditionally under standard Lean axioms.

## Main definitions

- `IsGreedyPacking` and `greedyInit`: greedy initial non-conflicting tuple packing (`main.tex:263`).
- `IsClaw` and `clawNeighbors`: local improvement claw `(x, Q)` and conflicting subset `I`
  (`main.tex:263-265`).
- `IsBestImpStep`, `IsBestImpTerminal`, `IsBestImpTrace`, `IsBestImpResult`: maximum-payoff
  claw replacement steps (including free-tuple insertion when a swap unblocks a tuple) and
  terminating executions (`main.tex:263-267`).

## Main results

- `greedyInit_isGreedyPacking`: existence of a greedy initial packing on any candidate set.
- `exists_bestImpResult`: every finite candidate set with positive tuple weights admits a
  terminating `BestImp` execution.
- `weighted_set_packing_bestImp_ratio`: general `2(m + 1)/3` approximation guarantee for
  `BestImp` on `m`-column tuple packings (`3 · W(O) ≤ 2(m + 1) · W(R_f)`).
- `proposition_1_weighted_set_packing_ratio`: Proposition 1 (`main.tex:268-270`), showing
  `3 / (2 * (m + 1)) ≤ totalWeight D wp R_f / totalWeight D wp R_opt` whenever the composed
  packing `R_f` satisfies the model constraint `Δ(R_f, M) ≤ δ`.
-/

public section

namespace Papers.arxiv_2512_18238

section BestImpDefs

variable {n m : ℕ}

/-- A greedy initial packing `A₀ ⊆ R_c` (`main.tex:263`): `A₀` is pairwise non-conflicting and
every candidate tuple `u ∈ R_c` conflicts with some tuple `a ∈ A₀` of at least as large weight. -/
def IsGreedyPacking (R_c A₀ : Finset (AlignedTuple n m))
    (W : AlignedTuple n m → ℝ) : Prop :=
  A₀ ⊆ R_c ∧ PairwiseNonConflicting A₀ ∧ ∀ u ∈ R_c, ∃ a ∈ A₀, Conflicts a u ∧ W u ≤ W a

/-- Characterization of `IsGreedyPacking`. -/
theorem isGreedyPacking_iff (R_c A₀ : Finset (AlignedTuple n m))
    (W : AlignedTuple n m → ℝ) :
    IsGreedyPacking R_c A₀ W ↔
      A₀ ⊆ R_c ∧ PairwiseNonConflicting A₀ ∧ ∀ u ∈ R_c, ∃ a ∈ A₀, Conflicts a u ∧ W u ≤ W a := by
  rfl

/-- Wait-free greedy initialization on `R_c` (`main.tex:263`), valid for `1 ≤ m`: repeatedly
picks a highest-weight candidate tuple and removes all tuples conflicting with it. -/
private noncomputable def greedyInitFuel (W : AlignedTuple n m → ℝ) :
    ℕ → Finset (AlignedTuple n m) → Finset (AlignedTuple n m)
  | 0, _ => ∅
  | k + 1, rem =>
    if h : rem.Nonempty then
      let a := (Finset.exists_max_image rem W h).choose
      insert a (greedyInitFuel W k (rem.filter fun u ↦ ¬ Conflicts a u))
    else ∅

/-- Concrete greedy initialization `greedyInit R_c W` (`main.tex:263`). -/
noncomputable def greedyInit (R_c : Finset (AlignedTuple n m))
    (W : AlignedTuple n m → ℝ) : Finset (AlignedTuple n m) :=
  greedyInitFuel W R_c.card R_c

private theorem greedyInitFuel_spec (hm : 1 ≤ m) (W : AlignedTuple n m → ℝ) :
    ∀ k (rem : Finset (AlignedTuple n m)), rem.card ≤ k →
      IsGreedyPacking rem (greedyInitFuel W k rem) W := by
  intro k
  induction k with
  | zero =>
    intro rem hrem
    have hemp : rem = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hrem)
    subst hemp
    refine ⟨Finset.Subset.refl _, pairwiseNonConflicting_empty, fun u hu ↦ ?_⟩
    exact absurd hu (Finset.notMem_empty _)
  | succ k ih =>
    intro rem hrem
    unfold greedyInitFuel
    by_cases hne : rem.Nonempty
    · simp only [hne, ↓reduceDIte]
      set a := (Finset.exists_max_image rem W hne).choose
      have ha_spec := (Finset.exists_max_image rem W hne).choose_spec
      have ha_mem : a ∈ rem := ha_spec.1
      have ha_max : ∀ u ∈ rem, W u ≤ W a := ha_spec.2
      set next := rem.filter fun u ↦ ¬ Conflicts a u
      have ha_not_next : a ∉ next := by
        simp [next, conflicts_refl hm]
      have hnext_lt : next.card < rem.card :=
        Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, ha_mem, fun hn ↦ hn (conflicts_refl hm a)⟩)
      have hnext_le : next.card ≤ k := by omega
      have hih := ih next hnext_le
      set rest := greedyInitFuel W k next
      have hrest_sub_next : rest ⊆ next := hih.1
      have hrest_nc : PairwiseNonConflicting rest := hih.2.1
      have hrest_dom : ∀ u ∈ next, ∃ b ∈ rest, Conflicts b u ∧ W u ≤ W b := hih.2.2
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact ha_mem
        · exact (Finset.mem_filter.1 (hrest_sub_next hx')).1
      · refine hrest_nc.insert fun x hx ↦ ?_
        exact (Finset.mem_filter.1 (hrest_sub_next hx)).2
      · intro u hu
        by_cases hconf : Conflicts a u
        · exact ⟨a, Finset.mem_insert_self a rest, hconf, ha_max u hu⟩
        · have hu_next : u ∈ next := Finset.mem_filter.2 ⟨hu, hconf⟩
          obtain ⟨b, hb_rest, hbu, hwu⟩ := hrest_dom u hu_next
          exact ⟨b, Finset.mem_insert_of_mem hb_rest, hbu, hwu⟩
    · simp only [hne, ↓reduceDIte]
      have hemp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hemp
      exact ⟨Finset.Subset.refl _, pairwiseNonConflicting_empty,
        fun u hu ↦ absurd hu (Finset.notMem_empty _)⟩

/-- `greedyInit R_c W` produces a valid greedy packing whenever `1 ≤ m`. -/
theorem greedyInit_isGreedyPacking (hm : 1 ≤ m) (R_c : Finset (AlignedTuple n m))
    (W : AlignedTuple n m → ℝ) :
    IsGreedyPacking R_c (greedyInit R_c W) W :=
  greedyInitFuel_spec hm W R_c.card R_c (le_refl _)

/-- Conflicting neighborhood `I = {a ∈ A | ∃ q ∈ Q, a ≍ q}` (`main.tex:265`). -/
def clawNeighbors (A Q : Finset (AlignedTuple n m)) : Finset (AlignedTuple n m) :=
  A.filter fun a ↦ ∃ q ∈ Q, Conflicts a q

/-- Membership characterization of `clawNeighbors`. -/
theorem mem_clawNeighbors_iff (A Q : Finset (AlignedTuple n m)) (a : AlignedTuple n m) :
    a ∈ clawNeighbors A Q ↔ a ∈ A ∧ ∃ q ∈ Q, Conflicts a q := by
  simp [clawNeighbors]

/-- `clawNeighbors A Q` is a subset of `A`. -/
theorem clawNeighbors_subset (A Q : Finset (AlignedTuple n m)) :
    clawNeighbors A Q ⊆ A :=
  Finset.filter_subset _ _

/-- A valid local-improvement claw `(x, Q)` centered at `x ∈ A` (`main.tex:263`):
`Q ⊆ R_c \ A` is nonempty, pairwise non-conflicting, and every `q ∈ Q` conflicts with `x`. -/
def IsClaw (R_c A : Finset (AlignedTuple n m)) (x : AlignedTuple n m)
    (Q : Finset (AlignedTuple n m)) : Prop :=
  x ∈ A ∧ Q ⊆ R_c \ A ∧ Q.Nonempty ∧ PairwiseNonConflicting Q ∧ ∀ q ∈ Q, Conflicts q x

/-- Characterization of `IsClaw`. -/
theorem isClaw_iff (R_c A : Finset (AlignedTuple n m)) (x : AlignedTuple n m)
    (Q : Finset (AlignedTuple n m)) :
    IsClaw R_c A x Q ↔
      x ∈ A ∧ Q ⊆ R_c \ A ∧ Q.Nonempty ∧ PairwiseNonConflicting Q ∧ ∀ q ∈ Q, Conflicts q x := by
  rfl

/-- The center `x` of a claw `(x, Q)` belongs to `clawNeighbors A Q`. -/
theorem mem_clawNeighbors_of_isClaw {R_c A : Finset (AlignedTuple n m)}
    {x : AlignedTuple n m} {Q : Finset (AlignedTuple n m)}
    (h : IsClaw R_c A x Q) : x ∈ clawNeighbors A Q := by
  rw [mem_clawNeighbors_iff]
  obtain ⟨q, hq⟩ := h.2.2.1
  exact ⟨h.1, q, hq, conflicts_symm (h.2.2.2.2 q hq)⟩

/-- Replacing `clawNeighbors A Q` by `Q` preserves `PairwiseNonConflicting`. -/
theorem pairwiseNonConflicting_replace_claw {R_c A : Finset (AlignedTuple n m)}
    {x : AlignedTuple n m} {Q : Finset (AlignedTuple n m)}
    (hA : PairwiseNonConflicting A) (hclaw : IsClaw R_c A x Q) :
    PairwiseNonConflicting ((A \ clawNeighbors A Q) ∪ Q) := by
  rw [pairwiseNonConflicting_iff]
  intro a ha b hb hne
  rcases Finset.mem_union.1 ha with haA | haQ <;>
    rcases Finset.mem_union.1 hb with hbA | hbQ
  · exact (pairwiseNonConflicting_iff A).1 hA a (Finset.mem_sdiff.1 haA).1
      b (Finset.mem_sdiff.1 hbA).1 hne
  · intro hc
    have ha_notI := (Finset.mem_sdiff.1 haA).2
    exact ha_notI ((mem_clawNeighbors_iff A Q a).2 ⟨(Finset.mem_sdiff.1 haA).1, b, hbQ, hc⟩)
  · intro hc
    have hb_notI := (Finset.mem_sdiff.1 hbA).2
    exact hb_notI ((mem_clawNeighbors_iff A Q b).2
      ⟨(Finset.mem_sdiff.1 hbA).1, a, haQ, conflicts_symm hc⟩)
  · exact (pairwiseNonConflicting_iff Q).1 hclaw.2.2.2.1 a haQ b hbQ hne

/-- One step of `BestImp` (`main.tex:263-266`): either insert an unblocked tuple `v ∈ R_c \ A`
(payoff `∞`, preserving maximality) or, when `A` is maximal, replace `I = clawNeighbors A Q`
by a claw `Q` achieving the maximum payoff ratio `W(Q) / W(I) > 1`. -/
def IsBestImpStep (R_c : Finset (AlignedTuple n m)) (W : AlignedTuple n m → ℝ)
    (A A' : Finset (AlignedTuple n m)) : Prop :=
  (∃ v ∈ R_c \ A, (∀ a ∈ A, ¬ Conflicts v a) ∧ A' = insert v A) ∨
    (IsMaximalPacking R_c A ∧
      ∃ x Q, IsClaw R_c A x Q ∧
        (∑ a ∈ clawNeighbors A Q, W a) < (∑ q ∈ Q, W q) ∧
        (∀ x' Q', IsClaw R_c A x' Q' →
          (∑ q ∈ Q', W q) * (∑ a ∈ clawNeighbors A Q, W a) ≤
            (∑ q ∈ Q, W q) * (∑ a ∈ clawNeighbors A Q', W a)) ∧
        A' = (A \ clawNeighbors A Q) ∪ Q)

/-- Terminal state of `BestImp` (`main.tex:267`): `A` is a maximal packing in `R_c` with no
weight-improving claw. -/
def IsBestImpTerminal (R_c A : Finset (AlignedTuple n m))
    (W : AlignedTuple n m → ℝ) : Prop :=
  IsMaximalPacking R_c A ∧
    ∀ x Q, IsClaw R_c A x Q → ∑ q ∈ Q, W q ≤ ∑ a ∈ clawNeighbors A Q, W a

/-- A terminating `s`-step execution trace of `BestImp` starting from a greedy packing and ending
at a terminal packing (`main.tex:263-267`). -/
def IsBestImpTrace (R_c : Finset (AlignedTuple n m)) (W : AlignedTuple n m → ℝ)
    (s : ℕ) (A : Fin (s + 1) → Finset (AlignedTuple n m)) : Prop :=
  IsGreedyPacking R_c (A 0) W ∧
    (∀ t : Fin s, IsBestImpStep R_c W (A t.castSucc) (A t.succ)) ∧
    IsBestImpTerminal R_c (A (Fin.last s)) W

/-- `R_f` is a valid output of a terminating `BestImp` branch on `(R_c, W)` (`main.tex:265-267`). -/
def IsBestImpResult (R_c : Finset (AlignedTuple n m)) (W : AlignedTuple n m → ℝ)
    (R_f : Finset (AlignedTuple n m)) : Prop :=
  ∃ s A, IsBestImpTrace R_c W s A ∧ A (Fin.last s) = R_f

attribute [nolint defsWithUnderscore] IsGreedyPacking greedyInit clawNeighbors IsClaw
  IsBestImpStep IsBestImpTerminal IsBestImpTrace IsBestImpResult

end BestImpDefs

section Termination

variable {n m : ℕ}

private theorem step_preserves_and_increases_weight
    {R_c A A' : Finset (AlignedTuple n m)} {W : AlignedTuple n m → ℝ}
    (hW : ∀ r ∈ R_c, 0 < W r)
    (hA_sub : A ⊆ R_c) (hA_nc : PairwiseNonConflicting A)
    (hstep : IsBestImpStep R_c W A A') :
    A' ⊆ R_c ∧ PairwiseNonConflicting A' ∧ ∑ a ∈ A, W a < ∑ a ∈ A', W a := by
  rcases hstep with ⟨v, hv_sdiff, hfree, rfl⟩ | ⟨_, x, Q, hclaw, himp, _, rfl⟩
  · have hv_rc : v ∈ R_c := (Finset.mem_sdiff.1 hv_sdiff).1
    have hv_notA : v ∉ A := (Finset.mem_sdiff.1 hv_sdiff).2
    refine ⟨Finset.insert_subset hv_rc hA_sub, hA_nc.insert hfree, ?_⟩
    rw [Finset.sum_insert hv_notA]
    linarith [hW v hv_rc]
  · have hQ_sub_rc : Q ⊆ R_c := fun q hq ↦ (Finset.mem_sdiff.1 (hclaw.2.1 hq)).1
    have hdisj : Disjoint (A \ clawNeighbors A Q) Q := by
      rw [Finset.disjoint_left]
      intro a ha hq
      exact (Finset.mem_sdiff.1 (hclaw.2.1 hq)).2 (Finset.mem_sdiff.1 ha).1
    have hI_sub : clawNeighbors A Q ⊆ A := clawNeighbors_subset A Q
    refine ⟨Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hA_sub) hQ_sub_rc,
      pairwiseNonConflicting_replace_claw hA_nc hclaw, ?_⟩
    rw [Finset.sum_union hdisj]
    have hsplit : ∑ a ∈ A \ clawNeighbors A Q, W a + ∑ a ∈ clawNeighbors A Q, W a =
        ∑ a ∈ A, W a := Finset.sum_sdiff hI_sub
    linarith

private theorem exists_trace_from
    (hm : 1 ≤ m) {R_c : Finset (AlignedTuple n m)} {W : AlignedTuple n m → ℝ}
    (hW : ∀ r ∈ R_c, 0 < W r) :
    ∀ k (A : Finset (AlignedTuple n m)),
      A ⊆ R_c → PairwiseNonConflicting A →
      (R_c.powerset.filter fun P ↦ ∑ a ∈ A, W a < ∑ a ∈ P, W a).card ≤ k →
      ∃ (s : ℕ) (seq : Fin (s + 1) → Finset (AlignedTuple n m)),
        seq 0 = A ∧
        (∀ t : Fin s, IsBestImpStep R_c W (seq t.castSucc) (seq t.succ)) ∧
        IsBestImpTerminal R_c (seq (Fin.last s)) W := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA_sub hA_nc hcard0
    have hno_heavier : ∀ P ⊆ R_c, ∑ a ∈ P, W a ≤ ∑ a ∈ A, W a := by
      intro P hP_sub
      by_contra hlt
      push Not at hlt
      have hmem : P ∈ R_c.powerset.filter fun P ↦ ∑ a ∈ A, W a < ∑ a ∈ P, W a :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hP_sub, hlt⟩
      have hpos : 0 < (R_c.powerset.filter fun P ↦ ∑ a ∈ A, W a < ∑ a ∈ P, W a).card :=
        Finset.card_pos.2 ⟨P, hmem⟩
      omega
    have hmax : IsMaximalPacking R_c A := by
      rw [isMaximalPacking_iff]
      refine ⟨hA_sub, hA_nc, fun r hr ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hr_notA : r ∉ A := fun hrA ↦ hnone r hrA (conflicts_refl hm r)
      have hsub : insert r A ⊆ R_c := Finset.insert_subset hr hA_sub
      have hle := hno_heavier (insert r A) hsub
      rw [Finset.sum_insert hr_notA] at hle
      linarith [hW r hr]
    have hterm : IsBestImpTerminal R_c A W := by
      refine ⟨hmax, fun x Q hclaw ↦ ?_⟩
      have hQ_sub : Q ⊆ R_c := fun q hq ↦ (Finset.mem_sdiff.1 (hclaw.2.1 hq)).1
      have hdisj : Disjoint (A \ clawNeighbors A Q) Q := by
        rw [Finset.disjoint_left]
        intro a ha hq
        exact (Finset.mem_sdiff.1 (hclaw.2.1 hq)).2 (Finset.mem_sdiff.1 ha).1
      have hle := hno_heavier ((A \ clawNeighbors A Q) ∪ Q)
        (Finset.union_subset (Finset.Subset.trans Finset.sdiff_subset hA_sub) hQ_sub)
      rw [Finset.sum_union hdisj] at hle
      have hsplit : ∑ a ∈ A \ clawNeighbors A Q, W a + ∑ a ∈ clawNeighbors A Q, W a =
          ∑ a ∈ A, W a := Finset.sum_sdiff (clawNeighbors_subset A Q)
      linarith
    exact ⟨0, fun _ ↦ A, rfl, fun t ↦ Fin.elim0 t, hterm⟩
  | succ k ih =>
    intro A hA_sub hA_nc hcard
    by_cases hfree : ∃ v ∈ R_c \ A, ∀ a ∈ A, ¬ Conflicts v a
    · obtain ⟨v, hv_sdiff, hv_free⟩ := hfree
      set A' := insert v A
      have hstep : IsBestImpStep R_c W A A' := Or.inl ⟨v, hv_sdiff, hv_free, rfl⟩
      obtain ⟨hA'_sub, hA'_nc, hlt⟩ := step_preserves_and_increases_weight hW hA_sub hA_nc hstep
      have hss : (R_c.powerset.filter fun P ↦ ∑ a ∈ A', W a < ∑ a ∈ P, W a) ⊂
          (R_c.powerset.filter fun P ↦ ∑ a ∈ A, W a < ∑ a ∈ P, W a) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨A', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA'_sub, hlt⟩, ?_⟩
          simp
        · intro P hP
          rw [Finset.mem_filter] at hP ⊢
          exact ⟨hP.1, lt_trans hlt hP.2⟩
      have hcard' : (R_c.powerset.filter fun P ↦ ∑ a ∈ A', W a < ∑ a ∈ P, W a).card ≤ k := by
        have := Finset.card_lt_card hss
        omega
      obtain ⟨s, seq, hseq0, hseq_step, hseq_term⟩ := ih A' hA'_sub hA'_nc hcard'
      refine ⟨s + 1, Fin.cons A seq, rfl, fun t ↦ ?_, by simpa using hseq_term⟩
      refine Fin.cases ?_ ?_ t
      · simpa [hseq0] using hstep
      · intro i
        simpa using hseq_step i
    · have hmax : IsMaximalPacking R_c A := by
        rw [isMaximalPacking_iff]
        refine ⟨hA_sub, hA_nc, fun r hr ↦ ?_⟩
        by_cases hrA : r ∈ A
        · exact ⟨r, hrA, conflicts_refl hm r⟩
        · by_contra hnone
          push Not at hnone
          exact hfree ⟨r, Finset.mem_sdiff.2 ⟨hr, hrA⟩, fun a ha hc ↦
            hnone a ha (conflicts_symm hc)⟩
      let claws := (A ×ˢ (R_c \ A).powerset).filter fun p ↦ IsClaw R_c A p.1 p.2
      by_cases himp : ∃ p ∈ claws, ∑ a ∈ clawNeighbors A p.2, W a < ∑ q ∈ p.2, W q
      · have hclaws_ne : claws.Nonempty := by
          obtain ⟨p, hp, _⟩ := himp
          exact ⟨p, hp⟩
        let ratio : AlignedTuple n m × Finset (AlignedTuple n m) → ℝ :=
          fun p ↦ (∑ q ∈ p.2, W q) / (∑ a ∈ clawNeighbors A p.2, W a)
        obtain ⟨p_best, hp_best_mem, hp_best_max⟩ :=
          Finset.exists_max_image claws ratio hclaws_ne
        have hclaw_best : IsClaw R_c A p_best.1 p_best.2 :=
          (Finset.mem_filter.1 hp_best_mem).2
        have hI_pos : ∀ x' Q', IsClaw R_c A x' Q' →
            0 < ∑ a ∈ clawNeighbors A Q', W a := by
          intro x' Q' hcl'
          refine Finset.sum_pos (fun a ha ↦ hW a (hA_sub (clawNeighbors_subset A Q' ha)))
            ⟨x', mem_clawNeighbors_of_isClaw hcl'⟩
        have hbest_imp : ∑ a ∈ clawNeighbors A p_best.2, W a < ∑ q ∈ p_best.2, W q := by
          obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ := himp
          have hcl₀ : IsClaw R_c A p₀.1 p₀.2 := (Finset.mem_filter.1 hp₀_mem).2
          have hI₀_pos := hI_pos p₀.1 p₀.2 hcl₀
          have hIb_pos := hI_pos p_best.1 p_best.2 hclaw_best
          have hr₀ : 1 < ratio p₀ := (one_lt_div hI₀_pos).2 hp₀_lt
          have hrb : 1 < ratio p_best := lt_of_lt_of_le hr₀ (hp_best_max p₀ hp₀_mem)
          exact (one_lt_div hIb_pos).1 hrb
        have hbest_max_cross : ∀ x' Q', IsClaw R_c A x' Q' →
            (∑ q ∈ Q', W q) * (∑ a ∈ clawNeighbors A p_best.2, W a) ≤
              (∑ q ∈ p_best.2, W q) * (∑ a ∈ clawNeighbors A Q', W a) := by
          intro x' Q' hcl'
          have hmem' : (x', Q') ∈ claws :=
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hcl'.1, Finset.mem_powerset.2 hcl'.2.1⟩,
              hcl'⟩
          have hle := hp_best_max (x', Q') hmem'
          have hI'_pos := hI_pos x' Q' hcl'
          have hIb_pos := hI_pos p_best.1 p_best.2 hclaw_best
          exact (div_le_div_iff₀ hI'_pos hIb_pos).1 hle
        set A' := (A \ clawNeighbors A p_best.2) ∪ p_best.2
        have hstep : IsBestImpStep R_c W A A' :=
          Or.inr ⟨hmax, p_best.1, p_best.2, hclaw_best, hbest_imp, hbest_max_cross, rfl⟩
        obtain ⟨hA'_sub, hA'_nc, hlt⟩ := step_preserves_and_increases_weight hW hA_sub hA_nc hstep
        have hss : (R_c.powerset.filter fun P ↦ ∑ a ∈ A', W a < ∑ a ∈ P, W a) ⊂
            (R_c.powerset.filter fun P ↦ ∑ a ∈ A, W a < ∑ a ∈ P, W a) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨A', Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA'_sub, hlt⟩, ?_⟩
            simp
          · intro P hP
            rw [Finset.mem_filter] at hP ⊢
            exact ⟨hP.1, lt_trans hlt hP.2⟩
        have hcard' : (R_c.powerset.filter fun P ↦ ∑ a ∈ A', W a < ∑ a ∈ P, W a).card ≤ k := by
          have := Finset.card_lt_card hss
          omega
        obtain ⟨s, seq, hseq0, hseq_step, hseq_term⟩ := ih A' hA'_sub hA'_nc hcard'
        refine ⟨s + 1, Fin.cons A seq, rfl, fun t ↦ ?_, by simpa using hseq_term⟩
        refine Fin.cases ?_ ?_ t
        · simpa [hseq0] using hstep
        · intro i
          simpa using hseq_step i
      · have hterm : IsBestImpTerminal R_c A W := by
          refine ⟨hmax, fun x Q hclaw ↦ ?_⟩
          have hmem : (x, Q) ∈ claws :=
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hclaw.1, Finset.mem_powerset.2 hclaw.2.1⟩,
              hclaw⟩
          by_contra hlt
          push Not at hlt
          exact himp ⟨(x, Q), hmem, hlt⟩
        exact ⟨0, fun _ ↦ A, rfl, fun t ↦ Fin.elim0 t, hterm⟩

/-- Every finite candidate set with positive tuple weights admits a terminating `BestImp`
execution (`main.tex:263-267`). -/
theorem exists_bestImpResult (hm : 1 ≤ m) {R_c : Finset (AlignedTuple n m)}
    {W : AlignedTuple n m → ℝ} (hW : ∀ r ∈ R_c, 0 < W r) :
    ∃ R_f, IsBestImpResult R_c W R_f := by
  classical
  have hG := greedyInit_isGreedyPacking hm R_c W
  set A₀ := greedyInit R_c W
  obtain ⟨s, seq, hseq0, hseq_step, hseq_term⟩ :=
    exists_trace_from hm hW
      (R_c.powerset.filter fun P ↦ ∑ a ∈ A₀, W a < ∑ a ∈ P, W a).card
      A₀ hG.1 hG.2.1 (le_refl _)
  refine ⟨seq (Fin.last s), s, seq, ⟨?_, hseq_step, hseq_term⟩, rfl⟩
  rw [hseq0]
  exact hG

end Termination

section ApproximationAnalysis

variable {n m : ℕ}

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (W : α → ℝ)
    (hW : ∀ i ∈ s, ∀ a ∈ f i, 0 ≤ W a) :
    ∑ y ∈ s.biUnion f, W y ≤ ∑ i ∈ s, ∑ a ∈ f i, W a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have h1 : ∑ y ∈ f i ∪ s.biUnion f, W y ≤ (∑ y ∈ f i, W y) + ∑ y ∈ s.biUnion f, W y := by
      have hunion : ∑ y ∈ f i ∪ s.biUnion f, W y + ∑ y ∈ f i ∩ s.biUnion f, W y =
          (∑ y ∈ f i, W y) + ∑ y ∈ s.biUnion f, W y := Finset.sum_union_inter
      have hinter : 0 ≤ ∑ y ∈ f i ∩ s.biUnion f, W y :=
        Finset.sum_nonneg fun y hy ↦ hW i (Finset.mem_insert_self i s) y (Finset.mem_inter.1 hy).1
      linarith
    have h2 : ∑ y ∈ s.biUnion f, W y ≤ ∑ j ∈ s, ∑ a ∈ f j, W a :=
      ih fun j hj a ha ↦ hW j (Finset.mem_insert_of_mem hj) a ha
    linarith

private theorem sum_clawNeighbors_erase_eq
    (S A_k : Finset (AlignedTuple n m))
    (F : AlignedTuple n m → Finset (AlignedTuple n m))
    (W : AlignedTuple n m → ℝ) :
    ∑ a ∈ S, ∑ v ∈ (clawNeighbors A_k (F a)).erase a, W v =
      ∑ v ∈ A_k,
        ((S.filter fun a ↦ v ∈ (clawNeighbors A_k (F a)).erase a).card : ℝ) * W v := by
  classical
  calc ∑ a ∈ S, ∑ v ∈ (clawNeighbors A_k (F a)).erase a, W v
      = ∑ a ∈ S, ∑ v ∈ A_k,
          if v ∈ (clawNeighbors A_k (F a)).erase a then W v else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, mem_clawNeighbors_iff]
        tauto
    _ = ∑ v ∈ A_k, ∑ a ∈ S,
          if v ∈ (clawNeighbors A_k (F a)).erase a then W v else 0 := Finset.sum_comm
    _ = ∑ v ∈ A_k,
          ((S.filter fun a ↦ v ∈ (clawNeighbors A_k (F a)).erase a).card : ℝ) * W v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Static combinatorial inequality relating any independent set `O ⊆ R_c`, a greedy initial
packing `A₀`, and an intermediate/terminal packing `A_k` where every claw has payoff at most
`1 / u` (with `u ∈ [0, 1]`).

Proves `(1 + u) · W(O) ≤ (m + 1) · (W(A_k) + W(A₀ \ A_k))`. -/
private theorem bestImp_combinatorial_step_bound
    (hm : 1 ≤ m) {R_c O A₀ A_k : Finset (AlignedTuple n m)}
    {W : AlignedTuple n m → ℝ} (hW : ∀ r ∈ R_c, 0 < W r)
    (hO_sub : O ⊆ R_c) (hO_nc : PairwiseNonConflicting O)
    (hA₀ : IsGreedyPacking R_c A₀ W)
    (hAk_sub : A_k ⊆ R_c) (hAk_nc : PairwiseNonConflicting A_k)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hclaws : u = 0 ∨
      (IsMaximalPacking R_c A_k ∧
        ∀ x Q, IsClaw R_c A_k x Q →
          u * (∑ q ∈ Q, W q) ≤ ∑ a ∈ clawNeighbors A_k Q, W a)) :
    (1 + u) * (∑ o ∈ O, W o) ≤
      ((m : ℝ) + 1) * ((∑ a ∈ A_k, W a) + ∑ y ∈ A₀ \ A_k, W y) := by
  classical
  have hW_nonneg : ∀ r ∈ R_c, 0 ≤ W r := fun r hr ↦ le_of_lt (hW r hr)
  -- Step 1: Canonical greedy anchor map `g : O → A₀` with `g(a) = a` for `a ∈ O ∩ A₀`.
  have hg_ex : ∀ o : AlignedTuple n m,
      ∃ a : AlignedTuple n m,
        o ∈ O → a ∈ A₀ ∧ Conflicts a o ∧ W o ≤ W a ∧ (o ∈ A₀ → a = o) := by
    intro o
    by_cases hoO : o ∈ O
    · by_cases hoA₀ : o ∈ A₀
      · exact ⟨o, fun _ ↦ ⟨hoA₀, conflicts_refl hm o, le_refl _, fun _ ↦ rfl⟩⟩
      · obtain ⟨a, haA₀, hconf, hle⟩ := hA₀.2.2 o (hO_sub hoO)
        exact ⟨a, fun _ ↦ ⟨haA₀, hconf, hle, fun h ↦ absurd h hoA₀⟩⟩
    · exact ⟨o, fun h ↦ absurd h hoO⟩
  choose g hg using hg_ex
  -- Define fibers `O_a = {o ∈ O | g o = a}` and split `A₀ = X ⊔ Y`, `A_k = X ⊔ Z`.
  let Oa : AlignedTuple n m → Finset (AlignedTuple n m) := fun a ↦ O.filter fun o ↦ g o = a
  let X := A₀ ∩ A_k
  let Y := A₀ \ A_k
  let Z := A_k \ A₀
  have hO_part : ∀ s : Finset (AlignedTuple n m),
      ∑ a ∈ s, ∑ o ∈ Oa a, W o = ∑ o ∈ O.filter (fun o ↦ g o ∈ s), W o := by
    intro s
    rw [← Finset.sum_biUnion]
    · congr 1
      ext o
      simp only [Oa, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨a, ha, hoO, rfl⟩
        exact ⟨hoO, ha⟩
      · rintro ⟨hoO, hgs⟩
        exact ⟨g o, hgs, hoO, rfl⟩
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro o ha hb
      exact hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have hO_total : ∑ a ∈ A₀, ∑ o ∈ Oa a, W o = ∑ o ∈ O, W o := by
    rw [hO_part A₀]
    congr 1
    ext o
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro ho
    exact (hg o ho).1
  -- Greedy bound on each fiber `Oa a`.
  have hOa_greedy : ∀ a ∈ A₀, ∑ o ∈ Oa a, W o ≤ ((Oa a).card : ℝ) * W a := by
    intro a _
    calc ∑ o ∈ Oa a, W o
        ≤ ∑ _o ∈ Oa a, W a := by
          refine Finset.sum_le_sum fun o ho ↦ ?_
          have hoO : o ∈ O := (Finset.mem_filter.1 ho).1
          have hgo : g o = a := (Finset.mem_filter.1 ho).2
          rw [← hgo]
          exact (hg o hoO).2.2.1
      _ = ((Oa a).card : ℝ) * W a := by simp
  have hOa_card_le : ∀ a ∈ A₀, (Oa a).card ≤ m := by
    intro a _
    have hsub : Oa a ⊆ O.filter fun o ↦ Conflicts a o := by
      intro o ho
      have hoO : o ∈ O := (Finset.mem_filter.1 ho).1
      have hgo : g o = a := (Finset.mem_filter.1 ho).2
      refine Finset.mem_filter.2 ⟨hoO, ?_⟩
      rw [← hgo]
      exact (hg o hoO).2.1
    exact le_trans (Finset.card_le_card hsub)
      (card_conflicting_le_of_pairwiseNonConflicting hO_nc a)
  -- Split `O = OX ⊔ OY`.
  let OX := O.filter fun o ↦ g o ∈ X
  let OY := O.filter fun o ↦ g o ∈ Y
  have hOX_sum : ∑ a ∈ X, ∑ o ∈ Oa a, W o = ∑ o ∈ OX, W o := hO_part X
  have hOY_sum : ∑ a ∈ Y, ∑ o ∈ Oa a, W o = ∑ o ∈ OY, W o := hO_part Y
  have hA0_split : A₀ = X ∪ Y := by
    ext a
    simp only [X, Y, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro a haX haY
    exact (Finset.mem_sdiff.1 haY).2 (Finset.mem_inter.1 haX).2
  have hO_split : ∑ o ∈ O, W o = ∑ o ∈ OX, W o + ∑ o ∈ OY, W o := by
    rw [← hO_total, ← hOX_sum, ← hOY_sum]
    conv_lhs => rw [hA0_split]
    exact Finset.sum_union hXY_disj
  -- Case 0: `u = 0` (immediate from Greedy alone).
  rcases hclaws with rfl | ⟨hAk_max, hAk_claws⟩
  · have hA0_sum_le : ∑ a ∈ A₀, W a ≤ (∑ a ∈ A_k, W a) + ∑ y ∈ Y, W y := by
      have hA0_eq : ∑ a ∈ A₀, W a = ∑ a ∈ X, W a + ∑ y ∈ Y, W y := by
        conv_lhs => rw [hA0_split]
        exact Finset.sum_union hXY_disj
      have hX_le_Ak : ∑ a ∈ X, W a ≤ ∑ a ∈ A_k, W a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun a ha _ ↦ hW_nonneg a (hAk_sub ha)
      linarith
    have hO_le_mA0 : ∑ o ∈ O, W o ≤ (m : ℝ) * ∑ a ∈ A₀, W a := by
      rw [← hO_total, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hc : ((Oa a).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (hOa_card_le a ha)
      have hWa : 0 ≤ W a := hW_nonneg a (hA₀.1 ha)
      calc ∑ o ∈ Oa a, W o ≤ ((Oa a).card : ℝ) * W a := hOa_greedy a ha
        _ ≤ (m : ℝ) * W a := mul_le_mul_of_nonneg_right hc hWa
    have hsum_nonneg : 0 ≤ (∑ a ∈ A_k, W a) + ∑ y ∈ Y, W y :=
      add_nonneg (Finset.sum_nonneg fun a ha ↦ hW_nonneg a (hAk_sub ha))
        (Finset.sum_nonneg fun y hy ↦ hW_nonneg y (hA₀.1 (Finset.mem_sdiff.1 hy).1))
    nlinarith
  -- Case 1: `A_k` is maximal and every claw `(x, Q)` satisfies `u * W(Q) ≤ W(clawNeighbors A_k Q)`.
  -- Step 2: Sub-bound (S1): `W(OY) ≤ m * W(Y)`.
  have hS1 : ∑ o ∈ OY, W o ≤ (m : ℝ) * ∑ y ∈ Y, W y := by
    rw [← hOY_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hyA₀ : y ∈ A₀ := (Finset.mem_sdiff.1 hy).1
    have hc : ((Oa y).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (hOa_card_le y hyA₀)
    have hWy : 0 ≤ W y := hW_nonneg y (hA₀.1 hyA₀)
    calc ∑ o ∈ Oa y, W o ≤ ((Oa y).card : ℝ) * W y := hOa_greedy y hyA₀
      _ ≤ (m : ℝ) * W y := mul_le_mul_of_nonneg_right hc hWy
  -- Step 3: Sub-bound (S2): `W(OX) ≤ ∑ a ∈ X, |Oa a| * W a`.
  have hS2 : ∑ o ∈ OX, W o ≤ ∑ a ∈ X, ((Oa a).card : ℝ) * W a := by
    rw [← hOX_sum]
    exact Finset.sum_le_sum fun a ha ↦ hOa_greedy a (Finset.mem_inter.1 ha).1
  -- Step 4: Sub-bound (S3) via claw bound on each `a ∈ X`.
  have hX_claw : ∀ a ∈ X,
      u * (∑ o ∈ Oa a, W o) ≤
        W a + ∑ v ∈ (clawNeighbors A_k (Oa a)).erase a, W v := by
    intro a haX
    have haA₀ : a ∈ A₀ := (Finset.mem_inter.1 haX).1
    have haAk : a ∈ A_k := (Finset.mem_inter.1 haX).2
    by_cases haO : a ∈ O
    · have hOa_eq : Oa a = {a} := by
        ext o
        simp only [Oa, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hoO, hgo⟩
          by_contra hne
          have hconf := (hg o hoO).2.1
          rw [hgo] at hconf
          exact (pairwiseNonConflicting_iff O).1 hO_nc a haO o hoO (Ne.symm hne) hconf
        · intro ho
          rw [ho]
          exact ⟨haO, (hg a haO).2.2.2 haA₀⟩
      rw [hOa_eq, Finset.sum_singleton]
      have hWa : 0 ≤ W a := hW_nonneg a (hAk_sub haAk)
      have hrest_nonneg : 0 ≤ ∑ v ∈ (clawNeighbors A_k {a}).erase a, W v :=
        Finset.sum_nonneg fun v hv ↦
          hW_nonneg v (hAk_sub (clawNeighbors_subset A_k {a} (Finset.mem_of_mem_erase hv)))
      nlinarith
    · by_cases hne : (Oa a).Nonempty
      · have hclaw : IsClaw R_c A_k a (Oa a) := by
          refine ⟨haAk, ?_, hne, hO_nc.subset (Finset.filter_subset _ _), fun o ho ↦ ?_⟩
          · intro o ho
            have hoO : o ∈ O := (Finset.mem_filter.1 ho).1
            have hgo : g o = a := (Finset.mem_filter.1 ho).2
            refine Finset.mem_sdiff.2 ⟨hO_sub hoO, fun hoAk ↦ ?_⟩
            have hne_oa : o ≠ a := fun h ↦ haO (h ▸ hoO)
            have hconf : Conflicts a o := hgo ▸ (hg o hoO).2.1
            exact (pairwiseNonConflicting_iff A_k).1 hAk_nc a haAk o hoAk (Ne.symm hne_oa) hconf
          · have hoO : o ∈ O := (Finset.mem_filter.1 ho).1
            have hgo : g o = a := (Finset.mem_filter.1 ho).2
            exact conflicts_symm (hgo ▸ (hg o hoO).2.1)
        have hle := hAk_claws a (Oa a) hclaw
        have ha_in_I : a ∈ clawNeighbors A_k (Oa a) := mem_clawNeighbors_of_isClaw hclaw
        rwa [← Finset.add_sum_erase _ _ ha_in_I] at hle
      · have hemp : Oa a = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        rw [hemp, Finset.sum_empty, mul_zero]
        have hWa : 0 ≤ W a := hW_nonneg a (hAk_sub haAk)
        have hrest_nonneg : 0 ≤ ∑ v ∈ (clawNeighbors A_k ∅).erase a, W v :=
          Finset.sum_nonneg fun v hv ↦
            hW_nonneg v (hAk_sub (clawNeighbors_subset A_k ∅ (Finset.mem_of_mem_erase hv)))
        linarith
  have hS3 :
      u * (∑ o ∈ OX, W o) ≤
        (∑ a ∈ X, W a) +
        (∑ a ∈ X, (((OX.filter fun o ↦ Conflicts a o) \ Oa a).card : ℝ) * W a) +
        (∑ z ∈ Z, ((OX.filter fun o ↦ Conflicts z o).card : ℝ) * W z) := by
    rw [← hOX_sum, Finset.mul_sum]
    have hsum1 : ∑ a ∈ X, u * ∑ o ∈ Oa a, W o ≤
        ∑ a ∈ X, (W a + ∑ v ∈ (clawNeighbors A_k (Oa a)).erase a, W v) :=
      Finset.sum_le_sum hX_claw
    rw [Finset.sum_add_distrib] at hsum1
    have hdouble := sum_clawNeighbors_erase_eq X A_k Oa W
    have hAk_split : A_k = X ∪ Z := by
      ext v
      simp only [X, Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hXZ_disj : Disjoint X Z := by
      rw [Finset.disjoint_left]
      intro v hvX hvZ
      exact (Finset.mem_sdiff.1 hvZ).2 (Finset.mem_inter.1 hvX).1
    have hcount_X : ∀ v ∈ X,
        (X.filter fun a ↦ v ∈ (clawNeighbors A_k (Oa a)).erase a).card ≤
          ((OX.filter fun o ↦ Conflicts v o) \ Oa v).card := by
      intro v _
      have hex : ∀ a : {a // a ∈ X.filter fun a ↦ v ∈ (clawNeighbors A_k (Oa a)).erase a},
          ∃ o ∈ (OX.filter fun o ↦ Conflicts v o) \ Oa v, g o = a.1 := by
        intro ⟨a, ha⟩
        have haX : a ∈ X := (Finset.mem_filter.1 ha).1
        have hv_er := (Finset.mem_filter.1 ha).2
        have hva : v ≠ a := (Finset.mem_erase.1 hv_er).1
        have hvI := (Finset.mem_erase.1 hv_er).2
        obtain ⟨_, o, ho_Oa, hconf⟩ := (mem_clawNeighbors_iff A_k (Oa a) v).1 hvI
        have hoO : o ∈ O := (Finset.mem_filter.1 ho_Oa).1
        have hgo : g o = a := (Finset.mem_filter.1 ho_Oa).2
        refine ⟨o, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨hoO, hgo ▸ haX⟩, hconf⟩, ?_⟩, hgo⟩
        intro ho_Ov
        exact hva ((Finset.mem_filter.1 ho_Ov).2.symm.trans hgo)
      choose f hf_mem hf_g using hex
      have hinj : Function.Injective (fun a ↦ (⟨f a, hf_mem a⟩ :
          {o // o ∈ (OX.filter fun o ↦ Conflicts v o) \ Oa v})) := by
        intro a₁ a₂ h
        have hval : f a₁ = f a₂ := congrArg Subtype.val h
        apply Subtype.ext
        rw [← hf_g a₁, hval, hf_g a₂]
      calc (X.filter fun a ↦ v ∈ (clawNeighbors A_k (Oa a)).erase a).card
          = Fintype.card {a // a ∈ X.filter fun a ↦ v ∈ (clawNeighbors A_k (Oa a)).erase a} :=
            (Fintype.card_coe _).symm
        _ ≤ Fintype.card {o // o ∈ (OX.filter fun o ↦ Conflicts v o) \ Oa v} :=
            Fintype.card_le_of_injective _ hinj
        _ = ((OX.filter fun o ↦ Conflicts v o) \ Oa v).card := Fintype.card_coe _
    have hcount_Z : ∀ z ∈ Z,
        (X.filter fun a ↦ z ∈ (clawNeighbors A_k (Oa a)).erase a).card ≤
          (OX.filter fun o ↦ Conflicts z o).card := by
      intro z _
      have hex : ∀ a : {a // a ∈ X.filter fun a ↦ z ∈ (clawNeighbors A_k (Oa a)).erase a},
          ∃ o ∈ OX.filter fun o ↦ Conflicts z o, g o = a.1 := by
        intro ⟨a, ha⟩
        have haX : a ∈ X := (Finset.mem_filter.1 ha).1
        have hzI := (Finset.mem_erase.1 (Finset.mem_filter.1 ha).2).2
        obtain ⟨_, o, ho_Oa, hconf⟩ := (mem_clawNeighbors_iff A_k (Oa a) z).1 hzI
        have hoO : o ∈ O := (Finset.mem_filter.1 ho_Oa).1
        have hgo : g o = a := (Finset.mem_filter.1 ho_Oa).2
        exact ⟨o, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hoO, hgo ▸ haX⟩, hconf⟩, hgo⟩
      choose f hf_mem hf_g using hex
      have hinj : Function.Injective (fun a ↦ (⟨f a, hf_mem a⟩ :
          {o // o ∈ OX.filter fun o ↦ Conflicts z o})) := by
        intro a₁ a₂ h
        have hval : f a₁ = f a₂ := congrArg Subtype.val h
        apply Subtype.ext
        rw [← hf_g a₁, hval, hf_g a₂]
      calc (X.filter fun a ↦ z ∈ (clawNeighbors A_k (Oa a)).erase a).card
          = Fintype.card {a // a ∈ X.filter fun a ↦ z ∈ (clawNeighbors A_k (Oa a)).erase a} :=
            (Fintype.card_coe _).symm
        _ ≤ Fintype.card {o // o ∈ OX.filter fun o ↦ Conflicts z o} :=
            Fintype.card_le_of_injective _ hinj
        _ = (OX.filter fun o ↦ Conflicts z o).card := Fintype.card_coe _
    calc ∑ a ∈ X, u * ∑ o ∈ Oa a, W o
        ≤ (∑ a ∈ X, W a) + ∑ a ∈ X, ∑ v ∈ (clawNeighbors A_k (Oa a)).erase a, W v := hsum1
      _ = (∑ a ∈ X, W a) +
            ∑ v ∈ A_k,
              ((X.filter fun a ↦ v ∈ (clawNeighbors A_k (Oa a)).erase a).card : ℝ) * W v := by
          rw [hdouble]
      _ = (∑ a ∈ X, W a) +
            ((∑ a ∈ X,
              ((X.filter fun a' ↦ a ∈ (clawNeighbors A_k (Oa a')).erase a').card : ℝ) * W a) +
            (∑ z ∈ Z,
              ((X.filter fun a' ↦ z ∈ (clawNeighbors A_k (Oa a')).erase a').card : ℝ) * W z)) := by
          rw [hAk_split, Finset.sum_union hXZ_disj]
      _ ≤ (∑ a ∈ X, W a) +
            ((∑ a ∈ X, (((OX.filter fun o ↦ Conflicts a o) \ Oa a).card : ℝ) * W a) +
            (∑ z ∈ Z, ((OX.filter fun o ↦ Conflicts z o).card : ℝ) * W z)) := by
          refine add_le_add (le_refl _) (add_le_add ?_ ?_)
          · exact Finset.sum_le_sum fun a ha ↦
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcount_X a ha))
                (hW_nonneg a (hAk_sub (Finset.mem_inter.1 ha).2))
          · exact Finset.sum_le_sum fun z hz ↦
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcount_Z z hz))
                (hW_nonneg z (hAk_sub (Finset.mem_sdiff.1 hz).1))
      _ = (∑ a ∈ X, W a) +
            (∑ a ∈ X, (((OX.filter fun o ↦ Conflicts a o) \ Oa a).card : ℝ) * W a) +
            (∑ z ∈ Z, ((OX.filter fun o ↦ Conflicts z o).card : ℝ) * W z) := by ring
  -- Step 5: Sub-bound (S4) on `OY` via maximality of `A_k`.
  have hh_ex : ∀ o : AlignedTuple n m,
      ∃ v : AlignedTuple n m,
        o ∈ OY → v ∈ A_k ∧ Conflicts v o ∧ (o ∈ A_k → v = o) := by
    intro o
    by_cases hoOY : o ∈ OY
    · by_cases hoAk : o ∈ A_k
      · exact ⟨o, fun _ ↦ ⟨hoAk, conflicts_refl hm o, fun _ ↦ rfl⟩⟩
      · obtain ⟨v, hvAk, hconf⟩ :=
          ((isMaximalPacking_iff R_c A_k).1 hAk_max).2.2 o (hO_sub (Finset.mem_filter.1 hoOY).1)
        exact ⟨v, fun _ ↦ ⟨hvAk, hconf, fun h ↦ absurd h hoAk⟩⟩
    · exact ⟨o, fun h ↦ absurd h hoOY⟩
  choose h hh using hh_ex
  let Qv : AlignedTuple n m → Finset (AlignedTuple n m) := fun v ↦ OY.filter fun o ↦ h o = v
  have hOY_part : ∑ v ∈ A_k, ∑ o ∈ Qv v, W o = ∑ o ∈ OY, W o := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext o
      simp only [Qv, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨v, _, hoOY, _⟩
        exact hoOY
      · intro hoOY
        exact ⟨h o, (hh o hoOY).1, hoOY, rfl⟩
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro o h₁ h₂
      exact hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
  have hQv_claw : ∀ v ∈ A_k,
      u * (∑ o ∈ Qv v, W o) ≤
        (if (Qv v).Nonempty then W v else 0) +
          ∑ v' ∈ (clawNeighbors A_k (Qv v)).erase v, W v' := by
    intro v hvAk
    by_cases hne : (Qv v).Nonempty
    · simp only [hne, ↓reduceIte]
      by_cases hvO : v ∈ O
      · by_cases hvOY : v ∈ OY
        · have hQv_eq : Qv v = {v} := by
            ext o
            simp only [Qv, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hoOY, hho⟩
              have hoO : o ∈ O := (Finset.mem_filter.1 hoOY).1
              by_contra hne_ov
              have hconf := (hh o hoOY).2.1
              rw [hho] at hconf
              exact (pairwiseNonConflicting_iff O).1 hO_nc v hvO o hoO (Ne.symm hne_ov) hconf
            · intro ho
              rw [ho]
              exact ⟨hvOY, (hh v hvOY).2.2 hvAk⟩
          rw [hQv_eq, Finset.sum_singleton]
          have hWv : 0 ≤ W v := hW_nonneg v (hAk_sub hvAk)
          have hrest : 0 ≤ ∑ v' ∈ (clawNeighbors A_k {v}).erase v, W v' :=
            Finset.sum_nonneg fun v' hv' ↦
              hW_nonneg v' (hAk_sub (clawNeighbors_subset A_k {v} (Finset.mem_of_mem_erase hv')))
          nlinarith
        · obtain ⟨o, ho⟩ := hne
          have hoOY : o ∈ OY := (Finset.mem_filter.1 ho).1
          have hoO : o ∈ O := (Finset.mem_filter.1 hoOY).1
          have hho : h o = v := (Finset.mem_filter.1 ho).2
          have hne_ov : o ≠ v := fun heq ↦ hvOY (heq ▸ hoOY)
          have hconf := (hh o hoOY).2.1
          rw [hho] at hconf
          exact absurd hconf ((pairwiseNonConflicting_iff O).1 hO_nc v hvO o hoO (Ne.symm hne_ov))
      · have hclaw : IsClaw R_c A_k v (Qv v) := by
          refine ⟨hvAk, ?_, hne, hO_nc.subset (fun o ho ↦
              (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1), fun o ho ↦ ?_⟩
          · intro o ho
            have hoOY : o ∈ OY := (Finset.mem_filter.1 ho).1
            have hoO : o ∈ O := (Finset.mem_filter.1 hoOY).1
            have hho : h o = v := (Finset.mem_filter.1 ho).2
            refine Finset.mem_sdiff.2 ⟨hO_sub hoO, fun hoAk ↦ ?_⟩
            have hne_ov : o ≠ v := fun heq ↦ hvO (heq ▸ hoO)
            have hconf : Conflicts v o := hho ▸ (hh o hoOY).2.1
            exact (pairwiseNonConflicting_iff A_k).1 hAk_nc v hvAk o hoAk (Ne.symm hne_ov) hconf
          · have hoOY : o ∈ OY := (Finset.mem_filter.1 ho).1
            have hho : h o = v := (Finset.mem_filter.1 ho).2
            exact conflicts_symm (hho ▸ (hh o hoOY).2.1)
        have hle := hAk_claws v (Qv v) hclaw
        have hv_in_I : v ∈ clawNeighbors A_k (Qv v) := mem_clawNeighbors_of_isClaw hclaw
        rwa [← Finset.add_sum_erase _ _ hv_in_I] at hle
    · simp only [hne, ↓reduceIte, zero_add]
      have hemp : Qv v = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      rw [hemp, Finset.sum_empty, mul_zero]
      exact Finset.sum_nonneg fun v' hv' ↦
        hW_nonneg v' (hAk_sub (clawNeighbors_subset A_k ∅ (Finset.mem_of_mem_erase hv')))
  have hS4 :
      u * (∑ o ∈ OY, W o) ≤
        ∑ v ∈ A_k,
          (((if (Qv v).Nonempty then 1 else 0) +
            ((OY.filter fun o ↦ Conflicts v o) \ Qv v).card : ℕ) : ℝ) * W v := by
    rw [← hOY_part, Finset.mul_sum]
    have hsum1 : ∑ v ∈ A_k, u * ∑ o ∈ Qv v, W o ≤
        ∑ v ∈ A_k, ((if (Qv v).Nonempty then W v else 0) +
          ∑ v' ∈ (clawNeighbors A_k (Qv v)).erase v, W v') :=
      Finset.sum_le_sum hQv_claw
    rw [Finset.sum_add_distrib] at hsum1
    have hdouble := sum_clawNeighbors_erase_eq A_k A_k Qv W
    have hcount_Y : ∀ v' ∈ A_k,
        (A_k.filter fun v ↦ v' ∈ (clawNeighbors A_k (Qv v)).erase v).card ≤
          ((OY.filter fun o ↦ Conflicts v' o) \ Qv v').card := by
      intro v' _
      have hex : ∀ v : {v // v ∈ A_k.filter fun v ↦ v' ∈ (clawNeighbors A_k (Qv v)).erase v},
          ∃ o ∈ (OY.filter fun o ↦ Conflicts v' o) \ Qv v', h o = v.1 := by
        intro ⟨v, hv⟩
        have hv'_er := (Finset.mem_filter.1 hv).2
        have hne_vv' : v' ≠ v := (Finset.mem_erase.1 hv'_er).1
        obtain ⟨_, o, ho_Qv, hconf⟩ := (mem_clawNeighbors_iff A_k (Qv v) v').1
          (Finset.mem_erase.1 hv'_er).2
        have hoOY : o ∈ OY := (Finset.mem_filter.1 ho_Qv).1
        have hho : h o = v := (Finset.mem_filter.1 ho_Qv).2
        refine ⟨o, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hoOY, hconf⟩, ?_⟩, hho⟩
        intro ho_Qv'
        exact hne_vv' ((Finset.mem_filter.1 ho_Qv').2.symm.trans hho)
      choose f hf_mem hf_h using hex
      have hinj : Function.Injective (fun v ↦ (⟨f v, hf_mem v⟩ :
          {o // o ∈ (OY.filter fun o ↦ Conflicts v' o) \ Qv v'})) := by
        intro v₁ v₂ heq
        have hval : f v₁ = f v₂ := congrArg Subtype.val heq
        apply Subtype.ext
        rw [← hf_h v₁, hval, hf_h v₂]
      calc (A_k.filter fun v ↦ v' ∈ (clawNeighbors A_k (Qv v)).erase v).card
          = Fintype.card {v // v ∈ A_k.filter fun v ↦ v' ∈ (clawNeighbors A_k (Qv v)).erase v} :=
            (Fintype.card_coe _).symm
        _ ≤ Fintype.card {o // o ∈ (OY.filter fun o ↦ Conflicts v' o) \ Qv v'} :=
            Fintype.card_le_of_injective _ hinj
        _ = ((OY.filter fun o ↦ Conflicts v' o) \ Qv v').card := Fintype.card_coe _
    calc ∑ v ∈ A_k, u * ∑ o ∈ Qv v, W o
        ≤ (∑ v ∈ A_k, if (Qv v).Nonempty then W v else 0) +
            ∑ v ∈ A_k, ∑ v' ∈ (clawNeighbors A_k (Qv v)).erase v, W v' := hsum1
      _ = (∑ v ∈ A_k, if (Qv v).Nonempty then W v else 0) +
            ∑ v' ∈ A_k,
              ((A_k.filter fun v ↦ v' ∈ (clawNeighbors A_k (Qv v)).erase v).card : ℝ) * W v' := by
          rw [hdouble]
      _ ≤ (∑ v ∈ A_k, if (Qv v).Nonempty then W v else 0) +
            ∑ v ∈ A_k, (((OY.filter fun o ↦ Conflicts v o) \ Qv v).card : ℝ) * W v := by
          refine add_le_add (le_refl _) ?_
          exact Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcount_Y v hv))
              (hW_nonneg v (hAk_sub hv))
      _ = ∑ v ∈ A_k,
            (((if (Qv v).Nonempty then 1 else 0) +
              ((OY.filter fun o ↦ Conflicts v o) \ Qv v).card : ℕ) : ℝ) * W v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> simp [add_mul]
  -- Step 6: Slot count for each `v ∈ A_k = X ⊔ Z` (disjoint subsets of `N_O(v)`, total `≤ m`).
  have hOX_OY_disj : Disjoint OX OY := by
    rw [Finset.disjoint_left]
    intro o hoX hoY
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hoY).2).2
      (Finset.mem_inter.1 (Finset.mem_filter.1 hoX).2).2
  have hslot_X : ∀ a ∈ X,
      (Oa a).card + ((OX.filter fun o ↦ Conflicts a o) \ Oa a).card +
        ((if (Qv a).Nonempty then 1 else 0) +
          ((OY.filter fun o ↦ Conflicts a o) \ Qv a).card) ≤ m := by
    intro a haX
    have h1 : Oa a ⊆ OX.filter fun o ↦ Conflicts a o := by
      intro o ho
      have hoO : o ∈ O := (Finset.mem_filter.1 ho).1
      have hgo : g o = a := (Finset.mem_filter.1 ho).2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hoO, hgo ▸ haX⟩, hgo ▸ (hg o hoO).2.1⟩
    have h2 : Qv a ⊆ OY.filter fun o ↦ Conflicts a o := by
      intro o ho
      have hoOY : o ∈ OY := (Finset.mem_filter.1 ho).1
      have hho : h o = a := (Finset.mem_filter.1 ho).2
      exact Finset.mem_filter.2 ⟨hoOY, hho ▸ (hh o hoOY).2.1⟩
    have hX_eq : (Oa a).card + ((OX.filter fun o ↦ Conflicts a o) \ Oa a).card =
        (OX.filter fun o ↦ Conflicts a o).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card h1]
    have hY_le : (if (Qv a).Nonempty then 1 else 0) +
        ((OY.filter fun o ↦ Conflicts a o) \ Qv a).card ≤
        (OY.filter fun o ↦ Conflicts a o).card := by
      have hind : (if (Qv a).Nonempty then 1 else 0) ≤ (Qv a).card := by
        split_ifs with hne
        · exact Finset.card_pos.2 hne
        · exact Nat.zero_le _
      have heq : (Qv a).card + ((OY.filter fun o ↦ Conflicts a o) \ Qv a).card =
          (OY.filter fun o ↦ Conflicts a o).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card h2]
      omega
    have hdisj_f : Disjoint (OX.filter fun o ↦ Conflicts a o) (OY.filter fun o ↦ Conflicts a o) :=
      Finset.disjoint_filter_filter hOX_OY_disj
    have hunion_sub : (OX.filter fun o ↦ Conflicts a o) ∪ (OY.filter fun o ↦ Conflicts a o) ⊆
        O.filter fun o ↦ Conflicts a o := by
      intro o ho
      rcases Finset.mem_union.1 ho with h' | h'
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 h').1).1,
          (Finset.mem_filter.1 h').2⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 h').1).1,
          (Finset.mem_filter.1 h').2⟩
    have htot := card_conflicting_le_of_pairwiseNonConflicting hO_nc a
    have hcard_u : (OX.filter fun o ↦ Conflicts a o).card +
        (OY.filter fun o ↦ Conflicts a o).card ≤ (O.filter fun o ↦ Conflicts a o).card := by
      rw [← Finset.card_union_of_disjoint hdisj_f]
      exact Finset.card_le_card hunion_sub
    omega
  have hslot_Z : ∀ z ∈ Z,
      (OX.filter fun o ↦ Conflicts z o).card +
        ((if (Qv z).Nonempty then 1 else 0) +
          ((OY.filter fun o ↦ Conflicts z o) \ Qv z).card) ≤ m := by
    intro z _
    have h2 : Qv z ⊆ OY.filter fun o ↦ Conflicts z o := by
      intro o ho
      have hoOY : o ∈ OY := (Finset.mem_filter.1 ho).1
      have hho : h o = z := (Finset.mem_filter.1 ho).2
      exact Finset.mem_filter.2 ⟨hoOY, hho ▸ (hh o hoOY).2.1⟩
    have hY_le : (if (Qv z).Nonempty then 1 else 0) +
        ((OY.filter fun o ↦ Conflicts z o) \ Qv z).card ≤
        (OY.filter fun o ↦ Conflicts z o).card := by
      have hind : (if (Qv z).Nonempty then 1 else 0) ≤ (Qv z).card := by
        split_ifs with hne
        · exact Finset.card_pos.2 hne
        · exact Nat.zero_le _
      have heq : (Qv z).card + ((OY.filter fun o ↦ Conflicts z o) \ Qv z).card =
          (OY.filter fun o ↦ Conflicts z o).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card h2]
      omega
    have hdisj_f : Disjoint (OX.filter fun o ↦ Conflicts z o) (OY.filter fun o ↦ Conflicts z o) :=
      Finset.disjoint_filter_filter hOX_OY_disj
    have hunion_sub : (OX.filter fun o ↦ Conflicts z o) ∪ (OY.filter fun o ↦ Conflicts z o) ⊆
        O.filter fun o ↦ Conflicts z o := by
      intro o ho
      rcases Finset.mem_union.1 ho with h' | h'
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 h').1).1,
          (Finset.mem_filter.1 h').2⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 h').1).1,
          (Finset.mem_filter.1 h').2⟩
    have htot := card_conflicting_le_of_pairwiseNonConflicting hO_nc z
    have hcard_u : (OX.filter fun o ↦ Conflicts z o).card +
        (OY.filter fun o ↦ Conflicts z o).card ≤ (O.filter fun o ↦ Conflicts z o).card := by
      rw [← Finset.card_union_of_disjoint hdisj_f]
      exact Finset.card_le_card hunion_sub
    omega
  -- Step 7: Combine (S1) + (S2) + (S3) + (S4).
  have hAk_split : A_k = X ∪ Z := by
    ext v
    simp only [X, Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hXZ_disj : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro v hvX hvZ
    exact (Finset.mem_sdiff.1 hvZ).2 (Finset.mem_inter.1 hvX).1
  have hS4_split :
      u * (∑ o ∈ OY, W o) ≤
        (∑ a ∈ X, (((if (Qv a).Nonempty then 1 else 0) +
            ((OY.filter fun o ↦ Conflicts a o) \ Qv a).card : ℕ) : ℝ) * W a) +
        (∑ z ∈ Z, (((if (Qv z).Nonempty then 1 else 0) +
            ((OY.filter fun o ↦ Conflicts z o) \ Qv z).card : ℕ) : ℝ) * W z) := by
    calc u * (∑ o ∈ OY, W o)
        ≤ ∑ v ∈ A_k, (((if (Qv v).Nonempty then 1 else 0) +
            ((OY.filter fun o ↦ Conflicts v o) \ Qv v).card : ℕ) : ℝ) * W v := hS4
      _ = _ := by rw [hAk_split, Finset.sum_union hXZ_disj]
  have hcomb_X :
      (∑ a ∈ X, ((Oa a).card : ℝ) * W a) +
      (∑ a ∈ X, (((OX.filter fun o ↦ Conflicts a o) \ Oa a).card : ℝ) * W a) +
      (∑ a ∈ X, (((if (Qv a).Nonempty then 1 else 0) +
          ((OY.filter fun o ↦ Conflicts a o) \ Qv a).card : ℕ) : ℝ) * W a) ≤
      (m : ℝ) * ∑ a ∈ X, W a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hcast :
        ((Oa a).card : ℝ) + (((OX.filter fun o ↦ Conflicts a o) \ Oa a).card : ℝ) +
        (((if (Qv a).Nonempty then 1 else 0) +
          ((OY.filter fun o ↦ Conflicts a o) \ Qv a).card : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hslot_X a ha
    have hWa : 0 ≤ W a := hW_nonneg a (hAk_sub (Finset.mem_inter.1 ha).2)
    nlinarith
  have hcomb_Z :
      (∑ z ∈ Z, ((OX.filter fun o ↦ Conflicts z o).card : ℝ) * W z) +
      (∑ z ∈ Z, (((if (Qv z).Nonempty then 1 else 0) +
          ((OY.filter fun o ↦ Conflicts z o) \ Qv z).card : ℕ) : ℝ) * W z) ≤
      (m : ℝ) * ∑ z ∈ Z, W z := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hcast :
        ((OX.filter fun o ↦ Conflicts z o).card : ℝ) +
        (((if (Qv z).Nonempty then 1 else 0) +
          ((OY.filter fun o ↦ Conflicts z o) \ Qv z).card : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hslot_Z z hz
    have hWz : 0 ≤ W z := hW_nonneg z (hAk_sub (Finset.mem_sdiff.1 hz).1)
    nlinarith
  have hAk_sum : ∑ a ∈ A_k, W a = ∑ a ∈ X, W a + ∑ z ∈ Z, W z := by
    conv_lhs => rw [hAk_split]
    exact Finset.sum_union hXZ_disj
  have hZ_nonneg : 0 ≤ ∑ z ∈ Z, W z :=
    Finset.sum_nonneg fun z hz ↦ hW_nonneg z (hAk_sub (Finset.mem_sdiff.1 hz).1)
  have hY_nonneg : 0 ≤ ∑ y ∈ Y, W y :=
    Finset.sum_nonneg fun y hy ↦ hW_nonneg y (hA₀.1 (Finset.mem_sdiff.1 hy).1)
  rw [hO_split, hAk_sum]
  nlinarith

/-- Quadratic telescoping lemma underlying Chandra–Halldórsson (2001):
given non-decreasing `F` with `F 0 = wA 0 ≥ M > 0`, `M * (1 + u k) ≤ F k`, `u s = 1`, and
`wA (t+1) - wA t = (1 - u t) * (F (t+1) - F t)`, we have `3 * M ≤ 2 * wA s`. -/
private theorem telescoping_three_halves
    {s : ℕ} {M : ℝ} (hM : 0 < M)
    (wA F u : Fin (s + 1) → ℝ)
    (hF0 : F 0 = wA 0)
    (hu : ∀ k : Fin (s + 1), 0 ≤ u k ∧ u k ≤ 1)
    (hus : u (Fin.last s) = 1)
    (hF_mono : ∀ t : Fin s, F t.castSucc ≤ F t.succ)
    (hstep : ∀ t : Fin s,
      wA t.succ - wA t.castSucc = (1 - u t.castSucc) * (F t.succ - F t.castSucc))
    (hbound : ∀ k : Fin (s + 1), M * (1 + u k) ≤ F k) :
    3 * M ≤ 2 * wA (Fin.last s) := by
  have hwA_mono : ∀ t : Fin s, wA t.castSucc ≤ wA t.succ := by
    intro t
    have h1 : 0 ≤ 1 - u t.castSucc := sub_nonneg.2 (hu t.castSucc).2
    have h2 : 0 ≤ F t.succ - F t.castSucc := sub_nonneg.2 (hF_mono t)
    have h3 : 0 ≤ wA t.succ - wA t.castSucc := by
      rw [hstep t]
      exact mul_nonneg h1 h2
    linarith
  have hwA_le_last : wA 0 ≤ wA (Fin.last s) := by
    have haux : ∀ k : ℕ, (hk : k ≤ s) → wA 0 ≤ wA ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact le_refl _
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hst := hwA_mono ⟨k, hk⟩
        exact le_trans hprev hst
    exact haux s (le_refl s)
  by_cases hbig : 2 * M ≤ wA 0
  · linarith
  · push Not at hbig
    let G : Fin (s + 1) → ℝ := fun k ↦ min (F k) (2 * M)
    have hG0 : G 0 = wA 0 := by
      simp only [G, hF0]
      exact min_eq_left (le_of_lt hbig)
    have hGs : G (Fin.last s) = 2 * M := by
      simp only [G]
      have h2M : 2 * M ≤ F (Fin.last s) := by
        have hb := hbound (Fin.last s)
        rw [hus] at hb
        linarith
      exact min_eq_right h2M
    have hstep_G : ∀ t : Fin s,
        2 * M * (wA t.succ - wA t.castSucc) ≥
          4 * M * (G t.succ - G t.castSucc) -
            ((G t.succ) ^ 2 - (G t.castSucc) ^ 2) := by
      intro t
      have hG_mono : G t.castSucc ≤ G t.succ := min_le_min_right (2 * M) (hF_mono t)
      by_cases hcap : 2 * M ≤ F t.castSucc
      · have hG1 : G t.castSucc = 2 * M := min_eq_right hcap
        have hG2 : G t.succ = 2 * M := min_eq_right (le_trans hcap (hF_mono t))
        rw [hG1, hG2]
        have hdw : 0 ≤ wA t.succ - wA t.castSucc := sub_nonneg.2 (hwA_mono t)
        nlinarith
      · push Not at hcap
        have hG1 : G t.castSucc = F t.castSucc := min_eq_left (le_of_lt hcap)
        have hG2_le_F2 : G t.succ ≤ F t.succ := min_le_left _ _
        have hdG_le_dF : G t.succ - G t.castSucc ≤ F t.succ - F t.castSucc := by linarith
        have hdG_nonneg : 0 ≤ G t.succ - G t.castSucc := sub_nonneg.2 hG_mono
        have hcoeff_pos : 0 ≤ 2 * M - G t.castSucc := by linarith
        have hbu : M * (1 + u t.castSucc) ≤ G t.castSucc := by
          rw [hG1]
          exact hbound t.castSucc
        have h1mu : 2 * M - G t.castSucc ≤ M * (1 - u t.castSucc) := by linarith
        have h2M_dw : 2 * M * (wA t.succ - wA t.castSucc) =
            2 * (M * (1 - u t.castSucc)) * (F t.succ - F t.castSucc) := by
          rw [hstep t]
          ring
        have hstep1 : 2 * (2 * M - G t.castSucc) * (G t.succ - G t.castSucc) ≤
            2 * (M * (1 - u t.castSucc)) * (F t.succ - F t.castSucc) := by
          have h1 : 2 * (2 * M - G t.castSucc) ≤ 2 * (M * (1 - u t.castSucc)) := by linarith
          have h2 : 0 ≤ 2 * (M * (1 - u t.castSucc)) := by
            have := sub_nonneg.2 (hu t.castSucc).2
            nlinarith
          calc 2 * (2 * M - G t.castSucc) * (G t.succ - G t.castSucc)
              ≤ 2 * (M * (1 - u t.castSucc)) * (G t.succ - G t.castSucc) :=
                mul_le_mul_of_nonneg_right h1 hdG_nonneg
            _ ≤ 2 * (M * (1 - u t.castSucc)) * (F t.succ - F t.castSucc) :=
                mul_le_mul_of_nonneg_left hdG_le_dF h2
        have hquad : 4 * M * (G t.succ - G t.castSucc) -
            ((G t.succ) ^ 2 - (G t.castSucc) ^ 2) ≤
            2 * (2 * M - G t.castSucc) * (G t.succ - G t.castSucc) := by
          nlinarith [sq_nonneg (G t.succ - G t.castSucc)]
        linarith
    -- Telescope the inequality across `t : Fin s` by induction on `k ≤ s`.
    have htelescope : ∀ k : ℕ, (hk : k ≤ s) →
        4 * M * (G ⟨k, Nat.lt_succ_of_le hk⟩ - G 0) -
          ((G ⟨k, Nat.lt_succ_of_le hk⟩) ^ 2 - (G 0) ^ 2) ≤
          2 * M * (wA ⟨k, Nat.lt_succ_of_le hk⟩ - wA 0) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hst := hstep_G ⟨k, hk⟩
        have h1 : (⟨k, hk⟩ : Fin s).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
        have h2 : (⟨k, hk⟩ : Fin s).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        rw [h1, h2] at hst
        linarith
    have hfinal := htelescope s (le_refl s)
    have hlast_eq : (⟨s, Nat.lt_succ_of_le (le_refl s)⟩ : Fin (s + 1)) = Fin.last s := rfl
    rw [hlast_eq, hGs, hG0] at hfinal
    -- `2M(wA s - wA 0) ≥ 4M(2M - wA 0) - (4M² - (wA 0)²) = 4M² - 4M wA 0 + (wA 0)²`
    -- implies `2M * (2 * wA s - 3 * M) ≥ 2 * (wA 0 - M)² ≥ 0`!
    have hkey : 0 ≤ 2 * M * (2 * wA (Fin.last s) - 3 * M) := by
      nlinarith [sq_nonneg (wA 0 - M)]
    nlinarith

/-- General weighted `m`-set packing approximation guarantee of `BestImp`
(Chandra–Halldórsson 2001): for any `m ≥ 1`, any positive weight function `W` on `R_c`,
any terminating `BestImp` result `R_f`, and any pairwise non-conflicting `O ⊆ R_c`,
`3 · ∑_{o ∈ O} W(o) ≤ 2(m + 1) · ∑_{a ∈ R_f} W(a)`. -/
theorem weighted_set_packing_bestImp_ratio
    (hm : 1 ≤ m) {R_c R_f O : Finset (AlignedTuple n m)}
    {W : AlignedTuple n m → ℝ} (hW : ∀ r ∈ R_c, 0 < W r)
    (hres : IsBestImpResult R_c W R_f)
    (hO_sub : O ⊆ R_c) (hO_nc : PairwiseNonConflicting O) :
    3 * (∑ o ∈ O, W o) ≤ 2 * ((m : ℝ) + 1) * (∑ a ∈ R_f, W a) := by
  classical
  obtain ⟨s, A, ⟨hA0_greedy, hsteps, hterm⟩, hlast⟩ := hres
  subst hlast
  -- Inductively verify every `A k` is a pairwise non-conflicting subset of `R_c`.
  have hAk_inv : ∀ k : Fin (s + 1), A k ⊆ R_c ∧ PairwiseNonConflicting (A k) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact ⟨hA0_greedy.1, hA0_greedy.2.1⟩
    | succ k ih =>
      have hprev := ih (Nat.lt_of_succ_lt hk)
      have hst := step_preserves_and_increases_weight hW hprev.1 hprev.2
        (hsteps ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
      exact ⟨hst.1, hst.2.1⟩
  by_cases hO_empty : O = ∅
  · subst hO_empty
    simp only [Finset.sum_empty, mul_zero]
    have hnonneg : 0 ≤ ∑ a ∈ A (Fin.last s), W a :=
      Finset.sum_nonneg fun a ha ↦ le_of_lt (hW a ((hAk_inv (Fin.last s)).1 ha))
    positivity
  · have hO_ne : O.Nonempty := Finset.nonempty_iff_ne_empty.2 hO_empty
    have hWO_pos : 0 < ∑ o ∈ O, W o := Finset.sum_pos (fun o ho ↦ hW o (hO_sub ho)) hO_ne
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let d : ℝ := (m : ℝ) + 1
    let M : ℝ := (∑ o ∈ O, W o) / d
    have hM_pos : 0 < M := div_pos hWO_pos hm1_pos
    -- Define removed sets `I t`, added sets `T t`, `wA k`, `F k`, and reciprocal payoff `u k`.
    let remSet : Fin s → Finset (AlignedTuple n m) := fun t ↦ A t.castSucc \ A t.succ
    let addSet : Fin s → Finset (AlignedTuple n m) := fun t ↦ A t.succ \ A t.castSucc
    let wA : Fin (s + 1) → ℝ := fun k ↦ ∑ a ∈ A k, W a
    let cumRem : Fin (s + 1) → ℝ := fun k ↦
      ∑ t : Fin s, if t.1 < k.1 then ∑ a ∈ remSet t, W a else 0
    let F : Fin (s + 1) → ℝ := fun k ↦ wA k + cumRem k
    let u : Fin (s + 1) → ℝ := fun k ↦
      if h : k.1 < s then
        (∑ a ∈ remSet ⟨k.1, h⟩, W a) / (∑ q ∈ addSet ⟨k.1, h⟩, W q)
      else 1
    -- Key step identities for `remSet t` and `addSet t`.
    have hstep_facts : ∀ t : Fin s,
        (∑ q ∈ addSet t, W q) > 0 ∧
        0 ≤ ∑ a ∈ remSet t, W a ∧
        (∑ a ∈ remSet t, W a) < (∑ q ∈ addSet t, W q) ∧
        wA t.succ - wA t.castSucc = (∑ q ∈ addSet t, W q) - (∑ a ∈ remSet t, W a) ∧
        (∑ a ∈ remSet t, W a = 0 ∨
          (IsMaximalPacking R_c (A t.castSucc) ∧
            ∀ x Q, IsClaw R_c (A t.castSucc) x Q →
              ((∑ a ∈ remSet t, W a) / (∑ q ∈ addSet t, W q)) * (∑ q ∈ Q, W q) ≤
                ∑ a ∈ clawNeighbors (A t.castSucc) Q, W a)) := by
      intro t
      have hst := hsteps t
      have hAt_sub := (hAk_inv t.castSucc).1
      rcases hst with ⟨v, hv_sdiff, _, hAt1⟩ | ⟨hmax, x, Q, hclaw, himp, hbest, hAt1⟩
      · have hv_rc : v ∈ R_c := (Finset.mem_sdiff.1 hv_sdiff).1
        have hv_notA : v ∉ A t.castSucc := (Finset.mem_sdiff.1 hv_sdiff).2
        have hrem_eq : remSet t = ∅ := by
          simp only [remSet, hAt1]
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, iff_false]
          tauto
        have hadd_eq : addSet t = {v} := by
          simp only [addSet, hAt1]
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ha, ha'⟩
            · rfl
            · exact absurd ha ha'
          · rintro rfl
            exact ⟨Or.inl rfl, hv_notA⟩
        have hWv : 0 < W v := hW v hv_rc
        refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
        · rw [hadd_eq, Finset.sum_singleton]; exact hWv
        · rw [hrem_eq, Finset.sum_empty]
        · rw [hrem_eq, hadd_eq, Finset.sum_empty, Finset.sum_singleton]; exact hWv
        · simp only [wA, hAt1, Finset.sum_insert hv_notA, hrem_eq, hadd_eq, Finset.sum_empty,
            Finset.sum_singleton]
          ring
        · rw [hrem_eq, Finset.sum_empty]
      · set I := clawNeighbors (A t.castSucc) Q
        have hI_sub : I ⊆ A t.castSucc := clawNeighbors_subset _ _
        have hQ_disj : Disjoint (A t.castSucc) Q := by
          rw [Finset.disjoint_left]
          intro a ha hq
          exact (Finset.mem_sdiff.1 (hclaw.2.1 hq)).2 ha
        have hrem_eq : remSet t = I := by
          simp only [remSet, hAt1]
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨haA, hnot⟩
            by_contra ha_notI
            exact hnot (Or.inl ⟨haA, ha_notI⟩)
          · intro haI
            refine ⟨hI_sub haI, fun hu ↦ ?_⟩
            rcases hu with ha_sdiff | haQ
            · exact ha_sdiff.2 haI
            · exact Finset.disjoint_left.1 hQ_disj (hI_sub haI) haQ
        have hadd_eq : addSet t = Q := by
          simp only [addSet, hAt1]
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hq1 | hqQ, hnotA⟩
            · exact absurd hq1.1 hnotA
            · exact hqQ
          · intro hqQ
            exact ⟨Or.inr hqQ, fun hqA ↦ Finset.disjoint_left.1 hQ_disj hqA hqQ⟩
        have hI_pos : 0 < ∑ a ∈ I, W a :=
          Finset.sum_pos (fun a ha ↦ hW a (hAt_sub (hI_sub ha)))
            ⟨x, mem_clawNeighbors_of_isClaw hclaw⟩
        have hQ_pos : 0 < ∑ q ∈ Q, W q := lt_trans hI_pos himp
        have hdisj_u : Disjoint (A t.castSucc \ I) Q :=
          Disjoint.mono_left Finset.sdiff_subset hQ_disj
        refine ⟨?_, ?_, ?_, ?_, Or.inr ⟨hmax, fun x' Q' hcl' ↦ ?_⟩⟩
        · rw [hadd_eq]; exact hQ_pos
        · rw [hrem_eq]; exact le_of_lt hI_pos
        · rw [hrem_eq, hadd_eq]; exact himp
        · simp only [wA, hAt1, Finset.sum_union hdisj_u, hrem_eq, hadd_eq]
          have hsplit : ∑ a ∈ A t.castSucc \ I, W a + ∑ a ∈ I, W a = ∑ a ∈ A t.castSucc, W a :=
            Finset.sum_sdiff hI_sub
          linarith
        · rw [hrem_eq, hadd_eq]
          have hcross := hbest x' Q' hcl'
          rw [div_mul_eq_mul_div, div_le_iff₀ hQ_pos]
          linarith
    -- Step recurrence for `cumRem` and `F`.
    have hcum_step : ∀ t : Fin s,
        cumRem t.succ - cumRem t.castSucc = ∑ a ∈ remSet t, W a := by
      intro t
      have hdiff : ∀ j : Fin s,
          (if j.1 < t.succ.1 then ∑ a ∈ remSet j, W a else 0) =
            (if j.1 < t.castSucc.1 then ∑ a ∈ remSet j, W a else 0) +
            (if j = t then ∑ a ∈ remSet j, W a else 0) := by
        intro j
        by_cases hjt : j = t
        · subst hjt
          simp [Fin.val_castSucc]
        · have hne_val : j.1 ≠ t.1 := fun h ↦ hjt (Fin.ext h)
          by_cases hlt : j.1 < t.1
          · have h1 : j.1 < t.succ.1 := by simp only [Fin.val_succ]; omega
            have h2 : j.1 < t.castSucc.1 := by simp only [Fin.val_castSucc]; omega
            simp only [h1, h2, hjt, ↓reduceIte, add_zero]
          · have h1 : ¬ j.1 < t.succ.1 := by simp only [Fin.val_succ]; omega
            have h2 : ¬ j.1 < t.castSucc.1 := by simp only [Fin.val_castSucc]; omega
            simp only [h1, h2, hjt, ↓reduceIte, add_zero]
      simp only [cumRem]
      have hsum_eq :
          ∑ j : Fin s, (if j.1 < t.succ.1 then ∑ a ∈ remSet j, W a else 0) =
            (∑ j : Fin s, if j.1 < t.castSucc.1 then ∑ a ∈ remSet j, W a else 0) +
            ∑ a ∈ remSet t, W a := by
        calc ∑ j : Fin s, (if j.1 < t.succ.1 then ∑ a ∈ remSet j, W a else 0)
            = ∑ j : Fin s,
                ((if j.1 < t.castSucc.1 then ∑ a ∈ remSet j, W a else 0) +
                  (if j = t then ∑ a ∈ remSet j, W a else 0)) :=
              Finset.sum_congr rfl fun j _ ↦ hdiff j
          _ = (∑ j : Fin s, if j.1 < t.castSucc.1 then ∑ a ∈ remSet j, W a else 0) +
              (∑ j : Fin s, if j = t then ∑ a ∈ remSet j, W a else 0) :=
              Finset.sum_add_distrib
          _ = _ := by simp
      linarith
    have hF_step : ∀ t : Fin s, F t.succ - F t.castSucc = ∑ q ∈ addSet t, W q := by
      intro t
      have hf := (hstep_facts t).2.2.2.1
      have hc := hcum_step t
      simp only [F]
      linarith
    -- Every `y ∈ A 0 \ A k` was removed at some step `t < k`, so `W(A 0 \ A k) ≤ cumRem k`.
    have hY_le_cumRem : ∀ k : Fin (s + 1), ∑ y ∈ A 0 \ A k, W y ≤ cumRem k := by
      intro k
      have hsub : A 0 \ A k ⊆
          (Finset.univ.filter fun t : Fin s ↦ t.1 < k.1).biUnion remSet := by
        intro y hy
        have hy0 : y ∈ A 0 := (Finset.mem_sdiff.1 hy).1
        have hynk : y ∉ A k := (Finset.mem_sdiff.1 hy).2
        -- Induction on `k.1` finds a step `t < k` with `y ∈ A t \ A (t + 1)`.
        have hex : ∀ r : ℕ, (hr : r ≤ s) → y ∉ A ⟨r, Nat.lt_succ_of_le hr⟩ →
            ∃ t : Fin s, t.1 < r ∧ y ∈ remSet t := by
          intro r
          induction r with
          | zero => intro _ h0; exact absurd hy0 h0
          | succ r ihr =>
            intro hr hnr
            by_cases hyr : y ∈ A ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
            · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, Finset.mem_sdiff.2 ⟨hyr, hnr⟩⟩
            · obtain ⟨t, ht_lt, ht_mem⟩ := ihr (Nat.le_of_succ_le hr) hyr
              exact ⟨t, Nat.lt_succ_of_lt ht_lt, ht_mem⟩
        obtain ⟨t, ht_lt, ht_mem⟩ := hex k.1 (Nat.le_of_lt_succ k.2) hynk
        exact Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht_lt⟩, ht_mem⟩
      calc ∑ y ∈ A 0 \ A k, W y
          ≤ ∑ y ∈ (Finset.univ.filter fun t : Fin s ↦ t.1 < k.1).biUnion remSet, W y := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ ↦ ?_
            obtain ⟨t, _, ht_mem⟩ := Finset.mem_biUnion.1 hy
            exact le_of_lt (hW y ((hAk_inv t.castSucc).1 (Finset.mem_sdiff.1 ht_mem).1))
        _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin s ↦ t.1 < k.1), ∑ a ∈ remSet t, W a := by
            refine sum_biUnion_le_of_nonneg _ remSet W fun t _ a ha ↦ ?_
            exact le_of_lt (hW a ((hAk_inv t.castSucc).1 (Finset.mem_sdiff.1 ha).1))
        _ = cumRem k := by
            simp only [cumRem, Finset.sum_filter]
    -- Verify all hypotheses of `telescoping_three_halves`.
    have hF0 : F 0 = wA 0 := by
      simp [F, cumRem]
    have hu_range : ∀ k : Fin (s + 1), 0 ≤ u k ∧ u k ≤ 1 := by
      intro k
      simp only [u]
      split_ifs with hk
      · have hf := hstep_facts ⟨k.1, hk⟩
        exact ⟨div_nonneg hf.2.1 (le_of_lt hf.1), (div_le_one hf.1).2 (le_of_lt hf.2.2.1)⟩
      · exact ⟨zero_le_one, le_refl 1⟩
    have hus : u (Fin.last s) = 1 := by
      simp [u]
    have hF_mono : ∀ t : Fin s, F t.castSucc ≤ F t.succ := by
      intro t
      have := (hstep_facts t).1
      linarith [hF_step t]
    have hstep_tel : ∀ t : Fin s,
        wA t.succ - wA t.castSucc = (1 - u t.castSucc) * (F t.succ - F t.castSucc) := by
      intro t
      have hu_eq : u t.castSucc = (∑ a ∈ remSet t, W a) / (∑ q ∈ addSet t, W q) := by
        simp [u]
      have hT_ne : ∑ q ∈ addSet t, W q ≠ 0 := ne_of_gt (hstep_facts t).1
      rw [hu_eq, hF_step t, (hstep_facts t).2.2.2.1]
      field_simp [hT_ne]
    have hbound : ∀ k : Fin (s + 1), M * (1 + u k) ≤ F k := by
      intro k
      have hcl_k : u k = 0 ∨
          (IsMaximalPacking R_c (A k) ∧
            ∀ x Q, IsClaw R_c (A k) x Q →
              u k * (∑ q ∈ Q, W q) ≤ ∑ a ∈ clawNeighbors (A k) Q, W a) := by
        simp only [u]
        split_ifs with hk
        · have hf := (hstep_facts ⟨k.1, hk⟩).2.2.2.2
          have hkeq : (⟨k.1, hk⟩ : Fin s).castSucc = k := Fin.ext rfl
          rcases hf with hzero | ⟨hmax, hcl⟩
          · left
            rw [hzero, zero_div]
          · right
            rw [hkeq] at hmax hcl
            exact ⟨hmax, hcl⟩
        · have hklast : k = Fin.last s := Fin.ext (by simp [Fin.val_last]; omega)
          subst hklast
          right
          refine ⟨hterm.1, fun x Q hcl ↦ ?_⟩
          rw [one_mul]
          exact hterm.2 x Q hcl
      have hcomb := bestImp_combinatorial_step_bound hm hW hO_sub hO_nc hA0_greedy
        (hAk_inv k).1 (hAk_inv k).2 (hu_range k).1 (hu_range k).2 hcl_k
      have hYle := hY_le_cumRem k
      have hFk : (∑ a ∈ A k, W a) + ∑ y ∈ A 0 \ A k, W y ≤ F k := by
        simp only [F, wA]
        linarith
      have hmul : (1 + u k) * (∑ o ∈ O, W o) ≤ d * F k :=
        le_trans hcomb (mul_le_mul_of_nonneg_left hFk (le_of_lt hm1_pos))
      have : M * (1 + u k) = ((1 + u k) * (∑ o ∈ O, W o)) / d := by
        simp only [M]
        ring
      rw [this, div_le_iff₀ hm1_pos]
      linarith
    have h3M := telescoping_three_halves hM_pos wA F u hF0 hu_range hus hF_mono hstep_tel hbound
    have hmul3 : 3 * (∑ o ∈ O, W o) = d * (3 * M) := by
      simp only [M]
      rw [mul_left_comm, mul_div_cancel₀ _ (ne_of_gt hm1_pos)]
    calc 3 * (∑ o ∈ O, W o)
        = d * (3 * M) := hmul3
      _ ≤ d * (2 * wA (Fin.last s)) := mul_le_mul_of_nonneg_left h3M (le_of_lt hm1_pos)
      _ = 2 * ((m : ℝ) + 1) * (∑ a ∈ A (Fin.last s), W a) := by
          simp only [d, wA]
          ring

/-- **Proposition 1 (`main.tex:268-270`)**: Given input time series data `D`, prediction model `M`,
weight parameters `wp`, and fixed constraints `θ`, `β`, `δ`, if `R_f` is a composed packing
produced by the weighted set packing (`BestImp`) approximation on `R_c = candidateSet D θ β`
that satisfies the model constraint `Δ(R_f, M) ≤ δ`, and `R_opt` is a nonempty optimal
alignment with total weight `W_O`, then `R_f` is a feasible alignment whose approximation ratio
`ξ = W_M / W_O` satisfies `3 / (2 * (m + 1)) ≤ W_M / W_O ≤ 1`. -/
theorem proposition_1_weighted_set_packing_ratio
    (hm : 1 ≤ m)
    (D : IncompleteTimeSeries n m) (M : TimeSeriesModel n m)
    (wp : WeightParams) (θ δ : ℝ) (β : ℕ)
    {R_f R_opt : Finset (AlignedTuple n m)}
    (htrace : IsBestImpResult (candidateSet D θ β) (tupleWeight D wp) R_f)
    (hmodel : SatisfiesModelConstraint D M δ R_f)
    (hopt : IsOptimalAlignment D M wp θ δ β R_opt)
    (hopt_ne : R_opt.Nonempty) :
    IsFeasibleAlignment D M θ δ β R_f ∧
      (3 : ℝ) / (2 * ((m : ℝ) + 1)) ≤ totalWeight D wp R_f / totalWeight D wp R_opt ∧
      totalWeight D wp R_f / totalWeight D wp R_opt ≤ 1 := by
  obtain ⟨s, A, htr, hlast⟩ := htrace
  have hRf_max := (isMaximalPacking_iff (candidateSet D θ β) R_f).1 (hlast ▸ htr.2.2.1)
  have hRf_feas : IsFeasibleAlignment D M θ δ β R_f := by
    rw [isFeasibleAlignment_iff]
    refine ⟨hRf_max.2.1, fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hRf_max.1 hr)).1,
      fun r hr ↦ ((mem_candidateSet_iff D θ β r).1 (hRf_max.1 hr)).2, hmodel⟩
  have hWO_pos : 0 < totalWeight D wp R_opt := totalWeight_pos_of_nonempty D wp hopt_ne
  have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hmain := weighted_set_packing_bestImp_ratio hm
    (fun r _ ↦ tupleWeight_pos D wp r) ⟨s, A, htr, hlast⟩
    hopt.feasible.subset_candidateSet hopt.feasible.pairwiseNonConflicting
  refine ⟨hRf_feas, ?_, ?_⟩
  · rw [div_le_div_iff₀ hden_pos hWO_pos, totalWeight_eq_sum, totalWeight_eq_sum]
    linarith
  · exact (div_le_one hWO_pos).2 (hopt.weight_le hRf_feas)

end ApproximationAnalysis

end Papers.arxiv_2512_18238

end
