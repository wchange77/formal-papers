module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.Convergence
public import PaperLib.Combinatorics.SimpleGraph.GreedyWeightedIndep
import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Realized Colors, Pairwise Conflict Graphs, Greedy Merging, and Trap Invariance

This module formalizes the proposal-merging theory of Ilin and Richtárik,
*"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Realized-color bounds for `Convergence.realizedColors` (`κ^*_k`, `eq:realized-colors`),
  including `realizedColors_bestColorMerge_le` and minimality of `bestCombinationMerge`
  (`realizedColors_bestCombinationMerge_le_of_merge`).
- Pairwise interaction coefficients `pairwiseInteraction` (`ξ_{bb'}`, `eq:merge-interaction`),
  their symmetric `Sym2` lift `symPairInteraction`, and the exact pairwise expansion
  `sum_condChange_add_pairwiseInteraction` (`eq:pairwise-expansion`) together with its ordered
  double-sum form `sum_condChange_add_half_sum_pairwiseInteraction`.
- Improving blocks `improvingBlocks`, the conflict graph `conflictGraph` and its induced subgraph
  `conflictGraphInd`, the effective number of colors `effectiveColors` (`κ_k`), upper bounds
  by cardinality, dependency-graph colors `κ`, and `maxDegree + 1`, and Proposition 4
  (`prop:realized-conflicts`, `eq:realized-merge`): `merge_gain_ge_of_conflictFree`,
  `bestCombinationMerge_gain_ge_effective`, and
  `realizedColors_bestCombinationMerge_le_effectiveColors`.
- The Sakai–Togasaki–Yamazaki greedy conflict-free merge `greedyConflictSet` /
  `greedyConflictMerge` and hybrid `bestOfGreedyAndColorMerge` (`app:routing-merge-theory`),
  with guarantees `greedyConflictMerge_gain_ge` and `greedyConflictMerge_gain_ge_of_maxDegree_le`.
- Trap invariance under arbitrary subset merges (`trap_invariance_under_merge`) and expected-gap
  convergence rates `expected_gap_rate_of_effectiveColors_le` and
  `expected_gap_rate_greedyConflict`.
-/

public section

namespace Papers.arxiv_2610_28286

/-! ### 1. Realized Number of Colors -/

section RealizedColors

variable {B : Type*} {X : B → Type*}

/-- Total verified gain is always nonnegative. -/
theorem sum_verifiedGain_nonneg [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    0 ≤ ∑ b : B, verifiedGain F x b (U b) :=
  Finset.sum_nonneg fun b _ ↦ verifiedGain_nonneg F x b (U b)

/-- Total verified gain vanishes iff every block has zero verified gain. -/
theorem sum_verifiedGain_eq_zero_iff [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) = 0 ↔ ∀ b, verifiedGain F x b (U b) = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ verifiedGain_nonneg F x b (U b)]
  simp

/-- When no block improves, the realized number of colors defaults to `1`. -/
theorem realizedColors_eq_one_of_sum_eq_zero [Fintype B] {F : (∀ b, X b) → ℝ}
    {x xNext U : ∀ b, X b} (hsum : (∑ b : B, verifiedGain F x b (U b)) = 0) :
    realizedColors F x xNext U = 1 := by
  rw [realizedColors_def, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]

/-- Whenever `xNext` decreases the objective when at least one block improves, `realizedColors` is
strictly positive. -/
theorem realizedColors_pos [Fintype B] {F : (∀ b, X b) → ℝ} {x xNext U : ∀ b, X b}
    (h : (∑ b : B, verifiedGain F x b (U b)) = 0 ∨ F xNext < F x) :
    0 < realizedColors F x xNext U := by
  rw [realizedColors_def]
  split_ifs with hsum
  · norm_num
  · have hnum : 0 < ∑ b : B, verifiedGain F x b (U b) :=
      lt_of_le_of_ne (sum_verifiedGain_nonneg F x U) (Ne.symm hsum)
    have hlt : F xNext < F x := h.resolve_left hsum
    have hden : 0 < F x - F xNext := sub_pos.mpr hlt
    exact div_pos hnum hden

/-- Rearrangement of `eq:realized-colors`: `(∑ b, g_b) / κ^*_k ≤ F x - F xNext`. -/
theorem sum_verifiedGain_div_realizedColors_le [Fintype B] {F : (∀ b, X b) → ℝ}
    {x xNext U : ∀ b, X b} (hle : F xNext ≤ F x)
    (h : (∑ b : B, verifiedGain F x b (U b)) = 0 ∨ F xNext < F x) :
    (∑ b : B, verifiedGain F x b (U b)) / realizedColors F x xNext U ≤ F x - F xNext := by
  rw [realizedColors_def]
  split_ifs with hsum
  · rw [hsum, zero_div]
    exact sub_nonneg.mpr hle
  · have hlt : F xNext < F x := h.resolve_left hsum
    have hden : 0 < F x - F xNext := sub_pos.mpr hlt
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hsum]

/-- Any divisor `c ≥ 1` achieving `(∑ b, g_b) / c ≤ F x - F xNext` upper-bounds
`realizedColors`. -/
theorem realizedColors_le_of_div_le [Fintype B] {F : (∀ b, X b) → ℝ} {x xNext U : ∀ b, X b}
    {c : ℝ} (hc : 1 ≤ c) (hgain : (∑ b : B, verifiedGain F x b (U b)) / c ≤ F x - F xNext) :
    realizedColors F x xNext U ≤ c := by
  rw [realizedColors_def]
  split_ifs with hsum
  · exact hc
  · have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hnum_pos : 0 < ∑ b : B, verifiedGain F x b (U b) :=
      lt_of_le_of_ne (sum_verifiedGain_nonneg F x U) (Ne.symm hsum)
    have hdiv_pos : 0 < (∑ b : B, verifiedGain F x b (U b)) / c := div_pos hnum_pos hc_pos
    have hden_pos : 0 < F x - F xNext := lt_of_lt_of_le hdiv_pos hgain
    rw [div_le_iff₀ hden_pos]
    exact (div_le_iff₀' hc_pos).mp hgain

/-- `bestColorMerge` has realized number of colors at most `κ`. -/
theorem realizedColors_bestColorMerge_le [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    realizedColors F x (bestColorMerge F χ x U) U ≤ (κ : ℝ) := by
  have hκ : 1 ≤ (κ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.pos (χ (Classical.arbitrary B)))
  exact realizedColors_le_of_div_le hκ (bestColorMerge_gain_ge_avg hF χ x U)

/-- `bestCombinationMerge` minimizes `realizedColors` among all subsets `S` that strictly
lower the objective. -/
theorem realizedColors_bestCombinationMerge_le_of_merge [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) {S : Finset B} (hS : F (subsetUpdate (S : Set B) U x) < F x) :
    realizedColors F x (bestCombinationMerge F x U) U ≤
      realizedColors F x (subsetUpdate (S : Set B) U x) U := by
  rw [realizedColors_def, realizedColors_def]
  split_ifs with hsum
  · exact le_rfl
  · have hnum_nonneg : 0 ≤ ∑ b : B, verifiedGain F x b (U b) :=
      sum_verifiedGain_nonneg F x U
    have hden_pos : 0 < F x - F (subsetUpdate (S : Set B) U x) := sub_pos.mpr hS
    have hle : F x - F (subsetUpdate (S : Set B) U x) ≤
        F x - F (bestCombinationMerge F x U) :=
      sub_le_sub_left (bestCombinationMerge_le F x U S) (F x)
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hle

/-- Whenever at least one block has positive verified gain, `bestCombinationMerge` strictly
lowers the objective. -/
theorem bestCombinationMerge_lt_of_sum_verifiedGain_ne_zero [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) (hsum : (∑ b : B, verifiedGain F x b (U b)) ≠ 0) :
    F (bestCombinationMerge F x U) < F x := by
  have hex : ∃ b : B, verifiedGain F x b (U b) ≠ 0 := by
    by_contra h
    push Not at h
    exact hsum ((sum_verifiedGain_eq_zero_iff F x U).mpr h)
  obtain ⟨b₀, hb₀⟩ := hex
  have hpos : 0 < verifiedGain F x b₀ (U b₀) :=
    lt_of_le_of_ne (verifiedGain_nonneg F x b₀ (U b₀)) (Ne.symm hb₀)
  have hcond : condChange F x b₀ (U b₀) < 0 := (verifiedGain_pos_iff F x b₀ (U b₀)).mp hpos
  have hstep : F (subsetUpdate (({b₀} : Finset B) : Set B) U x) < F x := by
    rw [Finset.coe_singleton, subsetUpdate_singleton]
    rw [condChange_def] at hcond
    linarith
  exact (bestCombinationMerge_le F x U {b₀}).trans_lt hstep

/-- `realizedColors` of `bestCombinationMerge` is always strictly positive. -/
theorem realizedColors_bestCombinationMerge_pos [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) : 0 < realizedColors F x (bestCombinationMerge F x U) U := by
  by_cases hsum : (∑ b : B, verifiedGain F x b (U b)) = 0
  · exact realizedColors_pos (Or.inl hsum)
  · exact realizedColors_pos
      (Or.inr (bestCombinationMerge_lt_of_sum_verifiedGain_ne_zero F x U hsum))

end RealizedColors

/-! ### 2. Pairwise Interactions and Pairwise Expansion -/

section PairwiseExpansion

variable {B : Type*} {X : B → Type*}

/-- Pairwise interaction `ξ_{bb'}` of proposals `U b` and `U b'` at base `x`
(`eq:merge-interaction`). -/
noncomputable def pairwiseInteraction (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    (b b' : B) : ℝ :=
  F (subsetUpdate ({b, b'} : Set B) U x) - F x - condChange F x b (U b) -
    condChange F x b' (U b')

/-- Definitional expansion of `pairwiseInteraction`. -/
theorem pairwiseInteraction_def (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (b b' : B) :
    pairwiseInteraction F x U b b' =
      F (subsetUpdate ({b, b'} : Set B) U x) - F x - condChange F x b (U b) -
        condChange F x b' (U b') := by
  rfl

/-- `pairwiseInteraction` is symmetric in the two block arguments. -/
theorem pairwiseInteraction_comm (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (b b' : B) :
    pairwiseInteraction F x U b b' = pairwiseInteraction F x U b' b := by
  rw [pairwiseInteraction_def, pairwiseInteraction_def, Set.pair_comm b b']
  ring

/-- Self-interaction equals `-condChange F x b (U b)`. -/
theorem pairwiseInteraction_self (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (b : B) :
    pairwiseInteraction F x U b b = - condChange F x b (U b) := by
  rw [pairwiseInteraction_def, Set.pair_eq_singleton, subsetUpdate_singleton, condChange_def]
  ring

/-- Distinct blocks that are non-adjacent in `depGraph N` have zero pairwise interaction. -/
theorem pairwiseInteraction_eq_zero_of_not_adj {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (x U : ∀ b, X b) {b b' : B} (hne : b ≠ b')
    (hnadj : ¬ (depGraph N).Adj b b') : pairwiseInteraction F x U b b' = 0 := by
  classical
  let S : Finset B := {b, b'}
  have hS_coe : (S : Set B) = ({b, b'} : Set B) := by simp [S]
  have hS_indep : (depGraph N).IsIndepSet (S : Set B) := by
    intro u hu v hv huv hadj
    rw [hS_coe] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hnadj hadj
    · exact hnadj hadj.symm
    · exact huv rfl
  have hadd := sum_condChange_subset_of_indep hF hS_indep U x
  rw [hS_coe, Finset.sum_pair hne] at hadd
  rw [pairwiseInteraction_def, hadd]
  ring

/-- Symmetric lift of `pairwiseInteraction` to unordered pairs `Sym2 B`. -/
noncomputable def symPairInteraction (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    Sym2 B → ℝ :=
  Sym2.lift ⟨pairwiseInteraction F x U, pairwiseInteraction_comm F x U⟩

/-- Definitional expansion of `symPairInteraction`. -/
theorem symPairInteraction_def (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    symPairInteraction F x U =
      Sym2.lift ⟨pairwiseInteraction F x U, pairwiseInteraction_comm F x U⟩ := by
  rfl

/-- Evaluation of `symPairInteraction` on an unordered pair `s(b, b')`. -/
@[simp]
theorem symPairInteraction_mk (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (b b' : B) :
    symPairInteraction F x U s(b, b') = pairwiseInteraction F x U b b' := by
  rw [symPairInteraction_def]
  exact Sym2.lift_mk _ _ _

private lemma pairwiseInteraction_eq_zero_of_notMem (f : (∀ b, X b) → ℝ) (M : Set B)
    (hf : ∀ x y, (∀ b ∈ M, x b = y b) → f x = f y) (x U : ∀ b, X b) {b b' : B}
    (hmiss : b ∉ M ∨ b' ∉ M) :
    pairwiseInteraction f x U b b' = 0 := by
  rw [pairwiseInteraction_def]
  rcases hmiss with hb | hb'
  · have h1 : f (subsetUpdate ({b, b'} : Set B) U x) = f (blockUpdate x b' (U b')) := by
      refine hf _ _ fun c hcM ↦ ?_
      have hcb : c ≠ b := fun heq ↦ hb (by subst heq; exact hcM)
      by_cases hcb' : c = b'
      · subst hcb'
        rw [subsetUpdate_mem U x (Set.mem_insert_of_mem b rfl), blockUpdate_self]
      · rw [subsetUpdate_notMem U x, blockUpdate_of_ne x hcb']
        rintro (rfl | rfl)
        · exact hcb rfl
        · exact hcb' rfl
    have h2 : f (blockUpdate x b (U b)) = f x := by
      refine hf _ _ fun c hcM ↦ ?_
      exact blockUpdate_of_ne x (fun heq ↦ hb (by subst heq; exact hcM)) (U b)
    rw [h1, condChange_def, condChange_def, h2]
    ring
  · have h1 : f (subsetUpdate ({b, b'} : Set B) U x) = f (blockUpdate x b (U b)) := by
      refine hf _ _ fun c hcM ↦ ?_
      have hcb' : c ≠ b' := fun heq ↦ hb' (by subst heq; exact hcM)
      by_cases hcb : c = b
      · subst hcb
        rw [subsetUpdate_mem U x (Set.mem_insert_iff.mpr (Or.inl rfl)), blockUpdate_self]
      · rw [subsetUpdate_notMem U x, blockUpdate_of_ne x hcb]
        rintro (rfl | rfl)
        · exact hcb rfl
        · exact hcb' rfl
    have h2 : f (blockUpdate x b' (U b')) = f x := by
      refine hf _ _ fun c hcM ↦ ?_
      exact blockUpdate_of_ne x (fun heq ↦ hb' (by subst heq; exact hcM)) (U b')
    rw [h1, condChange_def, condChange_def, h2]
    ring

private lemma sum_condChange_add_pairwiseInteraction_single [DecidableEq B]
    (f : (∀ b, X b) → ℝ) (M : Set B) (hf : ∀ x y, (∀ b ∈ M, x b = y b) → f x = f y)
    (h2 : ∀ b₁ b₂ b₃, b₁ ∈ M → b₂ ∈ M → b₃ ∈ M → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (U x : ∀ b, X b) (S : Finset B) :
    f (subsetUpdate (S : Set B) U x) - f x =
      (∑ b ∈ S, condChange f x b (U b)) +
        ∑ p ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag), symPairInteraction f x U p := by
  classical
  let I : Finset B := S.filter (fun b ↦ b ∈ M)
  have hIS : I ⊆ S := Finset.filter_subset _ S
  have hIM : ∀ b ∈ I, b ∈ M := fun b hb ↦ (Finset.mem_filter.mp hb).2
  have hlhs : f (subsetUpdate (S : Set B) U x) = f (subsetUpdate (I : Set B) U x) := by
    refine hf _ _ fun b hbM ↦ ?_
    by_cases hbS : b ∈ S
    · have hbI : b ∈ I := Finset.mem_filter.mpr ⟨hbS, hbM⟩
      rw [subsetUpdate_mem U x hbS, subsetUpdate_mem U x hbI]
    · have hbI : b ∉ I := fun h ↦ hbS (hIS h)
      rw [subsetUpdate_notMem U x hbS, subsetUpdate_notMem U x hbI]
  have hsum1 : ∑ b ∈ S, condChange f x b (U b) = ∑ b ∈ I, condChange f x b (U b) := by
    refine (Finset.sum_subset hIS fun b hbS hbI ↦ ?_).symm
    have hbM : b ∉ M := fun h ↦ hbI (Finset.mem_filter.mpr ⟨hbS, h⟩)
    rw [condChange_def, hf (blockUpdate x b (U b)) x (fun c hcM ↦
      blockUpdate_of_ne x (fun heq ↦ hbM (by subst heq; exact hcM)) (U b)), sub_self]
  have hfilt_sub : I.sym2.filter (fun p ↦ ¬ p.IsDiag) ⊆
      S.sym2.filter (fun p ↦ ¬ p.IsDiag) :=
    Finset.filter_subset_filter _ (Finset.sym2_mono hIS)
  have hsum2 :
      ∑ p ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag), symPairInteraction f x U p =
        ∑ p ∈ I.sym2.filter (fun p ↦ ¬ p.IsDiag), symPairInteraction f x U p := by
    refine (Finset.sum_subset hfilt_sub fun p hpS hpI ↦ ?_).symm
    induction p with
    | h b b' =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
        not_and] at hpS hpI
      have hmiss : b ∉ M ∨ b' ∉ M := by
        by_contra hboth
        push Not at hboth
        exact hpI ⟨Finset.mem_filter.mpr ⟨hpS.1.1, hboth.1⟩,
          Finset.mem_filter.mpr ⟨hpS.1.2, hboth.2⟩⟩ hpS.2
      rw [symPairInteraction_mk]
      exact pairwiseInteraction_eq_zero_of_notMem f M hf x U hmiss
  rw [hlhs, hsum1, hsum2]
  rcases I.eq_empty_or_nonempty with hI | ⟨b₁, hb₁⟩
  · rw [hI]; simp
  · rcases (I.erase b₁).eq_empty_or_nonempty with hI1 | ⟨b₂, hb₂⟩
    · have hIeq : I = {b₁} := by
        ext b
        rw [Finset.mem_singleton]
        refine ⟨fun hb ↦ ?_, fun heq ↦ heq ▸ hb₁⟩
        by_contra hne
        have hmem : b ∈ I.erase b₁ := Finset.mem_erase.mpr ⟨hne, hb⟩
        rw [hI1] at hmem
        exact Finset.notMem_empty b hmem
      have hfilt_empty : I.sym2.filter (fun p ↦ ¬ p.IsDiag) = ∅ := by
        rw [hIeq, Finset.sym2_singleton]
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, not_not]
        rintro rfl
        exact Sym2.diag_isDiag b₁
      rw [hfilt_empty, hIeq]
      simp [subsetUpdate_singleton, condChange_def]
    · have hb₂_ne : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂).1
      have hb₂I : b₂ ∈ I := (Finset.mem_erase.mp hb₂).2
      have hIeq : I = {b₁, b₂} := by
        ext b
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hb ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ hb₁) (fun heq ↦ heq ▸ hb₂I)⟩
        rcases h2 b₁ b₂ b (hIM b₁ hb₁) (hIM b₂ hb₂I) (hIM b hb) with h12 | h13 | h23
        · exact (hb₂_ne h12.symm).elim
        · exact Or.inl h13.symm
        · exact Or.inr h23.symm
      have hfilt_pair : I.sym2.filter (fun p ↦ ¬ p.IsDiag) = {s(b₁, b₂)} := by
        ext p
        induction p with
        | h u v =>
          rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
            Finset.mem_singleton, Sym2.eq_iff, hIeq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, huv⟩
            · exact (huv rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (huv rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hb₂_ne.symm⟩
            · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hb₂_ne⟩
      rw [hfilt_pair, hIeq, Finset.coe_insert, Finset.coe_singleton,
        Finset.sum_pair hb₂_ne.symm, Finset.sum_singleton, symPairInteraction_mk,
        pairwiseInteraction_def]
      ring

/-- Pairwise expansion formula (`eq:pairwise-expansion`): when every factor depends on at most
two blocks, `F(x_{-S}, U_S) - F(x)` equals the sum of conditional changes on `S` plus the sum of
pairwise interactions over unordered distinct pairs in `S`. -/
theorem sum_condChange_add_pairwiseInteraction [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (U x : ∀ b, X b) (S : Finset B) :
    F (subsetUpdate (S : Set B) U x) - F x =
      (∑ b ∈ S, condChange F x b (U b)) +
        ∑ p ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag), symPairInteraction F x U p := by
  rw [isFactorDecomp_iff] at hF
  have hcond : ∀ b, condChange F x b (U b) = ∑ a, condChange (ℓ a) x b (U b) := by
    intro b
    simp_rw [condChange_def, hF.1, ← Finset.sum_sub_distrib]
  have hpair :
      ∀ p : Sym2 B, symPairInteraction F x U p = ∑ a, symPairInteraction (ℓ a) x U p := by
    intro p
    induction p with
    | h b b' =>
      simp only [symPairInteraction_mk, pairwiseInteraction_def, condChange_def, hF.1,
        ← Finset.sum_sub_distrib]
  rw [hF.1, hF.1, ← Finset.sum_sub_distrib]
  simp_rw [hcond, hpair, Finset.sum_comm (s := S),
    Finset.sum_comm (s := S.sym2.filter (fun p ↦ ¬ p.IsDiag)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact sum_condChange_add_pairwiseInteraction_single (ℓ a) (N a) (hF.2 a) (h2 a) U x S

/-- The unordered-pair interaction sum equals half the ordered off-diagonal double sum. -/
theorem sum_symPairInteraction_eq_half_sum_erase [DecidableEq B]
    (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (S : Finset B) :
    ∑ p ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag), symPairInteraction F x U p =
      (1 / 2 : ℝ) * ∑ b ∈ S, ∑ b' ∈ S.erase b, pairwiseInteraction F x U b b' := by
  have hoff :
      ∑ b ∈ S, ∑ b' ∈ S.erase b, pairwiseInteraction F x U b b' =
        ∑ z ∈ S.offDiag, pairwiseInteraction F x U z.1 z.2 := by
    have hsig :
        ∑ p ∈ S.sigma (fun b ↦ S.erase b), pairwiseInteraction F x U p.1 p.2 =
          ∑ b ∈ S, ∑ b' ∈ S.erase b, pairwiseInteraction F x U b b' :=
      (Finset.sum_sigma' (s := S) (t := fun b ↦ S.erase b)
        (f := fun b b' ↦ pairwiseInteraction F x U b b')).symm
    rw [← hsig]
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_erase] at hp
      exact Finset.mem_offDiag.mpr ⟨hp.1, hp.2.2, hp.2.1.symm⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rfl
    · intro z hz
      rw [Finset.mem_offDiag] at hz
      exact ⟨⟨z.1, z.2⟩, Finset.mem_sigma.mpr
        ⟨hz.1, Finset.mem_erase.mpr ⟨hz.2.2.symm, hz.2.1⟩⟩, rfl⟩
    · intro _ _; rfl
  have hfib :
      ∑ z ∈ S.offDiag, pairwiseInteraction F x U z.1 z.2 =
        ∑ p ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag), 2 * symPairInteraction F x U p := by
    let q : B × B → Sym2 B := fun z ↦ s(z.1, z.2)
    have hmap : ∀ z ∈ S.offDiag, q z ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag) := by
      intro z hz
      rw [Finset.mem_offDiag] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hz.1, hz.2.1⟩, ?_⟩
      rw [Sym2.mk_isDiag_iff]
      exact hz.2.2
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    induction p with
    | h u v =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at hp
      have huv : u ≠ v := hp.2
      have hfilt : S.offDiag.filter (fun z ↦ q z = s(u, v)) = {(u, v), (v, u)} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, q, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h1 | h2⟩
          · exact Or.inl (Prod.ext h1.1 h1.2)
          · exact Or.inr (Prod.ext h2.1 h2.2)
        · rintro (rfl | rfl)
          · exact ⟨⟨hp.1.1, hp.1.2, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hp.1.2, hp.1.1, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      have hne_pair : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.ext_iff.mp h).1
      rw [hfilt, Finset.sum_pair hne_pair, symPairInteraction_mk,
        pairwiseInteraction_comm F x U v u]
      ring
  rw [hoff, hfib, ← Finset.mul_sum]
  ring

/-- Ordered double-sum version of the pairwise expansion formula (`eq:pairwise-expansion`). -/
theorem sum_condChange_add_half_sum_pairwiseInteraction [DecidableEq B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (U x : ∀ b, X b) (S : Finset B) :
    F (subsetUpdate (S : Set B) U x) - F x =
      (∑ b ∈ S, condChange F x b (U b)) +
        (1 / 2 : ℝ) * ∑ b ∈ S, ∑ b' ∈ S.erase b, pairwiseInteraction F x U b b' := by
  rw [sum_condChange_add_pairwiseInteraction hF h2 U x S,
    sum_symPairInteraction_eq_half_sum_erase]

end PairwiseExpansion

/-! ### 3. Conflict Graph, Effective Colors, and Proposition 4 -/

section ConflictGraphAndEffectiveColors

variable {B : Type*} {X : B → Type*}

/-- Set `I^k` of strictly improving blocks (`0 < verifiedGain F x b (U b)`). -/
noncomputable def improvingBlocks [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) : Finset B :=
  @Finset.filter B (fun b ↦ 0 < verifiedGain F x b (U b)) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `improvingBlocks`. -/
theorem improvingBlocks_def [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    improvingBlocks F x U =
      @Finset.filter B (fun b ↦ 0 < verifiedGain F x b (U b))
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `improvingBlocks`. -/
@[simp]
theorem mem_improvingBlocks [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (b : B) :
    b ∈ improvingBlocks F x U ↔ 0 < verifiedGain F x b (U b) := by
  classical
  rw [improvingBlocks_def, @Finset.mem_filter]
  simp

/-- Summing `verifiedGain` over all blocks equals summing over `improvingBlocks`. -/
theorem sum_verifiedGain_eq_sum_improvingBlocks [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) =
      ∑ b ∈ improvingBlocks F x U, verifiedGain F x b (U b) := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
  rw [mem_improvingBlocks] at hb
  exact le_antisymm (not_lt.mp hb) (verifiedGain_nonneg F x b (U b))

/-- `improvingBlocks` is empty iff the sum of verified gains vanishes. -/
theorem improvingBlocks_eq_empty_iff [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    improvingBlocks F x U = ∅ ↔ (∑ b : B, verifiedGain F x b (U b)) = 0 := by
  rw [sum_verifiedGain_eq_zero_iff]
  constructor
  · intro h b
    have hb : b ∉ improvingBlocks F x U := by rw [h]; exact Finset.notMem_empty b
    rw [mem_improvingBlocks] at hb
    exact le_antisymm (not_lt.mp hb) (verifiedGain_nonneg F x b (U b))
  · intro h
    ext b
    simp [h b]

/-- Conflict graph joining distinct improving blocks with strictly positive pairwise interaction
(`ξ_{bb'} > 0`). -/
def conflictGraph (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) : SimpleGraph B where
  Adj b b' :=
    b ≠ b' ∧ 0 < verifiedGain F x b (U b) ∧ 0 < verifiedGain F x b' (U b') ∧
      0 < pairwiseInteraction F x U b b'
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.2.1, h.2.1, by rw [pairwiseInteraction_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `conflictGraph`. -/
@[simp]
theorem conflictGraph_adj (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (b b' : B) :
    (conflictGraph F x U).Adj b b' ↔
      b ≠ b' ∧ 0 < verifiedGain F x b (U b) ∧ 0 < verifiedGain F x b' (U b') ∧
        0 < pairwiseInteraction F x U b b' := by
  rfl

/-- Every realized conflict edge is an edge of the dependency graph `depGraph N`. -/
theorem conflictGraph_le_depGraph {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} (hF : IsFactorDecomp F N ℓ)
    (x U : ∀ b, X b) : conflictGraph F x U ≤ depGraph N := by
  intro b b' hadj
  rw [conflictGraph_adj] at hadj
  by_contra hnadj
  have hzero := pairwiseInteraction_eq_zero_of_not_adj hF x U hadj.1 hnadj
  linarith [hadj.2.2.2]

/-- A subset `S` of blocks is conflict-free if every block in `S` is strictly improving and no
two blocks in `S` conflict. -/
def IsConflictFree (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (S : Finset B) : Prop :=
  (∀ b ∈ S, 0 < verifiedGain F x b (U b)) ∧ (conflictGraph F x U).IsIndepSet (S : Set B)

/-- Definitional expansion of `IsConflictFree`. -/
theorem isConflictFree_def (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (S : Finset B) :
    IsConflictFree F x U S =
      ((∀ b ∈ S, 0 < verifiedGain F x b (U b)) ∧
        (conflictGraph F x U).IsIndepSet (S : Set B)) := by
  rfl

/-- Characterization of `IsConflictFree`. -/
theorem isConflictFree_iff (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) (S : Finset B) :
    IsConflictFree F x U S ↔
      (∀ b ∈ S, 0 < verifiedGain F x b (U b)) ∧
        (conflictGraph F x U).IsIndepSet (S : Set B) := by
  rfl

/-- Distinct blocks in a conflict-free set have nonpositive pairwise interaction. -/
theorem pairwiseInteraction_nonpos_of_isConflictFree {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    {S : Finset B} (hS : IsConflictFree F x U S) {b b' : B} (hb : b ∈ S) (hb' : b' ∈ S)
    (hne : b ≠ b') : pairwiseInteraction F x U b b' ≤ 0 := by
  rw [isConflictFree_iff] at hS
  by_contra hpos
  push Not at hpos
  have hadj : (conflictGraph F x U).Adj b b' :=
    (conflictGraph_adj F x U b b').mpr ⟨hne, hS.1 b hb, hS.1 b' hb', hpos⟩
  exact hS.2 hb hb' hne hadj

/-- Induced conflict graph on the improving blocks `I^k`. -/
noncomputable def conflictGraphInd [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    SimpleGraph {b : B // b ∈ improvingBlocks F x U} :=
  (conflictGraph F x U).induce (improvingBlocks F x U : Set B)

/-- Definitional expansion of `conflictGraphInd`. -/
theorem conflictGraphInd_def [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    conflictGraphInd F x U = (conflictGraph F x U).induce (improvingBlocks F x U : Set B) := by
  rfl

/-- Adjacency characterization for `conflictGraphInd`. -/
theorem conflictGraphInd_adj [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    (u v : {b : B // b ∈ improvingBlocks F x U}) :
    (conflictGraphInd F x U).Adj u v ↔ (conflictGraph F x U).Adj u.1 v.1 := by
  rw [conflictGraphInd_def]
  rfl

/-- Effective number of colors `κ_k`: minimum number of conflict-free sets covering `I^k`
(defaulting to `1` when `I^k = ∅`). -/
noncomputable def effectiveColors [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) : ℕ :=
  if (improvingBlocks F x U).Nonempty then
    sInf {k : ℕ | 0 < k ∧ (conflictGraphInd F x U).Colorable k}
  else 1

/-- Definitional expansion of `effectiveColors`. -/
theorem effectiveColors_def [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    effectiveColors F x U =
      if (improvingBlocks F x U).Nonempty then
        sInf {k : ℕ | 0 < k ∧ (conflictGraphInd F x U).Colorable k}
      else 1 := by
  rfl

private lemma colorable_card_improvingBlocks [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) :
    (conflictGraphInd F x U).Colorable (improvingBlocks F x U).card := by
  let e : {b : B // b ∈ improvingBlocks F x U} ≃ Fin (improvingBlocks F x U).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (improvingBlocks F x U))
  exact ⟨SimpleGraph.Coloring.mk e fun hadj heq ↦ hadj.ne (e.injective heq)⟩

/-- When no block is strictly improving, `effectiveColors` defaults to `1`. -/
theorem effectiveColors_eq_one_of_eq_empty [Fintype B] {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    (hemp : improvingBlocks F x U = ∅) : effectiveColors F x U = 1 := by
  rw [effectiveColors_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (hemp ▸ h) Finset.not_nonempty_empty

/-- `effectiveColors` is always at least `1`. -/
theorem effectiveColors_pos [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    1 ≤ effectiveColors F x U := by
  rw [effectiveColors_def]
  split_ifs with hne
  · have hmem : (improvingBlocks F x U).card ∈
        {k : ℕ | 0 < k ∧ (conflictGraphInd F x U).Colorable k} :=
      ⟨Finset.card_pos.mpr hne, colorable_card_improvingBlocks F x U⟩
    exact (Nat.sInf_mem ⟨_, hmem⟩).1
  · exact le_rfl

/-- When `I^k` is nonempty, `conflictGraphInd` is `(effectiveColors F x U)`-colorable. -/
theorem colorable_effectiveColors [Fintype B] {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    (hne : (improvingBlocks F x U).Nonempty) :
    (conflictGraphInd F x U).Colorable (effectiveColors F x U) := by
  rw [effectiveColors_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
  have hmem : (improvingBlocks F x U).card ∈
      {k : ℕ | 0 < k ∧ (conflictGraphInd F x U).Colorable k} :=
    ⟨Finset.card_pos.mpr hne, colorable_card_improvingBlocks F x U⟩
  exact (Nat.sInf_mem ⟨_, hmem⟩).2

/-- When `I^k` is nonempty, `improvingBlocks F x U` admits a partition into
`effectiveColors F x U` disjoint conflict-free sets whose gains sum to `∑ b, g_b`. -/
theorem exists_partition_effectiveColors [Fintype B] {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    (hne : (improvingBlocks F x U).Nonempty) :
    ∃ P : Fin (effectiveColors F x U) → Finset B,
      (∀ j, IsConflictFree F x U (P j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      (∀ b, b ∈ improvingBlocks F x U ↔ ∃ j, b ∈ P j) ∧
      (∑ j, ∑ b ∈ P j, verifiedGain F x b (U b) = ∑ b : B, verifiedGain F x b (U b)) := by
  classical
  obtain ⟨χ⟩ := colorable_effectiveColors hne
  let tag : B → Fin (effectiveColors F x U) := fun b ↦
    if hb : b ∈ improvingBlocks F x U then χ ⟨b, hb⟩ else ⟨0, effectiveColors_pos F x U⟩
  let P : Fin (effectiveColors F x U) → Finset B := fun j ↦
    (improvingBlocks F x U).filter fun b ↦ tag b = j
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [isConflictFree_iff]
    refine ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne_b hadj ↦ ?_⟩
    · exact (mem_improvingBlocks F x U b).mp (Finset.mem_filter.mp hb).1
    · obtain ⟨hb₁I, htag₁⟩ := Finset.mem_filter.mp hb₁
      obtain ⟨hb₂I, htag₂⟩ := Finset.mem_filter.mp hb₂
      have hcol₁ : χ ⟨b₁, hb₁I⟩ = j := by
        dsimp only [tag] at htag₁
        split_ifs at htag₁
        exact htag₁
      have hcol₂ : χ ⟨b₂, hb₂I⟩ = j := by
        dsimp only [tag] at htag₂
        split_ifs at htag₂
        exact htag₂
      have hadjInd : (conflictGraphInd F x U).Adj ⟨b₁, hb₁I⟩ ⟨b₂, hb₂I⟩ :=
        (conflictGraphInd_adj F x U ⟨b₁, hb₁I⟩ ⟨b₂, hb₂I⟩).mpr hadj
      exact χ.valid hadjInd (hcol₁.trans hcol₂.symm)
  · intro j₁ j₂ hj
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    exact hj ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
  · intro b
    constructor
    · intro hb
      exact ⟨tag b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
    · rintro ⟨j, hb⟩
      exact (Finset.mem_filter.mp hb).1
  · calc ∑ j, ∑ b ∈ P j, verifiedGain F x b (U b)
        = ∑ b ∈ improvingBlocks F x U, verifiedGain F x b (U b) :=
            Finset.sum_fiberwise (improvingBlocks F x U) tag (fun b ↦ verifiedGain F x b (U b))
      _ = ∑ b : B, verifiedGain F x b (U b) :=
            (sum_verifiedGain_eq_sum_improvingBlocks F x U).symm

/-- Any positive-color coloring of `conflictGraphInd` upper-bounds `effectiveColors`. -/
theorem effectiveColors_le_of_colorable [Fintype B] {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    {k : ℕ} (hk : 0 < k) (hcol : (conflictGraphInd F x U).Colorable k) :
    effectiveColors F x U ≤ k := by
  rw [effectiveColors_def]
  split_ifs
  · exact Nat.sInf_le ⟨hk, hcol⟩
  · exact hk

/-- When `I^k` is nonempty, `effectiveColors F x U ≤ (improvingBlocks F x U).card`. -/
theorem effectiveColors_le_card [Fintype B] {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b}
    (hne : (improvingBlocks F x U).Nonempty) :
    effectiveColors F x U ≤ (improvingBlocks F x U).card :=
  effectiveColors_le_of_colorable (Finset.card_pos.mpr hne) (colorable_card_improvingBlocks F x U)

/-- `effectiveColors` never exceeds the number of colors `κ` of a proper dependency-graph
coloring (`κ_k ≤ κ`). -/
theorem effectiveColors_le_colors [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    effectiveColors F x U ≤ κ := by
  have hκ : 0 < κ := Fin.pos (χ (Classical.arbitrary B))
  let hInd : conflictGraphInd F x U →g depGraph N :=
    (SimpleGraph.Hom.ofLE (conflictGraph_le_depGraph hF x U)).comp
      (SimpleGraph.Embedding.induce (improvingBlocks F x U : Set B)).toHom
  exact effectiveColors_le_of_colorable hκ ⟨χ.comp hInd⟩

/-- If every improving block conflicts with at most `d` other improving blocks, then
`effectiveColors F x U ≤ d + 1`. -/
theorem effectiveColors_le_of_degree_le [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b)
    {d : ℕ} [DecidableRel (conflictGraph F x U).Adj]
    (hd : ∀ b ∈ improvingBlocks F x U,
      ((improvingBlocks F x U).filter ((conflictGraph F x U).Adj b)).card ≤ d) :
    effectiveColors F x U ≤ d + 1 := by
  have hdeg : (conflictGraphInd F x U).IsSubgraphDegenerate d := by
    intro S _ ⟨u, huS⟩
    refine ⟨u, huS, ?_⟩
    have hsub : Subtype.val '' {w ∈ S | (conflictGraphInd F x U).Adj u w} ⊆
        (((improvingBlocks F x U).filter ((conflictGraph F x U).Adj u.1)) : Set B) := by
      rintro _ ⟨w, ⟨_, hadj⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨w.2, (conflictGraphInd_adj F x U u w).mp hadj⟩
    calc {w ∈ S | (conflictGraphInd F x U).Adj u w}.ncard
        = (Subtype.val '' {w ∈ S | (conflictGraphInd F x U).Adj u w}).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (((improvingBlocks F x U).filter ((conflictGraph F x U).Adj u.1)) : Set B).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((improvingBlocks F x U).filter ((conflictGraph F x U).Adj u.1)).card :=
            Set.ncard_coe_finset _
      _ ≤ d := hd u.1 u.2
  exact effectiveColors_le_of_colorable (Nat.succ_pos d) hdeg.colorable_of_finite

/-- `effectiveColors` is at most `(conflictGraphInd F x U).maxDegree + 1`. -/
theorem effectiveColors_le_maxDegree_add_one [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) [DecidableRel (conflictGraphInd F x U).Adj] :
    effectiveColors F x U ≤ (conflictGraphInd F x U).maxDegree + 1 :=
  effectiveColors_le_of_colorable (Nat.succ_pos _)
    (SimpleGraph.isSubgraphDegenerate_maxDegree (conflictGraphInd F x U)).colorable_of_finite

/-- Every conflict-free subset `S` captures at least the sum of its verified gains
(`eq:realized-merge`). -/
theorem merge_gain_ge_of_conflictFree {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    {x U : ∀ b, X b} {S : Finset B} (hS : IsConflictFree F x U S) :
    ∑ b ∈ S, verifiedGain F x b (U b) ≤ F x - F (subsetUpdate (S : Set B) U x) := by
  classical
  have hexp := sum_condChange_add_pairwiseInteraction hF h2 U x S
  have hcond : ∑ b ∈ S, condChange F x b (U b) = - ∑ b ∈ S, verifiedGain F x b (U b) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [condChange_eq_neg_verifiedGain_of_pos (((isConflictFree_iff F x U S).mp hS).1 b hb)]
  have hpair_nonpos :
      ∑ p ∈ S.sym2.filter (fun p ↦ ¬ p.IsDiag), symPairInteraction F x U p ≤ 0 := by
    refine Finset.sum_nonpos fun p hp ↦ ?_
    induction p with
    | h b b' =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at hp
      rw [symPairInteraction_mk]
      exact pairwiseInteraction_nonpos_of_isConflictFree hS hp.1.1 hp.1.2 hp.2
  linarith

/-- Proposition 4 (`prop:realized-conflicts`): `bestCombinationMerge` retains at least a
`1 / κ_k` fraction of the total verified gain. -/
theorem bestCombinationMerge_gain_ge_effective [Fintype B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) / (effectiveColors F x U : ℝ) ≤
      F x - F (bestCombinationMerge F x U) := by
  by_cases hne : (improvingBlocks F x U).Nonempty
  · obtain ⟨P, hcf, _, _, hsum⟩ := exists_partition_effectiveColors hne
    have hκ_pos : (0 : ℝ) < (effectiveColors F x U : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (effectiveColors_pos F x U))
    rw [div_le_iff₀ hκ_pos, ← hsum]
    calc ∑ j : Fin (effectiveColors F x U), ∑ b ∈ P j, verifiedGain F x b (U b)
        ≤ ∑ j : Fin (effectiveColors F x U), (F x - F (subsetUpdate (P j : Set B) U x)) :=
          Finset.sum_le_sum fun j _ ↦ merge_gain_ge_of_conflictFree hF h2 (hcf j)
      _ ≤ ∑ _j : Fin (effectiveColors F x U), (F x - F (bestCombinationMerge F x U)) :=
          Finset.sum_le_sum fun j _ ↦ sub_le_sub_left (bestCombinationMerge_le F x U (P j)) (F x)
      _ = (F x - F (bestCombinationMerge F x U)) * (effectiveColors F x U : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · have hemp : improvingBlocks F x U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : (∑ b : B, verifiedGain F x b (U b)) = 0 :=
      (improvingBlocks_eq_empty_iff F x U).mp hemp
    rw [hzero, zero_div]
    exact sub_nonneg.mpr (bestCombinationMerge_loss_le F x U)

/-- Proposition 4 (`prop:realized-conflicts`): `κ^*_k ≤ κ_k`. -/
theorem realizedColors_bestCombinationMerge_le_effectiveColors [Fintype B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (x U : ∀ b, X b) :
    realizedColors F x (bestCombinationMerge F x U) U ≤ (effectiveColors F x U : ℝ) := by
  have hκ : (1 : ℝ) ≤ (effectiveColors F x U : ℝ) := by
    exact_mod_cast effectiveColors_pos F x U
  exact realizedColors_le_of_div_le hκ (bestCombinationMerge_gain_ge_effective hF h2 x U)

/-- Full ordering `κ^*_k ≤ κ_k ≤ κ` between realized, effective, and dependency-graph colors. -/
theorem realizedColors_bestCombinationMerge_le_effectiveColors_le_colors [Fintype B] [Nonempty B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    {κ : ℕ} (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    realizedColors F x (bestCombinationMerge F x U) U ≤ (effectiveColors F x U : ℝ) ∧
      effectiveColors F x U ≤ κ :=
  ⟨realizedColors_bestCombinationMerge_le_effectiveColors hF h2 x U,
    effectiveColors_le_colors hF χ x U⟩

end ConflictGraphAndEffectiveColors

/-! ### 4. Greedy Conflict-Free Merging and Trap Invariance -/

section GreedyConflictsAndTrapInvariance

variable {B : Type*} {X : B → Type*}

/-- Greedy conflict-free block set extracted via Sakai–Togasaki–Yamazaki's GWMIN rule on the
conflict graph restricted to improving blocks (`app:routing-merge-theory`). -/
noncomputable def greedyConflictSet [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) : Finset B :=
  SimpleGraph.greedyWeightedIndepOn (conflictGraph F x U)
    (fun b ↦ verifiedGain F x b (U b)) (improvingBlocks F x U)

/-- Definitional expansion of `greedyConflictSet`. -/
theorem greedyConflictSet_def [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    greedyConflictSet F x U =
      SimpleGraph.greedyWeightedIndepOn (conflictGraph F x U)
        (fun b ↦ verifiedGain F x b (U b)) (improvingBlocks F x U) := by
  rfl

/-- Every block selected by `greedyConflictSet` is strictly improving. -/
theorem greedyConflictSet_subset_improvingBlocks [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) : greedyConflictSet F x U ⊆ improvingBlocks F x U := by
  rw [greedyConflictSet_def]
  exact SimpleGraph.greedyWeightedIndepOn_subset _ _ _

/-- `greedyConflictSet` is conflict-free. -/
theorem greedyConflictSet_conflictFree [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    IsConflictFree F x U (greedyConflictSet F x U) := by
  rw [isConflictFree_iff, greedyConflictSet_def]
  refine ⟨fun b hb ↦ ?_, SimpleGraph.isIndepSet_greedyWeightedIndepOn _ _ _⟩
  exact (mem_improvingBlocks F x U b).mp
    (SimpleGraph.greedyWeightedIndepOn_subset _ _ _ hb)

/-- Solution produced by the greedy conflict-free merge rule (`app:routing-merge-theory`). -/
noncomputable def greedyConflictMerge [Fintype B] (F : (∀ b, X b) → ℝ)
    (x U : ∀ b, X b) : ∀ b, X b :=
  subsetUpdate (greedyConflictSet F x U : Set B) U x

/-- Definitional expansion of `greedyConflictMerge`. -/
theorem greedyConflictMerge_def [Fintype B] (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    greedyConflictMerge F x U = subsetUpdate (greedyConflictSet F x U : Set B) U x := by
  rfl

/-- Hybrid merge taking the better of `greedyConflictMerge` and `bestColorMerge`
(`app:routing-merge-theory`). -/
noncomputable def bestOfGreedyAndColorMerge [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) : ∀ b, X b :=
  if F (greedyConflictMerge F x U) ≤ F (bestColorMerge F χ x U) then
    greedyConflictMerge F x U
  else
    bestColorMerge F χ x U

/-- Definitional expansion of `bestOfGreedyAndColorMerge`. -/
theorem bestOfGreedyAndColorMerge_def [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    bestOfGreedyAndColorMerge F χ x U =
      if F (greedyConflictMerge F x U) ≤ F (bestColorMerge F χ x U) then
        greedyConflictMerge F x U
      else
        bestColorMerge F χ x U := by
  rfl

/-- `bestOfGreedyAndColorMerge` achieves loss at most that of `greedyConflictMerge`. -/
theorem bestOfGreedyAndColorMerge_le_greedyConflictMerge [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    F (bestOfGreedyAndColorMerge F χ x U) ≤ F (greedyConflictMerge F x U) := by
  rw [bestOfGreedyAndColorMerge_def]
  split_ifs with h
  · exact le_rfl
  · exact le_of_lt (not_le.mp h)

/-- `bestOfGreedyAndColorMerge` achieves loss at most that of `bestColorMerge`. -/
theorem bestOfGreedyAndColorMerge_le_bestColorMerge [Fintype B] [Nonempty B] {A : Type*}
    {N : A → Set B} {κ : ℕ} (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ))
    (x U : ∀ b, X b) :
    F (bestOfGreedyAndColorMerge F χ x U) ≤ F (bestColorMerge F χ x U) := by
  rw [bestOfGreedyAndColorMerge_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- `bestOfGreedyAndColorMerge` never increases the global loss. -/
theorem bestOfGreedyAndColorMerge_loss_le [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    F (bestOfGreedyAndColorMerge F χ x U) ≤ F x :=
  (bestOfGreedyAndColorMerge_le_bestColorMerge F χ x U).trans (bestColorMerge_loss_le hF χ x U)

/-- `bestOfGreedyAndColorMerge` retains at least a `1 / κ` fraction of the total verified gain. -/
theorem bestOfGreedyAndColorMerge_gain_ge_avg [Fintype B] [Nonempty B] {A : Type*} [Fintype A]
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) / (κ : ℝ) ≤
      F x - F (bestOfGreedyAndColorMerge F χ x U) := by
  have h1 := bestColorMerge_gain_ge_avg hF χ x U
  have h2 := bestOfGreedyAndColorMerge_le_bestColorMerge F χ x U
  linarith

/-- Degree-weighted GWMIN lower bound for the greedy conflict-free merge
(`app:routing-merge-theory`): under pairwise factors,
`∑ b ∈ I^k, g_b / (1 + deg_k(b)) ≤ F(x) - F(x_{-G}, U_G)`. -/
theorem greedyConflictMerge_gain_ge [Fintype B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (x U : ∀ b, X b) [DecidableRel (conflictGraph F x U).Adj] :
    ∑ b ∈ improvingBlocks F x U,
        verifiedGain F x b (U b) /
          (1 + ((improvingBlocks F x U).filter ((conflictGraph F x U).Adj b)).card : ℝ) ≤
      F x - F (subsetUpdate (greedyConflictSet F x U : Set B) U x) := by
  have hgw := SimpleGraph.sum_div_one_add_indeg_le_greedyWeightedIndepOn (conflictGraph F x U)
    (w := fun b ↦ verifiedGain F x b (U b)) (S := improvingBlocks F x U)
    (fun b _ ↦ verifiedGain_nonneg F x b (U b))
  have hmg := merge_gain_ge_of_conflictFree hF h2 (greedyConflictSet_conflictFree F x U)
  rw [← greedyConflictSet_def] at hgw
  exact hgw.trans hmg

/-- Degree-bounded greedy conflict-free merge guarantee (`app:routing-merge-theory`). -/
theorem greedyConflictMerge_gain_ge_of_degree_le [Fintype B] {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (x U : ∀ b, X b) [DecidableRel (conflictGraph F x U).Adj] {d : ℕ}
    (hd : ∀ b ∈ improvingBlocks F x U,
      ((improvingBlocks F x U).filter ((conflictGraph F x U).Adj b)).card ≤ d) :
    (∑ b : B, verifiedGain F x b (U b)) / (1 + (d : ℝ)) ≤
      F x - F (subsetUpdate (greedyConflictSet F x U : Set B) U x) := by
  have hgw := SimpleGraph.sum_div_one_add_degree_le_of_degree_le (conflictGraph F x U)
    (w := fun b ↦ verifiedGain F x b (U b)) (S := improvingBlocks F x U) hd
    (fun b _ ↦ verifiedGain_nonneg F x b (U b))
  have hmg := merge_gain_ge_of_conflictFree hF h2 (greedyConflictSet_conflictFree F x U)
  rw [← greedyConflictSet_def] at hgw
  rw [sum_verifiedGain_eq_sum_improvingBlocks]
  exact hgw.trans hmg

/-- Under pairwise factors and conflict degree at most `d` on `I^k`, `bestOfGreedyAndColorMerge`
retains at least `(∑ b, g_b) / (1 + d)` (`app:routing-merge-theory`). -/
theorem greedyConflictMerge_gain_ge_of_maxDegree_le [Fintype B] [Nonempty B] {A : Type*}
    [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    [DecidableRel (conflictGraph F x U).Adj] {d : ℕ}
    (hd : ∀ b ∈ improvingBlocks F x U,
      ((improvingBlocks F x U).filter ((conflictGraph F x U).Adj b)).card ≤ d) :
    (∑ b : B, verifiedGain F x b (U b)) / (1 + (d : ℝ)) ≤
      F x - F (bestOfGreedyAndColorMerge F χ x U) := by
  have h1 := greedyConflictMerge_gain_ge_of_degree_le hF h2 x U hd
  have h2_le := bestOfGreedyAndColorMerge_le_greedyConflictMerge F χ x U
  rw [greedyConflictMerge_def] at h2_le
  linarith

/-- `bestOfGreedyAndColorMerge` has realized number of colors at most `κ`. -/
theorem realizedColors_bestOfGreedyAndColorMerge_le [Fintype B] [Nonempty B] {A : Type*}
    [Fintype A] {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} {F : (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    realizedColors F x (bestOfGreedyAndColorMerge F χ x U) U ≤ (κ : ℝ) := by
  have hκ : 1 ≤ (κ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.pos (χ (Classical.arbitrary B)))
  exact realizedColors_le_of_div_le hκ (bestOfGreedyAndColorMerge_gain_ge_avg hF χ x U)

/-- Under pairwise factors and conflict degree at most `d`, `bestOfGreedyAndColorMerge` achieves
`κ^*_k ≤ d + 1`. -/
theorem realizedColors_bestOfGreedyAndColorMerge_le_of_maxDegree_le [Fintype B] [Nonempty B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    {κ : ℕ} (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    [DecidableRel (conflictGraph F x U).Adj] {d : ℕ}
    (hd : ∀ b ∈ improvingBlocks F x U,
      ((improvingBlocks F x U).filter ((conflictGraph F x U).Adj b)).card ≤ d) :
    realizedColors F x (bestOfGreedyAndColorMerge F χ x U) U ≤ (d : ℝ) + 1 := by
  have hd1 : (1 : ℝ) ≤ 1 + (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hle := realizedColors_le_of_div_le hd1
    (greedyConflictMerge_gain_ge_of_maxDegree_le hF h2 χ x U hd)
  linarith

/-- At a single-block trap (`∀ b, D_b(x) = 0`), no block has positive verified gain, so
`improvingBlocks`, `bestColorMerge`, `greedyConflictMerge`, and `bestOfGreedyAndColorMerge` all
leave `x` unchanged. -/
theorem trap_invariance_of_bestBlockDecrease_eq_zero [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    (hD : ∀ b, bestBlockDecrease F x b = 0) :
    (∀ b, verifiedGain F x b (U b) = 0) ∧
      improvingBlocks F x U = ∅ ∧
      bestColorMerge F χ x U = x ∧
      greedyConflictSet F x U = ∅ ∧
      greedyConflictMerge F x U = x ∧
      bestOfGreedyAndColorMerge F χ x U = x ∧
      gap F (bestColorMerge F χ x U) = gap F x := by
  have hgain : ∀ b, verifiedGain F x b (U b) = 0 := fun b ↦ by
    rw [verifiedGain_eq_zero_iff]
    have hle := neg_condChange_le_bestBlockDecrease F x b (U b)
    rw [hD b] at hle
    linarith
  have himp : improvingBlocks F x U = ∅ := by
    rw [improvingBlocks_eq_empty_iff, sum_verifiedGain_eq_zero_iff]
    exact hgain
  have hbcset : bestColorSet F χ x U = ∅ := by
    ext b
    simp [mem_bestColorSet, hgain b]
  have hbc : bestColorMerge F χ x U = x := by
    rw [bestColorMerge_def, hbcset, Finset.coe_empty, subsetUpdate_empty]
  have hgset : greedyConflictSet F x U = ∅ := by
    have hsub := greedyConflictSet_subset_improvingBlocks F x U
    rw [himp] at hsub
    exact Finset.subset_empty.mp hsub
  have hg : greedyConflictMerge F x U = x := by
    rw [greedyConflictMerge_def, hgset, Finset.coe_empty, subsetUpdate_empty]
  have hbest : bestOfGreedyAndColorMerge F χ x U = x := by
    rw [bestOfGreedyAndColorMerge_def, hg, hbc]
    split_ifs <;> rfl
  exact ⟨hgain, himp, hbc, hgset, hg, hbest, by rw [hbc]⟩

/-- Trap invariance (`sec:main-combination`, `app:routing-merge-theory`): at a single-block trap
`∀ b, D_b(x) = 0` with exact corrections, if agents only return proposals with strictly negative
corrected surrogate change or else keep `x b`, then every agent returns `x b` and all merge rules
leave `x` and `gap F x` unchanged. -/
theorem trap_invariance_under_merge [Fintype B] [Nonempty B] [∀ b, Finite (X b)]
    {A : Type*} {N : A → Set B} {κ : ℕ}
    (F : (∀ b, X b) → ℝ) (L : ∀ b, X b → ℝ) (Rhat : ∀ b, X b → (∀ b', X b') → ℝ)
    (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b)
    (hD : ∀ b, bestBlockDecrease F x b = 0)
    (hcorr : ∀ b u, Rhat b u x = exactCorrection F L b u x)
    (hprop : ∀ b, surrogateChange L Rhat b (U b) x < 0 ∨ U b = x b) :
    U = x ∧
      improvingBlocks F x U = ∅ ∧
      bestColorMerge F χ x U = x ∧
      bestCombinationMerge F x U = x ∧
      greedyCombinationMerge F χ x U = x ∧
      F (bestCombinationMerge F x U) = F x ∧
      gap F (bestColorMerge F χ x U) = gap F x ∧
      gap F (bestCombinationMerge F x U) = gap F x := by
  have hUx : ∀ b, U b = x b := fun b ↦ by
    rcases hprop b with hlt | heq
    · have hsurr : surrogateChange L Rhat b (U b) x = condChange F x b (U b) := by
        rw [surrogateChange_eq_condChange_add F L Rhat b (U b) x, hcorr b (U b), sub_self,
          add_zero]
      have hnonneg : 0 ≤ condChange F x b (U b) := by
        have hle := neg_condChange_le_bestBlockDecrease F x b (U b)
        rw [hD b] at hle
        linarith
      linarith
    · exact heq
  have hsub_eq : ∀ S : Set B, subsetUpdate S U x = x := fun S ↦ by
    ext b
    by_cases hb : b ∈ S
    · rw [subsetUpdate_mem U x hb, hUx b]
    · rw [subsetUpdate_notMem U x hb]
  have htrap := trap_invariance_of_bestBlockDecrease_eq_zero F χ x U hD
  have hcomb : bestCombinationMerge F x U = x := by
    rw [bestCombinationMerge_def]
    exact hsub_eq _
  have hgcomb : greedyCombinationMerge F χ x U = x := by
    rw [greedyCombinationMerge_def]
    exact hsub_eq _
  refine ⟨funext hUx, htrap.2.1, htrap.2.2.1, hcomb, hgcomb, by rw [hcomb],
    htrap.2.2.2.2.2.2, by rw [hcomb]⟩

end GreedyConflictsAndTrapInvariance

/-! ### 5. Convergence Rates with Effective Colors and Greedy Conflict Merging -/

section ConflictConvergenceRates

open MeasureTheory

/-- Expected-gap convergence for `bestCombinationMerge` under pairwise factors when
`effectiveColors ≤ κbar` (`cor:realized-rate`, `prop:realized-conflicts`). -/
theorem expected_gap_rate_of_effectiveColors_le {Ω B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [IsProbabilityMeasure ℙ] (ℋ : Filtration ℕ mΩ) {A : Type*} [Fintype A]
    {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H : ℕ} {μ κbar : ℝ} {K : ℕ}
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧
      Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K, TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) δStar δU)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω)) (hκbar : 1 ≤ κbar)
    (heff : ∀ k < K, ∀ᵐ ω ∂ℙ, (effectiveColors F (x k ω) (U k ω) : ℝ) ≤ κbar)
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ, x (k + 1) ω = bestCombinationMerge F (x k ω) (U k ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤
      (1 - μ * minLocalRate ρ H / κbar) ^ K * ∫ ω, gap F (x 0 ω) ∂ℙ +
        (((∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / κbar) /
          (μ * minLocalRate ρ H / κbar)) *
          (1 - (1 - μ * minLocalRate ρ H / κbar) ^ K) := by
  have hmono : ∀ k < K, ∀ᵐ ω ∂ℙ, F (x (k + 1) ω) ≤ F (x k ω) := fun k hk ↦
    (hnext k hk).mono fun ω hω ↦ by rw [hω]; exact bestCombinationMerge_loss_le F (x k ω) (U k ω)
  have hdrop : ∀ k < K, ∀ᵐ ω ∂ℙ,
      0 < (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) → F (x (k + 1) ω) < F (x k ω) :=
    fun k hk ↦ (hnext k hk).mono fun ω hω hpos ↦ by
      rw [hω]
      exact bestCombinationMerge_lt_of_sum_verifiedGain_ne_zero F (x k ω) (U k ω) hpos.ne'
  have hreal : ∀ k < K, ∀ᵐ ω ∂ℙ,
      realizedColors F (x k ω) (x (k + 1) ω) (U k ω) ≤ κbar := fun k hk ↦ by
    filter_upwards [hnext k hk, heff k hk] with ω hω hle
    rw [hω]
    exact (realizedColors_bestCombinationMerge_le_effectiveColors hF h2 (x k ω) (U k ω)).trans hle
  exact expected_gap_rate_realizedColors ℋ hx hxK hU hRhat hacc hloc heb hκbar hmono hdrop hreal

/-- Expected-gap convergence for `bestOfGreedyAndColorMerge` under pairwise factors when every
improving block conflicts with at most `d` other improving blocks (`app:routing-merge-theory`,
`cor:realized-rate` with `κbar = d + 1`). -/
theorem expected_gap_rate_greedyConflict {Ω B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {mΩ : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    (ℋ : Filtration ℕ mΩ) {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    (χ : (depGraph N).Coloring (Fin κ))
    {x U : ℕ → Ω → ∀ b, X b} {Rhat : ℕ → Ω → ∀ b, X b → (∀ b', X b') → ℝ}
    {δStar δU : B → ℝ} {ρ : B → ℝ} {H d K : ℕ} {μ : ℝ}
    (hx : ∀ k < K, DiscreteMeasurable (ℋ k) (x k)) (hxK : DiscreteMeasurable mΩ (x K))
    (hU : ∀ k < K, DiscreteMeasurable mΩ (U k))
    (hRhat : ∀ k < K, ∀ b u y,
      StronglyMeasurable[ℋ k] (fun ω ↦ Rhat k ω b u y) ∧
      Integrable (fun ω ↦ Rhat k ω b u y) ℙ)
    (hacc : ∀ k < K, TwoPointAccuracy (m := ℋ k) ℙ F L (x k) (U k) (Rhat k) δStar δU)
    (hloc : ∀ k < K, CondLocalContraction (m := ℋ k) ℙ L (x k) (U k) (Rhat k) ρ H)
    (heb : ∀ k < K, ∀ᵐ ω ∂ℙ, BlockErrorBound F μ (x k ω))
    (hdeg : ∀ k < K, ∀ᵐ ω ∂ℙ, ∀ b ∈ improvingBlocks F (x k ω) (U k ω),
      ({b' ∈ (improvingBlocks F (x k ω) (U k ω) : Set B) |
        (conflictGraph F (x k ω) (U k ω)).Adj b b'} : Set B).ncard ≤ d)
    (hnext : ∀ k < K, ∀ᵐ ω ∂ℙ,
      x (k + 1) ω = bestOfGreedyAndColorMerge F χ (x k ω) (U k ω)) :
    ∫ ω, gap F (x K ω) ∂ℙ ≤
      (1 - μ * minLocalRate ρ H / ((d : ℝ) + 1)) ^ K * ∫ ω, gap F (x 0 ω) ∂ℙ +
        (((∑ b : B, (localRate (ρ b) H * δStar b + δU b)) / ((d : ℝ) + 1)) /
          (μ * minLocalRate ρ H / ((d : ℝ) + 1))) *
          (1 - (1 - μ * minLocalRate ρ H / ((d : ℝ) + 1)) ^ K) := by
  classical
  have hκbar : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hmerge : ∀ k < K, ∀ᵐ ω ∂ℙ,
      (∑ b : B, verifiedGain F (x k ω) b (U k ω b)) / ((d : ℝ) + 1) ≤
        F (x k ω) - F (x (k + 1) ω) := fun k hk ↦ by
    filter_upwards [hnext k hk, hdeg k hk] with ω hω hωdeg
    rw [hω]
    have hd' : ∀ b ∈ improvingBlocks F (x k ω) (U k ω),
        ((improvingBlocks F (x k ω) (U k ω)).filter
          ((conflictGraph F (x k ω) (U k ω)).Adj b)).card ≤ d := fun b hb ↦ by
      have hcoe :
          (((improvingBlocks F (x k ω) (U k ω)).filter
            ((conflictGraph F (x k ω) (U k ω)).Adj b) : Finset B) : Set B) =
          {b' ∈ (improvingBlocks F (x k ω) (U k ω) : Set B) |
            (conflictGraph F (x k ω) (U k ω)).Adj b b'} := by
        ext b'; simp
      rw [← Set.ncard_coe_finset, hcoe]
      exact hωdeg b hb
    simpa [add_comm (1 : ℝ) (d : ℝ)] using
      greedyConflictMerge_gain_ge_of_maxDegree_le hF h2 χ (x k ω) (U k ω) hd'
  exact expected_gap_rate_of_merge_bound ℋ hx hxK hU hRhat hacc hloc heb hκbar hmerge

end ConflictConvergenceRates

end Papers.arxiv_2610_28286

end
