module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.ProductChain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Induced Markov Chain and Maximum Likelihood Characterization (Theorem 2)

This module formalizes Section 3.1 of Esparza and Fischer, *Runtime Verification for LTL in
Stochastic Systems* (`arXiv:2508.07963`):

- The Markov chain `inducedChain π hclosed` (`M_π`, Definition 3) induced by a closed finite
  trace `π`.
- The reachable restriction `restrictReachable M r₀ hinit` (`M|_{r₀}`, Definition 4).
- **Theorem 2 (`thm_mlk`)** (repaired to quantify over all finite-state Markov chains on the
  state space, matching the proof in `main.tex:646-707`): a finite-state Markov chain `M`
  achieves maximum likelihood for a closed trace `π` iff `M.init π.first = 1` and
  `M.restrictReachable π.first _ = inducedChain π hclosed`.
- Public `0-sorry` counterexamples (`mlk_counterexample_pmin` and `mlk_counterexample_product`)
  showing why the literal restriction to `M ∈ {A ⊗ M_base | HasMinProb M_base pmin}` fails
  both due to the `pmin` lower bound and due to product-chain transition tying.

## Main definitions

- `Papers.arxiv_2508_07963.inducedChain`
- `Papers.arxiv_2508_07963.FinMarkovChain.restrictReachable`

## Main results

- `Papers.arxiv_2508_07963.likelihood_le_inducedChain`
- `Papers.arxiv_2508_07963.thm_mlk` (Theorem 2, repaired over all finite-state chains)
- `Papers.arxiv_2508_07963.mlk_counterexample_pmin`
- `Papers.arxiv_2508_07963.mlk_counterexample_product`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Section 3.1, Theorem 2.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2508_07963

/-! ### The Induced Markov Chain `M_π` (Definition 3) -/

section InducedChain

variable {S : Type*}

/-- The Markov chain `M_π = (S_π, P_π, μ_π)` induced by a closed finite trace `π`
(Definition 3, `main.tex:550-558`). -/
noncomputable def inducedChain (π : FinTrace S) (hclosed : π.IsClosed) : FinMarkovChain S := by
  classical
  refine
    { states := π.states
      trans := fun r r' =>
        if 0 < π.leaveCount r then (π.transCount r r' : ℝ) / (π.leaveCount r : ℝ) else 0
      init := fun r => if r = π.first then 1 else 0
      trans_nonneg := fun r r' => by
        split_ifs
        · positivity
        · exact le_refl 0
      trans_eq_zero_of_not_mem := fun r r' h => by
        split_ifs with hpos
        · rw [π.transCount_eq_zero_of_not_mem h, Nat.cast_zero, zero_div]
        · rfl
      trans_sum_eq_one := fun r hr => by
        have hpos : 0 < π.leaveCount r := π.leaveCount_pos_of_closed hclosed hr
        have hne : (π.leaveCount r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        simp only [hpos, ↓reduceIte]
        rw [← Finset.sum_div, ← Nat.cast_sum, π.sum_transCount_eq_leaveCount, div_self hne]
      init_nonneg := fun r => by split_ifs <;> norm_num
      init_eq_zero_of_not_mem := fun r hr => by
        split_ifs with h
        · subst h; exact absurd π.first_mem_states hr
        · rfl
      init_sum_eq_one := by
        simp [π.first_mem_states] }

/-- State set of `inducedChain π hclosed`. -/
theorem inducedChain_states (π : FinTrace S) (hclosed : π.IsClosed) :
    (inducedChain π hclosed).states = π.states := by
  classical rfl

/-- Transition probability formula of `inducedChain π hclosed` for `r ∈ π.states`. -/
theorem inducedChain_trans_of_mem {π : FinTrace S} (hclosed : π.IsClosed)
    {r : S} (hr : r ∈ π.states) (r' : S) :
    (inducedChain π hclosed).trans r r' = (π.transCount r r' : ℝ) / (π.leaveCount r : ℝ) := by
  classical
  have hpos := π.leaveCount_pos_of_closed hclosed hr
  change (if 0 < π.leaveCount r then (π.transCount r r' : ℝ) / (π.leaveCount r : ℝ) else 0) = _
  simp [hpos]

/-- Transition probability formula of `inducedChain π hclosed` (all `r, r'`). -/
theorem inducedChain_trans (π : FinTrace S) (hclosed : π.IsClosed) (r r' : S) :
    (inducedChain π hclosed).trans r r' =
      if 0 < π.leaveCount r then (π.transCount r r' : ℝ) / (π.leaveCount r : ℝ) else 0 := by
  classical
  change (if 0 < π.leaveCount r then _ else 0) = _
  split_ifs <;> rfl

/-- Initial distribution of `inducedChain π hclosed`. -/
theorem inducedChain_init (π : FinTrace S) (hclosed : π.IsClosed) (r : S)
    [Decidable (r = π.first)] :
    (inducedChain π hclosed).init r = if r = π.first then 1 else 0 := by
  change (@ite _ (r = π.first) (Classical.propDecidable _) (1 : ℝ) 0) = _
  split_ifs <;> rfl

/-- Positive transitions of `inducedChain π hclosed` coincide with edges of `G_π`. -/
theorem inducedChain_trans_pos_iff {π : FinTrace S} (hclosed : π.IsClosed) {r r' : S} :
    0 < (inducedChain π hclosed).trans r r' ↔ π.traceDigraph.Adj r r' := by
  rw [inducedChain_trans]
  split_ifs with hpos
  · rw [div_pos_iff_of_pos_right (Nat.cast_pos.mpr hpos), Nat.cast_pos, π.transCount_pos_iff]
  · simp only [lt_irrefl, false_iff]
    intro hadj
    obtain ⟨i, h1, _⟩ := FinTrace.traceDigraph_adj_iff.mp hadj
    exact hpos (π.leaveCount_pos_iff.mpr ⟨i, h1⟩)

/-- The support graph of `inducedChain π hclosed` equals `π.traceDigraph`. -/
theorem inducedChain_supportDigraph (π : FinTrace S) (hclosed : π.IsClosed) :
    (inducedChain π hclosed).supportDigraph = π.traceDigraph := by
  ext r r'
  rw [FinMarkovChain.supportDigraph_adj_iff]
  exact inducedChain_trans_pos_iff hclosed

/-- `inducedChain π hclosed` generates `π` with strictly positive likelihood. -/
theorem inducedChain_likelihood_pos (π : FinTrace S) (hclosed : π.IsClosed) :
    0 < (inducedChain π hclosed).likelihood π := by
  classical
  rw [FinMarkovChain.likelihood_pos_iff]
  refine ⟨?_, fun i => ?_⟩
  · simp [inducedChain_init]
  · rw [inducedChain_trans_pos_iff]
    exact FinTrace.traceDigraph_adj_iff.mpr ⟨i, rfl, rfl⟩

/-- Every state in `π.states` is reachable from `π.first` in `inducedChain π hclosed`. -/
theorem inducedChain_reaches_from_first (π : FinTrace S) (hclosed : π.IsClosed)
    {r : S} (hr : r ∈ π.states) :
    DigraphReaches (inducedChain π hclosed).supportDigraph π.first r := by
  rw [inducedChain_supportDigraph]
  obtain ⟨j, rfl⟩ := FinTrace.mem_states_iff.mp hr
  exact π.traceDigraph_reaches_of_le (Fin.zero_le j)

/-- For a valid product trace `π`, `inducedChain π hclosed` is product-compatible with
`(A, interp)`. -/
theorem inducedChain_isProductCompatible {Q AP : Type*}
    {A : DRA Q (Set AP)} {interp : AP → Set S} {π : FinTrace (Q × S)}
    (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π) :
    A.IsProductCompatible interp (inducedChain π hclosed) := by
  rw [DRA.isProductCompatible_iff]
  intro r r' hpos
  obtain ⟨i, h1, h2⟩ :=
    FinTrace.traceDigraph_adj_iff.mp ((inducedChain_trans_pos_iff hclosed).mp hpos)
  rw [← h1, ← h2]
  exact ((DRA.isProductTrace_iff A interp π).mp hprod).2 i

end InducedChain

/-! ### Reachable Restriction `M|_{r₀}` (Definition 4) -/

section RestrictReachable

variable {S : Type*}

/-- If `M.init r₀ = 1`, then `r₀ ∈ M.states` and `M.init r = 0` for all `r ≠ r₀`. -/
theorem FinMarkovChain.mem_states_of_init_eq_one {M : FinMarkovChain S} {r₀ : S}
    (hinit : M.init r₀ = 1) : r₀ ∈ M.states := by
  by_contra hnot
  rw [M.init_eq_zero_of_not_mem r₀ hnot] at hinit
  norm_num at hinit

/-- If `M.init r₀ = 1`, then `M.init r = 0` for every `r ≠ r₀`. -/
theorem FinMarkovChain.init_eq_zero_of_init_eq_one {M : FinMarkovChain S} {r₀ : S}
    (hinit : M.init r₀ = 1) {r : S} (hne : r ≠ r₀) : M.init r = 0 := by
  classical
  by_cases hr : r ∈ M.states
  · have hr₀ : r₀ ∈ M.states := M.mem_states_of_init_eq_one hinit
    have hsum := M.init_sum_eq_one
    rw [← Finset.add_sum_erase _ _ hr₀, hinit] at hsum
    have hrest : ∑ s ∈ M.states.erase r₀, M.init s = 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => M.init_nonneg s).mp hrest
    exact hzero r (Finset.mem_erase.mpr ⟨hne, hr⟩)
  · exact M.init_eq_zero_of_not_mem r hr

/-- Every state reachable from a state in `M.states` belongs to `M.states`. -/
theorem FinMarkovChain.mem_states_of_reaches {M : FinMarkovChain S} {r₀ r : S}
    (hr₀ : r₀ ∈ M.states) (hreach : DigraphReaches M.supportDigraph r₀ r) :
    r ∈ M.states := by
  refine digraphReaches_induction hr₀ (fun _ hadj _ => ?_) hreach
  rw [FinMarkovChain.supportDigraph_adj_iff] at hadj
  by_contra hnot
  rw [M.trans_eq_zero_of_not_mem _ _ (Or.inr hnot)] at hadj
  exact lt_irrefl 0 hadj

/-- The restriction `M|_{r₀}` of a Markov chain `M` (with `M.init r₀ = 1`) to the states
reachable from `r₀` (Definition 4, `main.tex:639-641`). -/
noncomputable def FinMarkovChain.restrictReachable (M : FinMarkovChain S) (r₀ : S)
    (hinit : M.init r₀ = 1) : FinMarkovChain S := by
  classical
  have hr₀ : r₀ ∈ M.states := M.mem_states_of_init_eq_one hinit
  refine
    { states := M.states.filter (fun r => DigraphReaches M.supportDigraph r₀ r)
      trans := fun r r' =>
        if DigraphReaches M.supportDigraph r₀ r ∧ DigraphReaches M.supportDigraph r₀ r' then
          M.trans r r'
        else 0
      init := fun r => if r = r₀ then 1 else 0
      trans_nonneg := fun r r' => by
        split_ifs
        · exact M.trans_nonneg r r'
        · exact le_refl 0
      trans_eq_zero_of_not_mem := fun r r' h => by
        split_ifs with hr
        · rcases h with h1 | h2
          · exact absurd (Finset.mem_filter.mpr ⟨M.mem_states_of_reaches hr₀ hr.1, hr.1⟩) h1
          · exact absurd (Finset.mem_filter.mpr ⟨M.mem_states_of_reaches hr₀ hr.2, hr.2⟩) h2
        · rfl
      trans_sum_eq_one := fun r hr => by
        obtain ⟨hr_mem, hr_reach⟩ := Finset.mem_filter.mp hr
        have hcongr : ∀ t ∈ M.states.filter (fun u => DigraphReaches M.supportDigraph r₀ u),
            (if DigraphReaches M.supportDigraph r₀ r ∧ DigraphReaches M.supportDigraph r₀ t then
              M.trans r t else 0) = M.trans r t := fun t ht => by
          simp [hr_reach, (Finset.mem_filter.mp ht).2]
        rw [Finset.sum_congr rfl hcongr]
        have hsum_eq : ∑ t ∈ M.states.filter (fun u => DigraphReaches M.supportDigraph r₀ u),
            M.trans r t = ∑ t ∈ M.states, M.trans r t := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
          by_contra hne
          have hpos : 0 < M.trans r t := lt_of_le_of_ne (M.trans_nonneg r t) (Ne.symm hne)
          exact hnot (Finset.mem_filter.mpr ⟨ht, digraphReaches_trans hr_reach
            (digraphReaches_single (FinMarkovChain.supportDigraph_adj_iff.mpr hpos))⟩)
        rw [hsum_eq, M.trans_sum_eq_one r hr_mem]
      init_nonneg := fun r => by split_ifs <;> norm_num
      init_eq_zero_of_not_mem := fun r hr => by
        split_ifs with h
        · subst h
          exact absurd (Finset.mem_filter.mpr ⟨hr₀, digraphReaches_refl _ _⟩) hr
        · rfl
      init_sum_eq_one := by
        have hr₀_filt : r₀ ∈ M.states.filter (fun u => DigraphReaches M.supportDigraph r₀ u) :=
          Finset.mem_filter.mpr ⟨hr₀, digraphReaches_refl _ _⟩
        simp [hr₀_filt] }

/-- Membership in `(M.restrictReachable r₀ hinit).states`. -/
theorem FinMarkovChain.mem_restrictReachable_states_iff {M : FinMarkovChain S} {r₀ : S}
    (hinit : M.init r₀ = 1) {r : S} :
    r ∈ (M.restrictReachable r₀ hinit).states ↔ DigraphReaches M.supportDigraph r₀ r := by
  classical
  have hr₀ := M.mem_states_of_init_eq_one hinit
  change r ∈ M.states.filter (fun u => DigraphReaches M.supportDigraph r₀ u) ↔ _
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact M.mem_states_of_reaches hr₀

/-- Transition matrix of `M.restrictReachable r₀ hinit`. -/
theorem FinMarkovChain.restrictReachable_trans {M : FinMarkovChain S} {r₀ : S}
    (hinit : M.init r₀ = 1) (r r' : S)
    [Decidable (DigraphReaches M.supportDigraph r₀ r ∧ DigraphReaches M.supportDigraph r₀ r')] :
    (M.restrictReachable r₀ hinit).trans r r' =
      if DigraphReaches M.supportDigraph r₀ r ∧ DigraphReaches M.supportDigraph r₀ r' then
        M.trans r r'
      else 0 := by
  unfold FinMarkovChain.restrictReachable
  dsimp only
  split_ifs <;> rfl

/-- Initial distribution of `M.restrictReachable r₀ hinit` coincides with `M.init`. -/
theorem FinMarkovChain.restrictReachable_init {M : FinMarkovChain S} {r₀ : S}
    (hinit : M.init r₀ = 1) (r : S) :
    (M.restrictReachable r₀ hinit).init r = M.init r := by
  classical
  change (if r = r₀ then (1 : ℝ) else 0) = M.init r
  split_ifs with h
  · rw [h, hinit]
  · exact (M.init_eq_zero_of_init_eq_one hinit h).symm

/-- `M.restrictReachable r₀ hinit` preserves `pathMeasureFrom s` for every reachable state `s`. -/
theorem FinMarkovChain.pathMeasureFrom_restrictReachable_eq {M : FinMarkovChain S} {r₀ s : S}
    (hinit : M.init r₀ = 1) (hreach : DigraphReaches M.supportDigraph r₀ s) :
    M.pathMeasureFrom s (M.mem_states_of_reaches (M.mem_states_of_init_eq_one hinit) hreach) =
      (M.restrictReachable r₀ hinit).pathMeasureFrom s
        ((M.mem_restrictReachable_states_iff hinit).mpr hreach) := by
  apply FinMarkovChain.pathMeasureFrom_eq_of_agree_on_reachable
  classical
  intro u hsu v
  have hru : DigraphReaches M.supportDigraph r₀ u := digraphReaches_trans hreach hsu
  rw [M.restrictReachable_trans hinit u v]
  by_cases hpos : 0 < M.trans u v
  · simp [hru, digraphReaches_trans hru
      (digraphReaches_single (FinMarkovChain.supportDigraph_adj_iff.mpr hpos))]
  · have h0 : M.trans u v = 0 := le_antisymm (le_of_not_gt hpos) (M.trans_nonneg u v)
    split_ifs
    · rfl
    · exact h0

end RestrictReachable

/-! ### Gibbs Inequality and Theorem 2 (`thm_mlk`) -/

section MaxLikelihood

variable {S : Type*}

/-- **Gibbs' inequality for discrete empirical distributions**: for counts `c : S → ℕ` on a
finset `I` with total `N = ∑ s ∈ I, c s > 0`, and any sub-probability vector `p : S → ℝ` on `I`
(`0 ≤ p s`, `∑ s ∈ I, p s ≤ 1`), `∏ s ∈ I, (p s)^(c s) ≤ ∏ s ∈ I, (c s / N)^(c s)`. -/
private lemma prod_pow_le_empirical (I : Finset S) (c : S → ℕ) (p : S → ℝ)
    (hN : 0 < ∑ s ∈ I, c s) (hp_nonneg : ∀ s ∈ I, 0 ≤ p s)
    (hp_sum : ∑ s ∈ I, p s ≤ 1) :
    ∏ s ∈ I, (p s) ^ (c s) ≤
      ∏ s ∈ I, ((c s : ℝ) / ((∑ t ∈ I, c t : ℕ) : ℝ)) ^ (c s) := by
  classical
  set N : ℕ := ∑ t ∈ I, c t
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let q : S → ℝ := fun s => (c s : ℝ) / (N : ℝ)
  by_cases hzero : ∃ s ∈ I, 0 < c s ∧ p s = 0
  · obtain ⟨s, hsI, hcs, hps⟩ := hzero
    have hLHS : ∏ t ∈ I, (p t) ^ (c t) = 0 := by
      refine Finset.prod_eq_zero hsI ?_
      rw [hps, zero_pow (Nat.ne_of_gt hcs)]
    rw [hLHS]
    exact Finset.prod_nonneg fun t _ => pow_nonneg (by positivity) _
  · push Not at hzero
    let Ipos : Finset S := I.filter fun s => 0 < c s
    have hp_pos : ∀ s ∈ Ipos, 0 < p s := fun s hs => by
      obtain ⟨hsI, hcs⟩ := Finset.mem_filter.mp hs
      exact lt_of_le_of_ne (hp_nonneg s hsI) (Ne.symm (hzero s hsI hcs))
    have hq_pos : ∀ s ∈ Ipos, 0 < q s := fun s hs => by
      have hcs := (Finset.mem_filter.mp hs).2
      exact div_pos (Nat.cast_pos.mpr hcs) hN_pos
    have hprod_p : ∏ s ∈ I, (p s) ^ (c s) = ∏ s ∈ Ipos, (p s) ^ (c s) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
      have hcs : c s = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩)
      rw [hcs, pow_zero]
    have hprod_q : ∏ s ∈ I, (q s) ^ (c s) = ∏ s ∈ Ipos, (q s) ^ (c s) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
      have hcs : c s = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩)
      rw [hcs, pow_zero]
    rw [hprod_p, hprod_q]
    have hsum_c : ∑ s ∈ Ipos, (c s : ℝ) = (N : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩)
    have hsum_p : ∑ s ∈ Ipos, p s ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun s hs _ => hp_nonneg s hs) hp_sum
    have hlog_le : ∑ s ∈ Ipos, (c s : ℝ) * Real.log (p s / q s) ≤ 0 := by
      calc ∑ s ∈ Ipos, (c s : ℝ) * Real.log (p s / q s)
          ≤ ∑ s ∈ Ipos, (c s : ℝ) * (p s / q s - 1) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hcs : (0 : ℝ) < c s := Nat.cast_pos.mpr (Finset.mem_filter.mp hs).2
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (hp_pos s hs) (hq_pos s hs))) (le_of_lt hcs)
        _ = ∑ s ∈ Ipos, ((N : ℝ) * p s - (c s : ℝ)) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hcs_ne : (c s : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_filter.mp hs).2)
            simp only [q]
            field_simp [hcs_ne, ne_of_gt hN_pos]
        _ = (N : ℝ) * (∑ s ∈ Ipos, p s) - ∑ s ∈ Ipos, (c s : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (N : ℝ) * (∑ s ∈ Ipos, p s) - (N : ℝ) := by rw [hsum_c]
        _ ≤ (N : ℝ) * 1 - (N : ℝ) := by
            nlinarith
        _ = 0 := by ring
    have hratio_pos : 0 < ∏ s ∈ Ipos, (p s / q s) ^ (c s) :=
      Finset.prod_pos fun s hs => pow_pos (div_pos (hp_pos s hs) (hq_pos s hs)) _
    have hlog_prod : Real.log (∏ s ∈ Ipos, (p s / q s) ^ (c s)) =
        ∑ s ∈ Ipos, (c s : ℝ) * Real.log (p s / q s) := by
      rw [Real.log_prod fun s hs => ne_of_gt (pow_pos (div_pos (hp_pos s hs) (hq_pos s hs)) _)]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Real.log_pow]
    have hratio_le : ∏ s ∈ Ipos, (p s / q s) ^ (c s) ≤ 1 := by
      have hle_exp : ∏ s ∈ Ipos, (p s / q s) ^ (c s) ≤ Real.exp 0 := by
        rw [← Real.exp_log hratio_pos]
        exact Real.exp_le_exp.mpr (hlog_prod ▸ hlog_le)
      simpa using hle_exp
    have hdiv_eq : (∏ s ∈ Ipos, (p s) ^ (c s)) / (∏ s ∈ Ipos, (q s) ^ (c s)) =
        ∏ s ∈ Ipos, (p s / q s) ^ (c s) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      exact (div_pow (p s) (q s) (c s)).symm
    have hq_prod_pos : 0 < ∏ s ∈ Ipos, (q s) ^ (c s) :=
      Finset.prod_pos fun s hs => pow_pos (hq_pos s hs) _
    rwa [← hdiv_eq, div_le_one hq_prod_pos] at hratio_le

/-- Equality case of Gibbs' inequality: if `∏ s ∈ I, (p s)^(c s) = ∏ s ∈ I, (c s / N)^(c s)`
and `∑ s ∈ I, p s ≤ 1`, then `p s = c s / N` for all `s ∈ I` (and `∑ s ∈ I, p s = 1`). -/
private lemma eq_empirical_of_prod_pow_eq (I : Finset S) (c : S → ℕ) (p : S → ℝ)
    (hN : 0 < ∑ s ∈ I, c s) (hp_nonneg : ∀ s ∈ I, 0 ≤ p s)
    (hp_sum : ∑ s ∈ I, p s ≤ 1)
    (heq : ∏ s ∈ I, (p s) ^ (c s) =
      ∏ s ∈ I, ((c s : ℝ) / ((∑ t ∈ I, c t : ℕ) : ℝ)) ^ (c s)) :
    ∀ s ∈ I, p s = (c s : ℝ) / ((∑ t ∈ I, c t : ℕ) : ℝ) := by
  classical
  set N : ℕ := ∑ t ∈ I, c t
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let q : S → ℝ := fun s => (c s : ℝ) / (N : ℝ)
  let Ipos : Finset S := I.filter fun s => 0 < c s
  have hq_prod_pos : 0 < ∏ s ∈ I, (q s) ^ (c s) := by
    refine Finset.prod_pos fun s _ => ?_
    by_cases hcs : c s = 0
    · rw [hcs, pow_zero]; exact zero_lt_one
    · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcs)) hN_pos) _
  have hp_pos : ∀ s ∈ Ipos, 0 < p s := fun s hs => by
    obtain ⟨hsI, hcs⟩ := Finset.mem_filter.mp hs
    by_contra hle
    have hps0 : p s = 0 := le_antisymm (le_of_not_gt hle) (hp_nonneg s hsI)
    have hLHS0 : ∏ t ∈ I, (p t) ^ (c t) = 0 :=
      Finset.prod_eq_zero hsI (by rw [hps0, zero_pow (Nat.ne_of_gt hcs)])
    linarith [heq.symm.trans hLHS0]
  have hq_pos : ∀ s ∈ Ipos, 0 < q s := fun s hs =>
    div_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hs).2) hN_pos
  have hprod_p : ∏ s ∈ I, (p s) ^ (c s) = ∏ s ∈ Ipos, (p s) ^ (c s) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
    have hcs : c s = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩)
    rw [hcs, pow_zero]
  have hprod_q : ∏ s ∈ I, (q s) ^ (c s) = ∏ s ∈ Ipos, (q s) ^ (c s) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
    have hcs : c s = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩)
    rw [hcs, pow_zero]
  have hsum_c : ∑ s ∈ Ipos, (c s : ℝ) = (N : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero hne⟩)
  have hsum_p_le : ∑ s ∈ Ipos, p s ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun s hs _ => hp_nonneg s hs) hp_sum
  have hratio_eq_one : ∏ s ∈ Ipos, (p s / q s) ^ (c s) = 1 := by
    have hdiv : (∏ s ∈ Ipos, (p s) ^ (c s)) / (∏ s ∈ Ipos, (q s) ^ (c s)) = 1 := by
      rw [← hprod_p, ← hprod_q, heq, div_self (ne_of_gt hq_prod_pos)]
    rwa [← Finset.prod_div_distrib, Finset.prod_congr rfl (fun s _ => (div_pow _ _ _).symm)] at hdiv
  have hlog_eq_zero : ∑ s ∈ Ipos, (c s : ℝ) * Real.log (p s / q s) = 0 := by
    have h1 := congrArg Real.log hratio_eq_one
    rw [Real.log_one, Real.log_prod fun s hs =>
      ne_of_gt (pow_pos (div_pos (hp_pos s hs) (hq_pos s hs)) _)] at h1
    simpa [Real.log_pow] using h1
  have hterm_nonneg : ∀ s ∈ Ipos, 0 ≤ (c s : ℝ) * (p s / q s - 1 - Real.log (p s / q s)) := by
    intro s hs
    have hcs : (0 : ℝ) < c s := Nat.cast_pos.mpr (Finset.mem_filter.mp hs).2
    have hle := Real.log_le_sub_one_of_pos (div_pos (hp_pos s hs) (hq_pos s hs))
    exact mul_nonneg (le_of_lt hcs) (sub_nonneg.mpr hle)
  have hdiff_sum : ∑ s ∈ Ipos, (c s : ℝ) * (p s / q s - 1 - Real.log (p s / q s)) =
      (N : ℝ) * (∑ s ∈ Ipos, p s - 1) := by
    calc ∑ s ∈ Ipos, (c s : ℝ) * (p s / q s - 1 - Real.log (p s / q s))
        = ∑ s ∈ Ipos, ((c s : ℝ) * (p s / q s - 1) - (c s : ℝ) * Real.log (p s / q s)) := by
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s ∈ Ipos, (c s : ℝ) * (p s / q s - 1)) -
            ∑ s ∈ Ipos, (c s : ℝ) * Real.log (p s / q s) := Finset.sum_sub_distrib _ _
      _ = ∑ s ∈ Ipos, ((N : ℝ) * p s - (c s : ℝ)) := by
          rw [hlog_eq_zero, sub_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hcs_ne : (c s : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_filter.mp hs).2)
          simp only [q]
          field_simp [hcs_ne, ne_of_gt hN_pos]
      _ = (N : ℝ) * (∑ s ∈ Ipos, p s) - ∑ s ∈ Ipos, (c s : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (N : ℝ) * (∑ s ∈ Ipos, p s - 1) := by rw [hsum_c]; ring
  have hsum_zero : ∑ s ∈ Ipos, (c s : ℝ) * (p s / q s - 1 - Real.log (p s / q s)) = 0 := by
    have hge : 0 ≤ ∑ s ∈ Ipos, (c s : ℝ) * (p s / q s - 1 - Real.log (p s / q s)) :=
      Finset.sum_nonneg hterm_nonneg
    have hle : (N : ℝ) * (∑ s ∈ Ipos, p s - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_pos) (sub_nonpos.mpr hsum_p_le)
    linarith
  have hsum_p_eq_one : ∑ s ∈ Ipos, p s = 1 := by
    have h0 : (N : ℝ) * (∑ s ∈ Ipos, p s - 1) = 0 := hdiff_sum.symm.trans hsum_zero
    have h1 : ∑ s ∈ Ipos, p s - 1 = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hN_pos)
    linarith
  have heq_pos : ∀ s ∈ Ipos, p s = q s := by
    intro s hs
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero s hs
    have hcs_ne : (c s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_filter.mp hs).2)
    have hlog_eq : Real.log (p s / q s) = p s / q s - 1 := by
      have := (mul_eq_zero.mp ht0).resolve_left hcs_ne
      linarith
    by_contra hne
    have hrat_ne : p s / q s ≠ 1 :=
      fun h1 => hne ((div_eq_one_iff_eq (ne_of_gt (hq_pos s hs))).mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hp_pos s hs) (hq_pos s hs)) hrat_ne
    linarith
  intro s hs
  by_cases hcs : 0 < c s
  · exact heq_pos s (Finset.mem_filter.mpr ⟨hs, hcs⟩)
  · have hc0 : c s = 0 := Nat.eq_zero_of_not_pos hcs
    have hs_not : s ∉ Ipos := fun h => hcs (Finset.mem_filter.mp h).2
    have hdiff_p : ∑ t ∈ I \ Ipos, p t = 0 := by
      have hsplit := Finset.sum_sdiff (Finset.filter_subset (fun x => 0 < c x) I) (f := p)
      have hge0 : 0 ≤ ∑ t ∈ I \ Ipos, p t :=
        Finset.sum_nonneg fun t ht => hp_nonneg t (Finset.mem_sdiff.mp ht).1
      linarith
    have hps0 : p s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun t ht => hp_nonneg t (Finset.mem_sdiff.mp ht).1).mp
        hdiff_p s (Finset.mem_sdiff.mpr ⟨hs, hs_not⟩)
    simp [hps0, hc0]

/-- **Maximum likelihood upper bound**: every finite-state Markov chain `M` has likelihood at
most that of the induced chain `inducedChain π hclosed`. -/
theorem likelihood_le_inducedChain (π : FinTrace S) (hclosed : π.IsClosed)
    (M : FinMarkovChain S) :
    M.likelihood π ≤ (inducedChain π hclosed).likelihood π := by
  classical
  rw [M.likelihood_eq_prod_pow_transCount,
    (inducedChain π hclosed).likelihood_eq_prod_pow_transCount, inducedChain_init]
  simp only [↓reduceIte, one_mul]
  have hprod_le :
      ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') ≤
        ∏ r ∈ π.states, ∏ r' ∈ π.states,
          ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') := by
    refine Finset.prod_le_prod₀ (fun r _ => Finset.prod_nonneg fun r' _ =>
      pow_nonneg (M.trans_nonneg r r') _) fun r hr => ?_
    have hN : 0 < ∑ r' ∈ π.states, π.transCount r r' := by
      rw [π.sum_transCount_eq_leaveCount]
      exact π.leaveCount_pos_of_closed hclosed hr
    have hsum_le : ∑ r' ∈ π.states, M.trans r r' ≤ 1 := by
      by_cases hrm : r ∈ M.states
      · calc ∑ r' ∈ π.states, M.trans r r'
            = ∑ r' ∈ π.states ∩ M.states, M.trans r r' := by
              symm
              refine Finset.sum_subset Finset.inter_subset_left fun r' _ hnot => ?_
              have hnotm : r' ∉ M.states := fun hm => hnot (Finset.mem_inter.mpr ⟨‹_›, hm⟩)
              exact M.trans_eq_zero_of_not_mem r r' (Or.inr hnotm)
          _ ≤ ∑ r' ∈ M.states, M.trans r r' :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun r' _ _ => M.trans_nonneg r r'
          _ = 1 := M.trans_sum_eq_one r hrm
      · have h0 : ∑ r' ∈ π.states, M.trans r r' = 0 :=
          Finset.sum_eq_zero fun r' _ => M.trans_eq_zero_of_not_mem r r' (Or.inl hrm)
        linarith
    have hgibbs := prod_pow_le_empirical π.states (fun r' => π.transCount r r')
      (fun r' => M.trans r r') hN (fun r' _ => M.trans_nonneg r r') hsum_le
    refine le_trans hgibbs (le_of_eq (Finset.prod_congr rfl fun r' _ => ?_))
    rw [inducedChain_trans_of_mem hclosed hr r', π.sum_transCount_eq_leaveCount]
  calc M.init π.first * ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r')
      ≤ 1 * ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') :=
        mul_le_mul_of_nonneg_right (M.init_le_one _)
          (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
            pow_nonneg (M.trans_nonneg _ _) _)
    _ = ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') := one_mul _
    _ ≤ _ := hprod_le

/-- In particular, every product Markov chain `M_base.product A interp` has likelihood at most
`(inducedChain π hclosed).likelihood π`. -/
theorem likelihood_product_le_inducedChain {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M_base : FinMarkovChain S)
    (π : FinTrace (Q × S)) (hclosed : π.IsClosed) :
    (M_base.product A interp).likelihood π ≤ (inducedChain π hclosed).likelihood π :=
  likelihood_le_inducedChain π hclosed (M_base.product A interp)

/-- **Theorem 2 (`thm:mlk`, repaired over all finite-state Markov chains on `S`)**:
For every closed finite trace `π`, a finite-state Markov chain `M` has maximum likelihood of
generating `π` (among all finite-state Markov chains on `S`) if and only if `M.init π.first = 1`
and `M.restrictReachable π.first _ = inducedChain π hclosed`. -/
theorem thm_mlk (π : FinTrace S) (hclosed : π.IsClosed) (M : FinMarkovChain S) :
    (∀ M' : FinMarkovChain S, M'.likelihood π ≤ M.likelihood π) ↔
      ∃ hinit : M.init π.first = 1, M.restrictReachable π.first hinit = inducedChain π hclosed := by
  classical
  constructor
  · intro hmax
    have hle := likelihood_le_inducedChain π hclosed M
    have hge := hmax (inducedChain π hclosed)
    have hlik_eq : M.likelihood π = (inducedChain π hclosed).likelihood π := le_antisymm hle hge
    have hpos : 0 < M.likelihood π := hlik_eq ▸ inducedChain_likelihood_pos π hclosed
    have hsub := (M.states_subset_of_likelihood_pos hpos)
    have hrow_le : ∀ r ∈ π.states,
        ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') ≤
          ∏ r' ∈ π.states, ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') := by
      intro r hr
      have hN : 0 < ∑ r' ∈ π.states, π.transCount r r' := by
        rw [π.sum_transCount_eq_leaveCount]; exact π.leaveCount_pos_of_closed hclosed hr
      have hsum_le : ∑ r' ∈ π.states, M.trans r r' ≤ 1 := by
        calc ∑ r' ∈ π.states, M.trans r r'
            ≤ ∑ r' ∈ M.states, M.trans r r' :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub.1 fun _ _ _ => M.trans_nonneg _ _
          _ = 1 := M.trans_sum_eq_one r (hsub.1 hr)
      have hgibbs := prod_pow_le_empirical π.states (fun r' => π.transCount r r')
        (fun r' => M.trans r r') hN (fun r' _ => M.trans_nonneg r r') hsum_le
      refine le_trans hgibbs (le_of_eq (Finset.prod_congr rfl fun r' _ => ?_))
      rw [inducedChain_trans_of_mem hclosed hr r', π.sum_transCount_eq_leaveCount]
    have hprod_le :
        ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') ≤
          ∏ r ∈ π.states, ∏ r' ∈ π.states,
            ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') :=
      Finset.prod_le_prod₀ (fun r _ => Finset.prod_nonneg fun r' _ =>
        pow_nonneg (M.trans_nonneg r r') _) hrow_le
    have hlik_ind_pos : 0 < ∏ r ∈ π.states, ∏ r' ∈ π.states,
        ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') := by
      have h1 := inducedChain_likelihood_pos π hclosed
      rw [(inducedChain π hclosed).likelihood_eq_prod_pow_transCount, inducedChain_init] at h1
      simpa using h1
    have hlik_eq' : M.init π.first *
          ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') =
        ∏ r ∈ π.states, ∏ r' ∈ π.states,
          ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') := by
      rw [← M.likelihood_eq_prod_pow_transCount, hlik_eq,
        (inducedChain π hclosed).likelihood_eq_prod_pow_transCount, inducedChain_init]
      simp
    have hinit : M.init π.first = 1 := by
      by_contra hne
      have hlt : M.init π.first < 1 := lt_of_le_of_ne (M.init_le_one π.first) hne
      have h1 := mul_le_mul_of_nonneg_left hprod_le (M.init_nonneg π.first)
      have h2 := mul_lt_mul_of_pos_right hlt hlik_ind_pos
      linarith
    have hprod_eq :
        ∏ r ∈ π.states, ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') =
          ∏ r ∈ π.states, ∏ r' ∈ π.states,
            ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') := by
      rw [hinit, one_mul] at hlik_eq'; exact hlik_eq'
    have hrow_eq : ∀ r ∈ π.states,
        ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') =
          ∏ r' ∈ π.states, ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') := by
      intro r hr
      by_contra hne
      have hlt : ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') <
          ∏ r' ∈ π.states, ((inducedChain π hclosed).trans r r') ^ (π.transCount r r') :=
        lt_of_le_of_ne (hrow_le r hr) hne
      have hother_pos : ∀ s ∈ π.states, 0 < ∏ r' ∈ π.states,
          ((inducedChain π hclosed).trans s r') ^ (π.transCount s r') := by
        intro s hs
        refine Finset.prod_pos fun r' _ => ?_
        by_cases hc : π.transCount s r' = 0
        · rw [hc, pow_zero]; exact zero_lt_one
        · refine pow_pos ?_ _
          rw [inducedChain_trans_pos_iff hclosed]
          exact π.transCount_pos_iff.mp (Nat.pos_of_ne_zero hc)
      have hstrict :
          ∏ s ∈ π.states, ∏ r' ∈ π.states, (M.trans s r') ^ (π.transCount s r') <
            ∏ s ∈ π.states, ∏ r' ∈ π.states,
              ((inducedChain π hclosed).trans s r') ^ (π.transCount s r') := by
        rw [← Finset.mul_prod_erase π.states
              (fun s => ∏ r' ∈ π.states, (M.trans s r') ^ (π.transCount s r')) hr,
          ← Finset.mul_prod_erase π.states
              (fun s => ∏ r' ∈ π.states,
                ((inducedChain π hclosed).trans s r') ^ (π.transCount s r')) hr]
        have herase_le :
            ∏ s ∈ π.states.erase r, ∏ r' ∈ π.states, (M.trans s r') ^ (π.transCount s r') ≤
              ∏ s ∈ π.states.erase r, ∏ r' ∈ π.states,
                ((inducedChain π hclosed).trans s r') ^ (π.transCount s r') :=
          Finset.prod_le_prod₀ (fun s _ => Finset.prod_nonneg fun _ _ =>
            pow_nonneg (M.trans_nonneg _ _) _) (fun s hs => hrow_le s (Finset.mem_of_mem_erase hs))
        have herase_pos : 0 < ∏ s ∈ π.states.erase r, ∏ r' ∈ π.states,
            ((inducedChain π hclosed).trans s r') ^ (π.transCount s r') :=
          Finset.prod_pos fun s hs => hother_pos s (Finset.mem_of_mem_erase hs)
        have hLHS_nonneg : 0 ≤ ∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r') :=
          Finset.prod_nonneg fun _ _ => pow_nonneg (M.trans_nonneg _ _) _
        calc _ ≤ (∏ r' ∈ π.states, (M.trans r r') ^ (π.transCount r r')) *
              ∏ s ∈ π.states.erase r, ∏ r' ∈ π.states,
                ((inducedChain π hclosed).trans s r') ^ (π.transCount s r') :=
              mul_le_mul_of_nonneg_left herase_le hLHS_nonneg
          _ < _ := mul_lt_mul_of_pos_right hlt herase_pos
      linarith
    have htrans_on_pi : ∀ r ∈ π.states, ∀ r' ∈ π.states,
        M.trans r r' = (inducedChain π hclosed).trans r r' := by
      intro r hr r' hr'
      have hN : 0 < ∑ t ∈ π.states, π.transCount r t := by
        rw [π.sum_transCount_eq_leaveCount]; exact π.leaveCount_pos_of_closed hclosed hr
      have hsum_le : ∑ t ∈ π.states, M.trans r t ≤ 1 := by
        calc ∑ t ∈ π.states, M.trans r t
            ≤ ∑ t ∈ M.states, M.trans r t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub.1 fun _ _ _ => M.trans_nonneg _ _
          _ = 1 := M.trans_sum_eq_one r (hsub.1 hr)
      have heq_row : ∏ t ∈ π.states, (M.trans r t) ^ (π.transCount r t) =
          ∏ t ∈ π.states,
            ((π.transCount r t : ℝ) / ((∑ u ∈ π.states, π.transCount r u : ℕ) : ℝ)) ^
              (π.transCount r t) := by
        rw [hrow_eq r hr]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [inducedChain_trans_of_mem hclosed hr t, π.sum_transCount_eq_leaveCount]
      have hgibbs_eq := eq_empirical_of_prod_pow_eq π.states (fun t => π.transCount r t)
        (fun t => M.trans r t) hN (fun t _ => M.trans_nonneg r t) hsum_le heq_row r' hr'
      rw [inducedChain_trans_of_mem hclosed hr r', ← π.sum_transCount_eq_leaveCount]
      exact hgibbs_eq
    have htrans_out : ∀ r ∈ π.states, ∀ r', r' ∉ π.states → M.trans r r' = 0 := by
      intro r hr r' hr'
      by_cases hr'm : r' ∈ M.states
      · have hsum_pi : ∑ t ∈ π.states, M.trans r t = 1 := by
          calc ∑ t ∈ π.states, M.trans r t
              = ∑ t ∈ π.states, (inducedChain π hclosed).trans r t :=
                Finset.sum_congr rfl fun t ht => htrans_on_pi r hr t ht
            _ = 1 := (inducedChain π hclosed).trans_sum_eq_one r hr
        have hsdiff : ∑ t ∈ M.states \ π.states, M.trans r t = 0 := by
          have h1 := Finset.sum_sdiff hsub.1 (f := fun t => M.trans r t)
          have h2 := M.trans_sum_eq_one r (hsub.1 hr)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => M.trans_nonneg r t).mp hsdiff r'
          (Finset.mem_sdiff.mpr ⟨hr'm, hr'⟩)
      · exact M.trans_eq_zero_of_not_mem r r' (Or.inr hr'm)
    have hreach_iff : ∀ r, DigraphReaches M.supportDigraph π.first r ↔ r ∈ π.states := by
      intro r
      constructor
      · intro h
        refine digraphReaches_induction π.first_mem_states (fun {b c} _ hbc ih => ?_) h
        by_contra hnot
        have h0 := htrans_out b ih c hnot
        rw [FinMarkovChain.supportDigraph_adj_iff] at hbc
        linarith
      · intro hr
        have h1 := inducedChain_reaches_from_first π hclosed hr
        rw [inducedChain_supportDigraph] at h1
        exact digraphReaches_mono hsub.2 h1
    refine ⟨hinit, ?_⟩
    ext r r'
    · rw [M.mem_restrictReachable_states_iff hinit, inducedChain_states]
      exact hreach_iff r
    · rw [M.restrictReachable_trans hinit, hreach_iff r, hreach_iff r']
      split_ifs with h
      · exact htrans_on_pi r h.1 r' h.2
      · symm
        apply (inducedChain π hclosed).trans_eq_zero_of_not_mem
        rw [inducedChain_states]
        exact not_and_or.mp h
    · rw [M.restrictReachable_init hinit, inducedChain_init]
      split_ifs with h
      · rw [h, hinit]
      · exact M.init_eq_zero_of_init_eq_one hinit h
  · rintro ⟨hinit, hrest⟩ M'
    have hlik_eq : M.likelihood π = (inducedChain π hclosed).likelihood π := by
      have hreach_seq : ∀ i : Fin (π.len + 1),
          DigraphReaches M.supportDigraph π.first (π.seq i) := by
        intro i
        have hmem : π.seq i ∈ (M.restrictReachable π.first hinit).states := by
          rw [hrest, inducedChain_states]
          exact FinTrace.mem_states_iff.mpr ⟨i, rfl⟩
        exact (M.mem_restrictReachable_states_iff hinit).mp hmem
      rw [M.likelihood_eq, (inducedChain π hclosed).likelihood_eq, hinit, inducedChain_init]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have htr := congrArg (fun N => N.trans (π.seq i.castSucc) (π.seq i.succ)) hrest
      rw [M.restrictReachable_trans hinit] at htr
      simpa [hreach_seq i.castSucc, hreach_seq i.succ] using htr
    rw [hlik_eq]
    exact likelihood_le_inducedChain π hclosed M'

end MaxLikelihood

/-! ### Counterexamples to the Literal Restricted Version of Theorem 2 (`main.tex:414-418`) -/

section Theorem2Counterexamples

/-- **Counterexample 1 to literal restricted `thm:mlk` (`pmin` obstruction)**:
With `pmin = 2/5` and closed trace `π = 0, 0, 0, 1, 0` on `Fin 2`, the induced chain `M_π` has
transition probability `P_π(0, 1) = 1/3 < 2/5`, so no Markov chain satisfying `HasMinProb (2/5)`
can have `M|_{r₀} = M_π`, even though there exists a chain satisfying `HasMinProb (2/5)` with
positive likelihood of generating `π`. -/
theorem mlk_counterexample_pmin :
    ∃ (π : FinTrace (Fin 2)) (hclosed : π.IsClosed),
      (¬ (inducedChain π hclosed).HasMinProb (2 / 5 : ℝ)) ∧
      (∀ M : FinMarkovChain (Fin 2), M.HasMinProb (2 / 5 : ℝ) →
        ∀ hinit : M.init π.first = 1, M.restrictReachable π.first hinit ≠ inducedChain π hclosed) ∧
      (∃ M : FinMarkovChain (Fin 2), M.HasMinProb (2 / 5 : ℝ) ∧ 0 < M.likelihood π) := by
  let seq : Fin 5 → Fin 2 := ![0, 0, 0, 1, 0]
  let π : FinTrace (Fin 2) := ⟨4, seq⟩
  have hclosed : π.IsClosed := FinTrace.isClosed_iff.mpr ⟨0, rfl⟩
  have htc : π.transCount 0 1 = 1 := by
    rw [FinTrace.transCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 4 =>
        π.seq i.castSucc = 0 ∧ π.seq i.succ = 1) = {2} := by
      ext i; fin_cases i <;> simp [π, seq]
    rw [hfilt, Finset.card_singleton]
  have hlc : π.leaveCount 0 = 3 := by
    rw [FinTrace.leaveCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 4 => π.seq i.castSucc = 0) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [π, seq]
    rw [hfilt]
    decide
  have h0mem : (0 : Fin 2) ∈ π.states := FinTrace.mem_states_iff.mpr ⟨0, rfl⟩
  have htr01 : (inducedChain π hclosed).trans 0 1 = 1 / 3 := by
    rw [inducedChain_trans_of_mem hclosed h0mem 1, htc, hlc]
    norm_num
  have hnot_pmin : ¬ (inducedChain π hclosed).HasMinProb (2 / 5 : ℝ) := by
    rw [FinMarkovChain.hasMinProb_iff]
    intro h
    have := h 0 1 (by rw [htr01]; norm_num)
    rw [htr01] at this
    norm_num at this
  refine ⟨π, hclosed, hnot_pmin, ?_, ?_⟩
  · intro M hMp hinit heq
    classical
    apply hnot_pmin
    rw [FinMarkovChain.hasMinProb_iff]
    intro s t hpos
    rw [← heq] at hpos ⊢
    rw [M.restrictReachable_trans hinit] at hpos ⊢
    split_ifs at hpos ⊢ with hr
    · exact (FinMarkovChain.hasMinProb_iff M _).mp hMp s t hpos
    · exact absurd hpos (lt_irrefl 0)
  · let M : FinMarkovChain (Fin 2) :=
      { states := Finset.univ
        trans := fun s t =>
          if s = 0 then (if t = 0 then 3 / 5 else 2 / 5) else (if t = 0 then 1 else 0)
        init := fun s => if s = 0 then 1 else 0
        trans_nonneg := fun s t => by fin_cases s <;> fin_cases t <;> norm_num
        trans_eq_zero_of_not_mem := fun s t h => by simp at h
        trans_sum_eq_one := fun s _ => by
          fin_cases s
          · simp [Fin.sum_univ_two]; norm_num
          · simp
        init_nonneg := fun s => by fin_cases s <;> norm_num
        init_eq_zero_of_not_mem := fun s h => by simp at h
        init_sum_eq_one := by simp }
    refine ⟨M, ?_, ?_⟩
    · rw [FinMarkovChain.hasMinProb_iff]
      intro s t hpos
      fin_cases s <;> fin_cases t <;> simp [M] at hpos ⊢ <;> norm_num
    · rw [FinMarkovChain.likelihood_pos_iff]
      refine ⟨by simp [M, FinTrace.first_mk, π, seq], fun i => ?_⟩
      fin_cases i <;> simp [M, π, seq]

/-- **Counterexample 2 to literal restricted `thm:mlk` (product-chain tying obstruction)**:
Using the 2-state DRA `A` for `F G P` from Figure 1 (`main.tex:452-462`) and 2 base states
`{0, 1}` (`P = {0}`), there is a closed valid product trace `π` (modeled on the `{f, f•, g}`
tail of `π₃` in Example 2 / Figure 2) generated with positive likelihood by a product chain
`M_base.product A interp`, yet no product chain `M_base.product A interp` satisfies
`(M_base.product A interp)|_{r₀} = M_π` because `P_π((false, 0), (true, 0)) = 1/2 ≠ 2/3 =
P_π((true, 0), (true, 0))`. -/
theorem mlk_counterexample_product :
    let A : DRA Bool (Set Unit) :=
      { start := false
        tr := fun _ l => @decide (() ∈ l) (Classical.propDecidable _)
        accept := {({true}, {false})} }
    let interp : Unit → Set (Fin 2) := fun _ => {0}
    ∃ (π : FinTrace (Bool × Fin 2)) (hclosed : π.IsClosed),
      A.IsProductTrace interp π ∧
      (∀ M_base : FinMarkovChain (Fin 2),
        ∀ hinit : (M_base.product A interp).init π.first = 1,
          (M_base.product A interp).restrictReachable π.first hinit ≠ inducedChain π hclosed) ∧
      (∃ M_base : FinMarkovChain (Fin 2),
        M_base.HasMinProb (1 / 2 : ℝ) ∧ 0 < (M_base.product A interp).likelihood π) := by
  classical
  intro A interp
  let s0 : Bool × Fin 2 := (false, 0)
  let s1 : Bool × Fin 2 := (true, 0)
  let s2 : Bool × Fin 2 := (true, 1)
  let seq : Fin 8 → Bool × Fin 2 := ![s0, s1, s1, s1, s2, s0, s2, s0]
  let π : FinTrace (Bool × Fin 2) := ⟨7, seq⟩
  have hclosed : π.IsClosed := FinTrace.isClosed_iff.mpr ⟨0, rfl⟩
  have hprod : A.IsProductTrace interp π := by
    rw [DRA.isProductTrace_iff]
    refine ⟨rfl, fun i => ?_⟩
    fin_cases i <;> simp [π, seq, s0, s1, s2, A, interp, LTLFormula.mem_labelOf]
  have hs0_mem : s0 ∈ π.states := FinTrace.mem_states_iff.mpr ⟨0, rfl⟩
  have hs1_mem : s1 ∈ π.states := FinTrace.mem_states_iff.mpr ⟨1, rfl⟩
  have htc0 : π.transCount s0 s1 = 1 := by
    rw [FinTrace.transCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 7 =>
        π.seq i.castSucc = s0 ∧ π.seq i.succ = s1) = {0} := by
      ext i; fin_cases i <;> simp [π, seq, s0, s1, s2]
    rw [hfilt, Finset.card_singleton]
  have hlc0 : π.leaveCount s0 = 2 := by
    rw [FinTrace.leaveCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 7 => π.seq i.castSucc = s0) = {0, 5} := by
      ext i; fin_cases i <;> simp [π, seq, s0, s1, s2]
    rw [hfilt]; decide
  have htc1 : π.transCount s1 s1 = 2 := by
    rw [FinTrace.transCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 7 =>
        π.seq i.castSucc = s1 ∧ π.seq i.succ = s1) = {1, 2} := by
      ext i; fin_cases i <;> simp [π, seq, s0, s1, s2]
    rw [hfilt]; decide
  have hlc1 : π.leaveCount s1 = 3 := by
    rw [FinTrace.leaveCount_eq_card]
    have hfilt : (Finset.univ.filter fun i : Fin 7 => π.seq i.castSucc = s1) = {1, 2, 3} := by
      ext i; fin_cases i <;> simp [π, seq, s0, s1, s2]
    rw [hfilt]; decide
  have hp0 : (inducedChain π hclosed).trans s0 s1 = 1 / 2 := by
    rw [inducedChain_trans_of_mem hclosed hs0_mem s1, htc0, hlc0]; norm_num
  have hp1 : (inducedChain π hclosed).trans s1 s1 = 2 / 3 := by
    rw [inducedChain_trans_of_mem hclosed hs1_mem s1, htc1, hlc1]; norm_num
  refine ⟨π, hclosed, hprod, ?_, ?_⟩
  · intro M_base hinit heq
    have hreach0 : DigraphReaches (M_base.product A interp).supportDigraph π.first s0 :=
      digraphReaches_refl _ _
    have hreach1 : DigraphReaches (M_base.product A interp).supportDigraph π.first s1 := by
      have hmem : s1 ∈ ((M_base.product A interp).restrictReachable π.first hinit).states := by
        rw [heq, inducedChain_states]; exact hs1_mem
      exact ((M_base.product A interp).mem_restrictReachable_states_iff hinit).mp hmem
    have h1 := congrArg (fun N => N.trans s0 s1) heq
    have h2 := congrArg (fun N => N.trans s1 s1) heq
    have hq0 : s1.1 = A.tr s0.1 (LTLFormula.labelOf interp s0.2) := by
      simp [s0, s1, A, interp, LTLFormula.mem_labelOf]
    have hq1 : s1.1 = A.tr s1.1 (LTLFormula.labelOf interp s1.2) := by
      simp [s1, A, interp, LTLFormula.mem_labelOf]
    rw [(M_base.product A interp).restrictReachable_trans hinit] at h1 h2
    simp only [hreach0, hreach1, and_self, ↓reduceIte,
      FinMarkovChain.product_trans_eq A interp M_base hq0, hp0] at h1
    simp only [hreach1, and_self, ↓reduceIte,
      FinMarkovChain.product_trans_eq A interp M_base hq1, hp1] at h2
    change M_base.trans 0 0 = 1 / 2 at h1
    change M_base.trans 0 0 = 2 / 3 at h2
    linarith
  · let M_base : FinMarkovChain (Fin 2) :=
      { states := Finset.univ
        trans := fun s t => if s = 0 then 1 / 2 else if t = 0 then 1 else 0
        init := fun s => if s = 0 then 1 else 0
        trans_nonneg := fun s t => by fin_cases s <;> fin_cases t <;> norm_num
        trans_eq_zero_of_not_mem := fun s t h => by simp at h
        trans_sum_eq_one := fun s _ => by fin_cases s <;> simp
        init_nonneg := fun s => by fin_cases s <;> norm_num
        init_eq_zero_of_not_mem := fun s h => by simp at h
        init_sum_eq_one := by simp }
    refine ⟨M_base, ?_, ?_⟩
    · rw [FinMarkovChain.hasMinProb_iff]
      intro s t hpos
      fin_cases s <;> fin_cases t <;> simp [M_base] at hpos ⊢
      norm_num
    · rw [FinMarkovChain.likelihood_pos_iff]
      refine ⟨?_, fun i => ?_⟩
      · rw [FinMarkovChain.product_init]
        simp [M_base, FinTrace.first_mk, π, seq, s0, A]
      · rw [FinMarkovChain.product_trans]
        fin_cases i <;> simp [M_base, π, seq, s0, s1, s2, A, interp, LTLFormula.mem_labelOf]

end Theorem2Counterexamples

end Papers.arxiv_2508_07963
