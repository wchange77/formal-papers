module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Berger, Arman Rouhani, Marc Schröder,
   "Fixed Order Scheduling with Deadlines", arXiv:2412.10760, https://arxiv.org/abs/2412.10760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10760.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# First-Fit Approximation Factors for a Limited Number of Machines

This module formalizes Section 3.3 (`main.tex:418-424`) and Appendix A.3 (`main.tex:700-864`) of
Andre Berger, Arman Rouhani, and Marc Schröder, *Fixed Order Scheduling with Deadlines*
(`arXiv:2412.10760`), for an arbitrary fixed job order when the optimal schedule uses at most
two or at most three machines.

## Main results

* `lemma_24` (Lemma 3, `main.tex:726-728`): in a minimal instance with
  `OPT(I) = 2` and `FF(I) = 4`, First-Fit assigns every job `b ∈ X*_1` (on optimal machine `0`
  after `a = max (J*_0 ∩ J_2)`) to the first machine `0`.
* `ffCount_le_three_of_opt_le_two`, `ffCount_three_halves_approx_of_opt_le_two` (Theorem 5,
  `main.tex:418, 705`): First-Fit is a `3/2`-approximation when `OPT(I) ≤ 2`.
* `ffCount_le_six_of_opt_le_three`, `ffCount_two_approx_of_opt_le_three` (Theorem 6,
  `main.tex:422, 783`): First-Fit is a `2`-approximation when `OPT(I) ≤ 3`.
-/

public section

namespace Papers.arxiv_2412_10760

/-! ### Shared load-rejection inequality helper -/

/-- Whenever job `x` is assigned to optimal machine `i` under a feasible schedule `τ` and is
rejected from First-Fit machine `m < ffSchedule I x`, combining feasibility of `τ` and rejection
by First-Fit gives `L*_i + ∑_{j > x, ff j = m} p_j < L_m + p_x + ∑_{j > x, τ j = i} p_j`. -/
private theorem optLoad_add_ffSuffix_lt {n k : ℕ} {I : Instance n} {τ : Fin n → Fin k}
    (hfeas : IsFeasibleSchedule I τ) (x : Fin n) (i : Fin k) (m : ℕ)
    (hτx : τ x = i) (hm : m < ffSchedule I x) :
    machineLoad I τ i +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => x < j ∧ ffSchedule I j = m), I.p j <
    machineLoad I (ffSchedule I) m + I.p x +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => x < j ∧ τ j = i), I.p j := by
  have hopt := machineLoad_eq_completionTime_add_suffix I τ x
  rw [hτx] at hopt
  have hct : completionTime I τ x ≤ I.d x := hfeas.le_deadline x
  have hrej : I.d x < prefixLoad I (ffSchedule I) x m + I.p x := ffSchedule_minimal I x hm
  have hff := machineLoad_eq_prefixLoad_add_suffix I (ffSchedule I) x m (by omega)
  omega

/-- For a minimal instance whose last job `n - 1` is alone on machine `M - 1` in First-Fit,
if `τ (n - 1) = i`, then `L*_i < L_m + p_{n - 1}` for every `m < M - 1`. -/
private theorem lastJob_optLoad_lt {n k M : ℕ} {I : Instance n} (hn : 0 < n)
    (hlast_ff : ∀ j : Fin n, ffSchedule I j = M ↔ j.val = n - 1)
    {τ : Fin n → Fin k} (hfeas : IsFeasibleSchedule I τ) {i : Fin k}
    (hτlast : τ ⟨n - 1, by omega⟩ = i) {m : ℕ} (hm : m < M) :
    machineLoad I τ i < machineLoad I (ffSchedule I) m + I.p ⟨n - 1, by omega⟩ := by
  set jlast : Fin n := ⟨n - 1, by omega⟩
  have hff_last : ffSchedule I jlast = M := (hlast_ff jlast).2 rfl
  have hlt := optLoad_add_ffSuffix_lt hfeas jlast i m hτlast (by omega)
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n => jlast < j ∧ τ j = i), I.p j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hgt : jlast < j := (Finset.mem_filter.1 hj).2.1
    have hjlt := j.isLt
    change n - 1 < j.val at hgt
    omega
  rw [hzero, add_zero] at hlt
  omega

/-- Summing `machineLoad` over a subset `S ⊆ Finset.range M` is bounded by `∑_{m < M} L_m`. -/
private theorem sum_subset_range_load {n M : ℕ} (I : Instance n) (S : Finset ℕ)
    (hsub : S ⊆ Finset.range M) :
    ∑ m ∈ S, machineLoad I (ffSchedule I) m ≤
      ∑ m ∈ Finset.range M, machineLoad I (ffSchedule I) m :=
  Finset.sum_le_sum_of_subset hsub

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Lemma 3 and Theorem 5: `OPT(I) ≤ 2` (`3/2`-approximation) -/

/-- **Lemma 3** (`\label{lm:24}`, `main.tex:726-728`): in a minimal instance with `OPT(I) = 2`,
`FF(I) = 4`, last job alone on machine `3` and assigned to optimal machine `1`, if `a` bounds
all jobs in `J*_0 ∩ J_2` (in particular, if `a` is the lowest-priority job in `J*_0 ∩ J_2`),
then First-Fit schedules every job `b ∈ X*_0` (`τ b = 0` and `a < b`) on machine `0`. -/
theorem lemma_24 {n : ℕ} {I : Instance n} (hn : 0 < n)
    (hff : ffCount I = 4)
    (hlast_ff : ∀ j : Fin n, ffSchedule I j = 3 ↔ j.val = n - 1)
    {τ : Fin n → Fin 2} (hfeas : IsFeasibleSchedule I τ)
    (hτlast : τ ⟨n - 1, by omega⟩ = 1)
    {a : Fin n}
    (ha_max : ∀ j : Fin n, τ j = 0 → ffSchedule I j = 2 → j ≤ a)
    {b : Fin n} (hb_opt : τ b = 0) (hab : a < b) :
    ffSchedule I b = 0 := by
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hlt2 : machineLoad I τ 1 < machineLoad I (ffSchedule I) 2 + I.p jlast :=
    lastJob_optLoad_lt hn hlast_ff hfeas hτlast (by decide : 2 < 3)
  -- Equation (eq:242): `∑_{J*_1 ∩ J_0} p + ∑_{J*_1 ∩ J_1} p < ∑_{J*_0 ∩ J_2} p`
  have heq242 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 0), I.p j +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 1), I.p j <
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 0 ∧ ffSchedule I j = 2), I.p j := by
    have hL1_star : machineLoad I τ 1 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 0), I.p j +
         ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 1), I.p j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2), I.p j +
         I.p jlast) := by
      rw [machineLoad_eq_sum]
      have hpart : machineJobs τ 1 =
          ((Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 0) ∪
            Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 1)) ∪
           (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2) ∪ {jlast})) := by
        ext j
        simp only [mem_machineJobs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · intro hj
          have hlt4 : ffSchedule I j < 4 := by rw [← hff]; exact ffSchedule_lt_ffCount I j
          interval_cases h : ffSchedule I j
          · exact Or.inl (Or.inl ⟨hj, rfl⟩)
          · exact Or.inl (Or.inr ⟨hj, rfl⟩)
          · exact Or.inr (Or.inl ⟨hj, rfl⟩)
          · exact Or.inr (Or.inr (Fin.ext ((hlast_ff j).1 h)))
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | rfl))
          · exact h
          · exact h
          · exact h
          · exact hτlast
      have hd01 : Disjoint
          (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 0))
          (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega
      have hd23 : Disjoint
          (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2)) {jlast} := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_singleton] at h2; subst h2
        have := (Finset.mem_filter.1 h1).2.2
        have := (hlast_ff jlast).2 rfl
        omega
      have hd_all : Disjoint
          (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 0) ∪
           Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 1))
          (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2) ∪ {jlast}) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at h1 h2
        rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases h2 with ⟨_, h2⟩ | rfl
        · omega
        · have := (hlast_ff jlast).2 rfl; omega
        · omega
        · have := (hlast_ff jlast).2 rfl; omega
      rw [hpart, Finset.sum_union hd_all, Finset.sum_union hd01, Finset.sum_union hd23,
        Finset.sum_singleton]
    have hL2 : machineLoad I (ffSchedule I) 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 0 ∧ ffSchedule I j = 2), I.p j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2), I.p j := by
      rw [machineLoad_eq_sum]
      have hpart : machineJobs (ffSchedule I) 2 =
          Finset.univ.filter (fun j : Fin n => τ j = 0 ∧ ffSchedule I j = 2) ∪
          Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2) := by
        ext j
        simp only [mem_machineJobs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          rcases fin2_eq_zero_or_one (τ j) with h | h
          · exact Or.inl ⟨h, hj⟩
          · exact Or.inr ⟨h, hj⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin n => τ j = 0 ∧ ffSchedule I j = 2))
          (Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 2)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.1 h1).2.1
        have := (Finset.mem_filter.1 h2).2.1
        rw [‹τ j = 0›] at ‹τ j = 1›
        exact absurd ‹(0 : Fin 2) = 1› (by decide)
      rw [hpart, Finset.sum_union hdisj]
    omega
  -- Assume by contradiction `ffSchedule I b ≠ 0`
  by_contra hne0
  have hpos_ff : 0 < ffSchedule I b := Nat.pos_of_ne_zero hne0
  have hfit_b : prefixLoad I τ b 0 + I.p b ≤ I.d b := by
    rw [← hb_opt, ← completionTime_eq_prefixLoad_add]
    exact hfeas.le_deadline b
  have hrej_b : I.d b < prefixLoad I (ffSchedule I) b 0 + I.p b :=
    ffSchedule_minimal I b hpos_ff
  have hpl_lt : prefixLoad I τ b 0 < prefixLoad I (ffSchedule I) b 0 := by omega
  -- Split `prefixLoad I τ b 0` and `prefixLoad I (ffSchedule I) b 0`
  have hsplit_opt : prefixLoad I τ b 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < b ∧ τ j = 0 ∧ ffSchedule I j = 0), I.p j +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < b ∧ τ j = 0 ∧ ffSchedule I j ≠ 0), I.p j := by
    rw [prefixLoad_eq_sum, ← Finset.sum_union]
    · congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h0 : ffSchedule I j = 0 <;> simp [h0]
    · rw [Finset.disjoint_left]; intro j h1 h2
      exact (Finset.mem_filter.1 h2).2.2.2 (Finset.mem_filter.1 h1).2.2.2
  have hsplit_ff : prefixLoad I (ffSchedule I) b 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < b ∧ τ j = 0 ∧ ffSchedule I j = 0), I.p j +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < b ∧ τ j = 1 ∧ ffSchedule I j = 0), I.p j := by
    rw [prefixLoad_eq_sum, ← Finset.sum_union]
    · congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hlt, h0⟩
        rcases fin2_eq_zero_or_one (τ j) with h | h
        · exact Or.inl ⟨hlt, h, h0⟩
        · exact Or.inr ⟨hlt, h, h0⟩
      · rintro (⟨hlt, _, h0⟩ | ⟨hlt, _, h0⟩) <;> exact ⟨hlt, h0⟩
    · rw [Finset.disjoint_left]; intro j h1 h2
      have h1' := (Finset.mem_filter.1 h1).2.2.1
      have h2' := (Finset.mem_filter.1 h2).2.2.1
      rw [h1'] at h2'; exact absurd h2' (by decide)
  -- Every job in `J*_0 ∩ J_2` satisfies `j ≤ a < b` and `ff j = 2 ≠ 0`
  have hsub_left :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 0 ∧ ffSchedule I j = 2), I.p j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < b ∧ τ j = 0 ∧ ffSchedule I j ≠ 0), I.p j := by
    refine Finset.sum_le_sum_of_subset ?_
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨lt_of_le_of_lt (ha_max j hj.1 hj.2) hab, hj.1, by omega⟩
  have hsub_right :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < b ∧ τ j = 1 ∧ ffSchedule I j = 0), I.p j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => τ j = 1 ∧ ffSchedule I j = 0), I.p j := by
    refine Finset.sum_le_sum_of_subset ?_
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.2.1, hj.2.2⟩
  omega

/-- **Theorem 5 (Machine Bound)** (`\label{th:FF=2-4}`, `main.tex:418, 705`): if `OPT(I) ≤ 2`,
then First-Fit opens at most `3` machines (`FF(I) < 4`). -/
theorem ffCount_le_three_of_opt_le_two {n : ℕ} {I : Instance n} (hopt : opt I ≤ 2) :
    ffCount I ≤ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(ffCount_eq_zero_iff I).2 rfl]; omega
  have hopt_pos := opt_pos hn I
  rcases eq_or_lt_of_le hopt with hopt2 | hopt1
  · by_contra hgt
    have hge4 : 4 ≤ ffCount I := by omega
    obtain ⟨len, hlen, hlen_pos, hff_pre, hlast_ff⟩ :=
      exists_minimal_prefix_ffCount I (t := 4) (by decide) hge4
    set I₀ := I.take len hlen
    have hopt₀_le : opt I₀ ≤ 2 := le_trans (opt_take_le I hlen) (le_of_eq hopt2)
    have hopt₀_pos : 0 < opt I₀ := opt_pos hlen_pos I₀
    have hopt₀_eq : opt I₀ = 2 := by
      by_contra hne
      have h1 : opt I₀ = 1 := by omega
      have := ffCount_eq_one_of_opt_eq_one h1
      omega
    obtain ⟨τ₀, hfeas₀, _⟩ := exists_optimal_surjective_schedule I₀
    let jlast : Fin len := ⟨len - 1, by omega⟩
    let τ₁ : Fin len → Fin 2 := fun j => Fin.cast hopt₀_eq (τ₀ j)
    have hfeas₁ : IsFeasibleSchedule I₀ τ₁ :=
      isFeasibleSchedule_comp_injective hfeas₀ (Fin.cast_injective hopt₀_eq)
    -- WLOG `τ jlast = 1` (swap `0` and `1` if needed)
    let σ : Equiv.Perm (Fin 2) := if τ₁ jlast = 1 then Equiv.refl _ else Equiv.swap 0 1
    let τ : Fin len → Fin 2 := σ ∘ τ₁
    have hfeas : IsFeasibleSchedule I₀ τ :=
      isFeasibleSchedule_comp_injective hfeas₁ σ.injective
    have hτlast : τ jlast = 1 := by
      dsimp only [τ, σ, Function.comp_apply]
      split_ifs with h
      · exact h
      · have h0 : τ₁ jlast = 0 := (fin2_eq_zero_or_one (τ₁ jlast)).resolve_right h
        rw [h0]
        rfl
    have hlt1 : machineLoad I₀ τ 1 < machineLoad I₀ (ffSchedule I₀) 1 + I₀.p jlast :=
      lastJob_optLoad_lt hlen_pos hlast_ff hfeas hτlast (by decide : 1 < 3)
    have hlt2 : machineLoad I₀ τ 1 < machineLoad I₀ (ffSchedule I₀) 2 + I₀.p jlast :=
      lastJob_optLoad_lt hlen_pos hlast_ff hfeas hτlast (by decide : 2 < 3)
    -- Show `J*_0 ∩ J_2` is nonempty
    let S02 : Finset (Fin len) :=
      Finset.univ.filter (fun j => τ j = 0 ∧ ffSchedule I₀ j = 2)
    have hS02_ne : S02.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : insert jlast (machineJobs (ffSchedule I₀) 2) ⊆ machineJobs τ 1 := by
        intro j hj
        simp only [Finset.mem_insert, mem_machineJobs] at hj ⊢
        rcases hj with rfl | hj2
        · exact hτlast
        · rcases fin2_eq_zero_or_one (τ j) with h | h
          · exfalso
            have hmem : j ∈ S02 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hj2⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty j hmem
          · exact h
      have hjlast_not : jlast ∉ machineJobs (ffSchedule I₀) 2 := by
        rw [mem_machineJobs]
        have := (hlast_ff jlast).2 rfl
        omega
      have hsum := Finset.sum_le_sum_of_subset (f := I₀.p) hsub
      rw [Finset.sum_insert hjlast_not, ← machineLoad_eq_sum, ← machineLoad_eq_sum] at hsum
      omega
    let a : Fin len := S02.max' hS02_ne
    have ha_mem : a ∈ S02 := Finset.max'_mem S02 hS02_ne
    have ha_opt : τ a = 0 := (Finset.mem_filter.1 ha_mem).2.1
    have ha_ff : ffSchedule I₀ a = 2 := (Finset.mem_filter.1 ha_mem).2.2
    have ha_max : ∀ j : Fin len, τ j = 0 → ffSchedule I₀ j = 2 → j ≤ a := fun j h1 h2 =>
      Finset.le_max' S02 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
    -- Apply Lemma 3: every `b ∈ X*_0` is on FF machine `0`
    have hX_sub : Finset.univ.filter (fun j : Fin len => a < j ∧ τ j = 0) ⊆
        Finset.univ.filter (fun j : Fin len => a < j ∧ ffSchedule I₀ j = 0) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨hb.1, lemma_24 hlen_pos hff_pre hlast_ff hfeas hτlast ha_max hb.2 hb.1⟩
    have hX_sum := Finset.sum_le_sum_of_subset (f := I₀.p) hX_sub
    have hlt0_raw := optLoad_add_ffSuffix_lt hfeas a 0 0 ha_opt (by omega : 0 < ffSchedule I₀ a)
    have hlt0 : machineLoad I₀ τ 0 < machineLoad I₀ (ffSchedule I₀) 0 + I₀.p a := by omega
    have hpa : I₀.p a ≤ machineLoad I₀ (ffSchedule I₀) 2 := by
      rw [← ha_ff]; exact p_le_machineLoad I₀ (ffSchedule I₀) a
    have hpj : I₀.p jlast ≤ machineLoad I₀ (ffSchedule I₀) 3 := by
      have hff3 : ffSchedule I₀ jlast = 3 := (hlast_ff jlast).2 rfl
      rw [← hff3]; exact p_le_machineLoad I₀ (ffSchedule I₀) jlast
    have hsum_opt : machineLoad I₀ τ 0 + machineLoad I₀ τ 1 = ∑ j : Fin len, I₀.p j := by
      have h := sum_machineLoad_eq_total I₀ τ
      rw [Fin.sum_univ_two] at h
      exact h
    have hsum_ff : machineLoad I₀ (ffSchedule I₀) 0 + machineLoad I₀ (ffSchedule I₀) 1 +
        machineLoad I₀ (ffSchedule I₀) 2 + machineLoad I₀ (ffSchedule I₀) 3 =
        ∑ j : Fin len, I₀.p j := by
      have h := sum_ffCount_machineLoad I₀
      rw [hff_pre] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
      exact h
    omega
  · have h1 : opt I = 1 := by omega
    rw [ffCount_eq_one_of_opt_eq_one h1]
    omega

/-- **Theorem 5 (`3/2`-Approximation)** (`\label{th:FF=2-4}`, `main.tex:418, 705`): whenever
`OPT(I) ≤ 2`, First-Fit achieves `2 * FF(I) ≤ 3 * OPT(I)` (ratio at most `3/2`). -/
theorem ffCount_three_halves_approx_of_opt_le_two {n : ℕ} {I : Instance n} (hopt : opt I ≤ 2) :
    2 * ffCount I ≤ 3 * opt I := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(ffCount_eq_zero_iff I).2 rfl]; omega
  have hpos := opt_pos hn I
  rcases eq_or_lt_of_le hopt with h2 | h1
  · have hle := ffCount_le_three_of_opt_le_two hopt
    omega
  · have hopt1 : opt I = 1 := by omega
    rw [ffCount_eq_one_of_opt_eq_one hopt1, hopt1]
    decide

/-- Real-valued ratio form of Theorem 5: if `0 < n` and `OPT(I) ≤ 2`, then
`FF(I) / OPT(I) ≤ 3 / 2`. -/
theorem ff_ratio_le_three_halves_of_opt_le_two {n : ℕ} {I : Instance n} (hn : 0 < n)
    (hopt : opt I ≤ 2) :
    (ffCount I : ℝ) / (opt I : ℝ) ≤ 3 / 2 := by
  have hpos : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast opt_pos hn I
  rw [div_le_iff₀ hpos]
  have hnat : (2 * ffCount I : ℝ) ≤ (3 * opt I : ℝ) := by
    exact_mod_cast ffCount_three_halves_approx_of_opt_le_two hopt
  linarith

/-! ### Theorem 6: `OPT(I) ≤ 3` (`2`-approximation) -/

/-- **Theorem 6 (Machine Bound)** (`\label{th:FF=last}`, `main.tex:422, 783`): if `OPT(I) ≤ 3`,
then First-Fit opens at most `6` machines (`FF(I) < 7`). -/
theorem ffCount_le_six_of_opt_le_three {n : ℕ} {I : Instance n} (hopt : opt I ≤ 3) :
    ffCount I ≤ 6 := by
  rcases le_or_gt (opt I) 2 with h2 | hgt2
  · exact le_trans (ffCount_le_three_of_opt_le_two h2) (by decide)
  have hopt3 : opt I = 3 := by omega
  by_contra hgt
  have hge7 : 7 ≤ ffCount I := by omega
  obtain ⟨len, hlen, hlen_pos, hff_pre, hlast_ff⟩ :=
    exists_minimal_prefix_ffCount I (t := 7) (by decide) hge7
  set I₀ := I.take len hlen
  have hopt₀_le : opt I₀ ≤ 3 := le_trans (opt_take_le I hlen) (le_of_eq hopt3)
  have hopt₀_eq : opt I₀ = 3 := by
    by_contra hne
    have hle2 : opt I₀ ≤ 2 := by omega
    have := ffCount_le_three_of_opt_le_two hle2
    omega
  obtain ⟨τ₀, hfeas₀, _⟩ := exists_optimal_surjective_schedule I₀
  let τ₁ : Fin len → Fin 3 := fun j => Fin.cast hopt₀_eq (τ₀ j)
  have hfeas₁ : IsFeasibleSchedule I₀ τ₁ :=
    isFeasibleSchedule_comp_injective hfeas₀ (Fin.cast_injective hopt₀_eq)
  -- Step 1: every optimal machine `i : Fin 3` has at least one job on FF machines `3..6`
  have hcrit_ne : ∀ i : Fin 3,
      (Finset.univ.filter (fun j : Fin len => τ₁ j = i ∧ 3 ≤ ffSchedule I₀ j)).Nonempty := by
    intro i
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let S : Finset (Fin len) := Finset.univ.filter (fun j => 3 ≤ ffSchedule I₀ j)
    let e : Fin S.card ↪o Fin len := S.orderEmbOfFin rfl
    have hff_sub : ffCount (I₀.sub e) = 4 := by
      have h := ffCount_tailMachines I₀ (q := 3) (by omega)
      dsimp only at h
      rw [h, hff_pre]
    have hmaps : ∀ j : Fin S.card, τ₁ (e j) ∈ (Finset.univ : Finset (Fin 3)).erase i := by
      intro j
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hge3 : 3 ≤ ffSchedule I₀ (e j) :=
        (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl j)).2
      have hmem : e j ∈ Finset.univ.filter (fun x : Fin len => τ₁ x = i ∧ 3 ≤ ffSchedule I₀ x) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, heq, hge3⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have hopt_sub : opt (I₀.sub e) ≤ 2 := by
      have hcard : ((Finset.univ : Finset (Fin 3)).erase i).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← hcard]
      exact opt_sub_le_card_of_maps_to hfeas₁ e hmaps
    have hcontra := ffCount_le_three_of_opt_le_two hopt_sub
    omega
  -- Step 2: define critical jobs `c*_i = max {j | τ₁ j = i ∧ ff j ≥ 3}` and sort machines
  let c₁ : Fin 3 → Fin len := fun i =>
    (Finset.univ.filter (fun j : Fin len => τ₁ j = i ∧ 3 ≤ ffSchedule I₀ j)).max' (hcrit_ne i)
  have hc₁_mem : ∀ i, τ₁ (c₁ i) = i ∧ 3 ≤ ffSchedule I₀ (c₁ i) := fun i =>
    (Finset.mem_filter.1 (Finset.max'_mem _ (hcrit_ne i))).2
  have hc₁_inj : Function.Injective c₁ := by
    intro a b hab
    have h1 := (hc₁_mem a).1; have h2 := (hc₁_mem b).1
    rw [hab] at h1; exact h1.symm.trans h2
  let σ : Equiv.Perm (Fin 3) := Tuple.sort c₁
  let τ : Fin len → Fin 3 := σ.symm ∘ τ₁
  have hfeas : IsFeasibleSchedule I₀ τ :=
    isFeasibleSchedule_comp_injective hfeas₁ σ.symm.injective
  let c : Fin 3 → Fin len := fun i => c₁ (σ i)
  have hc_opt : ∀ i, τ (c i) = i := fun i => by
    change σ.symm (τ₁ (c₁ (σ i))) = i
    rw [(hc₁_mem (σ i)).1, Equiv.symm_apply_apply]
  have hc_ge3 : ∀ i, 3 ≤ ffSchedule I₀ (c i) := fun i => (hc₁_mem (σ i)).2
  have hc_max : ∀ (i : Fin 3) (j : Fin len), τ j = i → 3 ≤ ffSchedule I₀ j → j ≤ c i := by
    intro i j hτj hge3
    have hτ₁ : τ₁ j = σ i := (Equiv.symm_apply_eq σ).1 hτj
    exact Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ₁, hge3⟩)
  have hc_strict : StrictMono c :=
    (Tuple.monotone_sort c₁).strictMono_of_injective (hc₁_inj.comp σ.injective)
  have hc01 : c 0 < c 1 := hc_strict (by decide : (0 : Fin 3) < 1)
  have hc12 : c 1 < c 2 := hc_strict (by decide : (1 : Fin 3) < 2)
  let jlast : Fin len := ⟨len - 1, by omega⟩
  have hjlast_ff : ffSchedule I₀ jlast = 6 := (hlast_ff jlast).2 rfl
  have hc2_eq : c 2 = jlast := by
    have hle : c 2 ≤ jlast := by
      change (c 2).val ≤ len - 1; have := (c 2).isLt; omega
    have hge : jlast ≤ c 2 := by
      have h1 : jlast ≤ c (τ jlast) := hc_max (τ jlast) jlast rfl (by omega)
      have h2 : c (τ jlast) ≤ c 2 := hc_strict.monotone (Fin.le_last _)
      exact le_trans h1 h2
    exact le_antisymm hle hge
  have hτlast : τ jlast = 2 := by rw [← hc2_eq]; exact hc_opt 2
  -- Equation (eq:371): `L*_2 < L_m + p_{jlast}` for every `m < 6`
  have heq371 : ∀ m < 6, machineLoad I₀ τ 2 < machineLoad I₀ (ffSchedule I₀) m + I₀.p jlast :=
    fun m hm => lastJob_optLoad_lt hlen_pos hlast_ff hfeas hτlast hm
  have hsum_opt : machineLoad I₀ τ 0 + machineLoad I₀ τ 1 + machineLoad I₀ τ 2 =
      ∑ j : Fin len, I₀.p j := by
    have h := sum_machineLoad_eq_total I₀ τ
    rw [Fin.sum_univ_three] at h
    exact h
  have hsum_ff : ∑ m ∈ Finset.range 7, machineLoad I₀ (ffSchedule I₀) m =
      ∑ j : Fin len, I₀.p j := by
    rw [← hff_pre]; exact sum_ffCount_machineLoad I₀
  have hff_c_lt6 : ∀ i : Fin 3, i ≠ 2 → ffSchedule I₀ (c i) < 6 := by
    intro i hi
    have hlt7 : ffSchedule I₀ (c i) < 7 := by rw [← hff_pre]; exact ffSchedule_lt_ffCount I₀ (c i)
    have hne6 : ffSchedule I₀ (c i) ≠ 6 := by
      intro h6
      have heq : c i = jlast := Fin.ext ((hlast_ff (c i)).1 h6)
      rw [← hc2_eq] at heq
      exact hi (hc_strict.injective heq)
    omega
  -- Split on Case (I) vs Case (II) (`main.tex:808, 836`)
  let W : Finset (Fin len) := Finset.univ.filter (fun j =>
    c 0 < j ∧ j < c 1 ∧ τ j = 0 ∧ (ffSchedule I₀ j = 1 ∨ ffSchedule I₀ j = 2))
  rcases W.eq_empty_or_nonempty with hW_empty | hW_ne
  · -- Case (II): no `j` with `c 0 < j < c 1`, `τ j = 0`, `ff j ∈ {1, 2}`
    have hr0_ge : 3 ≤ ffSchedule I₀ (c 0) := hc_ge3 0
    have hr0_lt : ffSchedule I₀ (c 0) < 6 := hff_c_lt6 0 (by decide)
    have hr1_ge : 3 ≤ ffSchedule I₀ (c 1) := hc_ge3 1
    have hr1_lt : ffSchedule I₀ (c 1) < 6 := hff_c_lt6 1 (by decide)
    set r0 := ffSchedule I₀ (c 0)
    set r1 := ffSchedule I₀ (c 1)
    let s : ℕ := if r0 ≠ 3 ∧ r1 ≠ 3 then 3 else if r0 ≠ 4 ∧ r1 ≠ 4 then 4 else 5
    have hs_ge : 3 ≤ s := by dsimp only [s]; split_ifs <;> omega
    have hs_lt : s < 6 := by dsimp only [s]; split_ifs <;> omega
    have hs_ne0 : s ≠ r0 := by dsimp only [s]; split_ifs <;> omega
    have hs_ne1 : s ≠ r1 := by dsimp only [s]; split_ifs <;> omega
    have h374 := optLoad_add_ffSuffix_lt hfeas (c 0) 0 0 (hc_opt 0) (by omega)
    have h375 := optLoad_add_ffSuffix_lt hfeas (c 1) 1 1 (hc_opt 1) (by omega)
    have h371s := heq371 s hs_lt
    -- Bound positive suffix sums by `T_0 ⊔ T_1 ⊔ J_2`
    set S0 := Finset.univ.filter (fun j : Fin len => c 0 < j ∧ τ j = 0)
    set S1 := Finset.univ.filter (fun j : Fin len => c 1 < j ∧ τ j = 1)
    set T0 := Finset.univ.filter (fun j : Fin len => c 0 < j ∧ ffSchedule I₀ j = 0)
    set T1 := Finset.univ.filter (fun j : Fin len => c 1 < j ∧ ffSchedule I₀ j = 1)
    let T2 := machineJobs (ffSchedule I₀) 2
    have hS_disj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro j h0 h1
      have := (Finset.mem_filter.1 h0).2.2; have := (Finset.mem_filter.1 h1).2.2
      rw [‹τ j = 0›] at ‹τ j = 1›; exact absurd ‹(0 : Fin 3) = 1› (by decide)
    have hT01 : Disjoint T0 T1 := by
      rw [Finset.disjoint_left]; intro j h0 h1
      have := (Finset.mem_filter.1 h0).2.2; have := (Finset.mem_filter.1 h1).2.2; omega
    have hT01_2 : Disjoint (T0 ∪ T1) T2 := by
      rw [Finset.disjoint_left]; intro j h01 h2
      rw [mem_machineJobs] at h2
      rcases Finset.mem_union.1 h01 with h0 | h1
      · have := (Finset.mem_filter.1 h0).2.2; omega
      · have := (Finset.mem_filter.1 h1).2.2; omega
    have hsub : S0 ∪ S1 ⊆ (T0 ∪ T1) ∪ T2 := by
      intro j hj
      rcases Finset.mem_union.1 hj with h0 | h1
      · rcases (Finset.mem_filter.1 h0).2 with ⟨hjgt, hj0⟩
        have hlt3 : ffSchedule I₀ j < 3 := by
          by_contra hge
          exact not_lt_of_ge (hc_max 0 j hj0 (Nat.le_of_not_lt hge)) hjgt
        interval_cases hffj : ffSchedule I₀ j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjgt, hffj⟩))
        · have hj_gt1 : c 1 < j := by
            rcases lt_trichotomy j (c 1) with hlt | heq | hgt
            · exfalso
              have hmem : j ∈ W := Finset.mem_filter.2
                ⟨Finset.mem_univ _, hjgt, hlt, hj0, Or.inl hffj⟩
              rw [hW_empty] at hmem; exact Finset.notMem_empty j hmem
            · exfalso; rw [heq, hc_opt 1] at hj0; exact absurd hj0 (by decide)
            · exact hgt
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_gt1, hffj⟩))
        · exact Finset.mem_union_right _ (mem_machineJobs.2 hffj)
      · rcases (Finset.mem_filter.1 h1).2 with ⟨hjgt, hj1⟩
        have hlt3 : ffSchedule I₀ j < 3 := by
          by_contra hge
          exact not_lt_of_ge (hc_max 1 j hj1 (Nat.le_of_not_lt hge)) hjgt
        interval_cases hffj : ffSchedule I₀ j
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans hc01 hjgt, hffj⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjgt, hffj⟩))
        · exact Finset.mem_union_right _ (mem_machineJobs.2 hffj)
    have hsum_ST : ∑ j ∈ S0, I₀.p j + ∑ j ∈ S1, I₀.p j ≤
        ∑ j ∈ T0, I₀.p j + ∑ j ∈ T1, I₀.p j + machineLoad I₀ (ffSchedule I₀) 2 := by
      have h := Finset.sum_le_sum_of_subset (f := I₀.p) hsub
      rw [Finset.sum_union hS_disj, Finset.sum_union hT01_2, Finset.sum_union hT01,
        ← machineLoad_eq_sum] at h
      exact h
    -- Bound `L_0 + L_1 + L_2 + L_s + p_{c0} + p_{c1} + p_{jlast} ≤ ∑_{m < 7} L_m`
    have hpj : I₀.p jlast ≤ machineLoad I₀ (ffSchedule I₀) 6 := by
      rw [← hjlast_ff]; exact p_le_machineLoad I₀ (ffSchedule I₀) jlast
    have hload_bound :
        machineLoad I₀ (ffSchedule I₀) 0 + machineLoad I₀ (ffSchedule I₀) 1 +
        machineLoad I₀ (ffSchedule I₀) 2 + machineLoad I₀ (ffSchedule I₀) s +
        I₀.p (c 0) + I₀.p (c 1) + I₀.p jlast ≤
        ∑ m ∈ Finset.range 7, machineLoad I₀ (ffSchedule I₀) m := by
      by_cases hreq : r0 = r1
      · -- Both `c 0` and `c 1` are distinct jobs on machine `r0`
        have hpair : I₀.p (c 0) + I₀.p (c 1) ≤ machineLoad I₀ (ffSchedule I₀) r0 := by
          rw [machineLoad_eq_sum]
          have hsub_p : ({c 0, c 1} : Finset (Fin len)) ⊆ machineJobs (ffSchedule I₀) r0 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_machineJobs.2 rfl
            · exact mem_machineJobs.2 hreq.symm
          have := Finset.sum_le_sum_of_subset (f := I₀.p) hsub_p
          rwa [Finset.sum_pair (ne_of_lt hc01)] at this
        have h6 : machineLoad I₀ (ffSchedule I₀) 0 + machineLoad I₀ (ffSchedule I₀) 1 +
            machineLoad I₀ (ffSchedule I₀) 2 + machineLoad I₀ (ffSchedule I₀) r0 +
            machineLoad I₀ (ffSchedule I₀) s + machineLoad I₀ (ffSchedule I₀) 6 ≤
            ∑ m ∈ Finset.range 7, machineLoad I₀ (ffSchedule I₀) m := by
          have hsub7 : ({0, 1, 2, r0, s, 6} : Finset ℕ) ⊆ Finset.range 7 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hle := sum_subset_range_load I₀ {0, 1, 2, r0, s, 6} hsub7
          rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hle
          omega
        omega
      · -- `r0 ≠ r1`: distinct machines `0, 1, 2, r0, r1, s, 6`
        have hp0 : I₀.p (c 0) ≤ machineLoad I₀ (ffSchedule I₀) r0 := p_le_machineLoad I₀ _ (c 0)
        have hp1 : I₀.p (c 1) ≤ machineLoad I₀ (ffSchedule I₀) r1 := p_le_machineLoad I₀ _ (c 1)
        have h7 : machineLoad I₀ (ffSchedule I₀) 0 + machineLoad I₀ (ffSchedule I₀) 1 +
            machineLoad I₀ (ffSchedule I₀) 2 + machineLoad I₀ (ffSchedule I₀) r0 +
            machineLoad I₀ (ffSchedule I₀) r1 + machineLoad I₀ (ffSchedule I₀) s +
            machineLoad I₀ (ffSchedule I₀) 6 ≤
            ∑ m ∈ Finset.range 7, machineLoad I₀ (ffSchedule I₀) m := by
          have hsub7 : ({0, 1, 2, r0, r1, s, 6} : Finset ℕ) ⊆ Finset.range 7 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hle := sum_subset_range_load I₀ {0, 1, 2, r0, r1, s, 6} hsub7
          rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_singleton] at hle
          omega
        omega
    omega
  · -- Case (I): `W` is nonempty; replace `c 0` with `c0' = max W`
    let c0' : Fin len := W.max' hW_ne
    have hc0'_mem : c0' ∈ W := Finset.max'_mem W hW_ne
    have hc0'_gt : c 0 < c0' := (Finset.mem_filter.1 hc0'_mem).2.1
    have hc0'_lt : c0' < c 1 := (Finset.mem_filter.1 hc0'_mem).2.2.1
    have hc0'_opt : τ c0' = 0 := (Finset.mem_filter.1 hc0'_mem).2.2.2.1
    have hc0'_ff : ffSchedule I₀ c0' = 1 ∨ ffSchedule I₀ c0' = 2 :=
      (Finset.mem_filter.1 hc0'_mem).2.2.2.2
    have hc0'_max : ∀ j : Fin len, j ∈ W → j ≤ c0' := fun j hj => Finset.le_max' W j hj
    set a := ffSchedule I₀ c0'
    let b : ℕ := if a = 1 then 2 else 1
    have ha_bounds : a = 1 ∨ a = 2 := hc0'_ff
    have hb_bounds : b = 1 ∨ b = 2 := by dsimp only [b]; split_ifs <;> omega
    have hab_ne : a ≠ b := by dsimp only [b]; split_ifs <;> omega
    set r1 := ffSchedule I₀ (c 1)
    have hr1_ge : 3 ≤ r1 := hc_ge3 1
    have hr1_lt : r1 < 6 := hff_c_lt6 1 (by decide)
    let s : ℕ := if r1 = 3 then 4 else 3
    have hs_ge : 3 ≤ s := by dsimp only [s]; split_ifs <;> omega
    have hs_lt : s < 6 := by dsimp only [s]; split_ifs <;> omega
    have hs_ne : s ≠ r1 := by dsimp only [s]; split_ifs <;> omega
    have h372 := optLoad_add_ffSuffix_lt hfeas c0' 0 0 hc0'_opt (by omega)
    have h373 := optLoad_add_ffSuffix_lt hfeas (c 1) 1 b (hc_opt 1) (by omega)
    have h371s := heq371 s hs_lt
    -- Bound `{c0'} ⊔ S0 ⊔ S1 ⊆ T0 ⊔ Tb ⊔ Ja`
    set S0 := Finset.univ.filter (fun j : Fin len => c0' < j ∧ τ j = 0)
    set S1 := Finset.univ.filter (fun j : Fin len => c 1 < j ∧ τ j = 1)
    set T0 := Finset.univ.filter (fun j : Fin len => c0' < j ∧ ffSchedule I₀ j = 0)
    set Tb := Finset.univ.filter (fun j : Fin len => c 1 < j ∧ ffSchedule I₀ j = b)
    let Ta := machineJobs (ffSchedule I₀) a
    have hS01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro j h0 h1
      have := (Finset.mem_filter.1 h0).2.2; have := (Finset.mem_filter.1 h1).2.2
      rw [‹τ j = 0›] at ‹τ j = 1›; exact absurd ‹(0 : Fin 3) = 1› (by decide)
    have hc0'_not : c0' ∉ S0 ∪ S1 := by
      intro hmem
      rcases Finset.mem_union.1 hmem with h0 | h1
      · exact lt_irrefl c0' (Finset.mem_filter.1 h0).2.1
      · exact not_lt_of_gt hc0'_lt (Finset.mem_filter.1 h1).2.1
    have hT0b : Disjoint T0 Tb := by
      rw [Finset.disjoint_left]; intro j h0 hb
      have := (Finset.mem_filter.1 h0).2.2; have := (Finset.mem_filter.1 hb).2.2; omega
    have hT0b_a : Disjoint (T0 ∪ Tb) Ta := by
      rw [Finset.disjoint_left]; intro j h0b ha
      rw [mem_machineJobs] at ha
      rcases Finset.mem_union.1 h0b with h0 | hb
      · have := (Finset.mem_filter.1 h0).2.2; omega
      · have := (Finset.mem_filter.1 hb).2.2; omega
    have hsub : insert c0' (S0 ∪ S1) ⊆ (T0 ∪ Tb) ∪ Ta := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj01
      · exact Finset.mem_union_right _ (mem_machineJobs.2 rfl)
      · rcases Finset.mem_union.1 hj01 with h0 | h1
        · rcases (Finset.mem_filter.1 h0).2 with ⟨hjgt, hj0⟩
          have hlt3 : ffSchedule I₀ j < 3 := by
            by_contra hge
            exact not_lt_of_ge (hc_max 0 j hj0 (Nat.le_of_not_lt hge)) (lt_trans hc0'_gt hjgt)
          by_cases h0f : ffSchedule I₀ j = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjgt, h0f⟩))
          · by_cases haf : ffSchedule I₀ j = a
            · exact Finset.mem_union_right _ (mem_machineJobs.2 haf)
            · have hbf : ffSchedule I₀ j = b := by omega
              have hj_gt1 : c 1 < j := by
                rcases lt_trichotomy j (c 1) with hlt | heq | hgt
                · exfalso
                  have hmem : j ∈ W := Finset.mem_filter.2
                    ⟨Finset.mem_univ _, lt_trans hc0'_gt hjgt, hlt, hj0, by omega⟩
                  exact not_lt_of_ge (hc0'_max j hmem) hjgt
                · exfalso; rw [heq, hc_opt 1] at hj0; exact absurd hj0 (by decide)
                · exact hgt
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_gt1, hbf⟩))
        · rcases (Finset.mem_filter.1 h1).2 with ⟨hjgt, hj1⟩
          have hlt3 : ffSchedule I₀ j < 3 := by
            by_contra hge
            exact not_lt_of_ge (hc_max 1 j hj1 (Nat.le_of_not_lt hge)) hjgt
          by_cases h0f : ffSchedule I₀ j = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans hc0'_lt hjgt, h0f⟩))
          · by_cases haf : ffSchedule I₀ j = a
            · exact Finset.mem_union_right _ (mem_machineJobs.2 haf)
            · have hbf : ffSchedule I₀ j = b := by omega
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjgt, hbf⟩))
    have hsum_ST : I₀.p c0' + (∑ j ∈ S0, I₀.p j + ∑ j ∈ S1, I₀.p j) ≤
        ∑ j ∈ T0, I₀.p j + ∑ j ∈ Tb, I₀.p j + machineLoad I₀ (ffSchedule I₀) a := by
      have h := Finset.sum_le_sum_of_subset (f := I₀.p) hsub
      rw [Finset.sum_insert hc0'_not, Finset.sum_union hS01,
        Finset.sum_union hT0b_a, Finset.sum_union hT0b, ← machineLoad_eq_sum] at h
      exact h
    have hp1 : I₀.p (c 1) ≤ machineLoad I₀ (ffSchedule I₀) r1 := p_le_machineLoad I₀ _ (c 1)
    have hpj : I₀.p jlast ≤ machineLoad I₀ (ffSchedule I₀) 6 := by
      rw [← hjlast_ff]; exact p_le_machineLoad I₀ (ffSchedule I₀) jlast
    have h6 : machineLoad I₀ (ffSchedule I₀) 0 + machineLoad I₀ (ffSchedule I₀) a +
        machineLoad I₀ (ffSchedule I₀) b + machineLoad I₀ (ffSchedule I₀) r1 +
        machineLoad I₀ (ffSchedule I₀) s + machineLoad I₀ (ffSchedule I₀) 6 ≤
        ∑ m ∈ Finset.range 7, machineLoad I₀ (ffSchedule I₀) m := by
      have hsub7 : ({0, a, b, r1, s, 6} : Finset ℕ) ⊆ Finset.range 7 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hle := sum_subset_range_load I₀ {0, a, b, r1, s, 6} hsub7
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hle
      omega
    omega

/-- **Theorem 6 (`2`-Approximation)** (`\label{th:FF=last}`, `main.tex:422, 783`): whenever
`OPT(I) ≤ 3`, First-Fit achieves `FF(I) ≤ 2 * OPT(I)`. -/
theorem ffCount_two_approx_of_opt_le_three {n : ℕ} {I : Instance n} (hopt : opt I ≤ 3) :
    ffCount I ≤ 2 * opt I := by
  rcases le_or_gt (opt I) 2 with h2 | hgt2
  · have := ffCount_three_halves_approx_of_opt_le_two h2
    omega
  · have hle := ffCount_le_six_of_opt_le_three hopt
    omega

/-- Real-valued ratio form of Theorem 6: if `0 < n` and `OPT(I) ≤ 3`, then
`FF(I) / OPT(I) ≤ 2`. -/
theorem ff_ratio_le_two_of_opt_le_three {n : ℕ} {I : Instance n} (hn : 0 < n)
    (hopt : opt I ≤ 3) :
    (ffCount I : ℝ) / (opt I : ℝ) ≤ 2 := by
  have hpos : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast opt_pos hn I
  rw [div_le_iff₀ hpos]
  have hnat : (ffCount I : ℝ) ≤ (2 * opt I : ℝ) := by
    exact_mod_cast ffCount_two_approx_of_opt_le_three hopt
  linarith

end Papers.arxiv_2412_10760
