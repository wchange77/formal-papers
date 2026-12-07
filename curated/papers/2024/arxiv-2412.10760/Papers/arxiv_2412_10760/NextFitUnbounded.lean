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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unbounded Approximation Ratio of Next-Fit

This module formalizes Instance 1 (`\mathcal{I}_n`) and Lemma 1 (`main.tex:225-236`) of
Andre Berger, Arman Rouhani, and Marc Schröder, *Fixed Order Scheduling with Deadlines*
(`arXiv:2412.10760`): the Next-Fit algorithm has an unbounded approximation ratio, using `n`
machines while the optimal schedule uses only `2` machines on `\mathcal{I}_n` for all `n > 2`.

## Main definitions

* `Papers.arxiv_2412_10760.fibProc`: Fibonacci processing times `p_0 = 1`, `p_1 = 2`,
  `p_{j+2} = p_{j+1} + p_j` (corresponding to `1`-indexed `p_1 = 1, p_2 = 2`).
* `Papers.arxiv_2412_10760.fibDeadline`: deadlines `d_0 = 1`, `d_1 = 2`,
  `d_{j+2} = p_{j+2} + p_{j+1} - 1`.
* `Papers.arxiv_2412_10760.instance1`: the parametric instance `\mathcal{I}_n`.

## Main results

* `nfCount_instance1`: Next-Fit opens `n` machines on `\mathcal{I}_n`.
* `opt_instance1`: for all `n ≥ 2`, `OPT(\mathcal{I}_n) = 2`.
* `nextFit_unbounded_ratio` (Lemma 1): the ratio `NF(\mathcal{I}_n) / OPT(\mathcal{I}_n) = n / 2`
  exceeds every real bound `C` for sufficiently large `n > 2`.
-/

public section

namespace Papers.arxiv_2412_10760

/-- Processing times for Instance 1 (`0`-indexed): `p_0 = 1`, `p_1 = 2`,
`p_{j+2} = p_{j+1} + p_j`. -/
def fibProc : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | j + 2 => fibProc (j + 1) + fibProc j

/-- Deadlines for Instance 1 (`0`-indexed): `d_0 = 1`, `d_1 = 2`,
`d_{j+2} = p_{j+2} + p_{j+1} - 1`. -/
def fibDeadline : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | j + 2 => fibProc (j + 2) + fibProc (j + 1) - 1

theorem fibProc_pos : ∀ j, 0 < fibProc j
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    unfold fibProc
    have h1 := fibProc_pos (j + 1)
    have h2 := fibProc_pos j
    omega

theorem fibProc_le_fibDeadline : ∀ j, fibProc j ≤ fibDeadline j
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
    have hdef : fibDeadline (j + 2) = fibProc (j + 2) + fibProc (j + 1) - 1 := rfl
    have h1 := fibProc_pos (j + 1)
    omega

/-- Instance 1 (`\mathcal{I}_n`, `main.tex:225`): `n` jobs with Fibonacci processing times
`(p_1, d_1) = (1, 1)`, `(p_2, d_2) = (2, 2)`, and `(p_j, d_j) = (p_{j-1} + p_{j-2},
p_j + p_{j-1} - 1)` for `j > 2`. -/
def instance1 (n : ℕ) : Instance n where
  p j := fibProc j.val
  d j := fibDeadline j.val
  p_pos j := fibProc_pos j.val
  p_le_d j := fibProc_le_fibDeadline j.val

/-- Next-Fit opens a brand new machine for every job of `\mathcal{I}_n`. -/
theorem nfSchedule_instance1 (n : ℕ) (j : Fin n) :
    nfSchedule (instance1 n) j = j.val := by
  have heq : (fun k : Fin n => k.val) = nfSchedule (instance1 n) := by
    refine eq_nfSchedule_of_spec (instance1 n) (fun k => k.val) (fun _ => rfl) fun k hk => ?_
    have hpl : prefixLoad (instance1 n) (fun x : Fin n => x.val) ⟨k + 1, hk⟩ k = fibProc k := by
      rw [prefixLoad_eq_sum]
      have hfilt : Finset.univ.filter (fun r : Fin n => r < ⟨k + 1, hk⟩ ∧ r.val = k) =
          {⟨k, Nat.lt_of_succ_lt hk⟩} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨by change r.val < k + 1; omega, h⟩⟩
      rw [hfilt, Finset.sum_singleton]
      rfl
    rw [hpl]
    have hgt : (instance1 n).d ⟨k + 1, hk⟩ < fibProc k + (instance1 n).p ⟨k + 1, hk⟩ := by
      cases k with
      | zero =>
        change fibDeadline 1 < fibProc 0 + fibProc 1
        decide
      | succ m =>
        change fibDeadline (m + 2) < fibProc (m + 1) + fibProc (m + 2)
        have hdef : fibDeadline (m + 2) = fibProc (m + 2) + fibProc (m + 1) - 1 := rfl
        have hpos := fibProc_pos (m + 1)
        omega
    simp only [not_le_of_gt hgt, ↓reduceIte]
  exact (congrFun heq j).symm

/-- Next-Fit opens exactly `n` machines on `\mathcal{I}_n`. -/
theorem nfCount_instance1 (n : ℕ) : nfCount (instance1 n) = n := by
  rw [nfCount_eq_openMachineCount, openMachineCount_eq_card, openMachines_eq_image]
  have himg : Finset.univ.image (nfSchedule (instance1 n)) = Finset.range n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, nfSchedule_instance1]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩
  rw [himg, Finset.card_range]

private theorem sum_even_fibProc : ∀ m : ℕ,
    (∑ r ∈ Finset.range (m + 1), fibProc (2 * r)) = fibProc (2 * m + 1) - 1
  | 0 => by decide
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_even_fibProc m]
    have hstep : fibProc (2 * (m + 1) + 1) = fibProc (2 * (m + 1)) + fibProc (2 * m + 1) := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, h2]; rfl
    have hpos := fibProc_pos (2 * m + 1)
    omega

private theorem sum_odd_fibProc : ∀ m : ℕ,
    (∑ r ∈ Finset.range (m + 1), fibProc (2 * r + 1)) = fibProc (2 * m + 2) - 1
  | 0 => by decide
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_odd_fibProc m]
    have hstep : fibProc (2 * (m + 1) + 2) = fibProc (2 * (m + 1) + 1) + fibProc (2 * m + 2) := by
      have h1 : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
      have h2 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [h1, h2]; rfl
    have hpos := fibProc_pos (2 * m + 2)
    omega

private theorem parity_schedule_feasible (n : ℕ) :
    IsFeasibleSchedule (instance1 n)
      (fun j : Fin n => (⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
  rw [isFeasibleSchedule_iff]
  intro j
  let τ : Fin n → Fin 2 := fun k => ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  change completionTime (instance1 n) τ j ≤ fibDeadline j.val
  rw [completionTime_eq_sum]
  rcases Nat.even_or_odd' j.val with ⟨m, hm | hm⟩
  · -- Even index `j.val = 2 * m`
    have hsum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≤ j ∧ τ k = τ j), (instance1 n).p k) =
        ∑ r ∈ Finset.range (m + 1), fibProc (2 * r) := by
      let f : ℕ → Fin n := fun r =>
        if h : 2 * r < n then ⟨2 * r, h⟩ else j
      have hsub : Finset.univ.filter (fun k : Fin n => k ≤ j ∧ τ k = τ j) =
          (Finset.range (m + 1)).image f := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro ⟨hk_le, hmod⟩
          have hk_val : k.val ≤ 2 * m := by change k.val ≤ j.val at hk_le; omega
          have hmod' : k.val % 2 = j.val % 2 := by simpa [τ, Fin.ext_iff] using hmod
          have hev : k.val % 2 = 0 := by omega
          refine ⟨k.val / 2, by omega, ?_⟩
          have hlt : 2 * (k.val / 2) < n := by omega
          simp only [f, hlt, ↓reduceDIte]
          ext
          dsimp only
          omega
        · rintro ⟨r, hr, rfl⟩
          have hlt : 2 * r < n := by have := j.isLt; omega
          simp only [f, hlt, ↓reduceDIte]
          exact ⟨show 2 * r ≤ j.val by omega, Fin.ext (by dsimp [τ]; omega)⟩
      rw [hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : 2 * r < n := by
          have := Finset.mem_range.1 hr
          have := j.isLt
          omega
        simp only [f, hlt, ↓reduceDIte]
        rfl
      · intro r₁ hr₁ r₂ hr₂ hEq
        have h1 : 2 * r₁ < n := by
          have := Finset.mem_range.1 hr₁; have := j.isLt; omega
        have h2 : 2 * r₂ < n := by
          have := Finset.mem_range.1 hr₂; have := j.isLt; omega
        simp only [f, h1, h2, ↓reduceDIte, Fin.ext_iff] at hEq
        omega
    rw [hsum, sum_even_fibProc m, hm]
    cases m with
    | zero => decide
    | succ m' =>
      have heq : 2 * (m' + 1) = (2 * m') + 2 := by omega
      rw [heq]
      have hdef : fibDeadline (2 * m' + 2) = fibProc (2 * m' + 2) + fibProc (2 * m' + 1) - 1 := rfl
      have hstep : fibProc (2 * m' + 2 + 1) = fibProc (2 * m' + 2) + fibProc (2 * m' + 1) := rfl
      rw [hdef, hstep]
  · -- Odd index `j.val = 2 * m + 1`
    have hsum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≤ j ∧ τ k = τ j), (instance1 n).p k) =
        ∑ r ∈ Finset.range (m + 1), fibProc (2 * r + 1) := by
      let f : ℕ → Fin n := fun r =>
        if h : 2 * r + 1 < n then ⟨2 * r + 1, h⟩ else j
      have hsub : Finset.univ.filter (fun k : Fin n => k ≤ j ∧ τ k = τ j) =
          (Finset.range (m + 1)).image f := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro ⟨hk_le, hmod⟩
          have hk_val : k.val ≤ 2 * m + 1 := by change k.val ≤ j.val at hk_le; omega
          have hmod' : k.val % 2 = j.val % 2 := by simpa [τ, Fin.ext_iff] using hmod
          have hodd : k.val % 2 = 1 := by omega
          refine ⟨k.val / 2, by omega, ?_⟩
          have hlt : 2 * (k.val / 2) + 1 < n := by omega
          simp only [f, hlt, ↓reduceDIte]
          ext
          dsimp only
          omega
        · rintro ⟨r, hr, rfl⟩
          have hlt : 2 * r + 1 < n := by have := j.isLt; omega
          simp only [f, hlt, ↓reduceDIte]
          exact ⟨show 2 * r + 1 ≤ j.val by omega, Fin.ext (by dsimp [τ]; omega)⟩
      rw [hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : 2 * r + 1 < n := by
          have := Finset.mem_range.1 hr
          have := j.isLt
          omega
        simp only [f, hlt, ↓reduceDIte]
        rfl
      · intro r₁ hr₁ r₂ hr₂ hEq
        have h1 : 2 * r₁ + 1 < n := by
          have := Finset.mem_range.1 hr₁; have := j.isLt; omega
        have h2 : 2 * r₂ + 1 < n := by
          have := Finset.mem_range.1 hr₂; have := j.isLt; omega
        simp only [f, h1, h2, ↓reduceDIte, Fin.ext_iff] at hEq
        omega
    rw [hsum, sum_odd_fibProc m, hm]
    cases m with
    | zero => decide
    | succ m' =>
      have heq : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
      rw [heq]
      have hdef : fibDeadline (2 * m' + 1 + 2) =
          fibProc (2 * m' + 1 + 2) + fibProc (2 * m' + 1 + 1) - 1 := rfl
      have hstep : fibProc (2 * m' + 1 + 2 + 1) =
          fibProc (2 * m' + 1 + 2) + fibProc (2 * m' + 1 + 1) := rfl
      have h2 : 2 * (m' + 1) + 2 = 2 * m' + 1 + 2 + 1 := by omega
      rw [hdef, h2, hstep]

/-- For every `n ≥ 2`, the optimal schedule for `\mathcal{I}_n` uses exactly `2` machines. -/
theorem opt_instance1 {n : ℕ} (hn : 2 ≤ n) : opt (instance1 n) = 2 := by
  have hle : opt (instance1 n) ≤ 2 := opt_le_of_feasible_fin (parity_schedule_feasible n)
  have hge : 2 ≤ opt (instance1 n) := by
    by_contra hlt
    have hpos := opt_pos (by omega : 0 < n) (instance1 n)
    have h1 : opt (instance1 n) = 1 := by omega
    obtain ⟨τ, hfeas, _⟩ := exists_optimal_surjective_schedule (instance1 n)
    have hct := hfeas.le_deadline ⟨1, by omega⟩
    have hsame : τ ⟨0, by omega⟩ = τ ⟨1, by omega⟩ :=
      Fin.ext (by have := (τ ⟨0, by omega⟩).isLt; have := (τ ⟨1, by omega⟩).isLt; omega)
    have hmem0 : (⟨0, by omega⟩ : Fin n) ∈
        Finset.univ.filter (fun k : Fin n => k ≤ ⟨1, by omega⟩ ∧ τ k = τ ⟨1, by omega⟩) := by
      simp [hsame]
    have hmem1 : (⟨1, by omega⟩ : Fin n) ∈
        Finset.univ.filter (fun k : Fin n => k ≤ ⟨1, by omega⟩ ∧ τ k = τ ⟨1, by omega⟩) := by
      simp
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun k : Fin n => k ≤ ⟨1, by omega⟩ ∧ τ k = τ ⟨1, by omega⟩) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := (instance1 n).p) hpair
    rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at hsum
    rw [← completionTime_eq_sum] at hsum
    change fibProc 0 + fibProc 1 ≤ completionTime (instance1 n) τ ⟨1, by omega⟩ at hsum
    change completionTime (instance1 n) τ ⟨1, by omega⟩ ≤ fibDeadline 1 at hct
    have h0 : fibProc 0 = 1 := rfl
    have h1p : fibProc 1 = 2 := rfl
    have hd1 : fibDeadline 1 = 2 := rfl
    omega
  omega

/-- Exact approximation ratio of Next-Fit on `\mathcal{I}_n` for `n > 2`: `NF / OPT = n / 2`. -/
theorem nf_ratio_instance1 {n : ℕ} (hn : 2 < n) :
    (nfCount (instance1 n) : ℝ) / (opt (instance1 n) : ℝ) = (n : ℝ) / 2 := by
  rw [nfCount_instance1 n, opt_instance1 (le_of_lt hn)]
  norm_num

/-- **Lemma 1** (`main.tex:231-233`): Next-Fit has an unbounded approximation ratio on the
parametric instance family `\mathcal{I}_n` (`n > 2`). -/
theorem nextFit_unbounded_ratio (C : ℝ) :
    ∃ n : ℕ, 2 < n ∧ C < (nfCount (instance1 n) : ℝ) / (opt (instance1 n) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * max C 2)
  refine ⟨max m 3, by omega, ?_⟩
  rw [nf_ratio_instance1 (by omega)]
  have hm_le : (m : ℝ) ≤ (max m 3 : ℕ) := by exact_mod_cast le_max_left m 3
  have hC : C ≤ max C 2 := le_max_left C 2
  linarith

end Papers.arxiv_2412_10760
