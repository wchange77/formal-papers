module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Baumgartner, Sicco Verwer, "PDFA
   Distillation via String Probability Queries", arXiv:2406.18328,
   https://arxiv.org/abs/2406.18328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18328.Hypothesis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete PDFA Examples, Non-Vacuity Witnesses, and Counterexamples

This module formalizes Figure 1 (`main.tex:89-119`) and provides:

1. An unconditional non-degenerate joint-hypothesis non-vacuity witness on the 3-state PDFA of
   Figure 1 (`fig1PDFA`), simultaneously instantiating Lemmas 1–3, Theorem 1 (both Repair 1 and
   Lookahead Repair 2), and the Section 3.3 counterexample parsing theorem.
2. Public compiling counterexamples under standard Lean axioms substantiating each item in
   `README.md` (`## Formalization Notes`):
   * `literal_alg23_refutes_lemma1`: a 5-state everywhere-proper PDFA (`P(aa) = 1/2`,
     `P(aaa) = 1/6`, `P(b) = 1/3`) where literal Algorithm 2 + Algorithm 3 + DFS on `fullTree 3`
     yields `dfsStringProbLiteral ... [a, a, a] = 0 ≠ 1/6 = P(aaa)`, refuting Lemma 1
     (`main.tex:431-434`).
   * `literal_alg23_refutes_lemma2_lemma3_theorem1`: a 3-state everywhere-proper PDFA
     (`P(a) = 1/2`, `P(bb) = 1/2`) where literal Algorithm 2 + Algorithm 3 + DFS on `fullTree d`
     for every `d ≥ 2` yields `m_lit(q₀, a) = 1 ≠ 1/2`, `π_lit(q₀, a) = 2/3 ≠ 1/2`, and exploding
     `π_lit(q_{bb}) = 3/2 ≠ 1`, refuting Lemmas 2–3 and Theorem 1 (`main.tex:442-467`).
   * `theorem1_requires_pos_pathProb`: a 2-state everywhere-proper PDFA with a zero-probability
     transition where `dfsStopEst` at the zero-probability child stays `0` for all `d` and does
     not converge to the target stopping probability `1`.
   * `lemma2_requires_proper_pdfa`: a 1-state improper PDFA (`π(q₀) = 0, π(q₀, a) = 1`) where
     `dfsTransEst` stays `0` for all `d` and does not converge to `1`.
   * `literal_alg6_rejects_zero_error_merge`: under literal Algorithm 6 (`s_min ← 0`,
     `score < s_min`, `main.tex:284, 287`), even a zero-error self-merge on `fig1PDFA` is rejected.

## Main definitions

* `fig1PDFA`: the 3-state PDFA from Figure 1 (`main.tex:89-119`).
* `cexLemma1PDFA`, `cexLiteralLimitPDFA`, `cexZeroBranchPDFA`, `cexImproperPDFA`: concrete PDFA
  counterexamples.

## Main results

* `fig1PDFA_isEverywhereProper`, `fig1PDFA_pathProb_pos`, `nonvacuity_main_theorems`.
* `literal_alg23_refutes_lemma1`, `literal_alg23_refutes_lemma2_lemma3_theorem1`.
* `theorem1_requires_pos_pathProb`, `lemma2_requires_proper_pdfa`,
  `literal_alg6_rejects_zero_error_merge`.
-/

public section

namespace Papers.arxiv_2406_18328

open Filter Finset
open scoped Topology

/-! ### Figure 1: Three-State PDFA (`main.tex:89-119`) -/

/-- The three-state PDFA of Figure 1 (`main.tex:89-119`) over alphabet `Fin 2` (`0 = a`, `1 = b`)
and states `Fin 3` (`0 = q₀`, `1 = q₁`, `2 = q₂`):
* `q₀`: `π(q₀) = 0.1`, `a / 0.3 → q₀`, `b / 0.6 → q₁`;
* `q₁`: `π(q₁) = 0.3`, `a / 0.2 → q₀`, `b / 0.5 → q₂`;
* `q₂`: `π(q₂) = 0.1`, `a / 0.2 → q₂`, `b / 0.7 → q₂`. -/
noncomputable def fig1PDFA : PDFA (Fin 3) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 2
    | 2, 0 => 2
    | 2, 1 => 2
  transProb q a :=
    match q, a with
    | 0, 0 => 3 / 10
    | 0, 1 => 6 / 10
    | 1, 0 => 2 / 10
    | 1, 1 => 5 / 10
    | 2, 0 => 2 / 10
    | 2, 1 => 7 / 10
  stopProb q :=
    match q with
    | 0 => 1 / 10
    | 1 => 3 / 10
    | 2 => 1 / 10
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Figure 1's PDFA is everywhere proper (every stopping probability is at least `1 / 10`). -/
theorem fig1PDFA_isEverywhereProper : fig1PDFA.IsEverywhereProper :=
  fig1PDFA.isEverywhereProper_of_stopProb_pos_lower_bound (ε := 1 / 10) (by norm_num) fun q ↦ by
    fin_cases q <;> simp [fig1PDFA] ; norm_num

/-- Every finite string has strictly positive path probability in `fig1PDFA`. -/
theorem fig1PDFA_pathProbFrom_pos (q : Fin 3) (x : List (Fin 2)) :
    0 < fig1PDFA.pathProbFrom q x := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    rw [PDFA.pathProbFrom_cons]
    have htp : 0 < fig1PDFA.transProb q a := by
      fin_cases q <;> fin_cases a <;> simp [fig1PDFA]
    exact mul_pos htp (ih (fig1PDFA.tr q a))

theorem fig1PDFA_pathProb_pos (x : List (Fin 2)) : 0 < fig1PDFA.pathProb x := by
  rw [PDFA.pathProb_eq_pathProbFrom]
  exact fig1PDFA_pathProbFrom_pos 0 x

/-- Sample string probabilities in Figure 1: `π(λ) = 1/10`, `π(b) = 9/50`, `π(bb) = 3/100`. -/
theorem fig1PDFA_sample_probs :
    fig1PDFA.stringProb [] = 1 / 10 ∧
      fig1PDFA.stringProb [1] = 9 / 50 ∧
      fig1PDFA.stringProb [1, 1] = 3 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PDFA.stringProb_nil]; simp [fig1PDFA]
  · rw [PDFA.stringProb_eq_pathProb_mul_stopProb, PDFA.pathProb_eq_pathProbFrom]
    simp [Cslib.FLTS.mtr, fig1PDFA]
    norm_num
  · rw [PDFA.stringProb_eq_pathProb_mul_stopProb, PDFA.pathProb_eq_pathProbFrom]
    simp [Cslib.FLTS.mtr, fig1PDFA]
    norm_num

/-- **Unconditional non-degenerate joint-hypothesis non-vacuity witness**: on the 3-state Figure 1
PDFA and the exhausting full-tree sequence `fullTree d = extendFringe^[d] root`, Lemmas 1–3,
Theorem 1 (both Repair 1 and Lookahead Repair 2), and the Section 3.3 counterexample parsing
theorem all hold simultaneously on concrete strings. -/
theorem nonvacuity_main_theorems :
    fig1PDFA.IsEverywhereProper ∧
    (∀ d x, x ∈ (PrefixTree.fullTree d).nodes →
      dfsStringProb fig1PDFA.stringProb (PrefixTree.fullTree d) x = fig1PDFA.stringProb x) ∧
    (∀ a : Fin 2,
      Tendsto (fun d ↦ dfsTransEst fig1PDFA.stringProb (PrefixTree.fullTree d) [] a)
        atTop (𝓝 (prefixProb fig1PDFA.stringProb [a]))) ∧
    (∀ x : List (Fin 2), ∀ a : Fin 2,
      Tendsto (fun d ↦ dfsStopEst fig1PDFA.stringProb (PrefixTree.fullTree d) x)
        atTop (𝓝 (fig1PDFA.stopProb (fig1PDFA.mtr fig1PDFA.start x))) ∧
      Tendsto (fun d ↦ dfsTransEst fig1PDFA.stringProb (PrefixTree.fullTree d) x a)
        atTop (𝓝 (fig1PDFA.transProb (fig1PDFA.mtr fig1PDFA.start x) a))) ∧
    (∀ x : List (Fin 2), ∀ a : Fin 2,
      Tendsto (fun d ↦ dfsStopEstLookahead fig1PDFA.stringProb (PrefixTree.fullTree d) x)
        atTop (𝓝 (fig1PDFA.stopProb (fig1PDFA.mtr fig1PDFA.start x))) ∧
      Tendsto (fun d ↦ dfsTransEstLookahead fig1PDFA.stringProb (PrefixTree.fullTree d) x a)
        atTop (𝓝 (fig1PDFA.transProb (fig1PDFA.mtr fig1PDFA.start x) a))) := by
  refine ⟨fig1PDFA_isEverywhereProper,
    fun d x hx ↦ lemma1_dfs_stringProb_eq_of_pdfa fig1PDFA (PrefixTree.fullTree d) hx,
    fun a ↦ lemma2_root_transEst_tendsto fig1PDFA_isEverywhereProper.isProper.isStringDist
      PrefixTree.fullTree_isExhausting a,
    fun x a ↦ theorem1_pdfa fig1PDFA_isEverywhereProper PrefixTree.fullTree_isExhausting
      (fig1PDFA_pathProb_pos x) a,
    fun x a ↦ theorem1_lookahead_pdfa fig1PDFA_isEverywhereProper PrefixTree.fullTree_isExhausting
      (fig1PDFA_pathProb_pos x) a⟩

/-! ### Counterexample 1: Literal Algorithm 2 + Algorithm 3 Refutes Lemma 1 -/

/-- A 5-state everywhere-proper PDFA generating `P(aa) = 1/2`, `P(aaa) = 1/6`, `P(b) = 1/3`, and
`P(x) = 0` for all other strings (`0 = a`, `1 = b`). -/
noncomputable def cexLemma1PDFA : PDFA (Fin 5) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 1
    | 0, 1 => 3
    | 1, 0 => 2
    | 1, 1 => 4
    | 2, 0 => 3
    | 2, 1 => 4
    | 3, _ => 3
    | 4, _ => 4
  transProb q a :=
    match q, a with
    | 0, 0 => 2 / 3
    | 0, 1 => 1 / 3
    | 1, 0 => 1
    | 1, 1 => 0
    | 2, 0 => 1 / 4
    | 2, 1 => 0
    | 3, _ => 0
    | 4, _ => 0
  stopProb q :=
    match q with
    | 0 => 0
    | 1 => 0
    | 2 => 3 / 4
    | 3 => 1
    | 4 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] <;> norm_num

private theorem cexLemma1PDFA_stringProbFrom_three_four (q : Fin 5) (hq : q = 3 ∨ q = 4)
    (x : List (Fin 2)) : cexLemma1PDFA.stringProbFrom q x = if x = [] then 1 else 0 := by
  cases x with
  | nil =>
    rw [PDFA.stringProbFrom_nil]
    rcases hq with rfl | rfl <;> simp [cexLemma1PDFA]
  | cons a x =>
    rw [PDFA.stringProbFrom_cons]
    rcases hq with rfl | rfl <;> fin_cases a <;> simp [cexLemma1PDFA]

private theorem cexLemma1PDFA_stringProb_eval (x : List (Fin 2)) :
    cexLemma1PDFA.stringProb x =
      if x = [1] then (1 / 3 : ℝ)
      else if x = [0, 0] then 1 / 2
      else if x = [0, 0, 0] then 1 / 6
      else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexLemma1PDFA.stringProbFrom 0 x = _
  cases x with
  | nil =>
    rw [PDFA.stringProbFrom_nil]
    simp [cexLemma1PDFA]
  | cons a₁ r₁ =>
    match a₁ with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLemma1PDFA.tr 0 0 = 1 := rfl
      have htp : cexLemma1PDFA.transProb 0 0 = 2 / 3 := rfl
      rw [htr, htp]
      cases r₁ with
      | nil =>
        rw [PDFA.stringProbFrom_nil]
        simp [cexLemma1PDFA]
      | cons a₂ r₂ =>
        match a₂ with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htr2 : cexLemma1PDFA.tr 1 0 = 2 := rfl
          have htp2 : cexLemma1PDFA.transProb 1 0 = 1 := rfl
          rw [htr2, htp2]
          cases r₂ with
          | nil =>
            rw [PDFA.stringProbFrom_nil]
            have hs : cexLemma1PDFA.stopProb 2 = 3 / 4 := rfl
            rw [hs]
            norm_num
          | cons a₃ r₃ =>
            match a₃ with
            | 0 =>
              rw [PDFA.stringProbFrom_cons]
              have htr3 : cexLemma1PDFA.tr 2 0 = 3 := rfl
              have htp3 : cexLemma1PDFA.transProb 2 0 = 1 / 4 := rfl
              rw [htr3, htp3, cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
              cases r₃ with
              | nil => norm_num
              | cons _ _ => simp
            | 1 =>
              rw [PDFA.stringProbFrom_cons]
              have htp3 : cexLemma1PDFA.transProb 2 1 = 0 := rfl
              rw [htp3]
              simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htp2 : cexLemma1PDFA.transProb 1 1 = 0 := rfl
          rw [htp2]
          simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLemma1PDFA.tr 0 1 = 3 := rfl
      have htp : cexLemma1PDFA.transProb 0 1 = 1 / 3 := rfl
      rw [htr, htp, cexLemma1PDFA_stringProbFrom_three_four 3 (Or.inl rfl)]
      cases r₁ with
      | nil => norm_num
      | cons _ _ => simp

theorem cexLemma1PDFA_isProper : cexLemma1PDFA.IsProper := by
  rw [PDFA.isProper_iff]
  have hsupp : ∀ x : List (Fin 2), x ∉ ({[1], [0, 0], [0, 0, 0]} : Finset (List (Fin 2))) →
      cexLemma1PDFA.stringProb x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [cexLemma1PDFA_stringProb_eval]
    simp [hx.1, hx.2.1, hx.2.2]
  rw [tsum_eq_sum hsupp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cexLemma1PDFA_stringProb_eval]
  norm_num

private theorem sum_filter_of_support {P : List (Fin 2) → ℝ}
    {S : Finset (List (Fin 2))} (hsupp : ∀ y, y ∉ S → P y = 0)
    {T : PrefixTree (Fin 2)} (hST : S ⊆ T.nodes) (p : List (Fin 2) → Prop) [DecidablePred p] :
    ∑ y ∈ T.nodes.filter p, P y = ∑ y ∈ S.filter p, P y := by
  symm
  refine Finset.sum_subset (Finset.filter_subset_filter p hST) fun y hy hnot ↦ ?_
  rw [Finset.mem_filter] at hy hnot
  exact hsupp y fun hyS ↦ hnot ⟨hyS, hy.2⟩

/-- **Counterexample to Lemma 1 under literal Algorithm 2 + Algorithm 3**
(`main.tex:185, 201-208, 431-434`): on the proper PDFA `cexLemma1PDFA` and full depth-3
observation tree `fullTree 3`, literal Algorithm 2 + 3 double-counts `P(b) = 1/3`, causing
`dfsStopEstLiteral ... [0, 0] = 1`, `dfsTransEstLiteral ... [0, 0] 0 = 0`, and
`dfsStringProbLiteral ... [0, 0, 0] = 0 ≠ 1/6 = cexLemma1PDFA.stringProb [0, 0, 0]` even though
`[0, 0, 0] ∈ (fullTree 3).nodes` (and `initNodes (initNodeLiteral ...)` computes the exact
weights `literalWeight`). -/
theorem literal_alg23_refutes_lemma1 :
    cexLemma1PDFA.IsProper ∧
    ([0, 0, 0] : List (Fin 2)) ∈ (PrefixTree.fullTree 3).nodes ∧
    dfsStringProbLiteral cexLemma1PDFA.stringProb (PrefixTree.fullTree 3) [0, 0, 0] = 0 ∧
    cexLemma1PDFA.stringProb [0, 0, 0] = 1 / 6 ∧
    dfsStringProbLiteral cexLemma1PDFA.stringProb (PrefixTree.fullTree 3) [0, 0, 0] ≠
      cexLemma1PDFA.stringProb [0, 0, 0] := by
  let P := cexLemma1PDFA.stringProb
  let T := PrefixTree.fullTree (α := Fin 2) 3
  let S : Finset (List (Fin 2)) := {[1], [0, 0], [0, 0, 0]}
  have hsupp : ∀ y, y ∉ S → P y = 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [show P y = cexLemma1PDFA.stringProb y from rfl, cexLemma1PDFA_stringProb_eval]
    simp [hy.1, hy.2.1, hy.2.2]
  have hST : S ⊆ T.nodes := by
    intro y hy
    rw [PrefixTree.mem_fullTree_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  have hw00 : literalWeight P T [] 0 = 2 / 3 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([] ++ [0]) <+: y) = {[0, 0], [0, 0, 0]} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hw01 : literalWeight P T [] 1 = 2 / 3 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([] ++ [1]) <+: y) = {[1]} := by decide
    rw [hf, Finset.sum_singleton]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hPnil : P [] = 0 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hP0 : P [0] = 0 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hP00 : P [0, 0] = 1 / 2 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hP000 : P [0, 0, 0] = 1 / 6 := by simp [P, cexLemma1PDFA_stringProb_eval]
  have hp0 : dfsPathProbLiteral P T [0] = 1 / 2 := by
    have hstep := dfsPathProbLiteral_append_singleton P T [] 0
    simp only [List.nil_append, dfsPathProbLiteral_nil, one_mul] at hstep
    rw [hstep, dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, dfsPathProbLiteral_nil,
      div_one, hPnil, Fin.sum_univ_two, hw00, hw01]
    norm_num
  have hw10 : literalWeight P T [0] 0 = 7 / 6 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([0] ++ [0]) <+: y) = {[0, 0], [0, 0, 0]} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hw11 : literalWeight P T [0] 1 = 0 := by
    rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
    have hf : S.filter (fun y ↦ ([0] ++ [1]) <+: y) = ∅ := by decide
    rw [hf, Finset.sum_empty]
    simp only [P, cexLemma1PDFA_stringProb_eval]
    norm_num
  have hp00 : dfsPathProbLiteral P T [0, 0] = 1 / 2 := by
    have hstep := dfsPathProbLiteral_append_singleton P T [0] 0
    rw [show [0] ++ [0] = ([0, 0] : List (Fin 2)) from rfl] at hstep
    rw [hstep, dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, hp0, hP0,
      Fin.sum_univ_two, hw10, hw11]
    norm_num
  have hstop00 : dfsStopEstLiteral P T [0, 0] = 1 := by
    rw [dfsStopEstLiteral_eq_div, hp00, hP00]
    norm_num
  have hp000 : dfsPathProbLiteral P T [0, 0, 0] = 0 := by
    have hstep := dfsPathProbLiteral_append_singleton P T [0, 0] 0
    rw [show [0, 0] ++ [0] = ([0, 0, 0] : List (Fin 2)) from rfl] at hstep
    rw [hstep, dfsTransEstLiteral_eq_normalize, hstop00]
    norm_num
  have hstr000 : dfsStringProbLiteral P T [0, 0, 0] = 0 := by
    rw [dfsStringProbLiteral_eq_mul, hp000, zero_mul]
  refine ⟨cexLemma1PDFA_isProper, (PrefixTree.mem_fullTree_iff 3 [0, 0, 0]).2 (by decide),
    hstr000, hP000, ?_⟩
  change dfsStringProbLiteral P T [0, 0, 0] ≠ P [0, 0, 0]
  rw [hstr000, hP000]
  norm_num

/-! ### Counterexample 2: Literal Algorithm 2 + Algorithm 3 Refutes Lemmas 2–3 and Theorem 1 -/

/-- A 3-state everywhere-proper PDFA generating `P(a) = 1/2`, `P(bb) = 1/2`, and `P(x) = 0` for
all other strings (`0 = a`, `1 = b`). -/
noncomputable def cexLiteralLimitPDFA : PDFA (Fin 3) (Fin 2) where
  start := 0
  tr q a :=
    match q, a with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 2
    | 2, _ => 2
  transProb q a :=
    match q, a with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, _ => 0
  stopProb q :=
    match q with
    | 0 => 0
    | 1 => 0
    | 2 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] ; norm_num

private theorem cexLiteralLimitPDFA_stringProbFrom_two (x : List (Fin 2)) :
    cexLiteralLimitPDFA.stringProbFrom 2 x = if x = [] then 1 else 0 := by
  cases x with
  | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
  | cons a x =>
    rw [PDFA.stringProbFrom_cons]
    fin_cases a <;> simp [cexLiteralLimitPDFA]

private theorem cexLiteralLimitPDFA_stringProb_eval (x : List (Fin 2)) :
    cexLiteralLimitPDFA.stringProb x =
      if x = [0] then (1 / 2 : ℝ)
      else if x = [1, 1] then 1 / 2
      else 0 := by
  rw [PDFA.stringProb_eq_stringProbFrom]
  change cexLiteralLimitPDFA.stringProbFrom 0 x = _
  cases x with
  | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
  | cons a₁ r₁ =>
    match a₁ with
    | 0 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLiteralLimitPDFA.tr 0 0 = 2 := rfl
      have htp : cexLiteralLimitPDFA.transProb 0 0 = 1 / 2 := rfl
      rw [htr, htp, cexLiteralLimitPDFA_stringProbFrom_two]
      cases r₁ with
      | nil => norm_num
      | cons _ _ => simp
    | 1 =>
      rw [PDFA.stringProbFrom_cons]
      have htr : cexLiteralLimitPDFA.tr 0 1 = 1 := rfl
      have htp : cexLiteralLimitPDFA.transProb 0 1 = 1 / 2 := rfl
      rw [htr, htp]
      cases r₁ with
      | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
      | cons a₂ r₂ =>
        match a₂ with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htp2 : cexLiteralLimitPDFA.transProb 1 0 = 0 := rfl
          rw [htp2]; simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htr2 : cexLiteralLimitPDFA.tr 1 1 = 2 := rfl
          have htp2 : cexLiteralLimitPDFA.transProb 1 1 = 1 := rfl
          rw [htr2, htp2, cexLiteralLimitPDFA_stringProbFrom_two]
          cases r₂ with
          | nil => norm_num
          | cons _ _ => simp

theorem cexLiteralLimitPDFA_isEverywhereProper : cexLiteralLimitPDFA.IsEverywhereProper := by
  rw [PDFA.isEverywhereProper_iff]
  intro q
  match q with
  | 0 =>
    rw [PDFA.isProperFrom_iff]
    change ∑' x : List (Fin 2), cexLiteralLimitPDFA.stringProbFrom cexLiteralLimitPDFA.start x = 1
    simp_rw [← PDFA.stringProb_eq_stringProbFrom]
    have hsupp : ∀ x : List (Fin 2), x ∉ ({[0], [1, 1]} : Finset (List (Fin 2))) →
        cexLiteralLimitPDFA.stringProb x = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [cexLiteralLimitPDFA_stringProb_eval]
      simp [hx.1, hx.2]
    rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [cexLiteralLimitPDFA_stringProb_eval]
    norm_num
  | 1 =>
    rw [PDFA.isProperFrom_iff]
    have heval : ∀ x : List (Fin 2), cexLiteralLimitPDFA.stringProbFrom 1 x =
        if x = [1] then 1 else 0 := by
      intro x
      cases x with
      | nil => rw [PDFA.stringProbFrom_nil]; simp [cexLiteralLimitPDFA]
      | cons a r =>
        match a with
        | 0 =>
          rw [PDFA.stringProbFrom_cons]
          have htp : cexLiteralLimitPDFA.transProb 1 0 = 0 := rfl
          rw [htp]; simp
        | 1 =>
          rw [PDFA.stringProbFrom_cons]
          have htr : cexLiteralLimitPDFA.tr 1 1 = 2 := rfl
          have htp : cexLiteralLimitPDFA.transProb 1 1 = 1 := rfl
          rw [htr, htp, cexLiteralLimitPDFA_stringProbFrom_two]
          cases r <;> simp
    simp_rw [heval]
    rw [tsum_ite_eq]
  | 2 =>
    rw [PDFA.isProperFrom_iff]
    simp_rw [cexLiteralLimitPDFA_stringProbFrom_two]
    rw [tsum_ite_eq]

/-- **Counterexample to Lemma 2, Lemma 3, and Theorem 1 under literal Algorithm 2 + Algorithm 3**
(`main.tex:185, 201-208, 442-467`): on the 3-state everywhere-proper PDFA `cexLiteralLimitPDFA`,
along the exhausting sequence `fullTree d = extendFringe^[d] root`:
* For every `d ≥ 2`, `m_lit(q₀, a) = 1`, which does not converge to `P(a Σ*) = 1/2` (refuting
  Lemma 3);
* For every `d ≥ 2`, `π_lit(q₀, a) = 2/3`, which does not converge to `P(a Σ*) = 1/2` (refuting
  Lemma 2);
* For every `d ≥ 2`, `π_lit(q_{bb}) = 3/2 > 1` (exploding probability estimate), which does not
  converge to the true stopping probability `stopProb(mtr [1, 1]) = 1` (refuting Theorem 1). -/
theorem literal_alg23_refutes_lemma2_lemma3_theorem1 :
    cexLiteralLimitPDFA.IsEverywhereProper ∧
    0 < cexLiteralLimitPDFA.pathProb [1, 1] ∧
    (∀ d ≥ 2,
      literalWeight cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0 = 1 ∧
      dfsTransEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0 = 2 / 3 ∧
      dfsStopEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [1, 1] = 3 / 2) ∧
    ¬ Tendsto
        (fun d ↦ literalWeight cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (prefixProb cexLiteralLimitPDFA.stringProb [0])) ∧
    ¬ Tendsto
        (fun d ↦ dfsTransEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (prefixProb cexLiteralLimitPDFA.stringProb [0])) ∧
    ¬ Tendsto
        (fun d ↦ dfsStopEstLiteral cexLiteralLimitPDFA.stringProb (PrefixTree.fullTree d) [1, 1])
        atTop
        (𝓝 (cexLiteralLimitPDFA.stopProb
          (cexLiteralLimitPDFA.mtr cexLiteralLimitPDFA.start [1, 1]))) := by
  let P := cexLiteralLimitPDFA.stringProb
  let S : Finset (List (Fin 2)) := {[0], [1, 1]}
  have hsupp : ∀ y, y ∉ S → P y = 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [show P y = cexLiteralLimitPDFA.stringProb y from rfl, cexLiteralLimitPDFA_stringProb_eval]
    simp [hy.1, hy.2]
  have hpath11 : cexLiteralLimitPDFA.pathProb [1, 1] = 1 / 2 := by
    rw [PDFA.pathProb_eq_pathProbFrom]
    simp [cexLiteralLimitPDFA]
  have hpref0 : prefixProb P [0] = 1 / 2 := by
    rw [cexLiteralLimitPDFA_isEverywhereProper.prefixProb_eq_pathProb,
      PDFA.pathProb_eq_pathProbFrom]
    simp [cexLiteralLimitPDFA]
  have hstop11_true :
      cexLiteralLimitPDFA.stopProb (cexLiteralLimitPDFA.mtr cexLiteralLimitPDFA.start [1, 1]) = 1 :=
    rfl
  have hev : ∀ d ≥ 2,
      literalWeight P (PrefixTree.fullTree d) [] 0 = 1 ∧
      dfsTransEstLiteral P (PrefixTree.fullTree d) [] 0 = 2 / 3 ∧
      dfsStopEstLiteral P (PrefixTree.fullTree d) [1, 1] = 3 / 2 := by
    intro d hd
    let T := PrefixTree.fullTree (α := Fin 2) d
    have hST : S ⊆ T.nodes := by
      intro y hy
      rw [PrefixTree.mem_fullTree_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp <;> omega
    have hw00 : literalWeight P T [] 0 = 1 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([] ++ [0]) <+: y) = {[0]} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hw01 : literalWeight P T [] 1 = 1 / 2 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([] ++ [1]) <+: y) = {[1, 1]} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hPnil : P [] = 0 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
    have hP1 : P [1] = 0 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
    have hP11 : P [1, 1] = 1 / 2 := by simp [P, cexLiteralLimitPDFA_stringProb_eval]
    have htr00 : dfsTransEstLiteral P T [] 0 = 2 / 3 := by
      rw [dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, dfsPathProbLiteral_nil,
        div_one, hPnil, Fin.sum_univ_two, hw00, hw01]
      norm_num
    have htr01 : dfsTransEstLiteral P T [] 1 = 1 / 3 := by
      rw [dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, dfsPathProbLiteral_nil,
        div_one, hPnil, Fin.sum_univ_two, hw00, hw01]
      norm_num
    have hp1 : dfsPathProbLiteral P T [1] = 1 / 3 := by
      have hstep := dfsPathProbLiteral_append_singleton P T [] 1
      simp only [List.nil_append, dfsPathProbLiteral_nil, one_mul] at hstep
      rw [hstep, htr01]
    have hw10 : literalWeight P T [1] 0 = 0 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([1] ++ [0]) <+: y) = ∅ := by decide
      rw [hf, Finset.sum_empty]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hw11 : literalWeight P T [1] 1 = 1 := by
      rw [literalWeight_eq_add, repairedWeight_eq_sum, sum_filter_of_support hsupp hST]
      have hf : S.filter (fun y ↦ ([1] ++ [1]) <+: y) = {[1, 1]} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [P, cexLiteralLimitPDFA_stringProb_eval]
      norm_num
    have hp11 : dfsPathProbLiteral P T [1, 1] = 1 / 3 := by
      have hstep := dfsPathProbLiteral_append_singleton P T [1] 1
      rw [show [1] ++ [1] = ([1, 1] : List (Fin 2)) from rfl] at hstep
      rw [hstep, dfsTransEstLiteral_eq_normalize, dfsStopEstLiteral_eq_div, hp1, hP1,
        Fin.sum_univ_two, hw10, hw11]
      norm_num
    have hstop11 : dfsStopEstLiteral P T [1, 1] = 3 / 2 := by
      rw [dfsStopEstLiteral_eq_div, hp11, hP11]
      norm_num
    exact ⟨hw00, htr00, hstop11⟩
  refine ⟨cexLiteralLimitPDFA_isEverywhereProper, by linarith, hev, ?_, ?_, ?_⟩
  · intro ht
    have ht1 : Tendsto (fun d ↦ literalWeight P (PrefixTree.fullTree d) [] 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun d hd ↦ (hev d hd).1.symm⟩)
    have heq := tendsto_nhds_unique ht1 ht
    rw [hpref0] at heq
    norm_num at heq
  · intro ht
    have ht2 : Tendsto (fun d ↦ dfsTransEstLiteral P (PrefixTree.fullTree d) [] 0)
        atTop (𝓝 (2 / 3)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun d hd ↦ (hev d hd).2.1.symm⟩)
    have heq := tendsto_nhds_unique ht2 ht
    rw [hpref0] at heq
    norm_num at heq
  · intro ht
    have ht3 : Tendsto (fun d ↦ dfsStopEstLiteral P (PrefixTree.fullTree d) [1, 1])
        atTop (𝓝 (3 / 2)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨2, fun d hd ↦ (hev d hd).2.2.symm⟩)
    have heq := tendsto_nhds_unique ht3 ht
    rw [hstop11_true] at heq
    norm_num at heq

/-! ### Counterexample 3: Sharpness of Positive Path Probability in Theorem 1 -/

/-- A 2-state everywhere-proper PDFA with zero-probability transition `π(q₀, a) = 0`,
`π(q₀, b) = 1/2`, `π(q₀) = 1/2`, and `π(q₁) = 1`. -/
noncomputable def cexZeroBranchPDFA : PDFA (Fin 2) (Fin 2) where
  start := 0
  tr _ _ := 1
  transProb q a :=
    match q, a with
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 1, _ => 0
  stopProb q :=
    match q with
    | 0 => 1 / 2
    | 1 => 1
  transProb_nonneg q a := by
    fin_cases q <;> fin_cases a <;> norm_num
  stopProb_nonneg q := by
    fin_cases q <;> norm_num
  sum_prob q := by
    fin_cases q <;> simp [Fin.sum_univ_two] ; norm_num

/-- **Sharpness of `0 < A.pathProb x` in Theorem 1** (`main.tex:466`): on the 2-state
everywhere-proper PDFA `cexZeroBranchPDFA`, the child `[0]` created by `ExtendFringe` has
`A.pathProb [0] = 0`, true stopping probability `stopProb (mtr [0]) = 1`, and repaired DFS
stopping estimate `0` for every depth `d`, which does not converge to `1`. -/
theorem theorem1_requires_pos_pathProb :
    cexZeroBranchPDFA.IsEverywhereProper ∧
    cexZeroBranchPDFA.pathProb [0] = 0 ∧
    cexZeroBranchPDFA.stopProb (cexZeroBranchPDFA.mtr cexZeroBranchPDFA.start [0]) = 1 ∧
    (∀ d : ℕ, dfsStopEst cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [0] = 0) ∧
    ¬ Tendsto
        (fun d ↦ dfsStopEst cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [0])
        atTop
        (𝓝 (cexZeroBranchPDFA.stopProb
          (cexZeroBranchPDFA.mtr cexZeroBranchPDFA.start [0]))) := by
  have hprop : cexZeroBranchPDFA.IsEverywhereProper :=
    cexZeroBranchPDFA.isEverywhereProper_of_stopProb_pos_lower_bound (ε := 1 / 2) (by norm_num)
      fun q ↦ by fin_cases q <;> simp [cexZeroBranchPDFA] ; norm_num
  have hpath0 : cexZeroBranchPDFA.pathProb [0] = 0 := by
    rw [PDFA.pathProb_eq_pathProbFrom]
    simp [cexZeroBranchPDFA]
  have hP0 : cexZeroBranchPDFA.stringProb [0] = 0 := by
    rw [PDFA.stringProb_eq_pathProb_mul_stopProb, hpath0, zero_mul]
  have hstop_all : ∀ d : ℕ,
      dfsStopEst cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [0] = 0 := by
    intro d
    rw [dfsStopEst_eq_div, hP0, zero_div]
  have htrue : cexZeroBranchPDFA.stopProb
      (cexZeroBranchPDFA.mtr cexZeroBranchPDFA.start [0]) = 1 := rfl
  refine ⟨hprop, hpath0, htrue, hstop_all, ?_⟩
  intro ht
  have ht0 : Tendsto
      (fun d ↦ dfsStopEst cexZeroBranchPDFA.stringProb (PrefixTree.fullTree d) [0])
      atTop (𝓝 0) := by
    simp_rw [hstop_all]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique ht0 ht
  rw [htrue] at heq
  norm_num at heq

/-! ### Counterexample 4: Sharpness of Properness in Lemma 2 and Theorem 1 -/

/-- A 1-state improper PDFA satisfying `∑ a, π(q, a) + π(q) = 1` with `π(q₀) = 0` and
`π(q₀, a) = 1`, for which every finite string has probability `0`. -/
def cexImproperPDFA : PDFA Unit Unit where
  start := ()
  tr _ _ := ()
  transProb _ _ := 1
  stopProb _ := 0
  transProb_nonneg _ _ := zero_le_one
  stopProb_nonneg _ := le_rfl
  sum_prob _ := by simp

/-- **Sharpness of properness in Lemma 2 and Theorem 1** (`main.tex:86, 444, 466`): on the
improper 1-state PDFA `cexImproperPDFA`, every finite string has probability `0`, so
`dfsTransEst` is `0` for all `d` and fails to converge to the true transition probability `1`. -/
theorem lemma2_requires_proper_pdfa :
    ¬ cexImproperPDFA.IsProper ∧
    (∀ d : ℕ, dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] () = 0) ∧
    ¬ Tendsto
        (fun d ↦ dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] ())
        atTop (𝓝 (cexImproperPDFA.transProb cexImproperPDFA.start ())) := by
  have hP0 : ∀ x : List Unit, cexImproperPDFA.stringProb x = 0 := by
    intro x
    rw [PDFA.stringProb_eq_pathProb_mul_stopProb]
    simp [cexImproperPDFA]
  have hnotprop : ¬ cexImproperPDFA.IsProper := by
    rw [PDFA.isProper_iff]
    intro hp
    simp_rw [hP0] at hp
    simp at hp
  have htr0 : ∀ d : ℕ,
      dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] () = 0 := by
    intro d
    rw [dfsTransEst_eq_normalize]
    have hw0 : repairedWeight cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] () = 0 := by
      rw [repairedWeight_eq_sum]
      exact Finset.sum_eq_zero fun y _ ↦ hP0 y
    rw [hw0, mul_zero]
  refine ⟨hnotprop, htr0, ?_⟩
  intro ht
  have ht0 : Tendsto
      (fun d ↦ dfsTransEst cexImproperPDFA.stringProb (PrefixTree.fullTree d) [] ())
      atTop (𝓝 0) := by
    simp_rw [htr0]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique ht0 ht
  have htrue : cexImproperPDFA.transProb cexImproperPDFA.start () = 1 := rfl
  rw [htrue] at heq
  norm_num at heq

/-! ### Counterexample 5: Literal Algorithm 6 (`s_min ← 0`, `score < s_min`) -/

/-- **Counterexample to literal Algorithm 6** (`main.tex:284, 287`): on `fig1PDFA` with
`μ = 1/10`, the root `[]` is mergeable with itself with zero consistency distance `d([], []) = 0`,
yet the literal guard `score < s_min` with `s_min = 0` rejects it. -/
theorem literal_alg6_rejects_zero_error_merge :
    Mergeable fig1PDFA.stringProb (PrefixTree.fullTree 1) (1 / 10) [] [] ∧
    consistencyDist fig1PDFA.stringProb (PrefixTree.fullTree 1) [] [] = 0 ∧
    ¬ literalAlg6Admits fig1PDFA.stringProb (PrefixTree.fullTree 1) (1 / 10) [] [] :=
  ⟨Mergeable.refl fig1PDFA.stringProb_nonneg (fig1PDFA.sum_stringProb_finset_le_one _)
      (by norm_num) [],
    consistencyDist_self_eq_zero fig1PDFA.stringProb_nonneg
      (fig1PDFA.sum_stringProb_finset_le_one _) (PrefixTree.fullTree 1).nil_mem,
    not_literalAlg6Admits _ _ _ _ _⟩

end Papers.arxiv_2406_18328
