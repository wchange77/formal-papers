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

public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PDFA Distillation via String Probability Queries

This module formalizes the foundational objects of Section 2 and Section 3.1 of
Robert Baumgartner and Sicco Verwer, *PDFA Distillation via String Probability Queries*
(`arXiv:2406.18328`, `main.tex:80-166`).

## Main definitions

* `PDFA`: Probabilistic Deterministic Finite Automaton extending `Cslib.Automata.DA` with
  nonnegative transition probabilities `π(q, a)` and stopping probabilities `π(q)` summing to `1`
  at each state (`main.tex:82-86`).
* `PDFA.pathProbFrom`, `PDFA.pathProb`, `PDFA.stringProbFrom`, `PDFA.stringProb`: path and
  string probabilities induced by a PDFA, together with `PDFA.IsProper`, `PDFA.IsEverywhereProper`,
  and the canonical `PMF (List α)` bridge `PDFA.IsProper.toPMF`.
* `IsStringDist`, `prefixProb`: string probability distributions `P : List α → ℝ` and cylinder
  (prefix) probabilities `P(x Σ*) = ∑' w, P (x ++ w)`.
* `PartialDA`, `PartialDA.IsObservationTree`: partial deterministic transition systems and the
  unique-access-string characterization of observation trees (`main.tex:84`).
* `PrefixTree`, `PrefixTree.extendFringe`, `PrefixTree.fullTree`, `PrefixTree.addPath`,
  `IsExhausting`: finite prefix-closed observation trees, Algorithm 1 (`ExtendFringe`), and
  exhausting tree sequences (`main.tex:146-166`).

## Main results

* `PDFA.sum_stringProbFrom_lt_length_add_pathProbFrom`: exact telescoping conservation of mass
  between strings of length `< n` and length-`n` prefix paths.
* `PDFA.isEverywhereProper_of_stopProb_pos_lower_bound`: uniform positive lower bound on stopping
  probabilities implies everywhere-properness.
* `prefixProb_eq_add_sum`: cylinder decomposition `P(x Σ*) = P(x) + ∑ a, P(x a Σ*)`.
* `PartialDA.IsObservationTree.unique_shortest_string`: uniqueness of shortest reaching strings on
  any observation tree (`main.tex:84`).
* `PrefixTree.toPartialDA_isObservationTree`: every finite prefix tree is an observation tree.
* `tendsto_sum_of_exhausting`: finite sums over an exhausting family of `Finset`s converge to the
  infinite sum of any summable nonnegative function.
-/

public section

namespace Papers.arxiv_2406_18328

open Filter Finset
open scoped Topology

/-! ### Probabilistic Deterministic Finite Automata (Section 2, `main.tex:80-86`) -/

/-- A Probabilistic Deterministic Finite Automaton (PDFA) over state type `Q` and finite alphabet
`α`, extending `Cslib.Automata.DA` with transition probabilities `π(q, a)` and stopping
probabilities `π(q)` satisfying `∑ a, π(q, a) + π(q) = 1` at every state (`main.tex:82-86`). -/
structure PDFA (Q α : Type*) [Fintype α] extends Cslib.Automata.DA Q α where
  /-- Transition probability `π(q, a)`. -/
  transProb : Q → α → ℝ
  /-- Stopping probability `π(q)`. -/
  stopProb : Q → ℝ
  /-- Transition probabilities are nonnegative. -/
  transProb_nonneg : ∀ q a, 0 ≤ transProb q a
  /-- Stopping probabilities are nonnegative. -/
  stopProb_nonneg : ∀ q, 0 ≤ stopProb q
  /-- Outgoing transition and stopping probabilities at each state sum to `1`. -/
  sum_prob : ∀ q, ∑ a : α, transProb q a + stopProb q = 1

namespace PDFA

variable {Q α : Type*} [Fintype α]

/-- Extensionality for PDFAs. -/
@[ext]
theorem ext {A B : PDFA Q α} (htr : A.tr = B.tr) (hstart : A.start = B.start)
    (htp : A.transProb = B.transProb) (hsp : A.stopProb = B.stopProb) : A = B := by
  cases A with
  | mk da tp sp htpn hspn hsum =>
    cases B with
    | mk da' tp' sp' htpn' hspn' hsum' =>
      cases da with
      | mk flts start =>
        cases da' with
        | mk flts' start' =>
          cases flts
          cases flts'
          simp only at htr hstart htp hsp
          subst htr hstart htp hsp
          rfl

/-- The sum of outgoing transition probabilities from `q` equals `1 - π(q)`. -/
theorem sum_transProb_eq_one_sub_stopProb (A : PDFA Q α) (q : Q) :
    ∑ a : α, A.transProb q a = 1 - A.stopProb q := by
  linarith [A.sum_prob q]

/-- Every stopping probability is at most `1`. -/
theorem stopProb_le_one (A : PDFA Q α) (q : Q) : A.stopProb q ≤ 1 := by
  have hsum : 0 ≤ ∑ a : α, A.transProb q a :=
    Finset.sum_nonneg fun a _ ↦ A.transProb_nonneg q a
  linarith [A.sum_prob q]

/-- The sum of outgoing transition probabilities from `q` is at most `1`. -/
theorem sum_transProb_le_one (A : PDFA Q α) (q : Q) : ∑ a : α, A.transProb q a ≤ 1 := by
  linarith [A.sum_prob q, A.stopProb_nonneg q]

/-- Every transition probability is at most `1`. -/
theorem transProb_le_one (A : PDFA Q α) (q : Q) (a : α) : A.transProb q a ≤ 1 := by
  have hle : A.transProb q a ≤ ∑ b : α, A.transProb q b :=
    Finset.single_le_sum (fun b _ ↦ A.transProb_nonneg q b) (Finset.mem_univ a)
  exact hle.trans (A.sum_transProb_le_one q)

/-- Canonical `PMF (Option α)` at state `q`, where `none` represents stopping and `some a`
represents emitting symbol `a`. -/
noncomputable def statePMF (A : PDFA Q α) (q : Q) : PMF (Option α) :=
  ⟨fun o : Option α ↦ ENNReal.ofReal (Option.elim o (A.stopProb q) (A.transProb q)), by
    have hsum : ∑ o : Option α,
        ENNReal.ofReal (Option.elim o (A.stopProb q) (A.transProb q)) = 1 := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ A.transProb_nonneg q a),
        ← ENNReal.ofReal_add (A.stopProb_nonneg q)
          (Finset.sum_nonneg fun a _ ↦ A.transProb_nonneg q a),
        add_comm, A.sum_prob q, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

@[simp]
theorem statePMF_none (A : PDFA Q α) (q : Q) :
    A.statePMF q none = ENNReal.ofReal (A.stopProb q) := by
  rfl

@[simp]
theorem statePMF_some (A : PDFA Q α) (q : Q) (a : α) :
    A.statePMF q (some a) = ENNReal.ofReal (A.transProb q a) := by
  rfl

/-- Reachability from state `q` (`Q_{τ(q)}` in `main.tex:84`). -/
def ReachableFrom (A : PDFA Q α) (q q' : Q) : Prop :=
  ∃ x : List α, A.mtr q x = q'

/-- `x` is a shortest string reaching `q'` from `q` (`X_{τ(q)}` in `main.tex:84`). -/
def IsShortestString (A : PDFA Q α) (q q' : Q) (x : List α) : Prop :=
  A.mtr q x = q' ∧ ∀ x' : List α, A.mtr q x' = q' → x.length ≤ x'.length

/-- Product of transition probabilities along the path starting at `q` labeled by `x`. -/
def pathProbFrom (A : PDFA Q α) : Q → List α → ℝ
  | _, [] => 1
  | q, a :: x => A.transProb q a * A.pathProbFrom (A.tr q a) x

@[simp]
theorem pathProbFrom_nil (A : PDFA Q α) (q : Q) : A.pathProbFrom q [] = 1 := by
  rfl

@[simp]
theorem pathProbFrom_cons (A : PDFA Q α) (q : Q) (a : α) (x : List α) :
    A.pathProbFrom q (a :: x) = A.transProb q a * A.pathProbFrom (A.tr q a) x := by
  rfl

theorem pathProbFrom_singleton (A : PDFA Q α) (q : Q) (a : α) :
    A.pathProbFrom q [a] = A.transProb q a := by
  simp

theorem pathProbFrom_append (A : PDFA Q α) (q : Q) (x y : List α) :
    A.pathProbFrom q (x ++ y) = A.pathProbFrom q x * A.pathProbFrom (A.mtr q x) y := by
  induction x generalizing q with
  | nil => simp [Cslib.FLTS.mtr]
  | cons a x ih =>
    simp only [List.cons_append, pathProbFrom_cons, Cslib.FLTS.mtr, List.foldl_cons]
    rw [ih (A.tr q a), mul_assoc]
    rfl

theorem pathProbFrom_append_singleton (A : PDFA Q α) (q : Q) (x : List α) (a : α) :
    A.pathProbFrom q (x ++ [a]) = A.pathProbFrom q x * A.transProb (A.mtr q x) a := by
  rw [pathProbFrom_append, pathProbFrom_singleton]

theorem pathProbFrom_nonneg (A : PDFA Q α) (q : Q) (x : List α) :
    0 ≤ A.pathProbFrom q x := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih => exact mul_nonneg (A.transProb_nonneg q a) (ih (A.tr q a))

theorem pathProbFrom_le_one (A : PDFA Q α) (q : Q) (x : List α) :
    A.pathProbFrom q x ≤ 1 := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    calc A.transProb q a * A.pathProbFrom (A.tr q a) x
        ≤ 1 * 1 := mul_le_mul (A.transProb_le_one q a) (ih (A.tr q a))
          (A.pathProbFrom_nonneg (A.tr q a) x) zero_le_one
      _ = 1 := one_mul 1

/-- Path probability starting from the initial state `A.start`. -/
def pathProb (A : PDFA Q α) (x : List α) : ℝ :=
  A.pathProbFrom A.start x

theorem pathProb_eq_pathProbFrom (A : PDFA Q α) (x : List α) :
    A.pathProb x = A.pathProbFrom A.start x := by
  rfl

@[simp]
theorem pathProb_nil (A : PDFA Q α) : A.pathProb [] = 1 := by
  rfl

theorem pathProb_append_singleton (A : PDFA Q α) (x : List α) (a : α) :
    A.pathProb (x ++ [a]) = A.pathProb x * A.transProb (A.mtr A.start x) a :=
  A.pathProbFrom_append_singleton A.start x a

theorem pathProb_nonneg (A : PDFA Q α) (x : List α) : 0 ≤ A.pathProb x :=
  A.pathProbFrom_nonneg A.start x

theorem pathProb_le_one (A : PDFA Q α) (x : List α) : A.pathProb x ≤ 1 :=
  A.pathProbFrom_le_one A.start x

/-- String probability starting from state `q`: `pathProbFrom q x * stopProb (mtr q x)`. -/
def stringProbFrom (A : PDFA Q α) (q : Q) (x : List α) : ℝ :=
  A.pathProbFrom q x * A.stopProb (A.mtr q x)

theorem stringProbFrom_nil (A : PDFA Q α) (q : Q) :
    A.stringProbFrom q [] = A.stopProb q := by
  simp [stringProbFrom]

theorem stringProbFrom_cons (A : PDFA Q α) (q : Q) (a : α) (x : List α) :
    A.stringProbFrom q (a :: x) = A.transProb q a * A.stringProbFrom (A.tr q a) x := by
  simp [stringProbFrom, Cslib.FLTS.mtr, mul_assoc]

theorem stringProbFrom_append (A : PDFA Q α) (q : Q) (x y : List α) :
    A.stringProbFrom q (x ++ y) = A.pathProbFrom q x * A.stringProbFrom (A.mtr q x) y := by
  simp [stringProbFrom, pathProbFrom_append, Cslib.FLTS.mtr_append_eq, mul_assoc]

theorem stringProbFrom_nonneg (A : PDFA Q α) (q : Q) (x : List α) :
    0 ≤ A.stringProbFrom q x :=
  mul_nonneg (A.pathProbFrom_nonneg q x) (A.stopProb_nonneg _)

/-- String probability `π(x)` generated by the PDFA from its initial state (`main.tex:86`). -/
def stringProb (A : PDFA Q α) (x : List α) : ℝ :=
  A.stringProbFrom A.start x

theorem stringProb_eq_stringProbFrom (A : PDFA Q α) (x : List α) :
    A.stringProb x = A.stringProbFrom A.start x := by
  rfl

theorem stringProb_nil (A : PDFA Q α) : A.stringProb [] = A.stopProb A.start :=
  A.stringProbFrom_nil A.start

theorem stringProb_eq_pathProb_mul_stopProb (A : PDFA Q α) (x : List α) :
    A.stringProb x = A.pathProb x * A.stopProb (A.mtr A.start x) := by
  rfl

theorem stringProb_nonneg (A : PDFA Q α) (x : List α) : 0 ≤ A.stringProb x :=
  A.stringProbFrom_nonneg A.start x

/-- One-step mass conservation for paths of length `n` vs `n + 1` starting from `q`. -/
theorem sum_pathProbFrom_succ (A : PDFA Q α) (q : Q) (n : ℕ) :
    ∑ f : Fin (n + 1) → α, A.pathProbFrom q (List.ofFn f) +
        ∑ g : Fin n → α, A.stringProbFrom q (List.ofFn g) =
      ∑ g : Fin n → α, A.pathProbFrom q (List.ofFn g) := by
  have hsplit :
      ∑ f : Fin (n + 1) → α, A.pathProbFrom q (List.ofFn f) =
        ∑ g : Fin n → α, ∑ a : α, A.pathProbFrom q (List.ofFn g ++ [a]) := by
    have heq :
        ∑ p : α × (Fin n → α), A.pathProbFrom q (List.ofFn p.2 ++ [p.1]) =
          ∑ g : Fin n → α, ∑ a : α, A.pathProbFrom q (List.ofFn g ++ [a]) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [← heq]
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ α)).symm _ _ fun f ↦ ?_
    change A.pathProbFrom q (List.ofFn f) =
      A.pathProbFrom q (List.ofFn (Fin.init f) ++ [f (Fin.last n)])
    refine congrArg (A.pathProbFrom q) ?_
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [pathProbFrom_append_singleton, ← Finset.mul_sum, stringProbFrom]
  rw [← mul_add, A.sum_prob, mul_one]

/-- Exact telescoping conservation of mass: the total probability of strings of length `< n` plus
the total path probability of strings of length `n` equals `1`. -/
theorem sum_stringProbFrom_lt_length_add_pathProbFrom (A : PDFA Q α) (q : Q) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ g : Fin k → α, A.stringProbFrom q (List.ofFn g) +
        ∑ f : Fin n → α, A.pathProbFrom q (List.ofFn f) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, add_comm (∑ g : Fin n → α, _),
      A.sum_pathProbFrom_succ q n]
    exact ih

/-- Total probability of strings of length `< n` starting from `q` is at most `1`. -/
theorem sum_stringProbFrom_lt_length_le_one (A : PDFA Q α) (q : Q) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ g : Fin k → α, A.stringProbFrom q (List.ofFn g) ≤ 1 := by
  have hnonneg : 0 ≤ ∑ f : Fin n → α, A.pathProbFrom q (List.ofFn f) :=
    Finset.sum_nonneg fun f _ ↦ A.pathProbFrom_nonneg q (List.ofFn f)
  linarith [A.sum_stringProbFrom_lt_length_add_pathProbFrom q n]

private theorem pairwiseDisjoint_ofFn_map (N : ℕ) :
    Set.PairwiseDisjoint (Finset.range N : Set ℕ)
      (fun k ↦ (Finset.univ : Finset (Fin k → α)).map ⟨List.ofFn, List.ofFn_injective⟩) := by
  intro k _ l _ hkl
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxk hxl
  rw [Finset.mem_map] at hxk hxl
  rcases hxk with ⟨f, -, rfl⟩
  rcases hxl with ⟨g, -, hfg⟩
  simp only [Function.Embedding.coeFn_mk] at hfg
  have hlen : l = k := by simpa only [List.length_ofFn] using congrArg List.length hfg
  exact hkl hlen.symm

/-- Finite-set sum of string probabilities from any state `q` is at most `1`. -/
theorem sum_stringProbFrom_finset_le_one (A : PDFA Q α) (q : Q) (S : Finset (List α)) :
    ∑ x ∈ S, A.stringProbFrom q x ≤ 1 := by
  classical
  let N : ℕ := (S.sup List.length) + 1
  let allShort : Finset (List α) :=
    (Finset.range N).biUnion fun k ↦
      (Finset.univ : Finset (Fin k → α)).map ⟨List.ofFn, List.ofFn_injective⟩
  have hsub : S ⊆ allShort := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨x.length, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hx)),
      ?_⟩
    rw [Finset.mem_map]
    exact ⟨fun i ↦ x.get i, Finset.mem_univ _, List.ofFn_get x⟩
  have hle : ∑ x ∈ S, A.stringProbFrom q x ≤ ∑ x ∈ allShort, A.stringProbFrom q x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ A.stringProbFrom_nonneg q x
  have heq : ∑ x ∈ allShort, A.stringProbFrom q x =
      ∑ k ∈ Finset.range N, ∑ g : Fin k → α, A.stringProbFrom q (List.ofFn g) := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_ofFn_map (α := α) N)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  exact hle.trans (heq.le.trans (A.sum_stringProbFrom_lt_length_le_one q N))

/-- String probabilities starting from any state `q` are summable. -/
theorem summable_stringProbFrom (A : PDFA Q α) (q : Q) :
    Summable (A.stringProbFrom q) :=
  summable_of_sum_le (fun x ↦ A.stringProbFrom_nonneg q x)
    (fun S ↦ A.sum_stringProbFrom_finset_le_one q S)

/-- Total string probability from any state `q` is at most `1`. -/
theorem tsum_stringProbFrom_le_one (A : PDFA Q α) (q : Q) :
    ∑' x : List α, A.stringProbFrom q x ≤ 1 :=
  Real.tsum_le_of_sum_le (fun x ↦ A.stringProbFrom_nonneg q x)
    (fun S ↦ A.sum_stringProbFrom_finset_le_one q S)

/-- Finite-set sum of string probabilities from the initial state is at most `1`. -/
theorem sum_stringProb_finset_le_one (A : PDFA Q α) (S : Finset (List α)) :
    ∑ x ∈ S, A.stringProb x ≤ 1 :=
  A.sum_stringProbFrom_finset_le_one A.start S

/-- String probabilities generated by a PDFA are summable. -/
theorem summable_stringProb (A : PDFA Q α) : Summable A.stringProb :=
  A.summable_stringProbFrom A.start

/-- Total string probability of a PDFA is at most `1`. -/
theorem tsum_stringProb_le_one (A : PDFA Q α) : ∑' x : List α, A.stringProb x ≤ 1 :=
  A.tsum_stringProbFrom_le_one A.start

/-- A state `q` is proper if the string probabilities starting at `q` sum to `1`
(no probability mass escapes to infinite strings). -/
def IsProperFrom (A : PDFA Q α) (q : Q) : Prop :=
  ∑' x : List α, A.stringProbFrom q x = 1

theorem isProperFrom_iff (A : PDFA Q α) (q : Q) :
    A.IsProperFrom q ↔ ∑' x : List α, A.stringProbFrom q x = 1 := by
  rfl

/-- A PDFA is proper if its generated string probabilities sum to `1`. -/
def IsProper (A : PDFA Q α) : Prop :=
  A.IsProperFrom A.start

theorem isProper_iff (A : PDFA Q α) :
    A.IsProper ↔ ∑' x : List α, A.stringProb x = 1 := by
  rfl

/-- A PDFA is everywhere proper if every state generates a proper distribution on `Σ*`. -/
def IsEverywhereProper (A : PDFA Q α) : Prop :=
  ∀ q : Q, A.IsProperFrom q

theorem isEverywhereProper_iff (A : PDFA Q α) :
    A.IsEverywhereProper ↔ ∀ q : Q, A.IsProperFrom q := by
  rfl

theorem IsEverywhereProper.isProper {A : PDFA Q α} (h : A.IsEverywhereProper) : A.IsProper :=
  h A.start

/-- The total length-`n` path probability decays geometrically when stopping probabilities have a
uniform positive lower bound `ε`. -/
theorem sum_pathProbFrom_le_pow (A : PDFA Q α) {ε : ℝ}
    (hε : ∀ q : Q, ε ≤ A.stopProb q) (q : Q) (n : ℕ) :
    ∑ f : Fin n → α, A.pathProbFrom q (List.ofFn f) ≤ (1 - ε) ^ n := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have hsplit :
        ∑ f : Fin (n + 1) → α, A.pathProbFrom q (List.ofFn f) =
          ∑ a : α, A.transProb q a *
            ∑ g : Fin n → α, A.pathProbFrom (A.tr q a) (List.ofFn g) := by
      have heq :
          ∑ p : α × (Fin n → α),
              A.transProb q p.1 * A.pathProbFrom (A.tr q p.1) (List.ofFn p.2) =
            ∑ a : α, A.transProb q a *
              ∑ g : Fin n → α, A.pathProbFrom (A.tr q a) (List.ofFn g) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [← Finset.mul_sum]
      rw [← heq]
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).symm _ _ fun f ↦ ?_
      change A.pathProbFrom q (List.ofFn f) =
        A.transProb q (f 0) * A.pathProbFrom (A.tr q (f 0)) (List.ofFn (Fin.tail f))
      rw [← pathProbFrom_cons]
      exact congrArg (A.pathProbFrom q) (List.ofFn_succ (f := f))
    rw [hsplit, pow_succ']
    calc ∑ a : α, A.transProb q a *
            ∑ g : Fin n → α, A.pathProbFrom (A.tr q a) (List.ofFn g)
        ≤ ∑ a : α, A.transProb q a * (1 - ε) ^ n := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (ih (A.tr q a)) (A.transProb_nonneg q a)
      _ = (∑ a : α, A.transProb q a) * (1 - ε) ^ n := by rw [← Finset.sum_mul]
      _ = (1 - A.stopProb q) * (1 - ε) ^ n := by rw [A.sum_transProb_eq_one_sub_stopProb]
      _ ≤ (1 - ε) * (1 - ε) ^ n := by
          have h1ε : 0 ≤ 1 - ε := by linarith [hε q, A.stopProb_le_one q]
          exact mul_le_mul_of_nonneg_right (by linarith [hε q]) (pow_nonneg h1ε n)

/-- If stopping probabilities have a uniform positive lower bound `ε > 0`, the PDFA is everywhere
proper. -/
theorem isEverywhereProper_of_stopProb_pos_lower_bound (A : PDFA Q α) {ε : ℝ} (hεpos : 0 < ε)
    (hε : ∀ q : Q, ε ≤ A.stopProb q) : A.IsEverywhereProper := by
  intro q
  refine le_antisymm (A.tsum_stringProbFrom_le_one q) ?_
  have h1ε_nonneg : 0 ≤ 1 - ε := by linarith [hε q, A.stopProb_le_one q]
  have h1ε_lt : 1 - ε < 1 := by linarith
  have htend_pow : Tendsto (fun n : ℕ ↦ (1 - ε) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1ε_nonneg h1ε_lt
  have hbound : ∀ n : ℕ, 1 - (1 - ε) ^ n ≤ ∑' x : List α, A.stringProbFrom q x := by
    intro n
    classical
    let S : Finset (List α) :=
      (Finset.range n).biUnion fun k ↦
        (Finset.univ : Finset (Fin k → α)).map ⟨List.ofFn, List.ofFn_injective⟩
    have heq : ∑ x ∈ S, A.stringProbFrom q x =
        ∑ k ∈ Finset.range n, ∑ g : Fin k → α, A.stringProbFrom q (List.ofFn g) := by
      rw [Finset.sum_biUnion (pairwiseDisjoint_ofFn_map (α := α) n)]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    have hle_tsum : ∑ x ∈ S, A.stringProbFrom q x ≤ ∑' x : List α, A.stringProbFrom q x :=
      (A.summable_stringProbFrom q).sum_le_tsum S (fun x _ ↦ A.stringProbFrom_nonneg q x)
    have hmass := A.sum_stringProbFrom_lt_length_add_pathProbFrom q n
    have hpow := A.sum_pathProbFrom_le_pow hε q n
    linarith
  have htend_lhs : Tendsto (fun n : ℕ ↦ 1 - (1 - ε) ^ n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub htend_pow
  rw [sub_zero] at htend_lhs
  exact le_of_tendsto_of_tendsto htend_lhs tendsto_const_nhds (Eventually.of_forall hbound)

/-- Canonical `PMF (List α)` induced by a proper PDFA. -/
noncomputable def IsProper.toPMF {A : PDFA Q α} (hA : A.IsProper) : PMF (List α) :=
  ⟨fun x ↦ ENNReal.ofReal (A.stringProb x), by
    have hsumR : HasSum (fun x ↦ ((⟨A.stringProb x, A.stringProb_nonneg x⟩ : NNReal) : ℝ))
        ((1 : NNReal) : ℝ) := by
      change HasSum A.stringProb 1
      rw [← hA]
      exact A.summable_stringProb.hasSum
    have hsumNN : HasSum (fun x ↦ (⟨A.stringProb x, A.stringProb_nonneg x⟩ : NNReal)) 1 :=
      NNReal.hasSum_coe.1 hsumR
    have hsumE := ENNReal.hasSum_coe.2 hsumNN
    refine hsumE.congr_fun fun x ↦ ?_
    exact ENNReal.ofReal_eq_coe_nnreal (A.stringProb_nonneg x)⟩

@[simp]
theorem IsProper.toPMF_apply {A : PDFA Q α} (hA : A.IsProper) (x : List α) :
    hA.toPMF x = ENNReal.ofReal (A.stringProb x) := by
  rfl

end PDFA

/-! ### String Probability Distributions and Prefix Probabilities -/

/-- A proper probability distribution over finite strings `Σ*`: nonnegative and summing to `1`. -/
def IsStringDist {α : Type*} (P : List α → ℝ) : Prop :=
  (∀ x : List α, 0 ≤ P x) ∧ HasSum P 1

theorem IsStringDist.nonneg {α : Type*} {P : List α → ℝ} (hP : IsStringDist P) (x : List α) :
    0 ≤ P x := hP.1 x

theorem IsStringDist.hasSum {α : Type*} {P : List α → ℝ} (hP : IsStringDist P) :
    HasSum P 1 := hP.2

theorem IsStringDist.summable {α : Type*} {P : List α → ℝ} (hP : IsStringDist P) :
    Summable P := hP.2.summable

theorem IsStringDist.tsum_eq_one {α : Type*} {P : List α → ℝ} (hP : IsStringDist P) :
    ∑' x : List α, P x = 1 := hP.2.tsum_eq

theorem IsStringDist.sum_le_one {α : Type*} {P : List α → ℝ} (hP : IsStringDist P)
    (S : Finset (List α)) : ∑ x ∈ S, P x ≤ 1 := by
  rw [← hP.tsum_eq_one]
  exact hP.summable.sum_le_tsum S (fun x _ ↦ hP.nonneg x)

theorem IsStringDist.le_one {α : Type*} {P : List α → ℝ} (hP : IsStringDist P) (x : List α) :
    P x ≤ 1 := by
  simpa using hP.sum_le_one {x}

/-- Every `PMF (List α)` yields an `IsStringDist` via `ENNReal.toReal`. -/
theorem pmf_toReal_isStringDist {α : Type*} (μ : PMF (List α)) :
    IsStringDist (fun x ↦ (μ x).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hne : ∑' x, μ x ≠ ⊤ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
  have hsum : HasSum (fun x ↦ (μ x).toReal) (∑' x, (μ x).toReal) :=
    ENNReal.hasSum_toReal hne
  have heq : ∑' x, (μ x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ μ.apply_ne_top x), μ.tsum_coe, ENNReal.toReal_one]
  rwa [heq] at hsum

/-- Every proper PDFA yields an `IsStringDist`. -/
theorem PDFA.IsProper.isStringDist {Q α : Type*} [Fintype α] {A : PDFA Q α} (hA : A.IsProper) :
    IsStringDist A.stringProb :=
  ⟨A.stringProb_nonneg, by rw [← hA]; exact A.summable_stringProb.hasSum⟩

/-- Cylinder (prefix) probability `P(x Σ*) = ∑' w : List α, P (x ++ w)` (`main.tex:444-456`). -/
noncomputable def prefixProb {α : Type*} (P : List α → ℝ) (x : List α) : ℝ :=
  ∑' w : List α, P (x ++ w)

theorem prefixProb_eq_tsum {α : Type*} (P : List α → ℝ) (x : List α) :
    prefixProb P x = ∑' w : List α, P (x ++ w) := by
  rfl

theorem summable_append_left {α : Type*} {P : List α → ℝ} (hsum : Summable P) (x : List α) :
    Summable (fun w : List α ↦ P (x ++ w)) :=
  hsum.comp_injective (List.append_right_injective x)

theorem le_prefixProb_of_append {α : Type*} {P : List α → ℝ} (hnonneg : ∀ y, 0 ≤ P y)
    (hsum : Summable P) (x w : List α) : P (x ++ w) ≤ prefixProb P x := by
  rw [prefixProb_eq_tsum]
  exact (summable_append_left hsum x).le_tsum w (fun u _ ↦ hnonneg (x ++ u))

theorem prefixProb_nonneg {α : Type*} {P : List α → ℝ} (hnonneg : ∀ x, 0 ≤ P x) (x : List α) :
    0 ≤ prefixProb P x :=
  tsum_nonneg fun w ↦ hnonneg (x ++ w)

theorem prefixProb_nil {α : Type*} {P : List α → ℝ} (hP : IsStringDist P) :
    prefixProb P [] = 1 := by
  simp [prefixProb, hP.tsum_eq_one]

theorem self_le_prefixProb {α : Type*} {P : List α → ℝ} (hnonneg : ∀ x, 0 ≤ P x)
    (hsum : Summable P) (x : List α) : P x ≤ prefixProb P x := by
  have hs := summable_append_left hsum x
  unfold prefixProb
  simpa using hs.le_tsum [] (fun w _ ↦ hnonneg (x ++ w))

/-- Fundamental cylinder decomposition: `P(x Σ*) = P(x) + ∑ a ∈ Σ, P(x a Σ*)`. -/
theorem prefixProb_eq_add_sum {α : Type*} [Fintype α] {P : List α → ℝ}
    (hsum : Summable P) (x : List α) :
    prefixProb P x = P x + ∑ a : α, prefixProb P (x ++ [a]) := by
  classical
  have hs : Summable (fun w : List α ↦ P (x ++ w)) := summable_append_left hsum x
  have hsplit := hs.sum_add_tsum_compl (s := ({[]} : Finset (List α)))
  rw [Finset.sum_singleton, List.append_nil] at hsplit
  unfold prefixProb
  rw [← hsplit]
  congr 1
  let e : (α × List α) ≃ ↥(({[]} : Finset (List α)) : Set (List α))ᶜ :=
    { toFun := fun p ↦ ⟨p.1 :: p.2, by simp⟩
      invFun := fun s ↦ match hs' : s.1 with
        | [] => False.elim (by simpa [hs'] using s.2)
        | a :: w => (a, w)
      left_inv := fun p ↦ rfl
      right_inv := fun s ↦ by
        rcases s with ⟨w, hw⟩
        cases w with
        | nil => exact False.elim (by simp at hw)
        | cons a w => rfl }
  rw [← Equiv.tsum_eq e (fun s ↦ P (x ++ s.1))]
  have hsProd : Summable (fun p : α × List α ↦ P (x ++ p.1 :: p.2)) :=
    (hs.subtype _).comp_injective e.injective
  have hsEach : ∀ a : α, Summable (fun w : List α ↦ P (x ++ a :: w)) := fun a ↦
    hsProd.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  change ∑' p : α × List α, P (x ++ p.1 :: p.2) = ∑ a : α, ∑' w : List α, P ((x ++ [a]) ++ w)
  rw [Summable.tsum_prod' hsProd hsEach, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [List.append_assoc, List.singleton_append]

theorem prefixProb_append_singleton_le {α : Type*} {P : List α → ℝ}
    (hnonneg : ∀ x, 0 ≤ P x) (hsum : Summable P) (x : List α) (a : α) :
    prefixProb P (x ++ [a]) ≤ prefixProb P x := by
  unfold prefixProb
  have hs : Summable (fun w : List α ↦ P (x ++ w)) := summable_append_left hsum x
  have hcomp := tsum_comp_le_tsum_of_inj hs (fun w ↦ hnonneg (x ++ w))
    (i := fun w : List α ↦ a :: w) (fun _ _ h ↦ (List.cons.inj h).2)
  simpa only [Function.comp_def, List.append_assoc, List.singleton_append] using hcomp

theorem prefixProb_le_one {α : Type*} {P : List α → ℝ}
    (hP : IsStringDist P) (x : List α) : prefixProb P x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => rw [prefixProb_nil hP]
  | append_singleton x a ih =>
    exact (prefixProb_append_singleton_le hP.nonneg hP.summable x a).trans ih

/-- On any PDFA, `prefixProb A.stringProb x = A.pathProb x * ∑' w, A.stringProbFrom (mtr x) w`. -/
theorem PDFA.prefixProb_stringProb_eq {Q α : Type*} [Fintype α] (A : PDFA Q α) (x : List α) :
    prefixProb A.stringProb x =
      A.pathProb x * ∑' w : List α, A.stringProbFrom (A.mtr A.start x) w := by
  simp only [prefixProb, PDFA.stringProb, PDFA.stringProbFrom_append, PDFA.pathProb, tsum_mul_left]

/-- On an everywhere-proper PDFA, the cylinder probability `P(x Σ*)` equals `A.pathProb x`. -/
theorem PDFA.IsEverywhereProper.prefixProb_eq_pathProb {Q α : Type*} [Fintype α]
    {A : PDFA Q α} (hA : A.IsEverywhereProper) (x : List α) :
    prefixProb A.stringProb x = A.pathProb x := by
  rw [A.prefixProb_stringProb_eq x, hA (A.mtr A.start x), mul_one]

/-- On an everywhere-proper PDFA, the stopping probability at `mtr x` equals `P(x) / P(x Σ*)`
whenever `P(x Σ*) > 0`. -/
theorem PDFA.IsEverywhereProper.stopProb_eq_div_prefixProb {Q α : Type*} [Fintype α]
    {A : PDFA Q α} (hA : A.IsEverywhereProper) {x : List α}
    (hx : 0 < prefixProb A.stringProb x) :
    A.stopProb (A.mtr A.start x) = A.stringProb x / prefixProb A.stringProb x := by
  rw [hA.prefixProb_eq_pathProb x] at hx ⊢
  rw [A.stringProb_eq_pathProb_mul_stopProb x, mul_div_cancel_left₀ _ hx.ne']

/-- On an everywhere-proper PDFA, the transition probability `π(mtr x, a)` equals
`P(x a Σ*) / P(x Σ*)` whenever `P(x Σ*) > 0`. -/
theorem PDFA.IsEverywhereProper.transProb_eq_div_prefixProb {Q α : Type*} [Fintype α]
    {A : PDFA Q α} (hA : A.IsEverywhereProper) {x : List α}
    (hx : 0 < prefixProb A.stringProb x) (a : α) :
    A.transProb (A.mtr A.start x) a =
      prefixProb A.stringProb (x ++ [a]) / prefixProb A.stringProb x := by
  rw [hA.prefixProb_eq_pathProb x] at hx
  rw [hA.prefixProb_eq_pathProb (x ++ [a]), hA.prefixProb_eq_pathProb x]
  rw [A.pathProb_append_singleton x a, mul_div_cancel_left₀ _ hx.ne']

/-- Finite sums of a nonnegative summable function over any exhausting sequence of `Finset`s
converge to its `tsum`. -/
theorem tendsto_sum_of_exhausting {β : Type*} {f : β → ℝ} (hf_nonneg : ∀ w, 0 ≤ f w)
    (hf_sum : Summable f) {S : ℕ → Finset β}
    (hS : ∀ w : β, ∀ᶠ n in atTop, w ∈ S n) :
    Tendsto (fun n ↦ ∑ w ∈ S n, f w) atTop (𝓝 (∑' w, f w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas : ∀ᶠ s : Finset β in atTop, ∑ b ∈ s, f b ∈ Metric.ball (∑' w, f w) ε :=
    hf_sum.hasSum.eventually (Metric.ball_mem_nhds _ hε)
  rcases Filter.eventually_atTop.1 hhas with ⟨F, hF⟩
  have hsub : ∀ᶠ n in atTop, F ⊆ S n := by
    have hall : ∀ᶠ n in atTop, ∀ w ∈ F, w ∈ S n :=
      (Filter.eventually_all_finset F).2 fun w _ ↦ hS w
    exact hall.mono fun n hn w hw ↦ hn w hw
  rcases Filter.eventually_atTop.1 hsub with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hF_close : dist (∑ w ∈ F, f w) (∑' w, f w) < ε := Metric.mem_ball.1 (hF F Subset.rfl)
  rw [Real.dist_eq] at hF_close ⊢
  have hF_le : ∑ w ∈ F, f w ≤ ∑ w ∈ S n, f w :=
    Finset.sum_le_sum_of_subset_of_nonneg (hN n hn) fun w _ _ ↦ hf_nonneg w
  have hS_le : ∑ w ∈ S n, f w ≤ ∑' w, f w :=
    hf_sum.sum_le_tsum (S n) fun w _ ↦ hf_nonneg w
  have hF_le_tsum : ∑ w ∈ F, f w ≤ ∑' w, f w := hF_le.trans hS_le
  rw [abs_of_nonpos (sub_nonpos.2 hF_le_tsum)] at hF_close
  rw [abs_of_nonpos (sub_nonpos.2 hS_le)]
  linarith

/-! ### Partial Deterministic Automata and Observation Trees (Section 2, `main.tex:84`) -/

/-- A partial deterministic automaton `(Q, q₀, τ)` with partial transition function
`tr : Q → α → Option Q`, modeling observation trees and intermediate red-blue hypotheses
(`main.tex:84, 231, 271, 315`). -/
@[ext]
structure PartialDA (Q α : Type*) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Partial transition function `τ : Q × Σ ⇀ Q`. -/
  tr : Q → α → Option Q

namespace PartialDA

variable {Q α : Type*}

/-- Extended partial transition function `τ(q, x)`. -/
def mtr (M : PartialDA Q α) : Q → List α → Option Q
  | q, [] => some q
  | q, a :: x => (M.tr q a).bind (fun q' ↦ M.mtr q' x)

@[simp]
theorem mtr_nil (M : PartialDA Q α) (q : Q) : M.mtr q [] = some q := by
  rfl

@[simp]
theorem mtr_cons (M : PartialDA Q α) (q : Q) (a : α) (x : List α) :
    M.mtr q (a :: x) = (M.tr q a).bind (fun q' ↦ M.mtr q' x) := by
  rfl

theorem mtr_singleton (M : PartialDA Q α) (q : Q) (a : α) :
    M.mtr q [a] = M.tr q a := by
  rw [mtr_cons]
  cases M.tr q a <;> rfl

theorem mtr_append (M : PartialDA Q α) (q : Q) (x y : List α) :
    M.mtr q (x ++ y) = (M.mtr q x).bind (fun q' ↦ M.mtr q' y) := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    simp only [List.cons_append, mtr_cons]
    cases h : M.tr q a with
    | none => rfl
    | some q' => exact ih q'

/-- Evaluation from the start state: `τ(q₀, x)`. -/
def eval (M : PartialDA Q α) (x : List α) : Option Q :=
  M.mtr M.start x

@[simp]
theorem eval_nil (M : PartialDA Q α) : M.eval [] = some M.start := by
  rfl

theorem eval_append (M : PartialDA Q α) (x y : List α) :
    M.eval (x ++ y) = (M.eval x).bind (fun q' ↦ M.mtr q' y) :=
  M.mtr_append M.start x y

/-- Reachability from state `q` (`Q_{τ(q)}` in `main.tex:84`). -/
def ReachableFrom (M : PartialDA Q α) (q q' : Q) : Prop :=
  ∃ x : List α, M.mtr q x = some q'

/-- `x` is a shortest string reaching `q'` from `q` (`X_{τ(q)}` in `main.tex:84`). -/
def IsShortestString (M : PartialDA Q α) (q q' : Q) (x : List α) : Prop :=
  M.mtr q x = some q' ∧ ∀ x' : List α, M.mtr q x' = some q' → x.length ≤ x'.length

/-- A partial deterministic automaton is an observation tree iff every state `q` has a unique
access string `x_q^A` with `τ(q₀, x_q^A) = q` (`main.tex:84`). -/
def IsObservationTree (M : PartialDA Q α) : Prop :=
  ∀ q : Q, ∃! x : List α, M.eval x = some q

/-- The unique access string `x_q^A` of state `q` in an observation tree (`main.tex:84`). -/
noncomputable def IsObservationTree.accessString {M : PartialDA Q α}
    (hOT : M.IsObservationTree) (q : Q) : List α :=
  (hOT q).choose

theorem IsObservationTree.eval_accessString {M : PartialDA Q α}
    (hOT : M.IsObservationTree) (q : Q) : M.eval (hOT.accessString q) = some q :=
  (hOT q).choose_spec.1

theorem IsObservationTree.accessString_unique {M : PartialDA Q α}
    (hOT : M.IsObservationTree) {q : Q} {x : List α} (hx : M.eval x = some q) :
    x = hOT.accessString q :=
  (hOT q).choose_spec.2 x hx

/-- On an observation tree, every state `q'` reachable from `q` has a unique reaching string
(hence a unique shortest string in `X_{τ(q)}`), verifying the remark in `main.tex:84`. -/
theorem IsObservationTree.unique_shortest_string {M : PartialDA Q α}
    (hOT : M.IsObservationTree) {q q' : Q} (hreach : M.ReachableFrom q q') :
    ∃! x : List α, M.IsShortestString q q' x := by
  rcases hreach with ⟨x, hx⟩
  have huniq : ∀ y : List α, M.mtr q y = some q' → y = x := by
    intro y hy
    have h1 : M.eval (hOT.accessString q ++ y) = some q' := by
      rw [M.eval_append, hOT.eval_accessString q]
      exact hy
    have h2 : M.eval (hOT.accessString q ++ x) = some q' := by
      rw [M.eval_append, hOT.eval_accessString q]
      exact hx
    have heq := (hOT.accessString_unique h1).trans (hOT.accessString_unique h2).symm
    exact List.append_cancel_left heq
  refine ⟨x, ⟨hx, fun y hy ↦ (huniq y hy ▸ le_rfl)⟩, fun y hy ↦ huniq y hy.1⟩

end PartialDA

/-! ### Finite Prefix Trees and Algorithm 1 (`ExtendFringe`, `main.tex:146-166`) -/

/-- A finite prefix-closed set of strings containing `[]`, representing the node set of an
observation tree indexed by each node's unique access string. -/
@[ext]
structure PrefixTree (α : Type*) where
  /-- Finite set of access strings currently in the observation tree. -/
  nodes : Finset (List α)
  /-- The root node `λ` (`[]`) is always present. -/
  nil_mem : [] ∈ nodes
  /-- Every parent of a node in the tree is in the tree. -/
  prefix_closed : ∀ {x : List α} {a : α}, x ++ [a] ∈ nodes → x ∈ nodes

namespace PrefixTree

variable {α : Type*}

/-- Any prefix of a node in a prefix tree is also in the prefix tree. -/
theorem mem_of_append {T : PrefixTree α} {x y : List α} (h : x ++ y ∈ T.nodes) :
    x ∈ T.nodes := by
  induction y using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton y a ih =>
    rw [← List.append_assoc] at h
    exact ih (T.prefix_closed h)

/-- Every `x.take k` of a node `x ∈ T.nodes` belongs to `T.nodes`. -/
theorem take_mem {T : PrefixTree α} {x : List α} (hx : x ∈ T.nodes) (k : ℕ) :
    x.take k ∈ T.nodes := by
  have h : x.take k ++ x.drop k ∈ T.nodes := by simpa using hx
  exact T.mem_of_append h

/-- Canonical `PartialDA` associated with a `PrefixTree` (`τ(x, a) = some (x ++ [a])` iff
`x ++ [a] ∈ T.nodes`). -/
noncomputable def toPartialDA (T : PrefixTree α) : PartialDA {x // x ∈ T.nodes} α where
  start := ⟨[], T.nil_mem⟩
  tr q a := by
    classical
    exact if h : q.1 ++ [a] ∈ T.nodes then some ⟨q.1 ++ [a], h⟩ else none

theorem toPartialDA_mtr (T : PrefixTree α) (q : {x // x ∈ T.nodes}) (y : List α) :
    T.toPartialDA.mtr q y =
      by classical exact if h : q.1 ++ y ∈ T.nodes then some ⟨q.1 ++ y, h⟩ else none := by
  classical
  induction y generalizing q with
  | nil => simp [q.2]
  | cons a y ih =>
    rw [PartialDA.mtr_cons]
    have htr : T.toPartialDA.tr q a =
        if h : q.1 ++ [a] ∈ T.nodes then some ⟨q.1 ++ [a], h⟩ else none := by
      simp [toPartialDA]
    rw [htr]
    by_cases h1 : q.1 ++ [a] ∈ T.nodes
    · simp only [h1, ↓reduceDIte, Option.bind_some]
      rw [ih ⟨q.1 ++ [a], h1⟩]
      simp [List.append_assoc]
    · simp only [h1, ↓reduceDIte, Option.bind_none]
      have h2 : q.1 ++ a :: y ∉ T.nodes := by
        intro hmem
        have h3 : (q.1 ++ [a]) ++ y ∈ T.nodes := by simpa [List.append_assoc] using hmem
        exact h1 (T.mem_of_append h3)
      simp only [h2, ↓reduceDIte]

/-- Every finite `PrefixTree` realizes an observation tree (`PartialDA.IsObservationTree`) whose
unique access string for node `⟨x, hx⟩` is `x`. -/
theorem toPartialDA_isObservationTree (T : PrefixTree α) :
    T.toPartialDA.IsObservationTree := by
  classical
  intro q
  refine ⟨q.1, ?_, ?_⟩
  · change T.toPartialDA.mtr ⟨[], T.nil_mem⟩ q.1 = some q
    rw [T.toPartialDA_mtr]
    simp [q.2]
  · intro x hx
    change T.toPartialDA.mtr ⟨[], T.nil_mem⟩ x = some q at hx
    rw [T.toPartialDA_mtr] at hx
    simp only [List.nil_append] at hx
    split_ifs at hx with h
    exact congrArg Subtype.val (Option.some.inj hx)

/-- The initial single-node observation tree `{λ}` (`main.tex:131`). -/
def root : PrefixTree α where
  nodes := {[]}
  nil_mem := Finset.mem_singleton_self []
  prefix_closed := by
    intro x a h
    rw [Finset.mem_singleton] at h
    exact (List.append_ne_nil_of_right_ne_nil x (List.cons_ne_nil a []) h).elim

@[simp]
theorem mem_root_iff (x : List α) : x ∈ (root (α := α)).nodes ↔ x = [] :=
  Finset.mem_singleton

/-- Algorithm 1 (`ExtendFringe`, `main.tex:146-166`): given a fringe `F ⊆ T.nodes`, adjoin all
one-symbol extensions `q ++ [a]` for `q ∈ F` and `a ∈ Σ`. -/
def extendFringeWith [Fintype α] [DecidableEq α] (T : PrefixTree α) (F : Finset (List α))
    (hF : F ⊆ T.nodes) : PrefixTree α where
  nodes := T.nodes ∪ F.biUnion fun q ↦ Finset.univ.image fun a : α ↦ q ++ [a]
  nil_mem := Finset.mem_union_left _ T.nil_mem
  prefix_closed := by
    intro x a h
    rw [Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl (T.prefix_closed h)
    · rw [Finset.mem_biUnion] at h
      rcases h with ⟨q, hq, ha⟩
      rw [Finset.mem_image] at ha
      rcases ha with ⟨b, -, hqb⟩
      have hxq : x = q := (List.append_inj_left' hqb rfl).symm
      subst hxq
      exact Or.inl (hF hq)

/-- Extending the entire current tree by one symbol (`ExtendFringe` on all leaves/nodes). -/
def extendFringe [Fintype α] [DecidableEq α] (T : PrefixTree α) : PrefixTree α :=
  T.extendFringeWith T.nodes Subset.rfl

theorem mem_extendFringe_iff [Fintype α] [DecidableEq α] (T : PrefixTree α) (y : List α) :
    y ∈ T.extendFringe.nodes ↔ y ∈ T.nodes ∨ ∃ q ∈ T.nodes, ∃ a : α, q ++ [a] = y := by
  simp [extendFringe, extendFringeWith]

/-- The full observation tree of depth `d`, containing all strings of length `≤ d`. -/
def fullTree [Fintype α] [DecidableEq α] : ℕ → PrefixTree α
  | 0 => root
  | d + 1 => (fullTree d).extendFringe

@[simp]
theorem fullTree_zero [Fintype α] [DecidableEq α] :
    fullTree (α := α) 0 = root := by
  rfl

@[simp]
theorem fullTree_succ [Fintype α] [DecidableEq α] (d : ℕ) :
    fullTree (α := α) (d + 1) = (fullTree d).extendFringe := by
  rfl

theorem mem_fullTree_iff [Fintype α] [DecidableEq α] (d : ℕ) (x : List α) :
    x ∈ (fullTree (α := α) d).nodes ↔ x.length ≤ d := by
  induction d generalizing x with
  | zero =>
    simp [fullTree]
  | succ d ih =>
    rw [fullTree, mem_extendFringe_iff]
    constructor
    · rintro (h | ⟨q, hq, a, rfl⟩)
      · exact Nat.le_succ_of_le ((ih x).1 h)
      · have hqd := (ih q).1 hq
        simp only [List.length_append, List.length_singleton]
        omega
    · intro hx
      cases x using List.reverseRecOn with
      | nil => exact Or.inl (fullTree d).nil_mem
      | append_singleton q a =>
        refine Or.inr ⟨q, (ih q).2 ?_, a, rfl⟩
        simp only [List.length_append, List.length_singleton] at hx
        omega

/-- Iterating `extendFringe` `d` times from `root` yields `fullTree d`. -/
theorem iterate_extendFringe_root [Fintype α] [DecidableEq α] (d : ℕ) :
    (extendFringe (α := α))^[d] root = fullTree d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- Add all prefixes of a string `x` to a prefix tree (counterexample path insertion,
Section 3.3 `main.tex:315`). -/
def addPath [DecidableEq α] (T : PrefixTree α) (x : List α) : PrefixTree α where
  nodes := T.nodes ∪ (Finset.range (x.length + 1)).image fun k ↦ x.take k
  nil_mem := Finset.mem_union_left _ T.nil_mem
  prefix_closed := by
    intro y a h
    rw [Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl (T.prefix_closed h)
    · right
      rw [Finset.mem_image] at h ⊢
      rcases h with ⟨k, hk, htake⟩
      have hk_le : k ≤ x.length := by
        have hk' := Finset.mem_range.1 hk
        omega
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        subst hk0
        simp only [List.take_zero] at htake
        exact List.append_ne_nil_of_right_ne_nil y (List.cons_ne_nil a []) htake.symm
      refine ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
      have htake_eq : x.take (k - 1) ++ [x[k - 1]'(by omega)] = x.take k := by
        have h1 := List.take_concat_get' x (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk_pos] at h1
        exact h1
      rw [htake] at htake_eq
      exact List.append_inj_left' htake_eq rfl

theorem subset_addPath [DecidableEq α] (T : PrefixTree α) (x : List α) :
    T.nodes ⊆ (T.addPath x).nodes :=
  Finset.subset_union_left

theorem mem_addPath_self [DecidableEq α] (T : PrefixTree α) (x : List α) :
    x ∈ (T.addPath x).nodes := by
  refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨x.length, Finset.mem_range.2 (by omega), ?_⟩)
  exact List.take_length

/-- A sequence of observation trees `T : ℕ → PrefixTree α` is exhausting if every string
`x ∈ Σ*` eventually belongs to `T d`. -/
def IsExhausting (T : ℕ → PrefixTree α) : Prop :=
  ∀ x : List α, ∀ᶠ d in atTop, x ∈ (T d).nodes

theorem IsExhausting.eventually_mem {T : ℕ → PrefixTree α} (hT : IsExhausting T) (x : List α) :
    ∀ᶠ d in atTop, x ∈ (T d).nodes :=
  hT x

/-- The sequence of full-depth trees `fullTree d = extendFringe^[d] root` is exhausting. -/
theorem fullTree_isExhausting [Fintype α] [DecidableEq α] :
    IsExhausting (fullTree (α := α)) := by
  intro x
  rw [Filter.eventually_atTop]
  exact ⟨x.length, fun d hd ↦ (mem_fullTree_iff d x).2 hd⟩

/-- Any sequence of prefix trees containing `fullTree d` at round `d` (such as Algorithm 7 with
`ExtendFringe` plus counterexample paths) is exhausting. -/
theorem isExhausting_of_fullTree_subset [Fintype α] [DecidableEq α] {T : ℕ → PrefixTree α}
    (h : ∀ d, (fullTree d).nodes ⊆ (T d).nodes) : IsExhausting T := fun x ↦
  (fullTree_isExhausting x).mono fun d hd ↦ h d hd

end PrefixTree

end Papers.arxiv_2406_18328
