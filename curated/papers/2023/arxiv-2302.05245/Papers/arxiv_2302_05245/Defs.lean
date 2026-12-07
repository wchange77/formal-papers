module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import CslibFrontier.DataStructure.CountMin.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Conservative Count-Min Sketch and Mixed Hash Hypergraphs

This module defines the basic and conservative Count-Min sketches with variable hash counts on
finite multi-hypergraphs (`MultiHypergraph` from `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`
), relative and combined error metrics, step-distribution parameters, hypergraph peelability and
parallel peeling rounds, edge-neighborhood balls, and mixed hash hypergraph configurations.

## Main definitions

- `Papers.arxiv_2302_05245.edgeEstimate`, `basicStep`, `basicCounters`, `basicEstimate`,
  `conservativeStep`, `conservativeCounters`, `conservativeEstimate`: basic and conservative
  Count-Min sketches on a hash multi-hypergraph.
- `Papers.arxiv_2302_05245.relativeError`, `combinedError`, `combinedHotError`, `loadFactor`,
  `stepHotProb`, `stepColdProb`: error metrics and step-distribution probabilities.
- `Papers.arxiv_2302_05245.hashHypergraph`, `uniformHashHypergraph`, `MixedHashMap`,
  `MixedHashMap.toMultiHypergraph`, `eraseEdge`: hash multi-hypergraph models.
- `Papers.arxiv_2302_05245.IsPeelable`, `peelIter`, `edgeBall`: hypergraph peelability,
  parallel 2-core peeling rounds, and radius-`r` edge neighborhoods.

## Main results

- `count_le_conservativeEstimate`: conservative Count-Min never underestimates true counts.
- `conservativeCounters_le_basicCounters`, `conservativeEstimate_le_basicEstimate`: conservative
  Count-Min counters and estimates are pointwise bounded above by basic Count-Min.
- `conservativeCounters_eq_basicCounters_of_isUniform_one`: coincidence when all edges have size 1.
- `one_le_incrementCount`, `incrementCount_le_card_inc`: per-insertion growth-rate bounds.
- `combinedError_eq_sum_overestimate`, `combinedHotError_eq_sum_overestimate`: weighted error
  identities.
- `stepHotProb_add_stepColdProb`, `stepHotProb_div_stepColdProb`: step-distribution identities.
- `isPeelable_iff_exists_stripSeq_all`: equivalence of peelability with complete 2-stripping.

## References

- É. Fusy, G. Kucherov, *Count-min sketch with variable number of hash functions: an experimental
  study*, arXiv:2302.05245, 2023.
- É. Fusy, G. Kucherov, *Conservative Count-Min sketch and random hypergraph peeling*, CIAC 2023.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset
open scoped BigOperators

section CountMin

variable {V E : Type*}

/-- Bridge between `List.count` on an unweighted stream and `Cslib.DataStructure.CountMin.frequency`
on the corresponding unit-weight stream. -/
theorem count_eq_cslib_frequency [DecidableEq E] (I : List E) (e : E) :
    I.count e = Cslib.DataStructure.CountMin.frequency (I.map (·, 1)) e := by
  induction I with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, Cslib.DataStructure.CountMin.frequency_cons, List.count_cons, ih]
    by_cases h : x = e
    · subst h; simp [Nat.add_comm]
    · simp [h]

/-- The Count-Min estimate of an edge `e` under counter array `A` is the minimum counter value
among vertices incident to `e` (defaulting to `0` if `H.inc e` is empty). -/
noncomputable def edgeEstimate (H : MultiHypergraph V E) (A : V → ℕ) (e : E) : ℕ :=
  if h : (H.inc e).Nonempty then (H.inc e).inf' h A else 0

lemma edgeEstimate_of_nonempty {H : MultiHypergraph V E} {A : V → ℕ} {e : E}
    (he : (H.inc e).Nonempty) :
    edgeEstimate H A e = (H.inc e).inf' he A := by
  simp [edgeEstimate, he]

lemma edgeEstimate_of_empty {H : MultiHypergraph V E} {A : V → ℕ} {e : E}
    (he : H.inc e = ∅) :
    edgeEstimate H A e = 0 := by
  simp [edgeEstimate, he]

theorem edgeEstimate_le_of_mem {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V}
    (hv : v ∈ H.inc e) :
    edgeEstimate H A e ≤ A v := by
  have he : (H.inc e).Nonempty := ⟨v, hv⟩
  rw [edgeEstimate_of_nonempty he]
  exact Finset.inf'_le A hv

theorem exists_mem_inc_eq_edgeEstimate {H : MultiHypergraph V E} {A : V → ℕ} {e : E}
    (he : (H.inc e).Nonempty) :
    ∃ v ∈ H.inc e, A v = edgeEstimate H A e := by
  rw [edgeEstimate_of_nonempty he]
  rcases Finset.exists_mem_eq_inf' he A with ⟨v, hv, hEq⟩
  exact ⟨v, hv, hEq.symm⟩

theorem le_edgeEstimate_iff {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {c : ℕ}
    (he : (H.inc e).Nonempty) :
    c ≤ edgeEstimate H A e ↔ ∀ v ∈ H.inc e, c ≤ A v := by
  rw [edgeEstimate_of_nonempty he, Finset.le_inf'_iff]

theorem edgeEstimate_mono {H : MultiHypergraph V E} {A₁ A₂ : V → ℕ}
    (hA : ∀ v, A₁ v ≤ A₂ v) (e : E) :
    edgeEstimate H A₁ e ≤ edgeEstimate H A₂ e := by
  by_cases he : (H.inc e).Nonempty
  · rw [edgeEstimate_of_nonempty he, edgeEstimate_of_nonempty he, Finset.le_inf'_iff]
    intro v hv
    exact (Finset.inf'_le A₁ hv).trans (hA v)
  · simp [edgeEstimate, he]

@[simp] theorem edgeEstimate_zero (H : MultiHypergraph V E) (e : E) :
    edgeEstimate H (fun _ => 0) e = 0 := by
  by_cases he : (H.inc e).Nonempty
  · rw [edgeEstimate_of_nonempty he]
    exact le_antisymm (Finset.inf'_le _ he.choose_spec) (Nat.zero_le _)
  · simp [edgeEstimate, he]

theorem edgeEstimate_eq_of_inc_singleton {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V}
    (hv : H.inc e = {v}) :
    edgeEstimate H A e = A v := by
  have he : (H.inc e).Nonempty := by simp [hv]
  rw [edgeEstimate_of_nonempty he]
  simp [hv]

/-- One insertion of edge `e` into a basic Count-Min sketch increments every counter in `H.inc e`
by `1`. -/
noncomputable def basicStep (H : MultiHypergraph V E) (A : V → ℕ) (e : E) (v : V) : ℕ := by
  classical
  exact if v ∈ H.inc e then A v + 1 else A v

/-- Counter array of basic Count-Min after processing stream `I` starting from all zeros. -/
noncomputable def basicCounters (H : MultiHypergraph V E) (I : List E) : V → ℕ :=
  I.foldl (basicStep H) (fun _ => 0)

/-- Basic Count-Min estimate of edge `e` after processing stream `I`. -/
noncomputable def basicEstimate (H : MultiHypergraph V E) (I : List E) (e : E) : ℕ :=
  edgeEstimate H (basicCounters H I) e

theorem basicEstimate_eq (H : MultiHypergraph V E) (I : List E) (e : E) :
    basicEstimate H I e = edgeEstimate H (basicCounters H I) e := by rfl

/-- One insertion of edge `e` into a conservative Count-Min sketch increments only those counters
`v ∈ H.inc e` attaining `edgeEstimate H A e`. -/
noncomputable def conservativeStep (H : MultiHypergraph V E) (A : V → ℕ) (e : E) (v : V) : ℕ := by
  classical
  exact if v ∈ H.inc e ∧ A v = edgeEstimate H A e then A v + 1 else A v

/-- Counter array of conservative Count-Min after processing stream `I` starting from all zeros. -/
noncomputable def conservativeCounters (H : MultiHypergraph V E) (I : List E) : V → ℕ :=
  I.foldl (conservativeStep H) (fun _ => 0)

/-- Conservative Count-Min estimate of edge `e` after processing stream `I`. -/
noncomputable def conservativeEstimate (H : MultiHypergraph V E) (I : List E) (e : E) : ℕ :=
  edgeEstimate H (conservativeCounters H I) e

theorem conservativeEstimate_eq (H : MultiHypergraph V E) (I : List E) (e : E) :
    conservativeEstimate H I e = edgeEstimate H (conservativeCounters H I) e := by rfl

/-- Multiset-style basic Count-Min update for explicit hash tuples `h : ∀ e, Fin (k e) → V`,
incrementing counter `v` by the number of hash indices `i` with `h e i = v`. -/
noncomputable def multisetBasicStep (k : E → ℕ) (h : ∀ e, Fin (k e) → V)
    (A : V → ℕ) (e : E) (v : V) : ℕ := by
  classical
  exact A v + #(Finset.univ.filter fun i : Fin (k e) => h e i = v)

/-- Multiset-style basic Count-Min counter array after processing stream `I`. -/
noncomputable def multisetBasicCounters (k : E → ℕ) (h : ∀ e, Fin (k e) → V)
    (I : List E) : V → ℕ :=
  I.foldl (multisetBasicStep k h) (fun _ => 0)

lemma basicStep_eq_add_one_of_mem {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V}
    (hv : v ∈ H.inc e) :
    basicStep H A e v = A v + 1 := by
  classical
  simp [basicStep, hv]

lemma basicStep_eq_of_notMem {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V}
    (hv : v ∉ H.inc e) :
    basicStep H A e v = A v := by
  classical
  simp [basicStep, hv]

lemma le_basicStep (H : MultiHypergraph V E) (A : V → ℕ) (e : E) (v : V) :
    A v ≤ basicStep H A e v := by
  classical
  unfold basicStep
  split_ifs <;> omega

lemma basicStep_mono {H : MultiHypergraph V E} {A₁ A₂ : V → ℕ}
    (hA : ∀ v, A₁ v ≤ A₂ v) (e : E) (v : V) :
    basicStep H A₁ e v ≤ basicStep H A₂ e v := by
  classical
  unfold basicStep
  split_ifs
  · exact Nat.add_le_add_right (hA v) 1
  · exact hA v

lemma le_conservativeStep (H : MultiHypergraph V E) (A : V → ℕ) (e : E) (v : V) :
    A v ≤ conservativeStep H A e v := by
  classical
  unfold conservativeStep
  split_ifs <;> omega

lemma conservativeStep_le_add_one (H : MultiHypergraph V E) (A : V → ℕ) (e : E) (v : V) :
    conservativeStep H A e v ≤ A v + 1 := by
  classical
  unfold conservativeStep
  split_ifs <;> omega

lemma conservativeStep_le_basicStep (H : MultiHypergraph V E) (A : V → ℕ) (e : E) (v : V) :
    conservativeStep H A e v ≤ basicStep H A e v := by
  classical
  unfold conservativeStep basicStep
  split_ifs <;> simp_all

lemma conservativeStep_eq_of_notMem {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V}
    (hv : v ∉ H.inc e) :
    conservativeStep H A e v = A v := by
  classical
  simp [conservativeStep, hv]

lemma conservativeStep_eq_add_one_iff {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V} :
    conservativeStep H A e v = A v + 1 ↔ v ∈ H.inc e ∧ A v = edgeEstimate H A e := by
  classical
  unfold conservativeStep
  split_ifs with h
  · simp [h]
  · simp [h]

lemma conservativeStep_eq_self_iff {H : MultiHypergraph V E} {A : V → ℕ} {e : E} {v : V} :
    conservativeStep H A e v = A v ↔ ¬ (v ∈ H.inc e ∧ A v = edgeEstimate H A e) := by
  classical
  unfold conservativeStep
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Processing edge `e` increases its own conservative estimate by exactly `1`. -/
theorem edgeEstimate_conservativeStep_self {H : MultiHypergraph V E} {A : V → ℕ} {e : E}
    (he : (H.inc e).Nonempty) :
    edgeEstimate H (conservativeStep H A e) e = edgeEstimate H A e + 1 := by
  apply le_antisymm
  · rcases exists_mem_inc_eq_edgeEstimate (A := A) he with ⟨v, hv, hAv⟩
    calc edgeEstimate H (conservativeStep H A e) e
        ≤ conservativeStep H A e v := edgeEstimate_le_of_mem hv
      _ = A v + 1 := conservativeStep_eq_add_one_iff.mpr ⟨hv, hAv⟩
      _ = edgeEstimate H A e + 1 := by rw [hAv]
  · rw [le_edgeEstimate_iff he]
    intro v hv
    have hle : edgeEstimate H A e ≤ A v := edgeEstimate_le_of_mem hv
    rcases eq_or_lt_of_le hle with hEq | hLt
    · have hinc : conservativeStep H A e v = A v + 1 :=
        conservativeStep_eq_add_one_iff.mpr ⟨hv, hEq.symm⟩
      omega
    · have hmono : A v ≤ conservativeStep H A e v := le_conservativeStep H A e v
      omega

theorem edgeEstimate_le_conservativeStep (H : MultiHypergraph V E) (A : V → ℕ) (e e' : E) :
    edgeEstimate H A e' ≤ edgeEstimate H (conservativeStep H A e) e' :=
  edgeEstimate_mono (le_conservativeStep H A e) e'

@[simp] theorem basicCounters_nil (H : MultiHypergraph V E) :
    basicCounters H [] = fun _ => 0 := by rfl

@[simp] theorem conservativeCounters_nil (H : MultiHypergraph V E) :
    conservativeCounters H [] = fun _ => 0 := by rfl

theorem basicCounters_concat (H : MultiHypergraph V E) (I : List E) (e : E) :
    basicCounters H (I ++ [e]) = basicStep H (basicCounters H I) e := by
  simp [basicCounters]

theorem conservativeCounters_concat (H : MultiHypergraph V E) (I : List E) (e : E) :
    conservativeCounters H (I ++ [e]) = conservativeStep H (conservativeCounters H I) e := by
  simp [conservativeCounters]

theorem conservativeEstimate_le_counter {H : MultiHypergraph V E} (I : List E) {e : E} {v : V}
    (hv : v ∈ H.inc e) :
    conservativeEstimate H I e ≤ conservativeCounters H I v :=
  edgeEstimate_le_of_mem hv

theorem conservativeEstimate_concat_self {H : MultiHypergraph V E} (I : List E) {e : E}
    (he : (H.inc e).Nonempty) :
    conservativeEstimate H (I ++ [e]) e = conservativeEstimate H I e + 1 := by
  unfold conservativeEstimate
  rw [conservativeCounters_concat, edgeEstimate_conservativeStep_self he]

theorem conservativeEstimate_eq_of_step_eq_add_one {H : MultiHypergraph V E} (I : List E)
    {e : E} {v : V}
    (hinc : conservativeStep H (conservativeCounters H I) e v = conservativeCounters H I v + 1) :
    conservativeEstimate H (I ++ [e]) e = conservativeCounters H (I ++ [e]) v := by
  have ⟨hve, hmin⟩ := conservativeStep_eq_add_one_iff.mp hinc
  rw [conservativeEstimate_concat_self I ⟨v, hve⟩, conservativeCounters_concat, hinc]
  unfold conservativeEstimate
  omega

theorem conservativeCounters_mono_take (H : MultiHypergraph V E) (I : List E) {s t : ℕ}
    (hst : s ≤ t) (v : V) :
    conservativeCounters H (I.take s) v ≤ conservativeCounters H (I.take t) v := by
  induction I using List.reverseRecOn generalizing s t with
  | nil => simp
  | append_singleton xs x ih =>
    by_cases ht : t ≤ xs.length
    · have hs : s ≤ xs.length := hst.trans ht
      rw [List.take_append_of_le_length hs, List.take_append_of_le_length ht]
      exact ih hst
    · push Not at ht
      have htake_t : (xs ++ [x]).take t = xs ++ [x] :=
        List.take_of_length_le (by simp; omega)
      rw [htake_t, conservativeCounters_concat]
      by_cases hs : s ≤ xs.length
      · rw [List.take_append_of_le_length hs]
        have h1 : conservativeCounters H (xs.take s) v ≤ conservativeCounters H xs v := by
          simpa using ih (s := s) (t := xs.length) hs
        exact h1.trans (le_conservativeStep H (conservativeCounters H xs) x v)
      · push Not at hs
        have htake_s : (xs ++ [x]).take s = xs ++ [x] :=
          List.take_of_length_le (by simp; omega)
        rw [htake_s, conservativeCounters_concat]

/-- **Overestimation property** (`main.tex:113`): for any nonempty edge `e`, the conservative
Count-Min estimate never underestimates the true occurrence count of `e` in `I`. -/
theorem count_le_conservativeEstimate [DecidableEq E] {H : MultiHypergraph V E} (I : List E)
    {e : E} (he : (H.inc e).Nonempty) :
    I.count e ≤ conservativeEstimate H I e := by
  induction I using List.reverseRecOn with
  | nil => simp [conservativeEstimate]
  | append_singleton xs x ih =>
    rw [List.count_append, List.count_singleton]
    unfold conservativeEstimate
    rw [conservativeCounters_concat]
    by_cases hxe : x = e
    · subst hxe
      simp only [beq_self_eq_true, ↓reduceIte, edgeEstimate_conservativeStep_self he]
      exact Nat.add_le_add_right ih 1
    · have hbeq : (x == e) = false := beq_false_of_ne hxe
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih.trans (edgeEstimate_le_conservativeStep H (conservativeCounters H xs) x e)

/-- **Pointwise counter dominance** (`main.tex:139`): on any input stream `I`, every counter under
conservative Count-Min is at most the corresponding counter under basic Count-Min. -/
theorem conservativeCounters_le_basicCounters (H : MultiHypergraph V E) (I : List E) (v : V) :
    conservativeCounters H I v ≤ basicCounters H I v := by
  induction I using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton xs x ih =>
    rw [conservativeCounters_concat, basicCounters_concat]
    exact (conservativeStep_le_basicStep H (conservativeCounters H xs) x v).trans
      (basicStep_mono ih x v)

/-- **Estimate dominance** (`main.tex:138`): on any input stream `I`, the conservative Count-Min
estimate is at most the basic Count-Min estimate. -/
theorem conservativeEstimate_le_basicEstimate (H : MultiHypergraph V E) (I : List E) (e : E) :
    conservativeEstimate H I e ≤ basicEstimate H I e :=
  edgeEstimate_mono (conservativeCounters_le_basicCounters H I) e

/-- Basic Count-Min also never underestimates true counts of nonempty edges. -/
theorem count_le_basicEstimate [DecidableEq E] {H : MultiHypergraph V E} (I : List E)
    {e : E} (he : (H.inc e).Nonempty) :
    I.count e ≤ basicEstimate H I e :=
  (count_le_conservativeEstimate I he).trans (conservativeEstimate_le_basicEstimate H I e)

/-- When `H.inc e` is a singleton, conservative update and basic update coincide on `e`. -/
theorem conservativeStep_eq_basicStep_of_card_eq_one {H : MultiHypergraph V E} {e : E}
    (hcard : #(H.inc e) = 1) (A : V → ℕ) (v : V) :
    conservativeStep H A e v = basicStep H A e v := by
  rcases Finset.card_eq_one.mp hcard with ⟨u, hu⟩
  classical
  unfold conservativeStep basicStep
  by_cases hvu : v = u
  · subst hvu
    have hmem : v ∈ H.inc e := by simp [hu]
    have hest : edgeEstimate H A e = A v := edgeEstimate_eq_of_inc_singleton hu
    simp [hmem, hest]
  · have hmem : v ∉ H.inc e := by simp [hu, hvu]
    simp [hmem]

/-- When all edges of `H` have cardinality `1` (`k = 1`, `main.tex:271`), conservative Count-Min
coincides identically with basic Count-Min on every stream of edges in `H.edges`. -/
theorem conservativeCounters_eq_basicCounters_of_isUniform_one {H : MultiHypergraph V E}
    (hunif : H.IsUniform 1) {I : List E} (hI : ∀ e ∈ I, e ∈ H.edges) :
    conservativeCounters H I = basicCounters H I := by
  induction I using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hxs : ∀ e ∈ xs, e ∈ H.edges := fun e he => hI e (by simp [he])
    have hx : x ∈ H.edges := hI x (by simp)
    rw [conservativeCounters_concat, basicCounters_concat, ih hxs]
    funext v
    exact conservativeStep_eq_basicStep_of_card_eq_one (hunif x hx) (basicCounters H xs) v

/-- Number of counters incremented when conservatively inserting edge `e` into counter array `A`
(the per-insertion growth rate of `main.tex:253`). -/
noncomputable def incrementCount (H : MultiHypergraph V E) (A : V → ℕ) (e : E) : ℕ := by
  classical
  exact #((H.inc e).filter fun v => A v = edgeEstimate H A e)

/-- Every conservative insertion of a nonempty edge increments at least `1` counter
(`main.tex:253`). -/
theorem one_le_incrementCount {H : MultiHypergraph V E} (A : V → ℕ) {e : E}
    (he : (H.inc e).Nonempty) :
    1 ≤ incrementCount H A e := by
  classical
  rcases exists_mem_inc_eq_edgeEstimate (A := A) he with ⟨v, hv, hAv⟩
  unfold incrementCount
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hAv⟩⟩

/-- Every conservative insertion of edge `e` increments at most `#(H.inc e)` counters
(`main.tex:253`). -/
theorem incrementCount_le_card_inc (H : MultiHypergraph V E) (A : V → ℕ) (e : E) :
    incrementCount H A e ≤ #(H.inc e) := by
  classical
  unfold incrementCount
  exact Finset.card_filter_le _ _

/-- For a cardinality-1 edge (`k = 1`, `main.tex:257`), every conservative insertion increments
exactly `1` counter. -/
theorem incrementCount_eq_one_of_card_eq_one {H : MultiHypergraph V E} (A : V → ℕ) {e : E}
    (hcard : #(H.inc e) = 1) :
    incrementCount H A e = 1 := by
  have he : (H.inc e).Nonempty := Finset.card_pos.mp (by omega)
  exact le_antisymm ((incrementCount_le_card_inc H A e).trans hcard.le)
    (one_le_incrementCount A he)

end CountMin

section ErrorMetrics

variable {V E : Type*}

/-- Relative error of element `e` in conservative Count-Min (`main.tex:142`):
`err_{H,I}(e) = (c(e) - occ(e)) / occ(e)`. -/
noncomputable def relativeError [DecidableEq E] (H : MultiHypergraph V E) (I : List E)
    (e : E) : ℝ :=
  ((conservativeEstimate H I e : ℝ) - (I.count e : ℝ)) / (I.count e : ℝ)

theorem relativeError_eq [DecidableEq E] (H : MultiHypergraph V E) (I : List E) (e : E) :
    relativeError H I e =
      ((conservativeEstimate H I e : ℝ) - (I.count e : ℝ)) / (I.count e : ℝ) := by rfl

theorem relativeError_nonneg [DecidableEq E] {H : MultiHypergraph V E} (I : List E) {e : E}
    (he : (H.inc e).Nonempty) :
    0 ≤ relativeError H I e := by
  unfold relativeError
  have hle : (I.count e : ℝ) ≤ (conservativeEstimate H I e : ℝ) := by
    exact_mod_cast count_le_conservativeEstimate I he
  exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg _)

theorem relativeError_le_iff_of_pos [DecidableEq E] {H : MultiHypergraph V E} {I : List E}
    {e : E} (hpos : 0 < I.count e) {ε : ℝ} :
    relativeError H I e ≤ ε ↔
      (conservativeEstimate H I e : ℝ) - (I.count e : ℝ) ≤ ε * (I.count e : ℝ) := by
  unfold relativeError
  exact div_le_iff₀ (Nat.cast_pos.mpr hpos)

theorem relativeError_eq_zero_of_estimate_eq [DecidableEq E] {H : MultiHypergraph V E} {I : List E}
    {e : E} (heq : conservativeEstimate H I e = I.count e) :
    relativeError H I e = 0 := by
  simp [relativeError, heq]

/-- Combined error over a set `E_set` of elements (`main.tex:143`):
`(1 / N) * ∑_{e ∈ E_set} occ(e) * err_{H,I}(e)`. -/
noncomputable def combinedError [DecidableEq E] (H : MultiHypergraph V E) (I : List E)
    (E_set : Finset E) : ℝ :=
  (1 / (I.length : ℝ)) * ∑ e ∈ E_set, (I.count e : ℝ) * relativeError H I e

/-- Combined error identity (`main.tex:143`): when every element in `E_set` occurs in `I`,
`err_{H,I} = (1 / N) * ∑_{e ∈ E_set} (c(e) - occ(e))`. -/
theorem combinedError_eq_sum_overestimate [DecidableEq E] (H : MultiHypergraph V E) (I : List E)
    (E_set : Finset E) (hocc : ∀ e ∈ E_set, 0 < I.count e) :
    combinedError H I E_set =
      (1 / (I.length : ℝ)) *
        ∑ e ∈ E_set, ((conservativeEstimate H I e : ℝ) - (I.count e : ℝ)) := by
  unfold combinedError relativeError
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hne : (I.count e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hocc e he))
  exact mul_div_cancel₀ _ hne

/-- Combined error of hot elements `E_h` (`main.tex:324`):
`errhot_{H,I} = (1 / N_h) * ∑_{e ∈ E_h} occ(e) * err_{H,I}(e)`,
where `N_h = ∑_{e ∈ E_h} occ(e)`. -/
noncomputable def combinedHotError [DecidableEq E] (H : MultiHypergraph V E) (I : List E)
    (E_h : Finset E) : ℝ :=
  (1 / ((∑ e ∈ E_h, I.count e : ℕ) : ℝ)) * ∑ e ∈ E_h, (I.count e : ℝ) * relativeError H I e

/-- Combined hot error identity (`main.tex:324`). -/
theorem combinedHotError_eq_sum_overestimate [DecidableEq E] (H : MultiHypergraph V E) (I : List E)
    (E_h : Finset E) (hocc : ∀ e ∈ E_h, 0 < I.count e) :
    combinedHotError H I E_h =
      (1 / ((∑ e ∈ E_h, I.count e : ℕ) : ℝ)) *
        ∑ e ∈ E_h, ((conservativeEstimate H I e : ℝ) - (I.count e : ℝ)) := by
  unfold combinedHotError relativeError
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hne : (I.count e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hocc e he))
  exact mul_div_cancel₀ _ hne

/-- Load factor `λ = |E| / |V|` of a hash hypergraph (`main.tex:145, 179`). -/
noncomputable def loadFactor (H : MultiHypergraph V E) : ℝ :=
  (#H.edges : ℝ) / (#H.verts : ℝ)

/-- Probability that an input element is hot in the step distribution (`main.tex:319`):
`p_h = G * λ_h / (λ_c + G * λ_h)`. -/
noncomputable def stepHotProb (G lamH lamC : ℝ) : ℝ :=
  G * lamH / (lamC + G * lamH)

/-- Probability that an input element is cold in the step distribution (`main.tex:319`):
`p_c = λ_c / (λ_c + G * λ_h)`. -/
noncomputable def stepColdProb (G lamH lamC : ℝ) : ℝ :=
  lamC / (lamC + G * lamH)

/-- Step distribution probabilities sum to `1` (`main.tex:318-319`). -/
theorem stepHotProb_add_stepColdProb {G lamH lamC : ℝ} (hpos : 0 < lamC + G * lamH) :
    stepHotProb G lamH lamC + stepColdProb G lamH lamC = 1 := by
  unfold stepHotProb stepColdProb
  have hne : lamC + G * lamH ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring

/-- Ratio of hot to cold probability in the step distribution (`main.tex:318`):
`p_h / p_c = G * λ_h / λ_c`. -/
theorem stepHotProb_div_stepColdProb {G lamH lamC : ℝ} (hG : 0 < G) (hH : 0 < lamH)
    (hC : 0 < lamC) :
    stepHotProb G lamH lamC / stepColdProb G lamH lamC = G * lamH / lamC := by
  unfold stepHotProb stepColdProb
  have hden : lamC + G * lamH ≠ 0 := ne_of_gt (by positivity)
  have hCne : lamC ≠ 0 := ne_of_gt hC
  field_simp [hden, hCne]

end ErrorMetrics

section HashHypergraphs

/-- Hash multi-hypergraph induced by variable-arity hash functions `h : ∀ e, Fin (k e) → V`
(`main.tex:173-174`). -/
noncomputable def hashHypergraph {V E : Type*} [Fintype V] [Fintype E]
    (k : E → ℕ) (h : ∀ e, Fin (k e) → V) : MultiHypergraph V E := by
  classical
  exact
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun e => Finset.image (h e) Finset.univ
      inc_subset_verts := fun _ _ _ _ => Finset.mem_univ _
      inc_eq_empty_of_notMem := fun _ hne => absurd (Finset.mem_univ _) hne }

lemma hashHypergraph_verts {V E : Type*} [Fintype V] [Fintype E]
    (k : E → ℕ) (h : ∀ e, Fin (k e) → V) :
    (hashHypergraph k h).verts = Finset.univ := by rfl

lemma hashHypergraph_edges {V E : Type*} [Fintype V] [Fintype E]
    (k : E → ℕ) (h : ∀ e, Fin (k e) → V) :
    (hashHypergraph k h).edges = Finset.univ := by rfl

lemma mem_hashHypergraph_inc_iff {V E : Type*} [Fintype V] [Fintype E]
    (k : E → ℕ) (h : ∀ e, Fin (k e) → V) {e : E} {v : V} :
    v ∈ (hashHypergraph k h).inc e ↔ ∃ a : Fin (k e), h e a = v := by
  classical
  simp [hashHypergraph]

theorem hashHypergraph_inc_nonempty {V E : Type*} [Fintype V] [Fintype E]
    {k : E → ℕ} (h : ∀ e, Fin (k e) → V) {e : E} (hk : 0 < k e) :
    ((hashHypergraph k h).inc e).Nonempty :=
  ⟨h e ⟨0, hk⟩, (mem_hashHypergraph_inc_iff k h).mpr ⟨⟨0, hk⟩, rfl⟩⟩

theorem basicCounters_le_multisetBasicCounters {V E : Type*} [Fintype V] [Fintype E]
    (k : E → ℕ) (h : ∀ e, Fin (k e) → V) (I : List E) (v : V) :
    basicCounters (hashHypergraph k h) I v ≤ multisetBasicCounters k h I v := by
  induction I using List.reverseRecOn generalizing v with
  | nil => simp [multisetBasicCounters]
  | append_singleton xs x ih =>
    have hcat :
        multisetBasicCounters k h (xs ++ [x]) v =
          multisetBasicStep k h (multisetBasicCounters k h xs) x v := by
      simp [multisetBasicCounters]
    rw [basicCounters_concat, hcat]
    classical
    unfold basicStep multisetBasicStep
    split_ifs with hmem
    · rcases (mem_hashHypergraph_inc_iff k h).mp hmem with ⟨a, ha⟩
      have hpos : 1 ≤ #(Finset.univ.filter fun i : Fin (k x) => h x i = v) :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      have hv := ih v
      omega
    · exact (ih v).trans (Nat.le_add_right _ _)

/-- Uniform hash hypergraph where each of `m` elements is hashed by `k` functions to `V`. -/
noncomputable def uniformHashHypergraph {V : Type*} [Fintype V] {m k : ℕ}
    (h : Fin m → Fin k → V) : MultiHypergraph V (Fin m) :=
  hashHypergraph (fun _ => k) h

lemma uniformHashHypergraph_verts {V : Type*} [Fintype V] {m k : ℕ}
    (h : Fin m → Fin k → V) :
    (uniformHashHypergraph h).verts = Finset.univ := by rfl

lemma uniformHashHypergraph_edges {V : Type*} [Fintype V] {m k : ℕ}
    (h : Fin m → Fin k → V) :
    (uniformHashHypergraph h).edges = Finset.univ := by rfl

lemma mem_uniformHashHypergraph_inc_iff {V : Type*} [Fintype V] {m k : ℕ}
    (h : Fin m → Fin k → V) {e : Fin m} {v : V} :
    v ∈ (uniformHashHypergraph h).inc e ↔ ∃ a : Fin k, h e a = v :=
  mem_hashHypergraph_inc_iff _ _

/-- A mixed hash-function assignment with `m₁` elements hashed by `k₁` functions and `m₂` elements
hashed by `k₂` functions into counter space `V` (`main.tex:201, 221`). -/
abbrev MixedHashMap (V : Type*) (m₁ m₂ k₁ k₂ : ℕ) : Type _ :=
  (Fin m₁ → Fin k₁ → V) × (Fin m₂ → Fin k₂ → V)

/-- Edge arity map for a mixed hypergraph on `Fin m₁ ⊕ Fin m₂`. -/
@[expose] def mixedArity (m₁ m₂ k₁ k₂ : ℕ) : Fin m₁ ⊕ Fin m₂ → ℕ :=
  Sum.elim (fun _ => k₁) (fun _ => k₂)

@[simp] theorem mixedArity_inl (m₁ m₂ k₁ k₂ : ℕ) (i : Fin m₁) :
    mixedArity m₁ m₂ k₁ k₂ (Sum.inl i) = k₁ := by rfl

@[simp] theorem mixedArity_inr (m₁ m₂ k₁ k₂ : ℕ) (j : Fin m₂) :
    mixedArity m₁ m₂ k₁ k₂ (Sum.inr j) = k₂ := by rfl

/-- Underlying hash multi-hypergraph of a `MixedHashMap`. -/
noncomputable def MixedHashMap.toMultiHypergraph {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (h : MixedHashMap V m₁ m₂ k₁ k₂) : MultiHypergraph V (Fin m₁ ⊕ Fin m₂) :=
  hashHypergraph (mixedArity m₁ m₂ k₁ k₂) (fun e =>
    match e with
    | Sum.inl i => h.1 i
    | Sum.inr j => h.2 j)

lemma MixedHashMap.toMultiHypergraph_verts {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (h : MixedHashMap V m₁ m₂ k₁ k₂) :
    h.toMultiHypergraph.verts = Finset.univ := by rfl

lemma MixedHashMap.toMultiHypergraph_edges {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (h : MixedHashMap V m₁ m₂ k₁ k₂) :
    h.toMultiHypergraph.edges = Finset.univ := by rfl

lemma MixedHashMap.mem_inc_inl_iff {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (h : MixedHashMap V m₁ m₂ k₁ k₂) (i : Fin m₁) (v : V) :
    v ∈ h.toMultiHypergraph.inc (Sum.inl i) ↔ ∃ a : Fin k₁, h.1 i a = v :=
  mem_hashHypergraph_inc_iff _ _

lemma MixedHashMap.mem_inc_inr_iff {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (h : MixedHashMap V m₁ m₂ k₁ k₂) (j : Fin m₂) (v : V) :
    v ∈ h.toMultiHypergraph.inc (Sum.inr j) ↔ ∃ a : Fin k₂, h.2 j a = v :=
  mem_hashHypergraph_inc_iff _ _

theorem MixedHashMap.inc_nonempty {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h : MixedHashMap V m₁ m₂ k₁ k₂) (e : Fin m₁ ⊕ Fin m₂) :
    (h.toMultiHypergraph.inc e).Nonempty := by
  cases e with
  | inl i => exact hashHypergraph_inc_nonempty _ hk₁
  | inr j => exact hashHypergraph_inc_nonempty _ hk₂

/-- Delete a single edge `e₀` from a `MultiHypergraph`, preserving the vertex set. -/
noncomputable def eraseEdge {V E : Type*} (H : MultiHypergraph V E) (e₀ : E) :
    MultiHypergraph V E := by
  classical
  exact
    { verts := H.verts
      edges := H.edges.erase e₀
      inc := fun e => if e = e₀ then ∅ else H.inc e
      inc_subset_verts := fun e he => by
        have ⟨hne, hmem⟩ := Finset.mem_erase.mp he
        simp [hne, H.inc_subset_verts hmem]
      inc_eq_empty_of_notMem := fun e he => by
        by_cases hEq : e = e₀
        · simp [hEq]
        · have hnot : e ∉ H.edges := fun hmem => he (Finset.mem_erase.mpr ⟨hEq, hmem⟩)
          simp [hEq, H.inc_eq_empty_of_notMem hnot] }

lemma eraseEdge_verts {V E : Type*} (H : MultiHypergraph V E) (e₀ : E) :
    (eraseEdge H e₀).verts = H.verts := by rfl

lemma mem_eraseEdge_edges_iff {V E : Type*} {H : MultiHypergraph V E} {e₀ e : E} :
    e ∈ (eraseEdge H e₀).edges ↔ e ≠ e₀ ∧ e ∈ H.edges := by
  classical
  simp [eraseEdge]

lemma eraseEdge_inc_of_ne {V E : Type*} {H : MultiHypergraph V E} {e₀ e : E} (hne : e ≠ e₀) :
    (eraseEdge H e₀).inc e = H.inc e := by
  classical
  simp [eraseEdge, hne]

lemma mem_eraseEdge_incEdges_iff {V E : Type*} {H : MultiHypergraph V E} {e₀ e : E} {v : V} :
    e ∈ (eraseEdge H e₀).incEdges v ↔ e ≠ e₀ ∧ e ∈ H.incEdges v := by
  rw [MultiHypergraph.mem_incEdges_iff, MultiHypergraph.mem_incEdges_iff,
    mem_eraseEdge_edges_iff]
  constructor
  · rintro ⟨⟨hne, hmem⟩, hv⟩
    rw [eraseEdge_inc_of_ne hne] at hv
    exact ⟨hne, hmem, hv⟩
  · rintro ⟨hne, hmem, hv⟩
    rw [eraseEdge_inc_of_ne hne]
    exact ⟨⟨hne, hmem⟩, hv⟩

theorem isSubhypergraph_eraseEdge {V E : Type*} (H : MultiHypergraph V E) (e₀ : E) :
    (eraseEdge H e₀).IsSubhypergraph H := by
  rw [MultiHypergraph.isSubhypergraph_iff]
  refine ⟨Finset.Subset.refl _, ?_, ?_⟩
  · intro e he
    exact (mem_eraseEdge_edges_iff.mp he).2
  · intro e he
    exact eraseEdge_inc_of_ne (mem_eraseEdge_edges_iff.mp he).1

end HashHypergraphs

section Peelability

variable {V E : Type*}

/-- A hypergraph `H` is *peelable* (`main.tex:183`) if iteratively removing vertices of degree
`≤ 1` together with their incident edges leaves the empty hypergraph (its 2-core has no
vertices). -/
def IsPeelable (H : MultiHypergraph V E) : Prop :=
  (H.kCore 2).verts = ∅

lemma isPeelable_iff (H : MultiHypergraph V E) :
    IsPeelable H ↔ (H.kCore 2).verts = ∅ := Iff.rfl

/-- `H` is peelable iff there exists a valid 2-stripping sequence removing all vertices of `H`. -/
theorem isPeelable_iff_exists_stripSeq_all (H : MultiHypergraph V E) :
    IsPeelable H ↔ ∃ seq : List V, H.IsStripSeq 2 seq ∧ H.stripRemaining seq = ∅ := by
  constructor
  · intro hpeel
    rcases H.exists_isCompleteStripSeq 2 with ⟨seq, hcomp⟩
    refine ⟨seq, hcomp.1, ?_⟩
    have hEq := hcomp.induce_eq_kCore
    have hverts : (H.induce (H.stripRemaining seq)).verts = H.stripRemaining seq := by
      ext v
      rw [MultiHypergraph.mem_induce_verts_iff]
      exact ⟨fun h => h.2, fun h => ⟨(MultiHypergraph.mem_stripRemaining_iff.mp h).1, h⟩⟩
    rw [← hverts, hEq]
    exact hpeel
  · rintro ⟨seq, hvalid, hrem⟩
    have hsub : (H.kCore 2).verts ⊆ ∅ := hrem ▸ hvalid.kCore_verts_subset
    exact Finset.subset_empty.mp hsub

/-- When all edges of `H` are nonempty, peelability implies the 2-core has no edges. -/
theorem kCore_edges_eq_empty_of_isPeelable {H : MultiHypergraph V E} (hpeel : IsPeelable H)
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    (H.kCore 2).edges = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro he
  have hsub := H.isSubhypergraph_kCore 2
  have heH : e ∈ H.edges := hsub.2.1 he
  rcases hne e heH with ⟨v, hv⟩
  have hv_core : v ∈ (H.kCore 2).inc e := by rwa [hsub.2.2 he]
  have hv_verts : v ∈ (H.kCore 2).verts := (H.kCore 2).mem_verts_of_mem_inc hv_core
  rw [hpeel] at hv_verts
  exact Finset.notMem_empty v hv_verts

/-- Parallel peeling iterate: `r` rounds of `MultiHypergraph.stripStep 2`. -/
noncomputable def peelIter (H : MultiHypergraph V E) (r : ℕ) : MultiHypergraph V E :=
  (MultiHypergraph.stripStep 2)^[r] H

@[simp] theorem peelIter_zero (H : MultiHypergraph V E) : peelIter H 0 = H := by rfl

theorem peelIter_succ (H : MultiHypergraph V E) (r : ℕ) :
    peelIter H (r + 1) = MultiHypergraph.stripStep 2 (peelIter H r) :=
  Function.iterate_succ_apply' (MultiHypergraph.stripStep 2) r H

theorem isSubhypergraph_peelIter_succ (H : MultiHypergraph V E) (r : ℕ) :
    (peelIter H (r + 1)).IsSubhypergraph (peelIter H r) := by
  rw [peelIter_succ]
  exact MultiHypergraph.isSubhypergraph_stripStep 2 (peelIter H r)

theorem isSubhypergraph_peelIter (H : MultiHypergraph V E) (r : ℕ) :
    (peelIter H r).IsSubhypergraph H := by
  induction r with
  | zero => exact MultiHypergraph.IsSubhypergraph.refl H
  | succ r ih => exact (isSubhypergraph_peelIter_succ H r).trans ih

theorem peelIter_edges_antitone (H : MultiHypergraph V E) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (peelIter H r₂).edges ⊆ (peelIter H r₁).edges := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact (isSubhypergraph_peelIter_succ H m).2.1.trans ih

/-- Characterization of edge survival through round `r + 1` of parallel peeling:
an edge survives iff it survived round `r` and every incident vertex has at least one other
surviving edge at round `r`. -/
theorem mem_peelIter_succ_edges_iff {H : MultiHypergraph V E} {r : ℕ} {e : E} :
    e ∈ (peelIter H (r + 1)).edges ↔
      e ∈ (peelIter H r).edges ∧
        ∀ v ∈ H.inc e, ∃ e' ∈ (peelIter H r).edges, e' ≠ e ∧ v ∈ H.inc e' := by
  classical
  rw [peelIter_succ, MultiHypergraph.stripStep_def, MultiHypergraph.mem_induce_edges_iff]
  constructor
  · rintro ⟨he, hsub⟩
    refine ⟨he, fun v hv => ?_⟩
    have hv_r : v ∈ (peelIter H r).inc e := by
      rwa [(isSubhypergraph_peelIter H r).2.2 he]
    have hv_filt := hsub hv_r
    rw [@Finset.mem_filter V _ (Classical.decPred _)] at hv_filt
    have hdeg : 2 ≤ #((peelIter H r).incEdges v) := by
      simpa [MultiHypergraph.degree_def] using hv_filt.2
    have he_inc : e ∈ (peelIter H r).incEdges v :=
      MultiHypergraph.mem_incEdges_iff.mpr ⟨he, hv_r⟩
    have hpos : 0 < #(((peelIter H r).incEdges v).erase e) := by
      rw [Finset.card_erase_of_mem he_inc]
      omega
    rcases Finset.card_pos.mp hpos with ⟨e', he'⟩
    have ⟨hne, he'_inc⟩ := Finset.mem_erase.mp he'
    have ⟨he'_edges, hv_e'⟩ := MultiHypergraph.mem_incEdges_iff.mp he'_inc
    rw [(isSubhypergraph_peelIter H r).2.2 he'_edges] at hv_e'
    exact ⟨e', he'_edges, hne, hv_e'⟩
  · rintro ⟨he, hall⟩
    refine ⟨he, fun v hv_r => ?_⟩
    rw [(isSubhypergraph_peelIter H r).2.2 he] at hv_r
    rw [@Finset.mem_filter V _ (Classical.decPred _)]
    have hv_inc_r : v ∈ (peelIter H r).inc e := by
      rwa [(isSubhypergraph_peelIter H r).2.2 he]
    refine ⟨(peelIter H r).mem_verts_of_mem_inc hv_inc_r, ?_⟩
    rcases hall v hv_r with ⟨e', he'_edges, hne, hv_e'⟩
    have he_inc : e ∈ (peelIter H r).incEdges v :=
      MultiHypergraph.mem_incEdges_iff.mpr
        ⟨he, by rwa [(isSubhypergraph_peelIter H r).2.2 he]⟩
    have he'_inc : e' ∈ (peelIter H r).incEdges v :=
      MultiHypergraph.mem_incEdges_iff.mpr
        ⟨he'_edges, by rwa [(isSubhypergraph_peelIter H r).2.2 he'_edges]⟩
    rw [MultiHypergraph.degree_def]
    have hpair : ({e, e'} : Finset E) ⊆ (peelIter H r).incEdges v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact he_inc
      · rcases Finset.mem_singleton.mp hx' with rfl
        exact he'_inc
    have h2 : #({e, e'} : Finset E) = 2 := Finset.card_pair hne.symm
    exact h2 ▸ Finset.card_le_card hpair

theorem isSubhypergraph_kCore_peelIter (H : MultiHypergraph V E) (r : ℕ) :
    (H.kCore 2).IsSubhypergraph (peelIter H r) := by
  induction r with
  | zero => exact H.isSubhypergraph_kCore 2
  | succ r ih =>
    rw [peelIter_succ, MultiHypergraph.stripStep_def]
    refine MultiHypergraph.isSubhypergraph_induce_of_isSubhypergraph ih fun v hv => ?_
    rw [@Finset.mem_filter V _ (Classical.decPred _)]
    exact ⟨ih.1 hv, (H.hasMinDegree_kCore 2 v hv).trans (ih.degree_le v)⟩

/-- Any edge peeled by some finite round `r` is outside the 2-core. -/
theorem notMem_kCore_edges_of_notMem_peelIter {H : MultiHypergraph V E} {r : ℕ} {e : E}
    (hnot : e ∉ (peelIter H r).edges) :
    e ∉ (H.kCore 2).edges :=
  fun he => hnot ((isSubhypergraph_kCore_peelIter H r).2.1 he)

/-- Radius-`r` edge neighborhood of an edge `e` in `H`: all edges reachable from `e` via at most
`r` intersecting-edge hops. -/
noncomputable def edgeBall (H : MultiHypergraph V E) : ℕ → E → Finset E
  | 0, e => {e}
  | r + 1, e => by
    classical
    exact edgeBall H r e ∪
      H.edges.filter (fun f => ∃ g ∈ edgeBall H r e, ∃ v, v ∈ H.inc g ∧ v ∈ H.inc f)

lemma edgeBall_zero (H : MultiHypergraph V E) (e : E) : edgeBall H 0 e = {e} := by rfl

theorem mem_edgeBall_succ_iff {H : MultiHypergraph V E} {r : ℕ} {e f : E} :
    f ∈ edgeBall H (r + 1) e ↔
      f ∈ edgeBall H r e ∨
        (f ∈ H.edges ∧ ∃ g ∈ edgeBall H r e, ∃ v, v ∈ H.inc g ∧ v ∈ H.inc f) := by
  classical
  simp [edgeBall]

theorem mem_edgeBall_self (H : MultiHypergraph V E) (r : ℕ) (e : E) :
    e ∈ edgeBall H r e := by
  induction r with
  | zero => simp [edgeBall]
  | succ r ih => exact mem_edgeBall_succ_iff.mpr (Or.inl ih)

theorem edgeBall_subset_succ (H : MultiHypergraph V E) (r : ℕ) (e : E) :
    edgeBall H r e ⊆ edgeBall H (r + 1) e :=
  fun _ hf => mem_edgeBall_succ_iff.mpr (Or.inl hf)

theorem edgeBall_mono (H : MultiHypergraph V E) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (e : E) :
    edgeBall H r₁ e ⊆ edgeBall H r₂ e := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact ih.trans (edgeBall_subset_succ H m e)

theorem mem_edgeBall_succ_of_inter {H : MultiHypergraph V E} {r : ℕ} {e g f : E} {v : V}
    (hg : g ∈ edgeBall H r e) (hf : f ∈ H.edges) (hvg : v ∈ H.inc g) (hvf : v ∈ H.inc f) :
    f ∈ edgeBall H (r + 1) e :=
  mem_edgeBall_succ_iff.mpr (Or.inr ⟨hf, g, hg, v, hvg, hvf⟩)

theorem edgeBall_subset_edgeBall_succ_of_inter {H : MultiHypergraph V E} {r : ℕ} {e e' : E}
    {v : V} (he' : e' ∈ H.edges) (hve : v ∈ H.inc e) (hve' : v ∈ H.inc e') :
    edgeBall H r e' ⊆ edgeBall H (r + 1) e := by
  induction r with
  | zero =>
    intro x hx
    rw [edgeBall_zero, Finset.mem_singleton] at hx
    subst hx
    exact mem_edgeBall_succ_of_inter (mem_edgeBall_self H 0 e) he' hve hve'
  | succ r ih =>
    intro f hf
    rcases mem_edgeBall_succ_iff.mp hf with h1 | ⟨hf_edges, g, hg, w, hwg, hwf⟩
    · exact edgeBall_subset_succ H (r + 1) e (ih h1)
    · exact mem_edgeBall_succ_of_inter (ih hg) hf_edges hwg hwf

end Peelability

end Papers.arxiv_2302_05245
