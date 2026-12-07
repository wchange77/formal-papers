module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.CDAWGSearch
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# SCDAWG Contextual Frontier Partition and Algorithm 1 Mathematical Correctness

This module establishes the order-independent right- and left-frontier invariants on `SCDAWG(T)`
(`main.tex:415-467`), proving that:
1. Expanding outgoing right-edges from a pattern locus `(u, h)` until reaching distance `≥ m + λ`
   (or a right-leaf edge to `sink`) partitions all pattern occurrences by disjoint `λ`-right
   contexts.
2. Expanding outgoing left-edges from each right-context locus `(v, |ℓ(v)| - h)` until reaching
   distance `≥ λ` (or a left-leaf edge to `sink`) partitions the remaining occurrences by disjoint
   `λ`-left contexts, with every frontier node collapsing a single exact `λ`-context window.
3. Because every non-sink SCDAWG vertex has right and left out-degree `≥ 2`, Algorithm 1's
   recursive frontier traversal (`rightOut`, `leftOut`) solves `SolvesContextualPM` while
   performing `≤ 6 * occ` total DFS loop steps (`O(occ)`).

Both Algorithm 1 (`ContextualListing.lean`, Theorem 1) and Algorithm 2 (`ContextualEnumerator.lean`,
Theorem 2) share these order-independent frontier partition lemmas.

## Main definitions

* `Papers.arxiv_2606_31030.Contextual.RightInv`, `LeftInv`: right- and left-context locus
  invariants on `SCDAWG(S)`.
* `Papers.arxiv_2606_31030.Contextual.leftOut`, `rightOut`: Algorithm 1 output specification.
* `Papers.arxiv_2606_31030.Contextual.leftWork`, `rightWork`, `totalLeftWork`: exact explicit-DFS
  loop-iteration potentials.

## Main results

* `Papers.arxiv_2606_31030.Contextual.leftEdge_step`, `rightEdge_step`: order-independent
  single-edge partition and invariant-preservation theorems.
* `Papers.arxiv_2606_31030.Contextual.leftOut_spec`, `rightOut_spec`: exact soundness,
  context-uniqueness, full coverage, and `O(occ)` work bounds.
* `Papers.arxiv_2606_31030.Contextual.rightOut_solvesContextualPM`: end-to-end
  `SolvesContextualPM` from any verified internal CDAWG locus `(u, h)`.
-/

public section

namespace Papers.arxiv_2606_31030.Contextual

open Finset
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar

/-! ## Section 1: Sentinel text helpers and right/left frontier invariants -/

/-- `S ++ [sentinel]` satisfies `HasSentinel` whenever `sentinel ∉ S`. -/
theorem hasSentinel_append_sentinel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) :
    HasSentinel (S ++ [sentinel]) sentinel := by
  refine ⟨by simp, fun i hi => ?_, by simp⟩
  have hilt : i < S.length := by simp at hi; omega
  rw [List.getElem_append_left hilt]
  intro heq
  exact hno (heq ▸ List.getElem_mem hilt)

/-- The body of `S ++ [sentinel]` is `S`. -/
theorem body_append_sentinel_eq (S : List ℕ) (sentinel : ℕ) :
    body (S ++ [sentinel]) = S := by
  simp [body_eq_dropLast]

/-- Right-context locus invariant at non-sink node `v` with matched right-path length `h`. -/
@[expose] def RightInv (S : List ℕ) (sentinel : ℕ) (P : List ℕ)
    (v : Fin (numNodes S sentinel)) (h : ℕ) : Prop :=
  v ≠ sinkNode S sentinel ∧
  P.length ≤ h ∧
  h ≤ (nodeLabel S sentinel v).length ∧
  P <+: suf (nodeLabel S sentinel v) h ∧
  endPos S (suf (nodeLabel S sentinel v) h) = endPos S (nodeLabel S sentinel v)

/-- Left-context locus invariant at non-sink node `v` with matched left-prefix offset `h'` before
a fixed right-context string `W` (`P <+: W`). -/
@[expose] def LeftInv (S : List ℕ) (sentinel : ℕ) (P : List ℕ)
    (v : Fin (numNodes S sentinel)) (h' : ℕ) (W : List ℕ) : Prop :=
  v ≠ sinkNode S sentinel ∧
  P <+: W ∧
  h' + W.length ≤ (nodeLabel S sentinel v).length ∧
  ((nodeLabel S sentinel v).drop h').take W.length = W

/-- Every occurrence `j` of `ℓ(v)` yields a valid occurrence of `P` at `j + h'`. -/
theorem LeftInv.occursAt {S P W : List ℕ} {sentinel : ℕ}
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    {j : ℕ} (hj : j ∈ occursPos S (nodeLabel S sentinel v)) :
    OccursAt S P (j + h') ∧
    j + h' + W.length ≤ S.length ∧
    (S.drop (j + h')).take W.length = W := by
  obtain ⟨hv, hPW, hle, hsub⟩ := hL
  obtain ⟨hjle, hjeq⟩ := mem_occursPos.mp hj
  have hdrop : (S.drop (j + h')).take W.length = W := by
    have h1 : ((S.drop j).take (nodeLabel S sentinel v).length).drop h' =
        (nodeLabel S sentinel v).drop h' := congrArg (List.drop h') hjeq
    rw [List.drop_take] at h1
    have h2 := congrArg (List.take W.length) h1
    rw [List.take_take, List.drop_drop, Nat.min_eq_left (by omega), hsub] at h2
    exact h2
  have hP_le : P.length ≤ W.length := hPW.length_le
  refine ⟨⟨by omega, ?_⟩, by omega, hdrop⟩
  obtain ⟨t, ht⟩ := hPW
  have h1 := congrArg (List.take P.length) hdrop
  rw [List.take_take, Nat.min_eq_left hP_le, ← ht, List.take_left] at h1
  exact h1

/-- Transition from a right-context locus `(v, h)` to a left-context locus `(v, |ℓ(v)| - h)`. -/
theorem LeftInv.of_rightInv {S P : List ℕ} {sentinel : ℕ}
    {v : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P v h) :
    LeftInv S sentinel P v ((nodeLabel S sentinel v).length - h)
      (suf (nodeLabel S sentinel v) h) ∧
    (suf (nodeLabel S sentinel v) h).length = h := by
  obtain ⟨hv, _, hle, hpref, _⟩ := hR
  have hlen : (suf (nodeLabel S sentinel v) h).length = h := by
    rw [suf_eq_drop, List.length_drop]; omega
  refine ⟨⟨hv, hpref, by omega, ?_⟩, hlen⟩
  rw [hlen, suf_eq_drop]
  exact List.take_of_length_le (by rw [List.length_drop]; omega)

/-- Every occurrence `j` of `ℓ(v)` under `RightInv` yields a valid occurrence of `P` at
`j + (|ℓ(v)| - h)`. -/
theorem RightInv.occursAt {S P : List ℕ} {sentinel : ℕ}
    {v : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P v h)
    {j : ℕ} (hj : j ∈ occursPos S (nodeLabel S sentinel v)) :
    OccursAt S P (j + ((nodeLabel S sentinel v).length - h)) :=
  ((LeftInv.of_rightInv hR).1.occursAt hj).1

/-! ## Section 2: Context-window invariance and separation lemmas -/

/-- When `h' ≥ lam` and `W.length ≥ P.length + lam`, ALL occurrences `j + h'` (`j ∈ occursPos ℓ(v)`)
produce the EXACT SAME `lam`-context window. -/
theorem leftInv_same_window_of_ge {S P W : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    (hWlen : P.length + lam ≤ W.length) (hge : lam ≤ h')
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ occursPos S (nodeLabel S sentinel v))
    (hj₂ : j₂ ∈ occursPos S (nodeLabel S sentinel v)) :
    contextWindow (S ++ [sentinel]) P sentinel lam (j₁ + h') =
      contextWindow (S ++ [sentinel]) P sentinel lam (j₂ + h') := by
  have hT := hasSentinel_append_sentinel hno
  have h1 := hL.occursAt hj₁
  have h2 := hL.occursAt hj₂
  rw [contextWindow_eq_iff_body hT (by simpa [body_append_sentinel_eq] using h1.1)
    (by simpa [body_append_sentinel_eq] using h2.1)]
  simp only [body_append_sentinel_eq]
  have hget_v : ∀ {j k : ℕ} (hj : j ∈ occursPos S (nodeLabel S sentinel v))
      (hk : k < (nodeLabel S sentinel v).length),
      S[j + k]'(by have := (mem_occursPos.mp hj).1; omega) = (nodeLabel S sentinel v)[k]'hk := by
    intro j k hj hk
    obtain ⟨hjle, hjeq⟩ := mem_occursPos.mp hj
    rw [sub_eq_drop_take] at hjeq
    have h1 := congrArg (fun l => l[k]?) hjeq
    rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
      List.getElem?_eq_getElem hk, Option.some.injEq] at h1
    simpa only [List.getElem_take, List.getElem_drop] using h1
  have hget_W : ∀ {j k : ℕ} (hj : j ∈ occursPos S (nodeLabel S sentinel v))
      (hk : k < W.length),
      S[j + h' + k]'(by have := (hL.occursAt hj).2.1; omega) = W[k]'hk := by
    intro j k hj hk
    have hdrop := (hL.occursAt hj).2.2
    have hle := (hL.occursAt hj).2.1
    have h1 := congrArg (fun l => l[k]?) hdrop
    rw [List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega),
      List.getElem?_eq_getElem hk, Option.some.injEq] at h1
    simpa only [List.getElem_take, List.getElem_drop] using h1
  constructor
  · intro d hd
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have hlt : h' - (lam - d) < (nodeLabel S sentinel v).length := by have := hL.2.2.1; omega
    have hi1 : j₁ + h' - (lam - d) = j₁ + (h' - (lam - d)) := by omega
    have hi2 : j₂ + h' - (lam - d) = j₂ + (h' - (lam - d)) := by omega
    simp only [hi1, hi2]
    exact (hget_v hj₁ hlt).trans (hget_v hj₂ hlt).symm
  · intro d hd
    have hlt1 : j₁ + h' + P.length + d < S.length := by omega
    have hlt2 : j₂ + h' + P.length + d < S.length := by omega
    rw [dite_eq_left hlt1, dite_eq_left hlt2]
    have ha1 : j₁ + h' + P.length + d = j₁ + h' + (P.length + d) := by omega
    have ha2 : j₂ + h' + P.length + d = j₂ + h' + (P.length + d) := by omega
    simp only [ha1, ha2]
    exact (hget_W hj₁ (by omega)).trans (hget_W hj₂ (by omega)).symm

/-- When `h' < lam`, the symbol at index `lam - 1 - h'` of `contextWindow (j + h')` equals
`leftExtChar S sentinel j`. -/
theorem leftInv_contextChar_eq_leftExtChar {S P W : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    (hlt : h' < lam) {j : ℕ} (hj : j ∈ occursPos S (nodeLabel S sentinel v)) :
    (contextWindow (S ++ [sentinel]) P sentinel lam (j + h'))[lam - 1 - h']'(by
      unfold contextWindow; rw [List.length_take, List.length_drop]
      simp only [paddedText, List.length_append, List.length_replicate, List.length_singleton]
      have := (hL.occursAt hj).1.1; omega) = leftExtChar S sentinel j := by
  have hT := hasSentinel_append_sentinel hno
  have hocc := (hL.occursAt hj).1
  rw [contextWindow_getElem_body hT (by simpa [body_append_sentinel_eq] using hocc) (by omega)]
  simp only [body_append_sentinel_eq]
  rw [leftExtChar_eq_dite]
  have hjle : j ≤ S.length := by have := (mem_occursPos.mp hj).1; omega
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left (by omega), dite_eq_right (by omega)]
  · have hpos : 0 < j := by omega
    rw [ite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left ⟨hpos, hjle⟩]
    congr 1; omega

/-- Distinct `leftExtChar` values at `h' < lam` imply distinct `lam`-context windows. -/
theorem leftInv_window_ne_of_leftExtChar_ne {S P W : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    (hlt : h' < lam) {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ occursPos S (nodeLabel S sentinel v))
    (hj₂ : j₂ ∈ occursPos S (nodeLabel S sentinel v))
    (hne : leftExtChar S sentinel j₁ ≠ leftExtChar S sentinel j₂) :
    contextWindow (S ++ [sentinel]) P sentinel lam (j₁ + h') ≠
      contextWindow (S ++ [sentinel]) P sentinel lam (j₂ + h') := by
  intro heq
  apply hne
  rw [← leftInv_contextChar_eq_leftExtChar hno hL hlt hj₁,
    ← leftInv_contextChar_eq_leftExtChar hno hL hlt hj₂]
  have h1 := congrArg (fun l => l[lam - 1 - h']?) heq
  rw [List.getElem?_eq_getElem (by
      rw [contextWindow_length (by
        simp only [List.length_append, List.length_singleton]
        have := (hL.occursAt hj₁).1.1; omega)]
      omega),
    List.getElem?_eq_getElem (by
      rw [contextWindow_length (by
        simp only [List.length_append, List.length_singleton]
        have := (hL.occursAt hj₂).1.1; omega)]
      omega), Option.some.injEq] at h1
  exact h1

/-- When `h < P.length + lam`, the symbol at index `lam + h` of
`contextWindow (j + (|ℓ(v)| - h))` equals `rightExtChar S sentinel (j + |ℓ(v)|)`. -/
theorem rightInv_contextChar_eq_rightExtChar {S P : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P v h)
    (hlt : h < P.length + lam) {j : ℕ} (hj : j ∈ occursPos S (nodeLabel S sentinel v)) :
    (contextWindow (S ++ [sentinel]) P sentinel lam
        (j + ((nodeLabel S sentinel v).length - h)))[lam + h]'(by
      rw [contextWindow_length (by
        simp only [List.length_append, List.length_singleton]
        have := (hR.occursAt hj).1; omega)]
      omega) =
      rightExtChar S sentinel (j + (nodeLabel S sentinel v).length) := by
  have hT := hasSentinel_append_sentinel hno
  have hocc := hR.occursAt hj
  rw [contextWindow_getElem_body hT (by simpa [body_append_sentinel_eq] using hocc) (by omega)]
  simp only [body_append_sentinel_eq]
  have hle_v := hR.2.2.1
  rw [ite_eq_right (by omega)]
  have hidx : j + ((nodeLabel S sentinel v).length - h) + (lam + h) - lam =
      j + (nodeLabel S sentinel v).length := by omega
  simp only [hidx]
  rw [rightExtChar_eq_dite]

/-- Distinct `rightExtChar` values at `h < P.length + lam` imply distinct `lam`-context windows. -/
theorem rightInv_window_ne_of_rightExtChar_ne {S P : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P v h)
    (hlt : h < P.length + lam) {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ occursPos S (nodeLabel S sentinel v))
    (hj₂ : j₂ ∈ occursPos S (nodeLabel S sentinel v))
    (hne : rightExtChar S sentinel (j₁ + (nodeLabel S sentinel v).length) ≠
      rightExtChar S sentinel (j₂ + (nodeLabel S sentinel v).length)) :
    contextWindow (S ++ [sentinel]) P sentinel lam (j₁ + ((nodeLabel S sentinel v).length - h)) ≠
      contextWindow (S ++ [sentinel]) P sentinel lam
        (j₂ + ((nodeLabel S sentinel v).length - h)) := by
  intro heq
  apply hne
  rw [← rightInv_contextChar_eq_rightExtChar hno hR hlt hj₁,
    ← rightInv_contextChar_eq_rightExtChar hno hR hlt hj₂]
  have h1 := congrArg (fun l => l[lam + h]?) heq
  rw [List.getElem?_eq_getElem (by
      rw [contextWindow_length (by
        simp only [List.length_append, List.length_singleton]
        have := (hR.occursAt hj₁).1; omega)]
      omega),
    List.getElem?_eq_getElem (by
      rw [contextWindow_length (by
        simp only [List.length_append, List.length_singleton]
        have := (hR.occursAt hj₂).1; omega)]
      omega), Option.some.injEq] at h1
  exact h1

/-! ## Section 3: Order-independent single-edge partition theorems -/

private theorem endPos_append_eq_of_endPos_eq {S : List ℕ} {sentinel : ℕ}
    {a b : List ℕ} (hab : endPos S a = endPos S b) :
    ∀ t : List ℕ, sentinel ∉ t → endPos S (a ++ t) = endPos S (b ++ t) := by
  intro t
  induction t using List.reverseRecOn with
  | nil => intro _; simpa using hab
  | append_singleton t c ih =>
    intro hnt
    have hc : c ≠ sentinel := fun h => hnt (by simp [h])
    have hih := ih (fun h => hnt (by simp [h]))
    rw [← List.append_assoc, ← List.append_assoc]
    ext x
    simp only [mem_endPos, occursPos_append_singleton hc, Finset.mem_filter,
      List.length_append, List.length_singleton]
    constructor
    · rintro ⟨i, ⟨hi, hre⟩, rfl⟩
      have he1 : i + (a ++ t).length ∈ endPos S (b ++ t) := by
        rw [← hih]; exact mem_endPos.mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hje⟩ := mem_endPos.mp he1
      simp only [List.length_append] at hje
      exact ⟨j, ⟨hj, by rwa [hje]⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hre⟩, rfl⟩
      have he1 : j + (b ++ t).length ∈ endPos S (a ++ t) := by
        rw [hih]; exact mem_endPos.mpr ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hie⟩ := mem_endPos.mp he1
      simp only [List.length_append] at hie
      exact ⟨i, ⟨hi, by rwa [hie]⟩, by omega⟩

/-- **Left-edge partition step**: following left-edge `e = mkLeftEdge S sentinel v c` from a
`LeftInv` node `(v, h')` either hits `sink` (uniquely capturing the sole occurrence `e.occPos`
with left extension `c`) or lands at an internal `LeftInv` node `(e.dst, h' + |e.label|)` whose
occurrences `j' + (h' + |e.label|)` match `{j + h' | j ∈ occursPos ℓ(v), leftExtChar j = c}`
exactly. -/
theorem leftEdge_step {S P W : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    {c : ℕ} (hc : c ∈ leftExts S sentinel (nodeLabel S sentinel v)) :
    let e := mkLeftEdge S sentinel v c
    (e.dst = sinkNode S sentinel →
      e.occPos ∈ occursPos S (nodeLabel S sentinel v) ∧
      leftExtChar S sentinel e.occPos = c ∧
      ∀ j ∈ occursPos S (nodeLabel S sentinel v), leftExtChar S sentinel j = c → j = e.occPos) ∧
    (e.dst ≠ sinkNode S sentinel →
      LeftInv S sentinel P e.dst (h' + e.label.length) W ∧
      (∀ j' ∈ occursPos S (nodeLabel S sentinel e.dst),
        j' + e.label.length ∈ occursPos S (nodeLabel S sentinel v) ∧
        leftExtChar S sentinel (j' + e.label.length) = c ∧
        j' + (h' + e.label.length) = (j' + e.label.length) + h') ∧
      (∀ j ∈ occursPos S (nodeLabel S sentinel v), leftExtChar S sentinel j = c →
        ∃ j' ∈ occursPos S (nodeLabel S sentinel e.dst),
          j' + (h' + e.label.length) = j + h')) := by
  dsimp only
  set e := mkLeftEdge S sentinel v c
  have hsp := mkLeftEdge_spec hno hL.1 hc
  refine ⟨fun hs => ?_, fun hns => ?_⟩
  · have hs' := hsp.2.2.2.1 hs
    exact ⟨hs'.1, hs'.2.1, hs'.2.2.1⟩
  · obtain ⟨hcs, _, _, hpref, hocc_eq, hend_eq, _⟩ := hsp.2.2.2.2 hns
    obtain ⟨t, ht⟩ := hpref
    have hL' : LeftInv S sentinel P e.dst (h' + e.label.length) W := by
      refine ⟨hns, hL.2.1, ?_, ?_⟩
      · have hlen := congrArg List.length ht
        simp only [List.length_append] at hlen; have := hL.2.2.1; dsimp only [e] at hlen ⊢; omega
      · rw [← ht, List.append_assoc, Nat.add_comm h' e.label.length, ← List.drop_drop,
          List.drop_left, List.drop_append_of_le_length (by have := hL.2.2.1; omega),
          List.take_append_of_le_length (by rw [List.length_drop]; have := hL.2.2.1; omega)]
        exact hL.2.2.2
    refine ⟨hL', ?_, ?_⟩
    · intro j' hj'
      rw [← hocc_eq] at hj'
      have hend1 : j' + (e.label ++ nodeLabel S sentinel v).length ∈
          endPos S (c :: nodeLabel S sentinel v) := by
        rw [← hend_eq]; exact mem_endPos.mpr ⟨j', hj', rfl⟩
      rw [occursPos_cons hcs, Finset.mem_filter] at hend1
      obtain ⟨j0, hj0, hj0e⟩ := mem_endPos.mp hend1.1
      simp only [List.length_append] at hj0e hend1
      have hj0_eq : j0 = j' + e.label.length := by omega
      have hsub : j' + (e.label.length + (nodeLabel S sentinel v).length) -
          (nodeLabel S sentinel v).length = j' + e.label.length := by omega
      have hext_eq : leftExtChar S sentinel (j' + e.label.length) = c := by
        simpa only [hsub] using hend1.2
      exact ⟨hj0_eq ▸ hj0, hext_eq, by omega⟩
    · intro j hj hjc
      have hend1 : j + (nodeLabel S sentinel v).length ∈
          endPos S (c :: nodeLabel S sentinel v) := by
        rw [occursPos_cons hcs, Finset.mem_filter]
        refine ⟨mem_endPos.mpr ⟨j, hj, rfl⟩, ?_⟩
        have hsub : j + (nodeLabel S sentinel v).length - (nodeLabel S sentinel v).length = j := by
          omega
        rwa [hsub]
      rw [← hend_eq] at hend1
      obtain ⟨j', hj', hj'e⟩ := mem_endPos.mp hend1
      simp only [List.length_append] at hj'e
      rw [hocc_eq] at hj'
      exact ⟨j', hj', by dsimp only [e] at hj'e ⊢; omega⟩

/-- **Right-edge partition step**: following right-edge `e = mkRightEdge S sentinel v c` from a
`RightInv` node `(v, h)` either hits `sink` (uniquely capturing `e.occPos + (|ℓ(v)| - h)`) or
lands at an internal `RightInv` node `(e.dst, h + |e.label|)` whose occurrences
`j' + (|ℓ(e.dst)| - (h + |e.label|))` match
`{j + (|ℓ(v)| - h) | j ∈ occursPos ℓ(v), rightExtChar (j + |ℓ(v)|) = c}` exactly. -/
theorem rightEdge_step {S P : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P v h)
    {c : ℕ} (hc : c ∈ rightExts S sentinel (nodeLabel S sentinel v)) :
    let e := mkRightEdge S sentinel v c
    (e.dst = sinkNode S sentinel →
      e.occPos ∈ occursPos S (nodeLabel S sentinel v) ∧
      rightExtChar S sentinel (e.occPos + (nodeLabel S sentinel v).length) = c ∧
      ∀ j ∈ occursPos S (nodeLabel S sentinel v),
        rightExtChar S sentinel (j + (nodeLabel S sentinel v).length) = c → j = e.occPos) ∧
    (e.dst ≠ sinkNode S sentinel →
      RightInv S sentinel P e.dst (h + e.label.length) ∧
      (∀ j' ∈ occursPos S (nodeLabel S sentinel e.dst),
        ∃ j ∈ occursPos S (nodeLabel S sentinel v),
          rightExtChar S sentinel (j + (nodeLabel S sentinel v).length) = c ∧
          j' + ((nodeLabel S sentinel e.dst).length - (h + e.label.length)) =
            j + ((nodeLabel S sentinel v).length - h)) ∧
      (∀ j ∈ occursPos S (nodeLabel S sentinel v),
        rightExtChar S sentinel (j + (nodeLabel S sentinel v).length) = c →
        ∃ j' ∈ occursPos S (nodeLabel S sentinel e.dst),
          j' + ((nodeLabel S sentinel e.dst).length - (h + e.label.length)) =
            j + ((nodeLabel S sentinel v).length - h))) := by
  dsimp only
  set e := mkRightEdge S sentinel v c
  have hsp := mkRightEdge_spec hno hR.1 hc
  refine ⟨fun hs => ?_, fun hns => ?_⟩
  · have hs' := hsp.2.2.2.1 hs
    exact ⟨hs'.1, hs'.2.1, hs'.2.2.1⟩
  · obtain ⟨hcs, hns_lbl, _, hsuf, hend_eq, hocc_eq, _⟩ := hsp.2.2.2.2 hns
    obtain ⟨t, ht⟩ := hsuf
    change t ++ (nodeLabel S sentinel v ++ e.label) = nodeLabel S sentinel e.dst at ht
    have hlen_dst : (nodeLabel S sentinel e.dst).length =
        t.length + (nodeLabel S sentinel v).length + e.label.length := by
      have h1 := congrArg List.length ht
      simp only [List.length_append] at h1; omega
    have hW_suf : suf (nodeLabel S sentinel v) h ++ e.label =
        suf (nodeLabel S sentinel e.dst) (h + e.label.length) := by
      rw [suf_eq_drop, suf_eq_drop]
      rw [hlen_dst, ← ht]
      have hdrop_eq : t.length + (nodeLabel S sentinel v).length + e.label.length -
          (h + e.label.length) = t.length + ((nodeLabel S sentinel v).length - h) := by
        have := hR.2.2.1; omega
      rw [hdrop_eq, ← List.append_assoc, List.drop_append_of_le_length (by simp),
        ← List.drop_drop, List.drop_left]
    have hR' : RightInv S sentinel P e.dst (h + e.label.length) := by
      refine ⟨hns, by have := hR.2.1; omega, by have := hR.2.2.1; omega, ?_, ?_⟩
      · rw [← hW_suf]; exact hR.2.2.2.1.trans (List.prefix_append _ _)
      · rw [← hW_suf]
        exact (endPos_append_eq_of_endPos_eq hR.2.2.2.2 e.label hns_lbl).trans hend_eq
    refine ⟨hR', ?_, ?_⟩
    · intro j' hj'
      have hend1 : j' + (nodeLabel S sentinel e.dst).length ∈
          endPos S (nodeLabel S sentinel v ++ e.label) := by
        rw [hend_eq]; exact mem_endPos.mpr ⟨j', hj', rfl⟩
      obtain ⟨j, hj, hje⟩ := mem_endPos.mp hend1
      simp only [List.length_append] at hje
      rw [hocc_eq, occursPos_append_singleton hcs, Finset.mem_filter] at hj
      exact ⟨j, hj.1, hj.2, by have := hR.2.2.1; omega⟩
    · intro j hj hjc
      have hj1 : j ∈ occursPos S (nodeLabel S sentinel v ++ e.label) := by
        rw [hocc_eq, occursPos_append_singleton hcs, Finset.mem_filter]; exact ⟨hj, hjc⟩
      have hend1 : j + (nodeLabel S sentinel v ++ e.label).length ∈
          endPos S (nodeLabel S sentinel e.dst) := by
        rw [← hend_eq]; exact mem_endPos.mpr ⟨j, hj1, rfl⟩
      obtain ⟨j', hj', hj'e⟩ := mem_endPos.mp hend1
      simp only [List.length_append] at hj'e
      exact ⟨j', hj', by have := hR.2.2.1; omega⟩

/-! ## Section 4: Algorithm 1 recursive specification, correctness, and `O(occ)` work bound -/

/-- Fuel-bounded specification of `leftContextual(v, h')` (Algorithm 1, `main.tex:448-457`),
returning 0-indexed `P`-positions. -/
def leftOut (S : List ℕ) (sentinel lam : ℕ) :
    ℕ → Fin (numNodes S sentinel) → ℕ → List ℕ
  | 0, v, h' => if lam ≤ h' then [nodeOcc S sentinel v + h'] else []
  | fuel + 1, v, h' =>
    if lam ≤ h' then [nodeOcc S sentinel v + h']
    else (leftEdgesFrom S sentinel v).flatMap fun e =>
      if e.dst = sinkNode S sentinel then [e.occPos + h']
      else leftOut S sentinel lam fuel e.dst (h' + e.label.length)

/-- Exact explicit-DFS loop-iteration potential for `leftOut`: `0` at base `lam ≤ h'`, else
`1` (for popping `v`) plus `1 + childWork` per outgoing left-edge of `v`. -/
def leftWork (S : List ℕ) (sentinel lam : ℕ) :
    ℕ → Fin (numNodes S sentinel) → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, v, h' =>
    if lam ≤ h' then 0
    else 1 + ((leftEdgesFrom S sentinel v).map fun e =>
      1 + if e.dst = sinkNode S sentinel then 0
          else leftWork S sentinel lam fuel e.dst (h' + e.label.length)).sum

/-- Fuel-bounded specification of `contextual(u, h)` (Algorithm 1, `main.tex:436-445`),
returning 0-indexed `P`-positions. -/
def rightOut (S : List ℕ) (sentinel m lam : ℕ) :
    ℕ → Fin (numNodes S sentinel) → ℕ → List ℕ
  | 0, u, h =>
    if m + lam ≤ h then
      leftOut S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h)
    else []
  | fuel + 1, u, h =>
    if m + lam ≤ h then
      leftOut S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h)
    else (rightEdgesFrom S sentinel u).flatMap fun e =>
      if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel u).length - h)]
      else rightOut S sentinel m lam fuel e.dst (h + e.label.length)

/-- Exact explicit-DFS outer loop-iteration potential for `rightOut`. -/
def rightWork (S : List ℕ) (sentinel m lam : ℕ) :
    ℕ → Fin (numNodes S sentinel) → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, u, h =>
    if m + lam ≤ h then 0
    else 1 + ((rightEdgesFrom S sentinel u).map fun e =>
      1 + if e.dst = sinkNode S sentinel then 0
          else rightWork S sentinel m lam fuel e.dst (h + e.label.length)).sum

/-- Total `leftWork` across all right-context loci visited by `rightOut`. -/
def totalLeftWork (S : List ℕ) (sentinel m lam : ℕ) :
    ℕ → Fin (numNodes S sentinel) → ℕ → ℕ
  | 0, u, h =>
    if m + lam ≤ h then
      leftWork S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h)
    else 0
  | fuel + 1, u, h =>
    if m + lam ≤ h then
      leftWork S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h)
    else ((rightEdgesFrom S sentinel u).map fun e =>
      if e.dst = sinkNode S sentinel then 0
      else totalLeftWork S sentinel m lam fuel e.dst (h + e.label.length)).sum

/-- Unfolding equation for `leftOut` when `lam ≤ h'`. -/
theorem leftOut_of_ge (S : List ℕ) (sentinel lam fuel : ℕ) (v : Fin (numNodes S sentinel))
    {h' : ℕ} (hge : lam ≤ h') :
    leftOut S sentinel lam fuel v h' = [nodeOcc S sentinel v + h'] := by
  cases fuel <;> unfold leftOut <;> rw [ite_eq_left hge]

/-- Unfolding equation for `leftOut` when `h' < lam`. -/
theorem leftOut_succ_of_lt (S : List ℕ) (sentinel lam fuel : ℕ) (v : Fin (numNodes S sentinel))
    {h' : ℕ} (hlt : h' < lam) :
    leftOut S sentinel lam (fuel + 1) v h' =
      (leftEdgesFrom S sentinel v).flatMap fun e =>
        if e.dst = sinkNode S sentinel then [e.occPos + h']
        else leftOut S sentinel lam fuel e.dst (h' + e.label.length) := by
  conv_lhs => unfold leftOut
  rw [ite_eq_right (by omega)]

/-- Unfolding equation for `leftWork` when `lam ≤ h'`. -/
theorem leftWork_of_ge (S : List ℕ) (sentinel lam fuel : ℕ) (v : Fin (numNodes S sentinel))
    {h' : ℕ} (hge : lam ≤ h') :
    leftWork S sentinel lam fuel v h' = 0 := by
  cases fuel <;> unfold leftWork
  · rfl
  · rw [ite_eq_left hge]

/-- Unfolding equation for `leftWork` when `h' < lam`. -/
theorem leftWork_succ_of_lt (S : List ℕ) (sentinel lam fuel : ℕ) (v : Fin (numNodes S sentinel))
    {h' : ℕ} (hlt : h' < lam) :
    leftWork S sentinel lam (fuel + 1) v h' =
      1 + ((leftEdgesFrom S sentinel v).map fun e =>
        1 + if e.dst = sinkNode S sentinel then 0
            else leftWork S sentinel lam fuel e.dst (h' + e.label.length)).sum := by
  conv_lhs => unfold leftWork
  rw [ite_eq_right (by omega)]

/-- Unfolding equation for `rightOut` when `m + lam ≤ h`. -/
theorem rightOut_of_ge (S : List ℕ) (sentinel m lam fuel : ℕ) (u : Fin (numNodes S sentinel))
    {h : ℕ} (hge : m + lam ≤ h) :
    rightOut S sentinel m lam fuel u h =
      leftOut S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h) := by
  cases fuel <;> unfold rightOut <;> rw [ite_eq_left hge]

/-- Unfolding equation for `rightOut` when `h < m + lam`. -/
theorem rightOut_succ_of_lt (S : List ℕ) (sentinel m lam fuel : ℕ) (u : Fin (numNodes S sentinel))
    {h : ℕ} (hlt : h < m + lam) :
    rightOut S sentinel m lam (fuel + 1) u h =
      (rightEdgesFrom S sentinel u).flatMap fun e =>
        if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel u).length - h)]
        else rightOut S sentinel m lam fuel e.dst (h + e.label.length) := by
  conv_lhs => unfold rightOut
  rw [ite_eq_right (by omega)]

/-- Unfolding equation for `rightWork` when `m + lam ≤ h`. -/
theorem rightWork_of_ge (S : List ℕ) (sentinel m lam fuel : ℕ) (u : Fin (numNodes S sentinel))
    {h : ℕ} (hge : m + lam ≤ h) :
    rightWork S sentinel m lam fuel u h = 0 := by
  cases fuel <;> unfold rightWork
  · rfl
  · rw [ite_eq_left hge]

/-- Unfolding equation for `rightWork` when `h < m + lam`. -/
theorem rightWork_succ_of_lt (S : List ℕ) (sentinel m lam fuel : ℕ) (u : Fin (numNodes S sentinel))
    {h : ℕ} (hlt : h < m + lam) :
    rightWork S sentinel m lam (fuel + 1) u h =
      1 + ((rightEdgesFrom S sentinel u).map fun e =>
        1 + if e.dst = sinkNode S sentinel then 0
            else rightWork S sentinel m lam fuel e.dst (h + e.label.length)).sum := by
  conv_lhs => unfold rightWork
  rw [ite_eq_right (by omega)]

/-- Unfolding equation for `totalLeftWork` when `m + lam ≤ h`. -/
theorem totalLeftWork_of_ge (S : List ℕ) (sentinel m lam fuel : ℕ) (u : Fin (numNodes S sentinel))
    {h : ℕ} (hge : m + lam ≤ h) :
    totalLeftWork S sentinel m lam fuel u h =
      leftWork S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h) := by
  cases fuel <;> unfold totalLeftWork <;> rw [ite_eq_left hge]

/-- Unfolding equation for `totalLeftWork` when `h < m + lam`. -/
theorem totalLeftWork_succ_of_lt (S : List ℕ) (sentinel m lam fuel : ℕ)
    (u : Fin (numNodes S sentinel)) {h : ℕ} (hlt : h < m + lam) :
    totalLeftWork S sentinel m lam (fuel + 1) u h =
      ((rightEdgesFrom S sentinel u).map fun e =>
        if e.dst = sinkNode S sentinel then 0
        else totalLeftWork S sentinel m lam fuel e.dst (h + e.label.length)).sum := by
  conv_lhs => unfold totalLeftWork
  rw [ite_eq_right (by omega)]

private theorem leftEdgesFrom_nodup {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (v : Fin (numNodes S sentinel)) : (leftEdgesFrom S sentinel v).Nodup := by
  by_cases hs : v = sinkNode S sentinel
  · have hlen : (leftEdgesFrom S sentinel v).length = 0 := by
      cases h : leftEdgesFrom S sentinel v with
      | nil => rfl
      | cons a as => exact absurd hs (mem_leftEdgesFrom_iff.mp (h ▸ List.mem_cons_self)).1
    rw [List.eq_nil_of_length_eq_zero hlen]; exact List.nodup_nil
  · have hset : (leftEdgesFrom S sentinel v).toFinset =
        (leftExts S sentinel (nodeLabel S sentinel v)).image (mkLeftEdge S sentinel v) := by
      ext e
      simp only [List.mem_toFinset, Finset.mem_image, mem_leftEdgesFrom_iff, hs, ne_eq,
        not_false_eq_true, true_and]
      exact ⟨fun ⟨c, hc, heq⟩ => ⟨c, hc, heq.symm⟩, fun ⟨c, hc, heq⟩ => ⟨c, hc, heq.symm⟩⟩
    have hcard : (leftEdgesFrom S sentinel v).dedup.length =
        (leftEdgesFrom S sentinel v).length := by
      have h1 : (leftEdgesFrom S sentinel v).dedup.length =
          (leftEdgesFrom S sentinel v).toFinset.card := by
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      rw [h1, hset, Finset.card_image_of_injOn, leftEdgesFrom_length hs]
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := mkLeftEdge_spec hno hs hc₁
      have h2 := mkLeftEdge_spec hno hs hc₂
      have hl : (mkLeftEdge S sentinel v c₁).label = (mkLeftEdge S sentinel v c₂).label :=
        congrArg LeftEdge.label heq
      have hlast :
          (mkLeftEdge S sentinel v c₁).label[(mkLeftEdge S sentinel v c₁).label.length - 1]'(by
            have := h1.2.1; omega) =
          (mkLeftEdge S sentinel v c₂).label[(mkLeftEdge S sentinel v c₂).label.length - 1]'(by
            have := h2.2.1; omega) := by simp only [hl]
      rw [h1.2.2.1, h2.2.2.1] at hlast; exact hlast
    rw [← (List.dedup_sublist (leftEdgesFrom S sentinel v)).eq_of_length hcard]
    exact List.nodup_dedup _

private theorem rightEdgesFrom_nodup {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (u : Fin (numNodes S sentinel)) : (rightEdgesFrom S sentinel u).Nodup := by
  by_cases hs : u = sinkNode S sentinel
  · have hlen : (rightEdgesFrom S sentinel u).length = 0 := by
      cases h : rightEdgesFrom S sentinel u with
      | nil => rfl
      | cons a as => exact absurd hs (mem_rightEdgesFrom_iff.mp (h ▸ List.mem_cons_self)).1
    rw [List.eq_nil_of_length_eq_zero hlen]; exact List.nodup_nil
  · have hset : (rightEdgesFrom S sentinel u).toFinset =
        (rightExts S sentinel (nodeLabel S sentinel u)).image (mkRightEdge S sentinel u) := by
      ext e
      simp only [List.mem_toFinset, Finset.mem_image, mem_rightEdgesFrom_iff, hs, ne_eq,
        not_false_eq_true, true_and]
      exact ⟨fun ⟨c, hc, heq⟩ => ⟨c, hc, heq.symm⟩, fun ⟨c, hc, heq⟩ => ⟨c, hc, heq.symm⟩⟩
    have hcard : (rightEdgesFrom S sentinel u).dedup.length =
        (rightEdgesFrom S sentinel u).length := by
      have h1 : (rightEdgesFrom S sentinel u).dedup.length =
          (rightEdgesFrom S sentinel u).toFinset.card := by
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      rw [h1, hset, Finset.card_image_of_injOn, rightEdgesFrom_length hs]
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := mkRightEdge_spec hno hs hc₁
      have h2 := mkRightEdge_spec hno hs hc₂
      have hl : (mkRightEdge S sentinel u c₁).label = (mkRightEdge S sentinel u c₂).label :=
        congrArg RightEdge.label heq
      have h0 : (mkRightEdge S sentinel u c₁).label[0]'h1.2.1 =
          (mkRightEdge S sentinel u c₂).label[0]'h2.2.1 := by simp only [hl]
      rw [h1.2.2.1, h2.2.2.1] at h0; exact h0
    rw [← (List.dedup_sublist (rightEdgesFrom S sentinel u)).eq_of_length hcard]
    exact List.nodup_dedup _

private theorem list_le_sum_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem sum_work_bound {α : Type*} (l : List α) (f g : α → ℕ)
    (hpos : ∀ x ∈ l, 1 ≤ g x) (hbound : ∀ x ∈ l, f x + 3 ≤ 3 * g x) :
    (l.map (fun x => 1 + f x)).sum + 1 + 3 ≤
      3 * (l.map g).sum + (if 2 ≤ l.length then 0 else 4) := by
  have hsum : (l.map (fun x => 1 + f x)).sum + 2 * l.length ≤ 3 * (l.map g).sum := by
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hbound a (by simp)
      have hih := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
        (fun x hx => hbound x (List.mem_cons_of_mem _ hx))
      omega
  split_ifs with h2 <;> omega

/-- **Left-frontier specification** (`main.tex:448-457`): under `LeftInv S sentinel P v h' W`
with `P.length + lam ≤ W.length` and `lam ≤ h' + fuel`, `leftOut` returns `≥ 1` position,
every position is `j + h'` for some `j ∈ occursPos S (ℓ(v))`, all `lam`-context windows are
distinct, every occurrence `j ∈ occursPos S (ℓ(v))` is covered, and
`leftWork + 3 ≤ 3 * out.length`. -/
theorem leftOut_spec {S P W : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S)
    (hWlen : P.length + lam ≤ W.length) :
    ∀ fuel (v : Fin (numNodes S sentinel)) (h' : ℕ),
      LeftInv S sentinel P v h' W →
      lam ≤ h' + fuel →
      let out := leftOut S sentinel lam fuel v h'
      (∀ p ∈ out, ∃ j ∈ occursPos S (nodeLabel S sentinel v), p = j + h') ∧
      (out.map (contextWindow (S ++ [sentinel]) P sentinel lam)).Nodup ∧
      (∀ j ∈ occursPos S (nodeLabel S sentinel v),
        contextWindow (S ++ [sentinel]) P sentinel lam (j + h') ∈
          out.map (contextWindow (S ++ [sentinel]) P sentinel lam)) ∧
      1 ≤ out.length ∧
      leftWork S sentinel lam fuel v h' + 3 ≤ 3 * out.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro v h' hL hfuel
    have hge : lam ≤ h' := by omega
    dsimp only
    rw [leftOut_of_ge S sentinel lam 0 v hge, leftWork_of_ge S sentinel lam 0 v hge]
    refine ⟨fun p hp => ?_, by simp, fun j hj => ?_, by simp, by simp⟩
    · simp only [List.mem_singleton] at hp
      exact ⟨nodeOcc S sentinel v, nodeOcc_mem_occursPos hL.1, hp⟩
    · simp only [List.map_singleton, List.mem_singleton]
      exact leftInv_same_window_of_ge hno hL hWlen hge hj (nodeOcc_mem_occursPos hL.1)
  | succ f ih =>
    intro v h' hL hfuel
    by_cases hge : lam ≤ h'
    · dsimp only
      rw [leftOut_of_ge S sentinel lam (f + 1) v hge,
        leftWork_of_ge S sentinel lam (f + 1) v hge]
      refine ⟨fun p hp => ?_, by simp, fun j hj => ?_, by simp, by simp⟩
      · simp only [List.mem_singleton] at hp
        exact ⟨nodeOcc S sentinel v, nodeOcc_mem_occursPos hL.1, hp⟩
      · simp only [List.map_singleton, List.mem_singleton]
        exact leftInv_same_window_of_ge hno hL hWlen hge hj (nodeOcc_mem_occursPos hL.1)
    · have hlt : h' < lam := by omega
      dsimp only
      rw [leftOut_succ_of_lt S sentinel lam f v hlt,
        leftWork_succ_of_lt S sentinel lam f v hlt]
      set childOut : LeftEdge (numNodes S sentinel) → List ℕ := fun e =>
        if e.dst = sinkNode S sentinel then [e.occPos + h']
        else leftOut S sentinel lam f e.dst (h' + e.label.length)
      set childWork : LeftEdge (numNodes S sentinel) → ℕ := fun e =>
        if e.dst = sinkNode S sentinel then 0
        else leftWork S sentinel lam f e.dst (h' + e.label.length)
      have hchild : ∀ e ∈ leftEdgesFrom S sentinel v,
          ∃ c ∈ leftExts S sentinel (nodeLabel S sentinel v),
            e = mkLeftEdge S sentinel v c ∧
            (∀ p ∈ childOut e, ∃ j ∈ occursPos S (nodeLabel S sentinel v),
              leftExtChar S sentinel j = c ∧ p = j + h') ∧
            ((childOut e).map (contextWindow (S ++ [sentinel]) P sentinel lam)).Nodup ∧
            (∀ j ∈ occursPos S (nodeLabel S sentinel v), leftExtChar S sentinel j = c →
              contextWindow (S ++ [sentinel]) P sentinel lam (j + h') ∈
                (childOut e).map (contextWindow (S ++ [sentinel]) P sentinel lam)) ∧
            1 ≤ (childOut e).length ∧
            childWork e + 3 ≤ 3 * (childOut e).length := by
        intro e he
        obtain ⟨_, c, hc, rfl⟩ := mem_leftEdgesFrom_iff.mp he
        have hstep := leftEdge_step hno hL hc
        refine ⟨c, hc, rfl, ?_⟩
        dsimp only [childOut, childWork]
        by_cases hs : (mkLeftEdge S sentinel v c).dst = sinkNode S sentinel
        · rw [ite_eq_left hs, ite_eq_left hs]
          obtain ⟨hocc, hext, huniq⟩ := hstep.1 hs
          refine ⟨fun p hp => ?_, by simp, fun j hj hjc => ?_, by simp, by simp⟩
          · simp only [List.mem_singleton] at hp
            exact ⟨_, hocc, hext, hp⟩
          · simp only [List.map_singleton, List.mem_singleton]
            rw [huniq j hj hjc]
        · rw [ite_eq_right hs, ite_eq_right hs]
          obtain ⟨hL', hfwd, hbwd⟩ := hstep.2 hs
          have hlp := mkLeftEdge_label_pos hno v c
          obtain ⟨hsound, hnd, hcov, hlen, hwk⟩ :=
            ih _ (h' + (mkLeftEdge S sentinel v c).label.length) hL' (by omega)
          refine ⟨fun p hp => ?_, hnd, fun j hj hjc => ?_, hlen, hwk⟩
          · obtain ⟨j', hj', rfl⟩ := hsound p hp
            obtain ⟨hmem, hext, hpeq⟩ := hfwd j' hj'
            exact ⟨_, hmem, hext, hpeq⟩
          · obtain ⟨j', hj', hpeq⟩ := hbwd j hj hjc
            rw [← hpeq]; exact hcov j' hj'
      have hdeg2 : 2 ≤ (leftEdgesFrom S sentinel v).length := outDegLeft_ge_two hL.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [List.mem_flatMap] at hp
        obtain ⟨e, he, hp'⟩ := hp
        obtain ⟨_, _, _, hsound, _⟩ := hchild e he
        obtain ⟨j, hj, _, rfl⟩ := hsound p hp'
        exact ⟨j, hj, rfl⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun e he => (hchild e he).choose_spec.2.2.2.1, ?_⟩
        refine (leftEdgesFrom_nodup hno v).imp_of_mem fun {e₁ e₂} he₁ he₂ hne w hw₁ hw₂ => ?_
        obtain ⟨c₁, hc₁, rfl, hsd₁, _⟩ := hchild e₁ he₁
        obtain ⟨c₂, hc₂, rfl, hsd₂, _⟩ := hchild e₂ he₂
        have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
        rw [List.mem_map] at hw₁ hw₂
        obtain ⟨p₁, hp₁, rfl⟩ := hw₁
        obtain ⟨p₂, hp₂, hweq⟩ := hw₂
        obtain ⟨j₁, hj₁, hj1c, rfl⟩ := hsd₁ p₁ hp₁
        obtain ⟨j₂, hj₂, hj2c, rfl⟩ := hsd₂ p₂ hp₂
        exact leftInv_window_ne_of_leftExtChar_ne hno hL hlt hj₁ hj₂
          (by rw [hj1c, hj2c]; exact hcne) hweq.symm
      · intro j hj
        set c := leftExtChar S sentinel j
        have hc : c ∈ leftExts S sentinel (nodeLabel S sentinel v) :=
          Finset.mem_image.mpr ⟨j, hj, rfl⟩
        have he : mkLeftEdge S sentinel v c ∈ leftEdgesFrom S sentinel v :=
          mem_leftEdgesFrom_iff.mpr ⟨hL.1, c, hc, rfl⟩
        obtain ⟨c', hc', heq, _, _, hcov, _⟩ := hchild _ he
        have hcc' : c' = c := by
          have h1 := mkLeftEdge_spec hno hL.1 hc
          have h2 := mkLeftEdge_spec hno hL.1 hc'
          have hl : (mkLeftEdge S sentinel v c).label = (mkLeftEdge S sentinel v c').label :=
            congrArg LeftEdge.label heq
          have hlast :
              (mkLeftEdge S sentinel v c).label[(mkLeftEdge S sentinel v c).label.length - 1]'(by
                have := h1.2.1; omega) =
              (mkLeftEdge S sentinel v c').label[(mkLeftEdge S sentinel v c').label.length - 1]'(by
                have := h2.2.1; omega) := by simp only [hl]
          rw [h1.2.2.1, h2.2.2.1] at hlast; exact hlast.symm
        rw [List.map_flatMap, List.mem_flatMap]
        exact ⟨_, he, hcov j hj hcc'.symm⟩
      · rw [List.length_flatMap]
        obtain ⟨e, he⟩ := List.exists_mem_of_length_pos
          (by omega : 0 < (leftEdgesFrom S sentinel v).length)
        have h1 := (hchild e he).choose_spec.2.2.2.2.2.1
        have h2 : (childOut e).length ≤
            ((leftEdgesFrom S sentinel v).map (fun x => (childOut x).length)).sum :=
          list_le_sum_of_mem (List.mem_map_of_mem he)
        omega
      · rw [List.length_flatMap]
        have hsb := sum_work_bound (leftEdgesFrom S sentinel v) childWork
          (fun e => (childOut e).length)
          (fun e he => (hchild e he).choose_spec.2.2.2.2.2.1)
          (fun e he => (hchild e he).choose_spec.2.2.2.2.2.2)
        rw [ite_eq_left hdeg2] at hsb
        dsimp only [childWork] at hsb
        omega

/-- **Right-frontier specification** (`main.tex:436-445`): under `RightInv S sentinel P u h`
and `P.length + lam ≤ h + fuel`, `rightOut` returns `≥ 1` position, every position is
`j + (|ℓ(u)| - h)` for some `j ∈ occursPos S (ℓ(u))`, all `lam`-context windows are distinct,
every occurrence `j ∈ occursPos S (ℓ(u))` is covered, `rightWork + 3 ≤ 3 * out.length`, and
`totalLeftWork ≤ 3 * out.length`. -/
theorem rightOut_spec {S P : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S) :
    ∀ fuel (u : Fin (numNodes S sentinel)) (h : ℕ),
      RightInv S sentinel P u h →
      P.length + lam ≤ h + fuel →
      let out := rightOut S sentinel P.length lam fuel u h
      (∀ p ∈ out, ∃ j ∈ occursPos S (nodeLabel S sentinel u),
        p = j + ((nodeLabel S sentinel u).length - h)) ∧
      (out.map (contextWindow (S ++ [sentinel]) P sentinel lam)).Nodup ∧
      (∀ j ∈ occursPos S (nodeLabel S sentinel u),
        contextWindow (S ++ [sentinel]) P sentinel lam
          (j + ((nodeLabel S sentinel u).length - h)) ∈
          out.map (contextWindow (S ++ [sentinel]) P sentinel lam)) ∧
      1 ≤ out.length ∧
      rightWork S sentinel P.length lam fuel u h + 3 ≤ 3 * out.length ∧
      totalLeftWork S sentinel P.length lam fuel u h ≤ 3 * out.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro u h hR hfuel
    have hge : P.length + lam ≤ h := by omega
    dsimp only
    rw [rightOut_of_ge S sentinel P.length lam 0 u hge,
      rightWork_of_ge S sentinel P.length lam 0 u hge,
      totalLeftWork_of_ge S sentinel P.length lam 0 u hge]
    obtain ⟨hL, hWlen⟩ := LeftInv.of_rightInv hR
    obtain ⟨hsd, hnd, hcov, hlen, hlw⟩ :=
      leftOut_spec hno (by omega : P.length + lam ≤ (suf (nodeLabel S sentinel u) h).length)
        (lam + 1) u ((nodeLabel S sentinel u).length - h) hL (by omega)
    exact ⟨hsd, hnd, hcov, hlen, by omega, by omega⟩
  | succ f ih =>
    intro u h hR hfuel
    by_cases hge : P.length + lam ≤ h
    · dsimp only
      rw [rightOut_of_ge S sentinel P.length lam (f + 1) u hge,
        rightWork_of_ge S sentinel P.length lam (f + 1) u hge,
        totalLeftWork_of_ge S sentinel P.length lam (f + 1) u hge]
      obtain ⟨hL, hWlen⟩ := LeftInv.of_rightInv hR
      obtain ⟨hsd, hnd, hcov, hlen, hlw⟩ :=
        leftOut_spec hno (by omega : P.length + lam ≤ (suf (nodeLabel S sentinel u) h).length)
          (lam + 1) u ((nodeLabel S sentinel u).length - h) hL (by omega)
      exact ⟨hsd, hnd, hcov, hlen, by omega, by omega⟩
    · have hlt : h < P.length + lam := by omega
      dsimp only
      rw [rightOut_succ_of_lt S sentinel P.length lam f u hlt,
        rightWork_succ_of_lt S sentinel P.length lam f u hlt,
        totalLeftWork_succ_of_lt S sentinel P.length lam f u hlt]
      set childOut : RightEdge (numNodes S sentinel) → List ℕ := fun e =>
        if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel u).length - h)]
        else rightOut S sentinel P.length lam f e.dst (h + e.label.length)
      set childRWork : RightEdge (numNodes S sentinel) → ℕ := fun e =>
        if e.dst = sinkNode S sentinel then 0
        else rightWork S sentinel P.length lam f e.dst (h + e.label.length)
      set childLWork : RightEdge (numNodes S sentinel) → ℕ := fun e =>
        if e.dst = sinkNode S sentinel then 0
        else totalLeftWork S sentinel P.length lam f e.dst (h + e.label.length)
      have hchild : ∀ e ∈ rightEdgesFrom S sentinel u,
          ∃ c ∈ rightExts S sentinel (nodeLabel S sentinel u),
            e = mkRightEdge S sentinel u c ∧
            (∀ p ∈ childOut e, ∃ j ∈ occursPos S (nodeLabel S sentinel u),
              rightExtChar S sentinel (j + (nodeLabel S sentinel u).length) = c ∧
              p = j + ((nodeLabel S sentinel u).length - h)) ∧
            ((childOut e).map (contextWindow (S ++ [sentinel]) P sentinel lam)).Nodup ∧
            (∀ j ∈ occursPos S (nodeLabel S sentinel u),
              rightExtChar S sentinel (j + (nodeLabel S sentinel u).length) = c →
              contextWindow (S ++ [sentinel]) P sentinel lam
                (j + ((nodeLabel S sentinel u).length - h)) ∈
                (childOut e).map (contextWindow (S ++ [sentinel]) P sentinel lam)) ∧
            1 ≤ (childOut e).length ∧
            childRWork e + 3 ≤ 3 * (childOut e).length ∧
            childLWork e ≤ 3 * (childOut e).length := by
        intro e he
        obtain ⟨_, c, hc, rfl⟩ := mem_rightEdgesFrom_iff.mp he
        have hstep := rightEdge_step hno hR hc
        refine ⟨c, hc, rfl, ?_⟩
        dsimp only [childOut, childRWork, childLWork]
        by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
        · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
          obtain ⟨hocc, hext, huniq⟩ := hstep.1 hs
          refine ⟨fun p hp => ?_, by simp, fun j hj hjc => ?_, by simp, by simp, by simp⟩
          · simp only [List.mem_singleton] at hp
            exact ⟨_, hocc, hext, hp⟩
          · simp only [List.map_singleton, List.mem_singleton]
            rw [huniq j hj hjc]
        · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
          obtain ⟨hR', hfwd, hbwd⟩ := hstep.2 hs
          have hlp := mkRightEdge_label_pos hno u c
          obtain ⟨hsound, hnd, hcov, hlen, hrw, hlw⟩ :=
            ih _ (h + (mkRightEdge S sentinel u c).label.length) hR' (by omega)
          refine ⟨fun p hp => ?_, hnd, fun j hj hjc => ?_, hlen, hrw, hlw⟩
          · obtain ⟨j', hj', rfl⟩ := hsound p hp
            obtain ⟨j, hj, hext, hpeq⟩ := hfwd j' hj'
            exact ⟨j, hj, hext, hpeq⟩
          · obtain ⟨j', hj', hpeq⟩ := hbwd j hj hjc
            rw [← hpeq]; exact hcov j' hj'
      have hdeg2 : 2 ≤ (rightEdgesFrom S sentinel u).length := outDegRight_ge_two hR.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [List.mem_flatMap] at hp
        obtain ⟨e, he, hp'⟩ := hp
        obtain ⟨_, _, _, hsound, _⟩ := hchild e he
        obtain ⟨j, hj, _, rfl⟩ := hsound p hp'
        exact ⟨j, hj, rfl⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun e he => (hchild e he).choose_spec.2.2.2.1, ?_⟩
        refine (rightEdgesFrom_nodup hno u).imp_of_mem fun {e₁ e₂} he₁ he₂ hne w hw₁ hw₂ => ?_
        obtain ⟨c₁, hc₁, rfl, hsd₁, _⟩ := hchild e₁ he₁
        obtain ⟨c₂, hc₂, rfl, hsd₂, _⟩ := hchild e₂ he₂
        have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
        rw [List.mem_map] at hw₁ hw₂
        obtain ⟨p₁, hp₁, rfl⟩ := hw₁
        obtain ⟨p₂, hp₂, hweq⟩ := hw₂
        obtain ⟨j₁, hj₁, hj1c, rfl⟩ := hsd₁ p₁ hp₁
        obtain ⟨j₂, hj₂, hj2c, rfl⟩ := hsd₂ p₂ hp₂
        exact rightInv_window_ne_of_rightExtChar_ne hno hR hlt hj₁ hj₂
          (by rw [hj1c, hj2c]; exact hcne) hweq.symm
      · intro j hj
        set c := rightExtChar S sentinel (j + (nodeLabel S sentinel u).length)
        have hc : c ∈ rightExts S sentinel (nodeLabel S sentinel u) :=
          Finset.mem_image.mpr ⟨j, hj, rfl⟩
        have he : mkRightEdge S sentinel u c ∈ rightEdgesFrom S sentinel u :=
          mem_rightEdgesFrom_iff.mpr ⟨hR.1, c, hc, rfl⟩
        obtain ⟨c', hc', heq, _, _, hcov, _⟩ := hchild _ he
        have hcc' : c' = c := by
          have h1 := mkRightEdge_spec hno hR.1 hc
          have h2 := mkRightEdge_spec hno hR.1 hc'
          have hl : (mkRightEdge S sentinel u c).label = (mkRightEdge S sentinel u c').label :=
            congrArg RightEdge.label heq
          have h0 : (mkRightEdge S sentinel u c).label[0]'h1.2.1 =
              (mkRightEdge S sentinel u c').label[0]'h2.2.1 := by simp only [hl]
          rw [h1.2.2.1, h2.2.2.1] at h0; exact h0.symm
        rw [List.map_flatMap, List.mem_flatMap]
        exact ⟨_, he, hcov j hj hcc'.symm⟩
      · rw [List.length_flatMap]
        obtain ⟨e, he⟩ := List.exists_mem_of_length_pos
          (by omega : 0 < (rightEdgesFrom S sentinel u).length)
        have h1 := (hchild e he).choose_spec.2.2.2.2.2.1
        have h2 : (childOut e).length ≤
            ((rightEdgesFrom S sentinel u).map (fun x => (childOut x).length)).sum :=
          list_le_sum_of_mem (List.mem_map_of_mem he)
        omega
      · rw [List.length_flatMap]
        have hsb := sum_work_bound (rightEdgesFrom S sentinel u) childRWork
          (fun e => (childOut e).length)
          (fun e he => (hchild e he).choose_spec.2.2.2.2.2.1)
          (fun e he => (hchild e he).choose_spec.2.2.2.2.2.2.1)
        rw [ite_eq_left hdeg2] at hsb
        dsimp only [childRWork] at hsb
        omega
      · rw [List.length_flatMap]
        have hsum_le : ∀ l : List (RightEdge (numNodes S sentinel)),
            (∀ e ∈ l, childLWork e ≤ 3 * (childOut e).length) →
            (l.map childLWork).sum ≤ 3 * (l.map (fun e => (childOut e).length)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a as ihl =>
            intro hall
            simp only [List.map_cons, List.sum_cons]
            have ha := hall a (by simp)
            have has := ihl (fun e he => hall e (List.mem_cons_of_mem _ he))
            omega
        exact hsum_le (rightEdgesFrom S sentinel u)
          (fun e he => (hchild e he).choose_spec.2.2.2.2.2.2.2)

/-- **End-to-end Algorithm 1 correctness**: from any verified internal CDAWG locus `(u, h)` of
`P` (`occursPos S P = (occursPos S (ℓ(u))).image (· + (|ℓ(u)| - h))`),
`rightOut S sentinel P.length lam (lam + 1) u h` solves `SolvesContextualPM` for
`(S ++ [sentinel], P, sentinel, lam)` with `out.length = occ` and total DFS work `≤ 6 * occ`. -/
theorem rightOut_solvesContextualPM {S P : List ℕ} {sentinel lam : ℕ}
    (hno : sentinel ∉ S) (hPpos : 0 < P.length) (hPno : sentinel ∉ P)
    {u : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P u h)
    (hocc_img : occursPos S P = (occursPos S (nodeLabel S sentinel u)).image
      (fun j => j + ((nodeLabel S sentinel u).length - h))) :
    let out := rightOut S sentinel P.length lam (lam + 1) u h
    SolvesContextualPM (S ++ [sentinel]) P sentinel lam out ∧
    out.length = occ (S ++ [sentinel]) P sentinel lam ∧
    rightWork S sentinel P.length lam (lam + 1) u h +
      totalLeftWork S sentinel P.length lam (lam + 1) u h ≤
        6 * occ (S ++ [sentinel]) P sentinel lam := by
  have hT := hasSentinel_append_sentinel hno
  obtain ⟨hsd, hnd, hcov, _, hrw, hlw⟩ :=
    rightOut_spec (lam := lam) hno (lam + 1) u h hR (by have := hR.2.1; omega)
  have hsol : SolvesContextualPM (S ++ [sentinel]) P sentinel lam
      (rightOut S sentinel P.length lam (lam + 1) u h) := by
    refine ⟨fun p hp => ?_, hnd, fun c hc => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hsd p hp
      rw [occursAt_body_iff hT hPpos hPno, body_append_sentinel_eq]
      exact hR.occursAt hj
    · obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨_, hp_occ⟩ := Finset.mem_filter.mp hp_filt
      rw [occursAt_body_iff hT hPpos hPno, body_append_sentinel_eq] at hp_occ
      have hp_mem : p ∈ occursPos S P := mem_occursPos.mpr hp_occ
      rw [hocc_img] at hp_mem
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp_mem
      exact hcov j hj
  have hlen := hsol.length_eq_occ hPpos
  exact ⟨hsol, hlen, by rw [← hlen]; omega⟩

/-- Empty-pattern-occurrence case: `out = []` solves `SolvesContextualPM` when
`occursPos S P = ∅`. -/
theorem solvesContextualPM_nil {S P : List ℕ} {sentinel lam : ℕ}
    (hno : sentinel ∉ S) (hPpos : 0 < P.length) (hPno : sentinel ∉ P)
    (hempty : occursPos S P = ∅) :
    SolvesContextualPM (S ++ [sentinel]) P sentinel lam [] ∧
    occ (S ++ [sentinel]) P sentinel lam = 0 := by
  have hT := hasSentinel_append_sentinel hno
  have hsol : SolvesContextualPM (S ++ [sentinel]) P sentinel lam [] := by
    refine ⟨fun _ h => by simp at h, by simp, fun c hc => ?_⟩
    obtain ⟨p, hp, _⟩ := Finset.mem_image.mp hc
    obtain ⟨_, hocc⟩ := Finset.mem_filter.mp hp
    rw [occursAt_body_iff hT hPpos hPno, body_append_sentinel_eq] at hocc
    have : p ∈ occursPos S P := mem_occursPos.mpr hocc
    rw [hempty] at this; simp at this
  exact ⟨hsol, hsol.length_eq_occ hPpos |>.symm⟩

/-- Singleton-occurrence case: `out = [p₀]` solves `SolvesContextualPM` when
`occursPos S P = {p₀}`. -/
theorem solvesContextualPM_singleton {S P : List ℕ} {sentinel lam p₀ : ℕ}
    (hno : sentinel ∉ S) (hPpos : 0 < P.length) (hPno : sentinel ∉ P)
    (hsing : occursPos S P = {p₀}) :
    SolvesContextualPM (S ++ [sentinel]) P sentinel lam [p₀] ∧
    occ (S ++ [sentinel]) P sentinel lam = 1 := by
  have hT := hasSentinel_append_sentinel hno
  have hsol : SolvesContextualPM (S ++ [sentinel]) P sentinel lam [p₀] := by
    refine ⟨fun p hp => ?_, by simp, fun c hc => ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp
      rw [occursAt_body_iff hT hPpos hPno, body_append_sentinel_eq]
      exact mem_occursPos.mp (by rw [hsing]; simp)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨_, hocc⟩ := Finset.mem_filter.mp hp
      rw [occursAt_body_iff hT hPpos hPno, body_append_sentinel_eq] at hocc
      have hp_eq : p = p₀ := by
        have : p ∈ occursPos S P := mem_occursPos.mpr hocc
        rw [hsing, Finset.mem_singleton] at this; exact this
      subst hp_eq; simp
  exact ⟨hsol, hsol.length_eq_occ hPpos |>.symm⟩

end Papers.arxiv_2606_31030.Contextual
