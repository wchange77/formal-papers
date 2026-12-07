module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Köppl, Gregory Kucherov, "Smallest
   suffixient set maintenance in near-real-time", arXiv:2604.27548,
   https://arxiv.org/abs/2604.27548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27548.Defs
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Compacted Suffix Trees, Weiner Links, and Weiner's Update Step

This module formalizes Section 3.1 of Köppl and Kucherov, *Smallest suffixient set maintenance in
near-real-time* (`arXiv:2604.27548`, `main.tex` lines 161–247, 341):
the compacted suffix tree `ST(w)` of a string `w` ending with a unique sentinel symbol `$`,
explicit vs. implicit loci, descending `x`-edges, hard and soft Weiner links (W-links),
Lemma 1 (`lem:SREreversed`), the stronger unique closest hard-link descendant theorem
(Kucherov–Nekrich 2017 Theorem 1 / Fischer–Gawrychowski Observation 15(c)), and the exact
structural and W-link characterization of one round of Weiner's algorithm (`w ↦ x :: w`).

## Main definitions

* `Papers.arxiv_2604_27548.HasUniqueSentinel`: unique terminal sentinel `$` at the end of `w`.
* `Papers.arxiv_2604_27548.IsSTNode`, `HasDescendingEdge`, `IsSTChild`, `IsClosestDescendant`:
  explicit nodes, descending edges, parent–child edges, and implicit-to-node locus projection in
  `ST(w)`.
* `Papers.arxiv_2604_27548.HasWLink`, `HasHardWLink`, `HasSoftWLink`, `IsWLinkTarget`:
  defined, hard, and soft Weiner links and their destination nodes.
* `Papers.arxiv_2604_27548.IsLowestWLinkAncestor`: lowest ancestor `α` of the full-string leaf
  `λ` having a defined `x`-link.

## Main results

* `exists_unique_isClosestDescendant` and `IsClosestDescendant.cons_infix_iff`:
  every substring has a unique closest descendant node in `ST(w)` with the exact same starting
  positions.
* `lem_SREreversed_i`, `lem_SREreversed_ii`, `lem_SREreversed_iii`: Lemma 1 (`lem:SREreversed`).
* `soft_wLink_unique_closest_hard_descendant`: stronger Lemma 1(iii) / Kucherov–Nekrich Theorem 1
  for soft W-link recovery.
* `weiner_step_isSTNode_iff`, `weiner_step_hasWLink_iff`, `weiner_step_split_hasWLink_iff`:
  exact node-set and W-link updates in a round of Weiner's algorithm.
-/

public section

namespace Papers.arxiv_2604_27548

universe u

variable {α : Type u}

private theorem prefix_eq_of_length_eq {a b : List α} (h : a <+: b) (hl : a.length = b.length) :
    a = b := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append] at hl
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

private theorem prefix_antisymm {a b : List α} (h1 : a <+: b) (h2 : b <+: a) : a = b :=
  prefix_eq_of_length_eq h1 (le_antisymm h1.length_le h2.length_le)

private theorem getLast_append_of_ne_nil' (l u : List α) (hne : u ≠ []) :
    (l ++ u).getLast (by simp [hne]) = u.getLast hne := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hne' : t ++ u ≠ [] := by simp [hne]
    simpa [List.getLast_cons hne'] using ih

/-! ## Strings ending with a unique sentinel symbol -/

/-- A string `w` ends with a unique sentinel symbol `sent` if its last character is `sent` and
`sent` does not appear anywhere earlier in `w`. -/
def HasUniqueSentinel (w : List α) (sent : α) : Prop :=
  w.getLast? = some sent ∧ sent ∉ w.dropLast

/-- Characterization of `HasUniqueSentinel w sent`. -/
theorem hasUniqueSentinel_iff {w : List α} {sent : α} :
    HasUniqueSentinel w sent ↔ w.getLast? = some sent ∧ sent ∉ w.dropLast :=
  Iff.rfl

/-- A string with a unique sentinel is nonempty. -/
theorem HasUniqueSentinel.ne_nil {w : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    w ≠ [] := by
  intro h
  have := hw.1
  simp [h] at this

/-- Decomposition `w = w.dropLast ++ [sent]` for a string with unique sentinel `sent`. -/
theorem HasUniqueSentinel.dropLast_append {w : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    w.dropLast ++ [sent] = w := by
  have hne : w ≠ [] := hw.ne_nil
  have hlast : w.getLast hne = sent := by
    have h1 := hw.1
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  rw [← hlast]
  exact List.dropLast_append_getLast hne

/-- The last character of `w` is `sent`. -/
theorem HasUniqueSentinel.getElem_last {w : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw.ne_nil) Nat.zero_lt_one) = sent := by
  have hne : w ≠ [] := hw.ne_nil
  have hlast : w.getLast hne = sent := by
    have h1 := hw.1
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  rw [← List.getLast_eq_getElem hne]
  exact hlast

/-- Every character strictly before the last index of `w` differs from `sent`. -/
theorem HasUniqueSentinel.getElem_ne_of_lt {w : List α} {sent : α} (hw : HasUniqueSentinel w sent)
    {i : ℕ} (hi : i < w.length - 1) :
    w[i]'(by omega) ≠ sent := by
  intro heq
  apply hw.2
  have hlen : i < w.dropLast.length := by
    rw [List.length_dropLast]
    exact hi
  have hmem : w.dropLast[i]'hlen ∈ w.dropLast := List.getElem_mem hlen
  have hget : w.dropLast[i]'hlen = w[i]'(by omega) := List.getElem_dropLast hlen
  rwa [hget, heq] at hmem

/-- Prepending any letter `x ≠ sent` preserves `HasUniqueSentinel`. -/
theorem HasUniqueSentinel.cons {w : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hx : x ≠ sent) : HasUniqueSentinel (x :: w) sent := by
  refine ⟨?_, ?_⟩
  · rw [List.getLast?_cons_of_ne_nil hw.ne_nil]
    exact hw.1
  · rw [List.dropLast_cons_of_ne_nil hw.ne_nil, List.mem_cons]
    push Not
    exact ⟨hx.symm, hw.2⟩

/-- Appending a fresh sentinel `sent ∉ w` satisfies `HasUniqueSentinel`. -/
theorem hasUniqueSentinel_append_singleton {w : List α} {sent : α} (hsent : sent ∉ w) :
    HasUniqueSentinel (w ++ [sent]) sent := by
  refine ⟨by simp, ?_⟩
  simpa [List.dropLast_concat] using hsent

/-- Any substring of `w` containing the unique sentinel `sent` must be a suffix of `w`. -/
theorem HasUniqueSentinel.suffix_of_sent_mem {w u : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) (hu : u <:+: w) (hmem : sent ∈ u) : u <:+ w := by
  obtain ⟨l, r, hlr⟩ := hu
  cases r with
  | nil =>
    rw [List.append_nil] at hlr
    exact ⟨l, hlr⟩
  | cons b r' =>
    exfalso
    apply hw.2
    have hdl : w.dropLast = l ++ u ++ (b :: r').dropLast := by
      rw [← hlr, List.dropLast_append_of_ne_nil (List.cons_ne_nil b r')]
    rw [hdl]
    exact List.mem_append_left _ (List.mem_append_right l hmem)

/-- Any occurrence of a nonempty suffix of `w` starts at `w.length - u.length`. -/
theorem HasUniqueSentinel.occursStartingAt_of_suffix {w u : List α} {sent : α} {i : ℕ}
    (hw : HasUniqueSentinel w sent) (hne : u ≠ []) (hsuf : u <:+ w)
    (hocc : OccursStartingAt u w i) : i = w.length - u.length := by
  have hsent_u : sent ∈ u := by
    have hlast : u.getLast hne = sent := by
      obtain ⟨l, hl⟩ := hsuf
      have h1 := getLast_append_of_ne_nil' l u hne
      have h2 : w.getLast hw.ne_nil = sent := by
        have h := hw.1
        rw [List.getLast?_eq_some_getLast hw.ne_nil] at h
        exact Option.some.inj h
      rw [← h1, ← h2]
      congr 1
    rw [← hlast]
    exact List.getLast_mem hne
  obtain ⟨hbound, r, hr⟩ := occursStartingAt_iff.mp hocc
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    have := congrArg List.length hr
    rw [List.length_drop] at this
    omega
  | cons b r' =>
    exfalso
    have hsplit : w = w.take i ++ u ++ (b :: r') := by
      rw [List.append_assoc, hr, List.take_append_drop]
    apply hw.2
    have hdl : w.dropLast = w.take i ++ u ++ (b :: r').dropLast := by
      conv_lhs => rw [hsplit]
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b r')]
    rw [hdl]
    exact List.mem_append_left _ (List.mem_append_right _ hsent_u)

/-- A nonempty suffix of `w` has no right extension `u ++ [x]` in `w`. -/
theorem HasUniqueSentinel.not_infix_append_of_suffix {w u : List α} {sent : α} {x : α}
    (hw : HasUniqueSentinel w sent) (hne : u ≠ []) (hsuf : u <:+ w) :
    ¬ (u ++ [x]) <:+: w := by
  intro hinf
  obtain ⟨i, hocc⟩ := exists_occursStartingAt_iff_infix.mpr hinf
  obtain ⟨hbound, hpref⟩ := occursStartingAt_iff.mp hocc
  simp only [List.length_append, List.length_singleton] at hbound
  have hocc_u : OccursStartingAt u w i :=
    occursStartingAt_iff.mpr ⟨by omega, (List.prefix_append u [x]).trans hpref⟩
  have hi := hw.occursStartingAt_of_suffix hne hsuf hocc_u
  have hle := hsuf.length_le
  omega

/-- No nonempty substring of `w` can be preceded by `sent` inside `w`. -/
theorem HasUniqueSentinel.not_infix_cons_sent {w u : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) (hne : u ≠ []) : ¬ (sent :: u) <:+: w := by
  intro hinf
  have hsuf : (sent :: u) <:+ w := hw.suffix_of_sent_mem hinf List.mem_cons_self
  obtain ⟨l, hl⟩ := hsuf
  apply hw.2
  have hdl : w.dropLast = l ++ (sent :: u).dropLast := by
    rw [← hl, List.dropLast_append_of_ne_nil (List.cons_ne_nil sent u)]
  rw [hdl, List.dropLast_cons_of_ne_nil hne]
  exact List.mem_append_right l List.mem_cons_self

/-- If `w.length ≥ 2`, the empty string `[]` is right-maximal in `w`. -/
theorem HasUniqueSentinel.isRightMaximal_nil {w : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) (hlen : 2 ≤ w.length) : IsRightMaximal w [] := by
  have h0 : w[0]'(by omega) ≠ sent := hw.getElem_ne_of_lt (by omega)
  refine isRightMaximal_iff.mpr ⟨w[0]'(by omega), sent, h0, ?_, ?_⟩
  · simp only [List.nil_append]
    apply exists_occursStartingAt_iff_infix.mp
    refine ⟨0, occursStartingAt_iff.mpr ⟨by simp only [List.length_singleton]; omega, ?_⟩⟩
    cases w with
    | nil => simp at hlen
    | cons a t => exact ⟨t, rfl⟩
  · simp only [List.nil_append]
    rw [← hw.dropLast_append]
    exact (List.suffix_append w.dropLast [sent]).isInfix

/-! ## Compacted suffix tree `ST(w)` -/

/-- A string `u` is an explicit node of the compacted suffix tree `ST(w)` iff `u` is the root
`[]`, an internal right-maximal substring, or a nonempty suffix (leaf) of `w`. -/
def IsSTNode (w u : List α) : Prop :=
  u = [] ∨ IsRightMaximal w u ∨ (u ≠ [] ∧ u <:+ w)

/-- Characterization of `IsSTNode w u`. -/
theorem isSTNode_iff {w u : List α} :
    IsSTNode w u ↔ u = [] ∨ IsRightMaximal w u ∨ (u ≠ [] ∧ u <:+ w) :=
  Iff.rfl

theorem isSTNode_nil (w : List α) : IsSTNode w [] :=
  Or.inl rfl

theorem isSTNode_of_isRightMaximal {w u : List α} (h : IsRightMaximal w u) : IsSTNode w u :=
  Or.inr (Or.inl h)

theorem isSTNode_of_suffix {w u : List α} (hne : u ≠ []) (hsuf : u <:+ w) : IsSTNode w u :=
  Or.inr (Or.inr ⟨hne, hsuf⟩)

/-- Every explicit node of `ST(w)` is a substring of `w`. -/
theorem IsSTNode.isInfix {w u : List α} (h : IsSTNode w u) : u <:+: w := by
  rcases h with rfl | hrm | ⟨_, hsuf⟩
  · exact List.nil_infix
  · exact hrm.isInfix
  · exact hsuf.isInfix

/-- A suffix-tree node `u` has a descending `x`-edge if `u ++ [x]` is a substring of `w`. -/
def HasDescendingEdge (w u : List α) (x : α) : Prop :=
  IsSTNode w u ∧ (u ++ [x]) <:+: w

/-- Characterization of `HasDescendingEdge w u x`. -/
theorem hasDescendingEdge_iff {w u : List α} {x : α} :
    HasDescendingEdge w u x ↔ IsSTNode w u ∧ (u ++ [x]) <:+: w :=
  Iff.rfl

/-- For `w.length ≥ 2`, every node of `ST(w)` having a descending edge is right-maximal. -/
theorem HasDescendingEdge.isRightMaximal {w u : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hlen : 2 ≤ w.length) (h : HasDescendingEdge w u x) :
    IsRightMaximal w u := by
  rcases h.1 with rfl | hrm | ⟨hne, hsuf⟩
  · exact hw.isRightMaximal_nil hlen
  · exact hrm
  · exact absurd h.2 (hw.not_infix_append_of_suffix hne hsuf)

/-- Node `v` is an immediate child of node `u` in `ST(w)`. -/
def IsSTChild (w u v : List α) : Prop :=
  IsSTNode w u ∧ IsSTNode w v ∧ u <+: v ∧ u ≠ v ∧
    ∀ t : List α, IsSTNode w t → u <+: t → t <+: v → t = u ∨ t = v

/-- Characterization of `IsSTChild w u v`. -/
theorem isSTChild_iff {w u v : List α} :
    IsSTChild w u v ↔
      IsSTNode w u ∧ IsSTNode w v ∧ u <+: v ∧ u ≠ v ∧
        ∀ t : List α, IsSTNode w t → u <+: t → t <+: v → t = u ∨ t = v :=
  Iff.rfl

/-- If `s` is a nonempty substring of `w` that is not an explicit node of `ST(w)`, then every
occurrence of `s` in `w` is immediately followed by the same unique letter `c`. -/
theorem exists_forced_next_of_not_isSTNode {w s : List α}
    (hinf : s <:+: w) (hnot : ¬ IsSTNode w s) :
    ∃ c : α, (s ++ [c]) <:+: w ∧
      ∀ i, OccursStartingAt s w i → OccursStartingAt (s ++ [c]) w i := by
  have hsne : s ≠ [] := fun h => hnot (h ▸ isSTNode_nil w)
  have hnot_rm : ¬ IsRightMaximal w s := fun h => hnot (isSTNode_of_isRightMaximal h)
  have hnot_suf : ¬ s <:+ w := fun h => hnot (isSTNode_of_suffix hsne h)
  have hlt_of_occ : ∀ i, OccursStartingAt s w i → i + s.length < w.length := by
    intro i hi
    obtain ⟨hbound, r, hr⟩ := occursStartingAt_iff.mp hi
    rcases Nat.lt_or_eq_of_le hbound with hlt | heq
    · exact hlt
    · exfalso
      apply hnot_suf
      have hrlen : r = [] := by
        have := congrArg List.length hr
        rw [List.length_append, List.length_drop] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hrlen, List.append_nil] at hr
      exact hr ▸ List.drop_suffix i w
  have hnext_occ : ∀ i (hi : OccursStartingAt s w i),
      OccursStartingAt (s ++ [w[i + s.length]'(hlt_of_occ i hi)]) w i := by
    intro i hi
    have hlt := hlt_of_occ i hi
    obtain ⟨_, r, hr⟩ := occursStartingAt_iff.mp hi
    cases r with
    | nil =>
      have := congrArg List.length hr
      rw [List.append_nil, List.length_drop] at this
      omega
    | cons b r' =>
      have hb : b = w[i + s.length]'hlt := by
        have h1 : (w.drop i)[s.length]'(by rw [List.length_drop]; omega) =
            w[i + s.length]'hlt := List.getElem_drop
        have h2 : (s ++ b :: r')[s.length]'(by simp) = b := by simp
        have h3 : w[i + s.length]'hlt = b := by simpa [hr, h1] using h2
        exact h3.symm
      subst hb
      exact occursStartingAt_iff.mpr
        ⟨by simp only [List.length_append, List.length_singleton]; omega,
         ⟨r', by simpa [List.append_assoc] using hr⟩⟩
  obtain ⟨i₀, hi₀⟩ := exists_occursStartingAt_iff_infix.mpr hinf
  let c : α := w[i₀ + s.length]'(hlt_of_occ i₀ hi₀)
  have hsc : (s ++ [c]) <:+: w :=
    exists_occursStartingAt_iff_infix.mp ⟨i₀, hnext_occ i₀ hi₀⟩
  have hocc_c : ∀ i, OccursStartingAt s w i → OccursStartingAt (s ++ [c]) w i := by
    intro i hi
    have heq : w[i + s.length]'(hlt_of_occ i hi) = c := by
      by_contra hne
      have hsd : (s ++ [w[i + s.length]'(hlt_of_occ i hi)]) <:+: w :=
        exists_occursStartingAt_iff_infix.mp ⟨i, hnext_occ i hi⟩
      exact hnot_rm (isRightMaximal_iff.mpr ⟨_, c, hne, hsd, hsc⟩)
    exact heq ▸ hnext_occ i hi
  exact ⟨c, hsc, hocc_c⟩

/-- `t` is the closest descendant explicit node of substring `s` in `ST(w)`: `t` is an explicit
node extending `s`, every explicit node extending `s` extends `t`, and `s` and `t` have the exact
same occurrence starting positions in `w`. -/
def IsClosestDescendant (w s t : List α) : Prop :=
  IsSTNode w t ∧ s <+: t ∧
    (∀ t' : List α, IsSTNode w t' → s <+: t' → t <+: t') ∧
    (∀ i : ℕ, OccursStartingAt s w i ↔ OccursStartingAt t w i)

/-- Characterization of `IsClosestDescendant w s t`. -/
theorem isClosestDescendant_iff {w s t : List α} :
    IsClosestDescendant w s t ↔
      IsSTNode w t ∧ s <+: t ∧
        (∀ t' : List α, IsSTNode w t' → s <+: t' → t <+: t') ∧
        (∀ i : ℕ, OccursStartingAt s w i ↔ OccursStartingAt t w i) :=
  Iff.rfl

/-- If `s` is already an explicit node of `ST(w)`, its closest descendant node is `s` itself. -/
theorem isClosestDescendant_self {w s : List α} (h : IsSTNode w s) :
    IsClosestDescendant w s s :=
  ⟨h, List.prefix_refl s, fun _ _ hs => hs, fun _ => Iff.rfl⟩

/-- Uniqueness of the closest descendant node. -/
theorem IsClosestDescendant.unique {w s t₁ t₂ : List α}
    (h₁ : IsClosestDescendant w s t₁) (h₂ : IsClosestDescendant w s t₂) : t₁ = t₂ :=
  prefix_antisymm (h₁.2.2.1 t₂ h₂.1 h₂.2.1) (h₂.2.2.1 t₁ h₁.1 h₁.2.1)

/-- Every substring `s` of `w` has a unique closest descendant explicit node `t` in `ST(w)`
sharing all occurrence starting positions with `s`. -/
theorem exists_unique_isClosestDescendant {w s : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) (hinf : s <:+: w) :
    ∃! t : List α, IsClosestDescendant w s t := by
  classical
  suffices hex : ∀ k s, w.length - s.length ≤ k → s <:+: w →
      ∃ t, IsClosestDescendant w s t by
    obtain ⟨t, ht⟩ := hex (w.length - s.length) s le_rfl hinf
    exact ⟨t, ht, fun t' ht' => ht'.unique ht⟩
  intro k
  induction k with
  | zero =>
    intro s hle hs
    have hlen : s.length = w.length := le_antisymm hs.length_le (by omega)
    have hsw : s = w := by
      obtain ⟨l, r, hlr⟩ := hs
      have := congrArg List.length hlr
      simp only [List.length_append] at this
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      simpa [hl, hr] using hlr
    subst s
    exact ⟨w, isClosestDescendant_self (isSTNode_of_suffix hw.ne_nil (List.suffix_refl w))⟩
  | succ k ih =>
    intro s hle hs
    by_cases hnode : IsSTNode w s
    · exact ⟨s, isClosestDescendant_self hnode⟩
    · obtain ⟨c, hsc_inf, hocc_c⟩ := exists_forced_next_of_not_isSTNode hs hnode
      have hsub : w.length - (s ++ [c]).length ≤ k := by
        have hlen := hsc_inf.length_le
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        omega
      obtain ⟨t, ht_node, ht_pref, ht_min, ht_occ⟩ := ih (s ++ [c]) hsub hsc_inf
      refine ⟨t, ht_node, (List.prefix_append s [c]).trans ht_pref, ?_, ?_⟩
      · intro t' ht'_node hst'
        apply ht_min t' ht'_node
        obtain ⟨i, hi⟩ := exists_occursStartingAt_iff_infix.mpr ht'_node.isInfix
        obtain ⟨hi_bound, hi_pref⟩ := occursStartingAt_iff.mp hi
        have hi_s : OccursStartingAt s w i :=
          occursStartingAt_iff.mpr ⟨by have := hst'.length_le; omega, hst'.trans hi_pref⟩
        have hi_sc_pref := (occursStartingAt_iff.mp (hocc_c i hi_s)).2
        rcases List.prefix_or_prefix_of_prefix hi_sc_pref hi_pref with h1 | h2
        · exact h1
        · have hlt : s.length < t'.length := by
            rcases Nat.lt_or_eq_of_le hst'.length_le with h | h
            · exact h
            · exact absurd (prefix_eq_of_length_eq hst' h ▸ ht'_node) hnode
          have hle2 := h2.length_le
          simp only [List.length_append, List.length_singleton] at hle2
          have heq_len : t'.length = (s ++ [c]).length := by
            simp only [List.length_append, List.length_singleton]
            omega
          exact (prefix_eq_of_length_eq h2 heq_len) ▸ List.prefix_refl t'
      · intro i
        constructor
        · intro hi
          exact (ht_occ i).mp (hocc_c i hi)
        · intro hi
          obtain ⟨h1b, h1p⟩ := occursStartingAt_iff.mp ((ht_occ i).mpr hi)
          simp only [List.length_append, List.length_singleton] at h1b
          exact occursStartingAt_iff.mpr ⟨by omega, (List.prefix_append s [c]).trans h1p⟩

/-- If `IsClosestDescendant w s t`, then `s` and `t` have the exact same preceding letters in
`w`. -/
theorem IsClosestDescendant.cons_infix_iff {w s t : List α} {c : α}
    (h : IsClosestDescendant w s t) : (c :: s) <:+: w ↔ (c :: t) <:+: w := by
  constructor
  · intro hcs
    obtain ⟨i, hi⟩ := exists_occursStartingAt_iff_infix.mpr hcs
    obtain ⟨hbound, r, hr⟩ := occursStartingAt_iff.mp hi
    have hdrop : w.drop (i + 1) = (w.drop i).tail := by
      rw [← List.drop_one, List.drop_drop, Nat.add_comm]
    have hi_s : OccursStartingAt s w (i + 1) := by
      refine occursStartingAt_iff.mpr ⟨by simp only [List.length_cons] at hbound; omega, ⟨r, ?_⟩⟩
      rw [hdrop, ← hr]
      rfl
    obtain ⟨htb, r', hr'⟩ := occursStartingAt_iff.mp ((h.2.2.2 (i + 1)).mp hi_s)
    apply exists_occursStartingAt_iff_infix.mp
    refine ⟨i, occursStartingAt_iff.mpr ⟨by simp only [List.length_cons]; omega, ?_⟩⟩
    have hhead : w.drop i = c :: w.drop (i + 1) := by
      have h1 : w.drop i = c :: (s ++ r) := by simpa using hr.symm
      rw [hdrop, h1]
      rfl
    rw [hhead, ← hr']
    exact ⟨r', rfl⟩
  · intro hct
    obtain ⟨r, rfl⟩ := h.2.1
    have hsub : (c :: s) <:+: (c :: (s ++ r)) := by
      change (c :: s) <:+: ((c :: s) ++ r)
      exact (List.prefix_append (c :: s) r).isInfix
    exact hsub.trans hct

/-- The closest descendant of `u ++ [x]` from an explicit node `u` is a child of `u` in `ST(w)`. -/
theorem IsClosestDescendant.isSTChild_of_append {w u v : List α} {x : α}
    (hu : IsSTNode w u) (hcd : IsClosestDescendant w (u ++ [x]) v) : IsSTChild w u v := by
  refine ⟨hu, hcd.1, (List.prefix_append u [x]).trans hcd.2.1, ?_, ?_⟩
  · intro heq
    have := hcd.2.1.length_le
    simp only [List.length_append, List.length_singleton, ← heq] at this
    omega
  · intro t ht hut htv
    by_cases heq : t = u
    · exact Or.inl heq
    · right
      have hux_t : (u ++ [x]) <+: t := by
        obtain ⟨r, hr⟩ := hut
        cases r with
        | nil => exact absurd (by simpa using hr.symm) heq
        | cons b r' =>
          have hbt : (u ++ [b]) <+: v := by
            have h1 : (u ++ [b]) <+: (u ++ b :: r') := ⟨r', by simp [List.append_assoc]⟩
            exact (hr ▸ h1).trans htv
          have hbx : b = x := by
            obtain ⟨r₁, hr₁⟩ := hbt
            obtain ⟨r₂, hr₂⟩ := hcd.2.1
            have h12 : u ++ ([b] ++ r₁) = u ++ ([x] ++ r₂) := by
              rw [← List.append_assoc, ← List.append_assoc, hr₁, hr₂]
            exact (List.cons.inj (List.append_cancel_left h12)).1
          subst hbx
          exact ⟨r', by simpa [List.append_assoc] using hr⟩
      exact prefix_antisymm htv (hcd.2.2.1 t ht hux_t)

/-- Conversely, every child `v` of `u` is the closest descendant of `u ++ [x]` where `x` is the
first character of the edge label `v.drop u.length`. -/
theorem IsSTChild.exists_edge_char {w u v : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) (hchild : IsSTChild w u v) :
    ∃ x : α, (u ++ [x]) <+: v ∧ IsClosestDescendant w (u ++ [x]) v := by
  obtain ⟨hu, hv, huv, hne, hmin⟩ := hchild
  obtain ⟨r, hr⟩ := huv
  cases r with
  | nil => exact absurd (by simpa using hr) hne
  | cons x r' =>
    have hux_v : (u ++ [x]) <+: v := ⟨r', by simpa [List.append_assoc] using hr⟩
    have hux_inf : (u ++ [x]) <:+: w := hux_v.isInfix.trans hv.isInfix
    obtain ⟨t, ht, _⟩ := exists_unique_isClosestDescendant hw hux_inf
    have htv : t <+: v := ht.2.2.1 v hv hux_v
    have hut : u <+: t := (List.prefix_append u [x]).trans ht.2.1
    rcases hmin t ht.1 hut htv with rfl | rfl
    · have := ht.2.1.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    · exact ⟨x, hux_v, ht⟩

/-- Every nonempty explicit node `v` of `ST(w)` has a unique immediate parent `u`. -/
theorem exists_unique_stParent {w v : List α} (hv : IsSTNode w v) (hne : v ≠ []) :
    ∃! u : List α, IsSTChild w u v := by
  classical
  suffices hex : ∀ k, (∃ u, IsSTNode w u ∧ u <+: v ∧ u ≠ v ∧ v.length - u.length ≤ k) →
      ∃ u, IsSTChild w u v by
    obtain ⟨u, hu⟩ := hex v.length ⟨[], isSTNode_nil w, List.nil_prefix, hne.symm, by simp⟩
    refine ⟨u, hu, fun u' hu' => ?_⟩
    rcases List.prefix_or_prefix_of_prefix hu.2.2.1 hu'.2.2.1 with h1 | h2
    · rcases hu.2.2.2.2 u' hu'.1 h1 hu'.2.2.1 with h | h
      · exact h
      · exact absurd h hu'.2.2.2.1
    · rcases hu'.2.2.2.2 u hu.1 h2 hu.2.2.1 with h | h
      · exact h.symm
      · exact absurd h hu.2.2.2.1
  intro k
  induction k with
  | zero =>
    rintro ⟨u, _, huv, hne', hle⟩
    have heq := prefix_eq_of_length_eq huv (le_antisymm huv.length_le (by omega))
    exact absurd heq hne'
  | succ k ih =>
    rintro ⟨u, hu, huv, hne', hle⟩
    by_cases hchild : ∀ t, IsSTNode w t → u <+: t → t <+: v → t = u ∨ t = v
    · exact ⟨u, hu, hv, huv, hne', hchild⟩
    · push Not at hchild
      obtain ⟨t, ht, hut, htv, htu, htv_ne⟩ := hchild
      have hlt : u.length < t.length := by
        rcases Nat.lt_or_eq_of_le hut.length_le with h | h
        · exact h
        · exact absurd (prefix_eq_of_length_eq hut h).symm htu
      exact ih ⟨t, ht, htv, htv_ne, by omega⟩

/-! ## Weiner links (W-links) and Lemma 1 (`lem:SREreversed`) -/

/-- Node `u` of `ST(w)` has a defined `x`-link (W-link by `x`) if `x :: u` is a substring of `w`. -/
def HasWLink (w u : List α) (x : α) : Prop :=
  IsSTNode w u ∧ (x :: u) <:+: w

/-- Node `u` of `ST(w)` has a *hard* `x`-link if `x :: u` is itself an explicit node of `ST(w)`. -/
def HasHardWLink (w u : List α) (x : α) : Prop :=
  IsSTNode w u ∧ IsSTNode w (x :: u)

/-- Node `u` of `ST(w)` has a *soft* `x`-link if it has a defined `x`-link that is not hard. -/
def HasSoftWLink (w u : List α) (x : α) : Prop :=
  HasWLink w u x ∧ ¬ IsSTNode w (x :: u)

/-- `t` is the destination `W_x(u)` of the `x`-link from `u`: `x :: u` if hard, or the closest
descendant node of `x :: u` if soft. -/
def IsWLinkTarget (w u : List α) (x : α) (t : List α) : Prop :=
  HasWLink w u x ∧ IsClosestDescendant w (x :: u) t

theorem hasWLink_iff {w u : List α} {x : α} :
    HasWLink w u x ↔ IsSTNode w u ∧ (x :: u) <:+: w :=
  Iff.rfl

theorem hasHardWLink_iff {w u : List α} {x : α} :
    HasHardWLink w u x ↔ IsSTNode w u ∧ IsSTNode w (x :: u) :=
  Iff.rfl

theorem hasSoftWLink_iff {w u : List α} {x : α} :
    HasSoftWLink w u x ↔ HasWLink w u x ∧ ¬ IsSTNode w (x :: u) :=
  Iff.rfl

theorem isWLinkTarget_iff {w u : List α} {x : α} {t : List α} :
    IsWLinkTarget w u x t ↔ HasWLink w u x ∧ IsClosestDescendant w (x :: u) t :=
  Iff.rfl

theorem HasHardWLink.hasWLink {w u : List α} {x : α} (h : HasHardWLink w u x) :
    HasWLink w u x :=
  ⟨h.1, h.2.isInfix⟩

theorem HasHardWLink.isWLinkTarget {w u : List α} {x : α} (h : HasHardWLink w u x) :
    IsWLinkTarget w u x (x :: u) :=
  ⟨h.hasWLink, isClosestDescendant_self h.2⟩

/-- **Lemma 1(i)** (`lem:SREreversed`, `case:SREreversed1`, `main.tex` line 185):
Every node of `ST(w)` has at least one defined W-link except for the leaf labeled `w`. -/
theorem lem_SREreversed_i {w u : List α} {sent : α} (hw : HasUniqueSentinel w sent)
    (hu : IsSTNode w u) : (∃ x : α, HasWLink w u x) ↔ u ≠ w := by
  constructor
  · rintro ⟨x, _, hxu⟩ rfl
    have := hxu.length_le
    simp only [List.length_cons] at this
    omega
  · intro hne
    rcases hu with rfl | hrm | ⟨hune, hsuf⟩
    · refine ⟨sent, isSTNode_nil w, ?_⟩
      rw [← hw.dropLast_append]
      exact (List.suffix_append w.dropLast [sent]).isInfix
    · obtain ⟨a, b, hab, hua, hub⟩ := isRightMaximal_iff.mp hrm
      obtain ⟨i, hi⟩ := exists_occursStartingAt_iff_infix.mpr hua
      obtain ⟨j, hj⟩ := exists_occursStartingAt_iff_infix.mpr hub
      obtain ⟨hi_b, ra, hra⟩ := occursStartingAt_iff.mp hi
      obtain ⟨hj_b, rb, hrb⟩ := occursStartingAt_iff.mp hj
      have hij : i ≠ j := by
        intro heq
        subst heq
        have h12 : u ++ ([a] ++ ra) = u ++ ([b] ++ rb) := by
          rw [← List.append_assoc, ← List.append_assoc, hra, hrb]
        exact hab (List.cons.inj (List.append_cancel_left h12)).1
      have hpos : 0 < i ∨ 0 < j := by omega
      have hex_pos : ∃ k, 0 < k ∧ OccursStartingAt u w k := by
        rcases hpos with hi_pos | hj_pos
        · simp only [List.length_append, List.length_singleton] at hi_b
          exact ⟨i, hi_pos,
            occursStartingAt_iff.mpr ⟨by omega, (List.prefix_append u [a]).trans ⟨ra, hra⟩⟩⟩
        · simp only [List.length_append, List.length_singleton] at hj_b
          exact ⟨j, hj_pos,
            occursStartingAt_iff.mpr ⟨by omega, (List.prefix_append u [b]).trans ⟨rb, hrb⟩⟩⟩
      obtain ⟨k, hk_pos, hk_occ⟩ := hex_pos
      obtain ⟨hk_b, r, hr⟩ := occursStartingAt_iff.mp hk_occ
      have hk_lt : k - 1 < w.length := by omega
      refine ⟨w[k - 1]'hk_lt, isSTNode_of_isRightMaximal hrm, ?_⟩
      apply exists_occursStartingAt_iff_infix.mp
      refine ⟨k - 1, occursStartingAt_iff.mpr ⟨by simp only [List.length_cons]; omega, ⟨r, ?_⟩⟩⟩
      have hdrop : w.drop (k - 1) = w[k - 1]'hk_lt :: w.drop k := by
        have h1 := List.cons_getElem_drop_succ (l := w) (n := k - 1) (h := hk_lt)
        have h2 : k - 1 + 1 = k := by omega
        rw [h2] at h1
        exact h1.symm
      rw [hdrop, ← hr]
      rfl
    · obtain ⟨p, hp⟩ := hsuf
      have hpne : p ≠ [] := by
        intro hp0
        rw [hp0, List.nil_append] at hp
        exact hne hp
      refine ⟨p.getLast hpne, isSTNode_of_suffix hune ⟨p, hp⟩, ?_⟩
      have hlast := List.dropLast_append_getLast hpne
      refine ⟨p.dropLast, [], ?_⟩
      rw [List.append_nil, ← List.singleton_append, ← List.append_assoc, hlast, hp]

/-- Non-sentinel refinement of Lemma 1(i): when `w.length ≥ 2`, every node of `ST(w)` other than
the leaf `w` has a defined W-link by a letter `x ≠ sent`. -/
theorem lem_SREreversed_i_ne_sent {w u : List α} {sent : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hu : IsSTNode w u) :
    (∃ x : α, x ≠ sent ∧ HasWLink w u x) ↔ u ≠ w := by
  constructor
  · rintro ⟨x, _, hwx⟩
    exact (lem_SREreversed_i hw hu).mp ⟨x, hwx⟩
  · intro hne
    by_cases hu0 : u = []
    · subst hu0
      have h0ne : w[0]'(by omega) ≠ sent := hw.getElem_ne_of_lt (by omega)
      refine ⟨w[0]'(by omega), h0ne, isSTNode_nil w, ?_⟩
      apply exists_occursStartingAt_iff_infix.mp
      refine ⟨0, occursStartingAt_iff.mpr ⟨by simp only [List.length_singleton]; omega, ?_⟩⟩
      cases w with
      | nil => simp at hlen
      | cons a t => exact ⟨t, rfl⟩
    · obtain ⟨x, hx⟩ := (lem_SREreversed_i hw hu).mpr hne
      have hxne : x ≠ sent := by
        rintro rfl
        exact hw.not_infix_cons_sent hu0 hx.2
      exact ⟨x, hxne, hx⟩

/-- **Lemma 1(ii)** (`lem:SREreversed`, `case:SREreversed2`, `main.tex` line 186):
W-links satisfy the fringe property — if an `x`-link is defined for node `v`, it is defined for
every ancestor `u` of `v`. -/
theorem lem_SREreversed_ii {w u v : List α} {x : α} (hv : HasWLink w v x)
    (hu : IsSTNode w u) (huv : u <+: v) : HasWLink w u x := by
  refine ⟨hu, ?_⟩
  obtain ⟨r, rfl⟩ := huv
  have hsub : (x :: u) <:+: (x :: (u ++ r)) := by
    change (x :: u) <:+: ((x :: u) ++ r)
    exact (List.prefix_append (x :: u) r).isInfix
  exact hsub.trans hv.2

/-- **Stronger Lemma 1(iii) / Kucherov–Nekrich Theorem 1 / Fischer–Gawrychowski Obs. 15(c)**
(`main.tex` line 341): if `u` has a soft `x`-link with destination `t = W_x(u)`, then `t = x :: v`
where `v` is the unique closest (in fact ancestor-minimal) proper descendant node of `u` with a
hard `x`-link, and `W_x(v) = t`. -/
theorem soft_wLink_unique_closest_hard_descendant {w u t : List α} {x : α}
    (hsoft : HasSoftWLink w u x) (ht : IsWLinkTarget w u x t) :
    ∃ v : List α, t = x :: v ∧ IsSTNode w v ∧ u <+: v ∧ u ≠ v ∧
      HasHardWLink w v x ∧ IsWLinkTarget w v x t ∧
      ∀ v' : List α, u <+: v' → HasHardWLink w v' x → v <+: v' := by
  obtain ⟨r, hr⟩ := ht.2.2.1
  have htx : t = x :: (u ++ r) := by
    simpa [List.cons_append] using hr.symm
  let v := u ++ r
  have hv_node : IsSTNode w v := by
    have ht_node : IsSTNode w (x :: v) := htx ▸ ht.2.1
    rcases ht_node with hnil | hrm | ⟨_, hsuf⟩
    · exact absurd hnil (List.cons_ne_nil x v)
    · exact isSTNode_of_isRightMaximal (hrm.of_suffix (List.suffix_cons x v))
    · have hvne : v ≠ [] := by
        intro hv0
        have hr0 : r = [] := by
          have := congrArg List.length hv0
          simp only [v, List.length_append, List.length_nil] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        have htx' : t = x :: u := by simp [htx, hr0]
        exact hsoft.2 (htx' ▸ ht.2.1)
      exact isSTNode_of_suffix hvne ((List.suffix_cons x v).trans hsuf)
  have huv : u <+: v := List.prefix_append u r
  have hne : u ≠ v := by
    intro heq
    have htx' : t = x :: u := htx.trans (congrArg (x :: ·) heq.symm)
    exact hsoft.2 (htx' ▸ ht.2.1)
  have hhard : HasHardWLink w v x := ⟨hv_node, htx ▸ ht.2.1⟩
  refine ⟨v, htx, hv_node, huv, hne, hhard, htx ▸ hhard.isWLinkTarget, ?_⟩
  intro v' huv' hv'_hard
  have hxv'_pref : (x :: u) <+: (x :: v') := List.cons_prefix_cons.mpr ⟨rfl, huv'⟩
  have ht_xv' : t <+: (x :: v') := ht.2.2.2.1 (x :: v') hv'_hard.2 hxv'_pref
  rw [htx] at ht_xv'
  exact (List.cons_prefix_cons.mp ht_xv').2

/-- **Lemma 1(iii)** (`lem:SREreversed`, `case:SREreversed3`, `main.tex` line 187):
If node `u` has a defined soft `x`-link, then there exists a proper descendant node `v` of `u`
with a defined hard `x`-link. -/
theorem lem_SREreversed_iii {w u : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hsoft : HasSoftWLink w u x) :
    ∃ v : List α, IsSTNode w v ∧ u <+: v ∧ u ≠ v ∧ HasHardWLink w v x := by
  obtain ⟨t, ht, _⟩ := exists_unique_isClosestDescendant hw hsoft.1.2
  obtain ⟨v, _, hv_node, huv, hne, hhard, _, _⟩ :=
    soft_wLink_unique_closest_hard_descendant hsoft ⟨hsoft.1, ht⟩
  exact ⟨v, hv_node, huv, hne, hhard⟩

/-! ## Weiner's update round (`w ↦ x :: w`) -/

/-- `a` is the lowest ancestor of the full-string leaf `w` having a defined `x`-link in `ST(w)`. -/
def IsLowestWLinkAncestor (w : List α) (x : α) (a : List α) : Prop :=
  IsSTNode w a ∧ a <+: w ∧ HasWLink w a x ∧
    ∀ b : List α, IsSTNode w b → b <+: w → HasWLink w b x → b <+: a

/-- Characterization of `IsLowestWLinkAncestor w x a`. -/
theorem isLowestWLinkAncestor_iff {w : List α} {x : α} {a : List α} :
    IsLowestWLinkAncestor w x a ↔
      IsSTNode w a ∧ a <+: w ∧ HasWLink w a x ∧
        ∀ b : List α, IsSTNode w b → b <+: w → HasWLink w b x → b <+: a :=
  Iff.rfl

/-- Whenever `x ∈ w`, there exists a unique lowest ancestor `a` of `w` with an `x`-link. -/
theorem exists_unique_isLowestWLinkAncestor {w : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ∈ w) :
    ∃! a : List α, IsLowestWLinkAncestor w x a := by
  classical
  have hnil : HasWLink w [] x := by
    refine ⟨isSTNode_nil w, ?_⟩
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
    exact ⟨l, r, by simp⟩
  suffices hex : ∀ k, (∃ a, IsSTNode w a ∧ a <+: w ∧ HasWLink w a x ∧ w.length - a.length ≤ k) →
      ∃ a, IsLowestWLinkAncestor w x a by
    obtain ⟨a, ha⟩ := hex w.length ⟨[], isSTNode_nil w, List.nil_prefix, hnil, by simp⟩
    refine ⟨a, ha, fun a' ha' => ?_⟩
    exact prefix_antisymm (ha.2.2.2 a' ha'.1 ha'.2.1 ha'.2.2.1)
      (ha'.2.2.2 a ha.1 ha.2.1 ha.2.2.1)
  intro k
  induction k with
  | zero =>
    rintro ⟨a, _, haw, hax, hle⟩
    have haw_eq : a = w := prefix_eq_of_length_eq haw (le_antisymm haw.length_le (by omega))
    exact absurd haw_eq ((lem_SREreversed_i hw hax.1).mp ⟨x, hax⟩)
  | succ k ih =>
    rintro ⟨a, ha, haw, hax, hle⟩
    by_cases hmax : ∀ b, IsSTNode w b → b <+: w → HasWLink w b x → b <+: a
    · exact ⟨a, ha, haw, hax, hmax⟩
    · push Not at hmax
      obtain ⟨b, hb, hbw, hbx, hnot⟩ := hmax
      have hab : a <+: b := by
        rcases List.prefix_or_prefix_of_prefix haw hbw with h | h
        · exact h
        · exact absurd h hnot
      have hlt : a.length < b.length := by
        rcases Nat.lt_or_eq_of_le hab.length_le with h | h
        · exact h
        · exact absurd (prefix_eq_of_length_eq hab h ▸ List.prefix_refl a) hnot
      exact ih ⟨b, hb, hbw, hbx, by omega⟩

/-- The lowest `x`-link ancestor `a` of `w` is a proper prefix of `w`, and `a` is the longest
prefix of `w` (explicit or implicit) such that `x :: a` occurs in `w`. -/
theorem IsLowestWLinkAncestor.longest_prefix {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (ha : IsLowestWLinkAncestor w x a) :
    a.length < w.length ∧
      ∀ p : List α, p <+: w → (x :: p) <:+: w → p <+: a := by
  have hne : a ≠ w := (lem_SREreversed_i hw ha.1).mp ⟨x, ha.2.2.1⟩
  have hlt : a.length < w.length := by
    rcases Nat.lt_or_eq_of_le ha.2.1.length_le with h | h
    · exact h
    · exact absurd (prefix_eq_of_length_eq ha.2.1 h) hne
  refine ⟨hlt, fun p hpw hxp => ?_⟩
  obtain ⟨t, ht, _⟩ := exists_unique_isClosestDescendant hw hpw.isInfix
  have htw : t <+: w := ht.2.2.1 w (isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)) hpw
  have hxt : (x :: t) <:+: w := ht.cons_infix_iff.mp hxp
  have hta : t <+: a := ha.2.2.2 t ht.1 htw ⟨ht.1, hxt⟩
  exact ht.2.1.trans hta

/-- Let `y` be the character of `w` immediately following `a`. Then `x :: (a ++ [y])` is not a
substring of `w`. -/
theorem IsLowestWLinkAncestor.not_infix_next {w a : List α} {sent x y : α}
    (hw : HasUniqueSentinel w sent) (ha : IsLowestWLinkAncestor w x a)
    (hay : (a ++ [y]) <+: w) : ¬ (x :: (a ++ [y])) <:+: w := by
  intro hinf
  have hpa := (ha.longest_prefix hw).2 (a ++ [y]) hay hinf
  have := hpa.length_le
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- Every occurrence of `x :: a` in `w` (for `x ≠ sent`) is followed by some letter in `w`
(it cannot be a suffix of `w`). -/
theorem IsLowestWLinkAncestor.not_suffix_cons {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    ¬ (x :: a) <:+ w := by
  intro hsuf
  have hlt := (ha.longest_prefix hw).1
  have hsent_xa : sent ∈ x :: a := by
    have hlast : (x :: a).getLast (List.cons_ne_nil x a) = sent := by
      obtain ⟨l, hl⟩ := hsuf
      have h1 := getLast_append_of_ne_nil' l (x :: a) (List.cons_ne_nil x a)
      have h2 : w.getLast hw.ne_nil = sent := by
        have h := hw.1
        rw [List.getLast?_eq_some_getLast hw.ne_nil] at h
        exact Option.some.inj h
      rw [← h1, ← h2]
      congr 1
    rw [← hlast]
    exact List.getLast_mem (List.cons_ne_nil x a)
  rcases List.mem_cons.mp hsent_xa with rfl | hsa
  · exact hx rfl
  · have hdl : a <+: w.dropLast := by
      obtain ⟨r, hr⟩ := ha.2.1
      have hrne : r ≠ [] := by
        intro hr0
        rw [hr0, List.append_nil] at hr
        have := congrArg List.length hr
        omega
      rw [← hr, List.dropLast_append_of_ne_nil hrne]
      exact List.prefix_append a r.dropLast
    exact hw.2 (hdl.subset hsa)

/-- An infix of `x :: w` is either an infix of `w` or a prefix of `x :: w`. -/
theorem infix_cons_iff {x : α} {u w : List α} :
    u <:+: (x :: w) ↔ u <:+: w ∨ u <+: (x :: w) := by
  constructor
  · rintro ⟨l, r, hlr⟩
    cases l with
    | nil => exact Or.inr ⟨r, by simpa using hlr⟩
    | cons a l' =>
      simp only [List.cons_append] at hlr
      exact Or.inl ⟨l', r, (List.cons.inj hlr).2⟩
  · rintro (h | h)
    · exact h.trans (List.suffix_cons x w).isInfix
    · exact h.isInfix

/-- `x :: a` is followed by at least one letter in `w` when `x ≠ sent`. -/
theorem IsLowestWLinkAncestor.exists_right_ext_in_w {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    ∃ z : α, ((x :: a) ++ [z]) <:+: w := by
  obtain ⟨i, hi⟩ := exists_occursStartingAt_iff_infix.mpr ha.2.2.1.2
  obtain ⟨hbound, r, hr⟩ := occursStartingAt_iff.mp hi
  have hlt : i + (x :: a).length < w.length := by
    rcases Nat.lt_or_eq_of_le hbound with h | h
    · exact h
    · exfalso
      apply ha.not_suffix_cons hw hx
      have hr0 : r = [] := by
        have := congrArg List.length hr
        rw [List.length_append, List.length_drop] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hr0, List.append_nil] at hr
      exact hr ▸ List.drop_suffix i w
  cases r with
  | nil =>
    have := congrArg List.length hr
    rw [List.append_nil, List.length_drop] at this
    omega
  | cons z r' =>
    refine ⟨z, exists_occursStartingAt_iff_infix.mp ⟨i, occursStartingAt_iff.mpr ?_⟩⟩
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ⟨r', ?_⟩⟩
    simpa [List.append_assoc] using hr

/-- Exact characterization of right-maximal substrings after one Weiner step (`w ↦ x :: w`)
when `x ∈ w` and `a` is the lowest `x`-link ancestor of `w`. -/
theorem weiner_step_isRightMaximal_iff {w a u : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    IsRightMaximal (x :: w) u ↔ IsRightMaximal w u ∨ u = x :: a := by
  have hlt := (ha.longest_prefix hw).1
  let y := w[a.length]'hlt
  have hay : (a ++ [y]) <+: w := by
    obtain ⟨r, hr⟩ := ha.2.1
    cases r with
    | nil =>
      have := congrArg List.length hr
      rw [List.append_nil] at this
      omega
    | cons b r' =>
      have hb : b = y := by
        have h1 : (a ++ b :: r')[a.length]'(by simp) = b := by simp
        have h2 : w[a.length]'hlt = b := by simpa [hr] using h1
        exact h2.symm
      subst hb
      exact ⟨r', by simpa [List.append_assoc] using hr⟩
  have hxay_pref : ((x :: a) ++ [y]) <+: (x :: w) := by
    have h1 : (x :: (a ++ [y])) <+: (x :: w) := List.cons_prefix_cons.mpr ⟨rfl, hay⟩
    simpa [List.cons_append] using h1
  have hxay_not_w : ¬ ((x :: a) ++ [y]) <:+: w := by
    simpa [List.cons_append] using ha.not_infix_next hw hay
  constructor
  · intro hrm
    obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := isRightMaximal_iff.mp hrm
    have hnotboth : ¬ ((u ++ [c₁]) <+: (x :: w) ∧ (u ++ [c₂]) <+: (x :: w)) := by
      rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
      have h12 : u ++ ([c₁] ++ r₁) = u ++ ([c₂] ++ r₂) := by
        rw [← List.append_assoc, ← List.append_assoc, hr₁, hr₂]
      exact hne (List.cons.inj (List.append_cancel_left h12)).1
    have hpref_case : ∀ c d, c ≠ d → (u ++ [c]) <+: (x :: w) → (u ++ [d]) <:+: w →
        IsRightMaximal w u ∨ u = x :: a := by
      intro c d hcd hpc hdw
      cases u with
      | nil =>
        left
        have hlen2 : 2 ≤ w.length := by
          have hmem_x : x ∈ w := ha.2.2.1.2.subset List.mem_cons_self
          rcases Nat.lt_or_ge w.length 2 with hlt2 | hge2
          · have hw1 : w.length = 1 := by
              have := List.length_pos_of_ne_nil hw.ne_nil
              omega
            have hws : w = [sent] := by
              have hdl := hw.dropLast_append
              have hdl0 : w.dropLast = [] :=
                List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
              simpa [hdl0] using hdl.symm
            rw [hws, List.mem_singleton] at hmem_x
            exact absurd hmem_x hx
          · exact hge2
        exact hw.isRightMaximal_nil hlen2
      | cons b u' =>
        have hb : b = x := by
          obtain ⟨r, hr⟩ := hpc
          exact (List.cons.inj hr).1
        subst b
        have hu'_pref : (u' ++ [c]) <+: w := by
          obtain ⟨r, hr⟩ := hpc
          exact ⟨r, by simpa [List.append_assoc] using (List.cons.inj hr).2⟩
        have hu'_w : u' <+: w := (List.prefix_append u' [c]).trans hu'_pref
        have hxu'_w : (x :: u') <:+: w := (List.prefix_append (x :: u') [d]).isInfix.trans hdw
        have hu'_le_a : u' <+: a := (ha.longest_prefix hw).2 u' hu'_w hxu'_w
        rcases Nat.lt_or_eq_of_le hu'_le_a.length_le with hlt' | heq'
        · left
          have hu'c_a : (u' ++ [c]) <+: a := by
            rcases List.prefix_or_prefix_of_prefix hu'_pref ha.2.1 with h1 | h2
            · exact h1
            · have hle2 := h2.length_le
              simp only [List.length_append, List.length_singleton] at hle2
              have heq_len : a.length = (u' ++ [c]).length := by
                simp only [List.length_append, List.length_singleton]
                omega
              exact (prefix_eq_of_length_eq h2 heq_len) ▸ List.prefix_refl a
          have hxu'c_w : ((x :: u') ++ [c]) <:+: w := by
            have h1 : (x :: (u' ++ [c])) <+: (x :: a) := List.cons_prefix_cons.mpr ⟨rfl, hu'c_a⟩
            simpa [List.cons_append] using h1.isInfix.trans ha.2.2.1.2
          exact isRightMaximal_iff.mpr ⟨c, d, hcd, hxu'c_w, hdw⟩
        · right
          rw [prefix_eq_of_length_eq hu'_le_a heq']
    rcases infix_cons_iff.mp hc₁ with h1w | h1p
    · rcases infix_cons_iff.mp hc₂ with h2w | h2p
      · exact Or.inl (isRightMaximal_iff.mpr ⟨c₁, c₂, hne, h1w, h2w⟩)
      · exact hpref_case c₂ c₁ hne.symm h2p h1w
    · rcases infix_cons_iff.mp hc₂ with h2w | h2p
      · exact hpref_case c₁ c₂ hne h1p h2w
      · exact absurd ⟨h1p, h2p⟩ hnotboth
  · rintro (hrm | rfl)
    · obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := isRightMaximal_iff.mp hrm
      exact isRightMaximal_iff.mpr ⟨c₁, c₂, hne, hc₁.trans (List.suffix_cons x w).isInfix,
        hc₂.trans (List.suffix_cons x w).isInfix⟩
    · obtain ⟨z, hz⟩ := ha.exists_right_ext_in_w hw hx
      have hzy : z ≠ y := fun h => hxay_not_w (h ▸ hz)
      exact isRightMaximal_iff.mpr
        ⟨z, y, hzy, hz.trans (List.suffix_cons x w).isInfix, hxay_pref.isInfix⟩

/-- Exact characterization of suffix-tree nodes after one Weiner step (`w ↦ x :: w`)
when `x ∈ w` and `a` is the lowest `x`-link ancestor of `w`. -/
theorem weiner_step_isSTNode_iff {w a u : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    IsSTNode (x :: w) u ↔ IsSTNode w u ∨ u = x :: w ∨ u = x :: a := by
  have hsuf_cons : u <:+ (x :: w) ↔ u <:+ w ∨ u = x :: w := by
    constructor
    · rintro ⟨l, hl⟩
      cases l with
      | nil => exact Or.inr (by simpa using hl)
      | cons b l' => exact Or.inl ⟨l', (List.cons.inj hl).2⟩
    · rintro (h | rfl)
      · exact h.trans (List.suffix_cons x w)
      · exact List.suffix_refl (x :: w)
  simp only [IsSTNode, weiner_step_isRightMaximal_iff hw hx ha, hsuf_cons]
  constructor
  · rintro (rfl | (hrm | rfl) | ⟨hne, hs | rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl hrm))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr (Or.inr ⟨hne, hs⟩))
    · exact Or.inr (Or.inl rfl)
  · rintro ((rfl | hrm | ⟨hne, hs⟩) | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl hrm))
    · exact Or.inr (Or.inr ⟨hne, Or.inl hs⟩)
    · exact Or.inr (Or.inr ⟨List.cons_ne_nil x w, Or.inr rfl⟩)
    · exact Or.inr (Or.inl (Or.inr rfl))

/-- Exact characterization of suffix-tree nodes after one Weiner step (`w ↦ x :: w`)
when `x ∉ w`. -/
theorem weiner_step_isSTNode_of_not_mem_iff {w u : List α} {x : α} (hx_not : x ∉ w) :
    IsSTNode (x :: w) u ↔ IsSTNode w u ∨ u = x :: w := by
  have hsuf_cons : u <:+ (x :: w) ↔ u <:+ w ∨ u = x :: w := by
    constructor
    · rintro ⟨l, hl⟩
      cases l with
      | nil => exact Or.inr (by simpa using hl)
      | cons b l' => exact Or.inl ⟨l', (List.cons.inj hl).2⟩
    · rintro (h | rfl)
      · exact h.trans (List.suffix_cons x w)
      · exact List.suffix_refl (x :: w)
  constructor
  · rintro (rfl | hrm | ⟨hne, hs⟩)
    · exact Or.inl (Or.inl rfl)
    · cases u with
      | nil => exact Or.inl (Or.inl rfl)
      | cons b u' =>
        left
        right; left
        exact (isRightMaximal_cons_of_not_mem hx_not (List.cons_ne_nil b u')).mp hrm
    · rcases hsuf_cons.mp hs with hsw | rfl
      · exact Or.inl (Or.inr (Or.inr ⟨hne, hsw⟩))
      · exact Or.inr rfl
  · rintro ((rfl | hrm | ⟨hne, hs⟩) | rfl)
    · exact Or.inl rfl
    · obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hrm
      exact Or.inr (Or.inl (isRightMaximal_iff.mpr
        ⟨c₁, c₂, hne, h1.trans (List.suffix_cons x w).isInfix,
          h2.trans (List.suffix_cons x w).isInfix⟩))
    · exact Or.inr (Or.inr ⟨hne, hs.trans (List.suffix_cons x w)⟩)
    · exact Or.inr (Or.inr ⟨List.cons_ne_nil x w, List.suffix_refl (x :: w)⟩)

/-- Exact characterization of W-links in `ST(x :: w)` for any node `u` of `ST(x :: w)`. -/
theorem weiner_step_hasWLink_iff {w u : List α} {x c : α} (hu : IsSTNode (x :: w) u) :
    HasWLink (x :: w) u c ↔ (c :: u) <:+: w ∨ (c = x ∧ u <+: w) := by
  simp only [HasWLink, hu, true_and, infix_cons_iff, List.cons_prefix_cons]

/-- For an existing node `u` of `ST(w)`, its W-links in `ST(x :: w)` are its previous W-links plus
an `x`-link iff `u` is an ancestor of the leaf `w`. -/
theorem weiner_step_existing_hasWLink_iff {w u : List α} {x c : α}
    (hu : IsSTNode w u) (hu' : IsSTNode (x :: w) u) :
    HasWLink (x :: w) u c ↔ HasWLink w u c ∨ (c = x ∧ u <+: w) := by
  rw [weiner_step_hasWLink_iff hu']
  simp only [HasWLink, hu, true_and]

/-- **Split-node W-link invariance**: when `W_x(a)` is soft with destination `β`, the newly
created split node `γ = x :: a` has the exact same set of defined W-links in `ST(x :: w)` as its
child `β` (even when `γ` itself lies on the path from `a` to `w`). -/
theorem weiner_step_split_hasWLink_iff {w a β : List α} {sent x c : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hcd : IsClosestDescendant w (x :: a) β) :
    HasWLink (x :: w) (x :: a) c ↔ HasWLink (x :: w) β c := by
  have hγ_node : IsSTNode (x :: w) (x :: a) :=
    (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inr (Or.inr rfl))
  have hβ_node : IsSTNode (x :: w) β :=
    (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hcd.1)
  rw [weiner_step_hasWLink_iff hγ_node, weiner_step_hasWLink_iff hβ_node, hcd.cons_infix_iff]
  refine or_congr_right (and_congr_right fun _ => ?_)
  constructor
  · intro hpref
    have hocc0 : OccursStartingAt (x :: a) w 0 :=
      occursStartingAt_iff.mpr ⟨by simpa using hpref.length_le, by simpa using hpref⟩
    have hβ0 := occursStartingAt_iff.mp ((hcd.2.2.2 0).mp hocc0)
    simpa using hβ0.2
  · intro hpref
    exact hcd.2.1.trans hpref

private theorem not_isSTNode_cons_of_not_isSTNode {w u : List α} {c : α}
    (hu : u ≠ []) (hnot : ¬ IsSTNode w u) : ¬ IsSTNode w (c :: u) := by
  intro h
  rcases isSTNode_iff.mp h with hnil | hrm | ⟨_, hsuf⟩
  · exact List.cons_ne_nil c u hnil
  · obtain ⟨d₁, d₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hrm
    have hs1 : (u ++ [d₁]) <:+ ((c :: u) ++ [d₁]) := by simp [List.cons_append]
    have hs2 : (u ++ [d₂]) <:+ ((c :: u) ++ [d₂]) := by simp [List.cons_append]
    exact hnot (isSTNode_of_isRightMaximal (isRightMaximal_iff.mpr
      ⟨d₁, d₂, hne, hs1.isInfix.trans h1, hs2.isInfix.trans h2⟩))
  · exact hnot (isSTNode_of_suffix hu ((List.suffix_cons c u).trans hsuf))

private theorem cons_ne_word_of_lowestWLink {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    x :: a ≠ w := by
  intro heq
  have ha_ne : a ≠ [] := by
    intro hnil
    rw [hnil] at heq
    have h1 := hw.1
    rw [← heq] at h1
    exact hx (Option.some.inj (by simpa using h1))
  have hgl_a : a.getLast? = some sent := by
    have h1 := hw.1
    rw [← heq, List.getLast?_cons_of_ne_nil ha_ne] at h1
    exact h1
  have hsent_a : sent ∈ a := List.mem_of_getLast? hgl_a
  have ha_pref : a <+: w := (isLowestWLinkAncestor_iff.mp ha).2.1
  have ha_lt : a.length < w.length := (ha.longest_prefix hw).1
  obtain ⟨r, hr⟩ := ha_pref
  have hr_ne : r ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil] at hr
    rw [hr] at ha_lt
    exact Nat.lt_irrefl _ ha_lt
  have hdl : w.dropLast = a ++ r.dropLast := by
    rw [← hr, List.dropLast_append_of_ne_nil hr_ne]
  exact hw.2 (hdl ▸ List.mem_append_left _ hsent_a)

/-- **Hard W-link update (`x ∉ w` case)**: prepending a fresh letter `x ∉ w` adds only the single
hard W-link `(w, x)`. -/
theorem weiner_step_hasHardWLink_not_mem_iff {w u : List α} {x c : α} (hx_not : x ∉ w) :
    HasHardWLink (x :: w) u c ↔ HasHardWLink w u c ∨ (u = w ∧ c = x) := by
  simp only [hasHardWLink_iff, weiner_step_isSTNode_of_not_mem_iff hx_not]
  constructor
  · rintro ⟨hu | rfl, hcu | hcu⟩
    · exact Or.inl ⟨hu, hcu⟩
    · exact Or.inr ⟨(List.cons.inj hcu).2, (List.cons.inj hcu).1⟩
    · exfalso
      have hlen := hcu.isInfix.length_le
      simp only [List.length_cons] at hlen; omega
    · exfalso
      have hlen := congrArg List.length hcu
      simp only [List.length_cons] at hlen; omega
  · rintro (⟨hu, hcu⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl hu, Or.inl hcu⟩
    · cases u with
      | nil => exact ⟨Or.inl (isSTNode_nil []), Or.inr rfl⟩
      | cons hd tl =>
        exact ⟨Or.inl (isSTNode_of_suffix (List.cons_ne_nil hd tl) (List.suffix_refl _)),
          Or.inr rfl⟩

/-- **Hard W-link update (hard `W_x(a)` case)**: when `a` already has a hard `x`-link, prepending
`x` adds only the single hard W-link `(w, x)`. -/
theorem weiner_step_hasHardWLink_hard_iff {w a u : List α} {sent x c : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hhard : HasHardWLink w a x) :
    HasHardWLink (x :: w) u c ↔ HasHardWLink w u c ∨ (u = w ∧ c = x) := by
  have hga : IsSTNode w (x :: a) := (hasHardWLink_iff.mp hhard).2
  simp only [hasHardWLink_iff, weiner_step_isSTNode_iff hw hx ha]
  constructor
  · rintro ⟨hu | rfl | rfl, hcu | hcu | hcu⟩
    · exact Or.inl ⟨hu, hcu⟩
    · exact Or.inr ⟨(List.cons.inj hcu).2, (List.cons.inj hcu).1⟩
    · exact Or.inl ⟨hu, hcu ▸ hga⟩
    · exfalso; have hlen := hcu.isInfix.length_le; simp only [List.length_cons] at hlen; omega
    · exfalso; have hlen := congrArg List.length hcu; simp only [List.length_cons] at hlen; omega
    · exfalso
      have hlen := congrArg List.length hcu
      have hlt := (ha.longest_prefix hw).1
      simp only [List.length_cons] at hlen; omega
    · exact Or.inl ⟨hga, hcu⟩
    · exfalso; exact cons_ne_word_of_lowestWLink hw hx ha (List.cons.inj hcu).2
    · exfalso; have hlen := congrArg List.length hcu; simp only [List.length_cons] at hlen; omega
  · rintro (⟨hu, hcu⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl hu, Or.inl hcu⟩
    · exact ⟨Or.inl (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _)), Or.inr (Or.inl rfl)⟩

/-- **Hard W-link update (soft `W_x(a)` case)**: when `a` has a soft `x`-link, prepending `x` adds
exactly the two hard W-links `(w, x)` and `(a, x)` (the split node `x :: a` has no hard W-links in
`ST(x :: w)`). -/
theorem weiner_step_hasHardWLink_soft_iff {w a u : List α} {sent x c : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hsoft : HasSoftWLink w a x) :
    HasHardWLink (x :: w) u c ↔ HasHardWLink w u c ∨ (u = w ∧ c = x) ∨ (u = a ∧ c = x) := by
  have hga_not : ¬ IsSTNode w (x :: a) := (hasSoftWLink_iff.mp hsoft).2
  have ha_node : IsSTNode w a := (isLowestWLinkAncestor_iff.mp ha).1
  simp only [hasHardWLink_iff, weiner_step_isSTNode_iff hw hx ha]
  constructor
  · rintro ⟨hu | rfl | rfl, hcu | hcu | hcu⟩
    · exact Or.inl ⟨hu, hcu⟩
    · exact Or.inr (Or.inl ⟨(List.cons.inj hcu).2, (List.cons.inj hcu).1⟩)
    · exact Or.inr (Or.inr ⟨(List.cons.inj hcu).2, (List.cons.inj hcu).1⟩)
    · exfalso; have hlen := hcu.isInfix.length_le; simp only [List.length_cons] at hlen; omega
    · exfalso; have hlen := congrArg List.length hcu; simp only [List.length_cons] at hlen; omega
    · exfalso
      have hlen := congrArg List.length hcu
      have hlt := (ha.longest_prefix hw).1
      simp only [List.length_cons] at hlen; omega
    · exfalso; exact not_isSTNode_cons_of_not_isSTNode (List.cons_ne_nil x a) hga_not hcu
    · exfalso; exact cons_ne_word_of_lowestWLink hw hx ha (List.cons.inj hcu).2
    · exfalso; have hlen := congrArg List.length hcu; simp only [List.length_cons] at hlen; omega
  · rintro (⟨hu, hcu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl hu, Or.inl hcu⟩
    · exact ⟨Or.inl (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _)), Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl ha_node, Or.inr (Or.inr rfl)⟩

end Papers.arxiv_2604_27548
