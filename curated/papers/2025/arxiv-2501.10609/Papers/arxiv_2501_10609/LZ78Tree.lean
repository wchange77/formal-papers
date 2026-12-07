module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# LZ78 Prefix-Tree Parsing, Phrase Reconstruction, and Node Traversal Counts

Formalizes the deterministic LZ78 prefix-tree parser, lossless phrase reconstruction,
dictionary cardinality invariants, node traversal counts, and child counts for
`arXiv:2501.10609`.

## Main declarations

- **LZ78 prefix-tree parsing and lossless reconstruction**:
  `Papers.arxiv_2501_10609.LZ78State`, `Papers.arxiv_2501_10609.LZ78State.init`,
  `Papers.arxiv_2501_10609.lz78Step`, `Papers.arxiv_2501_10609.lz78Parse`,
  `Papers.arxiv_2501_10609.lz78CompletedPhrases`,
  `Papers.arxiv_2501_10609.lz78ActivePrefix`, `Papers.arxiv_2501_10609.lz78Dict`,
  `Papers.arxiv_2501_10609.lz78AllPhrases`,
  `Papers.arxiv_2501_10609.card_lz78Dict_sub_one_eq_length_phrases`,
  `Papers.arxiv_2501_10609.flatten_lz78AllPhrases`.
- **LZ78 node and child traversal counts**:
  `Papers.arxiv_2501_10609.lz78NodeCount`, `Papers.arxiv_2501_10609.lz78ChildCount`,
  `Papers.arxiv_2501_10609.lz78ChildCount_eq_zero_of_notMem`,
  `Papers.arxiv_2501_10609.sum_lz78ChildCount_le`.

## Source correspondence

From `main.tex`:
- Section VI.A (`Definition VI.1`, lines 879–897): `LZ78State`, `lz78Step`, `lz78Parse`,
  `lz78CompletedPhrases`, `lz78ActivePrefix`, `lz78Dict`, `lz78AllPhrases`,
  `card_lz78Dict_sub_one_eq_length_phrases`, `flatten_lz78CompletedPhrases_append_active`,
  `flatten_lz78AllPhrases`.
- Section VI.B (lines 900–908): `lz78NodeCount`, `lz78ChildCount`,
  `lz78ChildCount_eq_zero_of_notMem`, `sum_lz78ChildCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10609

/-! ### 1. LZ78 prefix tree and phrase parsing -/

section LZ78Parsing

/-- Parsing state of the deterministic LZ78 prefix-tree parser over an alphabet `AZ`. -/
@[ext]
structure LZ78State (AZ : Type*) where
  /-- Prefix-closed finite dictionary of nodes in the LZ78 tree, including the root `[]`. -/
  dict : Finset (List AZ)
  /-- Completed LZ78 phrases emitted in chronological parsing order. -/
  phrases : List (List AZ)
  /-- Current active prefix traversed from the root along the input sequence. -/
  active : List AZ

namespace LZ78State

/-- Initial LZ78 parsing state containing only the root `[]`, no completed phrases, and empty
active prefix. -/
@[expose] def init (AZ : Type*) : LZ78State AZ :=
  { dict := {[]}
    phrases := []
    active := [] }

/-- Definitional equation for `LZ78State.init`. -/
theorem init_def (AZ : Type*) :
    init AZ = { dict := {[]}, phrases := [], active := [] } := rfl

@[simp, grind =]
theorem dict_init (AZ : Type*) : (init AZ).dict = {[]} := rfl

@[simp, grind =]
theorem phrases_init (AZ : Type*) : (init AZ).phrases = [] := rfl

@[simp, grind =]
theorem active_init (AZ : Type*) : (init AZ).active = [] := rfl

end LZ78State

/-- Single-symbol transition of the LZ78 prefix-tree parser: if `s.active ++ [a]` already lies in
`s.dict`, traverse down by setting `active := s.active ++ [a]`; otherwise insert `s.active ++ [a]`
into `s.dict`, emit it at the end of `s.phrases`, and reset `active` to the root `[]`. -/
@[expose] def lz78Step {AZ : Type*} [DecidableEq AZ] (s : LZ78State AZ) (a : AZ) :
    LZ78State AZ :=
  let next := s.active ++ [a]
  if next ∈ s.dict then
    { dict := s.dict, phrases := s.phrases, active := next }
  else
    { dict := insert next s.dict, phrases := s.phrases ++ [next], active := [] }

/-- Definitional equation for `lz78Step`. -/
theorem lz78Step_def {AZ : Type*} [DecidableEq AZ] (s : LZ78State AZ) (a : AZ) :
    lz78Step s a =
      let next := s.active ++ [a]
      if next ∈ s.dict then
        { dict := s.dict, phrases := s.phrases, active := next }
      else
        { dict := insert next s.dict, phrases := s.phrases ++ [next], active := [] } := rfl

@[simp, grind =]
theorem lz78Step_of_mem {AZ : Type*} [DecidableEq AZ] {s : LZ78State AZ} {a : AZ}
    (hmem : s.active ++ [a] ∈ s.dict) :
    lz78Step s a = { dict := s.dict, phrases := s.phrases, active := s.active ++ [a] } := by
  simp [lz78Step_def, hmem]

@[simp, grind =]
theorem lz78Step_of_notMem {AZ : Type*} [DecidableEq AZ] {s : LZ78State AZ} {a : AZ}
    (hnot : s.active ++ [a] ∉ s.dict) :
    lz78Step s a =
      { dict := insert (s.active ++ [a]) s.dict
        phrases := s.phrases ++ [s.active ++ [a]]
        active := [] } := by
  simp [lz78Step_def, hnot]

/-- Run the deterministic LZ78 prefix-tree parser over `w : List AZ` from `LZ78State.init AZ`. -/
@[expose] def lz78Parse {AZ : Type*} [DecidableEq AZ] (w : List AZ) : LZ78State AZ :=
  w.foldl lz78Step (LZ78State.init AZ)

/-- Definitional equation for `lz78Parse`. -/
theorem lz78Parse_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78Parse w = w.foldl lz78Step (LZ78State.init AZ) := rfl

@[simp, grind =]
theorem lz78Parse_nil {AZ : Type*} [DecidableEq AZ] :
    lz78Parse ([] : List AZ) = LZ78State.init AZ := rfl

@[simp, grind =]
theorem lz78Parse_append_singleton {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    lz78Parse (w ++ [a]) = lz78Step (lz78Parse w) a := by
  rw [lz78Parse_def, List.foldl_concat, ← lz78Parse_def]

/-- List of completed LZ78 phrases parsed from `w : List AZ` in chronological order. -/
@[expose] def lz78CompletedPhrases {AZ : Type*} [DecidableEq AZ] (w : List AZ) : List (List AZ) :=
  (lz78Parse w).phrases

/-- Definitional equation for `lz78CompletedPhrases`. -/
theorem lz78CompletedPhrases_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78CompletedPhrases w = (lz78Parse w).phrases := rfl

@[simp, grind =]
theorem lz78CompletedPhrases_nil {AZ : Type*} [DecidableEq AZ] :
    lz78CompletedPhrases ([] : List AZ) = [] := rfl

/-- Trailing active prefix at the end of parsing `w : List AZ` (empty when `w` ends at a completed
phrase boundary). -/
@[expose] def lz78ActivePrefix {AZ : Type*} [DecidableEq AZ] (w : List AZ) : List AZ :=
  (lz78Parse w).active

/-- Definitional equation for `lz78ActivePrefix`. -/
theorem lz78ActivePrefix_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78ActivePrefix w = (lz78Parse w).active := rfl

@[simp, grind =]
theorem lz78ActivePrefix_nil {AZ : Type*} [DecidableEq AZ] :
    lz78ActivePrefix ([] : List AZ) = [] := rfl

/-- Finite set of all nodes (including the root `[]`) in the LZ78 prefix tree constructed from
`w : List AZ`. -/
@[expose] def lz78Dict {AZ : Type*} [DecidableEq AZ] (w : List AZ) : Finset (List AZ) :=
  (lz78Parse w).dict

/-- Definitional equation for `lz78Dict`. -/
theorem lz78Dict_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78Dict w = (lz78Parse w).dict := rfl

@[simp, grind =]
theorem lz78Dict_nil {AZ : Type*} [DecidableEq AZ] :
    lz78Dict ([] : List AZ) = {[]} := rfl

/-- Complete phrase decomposition of `w : List AZ`, appending `[lz78ActivePrefix w]` at the end
whenever `lz78ActivePrefix w` is nonempty. -/
def lz78AllPhrases {AZ : Type*} [DecidableEq AZ] (w : List AZ) : List (List AZ) :=
  if (lz78ActivePrefix w).isEmpty then lz78CompletedPhrases w
  else lz78CompletedPhrases w ++ [lz78ActivePrefix w]

/-- Definitional equation for `lz78AllPhrases`. -/
theorem lz78AllPhrases_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78AllPhrases w =
      if (lz78ActivePrefix w).isEmpty then lz78CompletedPhrases w
      else lz78CompletedPhrases w ++ [lz78ActivePrefix w] := by
  unfold lz78AllPhrases
  rfl

@[simp, grind =]
theorem lz78AllPhrases_nil {AZ : Type*} [DecidableEq AZ] :
    lz78AllPhrases ([] : List AZ) = [] := by
  simp [lz78AllPhrases_def]

/-- When `lz78ActivePrefix w` vanishes, `lz78AllPhrases w` equals `lz78CompletedPhrases w`. -/
theorem lz78AllPhrases_of_active_eq_nil {AZ : Type*} [DecidableEq AZ] {w : List AZ}
    (h : lz78ActivePrefix w = []) : lz78AllPhrases w = lz78CompletedPhrases w := by
  simp [lz78AllPhrases_def, h]

/-- When `lz78ActivePrefix w` is nonempty, `lz78AllPhrases w` appends `[lz78ActivePrefix w]` to
`lz78CompletedPhrases w`. -/
theorem lz78AllPhrases_of_active_ne_nil {AZ : Type*} [DecidableEq AZ] {w : List AZ}
    (h : lz78ActivePrefix w ≠ []) :
    lz78AllPhrases w = lz78CompletedPhrases w ++ [lz78ActivePrefix w] := by
  simp [lz78AllPhrases_def, h]

/-- Structural invariant preserved across all LZ78 parsing and root-restarted steps. -/
structure LZ78Invariant {AZ : Type*} (s : LZ78State AZ) : Prop where
  /-- The root `[]` belongs to `s.dict`. -/
  nil_mem_dict : [] ∈ s.dict
  /-- `s.dict` is closed under prefixes. -/
  prefix_closed : ∀ u v : List AZ, u ++ v ∈ s.dict → u ∈ s.dict
  /-- `s.active` belongs to `s.dict`. -/
  active_mem_dict : s.active ∈ s.dict
  /-- Every emitted completed phrase is nonempty. -/
  phrases_ne_nil : ∀ p ∈ s.phrases, p ≠ []
  /-- Emitted completed phrases are pairwise distinct. -/
  phrases_nodup : s.phrases.Nodup
  /-- `s.dict` consists exactly of `[]` and the completed phrases. -/
  mem_dict_iff : ∀ u : List AZ, u ∈ s.dict ↔ u = [] ∨ u ∈ s.phrases

/-- `LZ78State.init AZ` satisfies `LZ78Invariant`. -/
lemma lz78Invariant_init (AZ : Type*) :
    LZ78Invariant (LZ78State.init AZ) where
  nil_mem_dict := by simp
  prefix_closed u v huv := by
    simp only [LZ78State.dict_init, Finset.mem_singleton, List.append_eq_nil_iff] at huv
    simp [huv.1]
  active_mem_dict := by simp
  phrases_ne_nil p hp := by simp at hp
  phrases_nodup := by simp
  mem_dict_iff u := by simp

/-- `lz78Step` preserves `LZ78Invariant` and preserves flattened phrase concatenation. -/
lemma lz78Invariant_step {AZ : Type*} [DecidableEq AZ] {s : LZ78State AZ}
    (hs : LZ78Invariant s) (a : AZ) :
    LZ78Invariant (lz78Step s a) ∧
      (lz78Step s a).phrases.flatten ++ (lz78Step s a).active =
        s.phrases.flatten ++ s.active ++ [a] := by
  by_cases hmem : s.active ++ [a] ∈ s.dict
  · rw [lz78Step_of_mem hmem]
    refine ⟨⟨hs.nil_mem_dict, hs.prefix_closed, hmem, hs.phrases_ne_nil, hs.phrases_nodup,
      hs.mem_dict_iff⟩, ?_⟩
    simp [List.append_assoc]
  · have hnext_not_phrases : s.active ++ [a] ∉ s.phrases := fun hp ↦
      hmem ((hs.mem_dict_iff _).mpr (Or.inr hp))
    rw [lz78Step_of_notMem hmem]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_insert_of_mem hs.nil_mem_dict
    · intro u v huv
      rw [Finset.mem_insert] at huv ⊢
      rcases huv with heq | hdict
      · rcases List.eq_nil_or_concat v with rfl | ⟨v', b, rfl⟩
        · rw [List.append_nil] at heq
          exact Or.inl heq
        · rw [List.concat_eq_append, ← List.append_assoc] at heq
          have hleft : u ++ v' = s.active := List.append_inj_left' heq rfl
          exact Or.inr (hs.prefix_closed u v' (hleft.symm ▸ hs.active_mem_dict))
      · exact Or.inr (hs.prefix_closed u v hdict)
    · exact Finset.mem_insert_of_mem hs.nil_mem_dict
    · intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hs.phrases_ne_nil p hp
      · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    · refine hs.phrases_nodup.append (List.nodup_singleton _) fun x hx hx' ↦ ?_
      simp only [List.mem_singleton] at hx'
      subst hx'
      exact hnext_not_phrases hx
    · intro u
      simp only [Finset.mem_insert, hs.mem_dict_iff, List.mem_append, List.mem_singleton]
      tauto
    · simp [List.append_assoc]

/-- Folding `lz78Step` over a list `w` preserves `LZ78Invariant` and flattened phrase recovery. -/
lemma lz78Invariant_foldl {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    ∀ {s : LZ78State AZ}, LZ78Invariant s →
      LZ78Invariant (w.foldl lz78Step s) ∧
        (w.foldl lz78Step s).phrases.flatten ++ (w.foldl lz78Step s).active =
          s.phrases.flatten ++ s.active ++ w := by
  induction w with
  | nil =>
      intro s hs
      exact ⟨hs, by simp⟩
  | cons a w ih =>
      intro s hs
      obtain ⟨hs', hflat'⟩ := lz78Invariant_step hs a
      obtain ⟨hfin, hflat⟩ := ih hs'
      refine ⟨hfin, ?_⟩
      simpa [List.foldl_cons, List.append_assoc, hflat'] using hflat

private lemma lz78Invariant_parse {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    LZ78Invariant (lz78Parse w) :=
  (lz78Invariant_foldl w (lz78Invariant_init AZ)).1

/-- The empty root sequence `[]` always belongs to the LZ78 dictionary `lz78Dict w`. -/
theorem nil_mem_lz78Dict {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    [] ∈ lz78Dict w :=
  (lz78Invariant_parse w).nil_mem_dict

/-- The final active prefix `lz78ActivePrefix w` always lies in `lz78Dict w`. -/
theorem lz78ActivePrefix_mem_lz78Dict {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78ActivePrefix w ∈ lz78Dict w :=
  (lz78Invariant_parse w).active_mem_dict

/-- The LZ78 dictionary `lz78Dict w` is prefix-closed: every prefix of a dictionary node belongs
to `lz78Dict w`. -/
theorem mem_lz78Dict_of_append_mem {AZ : Type*} [DecidableEq AZ] {w u v : List AZ}
    (huv : u ++ v ∈ lz78Dict w) : u ∈ lz78Dict w :=
  (lz78Invariant_parse w).prefix_closed u v huv

/-- Every completed phrase emitted in `lz78CompletedPhrases w` is nonempty. -/
theorem ne_nil_of_mem_lz78CompletedPhrases {AZ : Type*} [DecidableEq AZ] {w p : List AZ}
    (hp : p ∈ lz78CompletedPhrases w) : p ≠ [] :=
  (lz78Invariant_parse w).phrases_ne_nil p hp

/-- The completed phrases in `lz78CompletedPhrases w` are pairwise distinct. -/
theorem nodup_lz78CompletedPhrases {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78CompletedPhrases w).Nodup :=
  (lz78Invariant_parse w).phrases_nodup

/-- The LZ78 dictionary consists precisely of the root `[]` and the completed phrases of `w`. -/
theorem lz78Dict_eq_insert_toFinset {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78Dict w = insert [] (lz78CompletedPhrases w).toFinset := by
  ext u
  simp only [Finset.mem_insert, List.mem_toFinset]
  exact (lz78Invariant_parse w).mem_dict_iff u

/-- The cardinality of `lz78Dict w` equals `(lz78CompletedPhrases w).length + 1`. -/
theorem card_lz78Dict_eq_length_phrases_add_one {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78Dict w).card = (lz78CompletedPhrases w).length + 1 := by
  have hnot : ([] : List AZ) ∉ (lz78CompletedPhrases w).toFinset := by
    rw [List.mem_toFinset]
    exact fun h ↦ ne_nil_of_mem_lz78CompletedPhrases h rfl
  rw [lz78Dict_eq_insert_toFinset, Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup (nodup_lz78CompletedPhrases w)]

/-- The number of non-root nodes in the LZ78 prefix tree equals the number of completed phrases
parsed from `w`. -/
theorem card_lz78Dict_sub_one_eq_length_phrases {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78Dict w).card - 1 = (lz78CompletedPhrases w).length := by
  rw [card_lz78Dict_eq_length_phrases_add_one, Nat.add_sub_cancel]

/-- Exact lossless reconstruction of `w` from `lz78CompletedPhrases w` and `lz78ActivePrefix w`. -/
theorem flatten_lz78CompletedPhrases_append_active {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78CompletedPhrases w).flatten ++ lz78ActivePrefix w = w := by
  simpa [lz78CompletedPhrases_def, lz78ActivePrefix_def, lz78Parse_def] using
    (lz78Invariant_foldl w (lz78Invariant_init AZ)).2

/-- Exact lossless reconstruction of `w` by flattening `lz78AllPhrases w`. -/
theorem flatten_lz78AllPhrases {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78AllPhrases w).flatten = w := by
  by_cases h : lz78ActivePrefix w = []
  · rw [lz78AllPhrases_of_active_eq_nil h]
    simpa [h] using flatten_lz78CompletedPhrases_append_active w
  · rw [lz78AllPhrases_of_active_ne_nil h, List.flatten_append, List.flatten_singleton]
    exact flatten_lz78CompletedPhrases_append_active w

private lemma length_le_length_flatten_of_ne_nil {AZ : Type*} :
    ∀ {L : List (List AZ)}, (∀ p ∈ L, p ≠ []) → L.length ≤ L.flatten.length
  | [], _ => by simp
  | p :: L, hL => by
      have hp : 1 ≤ p.length := List.length_pos_of_ne_nil (hL p (by simp))
      have htail : L.length ≤ L.flatten.length :=
        length_le_length_flatten_of_ne_nil (fun q hq ↦ hL q (by simp [hq]))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega

/-- The number of completed LZ78 phrases parsed from `w` never exceeds `w.length`. -/
theorem length_lz78CompletedPhrases_le {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78CompletedPhrases w).length ≤ w.length := by
  have h1 : (lz78CompletedPhrases w).length ≤ (lz78CompletedPhrases w).flatten.length :=
    length_le_length_flatten_of_ne_nil (fun _ hp ↦ ne_nil_of_mem_lz78CompletedPhrases hp)
  have h2 : (lz78CompletedPhrases w).flatten.length ≤ w.length := by
    have hrec := congrArg List.length (flatten_lz78CompletedPhrases_append_active w)
    rw [List.length_append] at hrec
    omega
  exact h1.trans h2

end LZ78Parsing

/-! ### 2. LZ78 node traversal counts and child counts -/

section LZ78Counts

/-- Number of completed LZ78 phrases of `w` having `u` as a prefix, counting traversals through
the prefix-tree node `u`. -/
@[expose] def lz78NodeCount {AZ : Type*} [DecidableEq AZ] (w u : List AZ) : ℕ :=
  (lz78CompletedPhrases w).countP (fun p ↦ u.isPrefixOf p)

/-- Definitional equation for `lz78NodeCount`. -/
theorem lz78NodeCount_def {AZ : Type*} [DecidableEq AZ] (w u : List AZ) :
    lz78NodeCount w u = (lz78CompletedPhrases w).countP (fun p ↦ u.isPrefixOf p) := rfl

@[simp, grind =]
theorem lz78NodeCount_nil_seq {AZ : Type*} [DecidableEq AZ] (u : List AZ) :
    lz78NodeCount ([] : List AZ) u = 0 := rfl

private lemma isPrefixOf_eq_true_iff {AZ : Type*} [DecidableEq AZ] :
    ∀ (u p : List AZ), u.isPrefixOf p = true ↔ u <+: p
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: u, b :: p => by
      simp only [List.isPrefixOf]
      by_cases hab : a = b
      · subst hab
        simp [isPrefixOf_eq_true_iff u p]
      · simp [hab]

/-- At the root `[]`, `lz78NodeCount w []` equals the total number of completed phrases
`(lz78CompletedPhrases w).length`. -/
theorem lz78NodeCount_nil_arg {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78NodeCount w [] = (lz78CompletedPhrases w).length := by
  rw [lz78NodeCount_def]
  exact List.countP_eq_length.mpr fun p _ ↦ by simp

/-- Every node count `lz78NodeCount w u` is bounded above by `(lz78CompletedPhrases w).length`. -/
theorem lz78NodeCount_le_length {AZ : Type*} [DecidableEq AZ] (w u : List AZ) :
    lz78NodeCount w u ≤ (lz78CompletedPhrases w).length := by
  rw [lz78NodeCount_def]
  exact List.countP_le_length

/-- Node traversal counts are antitone with respect to the prefix order: if `u <+: v`, then
`lz78NodeCount w v ≤ lz78NodeCount w u`. -/
theorem lz78NodeCount_antitone {AZ : Type*} [DecidableEq AZ] (w : List AZ) {u v : List AZ}
    (huv : u <+: v) : lz78NodeCount w v ≤ lz78NodeCount w u := by
  rw [lz78NodeCount_def, lz78NodeCount_def]
  exact List.countP_mono_left fun p _ hp ↦
    (isPrefixOf_eq_true_iff u p).mpr (huv.trans ((isPrefixOf_eq_true_iff v p).mp hp))

/-- Every non-root node in `lz78Dict w` is traversed by at least one completed phrase of `w`. -/
theorem one_le_lz78NodeCount_of_mem_dict {AZ : Type*} [DecidableEq AZ] {w u : List AZ}
    (hu : u ∈ lz78Dict w) (hne : u ≠ []) : 1 ≤ lz78NodeCount w u := by
  rw [lz78Dict_eq_insert_toFinset, Finset.mem_insert, List.mem_toFinset] at hu
  have hmem : u ∈ lz78CompletedPhrases w := hu.resolve_left hne
  rw [lz78NodeCount_def, Nat.succ_le_iff, List.countP_pos_iff]
  exact ⟨u, hmem, (isPrefixOf_eq_true_iff u u).mpr List.prefix_rfl⟩

/-- LZ78 child traversal count `N^{LZ}(a | w)`: the number of completed phrases of `w` having
`lz78ActivePrefix w ++ [a]` as a prefix. -/
@[expose] def lz78ChildCount {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) : ℕ :=
  lz78NodeCount w (lz78ActivePrefix w ++ [a])

/-- Definitional equation for `lz78ChildCount`. -/
theorem lz78ChildCount_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    lz78ChildCount w a =
      (lz78CompletedPhrases w).countP (fun p ↦ (lz78ActivePrefix w ++ [a]).isPrefixOf p) := rfl

@[simp, grind =]
theorem lz78ChildCount_nil {AZ : Type*} [DecidableEq AZ] (a : AZ) :
    lz78ChildCount ([] : List AZ) a = 0 := rfl

/-- Each child traversal count `lz78ChildCount w a` is at most `(lz78CompletedPhrases w).length`.
-/
theorem lz78ChildCount_le_length {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    lz78ChildCount w a ≤ (lz78CompletedPhrases w).length :=
  lz78NodeCount_le_length w (lz78ActivePrefix w ++ [a])

/-- Each child traversal count `lz78ChildCount w a` is at most `w.length`. -/
theorem lz78ChildCount_le_seq_length {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    lz78ChildCount w a ≤ w.length :=
  (lz78ChildCount_le_length w a).trans (length_lz78CompletedPhrases_le w)

/-- If a symbol `a` has not appeared in `w`, its LZ78 child traversal count vanishes. -/
theorem lz78ChildCount_eq_zero_of_notMem {AZ : Type*} [DecidableEq AZ] {w : List AZ} {a : AZ}
    (ha : a ∉ w) : lz78ChildCount w a = 0 := by
  rw [lz78ChildCount_def, List.countP_eq_zero]
  intro p hp hpref
  have hap : a ∈ p := ((isPrefixOf_eq_true_iff _ p).mp hpref).subset (by simp)
  have ha_flat : a ∈ (lz78CompletedPhrases w).flatten := List.mem_flatten.mpr ⟨p, hp, hap⟩
  have haw : a ∈ w := by
    rw [← flatten_lz78CompletedPhrases_append_active w]
    exact List.mem_append_left _ ha_flat
  exact ha haw

private lemma sum_countP_append_singleton_le {AZ : Type*} [Fintype AZ] [DecidableEq AZ]
    (pref : List AZ) :
    ∀ L : List (List AZ),
      (∑ b : AZ, L.countP (fun p ↦ (pref ++ [b]).isPrefixOf p)) ≤ L.length
  | [] => by simp
  | p :: L => by
      have ih := sum_countP_append_singleton_le pref L
      simp only [List.countP_cons, List.length_cons]
      have hsum_step :
          (∑ b : AZ, (L.countP (fun q ↦ (pref ++ [b]).isPrefixOf q) +
            if (pref ++ [b]).isPrefixOf p then 1 else 0)) =
            (∑ b : AZ, L.countP (fun q ↦ (pref ++ [b]).isPrefixOf q)) +
              ∑ b : AZ, if (pref ++ [b]).isPrefixOf p then 1 else 0 := Finset.sum_add_distrib
      rw [hsum_step]
      have huniq : ∀ b₁ b₂ : AZ,
          (pref ++ [b₁]).isPrefixOf p = true → (pref ++ [b₂]).isPrefixOf p = true → b₁ = b₂ := by
        intro b₁ b₂ h₁ h₂
        obtain ⟨t₁, ht₁⟩ := (isPrefixOf_eq_true_iff _ p).mp h₁
        obtain ⟨t₂, ht₂⟩ := (isPrefixOf_eq_true_iff _ p).mp h₂
        have heq : pref ++ (b₁ :: t₁) = pref ++ (b₂ :: t₂) := by
          simpa [List.append_assoc] using ht₁.trans ht₂.symm
        exact (List.cons.inj (List.append_cancel_left heq)).1
      have hone : (∑ b : AZ, if (pref ++ [b]).isPrefixOf p then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ b₀ : AZ, (pref ++ [b₀]).isPrefixOf p = true
        · obtain ⟨b₀, hb₀⟩ := hex
          rw [Finset.sum_eq_single b₀ (fun b _ hne ↦ by
            have hfalse : ¬ (pref ++ [b]).isPrefixOf p = true := fun hb ↦ hne (huniq b b₀ hb hb₀)
            simp [hfalse]) (fun hmem ↦ (hmem (Finset.mem_univ b₀)).elim)]
          simp [hb₀]
        · push Not at hex
          have hzero : (∑ b : AZ, if (pref ++ [b]).isPrefixOf p then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by simp [hex b]
          omega
      omega

/-- Summing LZ78 child counts across all symbols `b : AZ` is at most
`(lz78CompletedPhrases w).length`. -/
theorem sum_lz78ChildCount_le {AZ : Type*} [Fintype AZ] [DecidableEq AZ] (w : List AZ) :
    ∑ b : AZ, lz78ChildCount w b ≤ (lz78CompletedPhrases w).length := by
  simp_rw [lz78ChildCount_def]
  exact sum_countP_append_singleton_le (lz78ActivePrefix w) (lz78CompletedPhrases w)

/-- Summing LZ78 child counts across all symbols `b : AZ` is at most `w.length`. -/
theorem sum_lz78ChildCount_le_length {AZ : Type*} [Fintype AZ] [DecidableEq AZ] (w : List AZ) :
    ∑ b : AZ, lz78ChildCount w b ≤ w.length :=
  (sum_lz78ChildCount_le w).trans (length_lz78CompletedPhrases_le w)

end LZ78Counts

end Papers.arxiv_2501_10609
