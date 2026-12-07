module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Luis Vaz Mayato,
   "Environment-Sensitive Lexicographic Disambiguation for Contextual Parsing",
   arXiv:2607.07728, https://arxiv.org/abs/2607.07728. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07728.Model
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# Lexicographic Disambiguation Algorithm, Uniqueness, Termination, and Determinism

This module formalizes Section 3 ("The Algorithm", `main.tex:141-190`) and Sections 4.1, 4.3, and
4.4 ("Theorem: Uniqueness of Selected Derivation", "Termination", and "Determinism",
`main.tex:193-198, 209-226`) of `arXiv:2607.07728`.

## Main definitions

* `Papers.arxiv_2607_07728.tournamentStep`, `Papers.arxiv_2607_07728.tournamentFold`:
  Pairwise tournament winner selection (Section 3.2 steps (d)-(e), `main.tex:165-166`).
* `Papers.arxiv_2607_07728.solveRound`, `Papers.arxiv_2607_07728.solveLoop`,
  `Papers.arxiv_2607_07728.solveCandidates`: Lexicographic candidate elimination `Z`
  (Section 3.2 steps (a)-(g), `main.tex:158-170`).
* `Papers.arxiv_2607_07728.IsLexMax`: Specification of the unique lexicographic maximum
  derivation under `≺_C`.
* `Papers.arxiv_2607_07728.buildFuel`, `Papers.arxiv_2607_07728.runFuel`: Fuel-indexed
  build (`U`) and solver run (`R`) defined on arbitrary (including cyclic) SPPFs.
* `Papers.arxiv_2607_07728.exploreBuild`, `Papers.arxiv_2607_07728.build`,
  `Papers.arxiv_2607_07728.run`: Total solver operations on well-formed SPPFs.

## Main results

* `Papers.arxiv_2607_07728.tournamentFold_perm_invariant`: Order and initial-winner
  independence of tournament selection (`main.tex:165` and footnote).
* `Papers.arxiv_2607_07728.solveCandidates_eq_some_of_isLexMax` and
  `Papers.arxiv_2607_07728.solveCandidates_perm_invariant`: **Theorem 4.1** — `Z` returns the
  unique lexicographic maximum derivation under `≺_C`, independently of candidate iteration order
  (`main.tex:193-198`).
* `Papers.arxiv_2607_07728.buildFuel_terminates_of_wellFormed` and
  `Papers.arxiv_2607_07728.runFuel_terminates_of_wellFormed`: **Section 4.3** — guaranteed
  termination on well-formed (finite, acyclic) SPPFs (`main.tex:209-219`).
* `Papers.arxiv_2607_07728.buildFuel_selfLoop_diverges` and
  `Papers.arxiv_2607_07728.runFuel_terminates_despite_unreachable_cycle`: Divergence on a
  reachable self-loop and a counterexample showing that the literal converse of the "iff" remark
  at `main.tex:219` fails when a cycle is unreachable from the start backpointer.
* `Papers.arxiv_2607_07728.build_false_preserves_ctx`,
  `Papers.arxiv_2607_07728.build_enum_independent`, and
  `Papers.arxiv_2607_07728.run_enum_independent`: Side-effect freedom of exploratory builds
  and full determinism of `U` and `R` (**Section 4.4**, `main.tex:221-226`).
-/

public section

namespace Papers.arxiv_2607_07728

variable {BP Node Ctx : Type*}

/-! ### Candidate Enumeration & Separation Hypotheses -/

/-- A valid deterministic enumeration of the finite derivation sets of `B` (abstracting any
iteration order over `HashSet<Vec<Backpointer>>` in `main.tex:466`). -/
def IsValidEnum (B : SPPF BP) (enum : BP → List (List BP)) : Prop :=
  ∀ h ∈ B.nodes, (enum h).Nodup ∧ ∀ d, d ∈ enum h ↔ d ∈ B.derivs h

/-- Constructor lemma for `IsValidEnum`. -/
theorem isValidEnum_of_forall {B : SPPF BP} {enum : BP → List (List BP)}
    (h : ∀ u ∈ B.nodes, (enum u).Nodup ∧ ∀ d, d ∈ enum u ↔ d ∈ B.derivs u) :
    IsValidEnum B enum :=
  h

/-- Every candidate list produced by a valid enumeration has no duplicates. -/
theorem IsValidEnum.nodup {B : SPPF BP} {enum : BP → List (List BP)}
    (hE : IsValidEnum B enum) {h : BP} (hh : h ∈ B.nodes) : (enum h).Nodup :=
  (hE h hh).1

/-- Membership equivalence for a valid enumeration. -/
theorem IsValidEnum.mem_iff {B : SPPF BP} {enum : BP → List (List BP)}
    (hE : IsValidEnum B enum) {h : BP} (hh : h ∈ B.nodes) (d : List BP) :
    d ∈ enum h ↔ d ∈ B.derivs h :=
  (hE h hh).2 d

/-- The candidate list length in a valid enumeration equals `(B.derivs h).card`. -/
theorem IsValidEnum.length_eq_card {B : SPPF BP} {enum : BP → List (List BP)}
    (hE : IsValidEnum B enum) {h : BP} (hh : h ∈ B.nodes) :
    (enum h).length = (B.derivs h).card := by
  classical
  rw [← List.toFinset_card_of_nodup (hE.nodup hh)]
  congr 1
  ext d
  simp [hE.mem_iff hh]

/-- Every SPPF admits a valid candidate enumeration. -/
theorem exists_isValidEnum (B : SPPF BP) : ∃ enum : BP → List (List BP), IsValidEnum B enum := by
  classical
  refine ⟨fun h => (B.derivs h).toList, fun h _ => ?_⟩
  exact ⟨Finset.nodup_toList _, fun d => Finset.mem_toList⟩

/-- Distinct backpointers appearing at the same position of two derivations of the same node
`h ∈ B.nodes` build distinct AST nodes, ensuring `List.Lex (S.lt c)` induces a strict total order
over the derivations of `h` (`main.tex:167, 197`). -/
def SeparatesCompetingBackpointers (B : SPPF BP) (S : DisambiguationSpec BP Node Ctx) : Prop :=
  ∀ h ∈ B.nodes, ∀ d₁ ∈ B.derivs h, ∀ d₂ ∈ B.derivs h, ∀ i : ℕ,
    ∀ bp₁ bp₂ : BP, d₁[i]? = some bp₁ → d₂[i]? = some bp₂ → bp₁ ≠ bp₂ →
      ∀ l₁ l₂ : List Node, S.buildNode bp₁ l₁ ≠ S.buildNode bp₂ l₂

/-- Constructor lemma for `SeparatesCompetingBackpointers`. -/
theorem separatesCompetingBackpointers_of_forall {B : SPPF BP}
    {S : DisambiguationSpec BP Node Ctx}
    (h : ∀ u ∈ B.nodes, ∀ d₁ ∈ B.derivs u, ∀ d₂ ∈ B.derivs u, ∀ i : ℕ,
      ∀ bp₁ bp₂ : BP, d₁[i]? = some bp₁ → d₂[i]? = some bp₂ → bp₁ ≠ bp₂ →
        ∀ l₁ l₂ : List Node, S.buildNode bp₁ l₁ ≠ S.buildNode bp₂ l₂) :
    SeparatesCompetingBackpointers B S :=
  h

/-- If `eval` always returns a node built by `S.buildNode bp _`, then
`SeparatesCompetingBackpointers` implies `List.map eval` is injective on `B.derivs h`. -/
theorem SeparatesCompetingBackpointers.injOn_map {B : SPPF BP}
    {S : DisambiguationSpec BP Node Ctx} (hSep : SeparatesCompetingBackpointers B S)
    {h : BP} (hh : h ∈ B.nodes) {eval : BP → Node}
    (heval : ∀ bp ∈ B.nodes, ∃ l : List Node, eval bp = S.buildNode bp l) :
    Set.InjOn (List.map eval) (B.derivs h : Set (List BP)) := by
  intro d₁ hd₁ d₂ hd₂ hmap
  have hlen : d₁.length = d₂.length := by
    have := congrArg List.length hmap
    simpa only [List.length_map] using this
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hget : eval d₁[i] = eval d₂[i] := by
    have h0 := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at h0
    exact h0
  by_contra hne
  have hbp₁ : d₁[i] ∈ B.nodes := B.closed h hh d₁ hd₁ d₁[i] (List.getElem_mem hi₁)
  have hbp₂ : d₂[i] ∈ B.nodes := B.closed h hh d₂ hd₂ d₂[i] (List.getElem_mem hi₂)
  obtain ⟨l₁, hl₁⟩ := heval d₁[i] hbp₁
  obtain ⟨l₂, hl₂⟩ := heval d₂[i] hbp₂
  exact hSep h hh d₁ hd₁ d₂ hd₂ i d₁[i] d₂[i]
    (List.getElem?_eq_getElem hi₁) (List.getElem?_eq_getElem hi₂) hne l₁ l₂
    (hl₁.symm.trans (hget.trans hl₂))

/-! ### Tournament Winner Selection (§3.2 steps (d)–(e), `main.tex:165–166`) -/

/-- One pairwise tournament comparison (`main.tex:166`): keep `winner` if `choose winner contender`
returns `true`, otherwise replace it with `contender`. -/
def tournamentStep (choose : Node → Node → Bool) (winner contender : Node) : Node :=
  if choose winner contender then winner else contender

/-- Tournament elimination over a nonempty list of contenders starting from `init`
(`main.tex:165-166`). -/
def tournamentFold (choose : Node → Node → Bool) (init : Node) (rest : List Node) : Node :=
  rest.foldl (tournamentStep choose) init

@[simp]
theorem tournamentFold_nil (choose : Node → Node → Bool) (init : Node) :
    tournamentFold choose init [] = init := by
  unfold tournamentFold; rfl

@[simp]
theorem tournamentFold_cons (choose : Node → Node → Bool) (init y : Node) (ys : List Node) :
    tournamentFold choose init (y :: ys) =
      tournamentFold choose (tournamentStep choose init y) ys := by
  unfold tournamentFold; rfl

/-- When `choose winner contender = true`, `tournamentStep` retains `winner`. -/
theorem tournamentStep_of_true {choose : Node → Node → Bool} {winner contender : Node}
    (h : choose winner contender = true) :
    tournamentStep choose winner contender = winner := by
  simp [tournamentStep, h]

/-- When `choose winner contender = false`, `tournamentStep` selects `contender`. -/
theorem tournamentStep_of_false {choose : Node → Node → Bool} {winner contender : Node}
    (h : choose winner contender = false) :
    tournamentStep choose winner contender = contender := by
  simp [tournamentStep, h]

/-- One tournament step returns either `winner` or `contender`. -/
theorem tournamentStep_eq_or (choose : Node → Node → Bool) (winner contender : Node) :
    tournamentStep choose winner contender = winner ∨
    tournamentStep choose winner contender = contender := by
  unfold tournamentStep
  cases choose winner contender <;> simp

/-- Under a well-behaved chooser, `tournamentStep` returns the `≺_c`-maximum of its two
arguments. -/
theorem tournamentStep_ge {S : DisambiguationSpec BP Node Ctx} {c : Ctx}
    (hW : S.IsWellBehavedChooser c) (winner contender : Node) :
    (winner = tournamentStep (S.choose c) winner contender ∨
      S.lt c winner (tournamentStep (S.choose c) winner contender)) ∧
    (contender = tournamentStep (S.choose c) winner contender ∨
      S.lt c contender (tournamentStep (S.choose c) winner contender)) := by
  unfold tournamentStep
  cases hch : S.choose c winner contender with
  | true =>
    refine ⟨Or.inl rfl, ?_⟩
    by_cases heq : winner = contender
    · exact Or.inl heq.symm
    · exact Or.inr (hW.lt_of_choose_true heq hch)
  | false =>
    by_cases heq : winner = contender
    · simp [heq]
    · simp [S.lt_of_choose_false c heq hch]

/-- The winner produced by `tournamentFold` belongs to `init :: rest`. -/
theorem tournamentFold_mem (choose : Node → Node → Bool) (init : Node) (rest : List Node) :
    tournamentFold choose init rest ∈ init :: rest := by
  induction rest generalizing init with
  | nil => simp [tournamentFold]
  | cons x xs ih =>
    simp only [tournamentFold, List.foldl_cons] at ih ⊢
    have hmem := ih (tournamentStep choose init x)
    simp only [List.mem_cons] at hmem ⊢
    rcases hmem with h | h
    · rcases tournamentStep_eq_or choose init x with hstep | hstep
      · exact Or.inl (h.trans hstep)
      · exact Or.inr (Or.inl (h.trans hstep))
    · exact Or.inr (Or.inr h)

/-- Under a well-behaved chooser, `tournamentFold` returns the `≺_c`-maximum of `init :: rest`. -/
theorem tournamentFold_isMax {S : DisambiguationSpec BP Node Ctx} {c : Ctx}
    (hW : S.IsWellBehavedChooser c) (init : Node) (rest : List Node) :
    tournamentFold (S.choose c) init rest ∈ init :: rest ∧
    ∀ x ∈ init :: rest,
      x = tournamentFold (S.choose c) init rest ∨
      S.lt c x (tournamentFold (S.choose c) init rest) := by
  refine ⟨tournamentFold_mem (S.choose c) init rest, ?_⟩
  induction rest generalizing init with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    exact Or.inl hx
  | cons y ys ih =>
    intro x hx
    set s := tournamentStep (S.choose c) init y
    have ihs := ih s
    have hfold : tournamentFold (S.choose c) init (y :: ys) = tournamentFold (S.choose c) s ys :=
      rfl
    rw [hfold]
    have hs_ge := tournamentStep_ge hW init y
    have hs_le_w : s = tournamentFold (S.choose c) s ys ∨
        S.lt c s (tournamentFold (S.choose c) s ys) := ihs s (by simp)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hys
    · rcases hs_ge.1 with h1 | h1
      · rwa [h1]
      · rcases hs_le_w with h2 | h2
        · exact Or.inr (h2 ▸ h1)
        · exact Or.inr (hW.trans h1 h2)
    · rcases hs_ge.2 with h1 | h1
      · rwa [h1]
      · rcases hs_le_w with h2 | h2
        · exact Or.inr (h2 ▸ h1)
        · exact Or.inr (hW.trans h1 h2)
    · exact ihs x (by simp [hys])

/-- **Tournament initial-winner and order independence (`main.tex:165` + footnote)**: any two
nonempty contender lists containing the same set of elements yield the exact same tournament
winner under a well-behaved chooser. -/
theorem tournamentFold_perm_invariant {S : DisambiguationSpec BP Node Ctx} {c : Ctx}
    (hW : S.IsWellBehavedChooser c) {a₁ a₂ : Node} {l₁ l₂ : List Node}
    (heq : ∀ x, x ∈ a₁ :: l₁ ↔ x ∈ a₂ :: l₂) :
    tournamentFold (S.choose c) a₁ l₁ = tournamentFold (S.choose c) a₂ l₂ := by
  obtain ⟨hw₁_mem, hw₁_max⟩ := tournamentFold_isMax hW a₁ l₁
  obtain ⟨hw₂_mem, hw₂_max⟩ := tournamentFold_isMax hW a₂ l₂
  have h1 := hw₂_max _ ((heq _).mp hw₁_mem)
  have h2 := hw₁_max _ ((heq _).mpr hw₂_mem)
  rcases h1 with h | hlt1
  · exact h
  · rcases h2 with h | hlt2
    · exact h.symm
    · exact (hW.asymm hlt1 hlt2).elim

/-! ### Lexicographic Candidate Elimination `Z` (§3.2 steps (a)–(g), §4.1) -/

/-- Specification of the unique lexicographic maximum derivation `dStar` in a finite candidate
set `D` under `List.Lex (S.lt c)` evaluated via `eval` (`main.tex:168, 195`). -/
def IsLexMax (S : DisambiguationSpec BP Node Ctx) (c : Ctx) (eval : BP → Node)
    (D : Finset (List BP)) (dStar : List BP) : Prop :=
  dStar ∈ D ∧ ∀ d ∈ D, d ≠ dStar → List.Lex (S.lt c) (d.map eval) (dStar.map eval)

/-- A lexicographic maximum belongs to `D`. -/
theorem IsLexMax.mem {S : DisambiguationSpec BP Node Ctx} {c : Ctx} {eval : BP → Node}
    {D : Finset (List BP)} {dStar : List BP} (h : IsLexMax S c eval D dStar) : dStar ∈ D :=
  h.1

/-- Uniqueness of a lexicographic maximum under a well-behaved chooser. -/
theorem IsLexMax.unique {S : DisambiguationSpec BP Node Ctx} {c : Ctx}
    (hW : S.IsWellBehavedChooser c) {eval : BP → Node} {D : Finset (List BP)}
    {d₁ d₂ : List BP} (h₁ : IsLexMax S c eval D d₁) (h₂ : IsLexMax S c eval D d₂) :
    d₁ = d₂ := by
  by_contra hne
  have hlt1 : List.Lex (S.lt c) (d₁.map eval) (d₂.map eval) := h₂.2 d₁ h₁.1 hne
  have hlt2 : List.Lex (S.lt c) (d₂.map eval) (d₁.map eval) := h₁.2 d₂ h₂.1 (Ne.symm hne)
  have hlex := hW.lex_isStrictTotalOrder
  exact hlex.irrefl _ (hlex.trans _ _ _ hlt1 hlt2)

/-- Existence and uniqueness of a lexicographic maximum in any nonempty finite set of derivations
whose node sequences are distinct (`main.tex:195-197`). -/
theorem existsUnique_isLexMax {S : DisambiguationSpec BP Node Ctx} {c : Ctx}
    (hW : S.IsWellBehavedChooser c) {eval : BP → Node} {D : Finset (List BP)}
    (hD : D.Nonempty) (hInj : Set.InjOn (List.map eval) (D : Set (List BP))) :
    ∃! dStar : List BP, IsLexMax S c eval D dStar := by
  classical
  have hlex := hW.lex_isStrictTotalOrder
  have hex : ∃ dStar ∈ D, ∀ d ∈ D, d ≠ dStar → List.Lex (S.lt c) (d.map eval) (dStar.map eval) := by
    induction D using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hD).elim
    | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have hInj_s : Set.InjOn (List.map eval) (s : Set (List BP)) :=
          hInj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
        obtain ⟨m, hm_mem, hm_max⟩ := ih hs hInj_s
        have hne_am : a ≠ m := fun h => ha (h ▸ hm_mem)
        have hmap_ne : a.map eval ≠ m.map eval := fun h =>
          hne_am (hInj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm_mem) h)
        by_cases ham : List.Lex (S.lt c) (a.map eval) (m.map eval)
        · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun d hd hdm => ?_⟩
          rcases Finset.mem_insert.mp hd with rfl | hds
          · exact ham
          · exact hm_max d hds hdm
        · have hma : List.Lex (S.lt c) (m.map eval) (a.map eval) := by
            by_contra hma
            exact hmap_ne (hlex.trichotomous _ _ ham hma)
          refine ⟨a, Finset.mem_insert_self a s, fun d hd hda => ?_⟩
          rcases Finset.mem_insert.mp hd with rfl | hds
          · exact (hda rfl).elim
          · by_cases hdm : d = m
            · exact hdm ▸ hma
            · exact hlex.trans _ _ _ (hm_max d hds hdm) hma
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_singleton_self a, fun d hd hda =>
          (hda (Finset.mem_singleton.mp hd)).elim⟩
  obtain ⟨dStar, hdStar_mem, hdStar_max⟩ := hex
  exact ⟨dStar, ⟨hdStar_mem, hdStar_max⟩, fun d hd => (hd.unique hW ⟨hdStar_mem, hdStar_max⟩)⟩

/-- One index-`i` elimination round of `Z` (`main.tex:162-167`):
(b) discard derivations with no backpointer at index `i`,
(c) build backpointers at index `i` with `eval`,
(d)-(e) run `tournamentFold` with `choose` to find the winning node `w`,
(f) keep candidates whose built node at index `i` equals `w`. -/
def solveRound [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Node)
    (i : ℕ) (cands : List (List BP)) : List (List BP) :=
  let active := cands.filter (fun d => decide (i < d.length))
  match active.filterMap (fun d => (d[i]?).map eval) with
  | [] => []
  | n₀ :: rest =>
    let w := tournamentFold choose n₀ rest
    active.filter (fun d =>
      match d[i]? with
      | some bp => decide (eval bp = w)
      | none => false)

/-- Iterates `solveRound` over indices `i, i + 1, ...` for up to `steps` rounds, returning
immediately as soon as a single candidate remains (`main.tex:161-169`). -/
def solveLoop [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Node) :
    ℕ → ℕ → List (List BP) → Option (List BP)
  | _, _, [] => none
  | _, _, [d] => some d
  | 0, _, _ => none
  | steps + 1, i, cands =>
    solveLoop choose eval steps (i + 1) (solveRound choose eval i cands)

/-- Maximum derivation length among a list of candidate derivations. -/
def maxCandLen (cands : List (List BP)) : ℕ :=
  cands.foldl (fun acc d => max acc d.length) 0

private theorem maxCandLen_aux_ge (cands : List (List BP)) (init : ℕ) :
    init ≤ cands.foldl (fun acc d => max acc d.length) init ∧
    ∀ d ∈ cands, d.length ≤ cands.foldl (fun acc d => max acc d.length) init := by
  induction cands generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init a.length)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hdl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 d hdl

/-- Every candidate in `cands` has length at most `maxCandLen cands`. -/
theorem length_le_maxCandLen {cands : List (List BP)} {d : List BP} (hd : d ∈ cands) :
    d.length ≤ maxCandLen cands :=
  (maxCandLen_aux_ge cands 0).2 d hd

/-- If every candidate in `cands` has length at most `r`, then `maxCandLen cands ≤ r`. -/
theorem maxCandLen_le_of_forall {cands : List (List BP)} {r : ℕ}
    (hr : ∀ d ∈ cands, d.length ≤ r) : maxCandLen cands ≤ r := by
  have aux : ∀ (l : List (List BP)), (∀ d ∈ l, d.length ≤ r) →
      ∀ init ≤ r, l.foldl (fun acc d => max acc d.length) init ≤ r := by
    intro l
    induction l with
    | nil => intro _ init hinit; exact hinit
    | cons d ds ih =>
      intro hl init hinit
      simp only [List.foldl_cons]
      exact ih (fun x hx => hl x (by simp [hx])) (max init d.length)
        (max_le hinit (hl d (by simp)))
  exact aux cands hr 0 (Nat.zero_le r)

/-- Equation lemma for `solveRound` when no active candidate has an index-`i` backpointer. -/
theorem solveRound_of_filterMap_nil [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (i : ℕ) (cands : List (List BP))
    (h : ((cands.filter (fun d => decide (i < d.length))).filterMap
      (fun d => (d[i]?).map eval)) = []) :
    solveRound choose eval i cands = [] := by
  simp [solveRound, h]

/-- Equation lemma for `solveRound` when the index-`i` built nodes list is `n₀ :: rest`. -/
theorem solveRound_of_filterMap_cons [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (i : ℕ) (cands : List (List BP)) (n₀ : Node) (rest : List Node)
    (h : ((cands.filter (fun d => decide (i < d.length))).filterMap
      (fun d => (d[i]?).map eval)) = n₀ :: rest) :
    solveRound choose eval i cands =
      (cands.filter (fun d => decide (i < d.length))).filter (fun d =>
        match d[i]? with
        | some bp => decide (eval bp = tournamentFold choose n₀ rest)
        | none => false) := by
  simp only [solveRound, h]
  rfl

/-- Every candidate surviving `solveRound` belonged to `cands`. -/
theorem solveRound_subset [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (i : ℕ) (cands : List (List BP)) {d : List BP}
    (hd : d ∈ solveRound choose eval i cands) : d ∈ cands := by
  simp only [solveRound] at hd
  set active := cands.filter (fun d => decide (i < d.length))
  cases hfm : active.filterMap (fun d => (d[i]?).map eval) with
  | nil => rw [hfm] at hd; simp at hd
  | cons n₀ rest =>
    rw [hfm] at hd
    exact (List.mem_filter.mp (List.mem_filter.mp hd).1).1

/-- `solveRound` never increases the number of candidates. -/
theorem solveRound_length_le [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (i : ℕ) (cands : List (List BP)) :
    (solveRound choose eval i cands).length ≤ cands.length := by
  simp only [solveRound]
  set active := cands.filter (fun d => decide (i < d.length))
  have hact : active.length ≤ cands.length := List.length_filter_le _ _
  cases active.filterMap (fun d => (d[i]?).map eval) with
  | nil => exact Nat.zero_le _
  | cons n₀ rest => exact le_trans (List.length_filter_le _ _) hact

@[simp]
theorem solveLoop_nil [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Node)
    (steps i : ℕ) : solveLoop choose eval steps i [] = none := by
  cases steps <;> simp [solveLoop]

@[simp]
theorem solveLoop_singleton [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Node)
    (steps i : ℕ) (d : List BP) : solveLoop choose eval steps i [d] = some d := by
  cases steps <;> simp [solveLoop]

@[simp]
theorem solveLoop_zero_cons_cons [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (i : ℕ) (a b : List BP) (rest : List (List BP)) :
    solveLoop choose eval 0 i (a :: b :: rest) = none := by
  unfold solveLoop; rfl

@[simp]
theorem solveLoop_succ_cons_cons [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (s i : ℕ) (a b : List BP) (rest : List (List BP)) :
    solveLoop choose eval (s + 1) i (a :: b :: rest) =
      solveLoop choose eval s (i + 1) (solveRound choose eval i (a :: b :: rest)) := by
  conv_lhs => unfold solveLoop

/-- The `Z` (Solve) procedure selecting one derivation from candidate list `cands`
(`main.tex:158-170`). -/
def solveCandidates [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Node)
    (cands : List (List BP)) : Option (List BP) :=
  solveLoop choose eval (maxCandLen cands) 0 cands

/-- Equation lemma linking `solveCandidates` to `solveLoop`. -/
theorem solveCandidates_eq_solveLoop [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Node) (cands : List (List BP)) :
    solveCandidates choose eval cands = solveLoop choose eval (maxCandLen cands) 0 cands := by
  unfold solveCandidates; rfl

/-- Auxiliary lemma: if `l₁` and `l₂` agree on their first `i` elements and `i < l₁.length`,
`i < l₂.length`, then `List.Lex r l₁ l₂` with `r` irreflexive implies `l₁[i] = l₂[i]` or
`r l₁[i] l₂[i]`. -/
private theorem lex_getElem_le_of_take_eq {r : Node → Node → Prop} [Std.Irrefl r]
    {l₁ l₂ : List Node} {i : ℕ}
    (htake : l₁.take i = l₂.take i) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length)
    (hlex : List.Lex r l₁ l₂) :
    l₁[i] = l₂[i] ∨ r l₁[i] l₂[i] := by
  induction i generalizing l₁ l₂ with
  | zero =>
    cases l₁ with
    | nil => simp at hi₁
    | cons a t₁ =>
      cases l₂ with
      | nil => simp at hi₂
      | cons b t₂ =>
        cases hlex with
        | rel hr => exact Or.inr hr
        | cons _ => exact Or.inl rfl
  | succ k ih =>
    cases l₁ with
    | nil => simp at hi₁
    | cons a t₁ =>
      cases l₂ with
      | nil => simp at hi₂
      | cons b t₂ =>
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        rcases htake with ⟨rfl, htk⟩
        have hlex' : List.Lex r t₁ t₂ := (List.lex_cons_iff.mp hlex)
        exact ih htk (Nat.lt_of_succ_lt_succ hi₁) (Nat.lt_of_succ_lt_succ hi₂) hlex'

/-- Auxiliary lemma: a strict prefix is strictly smaller in `List.Lex r`. -/
private theorem lex_of_take_eq_of_length_lt {r : Node → Node → Prop}
    {l₁ l₂ : List Node} (hpref : l₁ = l₂.take l₁.length) (hlt : l₁.length < l₂.length) :
    List.Lex r l₁ l₂ := by
  have hsplit : l₂ = l₁ ++ l₂.drop l₁.length := by
    have htd := List.take_append_drop l₁.length l₂
    rw [← hpref] at htd
    exact htd.symm
  have hdrop_ne : l₂.drop l₁.length ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at this
    omega
  rw [hsplit]
  have hnil_lex : List.Lex r [] (l₂.drop l₁.length) := by
    cases h : l₂.drop l₁.length with
    | nil => exact (hdrop_ne h).elim
    | cons _ _ => exact List.Lex.nil
  simpa using List.Lex.append_left r hnil_lex l₁

private theorem eq_of_isLexMax_of_take_eq_of_length_eq
    {S : DisambiguationSpec BP Node Ctx} {c : Ctx} (hW : S.IsWellBehavedChooser c)
    {eval : BP → Node} {D : Finset (List BP)} {dStar d : List BP} {i : ℕ}
    (hMax : IsLexMax S c eval D dStar)
    (hInj : Set.InjOn (List.map eval) (D : Set (List BP)))
    (hd_in : d ∈ D) (hd_len : i ≤ d.length) (hds_eq : dStar.length = i)
    (hd_take : (d.map eval).take i = (dStar.map eval).take i) :
    d = dStar := by
  by_cases hlen_eq : d.length = i
  · have hmap_eq : d.map eval = dStar.map eval := by
      have h1 : (d.map eval).take i = d.map eval := List.take_of_length_le (by simp [hlen_eq])
      have h2 : (dStar.map eval).take i = dStar.map eval :=
        List.take_of_length_le (by simp [hds_eq])
      rw [← h1, hd_take, h2]
    exact hInj hd_in hMax.1 hmap_eq
  · have hlt : dStar.length < d.length := by omega
    have hpref : dStar.map eval = (d.map eval).take (dStar.map eval).length := by
      rw [List.length_map, hds_eq, hd_take, List.take_of_length_le (by simp [hds_eq])]
    have hlex_gt : List.Lex (S.lt c) (dStar.map eval) (d.map eval) :=
      lex_of_take_eq_of_length_lt hpref (by simpa only [List.length_map] using hlt)
    have hne : d ≠ dStar := fun h => hlen_eq (by rw [h, hds_eq])
    have hsto := hW.lex_isStrictTotalOrder
    exact (hsto.irrefl _ (hsto.trans _ _ _ hlex_gt (hMax.2 d hd_in hne))).elim

/-- Core loop-invariant theorem for `solveLoop`: starting at index `i` with a nodup candidate list
`cur ⊆ D` containing the unique lexicographic maximum `dStar` and agreeing with `dStar` on the
first `i` built nodes, `solveLoop` returns `some dStar` whenever `dStar.length ≤ i + steps`. -/
private theorem solveLoop_eq_some_of_isLexMax [DecidableEq Node]
    {S : DisambiguationSpec BP Node Ctx} {c : Ctx} (hW : S.IsWellBehavedChooser c)
    {eval : BP → Node} {D : Finset (List BP)} {dStar : List BP}
    (hMax : IsLexMax S c eval D dStar)
    (hInj : Set.InjOn (List.map eval) (D : Set (List BP))) :
    ∀ (steps i : ℕ) (cur : List (List BP)),
      cur.Nodup →
      dStar ∈ cur →
      (∀ d ∈ cur, d ∈ D) →
      (∀ d ∈ cur, i ≤ d.length ∧ (d.map eval).take i = (dStar.map eval).take i) →
      dStar.length ≤ i + steps →
      solveLoop (S.choose c) eval steps i cur = some dStar := by
  intro steps
  induction steps with
  | zero =>
    intro i cur hNodup hdStar_mem hSub hInv hBound
    have hcur_eq : ∀ d ∈ cur, d = dStar := fun d hd => by
      have hds_len : i ≤ dStar.length := (hInv dStar hdStar_mem).1
      exact eq_of_isLexMax_of_take_eq_of_length_eq hW hMax hInj (hSub d hd)
        (hInv d hd).1 (by omega) (hInv d hd).2
    cases cur with
    | nil => simp at hdStar_mem
    | cons a tl =>
      cases tl with
      | nil =>
        have ha : a = dStar := hcur_eq a (by simp)
        subst ha
        rfl
      | cons b rest =>
        have ha : a = dStar := hcur_eq a (by simp)
        have hb : b = dStar := hcur_eq b (by simp)
        have hab : a ≠ b := (List.nodup_cons.mp hNodup).1 ∘ (by intro h; simp [h])
        exact (hab (ha.trans hb.symm)).elim
  | succ s ih =>
    intro i cur hNodup hdStar_mem hSub hInv hBound
    cases cur with
    | nil => simp at hdStar_mem
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hdStar_mem
        subst hdStar_mem
        rfl
      | cons b rest =>
        set cur' := a :: b :: rest
        have hi_lt : i < dStar.length := by
          have hds_ge : i ≤ dStar.length := (hInv dStar hdStar_mem).1
          by_contra hnot
          have hex_ne : ∃ d ∈ cur', d ≠ dStar := by
            by_cases ha : a = dStar
            · refine ⟨b, by simp [cur'], ?_⟩
              intro hb
              exact (List.nodup_cons.mp hNodup).1 (by simp [ha, hb])
            · exact ⟨a, by simp [cur'], ha⟩
          obtain ⟨d, hd_mem, hd_ne⟩ := hex_ne
          exact hd_ne (eq_of_isLexMax_of_take_eq_of_length_eq hW hMax hInj (hSub d hd_mem)
            (hInv d hd_mem).1 (by omega) (hInv d hd_mem).2)
        -- Analyze `solveRound` at index `i`.
        have hstep_eq :
            solveLoop (S.choose c) eval (s + 1) i cur' =
              solveLoop (S.choose c) eval s (i + 1) (solveRound (S.choose c) eval i cur') := by
          simp [solveLoop, cur']
        rw [hstep_eq]
        set active := cur'.filter (fun d => decide (i < d.length))
        have hdStar_act : dStar ∈ active := by
          simp only [active, List.mem_filter, decide_eq_true_eq]
          exact ⟨hdStar_mem, hi_lt⟩
        set nodes := active.filterMap (fun d => (d[i]?).map eval)
        have hstar_node_mem : eval dStar[i] ∈ nodes := by
          simp only [nodes, List.mem_filterMap]
          refine ⟨dStar, hdStar_act, ?_⟩
          simp [List.getElem?_eq_getElem hi_lt]
        have hnodes_ne : nodes ≠ [] := List.ne_nil_of_mem hstar_node_mem
        cases hnodes : nodes with
        | nil => exact (hnodes_ne hnodes).elim
        | cons n₀ nrest =>
          -- Show the tournament winner over `n₀ :: nrest` equals `eval dStar[i]`.
          have hIrrefl : Std.Irrefl (S.lt c) := hW.isStrictTotalOrder.toIsStrictOrder.toIrrefl
          have hstar_max : ∀ x ∈ n₀ :: nrest, x = eval dStar[i] ∨ S.lt c x (eval dStar[i]) := by
            intro x hx
            rw [← hnodes] at hx
            simp only [nodes, List.mem_filterMap] at hx
            rcases hx with ⟨d, hd_act, hopt⟩
            simp only [active, List.mem_filter, decide_eq_true_eq] at hd_act
            rcases hd_act with ⟨hd_cur, hd_lt⟩
            rw [List.getElem?_eq_getElem hd_lt] at hopt
            simp only [Option.map_some, Option.some.injEq] at hopt
            subst hopt
            by_cases hdeq : d = dStar
            · subst hdeq; exact Or.inl rfl
            · have hlex := hMax.2 d (hSub d hd_cur) hdeq
              have htake := (hInv d hd_cur).2
              have hres := lex_getElem_le_of_take_eq htake
                (by simpa only [List.length_map] using hd_lt)
                (by simpa only [List.length_map] using hi_lt) hlex
              simpa only [List.getElem_map] using hres
          have hw_eq : tournamentFold (S.choose c) n₀ nrest = eval dStar[i] := by
            obtain ⟨hw_mem, hw_max⟩ := tournamentFold_isMax hW n₀ nrest
            have h1 := hstar_max _ hw_mem
            have h2 := hw_max _ (hnodes ▸ hstar_node_mem)
            rcases h1 with h | hlt1
            · exact h
            · rcases h2 with h | hlt2
              · exact h.symm
              · exact (hW.asymm hlt1 hlt2).elim
          have hround_eq :
              solveRound (S.choose c) eval i cur' =
                active.filter (fun d =>
                  match d[i]? with
                  | some bp => decide (eval bp = eval dStar[i])
                  | none => false) := by
            simp only [solveRound]
            change (match nodes with
              | [] => []
              | n₀ :: rest =>
                let w := tournamentFold (S.choose c) n₀ rest
                active.filter (fun d =>
                  match d[i]? with
                  | some bp => decide (eval bp = w)
                  | none => false)) = _
            rw [hnodes]
            simp only [hw_eq]
          rw [hround_eq]
          apply ih (i + 1)
          · exact (hNodup.filter _).filter _
          · simp only [List.mem_filter]
            refine ⟨hdStar_act, ?_⟩
            simp [List.getElem?_eq_getElem hi_lt]
          · intro d hd
            simp only [List.mem_filter, active] at hd
            exact hSub d hd.1.1
          · intro d hd
            simp only [List.mem_filter, active, decide_eq_true_eq] at hd
            rcases hd with ⟨⟨hd_cur, hd_lt⟩, hmatch⟩
            rw [List.getElem?_eq_getElem hd_lt] at hmatch
            simp only [decide_eq_true_eq] at hmatch
            refine ⟨Nat.succ_le_of_lt hd_lt, ?_⟩
            rw [List.take_add_one, List.take_add_one, (hInv d hd_cur).2]
            simp only [List.getElem?_map, List.getElem?_eq_getElem hd_lt,
              List.getElem?_eq_getElem hi_lt, Option.map_some, hmatch]
          · omega

/-- **Theorem 4.1 (`main.tex:193-198`) — Uniqueness of Selected Derivation**:
For any well-behaved chooser `E`, any nodup candidate list enumerating `D`, and injective
node-sequence map `d ↦ d.map eval`, `solveCandidates` returns `some dStar` where `dStar` is the
unique lexicographic maximum derivation in `D` under `≺_C`. -/
theorem solveCandidates_eq_some_of_isLexMax [DecidableEq Node]
    {S : DisambiguationSpec BP Node Ctx} {c : Ctx} (hW : S.IsWellBehavedChooser c)
    {eval : BP → Node} {D : Finset (List BP)} {cands : List (List BP)} {dStar : List BP}
    (hNodup : cands.Nodup) (hMem : ∀ d, d ∈ cands ↔ d ∈ D)
    (hInj : Set.InjOn (List.map eval) (D : Set (List BP)))
    (hMax : IsLexMax S c eval D dStar) :
    solveCandidates (S.choose c) eval cands = some dStar := by
  unfold solveCandidates
  apply solveLoop_eq_some_of_isLexMax hW hMax hInj (maxCandLen cands) 0 cands
  · exact hNodup
  · exact (hMem dStar).mpr hMax.1
  · intro d hd; exact (hMem d).mp hd
  · intro d _; exact ⟨Nat.zero_le _, by simp⟩
  · simpa using length_le_maxCandLen ((hMem dStar).mpr hMax.1)

/-- **Determinism of `Z` (`main.tex:165, 195, 221-226`)**: `solveCandidates` returns the same
unique lexicographic maximum regardless of how `D` is enumerated into a list. -/
theorem solveCandidates_perm_invariant [DecidableEq Node]
    {S : DisambiguationSpec BP Node Ctx} {c : Ctx} (hW : S.IsWellBehavedChooser c)
    {eval : BP → Node} {D : Finset (List BP)} (hD : D.Nonempty)
    (hInj : Set.InjOn (List.map eval) (D : Set (List BP)))
    {cands₁ cands₂ : List (List BP)}
    (hN₁ : cands₁.Nodup) (hM₁ : ∀ d, d ∈ cands₁ ↔ d ∈ D)
    (hN₂ : cands₂.Nodup) (hM₂ : ∀ d, d ∈ cands₂ ↔ d ∈ D) :
    solveCandidates (S.choose c) eval cands₁ = solveCandidates (S.choose c) eval cands₂ := by
  obtain ⟨dStar, hMax, _⟩ := existsUnique_isLexMax hW hD hInj
  rw [solveCandidates_eq_some_of_isLexMax hW hN₁ hM₁ hInj hMax,
      solveCandidates_eq_some_of_isLexMax hW hN₂ hM₂ hInj hMax]

/-! ### Partial-Evaluator Solve & Fuel-Indexed Recursive Build (`U`, `Z`, `R`) -/

/-- Evaluates all backpointers at index `i` of `active` using a partial evaluator `eval`,
returning `none` if any needed child build fails to terminate. -/
def evalAtIndex (eval : BP → Option Node) (i : ℕ) :
    List (List BP) → Option (List Node)
  | [] => some []
  | d :: ds =>
    match d[i]? with
    | none => evalAtIndex eval i ds
    | some bp =>
      match eval bp, evalAtIndex eval i ds with
      | some n, some rest => some (n :: rest)
      | _, _ => none

/-- Filters `active` to those derivations whose index-`i` backpointer builds to `w`, returning
`none` if any lookup fails. -/
def filterWinners [DecidableEq Node] (eval : BP → Option Node) (i : ℕ) (w : Node) :
    List (List BP) → Option (List (List BP))
  | [] => some []
  | d :: ds =>
    match d[i]? with
    | none => filterWinners eval i w ds
    | some bp =>
      match eval bp, filterWinners eval i w ds with
      | some n, some rest => some (if n = w then d :: rest else rest)
      | _, _ => none

/-- Partial-evaluator version of `solveRound`, returning `none` if an exploratory child build
diverges (runs out of fuel). -/
def solveRoundOpt [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Option Node)
    (i : ℕ) (cands : List (List BP)) : Option (List (List BP)) :=
  let active := cands.filter (fun d => decide (i < d.length))
  match evalAtIndex eval i active with
  | none => none
  | some [] => some []
  | some (n₀ :: rest) =>
    let w := tournamentFold choose n₀ rest
    filterWinners eval i w active

/-- Partial-evaluator version of `solveLoop`. -/
def solveLoopOpt [DecidableEq Node] (choose : Node → Node → Bool) (eval : BP → Option Node) :
    ℕ → ℕ → List (List BP) → Option (List BP)
  | _, _, [] => none
  | _, _, [d] => some d
  | 0, _, _ => none
  | steps + 1, i, cands =>
    match solveRoundOpt choose eval i cands with
    | none => none
    | some next => solveLoopOpt choose eval steps (i + 1) next

/-- Partial-evaluator version of `solveCandidates`. -/
def solveCandidatesOpt [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Option Node) (cands : List (List BP)) : Option (List BP) :=
  solveLoopOpt choose eval (maxCandLen cands) 0 cands

private theorem evalAtIndex_eq_some_of_total {eval : BP → Option Node} {evalT : BP → Node}
    {i : ℕ} {active : List (List BP)}
    (hT : ∀ d ∈ active, ∀ bp, d[i]? = some bp → eval bp = some (evalT bp)) :
    evalAtIndex eval i active = some (active.filterMap (fun d => (d[i]?).map evalT)) := by
  induction active with
  | nil => rfl
  | cons d ds ih =>
    have hT_ds : ∀ d' ∈ ds, ∀ bp, d'[i]? = some bp → eval bp = some (evalT bp) :=
      fun d' hd' => hT d' (by simp [hd'])
    have ih' := ih hT_ds
    simp only [evalAtIndex, List.filterMap_cons]
    cases hget : d[i]? with
    | none =>
      simp only [Option.map_none]
      exact ih'
    | some bp =>
      dsimp only
      rw [hT d (by simp) bp hget, ih']
      rfl

private theorem filterWinners_eq_some_of_total [DecidableEq Node]
    {eval : BP → Option Node} {evalT : BP → Node} {i : ℕ} {w : Node} {active : List (List BP)}
    (hLen : ∀ d ∈ active, i < d.length)
    (hT : ∀ d ∈ active, ∀ bp, d[i]? = some bp → eval bp = some (evalT bp)) :
    filterWinners eval i w active =
      some (active.filter (fun d =>
        match d[i]? with
        | some bp => decide (evalT bp = w)
        | none => false)) := by
  induction active with
  | nil => rfl
  | cons d ds ih =>
    have hLen_ds : ∀ d' ∈ ds, i < d'.length := fun d' hd' => hLen d' (by simp [hd'])
    have hT_ds : ∀ d' ∈ ds, ∀ bp, d'[i]? = some bp → eval bp = some (evalT bp) :=
      fun d' hd' => hT d' (by simp [hd'])
    have ih' := ih hLen_ds hT_ds
    have hd_lt : i < d.length := hLen d (by simp)
    simp only [filterWinners, List.filter_cons]
    rw [List.getElem?_eq_getElem hd_lt]
    dsimp only
    rw [hT d (by simp) d[i] (List.getElem?_eq_getElem hd_lt), ih']
    by_cases heq : evalT d[i] = w <;> simp [heq]

/-- Whenever `eval` succeeds with `evalT` on every backpointer occurring in `cands`,
`solveCandidatesOpt` agrees identically with `solveCandidates`. -/
theorem solveCandidatesOpt_eq_solveCandidates [DecidableEq Node]
    {choose : Node → Node → Bool} {eval : BP → Option Node} {evalT : BP → Node}
    {cands : List (List BP)}
    (hT : ∀ d ∈ cands, ∀ bp ∈ d, eval bp = some (evalT bp)) :
    solveCandidatesOpt choose eval cands = solveCandidates choose evalT cands := by
  suffices h : ∀ (steps i : ℕ) (cur : List (List BP)),
      (∀ d ∈ cur, ∀ bp ∈ d, eval bp = some (evalT bp)) →
      solveLoopOpt choose eval steps i cur = solveLoop choose evalT steps i cur by
    exact h (maxCandLen cands) 0 cands hT
  intro steps
  induction steps with
  | zero =>
    intro i cur _
    cases cur with
    | nil => rfl
    | cons a tl => cases tl <;> rfl
  | succ s ih =>
    intro i cur hcur
    cases cur with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        set cur' := a :: b :: rest
        set active := cur'.filter (fun d => decide (i < d.length))
        have hActT : ∀ d ∈ active, ∀ bp, d[i]? = some bp → eval bp = some (evalT bp) := by
          intro d hd bp hget
          have hd_cur : d ∈ cur' := (List.mem_filter.mp hd).1
          exact hcur d hd_cur bp (List.mem_of_getElem? hget)
        have hActLen : ∀ d ∈ active, i < d.length := by
          intro d hd
          exact decide_eq_true_eq.mp (List.mem_filter.mp hd).2
        have heval_eq := evalAtIndex_eq_some_of_total hActT
        have hround :
            solveRoundOpt choose eval i cur' = some (solveRound choose evalT i cur') := by
          simp only [solveRoundOpt, solveRound]
          change (match evalAtIndex eval i active with
            | none => none
            | some [] => some []
            | some (n₀ :: rest) =>
              filterWinners eval i (tournamentFold choose n₀ rest) active) = _
          rw [heval_eq]
          cases hfm : active.filterMap (fun d => (d[i]?).map evalT) with
          | nil => rfl
          | cons n₀ nrest =>
            exact filterWinners_eq_some_of_total hActLen hActT
        change (match solveRoundOpt choose eval i cur' with
          | none => none
          | some next => solveLoopOpt choose eval s (i + 1) next) =
          solveLoop choose evalT s (i + 1) (solveRound choose evalT i cur')
        rw [hround]
        apply ih (i + 1)
        intro d hd bp hbp
        have hd_cur : d ∈ cur' := by
          simp only [solveRound] at hd
          change d ∈ (match active.filterMap (fun d => (d[i]?).map evalT) with
            | [] => []
            | n₀ :: rest =>
              active.filter (fun d =>
                match d[i]? with
                | some bp => decide (evalT bp = tournamentFold choose n₀ rest)
                | none => false)) at hd
          cases hfm : active.filterMap (fun d => (d[i]?).map evalT) with
          | nil => rw [hfm] at hd; simp at hd
          | cons n₀ nrest =>
            rw [hfm] at hd
            exact (List.mem_filter.mp (List.mem_filter.mp hd).1).1
        exact hcur d hd_cur bp hbp

/-- Equation lemma for `solveCandidatesOpt` on a singleton candidate list. -/
theorem solveCandidatesOpt_singleton [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Option Node) (d : List BP) :
    solveCandidatesOpt choose eval [d] = some d := by
  unfold solveCandidatesOpt maxCandLen
  cases h : List.foldl (fun acc (x : List BP) => max acc x.length) 0 [d] <;>
    simp [solveLoopOpt]

/-- Equation lemma for `solveCandidatesOpt` on two derivations that already diverge at index 0. -/
theorem solveCandidatesOpt_pair_head [DecidableEq Node] (choose : Node → Node → Bool)
    (eval : BP → Option Node) {bp₁ bp₂ : BP} {t₁ t₂ : List BP} {n₁ n₂ : Node}
    (h₁ : eval bp₁ = some n₁) (h₂ : eval bp₂ = some n₂) (hne : n₁ ≠ n₂) :
    solveCandidatesOpt choose eval [bp₁ :: t₁, bp₂ :: t₂] =
      some (if choose n₁ n₂ then bp₁ :: t₁ else bp₂ :: t₂) := by
  have hml : 1 ≤ maxCandLen [bp₁ :: t₁, bp₂ :: t₂] := by
    have := length_le_maxCandLen (cands := [bp₁ :: t₁, bp₂ :: t₂]) (d := bp₁ :: t₁) (by simp)
    simp at this
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hml
  unfold solveCandidatesOpt
  rw [hk]
  simp only [solveLoopOpt, solveRoundOpt, List.filter_cons, List.filter_nil, List.length_cons,
    Nat.zero_lt_succ, decide_true, ↓reduceIte]
  have hev : evalAtIndex eval 0 [bp₁ :: t₁, bp₂ :: t₂] = some [n₁, n₂] := by
    simp [evalAtIndex, h₁, h₂]
  rw [hev]
  simp only [tournamentFold_cons, tournamentFold_nil, tournamentStep]
  cases choose n₁ n₂ with
  | true =>
    have hf : filterWinners eval 0 n₁ [bp₁ :: t₁, bp₂ :: t₂] = some [bp₁ :: t₁] := by
      simp [filterWinners, h₁, h₂, hne.symm]
    simp [hf, solveLoopOpt]
  | false =>
    have hf : filterWinners eval 0 n₂ [bp₁ :: t₁, bp₂ :: t₂] = some [bp₂ :: t₂] := by
      simp [filterWinners, h₁, h₂, hne]
    simp [hf, solveLoopOpt]

/-- Builds a list of child backpointers sequentially from left to right, threading context `c`
when `definitive = true` and keeping `c` unchanged when `definitive = false` (`main.tex:131-140,
153-156`). -/
def buildChildrenAux (step : BP → Ctx → Bool → Option (Ctx × Node))
    (definitive : Bool) : List BP → Ctx → Option (Ctx × List Node)
  | [], c => some (c, [])
  | bp :: bps, c =>
    match step bp c definitive with
    | none => none
    | some (c₁, n) =>
      let cNext := if definitive then c₁ else c
      match buildChildrenAux step definitive bps cNext with
      | none => none
      | some (c₂, ns) => some (c₂, n :: ns)

@[simp]
theorem buildChildrenAux_nil (step : BP → Ctx → Bool → Option (Ctx × Node))
    (definitive : Bool) (c : Ctx) :
    buildChildrenAux step definitive [] c = some (c, []) := by
  unfold buildChildrenAux; rfl

@[simp]
theorem buildChildrenAux_cons (step : BP → Ctx → Bool → Option (Ctx × Node))
    (definitive : Bool) (bp : BP) (bps : List BP) (c : Ctx) :
    buildChildrenAux step definitive (bp :: bps) c =
      match step bp c definitive with
      | none => none
      | some (c₁, n) =>
        match buildChildrenAux step definitive bps (if definitive then c₁ else c) with
        | none => none
        | some (c₂, ns) => some (c₂, n :: ns) := by
  conv_lhs => unfold buildChildrenAux
  rfl

/-- Fuel-indexed recursive build function `U : H × C × d → C_{(+)} × N` (`main.tex:153-156`).
Works on arbitrary (possibly cyclic) SPPFs so both termination on well-formed SPPFs and
divergence on cyclic SPPFs can be proved on the same operational semantics. -/
def buildFuel [DecidableEq Node] (B : SPPF BP) (S : DisambiguationSpec BP Node Ctx)
    (enum : BP → List (List BP)) : ℕ → BP → Ctx → Bool → Option (Ctx × Node)
  | 0, _, _, _ => none
  | fuel + 1, h, c, definitive =>
    let evalChild : BP → Option Node := fun bp =>
      (buildFuel B S enum fuel bp c false).map Prod.snd
    match solveCandidatesOpt (S.choose c) evalChild (enum h) with
    | none => none
    | some d =>
      match buildChildrenAux (buildFuel B S enum fuel) definitive d c with
      | none => none
      | some (c', childNodes) =>
        let node := S.buildNode h childNodes
        let cOut := if definitive then S.updateCtx h node c' else c
        some (cOut, node)

/-- Fuel-indexed solver run function `R : B × C₀ → C_f × N_S` starting definitively at `B.start`
(`main.tex:146-148`). -/
def runFuel [DecidableEq Node] (B : SPPF BP) (S : DisambiguationSpec BP Node Ctx)
    (enum : BP → List (List BP)) (fuel : ℕ) (c₀ : Ctx) : Option (Ctx × Node) :=
  buildFuel B S enum fuel B.start c₀ true

/-- Exploratory builds (`definitive = false`) never mutate the context (`main.tex:154, 232`). -/
theorem buildFuel_false_preserves_ctx [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP))
    (fuel : ℕ) (h : BP) (c c' : Ctx) (n : Node)
    (heq : buildFuel B S enum fuel h c false = some (c', n)) :
    c' = c := by
  cases fuel with
  | zero => simp [buildFuel] at heq
  | succ f =>
    simp only [buildFuel] at heq
    cases hs : solveCandidatesOpt (S.choose c)
      (fun bp => (buildFuel B S enum f bp c false).map Prod.snd) (enum h) with
    | none => rw [hs] at heq; simp at heq
    | some d =>
      rw [hs] at heq
      dsimp only at heq
      cases hb : buildChildrenAux (buildFuel B S enum f) false d c with
      | none => rw [hb] at heq; simp at heq
      | some res =>
        rw [hb] at heq
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
        exact heq.1.symm

/-! ### Termination & Canonical Fuel-Free Operations on Well-Formed SPPFs (§4.3–§4.4) -/

private theorem buildChildrenAux_eq_some_of_agree
    {step₁ step₂ : BP → Ctx → Bool → Option (Ctx × Node)} {definitive : Bool}
    {bps : List BP} {c : Ctx}
    (hAgree : ∀ bp ∈ bps, ∀ c', ∃ res, step₁ bp c' definitive = some res ∧
      step₂ bp c' definitive = some res) :
    ∃ res, buildChildrenAux step₁ definitive bps c = some res ∧
      buildChildrenAux step₂ definitive bps c = some res := by
  induction bps generalizing c with
  | nil => exact ⟨(c, []), rfl, rfl⟩
  | cons bp rest ih =>
    obtain ⟨⟨c₁, n⟩, h1, h2⟩ := hAgree bp (by simp) c
    have hRest : ∀ bp' ∈ rest, ∀ c', ∃ res, step₁ bp' c' definitive = some res ∧
        step₂ bp' c' definitive = some res :=
      fun bp' hbp' => hAgree bp' (by simp [hbp'])
    obtain ⟨⟨c₂, ns⟩, hr1, hr2⟩ := ih (c := if definitive then c₁ else c) hRest
    refine ⟨(c₂, n :: ns), ?_, ?_⟩
    · simp only [buildChildrenAux, h1, hr1]
    · simp only [buildChildrenAux, h2, hr2]

/-- Core rank-indexed induction proving simultaneously:
1. Termination for every `fuel > rank h`;
2. Exact fuel stabilization (`fuel₁, fuel₂ > rank h` yield identical results);
3. Enumeration independence (`enum₁, enum₂` valid enumerations yield identical results);
4. Every built node has the form `S.buildNode h childNodes`. -/
private theorem buildFuel_terminates_and_invariant_aux [DecidableEq Node]
    {B : SPPF BP} {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c)
    (hSep : SeparatesCompetingBackpointers B S)
    {enum₁ enum₂ : BP → List (List BP)}
    (hE₁ : IsValidEnum B enum₁) (hE₂ : IsValidEnum B enum₂)
    {rank : BP → ℕ} (hRank : ∀ c h, B.ChildEdge c h → rank c < rank h) :
    ∀ (m : ℕ) (h : BP), h ∈ B.nodes → rank h ≤ m →
      ∀ (fuel₁ fuel₂ : ℕ), rank h < fuel₁ → rank h < fuel₂ →
      ∀ (c : Ctx) (definitive : Bool),
        ∃ cOut : Ctx, ∃ childNodes : List Node,
          buildFuel B S enum₁ fuel₁ h c definitive = some (cOut, S.buildNode h childNodes) ∧
          buildFuel B S enum₂ fuel₂ h c definitive = some (cOut, S.buildNode h childNodes) := by
  intro m
  induction m with
  | zero =>
    intro h hh hr0 fuel₁ fuel₂ hf₁ hf₂ c definitive
    -- Since `rank h = 0`, `h` has no children (`d = []` for every `d ∈ B.derivs h`).
    have hno_child : ∀ d ∈ B.derivs h, d = [] := by
      intro d hd
      cases d with
      | nil => rfl
      | cons bp _ =>
        have hlt := hRank bp h (SPPF.childEdge_of_mem hh hd (by simp))
        omega
    obtain ⟨d₀, hd₀⟩ := B.derivs_nonempty h hh
    have hnil_mem : ([] : List BP) ∈ B.derivs h := hno_child d₀ hd₀ ▸ hd₀
    have hderiv_eq : B.derivs h = {[]} := by
      ext d
      simp only [Finset.mem_singleton]
      exact ⟨hno_child d, fun h0 => h0 ▸ hnil_mem⟩
    have henum_eq : ∀ enum, IsValidEnum B enum → enum h = [[]] := by
      intro enum hE
      obtain ⟨hnd, hmem⟩ := hE h hh
      cases he : enum h with
      | nil =>
        have : ([] : List BP) ∈ enum h := (hmem []).mpr hnil_mem
        rw [he] at this; simp at this
      | cons a tl =>
        have ha : a = [] := by
          have := (hmem a).mp (by rw [he]; simp)
          rw [hderiv_eq, Finset.mem_singleton] at this
          exact this
        subst ha
        cases tl with
        | nil => rfl
        | cons b _ =>
          have hb : b = [] := by
            have := (hmem b).mp (by rw [he]; simp)
            rw [hderiv_eq, Finset.mem_singleton] at this
            exact this
          subst hb
          rw [he] at hnd
          simp at hnd
    cases fuel₁ with
    | zero => omega
    | succ f₁ =>
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        have he₁ := henum_eq enum₁ hE₁
        have he₂ := henum_eq enum₂ hE₂
        refine ⟨if definitive then S.updateCtx h (S.buildNode h []) c else c, [], ?_, ?_⟩
        · simp [buildFuel, he₁, solveCandidatesOpt, solveLoopOpt, maxCandLen, buildChildrenAux]
        · simp [buildFuel, he₂, solveCandidatesOpt, solveLoopOpt, maxCandLen, buildChildrenAux]
  | succ m ih =>
    intro h hh hrm fuel₁ fuel₂ hf₁ hf₂ c definitive
    cases fuel₁ with
    | zero => omega
    | succ f₁ =>
      cases fuel₂ with
      | zero => omega
      | succ f₂ =>
        -- All children `bp` of `h` have `rank bp ≤ m` and `rank bp < f₁, f₂`.
        have hChild : ∀ d ∈ B.derivs h, ∀ bp ∈ d, ∀ c' dflag,
            ∃ cOut childNodes,
              buildFuel B S enum₁ f₁ bp c' dflag = some (cOut, S.buildNode bp childNodes) ∧
              buildFuel B S enum₂ f₂ bp c' dflag = some (cOut, S.buildNode bp childNodes) := by
          intro d hd bp hbp c' dflag
          have hlt : rank bp < rank h := hRank bp h (SPPF.childEdge_of_mem hh hd hbp)
          exact ih bp (B.closed h hh d hd bp hbp) (by omega) f₁ f₂ (by omega) (by omega) c' dflag
        -- Extract a total exploratory child evaluator agreeing with both `buildFuel` calls.
        classical
        let evalT : BP → Node := fun bp =>
          if _ : ∃ d ∈ B.derivs h, bp ∈ d then
            (buildFuel B S enum₁ f₁ bp c false).elim (S.buildNode bp []) Prod.snd
          else
            S.buildNode bp []
        have hAgree₁ : ∀ d ∈ enum₁ h, ∀ bp ∈ d,
            (buildFuel B S enum₁ f₁ bp c false).map Prod.snd = some (evalT bp) := by
          intro d hd bp hbp
          have hd' : d ∈ B.derivs h := ((hE₁ h hh).2 d).mp hd
          obtain ⟨cOut, ch, h1, _⟩ := hChild d hd' bp hbp c false
          have hcond : ∃ d ∈ B.derivs h, bp ∈ d := ⟨d, hd', hbp⟩
          simp only [evalT, hcond, ↓reduceDIte, h1, Option.map_some, Option.elim_some]
        have hAgree₂ : ∀ d ∈ enum₂ h, ∀ bp ∈ d,
            (buildFuel B S enum₂ f₂ bp c false).map Prod.snd = some (evalT bp) := by
          intro d hd bp hbp
          have hd' : d ∈ B.derivs h := ((hE₂ h hh).2 d).mp hd
          obtain ⟨cOut, ch, h1, h2⟩ := hChild d hd' bp hbp c false
          have hcond : ∃ d ∈ B.derivs h, bp ∈ d := ⟨d, hd', hbp⟩
          simp only [evalT, hcond, ↓reduceDIte, h1, h2, Option.map_some, Option.elim_some]
        have hevalT_shape : ∀ bp ∈ B.nodes, ∃ l : List Node, evalT bp = S.buildNode bp l := by
          intro bp _
          by_cases hcond : ∃ d ∈ B.derivs h, bp ∈ d
          · rcases hcond with ⟨d, hd, hbp⟩
            obtain ⟨cOut, ch, h1, _⟩ := hChild d hd bp hbp c false
            have hex : ∃ d ∈ B.derivs h, bp ∈ d := ⟨d, hd, hbp⟩
            exact ⟨ch, by simp only [evalT, hex, ↓reduceDIte, h1, Option.elim_some]⟩
          · exact ⟨[], by simp only [evalT, hcond, ↓reduceDIte]⟩
        have hInj : Set.InjOn (List.map evalT) (B.derivs h : Set (List BP)) :=
          hSep.injOn_map hh hevalT_shape
        obtain ⟨dStar, hMax, _⟩ := existsUnique_isLexMax (hW c) (B.derivs_nonempty h hh) hInj
        have hsolve₁ :
            solveCandidatesOpt (S.choose c)
              (fun bp => (buildFuel B S enum₁ f₁ bp c false).map Prod.snd) (enum₁ h) =
              some dStar := by
          rw [solveCandidatesOpt_eq_solveCandidates hAgree₁]
          exact solveCandidates_eq_some_of_isLexMax (hW c) (hE₁ h hh).1 (hE₁ h hh).2 hInj hMax
        have hsolve₂ :
            solveCandidatesOpt (S.choose c)
              (fun bp => (buildFuel B S enum₂ f₂ bp c false).map Prod.snd) (enum₂ h) =
              some dStar := by
          rw [solveCandidatesOpt_eq_solveCandidates hAgree₂]
          exact solveCandidates_eq_some_of_isLexMax (hW c) (hE₂ h hh).1 (hE₂ h hh).2 hInj hMax
        have hChildrenAgree : ∀ bp ∈ dStar, ∀ c',
            ∃ res, buildFuel B S enum₁ f₁ bp c' definitive = some res ∧
              buildFuel B S enum₂ f₂ bp c' definitive = some res := by
          intro bp hbp c'
          obtain ⟨cOut, ch, h1, h2⟩ := hChild dStar hMax.1 bp hbp c' definitive
          exact ⟨(cOut, S.buildNode bp ch), h1, h2⟩
        obtain ⟨⟨c', childNodes⟩, hch₁, hch₂⟩ :=
          buildChildrenAux_eq_some_of_agree (c := c) hChildrenAgree
        refine ⟨if definitive then S.updateCtx h (S.buildNode h childNodes) c' else c,
          childNodes, ?_, ?_⟩
        · simp only [buildFuel, hsolve₁, hch₁]
        · simp only [buildFuel, hsolve₂, hch₂]

/-- **Section 4.3 (`main.tex:209-219`) — Termination of `U` on Well-Formed SPPFs**:
For any well-formed (finite, acyclic) SPPF `B`, well-behaved chooser `E`, separating node builder,
and valid candidate enumeration `enum`, `buildFuel` terminates (succeeds) and stabilizes for all
`fuel ≥ B.size`. -/
theorem buildFuel_terminates_of_wellFormed [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    {h : BP} (hh : h ∈ B.nodes) (c : Ctx) (definitive : Bool)
    {fuel : ℕ} (hfuel : B.size ≤ fuel) :
    (buildFuel B S enum fuel h c definitive).isSome ∧
    buildFuel B S enum fuel h c definitive = buildFuel B S enum B.size h c definitive := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  have hr_lt : rank h < B.size := hrank_lt h hh
  obtain ⟨cOut, ch, h1, h2⟩ :=
    buildFuel_terminates_and_invariant_aux hW hSep hE hE hrank_mono (rank h) h hh le_rfl
      fuel B.size (lt_of_lt_of_le hr_lt hfuel) hr_lt c definitive
  exact ⟨by simp [h1], h1.trans h2.symm⟩

/-- **Section 4.3 (`main.tex:209-219`) — Termination of `R` on Well-Formed SPPFs**:
`runFuel` terminates and stabilizes for every `fuel ≥ B.size`. -/
theorem runFuel_terminates_of_wellFormed [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum) (c₀ : Ctx)
    {fuel : ℕ} (hfuel : B.size ≤ fuel) :
    (runFuel B S enum fuel c₀).isSome ∧
    runFuel B S enum fuel c₀ = runFuel B S enum B.size c₀ :=
  buildFuel_terminates_of_wellFormed hB hW hSep hE B.start_mem c₀ true hfuel

/-- Total build operation `U` on an SPPF (using canonical fuel `B.size`, proved sufficient and
fuel-invariant on every well-formed SPPF). -/
def build [DecidableEq Node] (B : SPPF BP) (S : DisambiguationSpec BP Node Ctx)
    (enum : BP → List (List BP)) (h : BP) (c : Ctx) (definitive : Bool) : Option (Ctx × Node) :=
  buildFuel B S enum B.size h c definitive

/-- Exploratory build helper returning `Option Node` without mutating context `c`. -/
def exploreBuild [DecidableEq Node] (B : SPPF BP) (S : DisambiguationSpec BP Node Ctx)
    (enum : BP → List (List BP)) (h : BP) (c : Ctx) : Option Node :=
  (build B S enum h c false).map Prod.snd

/-- Total solver run `R : B × C₀ → C_f × N_S` starting definitively at `B.start`
(`main.tex:146-148`). -/
def run [DecidableEq Node] (B : SPPF BP) (S : DisambiguationSpec BP Node Ctx)
    (enum : BP → List (List BP)) (c₀ : Ctx) : Option (Ctx × Node) :=
  build B S enum B.start c₀ true

/-- Equation lemma linking `run` to `build` at `B.start`. -/
theorem run_eq_build_start [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (c₀ : Ctx) :
    run B S enum c₀ = build B S enum B.start c₀ true := by
  unfold run; rfl

/-- Equation lemma linking `exploreBuild` to `build` with `definitive = false`. -/
theorem exploreBuild_eq_map_build [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP)) (h : BP) (c : Ctx) :
    exploreBuild B S enum h c = (build B S enum h c false).map Prod.snd := by
  unfold exploreBuild; rfl

/-- Exploratory `build` leaves the context untouched (`main.tex:154, 232`). -/
theorem build_false_preserves_ctx [DecidableEq Node] (B : SPPF BP)
    (S : DisambiguationSpec BP Node Ctx) (enum : BP → List (List BP))
    (h : BP) (c c' : Ctx) (n : Node)
    (heq : build B S enum h c false = some (c', n)) :
    c' = c :=
  buildFuel_false_preserves_ctx B S enum B.size h c c' n heq

/-- **Section 4.4 (`main.tex:221-226`) — Full Determinism of `U`**:
On a well-formed SPPF with a well-behaved chooser and separating node builder, `build` produces
the exact same `(Ctx × Node)` for any two valid enumerations of the derivation sets. -/
theorem build_enum_independent [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum₁ enum₂ : BP → List (List BP)} (hE₁ : IsValidEnum B enum₁) (hE₂ : IsValidEnum B enum₂)
    {h : BP} (hh : h ∈ B.nodes) (c : Ctx) (definitive : Bool) :
    build B S enum₁ h c definitive = build B S enum₂ h c definitive := by
  obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
  have hr_lt : rank h < B.size := hrank_lt h hh
  obtain ⟨cOut, ch, h1, h2⟩ :=
    buildFuel_terminates_and_invariant_aux hW hSep hE₁ hE₂ hrank_mono (rank h) h hh le_rfl
      B.size B.size hr_lt hr_lt c definitive
  exact h1.trans h2.symm

/-- **Section 4.4 (`main.tex:221-226`) — Full Determinism of `R`**:
`run` is a deterministic function of `(B, S, c₀)`, independent of derivation iteration order. -/
theorem run_enum_independent [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum₁ enum₂ : BP → List (List BP)} (hE₁ : IsValidEnum B enum₁) (hE₂ : IsValidEnum B enum₂)
    (c₀ : Ctx) :
    run B S enum₁ c₀ = run B S enum₂ c₀ :=
  build_enum_independent hB hW hSep hE₁ hE₂ B.start_mem c₀ true

/-- Exact recursive unfolding equation for `build` on a well-formed SPPF: `build` first selects
the unique lexicographic maximum derivation `dStar` of `h` using exploratory child builds under
`c`, then builds the children of `dStar` left-to-right (threading `c` iff `definitive = true`)
and applies `updateCtx` iff `definitive = true` (`main.tex:133-139, 153-170`). -/
theorem build_unfold [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    {h : BP} (hh : h ∈ B.nodes) (c : Ctx) (definitive : Bool) :
    build B S enum h c definitive =
      match solveCandidatesOpt (S.choose c) (fun bp => exploreBuild B S enum bp c) (enum h) with
      | none => none
      | some d =>
        match buildChildrenAux (build B S enum) definitive d c with
        | none => none
        | some (c', childNodes) =>
          let node := S.buildNode h childNodes
          let cOut := if definitive then S.updateCtx h node c' else c
          some (cOut, node) := by
  have hplus := (buildFuel_terminates_of_wellFormed hB hW hSep hE hh c definitive
    (fuel := B.size + 1) (Nat.le_succ B.size)).2
  unfold build exploreBuild
  rw [← hplus]
  rfl

/-- **Theorem 4.1 at SPPF level (`main.tex:193-198`)**: for every `h ∈ B.nodes` and context `c`,
the derivation selected by `Z(h, c)` during `build` is the unique lexicographic maximum in
`B.derivs h` with respect to exploratory child builds under `c`. -/
theorem solve_at_node_isLexMax [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    {h : BP} (hh : h ∈ B.nodes) (c : Ctx) :
    ∃ evalT : BP → Node,
      (∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp)) ∧
      ∃ dStar : List BP,
        IsLexMax S c evalT (B.derivs h) dStar ∧
        solveCandidatesOpt (S.choose c) (fun bp => exploreBuild B S enum bp c) (enum h) =
          some dStar := by
  classical
  have hTotal : ∀ bp ∈ B.nodes, ∃ ch, exploreBuild B S enum bp c = some (S.buildNode bp ch) := by
    intro bp hbp
    obtain ⟨rank, hrank_lt, hrank_mono⟩ := hB.exists_rank
    obtain ⟨cOut, ch, h1, _⟩ :=
      buildFuel_terminates_and_invariant_aux hW hSep hE hE hrank_mono (rank bp) bp hbp le_rfl
        B.size B.size (hrank_lt bp hbp) (hrank_lt bp hbp) c false
    exact ⟨ch, by simp [exploreBuild, build, h1]⟩
  let evalT : BP → Node := fun bp =>
    (exploreBuild B S enum bp c).getD (S.buildNode bp [])
  have hevalT : ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp) := by
    intro bp hbp
    obtain ⟨ch, hch⟩ := hTotal bp hbp
    simp [evalT, hch]
  have hshape : ∀ bp ∈ B.nodes, ∃ l, evalT bp = S.buildNode bp l := by
    intro bp hbp
    obtain ⟨ch, hch⟩ := hTotal bp hbp
    exact ⟨ch, by simp [evalT, hch]⟩
  have hInj : Set.InjOn (List.map evalT) (B.derivs h : Set (List BP)) :=
    hSep.injOn_map hh hshape
  obtain ⟨dStar, hMax, _⟩ := existsUnique_isLexMax (hW c) (B.derivs_nonempty h hh) hInj
  refine ⟨evalT, hevalT, dStar, hMax, ?_⟩
  have hAgree : ∀ d ∈ enum h, ∀ bp ∈ d, exploreBuild B S enum bp c = some (evalT bp) := by
    intro d hd bp hbp
    exact hevalT bp (B.closed h hh d (((hE h hh).2 d).mp hd) bp hbp)
  rw [solveCandidatesOpt_eq_solveCandidates hAgree]
  exact solveCandidates_eq_some_of_isLexMax (hW c) (hE h hh).1 (hE h hh).2 hInj hMax

/-- Recursive node-equality lemma for `exploreBuild`: if `evalT` agrees with `exploreBuild` on
`B.nodes` and `Z(h, c)` selects `dStar ∈ B.derivs h`, then
`evalT h = S.buildNode h (dStar.map evalT)`. -/
theorem exploreBuild_eq_buildNode [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    {h : BP} (hh : h ∈ B.nodes) {c : Ctx} {evalT : BP → Node}
    (hevalT : ∀ bp ∈ B.nodes, exploreBuild B S enum bp c = some (evalT bp))
    {dStar : List BP} (hdStar : dStar ∈ B.derivs h)
    (hsolve : solveCandidatesOpt (S.choose c) (fun bp => exploreBuild B S enum bp c) (enum h) =
      some dStar) :
    evalT h = S.buildNode h (dStar.map evalT) := by
  have hunf := build_unfold hB hW hSep hE hh c false
  have hch_aux : ∀ bps : List BP, (∀ bp ∈ bps, bp ∈ B.nodes) →
      buildChildrenAux (build B S enum) false bps c = some (c, bps.map evalT) := by
    intro bps
    induction bps with
    | nil => intro _; rfl
    | cons bp rest ih_d =>
      intro hbps
      have hbp_n : bp ∈ B.nodes := hbps bp (by simp)
      have hbp_b : ∃ c', build B S enum bp c false = some (c', evalT bp) := by
        have hex := hevalT bp hbp_n
        unfold exploreBuild at hex
        cases hb : build B S enum bp c false with
        | none => rw [hb] at hex; simp at hex
        | some p =>
          rw [hb] at hex
          simp only [Option.map_some, Option.some.injEq] at hex
          exact ⟨p.1, by rw [← hex]⟩
      obtain ⟨c', hc'⟩ := hbp_b
      simp only [buildChildrenAux_cons, hc', Bool.false_eq_true, ↓reduceIte,
        ih_d (fun u hu => hbps u (by simp [hu])), List.map_cons]
  rw [hsolve] at hunf
  dsimp only at hunf
  rw [hch_aux dStar (fun bp hbp => B.closed h hh dStar hdStar bp hbp)] at hunf
  have hex := hevalT h hh
  unfold exploreBuild at hex
  rw [hunf] at hex
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hex
  exact hex.symm

/-- **Left-to-right context mutation law (`main.tex:131-140`)**: when an unambiguous root node `h`
has binary derivation `[h₁, h₂]`, the definitive build of `h` first definitively commits `h₁`
under `c` producing `(c₁, n₁)`, and then disambiguates and definitively commits `h₂` under `c₁`.
In particular, `h₁` is resolved strictly under `c` (independent of `h₂`). -/
theorem build_definitive_pair [DecidableEq Node]
    {B : SPPF BP} (hB : B.WellFormed) {S : DisambiguationSpec BP Node Ctx}
    (hW : ∀ c, S.IsWellBehavedChooser c) (hSep : SeparatesCompetingBackpointers B S)
    {enum : BP → List (List BP)} (hE : IsValidEnum B enum)
    {h h₁ h₂ : BP} (hh : h ∈ B.nodes) (hsingle : enum h = [[h₁, h₂]])
    (c c₁ c₂ : Ctx) (n₁ n₂ : Node)
    (hb₁ : build B S enum h₁ c true = some (c₁, n₁))
    (hb₂ : build B S enum h₂ c₁ true = some (c₂, n₂)) :
    build B S enum h c true =
      some (S.updateCtx h (S.buildNode h [n₁, n₂]) c₂, S.buildNode h [n₁, n₂]) := by
  rw [build_unfold hB hW hSep hE hh c true, hsingle]
  simp [solveCandidatesOpt, solveLoopOpt, maxCandLen, buildChildrenAux, hb₁, hb₂]

/-! ### Cyclic SPPFs: Divergence and Sharpness of the Termination "iff" (`main.tex:219`) -/

/-- A 1-node cyclic SPPF whose start backpointer has the self-referential derivation `[0]`. -/
def selfLoopSPPF : SPPF Unit where
  nodes := {()}
  derivs := fun _ => {[()]}
  start := ()
  start_mem := by simp
  derivs_nonempty := fun _ _ => ⟨[()], by simp⟩
  closed := fun _ _ _ _ _ _ => by simp

/-- `selfLoopSPPF` is not well-formed (it contains a self-loop). -/
theorem selfLoopSPPF_not_wellFormed : ¬ selfLoopSPPF.WellFormed := by
  intro hwf
  have hedge : selfLoopSPPF.ChildEdge () () :=
    SPPF.childEdge_of_mem (d := [()]) (by simp [selfLoopSPPF]) (by simp [selfLoopSPPF]) (by simp)
  exact hwf.not_transGen_self () (Relation.TransGen.single hedge)

/-- On `selfLoopSPPF`, `buildFuel` diverges (returns `none`) for every fuel bound `fuel : ℕ`
and every host disambiguation specification `S`. -/
theorem buildFuel_selfLoop_diverges [DecidableEq Node]
    (S : DisambiguationSpec Unit Node Ctx) (c : Ctx) (definitive : Bool) :
    ∀ fuel : ℕ, buildFuel selfLoopSPPF S (fun _ => [[()]]) fuel () c definitive = none := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ f ih =>
    simp only [buildFuel, solveCandidatesOpt, solveLoopOpt, maxCandLen, buildChildrenAux, ih]

/-- A 2-node SPPF where the start node `false` is acyclic (`derivs false = {[]}`) while an
unreachable node `true` has a self-loop (`derivs true = {[true]}`). -/
def unreachableCycleSPPF : SPPF Bool where
  nodes := {false, true}
  derivs := fun b => if b then {[true]} else {[]}
  start := false
  start_mem := by simp
  derivs_nonempty := fun b _ => by cases b <;> simp
  closed := fun b _ d hd c hc => by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd; simp at hc
    · simp only [↓reduceIte, Finset.mem_singleton] at hd
      subst hd; simp only [List.mem_singleton] at hc; simp [hc]

/-- `unreachableCycleSPPF` is NOT well-formed (its child relation has a cycle at `true`), yet
`runFuel` terminates in 1 step from `start = false` (`main.tex:219` formalization note). -/
theorem runFuel_terminates_despite_unreachable_cycle [DecidableEq Node]
    (S : DisambiguationSpec Bool Node Ctx) (c₀ : Ctx) :
    ¬ unreachableCycleSPPF.WellFormed ∧
    ∀ fuel ≥ 1,
      runFuel unreachableCycleSPPF S (fun b => if b then [[true]] else [[]]) fuel c₀ =
        some (S.updateCtx false (S.buildNode false []) c₀, S.buildNode false []) := by
  refine ⟨?_, ?_⟩
  · intro hwf
    have hedge : unreachableCycleSPPF.ChildEdge true true :=
      SPPF.childEdge_of_mem (d := [true]) (by simp [unreachableCycleSPPF])
        (by simp [unreachableCycleSPPF]) (by simp)
    exact hwf.not_transGen_self true (Relation.TransGen.single hedge)
  · intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      simp [runFuel, buildFuel, unreachableCycleSPPF, solveCandidatesOpt, solveLoopOpt,
        maxCandLen, buildChildrenAux]

end Papers.arxiv_2607_07728
