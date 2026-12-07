module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2203_11826.HLRA

import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Syntax DFA for PCP Witness Words

Defines the 6-class deterministic finite automaton `validWordDFA P` recognizing syntactically
valid two-half PCP witness words `ValidWord P`, together with its complement 7-register
automaton `badSyntaxHLRA P`, exact acceptance specification `badSyntaxHLRA_spec`, and
primitive recursiveness proof `primrec_badSyntaxHLRA`.
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib.PostCorrespondence

/-! ### 6-class deterministic finite automata and complement `HLRA` -/

/-- Map an input data value `d : ℕ` to its 6-way syntactic class (`0..4` or `5` for `≥ 5`). -/
@[expose] def symClass (d : ℕ) : Fin 6 :=
  if h : d < 5 then ⟨d, by omega⟩ else ⟨5, by omega⟩

/-- The `SymGuard` matching exactly syntactic class `c : Fin 6`. -/
@[expose] def classGuard : Fin 6 → SymGuard
  | ⟨0, _⟩ => .eqReg 0
  | ⟨1, _⟩ => .eqReg 1
  | ⟨2, _⟩ => .eqReg 2
  | ⟨3, _⟩ => .eqReg 3
  | ⟨4, _⟩ => .eqReg 4
  | ⟨5, _⟩ => .nonMarker

private lemma classGuard_holds_iff (c : Fin 6) (r₁ r₂ d : ℕ) :
    (classGuard c).holds r₁ r₂ d ↔ symClass d = c := by
  fin_cases c <;>
    (simp only [classGuard, SymGuard.holds_eqReg, SymGuard.holds_nonMarker, mkAssign7_zero,
      mkAssign7_one, mkAssign7_two, mkAssign7_three, mkAssign7_four, symClass, Fin.ext_iff];
     split_ifs <;> simp <;> omega)

/-- A total deterministic finite automaton over the 6-class alphabet `Fin 6`. -/
structure SymDFA : Type where
  /-- Number of states (`0 .. numStates - 1`). -/
  numStates : ℕ
  /-- Initial state index. -/
  start : ℕ
  /-- Unique accepting state index. -/
  accept : ℕ
  /-- Total transition function on state and symbol class. -/
  delta : ℕ → Fin 6 → ℕ

/-- Run a `SymDFA` from state `q` over input word `w`. -/
@[expose] def SymDFA.run (D : SymDFA) : ℕ → List ℕ → ℕ
  | q, [] => q
  | q, d :: w => D.run (D.delta q (symClass d)) w

private lemma SymDFA.run_append (D : SymDFA) (q : ℕ) (u v : List ℕ) :
    D.run q (u ++ v) = D.run (D.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons d u ih => exact ih (D.delta q (symClass d))

/-- Complement `HLRA` accepting every word on which `D` does not end in `D.accept`. -/
def SymDFA.toComplementHLRA (D : SymDFA) : HLRA where
  numStates := D.numStates
  startState := D.start
  acceptStates := (List.range D.numStates).filter fun q => decide (q ≠ D.accept)
  edges := (List.range D.numStates).flatMap fun q =>
    [(q, .eqReg 0, .keep, D.delta q 0),
     (q, .eqReg 1, .keep, D.delta q 1),
     (q, .eqReg 2, .keep, D.delta q 2),
     (q, .eqReg 3, .keep, D.delta q 3),
     (q, .eqReg 4, .keep, D.delta q 4),
     (q, .nonMarker, .keep, D.delta q 5)]

/-- Well-formedness of `D.toComplementHLRA` when `D.delta` preserves `< D.numStates`. -/
lemma SymDFA.toComplementHLRA_wf (D : SymDFA)
    (hclosed : ∀ q < D.numStates, ∀ c : Fin 6, D.delta q c < D.numStates) :
    D.toComplementHLRA.WellFormed := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [SymDFA.toComplementHLRA, List.mem_filter, List.mem_range] at hq
    exact hq.1
  · intro p g act q hedge
    simp only [SymDFA.toComplementHLRA, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hedge
    rcases hedge with ⟨s, hs, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩⟩ <;> exact ⟨hs, hclosed _ hs _⟩

/-- Exact acceptance characterization of `D.toComplementHLRA`. -/
lemma SymDFA.toComplementHLRA_accepts_iff (D : SymDFA)
    (hclosed : ∀ q < D.numStates, ∀ c : Fin 6, D.delta q c < D.numStates) :
    ∀ (w : List ℕ) (q : ℕ), q < D.numStates → ∀ (r₁ r₂ : ℕ),
      D.toComplementHLRA.Accepts q r₁ r₂ w ↔ D.run q w ≠ D.accept := by
  intro w
  induction w with
  | nil =>
    intro q hq r₁ r₂
    simp only [HLRA.accepts_nil_iff, SymDFA.toComplementHLRA, List.mem_filter, List.mem_range,
      decide_eq_true_eq, SymDFA.run, hq, true_and]
  | cons d w ih =>
    intro q hq r₁ r₂
    simp only [HLRA.accepts_cons_iff, SymDFA.toComplementHLRA, SymDFA.run, hq, true_and]
    constructor
    · rintro ⟨g, act, q', hedge, hholds, htail⟩
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at hedge
      rcases hedge with ⟨s, _, ⟨hs, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl, rfl⟩ |
        ⟨hs, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl, rfl⟩ |
        ⟨hs, rfl, rfl, rfl⟩⟩ <;> subst hs
      · have hc : symClass d = 0 := (classGuard_holds_iff 0 r₁ r₂ d).mp hholds
        rw [hc]; exact (ih _ (hclosed q hq 0) r₁ r₂).mp htail
      · have hc : symClass d = 1 := (classGuard_holds_iff 1 r₁ r₂ d).mp hholds
        rw [hc]; exact (ih _ (hclosed q hq 1) r₁ r₂).mp htail
      · have hc : symClass d = 2 := (classGuard_holds_iff 2 r₁ r₂ d).mp hholds
        rw [hc]; exact (ih _ (hclosed q hq 2) r₁ r₂).mp htail
      · have hc : symClass d = 3 := (classGuard_holds_iff 3 r₁ r₂ d).mp hholds
        rw [hc]; exact (ih _ (hclosed q hq 3) r₁ r₂).mp htail
      · have hc : symClass d = 4 := (classGuard_holds_iff 4 r₁ r₂ d).mp hholds
        rw [hc]; exact (ih _ (hclosed q hq 4) r₁ r₂).mp htail
      · have hc : symClass d = 5 := (classGuard_holds_iff 5 r₁ r₂ d).mp hholds
        rw [hc]; exact (ih _ (hclosed q hq 5) r₁ r₂).mp htail
    · intro hne
      have htail : D.toComplementHLRA.Accepts (D.delta q (symClass d)) r₁ r₂ w :=
        (ih _ (hclosed q hq (symClass d)) r₁ r₂).mpr hne
      have hholds : (classGuard (symClass d)).holds r₁ r₂ d :=
        (classGuard_holds_iff (symClass d) r₁ r₂ d).mpr rfl
      refine ⟨classGuard (symClass d), RegAction.keep, D.delta q (symClass d), ?_, hholds, htail⟩
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨q, hq, ?_⟩
      generalize hc : symClass d = c
      fin_cases c <;> simp [classGuard]

/-! ### PCP witness word encoding -/

/-- A single encoded domino block carrying its fresh domino ID `domId`, domino index `domIdx`,
and fresh position IDs `posIds` for the bits of one side. -/
structure EncBlock : Type where
  /-- Fresh non-marker identifier (`≥ 5`) tagging this domino occurrence. -/
  domId : ℕ
  /-- Domino index `< P.length`. -/
  domIdx : ℕ
  /-- Fresh non-marker position IDs (`≥ 5`) for each bit of the domino's chosen side. -/
  posIds : List ℕ

/-- Extract the top (`side = false`) or bottom (`side = true`) bit-string of domino `r` in `P`. -/
@[expose] def sideStr (side : Bool) (P : List (Domino Bool)) (r : ℕ) : List Bool :=
  match P[r]? with
  | none => []
  | some d => if side then d.bottom else d.top

/-- Top bit-string of an in-bounds domino `r < P.length`. -/
@[simp] theorem sideStr_false_of_lt (P : List (Domino Bool)) (r : ℕ) (hr : r < P.length) :
    sideStr false P r = (P[r]).top := by
  simp [sideStr, List.getElem?_eq_getElem hr]

/-- Bottom bit-string of an in-bounds domino `r < P.length`. -/
@[simp] theorem sideStr_true_of_lt (P : List (Domino Bool)) (r : ℕ) (hr : r < P.length) :
    sideStr true P r = (P[r]).bottom := by
  simp [sideStr, List.getElem?_eq_getElem hr]

/-- Maximum length of any top or bottom domino string in `P`. -/
@[expose] def maxSideLen (P : List (Domino Bool)) : ℕ :=
  P.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) 0

private lemma maxSideLen_foldl_ge (P : List (Domino Bool)) (init : ℕ) :
    init ≤ P.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) init ∧
    ∀ d ∈ P, max d.top.length d.bottom.length ≤
      P.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) init := by
  induction P generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨hge, hall⟩ := ih (max init (max hd.top.length hd.bottom.length))
    refine ⟨le_trans (le_max_left _ _) hge, fun d hd_mem => ?_⟩
    rcases List.mem_cons.mp hd_mem with rfl | htl
    · exact le_trans (le_max_right _ _) hge
    · exact hall d htl

private lemma sideStr_length_le_maxSideLen (side : Bool) (P : List (Domino Bool)) (r : ℕ) :
    (sideStr side P r).length ≤ maxSideLen P := by
  simp only [sideStr]
  cases h : P[r]? with
  | none => simp
  | some d =>
    have hmem : d ∈ P := List.mem_of_getElem? h
    have hle := (maxSideLen_foldl_ge P 0).2 d hmem
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact le_trans (le_max_left _ _) hle
    · exact le_trans (le_max_right _ _) hle

/-- Encode a zipped list of `(positionId, bit)` pairs as `[4, p, enc b, ...]`. -/
@[expose] def encodePosList (ps : List ℕ) (bits : List Bool) : List ℕ :=
  (ps.zip bits).flatMap fun (p, b) => [4, p, if b then 1 else 0]

/-- Encode a single domino block for `side` (`false` = top, `true` = bottom). -/
@[expose] def encodeBlock (side : Bool) (P : List (Domino Bool)) (b : EncBlock) : List ℕ :=
  [3, b.domId] ++ List.replicate b.domIdx 1 ++ [0] ++
    encodePosList b.posIds (sideStr side P b.domIdx)

/-- Expanded cons form of `encodeBlock`. -/
theorem encodeBlock_eq_cons (side : Bool) (P : List (Domino Bool)) (b : EncBlock) :
    encodeBlock side P b =
      3 :: b.domId :: (List.replicate b.domIdx 1 ++
        0 :: encodePosList b.posIds (sideStr side P b.domIdx)) := by
  cases b
  simp [encodeBlock, List.append_assoc]

/-- Header-plus-positions form of `encodeBlock`. -/
theorem encodeBlock_eq_append (side : Bool) (P : List (Domino Bool)) (b : EncBlock) :
    encodeBlock side P b =
      ([3, b.domId] ++ List.replicate b.domIdx 1 ++ [0]) ++
        encodePosList b.posIds (sideStr side P b.domIdx) := by rfl

/-- Structural validity of an encoded domino block relative to `side` and `P`. -/
@[expose] def BlockValid (side : Bool) (P : List (Domino Bool)) (b : EncBlock) : Prop :=
  5 ≤ b.domId ∧ b.domIdx < P.length ∧ b.posIds.length = (sideStr side P b.domIdx).length ∧
    ∀ p ∈ b.posIds, 5 ≤ p

/-- Syntactic validity of a two-half PCP witness word `u ++ [2] ++ v`. -/
@[expose] def ValidWord (P : List (Domino Bool)) (w : List ℕ) : Prop :=
  ∃ bs₁ bs₂ : List EncBlock,
    bs₁ ≠ [] ∧ bs₂ ≠ [] ∧
    (∀ b ∈ bs₁, BlockValid false P b) ∧
    (∀ b ∈ bs₂, BlockValid true P b) ∧
    w = bs₁.flatMap (encodeBlock false P) ++ 2 :: bs₂.flatMap (encodeBlock true P)

/-! ### Deterministic syntax DFA for `ValidWord P` -/

/-- Fixed-stride transition function for the deterministic syntax DFA of `P`. -/
def validWordDelta (P : List (Domino Bool)) (q : ℕ) (c : Fin 6) : ℕ :=
  let N := P.length
  let M := maxSideLen P + 1
  let H := 3 + N + 3 * N * M
  if q = 0 then 0
  else
    let q' := q - 1
    let sideIdx := q' / H
    let off := q' % H
    if sideIdx ≥ 2 then 0
    else
      let side : Bool := decide (sideIdx = 1)
      let base := 1 + sideIdx * H
      if off = 0 then
        if c.1 = 3 then base + 2 else 0
      else if off = 1 then
        if c.1 = 3 then base + 2
        else if sideIdx = 0 ∧ c.1 = 2 then 1 + H
        else 0
      else if off = 2 then
        if c.1 = 5 ∧ 0 < N then base + 3 else 0
      else if off < 3 + N then
        let r := off - 3
        if c.1 = 1 ∧ r + 1 < N then base + 3 + (r + 1)
        else if c.1 = 0 then
          if (sideStr side P r).length = 0 then base + 1
          else base + 3 + N + 3 * (r * M)
        else 0
      else
        let t := off - (3 + N)
        let slot := t / 3
        let ph := t % 3
        let r := slot / M
        let j := slot % M
        let s := sideStr side P r
        if r < N ∧ j < s.length then
          if ph = 0 then
            if c.1 = 4 then base + 3 + N + 3 * (r * M + j) + 1 else 0
          else if ph = 1 then
            if c.1 = 5 then base + 3 + N + 3 * (r * M + j) + 2 else 0
          else
            let bit := s.getD j false
            if (bit = false ∧ c.1 = 0) ∨ (bit = true ∧ c.1 = 1) then
              if j + 1 < s.length then base + 3 + N + 3 * (r * M + (j + 1))
              else base + 1
            else 0
        else 0

/-- The total deterministic syntax DFA recognizing `ValidWord P`. -/
def validWordDFA (P : List (Domino Bool)) : SymDFA :=
  let N := P.length
  let M := maxSideLen P + 1
  let H := 3 + N + 3 * N * M
  { numStates := 1 + 2 * H
    start := 1
    accept := 2 + H
    delta := validWordDelta P }

/-- Complement `HLRA` accepting every word `w` that does NOT satisfy `ValidWord P w`. -/
def badSyntaxHLRA (P : List (Domino Bool)) : HLRA :=
  (validWordDFA P).toComplementHLRA

private lemma validWordDFA_closed (P : List (Domino Bool)) :
    ∀ q < (validWordDFA P).numStates, ∀ c : Fin 6,
      (validWordDFA P).delta q c < (validWordDFA P).numStates := by
  intro q _ c
  dsimp only [validWordDFA, validWordDelta]
  set N := P.length
  set M := maxSideLen P + 1
  set H := 3 + N + 3 * N * M
  have hHpos : 3 ≤ H := by omega
  have hMpos : 1 ≤ M := by omega
  have h3NM : 3 * N * M = 3 * (N * M) := Nat.mul_assoc 3 N M
  by_cases h0 : q = 0
  · simp only [h0, ↓reduceIte]; omega
  simp only [h0, ↓reduceIte]
  set sideIdx := (q - 1) / H
  set off := (q - 1) % H
  by_cases hside : sideIdx ≥ 2
  · simp only [hside, ↓reduceIte]; omega
  simp only [hside, ↓reduceIte]
  have hside1 : sideIdx ≤ 1 := by omega
  have hbase_bound : ∀ d, d < H → 1 + sideIdx * H + d < 1 + 2 * H := by
    intro d hd; nlinarith
  by_cases hoff0 : off = 0
  · simp only [hoff0, ↓reduceIte]
    split_ifs <;> [exact hbase_bound 2 (by omega); omega]
  simp only [hoff0, ↓reduceIte]
  by_cases hoff1 : off = 1
  · simp only [hoff1, ↓reduceIte]
    split_ifs <;> [exact hbase_bound 2 (by omega); omega; omega]
  simp only [hoff1, ↓reduceIte]
  by_cases hoff2 : off = 2
  · simp only [hoff2, ↓reduceIte]
    split_ifs <;> [exact hbase_bound 3 (by omega); omega]
  simp only [hoff2, ↓reduceIte]
  by_cases hoffN : off < 3 + N
  · simp only [hoffN, ↓reduceIte]
    split_ifs with hc1 hc0 hlen
    · have : 3 + (off - 3 + 1) < H := by omega
      have hbd := hbase_bound (3 + (off - 3 + 1)) this
      omega
    · exact hbase_bound 1 (by omega)
    · have hrN : off - 3 < N := by omega
      have hmul : (off - 3) * M + 1 ≤ N * M := by
        have h1 : (off - 3) + 1 ≤ N := hrN
        nlinarith
      have hbd := hbase_bound (3 + N + 3 * ((off - 3) * M)) (by omega)
      omega
    · omega
  simp only [hoffN, ↓reduceIte]
  set t := off - (3 + N)
  set r := t / 3 / M
  set j := t / 3 % M
  by_cases hrj : r < N ∧ j < (sideStr (decide (sideIdx = 1)) P r).length
  · simp only [hrj, and_self, ↓reduceIte]
    have hrN : r < N := hrj.1
    have hjM : j < M := Nat.mod_lt _ (by omega)
    have hrm : r * M + j < N * M := by
      have : (r + 1) * M ≤ N * M := Nat.mul_le_mul_right M hrN
      nlinarith
    have hlen_le : (sideStr (decide (sideIdx = 1)) P r).length ≤ maxSideLen P :=
      sideStr_length_le_maxSideLen _ P r
    by_cases hph0 : t % 3 = 0
    · simp only [hph0, ↓reduceIte]
      split_ifs
      · have hbd := hbase_bound (3 + N + 3 * (r * M + j) + 1) (by omega)
        omega
      · omega
    simp only [hph0, ↓reduceIte]
    by_cases hph1 : t % 3 = 1
    · simp only [hph1, ↓reduceIte]
      split_ifs
      · have hbd := hbase_bound (3 + N + 3 * (r * M + j) + 2) (by omega)
        omega
      · omega
    simp only [hph1, ↓reduceIte]
    split_ifs with hbit hj1
    · have hj1M : j + 1 < M := by omega
      have hrm1 : r * M + (j + 1) < N * M := by
        have : (r + 1) * M ≤ N * M := Nat.mul_le_mul_right M hrN
        nlinarith
      have hbd := hbase_bound (3 + N + 3 * (r * M + (j + 1))) (by omega)
      omega
    · exact hbase_bound 1 (by omega)
    · omega
  · simp only [hrj, ↓reduceIte]; omega

/-- Well-formedness of `badSyntaxHLRA P`. -/
lemma badSyntaxHLRA_wf (P : List (Domino Bool)) : (badSyntaxHLRA P).WellFormed :=
  (validWordDFA P).toComplementHLRA_wf (validWordDFA_closed P)

/-! ### Stepping lemmas for `validWordDFA` -/

private def vwH (P : List (Domino Bool)) : ℕ := 3 + P.length + 3 * P.length * (maxSideLen P + 1)
private def vwBase (P : List (Domino Bool)) (side : Bool) : ℕ :=
  1 + (if side then 1 else 0) * vwH P
private def vwStPos (P : List (Domino Bool)) (side : Bool) (r j ph : ℕ) : ℕ :=
  vwBase P side + 3 + P.length + 3 * (r * (maxSideLen P + 1) + j) + ph

private lemma vw_div_mod (P : List (Domino Bool)) (side : Bool) (off : ℕ) (hoff : off < vwH P) :
    (vwBase P side + off - 1) / vwH P = (if side then 1 else 0) ∧
    (vwBase P side + off - 1) % vwH P = off := by
  have hH : 0 < vwH P := by unfold vwH; omega
  have heq : vwBase P side + off - 1 = off + vwH P * (if side then 1 else 0) := by
    unfold vwBase; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [heq, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hoff, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
  exact ⟨rfl, rfl⟩

private lemma validWordDFA_run_dead (P : List (Domino Bool)) (w : List ℕ) :
    (validWordDFA P).run 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [SymDFA.run, validWordDFA, validWordDelta, ↓reduceIte]
    exact ih

private lemma validWordDFA_delta_of_div_mod (P : List (Domino Bool)) (q : ℕ) (hq : q ≠ 0)
    (side : Bool) (off : ℕ)
    (hdiv : (q - 1) / vwH P = if side then 1 else 0)
    (hmod : (q - 1) % vwH P = off) (c : Fin 6) :
    (validWordDFA P).delta q c =
      let N := P.length
      let M := maxSideLen P + 1
      let base := vwBase P side
      if off = 0 then if c.1 = 3 then base + 2 else 0
      else if off = 1 then
        if c.1 = 3 then base + 2
        else if side = false ∧ c.1 = 2 then vwBase P true
        else 0
      else if off = 2 then
        if c.1 = 5 ∧ 0 < N then base + 3 else 0
      else if off < 3 + N then
        let r := off - 3
        if c.1 = 1 ∧ r + 1 < N then base + 3 + (r + 1)
        else if c.1 = 0 then
          if (sideStr side P r).length = 0 then base + 1
          else vwStPos P side r 0 0
        else 0
      else
        let t := off - (3 + N)
        let r := t / 3 / M
        let j := t / 3 % M
        let s := sideStr side P r
        if r < N ∧ j < s.length then
          if t % 3 = 0 then if c.1 = 4 then vwStPos P side r j 1 else 0
          else if t % 3 = 1 then if c.1 = 5 then vwStPos P side r j 2 else 0
          else
            let bit := s.getD j false
            if (bit = false ∧ c.1 = 0) ∨ (bit = true ∧ c.1 = 1) then
              if j + 1 < s.length then vwStPos P side r (j + 1) 0 else base + 1
            else 0
        else 0 := by
  have hdiv' : (q - 1) / (3 + P.length + 3 * P.length * (maxSideLen P + 1)) =
      if side then 1 else 0 := hdiv
  have hmod' : (q - 1) % (3 + P.length + 3 * P.length * (maxSideLen P + 1)) = off := hmod
  unfold validWordDFA validWordDelta
  dsimp only
  simp only [hq, ↓reduceIte, hdiv', hmod']
  cases side <;> simp [vwBase, vwStPos, vwH]

private lemma validWordDFA_delta_st0 (P : List (Domino Bool)) (side : Bool) (c : Fin 6) :
    (validWordDFA P).delta (vwBase P side) c =
      if c.1 = 3 then vwBase P side + 2 else 0 := by
  have hH : 0 < vwH P := by unfold vwH; omega
  have ⟨hdiv, hmod⟩ := vw_div_mod P side 0 hH
  rw [Nat.add_zero] at hdiv hmod
  have hne : vwBase P side ≠ 0 := by unfold vwBase; omega
  rw [validWordDFA_delta_of_div_mod P (vwBase P side) hne side 0 hdiv hmod c]
  simp only [↓reduceIte]

private lemma validWordDFA_delta_st1 (P : List (Domino Bool)) (side : Bool) (c : Fin 6) :
    (validWordDFA P).delta (vwBase P side + 1) c =
      if c.1 = 3 then vwBase P side + 2
      else if side = false ∧ c.1 = 2 then vwBase P true
      else 0 := by
  have hH : 1 < vwH P := by unfold vwH; omega
  have ⟨hdiv, hmod⟩ := vw_div_mod P side 1 hH
  have hne : vwBase P side + 1 ≠ 0 := by omega
  rw [validWordDFA_delta_of_div_mod P (vwBase P side + 1) hne side 1 hdiv hmod c]
  simp only [Nat.one_ne_zero, ↓reduceIte]

private lemma validWordDFA_delta_st2 (P : List (Domino Bool)) (side : Bool) (c : Fin 6) :
    (validWordDFA P).delta (vwBase P side + 2) c =
      if c.1 = 5 ∧ 0 < P.length then vwBase P side + 3 else 0 := by
  have hH : 2 < vwH P := by unfold vwH; omega
  have ⟨hdiv, hmod⟩ := vw_div_mod P side 2 hH
  have hne : vwBase P side + 2 ≠ 0 := by omega
  rw [validWordDFA_delta_of_div_mod P (vwBase P side + 2) hne side 2 hdiv hmod c]
  simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]

private lemma validWordDFA_delta_count (P : List (Domino Bool)) (side : Bool)
    (r : ℕ) (hr : r < P.length) (c : Fin 6) :
    (validWordDFA P).delta (vwBase P side + 3 + r) c =
      if c.1 = 1 ∧ r + 1 < P.length then vwBase P side + 3 + (r + 1)
      else if c.1 = 0 then
        if (sideStr side P r).length = 0 then vwBase P side + 1
        else vwStPos P side r 0 0
      else 0 := by
  have hH : 3 + r < vwH P := by unfold vwH; omega
  have ⟨hdiv, hmod⟩ := vw_div_mod P side (3 + r) hH
  have hrw : vwBase P side + (3 + r) = vwBase P side + 3 + r := by omega
  rw [hrw] at hdiv hmod
  have hne : vwBase P side + 3 + r ≠ 0 := by omega
  rw [validWordDFA_delta_of_div_mod P (vwBase P side + 3 + r) hne side (3 + r) hdiv hmod c]
  have h0 : 3 + r ≠ 0 := by omega
  have h1 : 3 + r ≠ 1 := by omega
  have h2 : 3 + r ≠ 2 := by omega
  have h3 : 3 + r < 3 + P.length := by omega
  simp only [h0, h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]

private lemma validWordDFA_delta_pos (P : List (Domino Bool)) (side : Bool)
    (r j ph : ℕ) (hr : r < P.length) (hj : j < (sideStr side P r).length) (hph : ph < 3)
    (c : Fin 6) :
    (validWordDFA P).delta (vwStPos P side r j ph) c =
      if ph = 0 then
        if c.1 = 4 then vwStPos P side r j 1 else 0
      else if ph = 1 then
        if c.1 = 5 then vwStPos P side r j 2 else 0
      else
        let bit := (sideStr side P r).getD j false
        if (bit = false ∧ c.1 = 0) ∨ (bit = true ∧ c.1 = 1) then
          if j + 1 < (sideStr side P r).length then vwStPos P side r (j + 1) 0
          else vwBase P side + 1
        else 0 := by
  set M := maxSideLen P + 1
  have hlen_le : (sideStr side P r).length ≤ maxSideLen P := sideStr_length_le_maxSideLen side P r
  have hjM : j < M := by omega
  have hrm : r * M + j < P.length * M := by
    have : (r + 1) * M ≤ P.length * M := Nat.mul_le_mul_right M hr
    nlinarith
  have h3NM : 3 * P.length * M = 3 * (P.length * M) := Nat.mul_assoc 3 P.length M
  have hoff_lt : 3 + P.length + 3 * (r * M + j) + ph < vwH P := by
    unfold vwH; dsimp only [M] at hrm h3NM ⊢; omega
  have ⟨hdiv, hmod⟩ := vw_div_mod P side (3 + P.length + 3 * (r * M + j) + ph) hoff_lt
  have hrw : vwBase P side + (3 + P.length + 3 * (r * M + j) + ph) = vwStPos P side r j ph := by
    unfold vwStPos; dsimp only [M]; omega
  rw [hrw] at hdiv hmod
  have hne : vwStPos P side r j ph ≠ 0 := by unfold vwStPos vwBase; omega
  rw [validWordDFA_delta_of_div_mod P (vwStPos P side r j ph) hne side
    (3 + P.length + 3 * (r * M + j) + ph) hdiv hmod c]
  have h0 : 3 + P.length + 3 * (r * M + j) + ph ≠ 0 := by omega
  have h1 : 3 + P.length + 3 * (r * M + j) + ph ≠ 1 := by omega
  have h2 : 3 + P.length + 3 * (r * M + j) + ph ≠ 2 := by omega
  have h3 : ¬ (3 + P.length + 3 * (r * M + j) + ph < 3 + P.length) := by omega
  have hsub : 3 + P.length + 3 * (r * M + j) + ph - (3 + P.length) = ph + 3 * (r * M + j) := by
    omega
  have hdiv3 : (ph + 3 * (r * M + j)) / 3 = r * M + j := by
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt hph, Nat.zero_add]
  have hmod3 : (ph + 3 * (r * M + j)) % 3 = ph := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hph]
  have hdivM : (r * M + j) / M = r := by
    rw [Nat.add_comm, Nat.mul_comm r M, Nat.add_mul_div_left _ _ (by omega : 0 < M),
      Nat.div_eq_of_lt hjM, Nat.zero_add]
  have hmodM : (r * M + j) % M = j := by
    rw [Nat.add_comm, Nat.mul_comm r M, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjM]
  dsimp only [M] at h0 h1 h2 h3 hsub hdiv3 hmod3 hdivM hmodM ⊢
  simp only [h0, h1, h2, h3, hsub, hdiv3, hmod3, hdivM, hmodM, hr, hj, and_self, ↓reduceIte]

/-! ### Exact equivalence `(validWordDFA P).run 1 w = accept ↔ ValidWord P w` -/

private lemma symClass_eq_iff (d : ℕ) :
    ((symClass d).1 = 0 ↔ d = 0) ∧
    ((symClass d).1 = 1 ↔ d = 1) ∧
    ((symClass d).1 = 2 ↔ d = 2) ∧
    ((symClass d).1 = 3 ↔ d = 3) ∧
    ((symClass d).1 = 4 ↔ d = 4) ∧
    ((symClass d).1 = 5 ↔ 5 ≤ d) := by
  simp only [symClass]
  split_ifs <;> simp <;> omega

private lemma vwStPos_ne_accept (P : List (Domino Bool)) (side : Bool) (r j ph : ℕ)
    (hr : r < P.length) (hj : j < (sideStr side P r).length) (hph : ph < 3) :
    vwStPos P side r j ph ≠ (validWordDFA P).accept := by
  set M := maxSideLen P + 1
  have hlen_le : (sideStr side P r).length ≤ maxSideLen P := sideStr_length_le_maxSideLen side P r
  have hjM : j < M := by omega
  have hrm : r * M + j < P.length * M := by
    have : (r + 1) * M ≤ P.length * M := Nat.mul_le_mul_right M hr
    nlinarith
  have h3NM : 3 * P.length * M = 3 * (P.length * M) := Nat.mul_assoc 3 P.length M
  unfold vwStPos vwBase validWordDFA vwH
  dsimp only [M] at hrm h3NM
  cases side <;> simp <;> omega

private lemma run_encodePosList (P : List (Domino Bool)) (side : Bool) (r : ℕ)
    (hr : r < P.length) :
    ∀ (j : ℕ) (ps : List ℕ),
      j < (sideStr side P r).length →
      ps.length = ((sideStr side P r).drop j).length →
      (∀ p ∈ ps, 5 ≤ p) →
      (validWordDFA P).run (vwStPos P side r j 0)
        (encodePosList ps ((sideStr side P r).drop j)) = vwBase P side + 1 := by
  intro j ps hj hlen hps
  induction hrem : (sideStr side P r).length - j generalizing j ps with
  | zero => omega
  | succ k ih =>
    have hdrop : (sideStr side P r).drop j =
        (sideStr side P r)[j] :: (sideStr side P r).drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    rw [hdrop] at hlen ⊢
    cases ps with
    | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
    | cons p ps' =>
      have hp5 : 5 ≤ p := hps p List.mem_cons_self
      have hps' : ∀ q ∈ ps', 5 ≤ q := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have hlen' : ps'.length = ((sideStr side P r).drop (j + 1)).length := by
        simp only [List.length_cons] at hlen; omega
      simp only [encodePosList, List.zip_cons_cons, List.flatMap_cons, List.cons_append,
        List.nil_append, SymDFA.run]
      rw [validWordDFA_delta_pos P side r j 0 hr hj (by omega)]
      simp only [↓reduceIte, (symClass_eq_iff 4).2.2.2.2.1.mpr rfl]
      rw [validWordDFA_delta_pos P side r j 1 hr hj (by omega)]
      simp only [Nat.one_ne_zero, ↓reduceIte, (symClass_eq_iff p).2.2.2.2.2.mpr hp5]
      rw [validWordDFA_delta_pos P side r j 2 hr hj (by omega)]
      have hgetD : (sideStr side P r).getD j false = (sideStr side P r)[j] := by
        simp [List.getD, List.getElem?_eq_getElem hj]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hgetD]
      have hbit :
          ((sideStr side P r)[j] = false ∧
            (symClass (if (sideStr side P r)[j] then 1 else 0)).1 = 0) ∨
          ((sideStr side P r)[j] = true ∧
            (symClass (if (sideStr side P r)[j] then 1 else 0)).1 = 1) := by
        cases h : (sideStr side P r)[j] <;> simp [symClass]
      simp only [hbit, ↓reduceIte]
      by_cases hj1 : j + 1 < (sideStr side P r).length
      · simp only [hj1, ↓reduceIte]
        exact ih (j + 1) ps' hj1 hlen' hps' (by omega)
      · simp only [hj1, ↓reduceIte]
        have hdrop_nil : (sideStr side P r).drop (j + 1) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hdrop_nil] at hlen' ⊢
        cases ps' with
        | nil => rfl
        | cons _ _ => simp at hlen'

private lemma run_encodeBlock (P : List (Domino Bool)) (side : Bool) (b : EncBlock)
    (hb : BlockValid side P b) (isStart1 : Bool) :
    (validWordDFA P).run (if isStart1 then vwBase P side + 1 else vwBase P side)
      (encodeBlock side P b) = vwBase P side + 1 := by
  rcases hb with ⟨hdom5, hidx_lt, hplen, hps5⟩
  have hcount : ∀ (k c : ℕ), c + k < P.length →
      (validWordDFA P).run (vwBase P side + 3 + c) (List.replicate k 1) =
        vwBase P side + 3 + (c + k) := by
    intro k
    induction k with
    | zero => intro c _; simp [SymDFA.run]
    | succ k' ih =>
      intro c hc
      rw [List.replicate_succ, SymDFA.run, validWordDFA_delta_count P side c (by omega)]
      have h1 : (symClass 1).1 = 1 := rfl
      have hlt : c + 1 < P.length := by omega
      simp only [h1, hlt, and_self, ↓reduceIte]
      have hres := ih (c + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hres
  have hrw : encodeBlock side P b =
      3 :: b.domId :: (List.replicate b.domIdx 1 ++
        (0 :: encodePosList b.posIds (sideStr side P b.domIdx))) := by
    simp [encodeBlock, List.append_assoc]
  rw [hrw, SymDFA.run]
  have hstep1 : (validWordDFA P).delta (if isStart1 then vwBase P side + 1 else vwBase P side)
      (symClass 3) = vwBase P side + 2 := by
    cases isStart1
    · simp only [Bool.false_eq_true, ↓reduceIte, validWordDFA_delta_st0]; simp [symClass]
    · simp only [↓reduceIte, validWordDFA_delta_st1]; simp [symClass]
  rw [hstep1, SymDFA.run, validWordDFA_delta_st2]
  have hNpos : 0 < P.length := by omega
  simp only [(symClass_eq_iff b.domId).2.2.2.2.2.mpr hdom5, hNpos, and_self, ↓reduceIte]
  rw [SymDFA.run_append, ← Nat.add_zero (vwBase P side + 3), hcount b.domIdx 0 (by omega),
    Nat.zero_add, SymDFA.run, validWordDFA_delta_count P side b.domIdx hidx_lt]
  have h0 : (symClass 0).1 = 0 := rfl
  simp only [h0, Nat.zero_ne_one, false_and, ↓reduceIte]
  by_cases hlen0 : (sideStr side P b.domIdx).length = 0
  · simp only [hlen0, ↓reduceIte]
    have hsnil : sideStr side P b.domIdx = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hsnil] at hplen ⊢
    cases hps : b.posIds with
    | nil => rfl
    | cons _ _ => simp [hps] at hplen
  · simp only [hlen0, ↓reduceIte]
    have hpos : 0 < (sideStr side P b.domIdx).length := by omega
    simpa using run_encodePosList P side b.domIdx hidx_lt 0 b.posIds hpos
      (by simpa using hplen) hps5

private lemma validWordDFA_run_of_valid (P : List (Domino Bool)) {w : List ℕ}
    (hw : ValidWord P w) : (validWordDFA P).run 1 w = (validWordDFA P).accept := by
  rcases hw with ⟨bs₁, bs₂, hbs₁, hbs₂, hv₁, hv₂, rfl⟩
  have hhalf_step : ∀ (side : Bool) (rest : List EncBlock),
      (∀ b ∈ rest, BlockValid side P b) →
      (validWordDFA P).run (vwBase P side + 1) (rest.flatMap (encodeBlock side P)) =
        vwBase P side + 1 := by
    intro side rest
    induction rest with
    | nil => intro _; rfl
    | cons b tl ih =>
      intro hrest
      rw [List.flatMap_cons, SymDFA.run_append]
      have hb := run_encodeBlock P side b (hrest b List.mem_cons_self) true
      simp only [↓reduceIte] at hb
      rw [hb]
      exact ih (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
  have hhalf : ∀ (side : Bool) (bs : List EncBlock), bs ≠ [] →
      (∀ b ∈ bs, BlockValid side P b) →
      (validWordDFA P).run (vwBase P side) (bs.flatMap (encodeBlock side P)) =
        vwBase P side + 1 := by
    intro side bs hbs hv
    cases bs with
    | nil => exact False.elim (hbs rfl)
    | cons b₀ rest =>
      rw [List.flatMap_cons, SymDFA.run_append]
      have h0 := run_encodeBlock P side b₀ (hv b₀ List.mem_cons_self) false
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      rw [h0]
      exact hhalf_step side rest (fun b hb => hv b (List.mem_cons_of_mem _ hb))
  have hbase0 : vwBase P false = 1 := by simp [vwBase]
  have hacc : vwBase P true + 1 = (validWordDFA P).accept := by
    simp [vwBase, vwH, validWordDFA]; omega
  rw [← hbase0, SymDFA.run_append, hhalf false bs₁ hbs₁ hv₁, SymDFA.run, validWordDFA_delta_st1]
  have h22 : (symClass 2).1 = 2 := rfl
  simp only [h22, and_self, ↓reduceIte]
  have h23 : ¬ (2 = 3) := by decide
  simp only [h23, ↓reduceIte]
  rw [hhalf true bs₂ hbs₂ hv₂, hacc]

private lemma validWordDFA_run_pos_inv (P : List (Domino Bool)) (side : Bool)
    (r : ℕ) (hr : r < P.length) :
    ∀ (j : ℕ) (w : List ℕ), j < (sideStr side P r).length →
      (validWordDFA P).run (vwStPos P side r j 0) w = (validWordDFA P).accept →
      ∃ ps rest,
        ps.length = ((sideStr side P r).drop j).length ∧
        (∀ p ∈ ps, 5 ≤ p) ∧
        w = encodePosList ps ((sideStr side P r).drop j) ++ rest ∧
        (validWordDFA P).run (vwBase P side + 1) rest = (validWordDFA P).accept := by
  intro j w hj hrun
  have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
  induction hrem : (sideStr side P r).length - j generalizing j w with
  | zero => omega
  | succ k ih =>
    have hdrop : (sideStr side P r).drop j =
        (sideStr side P r)[j] :: (sideStr side P r).drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    cases w with
    | nil =>
      exact False.elim (vwStPos_ne_accept P side r j 0 hr hj (by omega) hrun)
    | cons d1 w1 =>
      rw [SymDFA.run, validWordDFA_delta_pos P side r j 0 hr hj (by omega)] at hrun
      simp only [↓reduceIte] at hrun
      split_ifs at hrun with hc4
      · have hd1 : d1 = 4 := (symClass_eq_iff d1).2.2.2.2.1.mp hc4
        subst hd1
        cases w1 with
        | nil =>
          exact False.elim (vwStPos_ne_accept P side r j 1 hr hj (by omega) hrun)
        | cons p w2 =>
          rw [SymDFA.run, validWordDFA_delta_pos P side r j 1 hr hj (by omega)] at hrun
          simp only [Nat.one_ne_zero, ↓reduceIte] at hrun
          split_ifs at hrun with hc5
          · have hp5 : 5 ≤ p := (symClass_eq_iff p).2.2.2.2.2.mp hc5
            cases w2 with
            | nil =>
              exact False.elim (vwStPos_ne_accept P side r j 2 hr hj (by omega) hrun)
            | cons b w3 =>
              rw [SymDFA.run, validWordDFA_delta_pos P side r j 2 hr hj (by omega)] at hrun
              have hgetD : (sideStr side P r).getD j false = (sideStr side P r)[j] := by
                simp [List.getD, List.getElem?_eq_getElem hj]
              simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hgetD] at hrun
              split_ifs at hrun with hbit hj1
              · have hb_eq : b = if (sideStr side P r)[j] then 1 else 0 := by
                  rcases hbit with ⟨hf, h0⟩ | ⟨ht, h1⟩
                  · rw [hf]; exact (symClass_eq_iff b).1.mp h0
                  · rw [ht]; exact (symClass_eq_iff b).2.1.mp h1
                subst hb_eq
                obtain ⟨ps', rest, hlen', hps', hw3, hrun'⟩ := ih (j + 1) w3 hj1 hrun (by omega)
                refine ⟨p :: ps', rest, ?_, ?_, ?_, hrun'⟩
                · rw [hdrop]; simp only [List.length_cons, hlen']
                · intro q hq
                  rcases List.mem_cons.mp hq with rfl | htl
                  · exact hp5
                  · exact hps' q htl
                · rw [hdrop, hw3]; rfl
              · have hb_eq : b = if (sideStr side P r)[j] then 1 else 0 := by
                  rcases hbit with ⟨hf, h0⟩ | ⟨ht, h1⟩
                  · rw [hf]; exact (symClass_eq_iff b).1.mp h0
                  · rw [ht]; exact (symClass_eq_iff b).2.1.mp h1
                subst hb_eq
                have hdrop_nil : (sideStr side P r).drop (j + 1) = [] :=
                  List.drop_eq_nil_of_le (by omega)
                refine ⟨[p], w3, ?_, by simp [hp5], ?_, hrun⟩
                · rw [hdrop, hdrop_nil]; rfl
                · rw [hdrop, hdrop_nil]; rfl
              · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)
          · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)
      · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)

private lemma validWordDFA_run_count_inv (P : List (Domino Bool)) (side : Bool)
    (r : ℕ) (hr : r < P.length) (w : List ℕ)
    (hrun : (validWordDFA P).run (vwBase P side + 3 + r) w = (validWordDFA P).accept) :
    ∃ k ps rest,
      r + k < P.length ∧
      ps.length = (sideStr side P (r + k)).length ∧
      (∀ p ∈ ps, 5 ≤ p) ∧
      w = List.replicate k 1 ++ 0 :: (encodePosList ps (sideStr side P (r + k)) ++ rest) ∧
      (validWordDFA P).run (vwBase P side + 1) rest = (validWordDFA P).accept := by
  have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
  induction hrem : P.length - r generalizing r w with
  | zero => omega
  | succ m ih =>
    cases w with
    | nil =>
      simp only [SymDFA.run, validWordDFA, vwBase, vwH] at hrun
      cases side <;> simp at hrun <;> omega
    | cons d w' =>
      rw [SymDFA.run, validWordDFA_delta_count P side r hr] at hrun
      split_ifs at hrun with hc1 hc0 hlen0
      · have hd1 : d = 1 := (symClass_eq_iff d).2.1.mp hc1.1
        subst hd1
        obtain ⟨k, ps, rest, hlt, hplen, hps5, hw', hrun'⟩ :=
          ih (r + 1) hc1.2 w' hrun (by omega)
        refine ⟨k + 1, ps, rest, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hplen,
          hps5, ?_, hrun'⟩
        rw [hw', List.replicate_succ, List.cons_append]
        simp [Nat.add_assoc, Nat.add_comm 1 k]
      · have hd0 : d = 0 := (symClass_eq_iff d).1.mp hc0
        subst hd0
        have hsnil : sideStr side P r = [] := List.eq_nil_of_length_eq_zero hlen0
        refine ⟨0, [], w', by omega, by simp [hsnil], by simp, by simp [hsnil, encodePosList], hrun⟩
      · have hd0 : d = 0 := (symClass_eq_iff d).1.mp hc0
        subst hd0
        obtain ⟨ps, rest, hplen, hps5, hw', hrun'⟩ :=
          validWordDFA_run_pos_inv P side r hr 0 w' (by omega) hrun
        exact ⟨0, ps, rest, by omega, by simpa using hplen, hps5, by simpa using hw', hrun'⟩
      · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)

private lemma validWordDFA_run_afterDom_inv (P : List (Domino Bool)) (side : Bool) (w : List ℕ)
    (hrun : (validWordDFA P).run (vwBase P side + 2) w = (validWordDFA P).accept) :
    ∃ b rest,
      BlockValid side P b ∧
      3 :: w = encodeBlock side P b ++ rest ∧
      rest.length < w.length ∧
      (validWordDFA P).run (vwBase P side + 1) rest = (validWordDFA P).accept := by
  have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
  cases w with
  | nil =>
    simp only [SymDFA.run, validWordDFA, vwBase, vwH] at hrun
    cases side <;> simp at hrun <;> omega
  | cons a w1 =>
    rw [SymDFA.run, validWordDFA_delta_st2] at hrun
    split_ifs at hrun with hc5
    · have ha5 : 5 ≤ a := (symClass_eq_iff a).2.2.2.2.2.mp hc5.1
      have hrun' : (validWordDFA P).run (vwBase P side + 3 + 0) w1 = (validWordDFA P).accept := by
        simpa using hrun
      obtain ⟨k, ps, rest, hk, hplen, hps5, hw1, hrest⟩ :=
        validWordDFA_run_count_inv P side 0 hc5.2 w1 hrun'
      simp only [Nat.zero_add] at hk hplen hw1
      refine ⟨⟨a, k, ps⟩, rest, ⟨ha5, hk, hplen, hps5⟩, ?_, ?_, hrest⟩
      · rw [hw1]; simp [encodeBlock, List.append_assoc]
      · rw [hw1]; simp; omega
    · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)

private lemma validWordDFA_run_bot1_inv (P : List (Domino Bool)) :
    ∀ (n : ℕ) (w : List ℕ), w.length ≤ n →
      (validWordDFA P).run (vwBase P true + 1) w = (validWordDFA P).accept →
      ∃ bs₂ : List EncBlock,
        (∀ b ∈ bs₂, BlockValid true P b) ∧ w = bs₂.flatMap (encodeBlock true P) := by
  intro n
  induction n with
  | zero =>
    intro w hlen _
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp, by simp [hnil]⟩
  | succ m ih =>
    intro w hlen hrun
    have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
    cases w with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons d w' =>
      rw [SymDFA.run, validWordDFA_delta_st1] at hrun
      simp only [Bool.true_eq_false, false_and, ↓reduceIte] at hrun
      split_ifs at hrun with hc3
      · have hd3 : d = 3 := (symClass_eq_iff d).2.2.2.1.mp hc3
        subst hd3
        obtain ⟨b, rest, hb, heq, hlt, hrest⟩ := validWordDFA_run_afterDom_inv P true w' hrun
        obtain ⟨bs₂, hv₂, hrest_eq⟩ := ih rest (by simp at hlen; omega) hrest
        refine ⟨b :: bs₂, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hb
          · exact hv₂ x htl
        · rw [heq, hrest_eq, List.flatMap_cons]
      · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)

private lemma validWordDFA_run_bot0_inv (P : List (Domino Bool)) (w : List ℕ)
    (hrun : (validWordDFA P).run (vwBase P true) w = (validWordDFA P).accept) :
    ∃ bs₂ : List EncBlock,
      bs₂ ≠ [] ∧ (∀ b ∈ bs₂, BlockValid true P b) ∧ w = bs₂.flatMap (encodeBlock true P) := by
  have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
  cases w with
  | nil =>
    simp only [SymDFA.run, validWordDFA, vwBase, vwH] at hrun
    simp only [↓reduceIte, Nat.one_mul] at hrun
    omega
  | cons d w' =>
    rw [SymDFA.run, validWordDFA_delta_st0] at hrun
    split_ifs at hrun with hc3
    · have hd3 : d = 3 := (symClass_eq_iff d).2.2.2.1.mp hc3
      subst hd3
      obtain ⟨b, rest, hb, heq, _, hrest⟩ := validWordDFA_run_afterDom_inv P true w' hrun
      obtain ⟨bs₂, hv₂, hrest_eq⟩ := validWordDFA_run_bot1_inv P rest.length rest le_rfl hrest
      refine ⟨b :: bs₂, List.cons_ne_nil _ _, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hb
        · exact hv₂ x htl
      · rw [heq, hrest_eq, List.flatMap_cons]
    · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)

private lemma validWordDFA_run_top1_inv (P : List (Domino Bool)) :
    ∀ (n : ℕ) (w : List ℕ), w.length ≤ n →
      (validWordDFA P).run (vwBase P false + 1) w = (validWordDFA P).accept →
      ∃ bs₁ bs₂ : List EncBlock,
        bs₂ ≠ [] ∧
        (∀ b ∈ bs₁, BlockValid false P b) ∧
        (∀ b ∈ bs₂, BlockValid true P b) ∧
        w = bs₁.flatMap (encodeBlock false P) ++ 2 :: bs₂.flatMap (encodeBlock true P) := by
  intro n
  induction n with
  | zero =>
    intro w hlen hrun
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [SymDFA.run, validWordDFA, vwBase, vwH, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_mul] at hrun
    omega
  | succ m ih =>
    intro w hlen hrun
    have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
    cases w with
    | nil =>
      simp only [SymDFA.run, validWordDFA, vwBase, vwH, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_mul] at hrun
      omega
    | cons d w' =>
      rw [SymDFA.run, validWordDFA_delta_st1] at hrun
      simp only [true_and] at hrun
      split_ifs at hrun with hc3 hc2
      · have hd3 : d = 3 := (symClass_eq_iff d).2.2.2.1.mp hc3
        subst hd3
        obtain ⟨b, rest, hb, heq, hlt, hrest⟩ := validWordDFA_run_afterDom_inv P false w' hrun
        obtain ⟨bs₁, bs₂, hbs₂, hv₁, hv₂, hrest_eq⟩ := ih rest (by simp at hlen; omega) hrest
        refine ⟨b :: bs₁, bs₂, hbs₂, ?_, hv₂, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hb
          · exact hv₁ x htl
        · rw [heq, hrest_eq, List.flatMap_cons, List.append_assoc]
      · have hd2 : d = 2 := (symClass_eq_iff d).2.2.1.mp hc2
        subst hd2
        obtain ⟨bs₂, hbs₂, hv₂, hw'⟩ := validWordDFA_run_bot0_inv P w' hrun
        exact ⟨[], bs₂, hbs₂, by simp, hv₂, by simp [hw']⟩
      · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)

/-- Exact characterization of acceptance by `validWordDFA P`. -/
lemma validWordDFA_run_accept_iff (P : List (Domino Bool)) (w : List ℕ) :
    (validWordDFA P).run 1 w = (validWordDFA P).accept ↔ ValidWord P w := by
  constructor
  · intro hrun
    have hacc_ne0 : (validWordDFA P).accept ≠ 0 := by simp [validWordDFA]
    have hbase0 : vwBase P false = 1 := by simp [vwBase]
    rw [← hbase0] at hrun
    cases w with
    | nil =>
      simp only [SymDFA.run, validWordDFA, vwBase, vwH, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_mul] at hrun
      omega
    | cons d w' =>
      rw [SymDFA.run, validWordDFA_delta_st0] at hrun
      split_ifs at hrun with hc3
      · have hd3 : d = 3 := (symClass_eq_iff d).2.2.2.1.mp hc3
        subst hd3
        obtain ⟨b, rest, hb, heq, _, hrest⟩ := validWordDFA_run_afterDom_inv P false w' hrun
        obtain ⟨bs₁, bs₂, hbs₂, hv₁, hv₂, hrest_eq⟩ :=
          validWordDFA_run_top1_inv P rest.length rest le_rfl hrest
        refine ⟨b :: bs₁, bs₂, List.cons_ne_nil _ _, hbs₂, ?_, hv₂, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hb
          · exact hv₁ x htl
        · rw [heq, hrest_eq, List.flatMap_cons, List.append_assoc]
      · rw [validWordDFA_run_dead] at hrun; exact False.elim (hacc_ne0 hrun.symm)
  · exact validWordDFA_run_of_valid P

/-- Exact specification of `badSyntaxHLRA P`. -/
lemma badSyntaxHLRA_spec (P : List (Domino Bool)) (w : List ℕ) :
    (badSyntaxHLRA P).Accepts 1 0 0 w ↔ ¬ ValidWord P w := by
  have h1 : 1 < (validWordDFA P).numStates := by simp [validWordDFA]
  rw [badSyntaxHLRA, (validWordDFA P).toComplementHLRA_accepts_iff (validWordDFA_closed P) w 1 h1]
  exact not_congr (validWordDFA_run_accept_iff P w)

/-! ### Primitive recursiveness of `pcpToRA` and undecidability of RA universality -/

private lemma primrec_maxSideLen : Primrec maxSideLen := by
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
      fun ⟨a, b⟩ => by dsimp; split_ifs <;> omega
  have hstep : Primrec₂ (fun (_ : List (Domino Bool)) (p : ℕ × Domino Bool) =>
      max p.1 (max p.2.top.length p.2.bottom.length)) :=
    hmax.comp (Primrec.fst.comp Primrec.snd) <|
      hmax.comp
        (Primrec.list_length.comp (Domino.primrec_top.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_length.comp (Domino.primrec_bottom.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private lemma primrec_sideStr :
    Primrec (fun x : Bool × List (Domino Bool) × ℕ => sideStr x.1 x.2.1 x.2.2) := by
  have hget : Primrec (fun x : Bool × List (Domino Bool) × ℕ => x.2.1[x.2.2]?) :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hsome : Primrec₂ (fun (x : Bool × List (Domino Bool) × ℕ) (d : Domino Bool) =>
      if x.1 then d.bottom else d.top) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
      (Domino.primrec_bottom.comp Primrec.snd)
      (Domino.primrec_top.comp Primrec.snd)
  exact (Primrec.option_casesOn hget (Primrec.const []) hsome).of_eq fun ⟨s, P, r⟩ => by
    simp only [sideStr]; cases P[r]? <;> simp

private lemma primrec_validWordDelta (c : Fin 6) :
    Primrec₂ (fun (P : List (Domino Bool)) (q : ℕ) => validWordDelta P q c) := by
  have hP : Primrec (fun x : List (Domino Bool) × ℕ => x.1) := Primrec.fst
  have hq : Primrec (fun x : List (Domino Bool) × ℕ => x.2) := Primrec.snd
  have hN : Primrec (fun x : List (Domino Bool) × ℕ => x.1.length) := Primrec.list_length.comp hP
  have hM : Primrec (fun x : List (Domino Bool) × ℕ => maxSideLen x.1 + 1) :=
    Primrec.nat_add.comp (primrec_maxSideLen.comp hP) (Primrec.const 1)
  have hH : Primrec (fun x : List (Domino Bool) × ℕ =>
      3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hN)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) hN) hM)
  have hq' : Primrec (fun x : List (Domino Bool) × ℕ => x.2 - 1) :=
    Primrec.nat_sub.comp hq (Primrec.const 1)
  have hsideIdx : Primrec (fun x : List (Domino Bool) × ℕ =>
      (x.2 - 1) / (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1))) :=
    Primrec.nat_div.comp hq' hH
  have hoff : Primrec (fun x : List (Domino Bool) × ℕ =>
      (x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1))) :=
    Primrec.nat_mod.comp hq' hH
  have hsideB : Primrec (fun x : List (Domino Bool) × ℕ =>
      decide ((x.2 - 1) / (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) = 1)) :=
    Primrec.ite (Primrec.eq.comp hsideIdx (Primrec.const 1))
      (Primrec.const true) (Primrec.const false) |>.of_eq fun x => by
      split_ifs with h <;> simp [h]
  have hbase : Primrec (fun x : List (Domino Bool) × ℕ =>
      1 + ((x.2 - 1) / (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1))) *
        (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1))) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hsideIdx hH)
  -- Sub-expressions for the `off < 3 + N` and `off ≥ 3 + N` branches
  have hr1 : Primrec (fun x : List (Domino Bool) × ℕ =>
      (x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) - 3) :=
    Primrec.nat_sub.comp hoff (Primrec.const 3)
  have hs1 : Primrec (fun x : List (Domino Bool) × ℕ =>
      sideStr (decide ((x.2 - 1) / (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) = 1))
        x.1 ((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) - 3)) :=
    primrec_sideStr.comp (Primrec₂.pair.comp hsideB (Primrec₂.pair.comp hP hr1))
  have ht : Primrec (fun x : List (Domino Bool) × ℕ =>
      (x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) - (3 + x.1.length)) :=
    Primrec.nat_sub.comp hoff (Primrec.nat_add.comp (Primrec.const 3) hN)
  have hslot : Primrec (fun x : List (Domino Bool) × ℕ =>
      ((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
        (3 + x.1.length)) / 3) :=
    Primrec.nat_div.comp ht (Primrec.const 3)
  have hph : Primrec (fun x : List (Domino Bool) × ℕ =>
      ((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
        (3 + x.1.length)) % 3) :=
    Primrec.nat_mod.comp ht (Primrec.const 3)
  have hr2 : Primrec (fun x : List (Domino Bool) × ℕ =>
      (((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
        (3 + x.1.length)) / 3) /
        (maxSideLen x.1 + 1)) :=
    Primrec.nat_div.comp hslot hM
  have hj2 : Primrec (fun x : List (Domino Bool) × ℕ =>
      (((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
        (3 + x.1.length)) / 3) %
        (maxSideLen x.1 + 1)) :=
    Primrec.nat_mod.comp hslot hM
  have hs2 : Primrec (fun x : List (Domino Bool) × ℕ =>
      sideStr (decide ((x.2 - 1) / (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) = 1))
        x.1
        ((((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
          (3 + x.1.length)) / 3) /
          (maxSideLen x.1 + 1))) :=
    primrec_sideStr.comp (Primrec₂.pair.comp hsideB (Primrec₂.pair.comp hP hr2))
  have hbit : Primrec (fun x : List (Domino Bool) × ℕ =>
      (sideStr (decide ((x.2 - 1) / (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) = 1))
        x.1
        ((((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
          (3 + x.1.length)) / 3) /
          (maxSideLen x.1 + 1))).getD
        ((((x.2 - 1) % (3 + x.1.length + 3 * x.1.length * (maxSideLen x.1 + 1)) -
          (3 + x.1.length)) / 3) %
          (maxSideLen x.1 + 1)) false) :=
    (Primrec.list_getD false).comp hs2 hj2
  have hposBase := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hbase (Primrec.const 3)) hN)
    (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hr2 hM) hj2))
  have hposNext := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hbase (Primrec.const 3)) hN)
    (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hr2 hM)
        (Primrec.nat_add.comp hj2 (Primrec.const 1))))
  have hcEq : ∀ k : ℕ, PrimrecPred (fun _ : List (Domino Bool) × ℕ => c.1 = k) := fun k =>
    Primrec.eq.comp (Primrec.const c.1) (Primrec.const k)
  have hbr_ph2 :=
    Primrec.ite
      (PrimrecPred.or
        (PrimrecPred.and (Primrec.eq.comp hbit (Primrec.const false)) (hcEq 0))
        (PrimrecPred.and (Primrec.eq.comp hbit (Primrec.const true)) (hcEq 1)))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_add.comp hj2 (Primrec.const 1))
          (Primrec.list_length.comp hs2))
        hposNext (Primrec.nat_add.comp hbase (Primrec.const 1)))
      (Primrec.const 0)
  have hbr_pos :=
    Primrec.ite
      (PrimrecPred.and (Primrec.nat_lt.comp hr2 hN)
        (Primrec.nat_lt.comp hj2 (Primrec.list_length.comp hs2)))
      (Primrec.ite (Primrec.eq.comp hph (Primrec.const 0))
        (Primrec.ite (hcEq 4)
          (Primrec.nat_add.comp hposBase (Primrec.const 1)) (Primrec.const 0))
        (Primrec.ite (Primrec.eq.comp hph (Primrec.const 1))
          (Primrec.ite (hcEq 5)
            (Primrec.nat_add.comp hposBase (Primrec.const 2)) (Primrec.const 0))
          hbr_ph2))
      (Primrec.const 0)
  have hbr_cnt :=
    Primrec.ite
      (PrimrecPred.and (hcEq 1)
        (Primrec.nat_lt.comp (Primrec.nat_add.comp hr1 (Primrec.const 1)) hN))
      (Primrec.nat_add.comp (Primrec.nat_add.comp hbase (Primrec.const 3))
        (Primrec.nat_add.comp hr1 (Primrec.const 1)))
      (Primrec.ite (hcEq 0)
        (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hs1) (Primrec.const 0))
          (Primrec.nat_add.comp hbase (Primrec.const 1))
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_add.comp hbase (Primrec.const 3)) hN)
            (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp hr1 hM))))
        (Primrec.const 0))
  have hbr_inner :=
    Primrec.ite (Primrec.eq.comp hoff (Primrec.const 0))
      (Primrec.ite (hcEq 3)
        (Primrec.nat_add.comp hbase (Primrec.const 2)) (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hoff (Primrec.const 1))
        (Primrec.ite (hcEq 3) (Primrec.nat_add.comp hbase (Primrec.const 2))
          (Primrec.ite (PrimrecPred.and (Primrec.eq.comp hsideIdx (Primrec.const 0)) (hcEq 2))
            (Primrec.nat_add.comp (Primrec.const 1) hH) (Primrec.const 0)))
        (Primrec.ite (Primrec.eq.comp hoff (Primrec.const 2))
          (Primrec.ite (PrimrecPred.and (hcEq 5) (Primrec.nat_lt.comp (Primrec.const 0) hN))
            (Primrec.nat_add.comp hbase (Primrec.const 3)) (Primrec.const 0))
          (Primrec.ite (Primrec.nat_lt.comp hoff (Primrec.nat_add.comp (Primrec.const 3) hN))
            hbr_cnt hbr_pos)))
  have hall :=
    Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) hsideIdx) (Primrec.const 0) hbr_inner)
  exact hall.of_eq fun ⟨P, q⟩ => rfl

/-- Constructing `badSyntaxHLRA P` is primitive recursive. -/
theorem primrec_badSyntaxHLRA : Primrec badSyntaxHLRA := by
  have hN : Primrec (fun P : List (Domino Bool) => P.length) := Primrec.list_length
  have hM : Primrec (fun P : List (Domino Bool) => maxSideLen P + 1) :=
    Primrec.nat_add.comp primrec_maxSideLen (Primrec.const 1)
  have hH : Primrec (fun P : List (Domino Bool) =>
      3 + P.length + 3 * P.length * (maxSideLen P + 1)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hN)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) hN) hM)
  have hnum : Primrec (fun P : List (Domino Bool) => (badSyntaxHLRA P).numStates) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) hH)
  have haccSt : Primrec (fun P : List (Domino Bool) => (validWordDFA P).accept) :=
    Primrec.nat_add.comp (Primrec.const 2) hH
  have hrange : Primrec (fun P : List (Domino Bool) => List.range (badSyntaxHLRA P).numStates) :=
    Primrec.list_range.comp hnum
  have hacc : Primrec (fun P : List (Domino Bool) => (badSyntaxHLRA P).acceptStates) := by
    have hfm : Primrec (fun P : List (Domino Bool) =>
        (List.range (badSyntaxHLRA P).numStates).filterMap fun q =>
          if q ≠ (validWordDFA P).accept then some q else none) :=
      Primrec.listFilterMap hrange
        (Primrec.ite (PrimrecPred.not (Primrec.eq.comp Primrec.snd (haccSt.comp Primrec.fst)))
          (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
    refine hfm.of_eq fun P => ?_
    change (List.range (validWordDFA P).numStates).filterMap _ =
      (List.range (validWordDFA P).numStates).filter _
    induction List.range (validWordDFA P).numStates with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a = (validWordDFA P).accept
      · simp only [List.filterMap_cons, List.filter_cons, h, ne_eq, not_true_eq_false, ↓reduceIte,
          decide_false, Bool.false_eq_true, ih]
      · simp only [List.filterMap_cons, List.filter_cons, h, ne_eq, not_false_eq_true, ↓reduceIte,
          decide_true, ih]
  have hmk : ∀ (c : Fin 6) (g : SymGuard),
      Primrec₂ (fun (P : List (Domino Bool)) (q : ℕ) =>
        (q, g, RegAction.keep, validWordDelta P q c)) :=
    fun c g =>
      Primrec₂.pair.comp Primrec.snd <|
        Primrec₂.pair.comp (Primrec.const g) <|
          Primrec₂.pair.comp (Primrec.const RegAction.keep) (primrec_validWordDelta c)
  have hedges : Primrec (fun P : List (Domino Bool) => (badSyntaxHLRA P).edges) :=
    Primrec.list_flatMap hrange <|
      Primrec.list_cons.comp (hmk 0 (.eqReg 0)) <|
        Primrec.list_cons.comp (hmk 1 (.eqReg 1)) <|
          Primrec.list_cons.comp (hmk 2 (.eqReg 2)) <|
            Primrec.list_cons.comp (hmk 3 (.eqReg 3)) <|
              Primrec.list_cons.comp (hmk 4 (.eqReg 4)) <|
                Primrec.list_cons.comp (hmk 5 .nonMarker) (Primrec.const [])
  have htuple : Primrec (fun P : List (Domino Bool) => HLRA.equivTuple (badSyntaxHLRA P)) :=
    Primrec₂.pair.comp hnum <|
      Primrec₂.pair.comp (Primrec.const 1) <|
        Primrec₂.pair.comp hacc hedges
  exact (Primrec.of_equiv_symm (e := HLRA.equivTuple)).comp htuple

/-- Start state of `badSyntaxHLRA P`. -/
@[simp] theorem badSyntaxHLRA_startState (P : List (Domino Bool)) :
    (badSyntaxHLRA P).startState = 1 := by rfl

end Papers.arxiv_2203_11826
