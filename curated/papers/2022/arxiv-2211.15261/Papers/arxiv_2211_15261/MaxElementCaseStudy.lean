module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2211_15261.ClassicAndBlockCbC
public import PaperLib.Logic.HoareRefinement.GuardedCommand
public import PaperLib.Logic.HoareRefinement.Refinement

/-!
# CbC-Block Case Study: `maxElement` and `Listing 2` Precondition Counterexample

Formalizes the running `maxElement` derivation (Section 3.1, Listings 1--4) of Runge, Bordis,
Potanin, Thüm, and Schaefer (*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`,
LMCS 19(2:16), 2023), together with a counterexample demonstrating that `Listing 2`'s shortened
precondition `list.size() > 0` requires the `i == list.get(0) && j == 1` initialization contract
from `Listing 1` (`maxElementB1Pre`).

## Main declarations

- `Papers.arxiv_2211_15261.MaxElementState`, `Papers.arxiv_2211_15261.IsMaxInList`,
  `Papers.arxiv_2211_15261.maxElementStep0`, `Papers.arxiv_2211_15261.maxElementStep1`,
  `Papers.arxiv_2211_15261.maxElementFinal`: states, contracts, and stepwise CbC-Block programs
  for `maxElement` (`Listings 1--4`).
- `Papers.arxiv_2211_15261.maxElement_b2_framed_valid`,
  `Papers.arxiv_2211_15261.maxElement_b2_valid`,
  `Papers.arxiv_2211_15261.maxElement_b1_framed_valid`,
  `Papers.arxiv_2211_15261.maxElement_b1_valid`: framed and unary correctness of `B1` and `B2`.
- `Papers.arxiv_2211_15261.maxElement_b1_fails_without_init`: counterexample (`list = [5]`,
  `i = 0`, `j = 2`) showing `Listing 2`'s weakened precondition `maxElementPre` falsifies both
  `HoareValid` and `Diamond` for the instantiated `B1` loop.
- `Papers.arxiv_2211_15261.maxElement_pre_nonvacuous`: standing-hypothesis non-vacuity witness
  for `env`, `maxElementB1Pre`, and `maxElementPre ∧ ¬ maxElementPost`.
- `Papers.arxiv_2211_15261.maxElement_final_framed_valid_and_diamond`,
  `Papers.arxiv_2211_15261.maxElement_final_valid`,
  `Papers.arxiv_2211_15261.maxElement_final_diamond`,
  `Papers.arxiv_2211_15261.maxElement_concrete_witness`: end-to-end total correctness and
  concrete evaluation of `maxElementFinal`.
-/

public section

namespace Papers.arxiv_2211_15261

open HoareRefinement

section MaxElementCaseStudy

/-- Program state for the `maxElement(List list)` CbC-Block derivation (Section 3.1,
Listings 1--4), pairing the immutable input integer list `list` with local variable store `vars`.
-/
@[ext]
structure MaxElementState where
  /-- Input integer list passed to `maxElement`. -/
  list : List Int
  /-- Local variable store mapping variable names (`"i"`, `"j"`) to integer values. -/
  vars : String → Int

/-- Predicate asserting that `m` is the maximum element of `xs`: `m ∈ xs` and every element of `xs`
is at most `m` (Listing 1, lines 372--373). -/
@[expose] def IsMaxInList (xs : List Int) (m : Int) : Prop :=
  m ∈ xs ∧ ∀ (q : ℕ) (hq : q < xs.length), xs[q] ≤ m

/-- Helper extracting element `0` of `xs` via pattern matching without totalized indexing. -/
@[expose] def headInt (xs : List Int) : Int :=
  match xs with
  | x :: _ => x
  | [] => 0

private theorem headInt_mem {xs : List Int} (hpos : 0 < xs.length) : headInt xs ∈ xs := by
  cases xs with
  | nil => simp at hpos
  | cons x tl => simp [headInt]

private theorem headInt_eq_getElem {xs : List Int} (hpos : 0 < xs.length) :
    headInt xs = xs[0] := by
  cases xs with
  | nil => simp at hpos
  | cons x tl => rfl

private theorem getD_eq_getElem_int {xs : List Int} {n : ℕ} (hn : n < xs.length) :
    xs.getD n 0 = xs[n] := by
  simp [hn]

/-- Precondition of `maxElement` (`Listing 1`, line 371) and shortened `B1` precondition printed in
`Listing 2` (line 423): `list.size() > 0`. -/
@[expose] def maxElementPre (σ : MaxElementState) : Prop :=
  0 < σ.list.length

/-- Postcondition of `maxElement` and block `B1` (`Listing 1`, lines 372--373). -/
@[expose] def maxElementPost (σ : MaxElementState) : Prop :=
  IsMaxInList σ.list (σ.vars "i")

/-- Precondition of block `B1` after initializing `i = list.get(0); j = 1` (`Listing 1`,
line 383; referenced as the intended repeated contract of `B1` in `LMCS.tex:409`). -/
@[expose] def maxElementB1Pre (σ : MaxElementState) : Prop :=
  0 < σ.list.length ∧ σ.vars "i" = headInt σ.list ∧ σ.vars "j" = 1

/-- Loop invariant for the refinement of block `B1` (`Listing 2`, lines 428--429). -/
@[expose] def maxElementB1Inv (σ : MaxElementState) : Prop :=
  σ.vars "i" ∈ σ.list ∧ 0 < σ.vars "j" ∧ σ.vars "j" ≤ (σ.list.length : Int) ∧
    ∀ (q : ℕ) (hq : (q : Int) < σ.vars "j"), ∃ hq' : q < σ.list.length, σ.list[q] ≤ σ.vars "i"

/-- Loop variant `list.size() - j` for block `B1` (`Listing 2`, line 430). -/
@[expose] def maxElementB1Var (σ : MaxElementState) : Int :=
  (σ.list.length : Int) - σ.vars "j"

/-- Loop guard `j < list.size()` for block `B1` (`Listing 2`, line 431). -/
@[expose] def maxElementB1Guard (σ : MaxElementState) : Prop :=
  σ.vars "j" < (σ.list.length : Int)

/-- Precondition of inner block `B2` (`Listing 2`, lines 435--436; `Listing 3`, lines 461--462). -/
@[expose] def maxElementB2Pre (σ : MaxElementState) : Prop :=
  σ.vars "i" ∈ σ.list ∧ 0 < σ.vars "j" ∧ σ.vars "j" < (σ.list.length : Int) ∧
    ∀ (q : ℕ) (hq : (q : Int) < σ.vars "j"), ∃ hq' : q < σ.list.length, σ.list[q] ≤ σ.vars "i"

/-- Postcondition of inner block `B2` (`Listing 2`, lines 437--438; `Listing 3`, lines 463--464).
-/
@[expose] def maxElementB2Post (σ : MaxElementState) : Prop :=
  σ.vars "i" ∈ σ.list ∧ 0 < σ.vars "j" ∧ σ.vars "j" < (σ.list.length : Int) ∧
    ∀ (q : ℕ) (hq : (q : Int) < σ.vars "j" + 1),
      ∃ hq' : q < σ.list.length, σ.list[q] ≤ σ.vars "i"

/-- Refinement of inner block `B2` (`Listing 3`, lines 467--469):
`if (list.get(j) > i) { i = list.get(j); }`. -/
@[expose] def blockB2Body : Stmt MaxElementState :=
  .cond
    [ (fun σ ↦ σ.vars "i" < σ.list.getD (σ.vars "j").toNat 0,
        .assign fun σ ↦
          { σ with
            vars := fun y ↦ if y = "i" then σ.list.getD (σ.vars "j").toNat 0 else σ.vars y }),
      (fun σ ↦ σ.list.getD (σ.vars "j").toNat 0 ≤ σ.vars "i", .skip) ]

/-- Framed postcondition of outer block `B1`: establishes `maxElementPost` while leaving `list`
unchanged. -/
@[expose] def maxElementB1Frame (σ₀ σ₁ : MaxElementState) : Prop :=
  maxElementPost σ₁ ∧ σ₁.list = σ₀.list

/-- Framed postcondition of inner block `B2`: establishes `maxElementB2Post` while leaving `list`
and `"j"` unchanged (`accessible = [list, j]`, `assignable = [i]`). -/
@[expose] def maxElementB2Frame (σ₀ σ₁ : MaxElementState) : Prop :=
  maxElementB2Post σ₁ ∧ σ₁.list = σ₀.list ∧ σ₁.vars "j" = σ₀.vars "j"

/-- Framed verification of inner block `B2` (`Listing 3`, Section 3.2): executing `blockB2Body`
from `σ₀` satisfying `maxElementB2Pre` establishes `maxElementB2Frame σ₀` (preserving `list` and
`"j"`). -/
theorem maxElement_b2_framed_valid (env : String → MethodSpec MaxElementState)
    (σ₀ : MaxElementState) :
    HoareValid env (fun σ ↦ σ = σ₀ ∧ maxElementB2Pre σ)
      blockB2Body (maxElementB2Frame σ₀) := by
  dsimp only [blockB2Body]
  rw [cbc_cond_iff]
  refine ⟨fun σ _ ↦ ?_, fun b hb σ ⟨⟨hσ₀, hpre⟩, hguard⟩ ↦ ?_⟩
  · rcases lt_or_ge (σ.vars "i") (σ.list.getD (σ.vars "j").toNat 0) with hlt | hge
    · exact ⟨_, List.mem_cons_self, hlt⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hge⟩
  · subst hσ₀
    rcases hpre with ⟨hiMem, hjPos, hjLt, hle⟩
    have hjNonneg : 0 ≤ σ.vars "j" := le_of_lt hjPos
    have hjNatLt : (σ.vars "j").toNat < σ.list.length := by omega
    have hjCast : ((σ.vars "j").toNat : Int) = σ.vars "j" := Int.toNat_of_nonneg hjNonneg
    have hget : σ.list.getD (σ.vars "j").toNat 0 = σ.list[(σ.vars "j").toNat] :=
      getD_eq_getElem_int hjNatLt
    rcases List.mem_cons.1 hb with rfl | hb'
    · rw [wp_assign]
      change σ.vars "i" < σ.list.getD (σ.vars "j").toNat 0 at hguard
      rw [hget] at hguard ⊢
      refine ⟨⟨?_, hjPos, hjLt, fun q hq ↦ ?_⟩, rfl, rfl⟩
      · simp only [↓reduceIte]
        exact List.getElem_mem hjNatLt
      · simp only [show ("j" = "i") = False by decide, ↓reduceIte] at hq
        by_cases hqj : (q : Int) < σ.vars "j"
        · obtain ⟨hq', hqle⟩ := hle q hqj
          exact ⟨hq', le_of_lt (lt_of_le_of_lt hqle hguard)⟩
        · have hqeq : q = (σ.vars "j").toNat := by omega
          subst hqeq
          exact ⟨hjNatLt, le_rfl⟩
    · rcases List.mem_cons.1 hb' with rfl | hb''
      · rw [wp_skip]
        change σ.list.getD (σ.vars "j").toNat 0 ≤ σ.vars "i" at hguard
        rw [hget] at hguard
        refine ⟨⟨hiMem, hjPos, hjLt, fun q hq ↦ ?_⟩, rfl, rfl⟩
        by_cases hqj : (q : Int) < σ.vars "j"
        · exact hle q hqj
        · have hqeq : q = (σ.vars "j").toNat := by omega
          subst hqeq
          exact ⟨hjNatLt, hguard⟩
      · cases hb''

/-- Step 2 (`Listing 3`): `blockB2Body` satisfies
`{maxElementB2Pre} blockB2Body {maxElementB2Post}`. -/
theorem maxElement_b2_valid (env : String → MethodSpec MaxElementState) :
    HoareValid env maxElementB2Pre blockB2Body maxElementB2Post :=
  fun σ hpre ↦ Wp.mono env blockB2Body (fun _ h ↦ h.1) σ
    (maxElement_b2_framed_valid env σ σ ⟨rfl, hpre⟩)

/-- Refinement of outer block `B1` (`Listing 2`, lines 431--443), nesting inner abstract block
`{ \Block B2; }` inside the `while (j < list.size())` loop body. -/
@[expose] def blockB1Body : Stmt MaxElementState :=
  .loop maxElementB1Inv maxElementB1Var maxElementB1Guard
    (.seq (.block "B2" maxElementB2Pre maxElementB2Frame)
      (.assign fun σ ↦
        { σ with vars := fun y ↦ if y = "j" then σ.vars "j" + 1 else σ.vars y }))

/-- Initial `maxElement` program (`Listing 1`, lines 376--392) with `i = list.get(0)`, `j = 1`,
and abstract block `Block B1`. -/
@[expose] def maxElementStep0 : Stmt MaxElementState :=
  .seq
    (.seq
      (.assign fun σ ↦ { σ with vars := fun y ↦ if y = "i" then headInt σ.list else σ.vars y })
      (.assign fun σ ↦ { σ with vars := fun y ↦ if y = "j" then 1 else σ.vars y }))
    (.block "B1" maxElementB1Pre maxElementB1Frame)

/-- Step 1 (`Listing 2`): intermediate `maxElement` program obtained by instantiating outer block
`B1` in `maxElementStep0` with `blockB1Body` (still containing inner abstract block `B2`). -/
@[expose] def maxElementStep1 : Stmt MaxElementState :=
  maxElementStep0.substBlock "B1" blockB1Body

/-- Final flattened concrete `maxElement` program (`Listing 4`, lines 487--500) obtained by
instantiating `B2` with `blockB2Body` in `maxElementStep1`. -/
@[expose] def maxElementFinal : Stmt MaxElementState :=
  maxElementStep1.substBlock "B2" blockB2Body

/-- Counterexample to `Listing 2`'s shortened precondition (`LMCS.tex:423`): omitting
`i == list.get(0) && j == 1` (`Listing 1`, line 383; referenced in prose at `LMCS.tex:409`)
falsifies both `HoareValid` and `Diamond` for `blockB1Body.substBlock "B2" blockB2Body` on
`list = [5]`, `i = 0`, `j = 2`. -/
theorem maxElement_b1_fails_without_init (env : String → MethodSpec MaxElementState) :
    ¬ HoareValid env maxElementPre (blockB1Body.substBlock "B2" blockB2Body) maxElementPost ∧
    ¬ Diamond env maxElementPre (blockB1Body.substBlock "B2" blockB2Body) maxElementPost := by
  let stmt : Stmt MaxElementState := blockB1Body.substBlock "B2" blockB2Body
  let σ₀ : MaxElementState :=
    ⟨[5], fun y ↦ if y = "i" then 0 else if y = "j" then 2 else 0⟩
  have hconc : stmt.IsConcrete := by
    simp [stmt, blockB1Body, blockB2Body]
  have hpre : maxElementPre σ₀ := by
    simp [maxElementPre, σ₀]
  have hstep : BigStep env stmt σ₀ σ₀ := by
    dsimp only [stmt, blockB1Body, Stmt.substBlock_loop]
    exact BigStep.loopFalse (by simp [maxElementB1Guard, σ₀])
  have hnotpost : ¬ maxElementPost σ₀ := by
    intro hpost
    have hmem : (0 : Int) ∈ [5] := by simpa [maxElementPost, IsMaxInList, σ₀] using hpost.1
    simp at hmem
  have hnotdiam : ¬ Diamond env maxElementPre stmt maxElementPost := by
    intro hdiam
    obtain ⟨σ', hbig, hpost⟩ := hdiam σ₀ hpre
    dsimp only [stmt, blockB1Body, Stmt.substBlock_loop] at hbig
    cases hbig with
    | loopFalse => exact hnotpost hpost
    | loopTrue hg _ _ =>
        simp [maxElementB1Guard, σ₀] at hg
  refine ⟨fun hval ↦ hnotdiam (hoareValid_imp_diamond env hconc hval), hnotdiam⟩

/-- Repaired Step 1 (`Listing 2` using `Listing 1`'s full `B1` precondition `maxElementB1Pre`):
`blockB1Body` satisfies the framed contract
`{fun σ ↦ σ = σ₀ ∧ maxElementB1Pre σ} blockB1Body {maxElementB1Frame σ₀}` for every initial
state `σ₀`. -/
theorem maxElement_b1_framed_valid (env : String → MethodSpec MaxElementState)
    (σ₀ : MaxElementState) :
    HoareValid env (fun σ ↦ σ = σ₀ ∧ maxElementB1Pre σ) blockB1Body (maxElementB1Frame σ₀) := by
  intro σ hpre
  dsimp only [blockB1Body]
  rw [wp_loop]
  rw [← wp_loop env (fun σ ↦ maxElementB1Inv σ ∧ σ.list = σ₀.list) maxElementB1Var]
  refine (cbc_loop_sound env (fun σ ↦ σ = σ₀ ∧ maxElementB1Pre σ)
    (fun σ ↦ maxElementB1Inv σ ∧ σ.list = σ₀.list) maxElementB1Var maxElementB1Guard _
    (maxElementB1Frame σ₀) ?_ ?_ ?_ ?_) σ hpre
  · rintro σ ⟨rfl, hpos, hi, hj⟩
    dsimp only [maxElementB1Inv]
    rw [hi, hj]
    refine ⟨⟨headInt_mem hpos, by omega, by omega, fun q hq ↦ ?_⟩, rfl⟩
    have hq0 : q = 0 := by omega
    subst hq0
    exact ⟨hpos, le_of_eq (headInt_eq_getElem hpos).symm⟩
  · rintro σ ⟨⟨⟨hiMem, _, hjLe, hle⟩, hlist⟩, hnGuard⟩
    change ¬ (σ.vars "j" < (σ.list.length : Int)) at hnGuard
    refine ⟨⟨hiMem, fun q hq ↦ ?_⟩, hlist⟩
    obtain ⟨_, hqle⟩ := hle q (by omega)
    exact hqle
  · intro σ ⟨⟨hinv, hlist⟩, hguard⟩
    rw [wp_seq, wp_block]
    refine ⟨⟨hinv.1, hinv.2.1, hguard, hinv.2.2.2⟩,
      fun σ' ⟨⟨hi', hjPos', hjLt', hle'⟩, hlist', _⟩ ↦ ?_⟩
    rw [wp_assign]
    refine ⟨⟨hi', ?_, by simp; omega, fun q hq ↦ ?_⟩, hlist'.trans hlist⟩
    · simp only [↓reduceIte]; omega
    · simp only [↓reduceIte] at hq
      exact hle' q hq
  · intro V₀ σ ⟨⟨⟨hiMem, hjPos, hjLe, hle⟩, _⟩, hguard, hvar⟩
    rw [wp_seq, wp_block]
    refine ⟨⟨hiMem, hjPos, hguard, hle⟩,
      fun σ' ⟨⟨_, hjPos', hjLt', _⟩, hlist', hj'⟩ ↦ ?_⟩
    rw [wp_assign]
    change (σ.list.length : Int) - σ.vars "j" = V₀ at hvar
    change 0 ≤ (σ'.list.length : Int) - (σ'.vars "j" + 1) ∧
      (σ'.list.length : Int) - (σ'.vars "j" + 1) < V₀
    rw [hj'] at hjPos'
    rw [hlist', hj'] at hjLt' ⊢
    omega

/-- Repaired Step 1 (`Listing 2` using `Listing 1`'s full `B1` precondition `maxElementB1Pre`):
`blockB1Body` satisfies `{maxElementB1Pre} blockB1Body {maxElementPost}`. -/
theorem maxElement_b1_valid (env : String → MethodSpec MaxElementState) :
    HoareValid env maxElementB1Pre blockB1Body maxElementPost :=
  fun σ hpre ↦ Wp.mono env blockB1Body (fun _ h ↦ h.1) σ
    (maxElement_b1_framed_valid env σ σ ⟨rfl, hpre⟩)

/-- Step 0 (`Listing 1`): `maxElementStep0` satisfies the framed contract
`{fun σ ↦ σ = σ₀ ∧ maxElementPre σ} maxElementStep0 {maxElementB1Frame σ₀}` for every `σ₀`. -/
theorem maxElement_step0_framed_valid (env : String → MethodSpec MaxElementState)
    (σ₀ : MaxElementState) :
    HoareValid env (fun σ ↦ σ = σ₀ ∧ maxElementPre σ)
      maxElementStep0 (maxElementB1Frame σ₀) := by
  rintro σ ⟨rfl, hpos⟩
  dsimp only [maxElementStep0]
  rw [wp_seq, wp_seq, wp_assign, wp_assign, wp_block]
  exact ⟨⟨hpos, rfl, rfl⟩, fun _ hpost ↦ hpost⟩

/-- Step 0 (`Listing 1`): `maxElementStep0` satisfies
`{maxElementPre} maxElementStep0 {maxElementPost}`. -/
theorem maxElement_step0_valid (env : String → MethodSpec MaxElementState) :
    HoareValid env maxElementPre maxElementStep0 maxElementPost :=
  fun σ hpre ↦ Wp.mono env maxElementStep0 (fun _ h ↦ h.1) σ
    (maxElement_step0_framed_valid env σ σ ⟨rfl, hpre⟩)

/-- Step 1 (`Listing 2`): instantiating `B1` in `maxElementStep0` with `blockB1Body` via
`Stmt.substBlock_sound` yields framed correctness for `maxElementStep1`. -/
theorem maxElement_step1_framed_valid (env : String → MethodSpec MaxElementState)
    (σ₀ : MaxElementState) :
    HoareValid env (fun σ ↦ σ = σ₀ ∧ maxElementPre σ)
      maxElementStep1 (maxElementB1Frame σ₀) := by
  refine Stmt.substBlock_sound env maxElementStep0 "B1" blockB1Body _ _ ?_
    (maxElement_step0_framed_valid env σ₀)
  simp only [maxElementStep0, Stmt.blocksSatisfy_seq, Stmt.blocksSatisfy_assign,
    Stmt.blocksSatisfy_block, true_and]
  intro _ σ₁
  exact maxElement_b1_framed_valid env σ₁

/-- End-to-end framed Hoare validity and dynamic-logic diamond validity of `maxElementFinal`
(`Listing 4`), derived by wiring `maxElement_step1_framed_valid` and `maxElement_b2_framed_valid`
through `blockInst_expand_sound`. -/
theorem maxElement_final_framed_valid_and_diamond
    (env : String → MethodSpec MaxElementState) (σ₀ : MaxElementState) :
    HoareValid env (fun σ ↦ σ = σ₀ ∧ maxElementPre σ)
      maxElementFinal (maxElementB1Frame σ₀) ∧
    Diamond env (fun σ ↦ σ = σ₀ ∧ maxElementPre σ)
      maxElementFinal (maxElementB1Frame σ₀) := by
  refine blockInst_expand_sound env
    (fun name P' Q' ↦ if name = "B2" then blockB2Body else .block name P' Q')
    ?_ ?_ ?_ (maxElement_step1_framed_valid env σ₀)
  · simp [maxElementStep1, maxElementStep0, blockB1Body]
  · simp [maxElementStep1, maxElementStep0, blockB1Body, blockB2Body]
  · simp only [maxElementStep1, maxElementStep0, blockB1Body, Stmt.substBlock_seq,
      Stmt.substBlock_assign, Stmt.substBlock_block, ↓reduceIte,
      Stmt.blocksSatisfy_seq, Stmt.blocksSatisfy_assign, Stmt.blocksSatisfy_loop,
      Stmt.blocksSatisfy_block, true_and, and_true]
    exact maxElement_b2_framed_valid env

/-- The final flattened statement `maxElementFinal` (`Listing 4`) is concrete (free of holes and
blocks). -/
theorem maxElement_final_concrete : maxElementFinal.IsConcrete := by
  simp [maxElementFinal, maxElementStep1, maxElementStep0, blockB1Body, blockB2Body]

/-- The final flattened statement `maxElementFinal` (`Listing 4`) is structurally deterministic. -/
theorem maxElement_final_det (env : String → MethodSpec MaxElementState) :
    maxElementFinal.IsStructDet env := by
  dsimp only [maxElementFinal, maxElementStep1, maxElementStep0, blockB1Body]
  simp only [Stmt.substBlock_seq, Stmt.substBlock_assign, Stmt.substBlock_block,
    Stmt.substBlock_loop, ↓reduceIte]
  refine ⟨⟨trivial, trivial⟩, ?_, trivial⟩
  dsimp only [blockB2Body]
  rw [Stmt.isStructDet_cond]
  refine ⟨fun b₁ hb₁ b₂ hb₂ σ h₁ h₂ ↦ ?_, fun b hb ↦ ?_⟩
  · rcases List.mem_cons.1 hb₁ with rfl | hb₁'
    · rcases List.mem_cons.1 hb₂ with rfl | hb₂'
      · rfl
      · rcases List.mem_cons.1 hb₂' with rfl | hb₂''
        · omega
        · cases hb₂''
    · rcases List.mem_cons.1 hb₁' with rfl | hb₁''
      · rcases List.mem_cons.1 hb₂ with rfl | hb₂'
        · omega
        · rcases List.mem_cons.1 hb₂' with rfl | hb₂''
          · rfl
          · cases hb₂''
      · cases hb₁''
  · rcases List.mem_cons.1 hb with rfl | hb'
    · trivial
    · rcases List.mem_cons.1 hb' with rfl | hb''
      · trivial
      · cases hb''

/-- **End-to-end correctness of `maxElementFinal`** (`Listing 4`, Section 3.1): instantiating `B1`
and `B2` produces a concrete deterministic program satisfying total-correctness Hoare validity
`{list.size() > 0} maxElementFinal {IsMaxInList list i}`. -/
theorem maxElement_final_valid (env : String → MethodSpec MaxElementState) :
    HoareValid env maxElementPre maxElementFinal maxElementPost :=
  fun σ hpos ↦ Wp.mono env maxElementFinal (fun _ h ↦ h.1) σ
    ((maxElement_final_framed_valid_and_diamond env σ).1 σ ⟨rfl, hpos⟩)

/-- **Dynamic-logic diamond validity for `maxElementFinal`** (`Listing 4`, Section 3.1): from any
non-empty list state, `maxElementFinal` terminates in a state where `"i"` is the maximum element
of `list`. -/
theorem maxElement_final_diamond (env : String → MethodSpec MaxElementState) :
    Diamond env maxElementPre maxElementFinal maxElementPost :=
  hoareValid_imp_diamond env maxElement_final_concrete (maxElement_final_valid env)

/-- Concrete intended-domain witness for `maxElementFinal`: running `maxElementFinal` on
`[3, 7, 2, 9, 4]` terminates in a state whose `"i"` variable equals `9`. -/
theorem maxElement_concrete_witness (env : String → MethodSpec MaxElementState) :
    ∃ σ', BigStep env maxElementFinal ⟨[3, 7, 2, 9, 4], fun _ ↦ 0⟩ σ' ∧ σ'.vars "i" = 9 := by
  obtain ⟨σ', hstep, hmax, hxs⟩ :=
    (maxElement_final_framed_valid_and_diamond env ⟨[3, 7, 2, 9, 4], fun _ ↦ 0⟩).2
      ⟨[3, 7, 2, 9, 4], fun _ ↦ 0⟩ ⟨rfl, by simp [maxElementPre]⟩
  refine ⟨σ', hstep, ?_⟩
  rcases hmax with ⟨hmem, hge⟩
  rw [hxs] at hmem hge
  have hle9 : σ'.vars "i" ≤ 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h <;> omega
  have hge9 : 9 ≤ σ'.vars "i" := hge 3 (by decide)
  omega

/-- Standing-hypothesis non-vacuity witness for the `maxElement` derivation and `Listing 2`
counterexample: there exist a method specification environment `env`, an initial state `σ₁`
satisfying `maxElementB1Pre`, and a state `σ₀` satisfying `maxElementPre` where `maxElementPost`
fails. -/
theorem maxElement_pre_nonvacuous :
    ∃ (env : String → MethodSpec MaxElementState) (σ₁ σ₀ : MaxElementState),
      HoareValid env maxElementB1Pre blockB1Body maxElementPost ∧
      maxElementB1Pre σ₁ ∧ maxElementPre σ₀ ∧ ¬ maxElementPost σ₀ := by
  let env : String → MethodSpec MaxElementState := fun _ ↦
    ⟨fun _ ↦ True, fun _ _ ↦ True, fun σ σ' ↦ σ' = σ,
      fun σ _ ↦ ⟨⟨σ, rfl⟩, fun _ _ ↦ trivial⟩⟩
  refine ⟨env,
    ⟨[5], fun y ↦ if y = "i" then 5 else if y = "j" then 1 else 0⟩,
    ⟨[5], fun y ↦ if y = "i" then 0 else if y = "j" then 2 else 0⟩,
    maxElement_b1_valid env, ⟨by simp, rfl, rfl⟩, by simp [maxElementPre], ?_⟩
  intro hpost
  have hmem : (0 : Int) ∈ [5] := by simpa [maxElementPost, IsMaxInList] using hpost.1
  simp at hmem

end MaxElementCaseStudy

end Papers.arxiv_2211_15261
