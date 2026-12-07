module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Montesi, Marco Peressotti,
   Alexandre Rademaker, "Hennessy-Milner Logic in CSLib, the Lean Computer Science Library",
   arXiv:2602.15409, https://arxiv.org/abs/2602.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Languages.CCS.Semantics
public import Papers.arxiv_2602_15409.Metatheory

import Cslib.Languages.CCS.BehaviouralTheory
import Mathlib.Basic.Finite.Prod

/-!
# Applications, Sharpness of Image-Finiteness, and Concrete CCS Witnesses

Formalizes the CCS application in Section 4.3 (`main.tex:356-365`) and the sharpness remark
that the converse of Corollary `cor:bisim-theory` fails without image-finiteness
(`main.tex:323-324`) of Fabrizio Montesi, Marco Peressotti, and Alexandre Rademaker,
*Hennessy-Milner Logic in CSLib, the Lean Computer Science Library* (`arXiv:2602.15409`).

## Main definitions

- `Papers.arxiv_2602_15409.Proposition.modalDepth`: nesting depth of modal operators.
- `Papers.arxiv_2602_15409.ChainOrLoopState` and `Papers.arxiv_2602_15409.chainOrLoopLTS`:
  an infinite-branching LTS witnessing sharpness of the image-finiteness assumption.
- `Papers.arxiv_2602_15409.ccsBranchEarly`, `Papers.arxiv_2602_15409.ccsBranchLate`, and
  `Papers.arxiv_2602_15409.ccsDistinguishingProp`: concrete CCS processes illustrating
  Hennessy-Milner logical distinguishability.

## Main results

- `Papers.arxiv_2602_15409.ccs_theoryEq_eq_bisimilarity`: Hennessy-Milner theorem applied
  to CSLib's CCS labelled transition system (`main.tex:361-363`).
- `Papers.arxiv_2602_15409.ccs_constFree_imageFinite`: constant-free CCS over any channel
  name type is unconditionally image-finite.
- `Papers.arxiv_2602_15409.ccs_branchEarly_not_bisimilar_branchLate` and
  `Papers.arxiv_2602_15409.ccs_choice_idem_distinct_theoryEq`: concrete non-degenerate CCS
  intended-domain witnesses.
- `Papers.arxiv_2602_15409.theoryEq_ne_bisimilarity_of_not_imageFinite`: without
  image-finiteness, theory equivalence strictly differs from strong bisimilarity
  (`main.tex:323-324`).
-/

public section

namespace Papers.arxiv_2602_15409

universe u v

/-! ### CCS application (`main.tex:358-365`) -/

/-- Application of the Hennessy-Milner theorem to CSLib's Calculus of Communicating Systems (CCS)
for any procedure definition map `d` yielding an image-finite LTS (`main.tex:361-363`). -/
theorem ccs_theoryEq_eq_bisimilarity {Name : Type u} {Constant : Type v}
    (d : Constant → Option (Cslib.CCS.Process Name Constant))
    [(Cslib.CCS.lts (defs := d)).ImageFinite] :
    TheoryEq (Cslib.CCS.lts (defs := d)) = (Cslib.CCS.lts (defs := d)).HomBisimilarity :=
  theoryEq_eq_bisimilarity _

/-- Every constant-free CCS process has only finitely many `(action, derivative)` transitions. -/
private lemma ccs_constFree_transitions_finite {Name : Type u} {Constant : Type v}
    [IsEmpty Constant] (p : Cslib.CCS.Process Name Constant) :
    { x : Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant |
      Cslib.CCS.Tr (defs := fun _ ↦ none) p x.1 x.2 }.Finite := by
  induction p with
  | nil =>
    refine Set.finite_empty.subset ?_
    rintro ⟨μ, p'⟩ htr
    cases htr
  | pre μ p _ =>
    refine (Set.finite_singleton (μ, p)).subset ?_
    rintro ⟨μ', p'⟩ htr
    cases htr
    exact Set.mem_singleton _
  | par p q ihp ihq =>
    let leftImg := (fun x : Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant ↦
      (x.1, Cslib.CCS.Process.par x.2 q)) ''
      { x | Cslib.CCS.Tr (defs := fun _ ↦ none) p x.1 x.2 }
    let rightImg := (fun y : Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant ↦
      (y.1, Cslib.CCS.Process.par p y.2)) ''
      { y | Cslib.CCS.Tr (defs := fun _ ↦ none) q y.1 y.2 }
    let comImg : Set (Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant) :=
      (fun xy : (Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant) ×
        (Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant) ↦
        ((Cslib.CCS.Act.τ : Cslib.CCS.Act Name), Cslib.CCS.Process.par xy.1.2 xy.2.2)) ''
      ({ x | Cslib.CCS.Tr (defs := fun _ ↦ none) p x.1 x.2 } ×ˢ
        { y | Cslib.CCS.Tr (defs := fun _ ↦ none) q y.1 y.2 })
    have hfin : (leftImg ∪ rightImg ∪ comImg).Finite :=
      ((ihp.image _).union (ihq.image _)).union ((ihp.prod ihq).image _)
    refine hfin.subset ?_
    rintro ⟨μ, r⟩ htr
    cases htr with
    | parL htrp => exact Or.inl (Or.inl ⟨⟨μ, _⟩, htrp, rfl⟩)
    | parR htrq => exact Or.inl (Or.inr ⟨⟨μ, _⟩, htrq, rfl⟩)
    | com _ htrp htrq => exact Or.inr ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨htrp, htrq⟩, rfl⟩
  | choice p q ihp ihq =>
    refine (ihp.union ihq).subset ?_
    rintro ⟨μ, r⟩ htr
    cases htr with
    | choiceL htrp => exact Or.inl htrp
    | choiceR htrq => exact Or.inr htrq
  | res a p ihp =>
    refine (ihp.image fun x ↦ (x.1, Cslib.CCS.Process.res a x.2)).subset ?_
    rintro ⟨μ, r⟩ htr
    cases htr with
    | res _ _ htrp => exact ⟨⟨μ, _⟩, htrp, rfl⟩
  | const c => exact IsEmpty.elim ‹IsEmpty Constant› c

/-- The CCS labelled transition system with no recursive constants (`[IsEmpty Constant]`) is
unconditionally image-finite over any channel name type `Name`. -/
theorem ccs_constFree_imageFinite {Name : Type u} {Constant : Type v} [IsEmpty Constant] :
    (Cslib.CCS.lts (defs := fun _ : Constant ↦ none) (Name := Name)).ImageFinite := by
  intro p μ
  have hfin : ((Prod.snd : Cslib.CCS.Act Name × Cslib.CCS.Process Name Constant → _) ''
      { x | Cslib.CCS.Tr (defs := fun _ ↦ none) p x.1 x.2 }).Finite :=
    (ccs_constFree_transitions_finite p).image Prod.snd
  have hsub : (Cslib.CCS.lts (defs := fun _ : Constant ↦ none)).image p μ ⊆
      Prod.snd '' { x | Cslib.CCS.Tr (defs := fun _ ↦ none) p x.1 x.2 } := by
    intro p' hp'
    exact ⟨(μ, p'), hp', rfl⟩
  exact (hfin.subset hsub).to_subtype

/-- Unconditional Hennessy-Milner equivalence for constant-free CCS over any channel name type. -/
theorem ccs_constFree_theoryEq_eq_bisimilarity {Name : Type u} {Constant : Type v}
    [IsEmpty Constant] :
    TheoryEq (Cslib.CCS.lts (defs := fun _ : Constant ↦ none) (Name := Name)) =
      (Cslib.CCS.lts (defs := fun _ : Constant ↦ none) (Name := Name)).HomBisimilarity := by
  have : (Cslib.CCS.lts (defs := fun _ : Constant ↦ none) (Name := Name)).ImageFinite :=
    ccs_constFree_imageFinite
  exact ccs_theoryEq_eq_bisimilarity (fun _ : Constant ↦ none)

/-! ### Concrete non-degenerate CCS intended-domain witnesses -/

/-- The CCS process `a.(b.0 + c.0)` over channel names `Fin 3`. -/
def ccsBranchEarly : Cslib.CCS.Process (Fin 3) Empty :=
  .pre (.name 0) (.choice (.pre (.name 1) .nil) (.pre (.name 2) .nil))

/-- The CCS process `a.b.0 + a.c.0` over channel names `Fin 3`. -/
def ccsBranchLate : Cslib.CCS.Process (Fin 3) Empty :=
  .choice (.pre (.name 0) (.pre (.name 1) .nil)) (.pre (.name 0) (.pre (.name 2) .nil))

/-- The HML proposition `⟨a⟩(⟨b⟩true ∧ ⟨c⟩true)` distinguishing early from late branching. -/
def ccsDistinguishingProp : Proposition (Cslib.CCS.Act (Fin 3)) :=
  .diamond (.name 0) (.and (.diamond (.name 1) .true) (.diamond (.name 2) .true))

/-- `a.(b.0 + c.0)` satisfies `⟨a⟩(⟨b⟩true ∧ ⟨c⟩true)`. -/
theorem ccs_branchEarly_satisfies_distinguishing :
    Satisfies (Cslib.CCS.lts (defs := fun _ : Empty ↦ none))
      ccsBranchEarly ccsDistinguishingProp := by
  refine Satisfies.diamond Cslib.CCS.Tr.pre ?_
  exact Satisfies.and
    (Satisfies.diamond (Cslib.CCS.Tr.choiceL Cslib.CCS.Tr.pre) Satisfies.true)
    (Satisfies.diamond (Cslib.CCS.Tr.choiceR Cslib.CCS.Tr.pre) Satisfies.true)

/-- `a.b.0 + a.c.0` does not satisfy `⟨a⟩(⟨b⟩true ∧ ⟨c⟩true)`. -/
theorem ccs_branchLate_not_satisfies_distinguishing :
    ¬Satisfies (Cslib.CCS.lts (defs := fun _ : Empty ↦ none))
      ccsBranchLate ccsDistinguishingProp := by
  intro hsat
  obtain ⟨p', htr, hand⟩ := satisfies_diamond_iff.mp hsat
  obtain ⟨hb, hc⟩ := satisfies_and_iff.mp hand
  cases htr with
  | choiceL htr₁ =>
    cases htr₁
    obtain ⟨_, htrc, _⟩ := satisfies_diamond_iff.mp hc
    cases htrc
  | choiceR htr₂ =>
    cases htr₂
    obtain ⟨_, htrb, _⟩ := satisfies_diamond_iff.mp hb
    cases htrb

/-- Concrete CCS non-bisimilarity witness via HML distinguishability: `a.(b.0 + c.0)` and
`a.b.0 + a.c.0` are neither theory equivalent nor bisimilar. -/
theorem ccs_branchEarly_not_bisimilar_branchLate :
    ¬TheoryEq (Cslib.CCS.lts (defs := fun _ : Empty ↦ none)) ccsBranchEarly ccsBranchLate ∧
      ¬(Cslib.CCS.lts (defs := fun _ : Empty ↦ none)).HomBisimilarity
        ccsBranchEarly ccsBranchLate := by
  have hneq : ¬TheoryEq (Cslib.CCS.lts (defs := fun _ : Empty ↦ none))
      ccsBranchEarly ccsBranchLate := fun heq ↦
    ccs_branchLate_not_satisfies_distinguishing
      (heq.satisfies ccs_branchEarly_satisfies_distinguishing)
  exact ⟨hneq, fun hbis ↦ hneq (bisimilarity_le_theoryEq hbis)⟩

/-- Concrete non-degenerate positive CCS witness: the distinct processes `a.0 + a.0` and `a.0`
are strongly bisimilar and hence HML theory equivalent. -/
theorem ccs_choice_idem_distinct_theoryEq :
    let p : Cslib.CCS.Process (Fin 3) Empty := .pre (.name 0) .nil
    let q : Cslib.CCS.Process (Fin 3) Empty := .choice p p
    q ≠ p ∧
      (Cslib.CCS.lts (defs := fun _ : Empty ↦ none)).HomBisimilarity q p ∧
      TheoryEq (Cslib.CCS.lts (defs := fun _ : Empty ↦ none)) q p := by
  intro p q
  have hne : q ≠ p := by decide
  have hbis : (Cslib.CCS.lts (defs := fun _ : Empty ↦ none)).HomBisimilarity q p :=
    Cslib.CCS.bisimilarity_choice_idem
  exact ⟨hne, hbis, bisimilarity_le_theoryEq hbis⟩

/-! ### Sharpness of image-finiteness (`main.tex:323-324`) -/

namespace Proposition

/-- Modal nesting depth of an HML proposition. -/
def modalDepth {Label : Type u} : Proposition Label → ℕ
  | .true => 0
  | .false => 0
  | .and φ₁ φ₂ => max φ₁.modalDepth φ₂.modalDepth
  | .or φ₁ φ₂ => max φ₁.modalDepth φ₂.modalDepth
  | .diamond _ φ => φ.modalDepth + 1
  | .box _ φ => φ.modalDepth + 1

/-- Modal depth of `true` is `0`. -/
@[simp]
theorem modalDepth_true {Label : Type u} :
    (Proposition.true : Proposition Label).modalDepth = 0 := by rfl

/-- Modal depth of `false` is `0`. -/
@[simp]
theorem modalDepth_false {Label : Type u} :
    (Proposition.false : Proposition Label).modalDepth = 0 := by rfl

/-- Modal depth of a conjunction is the maximum of its conjunct depths. -/
@[simp]
theorem modalDepth_and {Label : Type u} (φ₁ φ₂ : Proposition Label) :
    (Proposition.and φ₁ φ₂).modalDepth = max φ₁.modalDepth φ₂.modalDepth := by rfl

/-- Modal depth of a disjunction is the maximum of its disjunct depths. -/
@[simp]
theorem modalDepth_or {Label : Type u} (φ₁ φ₂ : Proposition Label) :
    (Proposition.or φ₁ φ₂).modalDepth = max φ₁.modalDepth φ₂.modalDepth := by rfl

/-- Modal depth of a diamond proposition increases depth by `1`. -/
@[simp]
theorem modalDepth_diamond {Label : Type u} (μ : Label) (φ : Proposition Label) :
    (Proposition.diamond μ φ).modalDepth = φ.modalDepth + 1 := by rfl

/-- Modal depth of a box proposition increases depth by `1`. -/
@[simp]
theorem modalDepth_box {Label : Type u} (μ : Label) (φ : Proposition Label) :
    (Proposition.box μ φ).modalDepth = φ.modalDepth + 1 := by rfl

end Proposition

/-- States of the classic infinite-branching counterexample demonstrating necessity of
image-finiteness in the Hennessy-Milner theorem (`main.tex:323-324`): `rootFin` branches to
finite chains `chain n` of every length `n : ℕ`, while `rootInf` also branches to an infinite
self-loop `loop`. -/
inductive ChainOrLoopState : Type where
  /-- Root with transitions to `chain n` for all `n : ℕ`. -/
  | rootFin
  /-- Root with transitions to `chain n` for all `n : ℕ` and to `loop`. -/
  | rootInf
  /-- Finite chain state with `n` remaining steps. -/
  | chain (n : ℕ)
  /-- Infinite self-loop state. -/
  | loop
deriving DecidableEq

/-- Transition relation for `chainOrLoopLTS`. -/
private def chainOrLoopTr : ChainOrLoopState → Unit → ChainOrLoopState → Prop
  | .rootFin, (), .chain _ => True
  | .rootInf, (), .chain _ => True
  | .rootInf, (), .loop => True
  | .chain (n + 1), (), .chain m => m = n
  | .loop, (), .loop => True
  | _, _, _ => False

/-- The infinite-branching LTS over `ChainOrLoopState` and single label `Unit`. -/
def chainOrLoopLTS : Cslib.LTS ChainOrLoopState Unit := ⟨chainOrLoopTr⟩

private lemma chainOrLoopLTS_tr_rootFin {s' : ChainOrLoopState} :
    chainOrLoopLTS.Tr .rootFin () s' ↔ ∃ n, s' = .chain n := by
  cases s' with
  | chain n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ trivial⟩
  | _ => exact ⟨False.elim, fun ⟨_, h⟩ ↦ by cases h⟩

private lemma chainOrLoopLTS_tr_rootInf {s' : ChainOrLoopState} :
    chainOrLoopLTS.Tr .rootInf () s' ↔ (∃ n, s' = .chain n) ∨ s' = .loop := by
  cases s' with
  | chain n => exact ⟨fun _ ↦ Or.inl ⟨n, rfl⟩, fun _ ↦ trivial⟩
  | loop => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ trivial⟩
  | _ => exact ⟨False.elim, fun h ↦ by rcases h with ⟨_, h⟩ | h <;> cases h⟩

private lemma chainOrLoopLTS_tr_chain_zero {s' : ChainOrLoopState} :
    ¬chainOrLoopLTS.Tr (.chain 0) () s' := by
  cases s' <;> exact id

private lemma chainOrLoopLTS_tr_chain_succ {n : ℕ} {s' : ChainOrLoopState} :
    chainOrLoopLTS.Tr (.chain (n + 1)) () s' ↔ s' = .chain n := by
  cases s' with
  | chain m => exact ⟨fun h ↦ congrArg ChainOrLoopState.chain h, fun h ↦ by cases h; rfl⟩
  | _ => exact ⟨False.elim, fun h ↦ by cases h⟩

private lemma chainOrLoopLTS_tr_loop {s' : ChainOrLoopState} :
    chainOrLoopLTS.Tr .loop () s' ↔ s' = .loop := by
  cases s' with
  | loop => exact ⟨fun _ ↦ rfl, fun _ ↦ trivial⟩
  | _ => exact ⟨False.elim, fun h ↦ by cases h⟩

/-- `chainOrLoopLTS` is not image-finite because `rootFin` has infinitely many `()`-derivatives.
-/
theorem chainOrLoopLTS_not_imageFinite : ¬chainOrLoopLTS.ImageFinite := by
  intro hfin
  have : Finite (chainOrLoopLTS.image .rootFin ()) := hfin .rootFin ()
  let f : ℕ → chainOrLoopLTS.image .rootFin () :=
    fun n ↦ ⟨.chain n, chainOrLoopLTS_tr_rootFin.mpr ⟨n, rfl⟩⟩
  have hfinNat : Finite ℕ := Finite.of_injective f fun m n h ↦ by
    have hval : ChainOrLoopState.chain m = ChainOrLoopState.chain n := congrArg Subtype.val h
    exact ChainOrLoopState.chain.inj hval
  exact not_finite ℕ

/-- No finite chain state `chain n` can be related to `loop` by a bisimulation. -/
private lemma loop_not_bisim_chain (n : ℕ) :
    ∀ {r : ChainOrLoopState → ChainOrLoopState → Prop},
      chainOrLoopLTS.IsHomBisimulation r → ¬r (.chain n) .loop := by
  induction n with
  | zero =>
    intro r hrb hr
    obtain ⟨s', htr', _⟩ := hrb.follow_snd hr (chainOrLoopLTS_tr_loop.mpr rfl)
    exact chainOrLoopLTS_tr_chain_zero htr'
  | succ n ih =>
    intro r hrb hr
    obtain ⟨s', htr', hr'⟩ := hrb.follow_snd hr (chainOrLoopLTS_tr_loop.mpr rfl)
    rw [chainOrLoopLTS_tr_chain_succ] at htr'
    subst htr'
    exact ih hrb hr'

/-- `rootFin` and `rootInf` are not strongly bisimilar in `chainOrLoopLTS`. -/
theorem chainOrLoopLTS_not_bisimilar :
    ¬chainOrLoopLTS.HomBisimilarity .rootFin .rootInf := by
  rintro ⟨r, hr, hrb⟩
  obtain ⟨s', htr', hr'⟩ := hrb.follow_snd hr (chainOrLoopLTS_tr_rootInf.mpr (Or.inr rfl))
  obtain ⟨n, rfl⟩ := chainOrLoopLTS_tr_rootFin.mp htr'
  exact loop_not_bisim_chain n hrb hr'

/-- Any HML proposition of modal depth at most `k` cannot distinguish `chain k` from `loop`. -/
private lemma chain_satisfies_iff_loop (φ : Proposition Unit) :
    ∀ k : ℕ, φ.modalDepth ≤ k →
      (Satisfies chainOrLoopLTS (.chain k) φ ↔ Satisfies chainOrLoopLTS .loop φ) := by
  induction φ with
  | true => intro _ _; simp only [satisfies_true]
  | false => intro _ _; simp only [not_satisfies_false]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro k hk
    rw [Proposition.modalDepth_and] at hk
    rw [satisfies_and_iff, satisfies_and_iff, ih₁ k (le_trans (le_max_left _ _) hk),
      ih₂ k (le_trans (le_max_right _ _) hk)]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro k hk
    rw [Proposition.modalDepth_or] at hk
    rw [satisfies_or_iff, satisfies_or_iff, ih₁ k (le_trans (le_max_left _ _) hk),
      ih₂ k (le_trans (le_max_right _ _) hk)]
  | diamond μ φ ih =>
    intro k hk
    cases μ
    rw [Proposition.modalDepth_diamond] at hk
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ hk).elim
    | succ m =>
      have hm : φ.modalDepth ≤ m := Nat.le_of_succ_le_succ hk
      rw [satisfies_diamond_iff, satisfies_diamond_iff]
      constructor
      · rintro ⟨s', htr, hs'⟩
        rw [chainOrLoopLTS_tr_chain_succ] at htr
        subst htr
        exact ⟨.loop, chainOrLoopLTS_tr_loop.mpr rfl, (ih m hm).mp hs'⟩
      · rintro ⟨s', htr, hs'⟩
        rw [chainOrLoopLTS_tr_loop] at htr
        subst htr
        exact ⟨.chain m, chainOrLoopLTS_tr_chain_succ.mpr rfl, (ih m hm).mpr hs'⟩
  | box μ φ ih =>
    intro k hk
    cases μ
    rw [Proposition.modalDepth_box] at hk
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ hk).elim
    | succ m =>
      have hm : φ.modalDepth ≤ m := Nat.le_of_succ_le_succ hk
      rw [satisfies_box_iff, satisfies_box_iff]
      constructor
      · intro hbox s' htr
        rw [chainOrLoopLTS_tr_loop] at htr
        subst htr
        exact (ih m hm).mp (hbox (.chain m) (chainOrLoopLTS_tr_chain_succ.mpr rfl))
      · intro hbox s' htr
        rw [chainOrLoopLTS_tr_chain_succ] at htr
        subst htr
        exact (ih m hm).mpr (hbox .loop (chainOrLoopLTS_tr_loop.mpr rfl))

/-- `rootFin` and `rootInf` satisfy the exact same HML propositions in `chainOrLoopLTS`. -/
theorem chainOrLoopLTS_theoryEq : TheoryEq chainOrLoopLTS .rootFin .rootInf := by
  rw [theoryEq_iff]
  intro φ
  induction φ with
  | true => simp only [satisfies_true]
  | false => simp only [not_satisfies_false]
  | and φ₁ φ₂ ih₁ ih₂ => rw [satisfies_and_iff, satisfies_and_iff, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => rw [satisfies_or_iff, satisfies_or_iff, ih₁, ih₂]
  | diamond μ φ _ =>
    cases μ
    rw [satisfies_diamond_iff, satisfies_diamond_iff]
    constructor
    · rintro ⟨s', htr, hs'⟩
      obtain ⟨n, rfl⟩ := chainOrLoopLTS_tr_rootFin.mp htr
      exact ⟨.chain n, chainOrLoopLTS_tr_rootInf.mpr (Or.inl ⟨n, rfl⟩), hs'⟩
    · rintro ⟨s', htr, hs'⟩
      rcases chainOrLoopLTS_tr_rootInf.mp htr with ⟨n, rfl⟩ | rfl
      · exact ⟨.chain n, chainOrLoopLTS_tr_rootFin.mpr ⟨n, rfl⟩, hs'⟩
      · exact ⟨.chain φ.modalDepth, chainOrLoopLTS_tr_rootFin.mpr ⟨φ.modalDepth, rfl⟩,
          (chain_satisfies_iff_loop φ φ.modalDepth le_rfl).mpr hs'⟩
  | box μ φ _ =>
    cases μ
    rw [satisfies_box_iff, satisfies_box_iff]
    constructor
    · intro hbox s' htr
      rcases chainOrLoopLTS_tr_rootInf.mp htr with ⟨n, rfl⟩ | rfl
      · exact hbox (.chain n) (chainOrLoopLTS_tr_rootFin.mpr ⟨n, rfl⟩)
      · exact (chain_satisfies_iff_loop φ φ.modalDepth le_rfl).mp
          (hbox (.chain φ.modalDepth) (chainOrLoopLTS_tr_rootFin.mpr ⟨φ.modalDepth, rfl⟩))
    · intro hbox s' htr
      obtain ⟨n, rfl⟩ := chainOrLoopLTS_tr_rootFin.mp htr
      exact hbox (.chain n) (chainOrLoopLTS_tr_rootInf.mpr (Or.inl ⟨n, rfl⟩))

/-- Sharpness of image-finiteness (`main.tex:323-324`): on the non-image-finite LTS
`chainOrLoopLTS`, HML theory equivalence strictly differs from strong bisimilarity. -/
theorem theoryEq_ne_bisimilarity_of_not_imageFinite :
    TheoryEq chainOrLoopLTS ≠ chainOrLoopLTS.HomBisimilarity := by
  intro heq
  have hbis : chainOrLoopLTS.HomBisimilarity .rootFin .rootInf := by
    have hpt : TheoryEq chainOrLoopLTS .rootFin .rootInf ↔
        chainOrLoopLTS.HomBisimilarity .rootFin .rootInf := by
      rw [heq]
    exact hpt.mp chainOrLoopLTS_theoryEq
  exact chainOrLoopLTS_not_bisimilar hbis

end Papers.arxiv_2602_15409

end
