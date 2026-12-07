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

public import Papers.arxiv_2604_27548.Primitives
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Online Near-Real-Time Weiner Suffix Tree (Theorem 5, `final-weiner`)

This module formalizes **Theorem 5** (`final-weiner`, `main.tex` lines 385–389) of
arXiv:2604.27548 as a compositional `Cslib.DataStructure.Module` reducing online right-to-left
Weiner suffix tree maintenance (using hard W-links only, Sections 3.1–3.2) to
`coloredPredSpec`, `dynamicLCASpec`, and `regSpec`.

## Main definitions

* `weinerSTSpec`, `weinerSTModule`, `weinerSTFullModule`: specification and composed end-to-end
  verified module for online Weiner suffix tree maintenance.
* `weinerInitTree`, `weinerInitExp`: initial representation for `[sent]`.
* `weinerStepBound`: exact worst-case per-letter cost bound
  `12 * T_CP (4 * (n + 1)) + 11 * T_LCA + 2 * T_reg`.

## Main results

* `weinerRep_init`: initial invariant for `[sent]`.
* `weinerST_chargeBound`, `weinerSTFull_chargeBound`, `theorem_final_weiner_bound`: exact
  worst-case per-letter cost bound for **Theorem 5** (`final-weiner`).
* `theorem_final_weiner_isBigO_mortensen`: `O((log log n)^2)` worst-case time per individual letter
  under Mortensen's Theorem 3 (`thm:Mortensen`).
* `theorem_final_weiner_isBigO_giyoraKaplan`: `O(log log n)` worst-case time per individual letter
  for alphabet size `σ = O(log^{1/4} n)` under Giyora–Kaplan's Theorem 4 (`thm:GioraKaplan`).
-/

public section

namespace Papers.arxiv_2604_27548

open Cslib.DataStructure

universe u

section WeinerAlgorithm

variable {α : Type u} [DecidableEq α]

/-- Unique lowest `x`-W-link ancestor of `w` in `ST(w)` (or `none` if `x ∉ w`). -/
noncomputable def weinerLowestWLinkAnc (w : List α) (x : α) : Option (List α) :=
  by
    classical
    exact if h : ∃ a, IsLowestWLinkAncestor w x a then some (Classical.choose h) else none

/-- Characterization of `weinerLowestWLinkAnc` via `IsSuffixTreeRTree.lowestWLinkAncestor_eq_euler`.
-/
theorem weinerLowestWLinkAnc_eq_euler {w : List α} {t : RTree (List α)} {sent x : α}
    (hw : HasUniqueSentinel w sent) (ht : IsSuffixTreeRTree w t) :
    let exp := fun u c => by classical exact decide (HasHardWLink w u c)
    RTree.lowestAncOpt t w (RTree.eulerPred t exp w x) (RTree.eulerSucc t exp w x) =
      weinerLowestWLinkAnc w x := by
  classical
  by_cases hmem : x ∈ w
  · obtain ⟨a, ha, huniq⟩ := exists_unique_isLowestWLinkAncestor hw hmem
    have hex : ∃ a', IsLowestWLinkAncestor w x a' := ⟨a, ha⟩
    have hchoose : Classical.choose hex = a := huniq _ (Classical.choose_spec hex)
    have heul := (ht.lowestWLinkAncestor_eq_euler hw).mp ha
    simpa [weinerLowestWLinkAnc, hex, hchoose] using heul
  · have hno : ¬ ∃ a, IsLowestWLinkAncestor w x a := by
      rintro ⟨a, ha⟩
      have hwx := (isLowestWLinkAncestor_iff.mp ha).2.2.1
      exact hmem ((hasWLink_iff.mp hwx).2.subset List.mem_cons_self)
    have hres :
        let exp := fun u c => decide (HasHardWLink w u c)
        RTree.lowestAncOpt t w (RTree.eulerPred t exp w x) (RTree.eulerSucc t exp w x) = none := by
      cases hval : RTree.lowestAncOpt t w
          (RTree.eulerPred t (fun u c => decide (HasHardWLink w u c)) w x)
          (RTree.eulerSucc t (fun u c => decide (HasHardWLink w u c)) w x) with
      | none => exact hval
      | some a =>
        exact absurd ⟨a, (ht.lowestWLinkAncestor_eq_euler hw).mpr hval⟩ hno
    simpa [weinerLowestWLinkAnc, hno] using hres

/-- Operations on the online right-to-left Weiner suffix tree (`Theorem 5`, `final-weiner`). -/
inductive WeinerOp (α : Type u) : Type u where
  /-- Prepend a non-sentinel letter `x` to the current string `w ↦ x :: w`. -/
  | prepend (x : α)
  /-- Query the lowest `x`-W-link ancestor of the current full-string leaf `w`. -/
  | lowestWLinkAnc (x : α)
  /-- Query whether `(u, x)` is a hard W-link in `ST(w)`. -/
  | hasHardWLink (u : List α) (x : α)

/-- Result type for `WeinerOp`. -/
@[expose] def WeinerResult (α : Type u) : WeinerOp α → Type u
  | .prepend _ => PUnit.{u + 1}
  | .lowestWLinkAnc _ => Option (List α)
  | .hasHardWLink _ _ => ULift.{u} Bool

/-- Transition function for `weinerSTSpec`. -/
noncomputable def weinerStep (w : List α) : (o : WeinerOp α) → List α × WeinerResult α o
  | .prepend x => (x :: w, .unit)
  | .lowestWLinkAnc x => (w, weinerLowestWLinkAnc w x)
  | .hasHardWLink u x => (w, ⟨by classical exact decide (HasHardWLink w u x)⟩)

/-- Admissibility for `weinerSTSpec`: `w` has unique sentinel `sent` and prepended letters satisfy
`x ≠ sent`. -/
def weinerValid (sent : α) (w : List α) : WeinerOp α → Prop
  | .prepend x => HasUniqueSentinel w sent ∧ x ≠ sent
  | .lowestWLinkAnc x => HasUniqueSentinel w sent ∧ x ≠ sent
  | .hasHardWLink _ _ => HasUniqueSentinel w sent

/-- Deterministic specification of online right-to-left Weiner suffix tree maintenance. -/
noncomputable abbrev weinerSTSpec (α : Type u) (sent : α) :
    StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (weinerStep (α := α)) (weinerValid sent)

/-- Representation invariant of the online Weiner suffix tree over
`fringeColoredAncestorSpec (List α) α × regSpec (List α)`. -/
def weinerRep (w : List α) (e : FringeState (List α) α × List α) : Prop :=
  IsSuffixTreeRTree w e.1.tree ∧ (∀ u c, e.1.exp u c = true ↔ HasHardWLink w u c) ∧ e.2 = w

omit [DecidableEq α] in
/-- Unfolding characterization of `weinerRep`. -/
theorem weinerRep_iff {w : List α} {e : FringeState (List α) α × List α} :
    weinerRep w e ↔
      IsSuffixTreeRTree w e.1.tree ∧
      (∀ u c, e.1.exp u c = true ↔ HasHardWLink w u c) ∧
      e.2 = w := by
  rfl

/-- Initial suffix tree state for the length-1 sentinel string `[sent]`. -/
def weinerInitTree (sent : α) : RTree (List α) :=
  .node [] [.node [sent] []]

/-- Initial explicit hard W-link table for `[sent]`: only `([], sent)` is a hard W-link. -/
def weinerInitExp (sent : α) : List α → α → Bool :=
  fun u c => decide (u = [] ∧ c = sent)

/-- Initial Weiner representation for `w = [sent]` satisfies `weinerRep`. -/
theorem weinerRep_init (sent : α) :
    weinerRep [sent] ({ tree := weinerInitTree sent, exp := weinerInitExp sent }, [sent]) := by
  have hmem : ∀ z, IsSTNode [sent] z → z = [] ∨ z = [sent] := by
    intro z hz
    rcases isSTNode_iff.mp hz with rfl | hrm | ⟨hne, hsuf⟩
    · exact Or.inl rfl
    · exfalso
      obtain ⟨c₁, c₂, hcne, h1, h2⟩ := isRightMaximal_iff.mp hrm
      have hlen := h1.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      have hz_nil : z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hz_nil
      simp only [List.nil_append] at h1 h2
      exact hcne ((List.mem_singleton.mp (h1.subset List.mem_cons_self)).trans
        (List.mem_singleton.mp (h2.subset List.mem_cons_self)).symm)
    · right
      obtain ⟨p, hp⟩ := hsuf
      cases p with
      | nil => simpa using hp
      | cons _ _ =>
        have h1 := congrArg List.length hp
        have h2 := List.length_pos_of_ne_nil hne
        simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
  refine ⟨⟨?_, RTree.root_node [] _, ?_, ?_⟩, ?_, rfl⟩
  · rw [RTree.nodup_iff, weinerInitTree, RTree.nodes_node, List.flatMap_cons, List.flatMap_nil,
      RTree.nodes_node, List.flatMap_nil, List.append_nil]
    simp
  · intro u
    rw [weinerInitTree, RTree.nodes_node, List.flatMap_cons, List.flatMap_nil,
      RTree.nodes_node, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact isSTNode_nil [sent]
      · exact isSTNode_of_suffix (List.cons_ne_nil sent []) (List.suffix_refl [sent])
    · exact hmem u
  · intro u v
    rw [RTree.isAncestor_iff]
    constructor
    · rintro ⟨sub, hsub, rfl, hv⟩
      cases hsub with
      | refl =>
        rw [weinerInitTree, RTree.root_node]
        rw [weinerInitTree, RTree.nodes_node, List.flatMap_cons, List.flatMap_nil,
          RTree.nodes_node, List.flatMap_nil, List.append_nil, List.mem_cons,
          List.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨isSTNode_nil _, isSTNode_nil _, List.nil_prefix⟩
        · exact ⟨isSTNode_nil _,
            isSTNode_of_suffix (List.cons_ne_nil sent []) (List.suffix_refl _), List.nil_prefix⟩
      | child hc hsub' =>
        simp only [List.mem_singleton] at hc
        subst hc
        cases hsub' with
        | refl =>
          rw [RTree.root_node]
          rw [RTree.nodes_node, List.flatMap_nil, List.mem_singleton] at hv
          subst hv
          exact ⟨isSTNode_of_suffix (List.cons_ne_nil sent []) (List.suffix_refl _),
            isSTNode_of_suffix (List.cons_ne_nil sent []) (List.suffix_refl _), List.prefix_refl _⟩
        | child hc' _ => exact (List.not_mem_nil hc').elim
    · rintro ⟨hu, hv, huv⟩
      rcases hmem u hu with rfl | rfl <;> rcases hmem v hv with rfl | rfl
      · exact ⟨weinerInitTree sent, .refl _, RTree.root_node _ _, by
          rw [weinerInitTree, RTree.nodes_node]; simp⟩
      · exact ⟨weinerInitTree sent, .refl _, RTree.root_node _ _, by
          rw [weinerInitTree, RTree.nodes_node, List.flatMap_cons, RTree.nodes_node]; simp⟩
      · simp at huv
      · exact ⟨.node [sent] [], .child List.mem_cons_self (.refl _), RTree.root_node _ _, by
          rw [RTree.nodes_node]; simp⟩
  · intro u c
    simp only [weinerInitExp, decide_eq_true_eq, hasHardWLink_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨isSTNode_nil [c],
        isSTNode_of_suffix (List.cons_ne_nil c []) (List.suffix_refl [c])⟩
    · rintro ⟨_, hcu⟩
      have hlen := hcu.isInfix.length_le
      simp only [List.length_cons, List.length_nil] at hlen
      have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu_nil
      exact ⟨rfl, List.mem_singleton.mp (hcu.isInfix.subset List.mem_cons_self)⟩

/-- Method implementations of `weinerSTSpec` on
`product (fringeColoredAncestorSpec (List α) α) (regSpec (List α))` (Section 3.1–3.2). -/
def weinerMethods (sent : α) :
    Methods (weinerSTSpec α sent)
      (product (fringeColoredAncestorSpec (List α) α) (regSpec (List α)))
  | .prepend x =>
    .liftBind (.inr .get) fun w =>
    .liftBind (.inl (.lowestColoredAnc w x)) fun a? =>
      match a? with
      | none =>
        .liftBind (.inl (.insertLeaf [] (x :: w))) fun _ =>
        .liftBind (.inl (.addColor w x)) fun _ =>
        .liftBind (.inr (.set (x :: w))) fun _ => .pure .unit
      | some a =>
        .liftBind (.inl (.hasColor a x)) fun isHard =>
          match isHard.down with
          | true =>
            .liftBind (.inl (.insertLeaf (x :: a) (x :: w))) fun _ =>
            .liftBind (.inl (.addColor w x)) fun _ =>
            .liftBind (.inr (.set (x :: w))) fun _ => .pure .unit
          | false =>
            .liftBind (.inl (.firstColoredDesc a x)) fun v? =>
              match v? with
              | none => .pure .unit
              | some v =>
                .liftBind (.inl (.splitEdge (x :: v) (x :: a))) fun _ =>
                .liftBind (.inl (.insertLeaf (x :: a) (x :: w))) fun _ =>
                .liftBind (.inl (.addColor a x)) fun _ =>
                .liftBind (.inl (.addColor w x)) fun _ =>
                .liftBind (.inr (.set (x :: w))) fun _ => .pure .unit
  | .lowestWLinkAnc x =>
    .liftBind (.inr .get) fun w =>
    .liftBind (.inl (.lowestColoredAnc w x)) fun a? => .pure a?
  | .hasHardWLink u x =>
    .liftBind (.inl (.hasColor u x)) fun b => .pure b

omit [DecidableEq α] in
theorem exp_eq_decide_hardWLink {w : List α} {exp : List α → α → Bool}
    (hexp : ∀ u c, exp u c = true ↔ HasHardWLink w u c) :
    exp = fun u c => by classical exact decide (HasHardWLink w u c) := by
  classical
  funext u c
  cases h : exp u c
  · symm; rw [decide_eq_false_iff_not]; intro hh; exact Bool.false_ne_true (h ▸ (hexp u c).mpr hh)
  · symm; rw [decide_eq_true_eq]; exact (hexp u c).mp h

omit [DecidableEq α] in
theorem not_isColored_word_hardWLink {w : List α} {t : RTree (List α)} {sent x : α}
    {exp : List α → α → Bool} (hw : HasUniqueSentinel w sent) (ht : IsSuffixTreeRTree w t)
    (hexp : ∀ u c, exp u c = true ↔ HasHardWLink w u c) :
    ¬ RTree.IsColored t (fun v d => exp v d = true) w x := by
  rw [RTree.isColored_iff]
  rintro ⟨d, hwd, hd⟩
  obtain ⟨hw_node, _, hwd_p⟩ := (ht.isAncestor_iff w d).mp hwd
  have hdw : HasWLink w w x := lem_SREreversed_ii ((hexp d x).mp hd).hasWLink hw_node hwd_p
  exact ((lem_SREreversed_i hw hw_node).mp ⟨x, hdw⟩) rfl

theorem softWLink_firstColoredDesc_spec {w a : List α} {t : RTree (List α)} {sent x : α}
    {exp : List α → α → Bool} (hw : HasUniqueSentinel w sent) (ht : IsSuffixTreeRTree w t)
    (hexp : ∀ u c, exp u c = true ↔ HasHardWLink w u c)
    (hsoft : HasSoftWLink w a x) :
    ∃ v, RTree.eulerSuccAt t.eulerTour exp (RTree.entryIdx t a) x = some v ∧
      IsClosestDescendant w (x :: a) (x :: v) := by
  classical
  have hxa_inf : (x :: a) <:+: w := (hasWLink_iff.mp (hasSoftWLink_iff.mp hsoft).1).2
  obtain ⟨target, hcd, _⟩ := exists_unique_isClosestDescendant hw hxa_inf
  have htarg : IsWLinkTarget w a x target :=
    isWLinkTarget_iff.mpr ⟨(hasSoftWLink_iff.mp hsoft).1, hcd⟩
  obtain ⟨v, hv_succ, hteq, _⟩ := ht.softWLink_eq_eulerSucc hsoft htarg
  rw [exp_eq_decide_hardWLink hexp]
  exact ⟨v, hv_succ, hteq ▸ hcd⟩

omit [DecidableEq α] in
theorem weinerRep_not_mem_of_none {w : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent)
    (hnone : weinerLowestWLinkAnc w x = none) : x ∉ w := by
  classical
  intro hmem
  obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hmem
  have hex : ∃ a', IsLowestWLinkAncestor w x a' := ⟨a, ha⟩
  simp [weinerLowestWLinkAnc, hex] at hnone

omit [DecidableEq α] in
theorem weinerRep_lowest_of_some {w a : List α} {x : α}
    (hsome : weinerLowestWLinkAnc w x = some a) :
    IsLowestWLinkAncestor w x a := by
  classical
  by_cases hex : ∃ a', IsLowestWLinkAncestor w x a'
  · simp only [weinerLowestWLinkAnc, hex, ↓reduceDIte, Option.some.injEq] at hsome
    rw [← hsome]
    exact Classical.choose_spec hex
  · simp [weinerLowestWLinkAnc, hex] at hsome

omit [DecidableEq α] in
theorem weinerLowestWLinkAnc_eq_some_iff {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) :
    weinerLowestWLinkAnc w x = some a ↔ IsLowestWLinkAncestor w x a := by
  classical
  constructor
  · exact weinerRep_lowest_of_some
  · intro ha
    have hxin : x ∈ w :=
      (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2.subset List.mem_cons_self
    obtain ⟨a₀, ha₀, huniq⟩ := exists_unique_isLowestWLinkAncestor hw hxin
    have hex : ∃ a', IsLowestWLinkAncestor w x a' := ⟨a, ha⟩
    have hch : Classical.choose hex = a :=
      (huniq _ (Classical.choose_spec hex)).trans (huniq a ha).symm
    simp only [weinerLowestWLinkAnc, hex, ↓reduceDIte, hch]

/-- Verified module implementing online Weiner suffix tree maintenance (`Theorem 5`) over
`fringeColoredAncestorSpec (List α) α × regSpec (List α)`. -/
noncomputable def weinerSTModule (sent : α) :
    Module (weinerSTSpec α sent)
      (product (fringeColoredAncestorSpec (List α) α) (regSpec (List α))) :=
  Module.ofFn (weinerMethods sent) weinerRep
    (fun {w e} o hr hv => by
      rcases e with ⟨fr, reg⟩
      dsimp only [weinerRep] at hr
      obtain ⟨ht, hexp, hreg⟩ := hr
      subst reg
      have hexp_eq := exp_eq_decide_hardWLink hexp
      cases o with
      | prepend x =>
        obtain ⟨hw, hx⟩ := hv
        have hw_node : IsSTNode w w := isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)
        have hw_mem : w ∈ fr.tree.nodes := (ht.mem_nodes_iff w).mpr hw_node
        have hnot_col := not_isColored_word_hardWLink (x := x) hw ht hexp
        have heul : RTree.lowestAncOpt fr.tree w
            (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
            weinerLowestWLinkAnc w x := by
          rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
        simp only [weinerMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          regStep_get, fringeStep_lowestColoredAnc]
        rw [heul]
        cases ha? : weinerLowestWLinkAnc w x with
        | none =>
          have hnil_mem : [] ∈ fr.tree.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil w)
          have hfresh : (x :: w) ∉ fr.tree.nodes := by
            rw [ht.mem_nodes_iff]; intro h; have := h.isInfix.length_le; simp at this
          simp only [StateTransitionSpec.runClient,
            fringeStep_insertLeaf, fringeStep_addColor, regStep_set]
          simp [StateTransitionSpec.ValidHistory, fringeValid_lowestColoredAnc,
            fringeValid_insertLeaf, ht.nodup, hw_mem, hnot_col, hnil_mem, hfresh]
        | some a =>
          have ha := weinerRep_lowest_of_some ha?
          have ha_node : IsSTNode w a := (isLowestWLinkAncestor_iff.mp ha).1
          have ha_mem : a ∈ fr.tree.nodes := (ht.mem_nodes_iff a).mpr ha_node
          have hfresh : (x :: w) ∉ fr.tree.nodes := by
            rw [ht.mem_nodes_iff]; intro h; have := h.isInfix.length_le; simp at this
          simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
          cases hhard_b : fr.exp a x with
          | true =>
            have hhard : HasHardWLink w a x := (hexp a x).mp hhard_b
            have hga_mem : (x :: a) ∈ fr.tree.nodes :=
              (ht.mem_nodes_iff (x :: a)).mpr (hasHardWLink_iff.mp hhard).2
            simp only [StateTransitionSpec.runClient,
              fringeStep_insertLeaf, fringeStep_addColor, regStep_set]
            simp [StateTransitionSpec.ValidHistory, fringeValid_lowestColoredAnc,
              fringeValid_insertLeaf, ht.nodup, hw_mem, hnot_col, hga_mem, hfresh]
          | false =>
            have hnot_hard : ¬ HasHardWLink w a x := fun hh =>
              Bool.false_ne_true (hhard_b ▸ (hexp a x).mpr hh)
            have hsoft : HasSoftWLink w a x := hasSoftWLink_iff.mpr
              ⟨(isLowestWLinkAncestor_iff.mp ha).2.2.1, fun hnode =>
                hnot_hard (hasHardWLink_iff.mpr ⟨ha_node, hnode⟩)⟩
            obtain ⟨v, hv_succ, hcd⟩ := softWLink_firstColoredDesc_spec hw ht hexp hsoft
            have hxv_mem : (x :: v) ∈ fr.tree.nodes :=
              (ht.mem_nodes_iff (x :: v)).mpr (isClosestDescendant_iff.mp hcd).1
            have hga_fresh : (x :: a) ∉ fr.tree.nodes := by
              rw [ht.mem_nodes_iff]; exact (hasSoftWLink_iff.mp hsoft).2
            have hsp1 := RTree.splitEdge_spec ht.nodup hxv_mem hga_fresh
            have hga_mem1 : (x :: a) ∈ (fr.tree.splitEdge (x :: v) (x :: a)).nodes :=
              (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
            have hfresh1 : (x :: w) ∉ (fr.tree.splitEdge (x :: v) (x :: a)).nodes := by
              rw [hsp1.2.1, ht.mem_nodes_iff]
              rintro (h | h)
              · have := h.isInfix.length_le; simp at this
              · have := congrArg List.length h
                have hlt := (ha.longest_prefix hw).1
                simp only [List.length_cons] at this; omega
            simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
            rw [hv_succ]
            simp only [StateTransitionSpec.runClient,
              fringeStep_splitEdge, fringeStep_insertLeaf, fringeStep_addColor, regStep_set]
            simp [StateTransitionSpec.ValidHistory, fringeValid_lowestColoredAnc,
              fringeValid_firstColoredDesc, fringeValid_splitEdge, fringeValid_insertLeaf,
              ht.nodup, hw_mem, hnot_col, ha_mem, hxv_mem, hga_fresh, hsp1.1, hga_mem1, hfresh1]
      | lowestWLinkAnc x =>
        obtain ⟨hw, _⟩ := hv
        have hw_mem : w ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff w).mpr (isSTNode_of_suffix hw.ne_nil (List.suffix_refl w))
        have hnot_col := not_isColored_word_hardWLink (x := x) hw ht hexp
        simp only [weinerMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          regStep_get, fringeStep_lowestColoredAnc]
        simp [StateTransitionSpec.ValidHistory, fringeValid_lowestColoredAnc,
          ht.nodup, hw_mem, hnot_col]
      | hasHardWLink u x =>
        simp only [weinerMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          fringeStep_hasColor]
        simp [StateTransitionSpec.ValidHistory])
    (fun {w e} o hr hv => by
      rcases e with ⟨fr, reg⟩
      dsimp only [weinerRep] at hr
      obtain ⟨ht, hexp, hreg⟩ := hr
      subst reg
      have hexp_eq := exp_eq_decide_hardWLink hexp
      cases o with
      | prepend x =>
        obtain ⟨hw, hx⟩ := hv
        have heul : RTree.lowestAncOpt fr.tree w
            (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
            weinerLowestWLinkAnc w x := by
          rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
        simp only [weinerMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.runClient, regStep_get, fringeStep_lowestColoredAnc,
          weinerStep, weinerRep]
        rw [heul]
        cases ha? : weinerLowestWLinkAnc w x with
        | none =>
          have hnot_mem := weinerRep_not_mem_of_none hw ha?
          simp only [StateTransitionSpec.runClient,
            fringeStep_insertLeaf, fringeStep_addColor, regStep_set]
          refine ⟨rfl, ht.weiner_not_mem hnot_mem, fun u c => ?_, trivial⟩
          simp only [weiner_step_hasHardWLink_not_mem_iff hnot_mem]
          by_cases huc : u = w ∧ c = x
          · simp [huc]
          · simp [huc, hexp u c]
        | some a =>
          have ha := weinerRep_lowest_of_some ha?
          have ha_node : IsSTNode w a := (isLowestWLinkAncestor_iff.mp ha).1
          simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
          cases hhard_b : fr.exp a x with
          | true =>
            have hhard : HasHardWLink w a x := (hexp a x).mp hhard_b
            simp only [StateTransitionSpec.runClient,
              fringeStep_insertLeaf, fringeStep_addColor, regStep_set]
            refine ⟨rfl, ht.weiner_hard hw hx ha hhard, fun u c => ?_, trivial⟩
            simp only [weiner_step_hasHardWLink_hard_iff hw hx ha hhard]
            by_cases huc : u = w ∧ c = x
            · simp [huc]
            · simp [huc, hexp u c]
          | false =>
            have hnot_hard : ¬ HasHardWLink w a x := fun hh =>
              Bool.false_ne_true (hhard_b ▸ (hexp a x).mpr hh)
            have hsoft : HasSoftWLink w a x := hasSoftWLink_iff.mpr
              ⟨(isLowestWLinkAncestor_iff.mp ha).2.2.1, fun hnode =>
                hnot_hard (hasHardWLink_iff.mpr ⟨ha_node, hnode⟩)⟩
            obtain ⟨v, hv_succ, hcd⟩ := softWLink_firstColoredDesc_spec hw ht hexp hsoft
            simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
            rw [hv_succ]
            simp only [StateTransitionSpec.runClient,
              fringeStep_splitEdge, fringeStep_insertLeaf, fringeStep_addColor, regStep_set]
            refine ⟨rfl, ht.weiner_soft hw hx ha hsoft hcd, fun u c => ?_, trivial⟩
            simp only [weiner_step_hasHardWLink_soft_iff hw hx ha hsoft]
            by_cases h1 : u = w ∧ c = x
            · simp [h1]
            · by_cases h2 : u = a ∧ c = x
              · simp [h2]
              · simp [h1, h2, hexp u c]
      | lowestWLinkAnc x =>
        obtain ⟨hw, _⟩ := hv
        have heul : RTree.lowestAncOpt fr.tree w
            (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
            weinerLowestWLinkAnc w x := by
          rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
        simp only [weinerMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.runClient, regStep_get, fringeStep_lowestColoredAnc,
          weinerStep, weinerRep]
        exact ⟨heul, ht, hexp, trivial⟩
      | hasHardWLink u x =>
        simp only [weinerMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
          StateTransitionSpec.runClient, fringeStep_hasColor, weinerStep, weinerRep]
        refine ⟨congrArg ULift.up ?_, ht, hexp, trivial⟩
        rw [hexp_eq])

/-- Exact worst-case per-step primitive cost bound for online Weiner suffix tree maintenance
(`Theorem 5`, `final-weiner`): at string length `n`, at most `12` colored-predecessor calls on a
list of length `≤ 4 * (n + 1)`, `11` dynamic LCA calls, and `2` register accesses. -/
def weinerStepBound (T_CP : ℕ → ℕ) (T_LCA T_reg : ℕ) (n : ℕ) : ℕ :=
  12 * T_CP (4 * (n + 1)) + 11 * T_LCA + 2 * T_reg

/-- Exact `Module.ChargeBound` for `weinerSTModule` over `fringeCharge × regCharge`. -/
theorem weinerST_chargeBound (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_reg : ℕ) :
    (weinerSTModule sent).ChargeBound
      (prodCharge (fringeCharge T_CP T_LCA) (regCharge T_reg))
      (fun w _ => weinerStepBound T_CP T_LCA T_reg w.length) := by
  apply Module.ChargeBound.ofFn
  intro w e o hr hv
  rcases e with ⟨fr, reg⟩
  dsimp only [weinerSTModule, Module.ofFn, weinerRep] at hr
  obtain ⟨ht, hexp, hreg⟩ := hr
  subst reg
  have hexp_eq := exp_eq_decide_hardWLink hexp
  cases o with
  | prepend x =>
    obtain ⟨hw, hx⟩ := hv
    have hlen_et : fr.tree.eulerTour.length ≤ 4 * w.length := ht.eulerTour_length_le hw
    have heul : RTree.lowestAncOpt fr.tree w
        (RTree.eulerPred fr.tree fr.exp w x) (RTree.eulerSucc fr.tree fr.exp w x) =
        weinerLowestWLinkAnc w x := by
      rw [hexp_eq]; exact weinerLowestWLinkAnc_eq_euler hw ht
    simp only [weinerSTModule, Module.ofFn, weinerMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, regStep_get, fringeStep_lowestColoredAnc, weinerStepBound]
    rw [heul]
    cases ha? : weinerLowestWLinkAnc w x with
    | none =>
      have hnil_mem : [] ∈ fr.tree.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil w)
      have het1 : (fr.tree.insertLeaf [] (x :: w)).eulerTour.length =
          fr.tree.eulerTour.length + 2 := by
        rw [RTree.insertLeaf_eulerTour ht.nodup hnil_mem, length_insertAt, length_insertAt]
      have h1 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
      have h2 := hmono (show fr.tree.eulerTour.length + 1 ≤ 4 * (w.length + 1) by omega)
      have h3 := hmono (show fr.tree.eulerTour.length + 2 ≤ 4 * (w.length + 1) by omega)
      simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
        regStep_get, regStep_set,
        fringeStep_lowestColoredAnc, fringeStep_insertLeaf, fringeStep_addColor]
      repeat first | rw [prodCharge_inl] | rw [prodCharge_inr]
      simp only [regCharge_get, regCharge_set,
        fringeCharge_lowestColoredAnc, fringeCharge_insertLeaf, fringeCharge_addColor]
      rw [het1]
      omega
    | some a =>
      have ha := weinerRep_lowest_of_some ha?
      have ha_node : IsSTNode w a := (isLowestWLinkAncestor_iff.mp ha).1
      simp only [StateTransitionSpec.runClient, fringeStep_hasColor]
      cases hhard_b : fr.exp a x with
      | true =>
        have hhard : HasHardWLink w a x := (hexp a x).mp hhard_b
        have hga_mem : (x :: a) ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff (x :: a)).mpr (hasHardWLink_iff.mp hhard).2
        have het1 : (fr.tree.insertLeaf (x :: a) (x :: w)).eulerTour.length =
            fr.tree.eulerTour.length + 2 := by
          rw [RTree.insertLeaf_eulerTour ht.nodup hga_mem, length_insertAt, length_insertAt]
        have h1 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
        have h2 := hmono (show fr.tree.eulerTour.length + 1 ≤ 4 * (w.length + 1) by omega)
        have h3 := hmono (show fr.tree.eulerTour.length + 2 ≤ 4 * (w.length + 1) by omega)
        simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
          regStep_get, regStep_set, fringeStep_lowestColoredAnc, fringeStep_hasColor,
          fringeStep_insertLeaf, fringeStep_addColor]
        repeat first | rw [prodCharge_inl] | rw [prodCharge_inr]
        simp only [regCharge_get, regCharge_set, fringeCharge_lowestColoredAnc,
          fringeCharge_hasColor, fringeCharge_insertLeaf, fringeCharge_addColor]
        rw [het1]
        omega
      | false =>
        have hnot_hard : ¬ HasHardWLink w a x := fun hh =>
          Bool.false_ne_true (hhard_b ▸ (hexp a x).mpr hh)
        have hsoft : HasSoftWLink w a x := hasSoftWLink_iff.mpr
          ⟨(isLowestWLinkAncestor_iff.mp ha).2.2.1, fun hnode =>
            hnot_hard (hasHardWLink_iff.mpr ⟨ha_node, hnode⟩)⟩
        obtain ⟨v, hv_succ, hcd⟩ := softWLink_firstColoredDesc_spec hw ht hexp hsoft
        have hxv_mem : (x :: v) ∈ fr.tree.nodes :=
          (ht.mem_nodes_iff (x :: v)).mpr (isClosestDescendant_iff.mp hcd).1
        have hga_fresh : (x :: a) ∉ fr.tree.nodes := by
          rw [ht.mem_nodes_iff]; exact (hasSoftWLink_iff.mp hsoft).2
        have hsp1 := RTree.splitEdge_spec ht.nodup hxv_mem hga_fresh
        have hga_mem1 : (x :: a) ∈ (fr.tree.splitEdge (x :: v) (x :: a)).nodes :=
          (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
        have het1 : (fr.tree.splitEdge (x :: v) (x :: a)).eulerTour.length =
            fr.tree.eulerTour.length + 2 := by
          rw [RTree.splitEdge_eulerTour ht.nodup hxv_mem, length_insertAt, length_insertAt]
        have het2 :
            ((fr.tree.splitEdge (x :: v) (x :: a)).insertLeaf (x :: a) (x :: w)).eulerTour.length =
            fr.tree.eulerTour.length + 4 := by
          rw [RTree.insertLeaf_eulerTour hsp1.1 hga_mem1, length_insertAt, length_insertAt, het1]
        have h0 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
        have h1 := hmono (show fr.tree.eulerTour.length + 1 ≤ 4 * (w.length + 1) by omega)
        have h3 := hmono (show fr.tree.eulerTour.length + 2 + 1 ≤ 4 * (w.length + 1) by omega)
        have h4 := hmono (show fr.tree.eulerTour.length + 4 ≤ 4 * (w.length + 1) by omega)
        simp only [StateTransitionSpec.runClient, fringeStep_firstColoredDesc]
        rw [hv_succ]
        simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
          regStep_get, regStep_set, fringeStep_lowestColoredAnc, fringeStep_hasColor,
          fringeStep_firstColoredDesc, fringeStep_splitEdge, fringeStep_insertLeaf,
          fringeStep_addColor]
        repeat first | rw [prodCharge_inl] | rw [prodCharge_inr]
        simp only [regCharge_get, regCharge_set, fringeCharge_lowestColoredAnc,
          fringeCharge_hasColor, fringeCharge_firstColoredDesc, fringeCharge_splitEdge,
          fringeCharge_insertLeaf, fringeCharge_addColor]
        rw [het1, het2]
        omega
  | lowestWLinkAnc x =>
    obtain ⟨hw, _⟩ := hv
    have hlen_et : fr.tree.eulerTour.length ≤ 4 * w.length := ht.eulerTour_length_le hw
    have h0 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
    simp only [weinerSTModule, Module.ofFn, weinerMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
      regStep_get, fringeStep_lowestColoredAnc, weinerStepBound]
    rw [prodCharge_inr, prodCharge_inl]
    simp only [regCharge_get, fringeCharge_lowestColoredAnc]
    omega
  | hasHardWLink u x =>
    have hlen_et : fr.tree.eulerTour.length ≤ 4 * w.length := ht.eulerTour_length_le hv
    have h0 := hmono (show fr.tree.eulerTour.length ≤ 4 * (w.length + 1) by omega)
    simp only [weinerSTModule, Module.ofFn, weinerMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
      fringeStep_hasColor, weinerStepBound]
    rw [prodCharge_inl]
    simp only [fringeCharge_hasColor]
    omega

end WeinerAlgorithm

/-- Primitive backend specification for **Theorem 5** (`final-weiner`):
`(coloredPredSpec (List α) α × dynamicLCASpec (List α)) × regSpec (List α)`. -/
noncomputable abbrev weinerPrimitiveSpec (α : Type u) [DecidableEq α] :
    StateTransitionSpec.{u, u, u} :=
  product (product (coloredPredSpec (List α) α) (dynamicLCASpec (List α))) (regSpec (List α))

section WeinerAlgorithm

variable {α : Type u} [DecidableEq α]

/-- Composed end-to-end verified module for **Theorem 5** (`final-weiner`), reducing online Weiner
suffix tree maintenance directly to `coloredPredSpec`, `dynamicLCASpec`, and `regSpec` via
`Module.comp`. -/
noncomputable def weinerSTFullModule (sent : α) :
    Module (weinerSTSpec α sent) (weinerPrimitiveSpec α) :=
  (weinerSTModule sent).comp (moduleProd fringeColoredAncestorModule (Module.id (regSpec (List α))))

/-- Primitive charge on `weinerPrimitiveSpec`. -/
noncomputable def weinerPrimitiveCharge (T_CP : ℕ → ℕ) (T_LCA T_reg : ℕ) :
    (weinerPrimitiveSpec α).State → (weinerPrimitiveSpec α).Op → ℕ :=
  prodCharge (prodCharge (coloredPredCharge T_CP) (dynamicLCACharge T_LCA)) (regCharge T_reg)

/-- Composed end-to-end `Module.ChargeBound` for **Theorem 5** (`final-weiner`). -/
theorem weinerSTFull_chargeBound (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_reg : ℕ) :
    (weinerSTFullModule sent).ChargeBound
      (weinerPrimitiveCharge T_CP T_LCA T_reg)
      (fun w _ => weinerStepBound T_CP T_LCA T_reg w.length) :=
  Module.ChargeBound.comp (weinerST_chargeBound sent hmono T_LCA T_reg)
    (chargeBound_prod (fringeColoredAncestor_chargeBound hmono T_LCA)
      (chargeBound_id (regSpec (List α)) (regCharge T_reg)))

/-- **Theorem 5** (`final-weiner`, `main.tex` lines 385–389, compositional realization): given any
concrete realization `R` of `weinerPrimitiveSpec` with monotone colored-predecessor bound `T_CP`,
constant dynamic LCA bound `T_LCA`, and constant register bound `T_reg`,
`(weinerSTFullModule sent).realize R` implements online right-to-left Weiner suffix tree
maintenance with worst-case per-letter cost
`≤ 12 * T_CP (4 * (w.length + 1)) + 11 * T_LCA + 2 * T_reg`. -/
theorem theorem_final_weiner_bound (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_reg : ℕ) {C τ : Type u} {exec : Execution (weinerPrimitiveSpec α) C τ}
    (R : StateTransitionImpl (weinerPrimitiveSpec α) exec) {weight : τ → ℕ}
    (hB : Bound R weight (weinerPrimitiveCharge T_CP T_LCA T_reg)) :
    Bound ((weinerSTFullModule sent).realize R) (total weight)
      (fun w _ => weinerStepBound T_CP T_LCA T_reg w.length) :=
  Module.ChargeBound.realize (weinerSTFull_chargeBound sent hmono T_LCA T_reg) R hB

/-- **Theorem 5** (`final-weiner`, general integer alphabet via Theorem 3 / Mortensen 2006):
if colored predecessor runs in worst-case `O((log log m)^2)` time, then `weinerStepBound` is
`O((log log n)^2)` worst-case time per individual letter. -/
theorem theorem_final_weiner_isBigO_mortensen {T_CP : ℕ → ℕ} (T_LCA T_reg : ℕ)
    (hCP : (fun m : ℕ => (T_CP m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => (Real.log (Real.log (m : ℝ))) ^ 2)) :
    (fun n : ℕ => (weinerStepBound T_CP T_LCA T_reg n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have hcomp : (fun n : ℕ => (T_CP (4 * n + 4) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) :=
    (isBigO_comp_linear hCP 4 4 (by omega)).trans (isBigO_log_log_sq_linear 4 4 (by omega))
  have hmul := hcomp.const_mul_left 12
  have hconst := isBigO_const_log_log_sq ((11 * T_LCA + 2 * T_reg : ℕ) : ℝ)
  have hsum := hmul.add hconst
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp only [weinerStepBound, Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Theorem 5** (`final-weiner`, small alphabet `σ = O(log^{1/4} n)` via Theorem 4 /
Giyora–Kaplan 2009): if colored predecessor runs in worst-case `O(log log m)` time, then
`weinerStepBound` is `O(log log n)` worst-case time per individual letter. -/
theorem theorem_final_weiner_isBigO_giyoraKaplan {T_CP : ℕ → ℕ} (T_LCA T_reg : ℕ)
    (hCP : (fun m : ℕ => (T_CP m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => Real.log (Real.log (m : ℝ)))) :
    (fun n : ℕ => (weinerStepBound T_CP T_LCA T_reg n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  have hcomp : (fun n : ℕ => (T_CP (4 * n + 4) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) :=
    (isBigO_comp_linear hCP 4 4 (by omega)).trans (isBigO_log_log_linear 4 4 (by omega))
  have hmul := hcomp.const_mul_left 12
  have hconst := isBigO_const_log_log ((11 * T_LCA + 2 * T_reg : ℕ) : ℝ)
  have hsum := hmul.add hconst
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp only [weinerStepBound, Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Unconditional concrete non-vacuity witness for **Theorem 5** (`final-weiner`) on
`canonicalImpl`: for any sentinel `sent` and monotone `T_CP`, the realized implementation
satisfies the exact `Bound` and admits a valid initial state representing `[sent]`. -/
theorem theorem_final_weiner_canonical_witness (sent : α) {T_CP : ℕ → ℕ} (hmono : Monotone T_CP)
    (T_LCA T_reg : ℕ) :
    Bound ((weinerSTFullModule sent).realize
        (canonicalImpl (weinerPrimitiveSpec α) (weinerPrimitiveCharge T_CP T_LCA T_reg)))
      (total ULift.down)
      (fun w _ => weinerStepBound T_CP T_LCA T_reg w.length) ∧
    ∃ e, (weinerSTFullModule sent).rep [sent] e := by
  refine ⟨theorem_final_weiner_bound sent hmono T_LCA T_reg
      (canonicalImpl (weinerPrimitiveSpec α) (weinerPrimitiveCharge T_CP T_LCA T_reg))
      (bound_canonicalImpl (weinerPrimitiveSpec α) (weinerPrimitiveCharge T_CP T_LCA T_reg)), ?_⟩
  refine ⟨((⟨(weinerInitTree sent).eulerTour, weinerInitExp sent⟩, weinerInitTree sent), [sent]),
    (⟨weinerInitTree sent, weinerInitExp sent⟩, [sent]),
    weinerRep_init sent, ?_⟩
  rw [moduleProd_rep_iff, fringeColoredAncestorModule_rep_iff, fringeRep_iff]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

end WeinerAlgorithm

end Papers.arxiv_2604_27548

end
