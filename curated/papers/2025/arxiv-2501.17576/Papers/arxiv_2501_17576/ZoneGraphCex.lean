module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.ZoneGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Lemma B.1 (`lem:succ-zone`)

This module constructs the concrete 4-location 1-ATA witness `succZone_literal_counterexample`
showing that the literal set-inclusion `⟦(Z', IA')⟧ ⊆ S` in Lemma B.1 (`main.tex:1427-1434`) fails
when two active zone variables with the same location collide to the same state under distinct
transition disjuncts. As proved in `ZoneGraph.lean`, the sharp subset-soundness repair
(`succZone_sound_subset`) holds unconditionally and still yields Theorem B.2 (`thm:zonecas`,
`zoneGraph_sound_and_complete`) unconditionally.
-/

public section

namespace Papers.arxiv_2501_17576

/-- Locations of the 4-location counterexample 1-ATA refuting literal `⟦(Z', IA')⟧ ⊆ S` in
Lemma B.1 (`main.tex:1427-1434`). -/
inductive SuccZoneCexLoc : Type
  /-- Initial location `q₀`. -/
  | q0
  /-- Split location `q₁`. -/
  | q1
  /-- Left branch location `q_a`. -/
  | qa
  /-- Right branch location `q_b`. -/
  | qb
  deriving DecidableEq

/-- Two-letter alphabet `{a, b}` for the Lemma B.1 counterexample. -/
inductive SuccZoneCexAlpha : Type
  /-- First transition letter `a`. -/
  | a
  /-- Second transition letter `b`. -/
  | b
  deriving DecidableEq

/-- Counterexample 1-ATA: `δ(q₀, a) = q₁ ∧ x.q₁`, `δ(q₁, b) = ([0,0] ∧ q_a) ∨ ([0,0] ∧ q_b)`. -/
def succZoneCexATA : OneATA SuccZoneCexLoc SuccZoneCexAlpha :=
  OneATA.ofFormulaTrans .q0 {.qa, .qb} fun q l ↦
    match q, l with
    | .q0, .a => .and (.loc .q1) (.reset (.loc .q1))
    | .q1, .b =>
      .or (.and (.guard (Interval.closed 0 0)) (.loc .qa))
          (.and (.guard (Interval.closed 0 0)) (.loc .qb))
    | _, _ => .ff

/-- **Counterexample to literal Lemma B.1 (`lem:succ-zone`, `main.tex:1427-1434`)**:
Starting from the initial node `(x_{q₀,1} = 0, ∅)`, a single `a`-step reaches a zone node `N₁` with
two active `q₁`-variables. Choosing the two distinct `b`-disjuncts `[0,0] ∧ q_a` and `[0,0] ∧ q_b`
yields a consistent valid target `tgt` whose successor node `zoneSucc N₁ tgt` contains
`{(q_a, 0), (q_b, 0)}`, even though NO `γ ∈ ⟦N₁⟧` and `d ≥ 0` can reach `{(q_a, 0), (q_b, 0)}` in a
single `b`-step (since `[0,0]` forces all `q₁`-states of `γ + d` to collide at `(q₁, 0)`). -/
theorem succZone_literal_counterexample :
    ∃ (N₁ : ZoneNode SuccZoneCexLoc) (tgt : TargetChoice N₁) (γ' : Config SuccZoneCexLoc),
      ZoneGraph.Step succZoneCexATA (ZoneNode.init SuccZoneCexLoc.q0) .a N₁ ∧
      tgt.IsValid succZoneCexATA N₁ .b ∧
      ¬ (zoneSuccG2 N₁ tgt).HasNegCycle ∧
      γ' ∈ (zoneSucc N₁ tgt).semantics ∧
      ∀ γ ∈ N₁.semantics, ∀ d : NNReal, ¬ succZoneCexATA.Step d .b γ γ' := by
  classical
  let N₀ : ZoneNode SuccZoneCexLoc := ZoneNode.init SuccZoneCexLoc.q0
  let tgt₀ : TargetChoice N₀ :=
    { act := fun _ ↦ [.loc .q1, .resetLoc .q1]
      inact := fun q ↦ (Finset.notMem_empty q.1 (ZoneNode.init_inactive _ ▸ q.2)).elim }
  have hvalid₀ : tgt₀.IsValid succZoneCexATA N₀ .a := by
    rw [TargetChoice.isValid_iff]
    refine ⟨fun x ↦ ?_,
      fun q ↦ (Finset.notMem_empty q.1 (ZoneNode.init_inactive _ ▸ q.2)).elim,
      fun _ ↦ by simp [tgt₀],
      fun q ↦ (Finset.notMem_empty q.1 (ZoneNode.init_inactive _ ▸ q.2)).elim⟩
    have hx : x.1 = (SuccZoneCexLoc.q0, 1) :=
      Finset.mem_singleton.1 (ZoneNode.init_vars _ ▸ x.2)
    rw [hx]
    simp [tgt₀, succZoneCexATA, OneATA.ofFormulaTrans_trans]
  have hne₀ : N₀.zone.IsNonempty := ZoneNode.init_isNonempty SuccZoneCexLoc.q0
  have hv0_sat : (zoneSuccG2 N₀ tgt₀).Sat (fun _ ↦ 0) := by
    rw [zoneSuccG2_sat_iff hne₀ tgt₀]
    refine ⟨⟨fun _ ↦ 0, 0, le_rfl, ZoneNode.init_satVal_zero _, fun _ ↦ by ring⟩,
      fun _ _ hI ↦ by simp [tgt₀] at hI⟩
  have hno2₀ : ¬ (zoneSuccG2 N₀ tgt₀).HasNegCycle := by
    rw [DistGraph.hasNegCycle_iff_semantics_empty]
    exact Set.nonempty_iff_ne_empty.1 ⟨fun _ ↦ 0, (DistGraph.mem_semantics_iff _ _).2 hv0_sat⟩
  let N₁ : ZoneNode SuccZoneCexLoc := zoneSucc N₀ tgt₀
  have hstep₀ : ZoneGraph.Step succZoneCexATA N₀ .a N₁ :=
    (ZoneGraph.step_iff _ _ _ _).2 ⟨hne₀, tgt₀, hvalid₀, hno2₀, rfl⟩
  have hne₁ : N₁.zone.IsNonempty := zoneSucc_isNonempty hne₀ tgt₀ hno2₀
  let x₀ : {x // x ∈ N₀.zone.vars} := ⟨(SuccZoneCexLoc.q0, 1), by simp [N₀]⟩
  have hy_res : (SuccZoneCexLoc.q1, 1) ∈ N₁.zone.vars := by
    rw [zoneSucc_vars]
    exact (mem_zoneSuccVars_iff N₀ tgt₀ _).2 (Or.inl ⟨rfl, Or.inl ⟨x₀, by simp [tgt₀]⟩⟩)
  have hy_copy : (SuccZoneCexLoc.q1, copyIdx N₀ x₀) ∈ N₁.zone.vars := by
    rw [zoneSucc_vars]
    exact (mem_zoneSuccVars_iff N₀ tgt₀ _).2 (Or.inr ⟨x₀, by simp [tgt₀], rfl⟩)
  have hall_q1 : ∀ y : {y // y ∈ N₁.zone.vars}, y.1.1 = .q1 := by
    intro y
    have hy2 : y.1 ∈ zoneSuccVars N₀ tgt₀ := zoneSucc_vars N₀ tgt₀ ▸ y.2
    rcases (mem_zoneSuccVars_iff N₀ tgt₀ y.1).1 hy2 with
        ⟨_, ⟨_, hmem⟩ | ⟨q₀, _⟩⟩ | ⟨_, hmem, _⟩
    · simp only [tgt₀, List.mem_cons, List.not_mem_nil, Atom.resetLoc.injEq, reduceCtorEq,
        false_or, or_false] at hmem
      exact hmem
    · exact (Finset.notMem_empty q₀.1 (ZoneNode.init_inactive _ ▸ q₀.2)).elim
    · simp only [tgt₀, List.mem_cons, List.not_mem_nil, Atom.loc.injEq, reduceCtorEq,
        or_false] at hmem
      exact hmem
  have hIA₁ : N₁.inactive = ∅ := by
    ext q
    simp only [N₁, zoneSucc_inactive, Finset.notMem_empty, iff_false]
    intro hq
    rcases (mem_zoneSuccInactive_iff N₀ tgt₀ q).1 hq with ⟨_, hm⟩ | ⟨q₀, _⟩
    · simp [tgt₀] at hm
    · exact Finset.notMem_empty q₀.1 (ZoneNode.init_inactive _ ▸ q₀.2)
  let Cqa : Conjunct SuccZoneCexLoc := [.guard (Interval.closed 0 0), .loc .qa]
  let Cqb : Conjunct SuccZoneCexLoc := [.guard (Interval.closed 0 0), .loc .qb]
  let tgt : TargetChoice N₁ :=
    { act := fun y ↦ if y.1.2 = 1 then Cqa else Cqb
      inact := fun q ↦ (Finset.notMem_empty q.1 (hIA₁ ▸ q.2)).elim }
  have hvalid₁ : tgt.IsValid succZoneCexATA N₁ .b := by
    rw [TargetChoice.isValid_iff]
    refine ⟨fun y ↦ ?_, fun q ↦ (Finset.notMem_empty q.1 (hIA₁ ▸ q.2)).elim, ?_,
      fun q ↦ (Finset.notMem_empty q.1 (hIA₁ ▸ q.2)).elim⟩
    · rw [hall_q1 y]
      dsimp only [tgt]
      split_ifs <;> simp [succZoneCexATA, OneATA.ofFormulaTrans_trans, Cqa, Cqb]
    · intro y; dsimp only [tgt]; split_ifs <;> simp [Cqa, Cqb]
  have hv₀_sat : N₁.zone.SatVal (fun _ ↦ 0) :=
    (zoneSucc_satVal_iff hne₀ tgt₀ hno2₀ _).2 ⟨fun _ ↦ 0, hv0_sat, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hv1_sat : (zoneSuccG2 N₁ tgt).Sat (fun _ ↦ 0) := by
    rw [zoneSuccG2_sat_iff hne₁ tgt]
    refine ⟨⟨fun _ ↦ 0, 0, le_rfl, hv₀_sat, fun _ ↦ by ring⟩, fun y I hI ↦ ?_⟩
    dsimp only [tgt] at hI
    split_ifs at hI <;>
    · simp only [Cqa, Cqb, List.mem_cons, List.not_mem_nil, Atom.guard.injEq, reduceCtorEq,
        or_false] at hI
      subst hI; simp [Interval.mem_closed_iff]
  have hno2₁ : ¬ (zoneSuccG2 N₁ tgt).HasNegCycle := by
    rw [DistGraph.hasNegCycle_iff_semantics_empty]
    exact Set.nonempty_iff_ne_empty.1 ⟨fun _ ↦ 0, (DistGraph.mem_semantics_iff _ _).2 hv1_sat⟩
  let γ' : Config SuccZoneCexLoc := {(.qa, .active 0), (.qb, .active 0)}
  have hγ'_mem : γ' ∈ (zoneSucc N₁ tgt).semantics := by
    rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff]
    refine ⟨fun _ ↦ 0, ?_, fun s ↦ ?_⟩
    · exact (zoneSucc_satVal_iff hne₁ tgt hno2₁ _).2
        ⟨fun _ ↦ 0, hv1_sat, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    · simp only [γ', Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · left
          have hm : (SuccZoneCexLoc.qa, copyIdx N₁ ⟨(.q1, 1), hy_res⟩) ∈
              (zoneSucc N₁ tgt).zone.vars := by
            rw [zoneSucc_vars]
            exact (mem_zoneSuccVars_iff N₁ tgt _).2
              (Or.inr ⟨⟨(.q1, 1), hy_res⟩, by simp [tgt, Cqa], rfl⟩)
          exact ⟨⟨_, hm⟩, rfl⟩
        · left
          have hne1 : copyIdx N₀ x₀ ≠ 1 := copyIdx_ne_one N₀ x₀
          have hm : (SuccZoneCexLoc.qb, copyIdx N₁ ⟨(.q1, copyIdx N₀ x₀), hy_copy⟩) ∈
              (zoneSucc N₁ tgt).zone.vars := by
            rw [zoneSucc_vars]
            exact (mem_zoneSuccVars_iff N₁ tgt _).2
              (Or.inr ⟨⟨(.q1, copyIdx N₀ x₀), hy_copy⟩, by simp [tgt, hne1, Cqb], rfl⟩)
          exact ⟨⟨_, hm⟩, rfl⟩
      · rintro (⟨z, rfl⟩ | ⟨q, hq, _⟩)
        · have hz2 : z.1 ∈ zoneSuccVars N₁ tgt := zoneSucc_vars N₁ tgt ▸ z.2
          rcases (mem_zoneSuccVars_iff N₁ tgt z.1).1 hz2 with
              ⟨_, ⟨y, hres⟩ | ⟨q₀, _⟩⟩ | ⟨y, hloc, _⟩
          · dsimp only [tgt] at hres
            split_ifs at hres <;> simp [Cqa, Cqb] at hres
          · exact (Finset.notMem_empty q₀.1 (hIA₁ ▸ q₀.2)).elim
          · dsimp only [tgt] at hloc
            split_ifs at hloc
            · simp only [Cqa, List.mem_cons, List.not_mem_nil, Atom.loc.injEq, reduceCtorEq,
                false_or, or_false] at hloc
              left; rw [hloc]
            · simp only [Cqb, List.mem_cons, List.not_mem_nil, Atom.loc.injEq, reduceCtorEq,
                false_or, or_false] at hloc
              right; rw [hloc]
        · have hq2 : q ∈ zoneSuccInactive N₁ tgt := zoneSucc_inactive N₁ tgt ▸ hq
          rcases (mem_zoneSuccInactive_iff N₁ tgt q).1 hq2 with ⟨y, hd⟩ | ⟨q₀, _⟩
          · dsimp only [tgt] at hd; split_ifs at hd <;> simp [Cqa, Cqb] at hd
          · exact (Finset.notMem_empty q₀.1 (hIA₁ ▸ q₀.2)).elim
  refine ⟨N₁, tgt, γ', hstep₀, hvalid₁, hno2₁, hγ'_mem, fun γ hγ d hstep ↦ ?_⟩
  rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ
  rcases hγ with ⟨hAct₁, _, hmemγ⟩
  rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
  rcases hstep with ⟨ch, hchMem, hchSat, hγ'Eq⟩
  have hshift_eq : ∀ s ∈ Config.shift d γ, s = (.q1, .active 0) := by
    intro s hs
    have hms := hs
    rw [Config.mem_shift_iff] at hms
    rcases hms with ⟨v₀, hv₀, hval⟩
    rcases (hmemγ _).1 hv₀ with ⟨y, hyEq⟩ | ⟨q, hq, _⟩
    · rcases Prod.mk.inj hyEq with ⟨hs1, hv0Eq⟩
      have hloc : s.1 = .q1 := hs1.trans (hall_q1 y)
      have hC := hchMem s hs
      rw [hloc] at hC
      simp only [succZoneCexATA, OneATA.ofFormulaTrans_trans, Formula.toDNF_or, Formula.toDNF_and,
        Formula.toDNF_guard, Formula.toDNF_loc, List.flatMap_cons, List.flatMap_nil,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hC
      have hguard : s.2.satInterval (Interval.closed 0 0) := by
        rcases hC with hC | hC <;>
        · have hs0 := (Conjunct.satisfiableAt_iff _ _).1 (hchSat s hs)
            (.guard (Interval.closed 0 0)) (by rw [hC]; simp)
          exact hs0
      have hs2 : s.2 = .active (hAct₁ y + d) := by rw [hval, hv0Eq, ClockVal.addDelay_active]
      rw [hs2, ClockVal.satInterval_active, Interval.mem_closed_iff] at hguard
      have hz : hAct₁ y + d = 0 := NNReal.eq (by
        rw [NNReal.coe_add, NNReal.coe_zero]; norm_num at hguard; linarith)
      rw [hz] at hs2
      exact Prod.ext hloc hs2
    · exact False.elim (Finset.notMem_empty q (hIA₁ ▸ hq))
  obtain ⟨sa, hsa, hqa⟩ := (hγ'Eq (.qa, .active 0)).1 (Finset.mem_insert_self _ _)
  obtain ⟨sb, hsb, hqb⟩ := (hγ'Eq (.qb, .active 0)).1
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hshift_eq sa hsa] at hqa hsa
  rw [hshift_eq sb hsb] at hqb
  have hC := hchMem (.q1, .active 0) hsa
  simp only [succZoneCexATA, OneATA.ofFormulaTrans_trans, Formula.toDNF_or, Formula.toDNF_and,
    Formula.toDNF_guard, Formula.toDNF_loc, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with hC | hC
  · rw [hC, Conjunct.mem_minModel_iff] at hqb
    simp at hqb
  · rw [hC, Conjunct.mem_minModel_iff] at hqa
    simp at hqa

end Papers.arxiv_2501_17576
