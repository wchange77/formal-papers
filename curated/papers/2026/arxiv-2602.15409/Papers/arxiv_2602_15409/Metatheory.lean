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

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2602_15409.Defs

/-!
# Metatheory of Hennessy-Milner Logic

Formalizes Section 4 of Fabrizio Montesi, Marco Peressotti, and Alexandre Rademaker,
*Hennessy-Milner Logic in CSLib, the Lean Computer Science Library* (`arXiv:2602.15409`):
correctness of the denotational semantics, bisimulation invariance, and the Hennessy-Milner
characterization theorem for image-finite labelled transition systems.

## Main results

- `Papers.arxiv_2602_15409.satisfies_mem_denotation`: semantic equivalence between inductive
  satisfaction and compositional denotational semantics (`thm:sem-equiv`, `main.tex:274-283`).
- `Papers.arxiv_2602_15409.bisimulation_satisfies`: bisimulation invariance of HML satisfaction
  (`thm:bisim-inv`, `main.tex:299-308`).
- `Papers.arxiv_2602_15409.bisimulation_theoryEq`: bisimulation implies theory equivalence
  (`cor:bisim-theory`, `main.tex:312-319`).
- `Papers.arxiv_2602_15409.theoryEq_isBisimulation`: in an image-finite LTS, `TheoryEq` is a
  bisimulation (`lem:theoryeq-bisim`, `main.tex:327-335`).
- `Papers.arxiv_2602_15409.theoryEq_eq_bisimilarity`: the Hennessy-Milner theorem equating
  theory equivalence with strong bisimilarity for image-finite LTSs (`thm:hm`, `main.tex:345-353`).
-/

public section

namespace Papers.arxiv_2602_15409

universe u v

variable {State : Type u} {Label : Type v}

/-! ### Correctness of the denotational semantics -/

/-- Semantic equivalence (`thm:sem-equiv`, `main.tex:274-283`): a state satisfies an HML
proposition `φ` iff it belongs to the denotation `φ.denotation lts`. -/
theorem satisfies_mem_denotation {lts : Cslib.LTS State Label} {s : State} {φ : Proposition Label} :
    Satisfies lts s φ ↔ s ∈ φ.denotation lts := by
  induction φ generalizing s with
  | true =>
    simp only [satisfies_true, Proposition.denotation_true, Set.mem_univ]
  | false =>
    simp only [not_satisfies_false, Proposition.denotation_false, Set.mem_empty_iff_false]
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [satisfies_and_iff, Proposition.denotation_and, Set.mem_inter_iff, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [satisfies_or_iff, Proposition.denotation_or, Set.mem_union, ih₁, ih₂]
  | diamond μ φ ih =>
    rw [satisfies_diamond_iff, Proposition.denotation_diamond, Set.mem_ofPred_eq]
    exact exists_congr fun s' ↦ and_congr_right fun _ ↦ ih
  | box μ φ ih =>
    rw [satisfies_box_iff, Proposition.denotation_box, Set.mem_ofPred_eq]
    exact forall_congr' fun s' ↦ imp_congr_right fun _ ↦ ih

/-- Denotational semantics of syntactic negation: `φ.neg.denotation lts = (φ.denotation lts)ᶜ`. -/
theorem denotation_neg {lts : Cslib.LTS State Label} (φ : Proposition Label) :
    φ.neg.denotation lts = (φ.denotation lts)ᶜ := by
  ext s
  rw [Set.mem_compl_iff, ← satisfies_mem_denotation, ← satisfies_mem_denotation, satisfies_neg_iff]

/-- Two states are theory equivalent iff they belong to the denotations of the same HML
propositions. -/
theorem theoryEq_iff_denotation {lts : Cslib.LTS State Label} {s₁ s₂ : State} :
    TheoryEq lts s₁ s₂ ↔
      ∀ φ : Proposition Label, s₁ ∈ φ.denotation lts ↔ s₂ ∈ φ.denotation lts := by
  rw [theoryEq_iff]
  exact forall_congr' fun _ ↦ by rw [satisfies_mem_denotation, satisfies_mem_denotation]

/-! ### Bisimulation invariance -/

/-- Bisimulation invariance (`thm:bisim-inv`, `main.tex:299-308`): if `r` is a bisimulation on
`lts` and `r s₁ s₂`, then every HML proposition satisfied by `s₁` is also satisfied by `s₂`. -/
theorem bisimulation_satisfies {lts : Cslib.LTS State Label} {r : State → State → Prop}
    {s₁ s₂ : State} (hrb : lts.IsHomBisimulation r) (hr : r s₁ s₂) (φ : Proposition Label)
    (hs : Satisfies lts s₁ φ) : Satisfies lts s₂ φ := by
  induction φ generalizing s₁ s₂ with
  | true => exact Satisfies.true
  | false => exact (not_satisfies_false hs).elim
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := satisfies_and_iff.mp hs
    exact Satisfies.and (ih₁ hr h₁) (ih₂ hr h₂)
  | or φ₁ φ₂ ih₁ ih₂ =>
    rcases satisfies_or_iff.mp hs with h₁ | h₂
    · exact Satisfies.or₁ (ih₁ hr h₁)
    · exact Satisfies.or₂ (ih₂ hr h₂)
  | diamond μ φ ih =>
    obtain ⟨s₁', htr₁, hs₁'⟩ := satisfies_diamond_iff.mp hs
    obtain ⟨s₂', htr₂, hr'⟩ := hrb.follow_fst hr htr₁
    exact Satisfies.diamond htr₂ (ih hr' hs₁')
  | box μ φ ih =>
    have hbox := satisfies_box_iff.mp hs
    refine Satisfies.box fun s₂' htr₂ ↦ ?_
    obtain ⟨s₁', htr₁, hr'⟩ := hrb.follow_snd hr htr₂
    exact ih hr' (hbox s₁' htr₁)

/-- Bidirectional bisimulation invariance of HML satisfaction. -/
theorem bisimulation_satisfies_iff {lts : Cslib.LTS State Label} {r : State → State → Prop}
    {s₁ s₂ : State} (hrb : lts.IsHomBisimulation r) (hr : r s₁ s₂) (φ : Proposition Label) :
    Satisfies lts s₁ φ ↔ Satisfies lts s₂ φ :=
  ⟨bisimulation_satisfies hrb hr φ, bisimulation_satisfies hrb.inv hr φ⟩

/-- Bisimulation implies theory equivalence (`cor:bisim-theory`, `main.tex:312-319`): if `r` is a
bisimulation on `lts` and `r s₁ s₂`, then `s₁` and `s₂` have identical HML theories. -/
theorem bisimulation_theoryEq {lts : Cslib.LTS State Label} {r : State → State → Prop}
    {s₁ s₂ : State} (hrb : lts.IsHomBisimulation r) (hr : r s₁ s₂) :
    TheoryEq lts s₁ s₂ :=
  theoryEq_iff.mpr fun φ ↦ bisimulation_satisfies_iff hrb hr φ

/-- Bisimilar states in an arbitrary LTS are theory equivalent. -/
theorem bisimilarity_le_theoryEq {lts : Cslib.LTS State Label} {s₁ s₂ : State}
    (h : lts.HomBisimilarity s₁ s₂) : TheoryEq lts s₁ s₂ := by
  obtain ⟨r, hr, hrb⟩ := h
  exact bisimulation_theoryEq hrb hr

/-! ### Characterisation of bisimilarity (Hennessy-Milner theorem) -/

/-- One-sided transition matching step for `TheoryEq` in an image-finite LTS: if `s₁` and `s₂`
are theory equivalent and `s₁` makes a `μ`-transition to `s₁'`, then `s₂` has a `μ`-derivative
theory equivalent to `s₁'` (`main.tex:338-342`). -/
private lemma theoryEq_match_step {lts : Cslib.LTS State Label} [image_finite : lts.ImageFinite]
    {s₁ s₂ s₁' : State} {μ : Label} (heq : TheoryEq lts s₁ s₂) (htr₁ : lts.Tr s₁ μ s₁') :
    ∃ s₂', lts.Tr s₂ μ s₂' ∧ TheoryEq lts s₁' s₂' := by
  classical
  by_contra hno
  push Not at hno
  have hdist : ∀ x : lts.image s₂ μ,
      ∃ φ : Proposition Label, Satisfies lts s₁' φ ∧ ¬Satisfies lts x.1 φ := by
    intro ⟨s₂', hs₂'⟩
    exact not_theoryEq_satisfies (hno s₂' hs₂')
  choose dist hdist_spec using hdist
  let finImg : Fintype (lts.image s₂ μ) := Fintype.ofFinite (lts.image s₂ μ)
  let φs : List (Proposition Label) := finImg.elems.toList.map dist
  have hs₁_sat : Satisfies lts s₁ (.diamond μ (.conjunction φs)) := by
    refine Satisfies.diamond htr₁ (satisfies_conjunction_iff.mpr ?_)
    intro φ hφ
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hφ
    exact (hdist_spec x).1
  have hs₂_sat : Satisfies lts s₂ (.diamond μ (.conjunction φs)) := heq.satisfies hs₁_sat
  obtain ⟨s₂', htr₂, hconj⟩ := satisfies_diamond_iff.mp hs₂_sat
  have hmem : dist ⟨s₂', htr₂⟩ ∈ φs :=
    List.mem_map.mpr ⟨⟨s₂', htr₂⟩, Finset.mem_toList.mpr (finImg.complete _), rfl⟩
  exact (hdist_spec ⟨s₂', htr₂⟩).2 (satisfies_conjunction_iff.mp hconj _ hmem)

/-- In any image-finite LTS, `TheoryEq lts` is a bisimulation (`lem:theoryeq-bisim`,
`main.tex:327-335`). -/
theorem theoryEq_isBisimulation (lts : Cslib.LTS State Label) [lts.ImageFinite] :
    lts.IsHomBisimulation (TheoryEq lts) := by
  intro s₁ s₂ heq μ
  refine ⟨fun s₁' htr₁ ↦ theoryEq_match_step heq htr₁, ?_⟩
  intro s₂' htr₂
  obtain ⟨s₁', htr₁, heq'⟩ := theoryEq_match_step heq.symm htr₂
  exact ⟨s₁', htr₁, heq'.symm⟩

/-- Hennessy-Milner theorem (`thm:hm`, `main.tex:345-353`): for any image-finite LTS, HML theory
equivalence coincides with strong bisimilarity. -/
theorem theoryEq_eq_bisimilarity (lts : Cslib.LTS State Label) [lts.ImageFinite] :
    TheoryEq lts = lts.HomBisimilarity := by
  funext s₁ s₂
  exact propext ⟨fun h ↦ ⟨TheoryEq lts, h, theoryEq_isBisimulation lts⟩, bisimilarity_le_theoryEq⟩

/-- Pointwise Hennessy-Milner equivalence for image-finite LTSs. -/
theorem theoryEq_iff_bisimilarity (lts : Cslib.LTS State Label) [lts.ImageFinite] {s₁ s₂ : State} :
    TheoryEq lts s₁ s₂ ↔ lts.HomBisimilarity s₁ s₂ := by
  rw [theoryEq_eq_bisimilarity lts]

end Papers.arxiv_2602_15409

end
