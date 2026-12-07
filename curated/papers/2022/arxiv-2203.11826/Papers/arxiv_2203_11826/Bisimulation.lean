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

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2203_11826.LTL
public import Papers.arxiv_2203_11826.PDS
public import Papers.arxiv_2203_11826.RPDS

/-!
# Bisimulation Between RPDS and PDS, and Between RA and NFA

Formalization of Section 6.1 (*Bisimulation relation between an RPDS and a PDS*, Definition 9 and
Propositions 2–3) of Takata, Senda, and Seki (`arXiv:2203.11826v1`, `main.tex:1011-1105`).

## Main definitions

* `Papers.arxiv_2203_11826.IsRPDSBisimulation`: bisimulation relation between a fresh `k`-RPDS
  and a PDS, directly instantiating `Cslib.LTS.IsBisimulation` (Definition 9(1)–(2),
  `main.tex:1022-1036`).
* `Papers.arxiv_2203_11826.IsRABisimulation`: literal RA–NFA bisimulation relation from
  Definition 9(1)–(3) (`main.tex:1038-1048`).
* `Papers.arxiv_2203_11826.IsRABisimulationInit`: initial-state-preserving RA–NFA bisimulation
  (the sharp hypothesis repair needed for Proposition 2).
* `Papers.arxiv_2203_11826.RPDSBisimEquiv`, `RABisimEquiv`: pointed bisimulation equivalence
  (repaired Definition 9, `main.tex:1050-1053`).

## Main results

* `Papers.arxiv_2203_11826.exists_isRPDSBisimulation_vacuous`,
  `Papers.arxiv_2203_11826.exists_isRABisimulation_vacuous`,
  `Papers.arxiv_2203_11826.rpdsBisimEquiv_nonvacuous_counterexample`,
  `Papers.arxiv_2203_11826.raBisimEquiv_nonvacuous_counterexample`: witnesses that the unpointed
  literal wording of Definition 9 (`∃ R, ...`) holds vacuously while pointed `RPDSBisimEquiv` and
  `RABisimEquiv` are non-vacuous.
* `Papers.arxiv_2203_11826.rpdsBisimEquiv_iff_bisimilarity`: equivalence between `RPDSBisimEquiv`
  and `Cslib.LTS.Bisimilarity`.
* `Papers.arxiv_2203_11826.ra_nfa_bisimulation_language_counterexample`: counterexample showing
  that literal Proposition 2 (`main.tex:1060-1066`) requires initial-state matching between `I`
  and `I'` on related pairs.
* `Papers.arxiv_2203_11826.ra_nfa_bisimulation_language_iff`,
  `Papers.arxiv_2203_11826.RABisimEquiv.language_iff`: sharp repaired Proposition 2
  (`main.tex:1060-1066`): under `IsRABisimulationInit`, `c ∈ L(A) ↔ c' ∈ L(A')` for every
  `(c, c') ∈ R`.
* `Papers.arxiv_2203_11826.bisimulation_exists_pds_run`,
  `Papers.arxiv_2203_11826.bisimulation_exists_rpds_run`: Proposition 3(i)–(ii)
  (`main.tex:1068-1104`).
* `Papers.arxiv_2203_11826.bisimulation_satisfiesLTL_iff`: bisimulation equivalence with
  valuation agreement preserves LTL model checking for every LTL formula `φ`.
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib

section Definitions

variable {k : ℕ} {P P' Q Q' D Γ : Type*}

/-- A bisimulation relation between a fresh `k`-RPDS `M` and a PDS `M'`
(Definition 9(1)–(2), `main.tex:1022-1036`), defined via `Cslib.LTS.IsBisimulation`. -/
def IsRPDSBisimulation (M : RPDS k P) (M' : PDS P' Γ)
    (R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop) : Prop :=
  LTS.IsBisimulation M.toFreshLTS M'.toLTS R

/-- Equivalence between `IsRPDSBisimulation` and clauses (1)–(2) of Definition 9
(`main.tex:1027-1036`). -/
theorem isRPDSBisimulation_iff (M : RPDS k P) (M' : PDS P' Γ)
    (R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop) :
    IsRPDSBisimulation M M' R ↔
      (∀ c₁ c₂ c₁', M.FreshStep c₁ c₂ → R c₁ c₁' → ∃ c₂', M'.Step c₁' c₂' ∧ R c₂ c₂') ∧
      (∀ c₁ c₁' c₂', M'.Step c₁' c₂' → R c₁ c₁' → ∃ c₂, M.FreshStep c₁ c₂ ∧ R c₂ c₂') := by
  constructor
  · intro h
    refine ⟨fun c₁ c₂ c₁' hstep hR => ?_, fun c₁ c₁' c₂' hstep hR => ?_⟩
    · obtain ⟨c₂', htr, hR'⟩ := (h hR ()).1 c₂ ((M.toFreshLTS_tr_iff c₁ c₂ ()).mpr hstep)
      exact ⟨c₂', (M'.toLTS_tr_iff c₁' c₂' ()).mp htr, hR'⟩
    · obtain ⟨c₂, htr, hR'⟩ := (h hR ()).2 c₂' ((M'.toLTS_tr_iff c₁' c₂' ()).mpr hstep)
      exact ⟨c₂, (M.toFreshLTS_tr_iff c₁ c₂ ()).mp htr, hR'⟩
  · rintro ⟨h1, h2⟩ c₁ c₁' hR μ
    cases μ
    refine ⟨fun c₂ htr => ?_, fun c₂' htr => ?_⟩
    · obtain ⟨c₂', hstep, hR'⟩ := h1 c₁ c₂ c₁' ((M.toFreshLTS_tr_iff c₁ c₂ ()).mp htr) hR
      exact ⟨c₂', (M'.toLTS_tr_iff c₁' c₂' ()).mpr hstep, hR'⟩
    · obtain ⟨c₂, hstep, hR'⟩ := h2 c₁ c₁' c₂' ((M'.toLTS_tr_iff c₁' c₂' ()).mp htr) hR
      exact ⟨c₂, (M.toFreshLTS_tr_iff c₁ c₂ ()).mpr hstep, hR'⟩

/-- A bisimulation relation between a fresh `k`-RA `A` and an NFA `A'`
(literal Definition 9(1)–(3), `main.tex:1038-1048`). -/
def IsRABisimulation (A : RA k Q) (A' : NFA Q' Γ)
    (R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop) : Prop :=
  IsRPDSBisimulation A.baseRPDS A'.basePDS R ∧
    ∀ c c', R c c' → (A.FreshAccepting c ↔ A'.Accepting c')

theorem isRABisimulation_iff (A : RA k Q) (A' : NFA Q' Γ)
    (R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop) :
    IsRABisimulation A A' R ↔
      IsRPDSBisimulation A.baseRPDS A'.basePDS R ∧
        ∀ c c', R c c' → (A.FreshAccepting c ↔ A'.Accepting c') :=
  by rfl

/-- Initial-state-preserving bisimulation relation between a fresh `k`-RA `A` and an NFA `A'`:
adds initial-state correspondence `c.state ∈ A.init ↔ c'.state ∈ A'.init` to Definition 9(1)–(3),
which is necessary and sufficient for Proposition 2 (`main.tex:1060-1066`). -/
def IsRABisimulationInit (A : RA k Q) (A' : NFA Q' Γ)
    (R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop) : Prop :=
  IsRABisimulation A A' R ∧
    ∀ c c', R c c' → (c.state ∈ A.init ↔ c'.state ∈ A'.init)

theorem isRABisimulationInit_iff (A : RA k Q) (A' : NFA Q' Γ)
    (R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop) :
    IsRABisimulationInit A A' R ↔
      IsRABisimulation A A' R ∧
        ∀ c c', R c c' → (c.state ∈ A.init ↔ c'.state ∈ A'.init) :=
  by rfl

/-- Pointed bisimulation equivalence between a fresh `k`-RPDS `M` at `c₀` and a PDS `M'` at
`c₀'` (repaired Definition 9, `main.tex:1050-1053`): there exists a bisimulation relation `R`
between `M` and `M'` relating `(c₀, c₀')`. This coincides with
`Cslib.LTS.Bisimilarity M.toFreshLTS M'.toLTS c₀ c₀'`. -/
def RPDSBisimEquiv (M : RPDS k P) (M' : PDS P' Γ)
    (c₀ : FreshRPDSConfig k P D) (c₀' : PDSConfig P' Γ) : Prop :=
  ∃ R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop,
    IsRPDSBisimulation M M' R ∧ R c₀ c₀'

theorem rpdsBisimEquiv_iff (M : RPDS k P) (M' : PDS P' Γ)
    (c₀ : FreshRPDSConfig k P D) (c₀' : PDSConfig P' Γ) :
    RPDSBisimEquiv M M' c₀ c₀' ↔
      ∃ R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop,
        IsRPDSBisimulation M M' R ∧ R c₀ c₀' :=
  by rfl

/-- `RPDSBisimEquiv` coincides with `Cslib.LTS.Bisimilarity` on the induced LTSs. -/
theorem rpdsBisimEquiv_iff_bisimilarity (M : RPDS k P) (M' : PDS P' Γ)
    (c₀ : FreshRPDSConfig k P D) (c₀' : PDSConfig P' Γ) :
    RPDSBisimEquiv M M' c₀ c₀' ↔ LTS.Bisimilarity M.toFreshLTS M'.toLTS c₀ c₀' :=
  ⟨fun ⟨R, hR, h₀⟩ => ⟨R, h₀, hR⟩, fun ⟨R, h₀, hR⟩ => ⟨R, hR, h₀⟩⟩

/-- Pointed bisimulation equivalence between a fresh `k`-RA `A` at `c₀` and an NFA `A'` at `c₀'`
(repaired Definition 9, `main.tex:1050-1053`): there exists an initial-state-preserving
bisimulation relation `R` (`IsRABisimulationInit`) between `A` and `A'` relating `(c₀, c₀')`. -/
def RABisimEquiv (A : RA k Q) (A' : NFA Q' Γ)
    (c₀ : FreshRPDSConfig k Q D) (c₀' : PDSConfig Q' Γ) : Prop :=
  ∃ R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop,
    IsRABisimulationInit A A' R ∧ R c₀ c₀'

theorem raBisimEquiv_iff (A : RA k Q) (A' : NFA Q' Γ)
    (c₀ : FreshRPDSConfig k Q D) (c₀' : PDSConfig Q' Γ) :
    RABisimEquiv A A' c₀ c₀' ↔
      ∃ R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop,
        IsRABisimulationInit A A' R ∧ R c₀ c₀' :=
  by rfl

/-- The literal unpointed wording of Definition 9 (`main.tex:1050-1053`), "there is a
bisimulation relation between them", holds vacuously for all `M` and `M'` via the empty relation
`fun _ _ => False`. -/
theorem exists_isRPDSBisimulation_vacuous (M : RPDS k P) (M' : PDS P' Γ) :
    ∃ R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop, IsRPDSBisimulation M M' R :=
  ⟨fun _ _ => False, fun _ _ h => False.elim h⟩

/-- The literal unpointed wording of Definition 9 (`main.tex:1050-1053`) for an RA and NFA also
holds vacuously for all `A` and `A'` via the empty relation `fun _ _ => False`. -/
theorem exists_isRABisimulation_vacuous (A : RA k Q) (A' : NFA Q' Γ) :
    ∃ R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop, IsRABisimulationInit A A' R :=
  ⟨fun _ _ => False,
    ⟨⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩, fun _ _ h => False.elim h⟩⟩

/-- Non-vacuity of the repaired `RPDSBisimEquiv`: an RPDS ID that can take a step is not
bisimulation-equivalent to a deadlocked PDS ID. -/
theorem rpdsBisimEquiv_nonvacuous_counterexample :
    ∃ (M : RPDS 2 (Fin 2)) (M' : PDS (Fin 2) (Fin 2))
      (c₀ : FreshRPDSConfig 2 (Fin 2) ℕ) (c₀' : PDSConfig (Fin 2) (Fin 2)),
      ¬ RPDSBisimEquiv M M' c₀ c₀' := by
  let θ : Assignment 2 ℕ := ![1, 2]
  let φ : RegEquivRel 2 := RegEquivRel.ofTriple θ 1 θ
  let M : RPDS 2 (Fin 2) := ⟨{⟨0, φ, 1, .skip⟩}⟩
  let M' : PDS (Fin 2) (Fin 2) := ⟨{⟨1, 0, 0, .pop⟩}⟩
  let c₀ : FreshRPDSConfig 2 (Fin 2) ℕ := ⟨0, θ, [(1, θ)]⟩
  let c₁ : FreshRPDSConfig 2 (Fin 2) ℕ := ⟨1, θ, [(1, θ)]⟩
  let c₀' : PDSConfig (Fin 2) (Fin 2) := ⟨0, [1]⟩
  refine ⟨M, M', c₀, c₀', ?_⟩
  rintro ⟨R, hR, h₀⟩
  have hstep : M.FreshStep c₀ c₁ := by
    refine RPDS.FreshStep.mk (com := .skip) (Set.mem_singleton _)
      (RegEquivRel.satisfies_ofTriple θ 1 θ)
      ((frsp_iff _ _ _ _).mpr fun i => Or.inl ((memAssignment_iff _ _).mpr ⟨i, rfl⟩))
  obtain ⟨c₁', hstep', _⟩ :=
    ((isRPDSBisimulation_iff M M' R).mp hR).1 c₀ c₁ c₀' hstep h₀
  change M'.Step ⟨0, [1]⟩ c₁' at hstep'
  cases hstep' with
  | mk hr =>
    simp [M'] at hr

end Definitions

/-! ### Proposition 2: Counterexample without initial-state matching & sharp repair -/

/-- Counterexample to the literal statement of Proposition 2 (`main.tex:1060-1066`):
without requiring `R` to preserve initial-state membership (`c.state ∈ I ↔ c'.state ∈ I'`),
there exist a 1-RA `A`, an NFA `A'`, a relation `R` satisfying Definition 9(1)–(3), and a pair
`(c, c') ∈ R` with `c ∈ L(A)` and `c' ∉ L(A')`. -/
theorem ra_nfa_bisimulation_language_counterexample :
    ∃ (A : RA 1 Unit) (A' : NFA Unit Unit)
      (R : FreshRPDSConfig 1 Unit ℕ → PDSConfig Unit Unit → Prop)
      (c : FreshRPDSConfig 1 Unit ℕ) (c' : PDSConfig Unit Unit),
      IsRABisimulation A A' R ∧ R c c' ∧ c ∈ A.freshLanguage ∧ c' ∉ A'.language := by
  let ψ : RegAssignRel 1 := RegAssignRel.ofClassFn (fun _ : Fin 1 => (0 : ℕ))
  let A : RA 1 Unit := ⟨Set.univ, {((), ψ)}, ∅⟩
  let A' : NFA Unit Unit := ⟨∅, Set.univ, ∅⟩
  let c : FreshRPDSConfig 1 Unit ℕ := ⟨(), fun _ => 0, []⟩
  let c' : PDSConfig Unit Unit := ⟨(), []⟩
  let R : FreshRPDSConfig 1 Unit ℕ → PDSConfig Unit Unit → Prop :=
    fun x y => x = c ∧ y = c'
  refine ⟨A, A', R, c, c', ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨(isRPDSBisimulation_iff A.baseRPDS A'.basePDS R).mpr ⟨?_, ?_⟩, ?_⟩
    · rintro _ _ _ hstep ⟨rfl, rfl⟩
      exact False.elim (A.baseRPDS.not_freshStep_nil () (fun _ => 0) _ hstep)
    · rintro _ _ _ hstep ⟨rfl, rfl⟩
      exact False.elim (A'.basePDS.not_step_nil () _ hstep)
    · rintro x y ⟨rfl, rfl⟩
      rw [A.freshAccepting_iff, A'.accepting_iff]
      constructor
      · intro _; exact ⟨rfl, trivial⟩
      · intro _
        refine ⟨rfl, ψ, Set.mem_singleton _, (RegAssignRel.satisfies_iff _ _).mpr fun i j => ?_⟩
        simp [ψ, c]
  · rw [A.mem_freshLanguage_iff]
    refine ⟨trivial, c, Relation.ReflTransGen.refl, (A.freshAccepting_iff c).mpr ?_⟩
    refine ⟨rfl, ψ, Set.mem_singleton _, (RegAssignRel.satisfies_iff _ _).mpr fun i j => ?_⟩
    simp [ψ, c]
  · rw [A'.mem_language_iff]
    rintro ⟨hi, _⟩
    exact hi

/-- Multi-step forward simulation for any RPDS–PDS bisimulation relation. -/
theorem IsRPDSBisimulation.steps_fst {k : ℕ} {P P' D Γ : Type*} {M : RPDS k P} {M' : PDS P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop} (hR : IsRPDSBisimulation M M' R)
    {c₁ c₂ : FreshRPDSConfig k P D} {c₁' : PDSConfig P' Γ}
    (hsteps : M.FreshSteps c₁ c₂) (hrel : R c₁ c₁') :
    ∃ c₂', M'.Steps c₁' c₂' ∧ R c₂ c₂' := by
  induction hsteps with
  | refl => exact ⟨c₁', Relation.ReflTransGen.refl, hrel⟩
  | tail _ hstep ih =>
    obtain ⟨cm', hsteps', hrelm⟩ := ih
    obtain ⟨c₂', hstep', hrel₂⟩ := ((isRPDSBisimulation_iff M M' R).mp hR).1 _ _ _ hstep hrelm
    exact ⟨c₂', hsteps'.tail hstep', hrel₂⟩

/-- Multi-step backward simulation for any RPDS–PDS bisimulation relation. -/
theorem IsRPDSBisimulation.steps_snd {k : ℕ} {P P' D Γ : Type*} {M : RPDS k P} {M' : PDS P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop} (hR : IsRPDSBisimulation M M' R)
    {c₁ : FreshRPDSConfig k P D} {c₁' c₂' : PDSConfig P' Γ}
    (hsteps : M'.Steps c₁' c₂') (hrel : R c₁ c₁') :
    ∃ c₂, M.FreshSteps c₁ c₂ ∧ R c₂ c₂' := by
  induction hsteps with
  | refl => exact ⟨c₁, Relation.ReflTransGen.refl, hrel⟩
  | tail _ hstep ih =>
    obtain ⟨cm, hsteps, hrelm⟩ := ih
    obtain ⟨c₂, hstep, hrel₂⟩ := ((isRPDSBisimulation_iff M M' R).mp hR).2 _ _ _ hstep hrelm
    exact ⟨c₂, hsteps.tail hstep, hrel₂⟩

/-- Repaired Proposition 2 (`main.tex:1060-1066`): if `R` is an initial-state-preserving
bisimulation relation between a fresh `k`-RA `A` and an NFA `A'`, then for every pair `(c, c') ∈ R`,
`c ∈ L(A) ↔ c' ∈ L(A')`. -/
theorem ra_nfa_bisimulation_language_iff {k : ℕ} {Q Q' D Γ : Type*} {A : RA k Q} {A' : NFA Q' Γ}
    {R : FreshRPDSConfig k Q D → PDSConfig Q' Γ → Prop} (hR : IsRABisimulationInit A A' R)
    {c : FreshRPDSConfig k Q D} {c' : PDSConfig Q' Γ} (hrel : R c c') :
    c ∈ A.freshLanguage ↔ c' ∈ A'.language := by
  rw [A.mem_freshLanguage_iff, A'.mem_language_iff]
  constructor
  · rintro ⟨hinit, c₂, hsteps, hacc⟩
    obtain ⟨c₂', hsteps', hrel₂⟩ := hR.1.1.steps_fst hsteps hrel
    exact ⟨(hR.2 c c' hrel).mp hinit, c₂', hsteps', (hR.1.2 c₂ c₂' hrel₂).mp hacc⟩
  · rintro ⟨hinit', c₂', hsteps', hacc'⟩
    obtain ⟨c₂, hsteps, hrel₂⟩ := hR.1.1.steps_snd hsteps' hrel
    exact ⟨(hR.2 c c' hrel).mpr hinit', c₂, hsteps, (hR.1.2 c₂ c₂' hrel₂).mpr hacc'⟩

/-- Pointed RA–NFA bisimulation equivalence preserves language membership at `(c, c')`
(repaired Proposition 2, `main.tex:1060-1066`). -/
theorem RABisimEquiv.language_iff {k : ℕ} {Q Q' D Γ : Type*} {A : RA k Q} {A' : NFA Q' Γ}
    {c : FreshRPDSConfig k Q D} {c' : PDSConfig Q' Γ} (h : RABisimEquiv A A' c c') :
    c ∈ A.freshLanguage ↔ c' ∈ A'.language := by
  obtain ⟨R, hR, hrel⟩ := h
  exact ra_nfa_bisimulation_language_iff hR hrel

/-- Non-vacuity of the repaired `RABisimEquiv`: an accepting `2`-RA ID with `c.state ∈ A.init`
is not `RABisimEquiv` to an NFA ID whose state is not initial. -/
theorem raBisimEquiv_nonvacuous_counterexample :
    ∃ (A : RA 2 (Fin 2)) (A' : NFA (Fin 2) (RegEquivRel 2))
      (c : FreshRPDSConfig 2 (Fin 2) ℕ) (c' : PDSConfig (Fin 2) (RegEquivRel 2)),
      ¬ RABisimEquiv A A' c c' := by
  let θ : Assignment 2 ℕ := ![1, 2]
  let φ : RegEquivRel 2 := RegEquivRel.ofTriple θ 1 θ
  let ψ : RegAssignRel 2 := RegAssignRel.ofClassFn θ
  let A : RA 2 (Fin 2) := ⟨{0}, {(1, ψ)}, {⟨0, φ, 1⟩}⟩
  let A' : NFA (Fin 2) (RegEquivRel 2) := ⟨{1}, {1}, {⟨0, φ, 1⟩}⟩
  let c : FreshRPDSConfig 2 (Fin 2) ℕ := ⟨0, θ, [(1, θ)]⟩
  let cEnd : FreshRPDSConfig 2 (Fin 2) ℕ := ⟨1, θ, []⟩
  let c' : PDSConfig (Fin 2) (RegEquivRel 2) := ⟨0, [φ]⟩
  refine ⟨A, A', c, c', fun heq => ?_⟩
  have hmem : c ∈ A.freshLanguage := by
    rw [A.mem_freshLanguage_iff]
    have hstep : A.FreshStep c cEnd := by
      refine RPDS.FreshStep.mk (com := .pop)
        ((A.mem_baseRPDS_rules_iff _).mpr ⟨rfl, Set.mem_singleton _⟩)
        (RegEquivRel.satisfies_ofTriple θ 1 θ)
        ((frsp_iff _ _ _ _).mpr fun i => Or.inl ((memAssignment_iff _ _).mpr ⟨i, rfl⟩))
    refine ⟨Set.mem_singleton _, cEnd, Relation.ReflTransGen.single hstep,
      (A.freshAccepting_iff cEnd).mpr ⟨rfl, ψ, Set.mem_singleton _, ?_⟩⟩
    exact (RegAssignRel.satisfies_iff _ _).mpr fun i j => by
      simp [ψ, cEnd, RegAssignRel.ofClassFn_rel]
  have hnot : c' ∉ A'.language := by
    rw [A'.mem_language_iff]
    rintro ⟨hi, _⟩
    simp [A', c'] at hi
  exact hnot (heq.language_iff.mp hmem)

/-! ### Proposition 3: Bisimulation preserves runs, valuations, and LTL satisfaction -/

/-- Coherent inductive lift of an RPDS run along a bisimulation relation. -/
private noncomputable def liftRPDSRun {k : ℕ} {P P' D Γ : Type*} {M : RPDS k P} {M' : PDS P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop} (hR : IsRPDSBisimulation M M' R)
    {ρ : ωSequence (FreshRPDSConfig k P D)} (hρ : M.IsFreshRun ρ)
    {c₀' : PDSConfig P' Γ} (h₀ : R (ρ 0) c₀') :
    (n : ℕ) → { c' : PDSConfig P' Γ // R (ρ n) c' }
  | 0 => ⟨c₀', h₀⟩
  | n + 1 =>
    let prev := liftRPDSRun hR hρ h₀ n
    have hex : ∃ c', M'.Step prev.1 c' ∧ R (ρ (n + 1)) c' :=
      ((isRPDSBisimulation_iff M M' R).mp hR).1 (ρ n) (ρ (n + 1)) prev.1
        ((M.isFreshRun_iff ρ).mp hρ n) prev.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩

/-- Coherent inductive lift of a PDS run along a bisimulation relation. -/
private noncomputable def liftPDSRun {k : ℕ} {P P' D Γ : Type*} {M : RPDS k P} {M' : PDS P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop} (hR : IsRPDSBisimulation M M' R)
    {ρ' : ωSequence (PDSConfig P' Γ)} (hρ' : M'.IsRun ρ')
    {c₀ : FreshRPDSConfig k P D} (h₀ : R c₀ (ρ' 0)) :
    (n : ℕ) → { c : FreshRPDSConfig k P D // R c (ρ' n) }
  | 0 => ⟨c₀, h₀⟩
  | n + 1 =>
    let prev := liftPDSRun hR hρ' h₀ n
    have hex : ∃ c, M.FreshStep prev.1 c ∧ R c (ρ' (n + 1)) :=
      ((isRPDSBisimulation_iff M M' R).mp hR).2 prev.1 (ρ' n) (ρ' (n + 1))
        ((M'.isRun_iff ρ').mp hρ' n) prev.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩

/-- Proposition 3(i) (`main.tex:1068-1093`): every run `ρ` of `M` from `c₀` is matched by a run
`ρ'` of `M'` from `c₀'` with `Λ(ρ) = Λ'(ρ')`. -/
theorem bisimulation_exists_pds_run {k : ℕ} {P P' D Γ At : Type*}
    {M : RPDS k P} {M' : PDS P' Γ}
    {Λ : FreshRPDSConfig k P D → Set At} {Λ' : PDSConfig P' Γ → Set At}
    {c₀ : FreshRPDSConfig k P D} {c₀' : PDSConfig P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop}
    (hR : IsRPDSBisimulation M M' R) (h₀ : R c₀ c₀')
    (hΛ : ∀ c c', R c c' → Λ c = Λ' c')
    {ρ : ωSequence (FreshRPDSConfig k P D)} (hρ : M.IsFreshRun ρ) (hρ₀ : ρ 0 = c₀) :
    ∃ ρ' : ωSequence (PDSConfig P' Γ), M'.IsRun ρ' ∧ ρ' 0 = c₀' ∧ ρ.map Λ = ρ'.map Λ' := by
  have h₀' : R (ρ 0) c₀' := by rwa [hρ₀]
  let seq := liftRPDSRun hR hρ h₀'
  refine ⟨⟨fun n => (seq n).1⟩, (M'.isRun_iff _).mpr fun n => ?_, rfl, ?_⟩
  · exact (Classical.choose_spec
      (((isRPDSBisimulation_iff M M' R).mp hR).1 (ρ n) (ρ (n + 1)) (seq n).1
        ((M.isFreshRun_iff ρ).mp hρ n) (seq n).2)).1
  · apply DFunLike.ext
    intro n
    exact hΛ (ρ n) (seq n).1 (seq n).2

/-- Proposition 3(ii) (`main.tex:1068-1104`): every run `ρ'` of `M'` from `c₀'` is matched by a
run `ρ` of `M` from `c₀` with `Λ(ρ) = Λ'(ρ')`. -/
theorem bisimulation_exists_rpds_run {k : ℕ} {P P' D Γ At : Type*}
    {M : RPDS k P} {M' : PDS P' Γ}
    {Λ : FreshRPDSConfig k P D → Set At} {Λ' : PDSConfig P' Γ → Set At}
    {c₀ : FreshRPDSConfig k P D} {c₀' : PDSConfig P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop}
    (hR : IsRPDSBisimulation M M' R) (h₀ : R c₀ c₀')
    (hΛ : ∀ c c', R c c' → Λ c = Λ' c')
    {ρ' : ωSequence (PDSConfig P' Γ)} (hρ' : M'.IsRun ρ') (hρ'₀ : ρ' 0 = c₀') :
    ∃ ρ : ωSequence (FreshRPDSConfig k P D), M.IsFreshRun ρ ∧ ρ 0 = c₀ ∧ ρ.map Λ = ρ'.map Λ' := by
  have h₀' : R c₀ (ρ' 0) := by rwa [hρ'₀]
  let seq := liftPDSRun hR hρ' h₀'
  refine ⟨⟨fun n => (seq n).1⟩, (M.isFreshRun_iff _).mpr fun n => ?_, rfl, ?_⟩
  · exact (Classical.choose_spec
      (((isRPDSBisimulation_iff M M' R).mp hR).2 (seq n).1 (ρ' n) (ρ' (n + 1))
        ((M'.isRun_iff ρ').mp hρ' n) (seq n).2)).1
  · apply DFunLike.ext
    intro n
    exact hΛ (seq n).1 (ρ' n) (seq n).2

/-- Consequence of Proposition 3: bisimulation equivalence with valuation agreement preserves
LTL model checking for every LTL formula `φ`. -/
theorem bisimulation_satisfiesLTL_iff {k : ℕ} {P P' D Γ At : Type*}
    {M : RPDS k P} {M' : PDS P' Γ}
    {Λ : FreshRPDSConfig k P D → Set At} {Λ' : PDSConfig P' Γ → Set At}
    {c₀ : FreshRPDSConfig k P D} {c₀' : PDSConfig P' Γ}
    {R : FreshRPDSConfig k P D → PDSConfig P' Γ → Prop}
    (hR : IsRPDSBisimulation M M' R) (h₀ : R c₀ c₀')
    (hΛ : ∀ c c', R c c' → Λ c = Λ' c') (φ : LTLFormula At) :
    M.SatisfiesFreshLTL Λ φ c₀ ↔ M'.SatisfiesLTL Λ' φ c₀' := by
  rw [M.satisfiesFreshLTL_iff, M'.satisfiesLTL_iff]
  constructor
  · intro h ρ' hρ' hρ'₀
    obtain ⟨ρ, hρ, hρ₀, hmap⟩ := bisimulation_exists_rpds_run hR h₀ hΛ hρ' hρ'₀
    rw [← hmap]
    exact h ρ hρ hρ₀
  · intro h ρ hρ hρ₀
    obtain ⟨ρ', hρ', hρ'₀, hmap⟩ := bisimulation_exists_pds_run hR h₀ hΛ hρ hρ₀
    rw [hmap]
    exact h ρ' hρ' hρ'₀

end Papers.arxiv_2203_11826
