module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stavros Tripakis, Karen Rudie,
   "Decentralized Observation of Discrete-Event Systems: At Least One Can Tell",
   arXiv:2108.04523, https://arxiv.org/abs/2108.04523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Defs

import Mathlib.Data.List.Basic

/-!
# Decentralized Observation of Discrete-Event Systems: Core Definitions

Core definitions for Stavros Tripakis and Karen Rudie,
*Decentralized Observation of Discrete-Event Systems: At Least One Can Tell* (`arXiv:2108.04523`),
covering Sections 2, 3, and 4.2 (`main.tex`):

## Main definitions

- `proj`, `projLang`, `invProjLang`: natural projection `P_S : α* → S*` onto a subalphabet
  `S ⊆ α`, together with image `P_S(L)` and inverse projection `P_S⁻¹(M)` (Section 2.1).
- `JointlyObservable`, `JOCondition`: joint observability (Definition 1, `main.tex:85-97`) and
  its relational characterization (Equation 1, `main.tex:110-112`).
- `CanTell`, `OCT`: the *at least one can tell* condition (Definition 2, `def_oct`,
  `main.tex:136-153`).
- `ObsOutcome`, `SatisfiesALTOCT`, `ALTOCT`, `canonicalObserver`: the functional decentralized
  characterization ALTOCT (Definition 3, `def_altoct`, `main.tex:239-260`) and the canonical
  local observer function (Equation 7, `eq_functions_aloct`, `main.tex:322-331`).
- `DESOCT`: the discrete-event systems formulation of OCT (Definition 4, `def_decentobs`,
  `main.tex:398-413`).
- `LANGOCT`: the language-inclusion formulation of OCT (Definition 5, `def_langOCT`,
  `main.tex:490-501`).
- `FiniteStateObserver`: finite-state local observer modeled via `TauCeti.DFAO`
  (Section 4.2, `main.tex:594-600`).
-/

public section

namespace TauCeti

/-- Deterministic finite automaton with output (`DFAO`). -/
structure DFAO (α : Type*) (Q : Type*) (γ : Type*) where
  step : Q → α → Q
  start : Q
  output : Q → γ

namespace DFAO

def evalFrom {α : Type*} {Q : Type*} {γ : Type*}
    (M : DFAO α Q γ) (s : Q) : List α → Q
  | [] => s
  | a :: w => M.evalFrom (M.step s a) w

@[simp]
theorem evalFrom_nil {α : Type*} {Q : Type*} {γ : Type*}
    (M : DFAO α Q γ) (s : Q) : M.evalFrom s [] = s := by rfl

@[simp]
theorem evalFrom_cons {α : Type*} {Q : Type*} {γ : Type*}
    (M : DFAO α Q γ) (s : Q) (a : α) (w : List α) :
    M.evalFrom s (a :: w) = M.evalFrom (M.step s a) w := by rfl

def eval {α : Type*} {Q : Type*} {γ : Type*}
    (M : DFAO α Q γ) (w : List α) : Q :=
  M.evalFrom M.start w

theorem eval_eq_evalFrom {α : Type*} {Q : Type*} {γ : Type*}
    (M : DFAO α Q γ) (w : List α) :
    M.eval w = M.evalFrom M.start w := by rfl

def prod {α : Type*} {Q₁ : Type*} {Q₂ : Type*} {γ₁ : Type*} {γ₂ : Type*}
    (M₁ : DFAO α Q₁ γ₁) (M₂ : DFAO α Q₂ γ₂) : DFAO α (Q₁ × Q₂) (γ₁ × γ₂) where
  step q a := (M₁.step q.1 a, M₂.step q.2 a)
  start := (M₁.start, M₂.start)
  output q := (M₁.output q.1, M₂.output q.2)

@[simp]
theorem prod_output {α : Type*} {Q₁ : Type*} {Q₂ : Type*} {γ₁ : Type*} {γ₂ : Type*}
    (M₁ : DFAO α Q₁ γ₁) (M₂ : DFAO α Q₂ γ₂) (q : Q₁ × Q₂) :
    (M₁.prod M₂).output q = (M₁.output q.1, M₂.output q.2) := by rfl

theorem evalFrom_prod {α : Type*} {Q₁ : Type*} {Q₂ : Type*} {γ₁ : Type*} {γ₂ : Type*}
    (M₁ : DFAO α Q₁ γ₁) (M₂ : DFAO α Q₂ γ₂) (q₁ : Q₁) (q₂ : Q₂) (w : List α) :
    (M₁.prod M₂).evalFrom (q₁, q₂) w = (M₁.evalFrom q₁ w, M₂.evalFrom q₂ w) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a w ih => exact ih (M₁.step q₁ a) (M₂.step q₂ a)

@[simp]
theorem eval_prod {α : Type*} {Q₁ : Type*} {Q₂ : Type*} {γ₁ : Type*} {γ₂ : Type*}
    (M₁ : DFAO α Q₁ γ₁) (M₂ : DFAO α Q₂ γ₂) (w : List α) :
    (M₁.prod M₂).eval w = (M₁.eval w, M₂.eval w) :=
  evalFrom_prod M₁ M₂ M₁.start M₂.start w

def mapOutput {α : Type*} {Q : Type*} {γ : Type*} {γ' : Type*}
    (M : DFAO α Q γ) (f : γ → γ') : DFAO α Q γ' where
  step := M.step
  start := M.start
  output q := f (M.output q)

@[simp]
theorem mapOutput_output {α : Type*} {Q : Type*} {γ : Type*} {γ' : Type*}
    (M : DFAO α Q γ) (f : γ → γ') (q : Q) :
    (M.mapOutput f).output q = f (M.output q) := by rfl

theorem evalFrom_mapOutput {α : Type*} {Q : Type*} {γ : Type*} {γ' : Type*}
    (M : DFAO α Q γ) (f : γ → γ') (s : Q) (w : List α) :
    (M.mapOutput f).evalFrom s w = M.evalFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a)

@[simp]
theorem eval_mapOutput {α : Type*} {Q : Type*} {γ : Type*} {γ' : Type*}
    (M : DFAO α Q γ) (f : γ → γ') (w : List α) :
    (M.mapOutput f).eval w = M.eval w :=
  evalFrom_mapOutput M f M.start w

end DFAO

end TauCeti

namespace Papers.arxiv_2108_04523

universe u v

variable {α : Type u}

/-! ### Natural Projection and Inverse Projection (Section 2.1) -/

/-- Natural projection homomorphism `P_S : α* → S*` onto a subalphabet `S ⊆ α`, removing all
letters not in `S` (Section 2.1, `main.tex:55-56`). -/
noncomputable def proj (S : Set α) : Language.Hom α S :=
  Language.Hom.lift fun a ↦ by
    classical
    exact if h : a ∈ S then [⟨a, h⟩] else []

theorem proj_nil (S : Set α) : proj S [] = [] :=
  (proj S).map_nil

theorem proj_append (S : Set α) (u w : List α) : proj S (u ++ w) = proj S u ++ proj S w :=
  (proj S).map_append u w

theorem proj_cons_of_mem {S : Set α} {a : α} (ha : a ∈ S) (w : List α) :
    proj S (a :: w) = ⟨a, ha⟩ :: proj S w := by
  classical
  have hFlat : ∀ l : List α, proj S l =
      l.flatMap (fun x ↦ if h : x ∈ S then [⟨x, h⟩] else []) := fun l ↦
    congrFun (Language.Hom.lift_eq_flatMap _) l
  rw [hFlat, hFlat, List.flatMap_cons]
  simp only [ha, ↓reduceDIte, List.singleton_append]

theorem proj_cons_of_notMem {S : Set α} {a : α} (ha : a ∉ S) (w : List α) :
    proj S (a :: w) = proj S w := by
  classical
  have hFlat : ∀ l : List α, proj S l =
      l.flatMap (fun x ↦ if h : x ∈ S then [⟨x, h⟩] else []) := fun l ↦
    congrFun (Language.Hom.lift_eq_flatMap _) l
  rw [hFlat, hFlat, List.flatMap_cons]
  simp only [ha, ↓reduceDIte, List.nil_append]

theorem proj_singleton_of_mem {S : Set α} {a : α} (ha : a ∈ S) :
    proj S [a] = [⟨a, ha⟩] := by
  rw [proj_cons_of_mem ha, proj_nil]

theorem proj_singleton_of_notMem {S : Set α} {a : α} (ha : a ∉ S) :
    proj S [a] = [] := by
  rw [proj_cons_of_notMem ha, proj_nil]

/-- Image of a language under natural projection: `P_S(L) = {P_S(ρ) | ρ ∈ L}`
(Section 2.1, `main.tex:73-74`). -/
noncomputable def projLang (S : Set α) (L : Language α) : Language S :=
  Language.image (proj S) L

theorem mem_projLang_iff {S : Set α} {L : Language α} {σ : List S} :
    σ ∈ projLang S L ↔ ∃ ρ ∈ L, proj S ρ = σ :=
  Iff.rfl

/-- Inverse projection of a language: `P_S⁻¹(M) = {ρ | P_S(ρ) ∈ M}`
(Section 2.1, `main.tex:76`). -/
noncomputable def invProjLang (S : Set α) (M : Language S) : Language α :=
  Language.preimage (proj S) M

@[simp]
theorem mem_invProjLang_iff {S : Set α} {M : Language S} {ρ : List α} :
    ρ ∈ invProjLang S M ↔ proj S ρ ∈ M :=
  Iff.rfl

theorem mem_invProjLang_projLang_iff {S : Set α} {L : Language α} {ρ : List α} :
    ρ ∈ invProjLang S (projLang S L) ↔ ∃ ρ' ∈ L, proj S ρ' = proj S ρ :=
  Iff.rfl

/-! ### Joint Observability (Section 2.2, Definition 1 & Theorem 1) -/

/-- Joint observability (Definition 1, `main.tex:85-97`): there exists a total centralized
decision function `f : Σ₁* × ⋯ × Σₙ* → {0, 1}` deciding `ρ ∈ K` for every `ρ ∈ L` solely
from the projections `(P₁(ρ), …, Pₙ(ρ))`. -/
def JointlyObservable {n : ℕ} (obs : Fin n → Set α) (K L : Language α) : Prop :=
  ∃ f : ((i : Fin n) → List (obs i)) → Fin 2,
    ∀ ρ ∈ L, (ρ ∈ K ↔ f (fun i ↦ proj (obs i) ρ) = 1)

theorem jointlyObservable_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    JointlyObservable obs K L ↔
      ∃ f : ((i : Fin n) → List (obs i)) → Fin 2,
        ∀ ρ ∈ L, (ρ ∈ K ↔ f (fun i ↦ proj (obs i) ρ) = 1) :=
  Iff.rfl

/-- Relational condition `JO` (Equation 1, `eq_JO`, `main.tex:110-112`): no good string `ρ ∈ K`
and bad string `ρ' ∈ L \ K` (with `ρ, ρ' ∈ L`) look identical to all `n` agents. -/
def JOCondition {n : ℕ} (obs : Fin n → Set α) (K L : Language α) : Prop :=
  ¬ ∃ ρ ∈ L, ∃ ρ' ∈ L, ρ ∈ K ∧ ρ' ∈ L \ K ∧ ∀ i : Fin n, proj (obs i) ρ = proj (obs i) ρ'

theorem joCondition_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    JOCondition obs K L ↔
      ¬ ∃ ρ ∈ L, ∃ ρ' ∈ L, ρ ∈ K ∧ ρ' ∈ L \ K ∧
        ∀ i : Fin n, proj (obs i) ρ = proj (obs i) ρ' :=
  Iff.rfl

/-! ### At Least One Can Tell (Section 3.1, Definition 2) -/

/-- Agent `i` can tell whether `ρ` is in `K` or in `L \ K` (`eqnoctgood` and `eqnoctbad`,
`main.tex:148-152`). -/
def CanTell {n : ℕ} (obs : Fin n → Set α) (K L : Language α) (i : Fin n) (ρ : List α) : Prop :=
  (ρ ∈ K → ¬ ∃ ρ' ∈ L \ K, proj (obs i) ρ = proj (obs i) ρ') ∧
  (ρ ∈ L \ K → ¬ ∃ ρ' ∈ K, proj (obs i) ρ = proj (obs i) ρ')

theorem canTell_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) (i : Fin n) (ρ : List α) :
    CanTell obs K L i ρ ↔
      (ρ ∈ K → ¬ ∃ ρ' ∈ L \ K, proj (obs i) ρ = proj (obs i) ρ') ∧
      (ρ ∈ L \ K → ¬ ∃ ρ' ∈ K, proj (obs i) ρ = proj (obs i) ρ') :=
  Iff.rfl

/-- The *at least one can tell* (OCT) condition (Definition 2, `def_oct`, `main.tex:136-153`):
for every plant behavior `ρ ∈ L`, at least one agent `i ∈ {1, …, n}` can tell whether `ρ ∈ K`
or `ρ ∈ L \ K`. -/
def OCT {n : ℕ} (obs : Fin n → Set α) (K L : Language α) : Prop :=
  ∀ ρ ∈ L, ∃ i : Fin n, CanTell obs K L i ρ

theorem oct_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    OCT obs K L ↔ ∀ ρ ∈ L, ∃ i : Fin n, CanTell obs K L i ρ :=
  Iff.rfl

/-! ### Functional Characterization ALTOCT (Section 3.4, Definition 3) -/

/-- The three decentralized observation outcomes `{Y, N, U}` (Definition 3, `main.tex:241-263`):
`Y` ("known in `K`"), `N` ("known in `L \ K`"), and `U` ("unknown"). -/
inductive ObsOutcome : Type
  | Y
  | N
  | U
  deriving DecidableEq, Repr

/-- A family of local observer functions `f_i : Σ_i* → {Y, N, U}` satisfies Condition (4)
(`eq_atleastonecantell`, `main.tex:242-259`): at least one observer decides every `ρ ∈ L`, and
no observer ever lies. -/
def SatisfiesALTOCT {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (f : (i : Fin n) → List (obs i) → ObsOutcome) : Prop :=
  (∀ ρ ∈ L, ∃ i : Fin n,
    (ρ ∈ K → f i (proj (obs i) ρ) = .Y) ∧
    (ρ ∈ L \ K → f i (proj (obs i) ρ) = .N)) ∧
  (∀ ρ ∈ L, ∀ i : Fin n,
    (f i (proj (obs i) ρ) = .Y → ρ ∈ K) ∧
    (f i (proj (obs i) ρ) = .N → ρ ∈ L \ K))

theorem satisfiesALTOCT_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (f : (i : Fin n) → List (obs i) → ObsOutcome) :
    SatisfiesALTOCT obs K L f ↔
      (∀ ρ ∈ L, ∃ i : Fin n,
        (ρ ∈ K → f i (proj (obs i) ρ) = .Y) ∧
        (ρ ∈ L \ K → f i (proj (obs i) ρ) = .N)) ∧
      (∀ ρ ∈ L, ∀ i : Fin n,
        (f i (proj (obs i) ρ) = .Y → ρ ∈ K) ∧
        (f i (proj (obs i) ρ) = .N → ρ ∈ L \ K)) :=
  Iff.rfl

/-- Alternative OCT condition `ALTOCT` (Definition 3, `def_altoct`, `main.tex:239-260`):
existence of local observer functions satisfying `SatisfiesALTOCT`. -/
def ALTOCT {n : ℕ} (obs : Fin n → Set α) (K L : Language α) : Prop :=
  ∃ f : (i : Fin n) → List (obs i) → ObsOutcome, SatisfiesALTOCT obs K L f

theorem altoct_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    ALTOCT obs K L ↔ ∃ f : (i : Fin n) → List (obs i) → ObsOutcome, SatisfiesALTOCT obs K L f :=
  Iff.rfl

/-- Canonical local observer function `f_i : Σ_i* → {Y, N, U}` from Equation (7)
(`eq_functions_aloct`, `main.tex:322-331`). -/
noncomputable def canonicalObserver {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (i : Fin n) (σ : List (obs i)) : ObsOutcome := by
  classical
  exact
    if (∃ ρ ∈ K, proj (obs i) ρ = σ) ∧ (∀ ρ' ∈ L \ K, proj (obs i) ρ' ≠ σ) then .Y
    else if (∃ ρ ∈ L \ K, proj (obs i) ρ = σ) ∧ (∀ ρ' ∈ K, proj (obs i) ρ' ≠ σ) then .N
    else .U

theorem canonicalObserver_eq_Y_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (i : Fin n) (σ : List (obs i)) :
    canonicalObserver obs K L i σ = .Y ↔
      σ ∈ projLang (obs i) K ∧ σ ∉ projLang (obs i) (L \ K) := by
  classical
  unfold canonicalObserver
  simp only [mem_projLang_iff, not_exists, not_and]
  split_ifs with hY hN
  · exact ⟨fun _ ↦ hY, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h hY⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h hY⟩

theorem canonicalObserver_eq_N_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (i : Fin n) (σ : List (obs i)) :
    canonicalObserver obs K L i σ = .N ↔
      σ ∈ projLang (obs i) (L \ K) ∧ σ ∉ projLang (obs i) K := by
  classical
  unfold canonicalObserver
  simp only [mem_projLang_iff, not_exists, not_and]
  split_ifs with hY hN
  · constructor
    · intro h; cases h
    · rintro ⟨⟨ρ, hρ, hP⟩, _⟩
      exact absurd hP (hY.2 ρ hρ)
  · exact ⟨fun _ ↦ hN, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h hN⟩

theorem canonicalObserver_eq_U_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α)
    (i : Fin n) (σ : List (obs i)) :
    canonicalObserver obs K L i σ = .U ↔
      (σ ∈ projLang (obs i) K ↔ σ ∈ projLang (obs i) (L \ K)) := by
  classical
  have hY := canonicalObserver_eq_Y_iff obs K L i σ
  have hN := canonicalObserver_eq_N_iff obs K L i σ
  cases hval : canonicalObserver obs K L i σ with
  | Y =>
    have ⟨h1, h2⟩ := hY.mp hval
    simp [h1, h2]
  | N =>
    have ⟨h1, h2⟩ := hN.mp hval
    simp [h1, h2]
  | U =>
    have hnotY : ¬ (σ ∈ projLang (obs i) K ∧ σ ∉ projLang (obs i) (L \ K)) := by
      intro h; exact absurd (hY.mpr h) (by simp [hval])
    have hnotN : ¬ (σ ∈ projLang (obs i) (L \ K) ∧ σ ∉ projLang (obs i) K) := by
      intro h; exact absurd (hN.mpr h) (by simp [hval])
    refine ⟨fun _ ↦ ⟨fun hK ↦ ?_, fun hLK ↦ ?_⟩, fun _ ↦ rfl⟩
    · by_contra hLK
      exact hnotY ⟨hK, hLK⟩
    · by_contra hK
      exact hnotN ⟨hLK, hK⟩

/-! ### DES and Language Formulations of OCT (Section 3.5, Definitions 4 & 5) -/

/-- Discrete-event systems OCT condition `DESOCT` (Definition 4, `def_decentobs`,
`main.tex:398-413`). -/
def DESOCT {n : ℕ} (obs : Fin n → Set α) (K L : Language α) : Prop :=
  ∀ (s : List α) (t : Fin n → List α),
    (∀ i : Fin n, proj (obs i) s = proj (obs i) (t i)) →
      (((∀ i : Fin n, t i ∈ K) ∧ s ∈ L → s ∈ K) ∧
       ((∀ i : Fin n, t i ∈ L \ K) ∧ s ∈ L → s ∉ K))

theorem desoct_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    DESOCT obs K L ↔
      ∀ (s : List α) (t : Fin n → List α),
        (∀ i : Fin n, proj (obs i) s = proj (obs i) (t i)) →
          (((∀ i : Fin n, t i ∈ K) ∧ s ∈ L → s ∈ K) ∧
           ((∀ i : Fin n, t i ∈ L \ K) ∧ s ∈ L → s ∉ K)) :=
  Iff.rfl

/-- Language OCT condition `LANGOCT` (Definition 5, `def_langOCT`, `main.tex:490-501`):
intersection of inverse projections of projected `K` (resp. `L \ K`) with `L` is contained
in `K` (resp. `L \ K`). -/
def LANGOCT {n : ℕ} (obs : Fin n → Set α) (K L : Language α) : Prop :=
  ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) K)) ∩ L ⊆ K) ∧
  ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) (L \ K))) ∩ L ⊆ L \ K)

theorem langoct_iff {n : ℕ} (obs : Fin n → Set α) (K L : Language α) :
    LANGOCT obs K L ↔
      ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) K)) ∩ L ⊆ K) ∧
      ((⋂ i : Fin n, invProjLang (obs i) (projLang (obs i) (L \ K))) ∩ L ⊆ L \ K) :=
  Iff.rfl

/-! ### Finite-State Local Observers (Section 4.2) -/

/-- A finite-state observer for agent `i` (Section 4.2, `main.tex:594-600`): a finite-state
deterministic automaton with output (`TauCeti.DFAO`) over subalphabet `obs i` whose states
are labeled by `ObsOutcome` (`{Y, N, U}`). -/
structure FiniteStateObserver {n : ℕ} (obs : Fin n → Set α) (i : Fin n) where
  /-- Finite state set of the observer automaton. -/
  State : Type v
  /-- Finiteness of the state set. -/
  fintypeState : Fintype State
  /-- The underlying deterministic finite automaton with output in `{Y, N, U}`. -/
  automaton : TauCeti.DFAO (obs i) State ObsOutcome

/-- The observation function `Σ_i* → {Y, N, U}` realized by a finite-state observer: the label
of the unique state reached after reading `σ` (Section 4.2, `main.tex:597-600`). -/
def FiniteStateObserver.observe {n : ℕ} {obs : Fin n → Set α} {i : Fin n}
    (O : FiniteStateObserver.{u, v} obs i) (σ : List (obs i)) : ObsOutcome :=
  O.automaton.output (O.automaton.eval σ)

theorem FiniteStateObserver.observe_eq {n : ℕ} {obs : Fin n → Set α} {i : Fin n}
    (O : FiniteStateObserver.{u, v} obs i) (σ : List (obs i)) :
    O.observe σ = O.automaton.output (O.automaton.eval σ) := by
  rfl

end Papers.arxiv_2108_04523
