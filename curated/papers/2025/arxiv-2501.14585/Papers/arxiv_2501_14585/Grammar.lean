module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis,
   "Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation
   Reduction", arXiv:2501.14585v1, https://arxiv.org/abs/2501.14585. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi

/-!
# Compositional Expression Grammars and Interpretation Reduction

This module formalizes sorted compositional expression grammars, interpretation equivalence,
annotated non-terminal caches (`V`), bottom-up grammar saturation, and the completeness
subsumption property `L(G) ⊆_𝒜 L(V)` (Corollary 1 / `cor:mod-interp-equiv` of
`arXiv:2501.14585v1`, Section 5).

## Main definitions

- `Expr`: sorted compositional syntax trees built from operators `Op`.
- `Production` and `ExprGrammar`: sorted compositional grammars with start symbol `none`.
- `ExprGrammar.Generated` and `ExprGrammar.language`: expressions generated from a non-terminal.
- `ExprGrammar.InterpEquiv` and `ExprGrammar.SubsetModInterp`: equivalence and set subsumption
  modulo a set of interpretations `𝒜`.
- `AnnotatedCache`, `AnnotatedCache.Valid`, `AnnotatedCache.IsSaturated`,
  `AnnotatedCache.insert`, and `AnnotatedCache.extend`: the partial cache `V` mapping
  annotated non-terminals `⟨q, c⟩` to representative expressions.

## Main results

- `AnnotatedCache.language_subsetModInterp`: for any valid saturated cache `V`,
  `L(G) ⊆_𝒜 L(V)`.
- `AnnotatedCache.exists_interpEquiv_mem_inter_of_mem_sdiff`: Corollary 1
  (`cor:mod-interp-equiv`, `main.tex:1004-1008`).
- `AnnotatedCache.valid_extend`: extending interpretation vectors in `V` when new
  interpretations are added preserves cache validity.
-/

public section

namespace Papers.arxiv_2501_14585

universe u v w r t

/-- A sorted syntax tree built from compositional operators `Op`. -/
inductive Expr {Srt : Type u}
    (Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v) : Srt → Type (max u v) where
  /-- Apply an `n`-ary operator to well-sorted argument subexpressions. -/
  | app {n : ℕ} {argSrts : Fin n → Srt} {resSrt : Srt}
      (op : Op n argSrts resSrt)
      (args : (i : Fin n) → Expr Op (argSrts i)) :
      Expr Op resSrt

/-- Evaluate a sorted syntax tree under an interpretation `α` using compositional
operator semantics `sem`. -/
@[expose]
def Expr.eval {Srt : Type u} {Val : Srt → Type w} {Interp : Type r}
    {Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v}
    (sem : ∀ {n argSrts resSrt}, Op n argSrts resSrt →
      ((i : Fin n) → Val (argSrts i)) → Interp → Val resSrt) :
    ∀ {τ : Srt}, Expr Op τ → Interp → Val τ
  | _, .app op args, α => sem op (fun i ↦ Expr.eval sem (args i) α) α

/-- Evaluating an operator application reduces compositionally to evaluating its arguments. -/
@[simp]
theorem Expr.eval_app {Srt : Type u} {Val : Srt → Type w} {Interp : Type r}
    {Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v}
    (sem : ∀ {n argSrts resSrt}, Op n argSrts resSrt →
      ((i : Fin n) → Val (argSrts i)) → Interp → Val resSrt)
    {n : ℕ} {argSrts : Fin n → Srt} {resSrt : Srt}
    (op : Op n argSrts resSrt)
    (args : (i : Fin n) → Expr Op (argSrts i)) (α : Interp) :
    Expr.eval sem (.app op args) α = sem op (fun i ↦ Expr.eval sem (args i) α) α := rfl

/-- A production rule `lhs → op(rhs 0, ..., rhs (arity - 1))` of a sorted expression grammar. -/
structure Production {Srt : Type u} (NT : Type t) (sortOf : NT → Srt)
    (Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v) where
  /-- Left-hand side non-terminal. -/
  lhs : NT
  /-- Number of child non-terminals. -/
  arity : ℕ
  /-- Right-hand side child non-terminals. -/
  rhs : Fin arity → NT
  /-- Operator combining child values into a value of `lhs`'s sort. -/
  op : Op arity (fun i ↦ sortOf (rhs i)) (sortOf lhs)

/-- Srt function for non-terminals `Option AuxNT`, assigning `targetSrt` to the start
non-terminal `none` and `auxSrt q` to auxiliary non-terminal `some q`. -/
@[expose]
def grammarSrt {Srt : Type u} {AuxNT : Type t}
    (targetSrt : Srt) (auxSrt : AuxNT → Srt) : Option AuxNT → Srt
  | none => targetSrt
  | some q => auxSrt q

/-- A sorted compositional expression grammar generating expressions of sort `targetSrt`.
The start non-terminal is `none : Option AuxNT`, whose sort is definitionally `targetSrt`. -/
structure ExprGrammar (Interp : Type r) {Srt : Type u} (Val : Srt → Type w)
    (Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v) (targetSrt : Srt) where
  /-- Auxiliary non-terminal symbols (in addition to the start symbol `none`). -/
  AuxNT : Type t
  /-- Srt assigned to each auxiliary non-terminal. -/
  auxSrt : AuxNT → Srt
  /-- Production rules of the grammar. -/
  prods : Set (Production (Option AuxNT) (grammarSrt targetSrt auxSrt) Op)
  /-- Compositional semantics of the operators. -/
  sem : ∀ {n argSrts resSrt}, Op n argSrts resSrt →
    ((i : Fin n) → Val (argSrts i)) → Interp → Val resSrt

namespace ExprGrammar

variable {Interp : Type r} {Srt : Type u} {Val : Srt → Type w}
variable {Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v} {targetSrt : Srt}

/-- Non-terminal type of `G`: `none` is the start symbol and `some q` are auxiliary symbols. -/
abbrev NT (G : ExprGrammar Interp Val Op targetSrt) : Type t := Option G.AuxNT

/-- Start non-terminal symbol of `G`. -/
abbrev start (G : ExprGrammar Interp Val Op targetSrt) : G.NT := none

/-- Sort of each non-terminal of `G`. For `G.start`, this is definitionally `targetSrt`. -/
abbrev sortOf (G : ExprGrammar Interp Val Op targetSrt) : G.NT → Srt :=
  grammarSrt targetSrt G.auxSrt

/-- Evaluate an expression under interpretation `α` using `G`'s semantics. -/
@[expose]
def eval (G : ExprGrammar Interp Val Op targetSrt) {τ : Srt}
    (e : Expr Op τ) (α : Interp) : Val τ :=
  Expr.eval G.sem e α

/-- Evaluating an application in `G` is compositional in its arguments. -/
@[simp]
theorem eval_app (G : ExprGrammar Interp Val Op targetSrt)
    {n : ℕ} {argSrts : Fin n → Srt} {resSrt : Srt}
    (op : Op n argSrts resSrt)
    (args : (i : Fin n) → Expr Op (argSrts i)) (α : Interp) :
    G.eval (.app op args) α = G.sem op (fun i ↦ G.eval (args i) α) α := rfl

/-- Vector of values obtained by evaluating `e` on every interpretation in the list `𝒜`. -/
@[expose]
def evalVec (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) {τ : Srt}
    (e : Expr Op τ) : Fin 𝒜.length → Val τ :=
  fun i ↦ G.eval e (𝒜.get i)

/-- Entry `i` of `G.evalVec 𝒜 e` is `G.eval e (𝒜.get i)`. -/
@[simp]
theorem evalVec_apply (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) {τ : Srt}
    (e : Expr Op τ) (i : Fin 𝒜.length) :
    G.evalVec 𝒜 e i = G.eval e (𝒜.get i) := rfl

/-- `G.Generated q e` holds when expression `e` is derivable from non-terminal `q` in `G`. -/
inductive Generated (G : ExprGrammar Interp Val Op targetSrt) :
    (q : G.NT) → Expr Op (G.sortOf q) → Prop where
  /-- Apply a production rule `p ∈ G.prods` to derivations of its right-hand side symbols. -/
  | rule {p : Production G.NT G.sortOf Op} (hp : p ∈ G.prods)
      (args : (i : Fin p.arity) → Expr Op (G.sortOf (p.rhs i)))
      (hargs : ∀ i, Generated G (p.rhs i) (args i)) :
      Generated G p.lhs (.app p.op args)

/-- The language `L(G)` of expressions generated from the start non-terminal of `G`. -/
def language (G : ExprGrammar Interp Val Op targetSrt) : Set (Expr Op targetSrt) :=
  { e | G.Generated G.start e }

/-- Membership in `G.language` is derivability from `G.start`. -/
theorem mem_language_iff (G : ExprGrammar Interp Val Op targetSrt) (e : Expr Op targetSrt) :
    e ∈ G.language ↔ G.Generated G.start e := by rfl

/-- Two expressions are interpretation equivalent with respect to a set of interpretations `𝒜`
if they evaluate to the same value under every `α ∈ 𝒜` (Section 5, `main.tex:889-892`). -/
def InterpEquiv (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : Set Interp) {τ : Srt}
    (e₁ e₂ : Expr Op τ) : Prop :=
  ∀ α ∈ 𝒜, G.eval e₁ α = G.eval e₂ α

/-- Pointwise characterization of interpretation equivalence. -/
theorem interpEquiv_iff (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : Set Interp) {τ : Srt}
    (e₁ e₂ : Expr Op τ) :
    G.InterpEquiv 𝒜 e₁ e₂ ↔ ∀ α ∈ 𝒜, G.eval e₁ α = G.eval e₂ α := by rfl

/-- Interpretation equivalence is reflexive. -/
theorem interpEquiv_refl (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : Set Interp) {τ : Srt}
    (e : Expr Op τ) : G.InterpEquiv 𝒜 e e := by
  simp [G.interpEquiv_iff]

/-- Interpretation equivalence is symmetric. -/
theorem interpEquiv_symm (G : ExprGrammar Interp Val Op targetSrt) {𝒜 : Set Interp} {τ : Srt}
    {e₁ e₂ : Expr Op τ} (h : G.InterpEquiv 𝒜 e₁ e₂) : G.InterpEquiv 𝒜 e₂ e₁ := by
  rw [G.interpEquiv_iff] at h ⊢
  exact fun α hα ↦ (h α hα).symm

/-- Interpretation equivalence is transitive. -/
theorem interpEquiv_trans (G : ExprGrammar Interp Val Op targetSrt) {𝒜 : Set Interp} {τ : Srt}
    {e₁ e₂ e₃ : Expr Op τ} (h₁₂ : G.InterpEquiv 𝒜 e₁ e₂) (h₂₃ : G.InterpEquiv 𝒜 e₂ e₃) :
    G.InterpEquiv 𝒜 e₁ e₃ := by
  rw [G.interpEquiv_iff] at h₁₂ h₂₃ ⊢
  exact fun α hα ↦ (h₁₂ α hα).trans (h₂₃ α hα)

/-- Interpretation equivalence is antitone in the set of interpretations. -/
theorem interpEquiv_mono (G : ExprGrammar Interp Val Op targetSrt) {𝒜₁ 𝒜₂ : Set Interp}
    (hsub : 𝒜₁ ⊆ 𝒜₂) {τ : Srt} {e₁ e₂ : Expr Op τ} (h : G.InterpEquiv 𝒜₂ e₁ e₂) :
    G.InterpEquiv 𝒜₁ e₁ e₂ := by
  rw [G.interpEquiv_iff] at h ⊢
  exact fun α hα ↦ h α (hsub hα)

/-- Compositionality: applying an operator to interpretation-equivalent arguments yields
interpretation-equivalent expressions. -/
theorem interpEquiv_app (G : ExprGrammar Interp Val Op targetSrt) {𝒜 : Set Interp}
    {n : ℕ} {argSrts : Fin n → Srt} {resSrt : Srt}
    (op : Op n argSrts resSrt)
    {args₁ args₂ : (i : Fin n) → Expr Op (argSrts i)}
    (hargs : ∀ i, G.InterpEquiv 𝒜 (args₁ i) (args₂ i)) :
    G.InterpEquiv 𝒜 (.app op args₁) (.app op args₂) := by
  rw [G.interpEquiv_iff]
  intro α hα
  simp only [eval_app]
  congr 1
  funext i
  exact hargs i α hα

/-- Equal evaluation vectors over a list `𝒜` coincide with interpretation equivalence on the
elements of `𝒜`. -/
theorem evalVec_eq_iff_interpEquiv (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp)
    {τ : Srt} (e₁ e₂ : Expr Op τ) :
    G.evalVec 𝒜 e₁ = G.evalVec 𝒜 e₂ ↔ G.InterpEquiv {α | α ∈ 𝒜} e₁ e₂ := by
  constructor
  · intro h α hα
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hα
    exact congrFun h i
  · intro h
    funext i
    exact h (𝒜.get i) (List.get_mem 𝒜 i)

/-- Compositionality stated directly for evaluation vectors. -/
theorem evalVec_app_congr (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp)
    {n : ℕ} {argSrts : Fin n → Srt} {resSrt : Srt}
    (op : Op n argSrts resSrt)
    {args₁ args₂ : (i : Fin n) → Expr Op (argSrts i)}
    (hargs : ∀ i, G.evalVec 𝒜 (args₁ i) = G.evalVec 𝒜 (args₂ i)) :
    G.evalVec 𝒜 (.app op args₁) = G.evalVec 𝒜 (.app op args₂) := by
  rw [evalVec_eq_iff_interpEquiv]
  apply interpEquiv_app
  intro i
  exact (evalVec_eq_iff_interpEquiv G 𝒜 (args₁ i) (args₂ i)).mp (hargs i)

/-- Set `E₁` is a subset of `E₂` modulo interpretation equivalence under `𝒜`
(`E₁ ⊆_𝒜 E₂`, `main.tex:980-983`). -/
def SubsetModInterp (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : Set Interp) {τ : Srt}
    (E₁ E₂ : Set (Expr Op τ)) : Prop :=
  ∀ e₁ ∈ E₁, ∃ e₂ ∈ E₂, G.InterpEquiv 𝒜 e₁ e₂

/-- The equivalence class `⟦q, c⟧_{G, 𝒜}` labeled by annotated non-terminal `⟨q, c⟩`
(`main.tex:905-908`). -/
def equivClass (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp)
    (q : G.NT) (c : Fin 𝒜.length → Val (G.sortOf q)) : Set (Expr Op (G.sortOf q)) :=
  { e | G.Generated q e ∧ G.evalVec 𝒜 e = c }

/-- Membership in `G.equivClass 𝒜 q c`. -/
theorem mem_equivClass_iff (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp)
    (q : G.NT) (c : Fin 𝒜.length → Val (G.sortOf q)) (e : Expr Op (G.sortOf q)) :
    e ∈ G.equivClass 𝒜 q c ↔ G.Generated q e ∧ G.evalVec 𝒜 e = c := by rfl

/-- An expression generated by `q` lies in the equivalence class of its own evaluation vector. -/
theorem mem_equivClass_self (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp)
    {q : G.NT} {e : Expr Op (G.sortOf q)} (h : G.Generated q e) :
    e ∈ G.equivClass 𝒜 q (G.evalVec 𝒜 e) :=
  ⟨h, rfl⟩

/-- Annotated non-terminals `(q, c)` that have at least one derivation in `G` under `𝒜`. -/
def reachableAnnotated (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) :
    Set ((q : G.NT) × (Fin 𝒜.length → Val (G.sortOf q))) :=
  { p | ∃ e, e ∈ G.equivClass 𝒜 p.1 p.2 }

/-- Evaluation vectors at the start non-terminal realized by expressions in `L(G)`. -/
def reachableStartVecs (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) :
    Set (Fin 𝒜.length → Val targetSrt) :=
  { c | ∃ e ∈ G.language, G.evalVec 𝒜 e = c }

/-- Membership in `G.reachableStartVecs 𝒜`. -/
theorem mem_reachableStartVecs_iff (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp)
    (c : Fin 𝒜.length → Val targetSrt) :
    c ∈ G.reachableStartVecs 𝒜 ↔ ∃ e ∈ G.language, G.evalVec 𝒜 e = c := by rfl

/-- Finiteness hypothesis of Theorem 5 (`thm:termination`): for every finite list of
interpretations `𝒜`, `G` has only finitely many distinct reachable annotated non-terminals. -/
def HasFiniteQuotients (G : ExprGrammar Interp Val Op targetSrt) : Prop :=
  ∀ 𝒜 : List Interp, (G.reachableAnnotated 𝒜).Finite

/-- Characterization of `HasFiniteQuotients`. -/
theorem hasFiniteQuotients_iff (G : ExprGrammar Interp Val Op targetSrt) :
    G.HasFiniteQuotients ↔ ∀ 𝒜 : List Interp, (G.reachableAnnotated 𝒜).Finite := by rfl

/-- Finite auxiliary non-terminals and finite value domains guarantee `HasFiniteQuotients`. -/
theorem hasFiniteQuotients_of_finite (G : ExprGrammar Interp Val Op targetSrt)
    [Finite G.AuxNT] [∀ τ, Finite (Val τ)] : G.HasFiniteQuotients := by
  intro 𝒜
  exact Set.toFinite (G.reachableAnnotated 𝒜)

/-- Finiteness of reachable annotated non-terminals implies finiteness of reachable start
evaluation vectors. -/
theorem reachableStartVecs_finite (G : ExprGrammar Interp Val Op targetSrt) {𝒜 : List Interp}
    (hfin : (G.reachableAnnotated 𝒜).Finite) : (G.reachableStartVecs 𝒜).Finite := by
  let f : (Fin 𝒜.length → Val targetSrt) →
      (q : G.NT) × (Fin 𝒜.length → Val (G.sortOf q)) := fun c ↦ ⟨G.start, c⟩
  have hinj : Function.Injective f := by
    intro c₁ c₂ h
    have h' := Sigma.mk.inj_iff.mp h
    exact eq_of_heq h'.2
  have himg : f '' G.reachableStartVecs 𝒜 ⊆ G.reachableAnnotated 𝒜 := by
    rintro _ ⟨c, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  exact Set.Finite.of_finite_image (hfin.subset himg) hinj.injOn

end ExprGrammar

/-- Partial map `V` from annotated non-terminals `⟨q, c⟩` to cached representative
expressions (`main.tex:885-912`). -/
abbrev AnnotatedCache {Interp : Type r} {Srt : Type u} {Val : Srt → Type w}
    {Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v} {targetSrt : Srt}
    (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) :=
  (q : G.NT) → (Fin 𝒜.length → Val (G.sortOf q)) → Option (Expr Op (G.sortOf q))

namespace AnnotatedCache

variable {Interp : Type r} {Srt : Type u} {Val : Srt → Type w}
variable {Op : (n : ℕ) → (Fin n → Srt) → Srt → Type v} {targetSrt : Srt}
variable {G : ExprGrammar Interp Val Op targetSrt}

/-- Validity invariant of `V` (`main.tex:908-910`): every cached entry `V q c = some e`
satisfies `e ∈ ⟦q, c⟧_{G, 𝒜}`. -/
def Valid {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) : Prop :=
  ∀ q c e, V q c = some e → e ∈ G.equivClass 𝒜 q c

/-- Characterization of `AnnotatedCache.Valid`. -/
theorem valid_iff {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) :
    V.Valid ↔ ∀ q c e, V q c = some e → e ∈ G.equivClass 𝒜 q c := Iff.rfl

/-- The language `L(V)` of start-symbol expressions currently cached in `V`
(`main.tex:988-989`). -/
def language {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) : Set (Expr Op targetSrt) :=
  { e | ∃ c, V G.start c = some e }

/-- Domain of `V`: the set of annotated non-terminals currently populated in `V`. -/
def dom {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) :
    Set ((q : G.NT) × (Fin 𝒜.length → Val (G.sortOf q))) :=
  { p | (V p.1 p.2).isSome }

/-- Every expression in a valid cache `V` belongs to `L(G)`. -/
theorem language_subset_grammar {𝒜 : List Interp} {V : AnnotatedCache G 𝒜} (hV : V.Valid) :
    V.language ⊆ G.language := by
  rintro e ⟨c, hc⟩
  exact (hV G.start c e hc).1

/-- The domain of a valid cache `V` is contained in `G.reachableAnnotated 𝒜`. -/
theorem dom_subset_reachable {𝒜 : List Interp} {V : AnnotatedCache G 𝒜} (hV : V.Valid) :
    V.dom ⊆ G.reachableAnnotated 𝒜 := by
  rintro ⟨q, c⟩ hmem
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hmem
  exact ⟨e, hV q c e he⟩

/-- The empty annotated cache. -/
def empty (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) :
    AnnotatedCache G 𝒜 :=
  fun _ _ ↦ none

/-- The empty cache is valid. -/
theorem valid_empty (G : ExprGrammar Interp Val Op targetSrt) (𝒜 : List Interp) :
    (empty G 𝒜).Valid := by
  intro q c e h
  have h0 : empty G 𝒜 q c = none := rfl
  rw [h0] at h
  cases h

/-- Saturation condition for bottom-up grammar enumeration (`main.tex:918-926`, `992-1001`):
every production rule applied to cached child expressions produces an evaluation vector
that is already represented in `V`. -/
def IsSaturated {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) : Prop :=
  ∀ (p : Production G.NT G.sortOf Op), p ∈ G.prods →
    ∀ (cs : (i : Fin p.arity) → Fin 𝒜.length → Val (G.sortOf (p.rhs i)))
      (es : (i : Fin p.arity) → Expr Op (G.sortOf (p.rhs i))),
      (∀ i, V (p.rhs i) (cs i) = some (es i)) →
      ∃ e', V p.lhs (G.evalVec 𝒜 (.app p.op es)) = some e'

/-- Characterization of `AnnotatedCache.IsSaturated`. -/
theorem isSaturated_iff {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) :
    V.IsSaturated ↔
      ∀ (p : Production G.NT G.sortOf Op), p ∈ G.prods →
        ∀ (cs : (i : Fin p.arity) → Fin 𝒜.length → Val (G.sortOf (p.rhs i)))
          (es : (i : Fin p.arity) → Expr Op (G.sortOf (p.rhs i))),
          (∀ i, V (p.rhs i) (cs i) = some (es i)) →
          ∃ e', V p.lhs (G.evalVec 𝒜 (.app p.op es)) = some e' := by rfl

/-- Structural induction: in a valid saturated cache `V`, every derivable expression `e`
from non-terminal `q` has its equivalence class `⟨q, evalVec 𝒜 e⟩` populated in `V`. -/
theorem exists_cached_of_generated {𝒜 : List Interp} {V : AnnotatedCache G 𝒜}
    (hV : V.Valid) (hSat : V.IsSaturated) {q : G.NT} {e : Expr Op (G.sortOf q)}
    (hGen : G.Generated q e) :
    ∃ e', V q (G.evalVec 𝒜 e) = some e' := by
  induction hGen with
  | @rule p hp args _ ih =>
    choose es hes using ih
    have hvec : ∀ i, G.evalVec 𝒜 (es i) = G.evalVec 𝒜 (args i) := fun i ↦
      (hV (p.rhs i) (G.evalVec 𝒜 (args i)) (es i) (hes i)).2
    have hcongr : G.evalVec 𝒜 (.app p.op es) = G.evalVec 𝒜 (.app p.op args) :=
      G.evalVec_app_congr 𝒜 p.op hvec
    rw [← hcongr]
    exact hSat p hp (fun i ↦ G.evalVec 𝒜 (args i)) es hes

/-- Subsumption modulo interpretation equivalence (`L(G) ⊆_𝒜 L(V)`, `main.tex:1000`):
for any valid saturated cache `V`, every expression in `L(G)` is interpretation equivalent
under `𝒜` to an expression in `L(V)`. -/
theorem language_subsetModInterp {𝒜 : List Interp} {V : AnnotatedCache G 𝒜}
    (hV : V.Valid) (hSat : V.IsSaturated) :
    G.SubsetModInterp {α | α ∈ 𝒜} G.language V.language := by
  intro e₁ he₁
  obtain ⟨e₂, he₂⟩ := exists_cached_of_generated hV hSat he₁
  refine ⟨e₂, ⟨G.evalVec 𝒜 e₁, he₂⟩, ?_⟩
  have heq : G.evalVec 𝒜 e₂ = G.evalVec 𝒜 e₁ := (hV G.start (G.evalVec 𝒜 e₁) e₂ he₂).2
  exact (G.evalVec_eq_iff_interpEquiv 𝒜 e₁ e₂).mp heq.symm

/-- **Corollary 1** (`cor:mod-interp-equiv`, `main.tex:1004-1008`):
If `e₁ ∈ L(G) \ L(V)` for a valid saturated cache `V`, then there exists `e₂ ∈ L(G) ∩ L(V)`
such that `e₁ ≡_𝒜 e₂`. -/
theorem exists_interpEquiv_mem_inter_of_mem_sdiff {𝒜 : List Interp} {V : AnnotatedCache G 𝒜}
    (hV : V.Valid) (hSat : V.IsSaturated) {e₁ : Expr Op targetSrt}
    (he₁ : e₁ ∈ G.language \ V.language) :
    ∃ e₂ ∈ G.language ∩ V.language, G.InterpEquiv {α | α ∈ 𝒜} e₁ e₂ := by
  obtain ⟨e₂, he₂V, hequiv⟩ := language_subsetModInterp hV hSat e₁ he₁.1
  exact ⟨e₂, ⟨language_subset_grammar hV he₂V, he₂V⟩, hequiv⟩

/-- Insert a new representative `e` at annotated non-terminal `⟨q, c⟩` into `V`. -/
noncomputable def insert {𝒜 : List Interp} (V : AnnotatedCache G 𝒜)
    (q : G.NT) (c : Fin 𝒜.length → Val (G.sortOf q)) (e : Expr Op (G.sortOf q)) :
    AnnotatedCache G 𝒜 :=
  fun q' c' ↦ by
    classical
    exact if hq : q' = q then
      if hq ▸ c' = c then some (hq ▸ e) else V q' c'
    else V q' c'

/-- Looking up the newly inserted key returns `some e`. -/
theorem insert_self {𝒜 : List Interp} (V : AnnotatedCache G 𝒜)
    (q : G.NT) (c : Fin 𝒜.length → Val (G.sortOf q)) (e : Expr Op (G.sortOf q)) :
    (V.insert q c e) q c = some e := by
  simp [insert]

/-- Inserting an element of `G.equivClass 𝒜 q c` preserves cache validity. -/
theorem valid_insert {𝒜 : List Interp} {V : AnnotatedCache G 𝒜} (hV : V.Valid)
    {q : G.NT} {c : Fin 𝒜.length → Val (G.sortOf q)} {e : Expr Op (G.sortOf q)}
    (he : e ∈ G.equivClass 𝒜 q c) :
    (V.insert q c e).Valid := by
  intro q' c' e' hlookup
  classical
  simp only [insert] at hlookup
  split_ifs at hlookup with hq hc
  · subst hq
    simp only [Option.some.injEq] at hlookup
    subst hlookup
    subst hc
    exact he
  · exact hV q' c' e' hlookup
  · exact hV q' c' e' hlookup

/-- Inserting into `V` only expands the domain of `V`. -/
theorem dom_subset_dom_insert {𝒜 : List Interp} (V : AnnotatedCache G 𝒜)
    (q : G.NT) (c : Fin 𝒜.length → Val (G.sortOf q)) (e : Expr Op (G.sortOf q)) :
    V.dom ⊆ (V.insert q c e).dom := by
  rintro ⟨q', c'⟩ hmem
  classical
  simp only [dom, Set.mem_ofPred_eq, insert] at hmem ⊢
  split_ifs
  · exact Option.isSome_some
  · exact hmem
  · exact hmem

/-- Inserting at an unpopulated key strictly enlarges the domain of `V`. -/
theorem dom_ssubset_dom_insert {𝒜 : List Interp} {V : AnnotatedCache G 𝒜}
    {q : G.NT} {c : Fin 𝒜.length → Val (G.sortOf q)} {e : Expr Op (G.sortOf q)}
    (hnone : V q c = none) :
    V.dom ⊂ (V.insert q c e).dom := by
  refine ⟨dom_subset_dom_insert V q c e, ?_⟩
  intro hsub
  have hmem : (⟨q, c⟩ : (q : G.NT) × (Fin 𝒜.length → Val (G.sortOf q))) ∈ (V.insert q c e).dom := by
    simp [dom, insert_self]
  have hmem' := hsub hmem
  simp [dom, hnone] at hmem'

/-- Extend a cache `V` over `𝒜` to `𝒜 ++ extra` by re-evaluating each cached expression
on the newly added interpretations (`main.tex:964-969`). -/
noncomputable def extend {𝒜 : List Interp} (V : AnnotatedCache G 𝒜) (extra : List Interp) :
    AnnotatedCache G (𝒜 ++ extra) :=
  fun q c' ↦ by
    classical
    let c : Fin 𝒜.length → Val (G.sortOf q) :=
      fun i ↦ c' (Fin.cast (List.length_append).symm (Fin.castAdd extra.length i))
    exact match V q c with
      | none => none
      | some e => if G.evalVec (𝒜 ++ extra) e = c' then some e else none

/-- Extending a valid cache `V` to `𝒜 ++ extra` preserves validity. -/
theorem valid_extend {𝒜 : List Interp} {V : AnnotatedCache G 𝒜} (hV : V.Valid)
    (extra : List Interp) :
    (V.extend extra).Valid := by
  intro q c' e hlookup
  classical
  simp only [extend] at hlookup
  cases hVc : V q (fun i ↦ c' (Fin.cast (List.length_append).symm (Fin.castAdd extra.length i)))
      with
  | none => simp [hVc] at hlookup
  | some e₀ =>
    simp only [hVc] at hlookup
    split_ifs at hlookup with hev
    simp only [Option.some.injEq] at hlookup
    subst hlookup
    exact ⟨(hV q _ e₀ hVc).1, hev⟩

/-- Every expression cached in a valid `V` remains cached in `V.extend extra` under its
extended evaluation vector. -/
theorem extend_evalVec_of_valid {𝒜 : List Interp} {V : AnnotatedCache G 𝒜} (hV : V.Valid)
    (extra : List Interp) {q : G.NT} {c : Fin 𝒜.length → Val (G.sortOf q)}
    {e : Expr Op (G.sortOf q)} (he : V q c = some e) :
    V.extend extra q (G.evalVec (𝒜 ++ extra) e) = some e := by
  classical
  have hprefix :
      (fun i : Fin 𝒜.length ↦
        G.evalVec (𝒜 ++ extra) e
          (Fin.cast (List.length_append).symm (Fin.castAdd extra.length i))) = c := by
    funext i
    have hget : (𝒜 ++ extra).get
        (Fin.cast (List.length_append).symm (Fin.castAdd extra.length i)) = 𝒜.get i := by
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
    simpa [ExprGrammar.evalVec, hget] using congrFun (hV q c e he).2 i
  dsimp only [extend]
  rw [hprefix, he]
  simp

end AnnotatedCache

end Papers.arxiv_2501_14585
