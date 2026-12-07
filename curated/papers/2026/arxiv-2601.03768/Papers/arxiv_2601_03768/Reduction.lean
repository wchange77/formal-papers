module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Xu, Martin Odersky, "Agentic Proof
   Automation: A Case Study", arXiv:2601.03768, https://arxiv.org/abs/2601.03768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Papers.arxiv_2601_03768.Typing

/-!
# System Capless: Store-Based Operational Semantics

This module formalizes the store-based small-step operational semantics of System Capless
(`fig:reduction`, `main.tex:1220-1267`), reusing `Cslib.LambdaCalculus.LocallyNameless.Context`
for runtime stores and `Cslib.Foundations.Relation.RelatesInSteps` / `Relation.ReflTransGen`
for multi-step reduction.

## Main definitions

* `Store`: runtime value store `Σ ::= ∅ | Σ, val x ↦ v`.
* `EvalCtx`: evaluation contexts `Ψ ::= [] | let x = Ψ in t | let ⟨c, x⟩ = Ψ in t` and
  `EvalCtx.fill`.
* `Red`: small-step reduction `⟨Σ | t⟩ ⟶ ⟨Σ' | t'⟩` with all six rules (`apply`, `tapply`,
  `capply`, `rename`, `rename_e`, `lift`).
* `RedStep`, `RedStar`, `RedSteps`: single-step relation on configurations, reflexive-transitive
  closure, and `n`-step relation via `Relation.RelatesInSteps`.
* `StoreFresh`, `CapOnlyCtx`, `StoreTyping`: store freshness, capability-only base contexts, and
  store typing invariants.

## Main results

* Context lifting (`Red.lift_letin`, `Red.lift_unpack`), answer irreducibility
  (`Red.val_absurd`, `Red.var_absurd`, `Red.ans_absurd`), and store monotonicity.
* Store typing invariants (`StoreTyping.envWf`, `StoreTyping.dom_eq`, `StoreTyping.lookup_store`,
  `StoreTyping.disjoint_base`, `StoreTyping.lookup_non_top_in_store`).
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u}

/-! ### Store and Evaluation Contexts -/

/-- Runtime value store `Σ ::= ∅ | Σ, val x ↦ v` (`fig:reduction`, `main.tex:1226-1228`),
reusing `Cslib.LambdaCalculus.LocallyNameless.Context`. -/
abbrev Store (Var : Type u) : Type u :=
  Cslib.LambdaCalculus.LocallyNameless.Context Var (Term Var)

/-- Evaluation context `Ψ ::= [] | let x = Ψ in t | let ⟨c, x⟩ = Ψ in t`
(`fig:reduction`, `main.tex:1229-1232`). -/
inductive EvalCtx (Var : Type u) : Type u
  /-- Empty evaluation context `[]`. -/
  | hole
  /-- Let-binding evaluation frame `let x = Ψ in u`. -/
  | letin (Ψ : EvalCtx Var) (u : Term Var)
  /-- Existential-unpack evaluation frame `let ⟨c, x⟩ = Ψ in u`. -/
  | unpack (Ψ : EvalCtx Var) (u : Term Var)

namespace EvalCtx

/-- Plug a term `t` into an evaluation context `Ψ` (`Ψ[t]`). -/
@[simp, expose] def fill : EvalCtx Var → Term Var → Term Var
  | .hole, t => t
  | .letin Ψ u, t => .letin (Ψ.fill t) u
  | .unpack Ψ u, t => .unpack (Ψ.fill t) u

/-- Compose two evaluation contexts so that `(Ψ₁.comp Ψ₂).fill t = Ψ₁.fill (Ψ₂.fill t)`. -/
@[expose] def comp : EvalCtx Var → EvalCtx Var → EvalCtx Var
  | .hole, Ψ₂ => Ψ₂
  | .letin Ψ₁ u, Ψ₂ => .letin (Ψ₁.comp Ψ₂) u
  | .unpack Ψ₁ u, Ψ₂ => .unpack (Ψ₁.comp Ψ₂) u

/-- Filling a composed evaluation context equals nested filling. -/
theorem fill_comp (Ψ₁ Ψ₂ : EvalCtx Var) (t : Term Var) :
    (Ψ₁.comp Ψ₂).fill t = Ψ₁.fill (Ψ₂.fill t) := by
  induction Ψ₁ with
  | hole => rfl
  | letin Ψ₁ u ih => simp [comp, fill, ih]
  | unpack Ψ₁ u ih => simp [comp, fill, ih]

end EvalCtx

/-! ### Small-Step Reduction (`fig:reduction`) -/

section Reduction

variable [DecidableEq Var]

/-- Small-step reduction `⟨Σ | t⟩ ⟶ ⟨Σ' | t'⟩` of System Capless (`fig:reduction`,
`main.tex:1235-1261`). -/
inductive Red : Store Var → Term Var → Store Var → Term Var → Prop
  /-- Term application reduction (`apply`). -/
  | apply {σ} {Ψ : EvalCtx Var} {x y T t} :
      Term.abs T t ∈ σ.dlookup x →
      Red σ (Ψ.fill (.app (.fvar x) (.fvar y))) σ (Ψ.fill (t.openTmVar 0 y))
  /-- Type application reduction (`tapply`). -/
  | tapply {σ} {Ψ : EvalCtx Var} {x S S' t} :
      Term.tabs S t ∈ σ.dlookup x →
      Red σ (Ψ.fill (.tapp (.fvar x) S')) σ (Ψ.fill (t.openTy 0 S'))
  /-- Capture application reduction (`capply`). -/
  | capply {σ} {Ψ : EvalCtx Var} {x B C t} :
      Term.cabs B t ∈ σ.dlookup x →
      Red σ (Ψ.fill (.capp (.fvar x) C)) σ (Ψ.fill (t.openCapt 0 C))
  /-- Variable let-binding elimination (`rename`). -/
  | rename {σ} {Ψ : EvalCtx Var} {y t} :
      Red σ (Ψ.fill (.letin (.var (.fvar y)) t)) σ (Ψ.fill (t.openTmVar 0 y))
  /-- Existential unpack elimination (`rename-e`). -/
  | rename_e {σ} {Ψ : EvalCtx Var} {C y t} :
      Red σ (Ψ.fill (.unpack (.pack C (.fvar y)) t)) σ (Ψ.fill ((t.openCapt 0 C).openTmVar 0 y))
  /-- Value allocation into the store (`lift`). -/
  | lift {σ} {Ψ : EvalCtx Var} {v t l} :
      v.IsVal → l ∉ Context.dom σ →
      Red σ (Ψ.fill (.letin v t)) (⟨l, v⟩ :: σ) (Ψ.fill (t.openTmVar 0 l))

/-- Configuration pair `⟨Σ | t⟩`. -/
abbrev Config (Var : Type u) : Type u := Store Var × Term Var

/-- Single-step reduction relation on configurations. -/
@[expose] def RedStep (c₁ c₂ : Config Var) : Prop :=
  Red c₁.1 c₁.2 c₂.1 c₂.2

/-- Multi-step reduction `⟨Σ | t⟩ ⟶* ⟨Σ' | t'⟩` via `Relation.ReflTransGen`. -/
abbrev RedStar : Config Var → Config Var → Prop :=
  Relation.ReflTransGen RedStep

/-- Indexed `n`-step reduction via `Cslib`'s `Relation.RelatesInSteps`. -/
abbrev RedSteps : Config Var → Config Var → ℕ → Prop :=
  Relation.RelatesInSteps RedStep

/-- Equivalence between `RedStar` and existence of a finite `RedSteps` derivation. -/
theorem redStar_iff_exists_redSteps {c₁ c₂ : Config Var} :
    RedStar c₁ c₂ ↔ ∃ n, RedSteps c₁ c₂ n :=
  ⟨Relation.ReflTransGen.relatesInSteps, fun ⟨_, h⟩ => h.reflTransGen⟩

/-- Lift a reduction step under a `let`-binding evaluation frame. -/
theorem Red.lift_letin {σ σ' : Store Var} {t t' : Term Var} (u : Term Var)
    (h : Red σ t σ' t') : Red σ (.letin t u) σ' (.letin t' u) := by
  cases h with
  | apply hm => exact .apply (Ψ := .letin _ u) hm
  | tapply hm => exact .tapply (Ψ := .letin _ u) hm
  | capply hm => exact .capply (Ψ := .letin _ u) hm
  | rename => exact .rename (Ψ := .letin _ u)
  | rename_e => exact .rename_e (Ψ := .letin _ u)
  | lift hv hl => exact .lift (Ψ := .letin _ u) hv hl

/-- Lift a reduction step under an existential-unpack evaluation frame. -/
theorem Red.lift_unpack {σ σ' : Store Var} {t t' : Term Var} (u : Term Var)
    (h : Red σ t σ' t') : Red σ (.unpack t u) σ' (.unpack t' u) := by
  cases h with
  | apply hm => exact .apply (Ψ := .unpack _ u) hm
  | tapply hm => exact .tapply (Ψ := .unpack _ u) hm
  | capply hm => exact .capply (Ψ := .unpack _ u) hm
  | rename => exact .rename (Ψ := .unpack _ u)
  | rename_e => exact .rename_e (Ψ := .unpack _ u)
  | lift hv hl => exact .lift (Ψ := .unpack _ u) hv hl

/-- Lift a reduction step inside an arbitrary evaluation context `Ψ`. -/
theorem Red.lift_evalCtx {σ σ' : Store Var} {t t' : Term Var} (Ψ : EvalCtx Var)
    (h : Red σ t σ' t') : Red σ (Ψ.fill t) σ' (Ψ.fill t') := by
  induction Ψ with
  | hole => exact h
  | letin Ψ u ih => exact ih.lift_letin u
  | unpack Ψ u ih => exact ih.lift_unpack u

/-- A value cannot take a reduction step. -/
theorem Red.val_absurd {σ σ' : Store Var} {v t' : Term Var}
    (hv : v.IsVal) (h : Red σ v σ' t') : False := by
  generalize heq : v = t at h
  cases h with
  | @apply Ψ _ _ _ _ _ | @tapply Ψ _ _ _ _ _ | @capply Ψ _ _ _ _ _
  | @rename Ψ _ _ | @rename_e Ψ _ _ _ | @lift Ψ _ _ _ _ _ =>
    cases Ψ <;> subst heq <;> cases hv

/-- A variable cannot take a reduction step. -/
theorem Red.var_absurd {σ σ' : Store Var} {x : TmVar Var} {t' : Term Var}
    (h : Red σ (.var x) σ' t') : False := by
  generalize heq : Term.var x = t at h
  cases h with
  | @apply Ψ _ _ _ _ _ | @tapply Ψ _ _ _ _ _ | @capply Ψ _ _ _ _ _
  | @rename Ψ _ _ | @rename_e Ψ _ _ _ | @lift Ψ _ _ _ _ _ =>
    cases Ψ <;> cases heq

/-- An answer (`a ::= x | v`) cannot take a reduction step. -/
theorem Red.ans_absurd {σ σ' : Store Var} {a t' : Term Var}
    (ha : a.IsAns) (h : Red σ a σ' t') : False := by
  cases ha with
  | var _ => exact h.var_absurd
  | val hv => exact h.val_absurd hv

/-- Reduction never removes store bindings; `σ'` is a suffix-preserving extension of `σ`. -/
theorem Red.store_extends {σ σ' : Store Var} {t t' : Term Var} (h : Red σ t σ' t') :
    ∃ Δ : Store Var, σ' = Δ ++ σ := by
  cases h with
  | apply _ | tapply _ | capply _ | rename | rename_e => exact ⟨[], rfl⟩
  | lift _ _ => exact ⟨[⟨_, _⟩], rfl⟩

/-! ### Store Freshness, Capability-Only Contexts, and Store Typing -/

/-- Freshness side condition ensuring newly allocated store locations avoid names in the
ambient base context `Γ₀`. Holds unconditionally when `Γ₀ = []`. -/
@[expose] def StoreFresh (Γ₀ : Env Var) (σ σ' : Store Var) : Prop :=
  ∀ l ∈ Context.dom σ', l ∉ Context.dom σ → l ∉ Context.dom Γ₀

/-- Any step with unchanged store trivially satisfies `StoreFresh`. -/
theorem storeFresh_refl (Γ₀ : Env Var) (σ : Store Var) : StoreFresh Γ₀ σ σ :=
  fun _ h1 h2 => absurd h1 h2

/-- When the ambient base context is empty, `StoreFresh` holds unconditionally. -/
theorem storeFresh_nil (σ σ' : Store Var) : StoreFresh [] σ σ' := by
  intro l _ _ hmem
  simp at hmem

/-- Single-step reduction restricted to base-context-fresh allocations. -/
@[expose] def FreshRedStep (Γ₀ : Env Var) (c₁ c₂ : Config Var) : Prop :=
  Red c₁.1 c₁.2 c₂.1 c₂.2 ∧ StoreFresh Γ₀ c₁.1 c₂.1

/-- Multi-step base-context-fresh reduction. -/
abbrev FreshRedStar (Γ₀ : Env Var) : Config Var → Config Var → Prop :=
  Relation.ReflTransGen (FreshRedStep Γ₀)

/-- On closed programs (`Γ₀ = []`), `FreshRedStep []` coincides with `RedStep`. -/
theorem freshRedStep_nil_iff {c₁ c₂ : Config Var} :
    FreshRedStep [] c₁ c₂ ↔ RedStep c₁ c₂ :=
  ⟨fun h => h.1, fun h => ⟨h, storeFresh_nil _ _⟩⟩

/-- On closed programs (`Γ₀ = []`), `FreshRedStar []` coincides with `RedStar`. -/
theorem freshRedStar_nil_iff {c₁ c₂ : Config Var} :
    FreshRedStar [] c₁ c₂ ↔ RedStar c₁ c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih hstep.1
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih ⟨hstep, storeFresh_nil _ _⟩

/-- A capability-only base context `Γ₀`: well-formed, and every ambient term binding in `Γ₀`
is an opaque root capability of shape `⊤` (so all functional values reside in the store `Σ`). -/
@[expose] def CapOnlyCtx (Γ₀ : Env Var) : Prop :=
  EnvWf Γ₀ ∧ ∀ x S C, Binding.ty (.mk S C) ∈ Γ₀.dlookup x → S = .top

/-- The empty context is capability-only. -/
theorem capOnlyCtx_nil : CapOnlyCtx ([] : Env Var) :=
  ⟨EnvWf.nil, fun _ _ _ h => by simp [List.dlookup] at h⟩

/-- Well-typed store invariant `StoreTyping Γ₀ σ Γ`: `Γ` extends `Γ₀` with one well-typed
value binding `l : T` for each store entry `val l ↦ v` in `σ`. -/
inductive StoreTyping (Γ₀ : Env Var) : Store Var → Env Var → Prop
  /-- Empty store typed by the base context `Γ₀`. -/
  | nil : EnvWf Γ₀ → StoreTyping Γ₀ [] Γ₀
  /-- Extending the store with a fresh well-typed value. -/
  | cons {σ Γ l v T} :
      StoreTyping Γ₀ σ Γ →
      v.IsVal →
      l ∉ Context.dom Γ →
      Typing ∅ Γ v (.ty T) →
      StoreTyping Γ₀ (⟨l, v⟩ :: σ) (⟨l, .ty T⟩ :: Γ)

section StoreTypingProps

variable [HasFresh Var]

/-- Every store-typed environment is well-formed. -/
theorem StoreTyping.envWf {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (h : StoreTyping Γ₀ σ Γ) : EnvWf Γ := by
  induction h with
  | nil hΓ₀ => exact hΓ₀
  | cons _ _ hl hty ih => exact EnvWf.ty ih hty.wf.2.2.2 hl

omit [HasFresh Var] in
/-- The domain of a store-typed environment is the union of store and base domains. -/
theorem StoreTyping.dom_eq {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (h : StoreTyping Γ₀ σ Γ) : Context.dom Γ = Context.dom σ ∪ Context.dom Γ₀ := by
  induction h with
  | nil _ => simp
  | cons _ _ _ _ ih =>
    ext z
    have ihz := Finset.ext_iff.mp ih z
    simp only [mem_ctxDom_cons, Finset.mem_union] at ihz ⊢
    constructor
    · rintro (rfl | hz)
      · exact Or.inl (Or.inl rfl)
      · rcases ihz.mp hz with hs | hb
        · exact Or.inl (Or.inr hs)
        · exact Or.inr hb
    · rintro ((rfl | hs) | hb)
      · exact Or.inl rfl
      · exact Or.inr (ihz.mpr (Or.inl hs))
      · exact Or.inr (ihz.mpr (Or.inr hb))

omit [HasFresh Var] in
/-- Every store variable is disjoint from the base context domain `Γ₀`. -/
theorem StoreTyping.disjoint_base {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (h : StoreTyping Γ₀ σ Γ) {x : Var} (hx : x ∈ Context.dom σ) :
    x ∉ Context.dom Γ₀ := by
  induction h with
  | nil _ => simp at hx
  | cons hst _ hl _ ih =>
    simp only [mem_ctxDom_cons] at hx
    rcases hx with rfl | hx'
    · intro hbase
      apply hl
      rw [hst.dom_eq]
      exact Finset.mem_union_right _ hbase
    · exact ih hx'

omit [HasFresh Var] in
/-- Every well-typed store has unique keys. -/
theorem StoreTyping.store_nodupKeys {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (h : StoreTyping Γ₀ σ Γ) : σ.NodupKeys := by
  induction h with
  | nil _ => simp [List.NodupKeys]
  | cons hst _ hl _ ih =>
    have hnot : _ ∉ Context.dom _ := fun hm => hl (hst.dom_eq ▸ Finset.mem_union_left _ hm)
    simp only [List.NodupKeys, List.keys_cons, List.nodup_cons]
    exact ⟨by simpa using hnot, ih⟩

/-- Every binding in `σ` is a value typed in the full context `Γ` with its recorded type. -/
theorem StoreTyping.lookup_store {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (h : StoreTyping Γ₀ σ Γ) {x : Var} {v : Term Var} (hv : v ∈ σ.dlookup x) :
    v.IsVal ∧ ∃ T, Binding.ty T ∈ Γ.dlookup x ∧ Typing ∅ Γ v (.ty T) := by
  induction h with
  | nil _ => simp [List.dlookup] at hv
  | @cons σ Γ l v₀ T₀ hst hv₀ hl hty ih =>
    have hEnv' : EnvWf (⟨l, .ty T₀⟩ :: Γ) := EnvWf.ty hst.envWf hty.wf.2.2.2 hl
    by_cases hxl : x = l
    · subst hxl
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact ⟨hv₀, T₀, by simp [List.dlookup], hty.weaken_cons hEnv'⟩
    · have hv' : v ∈ σ.dlookup x := by simpa [List.dlookup, Ne.symm hxl] using hv
      rcases ih hv' with ⟨hval, T, hmem, hty'⟩
      exact ⟨hval, T, by simp [List.dlookup, Ne.symm hxl, hmem], hty'.weaken_cons hEnv'⟩

/-- In a store over a capability-only base context, any term variable with non-`⊤` shape
must reside in the store `σ`. -/
theorem StoreTyping.lookup_non_top_in_store {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (hcap : CapOnlyCtx Γ₀) (h : StoreTyping Γ₀ σ Γ) {x : Var} {S : ShapeType Var}
    {C : CaptureSet Var} (hmem : Binding.ty (.mk S C) ∈ Γ.dlookup x) (hne : S ≠ .top) :
    ∃ v, v ∈ σ.dlookup x ∧ v.IsVal ∧ Typing ∅ Γ v (.ty (.mk S C)) := by
  induction h with
  | nil _ => exact absurd (hcap.2 _ _ _ hmem) hne
  | @cons σ Γ l v₀ T₀ hst hv₀ hl hty ih =>
    have hEnv' : EnvWf (⟨l, .ty T₀⟩ :: Γ) := EnvWf.ty hst.envWf hty.wf.2.2.2 hl
    by_cases hxl : x = l
    · subst hxl
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq, Binding.ty.injEq] at hmem
      subst hmem
      exact ⟨v₀, by simp [List.dlookup], hv₀, hty.weaken_cons hEnv'⟩
    · have hmem' : Binding.ty (.mk S C) ∈ Γ.dlookup x := by
        simpa [List.dlookup, Ne.symm hxl] using hmem
      rcases ih hmem' with ⟨v, hv, hval, hty'⟩
      exact ⟨v, by simp [List.dlookup, Ne.symm hxl, hv], hval, hty'.weaken_cons hEnv'⟩

omit [HasFresh Var] in
/-- Every store-typed environment is a prefix extension of its base context `Γ₀`. -/
theorem StoreTyping.exists_prefix {Γ₀ : Env Var} {σ : Store Var} {Γ : Env Var}
    (h : StoreTyping Γ₀ σ Γ) : ∃ Δ : Env Var, Γ = Δ ++ Γ₀ := by
  induction h with
  | nil _ => exact ⟨[], rfl⟩
  | @cons _ _ l _ T _ _ _ _ ih =>
    rcases ih with ⟨Δ, rfl⟩
    exact ⟨⟨l, .ty T⟩ :: Δ, rfl⟩

end StoreTypingProps

end Reduction

end Papers.arxiv_2601_03768
