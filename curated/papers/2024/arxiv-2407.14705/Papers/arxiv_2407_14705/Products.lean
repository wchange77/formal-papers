module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Tinoco, Alexandre Madeira, Manuel A.
   Martins, José Proença, "Reactive graphs in action (extended version)", arXiv:2407.14705,
   https://arxiv.org/abs/2407.14705, DOI: https://doi.org/10.1007/978-3-031-71261-6_6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2407_14705.Defs

/-!
# Intrusive Products of Multi-Action Reactive Graphs

This module formalizes the intrusive asynchronous (`//`) and synchronous (`≈`) products of
multi-action reactive graphs from Section 2 (`sec: products`, `main.tex:750-884`) of
*Reactive graphs in action (extended version)* (`arXiv:2407.14705`).

## Main definitions

- `IntrusiveEdges` (`main.tex:756-757`): activating and deactivating cross-machine edge sets
  `Γ^⊕, Γ^⊖ ⊆ (E₁ × E₂) ∪ (E₂ × E₁)`.
- `ProdConfig`: paired runtime configurations `⟨⟨w₁, α₁⟩, ⟨w₂, α₂⟩⟩`.
- `crossUpdate₁`, `crossUpdate₂`, `syncUpdate₁`, `syncUpdate₂`: active-edge update operators
  incorporating intrusive activation and deactivation effects.
- `AsyncStep`, `asyncProductLTS` (`main.tex:838-857`): asynchronous intrusive product semantics.
- `SyncStep`, `syncProductLTS` (`main.tex:859-880`): synchronous intrusive product semantics with
  cross-machine intrusive indices (`Γ^⊕(e₂), Γ^⊖(e₂)` acting on `α₁` and `Γ^⊕(e₁), Γ^⊖(e₁)` acting
  on `α₂`).
- `literalSyncActive₁`: literal disjoint-union evaluation of `main.tex:867-869` used to verify the
  index-swap discrepancy noted in `README.md` (`## Formalization Notes`).

## Main results

- `intrusiveImage_crossUpdate₂`, `intrusiveImage_syncUpdate₁`, `intrusiveImage_syncUpdate₂`:
  exact correspondence with the set-theoretic disjoint-union formulation over `E₁ ⊕ E₂`.
- `literalSyncActive₁_escapes_left` and `literalSyncActive₁_misses_cross_deactivation`:
  formal verification (with concrete non-degenerate reactive graph witnesses) that the literal
  indices `Γ^⊕(e₁), Γ^⊖(e₁)` in `main.tex:867-869` escape `E₁` and omit deactivations triggered
  by `e₂`.
- `asyncProductLTS_empty_tr_iff`, `syncProductLTS_empty_tr_iff`: reduction to standard
  interleaving and synchronous LTS products when `Γ` is empty.
- `asyncProductLTS_swap_bisimilar`, `syncProductLTS_swap_bisimilar`: symmetry of intrusive
  products up to strong bisimilarity.
- `asyncProductLTS_empty_bisimilarity_congr`, `syncProductLTS_empty_bisimilarity_congr`:
  congruence of strong bisimilarity for empty-intrusion products.
-/

public section

namespace Papers.arxiv_2407_14705

universe u₁ u₂ v w₁ w₂

/-- A pair of intrusive edge sets `Γ^⊕, Γ^⊖ ⊆ (E₁ × E₂) ∪ (E₂ × E₁)` connecting two reactive
graphs `M₁` (with edge set `E₁`) and `M₂` (with edge set `E₂`) (`main.tex:756-757`). -/
@[ext]
structure IntrusiveEdges (E₁ : Type w₁) (E₂ : Type w₂) where
  /-- Activating intrusive edges `Γ^⊕ ⊆ (E₁ × E₂) ⊕ (E₂ × E₁)`. -/
  onEdges : Set ((E₁ × E₂) ⊕ (E₂ × E₁))
  /-- Deactivating intrusive edges `Γ^⊖ ⊆ (E₁ × E₂) ⊕ (E₂ × E₁)`. -/
  offEdges : Set ((E₁ × E₂) ⊕ (E₂ × E₁))

namespace IntrusiveEdges

variable {E₁ : Type w₁} {E₂ : Type w₂}

/-- The empty intrusive edge specification (`Γ^⊕ = ∅`, `Γ^⊖ = ∅`). -/
def empty : IntrusiveEdges E₁ E₂ where
  onEdges := ∅
  offEdges := ∅

/-- Swap the two components of an intrusive edge specification. -/
def swap (Γ : IntrusiveEdges E₁ E₂) : IntrusiveEdges E₂ E₁ where
  onEdges := { x | match x with
    | Sum.inl p => Sum.inr p ∈ Γ.onEdges
    | Sum.inr p => Sum.inl p ∈ Γ.onEdges }
  offEdges := { x | match x with
    | Sum.inl p => Sum.inr p ∈ Γ.offEdges
    | Sum.inr p => Sum.inl p ∈ Γ.offEdges }

/-- Edges in `E₂` activated intrusively by firing `e₁ : E₁`. -/
def onFrom₁ (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) : Set E₂ :=
  { e₂ | Sum.inl (e₁, e₂) ∈ Γ.onEdges }

/-- Membership characterization for `onFrom₁`. -/
theorem mem_onFrom₁_iff (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) (e₂ : E₂) :
    e₂ ∈ Γ.onFrom₁ e₁ ↔ Sum.inl (e₁, e₂) ∈ Γ.onEdges :=
  Iff.rfl

/-- Edges in `E₂` deactivated intrusively by firing `e₁ : E₁`. -/
def offFrom₁ (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) : Set E₂ :=
  { e₂ | Sum.inl (e₁, e₂) ∈ Γ.offEdges }

/-- Membership characterization for `offFrom₁`. -/
theorem mem_offFrom₁_iff (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) (e₂ : E₂) :
    e₂ ∈ Γ.offFrom₁ e₁ ↔ Sum.inl (e₁, e₂) ∈ Γ.offEdges :=
  Iff.rfl

/-- Edges in `E₁` activated intrusively by firing `e₂ : E₂`. -/
def onFrom₂ (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) : Set E₁ :=
  { e₁ | Sum.inr (e₂, e₁) ∈ Γ.onEdges }

/-- Membership characterization for `onFrom₂`. -/
theorem mem_onFrom₂_iff (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) (e₁ : E₁) :
    e₁ ∈ Γ.onFrom₂ e₂ ↔ Sum.inr (e₂, e₁) ∈ Γ.onEdges :=
  Iff.rfl

/-- Edges in `E₁` deactivated intrusively by firing `e₂ : E₂`. -/
def offFrom₂ (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) : Set E₁ :=
  { e₁ | Sum.inr (e₂, e₁) ∈ Γ.offEdges }

/-- Membership characterization for `offFrom₂`. -/
theorem mem_offFrom₂_iff (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) (e₁ : E₁) :
    e₁ ∈ Γ.offFrom₂ e₂ ↔ Sum.inr (e₂, e₁) ∈ Γ.offEdges :=
  Iff.rfl

@[simp]
theorem onFrom₁_empty (e₁ : E₁) : (empty : IntrusiveEdges E₁ E₂).onFrom₁ e₁ = ∅ := by
  rfl

@[simp]
theorem offFrom₁_empty (e₁ : E₁) : (empty : IntrusiveEdges E₁ E₂).offFrom₁ e₁ = ∅ := by
  rfl

@[simp]
theorem onFrom₂_empty (e₂ : E₂) : (empty : IntrusiveEdges E₁ E₂).onFrom₂ e₂ = ∅ := by
  rfl

@[simp]
theorem offFrom₂_empty (e₂ : E₂) : (empty : IntrusiveEdges E₁ E₂).offFrom₂ e₂ = ∅ := by
  rfl

@[simp]
theorem onFrom₁_swap (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) :
    Γ.swap.onFrom₁ e₂ = Γ.onFrom₂ e₂ := by
  rfl

@[simp]
theorem offFrom₁_swap (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) :
    Γ.swap.offFrom₁ e₂ = Γ.offFrom₂ e₂ := by
  rfl

@[simp]
theorem onFrom₂_swap (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) :
    Γ.swap.onFrom₂ e₁ = Γ.onFrom₁ e₁ := by
  rfl

@[simp]
theorem offFrom₂_swap (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) :
    Γ.swap.offFrom₂ e₁ = Γ.offFrom₁ e₁ := by
  rfl

@[simp]
theorem swap_swap (Γ : IntrusiveEdges E₁ E₂) : Γ.swap.swap = Γ := by
  ext x
  · cases x <;> rfl
  · cases x <;> rfl

/-- Relational image `R(e) ⊆ E₁ ⊕ E₂` of a cross-machine relation
`R ⊆ (E₁ × E₂) ⊕ (E₂ × E₁)` on an edge `e : E₁ ⊕ E₂`. -/
def intrusiveImage (R : Set ((E₁ × E₂) ⊕ (E₂ × E₁))) : E₁ ⊕ E₂ → Set (E₁ ⊕ E₂)
  | Sum.inl e₁ => Sum.inr '' { e₂ | Sum.inl (e₁, e₂) ∈ R }
  | Sum.inr e₂ => Sum.inl '' { e₁ | Sum.inr (e₂, e₁) ∈ R }

@[simp]
theorem intrusiveImage_inl (R : Set ((E₁ × E₂) ⊕ (E₂ × E₁))) (e₁ : E₁) :
    intrusiveImage R (Sum.inl e₁) = Sum.inr '' { e₂ | Sum.inl (e₁, e₂) ∈ R } := by
  rfl

@[simp]
theorem intrusiveImage_inr (R : Set ((E₁ × E₂) ⊕ (E₂ × E₁))) (e₂ : E₂) :
    intrusiveImage R (Sum.inr e₂) = Sum.inl '' { e₁ | Sum.inr (e₂, e₁) ∈ R } := by
  rfl

end IntrusiveEdges

/-- A paired configuration `⟨c₁, c₂⟩` of a product of two reactive graphs. -/
@[ext]
structure ProdConfig (W₁ : Type u₁) (E₁ : Type w₁) (W₂ : Type u₂) (E₂ : Type w₂) where
  /-- Configuration of the first reactive graph. -/
  fst : Config W₁ E₁
  /-- Configuration of the second reactive graph. -/
  snd : Config W₂ E₂

namespace ProdConfig

variable {W₁ : Type u₁} {E₁ : Type w₁} {W₂ : Type u₂} {E₂ : Type w₂}

/-- Swap the two component configurations. -/
def swap (p : ProdConfig W₁ E₁ W₂ E₂) : ProdConfig W₂ E₂ W₁ E₁ :=
  ⟨p.snd, p.fst⟩

@[simp]
theorem swap_fst (p : ProdConfig W₁ E₁ W₂ E₂) : p.swap.fst = p.snd := by
  rfl

@[simp]
theorem swap_snd (p : ProdConfig W₁ E₁ W₂ E₂) : p.swap.snd = p.fst := by
  rfl

@[simp]
theorem swap_swap (p : ProdConfig W₁ E₁ W₂ E₂) : p.swap.swap = p := by
  rfl

end ProdConfig

section Updates

variable {W₁ : Type u₁} {W₂ : Type u₂} {Act : Type v} {E₁ : Type w₁} {E₂ : Type w₂}

/-- Initial product configuration `⟨M₁.initConfig, M₂.initConfig⟩`. -/
def initProdConfig (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂) :
    ProdConfig W₁ E₁ W₂ E₂ :=
  ⟨M₁.initConfig, M₂.initConfig⟩

@[simp]
theorem initProdConfig_fst (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂) :
    (initProdConfig M₁ M₂).fst = M₁.initConfig := by
  rfl

@[simp]
theorem initProdConfig_snd (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂) :
    (initProdConfig M₁ M₂).snd = M₂.initConfig := by
  rfl

/-- Cross-machine update of `M₁`'s active set `α₁` caused by firing `e₂ ∈ E₂` in an asynchronous
step (`main.tex:760-763, 852`), where internal `on`/`off` of `M₁` on the foreign edge `e₂` are
empty. -/
def crossUpdate₁ (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) (α₁ : Set E₁) : Set E₁ :=
  (α₁ ∪ Γ.onFrom₂ e₂) \ Γ.offFrom₂ e₂

/-- Membership characterization for `crossUpdate₁`. -/
theorem mem_crossUpdate₁_iff (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) (α₁ : Set E₁) (e₁ : E₁) :
    e₁ ∈ crossUpdate₁ Γ e₂ α₁ ↔ (e₁ ∈ α₁ ∨ e₁ ∈ Γ.onFrom₂ e₂) ∧ e₁ ∉ Γ.offFrom₂ e₂ :=
  Iff.rfl

/-- Cross-machine update of `M₂`'s active set `α₂` caused by firing `e₁ ∈ E₁` in an asynchronous
step (`main.tex:760-763, 843`), where internal `on`/`off` of `M₂` on the foreign edge `e₁` are
empty. -/
def crossUpdate₂ (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) (α₂ : Set E₂) : Set E₂ :=
  (α₂ ∪ Γ.onFrom₁ e₁) \ Γ.offFrom₁ e₁

/-- Membership characterization for `crossUpdate₂`. -/
theorem mem_crossUpdate₂_iff (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) (α₂ : Set E₂) (e₂ : E₂) :
    e₂ ∈ crossUpdate₂ Γ e₁ α₂ ↔ (e₂ ∈ α₂ ∨ e₂ ∈ Γ.onFrom₁ e₁) ∧ e₂ ∉ Γ.offFrom₁ e₁ :=
  Iff.rfl

@[simp]
theorem crossUpdate₁_empty (e₂ : E₂) (α₁ : Set E₁) :
    crossUpdate₁ (IntrusiveEdges.empty : IntrusiveEdges E₁ E₂) e₂ α₁ = α₁ := by
  simp [crossUpdate₁]

@[simp]
theorem crossUpdate₂_empty (e₁ : E₁) (α₂ : Set E₂) :
    crossUpdate₂ (IntrusiveEdges.empty : IntrusiveEdges E₁ E₂) e₁ α₂ = α₂ := by
  simp [crossUpdate₂]

/-- Combined internal and intrusive update of `M₁`'s active set `α₁` during a synchronous step
firing `(e₁, e₂)` (`main.tex:867-869`, with cross-machine intrusive terms `Γ^⊕(e₂), Γ^⊖(e₂)`). -/
def syncUpdate₁ (M₁ : ReactiveGraph W₁ Act E₁) (Γ : IntrusiveEdges E₁ E₂)
    (e₁ : E₁) (e₂ : E₂) (α₁ : Set E₁) : Set E₁ :=
  (α₁ ∪ M₁.on e₁ α₁ ∪ Γ.onFrom₂ e₂) \ (M₁.off e₁ α₁ ∪ Γ.offFrom₂ e₂)

/-- Combined internal and intrusive update of `M₂`'s active set `α₂` during a synchronous step
firing `(e₁, e₂)` (`main.tex:871-873`, with cross-machine intrusive terms `Γ^⊕(e₁), Γ^⊖(e₁)`). -/
def syncUpdate₂ (M₂ : ReactiveGraph W₂ Act E₂) (Γ : IntrusiveEdges E₁ E₂)
    (e₁ : E₁) (e₂ : E₂) (α₂ : Set E₂) : Set E₂ :=
  (α₂ ∪ M₂.on e₂ α₂ ∪ Γ.onFrom₁ e₁) \ (M₂.off e₂ α₂ ∪ Γ.offFrom₁ e₁)

@[simp]
theorem syncUpdate₁_empty (M₁ : ReactiveGraph W₁ Act E₁) (e₁ : E₁) (e₂ : E₂) (α₁ : Set E₁) :
    syncUpdate₁ M₁ (IntrusiveEdges.empty : IntrusiveEdges E₁ E₂) e₁ e₂ α₁ =
      M₁.updateActive e₁ α₁ := by
  ext x
  simp [syncUpdate₁, ReactiveGraph.mem_updateActive_iff]

@[simp]
theorem syncUpdate₂_empty (M₂ : ReactiveGraph W₂ Act E₂) (e₁ : E₁) (e₂ : E₂) (α₂ : Set E₂) :
    syncUpdate₂ M₂ (IntrusiveEdges.empty : IntrusiveEdges E₁ E₂) e₁ e₂ α₂ =
      M₂.updateActive e₂ α₂ := by
  ext x
  simp [syncUpdate₂, ReactiveGraph.mem_updateActive_iff]

/-- On the disjoint union `E₁ ⊕ E₂`, `crossUpdate₂` matches the set-theoretic Definition 4
expression `(α₂ ∪ ∅ ∪ Γ^⊕(e₁)) \ (∅ ∪ Γ^⊖(e₁))` (`main.tex:760-763, 843`). -/
theorem intrusiveImage_crossUpdate₂ (Γ : IntrusiveEdges E₁ E₂) (e₁ : E₁) (α₂ : Set E₂) :
    Sum.inr '' crossUpdate₂ Γ e₁ α₂ =
      (Sum.inr '' α₂ ∪ IntrusiveEdges.intrusiveImage Γ.onEdges (Sum.inl e₁)) \
        IntrusiveEdges.intrusiveImage Γ.offEdges (Sum.inl e₁) := by
  ext x
  cases x with
  | inl a => simp [IntrusiveEdges.intrusiveImage]
  | inr b =>
    simp [crossUpdate₂, IntrusiveEdges.onFrom₁, IntrusiveEdges.offFrom₁,
      IntrusiveEdges.intrusiveImage]

/-- On the disjoint union `E₁ ⊕ E₂`, `crossUpdate₁` matches the set-theoretic Definition 4
expression `(α₁ ∪ ∅ ∪ Γ^⊕(e₂)) \ (∅ ∪ Γ^⊖(e₂))` (`main.tex:760-763, 852`). -/
theorem intrusiveImage_crossUpdate₁ (Γ : IntrusiveEdges E₁ E₂) (e₂ : E₂) (α₁ : Set E₁) :
    Sum.inl '' crossUpdate₁ Γ e₂ α₁ =
      (Sum.inl '' α₁ ∪ IntrusiveEdges.intrusiveImage Γ.onEdges (Sum.inr e₂)) \
        IntrusiveEdges.intrusiveImage Γ.offEdges (Sum.inr e₂) := by
  ext x
  cases x with
  | inl a =>
    simp [crossUpdate₁, IntrusiveEdges.onFrom₂, IntrusiveEdges.offFrom₂,
      IntrusiveEdges.intrusiveImage]
  | inr b => simp [IntrusiveEdges.intrusiveImage]

/-- On `E₁ ⊕ E₂`, `syncUpdate₁` matches `(α₁ ∪ on₁(e₁, α₁) ∪ Γ^⊕(e₂)) \ (off₁(e₁, α₁) ∪ Γ^⊖(e₂))`
and stays strictly inside `Sum.inl '' Set.univ`. -/
theorem intrusiveImage_syncUpdate₁ (M₁ : ReactiveGraph W₁ Act E₁) (Γ : IntrusiveEdges E₁ E₂)
    (e₁ : E₁) (e₂ : E₂) (α₁ : Set E₁) :
    Sum.inl '' syncUpdate₁ M₁ Γ e₁ e₂ α₁ =
      (Sum.inl '' α₁ ∪ Sum.inl '' M₁.on e₁ α₁ ∪
          IntrusiveEdges.intrusiveImage Γ.onEdges (Sum.inr e₂)) \
        (Sum.inl '' M₁.off e₁ α₁ ∪ IntrusiveEdges.intrusiveImage Γ.offEdges (Sum.inr e₂)) := by
  ext x
  cases x with
  | inl a =>
    simp [syncUpdate₁, IntrusiveEdges.onFrom₂, IntrusiveEdges.offFrom₂,
      IntrusiveEdges.intrusiveImage]
  | inr b => simp [IntrusiveEdges.intrusiveImage]

/-- On `E₁ ⊕ E₂`, `syncUpdate₂` matches `(α₂ ∪ on₂(e₂, α₂) ∪ Γ^⊕(e₁)) \ (off₂(e₂, α₂) ∪ Γ^⊖(e₁))`
and stays strictly inside `Sum.inr '' Set.univ`. -/
theorem intrusiveImage_syncUpdate₂ (M₂ : ReactiveGraph W₂ Act E₂) (Γ : IntrusiveEdges E₁ E₂)
    (e₁ : E₁) (e₂ : E₂) (α₂ : Set E₂) :
    Sum.inr '' syncUpdate₂ M₂ Γ e₁ e₂ α₂ =
      (Sum.inr '' α₂ ∪ Sum.inr '' M₂.on e₂ α₂ ∪
          IntrusiveEdges.intrusiveImage Γ.onEdges (Sum.inl e₁)) \
        (Sum.inr '' M₂.off e₂ α₂ ∪ IntrusiveEdges.intrusiveImage Γ.offEdges (Sum.inl e₁)) := by
  ext x
  cases x with
  | inl a => simp [IntrusiveEdges.intrusiveImage]
  | inr b =>
    simp [syncUpdate₂, IntrusiveEdges.onFrom₁, IntrusiveEdges.offFrom₁,
      IntrusiveEdges.intrusiveImage]

end Updates

/-! ### Asynchronous and synchronous intrusive product LTSs (`main.tex:838-880`) -/

section ProductSemantics

variable {W₁ : Type u₁} {W₂ : Type u₂} {Act : Type v} {E₁ : Type w₁} {E₂ : Type w₂}

/-- Single-step relation of the asynchronous intrusive product `M₁ //_{Γ^⊕, Γ^⊖} M₂`
(`RO: LRG_PIA1` and `RO: LRG_PIA2`, `main.tex:840-857`). -/
inductive AsyncStep (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (Γ : IntrusiveEdges E₁ E₂) :
    ProdConfig W₁ E₁ W₂ E₂ → Act → ProdConfig W₁ E₁ W₂ E₂ → Prop where
  /-- Left component fires an active ground edge `e₁`, intrusively updating `M₂`'s active edges. -/
  | left {c₁ : Config W₁ E₁} {c₂ : Config W₂ E₂} {a : Act} {w₁' : W₁} {e₁ : E₁} :
      e₁ ∈ c₁.active →
      M₁.detail e₁ = Sum.inl (c₁.state, a, w₁') →
      AsyncStep M₁ M₂ Γ ⟨c₁, c₂⟩ a
        ⟨⟨w₁', M₁.updateActive e₁ c₁.active⟩, ⟨c₂.state, crossUpdate₂ Γ e₁ c₂.active⟩⟩
  /-- Right component fires an active ground edge `e₂`, intrusively updating `M₁`'s active edges. -/
  | right {c₁ : Config W₁ E₁} {c₂ : Config W₂ E₂} {a : Act} {w₂' : W₂} {e₂ : E₂} :
      e₂ ∈ c₂.active →
      M₂.detail e₂ = Sum.inl (c₂.state, a, w₂') →
      AsyncStep M₁ M₂ Γ ⟨c₁, c₂⟩ a
        ⟨⟨c₁.state, crossUpdate₁ Γ e₂ c₁.active⟩, ⟨w₂', M₂.updateActive e₂ c₂.active⟩⟩

/-- The `Cslib.LTS` induced by the asynchronous intrusive product `M₁ //_{Γ^⊕, Γ^⊖} M₂`
(`main.tex:838-857`). -/
def asyncProductLTS (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (Γ : IntrusiveEdges E₁ E₂) : Cslib.LTS (ProdConfig W₁ E₁ W₂ E₂) Act where
  Tr := AsyncStep M₁ M₂ Γ

@[simp]
theorem asyncProductLTS_tr_iff (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (Γ : IntrusiveEdges E₁ E₂) (p : ProdConfig W₁ E₁ W₂ E₂) (a : Act)
    (p' : ProdConfig W₁ E₁ W₂ E₂) :
    (asyncProductLTS M₁ M₂ Γ).Tr p a p' ↔ AsyncStep M₁ M₂ Γ p a p' :=
  Iff.rfl

/-- Single-step relation of the synchronous intrusive product `M₁ ≈_{Γ^⊕, Γ^⊖} M₂`
(`RG PS`, `main.tex:860-880`), using cross-machine intrusive terms `Γ^⊕(e₂), Γ^⊖(e₂)` on `α₁` and
`Γ^⊕(e₁), Γ^⊖(e₁)` on `α₂`. -/
def SyncStep (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (Γ : IntrusiveEdges E₁ E₂) (p : ProdConfig W₁ E₁ W₂ E₂) (a : Act)
    (p' : ProdConfig W₁ E₁ W₂ E₂) : Prop :=
  ∃ e₁ ∈ p.fst.active, ∃ e₂ ∈ p.snd.active,
    M₁.detail e₁ = Sum.inl (p.fst.state, a, p'.fst.state) ∧
    M₂.detail e₂ = Sum.inl (p.snd.state, a, p'.snd.state) ∧
    p'.fst.active = syncUpdate₁ M₁ Γ e₁ e₂ p.fst.active ∧
    p'.snd.active = syncUpdate₂ M₂ Γ e₁ e₂ p.snd.active

/-- The `Cslib.LTS` induced by the synchronous intrusive product `M₁ ≈_{Γ^⊕, Γ^⊖} M₂`
(`main.tex:859-880`). -/
def syncProductLTS (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (Γ : IntrusiveEdges E₁ E₂) : Cslib.LTS (ProdConfig W₁ E₁ W₂ E₂) Act where
  Tr := SyncStep M₁ M₂ Γ

@[simp]
theorem syncProductLTS_tr_iff (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (Γ : IntrusiveEdges E₁ E₂) (p : ProdConfig W₁ E₁ W₂ E₂) (a : Act)
    (p' : ProdConfig W₁ E₁ W₂ E₂) :
    (syncProductLTS M₁ M₂ Γ).Tr p a p' ↔ SyncStep M₁ M₂ Γ p a p' :=
  Iff.rfl

/-- With empty intrusive edges, the asynchronous product is the standard interleaving product of
`M₁.toLTS` and `M₂.toLTS`. -/
theorem asyncProductLTS_empty_tr_iff (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (p : ProdConfig W₁ E₁ W₂ E₂) (a : Act) (p' : ProdConfig W₁ E₁ W₂ E₂) :
    (asyncProductLTS M₁ M₂ IntrusiveEdges.empty).Tr p a p' ↔
      (M₁.toLTS.Tr p.fst a p'.fst ∧ p'.snd = p.snd) ∨
      (p'.fst = p.fst ∧ M₂.toLTS.Tr p.snd a p'.snd) := by
  simp only [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff, asyncProductLTS_tr_iff]
  constructor
  · intro h
    cases h with
    | left hact hdet =>
      left
      refine ⟨⟨_, hact, hdet, rfl⟩, ?_⟩
      ext <;> simp
    | right hact hdet =>
      right
      refine ⟨?_, ⟨_, hact, hdet, rfl⟩⟩
      ext <;> simp
  · rintro (⟨⟨e₁, hact, hdet, hupd⟩, hsnd⟩ | ⟨hfst, ⟨e₂, hact, hdet, hupd⟩⟩)
    · have hstep := AsyncStep.left (M₁ := M₁) (M₂ := M₂) (Γ := IntrusiveEdges.empty)
        (c₁ := p.fst) (c₂ := p.snd) hact hdet
      have hp' :
          ProdConfig.mk ⟨p'.fst.state, M₁.updateActive e₁ p.fst.active⟩
            ⟨p.snd.state, crossUpdate₂ IntrusiveEdges.empty e₁ p.snd.active⟩ = p' := by
        apply ProdConfig.ext
        · exact Config.ext rfl hupd.symm
        · rw [crossUpdate₂_empty]
          exact hsnd.symm
      rw [← hp']
      exact hstep
    · have hstep := AsyncStep.right (M₁ := M₁) (M₂ := M₂) (Γ := IntrusiveEdges.empty)
        (c₁ := p.fst) (c₂ := p.snd) hact hdet
      have hp' :
          ProdConfig.mk ⟨p.fst.state, crossUpdate₁ IntrusiveEdges.empty e₂ p.fst.active⟩
            ⟨p'.snd.state, M₂.updateActive e₂ p.snd.active⟩ = p' := by
        apply ProdConfig.ext
        · rw [crossUpdate₁_empty]
          exact hfst.symm
        · exact Config.ext rfl hupd.symm
      rw [← hp']
      exact hstep

/-- With empty intrusive edges, the synchronous product is the standard synchronous product of
`M₁.toLTS` and `M₂.toLTS`. -/
theorem syncProductLTS_empty_tr_iff (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂)
    (p : ProdConfig W₁ E₁ W₂ E₂) (a : Act) (p' : ProdConfig W₁ E₁ W₂ E₂) :
    (syncProductLTS M₁ M₂ IntrusiveEdges.empty).Tr p a p' ↔
      M₁.toLTS.Tr p.fst a p'.fst ∧ M₂.toLTS.Tr p.snd a p'.snd := by
  simp only [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff, syncProductLTS_tr_iff]
  constructor
  · rintro ⟨e₁, hact₁, e₂, hact₂, hdet₁, hdet₂, hupd₁, hupd₂⟩
    simp only [syncUpdate₁_empty, syncUpdate₂_empty] at hupd₁ hupd₂
    exact ⟨⟨e₁, hact₁, hdet₁, hupd₁⟩, ⟨e₂, hact₂, hdet₂, hupd₂⟩⟩
  · rintro ⟨⟨e₁, hact₁, hdet₁, hupd₁⟩, ⟨e₂, hact₂, hdet₂, hupd₂⟩⟩
    exact ⟨e₁, hact₁, e₂, hact₂, hdet₁, hdet₂, by simp [hupd₁], by simp [hupd₂]⟩

/-- Swapping `M₁` and `M₂` (along with `Γ.swap`) yields a strong bisimulation on the asynchronous
intrusive product. -/
theorem asyncProductLTS_swap_isBisimulation (M₁ : ReactiveGraph W₁ Act E₁)
    (M₂ : ReactiveGraph W₂ Act E₂) (Γ : IntrusiveEdges E₁ E₂) :
    Cslib.LTS.IsBisimulation (asyncProductLTS M₁ M₂ Γ) (asyncProductLTS M₂ M₁ Γ.swap)
      (fun p q => q = p.swap) := by
  intro p q hq a
  subst hq
  constructor
  · intro p' htr
    cases htr with
    | left hact hdet =>
      refine ⟨_, AsyncStep.right (M₁ := M₂) (M₂ := M₁) (Γ := Γ.swap) hact hdet, ?_⟩
      ext <;> simp [crossUpdate₁, crossUpdate₂]
    | right hact hdet =>
      refine ⟨_, AsyncStep.left (M₁ := M₂) (M₂ := M₁) (Γ := Γ.swap) hact hdet, ?_⟩
      ext <;> simp [crossUpdate₁, crossUpdate₂]
  · intro q' htr
    cases htr with
    | left hact hdet =>
      refine ⟨_, AsyncStep.right (M₁ := M₁) (M₂ := M₂) (Γ := Γ) hact hdet, ?_⟩
      ext <;> simp [crossUpdate₁, crossUpdate₂]
    | right hact hdet =>
      refine ⟨_, AsyncStep.left (M₁ := M₁) (M₂ := M₂) (Γ := Γ) hact hdet, ?_⟩
      ext <;> simp [crossUpdate₁, crossUpdate₂]

/-- Asynchronous intrusive product is symmetric up to strong bisimilarity. -/
theorem asyncProductLTS_swap_bisimilar (M₁ : ReactiveGraph W₁ Act E₁)
    (M₂ : ReactiveGraph W₂ Act E₂) (Γ : IntrusiveEdges E₁ E₂) (p : ProdConfig W₁ E₁ W₂ E₂) :
    Cslib.LTS.Bisimilarity (asyncProductLTS M₁ M₂ Γ) (asyncProductLTS M₂ M₁ Γ.swap) p p.swap :=
  ⟨fun x y => y = x.swap, rfl, asyncProductLTS_swap_isBisimulation M₁ M₂ Γ⟩

/-- Swapping `M₁` and `M₂` (along with `Γ.swap`) yields a strong bisimulation on the synchronous
intrusive product. -/
theorem syncProductLTS_swap_isBisimulation (M₁ : ReactiveGraph W₁ Act E₁)
    (M₂ : ReactiveGraph W₂ Act E₂) (Γ : IntrusiveEdges E₁ E₂) :
    Cslib.LTS.IsBisimulation (syncProductLTS M₁ M₂ Γ) (syncProductLTS M₂ M₁ Γ.swap)
      (fun p q => q = p.swap) := by
  intro p q hq a
  subst hq
  constructor
  · rintro p' ⟨e₁, hact₁, e₂, hact₂, hdet₁, hdet₂, hupd₁, hupd₂⟩
    refine ⟨p'.swap, ?_, rfl⟩
    exact ⟨e₂, hact₂, e₁, hact₁, hdet₂, hdet₁, hupd₂, hupd₁⟩
  · rintro q' ⟨e₂, hact₂, e₁, hact₁, hdet₂, hdet₁, hupd₂, hupd₁⟩
    refine ⟨q'.swap, ?_, by simp⟩
    exact ⟨e₁, hact₁, e₂, hact₂, hdet₁, hdet₂, hupd₁, hupd₂⟩

/-- Synchronous intrusive product is symmetric up to strong bisimilarity. -/
theorem syncProductLTS_swap_bisimilar (M₁ : ReactiveGraph W₁ Act E₁)
    (M₂ : ReactiveGraph W₂ Act E₂) (Γ : IntrusiveEdges E₁ E₂) (p : ProdConfig W₁ E₁ W₂ E₂) :
    Cslib.LTS.Bisimilarity (syncProductLTS M₁ M₂ Γ) (syncProductLTS M₂ M₁ Γ.swap) p p.swap :=
  ⟨fun x y => y = x.swap, rfl, syncProductLTS_swap_isBisimulation M₁ M₂ Γ⟩

/-- Strong bisimilarity is a congruence for the empty-intrusion asynchronous product. -/
theorem asyncProductLTS_empty_bisimilarity_congr
    {W₁ W₂ W₃ W₄ E₁ E₂ E₃ E₄ : Type*}
    {M₁ : ReactiveGraph W₁ Act E₁} {M₂ : ReactiveGraph W₂ Act E₂}
    {M₃ : ReactiveGraph W₃ Act E₃} {M₄ : ReactiveGraph W₄ Act E₄}
    {c₁ : Config W₁ E₁} {c₂ : Config W₂ E₂} {c₃ : Config W₃ E₃} {c₄ : Config W₄ E₄}
    (h₁₃ : Cslib.LTS.Bisimilarity M₁.toLTS M₃.toLTS c₁ c₃)
    (h₂₄ : Cslib.LTS.Bisimilarity M₂.toLTS M₄.toLTS c₂ c₄) :
    Cslib.LTS.Bisimilarity
      (asyncProductLTS M₁ M₂ IntrusiveEdges.empty)
      (asyncProductLTS M₃ M₄ IntrusiveEdges.empty)
      ⟨c₁, c₂⟩ ⟨c₃, c₄⟩ := by
  obtain ⟨r₁, hr₁, hbis₁⟩ := h₁₃
  obtain ⟨r₂, hr₂, hbis₂⟩ := h₂₄
  refine ⟨fun p q => r₁ p.fst q.fst ∧ r₂ p.snd q.snd, ⟨hr₁, hr₂⟩, ?_⟩
  rintro p q ⟨hp₁, hp₂⟩ a
  constructor
  · intro p' htr
    rw [asyncProductLTS_empty_tr_iff] at htr
    rcases htr with ⟨htr₁, hsnd⟩ | ⟨hfst, htr₂⟩
    · obtain ⟨q₁', hq₁', hr₁'⟩ := hbis₁.follow_fst hp₁ htr₁
      refine ⟨⟨q₁', q.snd⟩, ?_, hr₁', hsnd ▸ hp₂⟩
      rw [asyncProductLTS_empty_tr_iff]
      exact Or.inl ⟨hq₁', rfl⟩
    · obtain ⟨q₂', hq₂', hr₂'⟩ := hbis₂.follow_fst hp₂ htr₂
      refine ⟨⟨q.fst, q₂'⟩, ?_, hfst ▸ hp₁, hr₂'⟩
      rw [asyncProductLTS_empty_tr_iff]
      exact Or.inr ⟨rfl, hq₂'⟩
  · intro q' htr
    rw [asyncProductLTS_empty_tr_iff] at htr
    rcases htr with ⟨htr₁, hsnd⟩ | ⟨hfst, htr₂⟩
    · obtain ⟨p₁', hp₁', hr₁'⟩ := hbis₁.follow_snd hp₁ htr₁
      refine ⟨⟨p₁', p.snd⟩, ?_, hr₁', hsnd ▸ hp₂⟩
      rw [asyncProductLTS_empty_tr_iff]
      exact Or.inl ⟨hp₁', rfl⟩
    · obtain ⟨p₂', hp₂', hr₂'⟩ := hbis₂.follow_snd hp₂ htr₂
      refine ⟨⟨p.fst, p₂'⟩, ?_, hfst ▸ hp₁, hr₂'⟩
      rw [asyncProductLTS_empty_tr_iff]
      exact Or.inr ⟨rfl, hp₂'⟩

/-- Strong bisimilarity is a congruence for the empty-intrusion synchronous product. -/
theorem syncProductLTS_empty_bisimilarity_congr
    {W₁ W₂ W₃ W₄ E₁ E₂ E₃ E₄ : Type*}
    {M₁ : ReactiveGraph W₁ Act E₁} {M₂ : ReactiveGraph W₂ Act E₂}
    {M₃ : ReactiveGraph W₃ Act E₃} {M₄ : ReactiveGraph W₄ Act E₄}
    {c₁ : Config W₁ E₁} {c₂ : Config W₂ E₂} {c₃ : Config W₃ E₃} {c₄ : Config W₄ E₄}
    (h₁₃ : Cslib.LTS.Bisimilarity M₁.toLTS M₃.toLTS c₁ c₃)
    (h₂₄ : Cslib.LTS.Bisimilarity M₂.toLTS M₄.toLTS c₂ c₄) :
    Cslib.LTS.Bisimilarity
      (syncProductLTS M₁ M₂ IntrusiveEdges.empty)
      (syncProductLTS M₃ M₄ IntrusiveEdges.empty)
      ⟨c₁, c₂⟩ ⟨c₃, c₄⟩ := by
  obtain ⟨r₁, hr₁, hbis₁⟩ := h₁₃
  obtain ⟨r₂, hr₂, hbis₂⟩ := h₂₄
  refine ⟨fun p q => r₁ p.fst q.fst ∧ r₂ p.snd q.snd, ⟨hr₁, hr₂⟩, ?_⟩
  rintro p q ⟨hp₁, hp₂⟩ a
  constructor
  · intro p' htr
    rw [syncProductLTS_empty_tr_iff] at htr
    obtain ⟨q₁', hq₁', hr₁'⟩ := hbis₁.follow_fst hp₁ htr.1
    obtain ⟨q₂', hq₂', hr₂'⟩ := hbis₂.follow_fst hp₂ htr.2
    refine ⟨⟨q₁', q₂'⟩, ?_, hr₁', hr₂'⟩
    rw [syncProductLTS_empty_tr_iff]
    exact ⟨hq₁', hq₂'⟩
  · intro q' htr
    rw [syncProductLTS_empty_tr_iff] at htr
    obtain ⟨p₁', hp₁', hr₁'⟩ := hbis₁.follow_snd hp₁ htr.1
    obtain ⟨p₂', hp₂', hr₂'⟩ := hbis₂.follow_snd hp₂ htr.2
    refine ⟨⟨p₁', p₂'⟩, ?_, hr₁', hr₂'⟩
    rw [syncProductLTS_empty_tr_iff]
    exact ⟨hp₁', hp₂'⟩

end ProductSemantics

/-! ### Formalization Note: synchronous product intrusive indices (`main.tex:867-874`) -/

section SyncIndexDiscrepancy

variable {W₁ : Type u₁} {W₂ : Type u₂} {Act : Type v} {E₁ : Type w₁} {E₂ : Type w₂}

/-- Literal disjoint-union evaluation of the `α₁'` formula printed in `main.tex:867-869`,
`(α₁ ∪ on(e₁, α₁) ∪ Γ^⊕(e₁)) \ (off(e₁, α₁) ∪ Γ^⊖(e₁))`, over `E₁ ⊕ E₂`. -/
def literalSyncActive₁ (M₁ : ReactiveGraph W₁ Act E₁) (Γ : IntrusiveEdges E₁ E₂)
    (e₁ : E₁) (α₁ : Set E₁) : Set (E₁ ⊕ E₂) :=
  (Sum.inl '' α₁ ∪ Sum.inl '' M₁.on e₁ α₁ ∪
      IntrusiveEdges.intrusiveImage Γ.onEdges (Sum.inl e₁)) \
    (Sum.inl '' M₁.off e₁ α₁ ∪ IntrusiveEdges.intrusiveImage Γ.offEdges (Sum.inl e₁))

/-- Whenever an activating intrusive edge `(e₁, e₂) ∈ Γ^⊕ \ Γ^⊖` leaves `e₁ ∈ E₁`, the literal
formula of `main.tex:867-869` places `Sum.inr e₂` into `α₁'`, escaping `E₁`. -/
theorem literalSyncActive₁_escapes_left (M₁ : ReactiveGraph W₁ Act E₁) (Γ : IntrusiveEdges E₁ E₂)
    (e₁ : E₁) (e₂ : E₂) (α₁ : Set E₁)
    (hon : e₂ ∈ Γ.onFrom₁ e₁) (hnotoff : e₂ ∉ Γ.offFrom₁ e₁) :
    Sum.inr e₂ ∈ literalSyncActive₁ M₁ Γ e₁ α₁ ∧
      Sum.inr e₂ ∉ Set.range (Sum.inl : E₁ → E₁ ⊕ E₂) := by
  refine ⟨⟨Or.inr ⟨e₂, hon, rfl⟩, ?_⟩, ?_⟩
  · rintro (⟨_, _, h⟩ | ⟨e₂', he₂', h⟩)
    · cases h
    · injection h with hEq
      subst hEq
      exact hnotoff he₂'
  · rintro ⟨_, h⟩
    cases h

/-- In the literal formula of `main.tex:867-869`, any active edge `e₁' ∈ α₁ \ off₁(e₁, α₁)` remains
in `α₁'` even when `e₂` carries a deactivating intrusive edge `(e₂, e₁') ∈ Γ^⊖`, so cross-machine
deactivation from `M₂` to `M₁` has no effect. -/
theorem literalSyncActive₁_misses_cross_deactivation (M₁ : ReactiveGraph W₁ Act E₁)
    (Γ : IntrusiveEdges E₁ E₂) (e₁ e₁' : E₁) (α₁ : Set E₁)
    (hact : e₁' ∈ α₁) (hnotoff : e₁' ∉ M₁.off e₁ α₁) :
    Sum.inl e₁' ∈ literalSyncActive₁ M₁ Γ e₁ α₁ := by
  refine ⟨Or.inl (Or.inl ⟨e₁', hact, rfl⟩), ?_⟩
  rintro (⟨e₁'', he₁'', h⟩ | ⟨_, _, h⟩)
  · injection h with hEq
    subst hEq
    exact hnotoff he₁''
  · cases h

/-- Concrete non-degenerate pair of two-state reactive graphs witnessing both failure modes of the
literal `main.tex:867-869` synchronous update formula (`α₁'` escapes `E₁` and ignores deactivations
from `e₂`), contrasted with the repaired `syncUpdate₁`. -/
theorem literalSyncActive₁_concrete_counterexample :
    ∃ (M₁ M₂ : ReactiveGraph Bool Unit Bool) (Γ : IntrusiveEdges Bool Bool),
      M₁.detail false = Sum.inl (false, (), true) ∧
      M₂.detail false = Sum.inl (false, (), true) ∧
      false ∈ M₁.initActive ∧ false ∈ M₂.initActive ∧
      (Sum.inr true ∈ literalSyncActive₁ M₁ Γ false M₁.initActive ∧
        Sum.inr true ∉ Set.range (Sum.inl : Bool → Bool ⊕ Bool)) ∧
      (Sum.inl false ∈ literalSyncActive₁ M₁ Γ false M₁.initActive ∧
        false ∉ syncUpdate₁ M₁ Γ false false M₁.initActive) := by
  let mkG : ReactiveGraph Bool Unit Bool :=
    { groundEdges := {(false, (), true), (true, (), false)}
      onEdges := ∅
      offEdges := ∅
      detail := fun b => if b then Sum.inl (true, (), false) else Sum.inl (false, (), true)
      detail_injective := by
        intro i j h
        cases i <;> cases j <;> simp_all
      detail_mem := by
        intro i
        cases i <;> simp
      initState := false
      initActive := Set.univ }
  let Γ : IntrusiveEdges Bool Bool :=
    { onEdges := {Sum.inl (false, true)}
      offEdges := {Sum.inr (false, false)} }
  refine ⟨mkG, mkG, Γ, rfl, rfl, trivial, trivial, ?_, ?_⟩
  · exact literalSyncActive₁_escapes_left mkG Γ false true Set.univ
      (by simp [Γ, IntrusiveEdges.onFrom₁]) (by simp [Γ, IntrusiveEdges.offFrom₁])
  · refine ⟨literalSyncActive₁_misses_cross_deactivation mkG Γ false false Set.univ trivial ?_, ?_⟩
    · simp [ReactiveGraph.mem_off_iff, mkG]
    · simp [syncUpdate₁, Γ, IntrusiveEdges.offFrom₂]

/-- Non-vacuity witness for `syncProductLTS` with both activating and deactivating cross-machine
intrusive edges, showing that firing `(false, false)` activates `true` in `M₂` and deactivates
`false` in `M₁`. -/
theorem syncProductLTS_nonempty_intrusive_step :
    ∃ (M₁ M₂ : ReactiveGraph Bool Unit Bool) (Γ : IntrusiveEdges Bool Bool)
      (p' : ProdConfig Bool Bool Bool Bool),
      (syncProductLTS M₁ M₂ Γ).Tr (initProdConfig M₁ M₂) () p' ∧
      false ∉ p'.fst.active ∧
      true ∈ p'.snd.active := by
  let mkG : Set Bool → ReactiveGraph Bool Unit Bool := fun initAct =>
    { groundEdges := {(false, (), true), (true, (), false)}
      onEdges := ∅
      offEdges := ∅
      detail := fun b => if b then Sum.inl (true, (), false) else Sum.inl (false, (), true)
      detail_injective := by
        intro i j h
        cases i <;> cases j <;> simp_all
      detail_mem := by
        intro i
        cases i <;> simp
      initState := false
      initActive := initAct }
  let M₁ := mkG {false}
  let M₂ := mkG {false}
  let Γ : IntrusiveEdges Bool Bool :=
    { onEdges := {Sum.inl (false, true)}
      offEdges := {Sum.inr (false, false)} }
  let p' : ProdConfig Bool Bool Bool Bool :=
    ⟨⟨true, syncUpdate₁ M₁ Γ false false M₁.initActive⟩,
     ⟨true, syncUpdate₂ M₂ Γ false false M₂.initActive⟩⟩
  refine ⟨M₁, M₂, Γ, p', ?_, ?_, ?_⟩
  · refine ⟨false, ?_, false, ?_, ?_, ?_, ?_, ?_⟩
    · simp [M₁, mkG]
    · simp [M₂, mkG]
    · simp [p', M₁, mkG]
    · simp [p', M₂, mkG]
    · simp [p']
    · simp [p']
  · simp [p', syncUpdate₁, Γ, IntrusiveEdges.offFrom₂]
  · simp [p', syncUpdate₂, Γ, IntrusiveEdges.onFrom₁, IntrusiveEdges.offFrom₁,
      ReactiveGraph.mem_off_iff, M₂, mkG]

end SyncIndexDiscrepancy

end Papers.arxiv_2407_14705
