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

public import Papers.arxiv_2601_03768.Soundness

/-!
# System Capless: Capability-Tracked Small-Step and Big-Step Semantics (§2.3)

This module formalizes the dual operational semantics described in §2.3 of `arXiv:2601.03768`
(`main.tex:413-599`): a capability-bearing heap model (`Memory`), capability-tracked small-step
reduction (`Step C m₁ e₁ m₂ e₂`), and big-step evaluation (`Eval C m e Q`), together with all
named theorems and helper lemmas exhibited in §2.3 and a bridge to Appendix A's `Red`.

## Main definitions

* `MemCell`, `Memory`: heap cells holding immutable values (`val v`), active capability tokens
  (`cap`), or masked capabilities (`maskedCap`), with `Memory.subsumes`, `Memory.extendVal`,
  `Memory.extendCap`, and `Memory.masked_caps`.
* `Step`: capability-tracked small-step reduction `Step C m₁ e₁ m₂ e₂`.
* `StepStar`: reflexive-transitive closure of `Step C`.
* `Eval`: big-step evaluation `Eval C m e Q` with continuation-style postconditions.

## Main results

* `step_val_absurd`, `step_var_absurd`, `step_memory_monotonic`, `eval_ans_holds_post`
  (`main.tex:444-484`).
* `step_preserves_eval` (`main.tex:428-431`).
* `step_masked` (`main.tex:512-514`) and `stepStar_masked`.
* `eval_exists_answer` (`main.tex:585-587`) and `eval_exists_answer_steps`.
* `Eval.mono_cap`, `Eval.mono_post`, `Step.toRed`, and `StepStar.toRedStar`.
-/

public section

namespace Papers.arxiv_2601_03768

open Cslib Cslib.LambdaCalculus.LocallyNameless

universe u

variable {Var : Type u}

/-! ### Explicit Heap Model (`Memory`) -/

/-- A runtime heap cell in `Memory`: an immutable allocated value, an active capability cell,
or a masked capability cell produced by `Memory.masked_caps`. -/
inductive MemCell (Var : Type u) : Type u
  /-- Immutable value binding `val x ↦ v`. -/
  | val (v : Term Var)
  /-- Active capability cell `cap k`. -/
  | cap
  /-- Capability cell hidden by masking outside the active capability budget. -/
  | maskedCap

/-- Explicit heap state (`main.tex:398, 414-529`), wrapping a `Context Var (MemCell Var)`. -/
@[ext] structure Memory (Var : Type u) : Type u where
  /-- Association list of allocated heap cells. -/
  cells : Cslib.LambdaCalculus.LocallyNameless.Context Var (MemCell Var)

/-- Postcondition predicate on evaluated answers and resulting memory states (`Q e m`). -/
abbrev Post (Var : Type u) : Type u :=
  Term Var → Memory Var → Prop

namespace Memory

/-- The empty memory. -/
@[expose] def empty : Memory Var := ⟨[]⟩

/-- Allocate a fresh value binding `val l ↦ v` in memory. -/
@[expose] def extendVal (m : Memory Var) (l : Var) (v : Term Var) : Memory Var :=
  ⟨⟨l, .val v⟩ :: m.cells⟩

/-- Allocate a fresh active capability cell `cap k` in memory. -/
@[expose] def extendCap (m : Memory Var) (k : Var) : Memory Var :=
  ⟨⟨k, .cap⟩ :: m.cells⟩

/-- Extract pure value bindings from a cell list (dropping capability cells). -/
@[expose] def cellsToStore : Context Var (MemCell Var) → Store Var
  | [] => []
  | ⟨l, .val v⟩ :: tl => ⟨l, v⟩ :: cellsToStore tl
  | ⟨_, .cap⟩ :: tl => cellsToStore tl
  | ⟨_, .maskedCap⟩ :: tl => cellsToStore tl

/-- Extract the pure value store from a memory. -/
@[expose] def toStore (m : Memory Var) : Store Var :=
  cellsToStore m.cells

/-- Predicate asserting a cell list contains only value bindings. -/
@[expose] def CellsPureVal : Context Var (MemCell Var) → Prop
  | [] => True
  | ⟨_, .val _⟩ :: tl => CellsPureVal tl
  | ⟨_, .cap⟩ :: _ => False
  | ⟨_, .maskedCap⟩ :: _ => False

/-- Predicate asserting a memory contains only immutable value bindings (no capability cells). -/
@[expose] def IsPureVal (m : Memory Var) : Prop :=
  CellsPureVal m.cells

/-- Pure value-only cell lists preserve keys under `cellsToStore`. -/
theorem keys_cellsToStore {cs : Context Var (MemCell Var)} (hp : CellsPureVal cs) :
    (cellsToStore cs).keys = cs.keys := by
  induction cs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨k, cell⟩
    cases cell with
    | val v => simp [cellsToStore, List.keys_cons, ih hp]
    | cap => exact False.elim hp
    | maskedCap => exact False.elim hp

end Memory

section MemoryOps

variable [DecidableEq Var]

namespace Memory

/-- Look up the cell bound at location `x` in memory `m`. -/
@[expose] def dlookup (m : Memory Var) (x : Var) : Option (MemCell Var) :=
  m.cells.dlookup x

/-- Allocated domain of memory `m`. -/
@[expose] def dom (m : Memory Var) : Finset Var :=
  Context.dom m.cells

/-- Lookup in the empty memory is always `none`. -/
@[simp] theorem dlookup_empty (x : Var) : (empty : Memory Var).dlookup x = none := rfl

/-- The allocated domain of the empty memory is `∅`. -/
@[simp] theorem dom_empty : (empty : Memory Var).dom = ∅ := by
  simp [dom, empty]

/-- Lookup at the newly allocated value location returns `some (.val v)`. -/
@[simp] theorem dlookup_extendVal_self (m : Memory Var) (l : Var) (v : Term Var) :
    (m.extendVal l v).dlookup l = some (.val v) := by
  simp [extendVal, dlookup]

/-- Lookup at a location distinct from a newly allocated value delegates to `m`. -/
theorem dlookup_extendVal_ne (m : Memory Var) {l x : Var} (v : Term Var) (h : x ≠ l) :
    (m.extendVal l v).dlookup x = m.dlookup x := by
  simp [extendVal, dlookup, List.dlookup, Ne.symm h]

/-- Lookup at a newly allocated capability location returns `some .cap`. -/
@[simp] theorem dlookup_extendCap_self (m : Memory Var) (k : Var) :
    (m.extendCap k).dlookup k = some .cap := by
  simp [extendCap, dlookup]

/-- Lookup at a location distinct from a newly allocated capability delegates to `m`. -/
theorem dlookup_extendCap_ne (m : Memory Var) {k x : Var} (h : x ≠ k) :
    (m.extendCap k).dlookup x = m.dlookup x := by
  simp [extendCap, dlookup, List.dlookup, Ne.symm h]

/-- Memory subsumption `m₂.subsumes m₁`: every cell bound in `m₁` remains identically bound
in `m₂`. -/
@[expose] def subsumes (m₂ m₁ : Memory Var) : Prop :=
  ∀ x cell, cell ∈ m₁.dlookup x → cell ∈ m₂.dlookup x

/-- Reflexivity of memory subsumption. -/
theorem subsumes_refl (m : Memory Var) : m.subsumes m :=
  fun _ _ h => h

/-- Transitivity of memory subsumption. -/
theorem subsumes_trans {m₁ m₂ m₃ : Memory Var}
    (h₂₃ : m₃.subsumes m₂) (h₁₂ : m₂.subsumes m₁) : m₃.subsumes m₁ :=
  fun x cell h => h₂₃ x cell (h₁₂ x cell h)

private theorem mem_dom_of_mem_dlookup_cells {cs : Context Var (MemCell Var)} {x : Var}
    {cell : MemCell Var} (h : cell ∈ cs.dlookup x) : x ∈ Context.dom cs := by
  induction cs with
  | nil => simp [List.dlookup] at h
  | cons p tl ih =>
    rcases p with ⟨k, val⟩
    by_cases hxk : x = k
    · subst hxk; simp
    · have h' : cell ∈ tl.dlookup x := by simpa [List.dlookup, Ne.symm hxk] using h
      exact mem_ctxDom_cons.mpr (Or.inr (ih h'))

/-- Fresh value allocation subsumes the prior memory. -/
theorem subsumes_extendVal {m : Memory Var} {l : Var} {v : Term Var}
    (hl : l ∉ m.dom) : (m.extendVal l v).subsumes m := by
  intro x cell hx
  have hxl : x ≠ l := fun heq => hl (heq ▸ mem_dom_of_mem_dlookup_cells hx)
  simp only [extendVal, dlookup, List.dlookup, Ne.symm hxl, ↓reduceDIte]
  exact hx

/-- Fresh capability allocation subsumes the prior memory. -/
theorem subsumes_extendCap {m : Memory Var} {k : Var}
    (hk : k ∉ m.dom) : (m.extendCap k).subsumes m := by
  intro x cell hx
  have hxk : x ≠ k := fun heq => hk (heq ▸ mem_dom_of_mem_dlookup_cells hx)
  simp only [extendCap, dlookup, List.dlookup, Ne.symm hxk, ↓reduceDIte]
  exact hx

/-- Recursive masking of capability cells outside `C`. -/
@[expose] def maskedCells (C : CaptureSet Var) :
    Context Var (MemCell Var) → Context Var (MemCell Var)
  | [] => []
  | ⟨k, .cap⟩ :: tl =>
    (if Capture.tvar k ∈ C then ⟨k, .cap⟩ else ⟨k, .maskedCap⟩) :: maskedCells C tl
  | ⟨k, cell⟩ :: tl => ⟨k, cell⟩ :: maskedCells C tl

/-- Hide all capability cells outside the capability set `C`, preserving value bindings and
the allocated domain (`main.tex:512-529`). -/
@[expose] def masked_caps (m : Memory Var) (C : CaptureSet Var) : Memory Var :=
  ⟨maskedCells C m.cells⟩

/-- Masking preserves the keys of a cell list. -/
theorem keys_maskedCells (C : CaptureSet Var) (cs : Context Var (MemCell Var)) :
    (maskedCells C cs).keys = cs.keys := by
  induction cs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨k, cell⟩
    cases cell with
    | val v => simp [maskedCells, List.keys_cons, ih]
    | cap =>
      by_cases h : Capture.tvar k ∈ C <;> simp [maskedCells, h, List.keys_cons, ih]
    | maskedCap => simp [maskedCells, List.keys_cons, ih]

/-- Masking preserves the allocated memory domain. -/
theorem dom_masked_caps (m : Memory Var) (C : CaptureSet Var) :
    (m.masked_caps C).dom = m.dom := by
  simp [dom, masked_caps, keys_maskedCells]

/-- Masking commutes with `extendVal`. -/
theorem masked_caps_extendVal (m : Memory Var) (C : CaptureSet Var) (l : Var) (v : Term Var) :
    (m.extendVal l v).masked_caps C = (m.masked_caps C).extendVal l v :=
  rfl

/-- Value lookups in a cell list are preserved by `maskedCells`. -/
theorem dlookup_val_maskedCells {C : CaptureSet Var} {cs : Context Var (MemCell Var)}
    {x : Var} {v : Term Var} :
    MemCell.val v ∈ (maskedCells C cs).dlookup x ↔ MemCell.val v ∈ cs.dlookup x := by
  induction cs with
  | nil => simp [maskedCells, List.dlookup]
  | cons p tl ih =>
    rcases p with ⟨k, cell⟩
    by_cases hxk : x = k
    · subst hxk
      cases cell with
      | val w => simp [maskedCells, List.dlookup]
      | cap => by_cases h : Capture.tvar x ∈ C <;> simp [maskedCells, h, List.dlookup]
      | maskedCap => simp [maskedCells, List.dlookup]
    · cases cell with
      | val w => simp [maskedCells, List.dlookup, Ne.symm hxk, ih]
      | cap =>
        by_cases h : Capture.tvar k ∈ C <;> simp [maskedCells, h, List.dlookup, Ne.symm hxk, ih]
      | maskedCap => simp [maskedCells, List.dlookup, Ne.symm hxk, ih]

/-- Value lookups are preserved by `masked_caps`. -/
theorem dlookup_val_masked_caps {m : Memory Var} {C : CaptureSet Var} {x : Var} {v : Term Var} :
    MemCell.val v ∈ (m.masked_caps C).dlookup x ↔ MemCell.val v ∈ m.dlookup x :=
  dlookup_val_maskedCells

/-- Active capability lookups in a cell list survive `maskedCells C` iff the capability
belongs to `C`. -/
theorem dlookup_cap_maskedCells {C : CaptureSet Var} {cs : Context Var (MemCell Var)} {k : Var} :
    MemCell.cap ∈ (maskedCells C cs).dlookup k ↔
      MemCell.cap ∈ cs.dlookup k ∧ Capture.tvar k ∈ C := by
  induction cs with
  | nil => simp [maskedCells, List.dlookup]
  | cons p tl ih =>
    rcases p with ⟨j, cell⟩
    by_cases hkj : k = j
    · subst hkj
      cases cell with
      | val w => simp [maskedCells, List.dlookup]
      | cap => by_cases h : Capture.tvar k ∈ C <;> simp [maskedCells, h, List.dlookup]
      | maskedCap => simp [maskedCells, List.dlookup]
    · cases cell with
      | val w => simp [maskedCells, List.dlookup, Ne.symm hkj, ih]
      | cap =>
        by_cases h : Capture.tvar j ∈ C <;> simp [maskedCells, h, List.dlookup, Ne.symm hkj, ih]
      | maskedCap => simp [maskedCells, List.dlookup, Ne.symm hkj, ih]

/-- Active capability lookups survive `masked_caps C` iff the capability belongs to `C`. -/
theorem dlookup_cap_masked_caps {m : Memory Var} {C : CaptureSet Var} {k : Var} :
    MemCell.cap ∈ (m.masked_caps C).dlookup k ↔
      MemCell.cap ∈ m.dlookup k ∧ Capture.tvar k ∈ C :=
  dlookup_cap_maskedCells

/-- An active capability outside `C` becomes `MemCell.maskedCap` under `masked_caps C`. -/
theorem dlookup_maskedCap_masked_caps {m : Memory Var} {C : CaptureSet Var} {k : Var}
    (hk : MemCell.cap ∈ m.dlookup k) (hnot : Capture.tvar k ∉ C) :
    MemCell.maskedCap ∈ (m.masked_caps C).dlookup k := by
  rcases m with ⟨cs⟩
  change MemCell.cap ∈ cs.dlookup k at hk
  change MemCell.maskedCap ∈ (maskedCells C cs).dlookup k
  induction cs with
  | nil => simp [List.dlookup] at hk
  | cons p tl ih =>
    rcases p with ⟨j, cell⟩
    by_cases hkj : k = j
    · subst hkj
      cases cell with
      | val w => simp [List.dlookup] at hk
      | cap => simp [maskedCells, hnot]
      | maskedCap => simp [List.dlookup] at hk
    · have hk' : MemCell.cap ∈ tl.dlookup k := by simpa [List.dlookup, Ne.symm hkj] using hk
      cases cell with
      | val w => simpa [maskedCells, List.dlookup, Ne.symm hkj] using ih hk'
      | cap =>
        by_cases h : Capture.tvar j ∈ C <;>
          simpa [maskedCells, h, List.dlookup, Ne.symm hkj] using ih hk'
      | maskedCap => simpa [maskedCells, List.dlookup, Ne.symm hkj] using ih hk'

/-- On pure value-only memories, `toStore` preserves domains. -/
theorem dom_toStore_of_isPureVal {m : Memory Var} (hp : m.IsPureVal) :
    Context.dom m.toStore = m.dom := by
  simp [toStore, dom, keys_cellsToStore hp]

/-- On pure value-only memories, value lookups coincide with `toStore` lookups. -/
theorem dlookup_toStore_of_isPureVal {m : Memory Var} (hp : m.IsPureVal) {x : Var} {v : Term Var} :
    v ∈ m.toStore.dlookup x ↔ MemCell.val v ∈ m.dlookup x := by
  rcases m with ⟨cs⟩
  change v ∈ (cellsToStore cs).dlookup x ↔ MemCell.val v ∈ cs.dlookup x
  induction cs with
  | nil => simp [cellsToStore, List.dlookup]
  | cons p tl ih =>
    rcases p with ⟨k, cell⟩
    cases cell with
    | val w =>
      by_cases hxk : x = k
      · subst hxk; simp [cellsToStore, List.dlookup]
      · simp [cellsToStore, List.dlookup, Ne.symm hxk, ih hp]
    | cap => exact False.elim hp
    | maskedCap => exact False.elim hp

/-- Pure value-only memories contain no active capability cells. -/
theorem not_cap_of_isPureVal {m : Memory Var} (hp : m.IsPureVal) {k : Var}
    (hk : MemCell.cap ∈ m.dlookup k) : False := by
  rcases m with ⟨cs⟩
  change MemCell.cap ∈ cs.dlookup k at hk
  induction cs with
  | nil => simp [List.dlookup] at hk
  | cons p tl ih =>
    rcases p with ⟨j, cell⟩
    cases cell with
    | val w =>
      by_cases hkj : k = j
      · subst hkj; simp [List.dlookup] at hk
      · exact ih hp (by simpa [List.dlookup, Ne.symm hkj] using hk)
    | cap => exact hp
    | maskedCap => exact hp

end Memory

/-! ### Capability-Tracked Small-Step Semantics (`Step`) -/

/-- Capability-tracked small-step reduction `Step C m₁ e₁ m₂ e₂` (`§2.3`, `main.tex:417-529`). -/
inductive Step (C : CaptureSet Var) :
    Memory Var → Term Var → Memory Var → Term Var → Prop
  /-- Term application of a heap-allocated closure (`apply`). -/
  | step_apply {m : Memory Var} {x y T t} :
      MemCell.val (.abs T t) ∈ m.dlookup x →
      Step C m (.app (.fvar x) (.fvar y)) m (t.openTmVar 0 y)
  /-- Type application of a heap-allocated type abstraction (`tapply`). -/
  | step_tapply {m : Memory Var} {x S S' t} :
      MemCell.val (.tabs S t) ∈ m.dlookup x →
      Step C m (.tapp (.fvar x) S') m (t.openTy 0 S')
  /-- Capture application of a heap-allocated capture abstraction (`capply`). -/
  | step_capply {m : Memory Var} {x B D t} :
      MemCell.val (.cabs B t) ∈ m.dlookup x →
      Step C m (.capp (.fvar x) D) m (t.openCapt 0 D)
  /-- Capability invocation: invoking a capability cell `k` requires `k` to be active in `m`
  and authorized by the capability budget `C` (`main.tex:448, 520-529`). -/
  | step_invoke {m : Memory Var} {k y} :
      MemCell.cap ∈ m.dlookup k →
      Capture.tvar k ∈ C →
      Step C m (.app (.fvar k) (.fvar y)) m (.var (.fvar y))
  /-- Congruence step in the scrutinee of a `let`-binding (`step_ctx_letin`). -/
  | step_ctx_letin {m₁ m₂ : Memory Var} {t₁ t₂ u} :
      Step C m₁ t₁ m₂ t₂ →
      Step C m₁ (.letin t₁ u) m₂ (.letin t₂ u)
  /-- Variable `let`-binding elimination (`step_rename`). -/
  | step_rename {m : Memory Var} {y u} :
      Step C m (.letin (.var (.fvar y)) u) m (u.openTmVar 0 y)
  /-- Value allocation into memory (`step_lift`). -/
  | step_lift {m : Memory Var} {v u l} :
      v.IsVal → l ∉ m.dom →
      Step C m (.letin v u) (m.extendVal l v) (u.openTmVar 0 l)
  /-- Congruence step in the scrutinee of an existential unpack (`step_ctx_unpack`). -/
  | step_ctx_unpack {m₁ m₂ : Memory Var} {t₁ t₂ u} :
      Step C m₁ t₁ m₂ t₂ →
      Step C m₁ (.unpack t₁ u) m₂ (.unpack t₂ u)
  /-- Existential unpack elimination (`step_rename_e`). -/
  | step_rename_e {m : Memory Var} {D y u} :
      Step C m (.unpack (.pack D (.fvar y)) u) m ((u.openCapt 0 D).openTmVar 0 y)

/-- Multi-step capability-tracked reduction via `Relation.ReflTransGen`. -/
abbrev StepStar (C : CaptureSet Var) :
    (Memory Var × Term Var) → (Memory Var × Term Var) → Prop :=
  Relation.ReflTransGen fun c₁ c₂ => Step C c₁.1 c₁.2 c₂.1 c₂.2

/-- Values cannot take a small-step reduction (`main.tex:444, 454`). -/
theorem step_val_absurd {C : CaptureSet Var} {m₁ m₂ : Memory Var} {v e₂ : Term Var}
    (hv : v.IsVal) (hstep : Step C m₁ v m₂ e₂) : False := by
  cases hv <;> cases hstep

/-- Variables cannot take a small-step reduction (`main.tex:446, 454`). -/
theorem step_var_absurd {C : CaptureSet Var} {m₁ m₂ : Memory Var} {x : TmVar Var} {e₂ : Term Var}
    (hstep : Step C m₁ (.var x) m₂ e₂) : False := by
  cases hstep

/-- Answers cannot take a small-step reduction. -/
theorem step_ans_absurd {C : CaptureSet Var} {m₁ m₂ : Memory Var} {a e₂ : Term Var}
    (ha : a.IsAns) (hstep : Step C m₁ a m₂ e₂) : False := by
  cases ha with
  | var _ => exact step_var_absurd hstep
  | val hv => exact step_val_absurd hv hstep

/-- Small-step reduction grows memory monotonically (`main.tex:474, 482`). -/
theorem step_memory_monotonic {C : CaptureSet Var} {m₁ m₂ : Memory Var} {e₁ e₂ : Term Var}
    (hstep : Step C m₁ e₁ m₂ e₂) : m₂.subsumes m₁ := by
  induction hstep with
  | step_apply _ | step_tapply _ | step_capply _ | step_invoke _ _
  | step_rename | step_rename_e => exact Memory.subsumes_refl _
  | step_lift _ hl => exact Memory.subsumes_extendVal hl
  | step_ctx_letin _ ih | step_ctx_unpack _ ih => exact ih

/-- Small-step reduction is monotone in the capability budget `C`. -/
theorem Step.mono_cap {C₁ C₂ : CaptureSet Var} {m₁ m₂ : Memory Var} {e₁ e₂ : Term Var}
    (hsub : C₁ ⊆ C₂) (hstep : Step C₁ m₁ e₁ m₂ e₂) : Step C₂ m₁ e₁ m₂ e₂ := by
  induction hstep with
  | step_apply hm => exact .step_apply hm
  | step_tapply hm => exact .step_tapply hm
  | step_capply hm => exact .step_capply hm
  | step_invoke hk hC => exact .step_invoke hk (hsub hC)
  | step_ctx_letin _ ih => exact .step_ctx_letin ih
  | step_rename => exact .step_rename
  | step_lift hv hl => exact .step_lift hv hl
  | step_ctx_unpack _ ih => exact .step_ctx_unpack ih
  | step_rename_e => exact .step_rename_e

/-- Capability masking theorem (`§2.3.2`, `main.tex:512-514`): any step using capabilities
within `C` remains valid after hiding all capabilities outside `C`. -/
theorem step_masked {C : CaptureSet Var} {m1 m2 : Memory Var} {e1 e2 : Term Var}
    (hstep : Step C m1 e1 m2 e2) :
    Step C (m1.masked_caps C) e1 (m2.masked_caps C) e2 := by
  induction hstep with
  | step_apply hm => exact .step_apply (Memory.dlookup_val_masked_caps.mpr hm)
  | step_tapply hm => exact .step_tapply (Memory.dlookup_val_masked_caps.mpr hm)
  | step_capply hm => exact .step_capply (Memory.dlookup_val_masked_caps.mpr hm)
  | step_invoke hk hC =>
    exact .step_invoke (Memory.dlookup_cap_masked_caps.mpr ⟨hk, hC⟩) hC
  | step_ctx_letin _ ih => exact .step_ctx_letin ih
  | step_rename => exact .step_rename
  | step_lift hv hl =>
    rw [Memory.masked_caps_extendVal]
    exact .step_lift hv (by rwa [Memory.dom_masked_caps])
  | step_ctx_unpack _ ih => exact .step_ctx_unpack ih
  | step_rename_e => exact .step_rename_e

/-- Multi-step capability masking corollary: hiding all capabilities outside `C` preserves
any multi-step `StepStar C` execution. -/
theorem stepStar_masked {C : CaptureSet Var} {m₁ m₂ : Memory Var} {e₁ e₂ : Term Var}
    (hstar : StepStar C (m₁, e₁) (m₂, e₂)) :
    StepStar C (m₁.masked_caps C, e₁) (m₂.masked_caps C, e₂) := by
  generalize hc₁ : (m₁, e₁) = c₁ at hstar
  generalize hc₂ : (m₂, e₂) = c₂ at hstar
  induction hstar generalizing m₁ e₁ m₂ e₂ with
  | refl => cases hc₁.trans hc₂.symm; exact .refl
  | @tail c_mid c_end _ hstep ih =>
    subst hc₁; subst hc₂
    exact .tail (ih rfl rfl) (step_masked hstep)

/-- Congruence lifting of `StepStar` under `Term.letin`. -/
theorem stepStar_ctx_letin {C : CaptureSet Var} {m₁ m₂ : Memory Var} {t₁ t₂ u : Term Var}
    (hstar : StepStar C (m₁, t₁) (m₂, t₂)) :
    StepStar C (m₁, .letin t₁ u) (m₂, .letin t₂ u) := by
  generalize hc₁ : (m₁, t₁) = c₁ at hstar
  generalize hc₂ : (m₂, t₂) = c₂ at hstar
  induction hstar generalizing m₁ t₁ m₂ t₂ with
  | refl => cases hc₁.trans hc₂.symm; exact .refl
  | @tail c_mid c_end _ hstep ih =>
    subst hc₁; subst hc₂
    exact .tail (ih rfl rfl) (.step_ctx_letin hstep)

/-- Congruence lifting of `StepStar` under `Term.unpack`. -/
theorem stepStar_ctx_unpack {C : CaptureSet Var} {m₁ m₂ : Memory Var} {t₁ t₂ u : Term Var}
    (hstar : StepStar C (m₁, t₁) (m₂, t₂)) :
    StepStar C (m₁, .unpack t₁ u) (m₂, .unpack t₂ u) := by
  generalize hc₁ : (m₁, t₁) = c₁ at hstar
  generalize hc₂ : (m₂, t₂) = c₂ at hstar
  induction hstar generalizing m₁ t₁ m₂ t₂ with
  | refl => cases hc₁.trans hc₂.symm; exact .refl
  | @tail c_mid c_end _ hstep ih =>
    subst hc₁; subst hc₂
    exact .tail (ih rfl rfl) (.step_ctx_unpack hstep)

/-- Bridge to Appendix A (`fig:reduction`): on pure value-only memories, every `Step C` step
projects faithfully to a `Red` step on `m.toStore` and preserves purity. -/
theorem Step.toRed {C : CaptureSet Var} {m₁ m₂ : Memory Var} {e₁ e₂ : Term Var}
    (hp : m₁.IsPureVal) (hstep : Step C m₁ e₁ m₂ e₂) :
    m₂.IsPureVal ∧ Red m₁.toStore e₁ m₂.toStore e₂ := by
  induction hstep with
  | step_apply hm =>
    exact ⟨hp, .apply (Ψ := .hole) ((Memory.dlookup_toStore_of_isPureVal hp).mpr hm)⟩
  | step_tapply hm =>
    exact ⟨hp, .tapply (Ψ := .hole) ((Memory.dlookup_toStore_of_isPureVal hp).mpr hm)⟩
  | step_capply hm =>
    exact ⟨hp, .capply (Ψ := .hole) ((Memory.dlookup_toStore_of_isPureVal hp).mpr hm)⟩
  | step_invoke hk _ => exact False.elim (Memory.not_cap_of_isPureVal hp hk)
  | step_ctx_letin _ ih =>
    rcases ih with ⟨hp', hred⟩
    exact ⟨hp', hred.lift_letin _⟩
  | step_rename => exact ⟨hp, .rename (Ψ := .hole)⟩
  | step_lift hv hl =>
    exact ⟨hp, .lift (Ψ := .hole) hv (by rwa [Memory.dom_toStore_of_isPureVal hp])⟩
  | step_ctx_unpack _ ih =>
    rcases ih with ⟨hp', hred⟩
    exact ⟨hp', hred.lift_unpack _⟩
  | step_rename_e => exact ⟨hp, .rename_e (Ψ := .hole)⟩

/-- Multi-step bridge to Appendix A: on pure value-only memories, `StepStar` projects to
`RedStar`. -/
theorem StepStar.toRedStar {C : CaptureSet Var} {m₁ m₂ : Memory Var} {e₁ e₂ : Term Var}
    (hp : m₁.IsPureVal) (hstar : StepStar C (m₁, e₁) (m₂, e₂)) :
    m₂.IsPureVal ∧ RedStar (m₁.toStore, e₁) (m₂.toStore, e₂) := by
  generalize hc₁ : (m₁, e₁) = c₁ at hstar
  generalize hc₂ : (m₂, e₂) = c₂ at hstar
  induction hstar generalizing m₁ e₁ m₂ e₂ with
  | refl => cases hc₁.trans hc₂.symm; exact ⟨hp, .refl⟩
  | @tail c_mid c_end _ hstep ih =>
    subst hc₁; subst hc₂
    rcases ih hp rfl rfl with ⟨hp_mid, hred_mid⟩
    rcases hstep.toRed hp_mid with ⟨hp_end, hred_step⟩
    exact ⟨hp_end, .tail hred_mid hred_step⟩

/-! ### Continuation-Style Big-Step Evaluation (`Eval`) -/

/-- Big-step capability-tracked evaluation `Eval C m e Q` (`§2.3`, `main.tex:414-485, 585-593`):
expression `e` in memory `m` evaluates under capability budget `C` to an answer satisfying
postcondition `Q`. -/
inductive Eval (C : CaptureSet Var) : Memory Var → Term Var → Post Var → Prop
  /-- Value answer (`eval_val`). -/
  | eval_val {m : Memory Var} {v Q} : v.IsVal → Q v m → Eval C m v Q
  /-- Variable answer (`eval_var`). -/
  | eval_var {m : Memory Var} {x Q} : Q (.var x) m → Eval C m (.var x) Q
  /-- Term closure application (`eval_apply`). -/
  | eval_apply {m : Memory Var} {x y T t Q} :
      MemCell.val (.abs T t) ∈ m.dlookup x →
      Eval C m (t.openTmVar 0 y) Q →
      Eval C m (.app (.fvar x) (.fvar y)) Q
  /-- Type abstraction application (`eval_tapply`). -/
  | eval_tapply {m : Memory Var} {x S S' t Q} :
      MemCell.val (.tabs S t) ∈ m.dlookup x →
      Eval C m (t.openTy 0 S') Q →
      Eval C m (.tapp (.fvar x) S') Q
  /-- Capture abstraction application (`eval_capply`). -/
  | eval_capply {m : Memory Var} {x B D t Q} :
      MemCell.val (.cabs B t) ∈ m.dlookup x →
      Eval C m (t.openCapt 0 D) Q →
      Eval C m (.capp (.fvar x) D) Q
  /-- Capability invocation (`eval_invoke`, `main.tex:448`). -/
  | eval_invoke {m : Memory Var} {k y Q} :
      MemCell.cap ∈ m.dlookup k →
      Capture.tvar k ∈ C →
      Q (.var (.fvar y)) m →
      Eval C m (.app (.fvar k) (.fvar y)) Q
  /-- Let-binding sequencing (`eval_letin`, `main.tex:470-478`). -/
  | eval_letin {m : Memory Var} {e₁ e₂ Q₁ Q} :
      Eval C m e₁ Q₁ →
      (∀ m' a, m'.subsumes m → a.IsAns → Q₁ a m' → a.LC) →
      (∀ m' v, m'.subsumes m → v.IsVal → Q₁ v m' →
        ∀ l ∉ m'.dom, Eval C (m'.extendVal l v) (e₂.openTmVar 0 l) Q) →
      (∀ m' y, m'.subsumes m → Q₁ (.var (.fvar y)) m' → Eval C m' (e₂.openTmVar 0 y) Q) →
      Eval C m (.letin e₁ e₂) Q
  /-- Existential unpack sequencing (`eval_unpack`, `main.tex:590`). -/
  | eval_unpack {m : Memory Var} {e₁ e₂ Q₁ Q} :
      Eval C m e₁ Q₁ →
      (∀ m' a, m'.subsumes m → a.IsAns → Q₁ a m' → ∃ D y, a = .pack D (.fvar y)) →
      (∀ m' D y, m'.subsumes m → Q₁ (.pack D (.fvar y)) m' →
        Eval C m' ((e₂.openCapt 0 D).openTmVar 0 y) Q) →
      Eval C m (.unpack e₁ e₂) Q

/-- If an answer `a` evaluates to postcondition `Q`, then `Q a m` holds immediately
(`main.tex:483, 558`). -/
theorem eval_ans_holds_post {C : CaptureSet Var} {m : Memory Var} {a : Term Var} {Q : Post Var}
    (ha : a.IsAns) (heval : Eval C m a Q) : Q a m := by
  cases ha with
  | var x =>
    cases heval with
    | eval_val hv _ => cases hv
    | eval_var hQ => exact hQ
  | val hv =>
    generalize heq : a = e at heval
    cases heval with
    | eval_val _ hQ => exact heq ▸ hQ
    | eval_var _ => subst heq; cases hv
    | eval_apply _ _ | eval_tapply _ _ | eval_capply _ _ | eval_invoke _ _ _
    | eval_letin _ _ _ _ | eval_unpack _ _ _ => subst heq; cases hv

/-- Big-step evaluation is monotone in the capability budget `C`. -/
theorem Eval.mono_cap {C₁ C₂ : CaptureSet Var} {m : Memory Var} {e : Term Var} {Q : Post Var}
    (hsub : C₁ ⊆ C₂) (heval : Eval C₁ m e Q) : Eval C₂ m e Q := by
  induction heval with
  | eval_val hv hQ => exact .eval_val hv hQ
  | eval_var hQ => exact .eval_var hQ
  | eval_apply hm _ ih => exact .eval_apply hm ih
  | eval_tapply hm _ ih => exact .eval_tapply hm ih
  | eval_capply hm _ ih => exact .eval_capply hm ih
  | eval_invoke hk hC hQ => exact .eval_invoke hk (hsub hC) hQ
  | eval_letin _ hlc _ _ ih₁ ihv ihx => exact .eval_letin ih₁ hlc ihv ihx
  | eval_unpack _ hpk _ ih₁ ihp => exact .eval_unpack ih₁ hpk ihp

/-- Big-step evaluation is covariant in its postcondition `Q` (with memory monotonicity). -/
theorem Eval.mono_post {C : CaptureSet Var} {m : Memory Var} {e : Term Var} {Q₁ Q₂ : Post Var}
    (heval : Eval C m e Q₁) (himp : ∀ a m', m'.subsumes m → Q₁ a m' → Q₂ a m') :
    Eval C m e Q₂ := by
  induction heval with
  | eval_val hv hQ => exact .eval_val hv (himp _ _ (Memory.subsumes_refl _) hQ)
  | eval_var hQ => exact .eval_var (himp _ _ (Memory.subsumes_refl _) hQ)
  | eval_apply hm _ ih => exact .eval_apply hm (ih himp)
  | eval_tapply hm _ ih => exact .eval_tapply hm (ih himp)
  | eval_capply hm _ ih => exact .eval_capply hm (ih himp)
  | eval_invoke hk hC hQ =>
    exact .eval_invoke hk hC (himp _ _ (Memory.subsumes_refl _) hQ)
  | eval_letin he₁ hlc _ _ _ ihv ihx =>
    refine .eval_letin he₁ hlc (fun m' v hsub hv hQ₁ l hl => ?_)
      (fun m' y hsub hQ₁ => ?_)
    · exact ihv m' v hsub hv hQ₁ l hl fun a m'' hsub' =>
        himp a m'' (Memory.subsumes_trans hsub' (Memory.subsumes_trans
          (Memory.subsumes_extendVal hl) hsub))
    · exact ihx m' y hsub hQ₁ fun a m'' hsub' =>
        himp a m'' (Memory.subsumes_trans hsub' hsub)
  | eval_unpack he₁ hpk _ _ ihp =>
    refine .eval_unpack he₁ hpk fun m' D y hsub hQ₁ => ?_
    exact ihp m' D y hsub hQ₁ fun a m'' hsub' =>
      himp a m'' (Memory.subsumes_trans hsub' hsub)

/-- Small-step preservation of big-step evaluation (`§2.3.1`, `main.tex:428-431`):
if `e1` evaluates to `Q` under budget `C` and steps to `e2`, then `e2` still evaluates to `Q`. -/
theorem step_preserves_eval {C : CaptureSet Var} {m1 m2 : Memory Var} {e1 e2 : Term Var}
    {Q : Post Var} (heval : Eval C m1 e1 Q) (hstep : Step C m1 e1 m2 e2) :
    Eval C m2 e2 Q := by
  induction heval generalizing m2 e2 with
  | eval_val hv _ => exact absurd hstep (step_val_absurd hv)
  | eval_var _ => exact absurd hstep step_var_absurd
  | eval_apply hm he =>
    cases hstep with
    | step_apply hm' =>
      have heq := Option.mem_unique hm hm'
      cases heq
      exact he
    | step_invoke hk _ =>
      have hbad := Option.mem_unique hm hk
      cases hbad
  | eval_tapply hm he =>
    cases hstep with
    | step_tapply hm' =>
      have heq := Option.mem_unique hm hm'
      cases heq
      exact he
  | eval_capply hm he =>
    cases hstep with
    | step_capply hm' =>
      have heq := Option.mem_unique hm hm'
      cases heq
      exact he
  | eval_invoke hk _ hQ =>
    cases hstep with
    | step_apply hm =>
      have hbad := Option.mem_unique hk hm
      cases hbad
    | step_invoke _ _ => exact .eval_var hQ
  | eval_letin he₁ hlc hval hvar ih₁ _ _ =>
    cases hstep with
    | step_ctx_letin hstep₁ =>
      have heval' := ih₁ hstep₁
      have hsub := step_memory_monotonic hstep₁
      exact .eval_letin heval'
        (fun m' a hsub' => hlc m' a (Memory.subsumes_trans hsub' hsub))
        (fun m' v hsub' => hval m' v (Memory.subsumes_trans hsub' hsub))
        (fun m' y hsub' => hvar m' y (Memory.subsumes_trans hsub' hsub))
    | step_rename =>
      exact hvar _ _ (Memory.subsumes_refl _) (eval_ans_holds_post (.var _) he₁)
    | step_lift hv hl =>
      exact hval _ _ (Memory.subsumes_refl _) hv (eval_ans_holds_post (.val hv) he₁) _ hl
  | eval_unpack he₁ hpk hcont ih₁ _ =>
    cases hstep with
    | step_ctx_unpack hstep₁ =>
      have heval' := ih₁ hstep₁
      have hsub := step_memory_monotonic hstep₁
      exact .eval_unpack heval'
        (fun m' a hsub' => hpk m' a (Memory.subsumes_trans hsub' hsub))
        (fun m' D y hsub' => hcont m' D y (Memory.subsumes_trans hsub' hsub))
    | step_rename_e =>
      exact hcont _ _ _ (Memory.subsumes_refl _)
        (eval_ans_holds_post (.val (.pack _ _)) he₁)

/-- Adequacy / termination theorem with small-step execution witness: any big-step `Eval C m e Q`
derivation reaches an answer `e'` in a subsuming memory `m'` via finitely many `Step C` steps
such that `Q e' m'` holds. -/
theorem eval_exists_answer_steps [HasFresh Var] {C : CaptureSet Var} {m : Memory Var}
    {e : Term Var} {Q : Post Var} (heval : Eval C m e Q) :
    ∃ m' e', e'.IsAns ∧ m'.subsumes m ∧ StepStar C (m, e) (m', e') ∧ Q e' m' := by
  induction heval with
  | eval_val hv hQ => exact ⟨_, _, .val hv, Memory.subsumes_refl _, .refl, hQ⟩
  | eval_var hQ => exact ⟨_, _, .var _, Memory.subsumes_refl _, .refl, hQ⟩
  | eval_apply hm _ ih =>
    rcases ih with ⟨m', e', hans, hsub, hstar, hQ⟩
    exact ⟨m', e', hans, hsub, .head (.step_apply hm) hstar, hQ⟩
  | eval_tapply hm _ ih =>
    rcases ih with ⟨m', e', hans, hsub, hstar, hQ⟩
    exact ⟨m', e', hans, hsub, .head (.step_tapply hm) hstar, hQ⟩
  | eval_capply hm _ ih =>
    rcases ih with ⟨m', e', hans, hsub, hstar, hQ⟩
    exact ⟨m', e', hans, hsub, .head (.step_capply hm) hstar, hQ⟩
  | eval_invoke hk hC hQ =>
    exact ⟨_, _, .var _, Memory.subsumes_refl _, .single (.step_invoke hk hC), hQ⟩
  | eval_letin _ hlc _ _ ih₁ ihv ihx =>
    rcases ih₁ with ⟨m₁, a₁, hans₁, hsub₁, hstar₁, hQ₁⟩
    cases hans₁ with
    | var z =>
      have hlc₁ := hlc m₁ (.var z) hsub₁ (.var z) hQ₁
      cases z with
      | bvar i => exact absurd hlc₁ (by simp)
      | fvar y =>
        rcases ihx m₁ y hsub₁ hQ₁ with ⟨m₂, a₂, hans₂, hsub₂, hstar₂, hQ₂⟩
        refine ⟨m₂, a₂, hans₂, Memory.subsumes_trans hsub₂ hsub₁, ?_, hQ₂⟩
        exact (stepStar_ctx_letin hstar₁).trans (.head .step_rename hstar₂)
    | val hv =>
      obtain ⟨l, hl⟩ := HasFresh.fresh_exists m₁.dom
      rcases ihv m₁ _ hsub₁ hv hQ₁ l hl with ⟨m₂, a₂, hans₂, hsub₂, hstar₂, hQ₂⟩
      refine ⟨m₂, a₂, hans₂,
        Memory.subsumes_trans hsub₂ (Memory.subsumes_trans (Memory.subsumes_extendVal hl) hsub₁),
        ?_, hQ₂⟩
      exact (stepStar_ctx_letin hstar₁).trans (.head (.step_lift hv hl) hstar₂)
  | eval_unpack _ hpk _ ih₁ ihp =>
    rcases ih₁ with ⟨m₁, a₁, hans₁, hsub₁, hstar₁, hQ₁⟩
    rcases hpk m₁ a₁ hsub₁ hans₁ hQ₁ with ⟨D, y, rfl⟩
    rcases ihp m₁ D y hsub₁ hQ₁ with ⟨m₂, a₂, hans₂, hsub₂, hstar₂, hQ₂⟩
    refine ⟨m₂, a₂, hans₂, Memory.subsumes_trans hsub₂ hsub₁, ?_, hQ₂⟩
    exact (stepStar_ctx_unpack hstar₁).trans (.head .step_rename_e hstar₂)

/-- Adequacy / termination theorem (`§2.3.4`, `main.tex:585-587`):
every big-step evaluation `Eval C m e Q` terminates at an answer `e'` in a subsuming memory `m'`
satisfying `Q e' m'`. -/
theorem eval_exists_answer [HasFresh Var] {C : CaptureSet Var} {m : Memory Var}
    {e : Term Var} {Q : Post Var} (heval : Eval C m e Q) :
    ∃ m' e', e'.IsAns ∧ m'.subsumes m ∧ Q e' m' := by
  rcases eval_exists_answer_steps heval with ⟨m', e', hans, hsub, _, hQ⟩
  exact ⟨m', e', hans, hsub, hQ⟩

end MemoryOps

end Papers.arxiv_2601_03768
