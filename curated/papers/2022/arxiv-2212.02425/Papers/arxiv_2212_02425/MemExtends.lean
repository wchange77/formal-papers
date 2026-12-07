module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Barroso, Mário Pereira, António
   Ravara, "Leroy and Blazy were right: their memory model soundness proof is automatable
   (Extended Version)", arXiv:2212.02425, https://arxiv.org/abs/2212.02425. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02425.RefGenMemFacts

/-!
# Memory Extensions (`Mem_Extends`)

Memory extension relation for stack-frame enlargement (spilling pass), corresponding to module
`Mem_Extends` (Table 2, `main.tex:520`, and Section 2.3, `main.tex:329`). Two memory states
`m₁` and `m₂` satisfy `MemExtends R m₁ m₂` when they have the same valid and fresh block
domains, every valid block in `m₂` has bounds at least as wide as in `m₁`, and every successful
load in `m₁` returns the exact same value in `m₂`.

## Main definitions

- `MemExtends`: memory extension relation on a `RefinedMemoryModel`.

## Main results

- `memExtends_empty`, `memExtends_refl`, `memExtends_trans`
- `validPointer_extends`, `load_extends`
- `store_extends`, `store_outside_extends`
- `alloc_extends`, `free_extends`, `freeList_extends`
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

section MemExtends

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}
variable (R : RefinedMemoryModel T V Block Mem)

/-- Memory extension relation `MemExtends R m₁ m₂` (`Mem_Extends` in Table 2, `main.tex:520`):
    `m₁` and `m₂` share the same valid and fresh blocks, every valid block's bounds in `m₁` are
    contained in its bounds in `m₂`, and every valid load in `m₁` produces the same value in
    `m₂`. -/
structure MemExtends (m₁ m₂ : Mem) : Prop where
  /-- Same valid blocks in both states. -/
  same_valid : ∀ b, R.validBlock m₁ b ↔ R.validBlock m₂ b
  /-- Same freshness domain in both states (enabling P35 `alloc_determinism`). -/
  same_fresh : ∀ b, R.freshBlock m₁ b ↔ R.freshBlock m₂ b
  /-- Bounds of every valid block in `m₁` are included in its bounds in `m₂`. -/
  bounds_sub :
    ∀ b, R.validBlock m₁ b →
      (R.bounds m₂ b).1 ≤ (R.bounds m₁ b).1 ∧ (R.bounds m₁ b).2 ≤ (R.bounds m₂ b).2
  /-- Every successful load in `m₁` returns the identical value in `m₂`. -/
  load_eq :
    ∀ τ b ofs v, R.load τ m₁ b ofs = some v → R.load τ m₂ b ofs = some v

/-- The empty memory state extends itself. -/
theorem memExtends_empty : MemExtends R R.empty R.empty where
  same_valid _ := Iff.rfl
  same_fresh _ := Iff.rfl
  bounds_sub _ hv := absurd hv (R.not_valid_empty _)
  load_eq _ _ _ _ hl := hl

/-- `MemExtends` is reflexive. -/
theorem memExtends_refl (mem : Mem) : MemExtends R mem mem where
  same_valid _ := Iff.rfl
  same_fresh _ := Iff.rfl
  bounds_sub _ _ := ⟨Int.le_refl _, Int.le_refl _⟩
  load_eq _ _ _ _ hl := hl

/-- `MemExtends` is transitive. -/
theorem memExtends_trans {m₁ m₂ m₃ : Mem}
    (h₁₂ : MemExtends R m₁ m₂) (h₂₃ : MemExtends R m₂ m₃) :
    MemExtends R m₁ m₃ where
  same_valid b := (h₁₂.same_valid b).trans (h₂₃.same_valid b)
  same_fresh b := (h₁₂.same_fresh b).trans (h₂₃.same_fresh b)
  bounds_sub b hv := by
    have ⟨hlo₁, hhi₁⟩ := h₁₂.bounds_sub b hv
    have ⟨hlo₂, hhi₂⟩ := h₂₃.bounds_sub b ((h₁₂.same_valid b).mp hv)
    exact ⟨Int.le_trans hlo₂ hlo₁, Int.le_trans hhi₁ hhi₂⟩
  load_eq τ b ofs v hl := h₂₃.load_eq τ b ofs v (h₁₂.load_eq τ b ofs v hl)

/-- Valid pointers are preserved by memory extension. -/
theorem validPointer_extends {m₁ m₂ : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ}
    (hext : MemExtends R m₁ m₂) (hv : R.ValidPointer τ m₁ b ofs) :
    R.ValidPointer τ m₂ b ofs := by
  have ⟨hlo, hhi⟩ := hext.bounds_sub b hv.valid_block
  exact ⟨(hext.same_valid b).mp hv.valid_block, Int.le_trans hlo hv.low_le,
    Int.le_trans hv.le_high hhi, hv.aligned⟩

/-- Loads are preserved verbatim by memory extension. -/
theorem load_extends {m₁ m₂ : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ} {v : V.Val}
    (hext : MemExtends R m₁ m₂) (hl : R.load τ m₁ b ofs = some v) :
    R.load τ m₂ b ofs = some v :=
  hext.load_eq τ b ofs v hl

/-- Storing into `m₁` succeeds at the same location in `m₂` and preserves `MemExtends`. -/
theorem store_extends {m₁ m₂ m₁' : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ} {v : V.Val}
    (hext : MemExtends R m₁ m₂) (hs₁ : R.store τ m₁ b ofs v = some m₁') :
    ∃ m₂', R.store τ m₂ b ofs v = some m₂' ∧ MemExtends R m₁' m₂' := by
  have hv₁ : R.ValidPointer τ m₁ b ofs := R.store_valid_pointer hs₁
  have hv₂ : R.ValidPointer τ m₂ b ofs := validPointer_extends R hext hv₁
  rcases R.valid_pointer_store hv₂ v with ⟨m₂', hs₂⟩
  refine ⟨m₂', hs₂, ?_⟩
  refine
    { same_valid := fun b' ↦ by
        rw [R.valid_block_store_inv hs₁, R.valid_block_store_inv hs₂, hext.same_valid b']
      same_fresh := fun b' ↦ by
        rw [R.fresh_store_inv hs₁, R.fresh_store_inv hs₂, hext.same_fresh b']
      bounds_sub := fun b' hv' ↦ by
        rw [R.bounds_store hs₁, R.bounds_store hs₂]
        exact hext.bounds_sub b' ((R.valid_block_store_inv hs₁).mp hv')
      load_eq := ?_ }
  intro τ' b' ofs' v' hl₁'
  have hv₁'_post : R.ValidPointer τ' m₁' b' ofs' := R.load_valid_pointer hl₁'
  have hv₁'_pre : R.ValidPointer τ' m₁ b' ofs' :=
    (store_valid_pointer_inv R.toAbstractMemoryModel hs₁).mp hv₁'_post
  have hv₂'_post : R.ValidPointer τ' m₂' b' ofs' :=
    (store_valid_pointer_inv R.toAbstractMemoryModel hs₂).mpr (validPointer_extends R hext hv₁'_pre)
  cases load_store_classification T τ b ofs τ' b' ofs' with
  | same hb hi hc =>
      subst hb
      subst hi
      have hl₁_eq := R.load_store_same hs₁ hc
      rw [hl₁_eq] at hl₁'
      cases hl₁'
      exact R.load_store_same hs₂ hc
  | disjoint hd =>
      rw [R.load_store_disjoint hs₁ hd] at hl₁'
      rw [R.load_store_disjoint hs₂ hd]
      exact hext.load_eq τ' b' ofs' v' hl₁'
  | overlap hb hne h₁ h₂ =>
      subst hb
      have hl₁_eq := R.load_store_overlap hs₁ hv₁'_post hne h₁ h₂
      rw [hl₁_eq] at hl₁'
      cases hl₁'
      exact R.load_store_overlap hs₂ hv₂'_post hne h₁ h₂

/-- Storing into the extended region of `m₂` outside the bounds of block `b` in `m₁` preserves
    `MemExtends` (models writing spilled temporaries into the enlarged stack frame). -/
theorem store_outside_extends {m₁ m₂ m₂' : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ} {v : V.Val}
    (hext : MemExtends R m₁ m₂)
    (hs₂ : R.store τ m₂ b ofs v = some m₂')
    (hout : R.validBlock m₁ b → (R.bounds m₁ b).1 < (R.bounds m₁ b).2 →
      ofs + T.sizeof τ ≤ (R.bounds m₁ b).1 ∨ (R.bounds m₁ b).2 ≤ ofs) :
    MemExtends R m₁ m₂' where
  same_valid b' := by
    rw [R.valid_block_store_inv hs₂, hext.same_valid b']
  same_fresh b' := by
    rw [R.fresh_store_inv hs₂, hext.same_fresh b']
  bounds_sub b' hv := by
    rw [R.bounds_store hs₂]
    exact hext.bounds_sub b' hv
  load_eq τ' b' ofs' v' hl₁ := by
    have hv₁ := R.load_valid_pointer hl₁
    have hd : b' ≠ b ∨ ofs' + T.sizeof τ' ≤ ofs ∨ ofs + T.sizeof τ ≤ ofs' := by
      classical
      by_cases hbb : b' = b
      · subst hbb
        right
        have hsep := hout hv₁.valid_block (validPointer_low_lt_high R.toAbstractMemoryModel hv₁)
        have hlo := hv₁.low_le
        have hhi := hv₁.le_high
        omega
      · exact Or.inl hbb
    rw [R.load_store_disjoint hs₂ hd]
    exact hext.load_eq τ' b' ofs' v' hl₁

/-- Parallel allocation with enlarged bounds `(l₂, h₂) ⊇ (l₁, h₁)` chooses the same block
    (by P35 `alloc_determinism`) and preserves `MemExtends`. -/
theorem alloc_extends {m₁ m₂ m₁' m₂' : Mem} {l₁ h₁ l₂ h₂ : ℤ} {b₁ b₂ : Block}
    (hext : MemExtends R m₁ m₂)
    (ha₁ : R.alloc m₁ l₁ h₁ = some (b₁, m₁'))
    (ha₂ : R.alloc m₂ l₂ h₂ = some (b₂, m₂'))
    (hlo : l₂ ≤ l₁) (hhi : h₁ ≤ h₂) :
    b₁ = b₂ ∧ MemExtends R m₁' m₂' := by
  have hbeq : b₁ = b₂ := R.alloc_determinism hext.same_fresh ha₁ ha₂
  subst hbeq
  refine ⟨rfl, ?_⟩
  refine
    { same_valid := fun b' ↦ by
        rw [R.valid_block_alloc_inv ha₁, R.valid_block_alloc_inv ha₂, hext.same_valid b']
      same_fresh := fun b' ↦ by
        rw [R.fresh_alloc_inv ha₁, R.fresh_alloc_inv ha₂, hext.same_fresh b']
      bounds_sub := fun b' hv' ↦ by
        classical
        by_cases hbb : b' = b₁
        · subst hbb
          rw [R.bounds_alloc_same ha₁, R.bounds_alloc_same ha₂]
          exact ⟨hlo, hhi⟩
        · rw [R.bounds_alloc_other ha₁ hbb, R.bounds_alloc_other ha₂ hbb]
          rcases (R.valid_block_alloc_inv ha₁).mp hv' with heq | hv₀
          · exact absurd heq hbb
          · exact hext.bounds_sub b' hv₀
      load_eq := ?_ }
  intro τ b' ofs v hl₁'
  classical
  by_cases hbb : b' = b₁
  · subst hbb
    have hv₁' : R.ValidPointer τ m₁' b' ofs := R.load_valid_pointer hl₁'
    have hl_undef := R.load_alloc_same ha₁ hv₁'
    rw [hl_undef] at hl₁'
    cases hl₁'
    have hb₁ := R.bounds_alloc_same ha₁
    have hlo₁ := hv₁'.low_le
    have hhi₁ := hv₁'.le_high
    rw [hb₁] at hlo₁ hhi₁
    have hv₂' : R.ValidPointer τ m₂' b' ofs := by
      have hvb₂ : R.validBlock m₂' b' := (R.valid_block_alloc_inv ha₂).mpr (Or.inl rfl)
      have hb₂ := R.bounds_alloc_same ha₂
      exact ⟨hvb₂, by rw [hb₂]; omega, by rw [hb₂]; omega, hv₁'.aligned⟩
    exact R.load_alloc_same ha₂ hv₂'
  · rw [R.load_alloc_other ha₁ hbb] at hl₁'
    rw [R.load_alloc_other ha₂ hbb]
    exact hext.load_eq τ b' ofs v hl₁'

/-- Freeing a block in `m₁` succeeds on the same block in `m₂` and preserves `MemExtends`. -/
theorem free_extends {m₁ m₂ m₁' : Mem} {b : Block}
    (hext : MemExtends R m₁ m₂) (hf₁ : R.free m₁ b = some m₁') :
    ∃ m₂', R.free m₂ b = some m₂' ∧ MemExtends R m₁' m₂' := by
  have hv₂ : R.validBlock m₂ b := (hext.same_valid b).mp (R.free_valid_block hf₁)
  rcases R.valid_block_free_exists hv₂ with ⟨m₂', hf₂⟩
  refine ⟨m₂', hf₂, ?_⟩
  refine
    { same_valid := fun b' ↦ by
        rw [R.valid_block_free_inv hf₁, R.valid_block_free_inv hf₂, hext.same_valid b']
      same_fresh := fun b' ↦ by
        rw [R.fresh_free_inv hf₁, R.fresh_free_inv hf₂, hext.same_fresh b']
      bounds_sub := fun b' hv' ↦ by
        have ⟨hne, hv₀⟩ := (R.valid_block_free_inv hf₁).mp hv'
        rw [R.bounds_free hf₁ hne, R.bounds_free hf₂ hne]
        exact hext.bounds_sub b' hv₀
      load_eq := fun τ b' ofs v hl₁' ↦ by
        have hv' := R.load_valid_pointer hl₁'
        have ⟨hne, _⟩ := (R.valid_block_free_inv hf₁).mp hv'.valid_block
        rw [R.load_free_other hf₁ hne] at hl₁'
        rw [R.load_free_other hf₂ hne]
        exact hext.load_eq τ b' ofs v hl₁' }

/-- Freeing a list of blocks in `m₁` succeeds on `m₂` and preserves `MemExtends`. -/
theorem freeList_extends :
    ∀ {bs : List Block} {m₁ m₂ m₁' : Mem},
      MemExtends R m₁ m₂ →
      R.freeList m₁ bs = some m₁' →
      ∃ m₂', R.freeList m₂ bs = some m₂' ∧ MemExtends R m₁' m₂'
  | [], m₁, m₂, m₁', hext, hf₁ => by
      rw [AbstractMemoryOps.freeList_nil] at hf₁
      cases hf₁
      exact ⟨m₂, AbstractMemoryOps.freeList_nil _ _, hext⟩
  | b :: bs, m₁, m₂, m₁', hext, hf₁ => by
      rcases (R.toAbstractMemoryOps.freeList_cons_eq_some_iff m₁ m₁' b bs).mp hf₁ with
        ⟨m₁a, hf₁₀, hf₁r⟩
      rcases free_extends R hext hf₁₀ with ⟨m₂a, hf₂₀, hext'⟩
      rcases freeList_extends hext' hf₁r with ⟨m₂', hf₂r, hext''⟩
      refine ⟨m₂', (R.toAbstractMemoryOps.freeList_cons_eq_some_iff m₂ m₂' b bs).mpr
        ⟨m₂a, hf₂₀, hf₂r⟩, hext''⟩

end MemExtends

end Papers.arxiv_2212_02425

end
