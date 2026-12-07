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

public import Papers.arxiv_2212_02425.Defs

/-!
# Generic Abstract Memory Model Facts (`Gen_Mem_Facts`)

Derived properties of `AbstractMemoryModel`, corresponding to module `Gen_Mem_Facts` (Table 2,
`main.tex:520`), derived properties D19--D22 (`main.tex:250-251`), and the load-after-store
classification used in `store_mapped_emb` (Appendix A, `main.tex:689-692`).

## Main results

- `validPointer_validBlock` (D19)
- `validPointer_alloc_inv` (D20)
- `store_valid_pointer_inv` (D21; `main.tex:689`)
- `validPointer_free_inv` (D22)
- `load_store_classification` and `load_store_characterization` (`main.tex:691-692`)
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

section GenMemFacts

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}
variable (M : AbstractMemoryModel T V Block Mem)

/-- Derived property D19: a valid pointer points to a valid block. -/
theorem validPointer_validBlock {τ : T.MemType} {mem : Mem} {b : Block} {ofs : ℤ}
    (h : M.ValidPointer τ mem b ofs) : M.validBlock mem b :=
  h.valid_block

/-- A valid pointer implies the target block has strictly positive span (`lo < hi`). -/
theorem validPointer_low_lt_high {τ : T.MemType} {mem : Mem} {b : Block} {ofs : ℤ}
    (h : M.ValidPointer τ mem b ofs) : (M.bounds mem b).1 < (M.bounds mem b).2 := by
  have hpos : 0 < T.sizeof τ := T.sizeof_pos τ
  have hlo : (M.bounds mem b).1 ≤ ofs := h.low_le
  have hhi : ofs + T.sizeof τ ≤ (M.bounds mem b).2 := h.le_high
  omega

/-- No pointer is valid in the empty memory state. -/
theorem validPointer_not_empty {τ : T.MemType} {b : Block} {ofs : ℤ} :
    ¬ M.ValidPointer τ M.empty b ofs :=
  fun h ↦ M.not_valid_empty b h.valid_block

/-- Any previously valid block is distinct from a newly allocated block. -/
theorem alloc_validBlock_neq {mem mem' : Mem} {l h : ℤ} {b b' : Block}
    (ha : M.alloc mem l h = some (b, mem')) (hv : M.validBlock mem b') : b' ≠ b := by
  intro heq
  subst heq
  exact M.alloc_not_valid ha hv

/-- Derived property D20: characterization of valid pointers after `alloc`. -/
theorem validPointer_alloc_inv {mem mem' : Mem} {l h : ℤ} {b b' : Block}
    {τ : T.MemType} {ofs : ℤ} (ha : M.alloc mem l h = some (b, mem')) :
    M.ValidPointer τ mem' b' ofs ↔
      (b' = b ∧ l ≤ ofs ∧ ofs + T.sizeof τ ≤ h ∧ T.alignof τ ∣ ofs) ∨
        (b' ≠ b ∧ M.ValidPointer τ mem b' ofs) := by
  classical
  constructor
  · intro hv
    by_cases heq : b' = b
    · left
      refine ⟨heq, ?_, ?_, hv.aligned⟩
      · have hbnd := M.bounds_alloc_same ha
        have hlo := hv.low_le
        rw [heq, hbnd] at hlo
        exact hlo
      · have hbnd := M.bounds_alloc_same ha
        have hhi := hv.le_high
        rw [heq, hbnd] at hhi
        exact hhi
    · right
      refine ⟨heq, ?_⟩
      have hvb : M.validBlock mem b' := by
        rcases (M.valid_block_alloc_inv ha).mp hv.valid_block with hbb | hvb
        · exact absurd hbb heq
        · exact hvb
      have hbnd := M.bounds_alloc_other ha heq
      exact ⟨hvb, hbnd ▸ hv.low_le, hbnd ▸ hv.le_high, hv.aligned⟩
  · rintro (⟨rfl, hlo, hhi, hal⟩ | ⟨hne, hv⟩)
    · have hvb : M.validBlock mem' b' := (M.valid_block_alloc_inv ha).mpr (Or.inl rfl)
      have hbnd := M.bounds_alloc_same ha
      exact ⟨hvb, hbnd.symm ▸ hlo, hbnd.symm ▸ hhi, hal⟩
    · have hvb : M.validBlock mem' b' := (M.valid_block_alloc_inv ha).mpr (Or.inr hv.valid_block)
      have hbnd := M.bounds_alloc_other ha hne
      exact ⟨hvb, hbnd.symm ▸ hv.low_le, hbnd.symm ▸ hv.le_high, hv.aligned⟩

/-- Valid pointers in any block other than the newly allocated block are preserved by `alloc`. -/
theorem validPointer_alloc_other {mem mem' : Mem} {l h : ℤ} {b b' : Block}
    {τ : T.MemType} {ofs : ℤ} (ha : M.alloc mem l h = some (b, mem')) (hne : b' ≠ b) :
    M.ValidPointer τ mem' b' ofs ↔ M.ValidPointer τ mem b' ofs := by
  rw [validPointer_alloc_inv M ha]
  constructor
  · rintro (⟨heq, _⟩ | ⟨_, hv⟩)
    · exact absurd heq hne
    · exact hv
  · intro hv
    exact Or.inr ⟨hne, hv⟩

/-- Derived property D21 (`store_valid_pointer_inv` in Appendix A, `main.tex:689`): `store`
    preserves valid pointers at all blocks, offsets, and types. -/
theorem store_valid_pointer_inv {τ τ' : T.MemType} {mem mem' : Mem} {b b' : Block}
    {i i' : ℤ} {v : V.Val} (hs : M.store τ mem b i v = some mem') :
    M.ValidPointer τ' mem' b' i' ↔ M.ValidPointer τ' mem b' i' := by
  have hbnd : M.bounds mem' b' = M.bounds mem b' := M.bounds_store hs
  have hvb : M.validBlock mem' b' ↔ M.validBlock mem b' := M.valid_block_store_inv hs
  constructor
  · intro hv
    exact ⟨hvb.mp hv.valid_block, hbnd ▸ hv.low_le, hbnd ▸ hv.le_high, hv.aligned⟩
  · intro hv
    exact ⟨hvb.mpr hv.valid_block, hbnd.symm ▸ hv.low_le, hbnd.symm ▸ hv.le_high, hv.aligned⟩

/-- Derived property D22: characterization of valid pointers after `free`. -/
theorem validPointer_free_inv {mem mem' : Mem} {b b' : Block} {τ : T.MemType} {ofs : ℤ}
    (hf : M.free mem b = some mem') :
    M.ValidPointer τ mem' b' ofs ↔ b' ≠ b ∧ M.ValidPointer τ mem b' ofs := by
  constructor
  · intro hv
    have ⟨hne, hvb⟩ := (M.valid_block_free_inv hf).mp hv.valid_block
    have hbnd : M.bounds mem' b' = M.bounds mem b' := M.bounds_free hf hne
    exact ⟨hne, ⟨hvb, hbnd ▸ hv.low_le, hbnd ▸ hv.le_high, hv.aligned⟩⟩
  · rintro ⟨hne, hv⟩
    have hvb : M.validBlock mem' b' := (M.valid_block_free_inv hf).mpr ⟨hne, hv.valid_block⟩
    have hbnd : M.bounds mem' b' = M.bounds mem b' := M.bounds_free hf hne
    exact ⟨hvb, hbnd.symm ▸ hv.low_le, hbnd.symm ▸ hv.le_high, hv.aligned⟩

/-- Loading from an invalid pointer returns `none`. -/
theorem load_eq_none_of_not_validPointer {τ : T.MemType} {mem : Mem} {b : Block} {ofs : ℤ}
    (hnv : ¬ M.ValidPointer τ mem b ofs) : M.load τ mem b ofs = none := by
  cases h : M.load τ mem b ofs with
  | none => rfl
  | some v => exact absurd (M.load_valid_pointer h) hnv

/-- Storing at an invalid pointer returns `none`. -/
theorem store_eq_none_of_not_validPointer {τ : T.MemType} {mem : Mem} {b : Block} {ofs : ℤ}
    {v : V.Val} (hnv : ¬ M.ValidPointer τ mem b ofs) : M.store τ mem b ofs v = none := by
  cases h : M.store τ mem b ofs v with
  | none => rfl
  | some mem' => exact absurd (M.store_valid_pointer h) hnv

/-- A successful `load` implies the accessed block is valid. -/
theorem load_validBlock {τ : T.MemType} {mem : Mem} {b : Block} {ofs : ℤ} {v : V.Val}
    (hl : M.load τ mem b ofs = some v) : M.validBlock mem b :=
  (M.load_valid_pointer hl).valid_block

/-- A successful `store` implies the target block is valid. -/
theorem store_validBlock {τ : T.MemType} {mem mem' : Mem} {b : Block} {ofs : ℤ} {v : V.Val}
    (hs : M.store τ mem b ofs v = some mem') : M.validBlock mem b :=
  (M.store_valid_pointer hs).valid_block

/-- Three-way positional classification of a load `(τ', b', i')` relative to a store `(τ, b, i)`
    (`load_store_classification` in Appendix A, `main.tex:692`). -/
inductive LoadStoreCase (T : MemTypeSpec.{u}) {Block : Type w}
    (τ : T.MemType) (b : Block) (i : ℤ)
    (τ' : T.MemType) (b' : Block) (i' : ℤ) : Prop where
  /-- Exact same block and offset with a compatible memory type. -/
  | same (hb : b' = b) (hi : i' = i) (hc : T.compat τ τ' = true)
  /-- Different blocks or non-overlapping byte intervals. -/
  | disjoint (hd : b' ≠ b ∨ i' + T.sizeof τ' ≤ i ∨ i + T.sizeof τ ≤ i')
  /-- Same block with overlapping byte intervals and either distinct offsets or incompatible
      types. -/
  | overlap (hb : b' = b) (hne : i' ≠ i ∨ T.compat τ τ' = false)
      (h₁ : i < i' + T.sizeof τ') (h₂ : i' < i + T.sizeof τ)

/-- Every pair of store `(τ, b, i)` and load `(τ', b', i')` falls into one of the three cases of
    `LoadStoreCase` (`load_store_classification`, `main.tex:692`). -/
theorem load_store_classification (T : MemTypeSpec.{u}) {Block : Type w}
    (τ : T.MemType) (b : Block) (i : ℤ)
    (τ' : T.MemType) (b' : Block) (i' : ℤ) :
    LoadStoreCase T τ b i τ' b' i' := by
  classical
  by_cases hb : b' = b
  · by_cases hd : i' + T.sizeof τ' ≤ i ∨ i + T.sizeof τ ≤ i'
    · exact .disjoint (Or.inr hd)
    · have h₁ : i < i' + T.sizeof τ' := by omega
      have h₂ : i' < i + T.sizeof τ := by omega
      by_cases hi : i' = i
      · cases hc : T.compat τ τ' with
        | true => exact .same hb hi hc
        | false => exact .overlap hb (Or.inr hc) h₁ h₂
      · exact .overlap hb (Or.inl hi) h₁ h₂
  · exact .disjoint (Or.inl hb)

/-- Complete characterization of a valid load following a store (`load_store_characterization`,
    Appendix A, `main.tex:691`). -/
theorem load_store_characterization {τ τ' : T.MemType} {mem mem' : Mem} {b b' : Block}
    {i i' : ℤ} {v : V.Val}
    (hs : M.store τ mem b i v = some mem')
    (hv : M.ValidPointer τ' mem' b' i') :
    (b' = b ∧ i' = i ∧ T.compat τ τ' = true ∧ M.load τ' mem' b' i' = some (V.convert v τ')) ∨
      ((b' ≠ b ∨ i' + T.sizeof τ' ≤ i ∨ i + T.sizeof τ ≤ i') ∧
        M.load τ' mem' b' i' = M.load τ' mem b' i') ∨
      (b' = b ∧ (i' ≠ i ∨ T.compat τ τ' = false) ∧
        i < i' + T.sizeof τ' ∧ i' < i + T.sizeof τ ∧
        M.load τ' mem' b' i' = some V.vundef) := by
  cases load_store_classification T τ b i τ' b' i' with
  | same hb hi hc =>
      left
      refine ⟨hb, hi, hc, ?_⟩
      rw [hb, hi]
      exact M.load_store_same hs hc
  | disjoint hd =>
      right; left
      exact ⟨hd, M.load_store_disjoint hs hd⟩
  | overlap hb hne h₁ h₂ =>
      right; right
      refine ⟨hb, hne, h₁, h₂, ?_⟩
      rw [hb] at hv ⊢
      exact M.load_store_overlap hs hv hne h₁ h₂

end GenMemFacts

end Papers.arxiv_2212_02425

end
