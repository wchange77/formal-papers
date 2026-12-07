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

public import Papers.arxiv_2212_02425.RelMem
public import Papers.arxiv_2212_02425.ConcreteMem

/-!
# Refinement of Stored Values (`Mem_Lessdef`)

Value-refinement memory relation `mem_lessdef` for register allocation, corresponding to module
`Mem_Lessdef` (Table 2, `main.tex:520`) and the explicit existential-witness proof of
`store_lessdef` in Section 3 (`main.tex:432-459`).

## Main definitions

- `valLessdef`: value refinement (`v₁ = vundef ∨ v₁ = v₂`).
- `idBlockEmb`: identity block embedding `b ↦ some (b, 0)`.
- `valLessdefSpec`: `ValEmbSpec` instance for `valLessdef`.
- `MemLessdef`: memory value refinement relation between states with identical domains and bounds.

## Main results

- `memLessdef_empty`, `memLessdef_refl`, `memLessdef_trans`
- `validPointer_lessdef_iff`, `load_lessdef`
- `store_lessdef` (`main.tex:435-439`)
- `concrete_store_lessdef`: constructive witness theorem matching `main.tex:443-458` using
  `concreteStoreState`
- `alloc_lessdef`, `free_lessdef`, `freeList_lessdef`
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

section ValLessdef

variable {T : MemTypeSpec.{u}} (V : ValSpec.{u, v} T)

/-- Value refinement `val_lessdef v₁ v₂` (`main.tex:437`): either `v₁` is `vundef` or `v₁ = v₂`. -/
def valLessdef (v₁ v₂ : V.Val) : Prop :=
  v₁ = V.vundef ∨ v₁ = v₂

/-- Characterization of `valLessdef`. -/
theorem valLessdef_iff {v₁ v₂ : V.Val} :
    valLessdef V v₁ v₂ ↔ v₁ = V.vundef ∨ v₁ = v₂ := by
  rfl

/-- `vundef` refines every value. -/
theorem valLessdef_undef (v : V.Val) : valLessdef V V.vundef v :=
  (valLessdef_iff V).mpr (Or.inl rfl)

/-- `valLessdef` is reflexive. -/
theorem valLessdef_refl (v : V.Val) : valLessdef V v v :=
  (valLessdef_iff V).mpr (Or.inr rfl)

/-- `valLessdef` is transitive. -/
theorem valLessdef_trans {v₁ v₂ v₃ : V.Val}
    (h₁₂ : valLessdef V v₁ v₂) (h₂₃ : valLessdef V v₂ v₃) :
    valLessdef V v₁ v₃ := by
  rcases (valLessdef_iff V).mp h₁₂ with rfl | rfl
  · exact valLessdef_undef V v₃
  · exact h₂₃

/-- `valLessdef` is preserved by `convert`. -/
theorem valLessdef_convert {v₁ v₂ : V.Val} (τ : T.MemType) (h : valLessdef V v₁ v₂) :
    valLessdef V (V.convert v₁ τ) (V.convert v₂ τ) := by
  rcases (valLessdef_iff V).mp h with rfl | rfl
  · rw [V.convert_vundef τ]
    exact valLessdef_undef V _
  · exact valLessdef_refl V _

/-- Identity block embedding `b ↦ some (b, 0)`. -/
def idBlockEmb (Block : Type w) : BlockEmb Block :=
  fun b ↦ some (b, 0)

/-- Evaluation lemma for `idBlockEmb`. -/
theorem idBlockEmb_apply {Block : Type w} (b : Block) :
    idBlockEmb Block b = some (b, 0) := by
  rfl

/-- `ValEmbSpec` induced by `valLessdef` (independent of the block embedding). -/
def valLessdefSpec (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T) (Block : Type w) :
    ValEmbSpec T V Block where
  rel _ v₁ v₂ := valLessdef V v₁ v₂
  rel_undef _ v := valLessdef_undef V v
  rel_convert _ _ _ τ h := valLessdef_convert V τ h
  rel_incr _ h := h

end ValLessdef

section MemLessdef

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}
variable (R : RefinedMemoryModel T V Block Mem)

/-- Memory value-refinement relation `mem_lessdef m₁ m₂` (`Mem_Lessdef` in Table 2,
    `main.tex:520`, and Section 3, `main.tex:435-458`): `m₁` embeds into `m₂` via the identity
    block embedding under `valLessdef`, with identical valid blocks, bounds, and freshness
    domains. -/
structure MemLessdef (m₁ m₂ : Mem) : Prop where
  /-- Underlying generic memory embedding with `idBlockEmb` and `valLessdefSpec`. -/
  toMemEmb :
    MemEmb R.toAbstractMemoryOps (valLessdefSpec T V Block) (idBlockEmb Block) m₁ m₂
  /-- Identical valid blocks in `m₁` and `m₂`. -/
  same_valid : ∀ b, R.validBlock m₁ b ↔ R.validBlock m₂ b
  /-- Identical bounds on all valid blocks. -/
  same_bounds : ∀ b, R.validBlock m₁ b → R.bounds m₁ b = R.bounds m₂ b
  /-- Identical freshness domains in `m₁` and `m₂`. -/
  same_fresh : ∀ b, R.freshBlock m₁ b ↔ R.freshBlock m₂ b

/-- The empty memory refines itself. -/
theorem memLessdef_empty : MemLessdef R R.empty R.empty where
  toMemEmb := memEmb_empty R.toAbstractMemoryModel (valLessdefSpec T V Block) (idBlockEmb Block)
  same_valid _ := Iff.rfl
  same_bounds _ hv := absurd hv (R.not_valid_empty _)
  same_fresh _ := Iff.rfl

/-- `MemLessdef` is reflexive. -/
theorem memLessdef_refl (mem : Mem) : MemLessdef R mem mem where
  toMemEmb :=
    { emb_valid := fun hv hm ↦ by
        rw [idBlockEmb_apply] at hm
        cases hm
        exact hv
      emb_bounds := fun _ hm ↦ by
        rw [idBlockEmb_apply] at hm
        cases hm
        exact ⟨by omega, by omega⟩
      emb_align := fun _ hm ↦ by
        rw [idBlockEmb_apply] at hm
        cases hm
        exact Int.dvd_zero _
      emb_no_overlap := embNoOverlap_iff.mpr fun a₁ a₁' _ _ _ _ _ hne hma hma' _ _ ↦ by
        rw [idBlockEmb_apply] at hma hma'
        cases hma
        cases hma'
        exact absurd rfl hne
      emb_contents := fun hm hl ↦ by
        rw [idBlockEmb_apply] at hm
        cases hm
        refine ⟨_, ?_, valLessdef_refl V _⟩
        simpa using hl }
  same_valid _ := Iff.rfl
  same_bounds _ _ := rfl
  same_fresh _ := Iff.rfl

/-- `MemLessdef` is transitive. -/
theorem memLessdef_trans {m₁ m₂ m₃ : Mem}
    (h₁₂ : MemLessdef R m₁ m₂) (h₂₃ : MemLessdef R m₂ m₃) :
    MemLessdef R m₁ m₃ where
  toMemEmb :=
    { emb_valid := fun hv hm ↦
        h₂₃.toMemEmb.emb_valid ((h₁₂.same_valid _).mp hv)
          (by rw [idBlockEmb_apply] at hm ⊢; cases hm; rfl)
      emb_bounds := fun hv hm ↦ by
        rw [idBlockEmb_apply] at hm
        cases hm
        have hb₁₂ := h₁₂.same_bounds _ hv
        have hb₂₃ := h₂₃.same_bounds _ ((h₁₂.same_valid _).mp hv)
        rw [hb₁₂, hb₂₃]
        exact ⟨by omega, by omega⟩
      emb_align := fun _ hm ↦ by
        rw [idBlockEmb_apply] at hm
        cases hm
        exact Int.dvd_zero _
      emb_no_overlap := h₁₂.toMemEmb.emb_no_overlap
      emb_contents := by
        intro τ b₁ ofs v₁ b₂ d hm hl₁
        rw [idBlockEmb_apply] at hm
        cases hm
        rcases h₁₂.toMemEmb.emb_contents (idBlockEmb_apply b₁) hl₁ with ⟨v₂, hl₂, hr₁₂⟩
        have hl₂' : R.load τ m₂ b₁ ofs = some v₂ := by simpa using hl₂
        rcases h₂₃.toMemEmb.emb_contents (idBlockEmb_apply b₁) hl₂' with ⟨v₃, hl₃, hr₂₃⟩
        exact ⟨v₃, hl₃, valLessdef_trans V hr₁₂ hr₂₃⟩ }
  same_valid b := (h₁₂.same_valid b).trans (h₂₃.same_valid b)
  same_bounds b hv := (h₁₂.same_bounds b hv).trans (h₂₃.same_bounds b ((h₁₂.same_valid b).mp hv))
  same_fresh b := (h₁₂.same_fresh b).trans (h₂₃.same_fresh b)

/-- Valid pointers coincide in `MemLessdef`-related memory states. -/
theorem validPointer_lessdef_iff {m₁ m₂ : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ}
    (hld : MemLessdef R m₁ m₂) :
    R.ValidPointer τ m₁ b ofs ↔ R.ValidPointer τ m₂ b ofs := by
  constructor
  · intro hv
    have hb := hld.same_bounds b hv.valid_block
    exact ⟨(hld.same_valid b).mp hv.valid_block, hb ▸ hv.low_le, hb ▸ hv.le_high, hv.aligned⟩
  · intro hv
    have hvb₁ : R.validBlock m₁ b := (hld.same_valid b).mpr hv.valid_block
    have hb := hld.same_bounds b hvb₁
    exact ⟨hvb₁, hb.symm ▸ hv.low_le, hb.symm ▸ hv.le_high, hv.aligned⟩

/-- Loads from `MemLessdef`-related memory states yield `valLessdef`-related values. -/
theorem load_lessdef {m₁ m₂ : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ} {v₁ : V.Val}
    (hld : MemLessdef R m₁ m₂) (hl₁ : R.load τ m₁ b ofs = some v₁) :
    ∃ v₂, R.load τ m₂ b ofs = some v₂ ∧ valLessdef V v₁ v₂ := by
  rcases hld.toMemEmb.emb_contents (idBlockEmb_apply b) hl₁ with ⟨v₂, hl₂, hrel⟩
  exact ⟨v₂, by simpa using hl₂, hrel⟩

/-- Section 3 (`main.tex:435-439`) `store_lessdef`: storing refined values at the same valid
    location succeeds in `m₂` and preserves `MemLessdef`. -/
theorem store_lessdef {m₁ m₂ m₁' : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ} {v₁ v₂ : V.Val}
    (hld : MemLessdef R m₁ m₂)
    (hs₁ : R.store τ m₁ b ofs v₁ = some m₁')
    (hv : valLessdef V v₁ v₂) :
    ∃ m₂', R.store τ m₂ b ofs v₂ = some m₂' ∧ MemLessdef R m₁' m₂' := by
  rcases store_mapped_emb R.toAbstractMemoryModel (valLessdefSpec T V Block) hld.toMemEmb
      (idBlockEmb_apply b) hs₁ hv with ⟨m₂', hs₂, hemb'⟩
  have hs₂' : R.store τ m₂ b ofs v₂ = some m₂' := by simpa using hs₂
  refine ⟨m₂', hs₂', ?_⟩
  exact
    { toMemEmb := hemb'
      same_valid := fun b' ↦ by
        rw [R.valid_block_store_inv hs₁, R.valid_block_store_inv hs₂', hld.same_valid b']
      same_bounds := fun b' hvb' ↦ by
        rw [R.bounds_store hs₁, R.bounds_store hs₂']
        exact hld.same_bounds b' ((R.valid_block_store_inv hs₁).mp hvb')
      same_fresh := fun b' ↦ by
        rw [R.fresh_store_inv hs₁, R.fresh_store_inv hs₂', hld.same_fresh b'] }

/-- Section 3 (`main.tex:443-458`) constructive witness form of `store_lessdef` on
    `concreteRefinedMemoryModel`: the post-store target memory state is explicitly given by
    `concreteStoreState m₂ τ b ofs v₂` (`mem_'mk` with updated `contents`). -/
theorem concrete_store_lessdef (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {m₁ m₂ m₁' : ConcreteMem T V} {τ : T.MemType} {b : ℕ} {ofs : ℤ} {v₁ v₂ : V.Val}
    (hld : MemLessdef (concreteRefinedMemoryModel enoughFreeMemory) m₁ m₂)
    (hs₁ : (concreteRefinedMemoryModel enoughFreeMemory).store τ m₁ b ofs v₁ = some m₁')
    (hv : valLessdef V v₁ v₂) :
    (concreteRefinedMemoryModel enoughFreeMemory).store τ m₂ b ofs v₂ =
        some (concreteStoreState m₂ τ b ofs v₂) ∧
      MemLessdef (concreteRefinedMemoryModel enoughFreeMemory) m₁'
        (concreteStoreState m₂ τ b ofs v₂) := by
  let R := concreteRefinedMemoryModel enoughFreeMemory
  have hv₁ : R.ValidPointer τ m₁ b ofs := R.store_valid_pointer hs₁
  have hv₂ : R.ValidPointer τ m₂ b ofs := (validPointer_lessdef_iff R hld).mp hv₁
  have hs₂ : R.store τ m₂ b ofs v₂ = some (concreteStoreState m₂ τ b ofs v₂) :=
    concreteRefinedMemoryModel_store_eq enoughFreeMemory hv₂
  have hs₂_zero : R.store τ m₂ b (ofs + 0) v₂ = some (concreteStoreState m₂ τ b ofs v₂) := by
    simpa using hs₂
  have hemb' := store_mapped_emb_mem R.toAbstractMemoryModel (valLessdefSpec T V ℕ) hld.toMemEmb
    (idBlockEmb_apply b) hs₁ hs₂_zero hv
  refine ⟨hs₂, ?_⟩
  exact
    { toMemEmb := hemb'
      same_valid := fun b' ↦ by
        rw [R.valid_block_store_inv hs₁, R.valid_block_store_inv hs₂, hld.same_valid b']
      same_bounds := fun b' hvb' ↦ by
        rw [R.bounds_store hs₁, R.bounds_store hs₂]
        exact hld.same_bounds b' ((R.valid_block_store_inv hs₁).mp hvb')
      same_fresh := fun b' ↦ by
        rw [R.fresh_store_inv hs₁, R.fresh_store_inv hs₂, hld.same_fresh b'] }

/-- Parallel allocation with identical bounds `(l, h)` chooses the same block (by P35
    `alloc_determinism`) and preserves `MemLessdef`. -/
theorem alloc_lessdef {m₁ m₂ m₁' m₂' : Mem} {l h : ℤ} {b₁ b₂ : Block}
    (hld : MemLessdef R m₁ m₂)
    (ha₁ : R.alloc m₁ l h = some (b₁, m₁'))
    (ha₂ : R.alloc m₂ l h = some (b₂, m₂')) :
    b₁ = b₂ ∧ MemLessdef R m₁' m₂' := by
  have hbeq : b₁ = b₂ := R.alloc_determinism hld.same_fresh ha₁ ha₂
  subst hbeq
  refine ⟨rfl, ?_⟩
  have hsame_valid : ∀ b', R.validBlock m₁' b' ↔ R.validBlock m₂' b' := fun b' ↦ by
    rw [R.valid_block_alloc_inv ha₁, R.valid_block_alloc_inv ha₂, hld.same_valid b']
  have hsame_bounds : ∀ b', R.validBlock m₁' b' → R.bounds m₁' b' = R.bounds m₂' b' := by
    intro b' hv'
    classical
    by_cases hbb : b' = b₁
    · subst hbb
      rw [R.bounds_alloc_same ha₁, R.bounds_alloc_same ha₂]
    · rw [R.bounds_alloc_other ha₁ hbb, R.bounds_alloc_other ha₂ hbb]
      rcases (R.valid_block_alloc_inv ha₁).mp hv' with heq | hv₀
      · exact absurd heq hbb
      · exact hld.same_bounds b' hv₀
  refine
    { toMemEmb :=
        { emb_valid := fun hv hm ↦ by
            rw [idBlockEmb_apply] at hm
            cases hm
            exact (hsame_valid _).mp hv
          emb_bounds := fun hv hm ↦ by
            rw [idBlockEmb_apply] at hm
            cases hm
            rw [hsame_bounds _ hv]
            exact ⟨by omega, by omega⟩
          emb_align := fun _ hm ↦ by
            rw [idBlockEmb_apply] at hm
            cases hm
            exact Int.dvd_zero _
          emb_no_overlap := embNoOverlap_iff.mpr fun a₁ a₁' _ _ _ _ _ hne hma hma' _ _ ↦ by
            rw [idBlockEmb_apply] at hma hma'
            cases hma
            cases hma'
            exact absurd rfl hne
          emb_contents := ?_ }
      same_valid := hsame_valid
      same_bounds := hsame_bounds
      same_fresh := fun b' ↦ by
        rw [R.fresh_alloc_inv ha₁, R.fresh_alloc_inv ha₂, hld.same_fresh b'] }
  intro τ b' ofs v₁ a₂ d hm hl₁'
  rw [idBlockEmb_apply] at hm
  cases hm
  classical
  by_cases hbb : b' = b₁
  · subst hbb
    have hv₁' : R.ValidPointer τ m₁' b' ofs := R.load_valid_pointer hl₁'
    have hl_undef := R.load_alloc_same ha₁ hv₁'
    rw [hl_undef] at hl₁'
    cases hl₁'
    have hb₂ := hsame_bounds b' hv₁'.valid_block
    have hv₂' : R.ValidPointer τ m₂' b' (ofs + 0) := by
      simpa using (⟨(hsame_valid b').mp hv₁'.valid_block, hb₂ ▸ hv₁'.low_le, hb₂ ▸ hv₁'.le_high,
        hv₁'.aligned⟩ : R.ValidPointer τ m₂' b' ofs)
    exact ⟨V.vundef, R.load_alloc_same ha₂ hv₂', valLessdef_undef V _⟩
  · rw [R.load_alloc_other ha₁ hbb] at hl₁'
    rcases hld.toMemEmb.emb_contents (idBlockEmb_apply b') hl₁' with ⟨v₂, hl₂, hrel⟩
    refine ⟨v₂, ?_, hrel⟩
    rw [R.load_alloc_other ha₂ hbb]
    exact hl₂

/-- Freeing a block in `m₁` succeeds on the same block in `m₂` and preserves `MemLessdef`. -/
theorem free_lessdef {m₁ m₂ m₁' : Mem} {b : Block}
    (hld : MemLessdef R m₁ m₂) (hf₁ : R.free m₁ b = some m₁') :
    ∃ m₂', R.free m₂ b = some m₂' ∧ MemLessdef R m₁' m₂' := by
  have hv₂ : R.validBlock m₂ b := (hld.same_valid b).mp (R.free_valid_block hf₁)
  rcases R.valid_block_free_exists hv₂ with ⟨m₂', hf₂⟩
  have hemb₁ := free_left_emb R.toAbstractMemoryModel (valLessdefSpec T V Block) hld.toMemEmb hf₁
  have hemb₂ : MemEmb R.toAbstractMemoryOps (valLessdefSpec T V Block) (idBlockEmb Block)
      m₁' m₂' := by
    apply free_right_emb R.toAbstractMemoryModel (valLessdefSpec T V Block) hemb₁ hf₂
    intro a₁ d hv₁' hm
    rw [idBlockEmb_apply] at hm
    cases hm
    exact ((R.valid_block_free_inv hf₁).mp hv₁').1 rfl
  refine ⟨m₂', hf₂, ?_⟩
  exact
    { toMemEmb := hemb₂
      same_valid := fun b' ↦ by
        rw [R.valid_block_free_inv hf₁, R.valid_block_free_inv hf₂, hld.same_valid b']
      same_bounds := fun b' hv' ↦ by
        have ⟨hne, hv₀⟩ := (R.valid_block_free_inv hf₁).mp hv'
        rw [R.bounds_free hf₁ hne, R.bounds_free hf₂ hne]
        exact hld.same_bounds b' hv₀
      same_fresh := fun b' ↦ by
        rw [R.fresh_free_inv hf₁, R.fresh_free_inv hf₂, hld.same_fresh b'] }

/-- Freeing a list of blocks in `m₁` succeeds in `m₂` and preserves `MemLessdef`. -/
theorem freeList_lessdef :
    ∀ {bs : List Block} {m₁ m₂ m₁' : Mem},
      MemLessdef R m₁ m₂ →
      R.freeList m₁ bs = some m₁' →
      ∃ m₂', R.freeList m₂ bs = some m₂' ∧ MemLessdef R m₁' m₂'
  | [], m₁, m₂, m₁', hld, hf₁ => by
      rw [AbstractMemoryOps.freeList_nil] at hf₁
      cases hf₁
      exact ⟨m₂, AbstractMemoryOps.freeList_nil _ _, hld⟩
  | b :: bs, m₁, m₂, m₁', hld, hf₁ => by
      rcases (R.toAbstractMemoryOps.freeList_cons_eq_some_iff m₁ m₁' b bs).mp hf₁ with
        ⟨m₁a, hf₁₀, hf₁r⟩
      rcases free_lessdef R hld hf₁₀ with ⟨m₂a, hf₂₀, hld'⟩
      rcases freeList_lessdef hld' hf₁r with ⟨m₂', hf₂r, hld''⟩
      refine ⟨m₂', (R.toAbstractMemoryOps.freeList_cons_eq_some_iff m₂ m₂' b bs).mpr
        ⟨m₂a, hf₂₀, hf₂r⟩, hld''⟩

end MemLessdef

end Papers.arxiv_2212_02425

end
