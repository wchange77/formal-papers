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

public import Papers.arxiv_2212_02425.MemExtends
public import Papers.arxiv_2212_02425.MemLessdef
public import Papers.arxiv_2212_02425.MemInject

/-!
# Concrete C Memory Model Instantiation and Joint Non-Vacuity Witnesses

Non-degenerate C scalar/pointer memory-type instantiation (`CMemType`) and executable concrete
memory models (`cUnboundedMemModel`, `cBoundedMemModel`), proving joint non-vacuity of every
major structure and theorem in the formalization under standard Lean axioms.

## Main definitions

- `CMemType`, `cMemTypeSpec`: 8-type C scalar/pointer type system (`int8`, `uint8`, `int16`,
  `uint16`, `int32`, `uint32`, `int64`, `ptr32`) with non-trivial `sizeof`, `alignof`, and
  `compat`.
- `cConvert`, `cNatValSpec`, `cNatValInjectSpec`: concrete value conversion preserving
  `ValInject`.
- `cUnboundedMemModel`, `cBoundedMemModel`: concrete `RefinedMemoryModel` instances demonstrating
  Section 5 functorial parameterization over `enough_free_memory`.

## Main results

- `nonvacuity_concrete_execution`: concrete multi-block allocation, compatible reload,
  overlapping overwrite returning `vundef`, disjoint preservation, deallocation, and
  out-of-memory allocation failure.
- `nonvacuity_memExtends`: concrete stack-frame enlargement (`[0, 8) ⊆ [0, 16)`) with spilling
  store outside the original frame.
- `nonvacuity_memLessdef`: concrete value refinement (`vundef` refined to `.vint 99`) exercising
  the constructive `concrete_store_lessdef` witness (`main.tex:455-457`).
- `nonvacuity_memInject_stackMerge`: end-to-end `Clight` to `Cminor` stack-frame merging
  exercising `allocList_alloc_inject`, pointer-bearing `store_mapped_inject`, and
  `freeList_free_right_inject`.
-/

public section

namespace Papers.arxiv_2212_02425

/-- Concrete C memory access types with distinct sizes (1, 2, 4, 8 bytes), alignments, signedness,
    and pointer distinction. -/
inductive CMemType : Type where
  /-- Signed 8-bit integer (`int8`). -/
  | int8
  /-- Unsigned 8-bit integer (`uint8`). -/
  | uint8
  /-- Signed 16-bit integer (`int16`). -/
  | int16
  /-- Unsigned 16-bit integer (`uint16`). -/
  | uint16
  /-- Signed 32-bit integer (`int32`). -/
  | int32
  /-- Unsigned 32-bit integer (`uint32`). -/
  | uint32
  /-- Signed 64-bit integer (`int64`). -/
  | int64
  /-- 32-bit pointer (`ptr32`). -/
  | ptr32
  deriving DecidableEq

/-- Byte size of each `CMemType`. -/
def CMemType.sizeof : CMemType → ℤ
  | .int8 | .uint8 => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .ptr32 => 4
  | .int64 => 8

/-- Byte alignment of each `CMemType`. -/
def CMemType.alignof : CMemType → ℤ
  | .int8 | .uint8 => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .ptr32 => 4
  | .int64 => 8

/-- Compatibility between C memory types: signed/unsigned integers of identical width are
    compatible, while pointers are compatible only with pointers. -/
def CMemType.compat : CMemType → CMemType → Bool
  | .int8, .int8 | .int8, .uint8 | .uint8, .int8 | .uint8, .uint8 => true
  | .int16, .int16 | .int16, .uint16 | .uint16, .int16 | .uint16, .uint16 => true
  | .int32, .int32 | .int32, .uint32 | .uint32, .int32 | .uint32, .uint32 => true
  | .int64, .int64 => true
  | .ptr32, .ptr32 => true
  | _, _ => false

/-- Concrete `MemTypeSpec` for `CMemType`. -/
@[expose]
def cMemTypeSpec : MemTypeSpec.{0} where
  MemType := CMemType
  sizeof := CMemType.sizeof
  alignof := CMemType.alignof
  compat := CMemType.compat
  sizeof_pos τ := by cases τ <;> decide
  alignof_pos τ := by cases τ <;> decide
  compat_refl τ := by cases τ <;> rfl
  compat_symm {τ₁ τ₂} h := by cases τ₁ <;> cases τ₂ <;> simp_all [CMemType.compat]
  compat_sizeof {τ₁ τ₂} h := by
    cases τ₁ <;> cases τ₂ <;> simp_all [CMemType.compat, CMemType.sizeof]
  compat_alignof {τ₁ τ₂} h := by
    cases τ₁ <;> cases τ₂ <;> simp_all [CMemType.compat, CMemType.alignof]

/-- Concrete C value conversion: normalizes integers to the target bit-width range and preserves
    pointers only under `ptr32`, yielding `vundef` on mismatched value/type kinds. -/
def cConvert : CVal ℕ → CMemType → CVal ℕ
  | .vundef, _ => .vundef
  | .vint n, .int8 => .vint ((n + 128) % 256 - 128)
  | .vint n, .uint8 => .vint (n % 256)
  | .vint n, .int16 => .vint ((n + 32768) % 65536 - 32768)
  | .vint n, .uint16 => .vint (n % 65536)
  | .vint n, .int32 => .vint ((n + 2147483648) % 4294967296 - 2147483648)
  | .vint n, .uint32 => .vint (n % 4294967296)
  | .vint n, .int64 => .vint n
  | .vint _, .ptr32 => .vundef
  | .vptr b ofs, .ptr32 => .vptr b ofs
  | .vptr _ _, _ => .vundef

/-- `cConvert` maps `vundef` to `vundef` for every C memory type. -/
theorem cConvert_vundef (τ : CMemType) : cConvert .vundef τ = .vundef := by
  rfl

/-- `cConvert` preserves `ValInject`. -/
theorem cConvert_valInject (emb : BlockEmb ℕ) (v₁ v₂ : CVal ℕ) (τ : CMemType)
    (hv : ValInject emb v₁ v₂) :
    ValInject emb (cConvert v₁ τ) (cConvert v₂ τ) := by
  cases hv with
  | undef =>
      rw [cConvert_vundef]
      exact .undef _
  | int n =>
      cases τ <;> first | exact .int _ | exact .undef _
  | ptr hmap =>
      cases τ <;> first | exact .ptr hmap | exact .undef _

/-- Concrete `ValSpec` on `CVal ℕ` for `cMemTypeSpec`. -/
@[expose]
def cNatValSpec : ValSpec.{0, 0} cMemTypeSpec :=
  cValSpec cMemTypeSpec ℕ cConvert cConvert_vundef

/-- Concrete `ValEmbSpec` for `ValInject` on `cNatValSpec`. -/
def cNatValInjectSpec : ValEmbSpec cMemTypeSpec cNatValSpec ℕ :=
  cValInjectSpec cMemTypeSpec ℕ cConvert cConvert_vundef cConvert_valInject

/-- Concrete `RefinedMemoryModel` with an unbounded allocator (`enoughFreeMemory := true`). -/
def cUnboundedMemModel : RefinedMemoryModel cMemTypeSpec cNatValSpec ℕ
    (ConcreteMem cMemTypeSpec cNatValSpec) :=
  concreteRefinedMemoryModel (fun _ _ ↦ true)

/-- Concrete `RefinedMemoryModel` with a resource-bounded allocator rejecting allocations beyond
    `maxBlocks` blocks or `maxSpan` bytes (illustrating Section 5 `Make` functor parameterization,
    `main.tex:607-614`). -/
def cBoundedMemModel (maxBlocks : ℕ) (maxSpan : ℤ) :
    RefinedMemoryModel cMemTypeSpec cNatValSpec ℕ (ConcreteMem cMemTypeSpec cNatValSpec) :=
  concreteRefinedMemoryModel (fun m sz ↦ decide (m.nextblock < maxBlocks) && decide (sz ≤ maxSpan))

private lemma cUnbounded_alloc_zero_eight_validInt32
    {m₁ : ConcreteMem cMemTypeSpec cNatValSpec}
    (ha : cUnboundedMemModel.alloc cUnboundedMemModel.empty 0 8 = some (0, m₁)) :
    cUnboundedMemModel.ValidPointer .int32 m₁ 0 0 := by
  have hvb : cUnboundedMemModel.validBlock m₁ 0 :=
    (cUnboundedMemModel.valid_block_alloc_inv ha).mpr (Or.inl rfl)
  have hb := cUnboundedMemModel.bounds_alloc_same ha
  exact ⟨hvb, by rw [hb]; omega, by rw [hb]; decide, by decide⟩

/-- Non-vacuity witness 1: multi-block concrete execution exhibiting allocation, compatible
    signed/unsigned reload (S6), overlapping write invalidating a wider read to `vundef` (S8),
    cross-block preservation (S7), deallocation (S12), and bounded-allocator failure
    (`main.tex:225`). -/
theorem nonvacuity_concrete_execution :
    ∃ (m₁ m₂ m₃ m₄ m₅ : ConcreteMem cMemTypeSpec cNatValSpec),
      cUnboundedMemModel.alloc cUnboundedMemModel.empty 0 8 = some (0, m₁) ∧
      cUnboundedMemModel.store .int32 m₁ 0 0 (.vint 42) = some m₂ ∧
      cUnboundedMemModel.load .uint32 m₂ 0 0 = some (.vint 42) ∧
      cUnboundedMemModel.store .int16 m₂ 0 2 (.vint 7) = some m₃ ∧
      cUnboundedMemModel.load .int32 m₃ 0 0 = some .vundef ∧
      cUnboundedMemModel.load .int16 m₃ 0 2 = some (.vint 7) ∧
      cUnboundedMemModel.alloc m₃ 0 16 = some (1, m₄) ∧
      cUnboundedMemModel.free m₄ 0 = some m₅ ∧
      ¬ cUnboundedMemModel.validBlock m₅ 0 ∧
      cUnboundedMemModel.validBlock m₅ 1 ∧
      (cBoundedMemModel 1 8).alloc m₁ 0 4 = none := by
  let m₀ := cUnboundedMemModel.empty
  let m₁ : ConcreteMem cMemTypeSpec cNatValSpec := concreteAllocState m₀ 0 8
  have ha₁ : cUnboundedMemModel.alloc m₀ 0 8 = some (0, m₁) := by
    simpa [cUnboundedMemModel, m₀, m₁] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₀) (l := 0) (h := 8) rfl
  have hv₁ : cUnboundedMemModel.ValidPointer .int32 m₁ 0 0 :=
    cUnbounded_alloc_zero_eight_validInt32 ha₁
  rcases cUnboundedMemModel.valid_pointer_store hv₁ (.vint 42) with ⟨m₂, hs₂⟩
  have hl₂ : cUnboundedMemModel.load .uint32 m₂ 0 0 = some (.vint 42) := by
    have := cUnboundedMemModel.load_store_same hs₂ (τ' := .uint32) rfl
    exact this
  have hv₂ : cUnboundedMemModel.ValidPointer .int16 m₂ 0 2 := by
    have hvb : cUnboundedMemModel.validBlock m₂ 0 :=
      (cUnboundedMemModel.valid_block_store_inv hs₂).mpr hv₁.valid_block
    have hb : cUnboundedMemModel.bounds m₂ 0 = (0, 8) := by
      rw [cUnboundedMemModel.bounds_store hs₂, cUnboundedMemModel.bounds_alloc_same ha₁]
    exact ⟨hvb, by rw [hb]; omega, by rw [hb]; decide, by decide⟩
  rcases cUnboundedMemModel.valid_pointer_store hv₂ (.vint 7) with ⟨m₃, hs₃⟩
  have hv₃_i32 : cUnboundedMemModel.ValidPointer .int32 m₃ 0 0 :=
    (store_valid_pointer_inv cUnboundedMemModel.toAbstractMemoryModel hs₃).mpr
      ((store_valid_pointer_inv cUnboundedMemModel.toAbstractMemoryModel hs₂).mpr hv₁)
  have hl₃_undef : cUnboundedMemModel.load .int32 m₃ 0 0 = some .vundef :=
    cUnboundedMemModel.load_store_overlap hs₃ hv₃_i32 (Or.inl (by decide)) (by decide) (by decide)
  have hl₃_i16 : cUnboundedMemModel.load .int16 m₃ 0 2 = some (.vint 7) :=
    cUnboundedMemModel.load_store_same hs₃ (τ' := .int16) rfl
  let m₄ : ConcreteMem cMemTypeSpec cNatValSpec := concreteAllocState m₃ 0 16
  have hnb₁ : m₁.nextblock = 1 := by
    simp [m₁, m₀, cUnboundedMemModel]
  have hnb₃ : m₃.nextblock = 1 := by
    have hnb₂ : m₂.nextblock = 1 := by
      have hst : cUnboundedMemModel.store .int32 m₁ 0 0 (.vint 42) =
          some (concreteStoreState m₁ .int32 0 0 (.vint 42)) :=
        concreteRefinedMemoryModel_store_eq (fun _ _ ↦ true) hv₁
      rw [hst] at hs₂
      cases hs₂
      exact (concreteStoreState_nextblock m₁ .int32 0 0 (.vint 42)).trans hnb₁
    have hst : cUnboundedMemModel.store .int16 m₂ 0 2 (.vint 7) =
        some (concreteStoreState m₂ .int16 0 2 (.vint 7)) :=
      concreteRefinedMemoryModel_store_eq (fun _ _ ↦ true) hv₂
    rw [hst] at hs₃
    cases hs₃
    exact (concreteStoreState_nextblock m₂ .int16 0 2 (.vint 7)).trans hnb₂
  have ha₄ : cUnboundedMemModel.alloc m₃ 0 16 = some (1, m₄) := by
    simpa [cUnboundedMemModel, m₄, hnb₃] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₃) (l := 0) (h := 16) rfl
  have hvb₄_0 : cUnboundedMemModel.validBlock m₄ 0 :=
    (cUnboundedMemModel.valid_block_alloc_inv ha₄).mpr (Or.inr hv₃_i32.valid_block)
  have hvb₄_1 : cUnboundedMemModel.validBlock m₄ 1 :=
    (cUnboundedMemModel.valid_block_alloc_inv ha₄).mpr (Or.inl rfl)
  rcases cUnboundedMemModel.valid_block_free_exists hvb₄_0 with ⟨m₅, hf₅⟩
  have hnv₅_0 : ¬ cUnboundedMemModel.validBlock m₅ 0 := by
    intro hc
    exact ((cUnboundedMemModel.valid_block_free_inv hf₅).mp hc).1 rfl
  have hv₅_1 : cUnboundedMemModel.validBlock m₅ 1 :=
    (cUnboundedMemModel.valid_block_free_inv hf₅).mpr ⟨by decide, hvb₄_1⟩
  have hfail : (cBoundedMemModel 1 8).alloc m₁ 0 4 = none := by
    apply concreteRefinedMemoryModel_alloc_eq_none
    simp [hnb₁]
  exact ⟨m₁, m₂, m₃, m₄, m₅, ha₁, hs₂, hl₂, hs₃, hl₃_undef, hl₃_i16, ha₄, hf₅, hnv₅_0, hv₅_1, hfail⟩

/-- Non-vacuity witness 2: concrete `MemExtends` stack-frame enlargement (`[0, 8)` to `[0, 16)`)
    followed by a shared store at offset `0` and an extra spilling store at offset `8` in `m₂`. -/
theorem nonvacuity_memExtends :
    ∃ (m₁ m₂ m₁' m₂' m₂'' : ConcreteMem cMemTypeSpec cNatValSpec),
      cUnboundedMemModel.alloc cUnboundedMemModel.empty 0 8 = some (0, m₁) ∧
      cUnboundedMemModel.alloc cUnboundedMemModel.empty 0 16 = some (0, m₂) ∧
      MemExtends cUnboundedMemModel m₁ m₂ ∧
      cUnboundedMemModel.store .int32 m₁ 0 0 (.vint 11) = some m₁' ∧
      cUnboundedMemModel.store .int32 m₂ 0 0 (.vint 11) = some m₂' ∧
      cUnboundedMemModel.store .int32 m₂' 0 8 (.vint 99) = some m₂'' ∧
      MemExtends cUnboundedMemModel m₁' m₂'' := by
  let m₀ := cUnboundedMemModel.empty
  let m₁ := concreteAllocState m₀ 0 8
  let m₂ := concreteAllocState m₀ 0 16
  have ha₁ : cUnboundedMemModel.alloc m₀ 0 8 = some (0, m₁) := by
    simpa [cUnboundedMemModel, m₀, m₁] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₀) (l := 0) (h := 8) rfl
  have ha₂ : cUnboundedMemModel.alloc m₀ 0 16 = some (0, m₂) := by
    simpa [cUnboundedMemModel, m₀, m₂] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₀) (l := 0) (h := 16) rfl
  have hext₀ : MemExtends cUnboundedMemModel m₁ m₂ :=
    (alloc_extends cUnboundedMemModel (memExtends_empty cUnboundedMemModel) ha₁ ha₂
      (by omega) (by omega)).2
  have hv₁ : cUnboundedMemModel.ValidPointer .int32 m₁ 0 0 :=
    cUnbounded_alloc_zero_eight_validInt32 ha₁
  rcases cUnboundedMemModel.valid_pointer_store hv₁ (.vint 11) with ⟨m₁', hs₁⟩
  rcases store_extends cUnboundedMemModel hext₀ hs₁ with ⟨m₂', hs₂, hext₁⟩
  have hv₂_spill : cUnboundedMemModel.ValidPointer .int32 m₂' 0 8 := by
    have hvb : cUnboundedMemModel.validBlock m₂' 0 :=
      (cUnboundedMemModel.valid_block_store_inv hs₂).mpr
        ((cUnboundedMemModel.valid_block_alloc_inv ha₂).mpr (Or.inl rfl))
    have hb : cUnboundedMemModel.bounds m₂' 0 = (0, 16) := by
      rw [cUnboundedMemModel.bounds_store hs₂, cUnboundedMemModel.bounds_alloc_same ha₂]
    exact ⟨hvb, by rw [hb]; omega, by rw [hb]; decide, by decide⟩
  rcases cUnboundedMemModel.valid_pointer_store hv₂_spill (.vint 99) with ⟨m₂'', hs₂'⟩
  have hext₂ : MemExtends cUnboundedMemModel m₁' m₂'' := by
    apply store_outside_extends cUnboundedMemModel hext₁ hs₂'
    intro _ _
    have hb : cUnboundedMemModel.bounds m₁' 0 = (0, 8) := by
      rw [cUnboundedMemModel.bounds_store hs₁, cUnboundedMemModel.bounds_alloc_same ha₁]
    rw [hb]
    right
    omega
  exact ⟨m₁, m₂, m₁', m₂', m₂'', ha₁, ha₂, hext₀, hs₁, hs₂, hs₂', hext₂⟩

/-- Non-vacuity witness 3: concrete `MemLessdef` refinement exercising the constructive
    `concrete_store_lessdef` witness (`concreteStoreState`, `main.tex:455-457`) where `vundef`
    in `m₁` is refined to `.vint 99` in `m₂`. -/
theorem nonvacuity_memLessdef :
    ∃ (m₁ m₁' : ConcreteMem cMemTypeSpec cNatValSpec),
      cUnboundedMemModel.alloc cUnboundedMemModel.empty 0 8 = some (0, m₁) ∧
      cUnboundedMemModel.store .int32 m₁ 0 0 .vundef = some m₁' ∧
      cUnboundedMemModel.store .int32 m₁ 0 0 (.vint 99) =
        some (concreteStoreState m₁ .int32 0 0 (.vint 99)) ∧
      MemLessdef cUnboundedMemModel m₁' (concreteStoreState m₁ .int32 0 0 (.vint 99)) := by
  let m₀ := cUnboundedMemModel.empty
  let m₁ := concreteAllocState m₀ 0 8
  have ha₁ : cUnboundedMemModel.alloc m₀ 0 8 = some (0, m₁) := by
    simpa [cUnboundedMemModel, m₀, m₁] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₀) (l := 0) (h := 8) rfl
  have hv₁ : cUnboundedMemModel.ValidPointer .int32 m₁ 0 0 :=
    cUnbounded_alloc_zero_eight_validInt32 ha₁
  rcases cUnboundedMemModel.valid_pointer_store hv₁ .vundef with ⟨m₁', hs₁⟩
  have hld₀ : MemLessdef cUnboundedMemModel m₁ m₁ := memLessdef_refl cUnboundedMemModel m₁
  have ⟨hs₂, hld₁⟩ :=
    concrete_store_lessdef (fun _ _ ↦ true) hld₀ hs₁ (valLessdef_undef _ (CVal.vint 99))
  exact ⟨m₁, m₁', ha₁, hs₁, hs₂, hld₁⟩

/-- Non-vacuity witness 4: end-to-end `Clight` to `Cminor` stack-frame merging witness
    allocating 3 source local blocks (`[0, 4)` at offset `0`, `[0, 4)` unmapped, `[0, 4)` at
    offset `4`) into a single `[0, 8)` target stack frame block via `allocList_alloc_inject`,
    storing a pointer value via `store_mapped_inject`, and deallocating the frame via
    `freeList_free_right_inject`. -/
theorem nonvacuity_memInject_stackMerge :
    let specs : List AllocSpec :=
      [⟨0, 4, some 0⟩, ⟨0, 4, none⟩, ⟨0, 4, some 4⟩]
    ∃ (bs : List ℕ) (m₁ m₂ m₁' m₂' m₁'' m₂'' : ConcreteMem cMemTypeSpec cNatValSpec)
      (emb' : BlockEmb ℕ),
      cUnboundedMemModel.allocList cUnboundedMemModel.empty (specs.map fun s ↦ (s.lo, s.hi)) =
        some (bs, m₁) ∧
      cUnboundedMemModel.alloc cUnboundedMemModel.empty 0 8 = some (0, m₂) ∧
      bs = [0, 1, 2] ∧
      emb' 0 = some (0, 0) ∧
      emb' 1 = none ∧
      emb' 2 = some (0, 4) ∧
      MemInject cUnboundedMemModel cNatValInjectSpec emb' m₁ m₂ ∧
      cUnboundedMemModel.store .ptr32 m₁ 2 0 (.vptr 0 0) = some m₁' ∧
      cUnboundedMemModel.store .ptr32 m₂ 0 4 (.vptr 0 0) = some m₂' ∧
      MemInject cUnboundedMemModel cNatValInjectSpec emb' m₁' m₂' ∧
      cUnboundedMemModel.freeList m₁' bs = some m₁'' ∧
      cUnboundedMemModel.free m₂' 0 = some m₂'' ∧
      MemInject cUnboundedMemModel cNatValInjectSpec emb' m₁'' m₂'' := by
  let specs : List AllocSpec := [⟨0, 4, some 0⟩, ⟨0, 4, none⟩, ⟨0, 4, some 4⟩]
  let m₀ := cUnboundedMemModel.empty
  let m₁a := concreteAllocState m₀ 0 4
  let m₁b := concreteAllocState m₁a 0 4
  let m₁ := concreteAllocState m₁b 0 4
  let m₂ := concreteAllocState m₀ 0 8
  have ha₁a : cUnboundedMemModel.alloc m₀ 0 4 = some (0, m₁a) := by
    simpa [cUnboundedMemModel, m₀, m₁a] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₀) (l := 0) (h := 4) rfl
  have ha₁b : cUnboundedMemModel.alloc m₁a 0 4 = some (1, m₁b) := by
    simpa [cUnboundedMemModel, m₀, m₁a, m₁b] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₁a) (l := 0) (h := 4) rfl
  have ha₁c : cUnboundedMemModel.alloc m₁b 0 4 = some (2, m₁) := by
    simpa [cUnboundedMemModel, m₀, m₁a, m₁b, m₁] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₁b) (l := 0) (h := 4) rfl
  have ha₁ : cUnboundedMemModel.allocList m₀
      (specs.map fun s ↦ (s.lo, s.hi)) = some ([0, 1, 2], m₁) := by
    simp only [specs, List.map_cons, List.map_nil]
    rw [cUnboundedMemModel.toAbstractMemoryOps.allocList_cons_eq_some_iff]
    refine ⟨0, m₁a, [1, 2], rfl, ha₁a, ?_⟩
    rw [cUnboundedMemModel.toAbstractMemoryOps.allocList_cons_eq_some_iff]
    refine ⟨1, m₁b, [2], rfl, ha₁b, ?_⟩
    rw [cUnboundedMemModel.toAbstractMemoryOps.allocList_cons_eq_some_iff]
    exact ⟨2, m₁, [], rfl, ha₁c, AbstractMemoryOps.allocList_nil _ _⟩
  have ha₂ : cUnboundedMemModel.alloc m₀ 0 8 = some (0, m₂) := by
    simpa [cUnboundedMemModel, m₀, m₂] using
      concreteRefinedMemoryModel_alloc_eq_some (T := cMemTypeSpec) (V := cNatValSpec)
        (fun _ _ ↦ true) (m := m₀) (l := 0) (h := 8) rfl
  have hbounds : ∀ s ∈ specs, ∀ d, s.delta = some d → 0 ≤ s.lo + d ∧ s.hi + d ≤ 8 := by
    intro s hs d hd
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> cases hd <;> dsimp only <;> omega
  have halign : ∀ s ∈ specs, ∀ d, s.delta = some d →
      ∀ τ ofs, s.lo ≤ ofs → ofs + cMemTypeSpec.sizeof τ ≤ s.hi →
        cMemTypeSpec.alignof τ ∣ ofs → cMemTypeSpec.alignof τ ∣ d := by
    intro s hs d hd τ ofs hlo hhi _
    simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · cases hd
      exact Int.dvd_zero _
    · cases hd
    · cases hd
      dsimp only at hlo hhi
      cases τ <;> first | decide | (exfalso; change ofs + 8 ≤ 4 at hhi; omega)
  have hpw : specs.Pairwise AllocSpec.Disjoint := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro s' hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      refine AllocSpec.disjoint_iff.mpr fun d₁ d₂ h₁ h₂ _ _ ↦ ?_
      rcases hs' with rfl | rfl
      · cases h₂
      · cases h₁; cases h₂; left; dsimp only; omega
    · intro s' hs'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      refine AllocSpec.disjoint_iff.mpr fun _ _ h₁ _ _ _ ↦ ?_
      cases h₁
  rcases allocList_alloc_inject cUnboundedMemModel cNatValInjectSpec
      (memInject_empty cUnboundedMemModel cNatValInjectSpec) ha₂ ha₁ hbounds halign hpw with
    ⟨emb', _, _, hmap, hinj⟩
  rw [allocListMapping_cons_iff, allocListMapping_cons_iff, allocListMapping_cons_iff] at hmap
  rcases hmap with ⟨hm0, hm1, hm2, _⟩
  have hemb0 : emb' 0 = some (0, 0) := hm0
  have hemb1 : emb' 1 = none := hm1
  have hemb2 : emb' 2 = some (0, 4) := hm2
  have hv_ptr : cUnboundedMemModel.ValidPointer .ptr32 m₁ 2 0 := by
    have hvb : cUnboundedMemModel.validBlock m₁ 2 :=
      (allocList_validBlock_inv cUnboundedMemModel ha₁).mpr (Or.inl (by simp))
    have hb : cUnboundedMemModel.bounds m₁ 2 = (0, 4) := cUnboundedMemModel.bounds_alloc_same ha₁c
    exact ⟨hvb, by rw [hb]; omega, by rw [hb]; decide, by decide⟩
  rcases cUnboundedMemModel.valid_pointer_store hv_ptr (.vptr 0 0) with ⟨m₁', hs₁'⟩
  have hval : cNatValInjectSpec.rel emb' (.vptr 0 0) (.vptr 0 0) :=
    (cValInjectSpec_rel_iff cMemTypeSpec ℕ cConvert cConvert_vundef cConvert_valInject emb'
      (.vptr 0 0) (.vptr 0 0)).mpr (ValInject.ptr hemb0)
  rcases store_mapped_inject cUnboundedMemModel cNatValInjectSpec hinj hemb2 hs₁' hval with
    ⟨m₂', hs₂', hinj'⟩
  have hs₂'_clean : cUnboundedMemModel.store .ptr32 m₂ 0 4 (.vptr 0 0) = some m₂' := by
    simpa using hs₂'
  have hvb₁'_0 : cUnboundedMemModel.validBlock m₁' 0 :=
    (cUnboundedMemModel.valid_block_store_inv hs₁').mpr
      ((allocList_validBlock_inv cUnboundedMemModel ha₁).mpr (Or.inl (by simp)))
  rcases cUnboundedMemModel.valid_block_free_exists hvb₁'_0 with ⟨mf₁, hff₁⟩
  have hvb_mf₁_1 : cUnboundedMemModel.validBlock mf₁ 1 :=
    (cUnboundedMemModel.valid_block_free_inv hff₁).mpr ⟨by decide,
      (cUnboundedMemModel.valid_block_store_inv hs₁').mpr
        ((allocList_validBlock_inv cUnboundedMemModel ha₁).mpr (Or.inl (by simp)))⟩
  rcases cUnboundedMemModel.valid_block_free_exists hvb_mf₁_1 with ⟨mf₂, hff₂⟩
  have hvb_mf₂_2 : cUnboundedMemModel.validBlock mf₂ 2 :=
    (cUnboundedMemModel.valid_block_free_inv hff₂).mpr ⟨by decide,
      (cUnboundedMemModel.valid_block_free_inv hff₁).mpr ⟨by decide,
        (cUnboundedMemModel.valid_block_store_inv hs₁').mpr
          ((allocList_validBlock_inv cUnboundedMemModel ha₁).mpr (Or.inl (by simp)))⟩⟩
  rcases cUnboundedMemModel.valid_block_free_exists hvb_mf₂_2 with ⟨m₁'', hff₃⟩
  have hfl : cUnboundedMemModel.freeList m₁' [0, 1, 2] = some m₁'' := by
    rw [cUnboundedMemModel.toAbstractMemoryOps.freeList_cons_eq_some_iff]
    refine ⟨mf₁, hff₁, ?_⟩
    rw [cUnboundedMemModel.toAbstractMemoryOps.freeList_cons_eq_some_iff]
    refine ⟨mf₂, hff₂, ?_⟩
    rw [cUnboundedMemModel.toAbstractMemoryOps.freeList_cons_eq_some_iff]
    exact ⟨m₁'', hff₃, AbstractMemoryOps.freeList_nil _ _⟩
  have hvb₂'_0 : cUnboundedMemModel.validBlock m₂' 0 :=
    (cUnboundedMemModel.valid_block_store_inv hs₂'_clean).mpr
      ((cUnboundedMemModel.valid_block_alloc_inv ha₂).mpr (Or.inl rfl))
  rcases cUnboundedMemModel.valid_block_free_exists hvb₂'_0 with ⟨m₂'', hf₂''⟩
  have hinj'' : MemInject cUnboundedMemModel cNatValInjectSpec emb' m₁'' m₂'' := by
    apply freeList_free_right_inject cUnboundedMemModel cNatValInjectSpec hinj' hfl hf₂''
    intro b₁ d hvb₁ _
    have hvb_pre := (cUnboundedMemModel.valid_block_store_inv hs₁').mp hvb₁
    rcases (allocList_validBlock_inv cUnboundedMemModel ha₁).mp hvb_pre with hmem | hcontra
    · exact hmem
    · exact absurd hcontra (cUnboundedMemModel.not_valid_empty b₁)
  exact ⟨[0, 1, 2], m₁, m₂, m₁', m₂', m₁'', m₂'', emb',
    ha₁, ha₂, rfl, hemb0, hemb1, hemb2, hinj, hs₁', hs₂'_clean, hinj', hfl, hf₂'', hinj''⟩

end Papers.arxiv_2212_02425

end
