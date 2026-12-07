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

public import Mathlib.Data.Int.Notation
import Mathlib.Tactic.Ext

/-!
# Abstract and Refined Memory Model Specifications

Core algebraic specifications for Leroy and Blazy's C-like memory model as formalized in Why3 by
Barroso, Pereira, and Ravara (`arXiv:2212.02425`, Section 2.2, `main.tex:199-258`, and Section 5,
`main.tex:604-616`).

## Main definitions

- `MemTypeSpec`: memory data types (`memtype`) with positive size (`sizeof`), positive alignment
  (`alignof`), and reflexive symmetric type compatibility (`compat`).
- `ValSpec`: abstract values (`val`) with distinguished undefined value `vundef` and type
  conversion `convert`.
- `AbstractMemoryOps`: memory states (`mem`), initial state `empty`, operations `alloc`, `free`,
  `load`, `store`, block validity `m ⊨ b`, block bounds `B(m, b)`, valid access
  `ValidPointer` (`m ⊨ τ @ b, i`), and list operations `freeList` and `allocList`.
- `AbstractMemoryModel`: the abstract memory model axiomatization covering good and not-so-good
  variables (axioms S5--S8), block validity (S9--S13), block bounds (S14--S17), and valid access
  characterization (S18).
- `RefinedMemoryModel`: extension with block freshness `m # b` (properties P30--P34) and
  allocation determinism with respect to memory domains (property P35).
- `ValEmbSpec`, `EmbNoOverlap`, `MemEmb`, `AllocSpec`: generic memory-embedding specifications
  supporting `Rel_Mem`, `Mem_Extends`, `Mem_Lessdef`, and `Mem_Inject`.
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

/-- Memory data types (`memtype` in `main.tex:222-223`, `alignof` in `main.tex:607`) equipped with
    byte sizes, alignments, and decidable type compatibility (`τ ~ τ'`). -/
structure MemTypeSpec where
  /-- Carrier type of memory access types (`memtype`). -/
  MemType : Type u
  /-- Byte size `|τ|` of a memory type (`main.tex:281`). -/
  sizeof : MemType → ℤ
  /-- Byte alignment of a memory type (`main.tex:607`). -/
  alignof : MemType → ℤ
  /-- Decidable compatibility relation `τ ~ τ'` (`main.tex:239`). -/
  compat : MemType → MemType → Bool
  /-- Every memory type occupies at least one byte. -/
  sizeof_pos : ∀ τ, 0 < sizeof τ
  /-- Every memory type has positive alignment. -/
  alignof_pos : ∀ τ, 0 < alignof τ
  /-- Every memory type is compatible with itself. -/
  compat_refl : ∀ τ, compat τ τ = true
  /-- Type compatibility is symmetric. -/
  compat_symm : ∀ {τ₁ τ₂}, compat τ₁ τ₂ = true → compat τ₂ τ₁ = true
  /-- Compatible memory types have equal byte sizes. -/
  compat_sizeof : ∀ {τ₁ τ₂}, compat τ₁ τ₂ = true → sizeof τ₁ = sizeof τ₂
  /-- Compatible memory types have equal alignments. -/
  compat_alignof : ∀ {τ₁ τ₂}, compat τ₁ τ₂ = true → alignof τ₁ = alignof τ₂

/-- Abstract values (`val` in `main.tex:203`) with an undefined value `vundef` and conversion
    `convert(v, τ)` (`main.tex:239`). -/
structure ValSpec (T : MemTypeSpec.{u}) where
  /-- Carrier type of stored values (`val`). -/
  Val : Type v
  /-- Distinguished undefined value (`vundef`). -/
  vundef : Val
  /-- Type conversion applied on compatible loads (`convert(v, τ)`). -/
  convert : Val → T.MemType → Val
  /-- Converting `vundef` to any memory type produces `vundef`. -/
  convert_vundef : ∀ τ, convert vundef τ = vundef

/-- Operations and base predicates of a Leroy--Blazy memory model (`main.tex:204-251`). -/
structure AbstractMemoryOps (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T)
    (Block : Type w) (Mem : Type m) where
  /-- Initial empty memory state (`main.tex:213`). -/
  empty : Mem
  /-- Allocate a fresh block with inclusive lower bound `l` and exclusive upper bound `h`
      (`main.tex:220`). -/
  alloc : Mem → ℤ → ℤ → Option (Block × Mem)
  /-- Deallocate a block (`main.tex:221`). -/
  free : Mem → Block → Option Mem
  /-- Load a value of type `τ` from block `b` at byte offset `i` (`main.tex:222`). -/
  load : T.MemType → Mem → Block → ℤ → Option V.Val
  /-- Store a value `v` of type `τ` into block `b` at byte offset `i` (`main.tex:223`). -/
  store : T.MemType → Mem → Block → ℤ → V.Val → Option Mem
  /-- Block validity relation `m ⊨ b` (`main.tex:243`). -/
  validBlock : Mem → Block → Prop
  /-- Inclusive lower and exclusive upper bounds `B(m, b) = [l, h)` (`main.tex:247`). -/
  bounds : Mem → Block → ℤ × ℤ

/-- Valid memory access `m ⊨ τ @ b, ofs` (`main.tex:250-251`; `valid_pointer_` in
    `main.tex:427-428, 680`): block `b` is valid in `m`, the byte range
    `[ofs, ofs + sizeof τ)` lies inside `bounds m b`, and `ofs` is aligned to `alignof τ`. -/
structure AbstractMemoryOps.ValidPointer {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem)
    (τ : T.MemType) (m : Mem) (b : Block) (ofs : ℤ) : Prop where
  /-- Block `b` is valid in memory `m`. -/
  valid_block : O.validBlock m b
  /-- Access offset is at or above the inclusive lower bound of `b`. -/
  low_le : (O.bounds m b).1 ≤ ofs
  /-- End of the accessed range is at or below the exclusive upper bound of `b`. -/
  le_high : ofs + T.sizeof τ ≤ (O.bounds m b).2
  /-- Access offset is aligned to `alignof τ`. -/
  aligned : T.alignof τ ∣ ofs

/-- Sequential deallocation of a list of blocks (used by `free_list_*` in Table 1,
    `main.tex:474-477`). -/
def AbstractMemoryOps.freeList {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) : Mem → List Block → Option Mem
  | m, [] => some m
  | m, b :: bs =>
      match O.free m b with
      | none => none
      | some m' => O.freeList m' bs

/-- Sequential allocation of a list of `(low, high)` block bounds (used by `alloc_list_*`
    in Table 1, `main.tex:478-479`). -/
def AbstractMemoryOps.allocList {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) : Mem → List (ℤ × ℤ) → Option (List Block × Mem)
  | m, [] => some ([], m)
  | m, (l, h) :: rest =>
      match O.alloc m l h with
      | none => none
      | some (b, m₁) =>
          match O.allocList m₁ rest with
          | none => none
          | some (bs, m₂) => some (b :: bs, m₂)

/-- Freeing the empty list leaves memory unchanged. -/
@[simp]
theorem AbstractMemoryOps.freeList_nil {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) (m : Mem) :
    O.freeList m [] = some m := by
  rfl

/-- Characterization of `freeList` succeeding on a cons list. -/
theorem AbstractMemoryOps.freeList_cons_eq_some_iff {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) (m m' : Mem) (b : Block) (bs : List Block) :
    O.freeList m (b :: bs) = some m' ↔
      ∃ m₁, O.free m b = some m₁ ∧ O.freeList m₁ bs = some m' := by
  change (match O.free m b with | none => none | some m₁ => O.freeList m₁ bs) = some m' ↔ _
  cases h : O.free m b with
  | none =>
      simp
  | some m₁ =>
      simp

/-- Allocating the empty list of bounds produces the empty block list and unchanged memory. -/
@[simp]
theorem AbstractMemoryOps.allocList_nil {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) (m : Mem) :
    O.allocList m [] = some ([], m) := by
  rfl

/-- Characterization of `allocList` succeeding on a cons list. -/
theorem AbstractMemoryOps.allocList_cons_eq_some_iff {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) (m m' : Mem) (l h : ℤ)
    (rest : List (ℤ × ℤ)) (bs : List Block) :
    O.allocList m ((l, h) :: rest) = some (bs, m') ↔
      ∃ b m₁ bs',
        bs = b :: bs' ∧ O.alloc m l h = some (b, m₁) ∧ O.allocList m₁ rest = some (bs', m') := by
  change
    (match O.alloc m l h with
      | none => none
      | some (b, m₁) =>
          match O.allocList m₁ rest with
          | none => none
          | some (bs', m₂) => some (b :: bs', m₂)) = some (bs, m') ↔ _
  cases ha : O.alloc m l h with
  | none =>
      simp
  | some p =>
      rcases p with ⟨b, m₁⟩
      dsimp only
      cases hr : O.allocList m₁ rest with
      | none =>
          constructor
          · intro hcontra
            cases hcontra
          · rintro ⟨b₀, m₀, bs₀, _, h1, h2⟩
            cases h1
            rw [hr] at h2
            cases h2
      | some q =>
          rcases q with ⟨bs', m₂⟩
          constructor
          · intro heq
            cases heq
            exact ⟨b, m₁, bs', rfl, rfl, hr⟩
          · rintro ⟨b₀, m₀, bs₀, rfl, h1, h2⟩
            cases h1
            rw [hr] at h2
            cases h2
            rfl

/-- Axiomatization of Leroy and Blazy's abstract memory model (`main.tex:234-251`, axioms
    S5--S18). -/
structure AbstractMemoryModel (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T)
    (Block : Type w) (Mem : Type m) extends AbstractMemoryOps T V Block Mem where
  /-- Axiom S5a: allocating block `b` preserves loads in every other block `b' ≠ b`. -/
  load_alloc_other :
    ∀ {m l h b m' τ b' i},
      alloc m l h = some (b, m') → b' ≠ b → load τ m' b' i = load τ m b' i
  /-- Axiom S5b: valid loads in a freshly allocated block return `vundef`. -/
  load_alloc_same :
    ∀ {m l h b m' τ i},
      alloc m l h = some (b, m') →
      toAbstractMemoryOps.ValidPointer τ m' b i →
      load τ m' b i = some V.vundef
  /-- Axiom S5c: freeing block `b` preserves loads in every other block `b' ≠ b`. -/
  load_free_other :
    ∀ {m b m' τ b' i},
      free m b = some m' → b' ≠ b → load τ m' b' i = load τ m b' i
  /-- Axiom S6: loading after storing at the same location with a compatible type returns
      `convert(v, τ')`. -/
  load_store_same :
    ∀ {τ m b i v m' τ'},
      store τ m b i v = some m' → T.compat τ τ' = true →
      load τ' m' b i = some (V.convert v τ')
  /-- Axiom S7: storing commutes with loading at any disjoint block or non-overlapping offset. -/
  load_store_disjoint :
    ∀ {τ m b i v m' τ' b' i'},
      store τ m b i v = some m' →
      (b' ≠ b ∨ i' + T.sizeof τ' ≤ i ∨ i + T.sizeof τ ≤ i') →
      load τ' m' b' i' = load τ' m b' i'
  /-- Axiom S8: loading from a valid location that overlaps a store at a distinct offset or with
      an incompatible type yields `vundef`. -/
  load_store_overlap :
    ∀ {τ m b i v m' τ' i'},
      store τ m b i v = some m' →
      toAbstractMemoryOps.ValidPointer τ' m' b i' →
      (i' ≠ i ∨ T.compat τ τ' = false) →
      i < i' + T.sizeof τ' →
      i' < i + T.sizeof τ →
      load τ' m' b i' = some V.vundef
  /-- Axiom S9: no block is valid in `empty`. -/
  not_valid_empty : ∀ b, ¬ validBlock empty b
  /-- Axiom S10: a freshly allocated block was not previously valid. -/
  alloc_not_valid : ∀ {m l h b m'}, alloc m l h = some (b, m') → ¬ validBlock m b
  /-- Axiom S11: `alloc` makes only the new block valid and preserves validity of all others. -/
  valid_block_alloc_inv :
    ∀ {m l h b m' b'},
      alloc m l h = some (b, m') → (validBlock m' b' ↔ b' = b ∨ validBlock m b')
  /-- Axiom S12a: `free` only succeeds on valid blocks. -/
  free_valid_block : ∀ {m b m'}, free m b = some m' → validBlock m b
  /-- Axiom S12b: every valid block can be freed. -/
  valid_block_free_exists : ∀ {m b}, validBlock m b → ∃ m', free m b = some m'
  /-- Axiom S12c: `free` invalidates only the freed block and preserves validity of all others. -/
  valid_block_free_inv :
    ∀ {m b m' b'},
      free m b = some m' → (validBlock m' b' ↔ b' ≠ b ∧ validBlock m b')
  /-- Axiom S13: `store` preserves block validity. -/
  valid_block_store_inv :
    ∀ {τ m b i v m' b'},
      store τ m b i v = some m' → (validBlock m' b' ↔ validBlock m b')
  /-- Axiom S14: a freshly allocated block receives the requested bounds `(l, h)`. -/
  bounds_alloc_same :
    ∀ {m l h b m'}, alloc m l h = some (b, m') → bounds m' b = (l, h)
  /-- Axiom S15: `alloc` preserves bounds of all previously existing blocks. -/
  bounds_alloc_other :
    ∀ {m l h b m' b'},
      alloc m l h = some (b, m') → b' ≠ b → bounds m' b' = bounds m b'
  /-- Axiom S16: `store` preserves all block bounds. -/
  bounds_store :
    ∀ {τ m b i v m' b'},
      store τ m b i v = some m' → bounds m' b' = bounds m b'
  /-- Axiom S17: `free` preserves bounds of every other block. -/
  bounds_free :
    ∀ {m b m' b'},
      free m b = some m' → b' ≠ b → bounds m' b' = bounds m b'
  /-- Axiom S18a: every valid access succeeds for `load`. -/
  valid_pointer_load :
    ∀ {τ m b i}, toAbstractMemoryOps.ValidPointer τ m b i → ∃ v, load τ m b i = some v
  /-- Axiom S18b: a successful `load` implies valid access (`M.load_valid_pointer`,
      `main.tex:690`). -/
  load_valid_pointer :
    ∀ {τ m b i v}, load τ m b i = some v → toAbstractMemoryOps.ValidPointer τ m b i
  /-- Axiom S18c: every valid access succeeds for `store` (`M.valid_pointer_store`,
      `main.tex:684`). -/
  valid_pointer_store :
    ∀ {τ m b i},
      toAbstractMemoryOps.ValidPointer τ m b i → ∀ v, ∃ m', store τ m b i v = some m'
  /-- Axiom S18d: a successful `store` implies valid access (`M.store_valid_pointer`,
      `main.tex:681`). -/
  store_valid_pointer :
    ∀ {τ m b i v m'}, store τ m b i v = some m' → toAbstractMemoryOps.ValidPointer τ m b i

/-- Refined abstract memory model extending `AbstractMemoryModel` with block freshness `m # b`
    (properties P30--P34, `main.tex:254`) and allocation determinism (property P35,
    `main.tex:257`). -/
structure RefinedMemoryModel (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T)
    (Block : Type w) (Mem : Type m) extends AbstractMemoryModel T V Block Mem where
  /-- Block freshness relation `m # b`: block `b` has never been allocated in `m`. -/
  freshBlock : Mem → Block → Prop
  /-- Property P30: valid blocks and fresh blocks are mutually exclusive. -/
  valid_not_fresh : ∀ {m b}, validBlock m b → ¬ freshBlock m b
  /-- Property P31: every block is fresh in `empty`. -/
  fresh_empty : ∀ b, freshBlock empty b
  /-- Property P32a: `alloc` returns a previously fresh block. -/
  alloc_fresh_block : ∀ {m l h b m'}, alloc m l h = some (b, m') → freshBlock m b
  /-- Property P32b: `alloc` removes only the allocated block from fresh blocks. -/
  fresh_alloc_inv :
    ∀ {m l h b m' b'},
      alloc m l h = some (b, m') → (freshBlock m' b' ↔ b' ≠ b ∧ freshBlock m b')
  /-- Property P33: `free` never re-introduces a block as fresh. -/
  fresh_free_inv :
    ∀ {m b m' b'},
      free m b = some m' → (freshBlock m' b' ↔ freshBlock m b')
  /-- Property P34: `store` preserves block freshness. -/
  fresh_store_inv :
    ∀ {τ m b i v m' b'},
      store τ m b i v = some m' → (freshBlock m' b' ↔ freshBlock m b')
  /-- Property P35: `alloc` chooses the same fresh block on any two memory states with the same
      freshness domain (`main.tex:257`). -/
  alloc_determinism :
    ∀ {m₁ m₂ l₁ h₁ l₂ h₂ b₁ b₂ m₁' m₂'},
      (∀ b, freshBlock m₁ b ↔ freshBlock m₂ b) →
      alloc m₁ l₁ h₁ = some (b₁, m₁') →
      alloc m₂ l₂ h₂ = some (b₂, m₂') →
      b₁ = b₂

/-- Partial block-embedding map `emb : Block → Option (Block × ℤ)` (`main.tex:422`). -/
abbrev BlockEmb (Block : Type w) : Type w := Block → Option (Block × ℤ)

/-- Monotone extension order on partial block embeddings: every mapping in `emb₁` is preserved
    unchanged by `emb₂`. -/
def embIncr {Block : Type w} (emb₁ emb₂ : BlockEmb Block) : Prop :=
  ∀ b r, emb₁ b = some r → emb₂ b = some r

/-- Characterization of `embIncr`. -/
theorem embIncr_iff {Block : Type w} {emb₁ emb₂ : BlockEmb Block} :
    embIncr emb₁ emb₂ ↔ ∀ b r, emb₁ b = some r → emb₂ b = some r := by
  rfl

/-- Applying an embedding increment to an existing mapping. -/
theorem embIncr.apply {Block : Type w} {emb₁ emb₂ : BlockEmb Block}
    (h : embIncr emb₁ emb₂) {b : Block} {r : Block × ℤ} (hb : emb₁ b = some r) :
    emb₂ b = some r :=
  (embIncr_iff.mp h) b r hb

/-- `embIncr` is reflexive. -/
theorem embIncr_refl {Block : Type w} (emb : BlockEmb Block) : embIncr emb emb := by
  exact embIncr_iff.mpr (fun _ _ h ↦ h)

/-- `embIncr` is transitive. -/
theorem embIncr_trans {Block : Type w} {e₁ e₂ e₃ : BlockEmb Block}
    (h₁₂ : embIncr e₁ e₂) (h₂₃ : embIncr e₂ e₃) : embIncr e₁ e₃ := by
  exact embIncr_iff.mpr (fun b r h ↦ h₂₃.apply (h₁₂.apply h))

/-- Specification of a value-embedding predicate `valEmb` (`main.tex:422`) parameterized by a
    partial block embedding `BlockEmb Block`. -/
structure ValEmbSpec (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T) (Block : Type w) where
  /-- Value relation under a block embedding. -/
  rel : BlockEmb Block → V.Val → V.Val → Prop
  /-- Undefined values are related to every target value. -/
  rel_undef : ∀ emb v, rel emb V.vundef v
  /-- Value embeddings are preserved by `convert`. -/
  rel_convert : ∀ emb v₁ v₂ τ, rel emb v₁ v₂ → rel emb (V.convert v₁ τ) (V.convert v₂ τ)
  /-- Value embeddings are monotone with respect to extension of the block embedding. -/
  rel_incr : ∀ {emb₁ emb₂ v₁ v₂}, embIncr emb₁ emb₂ → rel emb₁ v₁ v₂ → rel emb₂ v₁ v₂

/-- No-overlap condition on a block embedding (`embedding_no_overlap_*` in Table 1,
    `main.tex:476`): distinct non-empty valid source blocks mapped into the same target block have
    disjoint shifted byte ranges. -/
def EmbNoOverlap {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem) (emb : BlockEmb Block) (mem : Mem) : Prop :=
  ∀ b₁ b₁' b₂ d₁ d₁',
    O.validBlock mem b₁ →
    O.validBlock mem b₁' →
    b₁ ≠ b₁' →
    emb b₁ = some (b₂, d₁) →
    emb b₁' = some (b₂, d₁') →
    (O.bounds mem b₁).1 < (O.bounds mem b₁).2 →
    (O.bounds mem b₁').1 < (O.bounds mem b₁').2 →
    (O.bounds mem b₁).2 + d₁ ≤ (O.bounds mem b₁').1 + d₁' ∨
      (O.bounds mem b₁').2 + d₁' ≤ (O.bounds mem b₁).1 + d₁

/-- Characterization of `EmbNoOverlap`. -/
theorem embNoOverlap_iff {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    {O : AbstractMemoryOps T V Block Mem} {emb : BlockEmb Block} {mem : Mem} :
    EmbNoOverlap O emb mem ↔
      ∀ b₁ b₁' b₂ d₁ d₁',
        O.validBlock mem b₁ →
        O.validBlock mem b₁' →
        b₁ ≠ b₁' →
        emb b₁ = some (b₂, d₁) →
        emb b₁' = some (b₂, d₁') →
        (O.bounds mem b₁).1 < (O.bounds mem b₁).2 →
        (O.bounds mem b₁').1 < (O.bounds mem b₁').2 →
        (O.bounds mem b₁).2 + d₁ ≤ (O.bounds mem b₁').1 + d₁' ∨
          (O.bounds mem b₁').2 + d₁' ≤ (O.bounds mem b₁).1 + d₁ := by
  rfl

/-- Generic memory embedding between two memory states (`Rel_Mem` in Table 2, `main.tex:329, 520`,
    and `store_mapped_emb` in `main.tex:421-429, 676-696`). -/
structure MemEmb {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}
    {Block : Type w} {Mem : Type m}
    (O : AbstractMemoryOps T V Block Mem)
    (VE : ValEmbSpec T V Block)
    (emb : BlockEmb Block) (m₁ m₂ : Mem) : Prop where
  /-- Mapped valid blocks of `m₁` land in valid blocks of `m₂`. -/
  emb_valid :
    ∀ {b₁ b₂ d}, O.validBlock m₁ b₁ → emb b₁ = some (b₂, d) → O.validBlock m₂ b₂
  /-- Shifted bounds of mapped valid blocks fit inside the target block bounds. -/
  emb_bounds :
    ∀ {b₁ b₂ d},
      O.validBlock m₁ b₁ → emb b₁ = some (b₂, d) →
      (O.bounds m₂ b₂).1 ≤ (O.bounds m₁ b₁).1 + d ∧
        (O.bounds m₁ b₁).2 + d ≤ (O.bounds m₂ b₂).2
  /-- Shifting preserves alignment for every valid access in `m₁`. -/
  emb_align :
    ∀ {τ b₁ ofs b₂ d},
      O.ValidPointer τ m₁ b₁ ofs → emb b₁ = some (b₂, d) → T.alignof τ ∣ d
  /-- Distinct non-empty valid source blocks mapped to the same target block do not overlap. -/
  emb_no_overlap : EmbNoOverlap O emb m₁
  /-- Every successful load in a mapped source block corresponds to a related load in `m₂`. -/
  emb_contents :
    ∀ {τ b₁ ofs v₁ b₂ d},
      emb b₁ = some (b₂, d) →
      O.load τ m₁ b₁ ofs = some v₁ →
      ∃ v₂, O.load τ m₂ b₂ (ofs + d) = some v₂ ∧ VE.rel emb v₁ v₂

/-- Allocation specification for one source block in `alloc_list_left_inject` and
    `alloc_list_alloc_inject` (Table 1 #8--#9, `main.tex:478-479`). -/
@[ext]
structure AllocSpec where
  /-- Inclusive lower bound of the allocated source block. -/
  lo : ℤ
  /-- Exclusive upper bound of the allocated source block. -/
  hi : ℤ
  /-- Optional shift offset inside the target stack block (`none` if unmapped). -/
  delta : Option ℤ

/-- Pairwise disjointness between two `AllocSpec` entries when both are mapped and non-empty. -/
def AllocSpec.Disjoint (s₁ s₂ : AllocSpec) : Prop :=
  ∀ d₁ d₂, s₁.delta = some d₁ → s₂.delta = some d₂ →
    s₁.lo < s₁.hi → s₂.lo < s₂.hi →
    s₁.hi + d₁ ≤ s₂.lo + d₂ ∨ s₂.hi + d₂ ≤ s₁.lo + d₁

/-- Characterization of `AllocSpec.Disjoint`. -/
theorem AllocSpec.disjoint_iff {s₁ s₂ : AllocSpec} :
    s₁.Disjoint s₂ ↔
      ∀ d₁ d₂, s₁.delta = some d₁ → s₂.delta = some d₂ →
        s₁.lo < s₁.hi → s₂.lo < s₂.hi →
        s₁.hi + d₁ ≤ s₂.lo + d₂ ∨ s₂.hi + d₂ ≤ s₁.lo + d₁ := by
  rfl

/-- `AllocSpec.Disjoint` is symmetric. -/
theorem AllocSpec.Disjoint.symm {s₁ s₂ : AllocSpec} (h : s₁.Disjoint s₂) : s₂.Disjoint s₁ := by
  refine AllocSpec.disjoint_iff.mpr (fun d₂ d₁ h₂ h₁ hl₂ hl₁ ↦ ?_)
  exact (AllocSpec.disjoint_iff.mp h d₁ d₂ h₁ h₂ hl₁ hl₂).symm

end Papers.arxiv_2212_02425

end
