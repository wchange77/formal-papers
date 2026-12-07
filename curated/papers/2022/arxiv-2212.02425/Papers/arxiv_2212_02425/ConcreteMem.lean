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
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ext

/-!
# Concrete Memory Model Implementation (`Concrete_Mem`)

Executable concrete implementation of Leroy and Blazy's memory model, corresponding to module
`Concrete_Mem` (Table 2, `main.tex:520`), the byte-content routines `set_cont`, `check_cont`, and
`store_contents` (Section 3, `main.tex:379-458`), and the functorial parameterization over
`enough_free_memory` (Section 5, `main.tex:604-616`).

## Main definitions

- `Content`, `BlockContents`: byte-indexed block contents `ℤ → Option (memtype × val)`.
- `setCont`, `checkCont`, `storeContents`, `loadContents`: byte-level block storage routines.
- `ConcreteMem`: concrete memory state (`nextblock`, `bounds`, `freed`, `contents`, matching
  `mem_'mk` in `main.tex:455-457`).
- `concreteAlloc`, `concreteFree`, `concreteLoad`, `concreteStore`: executable operations
  parameterized by `enoughFreeMemory : ConcreteMem T V → ℤ → Bool`.
- `concreteRefinedMemoryModel`: proof that the concrete implementation satisfies every axiom of
  `AbstractMemoryModel` (S5--S18) and `RefinedMemoryModel` (P30--P35).

## Main results

- `checkCont_charact` (`check_cont_charact`, Table 1 #1, `main.tex:471`)
- `setCont_outside` (`set_cont_outside`, Table 1 #2, `main.tex:391-412`)
- `setCont_inside` (`set_cont_inside`, Table 1 #3, `main.tex:473`)
- `concreteAbstractMemoryModel`, `concreteRefinedMemoryModel`
-/

public section

namespace Papers.arxiv_2212_02425

universe u v

section ByteContents

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}

/-- A single byte-cell content (`option (memtype, value)` in `main.tex:387`). -/
abbrev Content (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T) : Type (max u v) :=
  Option (T.MemType × V.Val)

/-- Per-block content map from byte offsets to stored typed values (`int -> content` in
    `main.tex:401`). -/
abbrev BlockContents (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T) : Type (max u v) :=
  ℤ → Content T V

/-- Clear `n` consecutive byte cells starting at offset `ofs` (`set_cont` in
    `main.tex:401-405`). -/
def setCont (f : BlockContents T V) (ofs : ℤ) : ℕ → BlockContents T V
  | 0 => f
  | n + 1 => setCont (Function.update f ofs none) (ofs + 1) n

/-- Clearing zero bytes leaves block contents unchanged. -/
@[simp]
theorem setCont_zero (f : BlockContents T V) (ofs : ℤ) :
    setCont f ofs 0 = f := by
  rfl

/-- Step equation for `setCont`. -/
@[simp]
theorem setCont_succ (f : BlockContents T V) (ofs : ℤ) (n : ℕ) :
    setCont f ofs (n + 1) = setCont (Function.update f ofs none) (ofs + 1) n := by
  rfl

/-- Table 1 #2 (`set_cont_outside`, `main.tex:391-412`): `setCont f ofs n` leaves every byte
    offset outside `[ofs, ofs + n)` unchanged. -/
theorem setCont_outside :
    ∀ (n : ℕ) (f : BlockContents T V) (ofs i : ℤ),
      (i < ofs ∨ ofs + (n : ℤ) ≤ i) →
      setCont f ofs n i = f i
  | 0, f, _, _, _ => by
      simp
  | n + 1, f, ofs, i, hout => by
      rw [setCont_succ]
      have hout' : i < ofs + 1 ∨ (ofs + 1) + (n : ℤ) ≤ i := by omega
      have hne : i ≠ ofs := by omega
      rw [setCont_outside n (Function.update f ofs none) (ofs + 1) i hout']
      exact Function.update_of_ne hne none f

/-- Table 1 #3 (`set_cont_inside`, `main.tex:473`): `setCont f ofs n` sets every byte offset in
    `[ofs, ofs + n)` to `none`. -/
theorem setCont_inside :
    ∀ (n : ℕ) (f : BlockContents T V) (ofs i : ℤ),
      ofs ≤ i → i < ofs + (n : ℤ) →
      setCont f ofs n i = none
  | 0, _, _, _, hlo, hhi => by
      omega
  | n + 1, f, ofs, i, hlo, hhi => by
      rw [setCont_succ]
      by_cases heq : i = ofs
      · subst heq
        have hout : i < i + 1 ∨ (i + 1) + (n : ℤ) ≤ i := Or.inl (by omega)
        rw [setCont_outside n (Function.update f i none) (i + 1) i hout]
        exact Function.update_self i none f
      · have hlo' : ofs + 1 ≤ i := by omega
        have hhi' : i < (ofs + 1) + (n : ℤ) := by omega
        exact setCont_inside n (Function.update f ofs none) (ofs + 1) i hlo' hhi'

/-- Check that `n` consecutive byte cells starting at `ofs` are all `none` (`check_cont` in
    Table 1 #1, `main.tex:471`). -/
def checkCont (f : BlockContents T V) (ofs : ℤ) : ℕ → Bool
  | 0 => true
  | n + 1 => (f ofs).isNone && checkCont f (ofs + 1) n

/-- Checking zero consecutive byte cells always succeeds. -/
@[simp]
theorem checkCont_zero (f : BlockContents T V) (ofs : ℤ) :
    checkCont f ofs 0 = true := by
  rfl

/-- Step equation for `checkCont`. -/
@[simp]
theorem checkCont_succ (f : BlockContents T V) (ofs : ℤ) (n : ℕ) :
    checkCont f ofs (n + 1) = ((f ofs).isNone && checkCont f (ofs + 1) n) := by
  rfl

/-- Table 1 #1 (`check_cont_charact`, `main.tex:471`): `checkCont f ofs n = true` if and only
    if every byte cell in `[ofs, ofs + n)` holds `none`. -/
theorem checkCont_charact :
    ∀ (n : ℕ) (f : BlockContents T V) (ofs : ℤ),
      checkCont f ofs n = true ↔ ∀ i : ℤ, ofs ≤ i → i < ofs + (n : ℤ) → f i = none
  | 0, f, ofs => by
      simp only [checkCont_zero, true_iff]
      intro i hlo hhi
      omega
  | n + 1, f, ofs => by
      rw [checkCont_succ, Bool.and_eq_true, Option.isNone_iff_eq_none,
        checkCont_charact n f (ofs + 1)]
      constructor
      · rintro ⟨h0, hrest⟩ i hlo hhi
        by_cases heq : i = ofs
        · exact heq ▸ h0
        · exact hrest i (by omega) (by omega)
      · intro hall
        refine ⟨hall ofs (by omega) (by omega), fun i hlo hhi ↦ hall i (by omega) (by omega)⟩

/-- `checkCont` agrees on any two content maps that agree on `[ofs, ofs + n)`. -/
theorem checkCont_congr {f g : BlockContents T V} {ofs : ℤ} {n : ℕ}
    (hfg : ∀ i : ℤ, ofs ≤ i → i < ofs + (n : ℤ) → f i = g i) :
    checkCont f ofs n = checkCont g ofs n := by
  apply Bool.eq_iff_iff.mpr
  rw [checkCont_charact, checkCont_charact]
  constructor
  · intro hf i hlo hhi
    rw [← hfg i hlo hhi]
    exact hf i hlo hhi
  · intro hg i hlo hhi
    rw [hfg i hlo hhi]
    exact hg i hlo hhi

/-- An all-`none` content map passes `checkCont` at every offset and width. -/
theorem checkCont_empty (ofs : ℤ) (n : ℕ) :
    checkCont (fun _ ↦ (none : Content T V)) ofs n = true :=
  (checkCont_charact n _ ofs).mpr (fun _ _ _ ↦ rfl)

/-- Store a typed value `(τ, v)` at offset `ofs` in a block content map (`store_contents` in
    `main.tex:456`): clears the trailing bytes `(ofs, ofs + sizeof τ)` and writes `some (τ, v)`
    at `ofs`. -/
def storeContents (f : BlockContents T V) (τ : T.MemType) (ofs : ℤ) (v : V.Val) :
    BlockContents T V :=
  Function.update (setCont f (ofs + 1) (T.sizeof τ - 1).toNat) ofs (some (τ, v))

/-- Reading the stored head offset returns `some (τ, v)`. -/
theorem storeContents_self (f : BlockContents T V) (τ : T.MemType) (ofs : ℤ) (v : V.Val) :
    storeContents f τ ofs v ofs = some (τ, v) := by
  change Function.update (setCont f (ofs + 1) (T.sizeof τ - 1).toNat) ofs (some (τ, v)) ofs = _
  exact Function.update_self ofs (some (τ, v)) (setCont f (ofs + 1) (T.sizeof τ - 1).toNat)

/-- Strict interior offsets of a stored range are cleared to `none`. -/
theorem storeContents_inside (f : BlockContents T V) (τ : T.MemType) (ofs : ℤ) (v : V.Val)
    {i : ℤ} (hlo : ofs < i) (hhi : i < ofs + T.sizeof τ) :
    storeContents f τ ofs v i = none := by
  change Function.update (setCont f (ofs + 1) (T.sizeof τ - 1).toNat) ofs (some (τ, v)) i = none
  have hne : i ≠ ofs := by omega
  rw [Function.update_of_ne hne]
  have hpos : 0 < T.sizeof τ := T.sizeof_pos τ
  exact setCont_inside (T.sizeof τ - 1).toNat f (ofs + 1) i (by omega) (by omega)

/-- Offsets outside `[ofs, ofs + sizeof τ)` are untouched by `storeContents`. -/
theorem storeContents_outside (f : BlockContents T V) (τ : T.MemType) (ofs : ℤ) (v : V.Val)
    {i : ℤ} (hout : i < ofs ∨ ofs + T.sizeof τ ≤ i) :
    storeContents f τ ofs v i = f i := by
  change Function.update (setCont f (ofs + 1) (T.sizeof τ - 1).toNat) ofs (some (τ, v)) i = f i
  have hpos : 0 < T.sizeof τ := T.sizeof_pos τ
  have hne : i ≠ ofs := by omega
  rw [Function.update_of_ne hne]
  exact setCont_outside (T.sizeof τ - 1).toNat f (ofs + 1) i (by omega)

/-- Load a value of type `τ` at offset `ofs` from a block content map: returns `convert v τ`
    when `f ofs = some (τ', v)`, `compat τ' τ = true`, and all trailing bytes in
    `(ofs, ofs + sizeof τ)` are `none`; otherwise returns `vundef`. -/
def loadContents (f : BlockContents T V) (τ : T.MemType) (ofs : ℤ) : V.Val :=
  match f ofs with
  | some (τ', v) =>
      if T.compat τ' τ && checkCont f (ofs + 1) (T.sizeof τ - 1).toNat then
        V.convert v τ
      else
        V.vundef
  | none => V.vundef

/-- Loading from an empty block content map always yields `vundef`. -/
theorem loadContents_empty (τ : T.MemType) (ofs : ℤ) :
    loadContents (fun _ ↦ (none : Content T V)) τ ofs = V.vundef := by
  rfl

/-- Loading after storing at the same offset with a compatible type returns `convert v τ'`. -/
theorem loadContents_storeContents_same (f : BlockContents T V) (τ τ' : T.MemType)
    (ofs : ℤ) (v : V.Val) (hc : T.compat τ τ' = true) :
    loadContents (storeContents f τ ofs v) τ' ofs = V.convert v τ' := by
  have hsz : T.sizeof τ = T.sizeof τ' := T.compat_sizeof hc
  have hpos : 0 < T.sizeof τ' := T.sizeof_pos τ'
  have hchk : checkCont (storeContents f τ ofs v) (ofs + 1) (T.sizeof τ' - 1).toNat = true := by
    rw [checkCont_charact]
    intro i hlo hhi
    exact storeContents_inside f τ ofs v (by omega) (by omega)
  change
    (match storeContents f τ ofs v ofs with
      | some (τ₀, v₀) =>
          if T.compat τ₀ τ' &&
              checkCont (storeContents f τ ofs v) (ofs + 1) (T.sizeof τ' - 1).toNat then
            V.convert v₀ τ'
          else V.vundef
      | none => V.vundef) = V.convert v τ'
  rw [storeContents_self]
  dsimp only
  rw [hc, hchk]
  rfl

/-- Loading after storing at a disjoint offset range returns the prior value. -/
theorem loadContents_storeContents_disjoint (f : BlockContents T V) (τ τ' : T.MemType)
    (ofs ofs' : ℤ) (v : V.Val)
    (hdisj : ofs' + T.sizeof τ' ≤ ofs ∨ ofs + T.sizeof τ ≤ ofs') :
    loadContents (storeContents f τ ofs v) τ' ofs' = loadContents f τ' ofs' := by
  have hpos' : 0 < T.sizeof τ' := T.sizeof_pos τ'
  have hhead : storeContents f τ ofs v ofs' = f ofs' :=
    storeContents_outside f τ ofs v (by omega)
  have hchk :
      checkCont (storeContents f τ ofs v) (ofs' + 1) (T.sizeof τ' - 1).toNat =
        checkCont f (ofs' + 1) (T.sizeof τ' - 1).toNat := by
    apply checkCont_congr
    intro i hlo hhi
    exact storeContents_outside f τ ofs v (by omega)
  change
    (match storeContents f τ ofs v ofs' with
      | some (τ₀, v₀) =>
          if T.compat τ₀ τ' &&
              checkCont (storeContents f τ ofs v) (ofs' + 1) (T.sizeof τ' - 1).toNat then
            V.convert v₀ τ'
          else V.vundef
      | none => V.vundef) =
    (match f ofs' with
      | some (τ₀, v₀) =>
          if T.compat τ₀ τ' && checkCont f (ofs' + 1) (T.sizeof τ' - 1).toNat then
            V.convert v₀ τ'
          else V.vundef
      | none => V.vundef)
  rw [hhead, hchk]

/-- Loading after an overlapping store at a distinct offset or incompatible type returns
    `vundef`. -/
theorem loadContents_storeContents_overlap (f : BlockContents T V) (τ τ' : T.MemType)
    (ofs ofs' : ℤ) (v : V.Val)
    (hne : ofs' ≠ ofs ∨ T.compat τ τ' = false)
    (h₁ : ofs < ofs' + T.sizeof τ')
    (h₂ : ofs' < ofs + T.sizeof τ) :
    loadContents (storeContents f τ ofs v) τ' ofs' = V.vundef := by
  have hpos' : 0 < T.sizeof τ' := T.sizeof_pos τ'
  change
    (match storeContents f τ ofs v ofs' with
      | some (τ₀, v₀) =>
          if T.compat τ₀ τ' &&
              checkCont (storeContents f τ ofs v) (ofs' + 1) (T.sizeof τ' - 1).toNat then
            V.convert v₀ τ'
          else V.vundef
      | none => V.vundef) = V.vundef
  by_cases heq : ofs' = ofs
  · subst heq
    have hnc : T.compat τ τ' = false := by
      rcases hne with hcontra | hnc
      · exact absurd rfl hcontra
      · exact hnc
    rw [storeContents_self]
    dsimp only
    rw [hnc]
    rfl
  · by_cases hlt : ofs < ofs'
    · rw [storeContents_inside f τ ofs v hlt h₂]
    · have hgt : ofs' < ofs := by omega
      have hchk :
          checkCont (storeContents f τ ofs v) (ofs' + 1) (T.sizeof τ' - 1).toNat = false := by
        cases hc : checkCont (storeContents f τ ofs v) (ofs' + 1) (T.sizeof τ' - 1).toNat with
        | false => rfl
        | true =>
            have hnone := (checkCont_charact _ _ _).mp hc ofs (by omega) (by omega)
            rw [storeContents_self] at hnone
            cases hnone
      rw [hchk]
      cases storeContents f τ ofs v ofs' with
      | none => rfl
      | some p => simp

end ByteContents

section ConcreteMemoryModel

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T}

/-- Concrete memory state (`mem_'mk` in `main.tex:455-457`) with natural-number block
    identifiers `0, 1, 2, ...`, per-block bounds, deallocation flags, and typed byte contents. -/
@[ext]
structure ConcreteMem (T : MemTypeSpec.{u}) (V : ValSpec.{u, v} T) where
  /-- Next fresh block identifier (`m.nextblock`). -/
  nextblock : ℕ
  /-- Lower (inclusive) and upper (exclusive) byte bounds of each block (`m.bounds_`). -/
  bounds : ℕ → ℤ × ℤ
  /-- Deallocation flag of each block (`m.freed`: `true` iff deallocated). -/
  freed : ℕ → Bool
  /-- Byte-indexed typed contents of each block (`m.contents`). -/
  contents : ℕ → BlockContents T V

/-- Initial empty concrete memory state (`empty` in `main.tex:213`). -/
def concreteEmpty : ConcreteMem T V where
  nextblock := 0
  bounds := fun _ ↦ (0, 0)
  freed := fun _ ↦ false
  contents := fun _ _ ↦ none

/-- Computable block-validity check in `ConcreteMem`. -/
def concreteValidBlockb (m : ConcreteMem T V) (b : ℕ) : Bool :=
  decide (b < m.nextblock) && !m.freed b

/-- Block validity predicate `m ⊨ b` in `ConcreteMem`. -/
def concreteValidBlock (m : ConcreteMem T V) (b : ℕ) : Prop :=
  b < m.nextblock ∧ m.freed b = false

/-- `concreteValidBlockb` reflects `concreteValidBlock`. -/
theorem concreteValidBlockb_eq_true_iff (m : ConcreteMem T V) (b : ℕ) :
    concreteValidBlockb m b = true ↔ concreteValidBlock m b := by
  change (decide (b < m.nextblock) && !m.freed b) = true ↔ b < m.nextblock ∧ m.freed b = false
  simp

/-- Block freshness predicate `m # b` in `ConcreteMem`. -/
def concreteFreshBlock (m : ConcreteMem T V) (b : ℕ) : Prop :=
  m.nextblock ≤ b

/-- Computable valid-pointer check in `ConcreteMem`. -/
def concreteValidPointerb (τ : T.MemType) (m : ConcreteMem T V) (b : ℕ) (ofs : ℤ) : Bool :=
  concreteValidBlockb m b &&
    decide ((m.bounds b).1 ≤ ofs) &&
    decide (ofs + T.sizeof τ ≤ (m.bounds b).2) &&
    decide (ofs % T.alignof τ = 0)

/-- Updated concrete memory state produced by allocating a fresh block with bounds `(l, h)`. -/
def concreteAllocState (m : ConcreteMem T V) (l h : ℤ) : ConcreteMem T V where
  nextblock := m.nextblock + 1
  bounds := Function.update m.bounds m.nextblock (l, h)
  freed := Function.update m.freed m.nextblock false
  contents := Function.update m.contents m.nextblock (fun _ ↦ none)

/-- Concrete memory allocation parameterized by `enoughFreeMemory` (Section 5 `Make` functor,
    `main.tex:607-614`). -/
def concreteAlloc (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    (m : ConcreteMem T V) (l h : ℤ) : Option (ℕ × ConcreteMem T V) :=
  if enoughFreeMemory m (h - l) then
    some (m.nextblock, concreteAllocState m l h)
  else
    none

/-- Updated concrete memory state produced by freeing block `b`. -/
def concreteFreeState (m : ConcreteMem T V) (b : ℕ) : ConcreteMem T V where
  nextblock := m.nextblock
  bounds := m.bounds
  freed := Function.update m.freed b true
  contents := m.contents

/-- Concrete memory deallocation. -/
def concreteFree (m : ConcreteMem T V) (b : ℕ) : Option (ConcreteMem T V) :=
  if concreteValidBlockb m b then
    some (concreteFreeState m b)
  else
    none

/-- Concrete typed memory load. -/
def concreteLoad (τ : T.MemType) (m : ConcreteMem T V) (b : ℕ) (ofs : ℤ) : Option V.Val :=
  if concreteValidPointerb τ m b ofs then
    some (loadContents (m.contents b) τ ofs)
  else
    none

/-- Updated concrete memory state produced by a valid store (matching the explicit witness
    `mem_'mk` in `main.tex:455-457`). -/
def concreteStoreState (m : ConcreteMem T V) (τ : T.MemType) (b : ℕ) (ofs : ℤ) (v : V.Val) :
    ConcreteMem T V where
  nextblock := m.nextblock
  bounds := m.bounds
  freed := m.freed
  contents := Function.update m.contents b (storeContents (m.contents b) τ ofs v)

/-- Concrete typed memory store. -/
def concreteStore (τ : T.MemType) (m : ConcreteMem T V) (b : ℕ) (ofs : ℤ) (v : V.Val) :
    Option (ConcreteMem T V) :=
  if concreteValidPointerb τ m b ofs then
    some (concreteStoreState m τ b ofs v)
  else
    none

/-- Concrete `AbstractMemoryOps` bundle parameterized by `enoughFreeMemory`. -/
def concreteMemoryOps (enoughFreeMemory : ConcreteMem T V → ℤ → Bool) :
    AbstractMemoryOps T V ℕ (ConcreteMem T V) where
  empty := concreteEmpty
  alloc := concreteAlloc enoughFreeMemory
  free := concreteFree
  load := concreteLoad
  store := concreteStore
  validBlock := concreteValidBlock
  bounds := fun m b ↦ m.bounds b

/-- `concreteValidPointerb` reflects `ValidPointer` on `concreteMemoryOps`. -/
theorem concreteValidPointerb_eq_true_iff
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    (τ : T.MemType) (m : ConcreteMem T V) (b : ℕ) (ofs : ℤ) :
    concreteValidPointerb τ m b ofs = true ↔
      (concreteMemoryOps enoughFreeMemory).ValidPointer τ m b ofs := by
  change
    (concreteValidBlockb m b && decide ((m.bounds b).1 ≤ ofs) &&
      decide (ofs + T.sizeof τ ≤ (m.bounds b).2) && decide (ofs % T.alignof τ = 0)) = true ↔ _
  simp only [Bool.and_eq_true, concreteValidBlockb_eq_true_iff, decide_eq_true_eq,
    ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨⟨⟨hv, hlo⟩, hhi⟩, hal⟩
    exact ⟨hv, hlo, hhi, hal⟩
  · intro hv
    exact ⟨⟨⟨hv.valid_block, hv.low_le⟩, hv.le_high⟩, hv.aligned⟩

private theorem concreteAlloc_eq_some_iff
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {m m' : ConcreteMem T V} {l h : ℤ} {b : ℕ} :
    concreteAlloc enoughFreeMemory m l h = some (b, m') ↔
      enoughFreeMemory m (h - l) = true ∧ b = m.nextblock ∧ m' = concreteAllocState m l h := by
  change (if enoughFreeMemory m (h - l) then
      some (m.nextblock, concreteAllocState m l h) else none) = some (b, m') ↔ _
  cases he : enoughFreeMemory m (h - l) with
  | false => simp
  | true =>
      constructor
      · intro hs
        cases hs
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨_, rfl, rfl⟩
        rfl

private theorem concreteFree_eq_some_iff {m m' : ConcreteMem T V} {b : ℕ} :
    concreteFree m b = some m' ↔ concreteValidBlock m b ∧ m' = concreteFreeState m b := by
  change (if concreteValidBlockb m b then some (concreteFreeState m b) else none) = some m' ↔ _
  cases hv : concreteValidBlockb m b with
  | false =>
      have hnv : ¬ concreteValidBlock m b := by
        intro hc
        have := (concreteValidBlockb_eq_true_iff m b).mpr hc
        rw [hv] at this
        cases this
      simp [hnv]
  | true =>
      have hvc : concreteValidBlock m b := (concreteValidBlockb_eq_true_iff m b).mp hv
      constructor
      · intro hs
        cases hs
        exact ⟨hvc, rfl⟩
      · rintro ⟨_, rfl⟩
        rfl

private theorem concreteStore_eq_some_iff
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {τ : T.MemType} {m m' : ConcreteMem T V} {b : ℕ} {ofs : ℤ} {v : V.Val} :
    concreteStore τ m b ofs v = some m' ↔
      (concreteMemoryOps enoughFreeMemory).ValidPointer τ m b ofs ∧
        m' = concreteStoreState m τ b ofs v := by
  change (if concreteValidPointerb τ m b ofs then
      some (concreteStoreState m τ b ofs v) else none) = some m' ↔ _
  cases hv : concreteValidPointerb τ m b ofs with
  | false =>
      have hnv : ¬ (concreteMemoryOps enoughFreeMemory).ValidPointer τ m b ofs := by
        intro hc
        have := (concreteValidPointerb_eq_true_iff enoughFreeMemory τ m b ofs).mpr hc
        rw [hv] at this
        cases this
      simp [hnv]
  | true =>
      have hvc := (concreteValidPointerb_eq_true_iff enoughFreeMemory τ m b ofs).mp hv
      constructor
      · intro hs
        cases hs
        exact ⟨hvc, rfl⟩
      · rintro ⟨_, rfl⟩
        rfl

/-- Exact characterization of a successful `concreteStore` via `concreteStoreState` (used for the
    constructive witness in `store_lessdef`, `main.tex:452-458`). -/
theorem concreteStore_eq_some_of_validPointer
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {τ : T.MemType} {m : ConcreteMem T V} {b : ℕ} {ofs : ℤ} {v : V.Val}
    (hv : (concreteMemoryOps enoughFreeMemory).ValidPointer τ m b ofs) :
    concreteStore τ m b ofs v = some (concreteStoreState m τ b ofs v) :=
  (concreteStore_eq_some_iff enoughFreeMemory).mpr ⟨hv, rfl⟩

/-- Concrete implementation of Leroy and Blazy's abstract memory model satisfying all axioms
    S5--S18 (`Concrete_Mem` in Table 2, `main.tex:520`, parameterized by `enoughFreeMemory` as in
    Section 5, `main.tex:607-614`). -/
def concreteAbstractMemoryModel (enoughFreeMemory : ConcreteMem T V → ℤ → Bool) :
    AbstractMemoryModel T V ℕ (ConcreteMem T V) where
  toAbstractMemoryOps := concreteMemoryOps enoughFreeMemory
  load_alloc_other := by
    intro m l h b m' τ b' i ha hne
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, rfl⟩
    have hviff :
        concreteValidPointerb τ (concreteAllocState m l h) b' i =
          concreteValidPointerb τ m b' i := by
      apply Bool.eq_iff_iff.mpr
      rw [concreteValidPointerb_eq_true_iff enoughFreeMemory,
        concreteValidPointerb_eq_true_iff enoughFreeMemory]
      have hvb : concreteValidBlock (concreteAllocState m l h) b' ↔ concreteValidBlock m b' := by
        change (b' < m.nextblock + 1 ∧ Function.update m.freed m.nextblock false b' = false) ↔
          b' < m.nextblock ∧ m.freed b' = false
        rw [Function.update_of_ne hne]
        constructor
        · rintro ⟨hlt, hfr⟩
          exact ⟨by omega, hfr⟩
        · rintro ⟨hlt, hfr⟩
          exact ⟨by omega, hfr⟩
      have hbnd : (concreteAllocState m l h).bounds b' = m.bounds b' := by
        dsimp only [concreteAllocState]
        exact Function.update_of_ne hne (l, h) m.bounds
      constructor
      · intro hv
        have hlo : (m.bounds b').1 ≤ i := hbnd ▸ hv.low_le
        have hhi : i + T.sizeof τ ≤ (m.bounds b').2 := hbnd ▸ hv.le_high
        exact ⟨hvb.mp hv.valid_block, hlo, hhi, hv.aligned⟩
      · intro hv
        have hlo : ((concreteAllocState m l h).bounds b').1 ≤ i := hbnd.symm ▸ hv.low_le
        have hhi : i + T.sizeof τ ≤ ((concreteAllocState m l h).bounds b').2 :=
          hbnd.symm ▸ hv.le_high
        exact ⟨hvb.mpr hv.valid_block, hlo, hhi, hv.aligned⟩
    have hcont : (concreteAllocState m l h).contents b' = m.contents b' :=
      Function.update_of_ne hne _ m.contents
    change (if concreteValidPointerb τ (concreteAllocState m l h) b' i then
        some (loadContents ((concreteAllocState m l h).contents b') τ i) else none) =
      (if concreteValidPointerb τ m b' i then some (loadContents (m.contents b') τ i) else none)
    rw [hviff, hcont]
  load_alloc_same := by
    intro m l h b m' τ i ha hv
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, rfl⟩
    have hvp := (concreteValidPointerb_eq_true_iff enoughFreeMemory τ _ m.nextblock i).mpr hv
    change (if concreteValidPointerb τ (concreteAllocState m l h) m.nextblock i then
        some (loadContents ((concreteAllocState m l h).contents m.nextblock) τ i) else none) =
      some V.vundef
    rw [hvp]
    have hcont : (concreteAllocState m l h).contents m.nextblock = fun _ ↦ none := by
      dsimp only [concreteAllocState]
      exact Function.update_self m.nextblock (fun _ ↦ none) m.contents
    rw [hcont]
    exact congrArg some (loadContents_empty τ i)
  load_free_other := by
    intro m b m' τ b' i hf hne
    rcases concreteFree_eq_some_iff.mp hf with ⟨_, rfl⟩
    have hviff :
        concreteValidPointerb τ (concreteFreeState m b) b' i =
          concreteValidPointerb τ m b' i := by
      apply Bool.eq_iff_iff.mpr
      rw [concreteValidPointerb_eq_true_iff enoughFreeMemory,
        concreteValidPointerb_eq_true_iff enoughFreeMemory]
      have hvb' : concreteValidBlock (concreteFreeState m b) b' ↔ concreteValidBlock m b' := by
        change (b' < m.nextblock ∧ Function.update m.freed b true b' = false) ↔
          b' < m.nextblock ∧ m.freed b' = false
        rw [Function.update_of_ne hne]
      constructor
      · intro hv
        exact ⟨hvb'.mp hv.valid_block, hv.low_le, hv.le_high, hv.aligned⟩
      · intro hv
        exact ⟨hvb'.mpr hv.valid_block, hv.low_le, hv.le_high, hv.aligned⟩
    change (if concreteValidPointerb τ (concreteFreeState m b) b' i then
        some (loadContents ((concreteFreeState m b).contents b') τ i) else none) =
      (if concreteValidPointerb τ m b' i then some (loadContents (m.contents b') τ i) else none)
    rw [hviff]
    rfl
  load_store_same := by
    intro τ m b i v m' τ' hs hc
    rcases (concreteStore_eq_some_iff enoughFreeMemory).mp hs with ⟨hv, rfl⟩
    have hsz : T.sizeof τ = T.sizeof τ' := T.compat_sizeof hc
    have hal : T.alignof τ = T.alignof τ' := T.compat_alignof hc
    have hv' : (concreteMemoryOps enoughFreeMemory).ValidPointer τ'
        (concreteStoreState m τ b i v) b i :=
      ⟨hv.valid_block, hv.low_le, hsz ▸ hv.le_high, hal ▸ hv.aligned⟩
    have hvp' : concreteValidPointerb τ' (concreteStoreState m τ b i v) b i = true :=
      (concreteValidPointerb_eq_true_iff enoughFreeMemory τ' _ b i).mpr hv'
    change (if concreteValidPointerb τ' (concreteStoreState m τ b i v) b i then
        some (loadContents ((concreteStoreState m τ b i v).contents b) τ' i) else none) =
      some (V.convert v τ')
    rw [hvp']
    have hcont : (concreteStoreState m τ b i v).contents b = storeContents (m.contents b) τ i v :=
      Function.update_self b _ m.contents
    rw [hcont]
    exact congrArg some (loadContents_storeContents_same (m.contents b) τ τ' i v hc)
  load_store_disjoint := by
    intro τ m b i v m' τ' b' i' hs hdisj
    rcases (concreteStore_eq_some_iff enoughFreeMemory).mp hs with ⟨_, rfl⟩
    have hviff :
        concreteValidPointerb τ' (concreteStoreState m τ b i v) b' i' =
          concreteValidPointerb τ' m b' i' := rfl
    change (if concreteValidPointerb τ' (concreteStoreState m τ b i v) b' i' then
        some (loadContents ((concreteStoreState m τ b i v).contents b') τ' i') else none) =
      (if concreteValidPointerb τ' m b' i' then
        some (loadContents (m.contents b') τ' i') else none)
    rw [hviff]
    cases hvp' : concreteValidPointerb τ' m b' i' with
    | false => rfl
    | true =>
        by_cases hbb : b' = b
        · subst hbb
          have hdisj' : i' + T.sizeof τ' ≤ i ∨ i + T.sizeof τ ≤ i' := by
            rcases hdisj with hcontra | hrest
            · exact absurd rfl hcontra
            · exact hrest
          have hcont :
              (concreteStoreState m τ b' i v).contents b' = storeContents (m.contents b') τ i v :=
            Function.update_self b' _ m.contents
          simp only [↓reduceIte, hcont]
          exact congrArg some
            (loadContents_storeContents_disjoint (m.contents b') τ τ' i i' v hdisj')
        · have hcont : (concreteStoreState m τ b i v).contents b' = m.contents b' :=
            Function.update_of_ne hbb _ m.contents
          simp only [↓reduceIte, hcont]
  load_store_overlap := by
    intro τ m b i v m' τ' i' hs hv' hne h₁ h₂
    rcases (concreteStore_eq_some_iff enoughFreeMemory).mp hs with ⟨_, rfl⟩
    have hvp' : concreteValidPointerb τ' (concreteStoreState m τ b i v) b i' = true :=
      (concreteValidPointerb_eq_true_iff enoughFreeMemory τ' _ b i').mpr hv'
    change (if concreteValidPointerb τ' (concreteStoreState m τ b i v) b i' then
        some (loadContents ((concreteStoreState m τ b i v).contents b) τ' i') else none) =
      some V.vundef
    rw [hvp']
    have hcont : (concreteStoreState m τ b i v).contents b = storeContents (m.contents b) τ i v :=
      Function.update_self b _ m.contents
    rw [hcont]
    exact congrArg some
      (loadContents_storeContents_overlap (m.contents b) τ τ' i i' v hne h₁ h₂)
  not_valid_empty := by
    intro b hv
    exact Nat.not_lt_zero b hv.1
  alloc_not_valid := by
    intro m l h b m' ha hv
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, _⟩
    exact Nat.lt_irrefl m.nextblock hv.1
  valid_block_alloc_inv := by
    intro m l h b m' b' ha
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, rfl⟩
    change (b' < m.nextblock + 1 ∧ Function.update m.freed m.nextblock false b' = false) ↔
      b' = m.nextblock ∨ (b' < m.nextblock ∧ m.freed b' = false)
    by_cases hbb : b' = m.nextblock
    · subst hbb
      simp [Function.update_self]
    · rw [Function.update_of_ne hbb]
      constructor
      · rintro ⟨hlt, hfr⟩
        exact Or.inr ⟨by omega, hfr⟩
      · rintro (heq | ⟨hlt, hfr⟩)
        · exact absurd heq hbb
        · exact ⟨by omega, hfr⟩
  free_valid_block := by
    intro m b m' hf
    exact (concreteFree_eq_some_iff.mp hf).1
  valid_block_free_exists := by
    intro m b hv
    exact ⟨concreteFreeState m b, concreteFree_eq_some_iff.mpr ⟨hv, rfl⟩⟩
  valid_block_free_inv := by
    intro m b m' b' hf
    rcases concreteFree_eq_some_iff.mp hf with ⟨_, rfl⟩
    change (b' < m.nextblock ∧ Function.update m.freed b true b' = false) ↔
      b' ≠ b ∧ (b' < m.nextblock ∧ m.freed b' = false)
    by_cases hbb : b' = b
    · subst hbb
      simp [Function.update_self]
    · rw [Function.update_of_ne hbb]
      simp [hbb]
  valid_block_store_inv := by
    intro τ m b i v m' b' hs
    rcases (concreteStore_eq_some_iff enoughFreeMemory).mp hs with ⟨_, rfl⟩
    rfl
  bounds_alloc_same := by
    intro m l h b m' ha
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, rfl⟩
    exact Function.update_self m.nextblock (l, h) m.bounds
  bounds_alloc_other := by
    intro m l h b m' b' ha hne
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, rfl⟩
    exact Function.update_of_ne hne (l, h) m.bounds
  bounds_store := by
    intro τ m b i v m' b' hs
    rcases (concreteStore_eq_some_iff enoughFreeMemory).mp hs with ⟨_, rfl⟩
    rfl
  bounds_free := by
    intro m b m' b' hf _
    rcases concreteFree_eq_some_iff.mp hf with ⟨_, rfl⟩
    rfl
  valid_pointer_load := by
    intro τ m b i hv
    have hvp : concreteValidPointerb τ m b i = true :=
      (concreteValidPointerb_eq_true_iff enoughFreeMemory τ m b i).mpr hv
    refine ⟨loadContents (m.contents b) τ i, ?_⟩
    change (if concreteValidPointerb τ m b i then _ else none) = some _
    rw [hvp]
    rfl
  load_valid_pointer := by
    intro τ m b i v hl
    change (if concreteValidPointerb τ m b i then _ else none) = some v at hl
    cases hvp : concreteValidPointerb τ m b i with
    | false =>
        rw [hvp] at hl
        cases hl
    | true =>
        exact (concreteValidPointerb_eq_true_iff enoughFreeMemory τ m b i).mp hvp
  valid_pointer_store := by
    intro τ m b i hv v
    exact ⟨concreteStoreState m τ b i v,
      concreteStore_eq_some_of_validPointer enoughFreeMemory hv⟩
  store_valid_pointer := by
    intro τ m b i v m' hs
    exact ((concreteStore_eq_some_iff enoughFreeMemory).mp hs).1

/-- Concrete implementation of Leroy and Blazy's refined memory model satisfying all axioms
    S5--S18 and properties P30--P35 (`Concrete_Mem` in Table 2, `main.tex:520`). -/
def concreteRefinedMemoryModel (enoughFreeMemory : ConcreteMem T V → ℤ → Bool) :
    RefinedMemoryModel T V ℕ (ConcreteMem T V) where
  toAbstractMemoryModel := concreteAbstractMemoryModel enoughFreeMemory
  freshBlock := concreteFreshBlock
  valid_not_fresh := by
    intro m b hv hf
    have hlt : b < m.nextblock := hv.1
    have hle : m.nextblock ≤ b := hf
    omega
  fresh_empty := by
    intro b
    exact Nat.zero_le b
  alloc_fresh_block := by
    intro m l h b m' ha
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, _⟩
    exact Nat.le_refl m.nextblock
  fresh_alloc_inv := by
    intro m l h b m' b' ha
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha with ⟨_, rfl, rfl⟩
    change m.nextblock + 1 ≤ b' ↔ b' ≠ m.nextblock ∧ m.nextblock ≤ b'
    omega
  fresh_free_inv := by
    intro m b m' b' hf
    rcases concreteFree_eq_some_iff.mp hf with ⟨_, rfl⟩
    rfl
  fresh_store_inv := by
    intro τ m b i v m' b' hs
    rcases (concreteStore_eq_some_iff enoughFreeMemory).mp hs with ⟨_, rfl⟩
    rfl
  alloc_determinism := by
    intro m₁ m₂ l₁ h₁ l₂ h₂ b₁ b₂ m₁' m₂' hdom ha₁ ha₂
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha₁ with ⟨_, rfl, _⟩
    rcases (concreteAlloc_eq_some_iff enoughFreeMemory).mp ha₂ with ⟨_, rfl, _⟩
    have hle₁ : m₂.nextblock ≤ m₁.nextblock := (hdom m₁.nextblock).mp (Nat.le_refl _)
    have hle₂ : m₁.nextblock ≤ m₂.nextblock := (hdom m₂.nextblock).mpr (Nat.le_refl _)
    exact Nat.le_antisymm hle₂ hle₁

/-- Storing on `concreteRefinedMemoryModel` at any valid pointer yields `concreteStoreState`
    (matching the constructive witness in `main.tex:455-457`). -/
theorem concreteRefinedMemoryModel_store_eq
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {τ : T.MemType} {m : ConcreteMem T V} {b : ℕ} {ofs : ℤ} {v : V.Val}
    (hv : (concreteRefinedMemoryModel enoughFreeMemory).ValidPointer τ m b ofs) :
    (concreteRefinedMemoryModel enoughFreeMemory).store τ m b ofs v =
      some (concreteStoreState m τ b ofs v) :=
  concreteStore_eq_some_of_validPointer enoughFreeMemory hv

/-- The initial concrete memory state has `nextblock = 0`. -/
@[simp]
theorem concreteRefinedMemoryModel_empty_nextblock
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool) :
    (concreteRefinedMemoryModel enoughFreeMemory).empty.nextblock = 0 := by
  rfl

/-- `concreteAllocState` increments `nextblock` by one. -/
@[simp]
theorem concreteAllocState_nextblock (m : ConcreteMem T V) (l h : ℤ) :
    (concreteAllocState m l h).nextblock = m.nextblock + 1 := by
  rfl

/-- `concreteStoreState` leaves `nextblock` unchanged. -/
@[simp]
theorem concreteStoreState_nextblock (m : ConcreteMem T V) (τ : T.MemType) (b : ℕ)
    (ofs : ℤ) (v : V.Val) :
    (concreteStoreState m τ b ofs v).nextblock = m.nextblock := by
  rfl

/-- Concrete allocation succeeds with `m.nextblock` and `concreteAllocState` whenever
    `enoughFreeMemory m (h - l) = true`. -/
theorem concreteRefinedMemoryModel_alloc_eq_some
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {m : ConcreteMem T V} {l h : ℤ} (he : enoughFreeMemory m (h - l) = true) :
    (concreteRefinedMemoryModel enoughFreeMemory).alloc m l h =
      some (m.nextblock, concreteAllocState m l h) :=
  (concreteAlloc_eq_some_iff enoughFreeMemory).mpr ⟨he, rfl, rfl⟩

/-- Concrete allocation fails (`none`) whenever `enoughFreeMemory m (h - l) = false`. -/
theorem concreteRefinedMemoryModel_alloc_eq_none
    (enoughFreeMemory : ConcreteMem T V → ℤ → Bool)
    {m : ConcreteMem T V} {l h : ℤ} (he : enoughFreeMemory m (h - l) = false) :
    (concreteRefinedMemoryModel enoughFreeMemory).alloc m l h = none := by
  change (if enoughFreeMemory m (h - l) then
      some (m.nextblock, concreteAllocState m l h) else none) = none
  rw [he]
  rfl

end ConcreteMemoryModel

end Papers.arxiv_2212_02425

end
