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

public import Papers.arxiv_2212_02425.GenMemFacts

/-!
# Refined Memory Model Facts (`Ref_Gen_Mem_Facts`)

Derived properties of `RefinedMemoryModel`, corresponding to module `Ref_Gen_Mem_Facts` (Table 2,
`main.tex:520`), including properties of `freeList` and `allocList` highlighted in Table 1
(`main.tex:475, 477`).

## Main results

- `freeList_validBlock_inv` and `freeList_not_validBlock` (`free_list_not_valid_block`,
  Table 1 #5, `main.tex:475`)
- `freeList_freshBlock` (`free_list_fresh_block`, Table 1 #7, `main.tex:477`)
- `freeList_bounds`, `freeList_load_other`, `freeList_validPointer_inv`
- `allocList_length`, `allocList_fresh_input`, `allocList_freshBlock_inv`,
  `allocList_validBlock_inv`, `allocList_nodup`, `allocList_bounds_other`,
  `allocList_load_other`, `allocList_determinism`
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

section RefGenMemFacts

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}
variable (R : RefinedMemoryModel T V Block Mem)

/-- Fresh blocks are never valid. -/
theorem fresh_not_valid {mem : Mem} {b : Block} (hf : R.freshBlock mem b) :
    ¬ R.validBlock mem b :=
  fun hv ↦ R.valid_not_fresh hv hf

/-- A valid pointer never points into a fresh block. -/
theorem validPointer_not_fresh {τ : T.MemType} {mem : Mem} {b : Block} {ofs : ℤ}
    (hv : R.ValidPointer τ mem b ofs) : ¬ R.freshBlock mem b :=
  R.valid_not_fresh hv.valid_block

/-- Characterization of valid blocks after `freeList`. -/
theorem freeList_validBlock_inv :
    ∀ {bs : List Block} {mem mem' : Mem} {b : Block},
      R.freeList mem bs = some mem' →
      (R.validBlock mem' b ↔ b ∉ bs ∧ R.validBlock mem b)
  | [], mem, mem', b, hf => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      simp
  | b₀ :: bs, mem, mem', b, hf => by
      rcases (R.toAbstractMemoryOps.freeList_cons_eq_some_iff mem mem' b₀ bs).mp hf with
        ⟨m₁, hf₀, hfr⟩
      rw [freeList_validBlock_inv hfr, R.valid_block_free_inv hf₀]
      simp [and_assoc, and_left_comm]

/-- Table 1 #5 (`free_list_not_valid_block`, `main.tex:475`): every block in the freed list is
    invalid in the resulting memory state. -/
theorem freeList_not_validBlock {bs : List Block} {mem mem' : Mem} {b : Block}
    (hf : R.freeList mem bs = some mem') (hmem : b ∈ bs) :
    ¬ R.validBlock mem' b := by
  intro hv
  exact ((freeList_validBlock_inv R hf).mp hv).1 hmem

/-- Table 1 #7 (`free_list_fresh_block`, `main.tex:477`): `freeList` preserves block freshness
    for all blocks. -/
theorem freeList_freshBlock :
    ∀ {bs : List Block} {mem mem' : Mem} {b : Block},
      R.freeList mem bs = some mem' →
      (R.freshBlock mem' b ↔ R.freshBlock mem b)
  | [], mem, mem', b, hf => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      rfl
  | b₀ :: bs, mem, mem', b, hf => by
      rcases (R.toAbstractMemoryOps.freeList_cons_eq_some_iff mem mem' b₀ bs).mp hf with
        ⟨m₁, hf₀, hfr⟩
      rw [freeList_freshBlock hfr, R.fresh_free_inv hf₀]

/-- `freeList` preserves bounds of every block outside the freed list. -/
theorem freeList_bounds :
    ∀ {bs : List Block} {mem mem' : Mem} {b : Block},
      R.freeList mem bs = some mem' →
      b ∉ bs →
      R.bounds mem' b = R.bounds mem b
  | [], mem, mem', b, hf, _ => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      rfl
  | b₀ :: bs, mem, mem', b, hf, hnot => by
      rcases (R.toAbstractMemoryOps.freeList_cons_eq_some_iff mem mem' b₀ bs).mp hf with
        ⟨m₁, hf₀, hfr⟩
      have hne : b ≠ b₀ := fun heq ↦ hnot (by simp [heq])
      have hnot' : b ∉ bs := fun hmem ↦ hnot (by simp [hmem])
      rw [freeList_bounds hfr hnot', R.bounds_free hf₀ hne]

/-- `freeList` preserves loads in every block outside the freed list. -/
theorem freeList_load_other :
    ∀ {bs : List Block} {mem mem' : Mem} {τ : T.MemType} {b : Block} {ofs : ℤ},
      R.freeList mem bs = some mem' →
      b ∉ bs →
      R.load τ mem' b ofs = R.load τ mem b ofs
  | [], mem, mem', τ, b, ofs, hf, _ => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      rfl
  | b₀ :: bs, mem, mem', τ, b, ofs, hf, hnot => by
      rcases (R.toAbstractMemoryOps.freeList_cons_eq_some_iff mem mem' b₀ bs).mp hf with
        ⟨m₁, hf₀, hfr⟩
      have hne : b ≠ b₀ := fun heq ↦ hnot (by simp [heq])
      have hnot' : b ∉ bs := fun hmem ↦ hnot (by simp [hmem])
      rw [freeList_load_other hfr hnot', R.load_free_other hf₀ hne]

/-- Characterization of valid pointers after `freeList`. -/
theorem freeList_validPointer_inv {bs : List Block} {mem mem' : Mem}
    {τ : T.MemType} {b : Block} {ofs : ℤ}
    (hf : R.freeList mem bs = some mem') :
    R.ValidPointer τ mem' b ofs ↔ b ∉ bs ∧ R.ValidPointer τ mem b ofs := by
  constructor
  · intro hv
    have ⟨hnot, hvb⟩ := (freeList_validBlock_inv R hf).mp hv.valid_block
    have hbnd := freeList_bounds R hf hnot
    exact ⟨hnot, ⟨hvb, hbnd ▸ hv.low_le, hbnd ▸ hv.le_high, hv.aligned⟩⟩
  · rintro ⟨hnot, hv⟩
    have hvb := (freeList_validBlock_inv R hf).mpr ⟨hnot, hv.valid_block⟩
    have hbnd := freeList_bounds R hf hnot
    exact ⟨hvb, hbnd.symm ▸ hv.low_le, hbnd.symm ▸ hv.le_high, hv.aligned⟩

/-- `allocList` produces one block identifier per requested `(low, high)` bound pair. -/
theorem allocList_length :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block},
      R.allocList mem lhs = some (bs, mem') →
      bs.length = lhs.length
  | [], mem, mem', bs, ha => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      rfl
  | (l, h) :: rest, mem, mem', bs, ha => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b, m₁, bs', rfl, _, har⟩
      simp [allocList_length har]

/-- Characterization of fresh blocks after `allocList`. -/
theorem allocList_freshBlock_inv :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block} {b : Block},
      R.allocList mem lhs = some (bs, mem') →
      (R.freshBlock mem' b ↔ b ∉ bs ∧ R.freshBlock mem b)
  | [], mem, mem', bs, b, ha => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      simp
  | (l, h) :: rest, mem, mem', bs, b, ha => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b₀, m₁, bs', rfl, ha₀, har⟩
      rw [allocList_freshBlock_inv har, R.fresh_alloc_inv ha₀]
      simp [and_assoc, and_left_comm]

/-- Every block returned by `allocList` was fresh in the initial memory state. -/
theorem allocList_fresh_input :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block} {b : Block},
      R.allocList mem lhs = some (bs, mem') →
      b ∈ bs →
      R.freshBlock mem b
  | [], mem, mem', bs, b, ha, hmem => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      cases hmem
  | (l, h) :: rest, mem, mem', bs, b, ha, hmem => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b₀, m₁, bs', rfl, ha₀, har⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact R.alloc_fresh_block ha₀
      · exact ((R.fresh_alloc_inv ha₀).mp (allocList_fresh_input har hmem')).2

/-- Characterization of valid blocks after `allocList`. -/
theorem allocList_validBlock_inv :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block} {b : Block},
      R.allocList mem lhs = some (bs, mem') →
      (R.validBlock mem' b ↔ b ∈ bs ∨ R.validBlock mem b)
  | [], mem, mem', bs, b, ha => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      simp
  | (l, h) :: rest, mem, mem', bs, b, ha => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b₀, m₁, bs', rfl, ha₀, har⟩
      rw [allocList_validBlock_inv har, R.valid_block_alloc_inv ha₀]
      simp [or_assoc, or_left_comm]

/-- All blocks returned by `allocList` are pairwise distinct. -/
theorem allocList_nodup :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block},
      R.allocList mem lhs = some (bs, mem') →
      bs.Nodup
  | [], mem, mem', bs, ha => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      exact List.nodup_nil
  | (l, h) :: rest, mem, mem', bs, ha => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b₀, m₁, bs', rfl, ha₀, har⟩
      refine List.nodup_cons.mpr ⟨?_, allocList_nodup har⟩
      intro hmem
      have hfr : R.freshBlock m₁ b₀ := allocList_fresh_input R har hmem
      exact ((R.fresh_alloc_inv ha₀).mp hfr).1 rfl

/-- `allocList` preserves bounds of every block not in the newly allocated list. -/
theorem allocList_bounds_other :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block} {b : Block},
      R.allocList mem lhs = some (bs, mem') →
      b ∉ bs →
      R.bounds mem' b = R.bounds mem b
  | [], mem, mem', bs, b, ha, _ => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      rfl
  | (l, h) :: rest, mem, mem', bs, b, ha, hnot => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b₀, m₁, bs', rfl, ha₀, har⟩
      have hne : b ≠ b₀ := fun heq ↦ hnot (by simp [heq])
      have hnot' : b ∉ bs' := fun hmem ↦ hnot (by simp [hmem])
      rw [allocList_bounds_other har hnot', R.bounds_alloc_other ha₀ hne]

/-- `allocList` preserves loads in every block not in the newly allocated list. -/
theorem allocList_load_other :
    ∀ {lhs : List (ℤ × ℤ)} {mem mem' : Mem} {bs : List Block}
      {τ : T.MemType} {b : Block} {ofs : ℤ},
      R.allocList mem lhs = some (bs, mem') →
      b ∉ bs →
      R.load τ mem' b ofs = R.load τ mem b ofs
  | [], mem, mem', bs, τ, b, ofs, ha, _ => by
      rw [AbstractMemoryOps.allocList_nil] at ha
      cases ha
      rfl
  | (l, h) :: rest, mem, mem', bs, τ, b, ofs, ha, hnot => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff mem mem' l h rest bs).mp ha with
        ⟨b₀, m₁, bs', rfl, ha₀, har⟩
      have hne : b ≠ b₀ := fun heq ↦ hnot (by simp [heq])
      have hnot' : b ∉ bs' := fun hmem ↦ hnot (by simp [hmem])
      rw [allocList_load_other har hnot', R.load_alloc_other ha₀ hne]

/-- Sequential allocation determinism extending P35 to lists of equal length on domain-equivalent
    memory states. -/
theorem allocList_determinism :
    ∀ {lhs₁ lhs₂ : List (ℤ × ℤ)} {m₁ m₂ m₁' m₂' : Mem} {bs₁ bs₂ : List Block},
      (∀ b, R.freshBlock m₁ b ↔ R.freshBlock m₂ b) →
      R.allocList m₁ lhs₁ = some (bs₁, m₁') →
      R.allocList m₂ lhs₂ = some (bs₂, m₂') →
      lhs₁.length = lhs₂.length →
      bs₁ = bs₂
  | [], [], m₁, m₂, m₁', m₂', bs₁, bs₂, _, ha₁, ha₂, _ => by
      rw [AbstractMemoryOps.allocList_nil] at ha₁ ha₂
      cases ha₁
      cases ha₂
      rfl
  | (l₁, h₁) :: r₁, (l₂, h₂) :: r₂, m₁, m₂, m₁', m₂', bs₁, bs₂, hdom, ha₁, ha₂, hlen => by
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff m₁ m₁' l₁ h₁ r₁ bs₁).mp ha₁ with
        ⟨b₁, m₁a, bs₁', rfl, ha₁₀, ha₁r⟩
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff m₂ m₂' l₂ h₂ r₂ bs₂).mp ha₂ with
        ⟨b₂, m₂a, bs₂', rfl, ha₂₀, ha₂r⟩
      have hb : b₁ = b₂ := R.alloc_determinism hdom ha₁₀ ha₂₀
      have hdom' : ∀ b, R.freshBlock m₁a b ↔ R.freshBlock m₂a b := by
        intro b
        rw [R.fresh_alloc_inv ha₁₀, R.fresh_alloc_inv ha₂₀, hb, hdom b]
      have hlen' : r₁.length = r₂.length := by simpa using hlen
      have htail : bs₁' = bs₂' := allocList_determinism hdom' ha₁r ha₂r hlen'
      rw [hb, htail]
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hlen => by
      simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hlen => by
      simp at hlen

end RefGenMemFacts

end Papers.arxiv_2212_02425

end
