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
public import Mathlib.Logic.Function.Basic

/-!
# Generic Memory Embeddings (`Rel_Mem`)

Generic theory of memory embeddings between abstract memory states, corresponding to module
`Rel_Mem` (Table 2, `main.tex:520`), including `store_mapped_emb` (Section 3, `main.tex:421-429`,
and Appendix A, `main.tex:676-696`), `free_list_left_emb` (Table 1 #4, `main.tex:474`), and
`embedding_no_overlap_free_list` (Table 1 #6, `main.tex:476`).

## Main results

- `memEmb_empty`
- `validPointer_emb` (`valid_pointer_emb`, `main.tex:683`)
- `load_emb`
- `store_mapped_emb` and `store_mapped_emb_mem` (`main.tex:421-429, 676-696`)
- `store_unmapped_emb`, `store_outside_emb`
- `alloc_left_unmapped_emb`, `alloc_right_emb`, `alloc_left_mapped_emb`, `alloc_parallel_emb`
- `free_left_emb`, `free_right_emb`
- `freeList_left_emb` (`free_list_left_emb`, Table 1 #4, `main.tex:474`)
- `embedding_no_overlap_freeList` (`embedding_no_overlap_free_list`, Table 1 #6, `main.tex:476`)
- `freeList_free_right_emb`
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

section RelMem

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}
variable (M : AbstractMemoryModel T V Block Mem) (VE : ValEmbSpec T V Block)

/-- Empty memory embeds into empty memory under any partial block embedding. -/
theorem memEmb_empty (emb : BlockEmb Block) :
    MemEmb M.toAbstractMemoryOps VE emb M.empty M.empty where
  emb_valid hv _ := absurd hv (M.not_valid_empty _)
  emb_bounds hv _ := absurd hv (M.not_valid_empty _)
  emb_align hv _ := absurd hv.valid_block (M.not_valid_empty _)
  emb_no_overlap := embNoOverlap_iff.mpr fun _ _ _ _ _ hv _ _ _ _ _ _ ↦
    absurd hv (M.not_valid_empty _)
  emb_contents _ hl := absurd (load_validBlock M hl) (M.not_valid_empty _)

/-- Preservation of valid pointers under a memory embedding (`valid_pointer_emb`,
    Appendix A, `main.tex:683`). -/
theorem validPointer_emb {emb : BlockEmb Block} {m₁ m₂ : Mem} {τ : T.MemType}
    {b₁ b₂ : Block} {ofs d : ℤ}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hv : M.ValidPointer τ m₁ b₁ ofs) :
    M.ValidPointer τ m₂ b₂ (ofs + d) := by
  have hvb₂ : M.validBlock m₂ b₂ := hemb.emb_valid hv.valid_block hmap
  have ⟨hlo₂, hhi₂⟩ := hemb.emb_bounds hv.valid_block hmap
  have hdvd : T.alignof τ ∣ d := hemb.emb_align hv hmap
  have hlo : (M.bounds m₂ b₂).1 ≤ ofs + d := by
    have := hv.low_le
    omega
  have hhi : (ofs + d) + T.sizeof τ ≤ (M.bounds m₂ b₂).2 := by
    have := hv.le_high
    omega
  exact ⟨hvb₂, hlo, hhi, Int.dvd_add hv.aligned hdvd⟩

/-- Preservation of loads under a memory embedding. -/
theorem load_emb {emb : BlockEmb Block} {m₁ m₂ : Mem} {τ : T.MemType}
    {b₁ b₂ : Block} {ofs d : ℤ} {v₁ : V.Val}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hl : M.load τ m₁ b₁ ofs = some v₁) :
    ∃ v₂, M.load τ m₂ b₂ (ofs + d) = some v₂ ∧ VE.rel emb v₁ v₂ :=
  hemb.emb_contents hmap hl

/-- Storing into a mapped block preserves `MemEmb` for a given target post-store memory state
    `m₂'`. -/
theorem store_mapped_emb_mem {emb : BlockEmb Block} {m₁ m₂ m₁' m₂' : Mem}
    {τ : T.MemType} {b₁ b₂ : Block} {ofs d : ℤ} {v₁ v₂ : V.Val}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hs₁ : M.store τ m₁ b₁ ofs v₁ = some m₁')
    (hs₂ : M.store τ m₂ b₂ (ofs + d) v₂ = some m₂')
    (hval : VE.rel emb v₁ v₂) :
    MemEmb M.toAbstractMemoryOps VE emb m₁' m₂' := by
  have hv₁ : M.ValidPointer τ m₁ b₁ ofs := M.store_valid_pointer hs₁
  refine
    { emb_valid := fun hv hm ↦
        (M.valid_block_store_inv hs₂).mpr
          (hemb.emb_valid ((M.valid_block_store_inv hs₁).mp hv) hm)
      emb_bounds := fun hv hm ↦ by
        rw [M.bounds_store hs₁, M.bounds_store hs₂]
        exact hemb.emb_bounds ((M.valid_block_store_inv hs₁).mp hv) hm
      emb_align := fun hv hm ↦
        hemb.emb_align ((store_valid_pointer_inv M hs₁).mp hv) hm
      emb_no_overlap :=
        embNoOverlap_iff.mpr fun a₁ a₁' a₂ da da' hva hva' hne hma hma' hla hla' ↦ by
        rw [M.bounds_store hs₁] at hla hla'
        rw [M.bounds_store hs₁, M.bounds_store hs₁]
        exact embNoOverlap_iff.mp hemb.emb_no_overlap a₁ a₁' a₂ da da'
          ((M.valid_block_store_inv hs₁).mp hva) ((M.valid_block_store_inv hs₁).mp hva')
          hne hma hma' hla hla'
      emb_contents := ?_ }
  intro τ' b₁' ofs' v₁' b₂' d' hmap' hl₁'
  have hv₁'_post : M.ValidPointer τ' m₁' b₁' ofs' := M.load_valid_pointer hl₁'
  have hv₁'_pre : M.ValidPointer τ' m₁ b₁' ofs' := (store_valid_pointer_inv M hs₁).mp hv₁'_post
  have hv₂'_pre : M.ValidPointer τ' m₂ b₂' (ofs' + d') := validPointer_emb M VE hemb hmap' hv₁'_pre
  have hv₂'_post : M.ValidPointer τ' m₂' b₂' (ofs' + d') :=
    (store_valid_pointer_inv M hs₂).mpr hv₂'_pre
  cases load_store_classification T τ b₁ ofs τ' b₁' ofs' with
  | same hb hi hc =>
      subst hb
      subst hi
      rw [hmap] at hmap'
      cases hmap'
      have hl₁_eq := M.load_store_same hs₁ hc
      rw [hl₁_eq] at hl₁'
      cases hl₁'
      refine ⟨V.convert v₂ τ', M.load_store_same hs₂ hc, VE.rel_convert emb v₁ v₂ τ' hval⟩
  | disjoint hd =>
      have hl₁_pre : M.load τ' m₁ b₁' ofs' = some v₁' := by
        rw [← M.load_store_disjoint hs₁ hd]
        exact hl₁'
      have hd₂ : b₂' ≠ b₂ ∨ (ofs' + d') + T.sizeof τ' ≤ ofs + d ∨
          (ofs + d) + T.sizeof τ ≤ ofs' + d' := by
        classical
        by_cases hb₂ : b₂' = b₂
        · subst hb₂
          right
          by_cases hb₁ : b₁' = b₁
          · subst hb₁
            rw [hmap] at hmap'
            cases hmap'
            rcases hd with hcontra | hrest
            · exact absurd rfl hcontra
            · omega
          · have hspan₁ := validPointer_low_lt_high M hv₁
            have hspan₁' := validPointer_low_lt_high M hv₁'_pre
            have hno := embNoOverlap_iff.mp hemb.emb_no_overlap b₁ b₁' b₂' d d'
              hv₁.valid_block hv₁'_pre.valid_block (Ne.symm hb₁) hmap hmap' hspan₁ hspan₁'
            have hlo₁ := hv₁.low_le
            have hhi₁ := hv₁.le_high
            have hlo₁' := hv₁'_pre.low_le
            have hhi₁' := hv₁'_pre.le_high
            omega
        · exact Or.inl hb₂
      rcases hemb.emb_contents hmap' hl₁_pre with ⟨v₂', hl₂_pre, hrel⟩
      refine ⟨v₂', ?_, hrel⟩
      rw [M.load_store_disjoint hs₂ hd₂]
      exact hl₂_pre
  | overlap hb hne h₁ h₂ =>
      subst hb
      have hl₁_eq := M.load_store_overlap hs₁ hv₁'_post hne h₁ h₂
      rw [hl₁_eq] at hl₁'
      cases hl₁'
      rcases M.valid_pointer_load hv₂'_post with ⟨v₂', hl₂'⟩
      exact ⟨v₂', hl₂', VE.rel_undef emb v₂'⟩

/-- Section 3 (`main.tex:421-429`) and Appendix A (`main.tex:676-696`) `store_mapped_emb`:
    storing a related value into a mapped block succeeds on the target memory state and preserves
    the memory embedding. -/
theorem store_mapped_emb {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {τ : T.MemType} {b₁ b₂ : Block} {ofs d : ℤ} {v₁ v₂ : V.Val}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hs₁ : M.store τ m₁ b₁ ofs v₁ = some m₁')
    (hval : VE.rel emb v₁ v₂) :
    ∃ m₂', M.store τ m₂ b₂ (ofs + d) v₂ = some m₂' ∧
      MemEmb M.toAbstractMemoryOps VE emb m₁' m₂' := by
  have hv₁ : M.ValidPointer τ m₁ b₁ ofs := M.store_valid_pointer hs₁
  have hv₂ : M.ValidPointer τ m₂ b₂ (ofs + d) := validPointer_emb M VE hemb hmap hv₁
  rcases M.valid_pointer_store hv₂ v₂ with ⟨m₂', hs₂⟩
  exact ⟨m₂', hs₂, store_mapped_emb_mem M VE hemb hmap hs₁ hs₂ hval⟩

/-- Storing into an unmapped source block preserves the memory embedding. -/
theorem store_unmapped_emb {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {τ : T.MemType} {b₁ : Block} {ofs : ℤ} {v₁ : V.Val}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hunmap : emb b₁ = none)
    (hs₁ : M.store τ m₁ b₁ ofs v₁ = some m₁') :
    MemEmb M.toAbstractMemoryOps VE emb m₁' m₂ where
  emb_valid hv hm := hemb.emb_valid ((M.valid_block_store_inv hs₁).mp hv) hm
  emb_bounds hv hm := by
    rw [M.bounds_store hs₁]
    exact hemb.emb_bounds ((M.valid_block_store_inv hs₁).mp hv) hm
  emb_align hv hm := hemb.emb_align ((store_valid_pointer_inv M hs₁).mp hv) hm
  emb_no_overlap := embNoOverlap_iff.mpr fun a₁ a₁' a₂ da da' hva hva' hne hma hma' hla hla' ↦ by
    rw [M.bounds_store hs₁] at hla hla'
    rw [M.bounds_store hs₁, M.bounds_store hs₁]
    exact embNoOverlap_iff.mp hemb.emb_no_overlap a₁ a₁' a₂ da da'
      ((M.valid_block_store_inv hs₁).mp hva) ((M.valid_block_store_inv hs₁).mp hva')
      hne hma hma' hla hla'
  emb_contents := by
    intro τ' a₁ ofs' v₁' a₂ da hmap' hl₁'
    have hne : a₁ ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hmap'
      cases hmap'
    rw [M.load_store_disjoint hs₁ (Or.inl hne)] at hl₁'
    exact hemb.emb_contents hmap' hl₁'

/-- Storing into a target memory location disjoint from all mapped source blocks preserves the
    memory embedding. -/
theorem store_outside_emb {emb : BlockEmb Block} {m₁ m₂ m₂' : Mem}
    {τ : T.MemType} {b₂ : Block} {ofs₂ : ℤ} {v₂ : V.Val}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hs₂ : M.store τ m₂ b₂ ofs₂ v₂ = some m₂')
    (hdisj : ∀ b₁ d, M.validBlock m₁ b₁ → emb b₁ = some (b₂, d) →
      (M.bounds m₁ b₁).1 < (M.bounds m₁ b₁).2 →
      ofs₂ + T.sizeof τ ≤ (M.bounds m₁ b₁).1 + d ∨ (M.bounds m₁ b₁).2 + d ≤ ofs₂) :
    MemEmb M.toAbstractMemoryOps VE emb m₁ m₂' where
  emb_valid hv hm := (M.valid_block_store_inv hs₂).mpr (hemb.emb_valid hv hm)
  emb_bounds hv hm := by
    rw [M.bounds_store hs₂]
    exact hemb.emb_bounds hv hm
  emb_align hv hm := hemb.emb_align hv hm
  emb_no_overlap := hemb.emb_no_overlap
  emb_contents := by
    intro τ' a₁ ofs' v₁' a₂ da hmap' hl₁
    rcases hemb.emb_contents hmap' hl₁ with ⟨v₂', hl₂, hrel⟩
    refine ⟨v₂', ?_, hrel⟩
    have hv₁ := M.load_valid_pointer hl₁
    have hd₂ : a₂ ≠ b₂ ∨ (ofs' + da) + T.sizeof τ' ≤ ofs₂ ∨ ofs₂ + T.sizeof τ ≤ ofs' + da := by
      classical
      by_cases hbb : a₂ = b₂
      · subst hbb
        right
        have hsep := hdisj a₁ da hv₁.valid_block hmap' (validPointer_low_lt_high M hv₁)
        have hlo₁ := hv₁.low_le
        have hhi₁ := hv₁.le_high
        omega
      · exact Or.inl hbb
    rw [M.load_store_disjoint hs₂ hd₂]
    exact hl₂

/-- Allocating an unmapped block on the source side preserves the memory embedding. -/
theorem alloc_left_unmapped_emb {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {l h : ℤ} {b₁ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (ha₁ : M.alloc m₁ l h = some (b₁, m₁'))
    (hunmap : emb b₁ = none) :
    MemEmb M.toAbstractMemoryOps VE emb m₁' m₂ where
  emb_valid := by
    intro a₁ a₂ da hv hm
    have hne : a₁ ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hm
      cases hm
    have hv₀ : M.validBlock m₁ a₁ := by
      rcases (M.valid_block_alloc_inv ha₁).mp hv with heq | hv₀
      · exact absurd heq hne
      · exact hv₀
    exact hemb.emb_valid hv₀ hm
  emb_bounds := by
    intro a₁ a₂ da hv hm
    have hne : a₁ ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hm
      cases hm
    have hv₀ : M.validBlock m₁ a₁ := by
      rcases (M.valid_block_alloc_inv ha₁).mp hv with heq | hv₀
      · exact absurd heq hne
      · exact hv₀
    rw [M.bounds_alloc_other ha₁ hne]
    exact hemb.emb_bounds hv₀ hm
  emb_align := by
    intro τ a₁ ofs a₂ da hv hm
    have hne : a₁ ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hm
      cases hm
    exact hemb.emb_align ((validPointer_alloc_other M ha₁ hne).mp hv) hm
  emb_no_overlap := embNoOverlap_iff.mpr fun a₁ a₁' a₂ da da' hva hva' hne hma hma' hla hla' ↦ by
    have ha₁ne : a₁ ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hma
      cases hma
    have ha₁'ne : a₁' ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hma'
      cases hma'
    have hva₀ : M.validBlock m₁ a₁ := by
      rcases (M.valid_block_alloc_inv ha₁).mp hva with heq | hv₀
      · exact absurd heq ha₁ne
      · exact hv₀
    have hva'₀ : M.validBlock m₁ a₁' := by
      rcases (M.valid_block_alloc_inv ha₁).mp hva' with heq | hv₀
      · exact absurd heq ha₁'ne
      · exact hv₀
    rw [M.bounds_alloc_other ha₁ ha₁ne] at hla
    rw [M.bounds_alloc_other ha₁ ha₁'ne] at hla'
    rw [M.bounds_alloc_other ha₁ ha₁ne, M.bounds_alloc_other ha₁ ha₁'ne]
    exact embNoOverlap_iff.mp hemb.emb_no_overlap a₁ a₁' a₂ da da' hva₀ hva'₀ hne hma hma' hla hla'
  emb_contents := by
    intro τ a₁ ofs v₁ a₂ da hmap' hl₁'
    have hne : a₁ ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hmap'
      cases hmap'
    rw [M.load_alloc_other ha₁ hne] at hl₁'
    exact hemb.emb_contents hmap' hl₁'

/-- Allocating a fresh block on the target side preserves the memory embedding. -/
theorem alloc_right_emb {emb : BlockEmb Block} {m₁ m₂ m₂' : Mem}
    {l h : ℤ} {b₂ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (ha₂ : M.alloc m₂ l h = some (b₂, m₂')) :
    MemEmb M.toAbstractMemoryOps VE emb m₁ m₂' where
  emb_valid hv hm := (M.valid_block_alloc_inv ha₂).mpr (Or.inr (hemb.emb_valid hv hm))
  emb_bounds := by
    intro a₁ a₂ da hv hm
    have hv₂ : M.validBlock m₂ a₂ := hemb.emb_valid hv hm
    have hne : a₂ ≠ b₂ := alloc_validBlock_neq M ha₂ hv₂
    rw [M.bounds_alloc_other ha₂ hne]
    exact hemb.emb_bounds hv hm
  emb_align hv hm := hemb.emb_align hv hm
  emb_no_overlap := hemb.emb_no_overlap
  emb_contents := by
    intro τ a₁ ofs v₁ a₂ da hmap' hl₁
    have hv₁ := load_validBlock M hl₁
    have hv₂ := hemb.emb_valid hv₁ hmap'
    have hne := alloc_validBlock_neq M ha₂ hv₂
    rcases hemb.emb_contents hmap' hl₁ with ⟨v₂, hl₂, hrel⟩
    refine ⟨v₂, ?_, hrel⟩
    rw [M.load_alloc_other ha₂ hne]
    exact hl₂

/-- Allocating a source block `b₁` and mapping it into an existing valid target block `b₂` at
    shift `d` extends the block embedding monotonically and preserves `MemEmb`. -/
theorem alloc_left_mapped_emb [DecidableEq Block]
    {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {l h d : ℤ} {b₁ b₂ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (ha₁ : M.alloc m₁ l h = some (b₁, m₁'))
    (hunmap : emb b₁ = none)
    (hvb₂ : M.validBlock m₂ b₂)
    (hlo₂ : (M.bounds m₂ b₂).1 ≤ l + d)
    (hhi₂ : h + d ≤ (M.bounds m₂ b₂).2)
    (halign : ∀ τ ofs, l ≤ ofs → ofs + T.sizeof τ ≤ h → T.alignof τ ∣ ofs → T.alignof τ ∣ d)
    (hdisj : ∀ b d', M.validBlock m₁ b → emb b = some (b₂, d') →
      (M.bounds m₁ b).1 < (M.bounds m₁ b).2 → l < h →
      (M.bounds m₁ b).2 + d' ≤ l + d ∨ h + d ≤ (M.bounds m₁ b).1 + d') :
    embIncr emb (Function.update emb b₁ (some (b₂, d))) ∧
      MemEmb M.toAbstractMemoryOps VE (Function.update emb b₁ (some (b₂, d))) m₁' m₂ := by
  let emb' : BlockEmb Block := Function.update emb b₁ (some (b₂, d))
  have hincr : embIncr emb emb' := by
    refine embIncr_iff.mpr fun b r hb ↦ ?_
    have hne : b ≠ b₁ := by
      intro heq
      rw [heq, hunmap] at hb
      cases hb
    change Function.update emb b₁ (some (b₂, d)) b = some r
    rw [Function.update_of_ne hne]
    exact hb
  refine ⟨hincr, ?_⟩
  have hvalid : ∀ {a₁ a₂ da}, M.validBlock m₁' a₁ → emb' a₁ = some (a₂, da) →
      M.validBlock m₂ a₂ := by
    intro a₁ a₂ da hva hma
    by_cases hbb : a₁ = b₁
    · subst hbb
      have hself : emb' a₁ = some (b₂, d) := Function.update_self a₁ (some (b₂, d)) emb
      rw [hself] at hma
      cases hma
      exact hvb₂
    · have hma₀ : emb a₁ = some (a₂, da) := by
        simpa [emb', Function.update_of_ne hbb] using hma
      have hva₀ : M.validBlock m₁ a₁ := by
        rcases (M.valid_block_alloc_inv ha₁).mp hva with heq | hv₀
        · exact absurd heq hbb
        · exact hv₀
      exact hemb.emb_valid hva₀ hma₀
  have hbounds : ∀ {a₁ a₂ da}, M.validBlock m₁' a₁ → emb' a₁ = some (a₂, da) →
      (M.bounds m₂ a₂).1 ≤ (M.bounds m₁' a₁).1 + da ∧
        (M.bounds m₁' a₁).2 + da ≤ (M.bounds m₂ a₂).2 := by
    intro a₁ a₂ da hva hma
    by_cases hbb : a₁ = b₁
    · subst hbb
      have hself : emb' a₁ = some (b₂, d) := Function.update_self a₁ (some (b₂, d)) emb
      rw [hself] at hma
      cases hma
      rw [M.bounds_alloc_same ha₁]
      exact ⟨hlo₂, hhi₂⟩
    · have hma₀ : emb a₁ = some (a₂, da) := by
        simpa [emb', Function.update_of_ne hbb] using hma
      have hva₀ : M.validBlock m₁ a₁ := by
        rcases (M.valid_block_alloc_inv ha₁).mp hva with heq | hv₀
        · exact absurd heq hbb
        · exact hv₀
      rw [M.bounds_alloc_other ha₁ hbb]
      exact hemb.emb_bounds hva₀ hma₀
  have hal : ∀ {τ a₁ ofs a₂ da}, M.ValidPointer τ m₁' a₁ ofs → emb' a₁ = some (a₂, da) →
      T.alignof τ ∣ da := by
    intro τ a₁ ofs a₂ da hv hma
    by_cases hbb : a₁ = b₁
    · subst hbb
      have hself : emb' a₁ = some (b₂, d) := Function.update_self a₁ (some (b₂, d)) emb
      rw [hself] at hma
      cases hma
      have hbnd := M.bounds_alloc_same ha₁
      have hlo := hv.low_le
      have hhi := hv.le_high
      rw [hbnd] at hlo hhi
      exact halign τ ofs hlo hhi hv.aligned
    · have hma₀ : emb a₁ = some (a₂, da) := by
        simpa [emb', Function.update_of_ne hbb] using hma
      exact hemb.emb_align ((validPointer_alloc_other M ha₁ hbb).mp hv) hma₀
  refine
    { emb_valid := hvalid
      emb_bounds := hbounds
      emb_align := hal
      emb_no_overlap := ?_
      emb_contents := ?_ }
  · refine embNoOverlap_iff.mpr fun a₁ a₁' a₂ da da' hva hva' hne hma hma' hla hla' ↦ ?_
    by_cases h1 : a₁ = b₁
    · subst h1
      have h2 : a₁' ≠ a₁ := Ne.symm hne
      rw [Function.update_self] at hma
      cases hma
      have hma'₀ : emb a₁' = some (b₂, da') := by
        simpa [Function.update_of_ne h2] using hma'
      have hva'₀ : M.validBlock m₁ a₁' := by
        rcases (M.valid_block_alloc_inv ha₁).mp hva' with heq | hv₀
        · exact absurd heq h2
        · exact hv₀
      rw [M.bounds_alloc_same ha₁] at hla
      rw [M.bounds_alloc_other ha₁ h2] at hla'
      rw [M.bounds_alloc_same ha₁, M.bounds_alloc_other ha₁ h2]
      exact (hdisj a₁' da' hva'₀ hma'₀ hla' hla).symm
    · by_cases h2 : a₁' = b₁
      · subst h2
        rw [Function.update_self] at hma'
        cases hma'
        have hma₀ : emb a₁ = some (b₂, da) := by
          simpa [Function.update_of_ne h1] using hma
        have hva₀ : M.validBlock m₁ a₁ := by
          rcases (M.valid_block_alloc_inv ha₁).mp hva with heq | hv₀
          · exact absurd heq h1
          · exact hv₀
        rw [M.bounds_alloc_other ha₁ h1] at hla
        rw [M.bounds_alloc_same ha₁] at hla'
        rw [M.bounds_alloc_other ha₁ h1, M.bounds_alloc_same ha₁]
        exact hdisj a₁ da hva₀ hma₀ hla hla'
      · have hma₀ : emb a₁ = some (a₂, da) := by
          simpa [Function.update_of_ne h1] using hma
        have hma'₀ : emb a₁' = some (a₂, da') := by
          simpa [Function.update_of_ne h2] using hma'
        have hva₀ : M.validBlock m₁ a₁ := by
          rcases (M.valid_block_alloc_inv ha₁).mp hva with heq | hv₀
          · exact absurd heq h1
          · exact hv₀
        have hva'₀ : M.validBlock m₁ a₁' := by
          rcases (M.valid_block_alloc_inv ha₁).mp hva' with heq | hv₀
          · exact absurd heq h2
          · exact hv₀
        rw [M.bounds_alloc_other ha₁ h1] at hla
        rw [M.bounds_alloc_other ha₁ h2] at hla'
        rw [M.bounds_alloc_other ha₁ h1, M.bounds_alloc_other ha₁ h2]
        exact embNoOverlap_iff.mp hemb.emb_no_overlap a₁ a₁' a₂ da da' hva₀ hva'₀ hne hma₀ hma'₀
          hla hla'
  · intro τ a₁ ofs v₁ a₂ da hma hl₁'
    by_cases hbb : a₁ = b₁
    · subst hbb
      rw [Function.update_self] at hma
      cases hma
      have hv₁' : M.ValidPointer τ m₁' a₁ ofs := M.load_valid_pointer hl₁'
      have hl_undef : M.load τ m₁' a₁ ofs = some V.vundef := M.load_alloc_same ha₁ hv₁'
      rw [hl_undef] at hl₁'
      cases hl₁'
      have hbnd := M.bounds_alloc_same ha₁
      have hlo := hv₁'.low_le
      have hhi := hv₁'.le_high
      rw [hbnd] at hlo hhi
      have hdvd : T.alignof τ ∣ d := halign τ ofs hlo hhi hv₁'.aligned
      have hv₂ : M.ValidPointer τ m₂ b₂ (ofs + d) :=
        ⟨hvb₂, by omega, by omega, Int.dvd_add hv₁'.aligned hdvd⟩
      rcases M.valid_pointer_load hv₂ with ⟨v₂, hl₂⟩
      exact ⟨v₂, hl₂, VE.rel_undef emb' v₂⟩
    · have hma₀ : emb a₁ = some (a₂, da) := by
        simpa [Function.update_of_ne hbb] using hma
      rw [M.load_alloc_other ha₁ hbb] at hl₁'
      rcases hemb.emb_contents hma₀ hl₁' with ⟨v₂, hl₂, hrel⟩
      exact ⟨v₂, hl₂, VE.rel_incr hincr hrel⟩

/-- Parallel allocation of fresh blocks `b₁` in `m₁` and `b₂` in `m₂` extends the embedding by
    mapping `b₁ ↦ (b₂, d)` and preserves `MemEmb`. -/
theorem alloc_parallel_emb [DecidableEq Block]
    {emb : BlockEmb Block} {m₁ m₂ m₁' m₂' : Mem}
    {l₁ h₁ l₂ h₂ d : ℤ} {b₁ b₂ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (ha₁ : M.alloc m₁ l₁ h₁ = some (b₁, m₁'))
    (ha₂ : M.alloc m₂ l₂ h₂ = some (b₂, m₂'))
    (hunmap : emb b₁ = none)
    (hlo : l₂ ≤ l₁ + d)
    (hhi : h₁ + d ≤ h₂)
    (halign : ∀ τ ofs, l₁ ≤ ofs → ofs + T.sizeof τ ≤ h₁ → T.alignof τ ∣ ofs → T.alignof τ ∣ d) :
    embIncr emb (Function.update emb b₁ (some (b₂, d))) ∧
      MemEmb M.toAbstractMemoryOps VE (Function.update emb b₁ (some (b₂, d))) m₁' m₂' := by
  have hemb₂ := alloc_right_emb M VE hemb ha₂
  have hvb₂ : M.validBlock m₂' b₂ := (M.valid_block_alloc_inv ha₂).mpr (Or.inl rfl)
  have hbnd₂ : M.bounds m₂' b₂ = (l₂, h₂) := M.bounds_alloc_same ha₂
  apply alloc_left_mapped_emb M VE hemb₂ ha₁ hunmap hvb₂ (by rw [hbnd₂]; exact hlo)
    (by rw [hbnd₂]; exact hhi) halign
  intro b d' hvb hmap _ _
  exact absurd (hemb.emb_valid hvb hmap) (M.alloc_not_valid ha₂)

/-- Freeing a block preserves `EmbNoOverlap`. -/
theorem embedding_no_overlap_free {emb : BlockEmb Block} {m m' : Mem} {b : Block}
    (hno : EmbNoOverlap M.toAbstractMemoryOps emb m)
    (hf : M.free m b = some m') :
    EmbNoOverlap M.toAbstractMemoryOps emb m' := by
  refine embNoOverlap_iff.mpr fun a₁ a₁' a₂ da da' hva hva' hne hma hma' hla hla' ↦ ?_
  have ⟨h1ne, hva₀⟩ := (M.valid_block_free_inv hf).mp hva
  have ⟨h2ne, hva'₀⟩ := (M.valid_block_free_inv hf).mp hva'
  rw [M.bounds_free hf h1ne] at hla
  rw [M.bounds_free hf h2ne] at hla'
  rw [M.bounds_free hf h1ne, M.bounds_free hf h2ne]
  exact embNoOverlap_iff.mp hno a₁ a₁' a₂ da da' hva₀ hva'₀ hne hma hma' hla hla'

/-- Table 1 #6 (`embedding_no_overlap_free_list`, `main.tex:476`): freeing a list of blocks
    preserves `EmbNoOverlap`. -/
theorem embedding_no_overlap_freeList :
    ∀ {bs : List Block} {emb : BlockEmb Block} {m m' : Mem},
      EmbNoOverlap M.toAbstractMemoryOps emb m →
      M.freeList m bs = some m' →
      EmbNoOverlap M.toAbstractMemoryOps emb m'
  | [], _, m, m', hno, hf => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      exact hno
  | b :: bs, emb, m, m', hno, hf => by
      rcases (M.toAbstractMemoryOps.freeList_cons_eq_some_iff m m' b bs).mp hf with
        ⟨m₁, hf₀, hfr⟩
      exact embedding_no_overlap_freeList (embedding_no_overlap_free M hno hf₀) hfr

/-- Freeing a block on the source side preserves the memory embedding. -/
theorem free_left_emb {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem} {b₁ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hf₁ : M.free m₁ b₁ = some m₁') :
    MemEmb M.toAbstractMemoryOps VE emb m₁' m₂ where
  emb_valid hv hm := hemb.emb_valid ((M.valid_block_free_inv hf₁).mp hv).2 hm
  emb_bounds hv hm := by
    have ⟨hne, hv₀⟩ := (M.valid_block_free_inv hf₁).mp hv
    rw [M.bounds_free hf₁ hne]
    exact hemb.emb_bounds hv₀ hm
  emb_align hv hm := hemb.emb_align ((validPointer_free_inv M hf₁).mp hv).2 hm
  emb_no_overlap := embedding_no_overlap_free M hemb.emb_no_overlap hf₁
  emb_contents hmap' hl₁' := by
    have hv' := M.load_valid_pointer hl₁'
    have ⟨hne, _⟩ := (validPointer_free_inv M hf₁).mp hv'
    rw [M.load_free_other hf₁ hne] at hl₁'
    exact hemb.emb_contents hmap' hl₁'

/-- Freeing a target block not targeted by any valid source block preserves the memory
    embedding. -/
theorem free_right_emb {emb : BlockEmb Block} {m₁ m₂ m₂' : Mem} {b₂ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hf₂ : M.free m₂ b₂ = some m₂')
    (hnoTarget : ∀ b₁ d, M.validBlock m₁ b₁ → emb b₁ ≠ some (b₂, d)) :
    MemEmb M.toAbstractMemoryOps VE emb m₁ m₂' where
  emb_valid := by
    intro a₁ a₂ da hv hm
    have hne : a₂ ≠ b₂ := by
      intro heq
      rw [heq] at hm
      exact hnoTarget a₁ da hv hm
    exact (M.valid_block_free_inv hf₂).mpr ⟨hne, hemb.emb_valid hv hm⟩
  emb_bounds := by
    intro a₁ a₂ da hv hm
    have hne : a₂ ≠ b₂ := by
      intro heq
      rw [heq] at hm
      exact hnoTarget a₁ da hv hm
    rw [M.bounds_free hf₂ hne]
    exact hemb.emb_bounds hv hm
  emb_align hv hm := hemb.emb_align hv hm
  emb_no_overlap := hemb.emb_no_overlap
  emb_contents := by
    intro τ a₁ ofs v₁ a₂ da hmap' hl₁
    have hv₁ := load_validBlock M hl₁
    have hne : a₂ ≠ b₂ := by
      intro heq
      rw [heq] at hmap'
      exact hnoTarget a₁ da hv₁ hmap'
    rcases hemb.emb_contents hmap' hl₁ with ⟨v₂, hl₂, hrel⟩
    refine ⟨v₂, ?_, hrel⟩
    rw [M.load_free_other hf₂ hne]
    exact hl₂

/-- Table 1 #4 (`free_list_left_emb`, `main.tex:474`): freeing a list of blocks on the source
    side preserves the memory embedding. -/
theorem freeList_left_emb :
    ∀ {bs : List Block} {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem},
      MemEmb M.toAbstractMemoryOps VE emb m₁ m₂ →
      M.freeList m₁ bs = some m₁' →
      MemEmb M.toAbstractMemoryOps VE emb m₁' m₂
  | [], _, m₁, m₂, m₁', hemb, hf => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      exact hemb
  | b :: bs, emb, m₁, m₂, m₁', hemb, hf => by
      rcases (M.toAbstractMemoryOps.freeList_cons_eq_some_iff m₁ m₁' b bs).mp hf with
        ⟨mmid, hf₀, hfr⟩
      exact freeList_left_emb (free_left_emb M VE hemb hf₀) hfr

private theorem freeList_validBlock_inv_abs :
    ∀ {bs : List Block} {m m' : Mem} {b : Block},
      M.freeList m bs = some m' →
      (M.validBlock m' b ↔ b ∉ bs ∧ M.validBlock m b)
  | [], m, m', b, hf => by
      rw [AbstractMemoryOps.freeList_nil] at hf
      cases hf
      simp
  | b₀ :: bs, m, m', b, hf => by
      rcases (M.toAbstractMemoryOps.freeList_cons_eq_some_iff m m' b₀ bs).mp hf with
        ⟨m₁, hf₀, hfr⟩
      rw [freeList_validBlock_inv_abs hfr, M.valid_block_free_inv hf₀]
      simp [and_assoc, and_left_comm]

/-- Freeing a list `bs` of source blocks together with a target stack block `b₂` preserves the
    memory embedding whenever every valid source block mapped to `b₂` belongs to `bs`. -/
theorem freeList_free_right_emb {bs : List Block} {emb : BlockEmb Block}
    {m₁ m₂ m₁' m₂' : Mem} {b₂ : Block}
    (hemb : MemEmb M.toAbstractMemoryOps VE emb m₁ m₂)
    (hf₁ : M.freeList m₁ bs = some m₁')
    (hf₂ : M.free m₂ b₂ = some m₂')
    (hcover : ∀ b₁ d, M.validBlock m₁ b₁ → emb b₁ = some (b₂, d) → b₁ ∈ bs) :
    MemEmb M.toAbstractMemoryOps VE emb m₁' m₂' := by
  have hleft := freeList_left_emb M VE hemb hf₁
  apply free_right_emb M VE hleft hf₂
  intro b₁ d hv₁' hm
  have ⟨hnot, hv₁⟩ := (freeList_validBlock_inv_abs M hf₁).mp hv₁'
  exact hnot (hcover b₁ d hv₁ hm)

end RelMem

end Papers.arxiv_2212_02425

end
