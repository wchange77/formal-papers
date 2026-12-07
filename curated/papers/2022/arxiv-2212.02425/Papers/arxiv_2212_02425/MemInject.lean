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
public import Papers.arxiv_2212_02425.RefGenMemFacts

/-!
# Memory Injections (`Mem_Inject`)

Memory injection relation for stack-frame merging (`Clight` to `Cminor` pass), corresponding to
module `Mem_Inject` (Table 2, `main.tex:520`, Section 2.3, `main.tex:329`), including the two
list-allocation injection theorems highlighted in Table 1 #8--#9 (`main.tex:478-479`):
`alloc_list_left_inject` and `alloc_list_alloc_inject`, together with concrete pointer-bearing
C values `CVal` and inductive `ValInject`.

## Main definitions

- `MemInject`: memory injection combining `MemEmb` with freshness invariants (`fresh_unmapped`,
  `mapped_not_fresh`).
- `CVal`, `ValInject`: concrete values (undefined, integer, shifted pointer) and canonical value
  injection satisfying `ValEmbSpec`.

## Main results

- `memInject_empty`, `validPointer_inject`, `load_inject`
- `store_mapped_inject`, `store_unmapped_inject`, `store_outside_inject`
- `alloc_left_unmapped_inject`, `alloc_left_mapped_inject`, `alloc_right_inject`,
  `alloc_parallel_inject`
- `free_left_inject`, `free_right_inject`, `freeList_left_inject`, `freeList_free_right_inject`
- `allocList_left_inject` (`alloc_list_left_inject`, Table 1 #8, `main.tex:478`)
- `allocList_alloc_inject` (`alloc_list_alloc_inject`, Table 1 #9, `main.tex:479`)
-/

public section

namespace Papers.arxiv_2212_02425

universe u v w m

section MemInject

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}
variable (R : RefinedMemoryModel T V Block Mem) (VE : ValEmbSpec T V Block)

/-- Memory injection relation `MemInject R VE emb m₁ m₂` (`Mem_Inject` in Table 2,
    `main.tex:520`): a generic memory embedding whose partial map `emb` leaves all fresh blocks
    of `m₁` unmapped and never targets fresh blocks of `m₂`. -/
structure MemInject (emb : BlockEmb Block) (m₁ m₂ : Mem) : Prop where
  /-- Underlying generic memory embedding. -/
  toMemEmb : MemEmb R.toAbstractMemoryOps VE emb m₁ m₂
  /-- Fresh source blocks are not yet mapped by `emb`. -/
  fresh_unmapped : ∀ b₁, R.freshBlock m₁ b₁ → emb b₁ = none
  /-- Every target block in the range of `emb` is already non-fresh in `m₂`. -/
  mapped_not_fresh : ∀ b₁ b₂ d, emb b₁ = some (b₂, d) → ¬ R.freshBlock m₂ b₂

/-- Empty memory injects into empty memory under the everywhere-`none` embedding. -/
theorem memInject_empty :
    MemInject R VE (fun _ ↦ none) R.empty R.empty where
  toMemEmb := memEmb_empty R.toAbstractMemoryModel VE (fun _ ↦ none)
  fresh_unmapped _ _ := rfl
  mapped_not_fresh _ _ _ hm := by cases hm

/-- Preservation of valid pointers under memory injection. -/
theorem validPointer_inject {emb : BlockEmb Block} {m₁ m₂ : Mem} {τ : T.MemType}
    {b₁ b₂ : Block} {ofs d : ℤ}
    (hinj : MemInject R VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hv : R.ValidPointer τ m₁ b₁ ofs) :
    R.ValidPointer τ m₂ b₂ (ofs + d) :=
  validPointer_emb R.toAbstractMemoryModel VE hinj.toMemEmb hmap hv

/-- Preservation of loads under memory injection. -/
theorem load_inject {emb : BlockEmb Block} {m₁ m₂ : Mem} {τ : T.MemType}
    {b₁ b₂ : Block} {ofs d : ℤ} {v₁ : V.Val}
    (hinj : MemInject R VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hl : R.load τ m₁ b₁ ofs = some v₁) :
    ∃ v₂, R.load τ m₂ b₂ (ofs + d) = some v₂ ∧ VE.rel emb v₁ v₂ :=
  load_emb R.toAbstractMemoryModel VE hinj.toMemEmb hmap hl

/-- Storing into a mapped block preserves `MemInject`. -/
theorem store_mapped_inject {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {τ : T.MemType} {b₁ b₂ : Block} {ofs d : ℤ} {v₁ v₂ : V.Val}
    (hinj : MemInject R VE emb m₁ m₂)
    (hmap : emb b₁ = some (b₂, d))
    (hs₁ : R.store τ m₁ b₁ ofs v₁ = some m₁')
    (hval : VE.rel emb v₁ v₂) :
    ∃ m₂', R.store τ m₂ b₂ (ofs + d) v₂ = some m₂' ∧ MemInject R VE emb m₁' m₂' := by
  rcases store_mapped_emb R.toAbstractMemoryModel VE hinj.toMemEmb hmap hs₁ hval with
    ⟨m₂', hs₂, hemb'⟩
  refine ⟨m₂', hs₂, ?_⟩
  exact
    { toMemEmb := hemb'
      fresh_unmapped := fun b hfr ↦ hinj.fresh_unmapped b ((R.fresh_store_inv hs₁).mp hfr)
      mapped_not_fresh := fun a₁ a₂ da hm hfr ↦
        hinj.mapped_not_fresh a₁ a₂ da hm ((R.fresh_store_inv hs₂).mp hfr) }

/-- Storing into an unmapped source block preserves `MemInject`. -/
theorem store_unmapped_inject {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {τ : T.MemType} {b₁ : Block} {ofs : ℤ} {v₁ : V.Val}
    (hinj : MemInject R VE emb m₁ m₂)
    (hunmap : emb b₁ = none)
    (hs₁ : R.store τ m₁ b₁ ofs v₁ = some m₁') :
    MemInject R VE emb m₁' m₂ where
  toMemEmb := store_unmapped_emb R.toAbstractMemoryModel VE hinj.toMemEmb hunmap hs₁
  fresh_unmapped b hfr := hinj.fresh_unmapped b ((R.fresh_store_inv hs₁).mp hfr)
  mapped_not_fresh := hinj.mapped_not_fresh

/-- Storing into a target region disjoint from all mapped source blocks preserves `MemInject`. -/
theorem store_outside_inject {emb : BlockEmb Block} {m₁ m₂ m₂' : Mem}
    {τ : T.MemType} {b₂ : Block} {ofs₂ : ℤ} {v₂ : V.Val}
    (hinj : MemInject R VE emb m₁ m₂)
    (hs₂ : R.store τ m₂ b₂ ofs₂ v₂ = some m₂')
    (hdisj : ∀ b₁ d, R.validBlock m₁ b₁ → emb b₁ = some (b₂, d) →
      (R.bounds m₁ b₁).1 < (R.bounds m₁ b₁).2 →
      ofs₂ + T.sizeof τ ≤ (R.bounds m₁ b₁).1 + d ∨ (R.bounds m₁ b₁).2 + d ≤ ofs₂) :
    MemInject R VE emb m₁ m₂' where
  toMemEmb := store_outside_emb R.toAbstractMemoryModel VE hinj.toMemEmb hs₂ hdisj
  fresh_unmapped := hinj.fresh_unmapped
  mapped_not_fresh a₁ a₂ da hm hfr :=
    hinj.mapped_not_fresh a₁ a₂ da hm ((R.fresh_store_inv hs₂).mp hfr)

/-- Allocating a source block while leaving it unmapped preserves `MemInject`. -/
theorem alloc_left_unmapped_inject {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {l h : ℤ} {b₁ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (ha₁ : R.alloc m₁ l h = some (b₁, m₁')) :
    MemInject R VE emb m₁' m₂ where
  toMemEmb :=
    alloc_left_unmapped_emb R.toAbstractMemoryModel VE hinj.toMemEmb ha₁
      (hinj.fresh_unmapped b₁ (R.alloc_fresh_block ha₁))
  fresh_unmapped b hfr := hinj.fresh_unmapped b ((R.fresh_alloc_inv ha₁).mp hfr).2
  mapped_not_fresh := hinj.mapped_not_fresh

/-- Allocating a fresh target block preserves `MemInject`. -/
theorem alloc_right_inject {emb : BlockEmb Block} {m₁ m₂ m₂' : Mem}
    {l h : ℤ} {b₂ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (ha₂ : R.alloc m₂ l h = some (b₂, m₂')) :
    MemInject R VE emb m₁ m₂' where
  toMemEmb := alloc_right_emb R.toAbstractMemoryModel VE hinj.toMemEmb ha₂
  fresh_unmapped := hinj.fresh_unmapped
  mapped_not_fresh a₁ a₂ da hm hfr :=
    hinj.mapped_not_fresh a₁ a₂ da hm ((R.fresh_alloc_inv ha₂).mp hfr).2

/-- Allocating a source block `b₁` and mapping it into an existing valid target block `b₂` at
    offset `d` extends `emb` monotonically and preserves `MemInject`. -/
theorem alloc_left_mapped_inject [DecidableEq Block]
    {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    {l h d : ℤ} {b₁ b₂ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (ha₁ : R.alloc m₁ l h = some (b₁, m₁'))
    (hvb₂ : R.validBlock m₂ b₂)
    (hlo₂ : (R.bounds m₂ b₂).1 ≤ l + d)
    (hhi₂ : h + d ≤ (R.bounds m₂ b₂).2)
    (halign : ∀ τ ofs, l ≤ ofs → ofs + T.sizeof τ ≤ h → T.alignof τ ∣ ofs → T.alignof τ ∣ d)
    (hdisj : ∀ b d', R.validBlock m₁ b → emb b = some (b₂, d') →
      (R.bounds m₁ b).1 < (R.bounds m₁ b).2 → l < h →
      (R.bounds m₁ b).2 + d' ≤ l + d ∨ h + d ≤ (R.bounds m₁ b).1 + d') :
    embIncr emb (Function.update emb b₁ (some (b₂, d))) ∧
      MemInject R VE (Function.update emb b₁ (some (b₂, d))) m₁' m₂ := by
  have hunmap : emb b₁ = none := hinj.fresh_unmapped b₁ (R.alloc_fresh_block ha₁)
  rcases alloc_left_mapped_emb R.toAbstractMemoryModel VE hinj.toMemEmb ha₁ hunmap hvb₂ hlo₂ hhi₂
      halign hdisj with ⟨hincr, hemb'⟩
  refine ⟨hincr, ?_⟩
  refine
    { toMemEmb := hemb'
      fresh_unmapped := ?_
      mapped_not_fresh := ?_ }
  · intro b hfr'
    have ⟨hne, hfr⟩ := (R.fresh_alloc_inv ha₁).mp hfr'
    rw [Function.update_of_ne hne]
    exact hinj.fresh_unmapped b hfr
  · intro a₁ a₂ da hm hfr₂
    by_cases hbb : a₁ = b₁
    · subst hbb
      rw [Function.update_self] at hm
      cases hm
      exact R.valid_not_fresh hvb₂ hfr₂
    · rw [Function.update_of_ne hbb] at hm
      exact hinj.mapped_not_fresh a₁ a₂ da hm hfr₂

/-- Parallel allocation of fresh blocks `b₁` in `m₁` and `b₂` in `m₂` extends `emb` by mapping
    `b₁ ↦ (b₂, d)` and preserves `MemInject`. -/
theorem alloc_parallel_inject [DecidableEq Block]
    {emb : BlockEmb Block} {m₁ m₂ m₁' m₂' : Mem}
    {l₁ h₁ l₂ h₂ d : ℤ} {b₁ b₂ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (ha₁ : R.alloc m₁ l₁ h₁ = some (b₁, m₁'))
    (ha₂ : R.alloc m₂ l₂ h₂ = some (b₂, m₂'))
    (hlo : l₂ ≤ l₁ + d)
    (hhi : h₁ + d ≤ h₂)
    (halign : ∀ τ ofs, l₁ ≤ ofs → ofs + T.sizeof τ ≤ h₁ → T.alignof τ ∣ ofs → T.alignof τ ∣ d) :
    embIncr emb (Function.update emb b₁ (some (b₂, d))) ∧
      MemInject R VE (Function.update emb b₁ (some (b₂, d))) m₁' m₂' := by
  have hinj₂ := alloc_right_inject R VE hinj ha₂
  have hvb₂ : R.validBlock m₂' b₂ := (R.valid_block_alloc_inv ha₂).mpr (Or.inl rfl)
  have hbnd₂ : R.bounds m₂' b₂ = (l₂, h₂) := R.bounds_alloc_same ha₂
  apply alloc_left_mapped_inject R VE hinj₂ ha₁ hvb₂ (by rw [hbnd₂]; exact hlo)
    (by rw [hbnd₂]; exact hhi) halign
  intro b d' _ hm _ _
  exact absurd (R.alloc_fresh_block ha₂) (hinj.mapped_not_fresh b b₂ d' hm)

/-- Freeing a block on the source side preserves `MemInject`. -/
theorem free_left_inject {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem} {b₁ : Block}
    (hinj : MemInject R VE emb m₁ m₂) (hf₁ : R.free m₁ b₁ = some m₁') :
    MemInject R VE emb m₁' m₂ where
  toMemEmb := free_left_emb R.toAbstractMemoryModel VE hinj.toMemEmb hf₁
  fresh_unmapped b hfr := hinj.fresh_unmapped b ((R.fresh_free_inv hf₁).mp hfr)
  mapped_not_fresh := hinj.mapped_not_fresh

/-- Freeing a target block not targeted by any valid source block preserves `MemInject`. -/
theorem free_right_inject {emb : BlockEmb Block} {m₁ m₂ m₂' : Mem} {b₂ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (hf₂ : R.free m₂ b₂ = some m₂')
    (hnoTarget : ∀ b₁ d, R.validBlock m₁ b₁ → emb b₁ ≠ some (b₂, d)) :
    MemInject R VE emb m₁ m₂' where
  toMemEmb := free_right_emb R.toAbstractMemoryModel VE hinj.toMemEmb hf₂ hnoTarget
  fresh_unmapped := hinj.fresh_unmapped
  mapped_not_fresh a₁ a₂ da hm hfr :=
    hinj.mapped_not_fresh a₁ a₂ da hm ((R.fresh_free_inv hf₂).mp hfr)

/-- Freeing a list of source blocks preserves `MemInject`. -/
theorem freeList_left_inject {bs : List Block} {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
    (hinj : MemInject R VE emb m₁ m₂) (hf₁ : R.freeList m₁ bs = some m₁') :
    MemInject R VE emb m₁' m₂ where
  toMemEmb := freeList_left_emb R.toAbstractMemoryModel VE hinj.toMemEmb hf₁
  fresh_unmapped b hfr := hinj.fresh_unmapped b ((freeList_freshBlock R hf₁).mp hfr)
  mapped_not_fresh := hinj.mapped_not_fresh

/-- Freeing a list `bs` of source blocks together with target block `b₂` preserves `MemInject`
    when every valid source block mapped to `b₂` belongs to `bs`. -/
theorem freeList_free_right_inject {bs : List Block} {emb : BlockEmb Block}
    {m₁ m₂ m₁' m₂' : Mem} {b₂ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (hf₁ : R.freeList m₁ bs = some m₁')
    (hf₂ : R.free m₂ b₂ = some m₂')
    (hcover : ∀ b₁ d, R.validBlock m₁ b₁ → emb b₁ = some (b₂, d) → b₁ ∈ bs) :
    MemInject R VE emb m₁' m₂' where
  toMemEmb := freeList_free_right_emb R.toAbstractMemoryModel VE hinj.toMemEmb hf₁ hf₂ hcover
  fresh_unmapped b hfr := hinj.fresh_unmapped b ((freeList_freshBlock R hf₁).mp hfr)
  mapped_not_fresh a₁ a₂ da hm hfr :=
    hinj.mapped_not_fresh a₁ a₂ da hm ((R.fresh_free_inv hf₂).mp hfr)

/-- Agreement between an extended block embedding `emb'`, a list of newly allocated blocks `bs`,
    and their allocation specifications `specs` relative to target stack block `b₂`. -/
def AllocListMapping {Block : Type w} (emb' : BlockEmb Block) (b₂ : Block) :
    List Block → List AllocSpec → Prop
  | [], [] => True
  | b :: bs, s :: specs =>
      emb' b = s.delta.map (fun d ↦ (b₂, d)) ∧ AllocListMapping emb' b₂ bs specs
  | _, _ => False

/-- Empty lists trivially satisfy `AllocListMapping`. -/
@[simp]
theorem allocListMapping_nil {Block : Type w} (emb' : BlockEmb Block) (b₂ : Block) :
    AllocListMapping emb' b₂ [] [] := by
  trivial

/-- Characterization of `AllocListMapping` on cons lists. -/
theorem allocListMapping_cons_iff {Block : Type w} (emb' : BlockEmb Block) (b₂ : Block)
    (b : Block) (bs : List Block) (s : AllocSpec) (specs : List AllocSpec) :
    AllocListMapping emb' b₂ (b :: bs) (s :: specs) ↔
      emb' b = s.delta.map (fun d ↦ (b₂, d)) ∧ AllocListMapping emb' b₂ bs specs := by
  rfl

/-- Table 1 #8 (`alloc_list_left_inject`, `main.tex:478`): allocating a list of source blocks
    specified by `specs` and mapping selected blocks into an existing valid target stack block
    `b₂` yields an extended block embedding `emb'` preserving `MemInject`. -/
theorem allocList_left_inject :
    ∀ {specs : List AllocSpec} {emb : BlockEmb Block} {m₁ m₂ m₁' : Mem}
      {bs : List Block} {b₂ : Block},
      MemInject R VE emb m₁ m₂ →
      R.allocList m₁ (specs.map fun s ↦ (s.lo, s.hi)) = some (bs, m₁') →
      R.validBlock m₂ b₂ →
      (∀ s ∈ specs, ∀ d, s.delta = some d →
        (R.bounds m₂ b₂).1 ≤ s.lo + d ∧ s.hi + d ≤ (R.bounds m₂ b₂).2) →
      (∀ s ∈ specs, ∀ d, s.delta = some d →
        ∀ τ ofs, s.lo ≤ ofs → ofs + T.sizeof τ ≤ s.hi → T.alignof τ ∣ ofs → T.alignof τ ∣ d) →
      specs.Pairwise AllocSpec.Disjoint →
      (∀ b d', R.validBlock m₁ b → emb b = some (b₂, d') →
        ∀ s ∈ specs, ∀ d, s.delta = some d →
          (R.bounds m₁ b).1 < (R.bounds m₁ b).2 → s.lo < s.hi →
          (R.bounds m₁ b).2 + d' ≤ s.lo + d ∨ s.hi + d ≤ (R.bounds m₁ b).1 + d') →
      ∃ emb',
        embIncr emb emb' ∧
        (∀ b, b ∉ bs → emb' b = emb b) ∧
        AllocListMapping emb' b₂ bs specs ∧
        MemInject R VE emb' m₁' m₂
  | [], emb, m₁, m₂, m₁', bs, b₂, hinj, ha, _, _, _, _, _ => by
      simp only [List.map_nil, AbstractMemoryOps.allocList_nil] at ha
      cases ha
      exact ⟨emb, embIncr_refl emb, fun _ _ ↦ rfl, trivial, hinj⟩
  | s :: rest, emb, m₁, m₂, m₁', bs, b₂, hinj, ha, hvb₂, hbounds, halign, hpw, hdisj => by
      classical
      simp only [List.map_cons] at ha
      rcases (R.toAbstractMemoryOps.allocList_cons_eq_some_iff m₁ m₁' s.lo s.hi
          (rest.map fun x ↦ (x.lo, x.hi)) bs).mp ha with
        ⟨b₁, m₁a, bs', rfl, ha₀, har⟩
      rcases List.pairwise_cons.mp hpw with ⟨hhead_pw, hrest_pw⟩
      have hbounds_rest : ∀ s' ∈ rest, ∀ d, s'.delta = some d →
          (R.bounds m₂ b₂).1 ≤ s'.lo + d ∧ s'.hi + d ≤ (R.bounds m₂ b₂).2 :=
        fun s' hs' ↦ hbounds s' (List.mem_cons_of_mem s hs')
      have halign_rest : ∀ s' ∈ rest, ∀ d, s'.delta = some d →
          ∀ τ ofs, s'.lo ≤ ofs → ofs + T.sizeof τ ≤ s'.hi →
            T.alignof τ ∣ ofs → T.alignof τ ∣ d :=
        fun s' hs' ↦ halign s' (List.mem_cons_of_mem s hs')
      have hnot_in_tail : b₁ ∉ bs' := by
        intro hmem
        have hfr : R.freshBlock m₁a b₁ := allocList_fresh_input R har hmem
        exact ((R.fresh_alloc_inv ha₀).mp hfr).1 rfl
      cases hdelta : s.delta with
      | none =>
          have hinj₁ : MemInject R VE emb m₁a m₂ := alloc_left_unmapped_inject R VE hinj ha₀
          have hunmap₁ : emb b₁ = none := hinj.fresh_unmapped b₁ (R.alloc_fresh_block ha₀)
          have hdisj_rest :
              ∀ b d', R.validBlock m₁a b → emb b = some (b₂, d') →
                ∀ s' ∈ rest, ∀ d, s'.delta = some d →
                  (R.bounds m₁a b).1 < (R.bounds m₁a b).2 → s'.lo < s'.hi →
                  (R.bounds m₁a b).2 + d' ≤ s'.lo + d ∨ s'.hi + d ≤ (R.bounds m₁a b).1 + d' := by
            intro b d' hvb hm s' hs' d hd' hl₁ hl₂
            have hne : b ≠ b₁ := by
              intro heq
              rw [heq, hunmap₁] at hm
              cases hm
            have hvb₀ : R.validBlock m₁ b := by
              rcases (R.valid_block_alloc_inv ha₀).mp hvb with heq | hv₀
              · exact absurd heq hne
              · exact hv₀
            rw [R.bounds_alloc_other ha₀ hne] at hl₁ ⊢
            exact hdisj b d' hvb₀ hm s' (List.mem_cons_of_mem s hs') d hd' hl₁ hl₂
          rcases allocList_left_inject hinj₁ har hvb₂ hbounds_rest halign_rest hrest_pw
              hdisj_rest with ⟨emb', hincr', houtside', hmap', hinj'⟩
          refine ⟨emb', hincr', ?_, ?_, hinj'⟩
          · intro b hnot
            have hnot' : b ∉ bs' := fun hmem ↦ hnot (List.mem_cons_of_mem b₁ hmem)
            exact houtside' b hnot'
          · refine ⟨?_, hmap'⟩
            rw [houtside' b₁ hnot_in_tail, hunmap₁, hdelta]
            rfl
      | some d =>
          have ⟨hlo₂, hhi₂⟩ := hbounds s (List.mem_cons_self ..) d hdelta
          have hal₀ := halign s (List.mem_cons_self ..) d hdelta
          have hdisj₀ :
              ∀ b d', R.validBlock m₁ b → emb b = some (b₂, d') →
                (R.bounds m₁ b).1 < (R.bounds m₁ b).2 → s.lo < s.hi →
                (R.bounds m₁ b).2 + d' ≤ s.lo + d ∨ s.hi + d ≤ (R.bounds m₁ b).1 + d' :=
            fun b d' hvb hm hl₁ hl₂ ↦
              hdisj b d' hvb hm s (List.mem_cons_self ..) d hdelta hl₁ hl₂
          rcases alloc_left_mapped_inject R VE hinj ha₀ hvb₂ hlo₂ hhi₂ hal₀ hdisj₀ with
            ⟨hincr₁, hinj₁⟩
          let emb₁ : BlockEmb Block := Function.update emb b₁ (some (b₂, d))
          have hdisj_rest :
              ∀ b d', R.validBlock m₁a b → emb₁ b = some (b₂, d') →
                ∀ s' ∈ rest, ∀ d'', s'.delta = some d'' →
                  (R.bounds m₁a b).1 < (R.bounds m₁a b).2 → s'.lo < s'.hi →
                  (R.bounds m₁a b).2 + d' ≤ s'.lo + d'' ∨
                    s'.hi + d'' ≤ (R.bounds m₁a b).1 + d' := by
            intro b d' hvb hm s' hs' d'' hd'' hl₁ hl₂
            by_cases hbb : b = b₁
            · subst hbb
              change Function.update emb b (some (b₂, d)) b = some (b₂, d') at hm
              rw [Function.update_self] at hm
              cases hm
              rw [R.bounds_alloc_same ha₀] at hl₁ ⊢
              exact AllocSpec.disjoint_iff.mp (hhead_pw s' hs') d d'' hdelta hd'' hl₁ hl₂
            · have hm₀ : emb b = some (b₂, d') := by
                simpa [emb₁, Function.update_of_ne hbb] using hm
              have hvb₀ : R.validBlock m₁ b := by
                rcases (R.valid_block_alloc_inv ha₀).mp hvb with heq | hv₀
                · exact absurd heq hbb
                · exact hv₀
              rw [R.bounds_alloc_other ha₀ hbb] at hl₁ ⊢
              exact hdisj b d' hvb₀ hm₀ s' (List.mem_cons_of_mem s hs') d'' hd'' hl₁ hl₂
          rcases allocList_left_inject hinj₁ har hvb₂ hbounds_rest halign_rest hrest_pw
              hdisj_rest with ⟨emb', hincr₂, houtside', hmap', hinj'⟩
          refine ⟨emb', embIncr_trans hincr₁ hincr₂, ?_, ?_, hinj'⟩
          · intro b hnot
            have hne : b ≠ b₁ := fun heq ↦ hnot (heq ▸ List.mem_cons_self ..)
            have hnot' : b ∉ bs' := fun hmem ↦ hnot (List.mem_cons_of_mem b₁ hmem)
            rw [houtside' b hnot']
            exact Function.update_of_ne hne (some (b₂, d)) emb
          · refine ⟨?_, hmap'⟩
            rw [houtside' b₁ hnot_in_tail, hdelta]
            change Function.update emb b₁ (some (b₂, d)) b₁ = Option.map _ (some d)
            rw [Function.update_self]
            rfl

/-- Table 1 #9 (`alloc_list_alloc_inject`, `main.tex:479`): allocating a single fresh target
    stack block `b₂` with bounds `(lo₂, hi₂)` in `m₂` while allocating a list of source local
    blocks `specs` in `m₁` yields an extended block embedding `emb'` preserving `MemInject`. -/
theorem allocList_alloc_inject
    {specs : List AllocSpec} {emb : BlockEmb Block} {m₁ m₂ m₁' m₂' : Mem}
    {lo₂ hi₂ : ℤ} {bs : List Block} {b₂ : Block}
    (hinj : MemInject R VE emb m₁ m₂)
    (ha₂ : R.alloc m₂ lo₂ hi₂ = some (b₂, m₂'))
    (ha₁ : R.allocList m₁ (specs.map fun s ↦ (s.lo, s.hi)) = some (bs, m₁'))
    (hbounds : ∀ s ∈ specs, ∀ d, s.delta = some d → lo₂ ≤ s.lo + d ∧ s.hi + d ≤ hi₂)
    (halign : ∀ s ∈ specs, ∀ d, s.delta = some d →
      ∀ τ ofs, s.lo ≤ ofs → ofs + T.sizeof τ ≤ s.hi → T.alignof τ ∣ ofs → T.alignof τ ∣ d)
    (hpw : specs.Pairwise AllocSpec.Disjoint) :
    ∃ emb',
      embIncr emb emb' ∧
      (∀ b, b ∉ bs → emb' b = emb b) ∧
      AllocListMapping emb' b₂ bs specs ∧
      MemInject R VE emb' m₁' m₂' := by
  have hinj₂ : MemInject R VE emb m₁ m₂' := alloc_right_inject R VE hinj ha₂
  have hvb₂ : R.validBlock m₂' b₂ := (R.valid_block_alloc_inv ha₂).mpr (Or.inl rfl)
  have hbnd₂ : R.bounds m₂' b₂ = (lo₂, hi₂) := R.bounds_alloc_same ha₂
  apply allocList_left_inject R VE hinj₂ ha₁ hvb₂
    (fun s hs d hd ↦ by rw [hbnd₂]; exact hbounds s hs d hd)
    halign hpw
  intro b d' _ hm _ _ _ _ _ _
  exact absurd (R.alloc_fresh_block ha₂) (hinj.mapped_not_fresh b b₂ d' hm)

end MemInject

section ConcretePointerValues

/-- Concrete C-like values carrying undefined values, signed integers, and shifted block
    pointers (`vundef`, integers, and `(block, offset)` pointers). -/
inductive CVal (Block : Type w) : Type w where
  /-- Undefined value (`vundef`). -/
  | vundef
  /-- Integer value. -/
  | vint (n : ℤ)
  /-- Pointer value `(b, ofs)`. -/
  | vptr (b : Block) (ofs : ℤ)
  deriving DecidableEq

/-- Canonical value injection relation on `CVal Block` under a partial block embedding `emb`:
    `vundef` injects into any value, integers inject into identical integers, and pointers
    `(b₁, ofs)` inject into `(b₂, ofs + d)` whenever `emb b₁ = some (b₂, d)`. -/
inductive ValInject {Block : Type w} (emb : BlockEmb Block) :
    CVal Block → CVal Block → Prop where
  /-- `vundef` injects into every value. -/
  | undef (v : CVal Block) : ValInject emb .vundef v
  /-- Integers inject identically. -/
  | int (n : ℤ) : ValInject emb (.vint n) (.vint n)
  /-- Mapped pointers shift by the block embedding offset `d`. -/
  | ptr {b₁ b₂ : Block} {ofs d : ℤ} (hmap : emb b₁ = some (b₂, d)) :
      ValInject emb (.vptr b₁ ofs) (.vptr b₂ (ofs + d))

/-- `ValInject` is monotone under monotone extension of the block embedding. -/
theorem valInject_incr {Block : Type w} {emb₁ emb₂ : BlockEmb Block} {v₁ v₂ : CVal Block}
    (hincr : embIncr emb₁ emb₂) (hv : ValInject emb₁ v₁ v₂) :
    ValInject emb₂ v₁ v₂ := by
  cases hv with
  | undef => exact .undef v₂
  | int n => exact .int n
  | ptr hmap => exact .ptr (hincr.apply hmap)

/-- `ValSpec` on `CVal Block` induced by any conversion function fixing `vundef`. -/
@[expose]
def cValSpec (T : MemTypeSpec.{u}) (Block : Type w)
    (conv : CVal Block → T.MemType → CVal Block)
    (hundef : ∀ τ, conv .vundef τ = .vundef) : ValSpec.{u, w} T where
  Val := CVal Block
  vundef := .vundef
  convert := conv
  convert_vundef := hundef

/-- `ValEmbSpec` for `ValInject` on `cValSpec` whenever `conv` preserves `ValInject`. -/
def cValInjectSpec (T : MemTypeSpec.{u}) (Block : Type w)
    (conv : CVal Block → T.MemType → CVal Block)
    (hundef : ∀ τ, conv .vundef τ = .vundef)
    (hConv : ∀ emb v₁ v₂ τ, ValInject emb v₁ v₂ → ValInject emb (conv v₁ τ) (conv v₂ τ)) :
    ValEmbSpec T (cValSpec T Block conv hundef) Block where
  rel emb v₁ v₂ := ValInject emb v₁ v₂
  rel_undef _ v := .undef v
  rel_convert emb v₁ v₂ τ h := hConv emb v₁ v₂ τ h
  rel_incr hincr h := valInject_incr hincr h

/-- Characterization of the value relation in `cValInjectSpec`. -/
theorem cValInjectSpec_rel_iff (T : MemTypeSpec.{u}) (Block : Type w)
    (conv : CVal Block → T.MemType → CVal Block)
    (hundef : ∀ τ, conv .vundef τ = .vundef)
    (hConv : ∀ emb v₁ v₂ τ, ValInject emb v₁ v₂ → ValInject emb (conv v₁ τ) (conv v₂ τ))
    (emb : BlockEmb Block) (v₁ v₂ : CVal Block) :
    (cValInjectSpec T Block conv hundef hConv).rel emb v₁ v₂ ↔ ValInject emb v₁ v₂ := by
  rfl

end ConcretePointerValues

end Papers.arxiv_2212_02425

end
