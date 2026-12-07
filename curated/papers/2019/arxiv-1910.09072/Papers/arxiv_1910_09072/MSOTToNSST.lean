module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
import Papers.arxiv_1910_09072.BuchiMuller
import Papers.arxiv_1910_09072.MSOTypes
import Papers.arxiv_1910_09072.ChunkStitching
import Papers.arxiv_1910_09072.Composition

/-!
# MSO ω-String Transducers to Streaming ω-String Transducers (`ω-DMSOT ⊆ ω-NBT`)

This module proves the converse inclusion `ω-DMSOT ⊆ ω-NBT` via a Feferman–Vaught / Shelah
chunk-tracking streaming ω-string transducer (`main.tex`, Section 3.2):

## Main results

* `isNBTDefinable_of_isRegularFunction`: every `ω-DMSOT`-definable function over finite alphabets
  is `NBT`-definable.
-/

public section

open Filter Set Cslib Cslib.Automata Cslib.Automata.ωAcceptor

namespace Papers.arxiv_1910_09072

universe u

/-! ### Chunk-Tracking Stitching Machine for an `ω-DMSOT` -/

section DMSOTChunkMachine

variable {A B : Type u}

/-- Quantifier rank bounding all formulas of `D` together with its ω-chain and root formulas. -/
private noncomputable def dmsotRank [Fintype B] (D : OmegaDMSOT A B) : ℕ :=
  let N := D.copyCount
  max (max D.dom.quantifierRank D.toNMSOT.isOmegaChainFormula.quantifierRank)
    (max (max (Finset.univ.sup fun p : Fin N × B => (D.node p.1 p.2).quantifierRank)
      (Finset.univ.sup fun p : Fin N × Fin N => (D.edge p.1 p.2).quantifierRank))
      (Finset.univ.sup fun c : Fin N => (D.toNMSOT.isRootFormula c).quantifierRank))

private theorem dmsotRank_dom [Fintype B] (D : OmegaDMSOT A B) :
    D.dom.quantifierRank ≤ dmsotRank D :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private theorem dmsotRank_chain [Fintype B] (D : OmegaDMSOT A B) :
    D.toNMSOT.isOmegaChainFormula.quantifierRank ≤ dmsotRank D :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private theorem dmsotRank_node [Fintype B] (D : OmegaDMSOT A B) (c : Fin D.copyCount) (b : B) :
    (D.node c b).quantifierRank ≤ dmsotRank D :=
  le_trans (Finset.le_sup (f := fun p : Fin D.copyCount × B => (D.node p.1 p.2).quantifierRank)
    (Finset.mem_univ (c, b)))
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem dmsotRank_edge [Fintype B] (D : OmegaDMSOT A B) (c₁ c₂ : Fin D.copyCount) :
    (D.edge c₁ c₂).quantifierRank ≤ dmsotRank D :=
  le_trans
    (Finset.le_sup
      (f := fun p : Fin D.copyCount × Fin D.copyCount => (D.edge p.1 p.2).quantifierRank)
      (Finset.mem_univ (c₁, c₂)))
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))

private theorem dmsotRank_root [Fintype B] (D : OmegaDMSOT A B) (c : Fin D.copyCount) :
    (D.toNMSOT.isRootFormula c).quantifierRank ≤ dmsotRank D :=
  le_trans
    (Finset.le_sup (f := fun c : Fin D.copyCount => (D.toNMSOT.isRootFormula c).quantifierRank)
      (Finset.mem_univ c))
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Output-chain index set appearing strictly before input position `t`. -/
private def prefixIdxSet (D : OmegaDMSOT A B) (w : ωSequence A)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0) (t : ℕ) : Set ℕ :=
  { j | (e j).1.2 < t }

private theorem prefixIdxSet_finite (D : OmegaDMSOT A B) (w : ωSequence A)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0) (t : ℕ) :
    (prefixIdxSet D w e t).Finite := by
  classical
  have hsub : prefixIdxSet D w e t ⊆ (fun p : Fin D.copyCount × Fin t =>
      if h : (p.1, p.2.val) ∈ D.toNMSOT.ActiveNodes w Fin.elim0
      then e.symm ⟨(p.1, p.2.val), h⟩ else 0) '' Set.univ := by
    intro j hj
    refine ⟨((e j).1.1, ⟨(e j).1.2, hj⟩), Set.mem_univ _, ?_⟩
    dsimp only
    split_ifs with h
    · exact e.symm_apply_apply j
    · exact absurd (e j).2 h
  exact (Set.finite_univ.image _).subset hsub

variable [Fintype A] [DecidableEq A] [Fintype B]

/-- Tag identifying a chunk endpoint by its copy index and unary prefix MSO type. -/
private abbrev DTag (D : OmegaDMSOT A B) : Type u :=
  Fin D.copyCount × MSOType A (dmsotRank D) 1 0

/-- Chunk descriptor `(startTag?, endTag)` where `none` marks the root chunk. -/
private abbrev DChunk (D : OmegaDMSOT A B) : Type u :=
  Option (DTag D) × DTag D

/-- Vertices of the one-step stitching graph: old chunks plus new active copies. -/
private abbrev DVtx (D : OmegaDMSOT A B) : Type u :=
  DChunk D ⊕ Fin D.copyCount

private noncomputable def tauNew1 (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0) :
    MSOType A (dmsotRank D) 1 0 :=
  compType π (compType (finType [a] (dmsotRank D) ![0] Fin.elim0) σ')

private def isActiveNew (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (c : Fin D.copyCount) : Prop :=
  ∃ b : B, (tauNew1 D π a σ').eval (D.node c b) (dmsotRank_node D c b) = true

private noncomputable def newLabel (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (c : Fin D.copyCount) (h : isActiveNew D π a σ' c) : B :=
  Classical.choose h

private noncomputable def stepVerts (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) : Finset (DVtx D) :=
  chunks.image Sum.inl ∪
    (@Finset.filter _ (fun c : Fin D.copyCount => isActiveNew D π a σ' c)
      (Classical.decPred _) Finset.univ).image Sum.inr

private def edgeH (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (u v : DVtx D) : Prop :=
  match u, v with
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl (_, (c₁, τ₁)), Sum.inr c₂ =>
      (compType τ₁ (compType (finType [a] (dmsotRank D) ![0] Fin.elim0) σ')).eval
        (D.edge c₁ c₂) (dmsotRank_edge D c₁ c₂) = true
  | Sum.inr c₁, Sum.inl (some (c₂, τ₂), _) =>
      ((compType τ₂ (compType (finType [a] (dmsotRank D) ![0] Fin.elim0) σ')).mapFO ![1, 0]).eval
        (D.edge c₁ c₂) (dmsotRank_edge D c₁ c₂) = true
  | Sum.inr _, Sum.inl (none, _) => False
  | Sum.inr c₁, Sum.inr c₂ =>
      ((tauNew1 D π a σ').mapFO ![0, 0]).eval (D.edge c₁ c₂) (dmsotRank_edge D c₁ c₂) = true

private noncomputable def nextH (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) (u : DVtx D) : Option (DVtx D) :=
  let out := @Finset.filter _ (fun v => edgeH D π a σ' u v) (Classical.decPred _)
    (stepVerts D π a σ' chunks)
  if h : out.card = 1 then
    some (Classical.choose (Finset.card_pos.mp (by omega : 0 < out.card)))
  else none

private def isRootVtx (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (v : DVtx D) : Prop :=
  match v with
  | Sum.inl (none, _) => True
  | Sum.inl (some _, _) => False
  | Sum.inr c => (tauNew1 D π a σ').eval (D.toNMSOT.isRootFormula c) (dmsotRank_root D c) = true

private noncomputable def advanceTag (D : OmegaDMSOT A B) (a : A) (g : DTag D) : DTag D :=
  (g.1, compType g.2 (finType [a] (dmsotRank D) Fin.elim0 Fin.elim0))

private noncomputable def newTag (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (c : Fin D.copyCount) : DTag D :=
  (c, compType π (finType [a] (dmsotRank D) ![0] Fin.elim0))

private noncomputable def updatedStartTag (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (v : DVtx D) : Option (DTag D) :=
  match v with
  | Sum.inl (none, _) => none
  | Sum.inl (some st, _) => some (advanceTag D a st)
  | Sum.inr c =>
      if (tauNew1 D π a σ').eval (D.toNMSOT.isRootFormula c) (dmsotRank_root D c) = true then none
      else some (newTag D π a c)

private noncomputable def updatedEndTag (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (v : DVtx D) : DTag D :=
  match v with
  | Sum.inl (_, en) => advanceTag D a en
  | Sum.inr c => newTag D π a c

private noncomputable def pathEndTag (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) (v : DVtx D) : DTag D :=
  match (pathOf (stepVerts D π a σ' chunks) (nextH D π a σ' chunks) v).getLast? with
  | some z => updatedEndTag D π a z
  | none => updatedEndTag D π a v

/-- Structural guard guaranteeing copylessness and append-onlyness of a stitching transition. -/
private structure StepGuard (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) : Prop where
  out_le_one : ∀ u ∈ stepVerts D π a σ' chunks,
    (@Finset.filter _ (fun v => edgeH D π a σ' u v) (Classical.decPred _)
      (stepVerts D π a σ' chunks)).card ≤ 1
  valid : IsValidGraph (stepVerts D π a σ' chunks) (nextH D π a σ' chunks)
  nonroot_ch_inj : ∀ ch₁ ∈ chunks, ∀ ch₂ ∈ chunks,
    ch₁.1.isSome → ch₂.1.isSome → ch₁.2 = ch₂.2 → ch₁ = ch₂
  root_vtx_uniq : ∀ v₁ ∈ stepVerts D π a σ' chunks, ∀ v₂ ∈ stepVerts D π a σ' chunks,
    isRootVtx D π a σ' v₁ → isRootVtx D π a σ' v₂ → v₁ = v₂
  root_is_src : ∀ v ∈ stepVerts D π a σ' chunks,
    isRootVtx D π a σ' v → v ∈ graphSources (stepVerts D π a σ' chunks) (nextH D π a σ' chunks)
  nonroot_end_inj :
    ∀ s₁ ∈ graphSources (stepVerts D π a σ' chunks) (nextH D π a σ' chunks),
    ∀ s₂ ∈ graphSources (stepVerts D π a σ' chunks) (nextH D π a σ' chunks),
      ¬ isRootVtx D π a σ' s₁ → ¬ isRootVtx D π a σ' s₂ →
      pathEndTag D π a σ' chunks s₁ = pathEndTag D π a σ' chunks s₂ → s₁ = s₂

private noncomputable def vtxToSym (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (v : DVtx D) : Option (DTag D) ⊕ B :=
  match v with
  | Sum.inl (none, _) => Sum.inl none
  | Sum.inl (some _, en) => Sum.inl (some en)
  | Sum.inr c =>
      @dite _ (isActiveNew D π a σ' c) (Classical.propDecidable _)
        (fun h => Sum.inr (newLabel D π a σ' c h)) (fun _ => Sum.inl none)

private noncomputable def stepUpdate (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) : VarUpdate (Option (DTag D)) B :=
  let verts := stepVerts D π a σ' chunks
  let nxt := nextH D π a σ' chunks
  let srcs := graphSources verts nxt
  fun x =>
    match x with
    | none =>
        @dite _ (∃ r ∈ srcs, isRootVtx D π a σ' r) (Classical.propDecidable _)
          (fun h =>
            let r := Classical.choose h
            let p := pathOf verts nxt r
            match r with
            | Sum.inl (none, _) => p.map (vtxToSym D π a σ')
            | _ => Sum.inl none :: p.map (vtxToSym D π a σ'))
          (fun _ => [Sum.inl none])
    | some g =>
        @dite _ (∃ s ∈ srcs, ¬ isRootVtx D π a σ' s ∧ pathEndTag D π a σ' chunks s = g)
          (Classical.propDecidable _)
          (fun h =>
            let s := Classical.choose h
            (pathOf verts nxt s).map (vtxToSym D π a σ'))
          (fun _ => [])

private noncomputable def stepNextChunks (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) : Finset (DChunk D) :=
  (graphSources (stepVerts D π a σ' chunks) (nextH D π a σ' chunks)).image fun s =>
    (updatedStartTag D π a σ' s, pathEndTag D π a σ' chunks s)

private theorem stepUpdate_isAppendOnly (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) :
    (stepUpdate D π a σ' chunks).IsAppendOnly (none : Option (DTag D)) := by
  classical
  dsimp only [stepUpdate]
  by_cases hr : ∃ r ∈ graphSources (stepVerts D π a σ' chunks) (nextH D π a σ' chunks),
      isRootVtx D π a σ' r
  · simp only [hr, ↓reduceDIte]
    set r := Classical.choose hr
    have hr_spec := Classical.choose_spec hr
    have hr_verts : r ∈ stepVerts D π a σ' chunks := (mem_graphSources.mp hr_spec.1).1
    have hpos : 0 < (stepVerts D π a σ' chunks).card := Finset.card_pos.mpr ⟨r, hr_verts⟩
    cases hr_eq : r with
    | inl ch =>
      rcases ch with ⟨st, en⟩
      cases st with
      | none =>
        have hne : pathOf (stepVerts D π a σ' chunks) (nextH D π a σ' chunks)
            (Sum.inl (none, en)) ≠ [] := pathFrom_ne_nil hpos _
        have hhd : (pathOf (stepVerts D π a σ' chunks) (nextH D π a σ' chunks)
            (Sum.inl (none, en))).head hne = Sum.inl (none, en) := pathFrom_head hpos _
        obtain ⟨v, tl, hp⟩ := List.exists_cons_of_ne_nil hne
        have hv : v = Sum.inl (none, en) := by rw [← hhd]; simp [hp]
        rw [hv] at hp
        exact ⟨tl.map (vtxToSym D π a σ'), by simp [hp, vtxToSym]⟩
      | some _ => exact ⟨_, rfl⟩
    | inr _ => exact ⟨_, rfl⟩
  · simp only [hr, ↓reduceDIte]
    exact ⟨[], rfl⟩

private theorem stepUpdate_isCopyless (D : OmegaDMSOT A B)
    (π : MSOType A (dmsotRank D) 0 0) (a : A) (σ' : MSOType A (dmsotRank D) 0 0)
    (chunks : Finset (DChunk D)) (hgd : StepGuard D π a σ' chunks) :
    (stepUpdate D π a σ' chunks).IsCopyless := by
  classical
  let verts := stepVerts D π a σ' chunks
  let nxt := nextH D π a σ' chunks
  let srcs := graphSources verts nxt
  have hsym_none : ∀ v ∈ verts, vtxToSym D π a σ' v = Sum.inl none →
      ∃ en, v = Sum.inl (none, en) := by
    intro v hv hsym
    cases v with
    | inl ch =>
      rcases ch with ⟨st, en⟩
      cases st with
      | none => exact ⟨en, rfl⟩
      | some _ => simp [vtxToSym] at hsym
    | inr c =>
      have hc : isActiveNew D π a σ' c := by
        simp only [verts, stepVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hv
        rcases hv with ⟨_, _, h⟩ | ⟨c', hc', heq⟩
        · cases h
        · cases heq; exact hc'
      simp [vtxToSym, hc] at hsym
  have hsym_some : ∀ v ∈ verts, ∀ g, vtxToSym D π a σ' v = Sum.inl (some g) →
      ∃ st, (some st, g) ∈ chunks ∧ v = Sum.inl (some st, g) := by
    intro v hv g hsym
    cases v with
    | inl ch =>
      rcases ch with ⟨st, en⟩
      cases st with
      | none => simp [vtxToSym] at hsym
      | some s =>
        simp only [vtxToSym, Sum.inl.injEq] at hsym
        have hen : en = g := Option.some.inj hsym
        subst hen
        have hmem : (some s, en) ∈ chunks := by
          simp only [verts, stepVerts, Finset.mem_union, Finset.mem_image] at hv
          rcases hv with ⟨ch', hch', heq⟩ | ⟨_, _, heq⟩
          · cases heq; exact hch'
          · cases heq
        exact ⟨s, hmem, rfl⟩
    | inr c =>
      have hc : isActiveNew D π a σ' c := by
        simp only [verts, stepVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hv
        rcases hv with ⟨_, _, h⟩ | ⟨c', hc', heq⟩
        · cases h
        · cases heq; exact hc'
      simp [vtxToSym, hc] at hsym
  have hsym_inj : ∀ v₁ ∈ verts, ∀ v₂ ∈ verts, ∀ x : Option (DTag D),
      vtxToSym D π a σ' v₁ = Sum.inl x → vtxToSym D π a σ' v₂ = Sum.inl x → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ x h1 h2
    cases x with
    | none =>
      obtain ⟨en₁, rfl⟩ := hsym_none v₁ hv₁ h1
      obtain ⟨en₂, rfl⟩ := hsym_none v₂ hv₂ h2
      exact hgd.root_vtx_uniq _ hv₁ _ hv₂ trivial trivial
    | some g =>
      obtain ⟨st₁, hm₁, rfl⟩ := hsym_some v₁ hv₁ g h1
      obtain ⟨st₂, hm₂, rfl⟩ := hsym_some v₂ hv₂ g h2
      exact congrArg Sum.inl (hgd.nonroot_ch_inj _ hm₁ _ hm₂ rfl rfl rfl)
  -- Trace every `Sum.inl x` occurrence in `stepUpdate y`.
  have htrace : ∀ (y : Option (DTag D)) (i : Fin (stepUpdate D π a σ' chunks y).length)
      (x : Option (DTag D)), (stepUpdate D π a σ' chunks y)[i] = Sum.inl x →
      (y = none ∧ x = none ∧ i.val = 0) ∨
      ∃ s ∈ srcs,
        (match y with
         | none => isRootVtx D π a σ' s
         | some g => ¬ isRootVtx D π a σ' s ∧ pathEndTag D π a σ' chunks s = g) ∧
        ∃ j : Fin (pathOf verts nxt s).length,
          vtxToSym D π a σ' (pathOf verts nxt s)[j] = Sum.inl x ∧
          (y = none → (∀ en, s ≠ Sum.inl (none, en)) → i.val = j.val + 1) ∧
          (y = none → (∃ en, s = Sum.inl (none, en)) → i.val = j.val) ∧
          (y.isSome → i.val = j.val) := by
    intro y i x hix
    have hix' : (stepUpdate D π a σ' chunks y)[i.val]'i.isLt = Sum.inl x := hix
    cases y with
    | none =>
      by_cases hr : ∃ r ∈ srcs, isRootVtx D π a σ' r
      · have hdef : stepUpdate D π a σ' chunks none =
            match Classical.choose hr with
            | Sum.inl (none, _) =>
                (pathOf verts nxt (Classical.choose hr)).map (vtxToSym D π a σ')
            | _ => Sum.inl none ::
                (pathOf verts nxt (Classical.choose hr)).map (vtxToSym D π a σ') := by
          dsimp only [stepUpdate]; split_ifs with h
          · rfl
          · exact absurd hr h
        have hr_spec := Classical.choose_spec hr
        generalize hr_val : Classical.choose hr = r at hdef hr_spec
        rcases hr_spec with ⟨hr_mem, hr_root⟩
        cases r with
        | inl ch =>
          rcases ch with ⟨st, en⟩
          cases st with
          | none =>
            have hdef' : stepUpdate D π a σ' chunks none =
                (pathOf verts nxt (Sum.inl (none, en))).map (vtxToSym D π a σ') := hdef
            have hlen : (stepUpdate D π a σ' chunks none).length =
                (pathOf verts nxt (Sum.inl (none, en))).length := by rw [hdef', List.length_map]
            have hi_lt : i.val < (pathOf verts nxt (Sum.inl (none, en))).length :=
              Nat.lt_of_lt_of_eq i.isLt hlen
            have hget : vtxToSym D π a σ' (pathOf verts nxt (Sum.inl (none, en)))[i.val] =
                Sum.inl x := by
              have h1 := List.getElem_of_eq hdef' i.isLt
              rw [hix', List.getElem_map] at h1; exact h1.symm
            exact Or.inr ⟨Sum.inl (none, en), hr_mem, hr_root, ⟨i.val, hi_lt⟩, hget,
              fun _ hne => absurd rfl (hne en), fun _ _ => rfl, (fun h => by cases h)⟩
          | some _ => exact hr_root.elim
        | inr c =>
          have hdef' : stepUpdate D π a σ' chunks none =
              Sum.inl none :: (pathOf verts nxt (Sum.inr c)).map (vtxToSym D π a σ') := hdef
          cases hi0 : i.val with
          | zero =>
            have h1 := List.getElem_of_eq hdef' i.isLt
            rw [hix'] at h1; simp only [hi0, List.getElem_cons_zero] at h1
            exact Or.inl ⟨rfl, Sum.inl.inj h1, rfl⟩
          | succ j =>
            have hlen : (stepUpdate D π a σ' chunks none).length =
                (pathOf verts nxt (Sum.inr c)).length + 1 := by
              rw [hdef', List.length_cons, List.length_map]
            have hi_lt' : i.val < (pathOf verts nxt (Sum.inr c)).length + 1 :=
              Nat.lt_of_lt_of_eq i.isLt hlen
            have hj_lt : j < (pathOf verts nxt (Sum.inr c)).length := by omega
            have hget : vtxToSym D π a σ' (pathOf verts nxt (Sum.inr c))[j] = Sum.inl x := by
              have h1 := List.getElem_of_eq hdef' i.isLt
              rw [hix'] at h1; simp only [hi0, List.getElem_cons_succ, List.getElem_map] at h1
              exact h1.symm
            exact Or.inr ⟨Sum.inr c, hr_mem, hr_root, ⟨j, hj_lt⟩, hget,
              fun _ _ => rfl, fun _ ⟨_, he⟩ => (by cases he), (fun h => by cases h)⟩
      · have hdef : stepUpdate D π a σ' chunks none = [Sum.inl none] := by
          dsimp only [stepUpdate]; split_ifs with h
          · exact absurd h hr
          · rfl
        have hi_lt' : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt (by rw [hdef]; rfl)
        have hi0 : i.val = 0 := by omega
        have h1 := List.getElem_of_eq hdef i.isLt
        rw [hix'] at h1; simp only [hi0, List.getElem_singleton] at h1
        exact Or.inl ⟨rfl, Sum.inl.inj h1, hi0⟩
    | some g =>
      by_cases hs : ∃ s ∈ srcs, ¬ isRootVtx D π a σ' s ∧ pathEndTag D π a σ' chunks s = g
      · have hdef : stepUpdate D π a σ' chunks (some g) =
            (pathOf verts nxt (Classical.choose hs)).map (vtxToSym D π a σ') := by
          dsimp only [stepUpdate]; split_ifs with h
          · rfl
          · exact absurd hs h
        have hs_spec := Classical.choose_spec hs
        generalize hs_val : Classical.choose hs = s at hdef hs_spec
        have hlen : (stepUpdate D π a σ' chunks (some g)).length = (pathOf verts nxt s).length := by
          rw [hdef, List.length_map]
        have hi_lt : i.val < (pathOf verts nxt s).length := Nat.lt_of_lt_of_eq i.isLt hlen
        have hget : vtxToSym D π a σ' (pathOf verts nxt s)[i.val] = Sum.inl x := by
          have h1 := List.getElem_of_eq hdef i.isLt
          rw [hix', List.getElem_map] at h1; exact h1.symm
        exact Or.inr ⟨s, hs_spec.1, hs_spec.2, ⟨i.val, hi_lt⟩, hget,
          (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩
      · exfalso
        have hdef : stepUpdate D π a σ' chunks (some g) = [] := by
          dsimp only [stepUpdate]; split_ifs with h
          · exact absurd h hs
          · rfl
        have hi_lt' : i.val < 0 := Nat.lt_of_lt_of_eq i.isLt (by rw [hdef]; rfl)
        omega
  have hroot_trace_zero : ∀ {s : DVtx D} (hs : s ∈ srcs)
      (j : Fin (pathOf verts nxt s).length),
      vtxToSym D π a σ' (pathOf verts nxt s)[j] = Sum.inl none →
      (∃ en, s = Sum.inl (none, en)) ∧ j.val = 0 := by
    intro s hs j hsym
    have hv : (pathOf verts nxt s)[j] ∈ verts :=
      hgd.valid.iterateNext_mem (mem_graphSources.mp hs).1 j.val _
        (pathFrom_getElem_eq verts.card s j.val j.isLt)
    obtain ⟨en, hv_eq⟩ := hsym_none _ hv hsym
    have hsrc_v : (pathOf verts nxt s)[j] ∈ srcs :=
      hgd.root_is_src _ hv (by rw [hv_eq]; trivial)
    have h1_path := pathFrom_getElem_eq verts.card s j.val j.isLt
    have h0_path : iterateNext nxt 0 (pathOf verts nxt s)[j] = some (pathOf verts nxt s)[j] := rfl
    obtain ⟨hs_eq, hj_0⟩ := hgd.valid.pathOf_disjoint hs hsrc_v h1_path h0_path
    exact ⟨⟨en, hs_eq.trans hv_eq⟩, hj_0⟩
  intro y₁ y₂ i₁ i₂ x h₁ h₂
  rcases htrace y₁ i₁ x h₁ with ⟨rfl, rfl, hi1⟩ | ⟨s₁, hs₁, hy₁, j₁, hsym₁, hc1a, hc1b, hc1c⟩
  · rcases htrace y₂ i₂ none h₂ with ⟨rfl, _, hi2⟩ | ⟨s₂, hs₂, hy₂, j₂, hsym₂, _, hc2b, _⟩
    · exact ⟨rfl, hi1.trans hi2.symm⟩
    · obtain ⟨⟨en, hs2_inl⟩, hj2_0⟩ := hroot_trace_zero hs₂ j₂ hsym₂
      cases y₂ with
      | none => exact ⟨rfl, by rw [hi1, hc2b rfl ⟨en, hs2_inl⟩, hj2_0]⟩
      | some _ => exact absurd (by rw [hs2_inl]; trivial : isRootVtx D π a σ' s₂) hy₂.1
  · rcases htrace y₂ i₂ x h₂ with ⟨rfl, rfl, hi2⟩ | ⟨s₂, hs₂, hy₂, j₂, hsym₂, hc2a, hc2b, hc2c⟩
    · obtain ⟨⟨en, hs1_inl⟩, hj1_0⟩ := hroot_trace_zero hs₁ j₁ hsym₁
      cases y₁ with
      | none => exact ⟨rfl, by rw [hc1b rfl ⟨en, hs1_inl⟩, hj1_0, hi2]⟩
      | some _ => exact absurd (by rw [hs1_inl]; trivial : isRootVtx D π a σ' s₁) hy₁.1
    · have hv1 : (pathOf verts nxt s₁)[j₁] ∈ verts :=
        hgd.valid.iterateNext_mem (mem_graphSources.mp hs₁).1 j₁.val _
          (pathFrom_getElem_eq verts.card s₁ j₁.val j₁.isLt)
      have hv2 : (pathOf verts nxt s₂)[j₂] ∈ verts :=
        hgd.valid.iterateNext_mem (mem_graphSources.mp hs₂).1 j₂.val _
          (pathFrom_getElem_eq verts.card s₂ j₂.val j₂.isLt)
      have hv_eq : (pathOf verts nxt s₁)[j₁] = (pathOf verts nxt s₂)[j₂] :=
        hsym_inj _ hv1 _ hv2 x hsym₁ hsym₂
      obtain ⟨hs_eq, hj_eq⟩ := hgd.valid.pathOf_getElem_inj hs₁ hs₂ j₁.isLt j₂.isLt hv_eq
      subst hs_eq
      cases y₁ with
      | none =>
        cases y₂ with
        | none =>
          by_cases hinl : ∃ en, s₁ = Sum.inl (none, en)
          · exact ⟨rfl, by rw [hc1b rfl hinl, hc2b rfl hinl, hj_eq]⟩
          · push Not at hinl
            exact ⟨rfl, by rw [hc1a rfl hinl, hc2a rfl hinl, hj_eq]⟩
        | some _ => exact absurd hy₁ hy₂.1
      | some g₁ =>
        cases y₂ with
        | none => exact absurd hy₂ hy₁.1
        | some g₂ =>
          have hg_eq : g₁ = g₂ := hy₁.2.symm.trans hy₂.2
          subst hg_eq
          exact ⟨rfl, by rw [hc1c rfl, hc2c rfl, hj_eq]⟩

/-! ### Loop Invariant and Step Simulation for Valid `(w, w') ∈ D.rel` -/

private noncomputable def chainTagAt (D : OmegaDMSOT A B) (w : ωSequence A)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0) (t j : ℕ) : DTag D :=
  ((e j).1.1, finType (w.take t) (dmsotRank D) ![(e j).1.2] Fin.elim0)

private noncomputable def chunkDescOf (D : OmegaDMSOT A B) (w : ωSequence A)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0) (t lo hi : ℕ) : DChunk D :=
  (if lo = 0 then none else some (chainTagAt D w e t lo), chainTagAt D w e t hi)

/-- Loop invariant linking `(chunks, val)` at step `t` to maximal intervals of `prefixIdxSet`. -/
private structure ChunkInv (D : OmegaDMSOT A B) (w : ωSequence A) (w' : ωSequence B)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0)
    (t : ℕ) (chunks : Finset (DChunk D)) (val : Valuation (Option (DTag D)) B) : Prop where
  mem_chunks : ∀ ch, ch ∈ chunks ↔
    ∃ lo hi, IsMaxInterval (prefixIdxSet D w e t) lo hi ∧ chunkDescOf D w e t lo hi = ch
  root_val : ∀ hi, IsMaxInterval (prefixIdxSet D w e t) 0 hi → val none = omegaSlice w' 0 hi
  no_root_val : 0 ∉ prefixIdxSet D w e t → val none = []
  nonroot_val : ∀ lo hi, IsMaxInterval (prefixIdxSet D w e t) lo hi → 0 < lo →
    val (some (chainTagAt D w e t hi)) = omegaSlice w' lo hi

private theorem chunkInv_zero (D : OmegaDMSOT A B) (w : ωSequence A) (w' : ωSequence B)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0) :
    ChunkInv D w w' e 0 ∅ Valuation.empty := by
  refine ⟨fun ch => ?_, fun hi hm => ?_, fun _ => rfl, fun lo hi hm _ => ?_⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]
    intro lo hi ⟨hm, _⟩
    have : lo ∈ prefixIdxSet D w e 0 := hm.mem lo le_rfl hm.le
    change (e lo).1.2 < 0 at this; omega
  · exfalso; have : 0 ∈ prefixIdxSet D w e 0 := hm.mem 0 le_rfl hm.le
    change (e 0).1.2 < 0 at this; omega
  · exfalso; have : lo ∈ prefixIdxSet D w e 0 := hm.mem lo le_rfl hm.le
    change (e lo).1.2 < 0 at this; omega

private theorem chunkInv_step (D : OmegaDMSOT A B) (w : ωSequence A) (w' : ωSequence B)
    (huniq : ∀ c t b₁ b₂, (D.node c b₁).Realize w ![t] Fin.elim0 →
      (D.node c b₂).Realize w ![t] Fin.elim0 → b₁ = b₂)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0)
    (hlab : ∀ j, (D.node (e j).1.1 (w' j)).Realize w ![(e j).1.2] Fin.elim0)
    (hedge : ∀ j₁ j₂, (D.edge (e j₁).1.1 (e j₂).1.1).Realize w
      ![(e j₁).1.2, (e j₂).1.2] Fin.elim0 ↔ j₂ = j₁ + 1)
    (t : ℕ) (chunks : Finset (DChunk D)) (val : Valuation (Option (DTag D)) B)
    (hInv : ChunkInv D w w' e t chunks val) :
    let π := finType (w.take t) (dmsotRank D) Fin.elim0 Fin.elim0
    let σ' := omegaType (w.drop (t + 1)) (dmsotRank D) Fin.elim0 Fin.elim0
    StepGuard D π (w t) σ' chunks ∧
    ChunkInv D w w' e (t + 1)
      (stepNextChunks D π (w t) σ' chunks) (val.apply (stepUpdate D π (w t) σ' chunks)) := by
  classical
  let q := dmsotRank D
  let π := finType (w.take t) q Fin.elim0 Fin.elim0
  let σ' := omegaType (w.drop (t + 1)) q Fin.elim0 Fin.elim0
  let a := w t
  let verts := stepVerts D π a σ' chunks
  let nxt := nextH D π a σ' chunks
  change StepGuard D π a σ' chunks ∧
    ChunkInv D w w' e (t + 1) (stepNextChunks D π a σ' chunks)
      (val.apply (stepUpdate D π a σ' chunks))
  -- Distinct right-maximal indices in `prefixIdxSet r` have distinct `chainTagAt r`.
  have htag_end_inj : ∀ (r j₁ j₂ : ℕ), j₁ ∈ prefixIdxSet D w e r → j₂ ∈ prefixIdxSet D w e r →
      j₁ + 1 ∉ prefixIdxSet D w e r → j₂ + 1 ∉ prefixIdxSet D w e r →
      chainTagAt D w e r j₁ = chainTagAt D w e r j₂ → j₁ = j₂ := by
    intro r j₁ j₂ h1 h2 hn1 hn2 hteq
    have hc : (e j₁).1.1 = (e j₂).1.1 := (Prod.mk.inj hteq).1
    have hty : finType (w.take r) q ![(e j₁).1.2] Fin.elim0 =
        finType (w.take r) q ![(e j₂).1.2] Fin.elim0 := (Prod.mk.inj hteq).2
    have hge : r ≤ (e (j₁ + 1)).1.2 := Nat.not_lt.mp hn1
    have hty2 : omegaType w q ![(e j₁).1.2, (e (j₁ + 1)).1.2] Fin.elim0 =
        omegaType w q ![(e j₂).1.2, (e (j₁ + 1)).1.2] Fin.elim0 := by
      rw [omegaType_old_and_future w q r _ _ h1 hge,
        omegaType_old_and_future w q r _ _ h2 hge, hty]
    have hedge1 : (D.edge (e j₁).1.1 (e (j₁ + 1)).1.1).Realize w
        ![(e j₁).1.2, (e (j₁ + 1)).1.2] Fin.elim0 := (hedge j₁ (j₁ + 1)).mpr rfl
    have hev1 := (eval_omegaType w (D.edge (e j₁).1.1 (e (j₁ + 1)).1.1)
      (dmsotRank_edge D _ _) ![(e j₁).1.2, (e (j₁ + 1)).1.2] Fin.elim0).mpr hedge1
    rw [hty2, hc] at hev1
    have hedge2 := (eval_omegaType w (D.edge (e j₂).1.1 (e (j₁ + 1)).1.1)
      (dmsotRank_edge D _ _) ![(e j₂).1.2, (e (j₁ + 1)).1.2] Fin.elim0).mp hev1
    have hsucc := (hedge j₂ (j₁ + 1)).mp hedge2
    omega
  have htau1 : tauNew1 D π a σ' = omegaType w q ![t] Fin.elim0 :=
    (omegaType_at_t w q t).symm
  have hactive_iff : ∀ c : Fin D.copyCount, isActiveNew D π a σ' c ↔
      (c, t) ∈ D.toNMSOT.ActiveNodes w Fin.elim0 := by
    intro c
    simp only [isActiveNew, htau1]
    exact exists_congr fun b => eval_omegaType w (D.node c b) (dmsotRank_node D c b) ![t] Fin.elim0
  have hroot_new_iff : ∀ c : Fin D.copyCount,
      (tauNew1 D π a σ').eval (D.toNMSOT.isRootFormula c) (dmsotRank_root D c) = true ↔
      ∃ h : (c, t) ∈ D.toNMSOT.ActiveNodes w Fin.elim0, e.symm ⟨(c, t), h⟩ = 0 := by
    intro c
    rw [htau1]
    have hev : (omegaType w q ![t] Fin.elim0).eval
        (D.toNMSOT.isRootFormula c : OmegaMSOFormula A 1 0) (dmsotRank_root D c) = true ↔
        (D.toNMSOT.isRootFormula c).Realize w ![t] Fin.elim0 :=
      eval_omegaType w (φ := (D.toNMSOT.isRootFormula c : OmegaMSOFormula A 1 0))
        (dmsotRank_root D c) ![t] Fin.elim0
    exact hev.trans ((realize_isRootFormula D.toNMSOT c w t Fin.elim0).trans ⟨fun ⟨hact, hno⟩ => by
      refine ⟨hact, ?_⟩
      by_contra hne0
      set j := e.symm ⟨(c, t), hact⟩
      have hj_eq : (e j).1 = (c, t) := congrArg Subtype.val (e.apply_symm_apply ⟨(c, t), hact⟩)
      have hpred := (hedge (j - 1) j).mpr (by omega)
      have hpred' : (D.edge (e (j - 1)).1.1 c).Realize w ![(e (j - 1)).1.2, t] Fin.elim0 := by
        simpa [hj_eq] using hpred
      exact hno (e (j - 1)).1.1 (e (j - 1)).1.2 (e (j - 1)).2 hpred',
      fun ⟨hact, heq0⟩ => ⟨hact, fun c' t' hact' hedge' => by
        set j' := e.symm ⟨(c', t'), hact'⟩
        have hj'_eq : (e j').1 = (c', t') :=
          congrArg Subtype.val (e.apply_symm_apply ⟨(c', t'), hact'⟩)
        have h0_eq : (e 0).1 = (c, t) := by
          rw [← heq0]; exact congrArg Subtype.val (e.apply_symm_apply ⟨(c, t), hact⟩)
        have hedge'' : (D.edge c' c).Realize w ![t', t] Fin.elim0 := hedge'
        have hed : (D.edge (e j').1.1 (e 0).1.1).Realize w ![(e j').1.2, (e 0).1.2] Fin.elim0 := by
          simpa [hj'_eq, h0_eq] using hedge''
        have := (hedge j' 0).mp hed; omega⟩⟩)
  have hch_uniq : ∀ ch lo₁ hi₁ lo₂ hi₂,
      IsMaxInterval (prefixIdxSet D w e t) lo₁ hi₁ → chunkDescOf D w e t lo₁ hi₁ = ch →
      IsMaxInterval (prefixIdxSet D w e t) lo₂ hi₂ → chunkDescOf D w e t lo₂ hi₂ = ch →
      lo₁ = lo₂ ∧ hi₁ = hi₂ := by
    intro ch lo₁ hi₁ lo₂ hi₂ hm₁ hd₁ hm₂ hd₂
    have hhi_tag : chainTagAt D w e t hi₁ = chainTagAt D w e t hi₂ :=
      congrArg Prod.snd (hd₁.trans hd₂.symm)
    have hhi_eq : hi₁ = hi₂ :=
      htag_end_inj t hi₁ hi₂ (hm₁.mem hi₁ hm₁.le le_rfl) (hm₂.mem hi₂ hm₂.le le_rfl)
        hm₁.right_max hm₂.right_max hhi_tag
    rcases hm₁.disjoint_or_eq hm₂ with h | h | h
    · exact h
    · exfalso; have := hm₂.le; omega
    · exfalso; have := hm₁.le; omega
  have hv_iv : ∀ v : DVtx D, v ∈ verts →
      ∃ lo hi : ℕ, lo ≤ hi ∧ (∀ k, lo ≤ k → k ≤ hi → k ∈ prefixIdxSet D w e (t + 1)) ∧
        match v with
        | Sum.inl ch => IsMaxInterval (prefixIdxSet D w e t) lo hi ∧
            chunkDescOf D w e t lo hi = ch
        | Sum.inr c => lo = hi ∧ ∃ h : (c, t) ∈ D.toNMSOT.ActiveNodes w Fin.elim0,
            e lo = ⟨(c, t), h⟩ := by
    intro v hv
    simp only [verts, stepVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv
    rcases hv with ⟨ch, hch, rfl⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨lo, hi, hm, hd⟩ := (hInv.mem_chunks ch).mp hch
      exact ⟨lo, hi, hm.le, fun k h1 h2 => Nat.lt_succ_of_lt (hm.mem k h1 h2), hm, hd⟩
    · have hact := (hactive_iff c).mp hc
      let j := e.symm ⟨(c, t), hact⟩
      have hj : e j = ⟨(c, t), hact⟩ := e.apply_symm_apply _
      refine ⟨j, j, le_rfl, fun k h1 h2 => ?_, rfl, hact, hj⟩
      have hkj : k = j := by omega
      subst hkj
      change (e j).1.2 < t + 1
      rw [hj]; dsimp only; omega
  let loOf (v : DVtx D) : ℕ := if h : v ∈ verts then Classical.choose (hv_iv v h) else 0
  let hiOf (v : DVtx D) : ℕ :=
    if h : v ∈ verts then Classical.choose (Classical.choose_spec (hv_iv v h)) else 0
  have hiv_le : ∀ v ∈ verts, loOf v ≤ hiOf v := by
    intro v hv; simp only [loOf, hiOf, hv, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hv_iv v hv))).1
  have hiv_mem : ∀ v ∈ verts, ∀ k, loOf v ≤ k → k ≤ hiOf v → k ∈ prefixIdxSet D w e (t + 1) := by
    intro v hv; simp only [loOf, hiOf, hv, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hv_iv v hv))).2.1
  have hiv_inl : ∀ ch, Sum.inl ch ∈ verts →
      IsMaxInterval (prefixIdxSet D w e t) (loOf (Sum.inl ch)) (hiOf (Sum.inl ch)) ∧
      chunkDescOf D w e t (loOf (Sum.inl ch)) (hiOf (Sum.inl ch)) = ch := by
    intro ch hv; simp only [loOf, hiOf, hv, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hv_iv (Sum.inl ch) hv))).2.2
  have hiv_inr : ∀ c, Sum.inr c ∈ verts →
      loOf (Sum.inr c) = hiOf (Sum.inr c) ∧
      ∃ h : (c, t) ∈ D.toNMSOT.ActiveNodes w Fin.elim0,
        e (loOf (Sum.inr c)) = ⟨(c, t), h⟩ := by
    intro c hv; simp only [loOf, hiOf, hv, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hv_iv (Sum.inr c) hv))).2.2
  have hiv_disj : ∀ u ∈ verts, ∀ v ∈ verts, ∀ k,
      loOf u ≤ k → k ≤ hiOf u → loOf v ≤ k → k ≤ hiOf v → u = v := by
    intro u hu v hv k hu1 hu2 hv1 hv2
    cases u with
    | inl ch₁ =>
      obtain ⟨hm₁, hd₁⟩ := hiv_inl ch₁ hu
      have hk_old : k ∈ prefixIdxSet D w e t := hm₁.mem k hu1 hu2
      cases v with
      | inl ch₂ =>
        obtain ⟨hm₂, hd₂⟩ := hiv_inl ch₂ hv
        rcases hm₁.disjoint_or_eq hm₂ with ⟨hlo, hhi⟩ | hlt | hgt
        · exact congrArg Sum.inl (hd₁.symm.trans (by rw [hlo, hhi]; exact hd₂))
        · omega
        · omega
      | inr c₂ =>
        obtain ⟨heq₂, _, he₂⟩ := hiv_inr c₂ hv
        have hk_eq : k = loOf (Sum.inr c₂) := by omega
        subst hk_eq
        change (e (loOf (Sum.inr c₂))).1.2 < t at hk_old
        rw [he₂] at hk_old; dsimp only at hk_old; omega
    | inr c₁ =>
      obtain ⟨heq₁, _, he₁⟩ := hiv_inr c₁ hu
      have hk_eq₁ : k = loOf (Sum.inr c₁) := by omega
      cases v with
      | inl ch₂ =>
        obtain ⟨hm₂, _⟩ := hiv_inl ch₂ hv
        have hk_old : k ∈ prefixIdxSet D w e t := hm₂.mem k hv1 hv2
        rw [hk_eq₁] at hk_old
        change (e (loOf (Sum.inr c₁))).1.2 < t at hk_old
        rw [he₁] at hk_old; dsimp only at hk_old; omega
      | inr c₂ =>
        obtain ⟨heq₂, _, he₂⟩ := hiv_inr c₂ hv
        have hlo_eq : loOf (Sum.inr c₁) = loOf (Sum.inr c₂) := by omega
        rw [hlo_eq] at he₁
        have hpair : (c₁, t) = (c₂, t) := congrArg Subtype.val (he₁.symm.trans he₂)
        exact congrArg Sum.inr (congrArg Prod.fst hpair)
  have hiv_cover : ∀ k ∈ prefixIdxSet D w e (t + 1), ∃ v ∈ verts, loOf v ≤ k ∧ k ≤ hiOf v := by
    intro k hk
    change (e k).1.2 < t + 1 at hk
    by_cases hlt : (e k).1.2 < t
    · obtain ⟨lo, hi, hm, h1, h2⟩ := exists_maxInterval_of_mem (prefixIdxSet_finite D w e t) hlt
      let ch := chunkDescOf D w e t lo hi
      have hch : ch ∈ chunks := (hInv.mem_chunks ch).mpr ⟨lo, hi, hm, rfl⟩
      have hv : Sum.inl ch ∈ verts := by simp [verts, stepVerts, hch]
      obtain ⟨hm', hd'⟩ := hiv_inl ch hv
      obtain ⟨hlo, hhi⟩ := hch_uniq ch _ _ lo hi hm' hd' hm rfl
      exact ⟨Sum.inl ch, hv, by omega, by omega⟩
    · have heqt : (e k).1.2 = t := by omega
      let c : Fin D.copyCount := (e k).1.1
      have hact : (c, t) ∈ D.toNMSOT.ActiveNodes w Fin.elim0 := by
        have := (e k).2; rwa [← heqt]
      have hv : Sum.inr c ∈ verts := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨c, by simp [(hactive_iff c).mpr hact], rfl⟩)
      obtain ⟨heq, _, he_c⟩ := hiv_inr c hv
      have hk_eq : loOf (Sum.inr c) = k := e.injective (Subtype.ext (by
        rw [he_c]; exact Prod.ext rfl heqt.symm))
      exact ⟨Sum.inr c, hv, by omega, by omega⟩
  have hedgeH_iff : ∀ u ∈ verts, ∀ v ∈ verts,
      edgeH D π a σ' u v ↔ hiOf u + 1 = loOf v := by
    intro u hu v hv
    cases u with
    | inl ch₁ =>
      obtain ⟨hm₁, hd₁⟩ := hiv_inl ch₁ hu
      cases v with
      | inl ch₂ =>
        obtain ⟨hm₂, _⟩ := hiv_inl ch₂ hv
        simp only [edgeH, false_iff]
        intro heq
        exact hm₁.right_max (heq ▸ hm₂.mem (loOf (Sum.inl ch₂)) le_rfl hm₂.le)
      | inr c₂ =>
        obtain ⟨_, _, he₂⟩ := hiv_inr c₂ hv
        let j1 := hiOf (Sum.inl ch₁)
        let j2 := loOf (Sum.inr c₂)
        have hhi_old : j1 ∈ prefixIdxSet D w e t := hm₁.mem j1 hm₁.le le_rfl
        rcases ch₁ with ⟨st₁, ⟨c₁, τ₁⟩⟩
        have htag1 : chainTagAt D w e t j1 = (c₁, τ₁) := congrArg Prod.snd hd₁
        have hc1 : (e j1).1.1 = c₁ := (Prod.mk.inj htag1).1
        have hτ1 : finType (w.take t) q ![(e j1).1.2] Fin.elim0 = τ₁ := (Prod.mk.inj htag1).2
        have hcomp : compType τ₁ (compType (finType [a] q ![0] Fin.elim0) σ') =
            omegaType w q ![(e j1).1.2, t] Fin.elim0 := by
          rw [← hτ1]; exact (omegaType_old_and_t w q t (e j1).1.2 hhi_old).symm
        dsimp only [edgeH]
        rw [hcomp, eval_omegaType]
        have hswap := hedge j1 j2
        change (D.edge (e j1).1.1 (e j2).1.1).Realize w ![(e j1).1.2, (e j2).1.2] Fin.elim0 ↔
          j2 = j1 + 1 at hswap
        have he2_1 : (e j2).1.1 = c₂ := congrArg (fun x => x.1.1) he₂
        have he2_2 : (e j2).1.2 = t := congrArg (fun x => x.1.2) he₂
        rw [hc1, he2_1, he2_2] at hswap
        exact hswap.trans eq_comm
    | inr c₁ =>
      obtain ⟨heq₁, _, he₁⟩ := hiv_inr c₁ hu
      let j1 := loOf (Sum.inr c₁)
      have he1_1 : (e j1).1.1 = c₁ := congrArg (fun x => x.1.1) he₁
      have he1_2 : (e j1).1.2 = t := congrArg (fun x => x.1.2) he₁
      cases v with
      | inl ch₂ =>
        obtain ⟨hm₂, hd₂⟩ := hiv_inl ch₂ hv
        let j2 := loOf (Sum.inl ch₂)
        rcases ch₂ with ⟨st₂, en₂⟩
        cases st₂ with
        | none =>
          have hlo0 : j2 = 0 := by
            have h1 : (if j2 = 0 then none else some (chainTagAt D w e t j2)) = none :=
              congrArg Prod.fst hd₂
            by_contra hne; simp [hne] at h1
          simp only [edgeH, false_iff]
          change hiOf (Sum.inr c₁) + 1 ≠ j2; omega
        | some g₂ =>
          rcases g₂ with ⟨c₂, τ₂⟩
          have h1 : (if j2 = 0 then none else some (chainTagAt D w e t j2)) = some (c₂, τ₂) :=
            congrArg Prod.fst hd₂
          have hlo_pos : j2 ≠ 0 := by intro h0; simp [h0] at h1
          have htag2 : chainTagAt D w e t j2 = (c₂, τ₂) := by
            simp only [hlo_pos, ↓reduceIte, Option.some.injEq] at h1; exact h1
          have hc2 : (e j2).1.1 = c₂ := (Prod.mk.inj htag2).1
          have hτ2 : finType (w.take t) q ![(e j2).1.2] Fin.elim0 = τ₂ := (Prod.mk.inj htag2).2
          have hlo_old : j2 ∈ prefixIdxSet D w e t := hm₂.mem j2 le_rfl hm₂.le
          have hcomp : (compType τ₂ (compType (finType [a] q ![0] Fin.elim0) σ')).mapFO ![1, 0] =
              omegaType w q ![t, (e j2).1.2] Fin.elim0 := by
            rw [← hτ2, ← omegaType_old_and_t w q t (e j2).1.2 hlo_old, omegaType_mapFO]
            congr 1; ext i; fin_cases i <;> rfl
          dsimp only [edgeH]
          rw [hcomp, eval_omegaType]
          have hswap := hedge j1 j2
          rw [he1_1, he1_2, hc2] at hswap
          change (D.edge c₁ c₂).Realize w ![t, (e j2).1.2] Fin.elim0 ↔ hiOf (Sum.inr c₁) + 1 = j2
          rw [← heq₁]
          exact hswap.trans eq_comm
      | inr c₂ =>
        obtain ⟨_, _, he₂⟩ := hiv_inr c₂ hv
        let j2 := loOf (Sum.inr c₂)
        have he2_1 : (e j2).1.1 = c₂ := congrArg (fun x => x.1.1) he₂
        have he2_2 : (e j2).1.2 = t := congrArg (fun x => x.1.2) he₂
        have hcomp : (tauNew1 D π a σ').mapFO ![0, 0] = omegaType w q ![t, t] Fin.elim0 := by
          rw [htau1, omegaType_mapFO]; congr 1; ext i; fin_cases i <;> rfl
        dsimp only [edgeH]
        rw [hcomp, eval_omegaType]
        have hswap := hedge j1 j2
        rw [he1_1, he1_2, he2_1, he2_2] at hswap
        change (D.edge c₁ c₂).Realize w ![t, t] Fin.elim0 ↔ hiOf (Sum.inr c₁) + 1 = j2
        rw [← heq₁]
        exact hswap.trans eq_comm
  have hout_le1 : ∀ u ∈ verts, (verts.filter fun v => edgeH D π a σ' u v).card ≤ 1 := by
    intro u hu
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rw [Finset.mem_filter] at hv₁ hv₂
    have h1 := (hedgeH_iff u hu v₁ hv₁.1).mp hv₁.2
    have h2 := (hedgeH_iff u hu v₂ hv₂.1).mp hv₂.2
    exact hiv_disj v₁ hv₁.1 v₂ hv₂.1 (hiOf u + 1) (by omega)
      (by have := hiv_le v₁ hv₁.1; omega) (by omega) (by have := hiv_le v₂ hv₂.1; omega)
  have hnxt_iff : ∀ u ∈ verts, ∀ v, nxt u = some v ↔ v ∈ verts ∧ hiOf u + 1 = loOf v := by
    intro u hu v
    let out := verts.filter fun w' => edgeH D π a σ' u w'
    have hdef : nxt u = if h : out.card = 1 then
        some (Classical.choose (Finset.card_pos.mp (by omega : 0 < out.card))) else none := rfl
    rw [hdef]
    constructor
    · intro h
      by_cases hc : out.card = 1
      · simp only [hc, ↓reduceDIte, Option.some.injEq] at h
        have hmem : Classical.choose (Finset.card_pos.mp (by omega : 0 < out.card)) ∈ out :=
          Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < out.card))
        rw [h, Finset.mem_filter] at hmem
        exact ⟨hmem.1, (hedgeH_iff u hu v hmem.1).mp hmem.2⟩
      · simp only [hc, ↓reduceDIte, reduceCtorEq] at h
    · rintro ⟨hv, hsucc⟩
      have hv_out : v ∈ out := Finset.mem_filter.mpr ⟨hv, (hedgeH_iff u hu v hv).mpr hsucc⟩
      have hpos : 0 < out.card := Finset.card_pos.mpr ⟨v, hv_out⟩
      have hle1 : out.card ≤ 1 := hout_le1 u hu
      have hc : out.card = 1 := by omega
      simp only [hc, ↓reduceDIte, Option.some.injEq]
      have hch : Classical.choose (Finset.card_pos.mp (by omega : 0 < out.card)) ∈ out :=
        Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < out.card))
      exact Finset.card_le_one.mp hle1 _ hch _ hv_out
  have hnxt_none_iff : ∀ u ∈ verts, nxt u = none ↔ hiOf u + 1 ∉ prefixIdxSet D w e (t + 1) := by
    intro u hu
    constructor
    · intro hnone hmem
      obtain ⟨v, hv, h1, h2⟩ := hiv_cover (hiOf u + 1) hmem
      have hlo_eq : loOf v = hiOf u + 1 := by
        by_contra hne
        have hlt : loOf v ≤ hiOf u := by omega
        have huv := hiv_disj u hu v hv (hiOf u) (hiv_le u hu) le_rfl hlt (by omega)
        subst huv; omega
      have hsome := (hnxt_iff u hu v).mpr ⟨hv, hlo_eq.symm⟩
      rw [hnone] at hsome; cases hsome
    · intro hnot
      cases h : nxt u with
      | none => rfl
      | some v =>
        obtain ⟨hv, hsucc⟩ := (hnxt_iff u hu v).mp h
        exact absurd (hsucc ▸ hiv_mem v hv (loOf v) le_rfl (hiv_le v hv)) hnot
  have hg : IsValidGraph verts nxt := by
    refine ⟨fun v hv w' hw' => ((hnxt_iff v hv w').mp hw').1,
      fun v₁ hv₁ v₂ hv₂ w' h1 h2 => ?_,
      fun v hv k hk hcyc => ?_⟩
    · have hs1 := ((hnxt_iff v₁ hv₁ w').mp h1).2
      have hs2 := ((hnxt_iff v₂ hv₂ w').mp h2).2
      have hhi : hiOf v₁ = hiOf v₂ := by omega
      exact hiv_disj v₁ hv₁ v₂ hv₂ (hiOf v₁) (hiv_le v₁ hv₁) le_rfl
        (hhi ▸ hiv_le v₂ hv₂) (by omega)
    · have hinc : ∀ m : ℕ, 1 ≤ m → ∀ u ∈ verts, ∀ z,
          iterateNext nxt m u = some z → hiOf u < hiOf z := by
        intro m
        induction m with
        | zero => intro h0; omega
        | succ m ih =>
          intro _ u hu z hz
          rw [iterateNext_succ_left] at hz
          cases h1 : nxt u with
          | none => simp [h1] at hz
          | some w' =>
            simp only [h1, Option.bind_some] at hz
            obtain ⟨hw', hsucc⟩ := (hnxt_iff u hu w').mp h1
            have hlt1 : hiOf u < hiOf w' := by have := hiv_le w' hw'; omega
            cases m with
            | zero =>
              simp only [iterateNext_zero, Option.some.injEq] at hz
              exact hz ▸ hlt1
            | succ m' => exact lt_trans hlt1 (ih (Nat.succ_pos _) w' hw' z hz)
      exact lt_irrefl (hiOf v) (hinc k hk v hv v hcyc)
  have hroot_iff : ∀ v ∈ verts, isRootVtx D π a σ' v ↔ loOf v = 0 := by
    intro v hv
    cases v with
    | inl ch =>
      obtain ⟨_, hd⟩ := hiv_inl ch hv
      rcases ch with ⟨st, en⟩
      cases st with
      | none =>
        simp only [isRootVtx, true_iff]
        have h1 := congrArg Prod.fst hd
        dsimp only [chunkDescOf] at h1
        by_contra hne; simp [hne] at h1
      | some _ =>
        simp only [isRootVtx, false_iff]
        have h1 := congrArg Prod.fst hd
        dsimp only [chunkDescOf] at h1
        intro h0; simp [h0] at h1
    | inr c =>
      obtain ⟨_, hact, he_c⟩ := hiv_inr c hv
      dsimp only [isRootVtx]
      rw [hroot_new_iff c]
      constructor
      · rintro ⟨_, h0⟩
        have : e (loOf (Sum.inr c)) = e 0 := by
          rw [he_c, ← h0]; exact (e.apply_symm_apply _).symm
        exact e.injective this
      · intro h0
        refine ⟨hact, ?_⟩
        rw [← h0, ← he_c, e.symm_apply_apply]
  have hsrc_iff : ∀ s, s ∈ graphSources verts nxt ↔
      s ∈ verts ∧ (loOf s = 0 ∨ loOf s - 1 ∉ prefixIdxSet D w e (t + 1)) := by
    intro s
    rw [mem_graphSources]
    refine and_congr_right fun hs => ?_
    constructor
    · intro hno
      by_cases h0 : loOf s = 0
      · exact Or.inl h0
      · right; intro hmem
        obtain ⟨u, hu, h1, h2⟩ := hiv_cover (loOf s - 1) hmem
        have hhi_eq : hiOf u = loOf s - 1 := by
          by_contra hne
          have hge : loOf s ≤ hiOf u := by omega
          have hus := hiv_disj u hu s hs (loOf s) (by omega) hge le_rfl (hiv_le s hs)
          subst hus; omega
        exact hno u hu ((hnxt_iff u hu s).mpr ⟨hs, by omega⟩)
    · rintro (h0 | hnot) u hu hnxt_u
      · have := ((hnxt_iff u hu s).mp hnxt_u).2; omega
      · have hsucc := ((hnxt_iff u hu s).mp hnxt_u).2
        have hmem : hiOf u ∈ prefixIdxSet D w e (t + 1) :=
          hiv_mem u hu (hiOf u) (hiv_le u hu) le_rfl
        have heq : loOf s - 1 = hiOf u := by omega
        exact hnot (heq ▸ hmem)
  have hupd_start : ∀ s ∈ verts,
      updatedStartTag D π a σ' s =
        if loOf s = 0 then none else some (chainTagAt D w e (t + 1) (loOf s)) := by
    intro s hs
    cases s with
    | inl ch =>
      obtain ⟨hm, hd⟩ := hiv_inl ch hs
      rcases ch with ⟨st, en⟩
      cases st with
      | none =>
        have h0 := (hroot_iff (Sum.inl (none, en)) hs).mp trivial
        simp [updatedStartTag, h0]
      | some st' =>
        let j := loOf (Sum.inl (some st', en))
        have hne0 : j ≠ 0 := fun h0 => (hroot_iff (Sum.inl (some st', en)) hs).mpr h0
        have hst_eq : chainTagAt D w e t j = st' := by
          have h1 : (if j = 0 then none else some (chainTagAt D w e t j)) = some st' :=
            congrArg Prod.fst hd
          simp only [hne0, ↓reduceIte, Option.some.injEq] at h1; exact h1
        have hlo_old : j ∈ prefixIdxSet D w e t := hm.mem j le_rfl hm.le
        change some (advanceTag D a st') = if j = 0 then none else some (chainTagAt D w e (t + 1) j)
        simp only [hne0, ↓reduceIte, Option.some.injEq]
        rw [← hst_eq]
        exact Prod.ext rfl (finType_take_succ_old w q t _ hlo_old).symm
    | inr c =>
      obtain ⟨_, _, he_c⟩ := hiv_inr c hs
      let j := loOf (Sum.inr c)
      have hr_iff := hroot_iff (Sum.inr c) hs
      dsimp only [isRootVtx] at hr_iff
      change (if (tauNew1 D π a σ').eval (D.toNMSOT.isRootFormula c) (dmsotRank_root D c) = true
        then none else some (newTag D π a c)) =
        if j = 0 then none else some (chainTagAt D w e (t + 1) j)
      by_cases h0 : j = 0
      · simp [hr_iff.mpr h0, h0]
      · have hnr : ¬ (tauNew1 D π a σ').eval (D.toNMSOT.isRootFormula c) (dmsotRank_root D c) =
            true := fun h => h0 (hr_iff.mp h)
        simp only [hnr, h0, ↓reduceIte]
        have hc_eq : (e j).1.1 = c := congrArg (fun x => x.1.1) he_c
        have ht_eq : (e j).1.2 = t := congrArg (fun x => x.1.2) he_c
        exact congrArg some (Prod.ext hc_eq.symm (by
          change compType π (finType [a] q ![0] Fin.elim0) =
            finType (w.take (t + 1)) q ![(e j).1.2] Fin.elim0
          rw [ht_eq]; exact (finType_take_succ_new w q t).symm))
  have hupd_end : ∀ z ∈ verts, updatedEndTag D π a z = chainTagAt D w e (t + 1) (hiOf z) := by
    intro z hz
    cases z with
    | inl ch =>
      obtain ⟨hm, hd⟩ := hiv_inl ch hz
      let j := hiOf (Sum.inl ch)
      have hen_eq : chainTagAt D w e t j = ch.2 := congrArg Prod.snd hd
      have hhi_old : j ∈ prefixIdxSet D w e t := hm.mem j hm.le le_rfl
      change advanceTag D a ch.2 = chainTagAt D w e (t + 1) j
      rw [← hen_eq]
      exact Prod.ext rfl (finType_take_succ_old w q t _ hhi_old).symm
    | inr c =>
      obtain ⟨heq, _, he_c⟩ := hiv_inr c hz
      have hc_eq : (e (hiOf (Sum.inr c))).1.1 = c := by
        rw [← heq]; exact congrArg (fun x => x.1.1) he_c
      have ht_eq : (e (hiOf (Sum.inr c))).1.2 = t := by
        rw [← heq]; exact congrArg (fun x => x.1.2) he_c
      change newTag D π a c = chainTagAt D w e (t + 1) (hiOf (Sum.inr c))
      dsimp only [newTag, chainTagAt]
      refine Prod.ext hc_eq.symm ?_
      rw [ht_eq]; exact (finType_take_succ_new w q t).symm
  have hpath_props : ∀ s ∈ graphSources verts nxt,
      ∃ z ∈ verts,
        (pathOf verts nxt s).getLast? = some z ∧
        IsMaxInterval (prefixIdxSet D w e (t + 1)) (loOf s) (hiOf z) ∧
        val.evalWord ((pathOf verts nxt s).map (vtxToSym D π a σ')) =
          omegaSlice w' (loOf s) (hiOf z) := by
    intro s hs
    obtain ⟨hs_v, hs_lmax⟩ := (hsrc_iff s).mp hs
    have hpos : 0 < verts.card := Finset.card_pos.mpr ⟨s, hs_v⟩
    have hne : pathOf verts nxt s ≠ [] := pathFrom_ne_nil hpos s
    let z := (pathOf verts nxt s).getLast hne
    have hz_last : (pathOf verts nxt s).getLast? = some z := List.getLast?_eq_some_getLast hne
    have hz_mem : z ∈ pathOf verts nxt s := List.getLast_mem hne
    have hnone_card := hg.iterateNext_card_eq_none hs_v
    obtain ⟨kz, hkz⟩ := (mem_pathFrom_iff verts.card s hnone_card z).mp hz_mem
    have hz_v : z ∈ verts := hg.iterateNext_mem hs_v kz z hkz
    have hz_nxt : nxt z = none := pathFrom_getLast_next verts.card s hpos hnone_card
    have hz_rmax : hiOf z + 1 ∉ prefixIdxSet D w e (t + 1) := (hnxt_none_iff z hz_v).mp hz_nxt
    have hval_vtx : ∀ v ∈ verts, val.evalWord [vtxToSym D π a σ' v] =
        omegaSlice w' (loOf v) (hiOf v) := by
      intro v hv
      cases v with
      | inl ch =>
        obtain ⟨hm, hd⟩ := hiv_inl ch hv
        rcases ch with ⟨st, en⟩
        cases st with
        | none =>
          have h0 := (hroot_iff (Sum.inl (none, en)) hv).mp trivial
          rw [h0] at hm ⊢
          simp [vtxToSym, hInv.root_val _ hm]
        | some st' =>
          have hpos_lo : 0 < loOf (Sum.inl (some st', en)) := by
            have hne0 : loOf (Sum.inl (some st', en)) ≠ 0 :=
              fun h0 => (hroot_iff (Sum.inl (some st', en)) hv).mpr h0
            omega
          have hen_eq : chainTagAt D w e t (hiOf (Sum.inl (some st', en))) = en :=
            congrArg Prod.snd hd
          have hval_e := hInv.nonroot_val _ _ hm hpos_lo
          rw [hen_eq] at hval_e
          simp [vtxToSym, hval_e]
      | inr c =>
        obtain ⟨heq, hact, he_c⟩ := hiv_inr c hv
        have hc_act : isActiveNew D π a σ' c := (hactive_iff c).mpr hact
        let b0 := newLabel D π a σ' c hc_act
        have hnl : (tauNew1 D π a σ').eval (D.node c b0) (dmsotRank_node D c b0) = true :=
          Classical.choose_spec hc_act
        rw [htau1, eval_omegaType] at hnl
        have hlab_j := hlab (loOf (Sum.inr c))
        rw [he_c] at hlab_j
        have hbeq : b0 = w' (loOf (Sum.inr c)) := huniq c t _ _ hnl hlab_j
        change val.evalWord [if h : isActiveNew D π a σ' c then Sum.inr (newLabel D π a σ' c h)
          else Sum.inl none] = omegaSlice w' (loOf (Sum.inr c)) (hiOf (Sum.inr c))
        simp only [hc_act, ↓reduceDIte, Valuation.evalWord_cons_inr, Valuation.evalWord_nil]
        change [b0] = _
        rw [hbeq, ← heq, omegaSlice_single]
    have hchain_aux : ∀ (L : List (DVtx D)) (hL : L ≠ []),
        (∀ v ∈ L, v ∈ verts) →
        (∀ k (hk : k + 1 < L.length), hiOf (L[k]'(by omega)) + 1 = loOf (L[k + 1]'hk)) →
        loOf (L.head hL) ≤ hiOf (L.getLast hL) ∧
        (∀ k, loOf (L.head hL) ≤ k → k ≤ hiOf (L.getLast hL) → k ∈ prefixIdxSet D w e (t + 1)) ∧
        val.evalWord (L.map (vtxToSym D π a σ')) =
          omegaSlice w' (loOf (L.head hL)) (hiOf (L.getLast hL)) := by
      intro L
      induction L with
      | nil => intro hL; exact absurd rfl hL
      | cons v tl ih =>
        intro _ hmem hcon
        have hv : v ∈ verts := hmem v (List.mem_cons_self ..)
        cases tl with
        | nil =>
          refine ⟨hiv_le v hv, hiv_mem v hv, ?_⟩
          simpa using hval_vtx v hv
        | cons v' tl' =>
          have htl_ne : v' :: tl' ≠ [] := List.cons_ne_nil _ _
          have hcon0 : hiOf v + 1 = loOf v' := hcon 0 (by simp)
          have hcon' : ∀ k (hk : k + 1 < (v' :: tl').length),
              hiOf ((v' :: tl')[k]'(by omega)) + 1 = loOf ((v' :: tl')[k + 1]'hk) :=
            fun k hk => hcon (k + 1) (by simpa using hk)
          obtain ⟨ih_le, ih_mem, ih_val⟩ := ih htl_ne
            (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) hcon'
          simp only [List.head_cons, List.getLast_cons htl_ne] at ih_le ih_mem ih_val ⊢
          have hv_le := hiv_le v hv
          refine ⟨by omega, fun k h1 h2 => ?_, ?_⟩
          · by_cases hkv : k ≤ hiOf v
            · exact hiv_mem v hv k h1 hkv
            · exact ih_mem k (by omega) h2
          · rw [List.map_cons, show vtxToSym D π a σ' v :: (v' :: tl').map (vtxToSym D π a σ') =
                [vtxToSym D π a σ' v] ++ (v' :: tl').map (vtxToSym D π a σ') from rfl,
              Valuation.evalWord_append, hval_vtx v hv, ih_val, ← hcon0]
            exact omegaSlice_append w' hv_le (by omega)
    have hp_mem : ∀ v ∈ pathOf verts nxt s, v ∈ verts := fun v hv => by
      obtain ⟨k, hk⟩ := (mem_pathFrom_iff verts.card s hnone_card v).mp hv
      exact hg.iterateNext_mem hs_v k v hk
    have hp_con : ∀ k (hk : k + 1 < (pathOf verts nxt s).length),
        hiOf ((pathOf verts nxt s)[k]'(by omega)) + 1 = loOf ((pathOf verts nxt s)[k + 1]'hk) :=
      fun k hk => by
        have hn := pathFrom_next_succ verts.card s k hk
        have hu_v := hp_mem _ (List.getElem_mem (by omega : k < (pathOf verts nxt s).length))
        exact ((hnxt_iff _ hu_v _).mp hn).2
    obtain ⟨h_le, h_mem, h_val⟩ := hchain_aux (pathOf verts nxt s) hne hp_mem hp_con
    have hhd : (pathOf verts nxt s).head hne = s := pathFrom_head hpos s
    rw [hhd] at h_le h_mem h_val
    exact ⟨z, hz_v, hz_last, ⟨h_le, h_mem, hs_lmax, hz_rmax⟩, h_val⟩
  have hgd : StepGuard D π a σ' chunks := by
    refine ⟨hout_le1, hg, ?_, ?_, ?_, ?_⟩
    · intro ch₁ h1 ch₂ h2 _ _ hen
      obtain ⟨lo₁, hi₁, hm₁, hd₁⟩ := (hInv.mem_chunks ch₁).mp h1
      obtain ⟨lo₂, hi₂, hm₂, hd₂⟩ := (hInv.mem_chunks ch₂).mp h2
      have htag : chainTagAt D w e t hi₁ = chainTagAt D w e t hi₂ :=
        (congrArg Prod.snd hd₁).trans (hen.trans (congrArg Prod.snd hd₂).symm)
      have hhi := htag_end_inj t hi₁ hi₂ (hm₁.mem hi₁ hm₁.le le_rfl) (hm₂.mem hi₂ hm₂.le le_rfl)
        hm₁.right_max hm₂.right_max htag
      rcases hm₁.disjoint_or_eq hm₂ with ⟨hlo, _⟩ | hlt | hgt
      · exact hd₁.symm.trans (by rw [hlo, hhi]; exact hd₂)
      · have := hm₂.le; omega
      · have := hm₁.le; omega
    · intro v₁ hv₁ v₂ hv₂ hr1 hr2
      have h01 := (hroot_iff v₁ hv₁).mp hr1
      have h02 := (hroot_iff v₂ hv₂).mp hr2
      exact hiv_disj v₁ hv₁ v₂ hv₂ 0 (by omega) (by have := hiv_le v₁ hv₁; omega)
        (by omega) (by have := hiv_le v₂ hv₂; omega)
    · intro v hv hrv
      exact (hsrc_iff v).mpr ⟨hv, Or.inl ((hroot_iff v hv).mp hrv)⟩
    · intro s₁ hs₁ s₂ hs₂ _ _ hpe
      obtain ⟨z₁, hz₁, hlast₁, hm₁, _⟩ := hpath_props s₁ hs₁
      obtain ⟨z₂, hz₂, hlast₂, hm₂, _⟩ := hpath_props s₂ hs₂
      have htag1 : pathEndTag D π a σ' chunks s₁ = chainTagAt D w e (t + 1) (hiOf z₁) := by
        simp [pathEndTag, verts, nxt, hlast₁, hupd_end z₁ hz₁]
      have htag2 : pathEndTag D π a σ' chunks s₂ = chainTagAt D w e (t + 1) (hiOf z₂) := by
        simp [pathEndTag, verts, nxt, hlast₂, hupd_end z₂ hz₂]
      have hhi_eq : hiOf z₁ = hiOf z₂ :=
        htag_end_inj (t + 1) _ _ (hm₁.mem _ hm₁.le le_rfl) (hm₂.mem _ hm₂.le le_rfl)
          hm₁.right_max hm₂.right_max (htag1.symm.trans (hpe.trans htag2))
      rcases hm₁.disjoint_or_eq hm₂ with ⟨hlo, _⟩ | hlt | hgt
      · exact hiv_disj s₁ (mem_graphSources.mp hs₁).1 s₂ (mem_graphSources.mp hs₂).1
          (loOf s₁) le_rfl (hiv_le _ (mem_graphSources.mp hs₁).1)
          (by omega) (by have := hiv_le _ (mem_graphSources.mp hs₂).1; omega)
      · have := hm₂.le; omega
      · have := hm₁.le; omega
  refine ⟨hgd, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ch
    simp only [stepNextChunks, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨z, hz, hlast, hm, _⟩ := hpath_props s hs
      refine ⟨loOf s, hiOf z, hm, Prod.ext (hupd_start s (mem_graphSources.mp hs).1).symm ?_⟩
      change chainTagAt D w e (t + 1) (hiOf z) = pathEndTag D π a σ' chunks s
      simp [pathEndTag, verts, nxt, hlast, hupd_end z hz]
    · rintro ⟨lo, hi, hm, rfl⟩
      obtain ⟨s, hs_v, hlo1, hlo2⟩ := hiv_cover lo (hm.mem lo le_rfl hm.le)
      have hlo_eq : loOf s = lo := by
        by_contra hne; have hlt : loOf s ≤ lo - 1 := by omega
        rcases hm.left_max with h0 | hnot
        · omega
        · exact hnot (hiv_mem s hs_v (lo - 1) hlt (by omega))
      have hs : s ∈ graphSources verts nxt := (hsrc_iff s).mpr ⟨hs_v, hlo_eq.symm ▸ hm.left_max⟩
      obtain ⟨z, hz, hlast, hm', _⟩ := hpath_props s hs
      have hhi_eq : hiOf z = hi := by
        rcases hm'.disjoint_or_eq hm with ⟨_, hhi⟩ | hlt | hgt
        · exact hhi
        · have := hm'.le; omega
        · have := hm.le; omega
      refine ⟨s, hs, Prod.ext ?_ ?_⟩
      · change updatedStartTag D π a σ' s =
          if lo = 0 then none else some (chainTagAt D w e (t + 1) lo)
        rw [hupd_start s hs_v, hlo_eq]
      · change pathEndTag D π a σ' chunks s = chainTagAt D w e (t + 1) hi
        simp [pathEndTag, verts, nxt, hlast, hupd_end z hz, hhi_eq]
  · intro hi hm
    obtain ⟨r, hr_v, h1, h2⟩ := hiv_cover 0 (hm.mem 0 le_rfl hm.le)
    have hr_lo : loOf r = 0 := by omega
    have hr_root : isRootVtx D π a σ' r := (hroot_iff r hr_v).mpr hr_lo
    have hr_src : r ∈ graphSources verts nxt := (hsrc_iff r).mpr ⟨hr_v, Or.inl hr_lo⟩
    have hex : ∃ r' ∈ graphSources verts nxt, isRootVtx D π a σ' r' := ⟨r, hr_src, hr_root⟩
    rw [Valuation.apply_var]; dsimp only [stepUpdate]
    split_ifs with h
    · have hr'_spec := Classical.choose_spec h
      have hr'_eq : Classical.choose h = r :=
        hgd.root_vtx_uniq _ (mem_graphSources.mp hr'_spec.1).1 r hr_v hr'_spec.2 hr_root
      obtain ⟨z, _, _, hm', hval⟩ := hpath_props r hr_src
      have hhi_eq : hiOf z = hi := by
        rcases hm'.disjoint_or_eq hm with ⟨_, hhi⟩ | hlt | hgt
        · exact hhi
        · have := hm'.le; omega
        · have := hm.le; omega
      rw [hr_lo, hhi_eq] at hval
      rw [hr'_eq]
      cases hr_case : r with
      | inl ch =>
        rcases ch with ⟨st, en⟩
        cases st with
        | none => simpa [hr_case, verts, nxt] using hval
        | some _ => exfalso; rw [hr_case] at hr_root; exact hr_root
      | inr c =>
        have h0_not_old : 0 ∉ prefixIdxSet D w e t := by
          obtain ⟨_, _, he_c⟩ := hiv_inr c (hr_case ▸ hr_v)
          have h0eq : (e 0).1.2 = t := by
            rw [← hr_lo, hr_case]; exact congrArg (fun x => x.1.2) he_c
          change ¬ (e 0).1.2 < t; omega
        simp only [Valuation.evalWord_cons_inl, hInv.no_root_val h0_not_old, List.nil_append]
        simpa [hr_case, verts, nxt] using hval
    · exact absurd hex h
  · intro h0not
    have h0not_old : 0 ∉ prefixIdxSet D w e t := fun h => h0not (Nat.lt_succ_of_lt h)
    have hno_root : ¬ ∃ r ∈ graphSources verts nxt, isRootVtx D π a σ' r := by
      rintro ⟨r, hr, hrt⟩
      have hr_v := (mem_graphSources.mp hr).1
      exact h0not ((hroot_iff r hr_v).mp hrt ▸ hiv_mem r hr_v (loOf r) le_rfl (hiv_le r hr_v))
    rw [Valuation.apply_var]; dsimp only [stepUpdate]
    split_ifs with h
    · exact absurd h hno_root
    · simp only [Valuation.evalWord_cons_inl, Valuation.evalWord_nil, List.append_nil]
      exact hInv.no_root_val h0not_old
  · intro lo hi hm hpos_lo
    obtain ⟨s, hs_v, h1, h2⟩ := hiv_cover lo (hm.mem lo le_rfl hm.le)
    have hlo_eq : loOf s = lo := by
      by_contra hne; have hlt : loOf s ≤ lo - 1 := by omega
      rcases hm.left_max with h0 | hnot
      · omega
      · exact hnot (hiv_mem s hs_v (lo - 1) hlt (by omega))
    have hs_src : s ∈ graphSources verts nxt := (hsrc_iff s).mpr ⟨hs_v, hlo_eq.symm ▸ hm.left_max⟩
    have hs_nr : ¬ isRootVtx D π a σ' s := fun h => by have := (hroot_iff s hs_v).mp h; omega
    obtain ⟨z, hz, hlast, hm', hval⟩ := hpath_props s hs_src
    have hhi_eq : hiOf z = hi := by
      rcases hm'.disjoint_or_eq hm with ⟨_, hhi⟩ | hlt | hgt
      · exact hhi
      · have := hm'.le; omega
      · have := hm.le; omega
    have hpe_s : pathEndTag D π a σ' chunks s = chainTagAt D w e (t + 1) hi := by
      simp [pathEndTag, verts, nxt, hlast, hupd_end z hz, hhi_eq]
    have hex : ∃ s' ∈ graphSources verts nxt,
        ¬ isRootVtx D π a σ' s' ∧ pathEndTag D π a σ' chunks s' = chainTagAt D w e (t + 1) hi :=
      ⟨s, hs_src, hs_nr, hpe_s⟩
    rw [Valuation.apply_var]; dsimp only [stepUpdate]
    split_ifs with h
    · have hs'_spec := Classical.choose_spec h
      have hs'_eq : Classical.choose h = s :=
        hgd.nonroot_end_inj _ hs'_spec.1 s hs_src hs'_spec.2.1 hs_nr (hs'_spec.2.2.trans hpe_s.symm)
      rw [hs'_eq]; simpa [verts, nxt, hlo_eq, hhi_eq] using hval
    · exact absurd hex h

private theorem convergesTo_of_chunkInv (D : OmegaDMSOT A B) (w : ωSequence A) (w' : ωSequence B)
    (e : ℕ ≃ D.toNMSOT.ActiveNodes w Fin.elim0) (us : ωSequence (VarUpdate (Option (DTag D)) B))
    (chs : ℕ → Finset (DChunk D))
    (hInv : ∀ t, ChunkInv D w w' e t (chs t) (runVal us t)) :
    ConvergesTo (fun t => runVal us t none) w' := by
  constructor
  · intro t
    dsimp only
    by_cases h0 : 0 ∈ prefixIdxSet D w e t
    · obtain ⟨lo, hi, hm, hlo, _⟩ := exists_maxInterval_of_mem (prefixIdxSet_finite D w e t) h0
      have hlo0 : lo = 0 := by omega
      subst hlo0
      rw [(hInv t).root_val hi hm, omegaSlice_zero]; simp
    · rw [(hInv t).no_root_val h0]; simp
  · intro k
    cases k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k' =>
      let t := 1 + (Finset.range (k' + 1)).sup fun j => (e j).1.2
      have hall : ∀ j ≤ k', j ∈ prefixIdxSet D w e t := fun j hj => by
        change (e j).1.2 < t
        have hle := Finset.le_sup (f := fun j => (e j).1.2)
          (Finset.mem_range.mpr (by omega : j < k' + 1))
        omega
      obtain ⟨lo, hi, hm, hlo, _⟩ :=
        exists_maxInterval_of_mem (prefixIdxSet_finite D w e t) (hall 0 (Nat.zero_le _))
      have hlo0 : lo = 0 := by omega
      subst hlo0
      have hk_le : k' ≤ hi := by
        by_contra hlt; exact hm.right_max (hall (hi + 1) (by omega))
      refine ⟨t, ?_⟩
      dsimp only
      rw [(hInv t).root_val hi hm, omegaSlice_zero, ωSequence.length_take]
      omega

end DMSOTChunkMachine

/-! ### `ω-DMSOT ⊆ ω-NBT` and Theorem 1 (`thm:mso_nsst_eq`) -/

section DMSOTToNBT

/-- Every regular function (`ω-DMSOT`-definable relation) over finite alphabets is
`NBT`-definable. -/
theorem isNBTDefinable_of_isRegularFunction {A B : Type u} [Finite A] [Finite B]
    {R : Set (ωSequence A × ωSequence B)} (hR : IsRegularFunction R) :
    IsNBTDefinable R := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  rcases hR with ⟨D, rfl⟩
  let q := dmsotRank D
  obtain ⟨S_suf, hfin_suf, B_suf, hB_suf⟩ :=
    (Cslib.ωLanguage.isRegular_iff.{_, u}).mp (suffixTypeLang_isRegular (A := A) q)
  have : Finite S_suf := hfin_suf
  let X := Option (DTag D)
  let S := S_suf × MSOType A q 0 0 × MSOType A q 0 0 × Finset (DChunk D)
  let initSet : Set S :=
    { s | s.1 ∈ B_suf.start ∧
          s.2.1 = finType ([] : List A) q Fin.elim0 Fin.elim0 ∧
          s.2.2.1.eval D.dom (dmsotRank_dom D) = true ∧
          s.2.2.1.eval D.toNMSOT.isOmegaChainFormula (dmsotRank_chain D) = true ∧
          s.2.2.2 = ∅ }
  let transRel : S → A → Set (VarUpdate X B × S) := fun s a =>
    { p | B_suf.Tr s.1 (a, s.2.2.1) p.2.1 ∧
          p.2.2.1 = compType s.2.1 (finType [a] q Fin.elim0 Fin.elim0) ∧
          StepGuard D s.2.1 a p.2.2.2.1 s.2.2.2 ∧
          p.2.2.2.2 = stepNextChunks D s.2.1 a p.2.2.2.1 s.2.2.2 ∧
          p.1 = stepUpdate D s.2.1 a p.2.2.2.1 s.2.2.2 }
  let updSet : Set (VarUpdate X B) :=
    { u | ∃ (s : S) (a : A) (σ' : MSOType A q 0 0),
        StepGuard D s.2.1 a σ' s.2.2.2 ∧ u = stepUpdate D s.2.1 a σ' s.2.2.2 }
  have hupd_fin : updSet.Finite := by
    refine (Set.finite_range
      (fun t : MSOType A q 0 0 × A × MSOType A q 0 0 × Finset (DChunk D) =>
        stepUpdate D t.1 t.2.1 t.2.2.1 t.2.2.2)).subset ?_
    rintro u ⟨s, a, σ', _, rfl⟩
    exact ⟨(s.2.1, a, σ', s.2.2.2), rfl⟩
  let T : OmegaNBT A B S X :=
    { init := initSet
      updates := updSet
      trans := transRel
      outVar := none
      trans_mem_updates := fun s a u s' h => ⟨s, a, s'.2.2.1, h.2.2.1, h.2.2.2.2⟩
      copyless := fun u ⟨s, a, σ', hgd, hu⟩ => hu ▸ stepUpdate_isCopyless D s.2.1 a σ' s.2.2.2 hgd
      appendOnly := fun u ⟨s, a, σ', _, hu⟩ => hu ▸ stepUpdate_isAppendOnly D s.2.1 a σ' s.2.2.2
      accept := { s | s.1 ∈ B_suf.accept } }
  refine ⟨S, X, inferInstance, inferInstance, T, hupd_fin, ?_⟩
  ext ⟨w, w'⟩
  constructor
  · rintro ⟨ss, us, ⟨hr, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩
    let u_suf : ωSequence (A × MSOType A q 0 0) := ⟨fun t => (w t, (ss t).2.2.1)⟩
    have hacc_suf : u_suf ∈ language B_suf := by
      refine ⟨ss.map Prod.fst, ⟨hr.start.1, fun t => (hr.step t).1⟩, ?_⟩
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨t, ht, hst⟩ := exists_ge_of_mem_infOcc hsacc_inf M
      exact ⟨t, ht, by change (ss t).1 ∈ B_suf.accept; rw [hst]; exact hsacc⟩
    rw [hB_suf] at hacc_suf
    have hσ_eq : ∀ t : ℕ, (ss t).2.2.1 = omegaType (w.drop t) q Fin.elim0 Fin.elim0 := fun t => by
      have ht := hacc_suf t
      have hfst : u_suf.map Prod.fst = w := rfl
      simpa [u_suf, hfst] using ht
    have hπ_eq : ∀ t : ℕ, (ss t).2.1 = finType (w.take t) q Fin.elim0 Fin.elim0 := by
      intro t
      induction t with
      | zero => exact hr.start.2.1
      | succ t ih => rw [(hr.step t).2.1, ih]; exact (finType_take_succ w q t).symm
    have hdom_real : D.dom.Realize w Fin.elim0 Fin.elim0 := by
      have h0 := hr.start.2.2.1
      rw [hσ_eq 0, ωSequence.drop_zero] at h0
      exact (eval_omegaType w D.dom (dmsotRank_dom D) Fin.elim0 Fin.elim0).mp h0
    have hchain_real : D.toNMSOT.isOmegaChainFormula.Realize w Fin.elim0 Fin.elim0 := by
      have h0 := hr.start.2.2.2.1
      rw [hσ_eq 0, ωSequence.drop_zero] at h0
      exact (eval_omegaType w (φ := (D.toNMSOT.isOmegaChainFormula : OmegaMSOFormula A 0 0))
        (dmsotRank_chain D) Fin.elim0 Fin.elim0).mp h0
    obtain ⟨huniq, e, hedge⟩ := (realize_isOmegaChainFormula D.toNMSOT w Fin.elim0).mp hchain_real
    let w'' : ωSequence B := ⟨fun j => Classical.choose (e j).2⟩
    have hlab : ∀ j, (D.node (e j).1.1 (w'' j)).Realize w ![(e j).1.2] Fin.elim0 :=
      fun j => Classical.choose_spec (e j).2
    have hww'' : (w, w'') ∈ D.rel := ⟨Fin.elim0, hdom_real, huniq, e, hlab, hedge⟩
    have hInv_all : ∀ t : ℕ, ChunkInv D w w'' e t (ss t).2.2.2 (runVal us t) := by
      intro t
      induction t with
      | zero =>
        rw [hr.start.2.2.2.2, runVal_zero]
        exact chunkInv_zero D w w'' e
      | succ t ih =>
        have hst := hr.step t
        have hnext := (chunkInv_step D w w'' huniq e hlab hedge t (ss t).2.2.2 (runVal us t) ih).2
        have hch1 : (ss (t + 1)).2.2.2 =
            stepNextChunks D (ss t).2.1 (w t) (ss (t + 1)).2.2.1 (ss t).2.2.2 := hst.2.2.2.1
        have hu1 : us t =
            stepUpdate D (ss t).2.1 (w t) (ss (t + 1)).2.2.1 (ss t).2.2.2 := hst.2.2.2.2
        rw [hch1, runVal_succ, hu1, hπ_eq t, hσ_eq (t + 1)]
        exact hnext
    have hconv'' : ConvergesTo (T.outputSeq us) w'' :=
      convergesTo_of_chunkInv D w w'' e us (fun t => (ss t).2.2.2) hInv_all
    have heqw : w' = w'' := hconv.unique hconv''
    exact heqw ▸ hww''
  · rintro ⟨V, hdom, huniq, e, hlab, hedge⟩
    have hV : V = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hV
    let u_suf : ωSequence (A × MSOType A q 0 0) :=
      ⟨fun t => (w t, omegaType (w.drop t) q Fin.elim0 Fin.elim0)⟩
    have hu_mem : u_suf ∈ language B_suf := by
      rw [hB_suf]
      intro t
      have hfst : u_suf.map Prod.fst = w := rfl
      simp [u_suf, hfst]
    obtain ⟨qs, ⟨hq0, hqtr⟩, hqacc⟩ := hu_mem
    let chSeq : ℕ → Finset (DChunk D) := fun t =>
      Nat.rec ∅ (fun k ch =>
        stepNextChunks D (finType (w.take k) q Fin.elim0 Fin.elim0) (w k)
          (omegaType (w.drop (k + 1)) q Fin.elim0 Fin.elim0) ch) t
    let ss : ωSequence S :=
      ⟨fun t => (qs t, finType (w.take t) q Fin.elim0 Fin.elim0,
        omegaType (w.drop t) q Fin.elim0 Fin.elim0, chSeq t)⟩
    let us : ωSequence (VarUpdate X B) :=
      ⟨fun t => stepUpdate D (finType (w.take t) q Fin.elim0 Fin.elim0) (w t)
        (omegaType (w.drop (t + 1)) q Fin.elim0 Fin.elim0) (chSeq t)⟩
    have hInv_all : ∀ t : ℕ, ChunkInv D w w' e t (chSeq t) (runVal us t) := by
      intro t
      induction t with
      | zero => exact chunkInv_zero D w w' e
      | succ t ih => exact (chunkInv_step D w w' huniq e hlab hedge t (chSeq t) (runVal us t) ih).2
    have hrun : T.Run w ss us := by
      refine ⟨?_, fun t => ?_⟩
      · refine ⟨hq0, rfl, ?_, ?_, rfl⟩
        · change (omegaType (w.drop 0) q Fin.elim0 Fin.elim0).eval D.dom (dmsotRank_dom D) = true
          rw [ωSequence.drop_zero]
          exact (eval_omegaType w D.dom (dmsotRank_dom D) Fin.elim0 Fin.elim0).mpr hdom
        · change (omegaType (w.drop 0) q Fin.elim0 Fin.elim0).eval
            (D.toNMSOT.isOmegaChainFormula : OmegaMSOFormula A 0 0) (dmsotRank_chain D) = true
          rw [ωSequence.drop_zero]
          exact (eval_omegaType w (φ := (D.toNMSOT.isOmegaChainFormula : OmegaMSOFormula A 0 0))
            (dmsotRank_chain D) Fin.elim0 Fin.elim0).mpr
            ((realize_isOmegaChainFormula D.toNMSOT w Fin.elim0).mpr ⟨huniq, e, hedge⟩)
      · refine ⟨hqtr t, (finType_take_succ w q t),
          (chunkInv_step D w w' huniq e hlab hedge t (chSeq t) (runVal us t) (hInv_all t)).1,
          rfl, rfl⟩
    have hfreq : ∃ᶠ t in atTop, ss t ∈ T.accept := by
      rw [Filter.frequently_atTop] at hqacc ⊢
      intro M
      obtain ⟨t, ht, hqt⟩ := hqacc M
      exact ⟨t, ht, hqt⟩
    obtain ⟨sacc, hsacc, hsacc_inf⟩ := ωSequence.frequently_in_finite_type.mp hfreq
    have hconv : ConvergesTo (T.outputSeq us) w' :=
      convergesTo_of_chunkInv D w w' e us chSeq hInv_all
    exact ⟨ss, us, ⟨hrun, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩

end DMSOTToNBT

end Papers.arxiv_1910_09072
