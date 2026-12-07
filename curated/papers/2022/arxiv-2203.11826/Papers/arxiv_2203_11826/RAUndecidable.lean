module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Takata, Ryoma Senda, Hiroyuki
   Seki, "Reduction of Register Pushdown Systems with Freshness Property to Pushdown Systems in
   LTL Model Checking", arXiv:2203.11826v1, https://arxiv.org/abs/2203.11826, DOI:
   https://doi.org/10.1587/transinf.2022EDL8030. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.RE
public import Papers.arxiv_2203_11826.HLRA
public import Papers.arxiv_2203_11826.PCPBranches
public import Papers.arxiv_2203_11826.PCPBranchesMatch
public import Papers.arxiv_2203_11826.PCPBranchesTag
public import Papers.arxiv_2203_11826.PCPSyntaxDFA

import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Reduce
import Mathlib.Data.List.Nodup

/-!
# Undecidability of Register Automaton Universality via PCP

Provides an unconditional proof under standard Lean axioms of the undecidability of the
universality problem for register automata (Neven–Schwentick–Vianu, *Finite state machines for
strings over infinite alphabets*, ACM Trans. Comput. Logic 5(3), 2004, Theorem 5.1), by a
primitive recursive many-one reduction from the Post Correspondence Problem
(`Cslib.PostCorrespondence.not_computablePred_solvable_bool`) to the complement of
`RAUniversalityProblem`:

* `pcpToHLRA` and `pcpToRA`: primitive recursive construction of a 7-register automaton whose
  non-universality is equivalent to `Cslib.PostCorrespondence.Solvable P`.
* `not_computablePred_raUniversality`: unconditional undecidability of `RAUniversalityProblem`.
-/

public section

namespace Papers.arxiv_2203_11826

open Cslib.PostCorrespondence

/-! ### Cleanliness and extractor evaluation on valid encoded halves -/

private lemma clean_and_extract_posList (N : ℕ) (ps : List ℕ) (bits : List Bool)
    (hlen : ps.length = bits.length) (hps : ∀ p ∈ ps, 5 ≤ p) :
    CleanMarker 3 (encodePosList ps bits) ∧
    CleanMarker 4 (encodePosList ps bits) ∧
    CleanPos (encodePosList ps bits) ∧
    CleanDom N (encodePosList ps bits) ∧
    extractAfter 3 (encodePosList ps bits) = [] ∧
    extractAfter 4 (encodePosList ps bits) = ps ∧
    extractPosPairs (encodePosList ps bits) = ps.zip bits ∧
    extractDomPairs (encodePosList ps bits) = [] := by
  induction ps generalizing bits with
  | nil =>
    cases bits with
    | nil =>
      refine ⟨.nil, .nil, .nil, .nil, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps' ih =>
    cases bits with
    | nil => simp at hlen
    | cons b bs' =>
      have hp5 : 5 ≤ p := hps p List.mem_cons_self
      have hps' : ∀ q ∈ ps', 5 ≤ q := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      obtain ⟨hcm3, hcm4, hcp, hcd, hex3, hex4, hexp, hexd⟩ := ih bs' (by simpa using hlen) hps'
      have hb01 : (if b then 1 else 0) = 0 ∨ (if b then 1 else 0) = 1 := by cases b <;> simp
      have hdec : decide ((if b then (1 : ℕ) else 0) = 1) = b := by cases b <;> rfl
      have henc : encodePosList (p :: ps') (b :: bs') =
          4 :: p :: (if b then 1 else 0) :: encodePosList ps' bs' := rfl
      rw [henc]
      have hcm3' : CleanMarker 3 (4 :: p :: (if b then 1 else 0) :: encodePosList ps' bs') :=
        .cons_other (by omega) (by omega)
          (.cons_other (by omega) (by omega)
            (.cons_other (by cases b <;> omega) (by cases b <;> omega) hcm3))
      have hcm4' : CleanMarker 4 (4 :: p :: (if b then 1 else 0) :: encodePosList ps' bs') :=
        .cons_mark hp5 (.cons_other (by cases b <;> omega) (by cases b <;> omega) hcm4)
      have hcp' : CleanPos (4 :: p :: (if b then 1 else 0) :: encodePosList ps' bs') :=
        .cons_pos hp5 hb01 hcp
      have hcd' : CleanDom N (4 :: p :: (if b then 1 else 0) :: encodePosList ps' bs') :=
        .cons_other (by omega) (by omega)
          (.cons_other (by omega) (by omega)
            (.cons_other (by cases b <;> omega) (by cases b <;> omega) hcd))
      refine ⟨hcm3', hcm4', hcp', hcd', ?_, ?_, ?_, ?_⟩
      · rw [extractAfter_cons_other (by omega) (.cons_other (by omega) (by omega)
              (.cons_other (by cases b <;> omega) (by cases b <;> omega) hcm3)),
            extractAfter_cons_other (by omega)
              (.cons_other (by cases b <;> omega) (by cases b <;> omega) hcm3),
            extractAfter_cons_other (by cases b <;> omega) hcm3, hex3]
      · simp only [extractAfter_cons_cons, ↓reduceIte]
        rw [extractAfter_cons_other (by cases b <;> omega) hcm4, hex4]
      · simp only [extractPosPairs_cons_four, hdec, hexp, List.zip_cons_cons]
      · rw [extractDomPairs_cons_other (by omega), extractDomPairs_cons_other (by omega),
            extractDomPairs_cons_other (by cases b <;> omega), hexd]

private lemma clean_and_extract_block (side : Bool) (P : List (Domino Bool)) (b : EncBlock)
    (hb : BlockValid side P b) :
    CleanMarker 3 (encodeBlock side P b) ∧
    CleanMarker 4 (encodeBlock side P b) ∧
    CleanPos (encodeBlock side P b) ∧
    CleanDom P.length (encodeBlock side P b) ∧
    extractAfter 3 (encodeBlock side P b) = [b.domId] ∧
    extractAfter 4 (encodeBlock side P b) = b.posIds ∧
    extractPosPairs (encodeBlock side P b) = b.posIds.zip (sideStr side P b.domIdx) ∧
    extractDomPairs (encodeBlock side P b) = [(b.domId, b.domIdx)] := by
  rcases hb with ⟨hdom5, hidx_lt, hplen, hps5⟩
  obtain ⟨hcm3, hcm4, hcp, hcd, hex3, hex4, hexp, hexd⟩ :=
    clean_and_extract_posList P.length b.posIds (sideStr side P b.domIdx) hplen hps5
  have hrep : ∀ (k : ℕ) {w : List ℕ},
      (CleanMarker 3 w → CleanMarker 3 (List.replicate k 1 ++ 0 :: w)) ∧
      (CleanMarker 4 w → CleanMarker 4 (List.replicate k 1 ++ 0 :: w)) ∧
      (CleanPos w → CleanPos (List.replicate k 1 ++ 0 :: w)) ∧
      (CleanMarker 3 w → extractAfter 3 (List.replicate k 1 ++ 0 :: w) = extractAfter 3 w) ∧
      (CleanMarker 4 w → extractAfter 4 (List.replicate k 1 ++ 0 :: w) = extractAfter 4 w) ∧
      extractPosPairs (List.replicate k 1 ++ 0 :: w) = extractPosPairs w := by
    intro k w
    induction k with
    | zero =>
      refine ⟨fun h => .cons_other (by omega) (by omega) h,
        fun h => .cons_other (by omega) (by omega) h,
        fun h => .cons_other (by omega) (by omega) h,
        fun h => extractAfter_cons_other (by omega) h,
        fun h => extractAfter_cons_other (by omega) h,
        extractPosPairs_cons_other (by omega) w⟩
    | succ k' ih =>
      rcases ih with ⟨i1, i2, i3, i4, i5, i6⟩
      refine ⟨fun h => by
          rw [List.replicate_succ, List.cons_append]
          exact .cons_other (by omega) (by omega) (i1 h),
        fun h => by
          rw [List.replicate_succ, List.cons_append]
          exact .cons_other (by omega) (by omega) (i2 h),
        fun h => by
          rw [List.replicate_succ, List.cons_append]
          exact .cons_other (by omega) (by omega) (i3 h),
        fun h => by
          rw [List.replicate_succ, List.cons_append, extractAfter_cons_other (by omega) (i1 h)]
          exact i4 h,
        fun h => by
          rw [List.replicate_succ, List.cons_append, extractAfter_cons_other (by omega) (i2 h)]
          exact i5 h,
        by rw [List.replicate_succ, List.cons_append, extractPosPairs_cons_other (by omega), i6]⟩
  rcases hrep b.domIdx (w := encodePosList b.posIds (sideStr side P b.domIdx)) with
    ⟨r1, r2, r3, r4, r5, r6⟩
  have hrw : encodeBlock side P b =
      3 :: b.domId :: (List.replicate b.domIdx 1 ++
        0 :: encodePosList b.posIds (sideStr side P b.domIdx)) :=
    encodeBlock_eq_cons side P b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrw]; exact .cons_mark hdom5 (r1 hcm3)
  · rw [hrw]; exact .cons_other (by omega) (by omega) (.cons_other (by omega) (by omega) (r2 hcm4))
  · rw [hrw]; exact .cons_other (by omega) (by omega) (.cons_other (by omega) (by omega) (r3 hcp))
  · rw [encodeBlock_eq_append]; exact .cons_dom hdom5 hidx_lt hcd
  · rw [hrw]; simp only [extractAfter_cons_cons, ↓reduceIte, r4 hcm3, hex3]
  · rw [hrw, extractAfter_cons_other (by omega) (.cons_other (by omega) (by omega) (r2 hcm4)),
      extractAfter_cons_other (by omega) (r2 hcm4), r5 hcm4, hex4]
  · rw [hrw, extractPosPairs_cons_other (by omega), extractPosPairs_cons_other (by omega), r6, hexp]
  · rw [encodeBlock_eq_append, extractDomPairs_cons_dom, hexd]

private lemma clean_and_extract_half (side : Bool) (P : List (Domino Bool))
    (bs : List EncBlock) (hbs : ∀ b ∈ bs, BlockValid side P b) :
    let u := bs.flatMap (encodeBlock side P)
    CleanMarker 3 u ∧ CleanMarker 4 u ∧ CleanPos u ∧ CleanDom P.length u ∧
    extractAfter 3 u = bs.map EncBlock.domId ∧
    extractAfter 4 u = bs.flatMap EncBlock.posIds ∧
    extractPosPairs u = bs.flatMap (fun b => b.posIds.zip (sideStr side P b.domIdx)) ∧
    extractDomPairs u = bs.map (fun b => (b.domId, b.domIdx)) := by
  induction bs with
  | nil => exact ⟨.nil, .nil, .nil, .nil, rfl, rfl, rfl, rfl⟩
  | cons b rest ih =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
      clean_and_extract_block side P b (hbs b List.mem_cons_self)
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
    dsimp only at *
    rw [List.flatMap_cons]
    refine ⟨b1.append r1, b2.append r2, b3.append r3, b4.append r4, ?_, ?_, ?_, ?_⟩
    · rw [extractAfter_append_of_clean b1, b5, r5]; rfl
    · rw [extractAfter_append_of_clean b2, b6, r6, List.flatMap_cons]
    · rw [extractPosPairs_append b3, b7, r7, List.flatMap_cons]
    · rw [extractDomPairs_append b4, b8, r8]; rfl

/-! ### Complete PCP-to-RA reduction and undecidability theorem -/

/-- All 7 constant `List ℕ` mismatch branches for marker `m ∈ {3, 4}`. -/
def listMismatchBranches (m : Fin 5) : List HLRA :=
  [topEmptyBotNonemptyBranch m, topNonemptyBotEmptyBranch m, dupTopBranch m, dupBotBranch m,
   headMismatchBranch m, lastMismatchBranch m, adjMismatchBranch m]

/-- The 17-branch `HLRA` accepting every word that fails to witness a PCP solution of `P`. -/
def pcpToHLRA (P : List (Domino Bool)) : HLRA :=
  HLRA.union true
    ([badSyntaxHLRA P, domIdxMismatchBranch P.length, posBitMismatchBranch] ++
      listMismatchBranches 3 ++ listMismatchBranches 4)

/-- Compiled concrete 7-register automaton instance for PCP instance `P`. -/
def pcpToRA (P : List (Domino Bool)) : FinRAInstance :=
  (pcpToHLRA P).compile

private lemma listMismatchBranches_wf (m : Fin 5) :
    ∀ B ∈ listMismatchBranches m, B.WellFormed := by
  intro B hB
  simp only [listMismatchBranches, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact topEmptyBotNonemptyBranch_wf m
  · exact topNonemptyBotEmptyBranch_wf m
  · exact dupTopBranch_wf m
  · exact dupBotBranch_wf m
  · exact headMismatchBranch_wf m
  · exact lastMismatchBranch_wf m
  · exact adjMismatchBranch_wf m

private lemma pcpToHLRA_branches_wf (P : List (Domino Bool)) :
    ∀ B ∈ ([badSyntaxHLRA P, domIdxMismatchBranch P.length, posBitMismatchBranch] ++
      listMismatchBranches 3 ++ listMismatchBranches 4), B.WellFormed := by
  intro B hB
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with ((rfl | rfl | rfl) | h3) | h4
  · exact badSyntaxHLRA_wf P
  · exact domIdxMismatchBranch_wf P.length
  · exact posBitMismatchBranch_wf
  · exact listMismatchBranches_wf 3 B h3
  · exact listMismatchBranches_wf 4 B h4

private lemma splitPositions : ∀ (lens : List ℕ) (ids : List ℕ),
    ids.length = lens.sum →
    ∃ chunks : List (List ℕ),
      chunks.length = lens.length ∧
      (∀ (i : ℕ) (hi : i < lens.length), (chunks.getD i []).length = lens[i]) ∧
      chunks.flatten = ids := by
  intro lens
  induction lens with
  | nil =>
    intro ids hlen
    have hnil : ids = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact ⟨[], rfl, fun _ hi => by simp at hi, by simp [hnil]⟩
  | cons l ls ih =>
    intro ids hlen
    simp only [List.sum_cons] at hlen
    obtain ⟨chunks, hclen, hcget, hcflat⟩ :=
      ih (ids.drop l) (by rw [List.length_drop]; omega)
    refine ⟨ids.take l :: chunks, by simp [hclen], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero,
          List.length_take]
        omega
      | succ j =>
        simpa [List.getD] using hcget j (by simpa using hi)
    · simp only [List.flatten_cons, hcflat, List.take_append_drop]

private lemma tops_eq_flatMap (P : List (Domino Bool)) (is : List (Fin P.length)) :
    tops (is.map P.get) = is.flatMap fun i => sideStr false P i.1 := by
  induction is with
  | nil => simp [tops]
  | cons i rest ih =>
    simp only [List.map_cons, tops_cons, List.flatMap_cons, ih, sideStr_false_of_lt P i.1 i.2,
      List.get_eq_getElem]

private lemma bottoms_eq_flatMap (P : List (Domino Bool)) (is : List (Fin P.length)) :
    bottoms (is.map P.get) = is.flatMap fun i => sideStr true P i.1 := by
  induction is with
  | nil => simp [bottoms]
  | cons i rest ih =>
    simp only [List.map_cons, bottoms_cons, List.flatMap_cons, ih, sideStr_true_of_lt P i.1 i.2,
      List.get_eq_getElem]

private lemma flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

private lemma flatMap_zip_snd {γ α β : Type*} (l : List γ) (f : γ → List α) (g : γ → List β)
    (hlen : ∀ p ∈ l, (f p).length = (g p).length) :
    (l.flatMap fun p => (f p).zip (g p)).map Prod.snd = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.map_append, List.flatMap_cons,
      List.map_snd_zip (le_of_eq (hlen hd List.mem_cons_self).symm),
      ih (fun p hp => hlen p (List.mem_cons_of_mem _ hp))]

private lemma flatMap_zip_fst {γ α β : Type*} (l : List γ) (f : γ → List α) (g : γ → List β)
    (hlen : ∀ p ∈ l, (f p).length = (g p).length) :
    (l.flatMap fun p => (f p).zip (g p)).map Prod.fst = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.map_append, List.flatMap_cons,
      List.map_fst_zip (le_of_eq (hlen hd List.mem_cons_self)),
      ih (fun p hp => hlen p (List.mem_cons_of_mem _ hp))]

/-- Exact reduction equivalence: `P` has a PCP solution iff `pcpToRA P` is NOT universal. -/
theorem solvable_iff_not_raUniversality (P : List (Domino Bool)) :
    Solvable P ↔ ¬ RAUniversalityProblem (pcpToRA P) := by
  set branches := [badSyntaxHLRA P, domIdxMismatchBranch P.length, posBitMismatchBranch] ++
    listMismatchBranches 3 ++ listMismatchBranches 4
  have hwf : ∀ B ∈ branches, B.WellFormed := pcpToHLRA_branches_wf P
  have hstart_eq : (pcpToHLRA P).startState = 0 := HLRA.union_startState true branches
  have hstart : (pcpToHLRA P).startState < (pcpToHLRA P).numStates := by
    rw [hstart_eq]; exact HLRA.union_start_lt true branches
  rw [pcpToRA, HLRA.universality_compile_iff _ hstart, hstart_eq, not_forall]
  have hunion : ∀ w, (pcpToHLRA P).Accepts 0 0 0 w ↔
      w = [] ∨ (w ≠ [] ∧ ∃ B ∈ branches, B.Accepts B.startState 0 0 w) := by
    intro w
    simpa only [pcpToHLRA, and_true] using HLRA.union_accepts_iff true branches hwf w
  constructor
  · intro hsol
    obtain ⟨is, his_ne, htb⟩ := (solvable_iff_exists_indices P).mp hsol
    set topLens := is.map fun i => (sideStr false P i.1).length
    set botLens := is.map fun i => (sideStr true P i.1).length
    have hsum_eq : topLens.sum = botLens.sum := by
      have h1 : (tops (is.map P.get)).length = topLens.sum := by
        rw [tops_eq_flatMap, List.length_flatMap]
      have h2 : (bottoms (is.map P.get)).length = botLens.sum := by
        rw [bottoms_eq_flatMap, List.length_flatMap]
      rw [← h1, ← h2, htb]
    set posIds := (List.range topLens.sum).map (5 + ·)
    have hpos_len : posIds.length = topLens.sum := by simp [posIds]
    obtain ⟨chunks₁, hclen₁, hcget₁, hcflat₁⟩ := splitPositions topLens posIds hpos_len
    obtain ⟨chunks₂, hclen₂, hcget₂, hcflat₂⟩ :=
      splitPositions botLens posIds (hpos_len.trans hsum_eq)
    have hpos5 : ∀ p ∈ posIds, 5 ≤ p := by
      intro p hp
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      omega
    have hpos_nodup : posIds.Nodup :=
      (List.nodup_range).map (fun x y h => by omega)
    let dflt : Fin P.length := ⟨0, by
      cases is with
      | nil => exact False.elim (his_ne rfl)
      | cons i _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩
    let mkBlocks (chunks : List (List ℕ)) : List EncBlock :=
      (List.range is.length).map fun k =>
        ⟨5 + k, (is.getD k dflt).1, chunks.getD k []⟩
    set bs₁ := mkBlocks chunks₁
    set bs₂ := mkBlocks chunks₂
    have hbs₁_ne : bs₁ ≠ [] := by
      intro h
      have : is.length = 0 := by simpa [bs₁, mkBlocks] using congrArg List.length h
      exact his_ne (List.eq_nil_of_length_eq_zero this)
    have hbs₂_ne : bs₂ ≠ [] := by
      intro h
      have : is.length = 0 := by simpa [bs₂, mkBlocks] using congrArg List.length h
      exact his_ne (List.eq_nil_of_length_eq_zero this)
    have hchunk_mem : ∀ (chunks : List (List ℕ)), chunks.flatten = posIds →
        ∀ k p, p ∈ chunks.getD k [] → 5 ≤ p := by
      intro chunks hflat k p hp
      apply hpos5
      rw [← hflat, List.mem_flatten]
      by_cases hk : k < chunks.length
      · exact ⟨chunks[k], List.getElem_mem hk,
          by simpa [List.getD, List.getElem?_eq_getElem hk] using hp⟩
      · simp [List.getD, List.getElem?_eq_none (by omega : chunks.length ≤ k)] at hp
    have hvalid_side : ∀ (side : Bool) (chunks : List (List ℕ)),
        chunks.length = is.length →
        (∀ k (hk : k < is.length), (chunks.getD k []).length = (sideStr side P is[k].1).length) →
        chunks.flatten = posIds →
        ∀ b ∈ mkBlocks chunks, BlockValid side P b := by
      intro side chunks _ hcg hcf b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      have hk_lt : k < is.length := List.mem_range.mp hk
      have hget : (is.getD k dflt).1 = is[k].1 := by
        simp [List.getD, List.getElem?_eq_getElem hk_lt]
      refine ⟨by dsimp; omega, ?_, ?_, hchunk_mem chunks hcf k⟩
      · rw [hget]; exact is[k].2
      · rw [hget]; exact hcg k hk_lt
    have hv₁ : ∀ b ∈ bs₁, BlockValid false P b :=
      hvalid_side false chunks₁ (by simpa [topLens] using hclen₁)
        (fun k hk => by
          have h := hcget₁ k (by simpa [topLens] using hk)
          simpa [topLens] using h) hcflat₁
    have hv₂ : ∀ b ∈ bs₂, BlockValid true P b :=
      hvalid_side true chunks₂ (by simpa [botLens] using hclen₂)
        (fun k hk => by
          have h := hcget₂ k (by simpa [botLens] using hk)
          simpa [botLens] using h) hcflat₂
    set u := bs₁.flatMap (encodeBlock false P)
    set v := bs₂.flatMap (encodeBlock true P)
    set w := u ++ 2 :: v
    refine ⟨w, ?_⟩
    rw [hunion w]
    have hvalid_w : ValidWord P w := ⟨bs₁, bs₂, hbs₁_ne, hbs₂_ne, hv₁, hv₂, rfl⟩
    have hw_ne : w ≠ [] := by
      intro h
      have : (2 : ℕ) ∈ w := List.mem_append_right _ List.mem_cons_self
      simp [h] at this
    obtain ⟨hu3, hu4, hup, hud, hexu3, hexu4, hexup, hexud⟩ :=
      clean_and_extract_half false P bs₁ hv₁
    obtain ⟨hv3, hv4, hvp, hvd, hexv3, hexv4, hexvp, hexvd⟩ := clean_and_extract_half true P bs₂ hv₂
    have hdom3_eq : extractAfter 3 u = extractAfter 3 v := by
      rw [hexu3, hexv3]; simp [bs₁, bs₂, mkBlocks]
    have hdom3_nodup : (extractAfter 3 u).Nodup := by
      rw [hexu3]; simp only [bs₁, mkBlocks, List.map_map]
      exact List.nodup_range.map (fun x y h => by dsimp at h; omega)
    have hdomP_eq : extractDomPairs u = extractDomPairs v := by
      rw [hexud, hexvd]; simp [bs₁, bs₂, mkBlocks]
    have hflat_mk : ∀ (chunks : List (List ℕ)), chunks.length = is.length →
        (mkBlocks chunks).flatMap EncBlock.posIds = chunks.flatten := by
      intro chunks hcl
      rw [flatMap_eq_flatten_map]
      congr 1
      apply List.ext_getElem (by simp [mkBlocks, hcl])
      intro k _ hk2
      simp only [mkBlocks, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
      simp [List.getD, List.getElem?_eq_getElem hk2]
    have hpos4_u : extractAfter 4 u = posIds := by
      rw [hexu4, hflat_mk chunks₁ (by simpa [topLens] using hclen₁), hcflat₁]
    have hpos4_v : extractAfter 4 v = posIds := by
      rw [hexv4, hflat_mk chunks₂ (by simpa [botLens] using hclen₂), hcflat₂]
    have hposP_eq : extractPosPairs u = extractPosPairs v := by
      have hzip_u : extractPosPairs u = posIds.zip (tops (is.map P.get)) := by
        rw [hexup, tops_eq_flatMap]
        have hpair_u : (bs₁.flatMap fun b => b.posIds.zip (sideStr false P b.domIdx)).map Prod.fst =
            posIds := by
          rw [flatMap_zip_fst bs₁ EncBlock.posIds (fun b => sideStr false P b.domIdx)
            (fun b hb => (hv₁ b hb).2.2.1)]
          exact hexu4.symm.trans hpos4_u
        have hpair_snd :
            (bs₁.flatMap fun b => b.posIds.zip (sideStr false P b.domIdx)).map Prod.snd =
            is.flatMap fun i => sideStr false P i.1 := by
          rw [flatMap_zip_snd bs₁ EncBlock.posIds (fun b => sideStr false P b.domIdx)
            (fun b hb => (hv₁ b hb).2.2.1)]
          simp only [bs₁, mkBlocks, List.flatMap_map]
          have hseq :
              List.map (fun k => sideStr false P (is.getD k dflt).1) (List.range is.length) =
              is.map (fun i => sideStr false P i.1) := by
            apply List.ext_getElem (by simp)
            intro k hk _
            simp [List.getD, List.getElem?_eq_getElem (by simpa using hk)]
          rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map]
          exact congrArg List.flatten hseq
        exact List.zip_of_prod hpair_u hpair_snd
      have hzip_v : extractPosPairs v = posIds.zip (bottoms (is.map P.get)) := by
        rw [hexvp, bottoms_eq_flatMap]
        have hpair_v : (bs₂.flatMap fun b => b.posIds.zip (sideStr true P b.domIdx)).map Prod.fst =
            posIds := by
          rw [flatMap_zip_fst bs₂ EncBlock.posIds (fun b => sideStr true P b.domIdx)
            (fun b hb => (hv₂ b hb).2.2.1)]
          exact hexv4.symm.trans hpos4_v
        have hpair_snd :
            (bs₂.flatMap fun b => b.posIds.zip (sideStr true P b.domIdx)).map Prod.snd =
            is.flatMap fun i => sideStr true P i.1 := by
          rw [flatMap_zip_snd bs₂ EncBlock.posIds (fun b => sideStr true P b.domIdx)
            (fun b hb => (hv₂ b hb).2.2.1)]
          simp only [bs₂, mkBlocks, List.flatMap_map]
          have hseq :
              List.map (fun k => sideStr true P (is.getD k dflt).1) (List.range is.length) =
              is.map (fun i => sideStr true P i.1) := by
            apply List.ext_getElem (by simp)
            intro k hk _
            simp [List.getD, List.getElem?_eq_getElem (by simpa using hk)]
          rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map]
          exact congrArg List.flatten hseq
        exact List.zip_of_prod hpair_v hpair_snd
      rw [hzip_u, hzip_v, htb]
    rintro (h1 | ⟨_, B, hB, hacc⟩)
    · exact hw_ne h1
    · simp only [branches, listMismatchBranches, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · rw [badSyntaxHLRA_startState] at hacc
        exact (badSyntaxHLRA_spec P w).mp hacc hvalid_w
      · rw [domIdxMismatchBranch_startState] at hacc
        obtain ⟨a, r₁, r₂, hm1, hm2, hne⟩ := (domIdxMismatchBranch_spec P.length hud hvd).mp hacc
        rw [← hdomP_eq] at hm2
        rw [hexud] at hm1 hm2
        obtain ⟨b1, hb1, heq1⟩ := List.mem_map.mp hm1
        obtain ⟨b2, hb2, heq2⟩ := List.mem_map.mp hm2
        rcases Prod.mk.inj heq1 with ⟨ha1, hr1⟩
        rcases Prod.mk.inj heq2 with ⟨ha2, hr2⟩
        obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp hb1
        obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hb2
        have hk : k1 = k2 := by dsimp at ha1 ha2; omega
        subst hk; exact hne (hr1.symm.trans hr2)
      · rw [posBitMismatchBranch_startState] at hacc
        obtain ⟨p, bit, hm1, hm2⟩ := (posBitMismatchBranch_spec hup hvp).mp hacc
        rw [← hposP_eq] at hm2
        have hfst : (extractPosPairs u).map Prod.fst = posIds := by
          rw [hexup, flatMap_zip_fst bs₁ EncBlock.posIds (fun b => sideStr false P b.domIdx)
            (fun b hb => (hv₁ b hb).2.2.1)]
          exact hexu4.symm.trans hpos4_u
        have hnd : ((extractPosPairs u).map Prod.fst).Nodup := hfst ▸ hpos_nodup
        obtain ⟨i1, hi1, he1⟩ := List.getElem_of_mem hm1
        obtain ⟨i2, hi2, he2⟩ := List.getElem_of_mem hm2
        have hi_eq : i1 = i2 := by
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have hf1 : ((extractPosPairs u).map Prod.fst)[i1]'(by simpa using hi1) = p := by
            rw [List.getElem_map, he1]
          have hf2 : ((extractPosPairs u).map Prod.fst)[i2]'(by simpa using hi2) = p := by
            rw [List.getElem_map, he2]
          exact congrArg Fin.val (@hinj ⟨i1, by simpa using hi1⟩ ⟨i2, by simpa using hi2⟩
            (hf1.trans hf2.symm))
        subst hi_eq
        have hcontr := he1.symm.trans he2
        cases bit <;> simp at hcontr
      · rw [topEmptyBotNonemptyBranch_startState] at hacc
        obtain ⟨h1, h2⟩ := (topEmptyBotNonemptyBranch_spec 3 (by decide) hu3 hv3).mp hacc
        exact h2 (hdom3_eq ▸ h1)
      · rw [topNonemptyBotEmptyBranch_startState] at hacc
        obtain ⟨h1, h2⟩ := (topNonemptyBotEmptyBranch_spec 3 (by decide) hu3 hv3).mp hacc
        exact h1 (hdom3_eq.trans h2)
      · rw [dupTopBranch_startState] at hacc
        exact (dupTopBranch_spec 3 (by decide) hu3).mp hacc hdom3_nodup
      · rw [dupBotBranch_startState] at hacc
        exact (dupBotBranch_spec 3 (by decide) hu3 hv3).mp hacc (hdom3_eq ▸ hdom3_nodup)
      · rw [headMismatchBranch_startState] at hacc
        obtain ⟨a, b, ha, hb, hne⟩ := (headMismatchBranch_spec 3 (by decide) hu3 hv3).mp hacc
        change (extractAfter 3 u).head? = some a at ha
        change (extractAfter 3 v).head? = some b at hb
        rw [hdom3_eq, hb] at ha; exact hne (Option.some.inj ha.symm)
      · rw [lastMismatchBranch_startState] at hacc
        obtain ⟨a, b, ha, hb, hne⟩ := (lastMismatchBranch_spec 3 (by decide) hu3 hv3).mp hacc
        change (extractAfter 3 u).getLast? = some a at ha
        change (extractAfter 3 v).getLast? = some b at hb
        rw [hdom3_eq, hb] at ha; exact hne (Option.some.inj ha.symm)
      · rw [adjMismatchBranch_startState] at hacc
        obtain ⟨x, y, h1, h2⟩ :=
          (adjMismatchBranch_spec 3 (by decide) hu3 hv3 (hdom3_eq ▸ hdom3_nodup)).mp hacc
        exact h2 (hdom3_eq ▸ h1)
      · rw [topEmptyBotNonemptyBranch_startState] at hacc
        obtain ⟨h1, h2⟩ := (topEmptyBotNonemptyBranch_spec 4 (by decide) hu4 hv4).mp hacc
        exact h2 (hpos4_v ▸ hpos4_u ▸ h1)
      · rw [topNonemptyBotEmptyBranch_startState] at hacc
        obtain ⟨h1, h2⟩ := (topNonemptyBotEmptyBranch_spec 4 (by decide) hu4 hv4).mp hacc
        exact h1 (hpos4_u.trans (hpos4_v.symm.trans h2))
      · rw [dupTopBranch_startState] at hacc
        exact (dupTopBranch_spec 4 (by decide) hu4).mp hacc (hpos4_u ▸ hpos_nodup)
      · rw [dupBotBranch_startState] at hacc
        exact (dupBotBranch_spec 4 (by decide) hu4 hv4).mp hacc (hpos4_v ▸ hpos_nodup)
      · rw [headMismatchBranch_startState] at hacc
        obtain ⟨a, b, ha, hb, hne⟩ := (headMismatchBranch_spec 4 (by decide) hu4 hv4).mp hacc
        change (extractAfter 4 u).head? = some a at ha
        change (extractAfter 4 v).head? = some b at hb
        rw [hpos4_u] at ha; rw [hpos4_v, ha] at hb; exact hne (Option.some.inj hb)
      · rw [lastMismatchBranch_startState] at hacc
        obtain ⟨a, b, ha, hb, hne⟩ := (lastMismatchBranch_spec 4 (by decide) hu4 hv4).mp hacc
        change (extractAfter 4 u).getLast? = some a at ha
        change (extractAfter 4 v).getLast? = some b at hb
        rw [hpos4_u] at ha; rw [hpos4_v, ha] at hb; exact hne (Option.some.inj hb)
      · rw [adjMismatchBranch_startState] at hacc
        obtain ⟨x, y, h1, h2⟩ :=
          (adjMismatchBranch_spec 4 (by decide) hu4 hv4 (hpos4_v ▸ hpos_nodup)).mp hacc
        change Adjacent x y (extractAfter 4 u) at h1
        change ¬ Adjacent x y (extractAfter 4 v) at h2
        rw [hpos4_u] at h1; rw [hpos4_v] at h2; exact h2 h1
  · rintro ⟨w, hnot⟩
    rw [hunion w] at hnot
    have hw_ne : w ≠ [] := fun h => hnot (Or.inl h)
    have hnoB : ∀ B ∈ branches, ¬ B.Accepts B.startState 0 0 w := fun B hB hacc =>
      hnot (Or.inr ⟨hw_ne, B, hB, hacc⟩)
    have hvalid : ValidWord P w := by
      by_contra hnv
      have hmem : badSyntaxHLRA P ∈ branches := by simp [branches]
      have hacc : (badSyntaxHLRA P).Accepts (badSyntaxHLRA P).startState 0 0 w := by
        rw [badSyntaxHLRA_startState]; exact (badSyntaxHLRA_spec P w).mpr hnv
      exact hnoB _ hmem hacc
    rcases hvalid with ⟨bs₁, bs₂, hbs₁, hbs₂, hv₁, hv₂, rfl⟩
    set u := bs₁.flatMap (encodeBlock false P)
    set v := bs₂.flatMap (encodeBlock true P)
    obtain ⟨hu3, hu4, hup, hud, hexu3, hexu4, hexup, hexud⟩ :=
      clean_and_extract_half false P bs₁ hv₁
    obtain ⟨hv3, hv4, hvp, hvd, hexv3, hexv4, hexvp, hexvd⟩ := clean_and_extract_half true P bs₂ hv₂
    have hmatch_list : ∀ (m : Fin 5), m.1 ≠ 2 →
        (∀ B ∈ listMismatchBranches m, B ∈ branches) →
        CleanMarker m.1 u → CleanMarker m.1 v →
        extractAfter m.1 u = extractAfter m.1 v := by
      intro m hm2 hsub huM hvM
      have h1 := hnoB (topEmptyBotNonemptyBranch m) (hsub _ (by simp [listMismatchBranches]))
      have h2 := hnoB (topNonemptyBotEmptyBranch m) (hsub _ (by simp [listMismatchBranches]))
      have h4 := hnoB (dupBotBranch m) (hsub _ (by simp [listMismatchBranches]))
      have h5 := hnoB (headMismatchBranch m) (hsub _ (by simp [listMismatchBranches]))
      have h6 := hnoB (lastMismatchBranch m) (hsub _ (by simp [listMismatchBranches]))
      have h7 := hnoB (adjMismatchBranch m) (hsub _ (by simp [listMismatchBranches]))
      rw [topEmptyBotNonemptyBranch_startState] at h1
      rw [topNonemptyBotEmptyBranch_startState] at h2
      rw [dupBotBranch_startState] at h4
      rw [headMismatchBranch_startState] at h5
      rw [lastMismatchBranch_startState] at h6
      rw [adjMismatchBranch_startState] at h7
      have hEmpty : extractAfter m.1 u = [] ↔ extractAfter m.1 v = [] := by
        constructor
        · intro he
          by_contra hne
          exact h1 ((topEmptyBotNonemptyBranch_spec m hm2 huM hvM).mpr ⟨he, hne⟩)
        · intro he
          by_contra hne
          exact h2 ((topNonemptyBotEmptyBranch_spec m hm2 huM hvM).mpr ⟨hne, he⟩)
      have hNodup₂ : (extractAfter m.1 v).Nodup := by
        by_contra hnd
        exact h4 ((dupBotBranch_spec m hm2 huM hvM).mpr hnd)
      have hHead : ∀ (h₁ : extractAfter m.1 u ≠ []) (h₂ : extractAfter m.1 v ≠ []),
          (extractAfter m.1 u).head h₁ = (extractAfter m.1 v).head h₂ := by
        intro h₁ h₂
        by_contra hne
        exact h5 ((headMismatchBranch_spec m hm2 huM hvM).mpr
          ⟨_, _, List.head?_eq_some_head h₁, List.head?_eq_some_head h₂, hne⟩)
      have hLast : ∀ (h₁ : extractAfter m.1 u ≠ []) (h₂ : extractAfter m.1 v ≠ []),
          (extractAfter m.1 u).getLast h₁ = (extractAfter m.1 v).getLast h₂ := by
        intro h₁ h₂
        by_contra hne
        exact h6 ((lastMismatchBranch_spec m hm2 huM hvM).mpr
          ⟨_, _, List.getLast?_eq_some_getLast h₁, List.getLast?_eq_some_getLast h₂, hne⟩)
      have hAdj : ∀ x y, Adjacent x y (extractAfter m.1 u) → Adjacent x y (extractAfter m.1 v) := by
        intro x y hadj
        by_contra hna
        exact h7 ((adjMismatchBranch_spec m hm2 huM hvM hNodup₂).mpr ⟨x, y, hadj, hna⟩)
      exact list_eq_of_local_match hEmpty hNodup₂ hHead hLast hAdj
    have hdom3_eq : extractAfter 3 u = extractAfter 3 v :=
      hmatch_list 3 (by decide) (fun B hB => by simp [branches, hB]) hu3 hv3
    have hpos4_eq : extractAfter 4 u = extractAfter 4 v :=
      hmatch_list 4 (by decide) (fun B hB => by simp [branches, hB]) hu4 hv4
    have hdomP_eq : extractDomPairs u = extractDomPairs v := by
      refine list_pair_eq_of_fst_eq ?_ ?_
      · have h1 : (extractDomPairs u).map Prod.fst = extractAfter 3 u := by
          rw [hexud, hexu3, List.map_map]; rfl
        have h2 : (extractDomPairs v).map Prod.fst = extractAfter 3 v := by
          rw [hexvd, hexv3, List.map_map]; rfl
        rw [h1, h2, hdom3_eq]
      · intro a r₁ r₂ hm1 hm2
        by_contra hne
        have hmem : domIdxMismatchBranch P.length ∈ branches := by simp [branches]
        have hacc : (domIdxMismatchBranch P.length).Accepts
            (domIdxMismatchBranch P.length).startState 0 0 (u ++ 2 :: v) := by
          rw [domIdxMismatchBranch_startState]
          exact (domIdxMismatchBranch_spec P.length hud hvd).mpr ⟨a, r₁, r₂, hm1, hm2, hne⟩
        exact hnoB _ hmem hacc
    have hposP_eq : extractPosPairs u = extractPosPairs v := by
      refine list_pair_eq_of_fst_eq ?_ ?_
      · have h1 : (extractPosPairs u).map Prod.fst = extractAfter 4 u := by
          rw [hexup, flatMap_zip_fst bs₁ EncBlock.posIds (fun b => sideStr false P b.domIdx)
            (fun b hb => (hv₁ b hb).2.2.1), hexu4]
        have h2 : (extractPosPairs v).map Prod.fst = extractAfter 4 v := by
          rw [hexvp, flatMap_zip_fst bs₂ EncBlock.posIds (fun b => sideStr true P b.domIdx)
            (fun b hb => (hv₂ b hb).2.2.1), hexv4]
        rw [h1, h2, hpos4_eq]
      · intro p b1 b2 hm1 hm2
        by_contra hne
        have hb2 : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
        subst hb2
        have hmem : posBitMismatchBranch ∈ branches := by simp [branches]
        have hacc : posBitMismatchBranch.Accepts posBitMismatchBranch.startState 0 0
            (u ++ 2 :: v) := by
          rw [posBitMismatchBranch_startState]
          exact (posBitMismatchBranch_spec hup hvp).mpr ⟨p, b1, hm1, hm2⟩
        exact hnoB _ hmem hacc
    -- Extract the shared nonempty domino index sequence `is : List (Fin P.length)`
    have hidx_eq : bs₁.map EncBlock.domIdx = bs₂.map EncBlock.domIdx := by
      have := congrArg (List.map Prod.snd) hdomP_eq
      rw [hexud, hexvd, List.map_map, List.map_map] at this
      exact this
    let is : List (Fin P.length) :=
      bs₁.attach.map fun ⟨b, hb⟩ => ⟨b.domIdx, (hv₁ b hb).2.1⟩
    have his_ne : is ≠ [] := by
      intro h
      have : bs₁.length = 0 := by simpa [is] using congrArg List.length h
      exact hbs₁ (List.eq_nil_of_length_eq_zero this)
    have htops : tops (is.map P.get) = (extractPosPairs u).map Prod.snd := by
      rw [tops_eq_flatMap, hexup, flatMap_zip_snd bs₁ EncBlock.posIds
        (fun b => sideStr false P b.domIdx) (fun b hb => (hv₁ b hb).2.2.1)]
      simp only [is, List.flatMap_map]
      rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map]
      congr 1
      simp
    have hbots : bottoms (is.map P.get) = (extractPosPairs v).map Prod.snd := by
      rw [bottoms_eq_flatMap, hexvp, flatMap_zip_snd bs₂ EncBlock.posIds
        (fun b => sideStr true P b.domIdx) (fun b hb => (hv₂ b hb).2.2.1)]
      have hseq :
          is.map (fun i => sideStr true P i.1) = bs₂.map (fun b => sideStr true P b.domIdx) := by
        have hvals : is.map Fin.val = bs₂.map EncBlock.domIdx := by
          rw [← hidx_eq]
          simp [is]
        have := congrArg (List.map (sideStr true P)) hvals
        simpa [List.map_map, Function.comp_def] using this
      rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map, hseq]
    rw [solvable_iff_exists_indices]
    exact ⟨is, his_ne, by rw [htops, hbots, hposP_eq]⟩

/-- The PCP-to-RA universality reduction `pcpToRA` is primitive recursive. -/
theorem primrec_pcpToRA : Primrec pcpToRA := by
  have hlist : Primrec (fun P : List (Domino Bool) =>
      [badSyntaxHLRA P, domIdxMismatchBranch P.length, posBitMismatchBranch] ++
        listMismatchBranches 3 ++ listMismatchBranches 4) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_cons.comp primrec_badSyntaxHLRA <|
          Primrec.list_cons.comp (primrec_domIdxMismatchBranch.comp Primrec.list_length) <|
            Primrec.list_cons.comp (Primrec.const posBitMismatchBranch) (Primrec.const []))
        (Primrec.const (listMismatchBranches 3)))
      (Primrec.const (listMismatchBranches 4))
  exact primrec_compileHLRA.comp ((primrec_hlra_union true).comp hlist)

/-- Unconditional undecidability of the register automaton universality problem
(Neven–Schwentick–Vianu, ACM TOCL 2004, Theorem 5.1), proved under standard Lean axioms. -/
theorem not_computablePred_raUniversality : ¬ ComputablePred RAUniversalityProblem := by
  intro hcomp
  have hnot : ComputablePred (fun I : FinRAInstance => ¬ RAUniversalityProblem I) := hcomp.not
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀
      (fun I : FinRAInstance => ¬ RAUniversalityProblem I) :=
    ⟨pcpToRA, primrec_pcpToRA.to_comp, solvable_iff_not_raUniversality⟩
  exact not_computablePred_solvable_bool (hnot.computable_of_manyOneReducible hred)

end Papers.arxiv_2203_11826
