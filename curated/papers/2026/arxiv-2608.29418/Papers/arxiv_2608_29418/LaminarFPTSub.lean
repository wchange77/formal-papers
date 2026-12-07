module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.LaminarCapped
public import Papers.arxiv_2608_29418.ProperXP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Section 4: Polynomial-Time Subroutines for the Capped Laminar DP

Establishes polynomial-time multi-tape Turing-machine computability of all primitive operations
and capped single-step transitions used by the Section 4 laminar-interval dynamic program
(`arXiv:2608.29418`, `main.tex:610–745`): window sorting, forest parent/children/roots/private
capacities, profile operations, `boundedAllocListsCapped`, `mergeProfileTableCapped`,
`combineProfileTablesCapped`, and `stepLaminarJobCapped`.

## Main results

* `computableInPolyTime_sortedWindows`, `computableInPolyTime_childrenOf`,
  `computableInPolyTime_rootsOf`, `computableInPolyTime_privateCap`: forest construction.
* `computableInPolyTime_boundedAllocListsCapped`, `computableInPolyTime_mergeProfileTableCapped`,
  `computableInPolyTime_combineProfileTablesCapped`, `computableInPolyTime_stepLaminarJobCapped`:
  capped table transitions.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Polynomial-time subroutines for windows, forest structure, and profile operations -/

private theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encList encUnary) (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (list := id) (init := fun _ ↦ (0 : ℕ)) (step := fun s a ↦ s + a)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary))
    (invariant := fun l consumed s ↦ s ≤ consumed.length * (encList encUnary l).length)
    (hbase := fun _ ↦ Nat.zero_le _)
    (hpreserve := fun l consumed s a hpref hs ↦ by
      have ha_le : a ≤ (encList encUnary l).length := by
        simpa [encUnary_apply] using SizedListEncoding.length_elem_le (encA := encUnary)
          (encL := encList encUnary) l a (hpref.subset (by simp))
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    (size := fun l ↦ l.length * (encList encUnary l).length)
    (hsize := ((ComputableInPolyTime.length_list encUnary).polyBounded).mul
      (PolyBounded.self (size := fun l ↦ (encList encUnary l).length)))
    (hbound := fun l consumed s hpref hs ↦ by
      simpa [encUnary_apply] using hs.trans (Nat.mul_le_mul_right _ hpref.length_le))
  exact hfold.1.of_enc_eq fun l ↦ congrArg encUnary <| by
    have hsum : ∀ (xs : List ℕ) (acc : ℕ), xs.foldl (· + ·) acc = acc + xs.sum := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons x rest ih => intro acc; simp only [List.foldl_cons, ih, List.sum_cons]; omega
    simpa using (hsum l 0).symm

/-- `winLen` is polynomial-time from binary endpoints to binary `ℕ`. -/
theorem computableInPolyTime_winLen :
    ComputableInPolyTime winLen (encPair encIntBin encIntBin) encNat := by
  have hd := ComputableInPolyTime.snd encIntBin encIntBin
  have hr := ComputableInPolyTime.fst encIntBin encIntBin
  have h := ComputableInPolyTime.intBin_toNat.comp'
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_sub' hd hr)
      (ComputableInPolyTime.const (1 : ℤ)))
  exact h.of_enc_eq fun w ↦ congrArg encNat (winLen_eq w)

/-- `isStrictSubWin` is polynomial-time on binary window pairs. -/
theorem computableInPolyTime_isStrictSubWin :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ isStrictSubWin p.1 p.2)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encBool := by
  let encW := encPair encIntBin encIntBin
  have ha := ComputableInPolyTime.fst encW encW
  have hb := ComputableInPolyTime.snd encW encW
  have ha1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp' ha
  have ha2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp' ha
  have hb1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp' hb
  have hb2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp' hb
  have h1 := ComputableInPolyTime.intBin_le' hb1 ha1
  have h2 := ComputableInPolyTime.intBin_le' ha2 hb2
  have h3 := ComputableInPolyTime.intBin_lt' hb1 ha1
  have h4 := ComputableInPolyTime.intBin_lt' ha2 hb2
  exact ((h1.bool_and' h2).bool_and' (h3.bool_or' h4)).of_enc_eq fun p ↦ congrArg encBool <| by
    rw [isStrictSubWin_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    tauto

/-- `winLe` is polynomial-time on binary window pairs. -/
theorem computableInPolyTime_winLe :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ winLe p.1 p.2)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encBool := by
  let encW := encPair encIntBin encIntBin
  have ha := ComputableInPolyTime.fst encW encW
  have hb := ComputableInPolyTime.snd encW encW
  have ha1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp' ha
  have ha2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp' ha
  have hb1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp' hb
  have hb2 := (ComputableInPolyTime.snd encIntBin encIntBin).comp' hb
  have hda := ComputableInPolyTime.intBin_sub' ha2 ha1
  have hdb := ComputableInPolyTime.intBin_sub' hb2 hb1
  have h1 := ComputableInPolyTime.intBin_lt' hda hdb
  have h2 := ComputableInPolyTime.beq hda hdb
  have h3 := ComputableInPolyTime.intBin_lt' ha1 hb1
  have h4 := ComputableInPolyTime.beq ha1 hb1
  have h5 := ComputableInPolyTime.intBin_le' ha2 hb2
  exact (h1.bool_or' (h2.bool_and' (h3.bool_or' (h4.bool_and' h5)))).of_enc_eq fun p ↦
    congrArg encBool <| by
      rw [winLe_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- `dedupWin` is polynomial-time on lists of binary windows. -/
theorem computableInPolyTime_dedupWin :
    ComputableInPolyTime dedupWin
      (encList (encPair encIntBin encIntBin)) (encList (encPair encIntBin encIntBin)) := by
  let encW := encPair encIntBin encIntBin
  let encL := encList encW
  have hstep : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × (ℤ × ℤ) ↦ if p.1.contains p.2 then p.1 else p.1 ++ [p.2])
      (encPair encL encW) encL := by
    have hacc := ComputableInPolyTime.fst encL encW
    have hw := ComputableInPolyTime.snd encL encW
    have hcont := computableInPolyTime_listContains encW
    have hsing := (ComputableInPolyTime.cons encW).comp' (hw.prod (ComputableInPolyTime.const []))
    have happ := (ComputableInPolyTime.listAppend encW).comp' (hacc.prod hsing)
    exact hcont.ite hacc happ
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encL) (encA := encW) (encB := encL) (encL := encL)
    (list := id) (init := fun _ ↦ ([] : List (ℤ × ℤ)))
    (step := fun acc w ↦ if acc.contains w then acc else acc ++ [w])
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
    (invariant := fun l consumed acc ↦ acc.length ≤ consumed.length ∧ ∀ w ∈ acc, w ∈ l)
    (hbase := fun _ ↦ ⟨le_rfl, by simp⟩)
    (hpreserve := fun l consumed acc w hpref ⟨hlen, hmem⟩ ↦ by
      split_ifs
      · exact ⟨hlen.trans (by simp), hmem⟩
      · refine ⟨by simp; omega, fun z hz ↦ ?_⟩
        rcases List.mem_append.mp hz with h1 | h2
        · exact hmem z h1
        · rw [List.mem_singleton] at h2; subst h2; exact hpref.subset (by simp))
    (size := fun l ↦ l.length * (2 * (encL l).length + 1))
    (hsize := ((ComputableInPolyTime.length_list encW).polyBounded).mul
      (((PolyBounded.const 2).mul (PolyBounded.self (size := fun l ↦ (encL l).length))).add
        (PolyBounded.const 1)))
    (hbound := fun l consumed acc hpref ⟨hlen, hmem⟩ ↦ by
      have h1 := length_encList_le encW acc (b := (encL l).length) fun w hw ↦
        SizedListEncoding.length_elem_le (encA := encW) (encL := encL) l w (hmem w hw)
      exact h1.trans (Nat.mul_le_mul_right _ (hlen.trans hpref.length_le)))
  exact hfold.1.of_enc_eq fun l ↦ congrArg encL (dedupWin_eq l)

/-- `sortedWindows` is polynomial-time on lists of binary jobs. -/
theorem computableInPolyTime_sortedWindows :
    ComputableInPolyTime sortedWindows (encList encJob)
      (encList (encPair encIntBin encIntBin)) := by
  let encW := encPair encIntBin encIntBin
  have hmap : ComputableInPolyTime (fun jobs : List Job ↦ jobs.map fun j ↦ (j.release, j.deadline))
      (encList encJob) (encList encW) :=
    ComputableInPolyTime.mapWith
      ((computableInPolyTime_job_release.comp' (ComputableInPolyTime.snd encBool encJob)).prod
        (computableInPolyTime_job_deadline.comp' (ComputableInPolyTime.snd encBool encJob)))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  have hsort := computableInPolyTime_insertSort encW computableInPolyTime_winLe
  exact (hsort.comp' (computableInPolyTime_dedupWin.comp' hmap)).of_enc_eq fun jobs ↦
    congrArg (encList encW) (sortedWindows_eq jobs)

private def parentCandList (W : List (ℤ × ℤ)) (v : ℕ) : List ℕ :=
  (List.range W.length).filter fun z ↦ isStrictSubWin (W.getD v (0, 0)) (W.getD z (0, 0))

private theorem computableInPolyTime_parentCandList :
    ComputableInPolyTime (fun p : List (ℤ × ℤ) × ℕ ↦ parentCandList p.1 p.2)
      (encPair (encList (encPair encIntBin encIntBin)) encUnary) (encList encUnary) := by
  let encW := encPair encIntBin encIntBin
  let encP := encPair (encList encW) encUnary
  have hW := ComputableInPolyTime.fst (encList encW) encUnary
  have hv := ComputableInPolyTime.snd (encList encW) encUnary
  have hrange : ComputableInPolyTime (fun p : List (ℤ × ℤ) × ℕ ↦ List.range p.1.length)
      encP (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      ((ComputableInPolyTime.length_list encW).comp' hW)).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have htest : ComputableInPolyTime
      (fun r : (List (ℤ × ℤ) × ℕ) × ℕ ↦
        isStrictSubWin (r.1.1.getD r.1.2 (0, 0)) (r.1.1.getD r.2 (0, 0)))
      (encPair encP encUnary) encBool := by
    have h1 := ComputableInPolyTime.fst encP encUnary
    have hz := ComputableInPolyTime.snd encP encUnary
    have hgetV := ComputableInPolyTime.listGetDWithInput (hW.comp' h1) (hv.comp' h1) (0, 0)
    have hgetZ := ComputableInPolyTime.listGetDWithInput (hW.comp' h1) hz (0, 0)
    exact (computableInPolyTime_isStrictSubWin.comp' (hgetV.prod hgetZ)).of_enc_eq
      fun _ ↦ congrArg encBool rfl
  exact (ComputableInPolyTime.filterWithInput
    (test := fun (p : List (ℤ × ℤ) × ℕ) (z : ℕ) ↦
      isStrictSubWin (p.1.getD p.2 (0, 0)) (p.1.getD z (0, 0)))
    hrange htest).of_enc_eq fun _ ↦ congrArg (encList encUnary) (by unfold parentCandList; rfl)

/-- `childrenOf` is polynomial-time on binary windows and unary node index. -/
theorem computableInPolyTime_childrenOf :
    ComputableInPolyTime (fun p : List (ℤ × ℤ) × ℕ ↦ childrenOf p.1 p.2)
      (encPair (encList (encPair encIntBin encIntBin)) encUnary) (encList encUnary) := by
  let encW := encPair encIntBin encIntBin
  let encP := encPair (encList encW) encUnary
  have hW := ComputableInPolyTime.fst (encList encW) encUnary
  have hu := ComputableInPolyTime.snd (encList encW) encUnary
  have hrange : ComputableInPolyTime (fun p : List (ℤ × ℤ) × ℕ ↦ List.range p.2)
      encP (encList encUnary) :=
    (computableInPolyTime_listRange.comp' hu).of_enc_eq fun _ ↦ congrArg (encList encUnary) rfl
  have htest : ComputableInPolyTime
      (fun r : (List (ℤ × ℤ) × ℕ) × ℕ ↦ (parentOf r.1.1 r.2 == some r.1.2))
      (encPair encP encUnary) encBool := by
    have h1 := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hcands := computableInPolyTime_parentCandList.comp' ((hW.comp' h1).prod hv)
    have hpos := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
      ((ComputableInPolyTime.length_list encUnary).comp' hcands)
    have hhd := (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp'
      hcands
    have heq := ComputableInPolyTime.unary_eq' hhd (hu.comp' h1)
    exact (hpos.bool_and' heq).of_enc_eq fun r ↦ congrArg encBool <| by
      rw [parentOf_eq]
      change ((parentCandList r.1.1 r.2).head? == some r.1.2) =
        (decide (0 < (parentCandList r.1.1 r.2).length) &&
          decide ((parentCandList r.1.1 r.2).headD 0 = r.1.2))
      cases parentCandList r.1.1 r.2 with
      | nil => simp
      | cons a rest =>
        simp only [List.head?_cons, List.length_cons, Nat.zero_lt_succ, decide_true,
          List.headD_cons, Bool.true_and]
        by_cases h : a = r.1.2 <;> simp [h]
  exact (ComputableInPolyTime.filterWithInput
    (test := fun (p : List (ℤ × ℤ) × ℕ) (v : ℕ) ↦ parentOf p.1 v == some p.2)
    hrange htest).of_enc_eq fun p ↦ congrArg (encList encUnary) (childrenOf_eq p.1 p.2)

/-- `rootsOf` is polynomial-time on lists of binary windows. -/
theorem computableInPolyTime_rootsOf :
    ComputableInPolyTime rootsOf (encList (encPair encIntBin encIntBin)) (encList encUnary) := by
  let encW := encPair encIntBin encIntBin
  have hrange : ComputableInPolyTime (fun W : List (ℤ × ℤ) ↦ List.range W.length)
      (encList encW) (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      (ComputableInPolyTime.length_list encW)).of_enc_eq fun _ ↦ congrArg (encList encUnary) rfl
  have htest : ComputableInPolyTime (fun r : List (ℤ × ℤ) × ℕ ↦ (parentOf r.1 r.2).isNone)
      (encPair (encList encW) encUnary) encBool := by
    have hlen0 := ComputableInPolyTime.unary_eq'
      ((ComputableInPolyTime.length_list encUnary).comp' computableInPolyTime_parentCandList)
      (ComputableInPolyTime.const 0)
    exact hlen0.of_enc_eq fun r ↦ congrArg encBool <| by
      rw [parentOf_eq]
      change (parentCandList r.1 r.2).head?.isNone = _
      cases parentCandList r.1 r.2 <;> simp
  exact (ComputableInPolyTime.filterWithInput
    (test := fun (W : List (ℤ × ℤ)) (v : ℕ) ↦ (parentOf W v).isNone)
    hrange htest).of_enc_eq fun W ↦ congrArg (encList encUnary) (rootsOf_eq W)

/-- `privateCap` is polynomial-time from binary windows and unary node index to binary `ℕ`. -/
theorem computableInPolyTime_privateCap :
    ComputableInPolyTime (fun p : List (ℤ × ℤ) × ℕ ↦ privateCap p.1 p.2)
      (encPair (encList (encPair encIntBin encIntBin)) encUnary) encNat := by
  let encW := encPair encIntBin encIntBin
  let encP := encPair (encList encW) encUnary
  have hW := ComputableInPolyTime.fst (encList encW) encUnary
  have hu := ComputableInPolyTime.snd (encList encW) encUnary
  have hlenU := computableInPolyTime_winLen.comp'
    (ComputableInPolyTime.listGetDWithInput hW hu (0, 0))
  have hmapCh : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × ℕ ↦ (childrenOf p.1 p.2).map fun v ↦ winLen (p.1.getD v (0, 0)))
      encP (encList encNat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_winLen.comp'
        (ComputableInPolyTime.listGetDWithInput
          (hW.comp' (ComputableInPolyTime.fst encP encUnary))
          (ComputableInPolyTime.snd encP encUnary) (0, 0)))
      ComputableInPolyTime.id' computableInPolyTime_childrenOf
  have hsumCh := ComputableInPolyTime.binary_sum.comp' hmapCh
  exact (ComputableInPolyTime.binary_sub' hlenU hsumCh).of_enc_eq fun p ↦
    congrArg encNat (privateCap_eq p.1 p.2)

/-- `emptySlotProfile` is polynomial-time on unary `(m, a)`. -/
theorem computableInPolyTime_emptySlotProfile :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ emptySlotProfile p.1 p.2)
      (encPair encUnary encUnary) (encList encUnary) := by
  have hm := ComputableInPolyTime.fst encUnary encUnary
  have ha := ComputableInPolyTime.snd encUnary encUnary
  have hzeros : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (List.range p.1).map fun _ ↦ (0 : ℕ))
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.mapWith (encP := encBool) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const false)
      (computableInPolyTime_listRange.comp' hm)
  have hsing := (ComputableInPolyTime.cons encUnary).comp'
    (ha.prod (ComputableInPolyTime.const []))
  exact ((ComputableInPolyTime.listAppend encUnary).comp' (hzeros.prod hsing)).of_enc_eq fun p ↦
    congrArg (encList encUnary) <| by
      rw [emptySlotProfile_eq]
      congr 1
      rw [List.map_const', List.length_range]

/-- `addProfiles` is polynomial-time on unary profile pairs. -/
theorem computableInPolyTime_addProfiles :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ addProfiles p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  have hzip := ComputableInPolyTime.zip encUnary encUnary
  have hmap := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.fst encUnary encUnary).comp'
        (ComputableInPolyTime.snd encBool (encPair encUnary encUnary)))
      ((ComputableInPolyTime.snd encUnary encUnary).comp'
        (ComputableInPolyTime.snd encBool (encPair encUnary encUnary))))
    (ComputableInPolyTime.const false) hzip
  exact hmap.of_enc_eq fun p ↦ congrArg (encList encUnary) <| by
    rw [addProfiles_eq]
    have hzw : ∀ (a b : List ℕ), List.zipWith (· + ·) a b = (a.zip b).map fun q ↦ q.1 + q.2 := by
      intro a; induction a with
      | nil => intro b; cases b <;> rfl
      | cons x xs ih => intro b; cases b with
        | nil => rfl
        | cons y ys => simp [ih ys]
    exact hzw p.1 p.2

/-- `applyAlloc` is polynomial-time on unary profile and allocation vector. -/
theorem computableInPolyTime_applyAlloc :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ applyAlloc p.1 p.2)
      (encPair (encList encUnary) (encList encUnary)) (encList encUnary) := by
  let encP := encPair (encList encUnary) (encList encUnary)
  have hh := ComputableInPolyTime.fst (encList encUnary) (encList encUnary)
  have ha := ComputableInPolyTime.snd (encList encUnary) (encList encUnary)
  have hrange : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ List.range p.1.length)
      encP (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      ((ComputableInPolyTime.length_list encUnary).comp' hh)).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hbody : ComputableInPolyTime
      (fun r : (List ℕ × List ℕ) × ℕ ↦
        if r.2 = 0 then r.1.1.getD 0 0 + r.1.2.getD 0 0
        else r.1.1.getD r.2 0 - r.1.2.getD (r.2 - 1) 0 + r.1.2.getD r.2 0)
      (encPair encP encUnary) encUnary := by
    have h1 := ComputableInPolyTime.fst encP encUnary
    have hc := ComputableInPolyTime.snd encP encUnary
    have hh' := hh.comp' h1
    have ha' := ha.comp' h1
    have hc0 := ComputableInPolyTime.unary_eq' hc (ComputableInPolyTime.const 0)
    have h0 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.listGetDWithInput hh' (ComputableInPolyTime.const 0) 0)
      (ComputableInPolyTime.listGetDWithInput ha' (ComputableInPolyTime.const 0) 0)
    have hcm1 := ComputableInPolyTime.unary_sub' hc (ComputableInPolyTime.const 1)
    have hnz := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.listGetDWithInput hh' hc 0)
        (ComputableInPolyTime.listGetDWithInput ha' hcm1 0))
      (ComputableInPolyTime.listGetDWithInput ha' hc 0)
    exact (hc0.ite h0 hnz).of_enc_eq fun r ↦ congrArg encUnary <| by
      by_cases h : r.2 = 0 <;> simp [h]
  exact (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hrange).of_enc_eq fun p ↦
    congrArg (encList encUnary) (applyAlloc_eq p.1 p.2)

/-! ### Polynomial-time computability of the capped DP stages -/

/-- `boundedAllocPartialsCapped` is polynomial-time when `cap`, `target`, and `caps` are unary. -/
theorem computableInPolyTime_boundedAllocPartialsCapped :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ ↦ boundedAllocPartialsCapped q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary))
      (encList (encPair (encList encUnary) encUnary)) := by
  let encPar := encPair encUnary encUnary
  let encIn := encPair encPar (encList encUnary)
  let encElem := encPair (encList encUnary) encUnary
  let encAcc := encList encElem
  let stepFn : (ℕ × ℕ) → List (List ℕ × ℕ) → ℕ → List (List ℕ × ℕ) :=
    fun par acc c ↦
      ((List.range (min c par.2 + 1)).flatMap fun a ↦
        (acc.filter fun p ↦ decide (p.2 + a ≤ par.2)).map fun p ↦ (a :: p.1, p.2 + a)).take par.1
  have hstep : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℕ × ℕ)) × ℕ ↦
      stepFn q.1.1 q.1.2 q.2) (encPair (encPair encPar encAcc) encUnary) encAcc := by
    let encQ := encPair (encPair encPar encAcc) encUnary
    have hpar := (ComputableInPolyTime.fst encPar encAcc).comp'
      (ComputableInPolyTime.fst (encPair encPar encAcc) encUnary)
    have hcap := (ComputableInPolyTime.fst encUnary encUnary).comp' hpar
    have htar := (ComputableInPolyTime.snd encUnary encUnary).comp' hpar
    have hacc := (ComputableInPolyTime.snd encPar encAcc).comp'
      (ComputableInPolyTime.fst (encPair encPar encAcc) encUnary)
    have hc := ComputableInPolyTime.snd (encPair encPar encAcc) encUnary
    have hmin : ComputableInPolyTime (fun q ↦ min q.2 q.1.1.2) encQ encUnary :=
      ComputableInPolyTime.unary_min.comp' (hc.prod htar)
    have hrangeA : ComputableInPolyTime (fun q ↦ List.range (min q.2 q.1.1.2 + 1))
        encQ (encList encUnary) :=
      (computableInPolyTime_listRange.comp'
        (ComputableInPolyTime.unary_add' hmin (ComputableInPolyTime.const 1))).of_enc_eq
        fun _ ↦ congrArg (encList encUnary) rfl
    have hinner : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (List ℕ × ℕ)) × ℕ) × ℕ ↦
          (r.1.1.2.filter fun p ↦ decide (p.2 + r.2 ≤ r.1.1.1.2)).map fun p ↦
            (r.2 :: p.1, p.2 + r.2))
        (encPair encQ encUnary) encAcc := by
      let encR := encPair encQ encUnary
      have hr1 := ComputableInPolyTime.fst encQ encUnary
      have ha := ComputableInPolyTime.snd encQ encUnary
      have hfiltTest : ComputableInPolyTime
          (fun s : ((((ℕ × ℕ) × List (List ℕ × ℕ)) × ℕ) × ℕ) × (List ℕ × ℕ) ↦
            decide (s.2.2 + s.1.2 ≤ s.1.1.1.1.2))
          (encPair encR encElem) encBool :=
        ComputableInPolyTime.unary_le'
          (ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp'
              (ComputableInPolyTime.snd encR encElem))
            (ha.comp' (ComputableInPolyTime.fst encR encElem)))
          ((htar.comp' hr1).comp' (ComputableInPolyTime.fst encR encElem))
      have hfilt := ComputableInPolyTime.filterWithInput
        (test := fun (r : (((ℕ × ℕ) × List (List ℕ × ℕ)) × ℕ) × ℕ) (p : List ℕ × ℕ) ↦
          decide (p.2 + r.2 ≤ r.1.1.1.2))
        (hacc.comp' hr1) hfiltTest
      have hmapBody : ComputableInPolyTime
          (fun s : ((((ℕ × ℕ) × List (List ℕ × ℕ)) × ℕ) × ℕ) × (List ℕ × ℕ) ↦
            (s.1.2 :: s.2.1, s.2.2 + s.1.2))
          (encPair encR encElem) encElem :=
        ((ComputableInPolyTime.cons encUnary).comp'
          ((ha.comp' (ComputableInPolyTime.fst encR encElem)).prod
            ((ComputableInPolyTime.fst (encList encUnary) encUnary).comp'
              (ComputableInPolyTime.snd encR encElem)))).prod
          (ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp'
              (ComputableInPolyTime.snd encR encElem))
            (ha.comp' (ComputableInPolyTime.fst encR encElem)))
      exact ComputableInPolyTime.mapWith hmapBody ComputableInPolyTime.id' hfilt
    have hflat := ComputableInPolyTime.flatMapWithInput
      (f := fun q a ↦
        (q.1.2.filter fun p ↦ decide (p.2 + a ≤ q.1.1.2)).map fun p ↦ (a :: p.1, p.2 + a))
      hrangeA hinner
    exact (ComputableInPolyTime.listTakeWithInput hflat hcap).of_enc_eq fun _ ↦ congrArg encAcc rfl
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encAcc) (encL := encList encUnary)
    (par := Prod.fst)
    (list := fun q ↦ q.2.reverse)
    (init := fun q ↦ ([([], 0)] : List (List ℕ × ℕ)).take q.1.1)
    (step := stepFn)
    (ComputableInPolyTime.fst encPar (encList encUnary))
    ((ComputableInPolyTime.listReverse encUnary).comp'
      (ComputableInPolyTime.snd encPar (encList encUnary)))
    (ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.const [([], 0)])
      ((ComputableInPolyTime.fst encUnary encUnary).comp'
        (ComputableInPolyTime.fst encPar (encList encUnary))))
    hstep
    (invariant := fun q consumed acc ↦
      acc.length ≤ q.1.1 ∧
      ∀ p ∈ acc, p.1.length ≤ consumed.length ∧ p.2 ≤ q.1.2 ∧ ∀ x ∈ p.1, x ≤ q.1.2)
    (hbase := fun q ↦ ⟨List.length_take_le _ _, fun p hp ↦ by
      have hm := List.mem_of_mem_take hp; rw [List.mem_singleton] at hm; subst hm
      exact ⟨le_rfl, Nat.zero_le _, by simp⟩⟩)
    (hpreserve := fun q consumed acc c _ ⟨_, hinv⟩ ↦ by
      refine ⟨List.length_take_le _ _, fun p hp ↦ ?_⟩
      obtain ⟨a, ha, hmap⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hp)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hrmem, hrle⟩ := List.mem_filter.mp hr
      obtain ⟨hrlen, _, hrx⟩ := hinv r hrmem
      have ha_le : a ≤ q.1.2 :=
        (Nat.lt_succ_iff.mp (List.mem_range.mp ha)).trans (Nat.min_le_right _ _)
      refine ⟨by simp; omega, of_decide_eq_true hrle, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha_le
      · exact hrx x hx')
    (size := fun q ↦ q.1.1 * (2 * (2 * (q.2.length * (2 * q.1.2 + 1)) + 1 + q.1.2) + 1))
    (hsize := by
      have hcap := ((ComputableInPolyTime.fst encUnary encUnary).comp'
        (ComputableInPolyTime.fst encPar (encList encUnary))).polyBounded
      have htar := ((ComputableInPolyTime.snd encUnary encUnary).comp'
        (ComputableInPolyTime.fst encPar (encList encUnary))).polyBounded
      have hlen := ((ComputableInPolyTime.length_list encUnary).comp'
        (ComputableInPolyTime.snd encPar (encList encUnary))).polyBounded
      have helem := (((PolyBounded.const 2).mul
        (hlen.mul (((PolyBounded.const 2).mul htar).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1)).add htar
      exact hcap.mul (((PolyBounded.const 2).mul helem).add (PolyBounded.const 1)))
    (hbound := fun q consumed acc hpref ⟨hlen, hinv⟩ ↦ by
      have hcons_le : consumed.length ≤ q.2.length := by
        simpa [List.length_reverse] using hpref.length_le
      refine (length_encList_le encElem acc
        (b := 2 * (q.2.length * (2 * q.1.2 + 1)) + 1 + q.1.2) fun p hp ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨hplen, hp2, hpx⟩ := hinv p hp
      rw [length_encPair]
      have h1 : (encList encUnary p.1).length ≤ q.2.length * (2 * q.1.2 + 1) := by
        have h := length_encList_le encUnary p.1 (b := q.1.2) fun x hx ↦ by
          simpa [encUnary_apply] using hpx x hx
        exact h.trans (Nat.mul_le_mul_right _ (hplen.trans hcons_le))
      simp only [encUnary_apply, List.length_replicate]
      omega)
  exact hfold.1.of_enc_eq fun q ↦ congrArg encAcc (boundedAllocPartialsCapped_eq q.1.1 q.1.2 q.2)

/-- `boundedAllocListsCapped` is polynomial-time when `cap`, `caps`, and `target` are unary. -/
theorem computableInPolyTime_boundedAllocListsCapped :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ ↦ boundedAllocListsCapped q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList (encList encUnary)) := by
  let encIn := encPair (encPair encUnary (encList encUnary)) encUnary
  let encElem := encPair (encList encUnary) encUnary
  have hcap := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp'
    (ComputableInPolyTime.fst (encPair encUnary (encList encUnary)) encUnary)
  have hcaps := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp'
    (ComputableInPolyTime.fst (encPair encUnary (encList encUnary)) encUnary)
  have htar := ComputableInPolyTime.snd (encPair encUnary (encList encUnary)) encUnary
  have hpart := computableInPolyTime_boundedAllocPartialsCapped.comp' ((hcap.prod htar).prod hcaps)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (q : (ℕ × List ℕ) × ℕ) (p : List ℕ × ℕ) ↦ decide (p.2 = q.2))
    hpart
    (ComputableInPolyTime.unary_eq'
      ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp'
        (ComputableInPolyTime.snd encIn encElem))
      (htar.comp' (ComputableInPolyTime.fst encIn encElem)))
  have hmap := ComputableInPolyTime.mapWith
    ((ComputableInPolyTime.fst (encList encUnary) encUnary).comp'
      (ComputableInPolyTime.snd encBool encElem))
    (ComputableInPolyTime.const false) hfilt
  exact hmap.of_enc_eq fun q ↦ congrArg (encList (encList encUnary))
    (boundedAllocListsCapped_eq q.1.1 q.1.2 q.2)

/-- `mergeProfileTableCapped` is polynomial-time for unary `cap`, unary profiles, and binary
values. -/
theorem computableInPolyTime_mergeProfileTableCapped :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ × ℕ) ↦ mergeProfileTableCapped p.1 p.2)
      (encPair encUnary (encList (encPair (encList encUnary) encNat)))
      (encList (encPair (encList encUnary) encNat)) := by
  let encP := encList encUnary
  let encE := encPair encP encNat
  let encL := encList encE
  let encIn := encPair encUnary encL
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ (mergeProfileEntry q.1.2 q.2).take q.1.1)
      (encPair (encPair encUnary encL) encE) encL := by
    let encQ := encPair (encPair encUnary encL) encE
    have hcap := (ComputableInPolyTime.fst encUnary encL).comp'
      (ComputableInPolyTime.fst (encPair encUnary encL) encE)
    have hacc := (ComputableInPolyTime.snd encUnary encL).comp'
      (ComputableInPolyTime.fst (encPair encUnary encL) encE)
    have hentry := ComputableInPolyTime.snd (encPair encUnary encL) encE
    have hkeyEq : ComputableInPolyTime (fun r : (List ℕ × ℕ) × (List ℕ × ℕ) ↦ r.2.1 == r.1.1)
        (encPair encE encE) encBool :=
      ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encP encNat).comp' (ComputableInPolyTime.snd encE encE))
        ((ComputableInPolyTime.fst encP encNat).comp' (ComputableInPolyTime.fst encE encE))
    have hany := ComputableInPolyTime.anyWith hkeyEq hentry hacc
    have hupd : ComputableInPolyTime
        (fun r : (List ℕ × ℕ) × (List ℕ × ℕ) ↦
          if r.2.1 == r.1.1 then (r.2.1, max r.2.2 r.1.2) else r.2)
        (encPair encE encE) encE := by
      have hp := ComputableInPolyTime.snd encE encE
      have he := ComputableInPolyTime.fst encE encE
      have hp1 := (ComputableInPolyTime.fst encP encNat).comp' hp
      have hp2 := (ComputableInPolyTime.snd encP encNat).comp' hp
      have he2 := (ComputableInPolyTime.snd encP encNat).comp' he
      have hmax : ComputableInPolyTime (fun r : (List ℕ × ℕ) × (List ℕ × ℕ) ↦ max r.2.2 r.1.2)
          (encPair encE encE) encNat :=
        ((computableInPolyTime_binary_le' hp2 he2).ite he2 hp2).of_enc_eq fun r ↦
          congrArg encNat (by split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega)
      exact hkeyEq.ite (hp1.prod hmax) hp
    have hmap := ComputableInPolyTime.mapWith hupd hentry hacc
    have hsing := (ComputableInPolyTime.cons encE).comp'
      (hentry.prod (ComputableInPolyTime.const []))
    have happ := (ComputableInPolyTime.listAppend encE).comp' (hacc.prod hsing)
    have hmerge : ComputableInPolyTime
        (fun q : (ℕ × List (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ mergeProfileEntry q.1.2 q.2)
        encQ encL :=
      (hany.ite hmap happ).of_enc_eq fun q ↦ congrArg encL (mergeProfileEntry_eq q.1.2 q.2)
    exact ComputableInPolyTime.listTakeWithInput hmerge hcap
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encUnary) (encA := encE) (encB := encL) (encL := encL)
    (par := Prod.fst) (list := Prod.snd) (init := fun _ ↦ [])
    (step := fun cap acc e ↦ (mergeProfileEntry acc e).take cap)
    (ComputableInPolyTime.fst encUnary encL) (ComputableInPolyTime.snd encUnary encL)
    (ComputableInPolyTime.const []) hstep
    (invariant := fun p _ acc ↦ acc.length ≤ p.1 ∧ ∀ e ∈ acc, e ∈ p.2)
    (hbase := fun _ ↦ ⟨Nat.zero_le _, by simp⟩)
    (hpreserve := fun p _ acc e hpref ⟨_, hsub⟩ ↦ by
      refine ⟨List.length_take_le _ _, fun q hq ↦ ?_⟩
      rcases mergeProfileEntry_mem_subset acc e (List.mem_of_mem_take hq) with h1 | rfl
      · exact hsub q h1
      · exact hpref.subset (by simp))
    (size := fun p ↦ p.1 * (2 * (encL p.2).length + 1))
    (hsize := ((ComputableInPolyTime.fst encUnary encL).polyBounded).mul
      (((PolyBounded.const 2).mul (ComputableInPolyTime.snd encUnary encL).polyBounded_length).add
        (PolyBounded.const 1)))
    (hbound := fun p _ acc _ ⟨hlen, hsub⟩ ↦ by
      have h1 := length_encList_le encE acc (b := (encL p.2).length) fun e he ↦
        SizedListEncoding.length_elem_le (encA := encE) (encL := encL) p.2 e (hsub e he)
      exact h1.trans (Nat.mul_le_mul_right _ hlen))
  exact hfold.1.of_enc_eq fun p ↦ congrArg encL (mergeProfileTableCapped_eq p.1 p.2)

/-- `combineProfileTablesCapped` is polynomial-time for unary `K`, unary `cap`, and profile
tables. -/
theorem computableInPolyTime_combineProfileTablesCapped :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (List ℕ × ℕ) × List (List ℕ × ℕ)) ↦
        combineProfileTablesCapped q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encPair (encList encUnary) encNat))
          (encList (encPair (encList encUnary) encNat))))
      (encList (encPair (encList encUnary) encNat)) := by
  let encP := encList encUnary
  let encE := encPair encP encNat
  let encT := encList encE
  let encQ := encPair (encPair encUnary encUnary) (encPair encT encT)
  have hK := (ComputableInPolyTime.fst encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encT encT))
  have hcap := (ComputableInPolyTime.snd encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encT encT))
  have ht₁ := (ComputableInPolyTime.fst encT encT).comp'
    (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encT encT))
  have ht₂ := (ComputableInPolyTime.snd encT encT).comp'
    (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encT encT))
  have hinner : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (List (List ℕ × ℕ) × List (List ℕ × ℕ))) × (List ℕ × ℕ) ↦
        (r.1.2.2.filter fun e₂ ↦ decide (r.2.1.sum + e₂.1.sum ≤ r.1.1.1)).map fun e₂ ↦
          (addProfiles r.2.1 e₂.1, r.2.2 + e₂.2))
      (encPair encQ encE) encT := by
    let encR := encPair encQ encE
    have hr1 := ComputableInPolyTime.fst encQ encE
    have he₁ := ComputableInPolyTime.snd encQ encE
    have hfiltTest : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × (List (List ℕ × ℕ) × List (List ℕ × ℕ))) × (List ℕ × ℕ)) ×
            (List ℕ × ℕ) ↦
          decide (s.1.2.1.sum + s.2.1.sum ≤ s.1.1.1.1))
        (encPair encR encE) encBool :=
      ComputableInPolyTime.unary_le'
        (ComputableInPolyTime.unary_add'
          (computableInPolyTime_unary_sum.comp'
            ((ComputableInPolyTime.fst encP encNat).comp'
              (he₁.comp' (ComputableInPolyTime.fst encR encE))))
          (computableInPolyTime_unary_sum.comp'
            ((ComputableInPolyTime.fst encP encNat).comp'
              (ComputableInPolyTime.snd encR encE))))
        ((hK.comp' hr1).comp' (ComputableInPolyTime.fst encR encE))
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (r : ((ℕ × ℕ) × (List (List ℕ × ℕ) × List (List ℕ × ℕ))) × (List ℕ × ℕ))
          (e₂ : List ℕ × ℕ) ↦ decide (r.2.1.sum + e₂.1.sum ≤ r.1.1.1))
      (ht₂.comp' hr1) hfiltTest
    have hmapBody : ComputableInPolyTime
        (fun s : (((ℕ × ℕ) × (List (List ℕ × ℕ) × List (List ℕ × ℕ))) × (List ℕ × ℕ)) ×
            (List ℕ × ℕ) ↦
          (addProfiles s.1.2.1 s.2.1, s.1.2.2 + s.2.2))
        (encPair encR encE) encE :=
      (computableInPolyTime_addProfiles.comp'
        (((ComputableInPolyTime.fst encP encNat).comp'
            (he₁.comp' (ComputableInPolyTime.fst encR encE))).prod
          ((ComputableInPolyTime.fst encP encNat).comp'
            (ComputableInPolyTime.snd encR encE)))).prod
        (ComputableInPolyTime.binary_add'
          ((ComputableInPolyTime.snd encP encNat).comp'
            (he₁.comp' (ComputableInPolyTime.fst encR encE)))
          ((ComputableInPolyTime.snd encP encNat).comp'
            (ComputableInPolyTime.snd encR encE)))
    exact ComputableInPolyTime.mapWith hmapBody ComputableInPolyTime.id' hfilt
  have hraw := ComputableInPolyTime.flatMapWithInput
    (f := fun q e₁ ↦
      (q.2.2.filter fun e₂ ↦ decide (e₁.1.sum + e₂.1.sum ≤ q.1.1)).map fun e₂ ↦
        (addProfiles e₁.1 e₂.1, e₁.2 + e₂.2))
    ht₁ hinner
  exact (computableInPolyTime_mergeProfileTableCapped.comp' (hcap.prod hraw)).of_enc_eq fun q ↦
    congrArg encT (combineProfileTablesCapped_eq q.1.1 q.1.2 q.2.1 q.2.2)

/-- `stepLaminarJobCapped` is polynomial-time for unary `cap`, binary `Job`, and profile table. -/
theorem computableInPolyTime_stepLaminarJobCapped :
    ComputableInPolyTime
      (fun q : (ℕ × Job) × List (List ℕ × ℕ) ↦ stepLaminarJobCapped q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encJob) (encList (encPair (encList encUnary) encNat)))
      (encList (encPair (encList encUnary) encNat)) := by
  let encP := encList encUnary
  let encE := encPair encP encNat
  let encT := encList encE
  let encQ := encPair (encPair encUnary encJob) encT
  have hcap := (ComputableInPolyTime.fst encUnary encJob).comp'
    (ComputableInPolyTime.fst (encPair encUnary encJob) encT)
  have hj := (ComputableInPolyTime.snd encUnary encJob).comp'
    (ComputableInPolyTime.fst (encPair encUnary encJob) encT)
  have htbl := ComputableInPolyTime.snd (encPair encUnary encJob) encT
  have hpMin : ComputableInPolyTime (fun q : (ℕ × Job) × List (List ℕ × ℕ) ↦
      min q.1.1 q.1.2.processingTime) encQ encUnary :=
    ComputableInPolyTime.binary_min_unary' hcap (computableInPolyTime_job_processingTime.comp' hj)
  have hinner : ComputableInPolyTime
      (fun r : ((ℕ × Job) × List (List ℕ × ℕ)) × (List ℕ × ℕ) ↦
        (boundedAllocListsCapped r.1.1.1 r.2.1.tail (min r.1.1.1 r.1.1.2.processingTime)).map
          fun a ↦ (applyAlloc r.2.1 a, r.2.2 + r.1.1.2.weight))
      (encPair encQ encE) encT := by
    let encR := encPair encQ encE
    have hr1 := ComputableInPolyTime.fst encQ encE
    have he := ComputableInPolyTime.snd encQ encE
    have htail : ComputableInPolyTime
        (fun r : ((ℕ × Job) × List (List ℕ × ℕ)) × (List ℕ × ℕ) ↦ r.2.1.tail)
        encR encP :=
      (ComputableInPolyTime.listDropWithInput
        ((ComputableInPolyTime.fst encP encNat).comp' he)
        (ComputableInPolyTime.const 1)).of_enc_eq fun r ↦ congrArg encP <| by
          cases r.2.1 <;> rfl
    have hallocs := computableInPolyTime_boundedAllocListsCapped.comp'
      (((hcap.comp' hr1).prod htail).prod (hpMin.comp' hr1))
    have hmapBody : ComputableInPolyTime
        (fun s : (((ℕ × Job) × List (List ℕ × ℕ)) × (List ℕ × ℕ)) × List ℕ ↦
          (applyAlloc s.1.2.1 s.2, s.1.2.2 + s.1.1.1.2.weight))
        (encPair encR encP) encE :=
      (computableInPolyTime_applyAlloc.comp'
        (((ComputableInPolyTime.fst encP encNat).comp'
            (he.comp' (ComputableInPolyTime.fst encR encP))).prod
          (ComputableInPolyTime.snd encR encP))).prod
        (ComputableInPolyTime.binary_add'
          ((ComputableInPolyTime.snd encP encNat).comp'
            (he.comp' (ComputableInPolyTime.fst encR encP)))
          ((computableInPolyTime_job_weight.comp' (hj.comp' hr1)).comp'
            (ComputableInPolyTime.fst encR encP)))
    exact ComputableInPolyTime.mapWith hmapBody ComputableInPolyTime.id' hallocs
  have hacc := ComputableInPolyTime.flatMapWithInput
    (f := fun q e ↦
      (boundedAllocListsCapped q.1.1 e.1.tail (min q.1.1 q.1.2.processingTime)).map
        fun a ↦ (applyAlloc e.1 a, e.2 + q.1.2.weight))
    htbl hinner
  have hall := (ComputableInPolyTime.listAppend encE).comp' (htbl.prod hacc)
  exact (computableInPolyTime_mergeProfileTableCapped.comp' (hcap.prod hall)).of_enc_eq fun q ↦
    congrArg encT (stepLaminarJobCapped_eq q.1.1 q.1.2 q.2)

end Papers.arxiv_2608_29418
