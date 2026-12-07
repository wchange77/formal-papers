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

public import Papers.arxiv_2608_29418.ProperDPCorrect
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3: State-Space Bound & Turing-Machine `XP` Membership (Theorem 3)

Completes Theorem 3 of `arXiv:2608.29418` (`main.tex:577–600`): establishes the `(nK)^{O(m)}`
state-space bound (`card_properDPTablePrefix_le`), proves polynomial-time computability of the
table-capped DP evaluator `properDPCapped` on `(x, cap)` with unary budget `K` and unary cap `cap`,
and combines these via `ComputableInPolyTime.exists_computableInO_pad` and
`DecidableInTimeO.of_computableInO` to prove that weighted-throughput active-time scheduling on
proper intervals lies in `Cslib.Complexity.XP encDecisionInstanceUnaryK (fun x ↦ x.inst.capacity)`.

## Main definitions

* `ProperActiveTimeDecision`: decision language of proper-interval active-time instances with
  nonempty windows, positive processing times, and optimal throughput at least `target`.

## Main results

* `card_properDPTablePrefix_le`: every prefix DP table has at most `((n + 1) * (K + 1)) ^ (2m + 1)`
  distinct states.
* `computableInPolyTime_properDPCapped`: polynomial-time evaluation of `properDPCapped`.
* `properActiveTime_mem_XP` (**Theorem 3**): `ProperActiveTimeDecision ∈ Cslib.Complexity.XP
  encDecisionInstanceUnaryK (fun x ↦ x.inst.capacity)`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Combinatorial `(nK)^{O(m)}` state-space bound -/

/-- **Theorem 3 (State-space bound, `main.tex:597–599`)**: At every step `k ≤ slots.length`, the
Section 3 DP table contains at most `((jobs.length + 1) * (K + 1)) ^ (2 * m + 1)` entries. -/
theorem card_properDPTablePrefix_le {jobs : List Job} {K m : ℕ} {slots : List ℤ}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (hslots : slots.Pairwise (· < ·))
    {k : ℕ} (hk : k ≤ slots.length) :
    (properDPTablePrefix jobs K m slots k).length ≤
      ((jobs.length + 1) * (K + 1)) ^ (2 * m + 1) := by
  classical
  set tbl := properDPTablePrefix jobs K m slots k
  set n := jobs.length
  let Target := Fin (n + 1) × Fin (K + 1) × (Fin (2 * m) → Fin (n + 1) × Fin (K + 1))
  let encode : ProperDPState → Target := fun st ↦
    (⟨min st.cut n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     ⟨min st.usedBudget K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i : Fin (2 * m) ↦
       if h : i.val < st.carried.length then
         let p := st.carried[i.val]
         (⟨min p.1 n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
          ⟨min p.2 K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
       else
         (⟨n, Nat.lt_succ_self n⟩, ⟨0, Nat.succ_pos K⟩))
  have hnd : (tbl.map Prod.fst).Nodup := properDPTablePrefix_nodup jobs K m slots hk
  have hinj : Set.InjOn encode (tbl.map Prod.fst).toFinset := by
    intro st₁ h₁ st₂ h₂ heq
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h₁)
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h₂)
    obtain ⟨_, hlen₁, hcut₁, hbud₁, hp₁⟩ := properDPTablePrefix_valid hpos hslots hk he₁
    obtain ⟨_, hlen₂, hcut₂, hbud₂, hp₂⟩ := properDPTablePrefix_valid hpos hslots hk he₂
    have hcut_eq : e₁.1.cut = e₂.1.cut := by
      have h := congrArg (fun t : Target ↦ t.1.val) heq
      dsimp only [encode] at h
      rwa [Nat.min_eq_left hcut₁, Nat.min_eq_left hcut₂] at h
    have hbud_eq : e₁.1.usedBudget = e₂.1.usedBudget := by
      have h := congrArg (fun t : Target ↦ t.2.1.val) heq
      dsimp only [encode] at h
      rwa [Nat.min_eq_left hbud₁, Nat.min_eq_left hbud₂] at h
    have hfn_eq : ∀ i : Fin (2 * m), (encode e₁.1).2.2 i = (encode e₂.1).2.2 i :=
      fun i ↦ congrArg (fun t : Target ↦ t.2.2 i) heq
    have hlen_eq : e₁.1.carried.length = e₂.1.carried.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi : e₁.1.carried.length < 2 * m := by omega
        have h := congrArg (fun p : Fin (n + 1) × Fin (K + 1) ↦ p.1.val)
          (hfn_eq ⟨e₁.1.carried.length, hi⟩)
        dsimp only [encode] at h
        simp only [lt_irrefl, ↓reduceDIte, hlt] at h
        have hlt_n := (hp₂ _ (List.getElem_mem hlt)).1
        rw [Nat.min_eq_left (Nat.le_of_lt hlt_n)] at h
        omega
      · have hi : e₂.1.carried.length < 2 * m := by omega
        have h := congrArg (fun p : Fin (n + 1) × Fin (K + 1) ↦ p.1.val)
          (hfn_eq ⟨e₂.1.carried.length, hi⟩)
        dsimp only [encode] at h
        simp only [lt_irrefl, ↓reduceDIte, hgt] at h
        have hlt_n := (hp₁ _ (List.getElem_mem hgt)).1
        rw [Nat.min_eq_left (Nat.le_of_lt hlt_n)] at h
        omega
    have hcar_eq : e₁.1.carried = e₂.1.carried := by
      refine List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ ?_
      have hi2m : i < 2 * m := by omega
      have h := hfn_eq ⟨i, hi2m⟩
      dsimp only [encode] at h
      simp only [hi₁, hi₂, ↓reduceDIte] at h
      have h1 := congrArg (fun p : Fin (n + 1) × Fin (K + 1) ↦ p.1.val) h
      have h2 := congrArg (fun p : Fin (n + 1) × Fin (K + 1) ↦ p.2.val) h
      dsimp only at h1 h2
      have hb₁ := hp₁ _ (List.getElem_mem hi₁)
      have hb₂ := hp₂ _ (List.getElem_mem hi₂)
      rw [Nat.min_eq_left (Nat.le_of_lt hb₁.1), Nat.min_eq_left (Nat.le_of_lt hb₂.1)] at h1
      rw [Nat.min_eq_left hb₁.2.2, Nat.min_eq_left hb₂.2.2] at h2
      exact Prod.ext h1 h2
    exact ProperDPState.ext hcar_eq hcut_eq hbud_eq
  calc tbl.length
      = (tbl.map Prod.fst).length := (List.length_map Prod.fst).symm
    _ = (tbl.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = ((tbl.map Prod.fst).toFinset.image encode).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card Target := Finset.card_le_univ _
    _ = ((n + 1) * (K + 1)) ^ (2 * m + 1) := by
        simp only [Target, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        rw [pow_succ', mul_assoc]

/-! ### Polynomial-time computability of the capped DP subroutines -/

/-- Generic polynomial-time complexity of `insertSort` for any polynomial-time comparator `le`. -/
theorem computableInPolyTime_insertSort {α : Type} (encA : α ↪ List Bool) {le : α → α → Bool}
    (hle : ComputableInPolyTime (fun p : α × α ↦ le p.1 p.2) (encPair encA encA) encBool) :
    ComputableInPolyTime (insertSort le) (encList encA) (encList encA) := by
  have hstep : ComputableInPolyTime (fun p : List α × α ↦ insertInto le p.2 p.1)
      (encPair (encList encA) encA) (encList encA) := by
    let encP := encPair (encList encA) encA
    have hl := ComputableInPolyTime.fst (encList encA) encA
    have hx := ComputableInPolyTime.snd (encList encA) encA
    have hle_test : ComputableInPolyTime (fun q : (List α × α) × α ↦ le q.1.2 q.2)
        (encPair encP encA) encBool :=
      hle.comp' ((hx.comp' (ComputableInPolyTime.fst encP encA)).prod
        (ComputableInPolyTime.snd encP encA))
    have hnot_test : ComputableInPolyTime (fun q : (List α × α) × α ↦ !(le q.1.2 q.2))
        (encPair encP encA) encBool :=
      ComputableInPolyTime.bool_not.comp' hle_test
    have hleft := ComputableInPolyTime.filterWithInput (test := fun p y ↦ !(le p.2 y))
      hl hnot_test
    have hright := ComputableInPolyTime.filterWithInput (test := fun p y ↦ le p.2 y)
      hl hle_test
    have hcons : ComputableInPolyTime
        (fun p : List α × α ↦ p.2 :: (p.1.filter fun y ↦ le p.2 y))
        encP (encList encA) :=
      (ComputableInPolyTime.cons encA).comp' (hx.prod hright)
    exact ((ComputableInPolyTime.listAppend encA).comp' (hleft.prod hcons)).of_enc_eq
      fun _ ↦ congrArg (encList encA) (insertInto_eq _ _ _)
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encList encA) (encA := encA) (encB := encList encA) (encL := encList encA)
    (list := id) (init := fun _ ↦ ([] : List α)) (step := fun acc x ↦ insertInto le x acc)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])
    hstep
    (invariant := fun l consumed acc ↦ acc.length ≤ consumed.length ∧ ∀ y ∈ acc, y ∈ l)
    (hbase := fun _ ↦ ⟨le_rfl, by simp⟩)
    (hpreserve := fun l consumed acc x hpref ⟨hlen, hmem⟩ ↦ by
      have hperm := insertInto_perm le x acc
      refine ⟨by rw [hperm.length_eq]; simp; omega, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp (hperm.mem_iff.mp hy) with rfl | hy'
      · exact hpref.subset (by simp)
      · exact hmem y hy')
    (size := fun l ↦ l.length * (2 * (encList encA l).length + 1))
    (hsize := ((ComputableInPolyTime.length_list encA).polyBounded).mul
      (((PolyBounded.const 2).mul (PolyBounded.self (size := fun l ↦ (encList encA l).length))).add
        (PolyBounded.const 1)))
    (hbound := fun l consumed acc hpref ⟨hlen, hmem⟩ ↦ by
      have h1 := length_encList_le encA acc fun y hy ↦
        SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) l y (hmem y hy)
      have h2 := Nat.mul_le_mul_right (2 * (encList encA l).length + 1)
        (hlen.trans hpref.length_le)
      exact h1.trans h2)
  exact hfold.1.of_enc_eq fun _ ↦ congrArg (encList encA) (insertSort_eq _ _)

/-- `sortProperJobs` is computable in polynomial time. -/
theorem computableInPolyTime_sortProperJobs :
    ComputableInPolyTime sortProperJobs (encList encJob) (encList encJob) := by
  have hle : ComputableInPolyTime (fun p : Job × Job ↦ properLe p.1 p.2)
      (encPair encJob encJob) encBool := by
    have hr1 := computableInPolyTime_job_release.comp' (ComputableInPolyTime.fst encJob encJob)
    have hr2 := computableInPolyTime_job_release.comp' (ComputableInPolyTime.snd encJob encJob)
    have hd1 := computableInPolyTime_job_deadline.comp' (ComputableInPolyTime.fst encJob encJob)
    have hd2 := computableInPolyTime_job_deadline.comp' (ComputableInPolyTime.snd encJob encJob)
    have hlt := ComputableInPolyTime.intBin_lt' hr1 hr2
    have heq := ComputableInPolyTime.beq hr1 hr2
    have hdle := ComputableInPolyTime.intBin_le' hd1 hd2
    exact (hlt.bool_or' (heq.bool_and' hdle)).of_enc_eq fun p ↦ congrArg encBool <| by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        properLe_eq_true_iff]
  exact (computableInPolyTime_insertSort encJob hle).of_enc_eq
    fun _ ↦ congrArg (encList encJob) (sortProperJobs_eq _)

/-- `sortedCanonicalSlots` is polynomial-time for binary jobs and unary `K`. -/
theorem computableInPolyTime_sortedCanonicalSlots :
    ComputableInPolyTime (fun p : List Job × ℕ ↦ sortedCanonicalSlots p.1 p.2)
      (encPair (encList encJob) encUnary) (encList encIntBin) := by
  have hle : ComputableInPolyTime (fun p : ℤ × ℤ ↦ decide (p.1 ≤ p.2))
      (encPair encIntBin encIntBin) encBool :=
    ComputableInPolyTime.intBin_le
  have hsort := computableInPolyTime_insertSort encIntBin (le := fun a b : ℤ ↦ decide (a ≤ b)) hle
  have hdedup : ComputableInPolyTime
      (fun p : List Job × ℕ ↦ dedupInt (canonicalSlotsList p.1 p.2))
      (encPair (encList encJob) encUnary) (encList encIntBin) :=
    (computableInPolyTime_dedupInt.comp' computableInPolyTime_canonicalSlotsList).of_enc_eq
      fun _ ↦ congrArg (encList encIntBin) rfl
  exact (hsort.comp' hdedup).of_enc_eq
    fun _ ↦ congrArg (encList encIntBin) (sortedCanonicalSlots_eq _ _)

/-- `sublistsUpToCapped` is polynomial-time when `r`, `cap`, and `l` are encoded in unary. -/
theorem computableInPolyTime_sublistsUpToCapped :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ ↦ sublistsUpToCapped q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList (encList encUnary)) := by
  let encPar := encPair encUnary encUnary
  let encIn := encPair encPar (encList encUnary)
  let encAcc := encList (encList encUnary)
  let stepFn : (ℕ × ℕ) → List (List ℕ) → ℕ → List (List ℕ) :=
    fun p acc x ↦ (acc ++ (acc.filter fun s ↦ decide (s.length < p.1)).map fun s ↦ x :: s).take p.2
  have hstep : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      stepFn q.1.1 q.1.2 q.2) (encPair (encPair encPar encAcc) encUnary) encAcc := by
    let encQ := encPair (encPair encPar encAcc) encUnary
    have hpar := (ComputableInPolyTime.fst encPar encAcc).comp'
      (ComputableInPolyTime.fst (encPair encPar encAcc) encUnary)
    have hr := (ComputableInPolyTime.fst encUnary encUnary).comp' hpar
    have hcap := (ComputableInPolyTime.snd encUnary encUnary).comp' hpar
    have hacc := (ComputableInPolyTime.snd encPar encAcc).comp'
      (ComputableInPolyTime.fst (encPair encPar encAcc) encUnary)
    have hx := ComputableInPolyTime.snd (encPair encPar encAcc) encUnary
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (q : ((ℕ × ℕ) × List (List ℕ)) × ℕ) (s : List ℕ) ↦ decide (s.length < q.1.1.1))
      hacc
      (ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.length_list encUnary).comp'
          (ComputableInPolyTime.snd encQ (encList encUnary)))
        (hr.comp' (ComputableInPolyTime.fst encQ (encList encUnary))))
    have hmap := ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.cons encUnary).comp'
        ((ComputableInPolyTime.fst encUnary (encList encUnary)).prod
          (ComputableInPolyTime.snd encUnary (encList encUnary))))
      hx hfilt
    have happ := (ComputableInPolyTime.listAppend (encList encUnary)).comp' (hacc.prod hmap)
    exact (ComputableInPolyTime.listTakeWithInput happ hcap).of_enc_eq
      fun _ ↦ congrArg encAcc rfl
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encB := encAcc) (encL := encList encUnary)
    (par := Prod.fst)
    (list := fun q ↦ q.2.reverse)
    (init := fun q ↦ ([[]] : List (List ℕ)).take q.1.2)
    (step := stepFn)
    (ComputableInPolyTime.fst encPar (encList encUnary))
    ((ComputableInPolyTime.listReverse encUnary).comp'
      (ComputableInPolyTime.snd encPar (encList encUnary)))
    (ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.const [[]])
      ((ComputableInPolyTime.snd encUnary encUnary).comp'
        (ComputableInPolyTime.fst encPar (encList encUnary))))
    hstep
    (invariant := fun q consumed acc ↦
      acc.length ≤ q.1.2 ∧ ∀ s ∈ acc, s.length ≤ consumed.length ∧ ∀ y ∈ s, y ∈ q.2)
    (hbase := fun q ↦ ⟨List.length_take_le _ _, fun s hs ↦ by
      have hmem := List.mem_of_mem_take hs
      rw [List.mem_singleton] at hmem; subst hmem; simp⟩)
    (hpreserve := fun q consumed acc x hpref ⟨_, hsub⟩ ↦ by
      refine ⟨List.length_take_le _ _, fun s hs ↦ ?_⟩
      have hs' := List.mem_of_mem_take hs
      rcases List.mem_append.mp hs' with h1 | h2
      · obtain ⟨hslen, hsmem⟩ := hsub s h1
        exact ⟨hslen.trans (by simp), hsmem⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        obtain ⟨htacc, _⟩ := List.mem_filter.mp ht
        obtain ⟨htlen, htmem⟩ := hsub t htacc
        have hxmem : x ∈ q.2 := List.mem_reverse.mp (hpref.subset (by simp))
        exact ⟨by simp; omega, fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxmem
          · exact htmem y hy'⟩)
    (size := fun q ↦ q.1.2 * (2 * (q.2.length * (2 * (encList encUnary q.2).length + 1)) + 1))
    (hsize := by
      have hcap := ((ComputableInPolyTime.snd encUnary encUnary).comp'
        (ComputableInPolyTime.fst encPar (encList encUnary))).polyBounded
      have hlen := ((ComputableInPolyTime.length_list encUnary).comp'
        (ComputableInPolyTime.snd encPar (encList encUnary))).polyBounded
      have hL := (ComputableInPolyTime.snd encPar (encList encUnary)).polyBounded_length
      exact hcap.mul (((PolyBounded.const 2).mul
        (hlen.mul (((PolyBounded.const 2).mul hL).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)))
    (hbound := fun q consumed acc hpref ⟨hlen, hsub⟩ ↦ by
      have hcons_le : consumed.length ≤ q.2.length := by
        simpa [List.length_reverse] using hpref.length_le
      refine (length_encList_le (encList encUnary) acc fun s hs ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨hslen, hsmem⟩ := hsub s hs
      have h1 := length_encList_le encUnary s fun y hy ↦
        SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) q.2 y
          (hsmem y hy)
      exact h1.trans (Nat.mul_le_mul_right _ (hslen.trans hcons_le)))
  exact hfold.1.of_enc_eq fun _ ↦ congrArg encAcc (sublistsUpToCapped_eq _ _ _)

/-- `lookupCarried` is polynomial-time under unary encodings. -/
theorem computableInPolyTime_lookupCarried :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ ↦ lookupCarried p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary := by
  let encP := encPair (encList (encPair encUnary encUnary)) encUnary
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (q : List (ℕ × ℕ) × ℕ) (e : ℕ × ℕ) ↦ e.1 == q.2)
    (ComputableInPolyTime.fst (encList (encPair encUnary encUnary)) encUnary)
    (ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encUnary encUnary).comp'
        (ComputableInPolyTime.snd encP (encPair encUnary encUnary)))
      ((ComputableInPolyTime.snd (encList (encPair encUnary encUnary)) encUnary).comp'
        (ComputableInPolyTime.fst encP (encPair encUnary encUnary))))
  have hhead := (ComputableInPolyTime.headD (encA := encPair encUnary encUnary)
    (encL := encList (encPair encUnary encUnary)) (0, 0)).comp' hfilt
  exact ((ComputableInPolyTime.snd encUnary encUnary).comp' hhead).of_enc_eq
    fun _ ↦ congrArg encUnary (lookupCarried_eq _ _)

/-- `eligibleAtSlot` is polynomial-time for binary jobs, unary `K`, and binary `t`. -/
theorem computableInPolyTime_eligibleAtSlot :
    ComputableInPolyTime (fun q : (List Job × ℕ) × ℤ ↦ eligibleAtSlot q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encJob) encUnary) encIntBin) (encList encUnary) := by
  let encQ := encPair (encPair (encList encJob) encUnary) encIntBin
  have hjobs := (ComputableInPolyTime.fst (encList encJob) encUnary).comp'
    (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encIntBin)
  have hK := (ComputableInPolyTime.snd (encList encJob) encUnary).comp'
    (ComputableInPolyTime.fst (encPair (encList encJob) encUnary) encIntBin)
  have ht := ComputableInPolyTime.snd (encPair (encList encJob) encUnary) encIntBin
  have hrange : ComputableInPolyTime (fun q : (List Job × ℕ) × ℤ ↦ List.range q.1.1.length)
      encQ (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      ((ComputableInPolyTime.length_list encJob).comp' hjobs)).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hget : ComputableInPolyTime
      (fun r : ((List Job × ℕ) × ℤ) × ℕ ↦ r.1.1.1.getD r.2 defaultJob)
      (encPair encQ encUnary) encJob :=
    ComputableInPolyTime.listGetDWithInput
      (hjobs.comp' (ComputableInPolyTime.fst encQ encUnary))
      (ComputableInPolyTime.snd encQ encUnary) defaultJob
  have hwin : ComputableInPolyTime
      (fun r : ((List Job × ℕ) × ℤ) × ℕ ↦ inWindowBool r.1.2 (r.1.1.1.getD r.2 defaultJob))
      (encPair encQ encUnary) encBool :=
    (computableInPolyTime_inWindowBool.comp'
      ((ht.comp' (ComputableInPolyTime.fst encQ encUnary)).prod hget)).of_enc_eq
      fun _ ↦ congrArg encBool rfl
  have hp := computableInPolyTime_job_processingTime.comp' hget
  have hpos := computableInPolyTime_binary_le' (ComputableInPolyTime.const 1) hp
  have hleK := computableInPolyTime_binary_le' hp
    (ComputableInPolyTime.unary_to_binary.comp'
      (hK.comp' (ComputableInPolyTime.fst encQ encUnary)))
  have htest : ComputableInPolyTime
      (fun r : ((List Job × ℕ) × ℤ) × ℕ ↦
        inWindowBool r.1.2 (r.1.1.1.getD r.2 defaultJob) &&
        decide (0 < (r.1.1.1.getD r.2 defaultJob).processingTime) &&
        decide ((r.1.1.1.getD r.2 defaultJob).processingTime ≤ r.1.1.2))
      (encPair encQ encUnary) encBool :=
    ((hwin.bool_and' hpos).bool_and' hleK).of_enc_eq fun r ↦ congrArg encBool <| by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩
  exact (ComputableInPolyTime.filterWithInput
    (test := fun (q : (List Job × ℕ) × ℤ) (j : ℕ) ↦
      inWindowBool q.2 (q.1.1.getD j defaultJob) &&
      decide (0 < (q.1.1.getD j defaultJob).processingTime) &&
      decide ((q.1.1.getD j defaultJob).processingTime ≤ q.1.2))
    hrange htest).of_enc_eq
    fun _ ↦ congrArg (encList encUnary) (eligibleAtSlot_eq _ _ _)

/-- `properStepOne` is computable in polynomial time. -/
theorem computableInPolyTime_properStepOne :
    ComputableInPolyTime
      (fun q : (((List Job × (ℕ × ℕ)) × (Bool × (ℤ × ℤ))) × ((ProperDPState × ℕ) × List ℕ)) ↦
        properStepOne q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2
          q.2.1.1 q.2.1.2 q.2.2)
      (encPair
        (encPair (encPair (encList encJob) (encPair encUnary encUnary))
          (encPair encBool (encPair encIntBin encIntBin)))
        (encPair (encPair encProperDPState encNat) (encList encUnary)))
      (encList (encPair encProperDPState encNat)) := by
  let encCfg := encPair (encPair (encList encJob) (encPair encUnary encUnary))
    (encPair encBool (encPair encIntBin encIntBin))
  let encArg := encPair (encPair encProperDPState encNat) (encList encUnary)
  let encQ := encPair encCfg encArg
  let encOut := encList (encPair encProperDPState encNat)
  have hcfg := ComputableInPolyTime.fst encCfg encArg
  have harg := ComputableInPolyTime.snd encCfg encArg
  have hjobs := (ComputableInPolyTime.fst (encList encJob) (encPair encUnary encUnary)).comp'
    ((ComputableInPolyTime.fst _ _).comp' hcfg)
  have hK := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd (encList encJob) (encPair encUnary encUnary)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hcfg))
  have hm := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.snd (encList encJob) (encPair encUnary encUnary)).comp'
      ((ComputableInPolyTime.fst _ _).comp' hcfg))
  have hhasPrev := (ComputableInPolyTime.fst encBool (encPair encIntBin encIntBin)).comp'
    ((ComputableInPolyTime.snd _ _).comp' hcfg)
  have hhPrev := (ComputableInPolyTime.fst encIntBin encIntBin).comp'
    ((ComputableInPolyTime.snd encBool (encPair encIntBin encIntBin)).comp'
      ((ComputableInPolyTime.snd _ _).comp' hcfg))
  have ht := (ComputableInPolyTime.snd encIntBin encIntBin).comp'
    ((ComputableInPolyTime.snd encBool (encPair encIntBin encIntBin)).comp'
      ((ComputableInPolyTime.snd _ _).comp' hcfg))
  have hst := (ComputableInPolyTime.fst encProperDPState encNat).comp'
    ((ComputableInPolyTime.fst (encPair encProperDPState encNat) (encList encUnary)).comp' harg)
  have hval := (ComputableInPolyTime.snd encProperDPState encNat).comp'
    ((ComputableInPolyTime.fst (encPair encProperDPState encNat) (encList encUnary)).comp' harg)
  have hX := (ComputableInPolyTime.snd (encPair encProperDPState encNat) (encList encUnary)).comp'
    harg
  have hcarried := computableInPolyTime_properDPState_carried.comp' hst
  have hcut := computableInPolyTime_properDPState_cut.comp' hst
  have hbud := computableInPolyTime_properDPState_usedBudget.comp' hst
  have hn := (ComputableInPolyTime.length_list encJob).comp' hjobs
  have hXempty : ComputableInPolyTime (fun q ↦ q.2.2.isEmpty) encQ encBool :=
    (ComputableInPolyTime.unary_eq'
      ((ComputableInPolyTime.length_list encUnary).comp' hX)
      (ComputableInPolyTime.const 0)).of_enc_eq fun q ↦ congrArg encBool <| by
        cases q.2.2 <;> simp
  have hb' := hXempty.ite hbud (ComputableInPolyTime.unary_add' hbud (ComputableInPolyTime.const 1))
  have hb'Ok := ComputableInPolyTime.unary_le' hb' hK
  have hcarriedKeys : ComputableInPolyTime (fun q ↦ q.2.1.1.carried.map Prod.fst)
      encQ (encList encUnary) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst encUnary encUnary).comp'
        (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)))
      (ComputableInPolyTime.const 0) hcarried
  have hgetJ : ComputableInPolyTime (fun r : _ × ℕ ↦ r.1.1.1.1.getD r.2 defaultJob)
      (encPair encQ encUnary) encJob :=
    ComputableInPolyTime.listGetDWithInput
      (hjobs.comp' (ComputableInPolyTime.fst encQ encUnary))
      (ComputableInPolyTime.snd encQ encUnary) defaultJob
  have hclosedTest : ComputableInPolyTime
      (fun r : _ × ℕ ↦
        (r.1.2.1.1.carried.map Prod.fst).contains r.2 || !r.1.1.2.1 ||
        !(decide ((r.1.1.1.1.getD r.2 defaultJob).release ≤ r.1.1.2.2.1) &&
          decide (r.1.1.2.2.1 < (r.1.1.1.1.getD r.2 defaultJob).deadline)) ||
        decide (r.1.2.1.1.cut ≤ r.2))
      (encPair encQ encUnary) encBool := by
    have hfst := ComputableInPolyTime.fst encQ encUnary
    have hsnd := ComputableInPolyTime.snd encQ encUnary
    have h1 := ((computableInPolyTime_listContains encUnary).comp'
      ((hcarriedKeys.comp' hfst).prod hsnd)).of_enc_eq fun _ ↦ congrArg encBool rfl
    have h2 := ComputableInPolyTime.bool_not.comp' (hhasPrev.comp' hfst)
    have h3a := ComputableInPolyTime.intBin_le'
      (computableInPolyTime_job_release.comp' hgetJ) (hhPrev.comp' hfst)
    have h3b := ComputableInPolyTime.intBin_lt'
      (hhPrev.comp' hfst) (computableInPolyTime_job_deadline.comp' hgetJ)
    have h3 := ComputableInPolyTime.bool_not.comp' (h3a.bool_and' h3b)
    have h4 := ComputableInPolyTime.unary_le' (hcut.comp' hfst) hsnd
    exact (((h1.bool_or' h2).bool_or' h3).bool_or' h4).of_enc_eq fun _ ↦ congrArg encBool rfl
  have hclosedOk := ComputableInPolyTime.allWith hclosedTest ComputableInPolyTime.id' hX
  have hrangeN : ComputableInPolyTime (fun q ↦ List.range q.1.1.1.length) encQ (encList encUnary) :=
    (computableInPolyTime_listRange.comp' hn).of_enc_eq fun _ ↦ congrArg (encList encUnary) rfl
  have hactiveTest : ComputableInPolyTime
      (fun r : _ × ℕ ↦ (r.1.2.1.1.carried.map Prod.fst).contains r.2 || r.1.2.2.contains r.2)
      (encPair encQ encUnary) encBool := by
    have hfst := ComputableInPolyTime.fst encQ encUnary
    have hsnd := ComputableInPolyTime.snd encQ encUnary
    have h1 := ((computableInPolyTime_listContains encUnary).comp'
      ((hcarriedKeys.comp' hfst).prod hsnd)).of_enc_eq fun _ ↦ congrArg encBool rfl
    have h2 := ((computableInPolyTime_listContains encUnary).comp'
      ((hX.comp' hfst).prod hsnd)).of_enc_eq fun _ ↦ congrArg encBool rfl
    exact h1.bool_or' h2
  have hactive := ComputableInPolyTime.filterWithInput
    (test := fun (q : (((List Job × (ℕ × ℕ)) × (Bool × (ℤ × ℤ))) ×
        ((ProperDPState × ℕ) × List ℕ))) (j : ℕ) ↦
      (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j)
    hrangeN hactiveTest
  have hprog : ComputableInPolyTime
      (fun r : _ × ℕ ↦ lookupCarried r.1.2.1.1.carried r.2 + if r.1.2.2.contains r.2 then 1 else 0)
      (encPair encQ encUnary) encUnary := by
    have hfst := ComputableInPolyTime.fst encQ encUnary
    have hsnd := ComputableInPolyTime.snd encQ encUnary
    have hl := (computableInPolyTime_lookupCarried.comp'
      ((hcarried.comp' hfst).prod hsnd)).of_enc_eq fun _ ↦ congrArg encUnary rfl
    have hc := ((computableInPolyTime_listContains encUnary).comp'
      ((hX.comp' hfst).prod hsnd)).of_enc_eq fun _ ↦ congrArg encBool rfl
    exact ComputableInPolyTime.unary_add' hl
      (hc.ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
  have hprogBin := ComputableInPolyTime.unary_to_binary.comp' hprog
  have hpJ := computableInPolyTime_job_processingTime.comp' hgetJ
  have hboundOk := ComputableInPolyTime.allWith
    (computableInPolyTime_binary_le' hprogBin hpJ)
    ComputableInPolyTime.id' hactive
  have hcomp := ComputableInPolyTime.filterWithInput
    (test := fun (q : (((List Job × (ℕ × ℕ)) × (Bool × (ℤ × ℤ))) ×
        ((ProperDPState × ℕ) × List ℕ))) (j : ℕ) ↦
      decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) =
        (q.1.1.1.getD j defaultJob).processingTime))
    hactive (ComputableInPolyTime.decide_eq' hprogBin hpJ)
  have hunfinIdx := ComputableInPolyTime.filterWithInput
    (test := fun (q : (((List Job × (ℕ × ℕ)) × (Bool × (ℤ × ℤ))) ×
        ((ProperDPState × ℕ) × List ℕ))) (j : ℕ) ↦
      decide (0 < lookupCarried q.2.1.1.carried j + if q.2.2.contains j then 1 else 0) &&
      decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) <
        (q.1.1.1.getD j defaultJob).processingTime))
    hactive ((ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hprog).bool_and'
      (ComputableInPolyTime.binary_lt' hprogBin hpJ))
  have hunfin : ComputableInPolyTime
      (fun q ↦ ((((List.range q.1.1.1.length).filter fun j ↦
          (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).filter fun j ↦
          decide (0 < lookupCarried q.2.1.1.carried j + if q.2.2.contains j then 1 else 0) &&
          decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) <
            (q.1.1.1.getD j defaultJob).processingTime)).map fun j ↦
          (j, lookupCarried q.2.1.1.carried j + if q.2.2.contains j then 1 else 0)))
      encQ (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.snd encQ encUnary).prod hprog)
      ComputableInPolyTime.id' hunfinIdx
  have hunfinOk : ComputableInPolyTime
      (fun q ↦
        let u := ((((List.range q.1.1.1.length).filter fun j ↦
          (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).filter fun j ↦
          decide (0 < lookupCarried q.2.1.1.carried j + if q.2.2.contains j then 1 else 0) &&
          decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) <
            (q.1.1.1.getD j defaultJob).processingTime)).map fun j ↦
          (j, lookupCarried q.2.1.1.carried j + if q.2.2.contains j then 1 else 0))
        decide (u.length ≤ 2 * q.1.1.2.2 - 1) &&
          u.all fun p ↦ decide (q.1.2.2.2 < (q.1.1.1.getD p.1 defaultJob).deadline))
      encQ encBool := by
    have hlenOk := ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp' hunfin)
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)
        (ComputableInPolyTime.const 1))
    have hdeadTest : ComputableInPolyTime
        (fun r : _ × (ℕ × ℕ) ↦ decide (r.1.1.2.2.2 < (r.1.1.1.1.getD r.2.1 defaultJob).deadline))
        (encPair encQ (encPair encUnary encUnary)) encBool :=
      ComputableInPolyTime.intBin_lt'
        (ht.comp' (ComputableInPolyTime.fst encQ (encPair encUnary encUnary)))
        (computableInPolyTime_job_deadline.comp'
          (ComputableInPolyTime.listGetDWithInput
            (hjobs.comp' (ComputableInPolyTime.fst encQ (encPair encUnary encUnary)))
            ((ComputableInPolyTime.fst encUnary encUnary).comp'
              (ComputableInPolyTime.snd encQ (encPair encUnary encUnary)))
            defaultJob))
    have hallDead := ComputableInPolyTime.allWith hdeadTest ComputableInPolyTime.id' hunfin
    exact (hlenOk.bool_and' hallDead).of_enc_eq fun _ ↦ congrArg encBool rfl
  have hgain : ComputableInPolyTime
      (fun q ↦ (((((List.range q.1.1.1.length).filter fun j ↦
          (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).filter fun j ↦
          decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) =
            (q.1.1.1.getD j defaultJob).processingTime)).map fun j ↦
          (q.1.1.1.getD j defaultJob).weight).sum))
      encQ encNat := by
    have hweights := ComputableInPolyTime.mapWith
      (computableInPolyTime_job_weight.comp' hgetJ)
      ComputableInPolyTime.id' hcomp
    exact (ComputableInPolyTime.binary_sum.comp' hweights).of_enc_eq fun _ ↦ congrArg encNat rfl
  have hrangeN1 : ComputableInPolyTime (fun q ↦ List.range (q.1.1.1.length + 1))
      encQ (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hcutTest : ComputableInPolyTime
      (fun r : _ × ℕ ↦
        decide (r.1.2.1.1.cut ≤ r.2) &&
        ((((List.range r.1.1.1.1.length).filter fun j ↦
          (r.1.2.1.1.carried.map Prod.fst).contains j || r.1.2.2.contains j).filter fun j ↦
          decide (lookupCarried r.1.2.1.1.carried j + (if r.1.2.2.contains j then 1 else 0) =
            (r.1.1.1.1.getD j defaultJob).processingTime)).all fun j ↦
          !decide (r.1.1.2.2.2 < (r.1.1.1.1.getD j defaultJob).deadline) || decide (j < r.2)))
      (encPair encQ encUnary) encBool := by
    let encR := encPair encQ encUnary
    have h1 := ComputableInPolyTime.unary_le'
      (hcut.comp' (ComputableInPolyTime.fst encQ encUnary))
      (ComputableInPolyTime.snd encQ encUnary)
    have hinner : ComputableInPolyTime
        (fun s : (_ × ℕ) × ℕ ↦
          !decide (s.1.1.1.2.2.2 < (s.1.1.1.1.1.getD s.2 defaultJob).deadline) ||
            decide (s.2 < s.1.2))
        (encPair encR encUnary) encBool := by
      have hs1 := ComputableInPolyTime.fst encR encUnary
      have hs2 := ComputableInPolyTime.snd encR encUnary
      have hq := (ComputableInPolyTime.fst encQ encUnary).comp' hs1
      have hc' := (ComputableInPolyTime.snd encQ encUnary).comp' hs1
      have hgetS := ComputableInPolyTime.listGetDWithInput (hjobs.comp' hq) hs2 defaultJob
      have ha := ComputableInPolyTime.bool_not.comp'
        (ComputableInPolyTime.intBin_lt' (ht.comp' hq)
          (computableInPolyTime_job_deadline.comp' hgetS))
      have hb := ComputableInPolyTime.unary_lt' hs2 hc'
      exact ha.bool_or' hb
    have h2 := ComputableInPolyTime.allWith hinner ComputableInPolyTime.id'
      (hcomp.comp' (ComputableInPolyTime.fst encQ encUnary))
    exact (h1.bool_and' h2).of_enc_eq fun _ ↦ congrArg encBool rfl
  have hvalidCuts := ComputableInPolyTime.filterWithInput
    (test := fun (q : (((List Job × (ℕ × ℕ)) × (Bool × (ℤ × ℤ))) ×
        ((ProperDPState × ℕ) × List ℕ))) (c' : ℕ) ↦
      decide (q.2.1.1.cut ≤ c') &&
      ((((List.range q.1.1.1.length).filter fun j ↦
        (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).filter fun j ↦
        decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) =
          (q.1.1.1.getD j defaultJob).processingTime)).all fun j ↦
        !decide (q.1.2.2.2 < (q.1.1.1.getD j defaultJob).deadline) || decide (j < c')))
    hrangeN1 hcutTest
  have hvalPlus := ComputableInPolyTime.binary_add' hval hgain
  have hbody := ComputableInPolyTime.mapWith
    ((computableInPolyTime_properDPState_mk
      (hunfin.comp' (ComputableInPolyTime.fst encQ encUnary))
      (ComputableInPolyTime.snd encQ encUnary)
      (hb'.comp' (ComputableInPolyTime.fst encQ encUnary))).prod
      (hvalPlus.comp' (ComputableInPolyTime.fst encQ encUnary)))
    ComputableInPolyTime.id' hvalidCuts
  have hallOk := ((hb'Ok.bool_and' hclosedOk).bool_and' hboundOk).bool_and' hunfinOk
  exact (hallOk.ite hbody (ComputableInPolyTime.const [])).of_enc_eq fun q ↦ congrArg encOut <| by
    rw [properStepOne_eq]
    dsimp only
    by_cases h1 : decide ((if q.2.2.isEmpty then q.2.1.1.usedBudget else q.2.1.1.usedBudget + 1) ≤
        q.1.1.2.1) = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      by_cases h2 : (q.2.2.all fun j ↦
          (q.2.1.1.carried.map Prod.fst).contains j || !q.1.2.1 ||
          !(decide ((q.1.1.1.getD j defaultJob).release ≤ q.1.2.2.1) &&
            decide (q.1.2.2.1 < (q.1.1.1.getD j defaultJob).deadline)) ||
          decide (q.2.1.1.cut ≤ j)) = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        by_cases h3 : (((List.range q.1.1.1.length).filter fun j ↦
            (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).all fun j ↦
            decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) ≤
              (q.1.1.1.getD j defaultJob).processingTime)) = true
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          by_cases h4 : (decide (((((List.range q.1.1.1.length).filter fun j ↦
              (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).filter fun j ↦
              decide (0 < lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0)) &&
              decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) <
                (q.1.1.1.getD j defaultJob).processingTime)).map fun j ↦
              (j, lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0))).length ≤
              2 * q.1.1.2.2 - 1) &&
              ((((List.range q.1.1.1.length).filter fun j ↦
                (q.2.1.1.carried.map Prod.fst).contains j || q.2.2.contains j).filter fun j ↦
                decide (0 < lookupCarried q.2.1.1.carried j +
                  (if q.2.2.contains j then 1 else 0)) &&
                decide (lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0) <
                  (q.1.1.1.getD j defaultJob).processingTime)).map fun j ↦
                (j, lookupCarried q.2.1.1.carried j + (if q.2.2.contains j then 1 else 0))).all
                fun p ↦ decide (q.1.2.2.2 < (q.1.1.1.getD p.1 defaultJob).deadline)) = true
          · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · have h4f := Bool.eq_false_iff.mpr h4
            simp only [h4f, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        · have h3f := Bool.eq_false_iff.mpr h3
          simp only [h3f, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · have h2f := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have h1f := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `mergeMaxTableCapped` is polynomial-time for unary `cap`. -/
theorem computableInPolyTime_mergeMaxTableCapped :
    ComputableInPolyTime (fun p : ℕ × List (ProperDPState × ℕ) ↦ mergeMaxTableCapped p.1 p.2)
      (encPair encUnary (encList (encPair encProperDPState encNat)))
      (encList (encPair encProperDPState encNat)) := by
  let encE := encPair encProperDPState encNat
  let encL := encList encE
  let encIn := encPair encUnary encL
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ProperDPState × ℕ)) × (ProperDPState × ℕ) ↦
        (mergeMaxEntry q.1.2 q.2).take q.1.1)
      (encPair (encPair encUnary encL) encE) encL := by
    let encQ := encPair (encPair encUnary encL) encE
    have hcap := (ComputableInPolyTime.fst encUnary encL).comp'
      (ComputableInPolyTime.fst (encPair encUnary encL) encE)
    have hacc := (ComputableInPolyTime.snd encUnary encL).comp'
      (ComputableInPolyTime.fst (encPair encUnary encL) encE)
    have hentry := ComputableInPolyTime.snd (encPair encUnary encL) encE
    have hkeyEq : ComputableInPolyTime (fun r : (ProperDPState × ℕ) × (ProperDPState × ℕ) ↦
        r.2.1 == r.1.1) (encPair encE encE) encBool :=
      ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encProperDPState encNat).comp'
          (ComputableInPolyTime.snd encE encE))
        ((ComputableInPolyTime.fst encProperDPState encNat).comp'
          (ComputableInPolyTime.fst encE encE))
    have hany := ComputableInPolyTime.anyWith hkeyEq hentry hacc
    have hupd : ComputableInPolyTime
        (fun r : (ProperDPState × ℕ) × (ProperDPState × ℕ) ↦
          if r.2.1 == r.1.1 then (r.2.1, max r.2.2 r.1.2) else r.2)
        (encPair encE encE) encE := by
      have hp := ComputableInPolyTime.snd encE encE
      have he := ComputableInPolyTime.fst encE encE
      have hp1 := (ComputableInPolyTime.fst encProperDPState encNat).comp' hp
      have hp2 := (ComputableInPolyTime.snd encProperDPState encNat).comp' hp
      have he2 := (ComputableInPolyTime.snd encProperDPState encNat).comp' he
      have hmax : ComputableInPolyTime
          (fun r : (ProperDPState × ℕ) × (ProperDPState × ℕ) ↦ max r.2.2 r.1.2)
          (encPair encE encE) encNat :=
        ((computableInPolyTime_binary_le' hp2 he2).ite he2 hp2).of_enc_eq fun r ↦
          congrArg encNat (by split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega)
      exact hkeyEq.ite (hp1.prod hmax) hp
    have hmap := ComputableInPolyTime.mapWith hupd hentry hacc
    have hsing : ComputableInPolyTime (fun q ↦ [q.2]) encQ encL :=
      (ComputableInPolyTime.cons encE).comp' (hentry.prod (ComputableInPolyTime.const []))
    have happ := (ComputableInPolyTime.listAppend encE).comp' (hacc.prod hsing)
    have hmerge : ComputableInPolyTime
        (fun q : (ℕ × List (ProperDPState × ℕ)) × (ProperDPState × ℕ) ↦ mergeMaxEntry q.1.2 q.2)
        encQ encL :=
      (hany.ite hmap happ).of_enc_eq fun q ↦ congrArg encL (mergeMaxEntry_eq q.1.2 q.2)
    exact ComputableInPolyTime.listTakeWithInput hmerge hcap
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encUnary) (encA := encE) (encB := encL) (encL := encL)
    (par := Prod.fst)
    (list := Prod.snd)
    (init := fun _ ↦ [])
    (step := fun cap acc e ↦ (mergeMaxEntry acc e).take cap)
    (ComputableInPolyTime.fst encUnary encL)
    (ComputableInPolyTime.snd encUnary encL)
    (ComputableInPolyTime.const [])
    hstep
    (invariant := fun p _ acc ↦ acc.length ≤ p.1 ∧ ∀ e ∈ acc, e ∈ p.2)
    (hbase := fun _ ↦ ⟨Nat.zero_le _, by simp⟩)
    (hpreserve := fun p _ acc e hpref ⟨_, hsub⟩ ↦ by
      refine ⟨List.length_take_le _ _, fun q hq ↦ ?_⟩
      rcases mergeMaxEntry_mem_subset acc e (List.mem_of_mem_take hq) with h1 | rfl
      · exact hsub q h1
      · exact hpref.subset (by simp))
    (size := fun p ↦ p.1 * (2 * (encL p.2).length + 1))
    (hsize := ((ComputableInPolyTime.fst encUnary encL).polyBounded).mul
      (((PolyBounded.const 2).mul (ComputableInPolyTime.snd encUnary encL).polyBounded_length).add
        (PolyBounded.const 1)))
    (hbound := fun p _ acc _ ⟨hlen, hsub⟩ ↦ by
      have h1 := length_encList_le encE acc fun e he ↦
        SizedListEncoding.length_elem_le (encA := encE) (encL := encL) p.2 e (hsub e he)
      exact h1.trans (Nat.mul_le_mul_right _ hlen))
  exact hfold.1.of_enc_eq fun _ ↦ congrArg encL (mergeMaxTableCapped_eq _ _)

/-- `properDPStepCapped` is computable in polynomial time. -/
theorem computableInPolyTime_properDPStepCapped :
    ComputableInPolyTime
      (fun q : (((List Job × (ℕ × (ℕ × ℕ))) × (Bool × (ℤ × ℤ))) × List (ProperDPState × ℕ)) ↦
        properDPStepCapped q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
          q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair
        (encPair (encPair (encList encJob) (encPair encUnary (encPair encUnary encUnary)))
          (encPair encBool (encPair encIntBin encIntBin)))
        (encList (encPair encProperDPState encNat)))
      (encList (encPair encProperDPState encNat)) := by
  let encCfg := encPair (encPair (encList encJob) (encPair encUnary (encPair encUnary encUnary)))
    (encPair encBool (encPair encIntBin encIntBin))
  let encTbl := encList (encPair encProperDPState encNat)
  let encQ := encPair encCfg encTbl
  have hcfg := ComputableInPolyTime.fst encCfg encTbl
  have htbl := ComputableInPolyTime.snd encCfg encTbl
  have hjobs := (ComputableInPolyTime.fst (encList encJob) _).comp'
    ((ComputableInPolyTime.fst _ _).comp' hcfg)
  have hK := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp'
    ((ComputableInPolyTime.snd (encList encJob) _).comp'
      ((ComputableInPolyTime.fst _ _).comp' hcfg))
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp'
      ((ComputableInPolyTime.snd (encList encJob) _).comp'
        ((ComputableInPolyTime.fst _ _).comp' hcfg)))
  have hcap := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp'
      ((ComputableInPolyTime.snd (encList encJob) _).comp'
        ((ComputableInPolyTime.fst _ _).comp' hcfg)))
  have htime := (ComputableInPolyTime.snd _ _).comp' hcfg
  have ht := (ComputableInPolyTime.snd encIntBin encIntBin).comp'
    ((ComputableInPolyTime.snd encBool (encPair encIntBin encIntBin)).comp' htime)
  have helig : ComputableInPolyTime (fun q ↦ eligibleAtSlot q.1.1.1 q.1.1.2.1 q.1.2.2.2)
      encQ (encList encUnary) :=
    (computableInPolyTime_eligibleAtSlot.comp' ((hjobs.prod hK).prod ht)).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hsubs : ComputableInPolyTime
      (fun q ↦ sublistsUpToCapped q.1.1.2.2.1 q.1.1.2.2.2
        (eligibleAtSlot q.1.1.1 q.1.1.2.1 q.1.2.2.2))
      encQ (encList (encList encUnary)) :=
    (computableInPolyTime_sublistsUpToCapped.comp' ((hm.prod hcap).prod helig)).of_enc_eq
      fun _ ↦ congrArg (encList (encList encUnary)) rfl
  let innerFn :
      ((((List Job × (ℕ × (ℕ × ℕ))) × (Bool × (ℤ × ℤ))) × List (ProperDPState × ℕ)) ×
        (ProperDPState × ℕ)) → List ℕ → List (ProperDPState × ℕ) :=
    fun r X ↦ properStepOne r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2.1
      r.1.1.2.1 r.1.1.2.2.1 r.1.1.2.2.2 r.2.1 r.2.2 X
  have hinner : ComputableInPolyTime (fun s ↦ innerFn s.1 s.2)
      (encPair (encPair encQ (encPair encProperDPState encNat)) (encList encUnary))
      (encList (encPair encProperDPState encNat)) := by
    let encR := encPair encQ (encPair encProperDPState encNat)
    have hq := (ComputableInPolyTime.fst encQ (encPair encProperDPState encNat)).comp'
      (ComputableInPolyTime.fst encR (encList encUnary))
    have hentry := (ComputableInPolyTime.snd encQ (encPair encProperDPState encNat)).comp'
      (ComputableInPolyTime.fst encR (encList encUnary))
    have hX := ComputableInPolyTime.snd encR (encList encUnary)
    have harg := (((hjobs.comp' hq).prod ((hK.comp' hq).prod (hm.comp' hq))).prod
      (htime.comp' hq)).prod (hentry.prod hX)
    exact (computableInPolyTime_properStepOne.comp' harg).of_enc_eq fun _ ↦ congrArg encTbl rfl
  have hmid := ComputableInPolyTime.flatMapWithInput (f := innerFn)
    (hsubs.comp' (ComputableInPolyTime.fst encQ (encPair encProperDPState encNat))) hinner
  have hraw := ComputableInPolyTime.flatMapWithInput
    (f := fun q entry ↦
      (sublistsUpToCapped q.1.1.2.2.1 q.1.1.2.2.2
        (eligibleAtSlot q.1.1.1 q.1.1.2.1 q.1.2.2.2)).flatMap
        (innerFn (q, entry)))
    htbl hmid
  exact (computableInPolyTime_mergeMaxTableCapped.comp' (hcap.prod hraw)).of_enc_eq
    fun _ ↦ congrArg encTbl (properDPStepCapped_eq _ _ _ _ _ _ _ _)

/-- `properDPCapped` is computable in polynomial time on `(x, cap)` with unary budget `K` and
unary table cap `cap`. -/
theorem computableInPolyTime_properDPCapped :
    ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦ properDPCapped p.1 p.2)
      (encPair encDecisionInstanceUnaryK encUnary) encNat := by
  let encIn := encPair encDecisionInstanceUnaryK encUnary
  let encTbl := encList (encPair encProperDPState encNat)
  have hx := ComputableInPolyTime.fst encDecisionInstanceUnaryK encUnary
  have hcap := ComputableInPolyTime.snd encDecisionInstanceUnaryK encUnary
  have hinst := computableInPolyTime_decisionUnaryK_inst.comp' hx
  have hjobs := computableInPolyTime_activeTimeUnaryK_jobs.comp' hinst
  have hK := computableInPolyTime_activeTimeUnaryK_budget.comp' hinst
  have hm := computableInPolyTime_activeTimeUnaryK_capacity.comp' hinst
  have hn := (ComputableInPolyTime.length_list encJob).comp' hjobs
  have hm' := ComputableInPolyTime.binary_min_unary' hn hm
  have hm'Eq : ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦
      min p.1.inst.capacity p.1.inst.jobs.length) encIn encUnary :=
    hm'.of_enc_eq fun p ↦ congrArg encUnary (Nat.min_comm _ _)
  have hjobs' : ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦
      sortProperJobs p.1.inst.jobs) encIn (encList encJob) :=
    (computableInPolyTime_sortProperJobs.comp' hjobs).of_enc_eq
      fun _ ↦ congrArg (encList encJob) rfl
  have hslots : ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦
      sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget)
      encIn (encList encIntBin) :=
    (computableInPolyTime_sortedCanonicalSlots.comp' (hjobs'.prod hK)).of_enc_eq
      fun _ ↦ congrArg (encList encIntBin) rfl
  have hzip : ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦
      (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).zipIdx)
      encIn (encList (encPair encIntBin encUnary)) :=
    ((ComputableInPolyTime.zipIdx encIntBin).comp' hslots).of_enc_eq
      fun _ ↦ congrArg (encList (encPair encIntBin encUnary)) rfl
  let parFn : DecisionInstance × ℕ → (List Job × (ℕ × (ℕ × ℕ))) × List ℤ :=
    fun p ↦ ((sortProperJobs p.1.inst.jobs,
      (p.1.inst.budget, (min p.1.inst.capacity p.1.inst.jobs.length, p.2))),
      sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget)
  let encPar := encPair (encPair (encList encJob) (encPair encUnary (encPair encUnary encUnary)))
    (encList encIntBin)
  have hpar : ComputableInPolyTime parFn encIn encPar :=
    (hjobs'.prod (hK.prod (hm'Eq.prod hcap))).prod hslots
  let stepFn : ((List Job × (ℕ × (ℕ × ℕ))) × List ℤ) → List (ProperDPState × ℕ) → (ℤ × ℕ) →
      List (ProperDPState × ℕ) :=
    fun par tbl tk ↦
      properDPStepCapped par.1.1 par.1.2.1 par.1.2.2.1 par.1.2.2.2
        (decide (0 < tk.2)) (par.2.getD (tk.2 - 1) 0) tk.1 tbl
  have hstep : ComputableInPolyTime (fun q ↦ stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encTbl) (encPair encIntBin encUnary)) encTbl := by
    have hp := (ComputableInPolyTime.fst encPar encTbl).comp'
      (ComputableInPolyTime.fst (encPair encPar encTbl) (encPair encIntBin encUnary))
    have htbl := (ComputableInPolyTime.snd encPar encTbl).comp'
      (ComputableInPolyTime.fst (encPair encPar encTbl) (encPair encIntBin encUnary))
    have htk := ComputableInPolyTime.snd (encPair encPar encTbl) (encPair encIntBin encUnary)
    have hcfg1 := (ComputableInPolyTime.fst _ (encList encIntBin)).comp' hp
    have hsl := (ComputableInPolyTime.snd _ (encList encIntBin)).comp' hp
    have ht := (ComputableInPolyTime.fst encIntBin encUnary).comp' htk
    have hk := (ComputableInPolyTime.snd encIntBin encUnary).comp' htk
    have hhasPrev := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hk
    have hhPrev := ComputableInPolyTime.listGetDWithInput hsl
      (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)) (0 : ℤ)
    have harg := (hcfg1.prod (hhasPrev.prod (hhPrev.prod ht))).prod htbl
    exact (computableInPolyTime_properDPStepCapped.comp' harg).of_enc_eq fun _ ↦ congrArg encTbl rfl
  let sumW : DecisionInstance × ℕ → ℕ := fun p ↦ ((sortProperJobs p.1.inst.jobs).map Job.weight).sum
  have hsumW : ComputableInPolyTime sumW encIn encNat :=
    (ComputableInPolyTime.binary_sum.comp'
      (ComputableInPolyTime.mapWith
        (computableInPolyTime_job_weight.comp' (ComputableInPolyTime.snd encUnary encJob))
        (ComputableInPolyTime.const 0) hjobs')).of_enc_eq fun _ ↦ congrArg encNat rfl
  have hsizeW : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ Nat.size (sumW p)) :=
    (ComputableInPolyTime.binary_size.comp' hsumW).polyBounded
  have hslen : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length) :=
    ((ComputableInPolyTime.length_list encIntBin).comp' hslots).polyBounded
  let stSize : DecisionInstance × ℕ → ℕ := fun p ↦
    2 * (p.1.inst.jobs.length * (2 * (2 * p.1.inst.jobs.length + 1 + p.1.inst.budget) + 1)) +
    1 + (2 * p.1.inst.jobs.length + 1 + p.1.inst.budget)
  let entrySize : DecisionInstance × ℕ → ℕ := fun p ↦
    2 * stSize p + 1 + (Nat.size (sumW p) + 3) *
      ((sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length + 1)
  let tblSize : DecisionInstance × ℕ → ℕ := fun p ↦ p.2 * (2 * entrySize p + 1)
  have htblSizePB : PolyBounded (fun p ↦ (encIn p).length) tblSize := by
    have hnPB := hn.polyBounded
    have hKPB := hK.polyBounded
    have hcapPB := hcap.polyBounded
    have hstPB : PolyBounded (fun p ↦ (encIn p).length) stSize :=
      (((PolyBounded.const 2).mul (hnPB.mul
        (((PolyBounded.const 2).mul
          ((((PolyBounded.const 2).mul hnPB).add (PolyBounded.const 1)).add hKPB)).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
        ((((PolyBounded.const 2).mul hnPB).add (PolyBounded.const 1)).add hKPB)
    have hentryPB : PolyBounded (fun p ↦ (encIn p).length) entrySize :=
      (((PolyBounded.const 2).mul hstPB).add (PolyBounded.const 1)).add
        ((hsizeW.add (PolyBounded.const 3)).mul (hslen.add (PolyBounded.const 1)))
    exact hcapPB.mul (((PolyBounded.const 2).mul hentryPB).add (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encPair encIntBin encUnary)
    (encB := encTbl) (encL := encList (encPair encIntBin encUnary))
    (par := parFn)
    (list := fun p ↦ (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).zipIdx)
    (init := fun p ↦ ([(⟨[], 0, 0⟩, 0)] : List (ProperDPState × ℕ)).take p.2)
    (step := stepFn)
    hpar hzip
    (ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.const ([(⟨[], 0, 0⟩, 0)] : List (ProperDPState × ℕ))) hcap)
    hstep
    (invariant := fun p consumed tbl ↦
      tbl.length ≤ p.2 ∧
      ∀ e ∈ tbl,
        e.1.carried.length ≤ p.1.inst.jobs.length ∧
        (∀ r ∈ e.1.carried, r.1 < p.1.inst.jobs.length ∧ r.2 ≤ e.1.usedBudget) ∧
        e.1.cut ≤ p.1.inst.jobs.length ∧
        e.1.usedBudget ≤ p.1.inst.budget ∧
        e.2 ≤ consumed.length * sumW p)
    (hbase := fun p ↦ ⟨List.length_take_le _ _, fun e he ↦ by
      have hmem := List.mem_of_mem_take he
      rw [List.mem_singleton] at hmem; subst hmem
      exact ⟨Nat.zero_le _, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩)
    (hpreserve := fun p consumed tbl tk _ ⟨_, hinv⟩ ↦ by
      dsimp only [stepFn, parFn]
      rw [properDPStepCapped_eq]
      refine ⟨(mergeMaxTableCapped_spec p.2 _).1, fun e he ↦ ?_⟩
      have hraw := (mergeMaxTableCapped_spec p.2 _).2 e he
      obtain ⟨prev, hprev, h1⟩ := List.mem_flatMap.mp hraw
      obtain ⟨X, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, hpc, _, _, hpv⟩ := hinv prev hprev
      have hlenEq : (sortProperJobs p.1.inst.jobs).length = p.1.inst.jobs.length := by
        rw [sortProperJobs_eq]; exact (insertSort_perm properLe _).length_eq
      obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ :=
        properStepOne_bounds (fun r hr ↦ (hpc r hr).2) h2
      rw [hlenEq] at hl1 hl2 hl3
      refine ⟨hl1, hl2, hl3, hl4, ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      dsimp only [sumW] at hpv ⊢
      omega)
    (size := tblSize)
    (hsize := htblSizePB)
    (hbound := fun p consumed tbl hpref ⟨hlen, hinv⟩ ↦ by
      have hcons_le : consumed.length ≤
          (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length := by
        simpa [List.length_zipIdx] using hpref.length_le
      refine (length_encList_le (encPair encProperDPState encNat) tbl fun e he ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨hclen, hcbnd, hcut, hbud, hv⟩ := hinv e he
      rw [length_encPair]
      have hcar_len : (encList (encPair encUnary encUnary) e.1.carried).length ≤
          p.1.inst.jobs.length * (2 * (2 * p.1.inst.jobs.length + 1 + p.1.inst.budget) + 1) := by
        have h1 := length_encList_le (encPair encUnary encUnary) e.1.carried
          (b := 2 * p.1.inst.jobs.length + 1 + p.1.inst.budget) fun r hr ↦ by
          obtain ⟨hr1, hr2⟩ := hcbnd r hr
          simp only [length_encPair, encUnary_apply, List.length_replicate]
          omega
        exact h1.trans (Nat.mul_le_mul_right _ hclen)
      have hst_len : (encProperDPState e.1).length ≤ stSize p := by
        rw [length_encProperDPState]
        dsimp only [stSize]
        omega
      have hv_le : e.2 ≤ sumW p *
          ((sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length +
            1) ^ 1 := by
        rw [pow_one, mul_comm]
        exact hv.trans (Nat.mul_le_mul_right _ (hcons_le.trans (Nat.le_succ _)))
      have hv_len : (encNat e.2).length ≤ (Nat.size (sumW p) + 3) *
          ((sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length + 1) := by
        have hlog := length_encNat_le_of_le_mul_pow hv_le
        have hlog_le : Nat.log2
            (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length ≤
            (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget).length :=
          Nat.log2_le_self _
        exact hlog.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog_le 1))
      dsimp only [entrySize]
      omega)
  have hfinal : ComputableInPolyTime
      (fun p : DecisionInstance × ℕ ↦
        (properDPTableCapped (sortProperJobs p.1.inst.jobs) p.1.inst.budget
          (min p.1.inst.capacity p.1.inst.jobs.length) p.2
          (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget)).filter
          fun e ↦ e.1.carried.isEmpty)
      encIn encTbl := by
    have htblC := hfold.1.of_enc_eq fun _ ↦ congrArg encTbl (properDPTableCapped_eq _ _ _ _ _)
    have hisEmpty : ComputableInPolyTime
        (fun r : (DecisionInstance × ℕ) × (ProperDPState × ℕ) ↦ r.2.1.carried.isEmpty)
        (encPair encIn (encPair encProperDPState encNat)) encBool :=
      (ComputableInPolyTime.unary_eq'
        ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
          (computableInPolyTime_properDPState_carried.comp'
            ((ComputableInPolyTime.fst encProperDPState encNat).comp'
              (ComputableInPolyTime.snd encIn (encPair encProperDPState encNat)))))
        (ComputableInPolyTime.const 0)).of_enc_eq fun r ↦ congrArg encBool <| by
          cases r.2.1.carried <;> simp
    exact ComputableInPolyTime.filterWithInput htblC hisEmpty
  have hmaxFold := ComputableInPolyTime.foldl_spec
    (encIn := encIn) (encA := encPair encProperDPState encNat) (encB := encNat) (encL := encTbl)
    (list := fun p ↦ (properDPTableCapped (sortProperJobs p.1.inst.jobs) p.1.inst.budget
      (min p.1.inst.capacity p.1.inst.jobs.length) p.2
      (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget)).filter
      fun e ↦ e.1.carried.isEmpty)
    (init := fun _ ↦ 0)
    (step := fun best e ↦ max best e.2)
    hfinal
    (ComputableInPolyTime.const 0)
    (((computableInPolyTime_binary_le'
      (ComputableInPolyTime.fst encNat (encPair encProperDPState encNat))
      ((ComputableInPolyTime.snd encProperDPState encNat).comp'
        (ComputableInPolyTime.snd encNat (encPair encProperDPState encNat)))).ite
      ((ComputableInPolyTime.snd encProperDPState encNat).comp'
        (ComputableInPolyTime.snd encNat (encPair encProperDPState encNat)))
      (ComputableInPolyTime.fst encNat (encPair encProperDPState encNat))).of_enc_eq fun r ↦
        congrArg encNat (by split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega))
    (invariant := fun p _ best ↦ best = 0 ∨ ∃ e ∈ (properDPTableCapped
      (sortProperJobs p.1.inst.jobs) p.1.inst.budget
      (min p.1.inst.capacity p.1.inst.jobs.length) p.2
      (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget)).filter
      (fun e ↦ e.1.carried.isEmpty), best = e.2)
    (hbase := fun _ ↦ Or.inl rfl)
    (hpreserve := fun _ _ best e hpref hinv ↦ by
      rcases le_total best e.2 with hle | hle
      · rw [max_eq_right hle]; exact Or.inr ⟨e, hpref.subset (by simp), rfl⟩
      · rw [max_eq_left hle]; exact hinv)
    (size := fun p ↦ (encTbl ((properDPTableCapped (sortProperJobs p.1.inst.jobs) p.1.inst.budget
      (min p.1.inst.capacity p.1.inst.jobs.length) p.2
      (sortedCanonicalSlots (sortProperJobs p.1.inst.jobs) p.1.inst.budget)).filter
      fun e ↦ e.1.carried.isEmpty)).length + (encNat 0).length)
    (hsize := hfinal.polyBounded_length.add (PolyBounded.const _))
    (hbound := fun p _ best _ hinv ↦ by
      rcases hinv with rfl | ⟨e, he, rfl⟩
      · exact Nat.le_add_left _ _
      · have h1 := SizedListEncoding.length_elem_le (encA := encPair encProperDPState encNat)
          (encL := encTbl) _ e he
        have h2 : (encNat e.2).length ≤ (encPair encProperDPState encNat e).length := by
          rw [length_encPair]; omega
        exact (h2.trans h1).trans (Nat.le_add_right _ _))
  have htriv : ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦
      decide (min p.1.inst.capacity p.1.inst.jobs.length = 0) || decide (p.1.inst.budget = 0))
      encIn encBool :=
    (ComputableInPolyTime.unary_eq' hm'Eq (ComputableInPolyTime.const 0)).bool_or'
      (ComputableInPolyTime.unary_eq' hK (ComputableInPolyTime.const 0))
  exact (htriv.ite (ComputableInPolyTime.const 0) hmaxFold.1).of_enc_eq fun p ↦
    congrArg encNat (properDPCapped_eq p.1 p.2)

/-! ### Proper-interval decision problem and `XP` membership (Theorem 3) -/

/-- Decision language for weighted-throughput active-time scheduling on proper intervals with
nonempty windows and positive processing times. -/
def ProperActiveTimeDecision : Set DecisionInstance :=
  {x | IsProperFamily x.inst.jobs ∧
    (∀ j ∈ x.inst.jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime) ∧
    x.target ≤ optThroughput x.inst.jobs x.inst.budget x.inst.capacity}

/-- Membership characterization for `ProperActiveTimeDecision`. -/
theorem mem_properActiveTimeDecision_iff {x : DecisionInstance} :
    x ∈ ProperActiveTimeDecision ↔
      IsProperFamily x.inst.jobs ∧
      (∀ j ∈ x.inst.jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime) ∧
      x.target ≤ optThroughput x.inst.jobs x.inst.budget x.inst.capacity :=
  Iff.rfl

/-- Boolean recognizer for valid proper-interval job lists (nonempty windows, positive processing
times, and no window strictly containing another). -/
def isValidProperJobsBool (jobs : List Job) : Bool :=
  (jobs.all fun j ↦ decide (j.release ≤ j.deadline) && decide (0 < j.processingTime)) &&
  (jobs.all fun a ↦ jobs.all fun b ↦
    !(decide (b.release ≤ a.release) && decide (a.deadline ≤ b.deadline) &&
      (decide (b.release < a.release) || decide (a.deadline < b.deadline))))

/-- `isValidProperJobsBool` decides validity and `IsProperFamily`. -/
theorem isValidProperJobsBool_eq_true_iff (jobs : List Job) :
    isValidProperJobsBool jobs = true ↔
      IsProperFamily jobs ∧ ∀ j ∈ jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime := by
  simp only [isValidProperJobsBool, Bool.and_eq_true, List.all_eq_true, isProperFamily_iff]
  constructor
  · rintro ⟨hvalid, hnop⟩
    have hvalid' : ∀ j ∈ jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime := fun j hj ↦ by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hvalid j hj
    refine ⟨fun i j hss ↦ ?_, hvalid'⟩
    have hi := hvalid' _ (List.getElem_mem i.isLt)
    have hj := hvalid' _ (List.getElem_mem j.isLt)
    rw [Finset.ssubset_iff_subset_ne] at hss
    have hrel : (jobs[j]).release ≤ (jobs[i]).release := by
      have hmem : (jobs[i]).release ∈ (jobs[j]).window :=
        hss.1 (Job.mem_window.mpr ⟨le_rfl, hi.1⟩)
      exact (Job.mem_window.mp hmem).1
    have hdead : (jobs[i]).deadline ≤ (jobs[j]).deadline := by
      have hmem : (jobs[i]).deadline ∈ (jobs[j]).window :=
        hss.1 (Job.mem_window.mpr ⟨hi.1, le_rfl⟩)
      exact (Job.mem_window.mp hmem).2
    have hstrict : (jobs[j]).release < (jobs[i]).release ∨
      (jobs[i]).deadline < (jobs[j]).deadline := by
      by_contra hnot
      push Not at hnot
      apply hss.2
      ext t; simp only [Job.mem_window]; omega
    have hbad := hnop _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hbad
    exact hbad ⟨⟨hrel, hdead⟩, hstrict⟩
  · rintro ⟨hproper, hvalid⟩
    refine ⟨fun j hj ↦ by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hvalid j hj,
      fun a ha b hb ↦ ?_⟩
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    rintro ⟨⟨hrel, hdead⟩, hstrict⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    apply hproper ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
    · rw [Job.mem_window] at ht ⊢; simp only [Fin.getElem_fin] at ht ⊢; omega
    · simp only [Fin.getElem_fin] at heq
      rcases hstrict with hrlt | hdlt
      · have hmem : (jobs[j]).release ∈ (jobs[j]).window :=
          Job.mem_window.mpr ⟨le_rfl, (hvalid _ (List.getElem_mem hj)).1⟩
        rw [← heq, Job.mem_window] at hmem; omega
      · have hmem : (jobs[j]).deadline ∈ (jobs[j]).window :=
          Job.mem_window.mpr ⟨(hvalid _ (List.getElem_mem hj)).1, le_rfl⟩
        rw [← heq, Job.mem_window] at hmem; omega

/-- `isValidProperJobsBool` is computable in polynomial time. -/
theorem computableInPolyTime_isValidProperJobsBool :
    ComputableInPolyTime isValidProperJobsBool (encList encJob) encBool := by
  have hposTest : ComputableInPolyTime
      (fun r : Bool × Job ↦ decide (0 < r.2.processingTime)) (encPair encBool encJob) encBool :=
    (computableInPolyTime_binary_le' (ComputableInPolyTime.const 1)
      (computableInPolyTime_job_processingTime.comp'
        (ComputableInPolyTime.snd encBool encJob))).of_enc_eq fun r ↦ congrArg encBool <| by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
  have hvalid : ComputableInPolyTime
      (fun jobs : List Job ↦
        jobs.all fun j ↦ decide (j.release ≤ j.deadline) && decide (0 < j.processingTime))
      (encList encJob) encBool :=
    ComputableInPolyTime.allWith
      ((ComputableInPolyTime.intBin_le'
        (computableInPolyTime_job_release.comp' (ComputableInPolyTime.snd encBool encJob))
        (computableInPolyTime_job_deadline.comp'
          (ComputableInPolyTime.snd encBool encJob))).bool_and' hposTest)
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
  have hpairTest : ComputableInPolyTime
      (fun p : Job × Job ↦
        !(decide (p.2.release ≤ p.1.release) && decide (p.1.deadline ≤ p.2.deadline) &&
          (decide (p.2.release < p.1.release) || decide (p.1.deadline < p.2.deadline))))
      (encPair encJob encJob) encBool := by
    have ha := ComputableInPolyTime.fst encJob encJob
    have hb := ComputableInPolyTime.snd encJob encJob
    have h1 := ComputableInPolyTime.intBin_le'
      (computableInPolyTime_job_release.comp' hb) (computableInPolyTime_job_release.comp' ha)
    have h2 := ComputableInPolyTime.intBin_le'
      (computableInPolyTime_job_deadline.comp' ha) (computableInPolyTime_job_deadline.comp' hb)
    have h3 := ComputableInPolyTime.intBin_lt'
      (computableInPolyTime_job_release.comp' hb) (computableInPolyTime_job_release.comp' ha)
    have h4 := ComputableInPolyTime.intBin_lt'
      (computableInPolyTime_job_deadline.comp' ha) (computableInPolyTime_job_deadline.comp' hb)
    exact ComputableInPolyTime.bool_not.comp' ((h1.bool_and' h2).bool_and' (h3.bool_or' h4))
  have hinner : ComputableInPolyTime
      (fun p : List Job × Job ↦ p.1.all fun b ↦
        !(decide (b.release ≤ p.2.release) && decide (p.2.deadline ≤ b.deadline) &&
          (decide (b.release < p.2.release) || decide (p.2.deadline < b.deadline))))
      (encPair (encList encJob) encJob) encBool :=
    ComputableInPolyTime.allWith hpairTest
      (ComputableInPolyTime.snd (encList encJob) encJob)
      (ComputableInPolyTime.fst (encList encJob) encJob)
  have hproper := ComputableInPolyTime.allWith hinner ComputableInPolyTime.id'
    ComputableInPolyTime.id'
  exact (hvalid.bool_and' hproper).of_enc_eq
    fun _ ↦ congrArg encBool (by unfold isValidProperJobsBool; rfl)

/-- **Theorem 3 (`XP` membership, `main.tex:577–600`)**: Weighted-throughput active-time scheduling
on proper intervals is solvable in time `f(m) · |x|^{g(m)}` (i.e., belongs to `XP` parameterized by
machine capacity `m` when the active-time budget `K` is encoded in unary). -/
theorem properActiveTime_mem_XP :
    ProperActiveTimeDecision ∈
      XP encDecisionInstanceUnaryK (fun x ↦ x.inst.capacity) := by
  -- Define the polynomial-time unary padding exponent `ν(x) = (2m' + 1) * ((n + 1)(K + 1)).size`.
  let ν : DecisionInstance → ℕ := fun x ↦
    let n := x.inst.jobs.length
    let K := x.inst.budget
    let m' := min x.inst.capacity n
    (2 * m' + 1) * ((n + 1) * (K + 1)).size
  have hν : ComputableInPolyTime ν encDecisionInstanceUnaryK encUnary := by
    have hinst := computableInPolyTime_decisionUnaryK_inst
    have hjobs := computableInPolyTime_activeTimeUnaryK_jobs.comp' hinst
    have hK := computableInPolyTime_activeTimeUnaryK_budget.comp' hinst
    have hm := computableInPolyTime_activeTimeUnaryK_capacity.comp' hinst
    have hn := (ComputableInPolyTime.length_list encJob).comp' hjobs
    have hm' : ComputableInPolyTime
        (fun x : DecisionInstance ↦ min x.inst.capacity x.inst.jobs.length)
        encDecisionInstanceUnaryK encUnary :=
      (ComputableInPolyTime.binary_min_unary' hn hm).of_enc_eq fun x ↦
        congrArg encUnary (Nat.min_comm _ _)
    have hB := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' hK (ComputableInPolyTime.const 1))
    have hBsize := ComputableInPolyTime.binary_size.comp'
      (ComputableInPolyTime.unary_to_binary.comp' hB)
    have hexp := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm')
      (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.unary_mul' hexp hBsize).of_enc_eq fun _ ↦ congrArg encUnary rfl
  -- Define the padded polynomial-time decider `dec (x, cap)`.
  let dec : DecisionInstance × ℕ → Bool := fun p ↦
    isValidProperJobsBool p.1.inst.jobs && decide (p.1.target ≤ properDPCapped p.1 p.2)
  have hdec : ComputableInPolyTime dec (encPair encDecisionInstanceUnaryK encUnary) encBool := by
    have hx := ComputableInPolyTime.fst encDecisionInstanceUnaryK encUnary
    have hjobs := computableInPolyTime_activeTimeUnaryK_jobs.comp'
      (computableInPolyTime_decisionUnaryK_inst.comp' hx)
    have ht := computableInPolyTime_decisionUnaryK_target.comp' hx
    have hval := (computableInPolyTime_isValidProperJobsBool.comp' hjobs).of_enc_eq
      fun _ ↦ congrArg encBool rfl
    have hle := computableInPolyTime_binary_le' ht computableInPolyTime_properDPCapped
    exact (hval.bool_and' hle).of_enc_eq fun _ ↦ congrArg encBool rfl
  -- Lift via `exists_computableInO_pad` and polynomial bound on `(n + 1) * (K + 1)`.
  have hB_poly : PolyBounded (fun x ↦ (encDecisionInstanceUnaryK x).length)
      (fun x ↦ (x.inst.jobs.length + 1) * (x.inst.budget + 1)) := by
    have hinst := computableInPolyTime_decisionUnaryK_inst
    have hjobs := computableInPolyTime_activeTimeUnaryK_jobs.comp' hinst
    have hK := computableInPolyTime_activeTimeUnaryK_budget.comp' hinst
    have hn := (ComputableInPolyTime.length_list encJob).comp' hjobs
    exact (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' hK (ComputableInPolyTime.const 1))).polyBounded
  obtain ⟨cB, dB, hBle⟩ := hB_poly.exists_le
  obtain ⟨C, D, hO⟩ := hdec.exists_computableInO_pad hν
  rw [mem_XP]
  refine ⟨fun m ↦ C * (2 * (cB + 1)) ^ (D * (2 * m + 1)), fun m ↦ dB * D * (2 * m + 1) + D, ?_⟩
  refine DecidableInTimeO.of_computableInO hO (fun x ↦ ?_) (fun x ↦ ?_)
  · -- Correctness of `dec (x, 2 ^ ν x)`.
    simp only [ProperActiveTimeDecision, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isValidProperJobsBool_eq_true_iff, decide_eq_true_eq]
    have hcap_eq : ∀ (hprop : IsProperFamily x.inst.jobs)
        (hvalid : ∀ j ∈ x.inst.jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime),
        properDPCapped x (2 ^ ν x) = optThroughput x.inst.jobs x.inst.budget x.inst.capacity := by
      intro hprop hvalid
      set n := x.inst.jobs.length
      set K := x.inst.budget
      set m' := min x.inst.capacity n
      set B := (n + 1) * (K + 1)
      have hB_lt : B < 2 ^ B.size := Nat.lt_size_self B
      have hpow_le : B ^ (2 * m' + 1) ≤ 2 ^ ν x := by
        calc B ^ (2 * m' + 1)
            ≤ (2 ^ B.size) ^ (2 * m' + 1) := Nat.pow_le_pow_left hB_lt.le _
          _ = 2 ^ (B.size * (2 * m' + 1)) := (Nat.pow_mul 2 _ _).symm
          _ = 2 ^ ν x := by dsimp only [ν]; rw [mul_comm]
      have hsub_le : (n + 1) ^ m' ≤ 2 ^ ν x := by
        have h1 : n + 1 ≤ B := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
        have hB1 : 1 ≤ B := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos K)
        exact ((Nat.pow_le_pow_left h1 m').trans
          (Nat.pow_le_pow_right hB1 (by omega))).trans hpow_le
      have hcapEq : properDPCapped x (2 ^ ν x) = properDP x.inst.jobs K x.inst.capacity := by
        refine properDPCapped_eq_of_ge x (2 ^ ν x) Nat.one_le_two_pow hsub_le fun k hk ↦ ?_
        have hperm : (sortProperJobs x.inst.jobs).Perm x.inst.jobs := by
          rw [sortProperJobs_eq]; exact insertSort_perm properLe _
        have hpos' : ∀ j ∈ sortProperJobs x.inst.jobs, 0 < j.processingTime :=
          fun j hj ↦ (hvalid j (hperm.subset hj)).2
        have hslots := (sortedCanonicalSlots_spec (sortProperJobs x.inst.jobs) K).1
        have hcard := card_properDPTablePrefix_le (K := K) (m := m') hpos' hslots hk
        rw [hperm.length_eq] at hcard
        exact hcard.trans hpow_le
      rw [hcapEq, properDP_eq_optThroughput (fun j hj ↦ (hvalid j hj).1)
        (fun j hj ↦ (hvalid j hj).2) hprop]
    constructor
    · rintro ⟨hprop, hvalid, htar⟩
      exact ⟨⟨hprop, hvalid⟩, (hcap_eq hprop hvalid) ▸ htar⟩
    · rintro ⟨⟨hprop, hvalid⟩, htar⟩
      exact ⟨hprop, hvalid, (hcap_eq hprop hvalid).symm ▸ htar⟩
  · -- Time bound: `C * 2 ^ (D * ν x) * (L + 1) ^ D ≤ f(m) * (L + 1) ^ g(m)`.
    set L := (encDecisionInstanceUnaryK x).length
    set n := x.inst.jobs.length
    set K := x.inst.budget
    set m := x.inst.capacity
    set m' := min m n
    set B := (n + 1) * (K + 1)
    have hB_pos : 0 < B := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos K)
    have h2size : 2 ^ B.size ≤ 2 * B := by
      have hsz_pos : 0 < B.size := Nat.size_pos.mpr hB_pos
      have hle : 2 ^ (B.size - 1) ≤ B := by
        have hEq : B.size = Nat.log 2 B + 1 := Nat.size_eq_log_two_add_one (Nat.ne_of_gt hB_pos)
        rw [hEq, Nat.add_sub_cancel]
        exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hB_pos)
      calc 2 ^ B.size = 2 ^ ((B.size - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (B.size - 1) := by rw [pow_succ']
        _ ≤ 2 * B := Nat.mul_le_mul_left 2 hle
    have hB_le : B ≤ (cB + 1) * (L + 1) ^ dB :=
      (hBle x).trans (Nat.mul_le_mul_right _ (Nat.le_succ cB))
    have h2size_L : 2 ^ B.size ≤ 2 * (cB + 1) * (L + 1) ^ dB := by
      calc 2 ^ B.size ≤ 2 * B := h2size
        _ ≤ 2 * ((cB + 1) * (L + 1) ^ dB) := Nat.mul_le_mul_left 2 hB_le
        _ = 2 * (cB + 1) * (L + 1) ^ dB := by ring
    have hpow_nat : 2 ^ (D * ν x) ≤
        (2 * (cB + 1)) ^ (D * (2 * m + 1)) * (L + 1) ^ (dB * D * (2 * m + 1)) := by
      have hm'_le : m' ≤ m := Nat.min_le_left m n
      have hexp_le : D * (2 * m' + 1) ≤ D * (2 * m + 1) :=
        Nat.mul_le_mul_left D (by omega)
      calc 2 ^ (D * ν x)
          = 2 ^ (B.size * (D * (2 * m' + 1))) := by dsimp only [ν]; congr 1; ring
        _ = (2 ^ B.size) ^ (D * (2 * m' + 1)) := Nat.pow_mul 2 _ _
        _ ≤ (2 * (cB + 1) * (L + 1) ^ dB) ^ (D * (2 * m' + 1)) := Nat.pow_le_pow_left h2size_L _
        _ ≤ (2 * (cB + 1) * (L + 1) ^ dB) ^ (D * (2 * m + 1)) :=
            Nat.pow_le_pow_right (by positivity) hexp_le
        _ = (2 * (cB + 1)) ^ (D * (2 * m + 1)) * ((L + 1) ^ dB) ^ (D * (2 * m + 1)) :=
            Nat.mul_pow _ _ _
        _ = (2 * (cB + 1)) ^ (D * (2 * m + 1)) * (L + 1) ^ (dB * D * (2 * m + 1)) := by
            rw [← Nat.pow_mul]; congr 2; ring
    have hnat : C * 2 ^ (D * ν x) * (L + 1) ^ D ≤
        C * (2 * (cB + 1)) ^ (D * (2 * m + 1)) * (L + 1) ^ (dB * D * (2 * m + 1) + D) := by
      calc C * 2 ^ (D * ν x) * (L + 1) ^ D
          ≤ C * ((2 * (cB + 1)) ^ (D * (2 * m + 1)) * (L + 1) ^ (dB * D * (2 * m + 1))) *
              (L + 1) ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpow_nat)
        _ = C * (2 * (cB + 1)) ^ (D * (2 * m + 1)) *
              ((L + 1) ^ (dB * D * (2 * m + 1)) * (L + 1) ^ D) := by
            ring
        _ = C * (2 * (cB + 1)) ^ (D * (2 * m + 1)) * (L + 1) ^ (dB * D * (2 * m + 1) + D) := by
            rw [← pow_add]
    exact_mod_cast hnat

end Papers.arxiv_2608_29418
