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

public import Papers.arxiv_2608_29418.LaminarFPTSub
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: Turing-Machine `FPT` Membership for Laminar Intervals (Theorem 4)

Proves polynomial-time Turing computability of the table-capped Section 4 laminar DP evaluator
`laminarDPCapped` under the **full binary** encoding `encDecisionInstance` and unary cap `cap`,
and lifts via `ComputableInPolyTime.exists_computableInO_pad` and
`DecidableInTimeO.of_computableInO` to establish Theorem 4 of `arXiv:2608.29418`
(`main.tex:610–745`): `LaminarActiveTimeDecision ∈ Cslib.Complexity.FPT encDecisionInstance
(fun x ↦ x.inst.budget + x.inst.capacity)`.

## Main definitions

* `LaminarActiveTimeDecision`: decision language of laminar-interval active-time instances with
  nonempty windows, positive processing times, and optimal weighted throughput at least `target`.

## Main results

* `computableInPolyTime_laminarDPCapped`: polynomial-time evaluation of `laminarDPCapped` under
  full binary `encDecisionInstance` and unary `cap`.
* `laminarActiveTime_mem_FPT` (**Theorem 4**): `LaminarActiveTimeDecision ∈ Cslib.Complexity.FPT
  encDecisionInstance (fun x ↦ x.inst.budget + x.inst.capacity)`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Encoding-length and profile-sum helpers -/

private lemma sum_addProfiles_le (a b : List ℕ) : (addProfiles a b).sum ≤ a.sum + b.sum := by
  rw [addProfiles_eq]
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have := ih ys
      omega

private lemma applyAlloc_length_sum_of_mem {cap t : ℕ} {h a : List ℕ}
    (ha : a ∈ boundedAllocListsCapped cap h.tail t) :
    (applyAlloc h a).length = h.length ∧ (applyAlloc h a).sum = h.sum := by
  obtain ⟨hal, hale⟩ := boundedAllocListsCapped_bounds ha
  cases h with
  | nil =>
    rw [applyAlloc_eq]
    simp
  | cons x xs =>
    have hal' : a.length = xs.length := by simpa using hal
    have hle : ∀ c < xs.length, a.getD c 0 ≤ (x :: xs).getD (c + 1) 0 := by
      intro c hc
      have h1 := hale c (by omega)
      simpa using h1
    have happ := applyAlloc_spec (m := xs.length) (h := x :: xs) rfl hal' hle
    exact ⟨happ.1, happ.2.1⟩

private lemma length_encNat_le_self (n : ℕ) : (encNat n).length ≤ n :=
  length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self

private lemma length_encNat_le_of_le_mul {v a b : ℕ} (h : v ≤ a * b) :
    (encNat v).length ≤ (encNat a).length + (encNat b).length := by
  refine length_encNat_le_of_lt_two_pow ?_
  have ha : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self a
  have hb : b < 2 ^ (encNat b).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self b
  calc v ≤ a * b := h
    _ < 2 ^ (encNat a).length * 2 ^ (encNat b).length := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ ((encNat a).length + (encNat b).length) := (pow_add ..).symm

private lemma length_encNat_le_of_le_add {v a b : ℕ} (h : v ≤ a + b) :
    (encNat v).length ≤ (encNat a).length + (encNat b).length + 1 := by
  refine length_encNat_le_of_lt_two_pow ?_
  have ha : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self a
  have hb : b < 2 ^ (encNat b).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self b
  have h1 : 2 ^ (encNat a).length ≤ 2 ^ ((encNat a).length + (encNat b).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h2 : 2 ^ (encNat b).length ≤ 2 ^ ((encNat a).length + (encNat b).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  rw [pow_succ']
  omega

private lemma length_encNat_le_of_le_mul_pow_nat {v a b k : ℕ} (h : v ≤ a * b ^ k) :
    (encNat v).length ≤ (encNat a).length + k * b := by
  refine length_encNat_le_of_lt_two_pow ?_
  have ha : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self a
  have hb : b ^ k ≤ 2 ^ (k * b) := by
    calc b ^ k ≤ (2 ^ b) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = 2 ^ (b * k) := (Nat.pow_mul 2 b k).symm
      _ = 2 ^ (k * b) := by rw [mul_comm]
  have hpos : 0 < 2 ^ (k * b) := by positivity
  calc v ≤ a * b ^ k := h
    _ ≤ a * 2 ^ (k * b) := Nat.mul_le_mul_left a hb
    _ < 2 ^ (encNat a).length * 2 ^ (k * b) := Nat.mul_lt_mul_of_pos_right ha hpos
    _ = 2 ^ ((encNat a).length + k * b) := (pow_add ..).symm

private lemma length_encProfile_le {K m : ℕ} {p : List ℕ} (hlen : p.length ≤ m + 1)
    (hsum : p.sum ≤ K) :
    (encList encUnary p).length ≤ (m + 1) * (2 * K + 1) := by
  have h1 := length_encList_le encUnary p (b := K) fun x hx ↦ by
    simpa [encUnary_apply] using (List.le_sum_of_mem hx).trans hsum
  exact h1.trans (Nat.mul_le_mul_right _ hlen)

private theorem computableInPolyTime_sumWeights :
    ComputableInPolyTime (fun jobs : List Job ↦ (jobs.map Job.weight).sum)
      (encList encJob) encNat :=
  ComputableInPolyTime.binary_sum.comp'
    (ComputableInPolyTime.mapWith
      (computableInPolyTime_job_weight.comp' (ComputableInPolyTime.snd encBool encJob))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id')

private def maxTblVal (tables : List (List (List ℕ × ℕ))) : ℕ :=
  (tables.flatMap fun t ↦ t.map Prod.snd).foldl max 0

private lemma foldl_max_nat_ge (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init a)
    refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx'

private lemma foldl_max_nat_mem (l : List ℕ) (init : ℕ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      rcases le_total init a with hle | hle
      · right; rw [max_eq_right hle]; exact List.mem_cons_self
      · left; exact max_eq_left hle
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma le_maxTblVal {tables : List (List (List ℕ × ℕ))} {t : List (List ℕ × ℕ)}
    {e : List ℕ × ℕ} (ht : t ∈ tables) (he : e ∈ t) : e.2 ≤ maxTblVal tables := by
  refine (foldl_max_nat_ge _ 0).2 e.2 ?_
  exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨e, he, rfl⟩⟩

private lemma length_encNat_maxTblVal_le (tables : List (List (List ℕ × ℕ))) :
    (encNat (maxTblVal tables)).length ≤
      (encList (encList (encPair (encList encUnary) encNat)) tables).length + 1 := by
  let encE := encPair (encList encUnary) encNat
  let encT := encList encE
  let encTs := encList encT
  rcases foldl_max_nat_mem (tables.flatMap fun t ↦ t.map Prod.snd) 0 with h0 | hmem
  · simp [maxTblVal, h0, encNat_apply]
  · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    have h1 : (encNat e.2).length ≤ (encE e).length := by rw [length_encPair]; omega
    have h2 : (encE e).length ≤ (encT t).length :=
      SizedListEncoding.length_elem_le (encA := encE) (encL := encT) t e he
    have h3 : (encT t).length ≤ (encTs tables).length :=
      SizedListEncoding.length_elem_le (encA := encT) (encL := encTs) tables t ht
    have hval : maxTblVal tables = e.2 := heq.symm
    rw [hval]
    change (encNat e.2).length ≤ (encTs tables).length + 1
    omega

/-! ### Polynomial-time computability of the bottom-up laminar DP -/

private abbrev encW : (ℤ × ℤ) ↪ List Bool := encPair encIntBin encIntBin
private abbrev encP : List ℕ ↪ List Bool := encList encUnary
private abbrev encE : (List ℕ × ℕ) ↪ List Bool := encPair encP encNat
private abbrev encT : List (List ℕ × ℕ) ↪ List Bool := encList encE
private abbrev encTs : List (List (List ℕ × ℕ)) ↪ List Bool := encList encT

/-- `processLaminarNodeCapped` is polynomial-time on unary `(K, m, cap, u)` and binary
jobs/windows. -/
theorem computableInPolyTime_processLaminarNodeCapped :
    ComputableInPolyTime
      (fun q : ((List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ))) ×
          (List (List (List ℕ × ℕ)) × ℕ) ↦
        processLaminarNodeCapped q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2)
      (encPair
        (encPair (encPair (encList encJob) (encList (encPair encIntBin encIntBin)))
          (encPair encUnary (encPair encUnary encUnary)))
        (encPair (encList (encList (encPair (encList encUnary) encNat))) encUnary))
      (encList (encPair (encList encUnary) encNat)) := by
  let encCfg := encPair (encPair (encList encJob) (encList encW))
    (encPair encUnary (encPair encUnary encUnary))
  let encQ := encPair encCfg (encPair encTs encUnary)
  have hcfg := ComputableInPolyTime.fst encCfg (encPair encTs encUnary)
  have harg := ComputableInPolyTime.snd encCfg (encPair encTs encUnary)
  have hjobs := (ComputableInPolyTime.fst (encList encJob) (encList encW)).comp'
    ((ComputableInPolyTime.fst _ _).comp' hcfg)
  have hW := (ComputableInPolyTime.snd (encList encJob) (encList encW)).comp'
    ((ComputableInPolyTime.fst _ _).comp' hcfg)
  have hK := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp'
    ((ComputableInPolyTime.snd _ _).comp' hcfg)
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp'
      ((ComputableInPolyTime.snd _ _).comp' hcfg))
  have hcap := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp'
      ((ComputableInPolyTime.snd _ _).comp' hcfg))
  have htables := (ComputableInPolyTime.fst encTs encUnary).comp' harg
  have hu := (ComputableInPolyTime.snd encTs encUnary).comp' harg
  -- Step 1: `initTbl`.
  have hprivMin := ComputableInPolyTime.binary_min_unary' hK
    (computableInPolyTime_privateCap.comp' (hW.prod hu))
  have hinitRange : ComputableInPolyTime
      (fun q ↦ List.range (min q.1.2.1 (privateCap q.1.1.2 q.2.2) + 1))
      encQ (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      (ComputableInPolyTime.unary_add' hprivMin (ComputableInPolyTime.const 1))).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hinitRaw : ComputableInPolyTime
      (fun q ↦ (List.range (min q.1.2.1 (privateCap q.1.1.2 q.2.2) + 1)).map fun a ↦
        (emptySlotProfile q.1.2.2.1 a, 0))
      encQ encT :=
    ComputableInPolyTime.mapWith
      ((computableInPolyTime_emptySlotProfile.comp'
        ((hm.comp' (ComputableInPolyTime.fst encQ encUnary)).prod
          (ComputableInPolyTime.snd encQ encUnary))).prod
        (ComputableInPolyTime.const 0))
      ComputableInPolyTime.id' hinitRange
  have hinitTbl := ComputableInPolyTime.listTakeWithInput hinitRaw hcap
  -- Step 2: Fold over `childrenOf W u`.
  have hch := computableInPolyTime_childrenOf.comp' (hW.prod hu)
  let Q := ((List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ))) × (List (List (List ℕ × ℕ)) × ℕ)
  let parCh : Q → (ℕ × ℕ) × List (List (List ℕ × ℕ)) := fun q ↦ ((q.1.2.1, q.1.2.2.2), q.2.1)
  let encParCh := encPair (encPair encUnary encUnary) encTs
  have hparCh : ComputableInPolyTime parCh encQ encParCh := (hK.prod hcap).prod htables
  have hstepCh : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List (List (List ℕ × ℕ))) × List (List ℕ × ℕ)) × ℕ ↦
        combineProfileTablesCapped r.1.1.1.1 r.1.1.1.2 r.1.2 (r.1.1.2.getD r.2 []))
      (encPair (encPair encParCh encT) encUnary) encT := by
    have hp := (ComputableInPolyTime.fst encParCh encT).comp'
      (ComputableInPolyTime.fst (encPair encParCh encT) encUnary)
    have hacc := (ComputableInPolyTime.snd encParCh encT).comp'
      (ComputableInPolyTime.fst (encPair encParCh encT) encUnary)
    have hv := ComputableInPolyTime.snd (encPair encParCh encT) encUnary
    have hKc := (ComputableInPolyTime.fst (encPair encUnary encUnary) encTs).comp' hp
    have hts := (ComputableInPolyTime.snd (encPair encUnary encUnary) encTs).comp' hp
    have hget := ComputableInPolyTime.listGetDWithInput hts hv []
    exact (computableInPolyTime_combineProfileTablesCapped.comp'
      (hKc.prod (hacc.prod hget))).of_enc_eq fun _ ↦ congrArg encT rfl
  let profLenB : Q → ℕ := fun q ↦ (q.1.2.2.1 + 1) * (2 * q.1.2.1 + 1)
  let chValB : Q → ℕ := fun q ↦ q.2.2 + ((encTs q.2.1).length + 1)
  let chEntryB : Q → ℕ := fun q ↦ 2 * profLenB q + 1 + chValB q
  let chTblB : Q → ℕ := fun q ↦ q.1.2.2.2 * (2 * chEntryB q + 1)
  have hprofLenPB : PolyBounded (fun q ↦ (encQ q).length) profLenB :=
    (hm.polyBounded.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul hK.polyBounded).add (PolyBounded.const 1))
  have hchValPB : PolyBounded (fun q ↦ (encQ q).length) chValB :=
    hu.polyBounded.add (htables.polyBounded_length.add (PolyBounded.const 1))
  have hchTblPB : PolyBounded (fun q ↦ (encQ q).length) chTblB :=
    hcap.polyBounded.mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul hprofLenPB).add (PolyBounded.const 1)).add hchValPB)).add
        (PolyBounded.const 1))
  have hcombFold := ComputableInPolyTime.foldlWith_spec
    (encIn := encQ) (encP := encParCh) (encA := encUnary) (encB := encT) (encL := encList encUnary)
    (par := parCh) (list := fun q ↦ childrenOf q.1.1.2 q.2.2)
    (init := fun q ↦
      ((List.range (min q.1.2.1 (privateCap q.1.1.2 q.2.2) + 1)).map fun a ↦
        (emptySlotProfile q.1.2.2.1 a, 0)).take q.1.2.2.2)
    (step := fun p acc v ↦ combineProfileTablesCapped p.1.1 p.1.2 acc (p.2.getD v []))
    hparCh hch hinitTbl hstepCh
    (invariant := fun q consumed acc ↦
      acc.length ≤ q.1.2.2.2 ∧
      ∀ e ∈ acc, e.1.length ≤ q.1.2.2.1 + 1 ∧ e.1.sum ≤ q.1.2.1 ∧
        e.2 ≤ consumed.length * maxTblVal q.2.1)
    (hbase := fun q ↦ ⟨List.length_take_le _ _, fun e he ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take he)
      have hale := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
      have hsp := emptySlotProfile_spec q.1.2.2.1 a
      exact ⟨le_of_eq hsp.1, hsp.2.1.symm ▸ hale.trans (Nat.min_le_left _ _), Nat.zero_le _⟩⟩)
    (hpreserve := fun q consumed acc v _ ⟨_, hinv⟩ ↦ by
      dsimp only [parCh]
      rw [combineProfileTablesCapped_eq]
      refine ⟨(mergeProfileTableCapped_spec q.1.2.2.2 _).1, fun e he ↦ ?_⟩
      have hraw := (mergeProfileTableCapped_spec q.1.2.2.2 _).2 e he
      obtain ⟨e₁, he₁, hflat⟩ := List.mem_flatMap.mp hraw
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hflat
      obtain ⟨he₂m, hsumK⟩ := List.mem_filter.mp he₂
      obtain ⟨h1l, _, h1v⟩ := hinv e₁ he₁
      have h2v : e₂.2 ≤ maxTblVal q.2.1 := by
        rw [List.getD_eq_getElem?_getD] at he₂m
        cases hq : q.2.1[v]? with
        | none => rw [hq] at he₂m; simp at he₂m
        | some t =>
          rw [hq, Option.getD_some] at he₂m; exact le_maxTblVal (List.mem_of_getElem? hq) he₂m
      have hadd_len : (addProfiles e₁.1 e₂.1).length ≤ q.1.2.2.1 + 1 := by
        rw [addProfiles_eq, List.length_zipWith]
        exact (Nat.min_le_left _ _).trans h1l
      have hadd_sum : (addProfiles e₁.1 e₂.1).sum ≤ q.1.2.1 :=
        (sum_addProfiles_le e₁.1 e₂.1).trans (of_decide_eq_true hsumK)
      refine ⟨hadd_len, hadd_sum, ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    (size := chTblB)
    (hsize := hchTblPB)
    (hbound := fun q consumed acc hpref ⟨hlen, hinv⟩ ↦ by
      have hch_len : (childrenOf q.1.1.2 q.2.2).length ≤ q.2.2 := by
        rw [childrenOf_eq]; exact (List.length_filter_le _ _).trans (by simp)
      have hcons_le : consumed.length ≤ q.2.2 := hpref.length_le.trans hch_len
      refine (length_encList_le encE acc (b := chEntryB q) fun e he ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨hel, hes, hev⟩ := hinv e he
      rw [length_encPair]
      have hp : (encP e.1).length ≤ profLenB q := length_encProfile_le hel hes
      have hv : (encNat e.2).length ≤ chValB q := by
        have h1 := length_encNat_le_of_le_mul (hev.trans (Nat.mul_le_mul_right _ hcons_le))
        exact h1.trans (Nat.add_le_add (length_encNat_le_self _) (length_encNat_maxTblVal_le _))
      dsimp only [chEntryB]; omega)
  -- Step 3: Filter `nodeJobs` and fold `stepLaminarJobCapped`.
  have hnodeJobs : ComputableInPolyTime
      (fun q ↦ q.1.1.1.filter fun j ↦
        decide (j.processingTime ≤ q.1.2.1) &&
          decide ((j.release, j.deadline) = q.1.1.2.getD q.2.2 (0, 0)))
      encQ (encList encJob) := by
    have htest : ComputableInPolyTime
        (fun r : (((List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ))) ×
            (List (List (List ℕ × ℕ)) × ℕ)) × Job ↦
          decide (r.2.processingTime ≤ r.1.1.2.1) &&
            decide ((r.2.release, r.2.deadline) = r.1.1.1.2.getD r.1.2.2 (0, 0)))
        (encPair encQ encJob) encBool := by
      have h1 := ComputableInPolyTime.fst encQ encJob
      have hj := ComputableInPolyTime.snd encQ encJob
      have hpLe := computableInPolyTime_binary_le'
        (computableInPolyTime_job_processingTime.comp' hj)
        (ComputableInPolyTime.unary_to_binary.comp' (hK.comp' h1))
      have hwinJ := (computableInPolyTime_job_release.comp' hj).prod
        (computableInPolyTime_job_deadline.comp' hj)
      have hwinU := ComputableInPolyTime.listGetDWithInput (hW.comp' h1) (hu.comp' h1) (0, 0)
      have hwinEq := ComputableInPolyTime.beq hwinJ hwinU
      exact (hpLe.bool_and' hwinEq).of_enc_eq fun r ↦ congrArg encBool <| by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ComputableInPolyTime.filterWithInput
      (test := fun q (j : Job) ↦
        decide (j.processingTime ≤ q.1.2.1) &&
          decide ((j.release, j.deadline) = q.1.1.2.getD q.2.2 (0, 0)))
      hjobs htest
  have hstepJob : ComputableInPolyTime
      (fun r : (ℕ × List (List ℕ × ℕ)) × Job ↦ stepLaminarJobCapped r.1.1 r.2 r.1.2)
      (encPair (encPair encUnary encT) encJob) encT := by
    have h1 := ComputableInPolyTime.fst (encPair encUnary encT) encJob
    have hj := ComputableInPolyTime.snd (encPair encUnary encT) encJob
    have hc := (ComputableInPolyTime.fst encUnary encT).comp' h1
    have ht := (ComputableInPolyTime.snd encUnary encT).comp' h1
    exact (computableInPolyTime_stepLaminarJobCapped.comp' ((hc.prod hj).prod ht)).of_enc_eq
      fun _ ↦ congrArg encT rfl
  let jobValB : Q → ℕ := fun q ↦
    chValB q + (q.1.1.1.length + (encNat (q.1.1.1.map Job.weight).sum).length) + 1
  let jobEntryB : Q → ℕ := fun q ↦ 2 * profLenB q + 1 + jobValB q
  let jobTblB : Q → ℕ := fun q ↦ q.1.2.2.2 * (2 * jobEntryB q + 1)
  have hjobTblPB : PolyBounded (fun q ↦ (encQ q).length) jobTblB := by
    have hnPB := ((ComputableInPolyTime.length_list encJob).comp' hjobs).polyBounded
    have hsumWPB := (computableInPolyTime_sumWeights.comp' hjobs).polyBounded_length
    have hvalPB : PolyBounded (fun q ↦ (encQ q).length) jobValB :=
      (hchValPB.add (hnPB.add hsumWPB)).add (PolyBounded.const 1)
    exact hcap.polyBounded.mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul hprofLenPB).add (PolyBounded.const 1)).add hvalPB)).add
        (PolyBounded.const 1))
  have hjobFold := ComputableInPolyTime.foldlWith_spec
    (encIn := encQ) (encP := encUnary) (encA := encJob) (encB := encT) (encL := encList encJob)
    (par := fun q ↦ q.1.2.2.2)
    (list := fun q ↦ q.1.1.1.filter fun j ↦
      decide (j.processingTime ≤ q.1.2.1) &&
        decide ((j.release, j.deadline) = q.1.1.2.getD q.2.2 (0, 0)))
    (init := fun q ↦ (childrenOf q.1.1.2 q.2.2).foldl
      (fun acc v ↦ combineProfileTablesCapped q.1.2.1 q.1.2.2.2 acc (q.2.1.getD v []))
      (((List.range (min q.1.2.1 (privateCap q.1.1.2 q.2.2) + 1)).map fun a ↦
        (emptySlotProfile q.1.2.2.1 a, 0)).take q.1.2.2.2))
    (step := fun cap acc j ↦ stepLaminarJobCapped cap j acc)
    hcap hnodeJobs hcombFold.1 hstepJob
    (invariant := fun q consumed acc ↦
      acc.length ≤ q.1.2.2.2 ∧
      ∀ e ∈ acc, e.1.length ≤ q.1.2.2.1 + 1 ∧ e.1.sum ≤ q.1.2.1 ∧
        e.2 ≤ q.2.2 * maxTblVal q.2.1 + consumed.length * (q.1.1.1.map Job.weight).sum)
    (hbase := fun q ↦ by
      obtain ⟨hlen, hinv⟩ := hcombFold.2 q
      have hch_len : (childrenOf q.1.1.2 q.2.2).length ≤ q.2.2 := by
        rw [childrenOf_eq]; exact (List.length_filter_le _ _).trans (by simp)
      refine ⟨hlen, fun e he ↦ ?_⟩
      obtain ⟨hel, hes, hev⟩ := hinv e he
      exact ⟨hel, hes, by simpa using hev.trans (Nat.mul_le_mul_right _ hch_len)⟩)
    (hpreserve := fun q consumed acc j hpref ⟨_, hinv⟩ ↦ by
      rw [stepLaminarJobCapped_eq]
      refine ⟨(mergeProfileTableCapped_spec q.1.2.2.2 _).1, fun e he ↦ ?_⟩
      have hraw := (mergeProfileTableCapped_spec q.1.2.2.2 _).2 e he
      have hj_in : j ∈ q.1.1.1 := (List.mem_filter.mp (hpref.subset (by simp))).1
      have hjw : j.weight ≤ (q.1.1.1.map Job.weight).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨j, hj_in, rfl⟩)
      rcases List.mem_append.mp hraw with hrej | hacc
      · obtain ⟨hel, hes, hev⟩ := hinv e hrej
        refine ⟨hel, hes, ?_⟩
        simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega
      · obtain ⟨p, hp, hflat⟩ := List.mem_flatMap.mp hacc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hflat
        obtain ⟨hpl, hps, hpv⟩ := hinv p hp
        obtain ⟨hal, has⟩ := applyAlloc_length_sum_of_mem ha
        refine ⟨hal.symm ▸ hpl, has.symm ▸ hps, ?_⟩
        simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
        omega)
    (size := jobTblB)
    (hsize := hjobTblPB)
    (hbound := fun q consumed acc hpref ⟨hlen, hinv⟩ ↦ by
      have hcons_le : consumed.length ≤ q.1.1.1.length :=
        hpref.length_le.trans (List.length_filter_le _ _)
      refine (length_encList_le encE acc (b := jobEntryB q) fun e he ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨hel, hes, hev⟩ := hinv e he
      rw [length_encPair]
      have hp : (encP e.1).length ≤ profLenB q := length_encProfile_le hel hes
      have hv : (encNat e.2).length ≤ jobValB q := by
        have hsum_le : e.2 ≤ q.2.2 * maxTblVal q.2.1 +
            q.1.1.1.length * (q.1.1.1.map Job.weight).sum :=
          hev.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcons_le) _)
        have h1 := length_encNat_le_of_le_add hsum_le
        have h2 := length_encNat_le_of_le_mul (v := q.2.2 * maxTblVal q.2.1) le_rfl
        have h3 := length_encNat_le_of_le_mul
          (v := q.1.1.1.length * (q.1.1.1.map Job.weight).sum) le_rfl
        have h4 := length_encNat_le_self q.2.2
        have h5 : (encNat (maxTblVal q.2.1)).length ≤ (encTs q.2.1).length + 1 :=
          length_encNat_maxTblVal_le q.2.1
        have h6 := length_encNat_le_self q.1.1.1.length
        dsimp only [jobValB, chValB]; omega
      dsimp only [jobEntryB]; omega)
  exact hjobFold.1.of_enc_eq fun q ↦ congrArg encT (processLaminarNodeCapped_eq ..)

/-- `laminarNodeTablesCapped` is polynomial-time on binary jobs/windows and unary `(K, m, cap)`. -/
theorem computableInPolyTime_laminarNodeTablesCapped :
    ComputableInPolyTime
      (fun cfg : (List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ)) ↦
        laminarNodeTablesCapped cfg.1.1 cfg.1.2 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
      (encPair (encPair (encList encJob) (encList (encPair encIntBin encIntBin)))
        (encPair encUnary (encPair encUnary encUnary)))
      (encList (encList (encPair (encList encUnary) encNat))) := by
  let encCfg1 := encPair (encList encJob) (encList encW)
  let encCfg2 := encPair encUnary (encPair encUnary encUnary)
  let encCfg := encPair encCfg1 encCfg2
  let Cfg := (List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ))
  have hjobs := (ComputableInPolyTime.fst (encList encJob) (encList encW)).comp'
    (ComputableInPolyTime.fst encCfg1 encCfg2)
  have hW := (ComputableInPolyTime.snd (encList encJob) (encList encW)).comp'
    (ComputableInPolyTime.fst encCfg1 encCfg2)
  have hK := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp'
    (ComputableInPolyTime.snd encCfg1 encCfg2)
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp'
      (ComputableInPolyTime.snd encCfg1 encCfg2))
  have hcap := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp'
      (ComputableInPolyTime.snd encCfg1 encCfg2))
  have hrange : ComputableInPolyTime (fun cfg : (List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ)) ↦
      List.range cfg.1.2.length) encCfg (encList encUnary) :=
    (computableInPolyTime_listRange.comp'
      ((ComputableInPolyTime.length_list encW).comp' hW)).of_enc_eq
      fun _ ↦ congrArg (encList encUnary) rfl
  have hstep : ComputableInPolyTime
      (fun r : (((List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ))) ×
          List (List (List ℕ × ℕ))) × ℕ ↦
        r.1.2 ++ [processLaminarNodeCapped r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2.1
          r.1.1.2.2.2 r.1.2 r.2])
      (encPair (encPair encCfg encTs) encUnary) encTs := by
    have h1 := ComputableInPolyTime.fst (encPair encCfg encTs) encUnary
    have hu := ComputableInPolyTime.snd (encPair encCfg encTs) encUnary
    have hcfg := (ComputableInPolyTime.fst encCfg encTs).comp' h1
    have hts := (ComputableInPolyTime.snd encCfg encTs).comp' h1
    have hproc := computableInPolyTime_processLaminarNodeCapped.comp' (hcfg.prod (hts.prod hu))
    have hsing := (ComputableInPolyTime.cons encT).comp'
      (hproc.prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.listAppend encT).comp' (hts.prod hsing)
  let base : Cfg → ℕ :=
    fun cfg ↦ cfg.1.2.length + cfg.1.1.length + 1
  let valLenB : Cfg → ℕ := fun cfg ↦
    (encNat ((cfg.1.1.map Job.weight).sum + 1)).length + cfg.1.2.length * base cfg
  let entryLenB : Cfg → ℕ := fun cfg ↦
    2 * ((cfg.2.2.1 + 1) * (2 * cfg.2.1 + 1)) + 1 + valLenB cfg
  let tblLenB : Cfg → ℕ := fun cfg ↦ cfg.2.2.2 * (2 * entryLenB cfg + 1)
  let allTblB : Cfg → ℕ := fun cfg ↦ cfg.1.2.length * (2 * tblLenB cfg + 1)
  have hallTblPB : PolyBounded (fun cfg ↦ (encCfg cfg).length) allTblB := by
    have hnPB := ((ComputableInPolyTime.length_list encJob).comp' hjobs).polyBounded
    have hWlenPB := ((ComputableInPolyTime.length_list encW).comp' hW).polyBounded
    have hbasePB : PolyBounded (fun cfg ↦ (encCfg cfg).length) base :=
      (hWlenPB.add hnPB).add (PolyBounded.const 1)
    have hsumW1PB := (ComputableInPolyTime.binary_add'
      (computableInPolyTime_sumWeights.comp' hjobs)
      (ComputableInPolyTime.const 1)).polyBounded_length
    have hvalPB : PolyBounded (fun cfg ↦ (encCfg cfg).length) valLenB :=
      hsumW1PB.add (hWlenPB.mul hbasePB)
    have hprofPB := (hm.polyBounded.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul hK.polyBounded).add (PolyBounded.const 1))
    have hentryPB := (((PolyBounded.const 2).mul hprofPB).add (PolyBounded.const 1)).add hvalPB
    have htblPB := hcap.polyBounded.mul
      (((PolyBounded.const 2).mul hentryPB).add (PolyBounded.const 1))
    exact hWlenPB.mul (((PolyBounded.const 2).mul htblPB).add (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encCfg) (encP := encCfg) (encA := encUnary) (encB := encTs)
    (encL := encList encUnary)
    (par := id) (list := fun cfg ↦ List.range cfg.1.2.length) (init := fun _ ↦ [])
    (step := fun cfg tables u ↦
      tables ++ [processLaminarNodeCapped cfg.1.1 cfg.1.2 cfg.2.1 cfg.2.2.1 cfg.2.2.2 tables u])
    ComputableInPolyTime.id' hrange (ComputableInPolyTime.const []) hstep
    (invariant := fun cfg consumed tables ↦
      tables.length = consumed.length ∧
      ∀ t ∈ tables, t.length ≤ cfg.2.2.2 ∧
        ∀ e ∈ t, e.1.length = cfg.2.2.1 + 1 ∧ e.1.sum ≤ cfg.2.1 ∧
          e.2 ≤ ((cfg.1.1.map Job.weight).sum + 1) * (base cfg) ^ consumed.length)
    (hbase := fun _ ↦ ⟨rfl, by simp⟩)
    (hpreserve := fun cfg consumed tables u hpref ⟨hlen, hinv⟩ ↦ by
      have hu_lt : u < cfg.1.2.length := List.mem_range.mp (hpref.subset (by simp))
      set S := (cfg.1.1.map Job.weight).sum
      set B := (S + 1) * (base cfg) ^ consumed.length
      have hbase_pos : 0 < base cfg := by dsimp only [base]; omega
      have hB_ge : S ≤ B := by
        have hpow1 : 1 ≤ (base cfg) ^ consumed.length := Nat.one_le_pow _ _ hbase_pos
        calc S ≤ S + 1 := Nat.le_succ S
          _ = (S + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (S + 1) * (base cfg) ^ consumed.length := Nat.mul_le_mul_left _ hpow1
      obtain ⟨hp1, hp2⟩ := processLaminarNodeCapped_bounds (jobs := cfg.1.1) (W := cfg.1.2)
        (K := cfg.2.1) (m := cfg.2.2.1) (cap := cfg.2.2.2) (B := B) (u := u)
        (fun t ht e he ↦ (hinv t ht).2 e he)
      have hBstep : B ≤ (S + 1) * (base cfg) ^ (consumed.length + 1) := by
        rw [pow_succ, ← mul_assoc]; exact Nat.le_mul_of_pos_right B hbase_pos
      refine ⟨by simp [hlen], fun t ht ↦ ?_⟩
      rcases List.mem_append.mp ht with h1 | h2
      · obtain ⟨htl, hte⟩ := hinv t h1
        exact ⟨htl, fun e he ↦
          ⟨(hte e he).1, (hte e he).2.1, (hte e he).2.2.trans (by simpa using hBstep)⟩⟩
      · rw [List.mem_singleton] at h2; subst h2
        refine ⟨hp1, fun e he ↦ ?_⟩
        obtain ⟨el, es, ev⟩ := hp2 e he
        refine ⟨el, es, ?_⟩
        simp only [List.length_append, List.length_singleton, pow_succ]
        rw [← mul_assoc]
        have hstep_le : u * B + cfg.1.1.length * S ≤ B * base cfg := by
          have h1 : u * B ≤ cfg.1.2.length * B := Nat.mul_le_mul_right B hu_lt.le
          have h2 : cfg.1.1.length * S ≤ cfg.1.1.length * B := Nat.mul_le_mul_left _ hB_ge
          have h3 : cfg.1.2.length * B + cfg.1.1.length * B ≤ (base cfg) * B := by
            have : cfg.1.2.length + cfg.1.1.length ≤ base cfg := by dsimp only [base]; omega
            calc cfg.1.2.length * B + cfg.1.1.length * B
                = (cfg.1.2.length + cfg.1.1.length) * B := (Nat.add_mul ..).symm
              _ ≤ base cfg * B := Nat.mul_le_mul_right B this
          rw [mul_comm B (base cfg)]
          omega
        exact ev.trans hstep_le)
    (size := allTblB)
    (hsize := hallTblPB)
    (hbound := fun cfg consumed tables hpref ⟨hlen, hinv⟩ ↦ by
      have hcons_le : consumed.length ≤ cfg.1.2.length := by
        simpa [List.length_range] using hpref.length_le
      refine (length_encList_le encT tables (b := tblLenB cfg) fun t ht ↦ ?_).trans
        (Nat.mul_le_mul_right _ (hlen.symm ▸ hcons_le))
      obtain ⟨htl, hte⟩ := hinv t ht
      refine (length_encList_le encE t (b := entryLenB cfg) fun e he ↦ ?_).trans
        (Nat.mul_le_mul_right _ htl)
      obtain ⟨hel, hes, hev⟩ := hte e he
      rw [length_encPair]
      have hp : (encP e.1).length ≤ (cfg.2.2.1 + 1) * (2 * cfg.2.1 + 1) :=
        length_encProfile_le (le_of_eq hel) hes
      have hv : (encNat e.2).length ≤ valLenB cfg :=
        (length_encNat_le_of_le_mul_pow_nat hev).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcons_le) _)
      dsimp only [entryLenB]; omega)
  exact hfold.1.of_enc_eq fun cfg ↦ congrArg encTs (laminarNodeTablesCapped_eq ..)

private theorem computableInPolyTime_combineRootsAux :
    ComputableInPolyTime
      (fun q : List (ℤ × ℤ) × ((ℕ × (ℕ × ℕ)) × List (List (List ℕ × ℕ))) ↦
        (rootsOf q.1).foldl
          (fun acc v ↦ combineProfileTablesCapped q.2.1.1 q.2.1.2.2 acc (q.2.2.getD v []))
          ([(emptySlotProfile q.2.1.2.1 0, 0)].take q.2.1.2.2))
      (encPair (encList (encPair encIntBin encIntBin))
        (encPair (encPair encUnary (encPair encUnary encUnary))
          (encList (encList (encPair (encList encUnary) encNat)))))
      (encList (encPair (encList encUnary) encNat)) := by
  let encU3 := encPair encUnary (encPair encUnary encUnary)
  let encR2 := encPair encU3 encTs
  let encQ := encPair (encList encW) encR2
  let Q := List (ℤ × ℤ) × ((ℕ × (ℕ × ℕ)) × List (List (List ℕ × ℕ)))
  have hW := ComputableInPolyTime.fst (encList encW) encR2
  have hr2 := ComputableInPolyTime.snd (encList encW) encR2
  have hu3 := (ComputableInPolyTime.fst encU3 encTs).comp' hr2
  have htbls := (ComputableInPolyTime.snd encU3 encTs).comp' hr2
  have hK := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp' hu3
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hu3)
  have hcap := (ComputableInPolyTime.snd encUnary encUnary).comp'
    ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp' hu3)
  have hroots := computableInPolyTime_rootsOf.comp' hW
  let encPar := encPair (encPair encUnary encUnary) encTs
  have hpar : ComputableInPolyTime
      (fun q : Q ↦ ((q.2.1.1, q.2.1.2.2), q.2.2)) encQ encPar := (hK.prod hcap).prod htbls
  have hinit : ComputableInPolyTime
      (fun q : Q ↦ [(emptySlotProfile q.2.1.2.1 0, 0)].take q.2.1.2.2) encQ encT := by
    have hsp : ComputableInPolyTime (fun q : Q ↦ emptySlotProfile q.2.1.2.1 0) encQ encP :=
      (computableInPolyTime_emptySlotProfile.comp'
        (hm.prod (ComputableInPolyTime.const (encOut := encUnary) 0))).of_enc_eq
        fun _ ↦ congrArg encP rfl
    have hpair : ComputableInPolyTime (fun q : Q ↦ (emptySlotProfile q.2.1.2.1 0, 0)) encQ encE :=
      hsp.prod (ComputableInPolyTime.const (encOut := encNat) 0)
    have hsing : ComputableInPolyTime (fun q : Q ↦ [(emptySlotProfile q.2.1.2.1 0, 0)]) encQ encT :=
      ((ComputableInPolyTime.cons encE).comp'
        (hpair.prod (ComputableInPolyTime.const (encOut := encT) []))).of_enc_eq
        fun _ ↦ congrArg encT rfl
    exact (ComputableInPolyTime.listTakeWithInput hsing hcap).of_enc_eq fun _ ↦ congrArg encT rfl
  have hstep : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List (List (List ℕ × ℕ))) × List (List ℕ × ℕ)) × ℕ ↦
        combineProfileTablesCapped r.1.1.1.1 r.1.1.1.2 r.1.2 (r.1.1.2.getD r.2 []))
      (encPair (encPair encPar encT) encUnary) encT := by
    have hp := (ComputableInPolyTime.fst encPar encT).comp'
      (ComputableInPolyTime.fst (encPair encPar encT) encUnary)
    have hacc := (ComputableInPolyTime.snd encPar encT).comp'
      (ComputableInPolyTime.fst (encPair encPar encT) encUnary)
    have hv := ComputableInPolyTime.snd (encPair encPar encT) encUnary
    have hKc := (ComputableInPolyTime.fst (encPair encUnary encUnary) encTs).comp' hp
    have hts := (ComputableInPolyTime.snd (encPair encUnary encUnary) encTs).comp' hp
    have hget := ComputableInPolyTime.listGetDWithInput hts hv []
    exact (computableInPolyTime_combineProfileTablesCapped.comp'
      (hKc.prod (hacc.prod hget))).of_enc_eq fun _ ↦ congrArg encT rfl
  let entryB : Q → ℕ := fun q ↦
    2 * ((q.2.1.2.1 + 1) * (2 * q.2.1.1 + 1)) + 1 + (q.1.length + ((encTs q.2.2).length + 1))
  let tblB : Q → ℕ := fun q ↦ q.2.1.2.2 * (2 * entryB q + 1)
  have htblPB : PolyBounded (fun q ↦ (encQ q).length) tblB := by
    have hWlenPB := ((ComputableInPolyTime.length_list encW).comp' hW).polyBounded
    have hprofPB := (hm.polyBounded.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul hK.polyBounded).add (PolyBounded.const 1))
    have hvalPB := hWlenPB.add (htbls.polyBounded_length.add (PolyBounded.const 1))
    have hentryPB := (((PolyBounded.const 2).mul hprofPB).add (PolyBounded.const 1)).add hvalPB
    exact hcap.polyBounded.mul (((PolyBounded.const 2).mul hentryPB).add (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encQ) (encP := encPar) (encA := encUnary) (encB := encT)
    (encL := encList encUnary)
    (par := fun q ↦ ((q.2.1.1, q.2.1.2.2), q.2.2))
    (list := fun q ↦ rootsOf q.1)
    (init := fun q ↦ [(emptySlotProfile q.2.1.2.1 0, 0)].take q.2.1.2.2)
    (step := fun p acc v ↦ combineProfileTablesCapped p.1.1 p.1.2 acc (p.2.getD v []))
    hpar hroots hinit hstep
    (invariant := fun q consumed acc ↦
      acc.length ≤ q.2.1.2.2 ∧
      ∀ e ∈ acc, e.1.length ≤ q.2.1.2.1 + 1 ∧ e.1.sum ≤ q.2.1.1 ∧
        e.2 ≤ consumed.length * maxTblVal q.2.2)
    (hbase := fun q ↦ ⟨List.length_take_le _ _, fun e he ↦ by
      have hm := List.mem_of_mem_take he; rw [List.mem_singleton] at hm; subst hm
      have hsp := emptySlotProfile_spec q.2.1.2.1 0
      exact ⟨le_of_eq hsp.1, hsp.2.1.symm ▸ Nat.zero_le _, Nat.zero_le _⟩⟩)
    (hpreserve := fun q consumed acc v _ ⟨_, hinv⟩ ↦ by
      rw [combineProfileTablesCapped_eq]
      refine ⟨(mergeProfileTableCapped_spec q.2.1.2.2 _).1, fun e he ↦ ?_⟩
      have hraw := (mergeProfileTableCapped_spec q.2.1.2.2 _).2 e he
      obtain ⟨e₁, he₁, hflat⟩ := List.mem_flatMap.mp hraw
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hflat
      obtain ⟨he₂m, hsumK⟩ := List.mem_filter.mp he₂
      obtain ⟨h1l, _, h1v⟩ := hinv e₁ he₁
      have h2v : e₂.2 ≤ maxTblVal q.2.2 := by
        rw [List.getD_eq_getElem?_getD] at he₂m
        cases hq : q.2.2[v]? with
        | none => rw [hq] at he₂m; simp at he₂m
        | some t =>
          rw [hq, Option.getD_some] at he₂m; exact le_maxTblVal (List.mem_of_getElem? hq) he₂m
      have hadd_len : (addProfiles e₁.1 e₂.1).length ≤ q.2.1.2.1 + 1 := by
        rw [addProfiles_eq, List.length_zipWith]; exact (Nat.min_le_left _ _).trans h1l
      have hadd_sum : (addProfiles e₁.1 e₂.1).sum ≤ q.2.1.1 :=
        (sum_addProfiles_le e₁.1 e₂.1).trans (of_decide_eq_true hsumK)
      refine ⟨hadd_len, hadd_sum, ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    (size := tblB)
    (hsize := htblPB)
    (hbound := fun q consumed acc hpref ⟨hlen, hinv⟩ ↦ by
      have hr_le : (rootsOf q.1).length ≤ q.1.length := by
        rw [rootsOf_eq]; exact (List.length_filter_le _ _).trans (by simp)
      have hcons_le : consumed.length ≤ q.1.length := hpref.length_le.trans hr_le
      refine (length_encList_le encE acc (b := entryB q) fun e he ↦ ?_).trans
        (Nat.mul_le_mul_right _ hlen)
      obtain ⟨hel, hes, hev⟩ := hinv e he
      rw [length_encPair]
      have hp : (encP e.1).length ≤ (q.2.1.2.1 + 1) * (2 * q.2.1.1 + 1) :=
        length_encProfile_le hel hes
      have hmax : (encNat (maxTblVal q.2.2)).length ≤ (encTs q.2.2).length + 1 :=
        length_encNat_maxTblVal_le q.2.2
      have hv : (encNat e.2).length ≤ q.1.length + ((encTs q.2.2).length + 1) := by
        have h1 := length_encNat_le_of_le_mul (hev.trans (Nat.mul_le_mul_right _ hcons_le))
        exact h1.trans (Nat.add_le_add (length_encNat_le_self _) hmax)
      dsimp only [entryB]; omega)
  exact hfold.1.of_enc_eq fun _ ↦ congrArg encT rfl

/-- `laminarRootTableCapped` is polynomial-time on binary jobs/windows and unary `(K, m, cap)`. -/
theorem computableInPolyTime_laminarRootTableCapped :
    ComputableInPolyTime
      (fun cfg : (List Job × List (ℤ × ℤ)) × (ℕ × (ℕ × ℕ)) ↦
        laminarRootTableCapped cfg.1.1 cfg.1.2 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
      (encPair (encPair (encList encJob) (encList (encPair encIntBin encIntBin)))
        (encPair encUnary (encPair encUnary encUnary)))
      (encList (encPair (encList encUnary) encNat)) := by
  let encCfg1 := encPair (encList encJob) (encList encW)
  let encCfg2 := encPair encUnary (encPair encUnary encUnary)
  have hW := (ComputableInPolyTime.snd (encList encJob) (encList encW)).comp'
    (ComputableInPolyTime.fst encCfg1 encCfg2)
  have hu3 := ComputableInPolyTime.snd encCfg1 encCfg2
  have htbls := computableInPolyTime_laminarNodeTablesCapped
  exact (computableInPolyTime_combineRootsAux.comp' (hW.prod (hu3.prod htbls))).of_enc_eq
    fun cfg ↦ congrArg (encList (encPair (encList encUnary) encNat)) (laminarRootTableCapped_eq ..)

/-- `laminarDPCapped` is polynomial-time under full binary `encDecisionInstance` and unary
`cap`. -/
theorem computableInPolyTime_laminarDPCapped :
    ComputableInPolyTime (fun p : DecisionInstance × ℕ ↦ laminarDPCapped p.1 p.2)
      (encPair encDecisionInstance encUnary) encNat := by
  let encIn := encPair encDecisionInstance encUnary
  have hx := ComputableInPolyTime.fst encDecisionInstance encUnary
  have hcap := ComputableInPolyTime.snd encDecisionInstance encUnary
  have hinst := computableInPolyTime_decision_inst.comp' hx
  have hjobs := computableInPolyTime_activeTime_jobs.comp' hinst
  have hKbin := computableInPolyTime_activeTime_budget.comp' hinst
  have hmbin := computableInPolyTime_activeTime_capacity.comp' hinst
  have hn := (ComputableInPolyTime.length_list encJob).comp' hjobs
  have hm' : ComputableInPolyTime
      (fun p : DecisionInstance × ℕ ↦ min p.1.inst.capacity p.1.inst.jobs.length)
      encIn encUnary :=
    (ComputableInPolyTime.binary_min_unary' hn hmbin).of_enc_eq fun p ↦
      congrArg encUnary (Nat.min_comm _ _)
  have hK' : ComputableInPolyTime
      (fun p : DecisionInstance × ℕ ↦ min p.2 p.1.inst.budget) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hcap hKbin
  have hcond : ComputableInPolyTime
      (fun p : DecisionInstance × ℕ ↦
        decide (min p.1.inst.capacity p.1.inst.jobs.length = 0) ||
          decide (min p.2 p.1.inst.budget = 0))
      encIn encBool :=
    (ComputableInPolyTime.unary_eq' hm' (ComputableInPolyTime.const 0)).bool_or'
      (ComputableInPolyTime.unary_eq' hK' (ComputableInPolyTime.const 0))
  have hW := computableInPolyTime_sortedWindows.comp' hjobs
  have hroot := computableInPolyTime_laminarRootTableCapped.comp'
    ((hjobs.prod hW).prod (hK'.prod (hm'.prod hcap)))
  have hmaxFold : ComputableInPolyTime
      (fun tbl : List (List ℕ × ℕ) ↦ tbl.foldl (fun best p ↦ max best p.2) 0) encT encNat := by
    have hstep : ComputableInPolyTime
        (fun r : ℕ × (List ℕ × ℕ) ↦ max r.1 r.2.2) (encPair encNat encE) encNat := by
      have ha := ComputableInPolyTime.fst encNat encE
      have hb := (ComputableInPolyTime.snd (encList encUnary) encNat).comp'
        (ComputableInPolyTime.snd encNat encE)
      exact ((computableInPolyTime_binary_le' ha hb).ite hb ha).of_enc_eq fun r ↦
        congrArg encNat (by split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega)
    have hfold := ComputableInPolyTime.foldl_spec
      (encIn := encT) (encA := encE) (encB := encNat) (encL := encT)
      (list := id) (init := fun _ ↦ 0) (step := fun best p ↦ max best p.2)
      ComputableInPolyTime.id' (ComputableInPolyTime.const 0) hstep
      (invariant := fun tbl _ best ↦ best = 0 ∨ ∃ e ∈ tbl, best = e.2)
      (hbase := fun _ ↦ Or.inl rfl)
      (hpreserve := fun tbl _ best e hpref hinv ↦ by
        rcases le_total best e.2 with hle | hle
        · rw [max_eq_right hle]; exact Or.inr ⟨e, hpref.subset (by simp), rfl⟩
        · rw [max_eq_left hle]; exact hinv)
      (size := fun tbl ↦ (encT tbl).length + 1)
      (hsize := (PolyBounded.self (size := fun tbl ↦ (encT tbl).length)).add (PolyBounded.const 1))
      (hbound := fun tbl _ best _ hinv ↦ by
        rcases hinv with rfl | ⟨e, he, rfl⟩
        · simp [encNat_apply]
        · have h1 : (encNat e.2).length ≤ (encE e).length := by rw [length_encPair]; omega
          have h2 : (encE e).length ≤ (encT tbl).length :=
            SizedListEncoding.length_elem_le (encA := encE) (encL := encT) tbl e he
          omega)
    exact hfold.1
  have hdp := hmaxFold.comp' hroot
  exact (hcond.ite (ComputableInPolyTime.const 0) hdp).of_enc_eq fun p ↦ congrArg encNat <| by
    rw [laminarDPCapped_eq]

/-! ### Laminar-family decision language and Theorem 4 (`FPT` membership) -/

/-- Decision language of laminar-interval active-time instances with nonempty windows, positive
processing times, and optimal weighted throughput at least `target` (`main.tex:606–613`). -/
def LaminarActiveTimeDecision : Set DecisionInstance :=
  {x | IsLaminarFamily x.inst.jobs ∧
    (∀ j ∈ x.inst.jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime) ∧
    x.target ≤ optThroughput x.inst.jobs x.inst.budget x.inst.capacity}

/-- Membership characterization for `LaminarActiveTimeDecision`. -/
theorem mem_laminarActiveTimeDecision_iff {x : DecisionInstance} :
    x ∈ LaminarActiveTimeDecision ↔
      IsLaminarFamily x.inst.jobs ∧
      (∀ j ∈ x.inst.jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime) ∧
      x.target ≤ optThroughput x.inst.jobs x.inst.budget x.inst.capacity :=
  Iff.rfl

private def isValidLaminarJobsBool (jobs : List Job) : Bool :=
  (jobs.all fun j ↦ decide (j.release ≤ j.deadline) && decide (0 < j.processingTime)) &&
  (jobs.all fun a ↦ jobs.all fun b ↦
    (decide (b.release ≤ a.release) && decide (a.deadline ≤ b.deadline)) ||
    (decide (a.release ≤ b.release) && decide (b.deadline ≤ a.deadline)) ||
    (decide (a.deadline < b.release) || decide (b.deadline < a.release)))

private lemma isValidLaminarJobsBool_eq_true_iff (jobs : List Job) :
    isValidLaminarJobsBool jobs = true ↔
      IsLaminarFamily jobs ∧ ∀ j ∈ jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime := by
  unfold isValidLaminarJobsBool
  rw [isLaminarFamily_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hvalid, hlam⟩
    refine ⟨fun i j ↦ ?_, hvalid⟩
    rw [Finset.nestedOrDisjoint_def]
    have hij := hlam _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
    rcases hij with (⟨hr, hd⟩ | ⟨hr, hd⟩) | (h1 | h2)
    · left
      intro t ht
      rw [Job.mem_window] at ht ⊢; simp only [Fin.getElem_fin] at ht ⊢; omega
    · right; left
      intro t ht
      rw [Job.mem_window] at ht ⊢; simp only [Fin.getElem_fin] at ht ⊢; omega
    · right; right
      rw [Finset.disjoint_left]
      intro t hti htj
      rw [Job.mem_window] at hti htj; simp only [Fin.getElem_fin] at hti htj; omega
    · right; right
      rw [Finset.disjoint_left]
      intro t hti htj
      rw [Job.mem_window] at hti htj; simp only [Fin.getElem_fin] at hti htj; omega
  · rintro ⟨hlam, hvalid⟩
    refine ⟨hvalid, fun a ha b hb ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hnd := Finset.nestedOrDisjoint_def.mp (hlam ⟨i, hi⟩ ⟨j, hj⟩)
    rcases hnd with hsub1 | hsub2 | hdisj
    · left; left
      have h1 := hsub1 (Job.mem_window.mpr ⟨le_rfl, (hvalid _ (List.getElem_mem hi)).1⟩)
      have h2 := hsub1 (Job.mem_window.mpr ⟨(hvalid _ (List.getElem_mem hi)).1, le_rfl⟩)
      rw [Job.mem_window] at h1 h2; simp only [Fin.getElem_fin] at h1 h2; omega
    · left; right
      have h1 := hsub2 (Job.mem_window.mpr ⟨le_rfl, (hvalid _ (List.getElem_mem hj)).1⟩)
      have h2 := hsub2 (Job.mem_window.mpr ⟨(hvalid _ (List.getElem_mem hj)).1, le_rfl⟩)
      rw [Job.mem_window] at h1 h2; simp only [Fin.getElem_fin] at h1 h2; omega
    · right
      by_contra hnot
      push Not at hnot
      set t : ℤ := max (jobs[i]).release (jobs[j]).release
      have hti : t ∈ (jobs[(⟨i, hi⟩ : Fin jobs.length)]).window := by
        rw [Job.mem_window]; simp only [Fin.getElem_fin]
        have := (hvalid _ (List.getElem_mem hi)).1; omega
      have htj : t ∈ (jobs[(⟨j, hj⟩ : Fin jobs.length)]).window := by
        rw [Job.mem_window]; simp only [Fin.getElem_fin]
        have := (hvalid _ (List.getElem_mem hj)).1; omega
      exact Finset.disjoint_left.mp hdisj hti htj

private theorem computableInPolyTime_isValidLaminarJobsBool :
    ComputableInPolyTime isValidLaminarJobsBool (encList encJob) encBool := by
  have hposTest : ComputableInPolyTime
      (fun r : Bool × Job ↦ decide (0 < r.2.processingTime)) (encPair encBool encJob) encBool :=
    (computableInPolyTime_binary_le' (ComputableInPolyTime.const 1)
      (computableInPolyTime_job_processingTime.comp'
        (ComputableInPolyTime.snd encBool encJob))).of_enc_eq fun r ↦ congrArg encBool <| by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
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
      (fun r : Job × Job ↦
        (decide (r.2.release ≤ r.1.release) && decide (r.1.deadline ≤ r.2.deadline)) ||
        (decide (r.1.release ≤ r.2.release) && decide (r.2.deadline ≤ r.1.deadline)) ||
        (decide (r.1.deadline < r.2.release) || decide (r.2.deadline < r.1.release)))
      (encPair encJob encJob) encBool := by
    have ha := ComputableInPolyTime.fst encJob encJob
    have hb := ComputableInPolyTime.snd encJob encJob
    have har := computableInPolyTime_job_release.comp' ha
    have had := computableInPolyTime_job_deadline.comp' ha
    have hbr := computableInPolyTime_job_release.comp' hb
    have hbd := computableInPolyTime_job_deadline.comp' hb
    have h1 := (ComputableInPolyTime.intBin_le' hbr har).bool_and'
      (ComputableInPolyTime.intBin_le' had hbd)
    have h2 := (ComputableInPolyTime.intBin_le' har hbr).bool_and'
      (ComputableInPolyTime.intBin_le' hbd had)
    have h3 := (ComputableInPolyTime.intBin_lt' had hbr).bool_or'
      (ComputableInPolyTime.intBin_lt' hbd har)
    exact (h1.bool_or' h2).bool_or' h3
  have hinner : ComputableInPolyTime
      (fun r : List Job × Job ↦ r.1.all fun b ↦
        (decide (b.release ≤ r.2.release) && decide (r.2.deadline ≤ b.deadline)) ||
        (decide (r.2.release ≤ b.release) && decide (b.deadline ≤ r.2.deadline)) ||
        (decide (r.2.deadline < b.release) || decide (b.deadline < r.2.release)))
      (encPair (encList encJob) encJob) encBool :=
    ComputableInPolyTime.allWith hpairTest
      (ComputableInPolyTime.snd (encList encJob) encJob)
      (ComputableInPolyTime.fst (encList encJob) encJob)
  have hlam : ComputableInPolyTime
      (fun jobs : List Job ↦ jobs.all fun a ↦ jobs.all fun b ↦
        (decide (b.release ≤ a.release) && decide (a.deadline ≤ b.deadline)) ||
        (decide (a.release ≤ b.release) && decide (b.deadline ≤ a.deadline)) ||
        (decide (a.deadline < b.release) || decide (b.deadline < a.release)))
      (encList encJob) encBool :=
    ComputableInPolyTime.allWith hinner ComputableInPolyTime.id' ComputableInPolyTime.id'
  exact (hvalid.bool_and' hlam).of_enc_eq fun _ ↦
    congrArg encBool (by unfold isValidLaminarJobsBool; rfl)

/-- **Theorem 4 (`thm:laminar_fpt`, `main.tex:610–745`)**: Weighted-throughput active-time
scheduling on laminar job intervals is fixed-parameter tractable parameterized by `K + m`
under the **full binary** encoding `encDecisionInstance`, formalized directly in
`Cslib.Complexity.FPT`. -/
theorem laminarActiveTime_mem_FPT :
    LaminarActiveTimeDecision ∈
      Cslib.Complexity.FPT encDecisionInstance (fun x ↦ x.inst.budget + x.inst.capacity) := by
  let ν : DecisionInstance → ℕ := fun x ↦
    (min x.inst.capacity x.inst.jobs.length + 2) * (x.inst.budget + 2).size
  have hν : ComputableInPolyTime ν encDecisionInstance encUnary := by
    have hinst := computableInPolyTime_decision_inst
    have hjobs := computableInPolyTime_activeTime_jobs.comp' hinst
    have hK := computableInPolyTime_activeTime_budget.comp' hinst
    have hm := computableInPolyTime_activeTime_capacity.comp' hinst
    have hn := (ComputableInPolyTime.length_list encJob).comp' hjobs
    have hm' : ComputableInPolyTime
        (fun x : DecisionInstance ↦ min x.inst.capacity x.inst.jobs.length)
        encDecisionInstance encUnary :=
      (ComputableInPolyTime.binary_min_unary' hn hm).of_enc_eq fun x ↦
        congrArg encUnary (Nat.min_comm _ _)
    have hK2size := ComputableInPolyTime.binary_size.comp'
      (ComputableInPolyTime.binary_add' hK (ComputableInPolyTime.const 2))
    exact (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hm' (ComputableInPolyTime.const 2)) hK2size).of_enc_eq
      fun _ ↦ congrArg encUnary rfl
  let dec : DecisionInstance × ℕ → Bool := fun p ↦
    isValidLaminarJobsBool p.1.inst.jobs && decide (p.1.target ≤ laminarDPCapped p.1 p.2)
  have hdec : ComputableInPolyTime dec (encPair encDecisionInstance encUnary) encBool := by
    have hx := ComputableInPolyTime.fst encDecisionInstance encUnary
    have hjobs := computableInPolyTime_activeTime_jobs.comp'
      (computableInPolyTime_decision_inst.comp' hx)
    have ht := computableInPolyTime_decision_target.comp' hx
    have hval := (computableInPolyTime_isValidLaminarJobsBool.comp' hjobs).of_enc_eq
      fun _ ↦ congrArg encBool rfl
    have hle := computableInPolyTime_binary_le' ht computableInPolyTime_laminarDPCapped
    exact (hval.bool_and' hle).of_enc_eq fun _ ↦ congrArg encBool rfl
  obtain ⟨C, D, hO⟩ := hdec.exists_computableInO_pad hν
  rw [mem_FPT]
  refine ⟨fun k ↦ C * (2 * (k + 2)) ^ (D * (k + 2)), D, ?_⟩
  refine DecidableInTimeO.of_computableInO hO (fun x ↦ ?_) (fun x ↦ ?_)
  · -- Correctness of `dec (x, 2 ^ ν x)`.
    simp only [LaminarActiveTimeDecision, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isValidLaminarJobsBool_eq_true_iff, decide_eq_true_eq]
    have hcap_eq : ∀ (hlam : IsLaminarFamily x.inst.jobs)
        (hvalid : ∀ j ∈ x.inst.jobs, j.release ≤ j.deadline ∧ 0 < j.processingTime),
        laminarDPCapped x (2 ^ ν x) = optThroughput x.inst.jobs x.inst.budget x.inst.capacity := by
      intro hlam hvalid
      set K := x.inst.budget
      set m' := min x.inst.capacity x.inst.jobs.length
      have hK2_lt : K + 2 < 2 ^ (K + 2).size := Nat.lt_size_self (K + 2)
      have hpow_big : (K + 2) ^ (m' + 2) ≤ 2 ^ ν x := by
        calc (K + 2) ^ (m' + 2)
            ≤ (2 ^ (K + 2).size) ^ (m' + 2) := Nat.pow_le_pow_left hK2_lt.le _
          _ = 2 ^ ((K + 2).size * (m' + 2)) := (Nat.pow_mul 2 _ _).symm
          _ = 2 ^ ν x := by dsimp only [ν]; rw [mul_comm]
      have hK1 : K + 1 ≤ 2 ^ ν x := by
        calc K + 1 ≤ K + 2 := Nat.le_succ _
          _ = (K + 2) ^ 1 := (pow_one _).symm
          _ ≤ (K + 2) ^ (m' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 2 ^ ν x := hpow_big
      have hpow_m' : (K + 1) ^ m' ≤ 2 ^ ν x := by
        calc (K + 1) ^ m'
            ≤ (K + 2) ^ m' := Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ (K + 2) ^ (m' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 2 ^ ν x := hpow_big
      have hchoose : Nat.choose (K + m' + 1) (m' + 1) ≤ 2 ^ ν x := by
        have hc := choose_add_le_pow K (m' + 1)
        have hEq : K + (m' + 1) = K + m' + 1 := by omega
        rw [hEq] at hc
        calc Nat.choose (K + m' + 1) (m' + 1)
            ≤ (K + 1) ^ (m' + 1) := hc
          _ ≤ (K + 2) ^ (m' + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ (K + 2) ^ (m' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 2 ^ ν x := hpow_big
      rw [laminarDPCapped_eq_of_ge x (2 ^ ν x) hK1 hchoose hpow_m',
        laminarDP_eq_optThroughput (fun j hj ↦ (hvalid j hj).1)
          (fun j hj ↦ (hvalid j hj).2) hlam]
    constructor
    · rintro ⟨hlam, hvalid, htar⟩
      exact ⟨⟨hlam, hvalid⟩, (hcap_eq hlam hvalid) ▸ htar⟩
    · rintro ⟨⟨hlam, hvalid⟩, htar⟩
      exact ⟨hlam, hvalid, (hcap_eq hlam hvalid).symm ▸ htar⟩
  · -- Time bound: `C * 2 ^ (D * ν x) * (L + 1) ^ D ≤ f(K + m) * (L + 1) ^ D`.
    set L := (encDecisionInstance x).length
    set K := x.inst.budget
    set m := x.inst.capacity
    set k := K + m
    set m' := min m x.inst.jobs.length
    have hK2pos : 0 < K + 2 := by omega
    have h2size : 2 ^ (K + 2).size ≤ 2 * (K + 2) := by
      have hsz_pos : 0 < (K + 2).size := Nat.size_pos.mpr hK2pos
      have hle : 2 ^ ((K + 2).size - 1) ≤ K + 2 := by
        have hEq : (K + 2).size = Nat.log 2 (K + 2) + 1 :=
          Nat.size_eq_log_two_add_one (Nat.ne_of_gt hK2pos)
        rw [hEq, Nat.add_sub_cancel]
        exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hK2pos)
      calc 2 ^ (K + 2).size = 2 ^ (((K + 2).size - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ ((K + 2).size - 1) := by rw [pow_succ']
        _ ≤ 2 * (K + 2) := Nat.mul_le_mul_left 2 hle
    have hpow_nat : 2 ^ (D * ν x) ≤ (2 * (k + 2)) ^ (D * (k + 2)) := by
      have hm'_le : m' ≤ k := (Nat.min_le_left m x.inst.jobs.length).trans (Nat.le_add_left m K)
      have h2k : 2 * (K + 2) ≤ 2 * (k + 2) := by omega
      have hexp : D * (m' + 2) ≤ D * (k + 2) := Nat.mul_le_mul_left D (by omega)
      calc 2 ^ (D * ν x)
          = 2 ^ ((K + 2).size * (D * (m' + 2))) := by dsimp only [ν]; congr 1; ring
        _ = (2 ^ (K + 2).size) ^ (D * (m' + 2)) := Nat.pow_mul 2 _ _
        _ ≤ (2 * (K + 2)) ^ (D * (m' + 2)) := Nat.pow_le_pow_left h2size _
        _ ≤ (2 * (k + 2)) ^ (D * (m' + 2)) := Nat.pow_le_pow_left h2k _
        _ ≤ (2 * (k + 2)) ^ (D * (k + 2)) := Nat.pow_le_pow_right (by omega) hexp
    have hnat : C * 2 ^ (D * ν x) * (L + 1) ^ D ≤
        C * (2 * (k + 2)) ^ (D * (k + 2)) * (L + 1) ^ D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpow_nat)
    exact_mod_cast hnat

end Papers.arxiv_2608_29418
