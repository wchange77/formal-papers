module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.MultiMachineNext
public import Papers.arxiv_2203_14310.AVLMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First Machine Replacement (`FMR`) & Compressible Greedy States (§3.2)

This module formalizes the two core §3.2 building blocks of `arXiv:2203.14310`:

1. **First Machine Replacement (`FMR`, Def. 18 & `lemma_fmr_all_pairs`, `main.tex:1090-1136`)**:
   executable `fmrScan` generalized to arbitrary `Slot α` on machine 1, exact equivalence with
   2-machine and `m`-machine `slotSimList`, exact DP recurrence (`fmrFull_dp_eq`), and the
   `O(|P|² log² |P|)` all-pairs and all-slots DP builders via `RangeTree2D.quadrantMinGeGt`.
2. **Compressible greedy states (`def:compressible` & `lemma:compressible`, `main.tex:1149-1183`)**:
   exact definition of compressible `m`-tuples (types `(a)`, `(b)`, `(c)`) and the explicit
   `O_m(|P|^{m-1})` cardinality bound, plus the slot-generalized version for `MultiMachineGeneral`.

## Main definitions

- `fmrScan`, `fmrFull`, `firstMachineReplacement`, `ValidOrig`, `partSlots`.
- `fmrStepQueryWithCost`, `buildFmrRowWithCost`, `fmrAllPairsWithCost`, `fmrAllSlotsWithCost`.
- `latestInside`, `IsCompressible`, `compressibleFinset`, `IsCompressibleSlot`,
  `compressibleSlotFinset`.

## Main results

- `validOrig_roundEnd`, `fmrScan_eq_slotSimList`, `fmrScan_eq_m_slotSimList`, `fmrFull_dp_eq`.
- `buildFmrRowWithCost_spec`, `lemma_fmr_all_pairs`, `fmrAllSlotsWithCost_spec`.
- `lemma_compressible`, `lemma_compressible_slot`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section FirstMachineReplacement

variable {α : Type} [LinearOrder α]

/-- Executable scan computing `(FMR(s₁, I₂), accepted_count_up_to_FMR, last_on_machine_2)` across a
finish-sorted list `rest` after `I₂`:
* `FMR(s₁, I₂) = some K`: the earliest interval `K` in `rest` replacing machine 1 (`s₁`) in the
  2-machine greedy execution from `{s₁, real I₂}`; `count` includes `K` and `lastM2` is the
  interval sitting on machine 2 right before `K`.
* `FMR(s₁, I₂) = none`: machine 1 (`s₁`) is never replaced in `rest`; `count` is the total number
  of intervals accepted on machine 2 and `lastM2` is the final interval on machine 2. -/
@[expose] def fmrScan (s₁ : Slot α) (I₂ : Interval α) :
    List (Interval α) → Option (Interval α) × ℕ × Interval α
  | [] => (none, 0, I₂)
  | K :: rest =>
    if I₂.finish ≤ K.start then
      let tail := fmrScan s₁ K rest
      (tail.1, tail.2.1 + 1, tail.2.2)
    else if Slot.avail s₁ K then
      (some K, 1, I₂)
    else
      fmrScan s₁ I₂ rest

/-- Full `FMR` triple `(M(s₁, I₂), count, lastM2)` for slot `s₁` and `I₂ ∈ P`. -/
@[expose] def fmrFull (P : Finset (Interval α)) (s₁ : Slot α) (I₂ : Interval α) :
    Option (Interval α) × ℕ × Interval α :=
  fmrScan s₁ I₂ ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))

/-- Expand `fmrFull` via `fmrScan` over the sorted tail after `I₂`. -/
theorem fmrFull_eq_fmrScan (P : Finset (Interval α)) (s₁ : Slot α) (I₂ : Interval α) :
    fmrFull P s₁ I₂ = fmrScan s₁ I₂ ((P.filter (fun K => I₂ < K)).sort (· ≤ ·)) := rfl

/-- **Definition 18 (`main.tex:1090-1097`)**: First Machine Replacement `M(I₁, I₂)` together with
the number of intervals accepted by 2-machine greedy resumed from `{I₁, I₂}` up to and including
`M(I₁, I₂)`. -/
@[expose] def firstMachineReplacement (P : Finset (Interval α)) (I₁ I₂ : Interval α) :
    Option (Interval α) × ℕ :=
  let r := fmrFull P (Slot.real I₁) I₂
  (r.1, r.2.1)

/-- Rounded external-origin slot validity in part `P`: `u` is available for every `K ∈ P` that is
compatible with some `I ∈ P` (automatically satisfied by `roundEnd P t` whenever
`∀ I ∈ P, t < I.finish`). -/
@[expose] def ValidOrig (P : Finset (Interval α)) (u : WithTop α) : Prop :=
  ∀ I ∈ P, ∀ K ∈ P, I.finish ≤ K.start → u ≤ (K.start : WithTop α)

theorem validOrig_roundEnd {P : Finset (Interval α)} {t : WithBot α}
    (hlt : ∀ I ∈ P, t < (I.finish : WithBot α)) :
    ValidOrig P (roundEnd P t) := by
  intro I hIP K hKP hcomp
  rw [roundEnd_le_iff hKP]
  exact le_of_lt (lt_of_lt_of_le (hlt I hIP) (WithBot.coe_le_coe.mpr hcomp))

/-- Finite universe of all `Slot α` values reachable in part `P`: every `real I` (`I ∈ P`), every
finite rounded start `orig (some I.start)` (`I ∈ P`), and `orig ⊤` (`≤ 2 * P.card + 1`). -/
@[expose] def partSlots (P : Finset (Interval α)) : Finset (Slot α) :=
  (P.image Slot.real) ∪ (P.image (fun I => Slot.orig (I.start : WithTop α))) ∪ {Slot.orig ⊤}

/-- Membership characterization of `partSlots P`. -/
theorem mem_partSlots_iff {P : Finset (Interval α)} {s : Slot α} :
    s ∈ partSlots P ↔
      (∃ I ∈ P, s = .real I) ∨ (∃ I ∈ P, s = .orig (I.start : WithTop α)) ∨ s = .orig ⊤ := by
  simp only [partSlots, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
    eq_comm (a := s), or_assoc]

theorem card_partSlots_le (P : Finset (Interval α)) :
    (partSlots P).card ≤ 2 * P.card + 1 := by
  unfold partSlots
  have h1 := Finset.card_union_le
    ((P.image Slot.real) ∪ (P.image (fun I => Slot.orig (I.start : WithTop α)))) {Slot.orig ⊤}
  have h2 := Finset.card_union_le (P.image Slot.real)
    (P.image (fun I => Slot.orig (I.start : WithTop α)))
  have h3 := Finset.card_image_le (s := P) (f := Slot.real)
  have h4 := Finset.card_image_le (s := P) (f := fun I => Slot.orig (I.start : WithTop α))
  simp only [Finset.card_singleton] at h1
  omega

theorem mem_partSlots_roundEnd (P : Finset (Interval α)) (t : WithBot α) :
    Slot.orig (roundEnd P t) ∈ partSlots P := by
  unfold partSlots
  rw [roundEnd_eq_dite]
  dsimp only
  set cands := (P.filter (fun K => t ≤ (K.start : WithBot α))).image Interval.start
  split_ifs with hne
  · have hm := Finset.min'_mem cands hne
    rw [Finset.mem_image] at hm
    obtain ⟨K, hKf, hKs⟩ := hm
    rw [Finset.mem_filter] at hKf
    rw [← hKs]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨K, hKf.1, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem mem_partSlots_real {P : Finset (Interval α)} {I : Interval α} (hIP : I ∈ P) :
    Slot.real I ∈ partSlots P :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨I, hIP, rfl⟩))

/-- Exact equivalence between `fmrScan s₁ I₂ rest` and `slotSimList 2 ![s₁, real I₂] rest`:
* If `fmrScan` returns `(none, c, L)`, `slotSimList` runs to the end with state `![s₁, real L]` and
  count `c` (and `I₂ ≤ L`).
* If `fmrScan` returns `(some K, c, L)`, `rest` splits as `pre ++ K :: suf` where `slotSimList` on
  `pre ++ [K]` lands on `![real K, real L]` with count `c`, `I₂ ≤ L < K`, `Slot.avail s₁ K`, and
  `K.start < L.finish`. -/
theorem fmrScan_eq_slotSimList {s₁ : Slot α} {I₂ : Interval α} {rest : List (Interval α)}
    (hpw : rest.Pairwise (· < ·))
    (hs_lt : ∀ X, I₂ ≤ X → s₁ < Slot.real X)
    (hgt : ∀ K ∈ rest, I₂ < K) :
    let res := fmrScan s₁ I₂ rest
    I₂ ≤ res.2.2 ∧
    (res.1 = none →
      slotSimList 2 ![s₁, Slot.real I₂] rest = (![s₁, Slot.real res.2.2], res.2.1)) ∧
    (∀ K, res.1 = some K →
      ∃ pre suf, rest = pre ++ K :: suf ∧
        res.2.2 < K ∧ Slot.avail s₁ K ∧ K.start < res.2.2.finish ∧
        slotSimList 2 ![s₁, Slot.real I₂] (pre ++ [K]) =
          (![Slot.real K, Slot.real res.2.2], res.2.1)) := by
  induction rest generalizing I₂ with
  | nil =>
    exact ⟨le_rfl, fun _ => rfl, fun _ h => by cases h⟩
  | cons K tl ih =>
    obtain ⟨hK_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
    have hK_gt : I₂ < K := hgt K (List.mem_cons_self ..)
    have htl_gt_I2 : ∀ X ∈ tl, I₂ < X := fun X hX => hgt X (List.mem_cons_of_mem K hX)
    simp only [fmrScan]
    split_ifs with hcomp hav
    · have hlat : latestAvailSlot 2 ![s₁, Slot.real I₂] K = some 1 := by
        cases h : latestAvailSlot 2 ![s₁, Slot.real I₂] K with
        | none => exact absurd hcomp (latestAvailSlot_eq_none_iff.mp h 1)
        | some jstar =>
          fin_cases jstar
          · have hle := (latestAvailSlot_spec h).2 1 hcomp
            exact absurd (hs_lt I₂ le_rfl) (not_lt_of_ge hle)
          · rfl
      have hstep : slotStep 2 ![s₁, Slot.real I₂] K = (![s₁, Slot.real K], 1) := by
        rw [slotStep_of_some hlat]
        refine Prod.ext ?_ rfl
        funext j; fin_cases j <;> rfl
      have hK_lt : ∀ X, K ≤ X → s₁ < Slot.real X :=
        fun X hKX => hs_lt X (le_trans (le_of_lt hK_gt) hKX)
      obtain ⟨hKle, hnone, hsome⟩ := ih htl_pw hK_lt hK_lt_tl
      refine ⟨le_trans (le_of_lt hK_gt) hKle, ?_, ?_⟩
      · intro hn
        simp only [slotSimList_cons, hstep, hnone hn]
        exact Prod.ext rfl (by omega)
      · intro M hM
        obtain ⟨pre, suf, htl_eq, hLlt, hMav, hMst, hsim⟩ := hsome M hM
        refine ⟨K :: pre, suf, by rw [htl_eq]; rfl, hLlt, hMav, hMst, ?_⟩
        simp only [List.cons_append, slotSimList_cons, hstep, hsim]
        exact Prod.ext rfl (by omega)
    · have hlat : latestAvailSlot 2 ![s₁, Slot.real I₂] K = some 0 := by
        cases h : latestAvailSlot 2 ![s₁, Slot.real I₂] K with
        | none => exact absurd hav (latestAvailSlot_eq_none_iff.mp h 0)
        | some jstar =>
          fin_cases jstar
          · rfl
          · exact absurd (latestAvailSlot_spec h).1 hcomp
      have hstep : slotStep 2 ![s₁, Slot.real I₂] K = (![Slot.real K, Slot.real I₂], 1) := by
        rw [slotStep_of_some hlat]
        refine Prod.ext ?_ rfl
        funext j; fin_cases j <;> rfl
      refine ⟨le_rfl, False.elim, fun M hM => ?_⟩
      simp only [Option.some.injEq] at hM; subst hM
      refine ⟨[], tl, rfl, hK_gt, hav, lt_of_not_ge hcomp, ?_⟩
      simp [slotSimList_nil, slotSimList_cons, hstep]
    · have hlat : latestAvailSlot 2 ![s₁, Slot.real I₂] K = none :=
        latestAvailSlot_eq_none_iff.mpr fun j => by
          fin_cases j
          · exact hav
          · exact hcomp
      have hstep : slotStep 2 ![s₁, Slot.real I₂] K = (![s₁, Slot.real I₂], 0) :=
        slotStep_of_none hlat
      obtain ⟨hIle, hnone, hsome⟩ := ih htl_pw hs_lt htl_gt_I2
      refine ⟨hIle, ?_, ?_⟩
      · intro hn
        simp only [slotSimList_cons, hstep, hnone hn, zero_add]
      · intro M hM
        obtain ⟨pre, suf, htl_eq, hLlt, hMav, hMst, hsim⟩ := hsome M hM
        refine ⟨K :: pre, suf, by rw [htl_eq]; rfl, hLlt, hMav, hMst, ?_⟩
        simp only [List.cons_append, slotSimList_cons, hstep, hsim, zero_add]

/-- Exact `m`-machine execution tracking of `fmrScan s₁ I₂ rest` for Case `(**)(4)` of §3.2:
when `G : Fin m → Slot α` has machine `jLast` holding `Slot.real I₂` as the unique strictly
maximum slot (`∀ j ≠ jLast, G j < Slot.real I₂`) and `s₁` is the availability-minimum among all
other machines, running `slotSimList m G rest` follows `fmrScan s₁ I₂ rest` on machine `jLast`
untouched on all other machines right up to `FMR(s₁, I₂)`. -/
theorem fmrScan_eq_m_slotSimList {m : ℕ} {jLast : Fin m} {G : Fin m → Slot α}
    {s₁ : Slot α} {I₂ : Interval α} {rest : List (Interval α)}
    (hpw : rest.Pairwise (· < ·))
    (hjLast : G jLast = Slot.real I₂)
    (hmax : ∀ j : Fin m, j ≠ jLast → ∀ X, I₂ ≤ X → G j < Slot.real X)
    (hmin_av : ∀ K ∈ rest, (∃ j : Fin m, j ≠ jLast ∧ Slot.avail (G j) K) ↔ Slot.avail s₁ K)
    (hgt : ∀ K ∈ rest, I₂ < K) :
    let res := fmrScan s₁ I₂ rest
    I₂ ≤ res.2.2 ∧
    (res.1 = none →
      slotSimList m G rest = (Function.update G jLast (Slot.real res.2.2), res.2.1)) ∧
    (∀ K, res.1 = some K →
      ∃ pre suf, rest = pre ++ K :: suf ∧
        res.2.2 < K ∧ Slot.avail s₁ K ∧ K.start < res.2.2.finish ∧
        slotSimList m G pre = (Function.update G jLast (Slot.real res.2.2), res.2.1 - 1) ∧
        1 ≤ res.2.1) := by
  induction rest generalizing G I₂ with
  | nil =>
    refine ⟨le_rfl, fun _ => ?_, fun _ h => by cases h⟩
    simp only [fmrScan, slotSimList_nil]
    refine Prod.ext ?_ rfl
    funext j
    by_cases hj : j = jLast
    · subst hj; simp [hjLast]
    · simp [hj]
  | cons K tl ih =>
    obtain ⟨hK_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
    have hK_gt : I₂ < K := hgt K (List.mem_cons_self ..)
    have htl_gt_I2 : ∀ X ∈ tl, I₂ < X := fun X hX => hgt X (List.mem_cons_of_mem K hX)
    simp only [fmrScan]
    split_ifs with hcomp hav
    · have hjLast_av : Slot.avail (G jLast) K := by rw [hjLast]; exact hcomp
      have hlat : latestAvailSlot m G K = some jLast := by
        cases h : latestAvailSlot m G K with
        | none => exact absurd hjLast_av (latestAvailSlot_eq_none_iff.mp h jLast)
        | some jstar =>
          by_cases heq : jstar = jLast
          · rw [heq]
          · have hle := (latestAvailSlot_spec h).2 jLast hjLast_av
            rw [hjLast] at hle
            exact absurd (hmax jstar heq I₂ le_rfl) (not_lt_of_ge hle)
      have hstep : slotStep m G K = (Function.update G jLast (Slot.real K), 1) :=
        slotStep_of_some hlat
      set G' := Function.update G jLast (Slot.real K)
      have hG'_max : ∀ j : Fin m, j ≠ jLast → ∀ X, K ≤ X → G' j < Slot.real X := by
        intro j hj X hKX
        simp only [G', Function.update_of_ne hj]
        exact hmax j hj X (le_trans (le_of_lt hK_gt) hKX)
      have hG'_min : ∀ X ∈ tl, (∃ j : Fin m, j ≠ jLast ∧ Slot.avail (G' j) X) ↔
          Slot.avail s₁ X := by
        intro X hX
        rw [← hmin_av X (List.mem_cons_of_mem K hX)]
        constructor <;> rintro ⟨j, hj, havj⟩ <;> refine ⟨j, hj, ?_⟩
        · simpa [G', Function.update_of_ne hj] using havj
        · simpa [G', Function.update_of_ne hj] using havj
      obtain ⟨hKle, hnone, hsome⟩ :=
        ih htl_pw (G := G') (Function.update_self jLast _ G) hG'_max hG'_min hK_lt_tl
      refine ⟨le_trans (le_of_lt hK_gt) hKle, ?_, ?_⟩
      · intro hn
        simp only [slotSimList_cons, hstep, hnone hn]
        refine Prod.ext ?_ (by omega)
        funext j; by_cases hj : j = jLast <;> simp [G', hj]
      · intro M hM
        obtain ⟨pre, suf, htl_eq, hLlt, hMav, hMst, hsim, hpos⟩ := hsome M hM
        refine ⟨K :: pre, suf, by rw [htl_eq]; rfl, hLlt, hMav, hMst, ?_, by dsimp only; omega⟩
        simp only [slotSimList_cons, hstep, hsim]
        refine Prod.ext ?_ (by dsimp only; omega)
        funext j; by_cases hj : j = jLast <;> simp [G', hj]
    · refine ⟨le_rfl, False.elim, fun M hM => ?_⟩
      simp only [Option.some.injEq] at hM; subst hM
      refine ⟨[], tl, rfl, hK_gt, hav, lt_of_not_ge hcomp, ?_, le_rfl⟩
      simp only [slotSimList_nil, Nat.sub_self]
      refine Prod.ext ?_ rfl
      funext j
      by_cases hj : j = jLast
      · subst hj; simp [hjLast]
      · simp [hj]
    · have hlat : latestAvailSlot m G K = none :=
        latestAvailSlot_eq_none_iff.mpr fun j => by
          by_cases hj : j = jLast
          · subst hj; rw [hjLast]; exact hcomp
          · intro havj; exact hav ((hmin_av K (List.mem_cons_self ..)).mp ⟨j, hj, havj⟩)
      have hstep : slotStep m G K = (G, 0) := slotStep_of_none hlat
      have htl_min : ∀ X ∈ tl, (∃ j : Fin m, j ≠ jLast ∧ Slot.avail (G j) X) ↔
          Slot.avail s₁ X := fun X hX => hmin_av X (List.mem_cons_of_mem K hX)
      obtain ⟨hIle, hnone, hsome⟩ := ih htl_pw hjLast hmax htl_min htl_gt_I2
      refine ⟨hIle, ?_, ?_⟩
      · intro hn
        simp only [slotSimList_cons, hstep, hnone hn, zero_add]
      · intro M hM
        obtain ⟨pre, suf, htl_eq, hLlt, hMav, hMst, hsim, hpos⟩ := hsome M hM
        refine ⟨K :: pre, suf, by rw [htl_eq]; rfl, hLlt, hMav, hMst, ?_, hpos⟩
        simp only [slotSimList_cons, hstep, hsim, zero_add]

/-- Helper: suffix of `(P.filter (I₂ < ·)).sort` strictly after `I₃` equals
`(P.filter (I₃ < ·)).sort`. -/
private theorem partTail_after_split {P : Finset (Interval α)} {I₂ I₃ : Interval α}
    (hlt : I₂ < I₃) {pre suf : List (Interval α)}
    (heq : (P.filter (fun K => I₂ < K)).sort (· ≤ ·) = pre ++ I₃ :: suf) :
    suf = (P.filter (fun K => I₃ < K)).sort (· ≤ ·) := by
  have hpw : (pre ++ I₃ :: suf).Pairwise (· < ·) := by
    rw [← heq]
    have h1 := Finset.pairwise_sort (P.filter (fun K => I₂ < K)) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.filter (fun K => I₂ < K)) (· ≤ ·)
    exact (h1.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hpw_cons : (I₃ :: suf).Pairwise (· < ·) := (List.pairwise_append.mp hpw).2.1
  have hI₃_lt_suf : ∀ X ∈ suf, I₃ < X := (List.pairwise_cons.mp hpw_cons).1
  have hpre_lt_I₃ : ∀ X ∈ pre, X < I₃ := fun X hX =>
    (List.pairwise_append.mp hpw).2.2 X hX I₃ (List.mem_cons_self ..)
  have hnd_suf : suf.Nodup := ((List.pairwise_cons.mp hpw_cons).2).imp fun h => ne_of_lt h
  have hnd_rhs : ((P.filter (fun K => I₃ < K)).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hperm : suf.Perm ((P.filter (fun K => I₃ < K)).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd_suf hnd_rhs).mpr fun x => by
      rw [Finset.mem_sort, Finset.mem_filter]
      constructor
      · intro hx
        have hxm : x ∈ (P.filter (fun K => I₂ < K)).sort (· ≤ ·) := by
          rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
        rw [Finset.mem_sort, Finset.mem_filter] at hxm
        exact ⟨hxm.1, hI₃_lt_suf x hx⟩
      · rintro ⟨hxP, hxgt⟩
        have hxm : x ∈ (P.filter (fun K => I₂ < K)).sort (· ≤ ·) :=
          (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hxP, lt_trans hlt hxgt⟩)
        rw [heq, List.mem_append, List.mem_cons] at hxm
        rcases hxm with hpre | rfl | hsuf
        · exact absurd (lt_trans (hpre_lt_I₃ x hpre) hxgt) (lt_irrefl _)
        · exact absurd hxgt (lt_irrefl _)
        · exact hsuf
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    ((List.pairwise_cons.mp hpw_cons).2.imp le_of_lt) (Finset.pairwise_sort _ _)

/-- **Exact DP recurrence for `fmrFull` (`main.tex:1127-1135`)**:
Let `q` be the earliest interval `I₃ ∈ P` strictly after `I₂` with `Slot.avail s₁ I₃`.
Assuming `s₁` is dominated by `I₂` on `P`:
* If `q = none`, then `fmrFull P s₁ I₂ = (none, 0, I₂)`.
* If `q = some I₃` and `I₂.finish ≤ I₃.start`, then
  `fmrFull P s₁ I₂ = let r := fmrFull P s₁ I₃; (r.1, r.2.1 + 1, r.2.2)`.
* If `q = some I₃` and `¬ I₂.finish ≤ I₃.start`, then
  `fmrFull P s₁ I₂ = (some I₃, 1, I₂)`. -/
theorem fmrFull_dp_eq {P : Finset (Interval α)} {s₁ : Slot α} {I₂ : Interval α}
    (hdom : ∀ K ∈ P, I₂ < K → I₂.finish ≤ K.start → Slot.avail s₁ K) :
    let tail := (P.filter (fun K => I₂ < K)).sort (· ≤ ·)
    let q := (tail.filter (fun K => decide (Slot.avail s₁ K))).head?
    fmrFull P s₁ I₂ =
      match q with
      | none => (none, 0, I₂)
      | some I₃ =>
        if I₂.finish ≤ I₃.start then
          let r := fmrFull P s₁ I₃
          (r.1, r.2.1 + 1, r.2.2)
        else
          (some I₃, 1, I₂) := by
  set tail := (P.filter (fun K => I₂ < K)).sort (· ≤ ·)
  have hskip : ∀ (pre : List (Interval α)) (suf : List (Interval α)),
      (∀ X ∈ pre, X ∈ P ∧ I₂ < X ∧ ¬ Slot.avail s₁ X) →
      fmrScan s₁ I₂ (pre ++ suf) = fmrScan s₁ I₂ suf := by
    intro pre suf hpre
    induction pre with
    | nil => rfl
    | cons X xs ih =>
      obtain ⟨hXP, hXgt, hXnot⟩ := hpre X (List.mem_cons_self ..)
      have hXnot_c : ¬ I₂.finish ≤ X.start := fun hc => hXnot (hdom X hXP hXgt hc)
      simp only [List.cons_append, fmrScan, hXnot_c, hXnot, ↓reduceIte]
      exact ih (fun Y hY => hpre Y (List.mem_cons_of_mem X hY))
  cases hq : (tail.filter (fun K => decide (Slot.avail s₁ K))).head? with
  | none =>
    have hnone : ∀ X ∈ tail, X ∈ P ∧ I₂ < X ∧ ¬ Slot.avail s₁ X := by
      intro X hX
      have hm := Finset.mem_filter.mp ((Finset.mem_sort _).mp hX)
      refine ⟨hm.1, hm.2, fun hav => ?_⟩
      have hmem : X ∈ tail.filter (fun K => decide (Slot.avail s₁ K)) :=
        List.mem_filter.mpr ⟨hX, decide_eq_true hav⟩
      cases hf : tail.filter (fun K => decide (Slot.avail s₁ K)) with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => rw [hf] at hq; cases hq
    dsimp only
    unfold fmrFull
    rw [hq]
    change fmrScan s₁ I₂ tail = (none, 0, I₂)
    have := hskip tail [] hnone
    rw [List.append_nil] at this
    rw [this]; rfl
  | some I₃ =>
    have hsplit_head : ∀ (l : List (Interval α)) (p : Interval α → Bool) (x : Interval α),
        (l.filter p).head? = some x →
        ∃ pre suf, l = pre ++ x :: suf ∧ p x = true ∧ ∀ y ∈ pre, p y = false := by
      intro l p x
      induction l with
      | nil => intro h; cases h
      | cons a tl ih =>
        simp only [List.filter_cons]
        cases hpa : p a with
        | true =>
          simp only [↓reduceIte, List.head?_cons, Option.some.injEq]
          rintro rfl
          exact ⟨[], tl, rfl, hpa, fun _ h => by cases h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro h
          obtain ⟨pre, suf, htl, hpx, hpre⟩ := ih h
          refine ⟨a :: pre, suf, by rw [htl]; rfl, hpx, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hpa
          · exact hpre y hy'
    obtain ⟨pre, suf, htail_eq, hI₃_av, hpre_no⟩ := hsplit_head tail _ I₃ hq
    have hI₃_mem : I₃ ∈ tail := by
      rw [htail_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hI₃_f := Finset.mem_filter.mp ((Finset.mem_sort _).mp hI₃_mem)
    have hpre_ok : ∀ X ∈ pre, X ∈ P ∧ I₂ < X ∧ ¬ Slot.avail s₁ X := by
      intro X hX
      have hXm : X ∈ tail := by rw [htail_eq]; exact List.mem_append_left _ hX
      have hm := Finset.mem_filter.mp ((Finset.mem_sort _).mp hXm)
      exact ⟨hm.1, hm.2, fun hav => by have := hpre_no X hX; simp [hav] at this⟩
    have hsuf_eq := partTail_after_split hI₃_f.2 htail_eq
    dsimp only
    rw [hq]
    dsimp only
    change fmrScan s₁ I₂ tail = _
    rw [htail_eq, hskip pre (I₃ :: suf) hpre_ok, fmrScan]
    by_cases hc : I₂.finish ≤ I₃.start
    · simp only [hc, ↓reduceIte]
      unfold fmrFull
      rw [hsuf_eq]
    · have hav3 : Slot.avail s₁ I₃ := of_decide_eq_true hI₃_av
      simp only [hc, hav3, ↓reduceIte]

/-- Query the earliest interval in `P` strictly after `I₂` compatible with `s₁` using the static
2D range tree `t2 = (buildPartNextTreeWithCost P).1` (`O(log² |P|)` visits). -/
@[expose] def fmrStepQueryWithCost (t2 : RangeTree2D α α (Interval α)) (s₁ : Slot α)
    (I₂ : Interval α) : Option (Interval α) × ℕ :=
  match s₁ with
  | .orig ⊤ => (none, 1)
  | .orig (some u) => RangeTree2D.quadrantMinGeGt u I₂.finish t2
  | .real I₁ => RangeTree2D.quadrantMinGeGt I₁.finish I₂.finish t2

/-- `fmrStepQueryWithCost` on `.orig ⊤` returns `(none, 1)`. -/
theorem fmrStepQueryWithCost_orig_top (t2 : RangeTree2D α α (Interval α)) (I₂ : Interval α) :
    fmrStepQueryWithCost t2 (.orig ⊤) I₂ = (none, 1) := rfl

/-- `fmrStepQueryWithCost` on `.orig (some u)` queries `quadrantMinGeGt u I₂.finish`. -/
theorem fmrStepQueryWithCost_orig_coe (t2 : RangeTree2D α α (Interval α)) (u : α)
    (I₂ : Interval α) :
    fmrStepQueryWithCost t2 (.orig (some u)) I₂ =
      RangeTree2D.quadrantMinGeGt u I₂.finish t2 := rfl

/-- `fmrStepQueryWithCost` on `.real I₁` queries `quadrantMinGeGt I₁.finish I₂.finish`. -/
theorem fmrStepQueryWithCost_real (t2 : RangeTree2D α α (Interval α)) (I₁ I₂ : Interval α) :
    fmrStepQueryWithCost t2 (.real I₁) I₂ =
      RangeTree2D.quadrantMinGeGt I₁.finish I₂.finish t2 := rfl

/-- Bottom-up DP row builder for a fixed first-machine slot `s₁`: sweeps `revP = (P.sort).reverse`
in decreasing `<` order, filling an `AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)`
with `fmrFull P s₁ I₂` for all `I₂ ∈ P` in `O(|P| log² |P|)` visits. -/
@[expose] def buildFmrRowWithCost (t2 : RangeTree2D α α (Interval α)) (s₁ : Slot α)
    (revP : List (Interval α)) :
    AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α) × ℕ :=
  revP.foldl
    (fun (acc : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α) × ℕ) (I₂ : Interval α) =>
      let q := fmrStepQueryWithCost t2 s₁ I₂
      match q.1 with
      | none =>
        let ins := acc.1.insertWithCost I₂ (none, 0, I₂)
        (ins.1, acc.2 + q.2 + ins.2 + 1)
      | some I₃ =>
        if I₂.finish ≤ I₃.start then
          let lk := acc.1.findWithCost I₃
          let val := match lk.1 with
            | some (r, c, l) => (r, c + 1, l)
            | none => (none, 1, I₃)
          let ins := acc.1.insertWithCost I₂ val
          (ins.1, acc.2 + q.2 + lk.2 + ins.2 + 1)
        else
          let ins := acc.1.insertWithCost I₂ (some I₃, 1, I₂)
          (ins.1, acc.2 + q.2 + ins.2 + 1))
    (.nil, 1)

theorem buildFmrRowWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    (s₁ : Slot α) :
    let t2 := (buildPartNextTreeWithCost P).1
    let res := buildFmrRowWithCost t2 s₁ (P.sort (· ≤ ·)).reverse
    res.1.Valid ∧
    AVLMap.keys res.1 = P ∧
    (∀ I₂ ∈ P, (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
      (res.1.findWithCost I₂).1 = some (fmrFull P s₁ I₂)) ∧
    res.2 ≤ 10 * P.card * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 1 := by
  obtain ⟨h2v, h2h, h2len, h2q, _⟩ := partNextTree_spec hd
  set t2 := (buildPartNextTreeWithCost P).1
  set revP := (P.sort (· ≤ ·)).reverse
  have hrev_pw : revP.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    have h1 := Finset.pairwise_sort P (· ≤ ·)
    have hnd := Finset.sort_nodup P (· ≤ ·)
    exact (h1.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hrev_len : revP.length = P.card := by simp [revP]
  have hrev_toFinset : revP.toFinset = P := by
    ext x; simp [revP]
  have hq_spec : ∀ I₂ ∈ P,
      (fmrStepQueryWithCost t2 s₁ I₂).1 =
        (((P.filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
          (fun K => decide (Slot.avail s₁ K))).head? ∧
      (fmrStepQueryWithCost t2 s₁ I₂).2 ≤ (Nat.log 2 (P.card + 1) + 5) ^ 2 := by
    intro I₂ hI₂
    cases s₁ with
    | orig u =>
      cases u with
      | top =>
        refine ⟨?_, by simp [fmrStepQueryWithCost]; nlinarith⟩
        simp only [fmrStepQueryWithCost]
        symm
        have hf : ((P.filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
            (fun K => decide (Slot.avail (Slot.orig (⊤ : WithTop α)) K)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro K _; simp [Slot.avail_orig]
        rw [hf]; rfl
      | coe u =>
        simp only [fmrStepQueryWithCost, Slot.avail_orig, WithTop.coe_le_coe]
        refine ⟨h2q u I₂ hI₂, ?_⟩
        have hc := (RangeTree2D.quadrantMinGeGt_spec u I₂.finish h2v).2
        rw [h2len] at hc
        have ha : t2.height + 1 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
        have hb : Nat.log 2 P.card + 5 ≤ Nat.log 2 (P.card + 1) + 5 := by
          have := Nat.log_mono_right (b := 2) (show P.card ≤ P.card + 1 by omega); omega
        exact hc.trans (by have := Nat.mul_le_mul ha hb; nlinarith only [this])
    | real I₁ =>
      simp only [fmrStepQueryWithCost, Slot.avail_real]
      refine ⟨h2q I₁.finish I₂ hI₂, ?_⟩
      have hc := (RangeTree2D.quadrantMinGeGt_spec I₁.finish I₂.finish h2v).2
      rw [h2len] at hc
      have ha : t2.height + 1 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
      have hb : Nat.log 2 P.card + 5 ≤ Nat.log 2 (P.card + 1) + 5 := by
        have := Nat.log_mono_right (b := 2) (show P.card ≤ P.card + 1 by omega); omega
      exact hc.trans (by have := Nat.mul_le_mul ha hb; nlinarith only [this])
  set L := Nat.log 2 (P.card + 1) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  let stepFn := fun (acc : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α) × ℕ)
      (I₂ : Interval α) =>
    let q := fmrStepQueryWithCost t2 s₁ I₂
    match q.1 with
    | none =>
      let ins := acc.1.insertWithCost I₂ (none, 0, I₂)
      (ins.1, acc.2 + q.2 + ins.2 + 1)
    | some I₃ =>
      if I₂.finish ≤ I₃.start then
        let lk := acc.1.findWithCost I₃
        let val := match lk.1 with
          | some (r, c, l) => (r, c + 1, l)
          | none => (none, 1, I₃)
        let ins := acc.1.insertWithCost I₂ val
        (ins.1, acc.2 + q.2 + lk.2 + ins.2 + 1)
      else
        let ins := acc.1.insertWithCost I₂ (some I₃, 1, I₂)
        (ins.1, acc.2 + q.2 + ins.2 + 1)
  have hstep_inv : ∀ (xs : List (Interval α))
      (tbl : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) (c0 : ℕ),
      xs.Pairwise (· > ·) →
      tbl.Valid →
      AVLMap.keys tbl ∪ xs.toFinset = P →
      (∀ x ∈ xs, ∀ k ∈ AVLMap.keys tbl, x < k) →
      (∀ k ∈ AVLMap.keys tbl,
        (∀ X ∈ P, k ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
        (tbl.findWithCost k).1 = some (fmrFull P s₁ k)) →
      let res := xs.foldl stepFn (tbl, c0)
      res.1.Valid ∧
      AVLMap.keys res.1 = P ∧
      (∀ k ∈ P,
        (∀ X ∈ P, k ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
        (res.1.findWithCost k).1 = some (fmrFull P s₁ k)) ∧
      res.2 ≤ c0 + xs.length * (10 * L ^ 2) := by
    intro xs
    induction xs with
    | nil =>
      intro tbl c0 _ htv hpart _ hok
      simp only [List.foldl_nil, List.toFinset_nil, Finset.union_empty, List.length_nil, zero_mul,
        add_zero] at hpart ⊢
      exact ⟨htv, hpart, fun k hk => hok k (hpart ▸ hk), le_rfl⟩
    | cons I₂ rest ih =>
      intro tbl c0 hpw htv hpart hgt hok
      obtain ⟨hI₂_gt_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw
      have hI₂P : I₂ ∈ P := by rw [← hpart]; simp
      have hsub : AVLMap.keys tbl ⊆ P := by rw [← hpart]; exact Finset.subset_union_left
      have ht_h : tbl.cachedHeight ≤ 2 * Nat.log 2 (P.card + 1) :=
        htv.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right
            (Nat.add_le_add_right (Finset.card_le_card hsub) 1)))
      obtain ⟨hq_eq, hq_c⟩ := hq_spec I₂ hI₂P
      have hval_ok : ∀ (val : Option (Interval α) × ℕ × Interval α) (c_add : ℕ),
          c_add ≤ 10 * L ^ 2 →
          (∀ (hdom : ∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K),
            val = fmrFull P s₁ I₂) →
          let ins := tbl.insertWithCost I₂ val
          let r := rest.foldl stepFn (ins.1, c0 + c_add)
          r.1.Valid ∧
          AVLMap.keys r.1 = P ∧
          (∀ k ∈ P,
            (∀ X ∈ P, k ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
            (r.1.findWithCost k).1 = some (fmrFull P s₁ k)) ∧
          r.2 ≤ c0 + (I₂ :: rest).length * (10 * L ^ 2) := by
        intro val c_add hc_add hval_eq
        obtain ⟨hv', hkeys', hfind_self, hfind_oth, _⟩ := tbl.insertWithCost_spec I₂ val htv
        have hpart' : AVLMap.keys (tbl.insertWithCost I₂ val).1 ∪ rest.toFinset = P := by
          rw [hkeys', ← hpart, List.toFinset_cons]
          ext k; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hgt' : ∀ x ∈ rest, ∀ k ∈ AVLMap.keys (tbl.insertWithCost I₂ val).1, x < k := by
          intro x hx k hk
          rw [hkeys', Finset.mem_insert] at hk
          rcases hk with rfl | hk_old
          · exact hI₂_gt_rest x hx
          · exact hgt x (List.mem_cons_of_mem I₂ hx) k hk_old
        have hok' : ∀ k ∈ AVLMap.keys (tbl.insertWithCost I₂ val).1,
            (∀ X ∈ P, k ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
            ((tbl.insertWithCost I₂ val).1.findWithCost k).1 = some (fmrFull P s₁ k) := by
          intro k hk hdomk
          rw [hkeys', Finset.mem_insert] at hk
          by_cases hkI : k = I₂
          · subst hkI; rw [hfind_self, hval_eq hdomk]
          · rw [hfind_oth k hkI]; exact hok k (hk.resolve_left hkI) hdomk
        obtain ⟨r1, r2, r3, r4⟩ := ih _ (c0 + c_add) hrest_pw hv' hpart' hgt' hok'
        refine ⟨r1, r2, r3, ?_⟩
        rw [List.length_cons, Nat.succ_mul]
        calc (rest.foldl stepFn ((tbl.insertWithCost I₂ val).1, c0 + c_add)).2
            ≤ c0 + c_add + rest.length * (10 * L ^ 2) := r4
          _ ≤ c0 + (rest.length * (10 * L ^ 2) + 10 * L ^ 2) := by omega
      dsimp only
      rw [List.foldl_cons]
      cases hq1 : (fmrStepQueryWithCost t2 s₁ I₂).1 with
      | none =>
        have hstep : stepFn (tbl, c0) I₂ =
            ((tbl.insertWithCost I₂ (none, 0, I₂)).1,
              c0 + ((fmrStepQueryWithCost t2 s₁ I₂).2 +
                (tbl.insertWithCost I₂ (none, 0, I₂)).2 + 1)) := by
          simp only [stepFn, hq1]; exact Prod.ext rfl (by dsimp only; omega)
        rw [hstep]
        have hrec_eq :
            (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
            (none, 0, I₂) = fmrFull P s₁ I₂ := by
          intro hdom
          have hdp := fmrFull_dp_eq (P := P) (s₁ := s₁) (I₂ := I₂) (hdom I₂ hI₂P le_rfl)
          dsimp only at hdp; rw [← hq_eq, hq1] at hdp; exact hdp.symm
        have hins_c := (tbl.insertWithCost_spec I₂ (none, 0, I₂) htv).2.2.2.2
        have hq_cL : (fmrStepQueryWithCost t2 s₁ I₂).2 ≤ L ^ 2 := hq_c
        have hle_c : (fmrStepQueryWithCost t2 s₁ I₂).2 +
            (tbl.insertWithCost I₂ (none, 0, I₂)).2 + 1 ≤ 10 * L ^ 2 := by
          have : 2 * L ≤ 2 * L ^ 2 := by nlinarith only [hL, hLsq]
          omega
        exact hval_ok (none, 0, I₂)
          ((fmrStepQueryWithCost t2 s₁ I₂).2 + (tbl.insertWithCost I₂ (none, 0, I₂)).2 + 1)
          hle_c hrec_eq
      | some I₃ =>
        have hI₃_mem : I₃ ∈ ((P.filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
            (fun K => decide (Slot.avail s₁ K)) :=
          List.mem_of_head? (hq_eq.symm.trans hq1)
        have hI₃_f := Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.mem_filter.mp hI₃_mem).1)
        have hI₃_in_tbl : I₃ ∈ AVLMap.keys tbl := by
          have hP := hI₃_f.1
          rw [← hpart, Finset.mem_union, List.mem_toFinset, List.mem_cons] at hP
          rcases hP with htbl | rfl | hrest
          · exact htbl
          · exact absurd hI₃_f.2 (lt_irrefl _)
          · exact absurd (lt_trans hI₃_f.2 (hI₂_gt_rest I₃ hrest)) (lt_irrefl _)
        have hq_cL : (fmrStepQueryWithCost t2 s₁ I₂).2 ≤ L ^ 2 := hq_c
        by_cases hcomp : I₂.finish ≤ I₃.start
        · set lk := tbl.findWithCost I₃
          have hlk_c : lk.2 ≤ tbl.cachedHeight + 1 := (AVLMap.findWithCost_spec I₃ htv).2.2
          set val := match lk.1 with | some (r, c, l) => (r, c + 1, l) | none => (none, 1, I₃)
          have hstep : stepFn (tbl, c0) I₂ =
              ((tbl.insertWithCost I₂ val).1,
                c0 + ((fmrStepQueryWithCost t2 s₁ I₂).2 + lk.2 +
                  (tbl.insertWithCost I₂ val).2 + 1)) := by
            simp only [stepFn, hq1, hcomp, ↓reduceIte, lk, val]
            exact Prod.ext rfl (by dsimp only; omega)
          rw [hstep]
          have hrec_eq :
              (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
              val = fmrFull P s₁ I₂ := by
            intro hdom
            have hdom3 : ∀ X ∈ P, I₃ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K :=
              fun X hXP hX => hdom X hXP (le_trans (le_of_lt hI₃_f.2) hX)
            have hlk_eq : lk.1 = some (fmrFull P s₁ I₃) := hok I₃ hI₃_in_tbl hdom3
            have hdp := fmrFull_dp_eq (P := P) (s₁ := s₁) (I₂ := I₂) (hdom I₂ hI₂P le_rfl)
            simp only [← hq_eq, hq1, hcomp, ↓reduceIte] at hdp
            simp only [val, hlk_eq]
            exact hdp.symm
          have hins_c := (tbl.insertWithCost_spec I₂ val htv).2.2.2.2
          have hle_c : (fmrStepQueryWithCost t2 s₁ I₂).2 + lk.2 +
              (tbl.insertWithCost I₂ val).2 + 1 ≤ 10 * L ^ 2 := by
            have : 4 * L ≤ 4 * L ^ 2 := by nlinarith only [hL, hLsq]
            omega
          exact hval_ok val
            ((fmrStepQueryWithCost t2 s₁ I₂).2 + lk.2 + (tbl.insertWithCost I₂ val).2 + 1)
            hle_c hrec_eq
        · have hstep : stepFn (tbl, c0) I₂ =
              ((tbl.insertWithCost I₂ (some I₃, 1, I₂)).1,
                c0 + ((fmrStepQueryWithCost t2 s₁ I₂).2 +
                  (tbl.insertWithCost I₂ (some I₃, 1, I₂)).2 + 1)) := by
            simp only [stepFn, hq1, hcomp, ↓reduceIte]
            exact Prod.ext rfl (by dsimp only; omega)
          rw [hstep]
          have hrec_eq :
              (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
              (some I₃, 1, I₂) = fmrFull P s₁ I₂ := by
            intro hdom
            have hdp := fmrFull_dp_eq (P := P) (s₁ := s₁) (I₂ := I₂) (hdom I₂ hI₂P le_rfl)
            simp only [← hq_eq, hq1, hcomp, ↓reduceIte] at hdp; exact hdp.symm
          have hins_c := (tbl.insertWithCost_spec I₂ (some I₃, 1, I₂) htv).2.2.2.2
          have hle_c : (fmrStepQueryWithCost t2 s₁ I₂).2 +
              (tbl.insertWithCost I₂ (some I₃, 1, I₂)).2 + 1 ≤ 10 * L ^ 2 := by
            have : 2 * L ≤ 2 * L ^ 2 := by nlinarith only [hL, hLsq]
            omega
          exact hval_ok (some I₃, 1, I₂)
            ((fmrStepQueryWithCost t2 s₁ I₂).2 + (tbl.insertWithCost I₂ (some I₃, 1, I₂)).2 + 1)
            hle_c hrec_eq
  have hpart0 : AVLMap.keys (.nil : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) ∪
      revP.toFinset = P := by
    simp [AVLMap.keys_nil, hrev_toFinset]
  obtain ⟨r1, r2, r3, r4⟩ := hstep_inv revP .nil 1 hrev_pw AVLMap.valid_nil hpart0
    (fun _ _ _ hk => False.elim (by simp [AVLMap.keys_nil] at hk))
    (fun _ hk => False.elim (by simp [AVLMap.keys_nil] at hk))
  refine ⟨r1, r2, r3, ?_⟩
  calc (buildFmrRowWithCost t2 s₁ revP).2
      = (revP.foldl stepFn (.nil, 1)).2 := rfl
    _ ≤ 1 + revP.length * (10 * L ^ 2) := r4
    _ = 10 * P.card * L ^ 2 + 1 := by rw [hrev_len]; ring

/-- Compute `FMR(I₁, I₂)` for ALL pairs `(I₁, I₂)` of intervals in `P` (`I₁ ≤ I₂`), stored in a
nested `AVLMap`, in `O(|P|² * log² |P|)` visits (`lemma_fmr_all_pairs`, `main.tex:1110-1136`). -/
@[expose] def fmrAllPairsWithCost (P : Finset (Interval α)) :
    AVLMap (Interval α) (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ :=
  let t2Res := buildPartNextTreeWithCost P
  let revP := (P.sort (· ≤ ·)).reverse
  let rows := (P.sort (· ≤ ·)).foldl
    (fun (acc : AVLMap (Interval α)
        (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ) (I₁ : Interval α) =>
      let row := buildFmrRowWithCost t2Res.1 (Slot.real I₁) revP
      let ins := acc.1.insertWithCost I₁ row.1
      (ins.1, acc.2 + row.2 + ins.2 + 1))
    (.nil, t2Res.2 + 1)
  rows

/-- **Lemma (`main.tex:1110-1136`)**: The values of `firstMachineReplacement P I₁ I₂` (and
`fmrFull P (Slot.real I₁) I₂`) for ALL pairs `I₁, I₂ ∈ P` with `I₁ ≤ I₂` are computed in
`O(|P|² * log² |P|)` visits. -/
theorem lemma_fmr_all_pairs {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let res := fmrAllPairsWithCost P
    res.1.Valid ∧
    (∀ I₁ ∈ P, ∀ I₂ ∈ P, I₁ ≤ I₂ →
      ∃ row, (res.1.findWithCost I₁).1 = some row ∧
        row.Valid ∧
        (row.findWithCost I₂).1 = some (fmrFull P (Slot.real I₁) I₂)) ∧
    res.2 ≤ 35 * (P.card + 1) ^ 2 * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 2 := by
  obtain ⟨_, _, _, _, ht2_c⟩ := partNextTree_spec hd
  set t2Res := buildPartNextTreeWithCost P
  set revP := (P.sort (· ≤ ·)).reverse
  set L := Nat.log 2 (P.card + 1) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  let stepRow := fun (acc : AVLMap (Interval α)
      (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ) (I₁ : Interval α) =>
    let row := buildFmrRowWithCost t2Res.1 (Slot.real I₁) revP
    let ins := acc.1.insertWithCost I₁ row.1
    (ins.1, acc.2 + row.2 + ins.2 + 1)
  have hfold : ∀ (xs : List (Interval α))
      (outer : AVLMap (Interval α)
        (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α))) (c0 : ℕ),
      (∀ x ∈ xs, x ∈ P) →
      outer.Valid →
      AVLMap.keys outer ⊆ P →
      (∀ I₁ ∈ AVLMap.keys outer, ∃ row, (outer.findWithCost I₁).1 = some row ∧ row.Valid ∧
        ∀ I₂ ∈ P, I₁ ≤ I₂ → (row.findWithCost I₂).1 = some (fmrFull P (Slot.real I₁) I₂)) →
      let r := xs.foldl stepRow (outer, c0)
      r.1.Valid ∧
      (∀ k, k ∈ AVLMap.keys r.1 ↔ k ∈ AVLMap.keys outer ∨ k ∈ xs) ∧
      (∀ I₁ ∈ AVLMap.keys r.1, ∃ row, (r.1.findWithCost I₁).1 = some row ∧ row.Valid ∧
        ∀ I₂ ∈ P, I₁ ≤ I₂ → (row.findWithCost I₂).1 = some (fmrFull P (Slot.real I₁) I₂)) ∧
      r.2 ≤ c0 + xs.length * (15 * (P.card + 1) * L ^ 2) := by
    intro xs
    induction xs with
    | nil =>
      intro outer c0 _ hov _ hok
      simp only [List.foldl_nil, List.not_mem_nil, or_false, List.length_nil, zero_mul, add_zero]
      exact ⟨hov, fun _ => trivial, hok, le_rfl⟩
    | cons I₁ rest ih =>
      intro outer c0 hmem hov hsub hok
      have hI₁P : I₁ ∈ P := hmem I₁ (List.mem_cons_self ..)
      have hrestP : ∀ x ∈ rest, x ∈ P := fun x hx => hmem x (List.mem_cons_of_mem I₁ hx)
      obtain ⟨hrow_v, _, hrow_ok, hrow_c⟩ := buildFmrRowWithCost_spec hd (Slot.real I₁)
      set row := buildFmrRowWithCost t2Res.1 (Slot.real I₁) revP
      obtain ⟨hov', hkeys', hfind_s, hfind_o, hins_c⟩ := outer.insertWithCost_spec I₁ row.1 hov
      have hout_h : outer.cachedHeight ≤ 2 * Nat.log 2 (P.card + 1) :=
        hov.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right
            (Nat.add_le_add_right (Finset.card_le_card hsub) 1)))
      have hmem_ins : ∀ k, k ∈ AVLMap.keys (outer.insertWithCost I₁ row.1).1 ↔
          k = I₁ ∨ k ∈ AVLMap.keys outer := by
        intro k; rw [hkeys']; exact Finset.mem_insert
      have hsub' : AVLMap.keys (outer.insertWithCost I₁ row.1).1 ⊆ P := by
        intro k hk
        rcases (hmem_ins k).mp hk with rfl | hk_old
        · exact hI₁P
        · exact hsub hk_old
      have hok' : ∀ I ∈ AVLMap.keys (outer.insertWithCost I₁ row.1).1,
          ∃ rw', ((outer.insertWithCost I₁ row.1).1.findWithCost I).1 = some rw' ∧ rw'.Valid ∧
            ∀ I₂ ∈ P, I ≤ I₂ → (rw'.findWithCost I₂).1 = some (fmrFull P (Slot.real I) I₂) := by
        intro I hI
        by_cases heq : I = I₁
        · subst heq
          refine ⟨row.1, hfind_s, hrow_v, fun I₂ hI₂ hle => hrow_ok I₂ hI₂ ?_⟩
          intro X _ hIX K _ _ hcomp
          exact le_trans (Interval.finish_le_of_le (le_trans hle hIX)) hcomp
        · rw [hfind_o I heq]; exact hok I (((hmem_ins I).mp hI).resolve_left heq)
      obtain ⟨r1, r2, r3, r4⟩ := ih _ (c0 + row.2 + (outer.insertWithCost I₁ row.1).2 + 1)
        hrestP hov' hsub' hok'
      simp only [List.foldl_cons]
      have hstep_eq : stepRow (outer, c0) I₁ =
          ((outer.insertWithCost I₁ row.1).1,
            c0 + row.2 + (outer.insertWithCost I₁ row.1).2 + 1) := rfl
      rw [hstep_eq]
      refine ⟨r1, fun k => ?_, r3, ?_⟩
      · rw [r2 k, hmem_ins k, List.mem_cons]; tauto
      · rw [List.length_cons, Nat.succ_mul]
        have h1 : row.2 ≤ 10 * P.card * L ^ 2 + 1 := hrow_c
        have h2 : (outer.insertWithCost I₁ row.1).2 ≤ 2 * L := by omega
        have h3 : 2 * L + 2 ≤ 5 * (P.card + 1) * L ^ 2 := by
          have : 1 ≤ P.card + 1 := by omega
          nlinarith only [hL, hLsq, this]
        have h4 : 10 * P.card * L ^ 2 ≤ 10 * (P.card + 1) * L ^ 2 := by
          have : 0 ≤ L ^ 2 := Nat.zero_le _; nlinarith only [this]
        have hsum15 : row.2 + (outer.insertWithCost I₁ row.1).2 + 1 ≤
            15 * (P.card + 1) * L ^ 2 := by
          have h15 : 10 * (P.card + 1) * L ^ 2 + 5 * (P.card + 1) * L ^ 2 =
              15 * (P.card + 1) * L ^ 2 := by ring
          omega
        calc (rest.foldl stepRow _).2
            ≤ c0 + row.2 + (outer.insertWithCost I₁ row.1).2 + 1 +
                rest.length * (15 * (P.card + 1) * L ^ 2) := r4
          _ ≤ c0 + (rest.length * (15 * (P.card + 1) * L ^ 2) +
                15 * (P.card + 1) * L ^ 2) := by omega
  obtain ⟨r1, r2, r3, r4⟩ := hfold (P.sort (· ≤ ·)) .nil (t2Res.2 + 1)
    (fun x hx => (Finset.mem_sort _).mp hx) AVLMap.valid_nil (by simp [AVLMap.keys_nil])
    (fun _ h => False.elim (by simp [AVLMap.keys_nil] at h))
  refine ⟨r1, fun I₁ hI₁ I₂ hI₂ hle => ?_, ?_⟩
  · have hI₁_in : I₁ ∈ AVLMap.keys ((P.sort (· ≤ ·)).foldl stepRow (.nil, t2Res.2 + 1)).1 :=
      (r2 I₁).mpr (Or.inr ((Finset.mem_sort _).mpr hI₁))
    obtain ⟨row, hfind, hrv, hok⟩ := r3 I₁ hI₁_in
    exact ⟨row, hfind, hrv, hok I₂ hI₂ hle⟩
  · change ((P.sort (· ≤ ·)).foldl stepRow (.nil, t2Res.2 + 1)).2 ≤
      35 * (P.card + 1) ^ 2 * L ^ 2 + 2
    rw [Finset.length_sort] at r4
    have ht2' : t2Res.2 ≤ 20 * (P.card + 1) * L ^ 2 := by
      have ha : Nat.log 2 (P.card + 1) + 4 ≤ L := by omega
      have hsq : (Nat.log 2 (P.card + 1) + 4) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left ha 2
      have h1 : 20 * (P.card + 1) * (Nat.log 2 (P.card + 1) + 4) ^ 2 ≤
          20 * (P.card + 1) * L ^ 2 := Nat.mul_le_mul_left _ hsq
      exact ht2_c.trans h1
    have hmul : P.card * (15 * (P.card + 1) * L ^ 2) ≤ 15 * (P.card + 1) ^ 2 * L ^ 2 := by
      have : P.card ≤ P.card + 1 := Nat.le_succ _
      have := Nat.mul_le_mul_right (15 * (P.card + 1) * L ^ 2) this
      nlinarith only [this]
    have hlin : 20 * (P.card + 1) * L ^ 2 ≤ 20 * (P.card + 1) ^ 2 * L ^ 2 := by
      have h1 := Nat.le_mul_of_pos_right (20 * (P.card + 1) * L ^ 2) (show 0 < P.card + 1 by omega)
      have h2 : 20 * (P.card + 1) * L ^ 2 * (P.card + 1) = 20 * (P.card + 1) ^ 2 * L ^ 2 := by ring
      omega
    have h35 : 20 * (P.card + 1) ^ 2 * L ^ 2 + 15 * (P.card + 1) ^ 2 * L ^ 2 =
        35 * (P.card + 1) ^ 2 * L ^ 2 := by ring
    omega

/-- Compute `fmrFull P s₁ I₂` for ALL `s₁ ∈ partSlots P` and `I₂ ∈ P` (still `O(|P|² log² |P|)`
visits since `|partSlots P| ≤ 2|P| + 1`), used by `MultiMachineGeneral`. -/
@[expose] def fmrAllSlotsWithCost (P : Finset (Interval α)) (t2 : RangeTree2D α α (Interval α)) :
    AVLMap (Slot α) (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ :=
  let revP := (P.sort (· ≤ ·)).reverse
  ((partSlots P).sort (· ≤ ·)).foldl
    (fun (acc : AVLMap (Slot α)
        (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ) (s₁ : Slot α) =>
      let row := buildFmrRowWithCost t2 s₁ revP
      let ins := acc.1.insertWithCost s₁ row.1
      (ins.1, acc.2 + row.2 + ins.2 + 1))
    (.nil, 1)

theorem fmrAllSlotsWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let t2 := (buildPartNextTreeWithCost P).1
    let res := fmrAllSlotsWithCost P t2
    res.1.Valid ∧
    (∀ s₁ ∈ partSlots P, ∃ row, (res.1.findWithCost s₁).1 = some row ∧ row.Valid ∧
      ∀ I₂ ∈ P,
        (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
        (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂)) ∧
    res.2 ≤ 50 * (P.card + 1) ^ 2 * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 1 := by
  set t2 := (buildPartNextTreeWithCost P).1
  set revP := (P.sort (· ≤ ·)).reverse
  set L := Nat.log 2 (P.card + 1) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  have hcs : (partSlots P).card ≤ 2 * P.card + 1 := card_partSlots_le P
  let stepSlot := fun (acc : AVLMap (Slot α)
      (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ) (s₁ : Slot α) =>
    let row := buildFmrRowWithCost t2 s₁ revP
    let ins := acc.1.insertWithCost s₁ row.1
    (ins.1, acc.2 + row.2 + ins.2 + 1)
  have hfold : ∀ (xs : List (Slot α))
      (outer : AVLMap (Slot α)
        (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α))) (c0 : ℕ),
      (∀ x ∈ xs, x ∈ partSlots P) →
      outer.Valid →
      AVLMap.keys outer ⊆ partSlots P →
      (∀ s₁ ∈ AVLMap.keys outer, ∃ row, (outer.findWithCost s₁).1 = some row ∧ row.Valid ∧
        ∀ I₂ ∈ P,
          (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
          (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂)) →
      let r := xs.foldl stepSlot (outer, c0)
      r.1.Valid ∧
      (∀ k, k ∈ AVLMap.keys r.1 ↔ k ∈ AVLMap.keys outer ∨ k ∈ xs) ∧
      (∀ s₁ ∈ AVLMap.keys r.1, ∃ row, (r.1.findWithCost s₁).1 = some row ∧ row.Valid ∧
        ∀ I₂ ∈ P,
          (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
          (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂)) ∧
      r.2 ≤ c0 + xs.length * (15 * (P.card + 1) * L ^ 2) := by
    intro xs
    induction xs with
    | nil =>
      intro outer c0 _ hov _ hok
      simp only [List.foldl_nil, List.not_mem_nil, or_false, List.length_nil, zero_mul, add_zero]
      exact ⟨hov, fun _ => trivial, hok, le_rfl⟩
    | cons s₁ rest ih =>
      intro outer c0 hmem hov hsub hok
      have hs₁ : s₁ ∈ partSlots P := hmem s₁ (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x ∈ partSlots P := fun x hx => hmem x (List.mem_cons_of_mem s₁ hx)
      obtain ⟨hrow_v, _, hrow_ok, hrow_c⟩ := buildFmrRowWithCost_spec hd s₁
      set row := buildFmrRowWithCost t2 s₁ revP
      obtain ⟨hov', hkeys', hfind_s, hfind_o, hins_c⟩ := outer.insertWithCost_spec s₁ row.1 hov
      have hout_h : outer.cachedHeight ≤ 2 * (Nat.log 2 (P.card + 1) + 2) := by
        have h1 := hov.cachedHeight_le_two_mul_log
        have hcard : (AVLMap.keys outer).card + 1 ≤ 2 * (P.card + 1) := by
          have := Finset.card_le_card hsub; omega
        have hlog : Nat.log 2 ((AVLMap.keys outer).card + 1) ≤ Nat.log 2 (P.card + 1) + 1 := by
          calc Nat.log 2 ((AVLMap.keys outer).card + 1)
              ≤ Nat.log 2 (2 * (P.card + 1)) := Nat.log_mono_right hcard
            _ = Nat.log 2 (P.card + 1) + 1 := by
              rw [Nat.mul_comm]; exact Nat.log_mul_base Nat.one_lt_two (by omega)
        omega
      have hmem_ins : ∀ k, k ∈ AVLMap.keys (outer.insertWithCost s₁ row.1).1 ↔
          k = s₁ ∨ k ∈ AVLMap.keys outer := by
        intro k
        rw [hkeys']
        simp only [Finset.mem_insert]
      have hsub' : AVLMap.keys (outer.insertWithCost s₁ row.1).1 ⊆ partSlots P := by
        intro k hk
        rcases (hmem_ins k).mp hk with rfl | hk_old
        · exact hs₁
        · exact hsub hk_old
      have hok' : ∀ s ∈ AVLMap.keys (outer.insertWithCost s₁ row.1).1,
          ∃ rw', ((outer.insertWithCost s₁ row.1).1.findWithCost s).1 = some rw' ∧ rw'.Valid ∧
            ∀ I₂ ∈ P,
              (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s K) →
              (rw'.findWithCost I₂).1 = some (fmrFull P s I₂) := by
        intro s hs
        by_cases heq : s = s₁
        · subst heq; exact ⟨row.1, hfind_s, hrow_v, hrow_ok⟩
        · rw [hfind_o s heq]; exact hok s (((hmem_ins s).mp hs).resolve_left heq)
      obtain ⟨r1, r2, r3, r4⟩ := ih _ (c0 + row.2 + (outer.insertWithCost s₁ row.1).2 + 1)
        hrest hov' hsub' hok'
      simp only [List.foldl_cons]
      have hstep_eq : stepSlot (outer, c0) s₁ =
          ((outer.insertWithCost s₁ row.1).1,
            c0 + row.2 + (outer.insertWithCost s₁ row.1).2 + 1) := rfl
      rw [hstep_eq]
      refine ⟨r1, fun k => ?_, r3, ?_⟩
      · rw [r2 k, hmem_ins k, List.mem_cons]; tauto
      · rw [List.length_cons, Nat.succ_mul]
        have h1 : row.2 ≤ 10 * P.card * L ^ 2 + 1 := hrow_c
        have h2 : (outer.insertWithCost s₁ row.1).2 ≤ 2 * L := by omega
        have h3 : 2 * L + 2 ≤ 5 * (P.card + 1) * L ^ 2 := by
          have : 1 ≤ P.card + 1 := by omega
          nlinarith only [hL, hLsq, this]
        have h4 : 10 * P.card * L ^ 2 ≤ 10 * (P.card + 1) * L ^ 2 := by
          have : 0 ≤ L ^ 2 := Nat.zero_le _; nlinarith only [this]
        have hsum15 : row.2 + (outer.insertWithCost s₁ row.1).2 + 1 ≤
            15 * (P.card + 1) * L ^ 2 := by
          have h15 : 10 * (P.card + 1) * L ^ 2 + 5 * (P.card + 1) * L ^ 2 =
              15 * (P.card + 1) * L ^ 2 := by ring
          omega
        calc (rest.foldl stepSlot _).2
            ≤ c0 + row.2 + (outer.insertWithCost s₁ row.1).2 + 1 +
                rest.length * (15 * (P.card + 1) * L ^ 2) := r4
          _ ≤ c0 + (rest.length * (15 * (P.card + 1) * L ^ 2) +
                15 * (P.card + 1) * L ^ 2) := by omega
  obtain ⟨r1, r2, r3, r4⟩ := hfold ((partSlots P).sort (· ≤ ·)) .nil 1
    (fun x hx => (Finset.mem_sort _).mp hx) AVLMap.valid_nil (by simp [AVLMap.keys_nil])
    (fun _ h => False.elim (by simp [AVLMap.keys_nil] at h))
  refine ⟨r1, fun s₁ hs₁ => ?_, ?_⟩
  · have hs₁_in : s₁ ∈ AVLMap.keys (((partSlots P).sort (· ≤ ·)).foldl stepSlot (.nil, 1)).1 :=
      (r2 s₁).mpr (Or.inr ((Finset.mem_sort _).mpr hs₁))
    exact r3 s₁ hs₁_in
  · change (((partSlots P).sort (· ≤ ·)).foldl stepSlot (.nil, 1)).2 ≤
      50 * (P.card + 1) ^ 2 * L ^ 2 + 1
    rw [Finset.length_sort] at r4
    have h1 : (partSlots P).card ≤ 2 * (P.card + 1) := by omega
    have h2 := Nat.mul_le_mul_right (15 * (P.card + 1) * L ^ 2) h1
    have h3 : 2 * (P.card + 1) * (15 * (P.card + 1) * L ^ 2) = 30 * (P.card + 1) ^ 2 * L ^ 2 := by
      ring
    have h4 : 30 * (P.card + 1) ^ 2 * L ^ 2 ≤ 50 * (P.card + 1) ^ 2 * L ^ 2 := by
      have : 0 ≤ (P.card + 1) ^ 2 * L ^ 2 := Nat.zero_le _
      nlinarith only [this]
    omega

end FirstMachineReplacement

/-! ### Compressible Greedy States (`def:compressible`, `lemma:compressible`) -/

section CompressibleStates

variable {α : Type} [LinearOrder α]

/-- Latest interval in `P` strictly contained inside `I` (`none` iff `I ∈ activeSet P` when
`I ∈ P`). -/
@[expose] noncomputable def latestInside (P : Finset (Interval α)) (I : Interval α) :
    Option (Interval α) := by
  classical
  let inside := P.filter (fun K => K ≠ I ∧ ContainedIn K I)
  exact if h : inside.Nonempty then some (inside.max' h) else none

/-- Characterization of `latestInside P I = none`. -/
theorem latestInside_eq_none_iff {P : Finset (Interval α)} {I : Interval α} :
    latestInside P I = none ↔ ∀ K ∈ P, K ≠ I → ¬ ContainedIn K I := by
  unfold latestInside
  dsimp only
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hall
      obtain ⟨K, hKm⟩ := h
      rw [Finset.mem_filter] at hKm
      exact absurd hKm.2.2 (hall K hKm.1 hKm.2.1)
  · constructor
    · intro _ K hKP hne hc
      exact h ⟨K, Finset.mem_filter.mpr ⟨hKP, hne, hc⟩⟩
    · intro _; rfl

/-- Characterization of `latestInside P I = some J`. -/
theorem latestInside_eq_some_iff {P : Finset (Interval α)} {I J : Interval α} :
    latestInside P I = some J ↔
      J ∈ P ∧ J ≠ I ∧ ContainedIn J I ∧
      ∀ K ∈ P, K ≠ I → ContainedIn K I → K ≤ J := by
  unfold latestInside
  dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
      exact ⟨hm.1, hm.2.1, hm.2.2, fun K hK hne hc =>
        Finset.le_max' _ K (Finset.mem_filter.mpr ⟨hK, hne, hc⟩)⟩
    · rintro ⟨hJP, hne, hc, hmax⟩
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
      exact le_antisymm (hmax _ hm.1 hm.2.1 hm.2.2)
        (Finset.le_max' _ J (Finset.mem_filter.mpr ⟨hJP, hne, hc⟩))
  · constructor
    · intro heq; cases heq
    · rintro ⟨hJP, hne, hc, _⟩
      exact absurd ⟨J, Finset.mem_filter.mpr ⟨hJP, hne, hc⟩⟩ h

theorem latestInside_eq_some_of_inactive {P : Finset (Interval α)} {I : Interval α}
    (hIP : I ∈ P) (hinact : I ∉ activeSet P) :
    ∃ K ∈ P, latestInside P I = some K ∧ K ≠ I ∧ ContainedIn K I ∧
      ∀ J ∈ P, J ≠ I → ContainedIn J I → J ≤ K := by
  classical
  have hex : ∃ K ∈ P, K ≠ I ∧ ContainedIn K I := by
    by_contra hall; push Not at hall
    exact hinact (mem_activeSet_iff.mpr ⟨hIP, hall⟩)
  set inside := P.filter (fun K => K ≠ I ∧ ContainedIn K I)
  obtain ⟨K₀, hK₀P, hne, hc⟩ := hex
  have hneS : inside.Nonempty := ⟨K₀, Finset.mem_filter.mpr ⟨hK₀P, hne, hc⟩⟩
  have hmax := Finset.mem_filter.mp (Finset.max'_mem inside hneS)
  refine ⟨inside.max' hneS, hmax.1, ?_, hmax.2.1, hmax.2.2, fun J hJP hJne hJc =>
    Finset.le_max' inside J (Finset.mem_filter.mpr ⟨hJP, hJne, hJc⟩)⟩
  unfold latestInside
  dsimp only
  change (if h : inside.Nonempty then some (inside.max' h) else none) = some (inside.max' hneS)
  simp only [hneS, ↓reduceDIte]

/-- **Definition (`def:compressible`, `main.tex:1149-1162`)**: A sorted `m`-tuple
`G : Fin m → Interval α` (`G 0 < G 1 < ... < G (m - 1)` in `P`, `m ≥ 2`) is *compressible* if one
of the three conditions holds:
* `(a)` `I_m = G (m - 1)` is inactive and `latestInside P I_m` appears in `G` (automatic for all
  reachable greedy states by `lemma_inactive_active_inside`),
* `(b)` `I_m` is active and there is an active `G p` (`p < m - 1`) with `LC(G p) = some I_m`,
* `(c)` `I_m = FMR(G 0, G (m - 2))`. -/
@[expose] def IsCompressible (P : Finset (Interval α)) {m : ℕ} (hm : 2 ≤ m)
    (G : Fin m → Interval α) : Prop :=
  (∀ j, G j ∈ P) ∧
  StrictMono G ∧
  ((G ⟨m - 1, by omega⟩ ∉ activeSet P ∧
      ∃ q : Fin m, q.1 < m - 1 ∧ latestInside P (G ⟨m - 1, by omega⟩) = some (G q)) ∨
    (G ⟨m - 1, by omega⟩ ∈ activeSet P ∧
      ∃ p : Fin m, p.1 < m - 1 ∧ G p ∈ activeSet P ∧
        leftmostCompatible P (G p) = some (G ⟨m - 1, by omega⟩)) ∨
    (firstMachineReplacement P (G ⟨0, by omega⟩) (G ⟨m - 2, by omega⟩)).1 =
      some (G ⟨m - 1, by omega⟩))

/-- `Finset` of all compressible `m`-tuples over `P` (`Fin m → P`). -/
@[expose] noncomputable def compressibleFinset (P : Finset (Interval α)) {m : ℕ} (hm : 2 ≤ m) :
    Finset (Fin m → P) := by
  classical
  exact Finset.univ.filter (fun G : Fin m → P => IsCompressible P hm (fun j => (G j).1))

/-- Helper: deleting coordinate `q : Fin m` from `G : Fin m → β` yields `Fin (m - 1) → β`. -/
private def dropCoord {β : Type} {m : ℕ} (q : Fin m) (G : Fin m → β) : Fin (m - 1) → β :=
  fun i => if h : i.1 < q.1 then G ⟨i.1, by omega⟩ else G ⟨i.1 + 1, by omega⟩

private theorem eq_of_dropCoord_eq {β : Type} {m : ℕ} {q : Fin m} {G₁ G₂ : Fin m → β}
    (hdrop : dropCoord q G₁ = dropCoord q G₂) (hq : G₁ q = G₂ q) : G₁ = G₂ := by
  funext j
  rcases lt_trichotomy j.1 q.1 with hlt | heq | hgt
  · have := congrFun hdrop ⟨j.1, by omega⟩
    simp only [dropCoord, hlt, ↓reduceDIte] at this
    exact this
  · have : j = q := Fin.ext heq; rw [this, hq]
  · have := congrFun hdrop ⟨j.1 - 1, by omega⟩
    have hnot : ¬ j.1 - 1 < q.1 := by omega
    simp only [dropCoord, hnot, ↓reduceDIte] at this
    have hj : (⟨j.1 - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    simpa [hj] using this

/-- **Lemma (`lemma:compressible`, `main.tex:1164-1183`)**: In a part `P` of `n = |P|` intervals for
DIS+ on `m ≥ 2` machines, there are at most `2 * m * |P|^(m - 1)` compressible greedy states. -/
theorem lemma_compressible (P : Finset (Interval α)) {m : ℕ} (hm : 2 ≤ m) :
    (compressibleFinset P hm).card ≤ 2 * m * P.card ^ (m - 1) := by
  classical
  let sA : Finset (Fin m → P) := Finset.univ.filter fun G =>
    (G ⟨m - 1, by omega⟩).1 ∉ activeSet P ∧
      ∃ q : Fin m, q.1 < m - 1 ∧ latestInside P (G ⟨m - 1, by omega⟩).1 = some (G q).1
  let sB : Finset (Fin m → P) := Finset.univ.filter fun G =>
    ∃ p : Fin m, p.1 < m - 1 ∧ leftmostCompatible P (G p).1 = some (G ⟨m - 1, by omega⟩).1
  let sC : Finset (Fin m → P) := Finset.univ.filter fun G =>
    (firstMachineReplacement P (G ⟨0, by omega⟩).1 (G ⟨m - 2, by omega⟩).1).1 =
      some (G ⟨m - 1, by omega⟩).1
  have hsub : compressibleFinset P hm ⊆ sA ∪ (sB ∪ sC) := by
    intro G hG
    unfold compressibleFinset at hG
    rw [Finset.mem_filter] at hG
    have hcomp := hG.2
    simp only [Finset.mem_union, sA, sB, sC, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcomp.2.2 with hA | ⟨_, p, hp, _, hlc⟩ | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨p, hp, hlc⟩)
    · exact Or.inr (Or.inr hC)
  -- Bound `|sA| ≤ m * |P|^(m - 1)` by forgetting coordinate `q` (`latestInside` reconstructs `G q`)
  have hcA : sA.card ≤ m * P.card ^ (m - 1) := by
    let encA : (Fin m → P) → Fin m × (Fin (m - 1) → P) := fun G =>
      if h : ∃ q : Fin m, q.1 < m - 1 ∧ latestInside P (G ⟨m - 1, by omega⟩).1 = some (G q).1 then
        let q := Classical.choose h
        (q, dropCoord q G)
      else
        (⟨0, by omega⟩, dropCoord ⟨0, by omega⟩ G)
    have hinjA : Set.InjOn encA (sA : Set (Fin m → P)) := by
      intro G₁ h1 G₂ h2 heq
      have h1' : ∃ q : Fin m, q.1 < m - 1 ∧
          latestInside P (G₁ ⟨m - 1, by omega⟩).1 = some (G₁ q).1 :=
        (Finset.mem_filter.mp h1).2.2
      have h2' : ∃ q : Fin m, q.1 < m - 1 ∧
          latestInside P (G₂ ⟨m - 1, by omega⟩).1 = some (G₂ q).1 :=
        (Finset.mem_filter.mp h2).2.2
      simp only [encA, h1', h2', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hq_eq, hdrop⟩ := heq
      set q₁ := Classical.choose h1'
      set q₂ := Classical.choose h2'
      obtain ⟨hq1_lt, hlat1⟩ := Classical.choose_spec h1'
      obtain ⟨_, hlat2⟩ := Classical.choose_spec h2'
      change latestInside P (G₁ ⟨m - 1, by omega⟩).1 = some (G₁ q₁).1 at hlat1
      change latestInside P (G₂ ⟨m - 1, by omega⟩).1 = some (G₂ q₂).1 at hlat2
      rw [← hq_eq] at hdrop hlat2
      have hlast_eq : G₁ ⟨m - 1, by omega⟩ = G₂ ⟨m - 1, by omega⟩ := by
        have h := congrFun hdrop ⟨m - 2, by omega⟩
        have hnot : ¬ (m - 2 : ℕ) < q₁.1 := by omega
        simp only [dropCoord, hnot, ↓reduceDIte] at h
        have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simpa [hidx] using h
      have hq_val : G₁ q₁ = G₂ q₁ := by
        apply Subtype.ext
        rw [hlast_eq] at hlat1
        exact Option.some.inj (hlat1.symm.trans hlat2)
      exact eq_of_dropCoord_eq hdrop hq_val
    have hcard := Finset.card_le_card_of_injOn encA (fun _ _ => Finset.mem_univ _) hinjA
    simpa [Fintype.card_prod, Fintype.card_pi, Finset.prod_const] using hcard
  -- Bound `|sB| ≤ (m - 1) * |P|^(m - 1)` by forgetting `G (m - 1)`
  have hcB' : sB.card ≤ (m - 1) * P.card ^ (m - 1) := by
    let encB : (Fin m → P) → Fin (m - 1) × (Fin (m - 1) → P) := fun G =>
      if h : ∃ p : Fin (m - 1),
          leftmostCompatible P (G ⟨p.1, by omega⟩).1 = some (G ⟨m - 1, by omega⟩).1
      then (Classical.choose h, fun i => G ⟨i.1, by omega⟩)
      else (⟨0, by omega⟩, fun i => G ⟨i.1, by omega⟩)
    have hinjB : Set.InjOn encB (sB : Set (Fin m → P)) := by
      intro G₁ h1 G₂ h2 heq
      have h1' : ∃ p : Fin (m - 1),
          leftmostCompatible P (G₁ ⟨p.1, by omega⟩).1 = some (G₁ ⟨m - 1, by omega⟩).1 := by
        obtain ⟨p, hp, hlc⟩ := (Finset.mem_filter.mp h1).2; exact ⟨⟨p.1, hp⟩, hlc⟩
      have h2' : ∃ p : Fin (m - 1),
          leftmostCompatible P (G₂ ⟨p.1, by omega⟩).1 = some (G₂ ⟨m - 1, by omega⟩).1 := by
        obtain ⟨p, hp, hlc⟩ := (Finset.mem_filter.mp h2).2; exact ⟨⟨p.1, hp⟩, hlc⟩
      simp only [encB, h1', h2', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hp_eq, hpref⟩ := heq
      set p₁ := Classical.choose h1'
      have hlc1 := Classical.choose_spec h1'
      have hlc2 := Classical.choose_spec h2'
      rw [← hp_eq] at hlc2
      have hp_val : G₁ ⟨p₁.1, by omega⟩ = G₂ ⟨p₁.1, by omega⟩ := congrFun hpref p₁
      funext j
      by_cases hj : j.1 < m - 1
      · exact congrFun hpref ⟨j.1, hj⟩
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [hjeq]
        apply Subtype.ext
        rw [hp_val] at hlc1
        exact Option.some.inj (hlc1.symm.trans hlc2)
    have hcard := Finset.card_le_card_of_injOn encB (fun _ _ => Finset.mem_univ _) hinjB
    simpa [Fintype.card_prod, Fintype.card_pi, Finset.prod_const] using hcard
  -- Bound `|sC| ≤ |P|^(m - 1)` by forgetting `G (m - 1)`
  have hcC : sC.card ≤ P.card ^ (m - 1) := by
    let encC : (Fin m → P) → (Fin (m - 1) → P) := fun G i => G ⟨i.1, by omega⟩
    have hinjC : Set.InjOn encC (sC : Set (Fin m → P)) := by
      intro G₁ h1 G₂ h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have h0 : G₁ ⟨0, by omega⟩ = G₂ ⟨0, by omega⟩ := congrFun heq ⟨0, by omega⟩
      have hm2 : G₁ ⟨m - 2, by omega⟩ = G₂ ⟨m - 2, by omega⟩ := congrFun heq ⟨m - 2, by omega⟩
      funext j
      by_cases hj : j.1 < m - 1
      · exact congrFun heq ⟨j.1, hj⟩
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [hjeq]
        apply Subtype.ext
        rw [h0, hm2] at h1'
        exact Option.some.inj (h1'.symm.trans h2')
    have hcard := Finset.card_le_card_of_injOn encC (fun _ _ => Finset.mem_univ _) hinjC
    simpa [Fintype.card_pi, Finset.prod_const] using hcard
  have hu1 := Finset.card_le_card hsub
  have hu2 := Finset.card_union_le sA (sB ∪ sC)
  have hu3 := Finset.card_union_le sB sC
  set k := P.card ^ (m - 1)
  have hsum : m * k + (m - 1) * k + k = 2 * m * k := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc m * k + (m - 1) * k + k
        = m * k + ((m - 1) + 1) * k := by ring
      _ = m * k + m * k := by rw [hm1]
      _ = 2 * m * k := by ring
  omega

/-- Slot-generalized compressible greedy state predicate for `MultiMachineGeneral` (`§3.2`):
`G : Fin m → Slot α` has all entries in `partSlots P`, is monotone (`G 0 ≤ ... ≤ G (m - 1)`),
ends in a real interval `G (m - 1) = Slot.real I_m` (`I_m ∈ P`), and satisfies one of `(a)`, `(b)`,
`(c)` with `Slot α` on earlier machines. -/
@[expose] def IsCompressibleSlot (P : Finset (Interval α)) {m : ℕ} (hm : 2 ≤ m)
    (G : Fin m → Slot α) : Prop :=
  (∀ j, G j ∈ partSlots P) ∧
  Monotone G ∧
  ∃ Im ∈ P, G ⟨m - 1, by omega⟩ = Slot.real Im ∧
    ((Im ∉ activeSet P ∧
        ∃ q : Fin m, q.1 < m - 1 ∧
          ∃ K, latestInside P Im = some K ∧ G q = Slot.real K) ∨
      (Im ∈ activeSet P ∧
        ∃ p : Fin m, p.1 < m - 1 ∧
          ∃ Ip ∈ activeSet P, G p = Slot.real Ip ∧ leftmostCompatible P Ip = some Im) ∨
      (∃ Im2 ∈ P, G ⟨m - 2, by omega⟩ = Slot.real Im2 ∧
        (fmrFull P (G ⟨0, by omega⟩) Im2).1 = some Im))

/-- `Finset` of all slot-compressible `m`-tuples over `partSlots P`. -/
@[expose] noncomputable def compressibleSlotFinset (P : Finset (Interval α)) {m : ℕ} (hm : 2 ≤ m) :
    Finset (Fin m → partSlots P) := by
  classical
  exact Finset.univ.filter (fun G : Fin m → partSlots P =>
    IsCompressibleSlot P hm (fun j => (G j).1))

/-- Cardinality bound for slot-compressible states: `≤ 2 * m * (partSlots P).card ^ (m - 1)`
(hence `O_m(|P|^{m - 1})`). -/
theorem lemma_compressible_slot (P : Finset (Interval α)) {m : ℕ} (hm : 2 ≤ m) :
    (compressibleSlotFinset P hm).card ≤ 2 * m * (partSlots P).card ^ (m - 1) := by
  classical
  set S := partSlots P
  let sA : Finset (Fin m → S) := Finset.univ.filter fun G =>
    ∃ Im ∈ P, (G ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
      ∃ q : Fin m, q.1 < m - 1 ∧ ∃ K, latestInside P Im = some K ∧ (G q).1 = Slot.real K
  let sB : Finset (Fin m → S) := Finset.univ.filter fun G =>
    ∃ Im ∈ P, (G ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
      ∃ p : Fin (m - 1), ∃ Ip, (G ⟨p.1, by omega⟩).1 = Slot.real Ip ∧
        leftmostCompatible P Ip = some Im
  let sC : Finset (Fin m → S) := Finset.univ.filter fun G =>
    ∃ Im ∈ P, (G ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
      ∃ Im2 ∈ P, (G ⟨m - 2, by omega⟩).1 = Slot.real Im2 ∧
        (fmrFull P (G ⟨0, by omega⟩).1 Im2).1 = some Im
  have hsub : compressibleSlotFinset P hm ⊆ sA ∪ (sB ∪ sC) := by
    intro G hG
    unfold compressibleSlotFinset at hG
    rw [Finset.mem_filter] at hG
    obtain ⟨_, _, Im, hImP, hlast, hdisj⟩ := hG.2
    simp only [Finset.mem_union, sA, sB, sC, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdisj with
      ⟨_, q, hq, K, hlat, hGq⟩ | ⟨_, p, hp, Ip, _, hGp, hlc⟩ | ⟨Im2, hIm2, hGm2, hfmr⟩
    · exact Or.inl ⟨Im, hImP, hlast, q, hq, K, hlat, hGq⟩
    · exact Or.inr (Or.inl ⟨Im, hImP, hlast, ⟨p.1, hp⟩, Ip, hGp, hlc⟩)
    · exact Or.inr (Or.inr ⟨Im, hImP, hlast, Im2, hIm2, hGm2, hfmr⟩)
  have hcA : sA.card ≤ m * S.card ^ (m - 1) := by
    let encA : (Fin m → S) → Fin m × (Fin (m - 1) → S) := fun G =>
      if h : ∃ q : Fin m, q.1 < m - 1 ∧ ∃ Im, (G ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
          ∃ K, latestInside P Im = some K ∧ (G q).1 = Slot.real K
      then (Classical.choose h, dropCoord (Classical.choose h) G)
      else (⟨0, by omega⟩, dropCoord ⟨0, by omega⟩ G)
    have hinjA : Set.InjOn encA (sA : Set (Fin m → S)) := by
      intro G₁ h1 G₂ h2 heq
      have h1' : ∃ q : Fin m, q.1 < m - 1 ∧ ∃ Im, (G₁ ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
          ∃ K, latestInside P Im = some K ∧ (G₁ q).1 = Slot.real K := by
        obtain ⟨Im, _, hl, q, hq, K, hlat, hGq⟩ := (Finset.mem_filter.mp h1).2
        exact ⟨q, hq, Im, hl, K, hlat, hGq⟩
      have h2' : ∃ q : Fin m, q.1 < m - 1 ∧ ∃ Im, (G₂ ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
          ∃ K, latestInside P Im = some K ∧ (G₂ q).1 = Slot.real K := by
        obtain ⟨Im, _, hl, q, hq, K, hlat, hGq⟩ := (Finset.mem_filter.mp h2).2
        exact ⟨q, hq, Im, hl, K, hlat, hGq⟩
      simp only [encA, h1', h2', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hq_eq, hdrop⟩ := heq
      set q₁ := Classical.choose h1'
      obtain ⟨hq1_lt, Im₁, hl1, K₁, hlat1, hG1q⟩ := Classical.choose_spec h1'
      obtain ⟨_, Im₂, hl2, K₂, hlat2, hG2q⟩ := Classical.choose_spec h2'
      rw [← hq_eq] at hdrop hG2q
      have hlast_eq : G₁ ⟨m - 1, by omega⟩ = G₂ ⟨m - 1, by omega⟩ := by
        have h := congrFun hdrop ⟨m - 2, by omega⟩
        have hnot : ¬ (m - 2 : ℕ) < q₁.1 := by omega
        simp only [dropCoord, hnot, ↓reduceDIte] at h
        have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simpa [hidx] using h
      have hIm_eq : Im₁ = Im₂ := by
        have := congrArg Subtype.val hlast_eq
        rw [hl1, hl2] at this; exact Slot.real.inj this
      subst hIm_eq
      have hK_eq : K₁ = K₂ := Option.some.inj (hlat1.symm.trans hlat2)
      have hq_val : G₁ q₁ = G₂ q₁ := Subtype.ext (by rw [hG1q, hG2q, hK_eq])
      exact eq_of_dropCoord_eq hdrop hq_val
    have hcard := Finset.card_le_card_of_injOn encA (fun _ _ => Finset.mem_univ _) hinjA
    simpa [Fintype.card_prod, Fintype.card_pi, Finset.prod_const] using hcard
  have hcB : sB.card ≤ (m - 1) * S.card ^ (m - 1) := by
    let encB : (Fin m → S) → Fin (m - 1) × (Fin (m - 1) → S) := fun G =>
      if h : ∃ p : Fin (m - 1), ∃ Im Ip, (G ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
          (G ⟨p.1, by omega⟩).1 = Slot.real Ip ∧ leftmostCompatible P Ip = some Im
      then (Classical.choose h, fun i => G ⟨i.1, by omega⟩)
      else (⟨0, by omega⟩, fun i => G ⟨i.1, by omega⟩)
    have hinjB : Set.InjOn encB (sB : Set (Fin m → S)) := by
      intro G₁ h1 G₂ h2 heq
      have h1' : ∃ p : Fin (m - 1), ∃ Im Ip, (G₁ ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
          (G₁ ⟨p.1, by omega⟩).1 = Slot.real Ip ∧ leftmostCompatible P Ip = some Im := by
        obtain ⟨Im, _, hl, p, Ip, hGp, hlc⟩ := (Finset.mem_filter.mp h1).2
        exact ⟨p, Im, Ip, hl, hGp, hlc⟩
      have h2' : ∃ p : Fin (m - 1), ∃ Im Ip, (G₂ ⟨m - 1, by omega⟩).1 = Slot.real Im ∧
          (G₂ ⟨p.1, by omega⟩).1 = Slot.real Ip ∧ leftmostCompatible P Ip = some Im := by
        obtain ⟨Im, _, hl, p, Ip, hGp, hlc⟩ := (Finset.mem_filter.mp h2).2
        exact ⟨p, Im, Ip, hl, hGp, hlc⟩
      simp only [encB, h1', h2', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hp_eq, hpref⟩ := heq
      set p₁ := Classical.choose h1'
      obtain ⟨Im₁, Ip₁, hl1, hGp1, hlc1⟩ := Classical.choose_spec h1'
      obtain ⟨Im₂, Ip₂, hl2, hGp2, hlc2⟩ := Classical.choose_spec h2'
      rw [← hp_eq] at hGp2
      have hIp_eq : Ip₁ = Ip₂ := by
        have := congrArg Subtype.val (congrFun hpref p₁)
        rw [hGp1, hGp2] at this; exact Slot.real.inj this
      subst hIp_eq
      have hIm_eq : Im₁ = Im₂ := Option.some.inj (hlc1.symm.trans hlc2)
      funext j
      by_cases hj : j.1 < m - 1
      · exact congrFun hpref ⟨j.1, hj⟩
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [hjeq]
        exact Subtype.ext (by rw [hl1, hl2, hIm_eq])
    have hcard := Finset.card_le_card_of_injOn encB (fun _ _ => Finset.mem_univ _) hinjB
    simpa [Fintype.card_prod, Fintype.card_pi, Finset.prod_const] using hcard
  have hcC : sC.card ≤ S.card ^ (m - 1) := by
    let encC : (Fin m → S) → (Fin (m - 1) → S) := fun G i => G ⟨i.1, by omega⟩
    have hinjC : Set.InjOn encC (sC : Set (Fin m → S)) := by
      intro G₁ h1 G₂ h2 heq
      obtain ⟨Im₁, _, hl1, Im2₁, _, hm2₁, hf1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨Im₂, _, hl2, Im2₂, _, hm2₂, hf2⟩ := (Finset.mem_filter.mp h2).2
      have h0 : (G₁ ⟨0, by omega⟩).1 = (G₂ ⟨0, by omega⟩).1 :=
        congrArg Subtype.val (congrFun heq ⟨0, by omega⟩)
      have hm2 : Im2₁ = Im2₂ := by
        have := congrArg Subtype.val (congrFun heq ⟨m - 2, by omega⟩)
        rw [hm2₁, hm2₂] at this; exact Slot.real.inj this
      subst hm2; rw [h0] at hf1
      have hIm_eq : Im₁ = Im₂ := Option.some.inj (hf1.symm.trans hf2)
      funext j
      by_cases hj : j.1 < m - 1
      · exact congrFun heq ⟨j.1, hj⟩
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [hjeq]
        exact Subtype.ext (by rw [hl1, hl2, hIm_eq])
    have hcard := Finset.card_le_card_of_injOn encC (fun _ _ => Finset.mem_univ _) hinjC
    simpa [Fintype.card_pi, Finset.prod_const] using hcard
  have hu1 := Finset.card_le_card hsub
  have hu2 := Finset.card_union_le sA (sB ∪ sC)
  have hu3 := Finset.card_union_le sB sC
  set k := S.card ^ (m - 1)
  have hsum : m * k + (m - 1) * k + k = 2 * m * k := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc m * k + (m - 1) * k + k
        = m * k + ((m - 1) + 1) * k := by ring
      _ = m * k + m * k := by rw [hm1]
      _ = 2 * m * k := by ring
  omega

end CompressibleStates

end Papers.arxiv_2203_14310
