module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.Defs
public import Papers.arxiv_2508_05124.Periodicity
import CslibFrontier.Foundations.Data.List.CommonPrefix

/-!
# Prefix-Suffix Queries in `O(m)` Preprocessing and `O(1)` Query Time (`the:PSQ`)

Self-contained formalization of Theorem 4 (`the:PSQ`, Section 2, lines 177–182 of
`arXiv:2508.05124`): given a pattern `P` of length `m` over any alphabet with decidable equality,
`buildPrefixSuffix P` preprocesses `P` in `O(m)` RAM steps and `O(m)` words of space using the
Z-algorithm and backward period-break tables (`Periodicity.lean`), so that any prefix-suffix query
`PrefSuf(i, j)` (returning all occurrences of `P` in `P[0..i] · P[j..m)`) is answered in `O(1)`
worst-case RAM steps as a single compact arithmetic progression (`ArithProg`).

## Main definitions

* `PrefixSuffixIndex`: `O(m)`-word data structure for `O(1)` prefix-suffix queries.
* `buildPrefixSuffix`: `O(m)`-step preprocessing of `P`.
* `queryPrefixSuffix`, `prefSufQuery`: `O(1)`-step prefix-suffix queries returning an `ArithProg`.

## Main results

* `the_PSQ`: complete `O(m)` preprocessing / `O(m)` space / `O(1)` query theorem for
  prefix-suffix queries (Theorem 4 of `arXiv:2508.05124`, Section 2, line 182 Z-algorithm version).
* `prefSufQuery_spec`: exact paper-indexed specialization `PrefSuf(i, j)` for `0 ≤ i, j < m`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.ZFunction

universe u

/-! ## `O(m)`-Space, `O(1)`-Query Prefix-Suffix Data Structure (`the:PSQ`) -/

/-- The `O(m)`-word data structure for answering prefix-suffix queries on `P` in `O(1)` time
(Theorem 4, Section 2, line 182 of `arXiv:2508.05124`). -/
@[ext] structure PrefixSuffixIndex (α : Type u) where
  /-- Pattern length `m`. -/
  len : ℕ
  /-- Forward Z-array `zFunction P`. -/
  zFwd : Array ℕ
  /-- Reverse Z-array `zFunction P.reverse`. -/
  zRev : Array ℕ
  /-- Minimal positive offset `dL` of `P.take ⌈m/2⌉` in `P` (`0` if unique at `0`). -/
  dL : ℕ
  /-- Maximal length `runL` of the `dL`-periodic prefix of `P`. -/
  runL : ℕ
  /-- Backward `dL`-period-break table on `P`. -/
  breakL : Array ℕ
  /-- Minimal positive occurrence offset `dR` of `P.reverse.take ⌈m/2⌉` in `P.reverse`. -/
  dR : ℕ
  /-- Maximal length `runR` of the `dR`-periodic prefix of `P.reverse`. -/
  runR : ℕ
  /-- Backward `dR`-period-break table on `P.reverse`. -/
  breakR : Array ℕ

namespace PrefixSuffixIndex

/-- Total number of stored words in `PrefixSuffixIndex`. -/
@[expose] def wordSpace {α : Type u} (idx : PrefixSuffixIndex α) : ℕ :=
  5 + idx.zFwd.size + idx.zRev.size + idx.breakL.size + idx.breakR.size

/-- `O(1)` check whether offset `k ∈ [0, a + b - m]` is an occurrence of `P` in
`P.take a ++ P.drop (m - b)`. -/
@[expose] def checkOcc {α : Type u} (idx : PrefixSuffixIndex α) (a b k : ℕ) : Bool :=
  let m := idx.len
  decide (a + b ≥ m ∧ k ≤ a + b - m ∧
    a ≤ k + idx.zFwd.getD k 0 ∧
    b ≤ (a + b - m - k) + idx.zRev.getD (a + b - m - k) 0)

end PrefixSuffixIndex

/-- Preprocess pattern `P` in `O(m)` RAM steps and `O(m)` words of space for `O(1)`
prefix-suffix queries. -/
def buildPrefixSuffix {α : Type u} [DecidableEq α] (P : List α) :
    CostM (PrefixSuffixIndex α) :=
  let m := P.length
  let h := (m + 1) / 2
  let arrFwd := P.toArray
  let arrRev := P.reverse.toArray
  (CostM.charge (m + 1) arrFwd).bind fun af =>
  (CostM.charge (m + 1) arrRev).bind fun ar =>
  (zArrayCost af).bind fun zf =>
  (zArrayCost ar).bind fun zr =>
  (if m = 0 then CostM.charge 1 0 else findHalfPeriodLoop zf h (m - h) 1).bind fun dL =>
  (if m = 0 then CostM.charge 1 0 else findHalfPeriodLoop zr h (m - h) 1).bind fun dR =>
  (if dL = 0 then CostM.charge 1 #[] else buildPeriodBreak af dL).bind fun bL =>
  (if dR = 0 then CostM.charge 1 #[] else buildPeriodBreak ar dR).bind fun bR =>
  let runL := if dL = 0 then m else dL + zf.getD dL 0
  let runR := if dR = 0 then m else dR + zr.getD dR 0
  CostM.charge 4 ⟨m, zf, zr, dL, runL, bL, dR, runR, bR⟩

/-- Update `(min, secondMin, max)` with an arithmetic progression `ap` known to be a subset of the
target set, in `O(1)` operations. -/
private def accumAP (acc : Option (ℕ × Option ℕ × ℕ)) (ap : ArithProg) :
    Option (ℕ × Option ℕ × ℕ) :=
  if ap.count = 0 then acc
  else
    let lo := ap.start
    let hi := ap.start + (ap.count - 1) * ap.step
    let lo2 : Option ℕ := if 1 < ap.count then some (ap.start + ap.step) else none
    match acc with
    | none => some (lo, lo2, hi)
    | some (cmin, csec, cmax) =>
      let nmin := min cmin lo
      let nmax := max cmax hi
      let upd (cur : Option ℕ) (x : ℕ) : Option ℕ :=
        if nmin < x then
          match cur with
          | none => some x
          | some y => some (min x y)
        else cur
      let s1 := upd none cmin
      let s2 := match csec with | none => s1 | some y => upd s1 y
      let s3 := upd s2 cmax
      let s4 := upd s3 lo
      let s5 := match lo2 with | none => s4 | some y => upd s4 y
      let s6 := upd s5 hi
      some (nmin, s6, nmax)

/-- Reconstruct a single `ArithProg` from `(min, secondMin, max)` in `O(1)` operations. -/
private def apOfMinSecMax : Option (ℕ × Option ℕ × ℕ) → ArithProg
  | none => ArithProg.empty
  | some (lo, sec, hi) =>
    match sec with
    | none => ArithProg.singleton lo
    | some s =>
      if lo < s ∧ s ≤ hi then
        let step := s - lo
        ⟨lo, step, (hi - lo) / step + 1⟩
      else
        ArithProg.singleton lo

/-- Left-heavy `k = 0` candidate singleton (in `O(1)` steps). -/
private def leftAP0 {α : Type u} (idx : PrefixSuffixIndex α) (a b : ℕ) : ArithProg :=
  if a ≥ (idx.len + 1) / 2 ∧ idx.checkOcc a b 0 = true then
    ArithProg.singleton 0
  else ArithProg.empty

/-- Left-heavy `k > 0` candidate progression/singleton (in `O(1)` steps). -/
private def leftAP1 {α : Type u} (idx : PrefixSuffixIndex α) (a b : ℕ) : ArithProg :=
  let m := idx.len
  let h := (m + 1) / 2
  let c := a + b - m
  if a ≥ h ∧ 0 < idx.dL ∧ a ≤ idx.runL then
    let rMax := min ((idx.runL - h) / idx.dL) (min c (a - h) / idx.dL)
    if 1 ≤ rMax then
      if idx.runL = m then
        if idx.checkOcc a b idx.dL = true then ⟨idx.dL, idx.dL, rMax⟩ else ArithProg.empty
      else
        let jBreak := idx.breakL.getD (m - b) m
        let base := m - b + (idx.runL - a)
        if base ≤ jBreak then
          let kCand := jBreak - base
          if kCand ≤ rMax * idx.dL ∧ kCand % idx.dL = 0 ∧ 0 < kCand ∧
              idx.checkOcc a b kCand = true then
            ArithProg.singleton kCand
          else ArithProg.empty
        else ArithProg.empty
    else ArithProg.empty
  else ArithProg.empty

/-- Symmetric right-heavy `k = c` candidate singleton (in `O(1)` steps). -/
private def rightAP0 {α : Type u} (idx : PrefixSuffixIndex α) (a b : ℕ) : ArithProg :=
  let c := a + b - idx.len
  if b ≥ (idx.len + 1) / 2 ∧ idx.checkOcc a b c = true then
    ArithProg.singleton c
  else ArithProg.empty

/-- Symmetric right-heavy `k < c` candidate progression/singleton (in `O(1)` steps). -/
private def rightAP1 {α : Type u} (idx : PrefixSuffixIndex α) (a b : ℕ) : ArithProg :=
  let m := idx.len
  let h := (m + 1) / 2
  let c := a + b - m
  if b ≥ h ∧ 0 < idx.dR ∧ b ≤ idx.runR then
    let rMax := min ((idx.runR - h) / idx.dR) (min c (b - h) / idx.dR)
    if 1 ≤ rMax then
      if idx.runR = m then
        if idx.checkOcc a b (c - idx.dR) = true then
          ⟨c - rMax * idx.dR, idx.dR, rMax⟩
        else ArithProg.empty
      else
        let jBreak := idx.breakR.getD (m - a) m
        let base := m - a + (idx.runR - b)
        if base ≤ jBreak then
          let k' := jBreak - base
          if k' ≤ rMax * idx.dR ∧ k' % idx.dR = 0 ∧ 0 < k' ∧
              idx.checkOcc a b (c - k') = true then
            ArithProg.singleton (c - k')
          else ArithProg.empty
        else ArithProg.empty
    else ArithProg.empty
  else ArithProg.empty

/-- Answer a prefix-suffix query for prefix length `a` and suffix length `b`
(i.e. all occurrences of `P` in `P.take a ++ P.drop (m - b)`) in `O(1)` worst-case RAM steps. -/
def queryPrefixSuffix {α : Type u} (idx : PrefixSuffixIndex α) (a b : ℕ) : CostM ArithProg :=
  if idx.len = 0 then
    CostM.charge 1 ⟨0, 1, a + b + 1⟩
  else if a + b < idx.len then
    CostM.charge 2 ArithProg.empty
  else
    let acc1 := accumAP none (leftAP0 idx a b)
    let acc2 := accumAP acc1 (leftAP1 idx a b)
    let acc3 := accumAP acc2 (rightAP0 idx a b)
    let acc4 := accumAP acc3 (rightAP1 idx a b)
    CostM.charge 40 (apOfMinSecMax acc4)

/-- Paper-indexed wrapper `PrefSuf(i, j)` for `0 ≤ i < m`, `0 ≤ j < m`, returning occurrences
of `P` in `P[0..i] · P[j..m)` in `O(1)` steps (Theorem 4, Section 2, line 175). -/
@[expose] def prefSufQuery {α : Type u} (idx : PrefixSuffixIndex α) (i j : ℕ) :
    CostM ArithProg :=
  queryPrefixSuffix idx (i + 1) (idx.len - j)

/-! ## Correctness of `accumAP` / `apOfMinSecMax` Reconstruction -/

private def AccSpec (S : ℕ → Prop) (acc : Option (ℕ × Option ℕ × ℕ)) : Prop :=
  match acc with
  | none => ∀ x, ¬ S x
  | some (lo, sec, hi) =>
    S lo ∧ S hi ∧ (∀ x, S x → lo ≤ x ∧ x ≤ hi) ∧
    match sec with
    | none => ∀ x, S x → x = lo
    | some s => S s ∧ lo < s ∧ ∀ x, S x → lo < x → s ≤ x

private theorem accumAP_spec {S₁ S₂ : ℕ → Prop} {acc : Option (ℕ × Option ℕ × ℕ)}
    {ap : ArithProg} (hstep : ap.count ≤ 1 ∨ 0 < ap.step)
    (h1 : AccSpec S₁ acc) (h2 : ∀ x, S₂ x ↔ x ∈ ap.toList) :
    AccSpec (fun x => S₁ x ∨ S₂ x) (accumAP acc ap) := by
  unfold accumAP
  by_cases hc0 : ap.count = 0
  · simp only [hc0, ↓reduceIte]
    have hS2 : ∀ x, ¬ S₂ x := fun x hx => by
      have := (h2 x).mp hx
      simp [ArithProg.toList_eq_nil_of_count_zero hc0] at this
    cases acc with
    | none =>
      intro x h
      rcases h with h | h
      · exact h1 x h
      · exact hS2 x h
    | some v =>
      rcases v with ⟨lo, sec, hi⟩
      obtain ⟨hlo, hhi, hbd, hsec⟩ := h1
      refine ⟨Or.inl hlo, Or.inl hhi, fun x hx => ?_, ?_⟩
      · rcases hx with hx | hx
        · exact hbd x hx
        · exact False.elim (hS2 x hx)
      · cases sec with
        | none =>
          intro x hx
          rcases hx with hx | hx
          · exact hsec x hx
          · exact False.elim (hS2 x hx)
        | some s =>
          obtain ⟨hs, hls, hmin⟩ := hsec
          refine ⟨Or.inl hs, hls, fun x hx hlt => ?_⟩
          rcases hx with hx | hx
          · exact hmin x hx hlt
          · exact False.elim (hS2 x hx)
  · simp only [hc0, ↓reduceIte]
    have hc_pos : 0 < ap.count := Nat.pos_of_ne_zero hc0
    have hlo_mem : S₂ ap.start :=
      (h2 _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨0, hc_pos, by simp⟩)
    have hhi_mem : S₂ (ap.start + (ap.count - 1) * ap.step) :=
      (h2 _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨ap.count - 1, by omega, rfl⟩)
    have hS2_bounds : ∀ x, S₂ x →
        ap.start ≤ x ∧ x ≤ ap.start + (ap.count - 1) * ap.step := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := (ArithProg.mem_toList_iff ap x).mp ((h2 x).mp hx)
      exact ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_right ap.step (by omega)) ap.start⟩
    have hS2_gt : ∀ x, S₂ x → ap.start < x → 1 < ap.count ∧ ap.start + ap.step ≤ x := by
      intro x hx hlt
      obtain ⟨k, hk, rfl⟩ := (ArithProg.mem_toList_iff ap x).mp ((h2 x).mp hx)
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp at hlt
        · omega
      have hmul : 1 * ap.step ≤ k * ap.step := Nat.mul_le_mul_right ap.step hk1
      exact ⟨by omega, by omega⟩
    cases acc with
    | none =>
      dsimp only
      refine ⟨Or.inr hlo_mem, Or.inr hhi_mem, fun x hx => ?_, ?_⟩
      · rcases hx with hx | hx
        · exact False.elim (h1 x hx)
        · exact hS2_bounds x hx
      · by_cases hc1 : 1 < ap.count
        · simp only [hc1, ↓reduceIte]
          have hs_pos : 0 < ap.step := hstep.resolve_left (by omega)
          have hsec_mem : S₂ (ap.start + ap.step) :=
            (h2 _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨1, hc1, by simp⟩)
          refine ⟨Or.inr hsec_mem, by omega, fun x hx hlt => ?_⟩
          rcases hx with hx | hx
          · exact False.elim (h1 x hx)
          · exact (hS2_gt x hx hlt).2
        · simp only [hc1, ↓reduceIte]
          intro x hx
          rcases hx with hx | hx
          · exact False.elim (h1 x hx)
          · obtain ⟨k, hk, rfl⟩ := (ArithProg.mem_toList_iff ap x).mp ((h2 x).mp hx)
            have hk0 : k = 0 := by omega
            simp [hk0]
    | some v =>
      rcases v with ⟨cmin, csec, cmax⟩
      obtain ⟨hcmin, hcmax, hcbd, hcsec⟩ := h1
      dsimp only
      set lo := ap.start
      set hi := ap.start + (ap.count - 1) * ap.step
      set lo2 : Option ℕ := if 1 < ap.count then some (ap.start + ap.step) else none
      set nmin := min cmin lo
      set nmax := max cmax hi
      have hnmin_mem : S₁ nmin ∨ S₂ nmin := by
        rcases le_total cmin lo with hle | hle
        · rw [show nmin = cmin from Nat.min_eq_left hle]; exact Or.inl hcmin
        · rw [show nmin = lo from Nat.min_eq_right hle]; exact Or.inr hlo_mem
      have hnmax_mem : S₁ nmax ∨ S₂ nmax := by
        rcases le_total cmax hi with hle | hle
        · rw [show nmax = hi from Nat.max_eq_right hle]; exact Or.inr hhi_mem
        · rw [show nmax = cmax from Nat.max_eq_left hle]; exact Or.inl hcmax
      have hnbd : ∀ x, S₁ x ∨ S₂ x → nmin ≤ x ∧ x ≤ nmax := by
        intro x hx
        rcases hx with hx | hx
        · obtain ⟨a1, a2⟩ := hcbd x hx
          exact ⟨le_trans (Nat.min_le_left _ _) a1, le_trans a2 (Nat.le_max_left _ _)⟩
        · obtain ⟨a1, a2⟩ := hS2_bounds x hx
          exact ⟨le_trans (Nat.min_le_right _ _) a1, le_trans a2 (Nat.le_max_right _ _)⟩
      let upd (cur : Option ℕ) (x : ℕ) : Option ℕ :=
        if nmin < x then match cur with | none => some x | some y => some (min x y) else cur
      have hupd_mem : ∀ cur x,
          (∀ y, cur = some y → (S₁ y ∨ S₂ y) ∧ nmin < y) →
          (S₁ x ∨ S₂ x) →
          ∀ y, upd cur x = some y → (S₁ y ∨ S₂ y) ∧ nmin < y := by
        intro cur x hcur hx y hy
        dsimp only [upd] at hy
        split_ifs at hy with hlt
        · cases cur with
          | none =>
            have hyx : y = x := (Option.some.inj hy).symm
            subst hyx; exact ⟨hx, hlt⟩
          | some z =>
            have hyz : y = min x z := (Option.some.inj hy).symm
            subst hyz
            obtain ⟨hzS, hzlt⟩ := hcur z rfl
            rcases le_total x z with hle | hle
            · rw [Nat.min_eq_left hle]; exact ⟨hx, hlt⟩
            · rw [Nat.min_eq_right hle]; exact ⟨hzS, hzlt⟩
        · exact hcur y hy
      have hupd_le : ∀ cur x,
          (∀ y, cur = some y → ∃ z, upd cur x = some z ∧ z ≤ y) ∧
          (nmin < x → ∃ z, upd cur x = some z ∧ z ≤ x) := by
        intro cur x
        dsimp only [upd]
        constructor
        · intro y hy
          split_ifs with hlt
          · rw [hy]; exact ⟨min x y, rfl, Nat.min_le_right x y⟩
          · exact ⟨y, hy, le_rfl⟩
        · intro hlt
          simp only [hlt, ↓reduceIte]
          cases cur with
          | none => exact ⟨x, rfl, le_rfl⟩
          | some y => exact ⟨min x y, rfl, Nat.min_le_left x y⟩
      set s1 := upd none cmin
      set s2 := match csec with | none => s1 | some y => upd s1 y
      set s3 := upd s2 cmax
      set s4 := upd s3 lo
      set s5 := match lo2 with | none => s4 | some y => upd s4 y
      set s6 := upd s5 hi
      have hs1_m : ∀ y, s1 = some y → (S₁ y ∨ S₂ y) ∧ nmin < y :=
        hupd_mem none cmin (fun _ h => by simp at h) (Or.inl hcmin)
      have hs2_m : ∀ y, s2 = some y → (S₁ y ∨ S₂ y) ∧ nmin < y := by
        cases hcsec_eq : csec with
        | none => simpa [s2, hcsec_eq] using hs1_m
        | some cs =>
          rw [hcsec_eq] at hcsec
          simpa [s2, hcsec_eq] using hupd_mem s1 cs hs1_m (Or.inl hcsec.1)
      have hs3_m : ∀ y, s3 = some y → (S₁ y ∨ S₂ y) ∧ nmin < y :=
        hupd_mem s2 cmax hs2_m (Or.inl hcmax)
      have hs4_m : ∀ y, s4 = some y → (S₁ y ∨ S₂ y) ∧ nmin < y :=
        hupd_mem s3 lo hs3_m (Or.inr hlo_mem)
      have hs5_m : ∀ y, s5 = some y → (S₁ y ∨ S₂ y) ∧ nmin < y := by
        cases hlo2_eq : lo2 with
        | none => simpa [s5, hlo2_eq] using hs4_m
        | some l2 =>
          have hl2_mem : S₂ l2 := by
            simp only [lo2] at hlo2_eq
            split_ifs at hlo2_eq with hc1
            · have : l2 = ap.start + ap.step := (Option.some.inj hlo2_eq).symm
              subst this
              exact (h2 _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨1, hc1, by simp⟩)
          simpa [s5, hlo2_eq] using hupd_mem s4 l2 hs4_m (Or.inr hl2_mem)
      have hs6_m : ∀ y, s6 = some y → (S₁ y ∨ S₂ y) ∧ nmin < y :=
        hupd_mem s5 hi hs5_m (Or.inr hhi_mem)
      have hlift56 : ∀ y, s5 = some y → ∃ z, s6 = some z ∧ z ≤ y := (hupd_le s5 hi).1
      have hlift45 : ∀ y, s4 = some y → ∃ z, s5 = some z ∧ z ≤ y := by
        cases hlo2_eq : lo2 with
        | none => intro y hy; exact ⟨y, by simpa [s5, hlo2_eq] using hy, le_rfl⟩
        | some l2 => intro y hy; simpa [s5, hlo2_eq] using (hupd_le s4 l2).1 y hy
      have hlift34 : ∀ y, s3 = some y → ∃ z, s4 = some z ∧ z ≤ y := (hupd_le s3 lo).1
      have hlift23 : ∀ y, s2 = some y → ∃ z, s3 = some z ∧ z ≤ y := (hupd_le s2 cmax).1
      have hlift12 : ∀ y, s1 = some y → ∃ z, s2 = some z ∧ z ≤ y := by
        cases hcsec_eq : csec with
        | none => intro y hy; exact ⟨y, by simpa [s2, hcsec_eq] using hy, le_rfl⟩
        | some cs => intro y hy; simpa [s2, hcsec_eq] using (hupd_le s1 cs).1 y hy
      have hcover : ∀ x, (S₁ x ∨ S₂ x) → nmin < x → ∃ z, s6 = some z ∧ z ≤ x := by
        intro x hx hlt
        rcases hx with hx1 | hx2
        · by_cases hxc : nmin < cmin
          · obtain ⟨z1, hz1, h1le⟩ := (hupd_le none cmin).2 hxc
            obtain ⟨z2, hz2, h2le⟩ := hlift12 z1 hz1
            obtain ⟨z3, hz3, h3le⟩ := hlift23 z2 hz2
            obtain ⟨z4, hz4, h4le⟩ := hlift34 z3 hz3
            obtain ⟨z5, hz5, h5le⟩ := hlift45 z4 hz4
            obtain ⟨z6, hz6, h6le⟩ := hlift56 z5 hz5
            have := (hcbd x hx1).1
            exact ⟨z6, hz6, by omega⟩
          · have hcm_eq : cmin = nmin := by omega
            cases hcsec_eq : csec with
            | none =>
              rw [hcsec_eq] at hcsec
              have := hcsec x hx1; omega
            | some cs =>
              rw [hcsec_eq] at hcsec
              have hcs_le : cs ≤ x := hcsec.2.2 x hx1 (by omega)
              obtain ⟨z2, hz2, h2le⟩ : ∃ z2, s2 = some z2 ∧ z2 ≤ cs := by
                simpa [s2, hcsec_eq] using (hupd_le s1 cs).2 (by omega)
              obtain ⟨z3, hz3, h3le⟩ := hlift23 z2 hz2
              obtain ⟨z4, hz4, h4le⟩ := hlift34 z3 hz3
              obtain ⟨z5, hz5, h5le⟩ := hlift45 z4 hz4
              obtain ⟨z6, hz6, h6le⟩ := hlift56 z5 hz5
              exact ⟨z6, hz6, by omega⟩
        · by_cases hxl : nmin < lo
          · obtain ⟨z4, hz4, h4le⟩ := (hupd_le s3 lo).2 hxl
            obtain ⟨z5, hz5, h5le⟩ := hlift45 z4 hz4
            obtain ⟨z6, hz6, h6le⟩ := hlift56 z5 hz5
            have := (hS2_bounds x hx2).1
            exact ⟨z6, hz6, by omega⟩
          · have hlo_eq : lo = nmin := by omega
            obtain ⟨hc1, hstep_le⟩ := hS2_gt x hx2 (by omega)
            have hs_pos : 0 < ap.step := hstep.resolve_left (by omega)
            have hlo2_eq : lo2 = some (ap.start + ap.step) := by simp [lo2, hc1]
            obtain ⟨z5, hz5, h5le⟩ : ∃ z5, s5 = some z5 ∧ z5 ≤ ap.start + ap.step := by
              simpa [s5, hlo2_eq] using (hupd_le s4 (ap.start + ap.step)).2 (by omega)
            obtain ⟨z6, hz6, h6le⟩ := hlift56 z5 hz5
            exact ⟨z6, hz6, by omega⟩
      refine ⟨hnmin_mem, hnmax_mem, hnbd, ?_⟩
      -- Prove the `match s6` invariant via a clean generalized auxiliary proof.
      have hgen : ∀ (s : Option ℕ),
          (∀ y, s = some y → (S₁ y ∨ S₂ y) ∧ nmin < y) →
          (∀ x, (S₁ x ∨ S₂ x) → nmin < x → ∃ z, s = some z ∧ z ≤ x) →
          match s with
          | none => ∀ x, (S₁ x ∨ S₂ x) → x = nmin
          | some z =>
              (S₁ z ∨ S₂ z) ∧ nmin < z ∧ ∀ x, (S₁ x ∨ S₂ x) → nmin < x → z ≤ x := by
        intro s hm hcov
        cases hs : s with
        | none =>
          intro x hx
          have hge := (hnbd x hx).1
          by_contra hne
          obtain ⟨z, hz, _⟩ := hcov x hx (by omega)
          rw [hs] at hz; simp at hz
        | some z =>
          obtain ⟨hzS, hzlt⟩ := hm z hs
          refine ⟨hzS, hzlt, fun x hx hlt => ?_⟩
          obtain ⟨z', hz', hle⟩ := hcov x hx hlt
          rw [hs] at hz'
          have : z' = z := (Option.some.inj hz').symm
          omega
      exact hgen s6 hs6_m hcover

private theorem apOfMinSecMax_spec {S : ℕ → Prop} {acc : Option (ℕ × Option ℕ × ℕ)}
    {ap : ArithProg} (hstep : ap.count ≤ 1 ∨ 0 < ap.step)
    (hS : ∀ x, S x ↔ x ∈ ap.toList) (hacc : AccSpec S acc) :
    ((apOfMinSecMax acc).count ≤ 1 ∨ 0 < (apOfMinSecMax acc).step) ∧
    ∀ x, x ∈ (apOfMinSecMax acc).toList ↔ S x := by
  cases acc with
  | none =>
    refine ⟨Or.inl (by simp [apOfMinSecMax]), fun x => ?_⟩
    simp only [apOfMinSecMax, ArithProg.toList_empty, List.not_mem_nil, false_iff]
    exact hacc x
  | some v =>
    rcases v with ⟨lo, sec, hi⟩
    obtain ⟨hlo, hhi, hbd, hsec⟩ := hacc
    cases sec with
    | none =>
      refine ⟨Or.inl (by simp [apOfMinSecMax]), fun x => ?_⟩
      simp only [apOfMinSecMax, ArithProg.singleton_start, ArithProg.singleton_step,
        ArithProg.singleton_count, ArithProg.mem_toList_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk0 : k = 0 := by omega
        simpa [hk0] using hlo
      · intro hx
        exact ⟨0, by omega, by simp [hsec x hx]⟩
    | some s =>
      obtain ⟨hs, hls, hsmin⟩ := hsec
      have hshi : s ≤ hi := (hbd s hs).2
      have hres_pos : 0 < (apOfMinSecMax (some (lo, some s, hi))).step := by
        unfold apOfMinSecMax
        dsimp only
        simp only [hls, hshi, and_self, ↓reduceIte]
        omega
      refine ⟨Or.inr hres_pos, ?_⟩
      obtain ⟨klo, hklo, hlo_eq⟩ := (ArithProg.mem_toList_iff ap lo).mp ((hS lo).mp hlo)
      obtain ⟨ks, hks, hs_eq⟩ := (ArithProg.mem_toList_iff ap s).mp ((hS s).mp hs)
      obtain ⟨khi, hkhi, hhi_eq⟩ := (ArithProg.mem_toList_iff ap hi).mp ((hS hi).mp hhi)
      have hc2 : 2 ≤ ap.count := by
        by_contra hle
        have h0s : klo = 0 ∧ ks = 0 := by omega
        rcases h0s with ⟨rfl, rfl⟩
        simp at hlo_eq hs_eq
        omega
      have hap_pos : 0 < ap.step := hstep.resolve_left (by omega)
      have h0_S : S ap.start :=
        (hS _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨0, by omega, by simp⟩)
      have hlo_start : lo = ap.start := Nat.le_antisymm (hbd ap.start h0_S).1 (by omega)
      have h1_S : S (ap.start + ap.step) :=
        (hS _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨1, by omega, by simp⟩)
      have hs_eq2 : s = ap.start + ap.step := by
        have hle1 : s ≤ ap.start + ap.step := hsmin _ h1_S (by omega)
        have hks_pos : 1 ≤ ks := by
          rcases ks with _ | ks
          · simp at hs_eq; omega
          · omega
        have hle2 : 1 * ap.step ≤ ks * ap.step := Nat.mul_le_mul_right ap.step hks_pos
        omega
      have hlast_S : S (ap.start + (ap.count - 1) * ap.step) :=
        (hS _).mpr ((ArithProg.mem_toList_iff ap _).mpr ⟨ap.count - 1, by omega, rfl⟩)
      have hhi_eq2 : hi = ap.start + (ap.count - 1) * ap.step := by
        have hle1 := (hbd _ hlast_S).2
        have hle2 : khi * ap.step ≤ (ap.count - 1) * ap.step :=
          Nat.mul_le_mul_right ap.step (by omega)
        omega
      have hstep_eq : s - lo = ap.step := by omega
      have hcnt_eq : (hi - lo) / (s - lo) + 1 = ap.count := by
        rw [hstep_eq, show hi - lo = (ap.count - 1) * ap.step by omega,
          Nat.mul_div_cancel _ hap_pos]
        omega
      intro x
      unfold apOfMinSecMax
      dsimp only
      simp only [hls, hshi, and_self, ↓reduceIte]
      rw [hcnt_eq, hstep_eq, hlo_start, hS]

/-! ## Left-Half and Right-Half Candidate Correctness -/

private theorem mul_pred_add_self {r d : ℕ} (hr : 1 ≤ r) :
    (r - 1) * d + d = r * d := by
  have h := Nat.add_mul (r - 1) 1 d
  rw [Nat.sub_add_cancel hr, Nat.one_mul] at h
  exact h.symm

/-- Helper locating the unique period-break position `jB = (m - b) + (runL - a) + k` in the
non-fully-periodic case of `leftHalfAPs_spec`. -/
private theorem period_break_eq_jStar {α : Type u}
    {P : List α} {a b k dL runL jB : ℕ}
    (hb : b ≤ P.length) (hab : P.length ≤ a + b)
    (hrun_lt : runL < P.length)
    (hk_le_a : k ≤ a) (hk_le_c : k ≤ a + b - P.length)
    (ha_le_run : a ≤ runL) (hdL_le_k : dL ≤ k)
    (hrun_minus : runL - a + k < b) (hrun_dL : dL ≤ runL)
    (hper_run : IsPeriod (P.take runL) dL)
    (hbreak_run : P[runL]'hrun_lt ≠ P[runL - dL]'(by omega))
    (hjB_eq : ∀ t, P.length - b + dL ≤ t → t < jB → ∀ htm : t < P.length,
      P[t]'htm = P[t - dL]'(by omega))
    (hjB_ne : ∀ hlt : jB < P.length, P.length - b + dL ≤ jB ∧
      P[jB]'hlt ≠ P[jB - dL]'(by omega))
    (hchar_eq : ∀ t (ht : t < P.length - (a - k)),
      P[P.length - b + t]'(by omega) = P[a - k + t]'(by omega)) :
    jB = P.length - b + (runL - a) + k := by
  set jStar := P.length - b + (runL - a) + k
  have hjStar_lt : jStar < P.length := by omega
  have hjStar_ge : P.length - b + dL ≤ jStar := by omega
  have hle1 : jB ≤ jStar := by
    by_contra hgt
    have heq := hjB_eq jStar hjStar_ge (by omega) hjStar_lt
    have hc1 := hchar_eq (runL - a + k) (by omega)
    have hc2 := hchar_eq (runL - a + k - dL) (by omega)
    have hc1' : P[jStar]'hjStar_lt = P[runL]'hrun_lt :=
      calc P[jStar]'hjStar_lt
        _ = P[P.length - b + (runL - a + k)]'(by omega) := by congr 1; omega
        _ = P[a - k + (runL - a + k)]'(by omega) := hc1
        _ = P[runL]'hrun_lt := by congr 1; omega
    have hc2' : P[jStar - dL]'(by omega) = P[runL - dL]'(by omega) :=
      calc P[jStar - dL]'(by omega)
        _ = P[P.length - b + (runL - a + k - dL)]'(by omega) := by congr 1; omega
        _ = P[a - k + (runL - a + k - dL)]'(by omega) := hc2
        _ = P[runL - dL]'(by omega) := by congr 1; omega
    exact hbreak_run (by rw [← hc1', ← hc2']; exact heq)
  have hle2 : jStar ≤ jB := by
    by_contra hlt
    have hjB_lt : jB < P.length := by omega
    obtain ⟨hjB_ge, hne⟩ := hjB_ne hjB_lt
    have hc1 := hchar_eq (jB - (P.length - b)) (by omega)
    have hc2 := hchar_eq (jB - dL - (P.length - b)) (by omega)
    have hc1' : P[jB]'hjB_lt = P[a - k + (jB - (P.length - b))]'(by omega) :=
      calc P[jB]'hjB_lt
        _ = P[P.length - b + (jB - (P.length - b))]'(by omega) := by congr 1; omega
        _ = P[a - k + (jB - (P.length - b))]'(by omega) := hc1
    have hc2' : P[jB - dL]'(by omega) = P[a - k + (jB - dL - (P.length - b))]'(by omega) :=
      calc P[jB - dL]'(by omega)
        _ = P[P.length - b + (jB - dL - (P.length - b))]'(by omega) := by congr 1; omega
        _ = P[a - k + (jB - dL - (P.length - b))]'(by omega) := hc2
    have hp := hper_run (a - k + (jB - dL - (P.length - b)))
      (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hrun_lt)]; omega)
    simp only [List.getElem_take] at hp
    have hp' : P[a - k + (jB - dL - (P.length - b))]'(by omega) =
        P[a - k + (jB - (P.length - b))]'(by omega) := by
      refine Eq.trans hp ?_; congr 1; omega
    exact hne (by rw [hc1', hc2']; exact hp'.symm)
  exact Nat.le_antisymm hle1 hle2

/-- Soundness and completeness of `leftAP0` and `leftAP1` on left-heavy occurrences (`k + h ≤ a`).
-/
private theorem leftHalfAPs_spec {α : Type u} [DecidableEq α]
    {P : List α} (hP : 0 < P.length) {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
    (hab : P.length ≤ a + b) :
    let idx := (buildPrefixSuffix P).val
    let h := (P.length + 1) / 2
    let ap0 := leftAP0 idx a b
    let ap1 := leftAP1 idx a b
    ((ap0.count ≤ 1 ∨ 0 < ap0.step) ∧ (ap1.count ≤ 1 ∨ 0 < ap1.step)) ∧
    (∀ k, k ∈ ap0.toList ∨ k ∈ ap1.toList →
      IsOccurrence P (P.take a ++ P.drop (P.length - b)) k) ∧
    (∀ k, IsOccurrence P (P.take a ++ P.drop (P.length - b)) k → k + h ≤ a →
      k ∈ ap0.toList ∨ k ∈ ap1.toList) := by
  set m := P.length
  set h := (m + 1) / 2
  set idx := (buildPrefixSuffix P).val
  have hm0 : m ≠ 0 := Nat.ne_of_gt hP
  have hlen : idx.len = m := by simp [idx, buildPrefixSuffix, m]
  have hzf_sz : idx.zFwd.size = m := by
    simpa [idx, buildPrefixSuffix, m] using zArrayCost_size P.toArray
  have hzr_sz : idx.zRev.size = m := by
    simpa [idx, buildPrefixSuffix, m] using zArrayCost_size P.reverse.toArray
  have hzf_get : ∀ k, idx.zFwd.getD k 0 = List.lcpLen P (P.drop k) := by
    intro k
    by_cases hk : k < m
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      simpa [idx, buildPrefixSuffix] using
        zArrayCost_getElem P.toArray k (by rw [zArrayCost_size]; simpa [m] using hk)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none,
        List.drop_eq_nil_of_le (by omega), List.lcpLen_nil_right]
  have hzr_get : ∀ k, idx.zRev.getD k 0 = List.lcpLen P.reverse (P.reverse.drop k) := by
    intro k
    by_cases hk : k < m
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      simpa [idx, buildPrefixSuffix] using
        zArrayCost_getElem P.reverse.toArray k
          (by rw [zArrayCost_size]; simpa [m] using hk)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none,
        List.drop_eq_nil_of_le (by simp; omega), List.lcpLen_nil_right]
  have hcheck_iff : ∀ k, idx.checkOcc a b k = true ↔
      IsOccurrence P (P.take a ++ P.drop (m - b)) k := by
    intro k
    simp only [PrefixSuffixIndex.checkOcc, hlen, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hk, hz1, hz2⟩
      rw [hzf_get k] at hz1
      rw [hzr_get (a + b - m - k)] at hz2
      exact (isOccurrence_prefixSuffix_iff_z ha hb hab hk).mpr ⟨hz1, hz2⟩
    · intro hocc
      have hk : k ≤ a + b - m := by
        have := hocc.1
        rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left ha] at this
        omega
      obtain ⟨hz1, hz2⟩ := (isOccurrence_prefixSuffix_iff_z ha hb hab hk).mp hocc
      rw [hzf_get k, hzr_get (a + b - m - k)]
      exact ⟨hab, hk, hz1, hz2⟩
  have hhalf := half_occ_structure hP
  dsimp only at hhalf
  have hdL_eq : idx.dL = (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val := by
    simp [idx, buildPrefixSuffix, hm0, m, h]
  have hrunL_eq : idx.runL =
      if idx.dL = 0 then m else idx.dL + (zArrayCost P.toArray).val.getD idx.dL 0 := by
    simp [idx, buildPrefixSuffix, hm0, m]
  have hstep_valid : ((leftAP0 idx a b).count ≤ 1 ∨ 0 < (leftAP0 idx a b).step) ∧
      ((leftAP1 idx a b).count ≤ 1 ∨ 0 < (leftAP1 idx a b).step) := by
    constructor
    · unfold leftAP0; split_ifs <;> exact Or.inl (by simp)
    · unfold leftAP1; dsimp only
      by_cases hc1 : a ≥ (idx.len + 1) / 2 ∧ 0 < idx.dL ∧ a ≤ idx.runL
      · simp only [hc1.1, hc1.2.1, hc1.2.2, and_self, ↓reduceIte]
        split_ifs
        · exact Or.inr hc1.2.1
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
      · simp only [hc1, ↓reduceIte]; exact Or.inl (by simp)
  refine ⟨hstep_valid, ?_, ?_⟩
  · -- Soundness
    intro k hk
    rcases hk with hk0 | hk1
    · unfold leftAP0 at hk0
      split_ifs at hk0 with h0
      · simp only [ArithProg.singleton_start, ArithProg.singleton_step,
          ArithProg.singleton_count, ArithProg.mem_toList_iff] at hk0
        obtain ⟨j, hj, rfl⟩ := hk0
        have hj0 : j = 0 := by omega
        simpa [hj0] using (hcheck_iff 0).mp h0.2
      · simp at hk0
    · unfold leftAP1 at hk1
      dsimp only at hk1
      by_cases hcond : a ≥ (idx.len + 1) / 2 ∧ 0 < idx.dL ∧ a ≤ idx.runL
      · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte] at hk1
        set rMax := min ((idx.runL - (idx.len + 1) / 2) / idx.dL)
          (min (a + b - idx.len) (a - (idx.len + 1) / 2) / idx.dL)
        by_cases hrMax : 1 ≤ rMax
        · simp only [hrMax, ↓reduceIte] at hk1
          by_cases hrun_m : idx.runL = idx.len
          · simp only [hrun_m, ↓reduceIte] at hk1
            by_cases hchk : idx.checkOcc a b idx.dL = true
            · simp only [hchk, ↓reduceIte, ArithProg.mem_toList_iff] at hk1
              obtain ⟨j, hj, rfl⟩ := hk1
              set r := j + 1
              have hr_eq : idx.dL + j * idx.dL = r * idx.dL := by
                simp [r, Nat.succ_mul, Nat.add_comm]
              rw [hr_eq]
              have hdL_pos' : 0 < (findHalfPeriodLoop (zArrayCost P.toArray).val h (m -
                h) 1).val := by
                rw [← hdL_eq]; exact hcond.2.1
              obtain ⟨hdL_le, _, _, hperP, _, hzl_eq⟩ := hhalf.2 hdL_pos'
              rw [← hdL_eq] at hdL_le
              rw [← hdL_eq, ← hrunL_eq] at hperP hzl_eq
              have hocc_dL : IsOccurrence P (P.take a ++ P.drop (m - b)) idx.dL :=
                (hcheck_iff _).mp hchk
              have hrmul_le : r * idx.dL ≤ min (a + b - m) (a - h) := by
                have h1 : r ≤ min (a + b - m) (a - h) / idx.dL := by
                  have h2 := Nat.le_trans (show r ≤ rMax by omega) (Nat.min_le_right _ _)
                  simpa [rMax, hlen, h] using h2
                exact (Nat.le_div_iff_mul_le hcond.2.1).mp h1
              have hrmul_run : r * idx.dL + h ≤ idx.runL := by
                have h1 : r ≤ (idx.runL - h) / idx.dL := by
                  have h2 := Nat.le_trans (show r ≤ rMax by omega) (Nat.min_le_left _ _)
                  simpa [rMax, hlen, h] using h2
                have hmul := (Nat.le_div_iff_mul_le hcond.2.1).mp h1
                omega
              have hk_le_c : r * idx.dL ≤ a + b - m := le_trans hrmul_le (Nat.min_le_left _ _)
              have hper_full : IsPeriod P idx.dL := by
                simpa [hrun_m, hlen, m, List.take_length] using hperP
              have hz1 : a ≤ r * idx.dL + List.lcpLen P (P.drop (r * idx.dL)) := by
                have := hzl_eq (r * idx.dL) (Nat.mul_pos (by omega) hcond.2.1)
                  ⟨r, Nat.mul_comm _ _⟩ hrmul_run
                omega
              have hocc_dL_ext := (isOccurrence_iff_extract).mp hocc_dL
              have hdL_le_c : idx.dL ≤ a + b - m := by
                have : 1 * idx.dL ≤ r * idx.dL := Nat.mul_le_mul_right _ (by omega)
                omega
              have hsuf_dL : (P.drop (m - b)).take (m - (a - idx.dL)) = P.drop (a - idx.dL) := by
                have h1 := hocc_dL_ext.2
                have hdrop : (P.take a ++ P.drop (m - b)).drop idx.dL =
                    (P.take a).drop idx.dL ++ P.drop (m - b) :=
                  List.drop_append_of_le_length (by
                    rw [List.length_take, Nat.min_eq_left ha]; omega)
                rw [hdrop, List.take_append,
                  List.take_of_length_le (by
                    rw [List.length_drop, List.length_take, Nat.min_eq_left ha]; omega),
                  List.length_drop, List.length_take, Nat.min_eq_left ha] at h1
                have h2 := congrArg (List.drop (a - idx.dL)) h1
                rw [List.drop_append_of_le_length (by
                    rw [List.length_drop, List.length_take, Nat.min_eq_left ha]),
                  List.drop_of_length_le (by
                    rw [List.length_drop, List.length_take, Nat.min_eq_left ha]),
                  List.nil_append] at h2
                exact h2
              have hfirst_dL : ∀ t (ht : t < idx.dL),
                  P[m - b + t]'(by omega) = P[a - idx.dL + t]'(by omega) := by
                intro t ht
                have ht_lt : t < m - (a - idx.dL) := by omega
                have := congrArg (fun l => l[t]?) hsuf_dL
                simp only [List.getElem?_take_of_lt ht_lt, List.getElem?_drop,
                  List.getElem?_eq_getElem (show m - b + t < m by omega),
                  List.getElem?_eq_getElem (show a - idx.dL + t < m by omega)] at this
                exact Option.some.inj this
              have hsuf_r : (P.drop (m - b)).take (m - (a - r * idx.dL)) =
                P.drop (a - r * idx.dL) := by
                apply List.ext_getElem
                · rw [List.length_take, List.length_drop, List.length_drop]; omega
                · intro t ht1 ht2
                  rw [List.length_drop] at ht2
                  rw [List.getElem_take, List.getElem_drop, List.getElem_drop]
                  set q := t / idx.dL
                  set rem := t % idx.dL
                  have hrem : rem < idx.dL := Nat.mod_lt t hcond.2.1
                  have hqt : q * idx.dL + rem = t := by
                    rw [Nat.mul_comm]; exact Nat.div_add_mod t idx.dL
                  have hpred : (r - 1) * idx.dL + idx.dL = r * idx.dL :=
                    mul_pred_add_self (by omega)
                  have h1 := isPeriod_mul hper_full q (m - b + rem) (by omega)
                  have h3 := isPeriod_mul hper_full (r - 1) (a - r * idx.dL + rem) (by omega)
                  have h4 := isPeriod_mul hper_full q (a - r * idx.dL + rem) (by omega)
                  have e1 : m - b + rem + q * idx.dL = m - b + t := by omega
                  have e2 : a - r * idx.dL + rem + (r - 1) * idx.dL = a - idx.dL + rem := by omega
                  have e3 : a - r * idx.dL + rem + q * idx.dL = a - r * idx.dL + t := by omega
                  calc P[m - b + t]'(by omega)
                      = P[m - b + rem + q * idx.dL]'(by omega) := by congr 1; exact e1.symm
                    _ = P[m - b + rem]'(by omega) := h1.symm
                    _ = P[a - idx.dL + rem]'(by omega) := hfirst_dL rem hrem
                    _ = P[a - r * idx.dL + rem + (r - 1) * idx.dL]'(by omega) := by
                          congr 1; exact e2.symm
                    _ = P[a - r * idx.dL + rem]'(by omega) := h3.symm
                    _ = P[a - r * idx.dL + rem + q * idx.dL]'(by omega) := h4
                    _ = P[a - r * idx.dL + t]'(by omega) := by congr 1
              have hpref_r : (P.take a).drop (r * idx.dL) = P.take (a - r * idx.dL) := by
                rw [List.drop_take]
                exact (List.le_lcpLen_iff.mp
                  (show a - r * idx.dL ≤ List.lcpLen P (P.drop (r * idx.dL)) by omega)).2.2.symm
              rw [isOccurrence_iff_extract, List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left ha]
              refine ⟨by omega, ?_⟩
              rw [List.drop_append_of_le_length (by
                  rw [List.length_take, Nat.min_eq_left ha]; omega),
                List.take_append,
                List.take_of_length_le (by
                  rw [List.length_drop, List.length_take, Nat.min_eq_left ha]; omega),
                List.length_drop, List.length_take, Nat.min_eq_left ha, hpref_r, hsuf_r,
                List.take_append_drop]
            · simp [hchk] at hk1
          · simp only [hrun_m, ↓reduceIte] at hk1
            by_cases hbase : idx.len - b + (idx.runL - a) ≤ idx.breakL.getD (idx.len - b) idx.len
            · simp only [hbase, ↓reduceIte] at hk1
              split_ifs at hk1 with hkcand
              · simp only [ArithProg.singleton_start, ArithProg.singleton_step,
                  ArithProg.singleton_count, ArithProg.mem_toList_iff] at hk1
                obtain ⟨j, hj, rfl⟩ := hk1
                have hj0 : j = 0 := by omega
                simpa [hj0] using (hcheck_iff _).mp hkcand.2.2.2
              · simp at hk1
            · simp only [hbase, ↓reduceIte, ArithProg.toList_empty, List.not_mem_nil] at hk1
        · simp [hrMax] at hk1
      · simp [hcond] at hk1
  · -- Completeness
    intro k hocc hkh
    have hk_le_c : k ≤ a + b - m := by
      have := hocc.1
      rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left ha] at this
      omega
    obtain ⟨hz1, hz2⟩ := (isOccurrence_prefixSuffix_iff_z ha hb hab hk_le_c).mp hocc
    by_cases hk0 : k = 0
    · subst hk0
      left
      unfold leftAP0
      have hchk0 : idx.checkOcc a b 0 = true := (hcheck_iff 0).mpr hocc
      have hah : a ≥ (idx.len + 1) / 2 := by rw [hlen]; omega
      simp [hah, hchk0]
    · right
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hhalf_k := hhalf.1 k (by omega) (by omega)
      rw [← hdL_eq, ← hrunL_eq] at hhalf_k
      have hdL_pos : 0 < idx.dL := by
        by_contra h0; exact hk0 (hhalf_k.1 (by omega))
      obtain ⟨hdvd, hk_run⟩ := hhalf_k.2 hdL_pos
      obtain ⟨hdL_le, hzdL, hrun_le, hper_run, hbreak_run0, hzl_eq⟩ :=
        hhalf.2 (by rwa [← hdL_eq])
      rw [← hdL_eq] at hdL_le hzdL
      rw [← hdL_eq, ← hrunL_eq] at hrun_le hper_run hzl_eq
      have hbreak_run : ∀ (hrun : idx.runL < m), P[idx.runL]'hrun ≠
        P[idx.runL - idx.dL]'(by omega) := by
        intro hrun
        have h1 : P[idx.runL]'hrun =
            P[if (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val = 0 then m
              else (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val +
                (zArrayCost P.toArray).val.getD
                  (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val 0]'(by
                rwa [← hdL_eq, ← hrunL_eq]) := by
          congr 1; rw [← hdL_eq, ← hrunL_eq]
        have h2 : P[idx.runL - idx.dL]'(by omega) =
            P[(if (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val = 0 then m
              else (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val +
                (zArrayCost P.toArray).val.getD
                  (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val 0) -
                (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val]'(by
                rw [← hdL_eq, ← hrunL_eq]; omega) := by
          congr 1; rw [← hdL_eq, ← hrunL_eq]
        rw [h1, h2]
        exact hbreak_run0 (by rwa [← hdL_eq, ← hrunL_eq])
      have ha_le_run : a ≤ idx.runL := by
        have := hzl_eq k hkpos hdvd hk_run; omega
      have hcond : a ≥ (idx.len + 1) / 2 ∧ 0 < idx.dL ∧ a ≤ idx.runL :=
        ⟨by rw [hlen]; omega, hdL_pos, ha_le_run⟩
      obtain ⟨r, hr⟩ := hdvd
      have hrpos : 1 ≤ r := by
        rcases r with _ | r
        · simp at hr; omega
        · omega
      have hkr : k = r * idx.dL := by rw [Nat.mul_comm]; exact hr
      have hr_le_rMax : r ≤ min ((idx.runL - (idx.len + 1) / 2) / idx.dL)
          (min (a + b - idx.len) (a - (idx.len + 1) / 2) / idx.dL) := by
        rw [hlen, le_min_iff, Nat.le_div_iff_mul_le hdL_pos, Nat.le_div_iff_mul_le hdL_pos]
        exact ⟨by omega, by omega⟩
      unfold leftAP1
      dsimp only
      simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte,
        show 1 ≤ min ((idx.runL - (idx.len + 1) / 2) / idx.dL)
          (min (a + b - idx.len) (a - (idx.len + 1) / 2) / idx.dL) by omega]
      by_cases hrun_m : idx.runL = idx.len
      · simp only [hrun_m, ↓reduceIte]
        have hper_full : IsPeriod P idx.dL := by
          simpa [hrun_m, hlen, m, List.take_length] using hper_run
        have hdL_le_c : idx.dL ≤ a + b - m := by
          have : 1 * idx.dL ≤ r * idx.dL := Nat.mul_le_mul_right _ hrpos
          omega
        have hdL_occ : IsOccurrence P (P.take a ++ P.drop (m - b)) idx.dL := by
          have hocc_ext := (isOccurrence_iff_extract).mp hocc
          have hdrop : (P.take a ++ P.drop (m - b)).drop k = (P.take a).drop k ++ P.drop (m - b) :=
            List.drop_append_of_le_length (by rw [List.length_take, Nat.min_eq_left ha]; omega)
          have h1 := hocc_ext.2
          rw [hdrop, List.take_append,
            List.take_of_length_le (by
              rw [List.length_drop, List.length_take, Nat.min_eq_left ha]; omega),
            List.length_drop, List.length_take, Nat.min_eq_left ha] at h1
          have hsuf_k : (P.drop (m - b)).take (m - (a - k)) = P.drop (a - k) := by
            have h2 := congrArg (List.drop (a - k)) h1
            rw [List.drop_append_of_le_length (by
                rw [List.length_drop, List.length_take, Nat.min_eq_left ha]),
              List.drop_of_length_le (by
                rw [List.length_drop, List.length_take, Nat.min_eq_left ha]),
              List.nil_append] at h2
            exact h2
          have hpref_dL : (P.take a).drop idx.dL = P.take (a - idx.dL) := by
            rw [List.drop_take]
            have hle : a - idx.dL ≤ List.lcpLen P (P.drop idx.dL) := by
              have := hzl_eq idx.dL hdL_pos (dvd_refl _) (by omega); omega
            exact (List.le_lcpLen_iff.mp hle).2.2.symm
          have hsuf_dL : (P.drop (m - b)).take (m - (a - idx.dL)) = P.drop (a - idx.dL) := by
            apply List.ext_getElem
            · rw [List.length_take, List.length_drop, List.length_drop]; omega
            · intro t ht1 ht2
              rw [List.length_drop] at ht2
              rw [List.getElem_take, List.getElem_drop, List.getElem_drop]
              have hpred := mul_pred_add_self (d := idx.dL) hrpos
              have ht_lt_k : t < m - (a - k) := by omega
              have hfrom_k : P[m - b + t]'(by omega) = P[a - k + t]'(by omega) := by
                have := congrArg (fun l => l[t]?) hsuf_k
                simp only [List.getElem?_take_of_lt ht_lt_k, List.getElem?_drop,
                  List.getElem?_eq_getElem (show m - b + t < m by omega),
                  List.getElem?_eq_getElem (show a - k + t < m by omega)] at this
                exact Option.some.inj this
              have hpm := isPeriod_mul hper_full (r - 1) (a - k + t) (by omega)
              have heq : a - k + t + (r - 1) * idx.dL = a - idx.dL + t := by omega
              rw [hfrom_k, hpm]
              congr 1
          rw [isOccurrence_iff_extract, List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left ha]
          refine ⟨by omega, ?_⟩
          rw [List.drop_append_of_le_length (by rw [List.length_take, Nat.min_eq_left ha]; omega),
            List.take_append,
            List.take_of_length_le (by
              rw [List.length_drop, List.length_take, Nat.min_eq_left ha]; omega),
            List.length_drop, List.length_take, Nat.min_eq_left ha, hpref_dL, hsuf_dL,
            List.take_append_drop]
        have hchk_dL : idx.checkOcc a b idx.dL = true := (hcheck_iff idx.dL).mpr hdL_occ
        simp only [hchk_dL, ↓reduceIte, ArithProg.mem_toList_iff]
        rw [hrun_m] at hr_le_rMax
        refine ⟨r - 1, ?_, ?_⟩
        · omega
        · have hpred := mul_pred_add_self (d := idx.dL) hrpos
          omega
      · simp only [hrun_m, ↓reduceIte]
        have hrun_lt : idx.runL < m := by omega
        have hbL_spec := buildPeriodBreak_spec P.toArray idx.dL
        have hbL_eq : idx.breakL = (buildPeriodBreak P.toArray idx.dL).val := by
          have hd0 : (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val ≠ 0 := by
            rw [← hdL_eq]; omega
          simp only [idx, buildPrefixSuffix, CostM.val_bind, CostM.val_charge]
          simp only [show P.length ≠ 0 from hm0, ↓reduceIte]
          change (if (findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val = 0 then
            CostM.charge 1 #[] else buildPeriodBreak P.toArray _).val = _
          simp only [hd0, ↓reduceIte]
        set jB := idx.breakL.getD (idx.len - b) idx.len
        have hjB_eq_getD : jB = (buildPeriodBreak P.toArray idx.dL).val.getD (m - b) P.length := by
          simp [jB, hbL_eq, hlen, m]
        obtain ⟨hjB1, hjB2, hjB_eq, hjB_ne0⟩ := hbL_spec.2.2 (m - b) (by simp [m])
        simp only [List.size_toArray] at hjB1 hjB2 hjB_eq hjB_ne0
        rw [← hjB_eq_getD] at hjB1 hjB2 hjB_eq
        have hjB_ne : ∀ (hb : jB < P.length), m - b + idx.dL ≤ jB ∧
            P.toArray[jB]'(by simpa using hb) ≠ P.toArray[jB - idx.dL]'(by simp; omega) := by
          intro hb
          have h := hjB_ne0 (by rwa [← hjB_eq_getD])
          refine ⟨by rw [hjB_eq_getD]; exact h.1, ?_⟩
          have e1 : P.toArray[jB]'(by simpa using hb) =
              P.toArray[(buildPeriodBreak P.toArray idx.dL).val.getD (m - b) P.length]'(by
                rw [← hjB_eq_getD]; simpa using hb) := by congr 1
          have e2 : P.toArray[jB - idx.dL]'(by simp; omega) =
              P.toArray[(buildPeriodBreak P.toArray idx.dL).val.getD (m - b) P.length - idx.dL]'(by
                rw [← hjB_eq_getD]; simp; omega) := by congr 1; rw [hjB_eq_getD]
          rw [e1, e2]
          exact h.2
        have hocc_ext := (isOccurrence_iff_extract).mp hocc
        have hdrop : (P.take a ++ P.drop (m - b)).drop k = (P.take a).drop k ++ P.drop (m - b) :=
          List.drop_append_of_le_length (by rw [List.length_take, Nat.min_eq_left ha]; omega)
        have h1 := hocc_ext.2
        rw [hdrop, List.take_append,
          List.take_of_length_le (by
            rw [List.length_drop, List.length_take, Nat.min_eq_left ha]; omega),
          List.length_drop, List.length_take, Nat.min_eq_left ha] at h1
        have hsuf_k : (P.drop (m - b)).take (m - (a - k)) = P.drop (a - k) := by
          have h2 := congrArg (List.drop (a - k)) h1
          rw [List.drop_append_of_le_length (by
              rw [List.length_drop, List.length_take, Nat.min_eq_left ha]),
            List.drop_of_length_le (by
              rw [List.length_drop, List.length_take, Nat.min_eq_left ha]),
            List.nil_append] at h2
          exact h2
        have hchar_eq : ∀ t (ht : t < m - (a - k)),
            P[m - b + t]'(by omega) = P[a - k + t]'(by omega) := by
          intro t ht
          have := congrArg (fun l => l[t]?) hsuf_k
          simp only [List.getElem?_take_of_lt ht, List.getElem?_drop,
            List.getElem?_eq_getElem (show m - b + t < m by omega),
            List.getElem?_eq_getElem (show a - k + t < m by omega)] at this
          exact Option.some.inj this
        have hjB_eq_jStar : jB = m - b + (idx.runL - a) + k := by
          have hdL_le_k : idx.dL ≤ k := by
            have : 1 * idx.dL ≤ r * idx.dL := Nat.mul_le_mul_right _ hrpos
            omega
          exact period_break_eq_jStar hb hab hrun_lt (by omega) hk_le_c ha_le_run hdL_le_k
            (by omega) (by omega) hper_run (hbreak_run hrun_lt)
            (fun t h1 h2 htm => by simpa only [List.getElem_toArray] using hjB_eq t h1 h2 htm)
            (fun hlt => by simpa only [List.getElem_toArray] using hjB_ne hlt)
            hchar_eq
        have hbase_le : idx.len - b + (idx.runL - a) ≤ jB := by rw [hlen, hjB_eq_jStar]; omega
        have hkCand_eq : jB - (idx.len - b + (idx.runL - a)) = k := by
          rw [hlen, hjB_eq_jStar]; omega
        have hk_mod : k % idx.dL = 0 := Nat.mod_eq_zero_of_dvd ⟨r, hr⟩
        have hk_le_rmax : k ≤ min ((idx.runL - (idx.len + 1) / 2) / idx.dL)
            (min (a + b - idx.len) (a - (idx.len + 1) / 2) / idx.dL) * idx.dL := by
          have := Nat.mul_le_mul_right idx.dL hr_le_rMax
          omega
        have hchk_k : idx.checkOcc a b k = true := (hcheck_iff k).mpr hocc
        simp only [hbase_le, ↓reduceIte, hkCand_eq, hk_le_rmax, hk_mod, hkpos, hchk_k, and_self,
          ArithProg.singleton_start, ArithProg.singleton_step, ArithProg.singleton_count,
          ArithProg.mem_toList_iff]
        exact ⟨0, by omega, by simp⟩

/-- Symmetric right-half lemma, proved by reflecting `leftHalfAPs_spec` onto `P.reverse`. -/
private theorem rightHalfAPs_spec {α : Type u} [DecidableEq α]
    {P : List α} (hP : 0 < P.length) {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
    (hab : P.length ≤ a + b) :
    let idx := (buildPrefixSuffix P).val
    let h := (P.length + 1) / 2
    let ap0 := rightAP0 idx a b
    let ap1 := rightAP1 idx a b
    ((ap0.count ≤ 1 ∨ 0 < ap0.step) ∧ (ap1.count ≤ 1 ∨ 0 < ap1.step)) ∧
    (∀ k, k ∈ ap0.toList ∨ k ∈ ap1.toList →
      IsOccurrence P (P.take a ++ P.drop (P.length - b)) k) ∧
    (∀ k, IsOccurrence P (P.take a ++ P.drop (P.length - b)) k →
      a + b - P.length - k + h ≤ b → k ∈ ap0.toList ∨ k ∈ ap1.toList) := by
  set m := P.length
  set h := (m + 1) / 2
  set c := a + b - m
  set idx := (buildPrefixSuffix P).val
  set idxR := (buildPrefixSuffix P.reverse).val
  have hL := leftHalfAPs_spec (P := P.reverse) (by simpa using hP)
    (a := b) (b := a) (by simpa using hb) (by simpa using ha) (by simpa [Nat.add_comm] using hab)
  have hrev_occ : ∀ k', k' ≤ c →
      (IsOccurrence P.reverse (P.reverse.take b ++ P.reverse.drop (m - a)) k' ↔
       IsOccurrence P (P.take a ++ P.drop (m - b)) (c - k')) := by
    intro k' hk'
    have hW_rev : (P.take a ++ P.drop (m - b)).reverse =
        P.reverse.take b ++ P.reverse.drop (m - a) := by
      rw [List.reverse_append, List.reverse_drop, List.reverse_take]
      have h1 : m - (m - b) = b := by omega
      rw [h1]
    rw [← hW_rev, isOccurrence_reverse_iff]
    have hlenW : (P.take a ++ P.drop (m - b)).length = a + b := by
      rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left ha]; omega
    rw [hlenW]
    have hsub : a + b - (k' + m) = c - k' := by omega
    rw [hsub]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hlenI : idx.len = m := by simp [idx, buildPrefixSuffix, m]
  have hlenR : idxR.len = m := by simp [idxR, buildPrefixSuffix, m]
  have hidx_dR : idx.dR = idxR.dL := by
    simp [idx, idxR, buildPrefixSuffix, List.length_reverse]
  have hidx_runR : idx.runR = idxR.runL := by
    simp [idx, idxR, buildPrefixSuffix, List.length_reverse]
  have hidx_bR : idx.breakR = idxR.breakL := by
    simp [idx, idxR, buildPrefixSuffix, List.length_reverse]
  have hidx_chk : ∀ k', k' ≤ c → idx.checkOcc a b (c - k') = idxR.checkOcc b a k' := by
    intro k' hk'
    have hzf : idx.zFwd = idxR.zRev := by
      simp [idx, idxR, buildPrefixSuffix, List.reverse_reverse]
    have hzr : idx.zRev = idxR.zFwd := by
      simp [idx, idxR, buildPrefixSuffix]
    simp only [PrefixSuffixIndex.checkOcc, hlenI, hlenR, hzf, hzr]
    have e1 : a + b - m - (c - k') = k' := by omega
    have e2 : b + a - m - k' = c - k' := by omega
    have e3 : (a + b ≥ m ∧ c - k' ≤ a + b - m ∧ a ≤ c - k' + idxR.zRev.getD (c - k') 0 ∧
        b ≤ k' + idxR.zFwd.getD k' 0) ↔
        (b + a ≥ m ∧ k' ≤ b + a - m ∧ b ≤ k' + idxR.zFwd.getD k' 0 ∧
        a ≤ c - k' + idxR.zRev.getD (c - k') 0) := by
      constructor <;> rintro ⟨x1, x2, x3, x4⟩ <;> exact ⟨by omega, by omega, x4, x3⟩
    rw [e1, e2]
    exact decide_eq_decide.mpr e3
  have hstep_valid : ((rightAP0 idx a b).count ≤ 1 ∨ 0 < (rightAP0 idx a b).step) ∧
      ((rightAP1 idx a b).count ≤ 1 ∨ 0 < (rightAP1 idx a b).step) := by
    constructor
    · unfold rightAP0; dsimp only
      split_ifs <;> exact Or.inl (by simp)
    · unfold rightAP1; dsimp only
      by_cases hc1 : b ≥ (idx.len + 1) / 2 ∧ 0 < idx.dR ∧ b ≤ idx.runR
      · simp only [hc1.1, hc1.2.1, hc1.2.2, and_self, ↓reduceIte]
        split_ifs
        · exact Or.inr hc1.2.1
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
      · simp only [hc1, ↓reduceIte]; exact Or.inl (by simp)
  have h1_iff : ∀ k, k ∈ (rightAP0 idx a b).toList ↔
      ∃ k' ≤ c, k = c - k' ∧ k' ∈ (leftAP0 idxR b a).toList := by
    intro k
    unfold rightAP0 leftAP0
    dsimp only
    rw [hlenI, hlenR]
    have hchk0 : idx.checkOcc a b c = idxR.checkOcc b a 0 := by
      simpa using hidx_chk 0 (Nat.zero_le c)
    rw [show a + b - m = c from rfl, hchk0]
    split_ifs with h0
    · simp only [ArithProg.singleton_start, ArithProg.singleton_step,
        ArithProg.singleton_count, ArithProg.mem_toList_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by omega
        exact ⟨0, Nat.zero_le c, by simp [hj0], 0, by omega, by simp⟩
      · rintro ⟨k', _, rfl, j, hj, rfl⟩
        have hj0 : j = 0 := by omega
        exact ⟨0, by omega, by simp [hj0]⟩
    · simp
  have h2_iff : ∀ k, k ∈ (rightAP1 idx a b).toList ↔
      ∃ k' ≤ c, k = c - k' ∧ k' ∈ (leftAP1 idxR b a).toList := by
    intro k
    unfold rightAP1 leftAP1
    dsimp only
    rw [hidx_dR, hidx_runR, hidx_bR, hlenI, hlenR,
      show a + b - m = c from rfl, show b + a - m = c by omega]
    by_cases hcond : b ≥ (m + 1) / 2 ∧ 0 < idxR.dL ∧ b ≤ idxR.runL
    · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
      set rMax := min ((idxR.runL - (m + 1) / 2) / idxR.dL)
        (min c (b - (m + 1) / 2) / idxR.dL)
      have hrMax_mul : rMax * idxR.dL ≤ c := by
        have : rMax ≤ min c (b - (m + 1) / 2) / idxR.dL := Nat.min_le_right _ _
        have := (Nat.le_div_iff_mul_le hcond.2.1).mp this
        exact le_trans this (Nat.min_le_left _ _)
      by_cases hr1 : 1 ≤ rMax
      · simp only [hr1, ↓reduceIte]
        by_cases hrm : idxR.runL = m
        · simp only [hrm, ↓reduceIte]
          have hdL_le_c : idxR.dL ≤ c := by
            have : 1 * idxR.dL ≤ rMax * idxR.dL := Nat.mul_le_mul_right _ hr1
            omega
          rw [hidx_chk idxR.dL hdL_le_c]
          split_ifs with hchk
          · simp only [ArithProg.mem_toList_iff]
            constructor
            · rintro ⟨j, hj, rfl⟩
              refine ⟨(rMax - j) * idxR.dL, ?_, ?_, rMax - 1 - j, by omega, ?_⟩
              · exact le_trans (Nat.mul_le_mul_right _ (by omega)) hrMax_mul
              · have hmul : (rMax - j) * idxR.dL + j * idxR.dL = rMax * idxR.dL := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                omega
              · have hmul := mul_pred_add_self (r := rMax - j) (d := idxR.dL) (by omega)
                rw [show rMax - j - 1 = rMax - 1 - j by omega] at hmul
                omega
            · rintro ⟨k', _, rfl, j, hj, rfl⟩
              refine ⟨rMax - 1 - j, by omega, ?_⟩
              have hmul1 : idxR.dL + j * idxR.dL = (j + 1) * idxR.dL := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have hmul2 : (j + 1) * idxR.dL + (rMax - 1 - j) * idxR.dL = rMax * idxR.dL := by
                rw [← Nat.add_mul, show j + 1 + (rMax - 1 - j) = rMax by omega]
              omega
          · simp
        · simp only [hrm, ↓reduceIte]
          set jBreak := idxR.breakL.getD (m - a) m
          set base := m - a + (idxR.runL - b)
          by_cases hbase : base ≤ jBreak
          · simp only [hbase, ↓reduceIte]
            set k' := jBreak - base
            by_cases hkle : k' ≤ rMax * idxR.dL
            · have hk'c : k' ≤ c := le_trans hkle hrMax_mul
              rw [hidx_chk k' hk'c]
              by_cases hcand : k' ≤ rMax * idxR.dL ∧ k' % idxR.dL = 0 ∧ 0 < k' ∧
                  idxR.checkOcc b a k' = true
              · simp only [hcand.1, hcand.2.1, hcand.2.2.1, hcand.2.2.2, and_self, ↓reduceIte,
                  ArithProg.singleton_start, ArithProg.singleton_step,
                  ArithProg.singleton_count, ArithProg.mem_toList_iff]
                constructor
                · rintro ⟨j, hj, rfl⟩
                  have hj0 : j = 0 := by omega
                  exact ⟨k', hk'c, by simp [hj0], 0, by omega, by simp⟩
                · rintro ⟨k'', _, rfl, j, hj, rfl⟩
                  have hj0 : j = 0 := by omega
                  exact ⟨0, by omega, by simp [hj0]⟩
              · simp only [hcand, ↓reduceIte, ArithProg.toList_empty, List.not_mem_nil,
                  and_false, exists_false]
            · simp [hkle]
          · simp [hbase]
      · simp [hr1]
    · simp [hcond]
  refine ⟨hstep_valid, ?_, ?_⟩
  · intro k hk
    rcases hk with hk0 | hk1
    · obtain ⟨k', hk', rfl, hm⟩ := (h1_iff k).mp hk0
      have hoccR := hL.2.1 k' (Or.inl hm)
      simp only [List.length_reverse] at hoccR
      exact (hrev_occ k' hk').mp hoccR
    · obtain ⟨k', hk', rfl, hm⟩ := (h2_iff k).mp hk1
      have hoccR := hL.2.1 k' (Or.inr hm)
      simp only [List.length_reverse] at hoccR
      exact (hrev_occ k' hk').mp hoccR
  · intro k hocc hkh
    have hk_le_c : k ≤ c := by
      have := hocc.1
      rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left ha] at this
      omega
    have hoccR : IsOccurrence P.reverse (P.reverse.take b ++ P.reverse.drop (m - a)) (c - k) :=
      (hrev_occ (c - k) (by omega)).mpr (by rwa [Nat.sub_sub_self hk_le_c])
    have hmemR := hL.2.2 (c - k) (by simpa [List.length_reverse] using hoccR)
      (by simpa [List.length_reverse] using hkh)
    rcases hmemR with hm0 | hm1
    · exact Or.inl ((h1_iff k).mpr ⟨c - k, by omega, (Nat.sub_sub_self hk_le_c).symm, hm0⟩)
    · exact Or.inr ((h2_iff k).mpr ⟨c - k, by omega, (Nat.sub_sub_self hk_le_c).symm, hm1⟩)

/-! ## Main Theorem 4 (`the:PSQ`): `O(m)` Preprocessing & Space, `O(1)` Query -/

/-- **Theorem 4 (`the:PSQ`, Section 2, lines 177–182 of `arXiv:2508.05124`)**:
For any pattern `P` of length `m` over any alphabet with decidable equality, `buildPrefixSuffix P`
constructs `PrefixSuffixIndex P` in `O(m)` RAM steps (`≤ 30 * m + 20`) and `O(m)` words of space
(`≤ 4 * m + 7`), supporting any prefix-suffix query `queryPrefixSuffix idx a b` in `O(1)`
worst-case steps (`≤ 40`), returning a single compact `ArithProg` listing all occurrences of `P`
in `P.take a ++ P.drop (m - b)`. -/
theorem the_PSQ {α : Type u} [DecidableEq α] (P : List α) :
    let prep := buildPrefixSuffix P
    prep.cost ≤ 30 * P.length + 20 ∧
    prep.val.wordSpace ≤ 4 * P.length + 7 ∧
    ∀ a b, a ≤ P.length → b ≤ P.length →
      let q := queryPrefixSuffix prep.val a b
      q.cost ≤ 40 ∧
      (q.val.count ≤ 1 ∨ 0 < q.val.step) ∧
      ReportsOccurrences P (P.take a ++ P.drop (P.length - b)) q.val.toList := by
  set m := P.length
  set h := (m + 1) / 2
  have hcost_prep : (buildPrefixSuffix P).cost ≤ 30 * m + 20 := by
    unfold buildPrefixSuffix
    dsimp only
    simp only [CostM.cost_bind, CostM.cost_charge, CostM.val_charge]
    have hzf := zArrayCost_cost_le P.toArray
    have hzr := zArrayCost_cost_le P.reverse.toArray
    simp only [List.size_toArray, List.length_reverse] at hzf hzr
    have hfL : (if m = 0 then CostM.charge 1 0
        else findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).cost ≤ 2 * m + 2 := by
      split_ifs with hm0
      · simp
      · have := (findHalfPeriodLoop_spec (zArrayCost P.toArray).val h (m - h) 1 (by omega)).1
        omega
    have hfR : (if m = 0 then CostM.charge 1 0
        else findHalfPeriodLoop (zArrayCost P.reverse.toArray).val h (m - h) 1).cost ≤
        2 * m + 2 := by
      split_ifs with hm0
      · simp
      · have := (findHalfPeriodLoop_spec (zArrayCost P.reverse.toArray).val h (m - h) 1
          (by omega)).1
        omega
    have hbL : ∀ dL,
        (if dL = 0 then CostM.charge 1 #[] else buildPeriodBreak P.toArray dL).cost ≤
        4 * m + 3 := by
      intro dL
      split_ifs
      · simp
      · simpa [m] using (buildPeriodBreak_spec P.toArray dL).2.1
    have hbR : ∀ dR, (if dR = 0 then CostM.charge 1 #[]
        else buildPeriodBreak P.reverse.toArray dR).cost ≤ 4 * m + 3 := by
      intro dR
      split_ifs
      · simp
      · simpa [m] using (buildPeriodBreak_spec P.reverse.toArray dR).2.1
    have h1 := hbL (if m = 0 then CostM.charge 1 0
        else findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val
    have h2 := hbR (if m = 0 then CostM.charge 1 0
        else findHalfPeriodLoop (zArrayCost P.reverse.toArray).val h (m - h) 1).val
    dsimp only [m, h] at hfL hfR h1 h2
    omega
  have hspace_prep : (buildPrefixSuffix P).val.wordSpace ≤ 4 * m + 7 := by
    unfold buildPrefixSuffix PrefixSuffixIndex.wordSpace
    dsimp only
    simp only [CostM.val_bind, CostM.val_charge]
    have hzf : (zArrayCost P.toArray).val.size = m := by simpa [m] using zArrayCost_size P.toArray
    have hzr : (zArrayCost P.reverse.toArray).val.size = m := by
      simpa [m] using zArrayCost_size P.reverse.toArray
    have hbL : ∀ dL,
        (if dL = 0 then CostM.charge 1 #[] else buildPeriodBreak P.toArray dL).val.size ≤
          m + 1 := by
      intro dL; split_ifs
      · simp
      · have := (buildPeriodBreak_spec P.toArray dL).1; simp at this; omega
    have hbR : ∀ dR, (if dR = 0 then CostM.charge 1 #[]
        else buildPeriodBreak P.reverse.toArray dR).val.size ≤ m + 1 := by
      intro dR; split_ifs
      · simp
      · have := (buildPeriodBreak_spec P.reverse.toArray dR).1; simp at this; omega
    have h1 := hbL (if m = 0 then CostM.charge 1 0
        else findHalfPeriodLoop (zArrayCost P.toArray).val h (m - h) 1).val
    have h2 := hbR (if m = 0 then CostM.charge 1 0
        else findHalfPeriodLoop (zArrayCost P.reverse.toArray).val h (m - h) 1).val
    dsimp only [m, h] at h1 h2
    omega
  refine ⟨hcost_prep, hspace_prep, fun a b ha hb => ?_⟩
  set idx := (buildPrefixSuffix P).val
  have hlen : idx.len = m := by simp [idx, buildPrefixSuffix, m]
  by_cases hm0 : m = 0
  · have hPnil : P = [] := List.eq_nil_of_length_eq_zero hm0
    subst hPnil
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    unfold queryPrefixSuffix
    simp only [hlen, m, List.length_nil, ↓reduceIte, CostM.cost_charge, CostM.val_charge]
    refine ⟨by omega, Or.inl (by simp), ?_⟩
    refine ⟨ArithProg.nodup_toList (Or.inl (by simp)), fun pos => ?_⟩
    simp [ArithProg.toList_eq_map_range, isOccurrence_iff]
  · have hPpos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hab : a + b < m
    · unfold queryPrefixSuffix
      simp only [hlen, hm0, ↓reduceIte, hab, CostM.cost_charge, CostM.val_charge]
      refine ⟨by omega, Or.inl (by simp), ?_⟩
      refine ⟨by simp, fun pos => ?_⟩
      simp only [ArithProg.toList_empty, List.not_mem_nil,
        false_iff, isOccurrence_iff, List.length_append, List.length_take, List.length_drop]
      intro ⟨hle, _⟩; omega
    · have hab_ge : m ≤ a + b := Nat.le_of_not_lt hab
      unfold queryPrefixSuffix
      simp only [hlen, hm0, ↓reduceIte, hab, CostM.cost_charge, CostM.val_charge]
      have hL := leftHalfAPs_spec hPpos ha hb hab_ge
      have hR := rightHalfAPs_spec hPpos ha hb hab_ge
      dsimp only at hL hR
      set W := P.take a ++ P.drop (m - b)
      have hWlen : W.length ≤ 2 * m := by
        simp only [W, List.length_append, List.length_take, List.length_drop]
        omega
      obtain ⟨apTrue, hap_step, hap_eq⟩ := occurrences_le_two_mul_isArithProg hPpos hWlen
      have hacc0 : AccSpec (fun _ => False) none := fun _ h => h
      have hacc1 := accumAP_spec hL.1.1 hacc0 (fun _ => Iff.rfl)
      have hacc2 := accumAP_spec hL.1.2 hacc1 (fun _ => Iff.rfl)
      have hacc3 := accumAP_spec hR.1.1 hacc2 (fun _ => Iff.rfl)
      have hacc4 := accumAP_spec hR.1.2 hacc3 (fun _ => Iff.rfl)
      have hunion_iff : ∀ k,
          ((((False ∨ k ∈ (leftAP0 idx a b).toList) ∨
              k ∈ (leftAP1 idx a b).toList) ∨
              k ∈ (rightAP0 idx a b).toList) ∨
              k ∈ (rightAP1 idx a b).toList) ↔ k ∈ apTrue.toList := by
        intro k
        rw [← hap_eq, mem_occList_iff]
        constructor
        · intro hx
          rcases hx with (((hfalse | hl1) | hl2) | hr1) | hr2
          · exact False.elim hfalse
          · exact hL.2.1 k (Or.inl hl1)
          · exact hL.2.1 k (Or.inr hl2)
          · exact hR.2.1 k (Or.inl hr1)
          · exact hR.2.1 k (Or.inr hr2)
        · intro hocc
          have hk_le : k ≤ a + b - m := by
            have := hocc.1
            rw [List.length_append, List.length_take, List.length_drop] at this
            omega
          by_cases hleft : k + h ≤ a
          · rcases hL.2.2 k hocc hleft with hl1 | hl2
            · exact Or.inl (Or.inl (Or.inl (Or.inr hl1)))
            · exact Or.inl (Or.inl (Or.inr hl2))
          · have hright : a + b - m - k + h ≤ b := by omega
            rcases hR.2.2 k hocc hright with hr1 | hr2
            · exact Or.inl (Or.inr hr1)
            · exact Or.inr hr2
      obtain ⟨hstep_out, hmem_out⟩ := apOfMinSecMax_spec hap_step hunion_iff hacc4
      refine ⟨by omega, hstep_out, ArithProg.nodup_toList hstep_out, fun pos => ?_⟩
      rw [hmem_out pos, hunion_iff pos, ← hap_eq, mem_occList_iff]

/-- Exact paper-indexed specialization `PrefSuf(i, j)` for `0 ≤ i < m`, `0 ≤ j < m`
(Theorem 4, Section 2, line 175 of `arXiv:2508.05124`). -/
theorem prefSufQuery_spec {α : Type u} [DecidableEq α] (P : List α) (i j : ℕ)
    (hi : i < P.length) (hj : j < P.length) :
    let prep := buildPrefixSuffix P
    let q := prefSufQuery prep.val i j
    q.cost ≤ 40 ∧
    (q.val.count ≤ 1 ∨ 0 < q.val.step) ∧
    ReportsOccurrences P (P.take (i + 1) ++ P.drop j) q.val.toList := by
  have h := (the_PSQ P).2.2 (i + 1) (P.length - j) (by omega) (by omega)
  have hsub : P.length - (P.length - j) = j := by omega
  have hlen : (buildPrefixSuffix P).val.len = P.length := by simp [buildPrefixSuffix]
  simpa [prefSufQuery, hlen, hsub] using h

end Papers.arxiv_2508_05124
