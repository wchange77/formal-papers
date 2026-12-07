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

public import Papers.arxiv_2508_05124.PrefixSuffix
public import Papers.arxiv_2508_05124.GeneralizedSuffix
public import CslibFrontier.DataStructure.StateTransition.Resource

/-!
# Theorem 2: Pattern Matching with Ephemeral Block Deletions (`the:pm-del`)

Deterministic `O((c + 1) * n)`-time and `O(n)`-space data structure for pattern matching with
ephemeral block deletions (Section 4 of `arXiv:2508.05124`), supporting:

1. `delete T[q..p]` for any `0 ≤ q ≤ p < |T|` in `O(1)` worst-case time;
2. `report` all `Occ` occurrences of `P` in `T' = T[0..q) ++ T[p+1..|T|)` in `O(1 + Occ)`
   worst-case time (disjoint union of Type 1 via `reportLe` on `SA(T)`, Type 5 via `LPref`/`LSuf`
   + `queryPrefixSuffix`, and Type 2 via `reportGe` on `SA(T)`);
3. `revert` to restore `T` in `O(1)` worst-case time.

Wired directly to `ephemeralBlockDelSpec` via `Cslib.DataStructure.StateTransitionImpl` and
`Cslib.DataStructure.Bound`.

## Main definitions

* `BlockDeletionIndex`, `buildBlockDeletionIndex`: deterministic linear-time/space preprocessor.
* `BlockDelState`, `blockDelExec`: concrete `StateTransitionImpl` over `ephemeralBlockDelSpec`.
* `reportBlockDeletion`: `O(1 + Occ)` worst-case reporter for original and block-deleted text.

## Main results

* `buildBlockDeletionIndex_spec`: `O((c + 1) * n)` preprocessing time and `O(n)` word space.
* `reportBlockDeletion_spec`: exact `ReportsOccurrences` and `≤ 70 * occCount P T' + 160` steps.
* `the_pm_del`: full Theorem 2 of `arXiv:2508.05124` (`StateTransitionImpl` + `Bound`).
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.DataStructure

/-! ## Finding the Suffix Array Interval of `P` in `SA(T)` (`O(n)` Deterministic Steps) -/

private def findPatIntervalLoop (sa lsuf : Array ℕ) (m r : ℕ)
    (cur : Option (ℕ × ℕ)) : CostM (Option (ℕ × ℕ)) :=
  if h : r < sa.size then
    let pos := sa[r]'h
    let cur' :=
      if lsuf.getD pos 0 = m then
        match cur with
        | none => some (r, r)
        | some (lo, _) => some (lo, r)
      else cur
    (findPatIntervalLoop sa lsuf m (r + 1) cur').bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 cur
termination_by sa.size - r

private def PatIntInv (sa : Array ℕ) (P T : List ℕ) (r : ℕ) : Option (ℕ × ℕ) → Prop
  | none => ∀ t < r, ¬IsOccurrence P T (sa.getD t 0)
  | some (lo, hi) =>
    lo ≤ hi ∧ hi < r ∧
    ∀ t < r, IsOccurrence P T (sa.getD t 0) ↔ lo ≤ t ∧ t ≤ hi

private theorem findPatIntervalLoop_spec (T P : Array ℕ) (sa lsuf : Array ℕ)
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlsuf : ∀ i < T.size,
      lsuf.getD i 0 = longestSuffixStartingAt P.toList (T.toList.drop i)) :
    ∀ r cur, r ≤ sa.size → PatIntInv sa P.toList T.toList r cur →
      let res := findPatIntervalLoop sa lsuf P.size r cur
      PatIntInv sa P.toList T.toList sa.size res.val ∧
      res.cost ≤ 3 * (sa.size - r) + 1 := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  have hsa_lt : ∀ t (ht : t < sa.size), sa.getD t 0 < T.size := by
    intro t ht
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
    have h := hsa.getElem_lt (r := t) (by simpa using ht)
    rw [Array.getElem_toList] at h
    exact h
  have hocc_pref : ∀ pos, pos < T.size →
      (IsOccurrence P.toList T.toList pos ↔ P.toList <+: T.toList.drop pos) := by
    intro pos hpos
    rw [isOccurrence_iff]
    refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
    have := hp.length_le
    rw [List.length_drop] at this
    simp only [Array.length_toList] at this ⊢
    omega
  have hocc_iff : ∀ t (ht : t < sa.size),
      lsuf.getD (sa.getD t 0) 0 = P.size ↔ IsOccurrence P.toList T.toList (sa.getD t 0) := by
    intro t ht
    rw [hlsuf (sa.getD t 0) (hsa_lt t ht), hocc_pref _ (hsa_lt t ht)]
    constructor
    · intro heq
      have h1 := drop_longestSuffixStartingAt_isPrefix P.toList (T.toList.drop (sa.getD t 0))
      rw [heq] at h1
      simpa using h1
    · intro hpref
      have hle := le_longestSuffixStartingAt (P := P.toList)
        (V := T.toList.drop (sa.getD t 0)) (k := P.size) (by simp) (by simpa using hpref)
      have hge := longestSuffixStartingAt_le_length P.toList (T.toList.drop (sa.getD t 0))
      simp only [Array.length_toList] at hge
      omega
  have hcontig : ∀ t₁ t₂ t₃ (h₁ : t₁ < sa.size) (h₂ : t₂ < sa.size)
      (h₃ : t₃ < sa.size),
      t₁ ≤ t₂ → t₂ ≤ t₃ →
      IsOccurrence P.toList T.toList (sa.getD t₁ 0) →
      IsOccurrence P.toList T.toList (sa.getD t₃ 0) →
      IsOccurrence P.toList T.toList (sa.getD t₂ 0) := by
    intro t₁ t₂ t₃ h₁ h₂ h₃ h12 h23 ho1 ho3
    rw [hocc_pref _ (hsa_lt t₁ h₁)] at ho1
    rw [hocc_pref _ (hsa_lt t₃ h₃)] at ho3
    rw [hocc_pref _ (hsa_lt t₂ h₂)]
    have hle1 : T.toList.drop (sa.getD t₁ 0) ≤ T.toList.drop (sa.getD t₂ 0) := by
      by_cases heq : t₁ = t₂
      · subst heq; exact le_rfl
      · have h1 := hsa.drop_lt_drop (r := t₁) (r' := t₂) (by omega) (by simpa using h₂)
        have e1 : sa.toList[t₁]'(by simpa using h₁) = sa.getD t₁ 0 := by
          rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem h₁, Option.getD_some]
        have e2 : sa.toList[t₂]'(by simpa using h₂) = sa.getD t₂ 0 := by
          rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem h₂, Option.getD_some]
        rw [e1, e2] at h1; exact le_of_lt h1
    have hle2 : T.toList.drop (sa.getD t₂ 0) ≤ T.toList.drop (sa.getD t₃ 0) := by
      by_cases heq : t₂ = t₃
      · subst heq; exact le_rfl
      · have h1 := hsa.drop_lt_drop (r := t₂) (r' := t₃) (by omega) (by simpa using h₃)
        have e2 : sa.toList[t₂]'(by simpa using h₂) = sa.getD t₂ 0 := by
          rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem h₂, Option.getD_some]
        have e3 : sa.toList[t₃]'(by simpa using h₃) = sa.getD t₃ 0 := by
          rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem h₃, Option.getD_some]
        rw [e2, e3] at h1; exact le_of_lt h1
    have h1l : P.toList.length ≤
        List.lcpLen (T.toList.drop (sa.getD t₁ 0)) (T.toList.drop (sa.getD t₃ 0)) := by
      rw [List.le_lcpLen_iff]
      rcases ho1 with ⟨r1, hr1⟩
      rcases ho3 with ⟨r3, hr3⟩
      refine ⟨by rw [← hr1, List.length_append]; omega,
        by rw [← hr3, List.length_append]; omega, ?_⟩
      rw [← hr1, ← hr3, List.take_left, List.take_left]
    have h2l := le_trans h1l (List.lcpLen_le_lcpLen_of_le_of_le_left hle1 hle2)
    obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp h2l
    rcases ho1 with ⟨r1, hr1⟩
    rw [← hr1, List.take_left] at htake
    exact ⟨(T.toList.drop (sa.getD t₂ 0)).drop P.toList.length, by
      conv_lhs => arg 1; rw [htake]
      exact List.take_append_drop _ _⟩
  intro r
  induction hrem : sa.size - r generalizing r with
  | zero =>
    intro cur hr hinv
    have heq : r = sa.size := by omega
    subst heq
    unfold findPatIntervalLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hinv, by omega⟩
  | succ rem ih =>
    intro cur hr
    have hrlt : r < sa.size := by omega
    set cur' :=
      if lsuf.getD (sa[r]'hrlt) 0 = P.size then
        match cur with
        | none => some (r, r)
        | some (lo, _) => some (lo, r)
      else cur
    intro hinv
    unfold findPatIntervalLoop
    simp only [hrlt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hgetr : sa.getD r 0 = sa[r]'hrlt := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hrlt, Option.getD_some]
    have hinv' : PatIntInv sa P.toList T.toList (r + 1) cur' := by
      by_cases hmatch : lsuf.getD (sa[r]'hrlt) 0 = P.size
      · have hocc_r : IsOccurrence P.toList T.toList (sa.getD r 0) :=
          (hocc_iff r hrlt).mp (by rwa [hgetr])
        cases cur with
        | none =>
          simp only [cur', hmatch, ↓reduceIte, PatIntInv]
          refine ⟨le_rfl, by omega, fun t ht => ?_⟩
          by_cases htr : t = r
          · subst htr; exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hocc_r⟩
          · have hno := hinv t (by omega)
            constructor
            · intro ho; exact absurd ho hno
            · intro h; omega
        | some p =>
          rcases p with ⟨lo, hi⟩
          simp only [cur', hmatch, ↓reduceIte, PatIntInv] at hinv ⊢
          obtain ⟨hlo_hi, hhi_r, hiff⟩ := hinv
          refine ⟨by omega, by omega, fun t ht => ?_⟩
          by_cases htr : t = r
          · subst htr; simp only [hocc_r, true_iff]; omega
          · have ht_lt : t < r := by omega
            constructor
            · intro ho
              have := (hiff t ht_lt).mp ho; omega
            · rintro ⟨h1, h2⟩
              exact hcontig lo t r (by omega) (by omega) hrlt h1 (by omega)
                ((hiff lo (by omega)).mpr ⟨le_rfl, hlo_hi⟩) hocc_r
      · have hno_r : ¬IsOccurrence P.toList T.toList (sa.getD r 0) := fun ho =>
          hmatch (by rw [← hgetr]; exact (hocc_iff r hrlt).mpr ho)
        cases cur with
        | none =>
          simp only [cur', hmatch, ↓reduceIte, PatIntInv]
          intro t ht
          by_cases htr : t = r
          · subst htr; exact hno_r
          · exact hinv t (by omega)
        | some p =>
          rcases p with ⟨lo, hi⟩
          simp only [cur', hmatch, ↓reduceIte, PatIntInv] at hinv ⊢
          obtain ⟨hlo_hi, hhi_r, hiff⟩ := hinv
          refine ⟨hlo_hi, by omega, fun t ht => ?_⟩
          by_cases htr : t = r
          · subst htr; exact ⟨fun ho => absurd ho hno_r, fun h => by omega⟩
          · exact hiff t (by omega)
    obtain ⟨h1, h2⟩ := ih (r + 1) (by omega) cur' (by omega) hinv'
    dsimp only [cur'] at h1 h2
    exact ⟨h1, by omega⟩

/-! ## Step-Counted List & AP Output Helpers (`O(1 + Occ)`) -/

/-- Map a list of SA ranks via `f` in `O(l.length)` steps. -/
def mapCost {α β : Type*} (f : α → β) : List α → CostM (List β)
  | [] => CostM.charge 1 []
  | a :: rest => (mapCost f rest).bind fun out => CostM.charge 2 (f a :: out)

theorem mapCost_spec {α β : Type*} (f : α → β) :
    ∀ l : List α, (mapCost f l).val = l.map f ∧ (mapCost f l).cost ≤ 2 * l.length + 1 := by
  intro l
  induction l with
  | nil => simp [mapCost]
  | cons a rest ih =>
    simp only [mapCost, CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
      List.map_cons, List.length_cons]
    exact ⟨by rw [ih.1], by omega⟩

/-- Append two lists `l₁ ++ l₂` in `O(l₁.length)` steps. -/
def appendCost {α : Type*} : List α → List α → CostM (List α)
  | [], l₂ => CostM.charge 1 l₂
  | a :: rest, l₂ => (appendCost rest l₂).bind fun out => CostM.charge 2 (a :: out)

theorem appendCost_spec {α : Type*} :
    ∀ (l₁ l₂ : List α), (appendCost l₁ l₂).val = l₁ ++ l₂ ∧
      (appendCost l₁ l₂).cost ≤ 2 * l₁.length + 1 := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; simp [appendCost]
  | cons a rest ih =>
    intro l₂
    simp only [appendCost, CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
      List.cons_append, List.length_cons]
    obtain ⟨hv, hc⟩ := ih l₂
    exact ⟨by rw [hv], by omega⟩

/-- Emit `[base + ap.start + k * ap.step | k < ap.count]` in `≤ 3 * ap.count + 1` steps. -/
def emitShiftedAP (base : ℕ) (ap : ArithProg) : CostM (List ℕ) :=
  go ap.count (base + ap.start) ap.step
where
  go (cnt cur step : ℕ) : CostM (List ℕ) :=
    match cnt with
    | 0 => CostM.charge 1 []
    | c + 1 => (go c (cur + step) step).bind fun out => CostM.charge 3 (cur :: out)

private theorem emitShiftedAP_go_spec :
    ∀ (cnt cur step : ℕ),
      (emitShiftedAP.go cnt cur step).val = (List.range cnt).map (fun k => cur + k * step) ∧
      (emitShiftedAP.go cnt cur step).cost ≤ 3 * cnt + 1 := by
  intro cnt
  induction cnt with
  | zero => intro cur step; simp [emitShiftedAP.go]
  | succ c ih =>
    intro cur step
    simp only [emitShiftedAP.go, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hv, hc⟩ := ih (cur + step) step
    refine ⟨?_, by omega⟩
    rw [hv, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
      omega

theorem emitShiftedAP_spec (base : ℕ) (ap : ArithProg) :
    (emitShiftedAP base ap).val = ap.toList.map (fun x => base + x) ∧
    (emitShiftedAP base ap).cost ≤ 3 * ap.count + 1 := by
  unfold emitShiftedAP
  rw [ArithProg.toList_eq_map_range]
  obtain ⟨hv, hc⟩ := emitShiftedAP_go_spec ap.count (base + ap.start) ap.step
  refine ⟨?_, hc⟩
  rw [hv, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  omega

/-- Emit `[sa[r] | r ∈ [lo, hi]]` in `≤ 3 * (hi + 1 - lo) + 1` steps. -/
def emitRangeSA (sa : Array ℕ) (lo hi : ℕ) : CostM (List ℕ) :=
  go (hi + 1 - lo) lo
where
  go (rem r : ℕ) : CostM (List ℕ) :=
    match rem with
    | 0 => CostM.charge 1 []
    | k + 1 => (go k (r + 1)).bind fun out => CostM.charge 3 (sa.getD r 0 :: out)

private theorem emitRangeSA_go_spec (sa : Array ℕ) :
    ∀ rem r,
      (emitRangeSA.go sa rem r).val = (List.range' r rem).map (fun t => sa.getD t 0) ∧
      (emitRangeSA.go sa rem r).cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero => intro r; simp [emitRangeSA.go]
  | succ k ih =>
    intro r
    simp only [emitRangeSA.go, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge, List.range'_succ, List.map_cons]
    obtain ⟨hv, hc⟩ := ih (r + 1)
    exact ⟨by rw [hv], by omega⟩

/-- Emit `[0, 1, ..., len]` in `≤ 3 * (len + 1) + 1` steps (for the empty-pattern edge case). -/
def emitRangeNat (n : ℕ) : CostM (List ℕ) :=
  go n 0
where
  go (rem cur : ℕ) : CostM (List ℕ) :=
    match rem with
    | 0 => CostM.charge 1 []
    | k + 1 => (go k (cur + 1)).bind fun out => CostM.charge 3 (cur :: out)

private theorem emitRangeNat_go_spec :
    ∀ rem cur,
      (emitRangeNat.go rem cur).val = List.range' cur rem ∧
      (emitRangeNat.go rem cur).cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero => intro cur; simp [emitRangeNat.go]
  | succ k ih =>
    intro cur
    simp only [emitRangeNat.go, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge, List.range'_succ]
    obtain ⟨hv, hc⟩ := ih (cur + 1)
    exact ⟨by rw [hv], by omega⟩

/-! ## `BlockDeletionIndex`: Data Structure & Linear-Time Preprocessing -/

/-- Deterministic `O(n)`-space data structure for Pattern Matching with Ephemeral Block Deletions
(Theorem 2 of `arXiv:2508.05124`). -/
@[ext] structure BlockDeletionIndex where
  /-- Preprocessed text `T`. -/
  text : Array ℕ
  /-- Preprocessed pattern `P`. -/
  pat : Array ℕ
  /-- `O(1)` prefix-suffix query index for `P` (Theorem 4). -/
  psq : PrefixSuffixIndex ℕ
  /-- `lpref[i] = longestPrefixEndingAt P T i` for `i < |T|`. -/
  lpref : Array ℕ
  /-- `lsuf[i] = longestSuffixStartingAt P T i` for `i < |T|`. -/
  lsuf : Array ℕ
  /-- Suffix array `SA(T)`. -/
  sa : Array ℕ
  /-- `O(1)` range minimum query index over `SA(T)` (for Type 1). -/
  rmq : RMQIndex
  /-- `O(1)` range maximum query index over `SA(T)` (for Type 2). -/
  rmaxq : RMaxQIndex
  /-- Contiguous SA interval `[lo, hi]` of all occurrences of `P` in `T` (if any). -/
  patInterval : Option (ℕ × ℕ)

/-- Word space of `BlockDeletionIndex`. -/
@[expose] def BlockDeletionIndex.wordSpace (idx : BlockDeletionIndex) : ℕ :=
  idx.text.size + idx.pat.size + idx.psq.wordSpace + idx.lpref.size + idx.lsuf.size +
  idx.sa.size + idx.rmq.wordSpace + idx.rmaxq.wordSpace + 8

/-- Validity invariant of a `BlockDeletionIndex` for `(T, P)`. -/
def BlockDeletionIndex.Valid (idx : BlockDeletionIndex) (T P : Array ℕ) : Prop :=
  idx.text = T ∧
  idx.pat = P ∧
  idx.psq = (buildPrefixSuffix P.toList).val ∧
  idx.lpref.size = T.size ∧
  (∀ i < T.size, idx.lpref.getD i 0 = longestPrefixEndingAt P.toList (T.toList.take (i + 1))) ∧
  idx.lsuf.size = T.size ∧
  (∀ i < T.size, idx.lsuf.getD i 0 = longestSuffixStartingAt P.toList (T.toList.drop i)) ∧
  IsSuffixArray T.toList idx.sa.toList ∧
  idx.sa.size = T.size ∧
  idx.rmq.Valid idx.sa ∧
  idx.rmaxq.Valid idx.sa ∧
  (0 < P.size → PatIntInv idx.sa P.toList T.toList T.size idx.patInterval)

/-- Public unpacking lemma for `BlockDeletionIndex.Valid` (for reuse in `SubstringEdit`). -/
theorem BlockDeletionIndex.Valid.unpack {idx : BlockDeletionIndex} {T P : Array ℕ}
    (h : idx.Valid T P) :
    idx.text = T ∧
    idx.pat = P ∧
    idx.psq = (buildPrefixSuffix P.toList).val ∧
    idx.lpref.size = T.size ∧
    (∀ i < T.size, idx.lpref.getD i 0 = longestPrefixEndingAt P.toList (T.toList.take (i + 1))) ∧
    idx.lsuf.size = T.size ∧
    (∀ i < T.size, idx.lsuf.getD i 0 = longestSuffixStartingAt P.toList (T.toList.drop i)) ∧
    IsSuffixArray T.toList idx.sa.toList ∧
    idx.sa.size = T.size ∧
    idx.rmq.Valid idx.sa ∧
    idx.rmaxq.Valid idx.sa ∧
    (0 < P.size →
      match idx.patInterval with
      | none => ∀ t < T.size, ¬IsOccurrence P.toList T.toList (idx.sa.getD t 0)
      | some (lo, hi) =>
        lo ≤ hi ∧ hi < T.size ∧
        ∀ t < T.size, IsOccurrence P.toList T.toList (idx.sa.getD t 0) ↔ lo ≤ t ∧ t ≤ hi) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun hpos => ?_⟩
  have hp := h12 hpos
  cases hpi : idx.patInterval with
  | none => rw [hpi] at hp; exact hp
  | some p => rcases p with ⟨lo, hi⟩; rw [hpi] at hp; exact hp

/-- Build a `BlockDeletionIndex` for `(T, P)` over `[0, (max n 2)^c)` in deterministic
`O((c + 1) * (|T| + |P|))` time and `O(|T| + |P|)` space. -/
def buildBlockDeletionIndex (T P : Array ℕ) (c : ℕ) : CostM BlockDeletionIndex :=
  (buildPrefixSuffix P.toList).bind fun psq =>
    (longestPrefixesAll T P c).bind fun lpref =>
      (longestSuffixesAll T P c).bind fun lsuf =>
        (buildSuffixArray T c).bind fun sa =>
          (buildRMQ sa).bind fun rmq =>
            (buildRMaxQ sa).bind fun rmaxq =>
              (findPatIntervalLoop sa lsuf P.size 0 none).bind fun patInt =>
                CostM.charge 8 ⟨T, P, psq, lpref, lsuf, sa, rmq, rmaxq, patInt⟩

/-- Exact specification of `buildBlockDeletionIndex`: deterministic `O((c + 1) * (|T| + |P|))`
preprocessing time and `O(|T| + |P|)` word space. -/
theorem buildBlockDeletionIndex_spec (T P : Array ℕ) (c : ℕ)
    (hT : ∀ i (hi : i < T.size), T[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1))
    (hP : ∀ i (hi : i < P.size), P[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1))
    (hT0 : ∀ i (hi : i < T.size), T[i]'hi < (max T.size 2) ^ c) :
    let res := buildBlockDeletionIndex T P c
    res.val.Valid T P ∧
    res.val.wordSpace ≤ 57 * T.size + 5 * P.size + 161 ∧
    res.cost ≤ (42 * c + 1571) * (T.size + P.size + 2) + 36 * c + 31309 := by
  unfold buildBlockDeletionIndex
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hpsq_cost, hpsq_sp, _⟩ := the_PSQ P.toList
  obtain ⟨hlp_sz, hlp_val, hlp_cost⟩ := longestPrefixesAll_spec T P c hT hP
  obtain ⟨hls_sz, hls_val, hls_cost⟩ := longestSuffixesAll_spec T P c hT hP
  set lsuf := (longestSuffixesAll T P c).val
  obtain ⟨hsa, _, hsa_sz, hsa_cost⟩ := buildSuffixArray_spec T c hT0
  set sa := (buildSuffixArray T c).val
  obtain ⟨hrmq_val, _, hrmq_sp, hrmq_cost⟩ := buildRMQ_spec sa
  obtain ⟨hrmax_val, _, hrmax_sp, hrmax_cost⟩ := buildRMaxQ_spec sa
  have hpat_inv : 0 < P.size →
      PatIntInv sa P.toList T.toList T.size (findPatIntervalLoop sa lsuf P.size 0 none).val := by
    intro _
    obtain ⟨h1, _⟩ := findPatIntervalLoop_spec T P sa lsuf hsa hls_val 0 none
      (Nat.zero_le _) (fun _ h => by omega)
    simpa [hsa_sz] using h1
  have hpat_cost : (findPatIntervalLoop sa lsuf P.size 0 none).cost ≤ 3 * T.size + 1 := by
    have hgen : ∀ r cur, r ≤ sa.size →
        (findPatIntervalLoop sa lsuf P.size r cur).cost ≤ 3 * (sa.size - r) + 1 := by
      intro r
      induction hrem : sa.size - r generalizing r with
      | zero =>
        intro cur hr
        have heq : r = sa.size := by omega
        subst heq; unfold findPatIntervalLoop
        simp only [lt_irrefl, ↓reduceDIte, CostM.cost_charge]; omega
      | succ rem ih =>
        intro cur hr
        have hrlt : r < sa.size := by omega
        unfold findPatIntervalLoop
        simp only [hrlt, ↓reduceDIte, CostM.cost_bind, CostM.cost_charge]
        have := ih (r + 1) (by omega)
          (if lsuf.getD (sa[r]'hrlt) 0 = P.size then
            match cur with
            | none => some (r, r)
            | some (lo, _) => some (lo, r)
          else cur) (by omega)
        omega
    simpa [hsa_sz] using hgen 0 none (Nat.zero_le _)
  rw [hsa_sz] at hrmq_sp hrmq_cost hrmax_sp hrmax_cost
  refine ⟨⟨rfl, rfl, rfl, hlp_sz, hlp_val, hls_sz, hls_val, hsa, hsa_sz,
    hrmq_val, hrmax_val, hpat_inv⟩, ?_, ?_⟩
  · unfold BlockDeletionIndex.wordSpace
    dsimp only
    simp only [Array.length_toList] at hpsq_sp
    omega
  · simp only [Array.length_toList] at hpsq_cost
    have hmul_sa : (14 * c + 347) * T.size ≤ (14 * c + 347) * (T.size + P.size + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul_sum : (42 * c + 1571) * (T.size + P.size + 2) =
        (14 * c + 395) * (T.size + P.size + 2) +
        (14 * c + 389) * (T.size + P.size + 2) +
        (14 * c + 347) * (T.size + P.size + 2) +
        440 * (T.size + P.size + 2) := by
      have hc : 42 * c + 1571 = (14 * c + 395) + (14 * c + 389) + (14 * c + 347) + 440 := by omega
      rw [hc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    change (buildPrefixSuffix P.toList).cost +
      ((longestPrefixesAll T P c).cost +
        ((longestSuffixesAll T P c).cost +
          ((buildSuffixArray T c).cost +
            ((buildRMQ sa).cost +
              ((buildRMaxQ sa).cost +
                ((findPatIntervalLoop sa lsuf P.size 0 none).cost + 8)))))) ≤ _
    omega

/-! ## `O(1 + Occ)` Worst-Case Reporting for Ephemeral Block Deletions -/

/-- Report all occurrences of `P` in the original text `T` in `O(1 + Occ)` worst-case steps. -/
def reportOriginal (idx : BlockDeletionIndex) : CostM (List ℕ) :=
  if idx.pat.size = 0 then
    emitRangeNat (idx.text.size + 1)
  else
    match idx.patInterval with
    | none => CostM.charge 2 []
    | some (lo, hi) => emitRangeSA idx.sa lo hi

/-- Report all occurrences of `P` in `T' = T[0..q) ++ T[p+1..|T|)` in `O(1 + Occ)` worst-case
steps by combining disjoint Type 1 (`RmQ`), Type 5 (`PrefSuf`), and Type 2 (`RMQ`) outputs. -/
def reportAfterDeletion (idx : BlockDeletionIndex) (q p : ℕ) : CostM (List ℕ) :=
  let m := idx.pat.size
  let n := idx.text.size
  let delLen := p + 1 - q
  if m = 0 then
    emitRangeNat (n - delLen + 1)
  else
    let t1M : CostM (List ℕ) :=
      if q ≥ m then
        match idx.patInterval with
        | none => CostM.charge 1 []
        | some (lo, hi) =>
          (reportLe idx.rmq lo hi (q - m)).bind fun ranks =>
            mapCost (fun r => idx.sa.getD r 0) ranks
      else CostM.charge 1 []
    let t2M : CostM (List ℕ) :=
      match idx.patInterval with
      | none => CostM.charge 1 []
      | some (lo, hi) =>
        (reportGe idx.rmaxq lo hi (p + 1)).bind fun ranks =>
          mapCost (fun r => idx.sa.getD r 0 - delLen) ranks
    let t5M : CostM (List ℕ) :=
      if 0 < q ∧ p + 1 < n then
        let a := idx.lpref.getD (q - 1) 0
        let b := idx.lsuf.getD (p + 1) 0
        if 1 ≤ a then
          (queryPrefixSuffix idx.psq a b).bind fun ap =>
            let loOff := if a = m then 1 else 0
            let hiOff := a - 1
            let ap5 := ap.restrictRange loOff hiOff
            emitShiftedAP (q - a) ap5
        else CostM.charge 2 []
      else CostM.charge 1 []
    t1M.bind fun t1 =>
      t5M.bind fun t5 =>
        t2M.bind fun t2 =>
          (appendCost t5 t2).bind fun t52 =>
            (appendCost t1 t52).bind fun out =>
              CostM.charge 4 out

/-- Exactness and `O(1 + Occ)` step bound for `reportOriginal`. -/
theorem reportOriginal_spec {idx : BlockDeletionIndex} {T P : Array ℕ}
    (hval : idx.Valid T P) :
    let res := reportOriginal idx
    ReportsOccurrences P.toList T.toList res.val ∧
    res.cost ≤ 3 * occCount P.toList T.toList + 4 := by
  obtain ⟨hT, hP, _, _, _, _, _, hsa, hsa_sz, _, _, hpat⟩ := hval
  unfold reportOriginal
  rw [hT, hP]
  by_cases hm0 : P.size = 0
  · simp only [hm0, ↓reduceIte]
    have hPnil : P.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hm0)
    obtain ⟨hv, hc⟩ := emitRangeNat_go_spec (T.size + 1) 0
    have hrep : ReportsOccurrences P.toList T.toList (emitRangeNat (T.size + 1)).val := by
      unfold emitRangeNat
      rw [hv, hPnil]
      refine ⟨List.nodup_range', fun k => ?_⟩
      simp only [List.mem_range'_1, Nat.zero_add, isOccurrence_iff, List.length_nil,
        List.nil_prefix, and_true, Array.length_toList]
      omega
    have hlen : (emitRangeNat (T.size + 1)).val.length = occCount P.toList T.toList :=
      hrep.length_eq_occCount
    have hlen2 : (emitRangeNat (T.size + 1)).val.length = T.size + 1 := by
      unfold emitRangeNat; rw [hv, List.length_range']
    exact ⟨hrep, by unfold emitRangeNat; omega⟩
  · simp only [hm0, ↓reduceIte]
    have hPpos : 0 < P.size := Nat.pos_of_ne_zero hm0
    have hinv := hpat hPpos
    have hsa_get : ∀ r (hr : r < T.size),
        idx.sa.getD r 0 = idx.sa.toList[r]'(by simp; omega) := by
      intro r hr
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
    cases hpi : idx.patInterval with
    | none =>
      rw [hpi] at hinv
      simp only [CostM.val_charge, CostM.cost_charge]
      refine ⟨⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ho => ?_⟩⟩, by omega⟩
      have hk_lt : k < T.size := by
        have := ho.1; simp only [Array.length_toList] at this; omega
      obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (by simpa using hk_lt)
      have hr' : r < T.size := by simpa [hsa_sz] using hr
      have hget : idx.sa.getD r 0 = k := by rw [hsa_get r hr']; exact hr_eq
      exact False.elim (hinv r hr' (by rwa [hget]))
    | some p =>
      rcases p with ⟨lo, hi⟩
      rw [hpi] at hinv
      obtain ⟨hlo_hi, hhi_lt, hiff⟩ := hinv
      dsimp only
      unfold emitRangeSA
      obtain ⟨hv, hc⟩ := emitRangeSA_go_spec idx.sa (hi + 1 - lo) lo
      have hrep : ReportsOccurrences P.toList T.toList
          (emitRangeSA.go idx.sa (hi + 1 - lo) lo).val := by
        rw [hv]
        refine ⟨?_, fun k => ?_⟩
        · refine List.Nodup.map_on ?_ List.nodup_range'
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [List.mem_range'_1] at hr₁ hr₂
          have h1 : r₁ < T.size := by omega
          have h2 : r₂ < T.size := by omega
          rw [hsa_get r₁ h1, hsa_get r₂ h2] at heq
          exact (hsa.getElem_eq_getElem_iff (by simp; omega) (by simp; omega)).mp heq
        · simp only [List.mem_map, List.mem_range'_1]
          constructor
          · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
            exact (hiff r (by omega)).mpr ⟨h1, by omega⟩
          · intro ho
            have hk_lt : k < T.size := by
              have := ho.1; simp only [Array.length_toList] at this; omega
            obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (by simpa using hk_lt)
            have hr' : r < T.size := by simpa [hsa_sz] using hr
            have hget : idx.sa.getD r 0 = k := by rw [hsa_get r hr']; exact hr_eq
            have hbounds := (hiff r hr').mp (by rwa [hget])
            exact ⟨r, ⟨hbounds.1, by omega⟩, hget⟩
      have hlen : (emitRangeSA.go idx.sa (hi + 1 - lo) lo).val.length =
          occCount P.toList T.toList := hrep.length_eq_occCount
      have hlen2 : (emitRangeSA.go idx.sa (hi + 1 - lo) lo).val.length = hi + 1 - lo := by
        rw [hv, List.length_map, List.length_range']
      exact ⟨hrep, by omega⟩

/-- Exactness and `O(1 + Occ)` worst-case step bound for `reportAfterDeletion`. -/
theorem reportAfterDeletion_spec {idx : BlockDeletionIndex} {T P : Array ℕ}
    (hval : idx.Valid T P) {q p : ℕ} (hq : q ≤ p) (hp : p < T.size) :
    let T' := (EditOp.delete (α := ℕ) q p).apply T.toList
    let res := reportAfterDeletion idx q p
    ReportsOccurrences P.toList T' res.val ∧
    res.cost ≤ 70 * occCount P.toList T' + 160 := by
  obtain ⟨hT, hP, hpsq, hlp_sz, hlp_val, hls_sz, hls_val, hsa, hsa_sz,
    hrmq, hrmax, hpat⟩ := hval
  let m := P.size
  let n := T.size
  let delLen := p + 1 - q
  set T' := (EditOp.delete (α := ℕ) q p).apply T.toList
  have hT'_eq : T' = T.toList.take q ++ T.toList.drop (p + 1) :=
    EditOp.apply_delete T.toList q p
  have hT'_len : T'.length = n - delLen := by
    rw [hT'_eq, List.length_append, List.length_take, List.length_drop,
      Array.length_toList, Nat.min_eq_left (by omega)]
    omega
  unfold reportAfterDeletion
  rw [hT, hP]
  by_cases hm0 : P.size = 0
  · simp only [hm0, ↓reduceIte]
    have hPnil : P.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hm0)
    obtain ⟨hv, hc⟩ := emitRangeNat_go_spec (n - delLen + 1) 0
    have hrep : ReportsOccurrences P.toList T' (emitRangeNat (n - delLen + 1)).val := by
      unfold emitRangeNat
      rw [hv, hPnil]
      refine ⟨List.nodup_range', fun k => ?_⟩
      simp only [List.mem_range'_1, Nat.zero_add, isOccurrence_iff, List.length_nil,
        List.nil_prefix, and_true, hT'_len]
      omega
    have hlen := hrep.length_eq_occCount
    have hlen2 : (emitRangeNat (n - delLen + 1)).val.length = n - delLen + 1 := by
      unfold emitRangeNat; rw [hv, List.length_range']
    dsimp only [n, delLen] at hc hlen hlen2
    exact ⟨hrep, by unfold emitRangeNat; omega⟩
  · simp only [hm0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hPpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hinv := hpat hPpos
    have hsa_get : ∀ r (hr : r < n), idx.sa.getD r 0 = idx.sa.toList[r]'(by simp; omega) := by
      intro r hr
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
    -- Type 1 specification: exact occurrences with `k + m ≤ q`.
    set t1M : CostM (List ℕ) :=
      if q ≥ m then
        match idx.patInterval with
        | none => CostM.charge 1 []
        | some (lo, hi) =>
          (reportLe idx.rmq lo hi (q - m)).bind fun ranks =>
            mapCost (fun r => idx.sa.getD r 0) ranks
      else CostM.charge 1 []
    have ht1_spec : t1M.val.Nodup ∧
        (∀ k, k ∈ t1M.val ↔ IsOccurrence P.toList T' k ∧ k + m ≤ q) ∧
        t1M.cost ≤ 62 * t1M.val.length + 31 := by
      by_cases hqm : q ≥ m
      · cases hpi : idx.patInterval with
        | none =>
          rw [hpi] at hinv
          simp only [t1M, hqm, hpi, ↓reduceIte, CostM.val_charge, CostM.cost_charge,
            List.length_nil]
          refine ⟨List.nodup_nil,
            fun k => ⟨fun h => (by cases h), fun ⟨ho, hle⟩ => ?_⟩, by omega⟩
          have hoT : IsOccurrence P.toList T.toList k := by
            rw [isOccurrence_iff_extract] at ho ⊢
            refine ⟨by simp; omega, ?_⟩
            rw [hT'_eq, List.drop_append_of_le_length (by simp; omega),
              List.take_append_of_le_length (by simp; omega), List.take_drop, List.take_take,
              Array.length_toList, Nat.min_eq_left hle, ← List.take_drop] at ho
            simpa [Array.length_toList] using ho.2
          obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (i := k) (by simp; omega)
          have hr' : r < n := by simpa [hsa_sz] using hr
          exact False.elim (hinv r hr' (by rw [hsa_get r hr', hr_eq]; exact hoT))
        | some pInt =>
          rcases pInt with ⟨lo, hi⟩
          rw [hpi] at hinv
          obtain ⟨hlo_hi, hhi_lt, hiff⟩ := hinv
          simp only [t1M, hqm, hpi, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
          obtain ⟨hr_pw, hr_mem, hr_cost⟩ := reportLe_spec hrmq lo hi (q - m)
          set ranks := (reportLe idx.rmq lo hi (q - m)).val
          obtain ⟨hm_val, hm_cost⟩ := mapCost_spec (fun r => idx.sa.getD r 0) ranks
          rw [hm_val]
          refine ⟨?_, fun k => ?_, ?_⟩
          · refine List.Nodup.map_on ?_ (hr_pw.imp fun h => Nat.ne_of_lt h)
            intro r₁ hr₁ r₂ hr₂ heq
            obtain ⟨h1, _, _, _⟩ := (hr_mem r₁).mp hr₁
            obtain ⟨h2, _, _, _⟩ := (hr_mem r₂).mp hr₂
            rw [hsa_get r₁ (by omega), hsa_get r₂ (by omega)] at heq
            exact (hsa.getElem_eq_getElem_iff (by simp; omega) (by simp; omega)).mp heq
          · simp only [List.mem_map, hr_mem]
            constructor
            · rintro ⟨r, ⟨hr_sz, h1, h2, hle_sa⟩, rfl⟩
              have hoT := (hiff r (by omega)).mpr ⟨h1, h2⟩
              have hk_le : idx.sa.getD r 0 + m ≤ q := by
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr_sz, Option.getD_some]
                omega
              refine ⟨?_, hk_le⟩
              rw [isOccurrence_iff_extract] at hoT ⊢
              refine ⟨by rw [hT'_len, Array.length_toList]; omega, ?_⟩
              rw [hT'_eq,
                List.drop_append_of_le_length (by
                  simp only [List.length_take, Array.length_toList]; omega),
                List.take_append_of_le_length (by
                  simp only [List.length_drop, List.length_take, Array.length_toList]; omega),
                List.take_drop, List.take_take,
                Array.length_toList, Nat.min_eq_left hk_le, ← List.take_drop]
              simpa [Array.length_toList] using hoT.2
            · rintro ⟨ho, hk_le⟩
              have hoT : IsOccurrence P.toList T.toList k := by
                rw [isOccurrence_iff_extract] at ho ⊢
                refine ⟨by simp; omega, ?_⟩
                rw [hT'_eq, List.drop_append_of_le_length (by simp; omega),
                  List.take_append_of_le_length (by simp; omega), List.take_drop, List.take_take,
                  Array.length_toList, Nat.min_eq_left hk_le, ← List.take_drop] at ho
                simpa [Array.length_toList] using ho.2
              obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (i := k) (by simp; omega)
              have hr' : r < idx.sa.size := by simpa using hr
              have hget : idx.sa.getD r 0 = k := by rw [hsa_get r (by omega)]; exact hr_eq
              obtain ⟨h1, h2⟩ := (hiff r (by omega)).mp (by rwa [hget])
              refine ⟨r, ⟨hr', h1, h2, ?_⟩, hget⟩
              have heq_e : idx.sa[r]'hr' = k := by simpa [Array.getElem_toList] using hr_eq
              omega
          · simp only [List.length_map]; omega
      · simp only [t1M, hqm, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
        exact ⟨List.nodup_nil,
          fun k => ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by omega)⟩, by omega⟩
    -- Type 2 specification: exact occurrences with `q ≤ k` in `T'`.
    set t2M : CostM (List ℕ) :=
      match idx.patInterval with
      | none => CostM.charge 1 []
      | some (lo, hi) =>
        (reportGe idx.rmaxq lo hi (p + 1)).bind fun ranks =>
          mapCost (fun r => idx.sa.getD r 0 - delLen) ranks
    have ht2_spec : t2M.val.Nodup ∧
        (∀ k, k ∈ t2M.val ↔ IsOccurrence P.toList T' k ∧ q ≤ k) ∧
        t2M.cost ≤ 62 * t2M.val.length + 33 := by
      have hdrop_ge : ∀ k, q ≤ k → T'.drop k = T.toList.drop (k + delLen) := by
        intro k hqk
        rw [hT'_eq, List.drop_append,
          List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.drop_drop]
        congr 1; simp; omega
      cases hpi : idx.patInterval with
      | none =>
        rw [hpi] at hinv
        simp only [t2M, hpi, CostM.val_charge, CostM.cost_charge, List.length_nil]
        refine ⟨List.nodup_nil,
          fun k => ⟨fun h => (by cases h), fun ⟨ho, hq_le⟩ => ?_⟩, by omega⟩
        have hoT : IsOccurrence P.toList T.toList (k + delLen) :=
          ⟨by have := ho.1; rw [hT'_len] at this; simp only [Array.length_toList] at this ⊢;
              dsimp only [n, delLen] at this ⊢; omega,
            by rw [← hdrop_ge k hq_le]; exact ho.2⟩
        obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (i := k + delLen) (by
          have := hoT.1; simp only [Array.length_toList] at this ⊢; omega)
        have hr' : r < n := by simpa [hsa_sz] using hr
        exact False.elim (hinv r hr' (by rw [hsa_get r hr', hr_eq]; exact hoT))
      | some pInt =>
        rcases pInt with ⟨lo, hi⟩
        rw [hpi] at hinv
        obtain ⟨hlo_hi, hhi_lt, hiff⟩ := hinv
        simp only [t2M, hpi, CostM.val_bind, CostM.cost_bind]
        obtain ⟨hr_pw, hr_mem, hr_cost⟩ := reportGe_spec hrmax lo hi (p + 1)
        set ranks := (reportGe idx.rmaxq lo hi (p + 1)).val
        obtain ⟨hm_val, hm_cost⟩ := mapCost_spec (fun r => idx.sa.getD r 0 - delLen) ranks
        rw [hm_val]
        refine ⟨?_, fun k => ?_, ?_⟩
        · refine List.Nodup.map_on ?_ (hr_pw.imp fun h => Nat.ne_of_lt h)
          intro r₁ hr₁ r₂ hr₂ heq
          obtain ⟨h1, _, _, hge1⟩ := (hr_mem r₁).mp hr₁
          obtain ⟨h2, _, _, hge2⟩ := (hr_mem r₂).mp hr₂
          have e1 : idx.sa.getD r₁ 0 = idx.sa[r₁]'h1 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]
          have e2 : idx.sa.getD r₂ 0 = idx.sa[r₂]'h2 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
          have hraw : idx.sa.getD r₁ 0 = idx.sa.getD r₂ 0 := by omega
          rw [hsa_get r₁ (by omega), hsa_get r₂ (by omega)] at hraw
          exact (hsa.getElem_eq_getElem_iff (by simp; omega) (by simp; omega)).mp hraw
        · simp only [List.mem_map, hr_mem]
          constructor
          · rintro ⟨r, ⟨hr_sz, h1, h2, hge_sa⟩, rfl⟩
            have hoT := (hiff r (by omega)).mpr ⟨h1, h2⟩
            have he1 : idx.sa.getD r 0 = idx.sa[r]'hr_sz := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr_sz, Option.getD_some]
            have hq_le : q ≤ idx.sa.getD r 0 - delLen := by omega
            refine ⟨?_, hq_le⟩
            refine ⟨by
              rw [hT'_len]
              have := hoT.1
              simp only [Array.length_toList] at this ⊢
              dsimp only [n, delLen] at this ⊢
              omega, ?_⟩
            rw [hdrop_ge _ hq_le,
              show idx.sa.getD r 0 - delLen + delLen = idx.sa.getD r 0 by omega]
            exact hoT.2
          · rintro ⟨ho, hq_le⟩
            have hoT : IsOccurrence P.toList T.toList (k + delLen) :=
              ⟨by have := ho.1; rw [hT'_len] at this; simp only [Array.length_toList] at this ⊢;
                  dsimp only [n, delLen] at this ⊢; omega,
                by rw [← hdrop_ge k hq_le]; exact ho.2⟩
            have hlt_n : k + delLen < n := by
              have := hoT.1; simp only [Array.length_toList] at this; omega
            obtain ⟨r, hr, hr_eq⟩ :=
              hsa.exists_getElem_eq (i := k + delLen) (by simpa using hlt_n)
            have hr' : r < idx.sa.size := by simpa using hr
            have hget : idx.sa.getD r 0 = k + delLen := by rw [hsa_get r (by omega)]; exact hr_eq
            obtain ⟨h1, h2⟩ := (hiff r (by omega)).mp (by rwa [hget])
            have he1 : idx.sa[r]'hr' = k + delLen := by simpa [Array.getElem_toList] using hr_eq
            refine ⟨r, ⟨hr', h1, h2, by omega⟩, by omega⟩
        · simp only [List.length_map]; omega
    -- Type 5 specification: exact occurrences strictly spanning `q` (`k < q ∧ q < k + m`).
    set t5M : CostM (List ℕ) :=
      if 0 < q ∧ p + 1 < n then
        let a := idx.lpref.getD (q - 1) 0
        let b := idx.lsuf.getD (p + 1) 0
        if 1 ≤ a then
          (queryPrefixSuffix idx.psq a b).bind fun ap =>
            let loOff := if a = m then 1 else 0
            let hiOff := a - 1
            let ap5 := ap.restrictRange loOff hiOff
            emitShiftedAP (q - a) ap5
        else CostM.charge 2 []
      else CostM.charge 1 []
    have ht5_spec : t5M.val.Nodup ∧
        (∀ k, k ∈ t5M.val ↔ IsOccurrence P.toList T' k ∧ k < q ∧ q < k + m) ∧
        t5M.cost ≤ 3 * t5M.val.length + 43 := by
      by_cases hmid : 0 < q ∧ p + 1 < n
      · set a := idx.lpref.getD (q - 1) 0
        set b := idx.lsuf.getD (p + 1) 0
        have ha_eq : a = longestPrefixEndingAt P.toList (T.toList.take q) := by
          have h := hlp_val (q - 1) (by omega)
          rwa [show q - 1 + 1 = q by omega] at h
        have hb_eq : b = longestSuffixStartingAt P.toList (T.toList.drop (p + 1)) :=
          hls_val (p + 1) hmid.2
        have ha_le_m : a ≤ m := by
          rw [ha_eq]; simpa [m] using longestPrefixEndingAt_le_length P.toList (T.toList.take q)
        have ha_le_q : a ≤ q := by
          rw [ha_eq]
          have h2 := longestPrefixEndingAt_le_right P.toList (T.toList.take q)
          simp only [List.length_take, Array.length_toList] at h2; omega
        have hb_le_m : b ≤ m := by
          rw [hb_eq]
          simpa [m] using longestSuffixStartingAt_le_length P.toList (T.toList.drop (p + 1))
        have hbridge : ∀ k, k < q → q < k + m →
            (IsOccurrence P.toList T' k ↔
              q - a ≤ k ∧ IsOccurrence P.toList (P.toList.take a ++ P.toList.drop (m - b))
                (k - (q - a))) := by
          intro k hkq hqkm
          have hlen_L : (T.toList.take q).length = q := by simp; omega
          have hmid_spec := isOccurrence_boundary_iff_prefixSuffix P.toList
            (T.toList.take q) (T.toList.drop (p + 1)) (pos := k)
            (by omega) (by simp [hlen_L]; omega)
          rw [hT'_eq]
          simpa only [hlen_L, ← ha_eq, ← hb_eq, Array.length_toList] using hmid_spec
        by_cases ha1 : 1 ≤ idx.lpref.getD (q - 1) 0
        · simp only [t5M, hmid.1, hmid.2, and_self, ↓reduceIte, ha1,
            CostM.val_bind, CostM.cost_bind]
          obtain ⟨hap_cost, hap_step, hap_rep⟩ :=
            (the_PSQ P.toList).2.2 a b (by simpa [m] using ha_le_m) (by simpa [m] using hb_le_m)
          have hap_mem := hap_rep.2
          rw [← hpsq] at hap_step hap_mem hap_cost
          set ap := (queryPrefixSuffix idx.psq a b).val
          set loOff := if a = m then 1 else 0
          set hiOff := a - 1
          set ap5 := ap.restrictRange loOff hiOff
          obtain ⟨hemit_val, hemit_cost⟩ := emitShiftedAP_spec (q - a) ap5
          rw [hemit_val]
          have hap5_step : ap5.count ≤ 1 ∨ 0 < ap5.step :=
            ArithProg.restrictRange_step_valid hap_step loOff hiOff
          have hap5_mem : ∀ off, off ∈ ap5.toList ↔
              off ∈ ap.toList ∧ loOff ≤ off ∧ off ≤ hiOff :=
            fun off => ArithProg.mem_restrictRange_iff hap_step loOff hiOff off
          refine ⟨?_, fun k => ?_, ?_⟩
          · refine List.Nodup.map_on (fun x _ y _ h => by omega)
              (ArithProg.nodup_toList hap5_step)
          · simp only [List.mem_map, hap5_mem, hap_mem]
            constructor
            · rintro ⟨off, ⟨ho_ps, hlo, hhi⟩, rfl⟩
              have hkq : q - a + off < q := by dsimp only [hiOff] at hhi; omega
              have hqkm : q < q - a + off + m := by
                dsimp only [loOff] at hlo; split_ifs at hlo <;> omega
              refine ⟨(hbridge _ hkq hqkm).mpr ⟨by omega, ?_⟩, hkq, hqkm⟩
              have hsub : q - a + off - (q - a) = off := by omega
              rw [hsub]; exact ho_ps
            · rintro ⟨ho, hkq, hqkm⟩
              obtain ⟨hqa_k, ho_ps⟩ := (hbridge k hkq hqkm).mp ho
              refine ⟨k - (q - a), ⟨ho_ps, ?_, ?_⟩, by omega⟩
              · dsimp only [loOff]; split_ifs <;> omega
              · dsimp only [hiOff]; omega
          · have hlen_ap5 : (ap5.toList.map (fun x => q - a + x)).length = ap5.count := by
              rw [List.length_map, ArithProg.length_toList]
            dsimp only [a, b, ap, loOff, hiOff, ap5] at hap_cost hemit_cost hlen_ap5 ⊢
            omega
        · simp only [t5M, hmid.1, hmid.2, and_self, ha1, ↓reduceIte,
            CostM.val_charge, CostM.cost_charge, List.length_nil]
          refine ⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ⟨ho, hkq, hqkm⟩ => ?_⟩,
            by omega⟩
          have h1 := ((hbridge k hkq hqkm).mp ho).1
          have ha0 : a = 0 := by omega
          omega
      · simp only [t5M, hmid, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
        refine ⟨List.nodup_nil,
          fun k => ⟨fun h => (by cases h), fun ⟨ho, hkq, hqkm⟩ => ?_⟩,
          by omega⟩
        have hlen_occ := ho.1
        rw [hT'_len, Array.length_toList] at hlen_occ
        dsimp only [n, delLen] at hlen_occ
        have : q = 0 ∨ n ≤ p + 1 := by omega
        rcases this with hq0 | hp_end <;> omega
    -- Combine pairwise-disjoint Type 1, Type 5, and Type 2 occurrences.
    obtain ⟨h1_nd, h1_mem, h1_cost⟩ := ht1_spec
    obtain ⟨h5_nd, h5_mem, h5_cost⟩ := ht5_spec
    obtain ⟨h2_nd, h2_mem, h2_cost⟩ := ht2_spec
    obtain ⟨ha52_val, ha52_cost⟩ := appendCost_spec t5M.val t2M.val
    obtain ⟨ha152_val, ha152_cost⟩ := appendCost_spec t1M.val (t5M.val ++ t2M.val)
    rw [ha52_val, ha152_val]
    have hdisj52 : ∀ x ∈ t5M.val, ∀ y ∈ t2M.val, x ≠ y := fun x hx y hy heq => by
      subst heq
      have a := (h5_mem x).mp hx
      have b := (h2_mem x).mp hy
      omega
    have hdisj1_52 : ∀ x ∈ t1M.val, ∀ y ∈ t5M.val ++ t2M.val, x ≠ y :=
        fun x hx y hy heq => by
      subst heq
      have a := (h1_mem x).mp hx
      rcases List.mem_append.mp hy with hy5 | hy2
      · have b := (h5_mem x).mp hy5; omega
      · have b := (h2_mem x).mp hy2; omega
    have hrep : ReportsOccurrences P.toList T' (t1M.val ++ (t5M.val ++ t2M.val)) := by
      refine ⟨List.nodup_append.mpr ⟨h1_nd, List.nodup_append.mpr ⟨h5_nd, h2_nd, hdisj52⟩,
        hdisj1_52⟩, fun k => ?_⟩
      simp only [List.mem_append, h1_mem, h5_mem, h2_mem]
      constructor
      · rintro (⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩) <;> exact ho
      · intro ho
        by_cases h1 : k + m ≤ q
        · exact Or.inl ⟨ho, h1⟩
        · by_cases h2 : k < q
          · exact Or.inr (Or.inl ⟨ho, h2, by omega⟩)
          · exact Or.inr (Or.inr ⟨ho, by omega⟩)
    have hlen_tot : t1M.val.length + t5M.val.length + t2M.val.length = occCount P.toList T' := by
      have := hrep.length_eq_occCount
      simp only [List.length_append] at this
      omega
    refine ⟨hrep, ?_⟩
    omega

/-! ## Theorem 2 (`the:pm-del`): `StateTransitionImpl` & Resource Bound -/

/-- Concrete state of the ephemeral block-deletion data structure: the static preprocessed
`BlockDeletionIndex` plus the optional currently active deletion `(q, p)`. -/
@[ext] structure BlockDelState where
  /-- Static `O(n)`-space preprocessed index. -/
  index : BlockDeletionIndex
  /-- Currently active ephemeral block deletion `(q, p)`, or `none` when at `T`. -/
  active : Option (ℕ × ℕ)

/-- Step-counted concrete execution relation for `ephemeralBlockDelSpec T P`, tracing primitive RAM
steps in `ℕ`. -/
@[expose] def blockDelExec (T P : List ℕ) :
    Execution (ephemeralBlockDelSpec T P) BlockDelState ℕ :=
  fun c o a c' steps =>
    match o with
    | .delete q p =>
      c' = ⟨c.index, some (q, p)⟩ ∧ a = () ∧ steps = 1
    | .report =>
      c' = c ∧
      match c.active with
      | none =>
        a = (reportOriginal c.index).val ∧ steps = (reportOriginal c.index).cost
      | some (q, p) =>
        a = (reportAfterDeletion c.index q p).val ∧
        steps = (reportAfterDeletion c.index q p).cost
    | .revert =>
      c' = ⟨c.index, none⟩ ∧ a = () ∧ steps = 1

/-- Representation invariant linking abstract state `Option (EditOp ℕ)` to concrete
`BlockDelState`. -/
def blockDelRep (T P : Array ℕ) : Option (EditOp ℕ) → BlockDelState → Prop
  | none, c => c.index.Valid T P ∧ c.active = none
  | some (.delete q p), c =>
    c.index.Valid T P ∧ c.active = some (q, p) ∧ q ≤ p ∧ p < T.size
  | some _, _ => False

/-- Per-operation worst-case step budget for Theorem 2: `1` step for `delete` and `revert`, and
`70 * Occ + 160` steps for `report`. -/
@[expose] def blockDelCharge (T P : List ℕ) : Option (EditOp ℕ) → BlockDelOp → ℕ
  | _, .delete _ _ => 1
  | none, .report => 70 * occCount P T + 160
  | some e, .report => 70 * occCount P (e.apply T) + 160
  | _, .revert => 1

/-- Concrete `StateTransitionImpl` certifying functional soundness of `blockDelExec`. -/
def blockDelImpl (T P : Array ℕ) :
    StateTransitionImpl (ephemeralBlockDelSpec T.toList P.toList)
      (blockDelExec T.toList P.toList) where
  rep := blockDelRep T P
  total := by
    intro s c o hrep hval
    cases o with
    | delete q p => exact ⟨(), ⟨c.index, some (q, p)⟩, 1, rfl, rfl, rfl⟩
    | report =>
      cases hact : c.active with
      | none =>
        exact ⟨(reportOriginal c.index).val, c, (reportOriginal c.index).cost,
          rfl, by rw [hact]; exact ⟨rfl, rfl⟩⟩
      | some qp =>
        rcases qp with ⟨q, p⟩
        exact ⟨(reportAfterDeletion c.index q p).val, c,
          (reportAfterDeletion c.index q p).cost, rfl, by rw [hact]; exact ⟨rfl, rfl⟩⟩
    | revert => exact ⟨(), ⟨c.index, none⟩, 1, rfl, rfl, rfl⟩
  correct := by
    intro s c o a c' steps hrep hval hexec
    cases o with
    | delete q p =>
      rcases hval with ⟨hs, hvalid⟩
      subst hs
      rcases hrep with ⟨hidx, _⟩
      rcases hexec with ⟨rfl, rfl, _⟩
      rcases hvalid with ⟨hqp, hp⟩
      exact ⟨some (.delete q p), ⟨rfl, rfl⟩, hidx, rfl, hqp, by simpa using hp⟩
    | report =>
      rcases hexec with ⟨rfl, hres⟩
      cases s with
      | none =>
        rcases hrep with ⟨hidx, hact⟩
        rw [hact] at hres
        rcases hres with ⟨rfl, _⟩
        exact ⟨none, ⟨rfl, (reportOriginal_spec hidx).1⟩, hidx, hact⟩
      | some e =>
        cases e with
        | delete q p =>
          rcases hrep with ⟨hidx, hact, hqp, hp⟩
          rw [hact] at hres
          rcases hres with ⟨rfl, _⟩
          exact ⟨some (.delete q p), ⟨rfl, (reportAfterDeletion_spec hidx hqp hp).1⟩,
            hidx, hact, hqp, hp⟩
        | insert _ _ => cases hrep
        | substitute _ _ => cases hrep
    | revert =>
      rcases hexec with ⟨rfl, rfl, _⟩
      cases s with
      | none => exact absurd hval (not_valid_ephemeralBlockDelSpec_none_revert _ _)
      | some e =>
        cases e with
        | delete q p => exact ⟨none, ⟨rfl, rfl⟩, hrep.1, rfl⟩
        | insert _ _ => cases hrep
        | substitute _ _ => cases hrep

/-- **Theorem 2 (`the:pm-del`, `arXiv:2508.05124`)**: Given text `T` and pattern `P` over an integer
alphabet `[0, (max n 2)^c)` (`n = max |T| |P|`), deterministic preprocessing runs in
`O((c + 1) * (|T| + |P|))` time and `O(|T| + |P|)` space, yielding a valid `StateTransitionImpl`
of `ephemeralBlockDelSpec T P` with worst-case `O(1)` (`≤ 1`) delete/revert time and worst-case
`O(1 + Occ)` (`≤ 70 * Occ + 160`) reporting time. -/
theorem the_pm_del (T P : Array ℕ) (c : ℕ)
    (hT : ∀ i (hi : i < T.size), T[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1))
    (hP : ∀ i (hi : i < P.size), P[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1))
    (hT0 : ∀ i (hi : i < T.size), T[i]'hi < (max T.size 2) ^ c) :
    let prep := buildBlockDeletionIndex T P c
    let init : BlockDelState := ⟨prep.val, none⟩
    prep.val.wordSpace ≤ 57 * T.size + 5 * P.size + 161 ∧
    prep.cost ≤ (42 * c + 1571) * (T.size + P.size + 2) + 36 * c + 31309 ∧
    (blockDelImpl T P).rep none init ∧
    Bound (blockDelImpl T P) id (blockDelCharge T.toList P.toList) := by
  obtain ⟨hval, hsp, hcost⟩ := buildBlockDeletionIndex_spec T P c hT hP hT0
  refine ⟨hsp, hcost, ⟨hval, rfl⟩, ?_⟩
  intro s c_st o a c' steps hrep _ hexec
  cases o with
  | delete q p =>
    rcases hexec with ⟨_, _, rfl⟩
    simp [blockDelCharge]
  | report =>
    rcases hexec with ⟨_, hres⟩
    cases s with
    | none =>
      rcases hrep with ⟨hidx, hact⟩
      rw [hact] at hres
      rcases hres with ⟨_, rfl⟩
      have hc := (reportOriginal_spec hidx).2
      simp only [id, blockDelCharge]
      omega
    | some e =>
      cases e with
      | delete q p =>
        rcases hrep with ⟨hidx, hact, hqp, hp⟩
        rw [hact] at hres
        rcases hres with ⟨_, rfl⟩
        have hc := (reportAfterDeletion_spec hidx hqp hp).2
        simp only [id, blockDelCharge]
        exact hc
      | insert _ _ => cases hrep
      | substitute _ _ => cases hrep
  | revert =>
    rcases hexec with ⟨_, _, rfl⟩
    simp [blockDelCharge]

end Papers.arxiv_2508_05124
