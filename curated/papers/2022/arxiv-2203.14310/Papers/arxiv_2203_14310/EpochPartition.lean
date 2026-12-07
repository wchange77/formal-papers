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

public import Papers.arxiv_2203_14310.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separator Partitions and Epoch-Rebuild Amortization

This module provides the shared separator-partition combinatorics and potential-function calculus
used across all four dynamic interval scheduling structures in `arXiv:2203.14310`:
* Appendix A (`OneMachineSqrt`, `O(√n log n)`),
* Section 2 (`OneMachineCubeRoot`, `Õ(n^{1/3})`),
* Section 3.1 (`m = 2`, `Õ(n^{1/2})`), and
* Section 3.2 (`m ≥ 3`, `Õ(n^{1-1/m})`).

## Main definitions

* `partIndex`: assigns any interval `I` to its unique part `Fin (seps.length + 1)` defined by a
  strictly increasing list `seps : List (StartOrd α)` of separators.
* `IsInternalInPart`, `IsExternalInPart`: partition of intervals in part `j` into internal
  (`I.finish < seps[j].val.start`, or all of the final part) and external intervals.
* `blockSizePot`, `epochDrift`: exact integer potential functions for `O(1)`-factor split/merge
  maintenance (`size ∈ [B/2, 2B]` with adjacent pair invariant) and `[N/2, 2N]` epoch rebuilds.
* `buildSeparators`: builds balanced `StartOrd α` separators from a strictly sorted list.

## Main results

* `lc_eq_lc_internal`: whenever any internal interval in part `j` is compatible with an internal
  interval `I`, the global `leftmostCompatible S I` equals the local internal `leftmostCompatible`.
* `external_exits_in_two_lc`: from any external interval in part `j`, at most two global
  `leftmostCompatible` steps strictly advance `partIndex` (without requiring `DistinctEndpoints`).
* `blockSizePot_split_le`, `blockSizePot_merge_le`, `length_le_of_adjacent_ge`: exact potential
  drop `≥ B` on split/merge and `O(n / B)` bound on the number of parts.
* `epochDrift_rebuild_drop`: exact potential drop `≥ N / 2` on `[N/2, 2N]` epoch triggers.
-/

public section

namespace Papers.arxiv_2203_14310

universe u

section SeparatorPartition

variable {α : Type u} [LinearOrder α]

/-- Index of the part containing `x : StartOrd α` with respect to strictly increasing separators
`seps`: the number of separators `s ∈ seps` with `s ≤ x`. -/
@[expose] def sepRank : (seps : List (StartOrd α)) → StartOrd α → ℕ
  | [], _ => 0
  | s :: rest, x => if s ≤ x then sepRank rest x + 1 else 0

/-- `sepRank` on the empty separator list is `0`. -/
theorem sepRank_nil (x : StartOrd α) : sepRank [] x = 0 := rfl

/-- `sepRank` recurrence on a non-empty separator list. -/
theorem sepRank_cons (s : StartOrd α) (rest : List (StartOrd α)) (x : StartOrd α) :
    sepRank (s :: rest) x = if s ≤ x then sepRank rest x + 1 else 0 := rfl

theorem sepRank_le_length (seps : List (StartOrd α)) (x : StartOrd α) :
    sepRank seps x ≤ seps.length := by
  induction seps with
  | nil => exact le_rfl
  | cons s rest ih =>
    simp only [sepRank, List.length_cons]
    split_ifs <;> omega

/-- Part index in `Fin (seps.length + 1)` of an interval `I` under separators `seps`. -/
@[expose] def partIndex (seps : List (StartOrd α)) (I : Interval α) : Fin (seps.length + 1) :=
  ⟨sepRank seps ⟨I⟩, Nat.lt_succ_of_le (sepRank_le_length seps ⟨I⟩)⟩

/-- Monotonicity of `sepRank` in `StartOrd α`. -/
theorem sepRank_mono (seps : List (StartOrd α)) {x y : StartOrd α} (hxy : x ≤ y) :
    sepRank seps x ≤ sepRank seps y := by
  induction seps with
  | nil => exact le_rfl
  | cons s rest ih =>
    simp only [sepRank]
    split_ifs with h1 h2
    · exact Nat.add_le_add_right ih 1
    · exact absurd (le_trans h1 hxy) h2
    · exact Nat.zero_le _
    · exact le_rfl

/-- Lower bound: for a sorted separator list, every separator before `sepRank seps x` is `≤ x`. -/
theorem sep_le_of_lt_sepRank {seps : List (StartOrd α)}
    (hsort : seps.Pairwise (· < ·)) {x : StartOrd α} {i : ℕ}
    (hi : i < sepRank seps x) (hlen : i < seps.length) :
    seps[i]'hlen ≤ x := by
  induction seps generalizing i with
  | nil => simp [sepRank] at hi
  | cons s rest ih =>
    simp only [sepRank] at hi
    split_ifs at hi with hsx
    · cases i with
      | zero => exact hsx
      | succ i =>
        exact ih (List.pairwise_cons.mp hsort).2 (by omega) (by simpa using hlen)
    · omega

/-- Upper bound: for a sorted separator list, the separator at `sepRank seps x` (if it exists) is
strictly greater than `x`. -/
theorem lt_sep_of_sepRank_lt {seps : List (StartOrd α)}
    (hsort : seps.Pairwise (· < ·)) {x : StartOrd α}
    (hlt : sepRank seps x < seps.length) :
    x < seps[sepRank seps x]'hlt := by
  induction seps with
  | nil => simp at hlt
  | cons s rest ih =>
    simp only [sepRank] at hlt ⊢
    split_ifs with hsx
    · simp only [hsx, ↓reduceIte] at hlt
      exact ih (List.pairwise_cons.mp hsort).2 (by simpa using hlt)
    · exact lt_of_not_ge hsx

/-- Characterization of `sepRank seps x = j` for strictly sorted `seps`. -/
theorem sepRank_eq_iff {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {x : StartOrd α} {j : ℕ} (hj : j ≤ seps.length) :
    sepRank seps x = j ↔
      (∀ (h : 0 < j), seps[j - 1]'(by omega) ≤ x) ∧
      (∀ (h : j < seps.length), x < seps[j]'h) := by
  constructor
  · rintro rfl
    refine ⟨fun h => sep_le_of_lt_sepRank hsort (by omega) (by omega),
      fun h => lt_sep_of_sepRank_lt hsort h⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x < seps[sepRank seps x]'(by omega) := lt_sep_of_sepRank_lt hsort (by omega)
      have h2 : seps[j - 1]'(by omega) ≤ x := hlo (by omega)
      have h3 : seps[sepRank seps x]'(by omega) ≤ seps[j - 1]'(by omega) := by
        by_cases heq : sepRank seps x = j - 1
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hsort _ _ (by omega) (by omega) (by omega))
      exact not_lt_of_ge (le_trans h3 h2) h1
    · have hsr := sepRank_le_length seps x
      have h1 : seps[j]'(by omega) ≤ x := sep_le_of_lt_sepRank hsort hgt (by omega)
      have h2 : x < seps[j]'(by omega) := hhi (by omega)
      exact not_lt_of_ge h1 h2

/-- If `I.start < J.start`, then `partIndex seps I ≤ partIndex seps J`. -/
theorem partIndex_le_of_start_lt (seps : List (StartOrd α)) {I J : Interval α}
    (h : I.start < J.start) :
    (partIndex seps I).1 ≤ (partIndex seps J).1 :=
  sepRank_mono seps (Or.inl h)

/-- If `I.finish ≤ J.start`, then `partIndex seps I ≤ partIndex seps J`. -/
theorem partIndex_le_of_finish_le_start (seps : List (StartOrd α)) {I J : Interval α}
    (h : I.finish ≤ J.start) :
    (partIndex seps I).1 ≤ (partIndex seps J).1 :=
  partIndex_le_of_start_lt seps (lt_of_lt_of_le I.lt h)

/-- `leftmostCompatible` never moves backward across separator parts. -/
theorem partIndex_le_of_lc (seps : List (StartOrd α)) {S : Finset (Interval α)}
    {I J : Interval α} (h : leftmostCompatible S I = some J) :
    (partIndex seps I).1 ≤ (partIndex seps J).1 :=
  partIndex_le_of_finish_le_start seps (leftmostCompatible_start_ge h)

/-- The upper separator of part `j` (`none` for the rightmost part `j = seps.length`). -/
@[expose] def partUpperSep (seps : List (StartOrd α)) (j : Fin (seps.length + 1)) :
    Option (StartOrd α) :=
  seps[j.1]?

/-- An interval `I` is *internal* to part `j` if it starts in part `j` and finishes strictly before
the start coordinate of the upper separator `seps[j]` (or `j` is the final part). -/
@[expose] def IsInternalInPart (seps : List (StartOrd α)) (j : Fin (seps.length + 1))
    (I : Interval α) : Prop :=
  partIndex seps I = j ∧
    match seps[j.1]? with
    | none => True
    | some s => I.finish < s.val.start

/-- Characterization of `IsInternalInPart` in terms of `partIndex` and `seps[j.1]?`. -/
theorem isInternalInPart_iff (seps : List (StartOrd α)) (j : Fin (seps.length + 1))
    (I : Interval α) :
    IsInternalInPart seps j I ↔
      partIndex seps I = j ∧
        match seps[j.1]? with
        | none => True
        | some s => I.finish < s.val.start := Iff.rfl

/-- An interval `I` is *external* in part `j` if it starts in part `j` and reaches or crosses the
start coordinate of the upper separator `seps[j]`. -/
@[expose] def IsExternalInPart (seps : List (StartOrd α)) (j : Fin (seps.length + 1))
    (I : Interval α) : Prop :=
  partIndex seps I = j ∧
    match seps[j.1]? with
    | none => False
    | some s => s.val.start ≤ I.finish

instance instDecidableIsInternalInPart (seps : List (StartOrd α)) (j : Fin (seps.length + 1)) :
    DecidablePred (IsInternalInPart seps j) := fun I => by
  unfold IsInternalInPart
  cases seps[j.1]? <;> infer_instance

instance instDecidableIsExternalInPart (seps : List (StartOrd α)) (j : Fin (seps.length + 1)) :
    DecidablePred (IsExternalInPart seps j) := fun I => by
  unfold IsExternalInPart
  cases seps[j.1]? <;> infer_instance

/-- Every interval in part `j` is either internal or external (and not both). -/
theorem isInternal_or_isExternal (seps : List (StartOrd α)) (j : Fin (seps.length + 1))
    {I : Interval α} (hpart : partIndex seps I = j) :
    IsInternalInPart seps j I ∨ IsExternalInPart seps j I := by
  unfold IsInternalInPart IsExternalInPart
  cases h : seps[j.1]? with
  | none => exact Or.inl ⟨hpart, trivial⟩
  | some s =>
    rcases lt_or_ge I.finish s.val.start with hlt | hge
    · exact Or.inl ⟨hpart, hlt⟩
    · exact Or.inr ⟨hpart, hge⟩

/-- Internal and external intervals in part `j` are disjoint. -/
theorem not_isInternal_and_isExternal (seps : List (StartOrd α)) (j : Fin (seps.length + 1))
    (I : Interval α) :
    ¬ (IsInternalInPart seps j I ∧ IsExternalInPart seps j I) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  cases h : seps[j.1]? with
  | none => simp [h] at h2
  | some s =>
    simp only [h] at h1 h2
    exact not_lt_of_ge h2 h1

/-- Any internal interval in part `j` finishes strictly before any external interval in part `j`,
hence is strictly smaller in finish-first `Interval α` order. -/
theorem internal_lt_external {seps : List (StartOrd α)} {j : Fin (seps.length + 1)}
    {K J : Interval α} (hK : IsInternalInPart seps j K) (hJ : IsExternalInPart seps j J) :
    K < J := by
  obtain ⟨_, hKf⟩ := hK
  obtain ⟨_, hJf⟩ := hJ
  cases h : seps[j.1]? with
  | none => simp [h] at hJf
  | some s =>
    simp only [h] at hKf hJf
    exact Interval.lt_of_finish_lt (lt_of_lt_of_le hKf hJf)

/-- Any internal interval in part `j` finishes strictly before any interval in a later part
`j' > j`. -/
theorem internal_lt_later_part {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {j : Fin (seps.length + 1)} {K J : Interval α}
    (hK : IsInternalInPart seps j K) (hJ : j.1 < (partIndex seps J).1) :
    K < J := by
  have hjlt : j.1 < seps.length := by
    have := (partIndex seps J).2; omega
  have hsep_get : seps[j.1]? = some (seps[j.1]'hjlt) := List.getElem?_eq_getElem hjlt
  have hKf : K.finish < (seps[j.1]'hjlt).val.start := by
    have := hK.2; rwa [hsep_get] at this
  have hJle : seps[j.1]'hjlt ≤ ⟨J⟩ := sep_le_of_lt_sepRank hsort hJ hjlt
  have hJs : (seps[j.1]'hjlt).val.start ≤ J.start := by
    rcases hJle with h | ⟨hs, _⟩
    · exact le_of_lt h
    · exact le_of_eq hs
  exact Interval.lt_of_finish_lt (lt_trans hKf (lt_of_le_of_lt hJs J.lt))

/-- Local-equals-global `LC` lemma: if `I` is internal in part `j` and there exists at least one
internal interval in part `j` compatible with `I`, then global `leftmostCompatible S I` equals
`leftmostCompatible` restricted to the internal intervals of part `j`. -/
theorem lc_eq_lc_internal {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {S : Finset (Interval α)} {j : Fin (seps.length + 1)} {I : Interval α}
    (hI : IsInternalInPart seps j I)
    (hex : ∃ K ∈ S, IsInternalInPart seps j K ∧ I.finish ≤ K.start) :
    leftmostCompatible S I =
      leftmostCompatible (S.filter (IsInternalInPart seps j)) I := by
  obtain ⟨K, hKS, hKint, hIK⟩ := hex
  have hne_all : (S.filter (fun J => I.finish ≤ J.start)).Nonempty :=
    ⟨K, Finset.mem_filter.mpr ⟨hKS, hIK⟩⟩
  have hne_int : ((S.filter (IsInternalInPart seps j)).filter
      (fun J => I.finish ≤ J.start)).Nonempty :=
    ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hKS, hKint⟩, hIK⟩⟩
  cases hglob : leftmostCompatible S I with
  | none =>
    have := leftmostCompatible_eq_none_iff.mp hglob K hKS
    exact absurd hIK (not_le_of_gt this)
  | some G =>
    cases hloc : leftmostCompatible (S.filter (IsInternalInPart seps j)) I with
    | none =>
      have := leftmostCompatible_eq_none_iff.mp hloc K (Finset.mem_filter.mpr ⟨hKS, hKint⟩)
      exact absurd hIK (not_le_of_gt this)
    | some L =>
      congr 1
      have hGS : G ∈ S := leftmostCompatible_mem hglob
      have hIG : I.finish ≤ G.start := leftmostCompatible_start_ge hglob
      have hLint : IsInternalInPart seps j L :=
        (Finset.mem_filter.mp (leftmostCompatible_mem hloc)).2
      have hLS : L ∈ S := (Finset.mem_filter.mp (leftmostCompatible_mem hloc)).1
      have hIL : I.finish ≤ L.start := leftmostCompatible_start_ge hloc
      have hGL : G ≤ L := leftmostCompatible_le hglob hLS hIL
      have hGint : IsInternalInPart seps j G := by
        have hidx_le : j.1 ≤ (partIndex seps G).1 := by
          rw [← hI.1]; exact partIndex_le_of_lc seps hglob
        rcases eq_or_lt_of_le hidx_le with heq | hgt
        · have hpartG : partIndex seps G = j := Fin.ext heq.symm
          rcases isInternal_or_isExternal seps j hpartG with h | h
          · exact h
          · exact absurd hGL (not_le_of_gt (internal_lt_external hLint h))
        · exact absurd hGL (not_le_of_gt (internal_lt_later_part hsort hLint hgt))
      have hLG : L ≤ G := leftmostCompatible_le hloc (Finset.mem_filter.mpr ⟨hGS, hGint⟩) hIG
      exact le_antisymm hGL hLG

/-- Two-step exit theorem (works without `DistinctEndpoints`): from an external interval `I` in
part `j`, let `J₁ = LC(S, I)`. Either `J₁` already lies in a strictly later part `> j`, OR `J₁`
is itself external in part `j` and its successor `J₂ = LC(S, J₁)` is guaranteed to lie in a
strictly later part `> j`. -/
theorem external_exits_in_two_lc {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {S : Finset (Interval α)} {j : Fin (seps.length + 1)} {I J₁ : Interval α}
    (hI : IsExternalInPart seps j I) (h1 : leftmostCompatible S I = some J₁) :
    j.1 < (partIndex seps J₁).1 ∨
      (IsExternalInPart seps j J₁ ∧
        ∀ J₂, leftmostCompatible S J₁ = some J₂ → j.1 < (partIndex seps J₂).1) := by
  have hjge : j.1 ≤ (partIndex seps J₁).1 := by
    rw [← hI.1]; exact partIndex_le_of_lc seps h1
  rcases lt_or_eq_of_le hjge with hlt | heq
  · exact Or.inl hlt
  · right
    have hpart1 : partIndex seps J₁ = j := Fin.ext heq.symm
    obtain ⟨_, hIf⟩ := hI
    cases hsep : seps[j.1]? with
    | none => simp [hsep] at hIf
    | some s =>
      simp only [hsep] at hIf
      have hjlt : j.1 < seps.length := by
        by_contra hge
        have : seps[j.1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [this] at hsep; cases hsep
      have hsepeq : seps[j.1]'hjlt = s := by
        have := List.getElem?_eq_getElem hjlt
        rw [hsep] at this; exact Option.some.inj this.symm
      have hJ1_s : s.val.start ≤ J₁.start := le_trans hIf (leftmostCompatible_start_ge h1)
      have hJ1_f : s.val.start < J₁.finish := lt_of_le_of_lt hJ1_s J₁.lt
      refine ⟨⟨hpart1, by simp [hsep, le_of_lt hJ1_f]⟩, ?_⟩
      intro J₂ h2
      have hJ2_s : s.val.start < J₂.start := lt_of_lt_of_le hJ1_f (leftmostCompatible_start_ge h2)
      have hs_lt : seps[j.1]'hjlt < ⟨J₂⟩ := by
        rw [hsepeq]; exact Or.inl hJ2_s
      by_contra hnotlt
      have hle2 : (partIndex seps J₂).1 ≤ j.1 := Nat.le_of_not_lt hnotlt
      have hge2 : j.1 ≤ (partIndex seps J₂).1 := by
        rw [← hpart1]; exact partIndex_le_of_lc seps h2
      have heq2 : sepRank seps ⟨J₂⟩ = j.1 := le_antisymm hle2 hge2
      have hJ2_lt_s : ⟨J₂⟩ < seps[j.1]'hjlt := by
        have := lt_sep_of_sepRank_lt hsort (x := ⟨J₂⟩) (by rw [heq2]; exact hjlt)
        simpa [heq2] using this
      exact lt_asymm hs_lt hJ2_lt_s

/-! ### Balanced Separator Construction -/

/-- Extract every `(s + 1)`-th element from `xs`, starting after skipping `s` elements. -/
@[expose] def strideTakePos (s : ℕ) : ℕ → List (StartOrd α) → List (StartOrd α)
  | 0, _ => []
  | fuel + 1, xs =>
    match xs.drop s with
    | [] => []
    | y :: rest => y :: strideTakePos s fuel rest

/-- Build strictly increasing separators spacing a sorted `StartOrd α` list into chunks of size
`B` (clamped to `≥ 1`), placing the first separator at index `max 1 B` and every `max 1 B`
elements thereafter. -/
@[expose] def buildSeparators (B : ℕ) (xs : List (StartOrd α)) : List (StartOrd α) :=
  let step := max 1 B
  match xs.drop step with
  | [] => []
  | y :: rest => y :: strideTakePos (step - 1) xs.length rest

theorem strideTakePos_sublist (s : ℕ) :
    ∀ (fuel : ℕ) (xs : List (StartOrd α)),
      (strideTakePos s fuel xs).Sublist xs := by
  intro fuel
  induction fuel with
  | zero => intro xs; exact List.nil_sublist _
  | succ fuel ih =>
    intro xs
    simp only [strideTakePos]
    cases hdrop : xs.drop s with
    | nil => exact List.nil_sublist _
    | cons y rest =>
      have hsub_drop : (y :: rest).Sublist xs := hdrop ▸ List.drop_sublist s xs
      exact (List.Sublist.cons_cons y (ih rest)).trans hsub_drop

theorem buildSeparators_sublist (B : ℕ) (xs : List (StartOrd α)) :
    (buildSeparators B xs).Sublist xs := by
  unfold buildSeparators
  dsimp only
  cases hdrop : xs.drop (max 1 B) with
  | nil => exact List.nil_sublist _
  | cons y rest =>
    have hsub_drop : (y :: rest).Sublist xs := hdrop ▸ List.drop_sublist (max 1 B) xs
    exact (List.Sublist.cons_cons y (strideTakePos_sublist (max 1 B - 1) xs.length rest)).trans
      hsub_drop

/-- Separators built from a strictly sorted list are strictly sorted. -/
theorem buildSeparators_pairwise (B : ℕ) {xs : List (StartOrd α)}
    (hsort : xs.Pairwise (· < ·)) :
    (buildSeparators B xs).Pairwise (· < ·) :=
  hsort.sublist (buildSeparators_sublist B xs)

private theorem strideTakePos_length_le (s : ℕ) :
    ∀ (fuel : ℕ) (xs : List (StartOrd α)),
      (strideTakePos s fuel xs).length * (s + 1) ≤ xs.length := by
  intro fuel
  induction fuel with
  | zero => intro xs; simp [strideTakePos]
  | succ fuel ih =>
    intro xs
    simp only [strideTakePos]
    cases hdrop : xs.drop s with
    | nil => simp
    | cons y rest =>
      have hlen : rest.length + 1 = xs.length - s := by
        have := congrArg List.length hdrop
        rw [List.length_drop, List.length_cons] at this
        omega
      have hge : s < xs.length := by
        by_contra h
        have : xs.drop s = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt h)
        rw [this] at hdrop; cases hdrop
      have hih := ih rest
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The number of separators produced by `buildSeparators B xs` is at most
`xs.length / max 1 B`. -/
theorem buildSeparators_length_le (B : ℕ) (xs : List (StartOrd α)) :
    (buildSeparators B xs).length ≤ xs.length / max 1 B := by
  have hpos : 1 ≤ max 1 B := le_max_left 1 B
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  unfold buildSeparators
  dsimp only
  cases hdrop : xs.drop (max 1 B) with
  | nil => simp
  | cons y rest =>
    have hge : max 1 B < xs.length := by
      by_contra h
      have : xs.drop (max 1 B) = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt h)
      rw [this] at hdrop; cases hdrop
    have hlen : rest.length + 1 = xs.length - max 1 B := by
      have := congrArg List.length hdrop
      rw [List.length_drop, List.length_cons] at this
      omega
    have hih := strideTakePos_length_le (max 1 B - 1) xs.length rest
    have hstep : max 1 B - 1 + 1 = max 1 B := by omega
    rw [hstep] at hih
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end SeparatorPartition

/-! ### Exact Split/Merge Block-Size Potential & Epoch-Rebuild Potential Calculus -/

section AmortizationCalculus

/-- Absolute distance of a single part size `s` from the target size `B`. -/
@[expose] def sizeDist (B s : ℕ) : ℕ :=
  if B ≤ s then s - B else B - s

/-- Total block-size balance potential across a list of part sizes. -/
@[expose] def blockSizePot (B : ℕ) (sizes : List ℕ) : ℕ :=
  (sizes.map (sizeDist B)).sum

/-- Inserting or deleting one element changes `sizeDist B` by at most `1`. -/
theorem sizeDist_succ_le (B s : ℕ) : sizeDist B (s + 1) ≤ sizeDist B s + 1 := by
  unfold sizeDist; split_ifs <;> omega

theorem sizeDist_pred_le (B s : ℕ) : sizeDist B (s - 1) ≤ sizeDist B s + 1 := by
  unfold sizeDist; split_ifs <;> omega

/-- Splitting a part of size `s ≥ 2 * B` into `s / 2` and `s - s / 2` releases at least `B` units
of potential. -/
theorem sizeDist_split_drop {B s : ℕ} (hs : 2 * B ≤ s) :
    sizeDist B (s / 2) + sizeDist B (s - s / 2) + B ≤ sizeDist B s := by
  unfold sizeDist
  split_ifs <;> omega

/-- Merging two parts of sizes `s₁, s₂` with `s₁ + s₂ ≤ B` releases exactly `B` units of
potential. -/
theorem sizeDist_merge_drop {B s₁ s₂ : ℕ} (hsum : s₁ + s₂ ≤ B) :
    sizeDist B (s₁ + s₂) + B ≤ sizeDist B s₁ + sizeDist B s₂ := by
  unfold sizeDist
  split_ifs <;> omega

/-- Adjacent-pair size invariant: in any list of part sizes where every adjacent pair has at least
one part of size `≥ L` (`L ≥ 1`), the number of parts is at most `2 * (sizes.sum / L) + 1`. -/
theorem length_le_of_adjacent_ge {L : ℕ} (hL : 1 ≤ L) :
    ∀ sizes : List ℕ,
      (∀ i (hi : i + 1 < sizes.length), L ≤ sizes[i] ∨ L ≤ sizes[i + 1]) →
      sizes.length ≤ 2 * (sizes.sum / L) + 1 := by
  intro sizes
  match sizes with
  | [] => intro _; simp
  | [a] => intro _; simp
  | a :: b :: rest =>
    intro hadj
    have hab : L ≤ a ∨ L ≤ b := hadj 0 (by simp)
    have hrest : ∀ i (hi : i + 1 < rest.length), L ≤ rest[i] ∨ L ≤ rest[i + 1] := by
      intro i hi
      have h := hadj (i + 2) (by simp; omega)
      simpa using h
    have ih := length_le_of_adjacent_ge hL rest hrest
    have hsum_ab : L ≤ a + b := by omega
    have hdiv : (rest.sum / L) + 1 ≤ (a + (b + rest.sum)) / L := by
      have h1 : (rest.sum + L) / L = rest.sum / L + 1 := Nat.add_div_right _ (by omega)
      rw [← h1]
      exact Nat.div_le_div_right (by omega)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Epoch drift potential `|curN - epochN|`. -/
@[expose] def epochDrift (epochN curN : ℕ) : ℕ :=
  if epochN ≤ curN then curN - epochN else epochN - curN

/-- Explicit branch characterization of `epochDrift`. -/
theorem epochDrift_eq (epochN curN : ℕ) :
    epochDrift epochN curN = if epochN ≤ curN then curN - epochN else epochN - curN := rfl

theorem epochDrift_self (n : ℕ) : epochDrift n n = 0 := by
  simp [epochDrift]

theorem epochDrift_succ_le (epochN curN : ℕ) :
    epochDrift epochN (curN + 1) ≤ epochDrift epochN curN + 1 := by
  unfold epochDrift; split_ifs <;> omega

theorem epochDrift_pred_le (epochN curN : ℕ) :
    epochDrift epochN (curN - 1) ≤ epochDrift epochN curN + 1 := by
  unfold epochDrift; split_ifs <;> omega

/-- Whenever `curN` leaves `[epochN / 2, 2 * epochN]` (for `epochN ≥ 2`), `epochDrift` is at
least `epochN / 2`, paying for a full rebuild of size `curN ≤ 2 * epochN + 1`. -/
theorem epochDrift_ge_of_out_of_range {epochN curN : ℕ}
    (hout : curN < epochN / 2 ∨ 2 * epochN < curN) :
    epochN / 2 ≤ epochDrift epochN curN := by
  unfold epochDrift
  split_ifs <;> omega

/-- General epoch-trigger amortization inequality: if a full rebuild of `curN` elements costs at
most `R * curN + C₀` and triggers only when `curN < epochN / 2` or `2 * epochN < curN` (from a
previous `curN_prev ∈ [epochN / 2, 2 * epochN]`, so `curN ≤ 2 * epochN + 1`), then multiplying
`epochDrift` by `7 * R + 2 * C₀` pays the entire rebuild cost. -/
theorem epoch_rebuild_amortized {epochN curN R C₀ : ℕ}
    (hE : 2 ≤ epochN) (hcur : curN ≤ 2 * epochN + 1)
    (hout : curN < epochN / 2 ∨ 2 * epochN < curN) :
    R * curN + C₀ ≤ (7 * R + 2 * C₀) * epochDrift epochN curN := by
  have hdrift : epochN / 2 ≤ epochDrift epochN curN := epochDrift_ge_of_out_of_range hout
  have hpos : 1 ≤ epochN / 2 := by omega
  have hcur_le : curN ≤ 7 * (epochN / 2) := by omega
  have h1 : R * curN ≤ 7 * R * (epochN / 2) := by
    calc R * curN ≤ R * (7 * (epochN / 2)) := Nat.mul_le_mul_left R hcur_le
      _ = 7 * R * (epochN / 2) := by ring
  have h2 : C₀ ≤ 2 * C₀ * (epochN / 2) := by
    calc C₀ = C₀ * 1 := (Nat.mul_one C₀).symm
      _ ≤ C₀ * (2 * (epochN / 2)) := Nat.mul_le_mul_left C₀ (by omega)
      _ = 2 * C₀ * (epochN / 2) := by ring
  calc R * curN + C₀
      ≤ (7 * R + 2 * C₀) * (epochN / 2) := by linarith
    _ ≤ (7 * R + 2 * C₀) * epochDrift epochN curN := Nat.mul_le_mul_left _ hdrift

end AmortizationCalculus

end Papers.arxiv_2203_14310
