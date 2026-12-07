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

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import CslibFrontier.DataStructure.StateTransition
import Mathlib.Data.List.TakeDrop

/-!
# Core Definitions for Text Indexing and Pattern Matching with Ephemeral Edits

Core definitions, ephemeral edit semantics, occurrence-type classification (Types 1–6),
prefix-suffix occurrence reduction, arithmetic progressions, step-counted computation (`CostM`),
and `Cslib.DataStructure.StateTransitionSpec` specifications for Solon P. Pissis,
*Text Indexing and Pattern Matching with Ephemeral Edits* (`arXiv:2508.05124`).

## Main definitions

* `IsOccurrence`, `occList`, `occCount`: exact pattern occurrences in strings, bridged directly to
  `Cslib.Algorithms.Lean.KMP.kmpMatchesList` and `Cslib.Algorithms.Lean.SuffixArray.occurrences`.
* `longestPrefixEndingAt`, `longestSuffixStartingAt`: longest prefix of `P` occurring as a suffix
  of `U` and longest suffix of `P` occurring as a prefix of `V`.
* `EditOp`, `EditOp.Valid`, `EditOp.apply`, `IsEphemeralSeq`: ephemeral substring insertions,
  block deletions, and substitutions (Section 1 & Section 3.3).
* `OccType`, `classifyOcc`: partition of occurrences after an edit into Types 1–6 (Section 3.3).
* `ArithProg`, `ArithProg.restrictRange`: compact `O(1)` representation of arithmetic progressions.
* `CostM`: structurally step-counted computation monad.
* `ephemeralBlockDelSpec`, `ephemeralEditSpec`, `ephemeralIndexingSpec`: formal
  `Cslib.DataStructure.StateTransitionSpec` contracts for Theorems 1–3.

## Main results

* `occType_partition`, `occType_of_delete`: exact classification of occurrences into Types 1–6
  (Types 1, 2, 5 for deletions).
* `isOccurrence_boundary_iff_prefixSuffix`: bijection between boundary-crossing occurrences of `P`
  in `U ++ V` and occurrences of `P` in `P.take a ++ P.drop (m - b)`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.DataStructure

universe u v

/-! ## Pattern Occurrences -/

/-- Pattern `P` occurs at starting position `pos` in text `T`. -/
@[expose] def IsOccurrence {α : Type u} (P T : List α) (pos : ℕ) : Prop :=
  pos + P.length ≤ T.length ∧ P <+: T.drop pos

theorem isOccurrence_iff {α : Type u} {P T : List α} {pos : ℕ} :
    IsOccurrence P T pos ↔ pos + P.length ≤ T.length ∧ P <+: T.drop pos := Iff.rfl

/-- Equivalent characterization of `IsOccurrence` by `take`/`drop`. -/
theorem isOccurrence_iff_extract {α : Type u} {P T : List α} {pos : ℕ} :
    IsOccurrence P T pos ↔ pos + P.length ≤ T.length ∧ (T.drop pos).take P.length = P := by
  constructor
  · rintro ⟨hlen, ⟨rest, hrest⟩⟩
    refine ⟨hlen, ?_⟩
    rw [← hrest, List.take_left]
  · rintro ⟨hlen, htake⟩
    refine ⟨hlen, (T.drop pos).drop P.length, ?_⟩
    conv_lhs => arg 1; rw [← htake]
    exact List.take_append_drop P.length (T.drop pos)

/-- Equivalent characterization via `kmpMatchesList` from `CslibFrontier`. -/
theorem mem_kmpMatchesList_iff_isOccurrence {α : Type u} [DecidableEq α]
    (P T : List α) (pos : ℕ) :
    pos ∈ kmpMatchesList P T ↔ IsOccurrence P T pos := by
  rw [mem_kmpMatchesList_iff, isOccurrence_iff]
  constructor
  · rintro ⟨_, hpref⟩
    have hle := hpref.length_le
    rw [List.length_drop] at hle
    exact ⟨by omega, hpref⟩
  · rintro ⟨hlen, hpref⟩
    exact ⟨by omega, hpref⟩

/-- Sorted, duplicate-free list of all starting positions where `P` occurs in `T`. -/
@[expose] def occList {α : Type u} [DecidableEq α] (P T : List α) : List ℕ :=
  kmpMatchesList P T

/-- Number of occurrences `Occ` of `P` in `T`. -/
@[expose] def occCount {α : Type u} [DecidableEq α] (P T : List α) : ℕ :=
  (occList P T).length

theorem mem_occList_iff {α : Type u} [DecidableEq α] (P T : List α) (pos : ℕ) :
    pos ∈ occList P T ↔ IsOccurrence P T pos :=
  mem_kmpMatchesList_iff_isOccurrence P T pos

theorem pairwise_lt_occList {α : Type u} [DecidableEq α] (P T : List α) :
    (occList P T).Pairwise (· < ·) :=
  pairwise_lt_kmpMatchesList P T

theorem nodup_occList {α : Type u} [DecidableEq α] (P T : List α) :
    (occList P T).Nodup :=
  nodup_kmpMatchesList P T

/-- Bridge to `Cslib.Algorithms.Lean.SuffixArray.occurrences` for nonempty patterns. -/
theorem mem_saOccurrences_iff_isOccurrence {α : Type u} [LinearOrder α]
    {T : List α} {sa : List ℕ} (hsa : IsSuffixArray T sa) {P : List α} (hP : 0 < P.length)
    {pos : ℕ} :
    pos ∈ Cslib.Algorithms.Lean.SuffixArray.occurrences T sa P ↔ IsOccurrence P T pos := by
  rw [mem_occurrences hsa P, isOccurrence_iff]
  constructor
  · rintro ⟨_, hpref⟩
    have hle := hpref.length_le
    rw [List.length_drop] at hle
    exact ⟨by omega, hpref⟩
  · rintro ⟨hlen, hpref⟩
    exact ⟨by omega, hpref⟩

/-- A list `L` faithfully reports all occurrences of `P` in `T` (duplicate-free, exact set). -/
@[expose] def ReportsOccurrences {α : Type u} (P T : List α) (L : List ℕ) : Prop :=
  L.Nodup ∧ ∀ pos, pos ∈ L ↔ IsOccurrence P T pos

theorem reportsOccurrences_occList {α : Type u} [DecidableEq α] (P T : List α) :
    ReportsOccurrences P T (occList P T) :=
  ⟨nodup_occList P T, mem_occList_iff P T⟩

theorem ReportsOccurrences.length_eq_occCount {α : Type u} [DecidableEq α]
    {P T : List α} {L : List ℕ} (h : ReportsOccurrences P T L) :
    L.length = occCount P T := by
  have hperm : L.Perm (occList P T) :=
    (List.perm_ext_iff_of_nodup h.1 (nodup_occList P T)).mpr fun pos => by
      rw [h.2, mem_occList_iff]
  exact hperm.length_eq

/-- Reversing `P` and `T` reflects occurrences. -/
theorem isOccurrence_reverse_iff {α : Type u} {P T : List α} {pos : ℕ} :
    IsOccurrence P.reverse T.reverse pos ↔
      pos + P.length ≤ T.length ∧ IsOccurrence P T (T.length - (pos + P.length)) := by
  simp only [isOccurrence_iff_extract, List.length_reverse]
  constructor
  · rintro ⟨hlen, htake⟩
    refine ⟨hlen, by omega, ?_⟩
    have h1 : ((T.reverse.drop pos).take P.length).reverse = P := by
      rw [htake, List.reverse_reverse]
    rw [List.reverse_take, List.reverse_drop, List.reverse_reverse, List.length_reverse] at h1
    have hlen_d : (T.reverse.drop pos).length = T.length - pos := by simp
    rw [hlen_d] at h1
    have hsub : T.length - pos - P.length = T.length - (pos + P.length) := by omega
    have htake_drop : (T.take (T.length - pos)).drop (T.length - (pos + P.length)) =
        (T.drop (T.length - (pos + P.length))).take P.length := by
      rw [List.drop_take]
      congr 1
      omega
    rw [← htake_drop, ← hsub]
    exact h1
  · rintro ⟨hlen, _, htake⟩
    refine ⟨hlen, ?_⟩
    have hrev : ((T.drop (T.length - (pos + P.length))).take P.length).reverse = P.reverse :=
      congrArg List.reverse htake
    rw [← hrev]
    have htake_drop : (T.drop (T.length - (pos + P.length))).take P.length =
        (T.take (T.length - pos)).drop (T.length - (pos + P.length)) := by
      rw [List.drop_take]
      congr 1
      omega
    rw [htake_drop, List.reverse_drop, List.reverse_take]
    have hsub : T.length - (T.length - pos) = pos := by omega
    have hsub2 : (T.take (T.length - pos)).length - (T.length - (pos + P.length)) = P.length := by
      rw [List.length_take]
      omega
    rw [hsub, hsub2]

/-! ## Longest Prefix-Suffix and Suffix-Prefix Matches -/

/-- Length of the longest prefix of `P` that occurs as a suffix of `U`. -/
@[expose] def longestPrefixEndingAt {α : Type u} [DecidableEq α] (P U : List α) : ℕ :=
  maxPrefixSuffixUpTo P U P.length

/-- Length of the longest suffix of `P` that occurs as a prefix of `V`. -/
@[expose] def longestSuffixStartingAt {α : Type u} [DecidableEq α] (P V : List α) : ℕ :=
  longestPrefixEndingAt P.reverse V.reverse

theorem longestSuffixStartingAt_eq_reverse {α : Type u} [DecidableEq α] (P V : List α) :
    longestSuffixStartingAt P V = longestPrefixEndingAt P.reverse V.reverse := rfl

theorem longestPrefixEndingAt_le_length {α : Type u} [DecidableEq α] (P U : List α) :
    longestPrefixEndingAt P U ≤ P.length :=
  maxPrefixSuffixUpTo_le_length P U P.length

theorem take_longestPrefixEndingAt_isSuffix {α : Type u} [DecidableEq α] (P U : List α) :
    P.take (longestPrefixEndingAt P U) <:+ U :=
  take_maxPrefixSuffixUpTo_isSuffix P U P.length

theorem longestPrefixEndingAt_le_right {α : Type u} [DecidableEq α] (P U : List α) :
    longestPrefixEndingAt P U ≤ U.length := by
  have h := (take_longestPrefixEndingAt_isSuffix P U).length_le
  rw [List.length_take] at h
  have hle := longestPrefixEndingAt_le_length P U
  omega

theorem le_longestPrefixEndingAt {α : Type u} [DecidableEq α] {P U : List α} {k : ℕ}
    (hk : k ≤ P.length) (hsuf : P.take k <:+ U) :
    k ≤ longestPrefixEndingAt P U :=
  le_maxPrefixSuffixUpTo hk hk hsuf

theorem longestSuffixStartingAt_le_length {α : Type u} [DecidableEq α] (P V : List α) :
    longestSuffixStartingAt P V ≤ P.length := by
  simpa [longestSuffixStartingAt] using longestPrefixEndingAt_le_length P.reverse V.reverse

theorem drop_longestSuffixStartingAt_isPrefix {α : Type u} [DecidableEq α] (P V : List α) :
    P.drop (P.length - longestSuffixStartingAt P V) <+: V := by
  have h := take_longestPrefixEndingAt_isSuffix P.reverse V.reverse
  rw [← List.reverse_prefix, List.reverse_reverse] at h
  rw [List.reverse_take, List.length_reverse, List.reverse_reverse] at h
  have hle : longestSuffixStartingAt P V ≤ P.length := longestSuffixStartingAt_le_length P V
  simpa [longestSuffixStartingAt, Nat.min_eq_left hle] using h

theorem longestSuffixStartingAt_le_right {α : Type u} [DecidableEq α] (P V : List α) :
    longestSuffixStartingAt P V ≤ V.length := by
  have h := (drop_longestSuffixStartingAt_isPrefix P V).length_le
  rw [List.length_drop] at h
  have hle := longestSuffixStartingAt_le_length P V
  omega

theorem le_longestSuffixStartingAt {α : Type u} [DecidableEq α] {P V : List α} {k : ℕ}
    (hk : k ≤ P.length) (hpref : P.drop (P.length - k) <+: V) :
    k ≤ longestSuffixStartingAt P V := by
  apply le_longestPrefixEndingAt (by simpa using hk)
  rw [← List.reverse_prefix, List.reverse_reverse, List.reverse_take, List.length_reverse,
    List.reverse_reverse]
  exact hpref

/-- Characterization of `longestSuffixStartingAt P V` by maximal suffix-prefix match. -/
theorem eq_longestSuffixStartingAt_iff {α : Type u} [DecidableEq α] {P V : List α} {ℓ : ℕ} :
    ℓ = longestSuffixStartingAt P V ↔
      ℓ ≤ P.length ∧ P.drop (P.length - ℓ) <+: V ∧
      ∀ k, k ≤ P.length → P.drop (P.length - k) <+: V → k ≤ ℓ := by
  constructor
  · rintro rfl
    exact ⟨longestSuffixStartingAt_le_length P V,
      drop_longestSuffixStartingAt_isPrefix P V,
      fun k hk hp => le_longestSuffixStartingAt hk hp⟩
  · rintro ⟨hle, hp, hmax⟩
    exact Nat.le_antisymm (le_longestSuffixStartingAt hle hp)
      (hmax _ (longestSuffixStartingAt_le_length P V) (drop_longestSuffixStartingAt_isPrefix P V))

/-- Core prefix-suffix reduction (Sections 3–5): occurrences of `P` in `U ++ V` that cross or touch
the boundary at `U.length` correspond bijectively to occurrences of `P` in
`P.take a ++ P.drop (P.length - b)`, where `a = longestPrefixEndingAt P U` and
`b = longestSuffixStartingAt P V`. -/
theorem isOccurrence_boundary_iff_prefixSuffix {α : Type u} [DecidableEq α]
    (P U V : List α) {pos : ℕ} (hlo : pos ≤ U.length) (hhi : U.length ≤ pos + P.length) :
    IsOccurrence P (U ++ V) pos ↔
      U.length - longestPrefixEndingAt P U ≤ pos ∧
      IsOccurrence P (P.take (longestPrefixEndingAt P U) ++
          P.drop (P.length - longestSuffixStartingAt P V))
        (pos - (U.length - longestPrefixEndingAt P U)) := by
  set a := longestPrefixEndingAt P U
  set b := longestSuffixStartingAt P V
  have haP : a ≤ P.length := longestPrefixEndingAt_le_length P U
  have haU : a ≤ U.length := longestPrefixEndingAt_le_right P U
  have hbP : b ≤ P.length := longestSuffixStartingAt_le_length P V
  have hbV : b ≤ V.length := longestSuffixStartingAt_le_right P V
  have hUsuf : P.take a <:+ U := take_longestPrefixEndingAt_isSuffix P U
  have hVpref : P.drop (P.length - b) <+: V := drop_longestSuffixStartingAt_isPrefix P V
  have hUeq : U.drop (U.length - a) = P.take a := by
    obtain ⟨u0, hu0⟩ := hUsuf
    have hlen_u0 : u0.length = U.length - a := by
      have := congrArg List.length hu0
      rw [List.length_append, List.length_take, Nat.min_eq_left haP] at this
      omega
    rw [← hlen_u0, ← hu0, List.drop_left]
  have hVeq : V.take b = P.drop (P.length - b) := by
    obtain ⟨v0, hv0⟩ := hVpref
    have hlen_p : (P.drop (P.length - b)).length = b := by
      rw [List.length_drop]; omega
    rw [← hv0]
    conv_lhs => arg 1; rw [← hlen_p]
    exact List.take_left
  have hWindow : ((U ++ V).drop (U.length - a)).take (a + b) =
      P.take a ++ P.drop (P.length - b) := by
    rw [List.drop_append_of_le_length (by omega), hUeq, List.take_append]
    have hlen_pa : (P.take a).length = a := by rw [List.length_take]; omega
    rw [List.take_of_length_le (by omega), hlen_pa, Nat.add_sub_cancel_left, hVeq]
  constructor
  · intro hocc
    rw [isOccurrence_iff_extract] at hocc
    obtain ⟨hlen, htake⟩ := hocc
    rw [List.length_append] at hlen
    have hx_le_P : U.length - pos ≤ P.length := by omega
    have hUdrop : (U ++ V).drop pos = U.drop pos ++ V := List.drop_append_of_le_length hlo
    have hTakeSplit : ((U ++ V).drop pos).take P.length =
        U.drop pos ++ V.take (pos + P.length - U.length) := by
      rw [hUdrop, List.take_append, List.take_of_length_le (by rw [List.length_drop]; omega),
        List.length_drop]
      congr 2; omega
    have hPrefMatch : P.take (U.length - pos) = U.drop pos := by
      have h1 := congrArg (List.take (U.length - pos)) htake
      rw [hTakeSplit, List.take_append_of_le_length (by rw [List.length_drop]),
        List.take_of_length_le (by rw [List.length_drop])] at h1
      exact h1.symm
    have hSufMatch : P.drop (U.length - pos) = V.take (pos + P.length - U.length) := by
      have h1 := congrArg (List.drop (U.length - pos)) htake
      rw [hTakeSplit, List.drop_append_of_le_length (by rw [List.length_drop]),
        List.drop_of_length_le (by rw [List.length_drop]), List.nil_append] at h1
      exact h1.symm
    have hxa : U.length - pos ≤ a :=
      le_longestPrefixEndingAt hx_le_P (hPrefMatch ▸ List.drop_suffix pos U)
    have hyb : pos + P.length - U.length ≤ b := by
      apply le_longestSuffixStartingAt (by omega)
      have heq : P.length - (pos + P.length - U.length) = U.length - pos := by omega
      rw [heq, hSufMatch]
      exact List.take_prefix _ V
    have hpos_ge : U.length - a ≤ pos := by omega
    refine ⟨hpos_ge, ?_⟩
    rw [isOccurrence_iff_extract, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left haP]
    refine ⟨by omega, ?_⟩
    rw [← hWindow, List.drop_take, List.drop_drop, List.take_take]
    have hidx : U.length - a + (pos - (U.length - a)) = pos := by omega
    have hmin : min P.length (a + b - (pos - (U.length - a))) = P.length := by omega
    rw [hidx, hmin, htake]
  · rintro ⟨hpos_ge, hocc⟩
    rw [isOccurrence_iff_extract, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left haP] at hocc
    obtain ⟨hlen, htake⟩ := hocc
    rw [isOccurrence_iff_extract, List.length_append]
    refine ⟨by omega, ?_⟩
    rw [← hWindow, List.drop_take, List.drop_drop, List.take_take] at htake
    have hidx : U.length - a + (pos - (U.length - a)) = pos := by omega
    have hmin : min P.length (a + b - (pos - (U.length - a))) = P.length := by omega
    rwa [hidx, hmin] at htake

/-! ## Ephemeral Edit Operations -/

/-- An ephemeral edit operation on a text `T` (Theorems 1–3, Sections 1 and 3.3). -/
inductive EditOp (α : Type u) : Type u where
  /-- Insert string `S` after position `p` (`-1 ≤ p < |T|`). -/
  | insert (p : ℤ) (S : List α)
  /-- Delete fragment `T[q..p]` (`0 ≤ q ≤ p < |T|`). -/
  | delete (q p : ℕ)
  /-- Substitute fragment `T[p..p+|S|-1]` by `S` (`0 ≤ p ≤ |T| - |S|`). -/
  | substitute (p : ℕ) (S : List α)
  deriving DecidableEq, Repr

namespace EditOp

/-- Left prefix boundary `L`: `T.take L` is the unchanged prefix of `T` before the edit. -/
@[expose] def leftEnd {α : Type u} : EditOp α → ℕ
  | .insert p _ => (p + 1).toNat
  | .delete q _ => q
  | .substitute p _ => p

/-- Inserted/replacement substring `S` (empty for deletions). -/
@[expose] def midStr {α : Type u} : EditOp α → List α
  | .insert _ S => S
  | .delete _ _ => []
  | .substitute _ S => S

/-- Right suffix boundary `R`: `T.drop R` is the unchanged suffix of `T` after the edit. -/
@[expose] def rightStart {α : Type u} : EditOp α → ℕ
  | .insert p _ => (p + 1).toNat
  | .delete _ p => p + 1
  | .substitute p S => p + S.length

/-- Apply edit `e` to text `T` to obtain the edited text `T'`. -/
@[expose] def apply {α : Type u} (T : List α) (e : EditOp α) : List α :=
  T.take e.leftEnd ++ e.midStr ++ T.drop e.rightStart

@[simp] theorem apply_delete {α : Type u} (T : List α) (q p : ℕ) :
    (EditOp.delete q p).apply T = T.take q ++ T.drop (p + 1) := by
  simp [apply, leftEnd, midStr, rightStart]

theorem apply_eq_append {α : Type u} (T : List α) (e : EditOp α) :
    e.apply T = T.take e.leftEnd ++ e.midStr ++ T.drop e.rightStart := rfl

/-- Admissibility of edit `e` on a text of length `n` with length bound `ε` on
insertions/substitutions (Theorems 1 and 3). -/
@[expose] def Valid {α : Type u} (n ε : ℕ) : EditOp α → Prop
  | .insert p S => S.length ≤ ε ∧ -1 ≤ p ∧ p < n
  | .delete q p => q ≤ p ∧ p < n
  | .substitute p S => S.length ≤ ε ∧ p + S.length ≤ n

theorem valid_insert_iff {α : Type u} (n ε : ℕ) (p : ℤ) (S : List α) :
    (EditOp.insert p S).Valid n ε ↔ S.length ≤ ε ∧ -1 ≤ p ∧ p < n := Iff.rfl

/-- Whether `e` is a block deletion. -/
@[expose] def IsDeletion {α : Type u} : EditOp α → Prop
  | .delete _ _ => True
  | _ => False

/-- Whether every letter of `e.midStr` lies in `[0, σ)`. -/
@[expose] def AlphabetBounded (σ : ℕ) (e : EditOp ℕ) : Prop :=
  ∀ c ∈ e.midStr, c < σ

theorem leftEnd_le_rightStart {α : Type u} {n ε : ℕ} {e : EditOp α} (hv : e.Valid n ε) :
    e.leftEnd ≤ e.rightStart := by
  cases e with
  | insert p S => simp [leftEnd, rightStart]
  | delete q p =>
    obtain ⟨hqp, _⟩ := hv
    simp only [leftEnd, rightStart]; omega
  | substitute p S =>
    simp only [leftEnd, rightStart]; omega

theorem rightStart_le_len {α : Type u} {n ε : ℕ} {e : EditOp α} (hv : e.Valid n ε) :
    e.rightStart ≤ n := by
  cases e with
  | insert p S =>
    obtain ⟨_, hp1, hp2⟩ := hv
    simp only [rightStart]; omega
  | delete q p =>
    obtain ⟨_, hpn⟩ := hv
    simp only [rightStart]; omega
  | substitute p S =>
    obtain ⟨_, hps⟩ := hv
    simp only [rightStart]; omega

theorem leftEnd_le_len {α : Type u} {n ε : ℕ} {e : EditOp α} (hv : e.Valid n ε) :
    e.leftEnd ≤ n :=
  Nat.le_trans (leftEnd_le_rightStart hv) (rightStart_le_len hv)

theorem midStr_length_le {α : Type u} {n ε : ℕ} {e : EditOp α} (hv : e.Valid n ε) :
    e.midStr.length ≤ ε := by
  cases e with
  | insert p S => exact hv.1
  | delete q p => simp [midStr]
  | substitute p S => exact hv.1

theorem length_apply {α : Type u} {T : List α} {ε : ℕ} {e : EditOp α}
    (hv : e.Valid T.length ε) :
    (e.apply T).length = e.leftEnd + e.midStr.length + (T.length - e.rightStart) := by
  have hL := leftEnd_le_len hv
  simp only [apply, List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hL]

theorem apply_insert_eq {α : Type u} (T S : List α) (p : ℤ) :
    (EditOp.insert p S).apply T = T.take (p + 1).toNat ++ S ++ T.drop (p + 1).toNat := rfl

theorem apply_delete_eq {α : Type u} (T : List α) (q p : ℕ) :
    (EditOp.delete q p).apply T = T.take q ++ T.drop (p + 1) := by
  simp [apply, leftEnd, midStr, rightStart]

theorem apply_substitute_eq {α : Type u} (T S : List α) (p : ℕ) :
    (EditOp.substitute p S).apply T = T.take p ++ S ++ T.drop (p + S.length) := rfl

end EditOp

/-- An ephemeral edit sequence on text `T` (Abstract & Section 1): for every `k : ℕ`, step `2k`
constructs `T^{2k} = (edits k).apply T` and step `2k + 1` reverts it to `T`. -/
@[expose] def IsEphemeralSeq {α : Type u} (T : List α)
    (texts : ℕ → List α) (edits : ℕ → EditOp α) : Prop :=
  ∀ k : ℕ, texts (2 * k) = (edits k).apply T ∧ texts (2 * k + 1) = T

/-! ## Occurrence-Type Classification (Section 3.3, Types 1–6) -/

/-- The six occurrence types of a pattern `P` in `T' = U ++ S ++ V` (Section 3.3). -/
inductive OccType : Type where
  /-- Both start and end positions lie before the edit (`pos + m ≤ L`). -/
  | type1
  /-- Both start and end positions lie after the edit (`L + |S| ≤ pos`). -/
  | type2
  /-- Start is before the edit and end is within the edit (`pos < L`, `L < pos + m ≤ L + |S|`). -/
  | type3
  /-- Start is within the edit and end is after the edit
  (`L ≤ pos < L + |S|`, `L + |S| < pos + m`). -/
  | type4
  /-- Start is before the edit and end is after the edit (`pos < L`, `L + |S| < pos + m`). -/
  | type5
  /-- Both start and end positions lie within the edit (`L ≤ pos`, `pos + m ≤ L + |S|`). -/
  | type6
  deriving DecidableEq, Repr

/-- Classify a starting position `pos` of a pattern of length `m` relative to an edit spanning
positions `[L, L + sLen)` in `T' = U ++ S ++ V`. -/
@[expose] def classifyOcc (L sLen m pos : ℕ) : OccType :=
  if pos + m ≤ L then .type1
  else if L + sLen ≤ pos then .type2
  else if pos < L then
    if pos + m ≤ L + sLen then .type3 else .type5
  else
    if pos + m ≤ L + sLen then .type6 else .type4

/-- Characterization of each occurrence type. -/
theorem classifyOcc_spec (L sLen m pos : ℕ) :
    match classifyOcc L sLen m pos with
    | .type1 => pos + m ≤ L
    | .type2 => L + sLen ≤ pos
    | .type3 => pos < L ∧ L < pos + m ∧ pos + m ≤ L + sLen
    | .type4 => L ≤ pos ∧ pos < L + sLen ∧ L + sLen < pos + m
    | .type5 => pos < L ∧ L + sLen < pos + m
    | .type6 => L ≤ pos ∧ pos + m ≤ L + sLen := by
  unfold classifyOcc
  split_ifs with h1 h2 h3 h4 h5
  · exact h1
  · exact h2
  · exact ⟨h3, by omega, h4⟩
  · exact ⟨h3, by omega⟩
  · exact ⟨by omega, h5⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- For deletions (`sLen = 0`), only Types 1, 2, and 5 occur (Section 3.3 & Section 4.2). -/
theorem classifyOcc_of_sLen_zero (L m pos : ℕ) :
    classifyOcc L 0 m pos = .type1 ∨
    classifyOcc L 0 m pos = .type2 ∨
    classifyOcc L 0 m pos = .type5 := by
  unfold classifyOcc
  split_ifs with h1 h2 h3 h4 h5
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · omega
  · exact Or.inr (Or.inr rfl)
  · omega
  · omega

/-- Type 1 occurrences in `U ++ S ++ V` are exact occurrences in `U`. -/
theorem isOccurrence_type1_iff {α : Type u} {P U S V : List α} {pos : ℕ}
    (h1 : pos + P.length ≤ U.length) :
    IsOccurrence P (U ++ S ++ V) pos ↔ IsOccurrence P U pos := by
  simp only [isOccurrence_iff_extract, List.length_append]
  constructor
  · rintro ⟨_, htake⟩
    refine ⟨h1, ?_⟩
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)] at htake
    exact htake
  · rintro ⟨_, htake⟩
    refine ⟨by omega, ?_⟩
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact htake

/-- Type 2 occurrences in `U ++ S ++ V` are exact shifted occurrences in `V`. -/
theorem isOccurrence_type2_iff {α : Type u} {P U S V : List α} {pos : ℕ}
    (h2 : U.length + S.length ≤ pos) :
    IsOccurrence P (U ++ S ++ V) pos ↔ IsOccurrence P V (pos - (U.length + S.length)) := by
  simp only [isOccurrence_iff_extract, List.length_append]
  have hlenUS : (U ++ S).length = U.length + S.length := List.length_append
  have hdrop : (U ++ S ++ V).drop pos = V.drop (pos - (U.length + S.length)) := by
    rw [List.drop_append, hlenUS, List.drop_of_length_le (by omega), List.nil_append]
  rw [hdrop]
  constructor
  · rintro ⟨hlen, htake⟩; exact ⟨by omega, htake⟩
  · rintro ⟨hlen, htake⟩; exact ⟨by omega, htake⟩

/-- Type 3 occurrences in `U ++ S ++ V` are exact occurrences in `U ++ S`. -/
theorem isOccurrence_type3_iff {α : Type u} {P U S V : List α} {pos : ℕ}
    (h3 : pos + P.length ≤ U.length + S.length) :
    IsOccurrence P (U ++ S ++ V) pos ↔ IsOccurrence P (U ++ S) pos := by
  simp only [isOccurrence_iff_extract, List.length_append]
  have hlenUS : (U ++ S).length = U.length + S.length := List.length_append
  constructor
  · rintro ⟨_, htake⟩
    refine ⟨h3, ?_⟩
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hlenUS]; omega)] at htake
    exact htake
  · rintro ⟨_, htake⟩
    refine ⟨by omega, ?_⟩
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, hlenUS]; omega)]
    exact htake

/-- Type 4 occurrences in `U ++ S ++ V` are exact shifted occurrences in `S ++ V`. -/
theorem isOccurrence_type4_iff {α : Type u} {P U S V : List α} {pos : ℕ}
    (h4 : U.length ≤ pos) :
    IsOccurrence P (U ++ S ++ V) pos ↔ IsOccurrence P (S ++ V) (pos - U.length) := by
  simp only [isOccurrence_iff_extract, List.length_append]
  rw [List.append_assoc, List.drop_append, List.drop_of_length_le h4, List.nil_append]
  constructor
  · rintro ⟨hlen, htake⟩; exact ⟨by omega, htake⟩
  · rintro ⟨hlen, htake⟩; exact ⟨by omega, htake⟩

/-- Type 6 occurrences in `U ++ S ++ V` are exact shifted occurrences in `S`. -/
theorem isOccurrence_type6_iff {α : Type u} {P U S V : List α} {pos : ℕ}
    (hlo : U.length ≤ pos) (hhi : pos + P.length ≤ U.length + S.length) :
    IsOccurrence P (U ++ S ++ V) pos ↔ IsOccurrence P S (pos - U.length) := by
  rw [isOccurrence_type4_iff hlo]
  simp only [isOccurrence_iff_extract, List.length_append]
  constructor
  · rintro ⟨_, htake⟩
    refine ⟨by omega, ?_⟩
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)] at htake
    exact htake
  · rintro ⟨_, htake⟩
    refine ⟨by omega, ?_⟩
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact htake

/-! ## Compact Arithmetic Progressions -/

/-- A compact `O(1)`-size representation of an arithmetic progression
`{ start + k * step | 0 ≤ k < count }` (Theorem 4 / `PrefSuf`). -/
@[ext] structure ArithProg where
  /-- First element of the progression (when `count > 0`). -/
  start : ℕ
  /-- Common difference between consecutive elements. -/
  step : ℕ
  /-- Number of elements in the progression. -/
  count : ℕ
  deriving DecidableEq, Repr

namespace ArithProg

/-- The empty arithmetic progression. -/
@[expose] def empty : ArithProg := ⟨0, 1, 0⟩

@[simp] theorem empty_start : empty.start = 0 := rfl
@[simp] theorem empty_step : empty.step = 1 := rfl
@[simp] theorem empty_count : empty.count = 0 := rfl

/-- A singleton arithmetic progression `{x}`. -/
@[expose] def singleton (x : ℕ) : ArithProg := ⟨x, 1, 1⟩

@[simp] theorem singleton_start (x : ℕ) : (singleton x).start = x := rfl
@[simp] theorem singleton_step (x : ℕ) : (singleton x).step = 1 := rfl
@[simp] theorem singleton_count (x : ℕ) : (singleton x).count = 1 := rfl

/-- Materialize an `ArithProg` as its list of elements in ascending order. -/
@[expose] def toList (ap : ArithProg) : List ℕ :=
  (List.range ap.count).map fun k => ap.start + k * ap.step

theorem toList_eq_map_range (ap : ArithProg) :
    ap.toList = (List.range ap.count).map fun k => ap.start + k * ap.step := rfl

@[simp] theorem toList_empty : empty.toList = [] := rfl

@[simp] theorem toList_singleton (x : ℕ) : (singleton x).toList = [x] := rfl

theorem toList_eq_nil_of_count_zero {ap : ArithProg} (h : ap.count = 0) : ap.toList = [] := by
  simp [toList, h]

theorem length_toList (ap : ArithProg) : ap.toList.length = ap.count := by
  simp [toList]

theorem mem_toList_iff (ap : ArithProg) (x : ℕ) :
    x ∈ ap.toList ↔ ∃ k < ap.count, x = ap.start + k * ap.step := by
  simp [toList, eq_comm]

theorem pairwise_lt_toList {ap : ArithProg} (hstep : ap.count ≤ 1 ∨ 0 < ap.step) :
    ap.toList.Pairwise (· < ·) := by
  rw [toList, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => ?_
  rw [List.mem_range] at ha hb
  rcases hstep with hc | hs
  · omega
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hs) ap.start

theorem nodup_toList {ap : ArithProg} (hstep : ap.count ≤ 1 ∨ 0 < ap.step) :
    ap.toList.Nodup :=
  (pairwise_lt_toList hstep).imp Nat.ne_of_lt

/-- Shift every element of `ap` by `+ offset` in `O(1)` time. -/
@[expose] def shift (ap : ArithProg) (offset : ℕ) : ArithProg :=
  ⟨ap.start + offset, ap.step, ap.count⟩

theorem mem_shift_toList_iff (ap : ArithProg) (offset x : ℕ) :
    x ∈ (ap.shift offset).toList ↔ ∃ y ∈ ap.toList, x = y + offset := by
  simp only [shift, mem_toList_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨ap.start + k * ap.step, ⟨k, hk, rfl⟩, by omega⟩
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by omega⟩

/-- Restrict an arithmetic progression (with `count ≤ 1 ∨ 0 < step`) to the closed interval
`[lo, hi]` in `O(1)` arithmetic operations. -/
@[expose] def restrictRange (ap : ArithProg) (lo hi : ℕ) : ArithProg :=
  if ap.count = 0 ∨ hi < lo then
    empty
  else if ap.count = 1 then
    if lo ≤ ap.start ∧ ap.start ≤ hi then singleton ap.start else empty
  else if ap.step = 0 then
    empty
  else if hi < ap.start then
    empty
  else
    let kMin := if lo ≤ ap.start then 0 else (lo - ap.start + ap.step - 1) / ap.step
    let kMax := min (ap.count - 1) ((hi - ap.start) / ap.step)
    if kMin ≤ kMax then
      ⟨ap.start + kMin * ap.step, ap.step, kMax - kMin + 1⟩
    else
      empty

theorem mem_restrictRange_iff {ap : ArithProg} (hstep : ap.count ≤ 1 ∨ 0 < ap.step)
    (lo hi x : ℕ) :
    x ∈ (ap.restrictRange lo hi).toList ↔ x ∈ ap.toList ∧ lo ≤ x ∧ x ≤ hi := by
  unfold restrictRange
  by_cases h0 : ap.count = 0 ∨ hi < lo
  · simp only [h0, ↓reduceIte]
    rcases h0 with hc | hhl
    · simp [empty, toList, hc]
    · simp only [empty, toList, List.range_zero, List.map_nil, List.not_mem_nil, false_iff,
        not_and]
      intro _ h1 h2; omega
  · simp only [h0, ↓reduceIte]
    push Not at h0
    obtain ⟨hc0, hlo_hi⟩ := h0
    by_cases h1 : ap.count = 1
    · simp only [h1, ↓reduceIte]
      split_ifs with hbounds
      · simp only [singleton, mem_toList_iff, h1]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨⟨0, by omega, by simp⟩, by simpa using hbounds.1, by simpa using hbounds.2⟩
        · rintro ⟨⟨k, hk, rfl⟩, _, _⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨0, by omega, by simp⟩
      · simp only [empty, mem_toList_iff, Nat.not_lt_zero, false_and, exists_false, false_iff,
          not_and]
        rintro ⟨k, hk, rfl⟩ hlo_x hhi_x
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.zero_mul, Nat.add_zero] at hlo_x hhi_x
        exact hbounds ⟨hlo_x, hhi_x⟩
    · simp only [h1, ↓reduceIte]
      have hpos : 0 < ap.step := hstep.resolve_left (by omega)
      have hne0 : ap.step ≠ 0 := Nat.ne_of_gt hpos
      simp only [hne0, ↓reduceIte]
      by_cases hhi_s : hi < ap.start
      · simp only [hhi_s, ↓reduceIte, empty, mem_toList_iff, Nat.not_lt_zero, false_and,
          exists_false, false_iff, not_and]
        rintro ⟨k, _, rfl⟩ _ hxhi
        omega
      · simp only [hhi_s, ↓reduceIte]
        push Not at hhi_s
        set kMin := if lo ≤ ap.start then 0 else (lo - ap.start + ap.step - 1) / ap.step
        set kMax := min (ap.count - 1) ((hi - ap.start) / ap.step)
        have hkMin_iff : ∀ k : ℕ, kMin ≤ k ↔ lo ≤ ap.start + k * ap.step := by
          intro k
          by_cases hls : lo ≤ ap.start
          · simp only [kMin, hls, ↓reduceIte, Nat.zero_le, true_iff]; omega
          · simp only [kMin, hls, ↓reduceIte]
            have hlt : ap.start < lo := Nat.lt_of_not_le hls
            constructor
            · intro hk
              have hdiv : lo - ap.start + ap.step - 1 < (k + 1) * ap.step :=
                (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_of_le hk)
              rw [Nat.add_mul, Nat.one_mul] at hdiv
              omega
            · intro hle
              have hle'' : lo - ap.start + ap.step - 1 < (k + 1) * ap.step := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have hlt_div : (lo - ap.start + ap.step - 1) / ap.step < k + 1 :=
                (Nat.div_lt_iff_lt_mul hpos).mpr hle''
              omega
        have hkMax_iff : ∀ k : ℕ, k ≤ kMax ↔ k < ap.count ∧ ap.start + k * ap.step ≤ hi := by
          intro k
          simp only [kMax, le_min_iff, Nat.le_div_iff_mul_le hpos]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
        change x ∈ (if kMin ≤ kMax then
            { start := ap.start + kMin * ap.step, step := ap.step, count := kMax - kMin + 1 }
          else empty).toList ↔ x ∈ ap.toList ∧ lo ≤ x ∧ x ≤ hi
        split_ifs with hvalid
        · simp only [mem_toList_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            have hadd_eq : ap.start + kMin * ap.step + j * ap.step =
                ap.start + (kMin + j) * ap.step := by
              rw [Nat.add_mul, Nat.add_assoc]
            rw [hadd_eq]
            refine ⟨⟨kMin + j, ?_, rfl⟩, ?_, ?_⟩
            · have := (hkMax_iff (kMin + j)).mp (by omega)
              exact this.1
            · exact (hkMin_iff (kMin + j)).mp (by omega)
            · have := (hkMax_iff (kMin + j)).mp (by omega)
              exact this.2
          · rintro ⟨⟨k, hk, rfl⟩, hlo_x, hhi_x⟩
            have hk1 : kMin ≤ k := (hkMin_iff k).mpr hlo_x
            have hk2 : k ≤ kMax := (hkMax_iff k).mpr ⟨hk, hhi_x⟩
            refine ⟨k - kMin, by omega, ?_⟩
            have hadd : kMin + (k - kMin) = k := by omega
            calc ap.start + k * ap.step
                = ap.start + (kMin + (k - kMin)) * ap.step := by rw [hadd]
              _ = ap.start + kMin * ap.step + (k - kMin) * ap.step := by
                rw [Nat.add_mul, Nat.add_assoc]
        · simp only [empty, mem_toList_iff, Nat.not_lt_zero, false_and, exists_false, false_iff,
            not_and]
          rintro ⟨k, hk, rfl⟩ hlo_x hhi_x
          have hk1 : kMin ≤ k := (hkMin_iff k).mpr hlo_x
          have hk2 : k ≤ kMax := (hkMax_iff k).mpr ⟨hk, hhi_x⟩
          omega

theorem restrictRange_step_valid {ap : ArithProg} (hstep : ap.count ≤ 1 ∨ 0 < ap.step)
    (lo hi : ℕ) :
    (ap.restrictRange lo hi).count ≤ 1 ∨ 0 < (ap.restrictRange lo hi).step := by
  unfold restrictRange
  by_cases h0 : ap.count = 0 ∨ hi < lo
  · simp [h0, empty]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : ap.count = 1
    · simp only [h1, ↓reduceIte]
      split_ifs <;> simp [singleton, empty]
    · simp only [h1, ↓reduceIte]
      have hpos : 0 < ap.step := hstep.resolve_left (by omega)
      have hne0 : ap.step ≠ 0 := Nat.ne_of_gt hpos
      simp only [hne0, ↓reduceIte]
      by_cases hhi : hi < ap.start
      · simp [hhi, empty]
      · simp only [hhi, ↓reduceIte]
        set kMin := if lo ≤ ap.start then 0 else (lo - ap.start + ap.step - 1) / ap.step
        set kMax := min (ap.count - 1) ((hi - ap.start) / ap.step)
        change (if kMin ≤ kMax then
            { start := ap.start + kMin * ap.step, step := ap.step, count := kMax - kMin + 1 }
          else empty).count ≤ 1 ∨
          0 < (if kMin ≤ kMax then
            { start := ap.start + kMin * ap.step, step := ap.step, count := kMax - kMin + 1 }
          else empty).step
        split_ifs
        · exact Or.inr hpos
        · exact Or.inl (by simp [empty])

end ArithProg

/-! ## Step-Counted Computation Monad -/

/-- A structurally step-counted computation returning a value `val : α` and its exact primitive
RAM operation count `cost : ℕ`. Every algorithmic step explicitly increments `cost`. -/
@[ext] structure CostM (α : Type u) : Type u where
  /-- The computed output value. -/
  val : α
  /-- The exact number of primitive RAM operations charged during execution. -/
  cost : ℕ
  deriving DecidableEq, Repr

namespace CostM

/-- Return a value with zero additional steps. -/
@[expose] def pure {α : Type u} (a : α) : CostM α := ⟨a, 0⟩

/-- Sequentially compose two step-counted computations, summing their costs. -/
@[expose] def bind {α : Type u} {β : Type v} (m : CostM α) (f : α → CostM β) : CostM β :=
  let r := f m.val
  ⟨r.val, m.cost + r.cost⟩

/-- Charge `k` primitive RAM steps while returning `a`. -/
@[expose] def charge {α : Type u} (k : ℕ) (a : α) : CostM α := ⟨a, k⟩

/-- Charge 1 primitive RAM step while returning `a`. -/
@[expose] def tick {α : Type u} (a : α) : CostM α := ⟨a, 1⟩

/-- Map a function over the output without changing the cost. -/
@[expose] def map {α : Type u} {β : Type v} (f : α → β) (m : CostM α) : CostM β :=
  ⟨f m.val, m.cost⟩

instance instMonadCostM : Monad CostM where
  pure := CostM.pure
  bind := CostM.bind
  map := CostM.map

@[simp] theorem val_pure {α : Type u} (a : α) : (CostM.pure a).val = a := rfl
@[simp] theorem cost_pure {α : Type u} (a : α) : (CostM.pure a).cost = 0 := rfl
@[simp] theorem val_bind {α : Type u} {β : Type v} (m : CostM α) (f : α → CostM β) :
    (m.bind f).val = (f m.val).val := rfl
@[simp] theorem cost_bind {α : Type u} {β : Type v} (m : CostM α) (f : α → CostM β) :
    (m.bind f).cost = m.cost + (f m.val).cost := rfl
@[simp] theorem val_charge {α : Type u} (k : ℕ) (a : α) : (CostM.charge k a).val = a := rfl
@[simp] theorem cost_charge {α : Type u} (k : ℕ) (a : α) : (CostM.charge k a).cost = k := rfl
@[simp] theorem val_tick {α : Type u} (a : α) : (CostM.tick a).val = a := rfl
@[simp] theorem cost_tick {α : Type u} (a : α) : (CostM.tick a).cost = 1 := rfl
@[simp] theorem val_map {α : Type u} {β : Type v} (f : α → β) (m : CostM α) :
    (m.map f).val = f m.val := rfl
@[simp] theorem cost_map {α : Type u} {β : Type v} (f : α → β) (m : CostM α) :
    (m.map f).cost = m.cost := rfl

/-- Step-counted array read (1 RAM step). -/
@[expose] def getD {α : Type u} (a : Array α) (i : ℕ) (d : α) : CostM α :=
  CostM.tick (a.getD i d)

/-- Step-counted array write (1 RAM step). -/
@[expose] def setIfInBounds {α : Type u} (a : Array α) (i : ℕ) (v : α) : CostM (Array α) :=
  CostM.tick (a.setIfInBounds i v)

/-- Step-counted array allocation of size `n` (`n + 1` RAM steps). -/
@[expose] def replicate {α : Type u} (n : ℕ) (v : α) : CostM (Array α) :=
  CostM.charge (n + 1) (Array.replicate n v)

@[simp] theorem val_replicate {α : Type u} (n : ℕ) (v : α) :
    (CostM.replicate n v).val = Array.replicate n v := rfl

@[simp] theorem cost_replicate {α : Type u} (n : ℕ) (v : α) :
    (CostM.replicate n v).cost = n + 1 := rfl

end CostM

/-! ## `Cslib.DataStructure.StateTransitionSpec` Contracts for Theorems 1–3 -/

/-- Operations for pattern matching with ephemeral block deletions (Theorem 2). -/
inductive BlockDelOp : Type where
  /-- (1) Delete fragment `T[q..p]` to obtain `T'`. -/
  | delete (q p : ℕ)
  /-- (2) Report all occurrences of `P` in the current text `T'`. -/
  | report
  /-- (3) Revert the active deletion to restore `T`. -/
  | revert
  deriving DecidableEq, Repr

/-- Result type of each operation in `BlockDelOp`. -/
@[expose] def BlockDelOp.Result : BlockDelOp → Type
  | .delete _ _ => Unit
  | .report => List ℕ
  | .revert => Unit

/-- Abstract `StateTransitionSpec` for pattern matching with ephemeral block deletions (Theorem 2).
State `Option (EditOp ℕ)` is `none` when at the original text `T` and `some e` when deletion `e`
is currently active (enforcing ephemeral alternation). -/
@[expose] def ephemeralBlockDelSpec (T P : List ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := Option (EditOp ℕ)
  Op := BlockDelOp
  Result := BlockDelOp.Result
  step s o s' res :=
    match o with
    | .delete q p => s' = some (.delete q p) ∧ res = ()
    | .report =>
      s' = s ∧
      ReportsOccurrences P (match s with | none => T | some e => e.apply T) res
    | .revert => s' = none ∧ res = ()
  valid s o :=
    match o with
    | .delete q p => s = none ∧ (EditOp.delete (α := ℕ) q p).Valid T.length 0
    | .report => True
    | .revert => s.isSome = true

/-- Operations for pattern matching with ephemeral substring edits (Theorem 3). -/
inductive EphemeralEditOp : Type where
  /-- (1) Apply an ephemeral substring insertion, block deletion, or substitution. -/
  | applyEdit (e : EditOp ℕ)
  /-- (2) Report all occurrences of `P` in the current text `T'`. -/
  | report
  /-- (3) Revert the active edit to restore `T`. -/
  | revert
  deriving DecidableEq, Repr

/-- Result type of each operation in `EphemeralEditOp`. -/
@[expose] def EphemeralEditOp.Result : EphemeralEditOp → Type
  | .applyEdit _ => Unit
  | .report => List ℕ
  | .revert => Unit

/-- Abstract `StateTransitionSpec` for pattern matching with ephemeral substring edits (Theorem 3),
parameterized by text `T`, pattern `P`, alphabet bound `σ`, and edit length bound `ε`. -/
@[expose] def ephemeralEditSpec (T P : List ℕ) (σ ε : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := Option (EditOp ℕ)
  Op := EphemeralEditOp
  Result := EphemeralEditOp.Result
  step s o s' res :=
    match o with
    | .applyEdit e => s' = some e ∧ res = ()
    | .report =>
      s' = s ∧
      ReportsOccurrences P (match s with | none => T | some e => e.apply T) res
    | .revert => s' = none ∧ res = ()
  valid s o :=
    match o with
    | .applyEdit e => s = none ∧ e.Valid T.length ε ∧ e.AlphabetBounded σ
    | .report => True
    | .revert => s.isSome = true

/-- Operations for text indexing with ephemeral substring edits (Theorem 1), supporting online
preprocessing of arbitrary patterns `(P, ε)` and ephemeral edit-report-revert sequences. -/
inductive TextIndexOp : Type where
  /-- Preprocess an online pattern `P` with constant length bound `ε ≥ 1`. -/
  | loadPattern (P : List ℕ) (ε : ℕ)
  /-- (1) Apply an ephemeral insertion, deletion, or substitution to `T`. -/
  | applyEdit (e : EditOp ℕ)
  /-- (2) Report all occurrences of the loaded pattern `P` in the current text `T'`. -/
  | report
  /-- (3) Revert the active edit to restore `T`. -/
  | revert
  deriving DecidableEq, Repr

/-- Result type of each operation in `TextIndexOp`. -/
@[expose] def TextIndexOp.Result : TextIndexOp → Type
  | .loadPattern _ _ => Unit
  | .applyEdit _ => Unit
  | .report => List ℕ
  | .revert => Unit

/-- Abstract state for `ephemeralIndexingSpec`: currently loaded `(P, ε)` and active edit. -/
@[ext] structure TextIndexState where
  /-- Currently preprocessed pattern `P` and edit length bound `ε`, if any. -/
  pattern : Option (List ℕ × ℕ)
  /-- Currently active ephemeral edit on `T`, if any. -/
  activeEdit : Option (EditOp ℕ)
  deriving DecidableEq, Repr

/-- Abstract `StateTransitionSpec` for text indexing with ephemeral substring edits (Theorem 1). -/
@[expose] def ephemeralIndexingSpec (T : List ℕ) (σ : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := TextIndexState
  Op := TextIndexOp
  Result := TextIndexOp.Result
  step s o s' res :=
    match o with
    | .loadPattern P ε => s' = ⟨some (P, ε), none⟩ ∧ res = ()
    | .applyEdit e => s' = ⟨s.pattern, some e⟩ ∧ res = ()
    | .report =>
      s' = s ∧
      match s.pattern with
      | none => res = []
      | some (P, _) =>
        ReportsOccurrences P
          (match s.activeEdit with | none => T | some e => e.apply T) res
    | .revert => s' = ⟨s.pattern, none⟩ ∧ res = ()
  valid s o :=
    match o with
    | .loadPattern P ε => s.activeEdit = none ∧ 1 ≤ ε ∧ ∀ c ∈ P, c < σ
    | .applyEdit e =>
      s.activeEdit = none ∧
      ∃ P ε, s.pattern = some (P, ε) ∧ e.Valid T.length ε ∧ e.AlphabetBounded σ
    | .report => s.pattern.isSome = true
    | .revert => s.activeEdit.isSome = true

theorem not_valid_ephemeralBlockDelSpec_none_revert (T P : List ℕ) :
    ¬ (ephemeralBlockDelSpec T P).valid none .revert := by
  simp [ephemeralBlockDelSpec]

theorem not_valid_ephemeralEditSpec_none_revert (T P : List ℕ) (σ ε : ℕ) :
    ¬ (ephemeralEditSpec T P σ ε).valid none .revert := by
  simp [ephemeralEditSpec]

theorem not_valid_ephemeralIndexingSpec_none_report (T : List ℕ) (σ : ℕ)
    (act : Option (EditOp ℕ)) :
    ¬ (ephemeralIndexingSpec T σ).valid ⟨none, act⟩ .report := by
  simp [ephemeralIndexingSpec]

theorem not_valid_ephemeralIndexingSpec_none_revert (T : List ℕ) (σ : ℕ)
    (pat : Option (List ℕ × ℕ)) :
    ¬ (ephemeralIndexingSpec T σ).valid ⟨pat, none⟩ .revert := by
  simp [ephemeralIndexingSpec]

end Papers.arxiv_2508_05124
