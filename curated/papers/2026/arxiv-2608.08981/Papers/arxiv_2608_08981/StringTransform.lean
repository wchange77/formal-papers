module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhuti Das, "Universal Rendezvous of
   Anonymous Agents with Footprints", arXiv:2608.08981, https://arxiv.org/abs/2608.08981.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08981.Model

import Mathlib.Data.List.Infix

/-!
# Binary String Transformations `T₁`, `T₂`, `T₃` and Path Encodings

Formalization of the binary string transformations `T₁`, `T₂`, `T₃`, Properties 1–3, and the
worked example `L = 10` from Bibhuti Das, *Universal Rendezvous of Anonymous Agents with
Footprints* (`arXiv:2608.08981`, `main.tex:156-178`), together with the literal binary path
concatenation `naivePathEncode` (`main.tex:189`) and a self-delimiting `1`-prefixed injective
encoding `injectivePathEncode`.

## Main definitions

- `expandBit`, `expandBits`, `T1`, `T2`, `T3`: binary string transformations.
- `HasThreeOnesAt`, `TapeChunk`: three-consecutive-`1` predicate and tape chunk abstraction.
- `natToBin`, `naivePathEncode`, `injectivePathEncode`: integer and path binary encodings.

## Main results

- `T1_not_prefix_of_ne`: Property 1 (`main.tex:161-162`).
- `T2_exists_one_zero_of_ne`, `T3_exists_one_zero_of_ne`: Property 2 (`main.tex:168-174`).
- `T3_three_ones_iff`, `T2_not_three_ones`, `chunkList_three_ones_iff`: Property 3
  (`main.tex:175-176`) and global tape `111`-localization across chunk boundaries.
- `example_L10`: worked example `L = 10` (`main.tex:178`).
- `naivePathEncode_starts_zero`, `naivePathEncode_not_injective`: formalization note witnesses
  for `main.tex:189`.
- `injectivePathEncode_head`, `injectivePathEncode_injective`: soundness of the canonical
  `1`-prefixed injective path encoding.
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Transformations `T₁`, `T₂`, `T₃` -/

/-- Replace bit `1` (`true`) by `10` and bit `0` (`false`) by `01`. -/
def expandBit (b : Bool) : List Bool :=
  if b then [true, false] else [false, true]

/-- Apply `expandBit` to every bit of a binary string. -/
def expandBits (L : List Bool) : List Bool :=
  L.flatMap expandBit

/-- Transformation `T₁(L)`: replace each `1` by `10`, each `0` by `01`, and append `11`. -/
def T1 (L : List Bool) : List Bool :=
  expandBits L ++ [true, true]

/-- Transformation `T₂(L)`: apply `1 ↦ 10`, `0 ↦ 01` to every bit of `T₁(L)`. -/
def T2 (L : List Bool) : List Bool :=
  expandBits (T1 L)

/-- Transformation `T₃(L)`: prepend `011` to `T₂(L)`. -/
def T3 (L : List Bool) : List Bool :=
  [false, true, true] ++ T2 L

/-- Length of `expandBit b` is `2`. -/
@[simp]
theorem expandBit_length (b : Bool) : (expandBit b).length = 2 := by
  cases b <;> rfl

/-- `expandBits` on an empty list is empty. -/
@[simp]
theorem expandBits_nil : expandBits [] = [] := by
  simp [expandBits]

/-- `expandBits` on a cons prepends `expandBit b`. -/
@[simp]
theorem expandBits_cons (b : Bool) (L : List Bool) :
    expandBits (b :: L) = expandBit b ++ expandBits L := by
  simp [expandBits]

/-- `expandBits` distributes over append. -/
theorem expandBits_append (L₁ L₂ : List Bool) :
    expandBits (L₁ ++ L₂) = expandBits L₁ ++ expandBits L₂ := by
  simp [expandBits]

/-- Length of `expandBits L` is `2 * L.length`. -/
@[simp]
theorem expandBits_length (L : List Bool) : (expandBits L).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons b r ih =>
      simp only [expandBits_cons, List.length_append, expandBit_length, ih, List.length_cons]
      omega

/-- Length of `T₁(L)` is `2 * L.length + 2`. -/
@[simp]
theorem T1_length (L : List Bool) : (T1 L).length = 2 * L.length + 2 := by
  simp [T1]

/-- Length of `T₂(L)` is `4 * L.length + 4`. -/
@[simp]
theorem T2_length (L : List Bool) : (T2 L).length = 4 * L.length + 4 := by
  simp only [T2, expandBits_length, T1_length]
  omega

/-- Length of `T₃(L)` is `4 * L.length + 7`. -/
@[simp]
theorem T3_length (L : List Bool) : (T3 L).length = 4 * L.length + 7 := by
  simp only [T3, List.length_append, List.length_cons, List.length_nil, T2_length]
  omega

/-- First two bits of `T₃(L)` are always `0` (`false`) and `1` (`true`). -/
theorem T3_getElem_zero_one (L : List Bool) :
    (T3 L)[0]'(by rw [T3_length]; omega) = false ∧
    (T3 L)[1]'(by rw [T3_length]; omega) = true := by
  simp [T3]

/-- Even-indexed bit of `expandBits S` equals the corresponding bit of `S`. -/
theorem expandBits_getElem_two_mul (S : List Bool) {k : ℕ} (hk : k < S.length) :
    (expandBits S)[2 * k]'(by rw [expandBits_length]; omega) = S[k] := by
  induction S generalizing k with
  | nil => cases hk
  | cons b r ih =>
      cases k with
      | zero =>
          cases b <;> simp [expandBit]
      | succ k =>
          have hk' : k < r.length := by simpa using hk
          simp only [expandBits_cons]
          rw [List.getElem_append_right (by rw [expandBit_length]; omega)]
          have hsub : 2 * (k + 1) - (expandBit b).length = 2 * k := by
            rw [expandBit_length]
            omega
          simpa only [hsub, List.getElem_cons_succ] using ih hk'

/-- Odd-indexed bit of `expandBits S` is the negation of the corresponding bit of `S`. -/
theorem expandBits_getElem_two_mul_add_one (S : List Bool) {k : ℕ} (hk : k < S.length) :
    (expandBits S)[2 * k + 1]'(by rw [expandBits_length]; omega) = !S[k] := by
  induction S generalizing k with
  | nil => cases hk
  | cons b r ih =>
      cases k with
      | zero =>
          cases b <;> simp [expandBit]
      | succ k =>
          have hk' : k < r.length := by simpa using hk
          simp only [expandBits_cons]
          rw [List.getElem_append_right (by rw [expandBit_length]; omega)]
          have hsub : 2 * (k + 1) + 1 - (expandBit b).length = 2 * k + 1 := by
            rw [expandBit_length]
            omega
          simpa only [hsub, List.getElem_cons_succ] using ih hk'

/-- `expandBits` is injective. -/
theorem expandBits_injective : Function.Injective expandBits := by
  intro L₁ L₂ h
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons b r =>
          have := congrArg List.length h
          simp at this
          omega
  | cons b₁ r₁ ih =>
      cases L₂ with
      | nil =>
          have := congrArg List.length h
          simp at this
      | cons b₂ r₂ =>
          simp only [expandBits_cons] at h
          cases b₁ <;> cases b₂
          · have h' : expandBits r₁ = expandBits r₂ := by
              simpa [expandBit] using h
            exact congrArg (false :: ·) (ih h')
          · simp [expandBit] at h
          · simp [expandBit] at h
          · have h' : expandBits r₁ = expandBits r₂ := by
              simpa [expandBit] using h
            exact congrArg (true :: ·) (ih h')

/-! ### Property 1 (`main.tex:161-162`) -/

/-- If `T₁(L₁)` is a prefix of `T₁(L₂)`, then `L₁ = L₂`. -/
theorem eq_of_T1_prefix {L₁ L₂ : List Bool} (hpre : T1 L₁ <+: T1 L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons b r =>
          rcases hpre with ⟨suf, hsuf⟩
          cases b <;> simp [T1, expandBit] at hsuf
  | cons b₁ r₁ ih =>
      cases L₂ with
      | nil =>
          rcases hpre with ⟨suf, hsuf⟩
          cases b₁ <;> simp [T1, expandBit] at hsuf
      | cons b₂ r₂ =>
          rcases hpre with ⟨suf, hsuf⟩
          cases b₁ <;> cases b₂
          · have h' : T1 r₁ ++ suf = T1 r₂ := by
              simpa [T1, expandBit] using hsuf
            exact congrArg (false :: ·) (ih ⟨suf, h'⟩)
          · simp [T1, expandBit] at hsuf
          · simp [T1, expandBit] at hsuf
          · have h' : T1 r₁ ++ suf = T1 r₂ := by
              simpa [T1, expandBit] using hsuf
            exact congrArg (true :: ·) (ih ⟨suf, h'⟩)

/-- **Property 1** (`main.tex:161-162`): if `L₁ ≠ L₂`, then `T₁(L₁)` is not a prefix of `T₁(L₂)`. -/
theorem T1_not_prefix_of_ne {L₁ L₂ : List Bool} (hne : L₁ ≠ L₂) : ¬ (T1 L₁ <+: T1 L₂) :=
  fun hpre ↦ hne (eq_of_T1_prefix hpre)

/-- Prefix-freeness of `T₁` in equality form: if `T₁(L₁) ++ s₁ = T₁(L₂) ++ s₂`, then
`L₁ = L₂` and `s₁ = s₂`. -/
theorem T1_append_inj {L₁ L₂ s₁ s₂ : List Bool} (h : T1 L₁ ++ s₁ = T1 L₂ ++ s₂) :
    L₁ = L₂ ∧ s₁ = s₂ := by
  have hL : L₁ = L₂ := by
    by_contra hne
    rcases Nat.le_total (T1 L₁).length (T1 L₂).length with hle | hle
    · apply T1_not_prefix_of_ne hne
      have htake := congrArg (List.take (T1 L₁).length) h
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      exact htake ▸ List.take_prefix (T1 L₁).length (T1 L₂)
    · apply T1_not_prefix_of_ne (Ne.symm hne)
      have htake := congrArg (List.take (T1 L₂).length) h.symm
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      exact htake ▸ List.take_prefix (T1 L₂).length (T1 L₁)
  subst hL
  exact ⟨rfl, List.append_cancel_left h⟩

/-! ### Property 2 (`main.tex:168-174`) -/

/-- If neither `s₁` nor `s₂` is a prefix of the other, they differ at some shared index. -/
private theorem exists_diff_of_not_prefix {s₁ s₂ : List Bool}
    (h1 : ¬ (s₁ <+: s₂)) (h2 : ¬ (s₂ <+: s₁)) :
    ∃ q, ∃ (hq1 : q < s₁.length) (hq2 : q < s₂.length), s₁[q] ≠ s₂[q] := by
  induction s₁ generalizing s₂ with
  | nil => exact absurd (List.nil_prefix) h1
  | cons a r₁ ih =>
      cases s₂ with
      | nil => exact absurd (List.nil_prefix) h2
      | cons b r₂ =>
          by_cases hab : a = b
          · subst hab
            have h1' : ¬ (r₁ <+: r₂) := fun hp ↦ h1 (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
            have h2' : ¬ (r₂ <+: r₁) := fun hp ↦ h2 (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
            rcases ih h1' h2' with ⟨q, hq1, hq2, hneq⟩
            exact ⟨q + 1, Nat.succ_lt_succ hq1, Nat.succ_lt_succ hq2, hneq⟩
          · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hab⟩

/-- **Property 2** (`main.tex:168-171`): if `L₁ ≠ L₂`, there exists a shared index `j` where
`T₂(L₁)[j] = true` (`1`) and `T₂(L₂)[j] = false` (`0`). -/
theorem T2_exists_one_zero_of_ne {L₁ L₂ : List Bool} (hne : L₁ ≠ L₂) :
    ∃ j, ∃ (h1 : j < (T2 L₁).length) (h2 : j < (T2 L₂).length),
      (T2 L₁)[j] = true ∧ (T2 L₂)[j] = false := by
  have hnp1 : ¬ (T1 L₁ <+: T1 L₂) := T1_not_prefix_of_ne hne
  have hnp2 : ¬ (T1 L₂ <+: T1 L₁) := T1_not_prefix_of_ne hne.symm
  rcases exists_diff_of_not_prefix hnp1 hnp2 with ⟨q, hq1, hq2, hneq⟩
  have h1e := expandBits_getElem_two_mul (T1 L₁) hq1
  have h2e := expandBits_getElem_two_mul (T1 L₂) hq2
  have h1o := expandBits_getElem_two_mul_add_one (T1 L₁) hq1
  have h2o := expandBits_getElem_two_mul_add_one (T1 L₂) hq2
  have hq1' : q < 2 * L₁.length + 2 := by simpa [T1_length] using hq1
  have hq2' : q < 2 * L₂.length + 2 := by simpa [T1_length] using hq2
  cases hb1 : (T1 L₁)[q] <;> cases hb2 : (T1 L₂)[q]
  · exact absurd (hb1.trans hb2.symm) hneq
  · refine ⟨2 * q + 1, by rw [T2_length]; omega, by rw [T2_length]; omega, ?_, ?_⟩
    · simpa [T2, hb1] using h1o
    · simpa [T2, hb2] using h2o
  · refine ⟨2 * q, by rw [T2_length]; omega, by rw [T2_length]; omega, ?_, ?_⟩
    · simpa [T2, hb1] using h1e
    · simpa [T2, hb2] using h2e
  · exact absurd (hb1.trans hb2.symm) hneq

/-- **Property 2 for `T₃`** (`main.tex:173-174`): if `L₁ ≠ L₂`, there exists a shared index `j`
where `T₃(L₁)[j] = true` (`1`) and `T₃(L₂)[j] = false` (`0`). -/
theorem T3_exists_one_zero_of_ne {L₁ L₂ : List Bool} (hne : L₁ ≠ L₂) :
    ∃ j, ∃ (h1 : j < (T3 L₁).length) (h2 : j < (T3 L₂).length),
      (T3 L₁)[j] = true ∧ (T3 L₂)[j] = false := by
  rcases T2_exists_one_zero_of_ne hne with ⟨j, h1, h2, ht, hf⟩
  have h1' : j + 3 < (T3 L₁).length := by rw [T3_length]; rw [T2_length] at h1; omega
  have h2' : j + 3 < (T3 L₂).length := by rw [T3_length]; rw [T2_length] at h2; omega
  refine ⟨j + 3, h1', h2', ?_, ?_⟩
  · simpa [T3] using ht
  · simpa [T3] using hf

/-! ### Property 3 (`main.tex:175-176`) and global `111`-uniqueness across chunks -/

/-- Predicate asserting that `s` has three consecutive `1` (`true`) bits starting at 0-based
index `i` (i.e. 1-based indices `i + 1, i + 2, i + 3`). -/
def HasThreeOnesAt (s : List Bool) (i : ℕ) : Prop :=
  ∃ (h0 : i < s.length) (h1 : i + 1 < s.length) (h2 : i + 2 < s.length),
    s[i] = true ∧ s[i + 1] = true ∧ s[i + 2] = true

/-- Characterization of `HasThreeOnesAt`. -/
theorem hasThreeOnesAt_iff (s : List Bool) (i : ℕ) :
    HasThreeOnesAt s i ↔
      ∃ (h0 : i < s.length) (h1 : i + 1 < s.length) (h2 : i + 2 < s.length),
        s[i] = true ∧ s[i + 1] = true ∧ s[i + 2] = true :=
  Iff.rfl

/-- No string of the form `expandBits S` contains three consecutive `1` bits. -/
theorem expandBits_not_three_ones (S : List Bool) (i : ℕ) :
    ¬ HasThreeOnesAt (expandBits S) i := by
  rintro ⟨h0, h1, h2, b0, b1, b2⟩
  rw [expandBits_length] at h2
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k < S.length := by omega
    have he := expandBits_getElem_two_mul S hk
    have ho := expandBits_getElem_two_mul_add_one S hk
    have he' : (expandBits S)[k + k] = S[k] := by simpa [two_mul] using he
    have ho' : (expandBits S)[k + k + 1] = !S[k] := by simpa [two_mul] using ho
    rw [he'] at b0
    rw [ho'] at b1
    rw [b0] at b1
    simp at b1
  · have hk : k + 1 < S.length := by omega
    have he := expandBits_getElem_two_mul S hk
    have ho := expandBits_getElem_two_mul_add_one S hk
    have he' : (expandBits S)[2 * k + 1 + 1] = S[k + 1] := by
      have hi : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      simpa [hi] using he
    have ho' : (expandBits S)[2 * k + 1 + 2] = !S[k + 1] := by
      have hi : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      simpa [hi] using ho
    rw [he'] at b1
    rw [ho'] at b2
    rw [b1] at b2
    simp at b2

/-- `T₂(L)` never contains three consecutive `1` bits (`main.tex:282`). -/
theorem T2_not_three_ones (L : List Bool) (i : ℕ) : ¬ HasThreeOnesAt (T2 L) i :=
  expandBits_not_three_ones (T1 L) i

/-- The last bit of `T₂(L)` is always `false` (`0`). -/
theorem T2_getLast (L : List Bool) :
    (T2 L)[(T2 L).length - 1]'(by rw [T2_length]; omega) = false := by
  have h : T2 L = expandBits (expandBits L) ++ [true, false, true, false] := by
    simp [T2, T1, expandBits_append, expandBit]
  simp only [h]
  rw [List.getElem_append_right (by simp)]
  simp

/-- The last bit of `T₃(L)` is always `false` (`0`). -/
theorem T3_getLast (L : List Bool) :
    (T3 L)[(T3 L).length - 1]'(by rw [T3_length]; omega) = false := by
  simp only [T3]
  rw [List.getElem_append_right (by simp [T2_length])]
  have hsub : ([false, true, true] ++ T2 L).length - 1 - 3 = (T2 L).length - 1 := by
    simp [T2_length]
  simpa only [List.length_cons, List.length_nil, hsub] using T2_getLast L

/-- **Property 3** (`main.tex:175-176`): if `L` starts with bit `1` (`true`), then three
consecutive `1` bits occur in `T₃(L)` if and only if they start at 0-based index `1`
(1-based indices `2, 3, 4`). -/
theorem T3_three_ones_iff {L : List Bool} (hL : L.head? = some true) (i : ℕ) :
    HasThreeOnesAt (T3 L) i ↔ i = 1 := by
  cases L with
  | nil => simp at hL
  | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hL
      subst hL
      have hpre : T3 (true :: rest) =
          [false, true, true, true, false, false, true] ++ expandBits (T1 rest) := by
        simp [T3, T2, T1, expandBit]
      constructor
      · rintro ⟨h0, h1, h2, b0, b1, b2⟩
        rcases i with _ | _ | _ | _ | k
        · simp [hpre] at b0
        · rfl
        · simp [hpre] at b2
        · simp [hpre] at b1
        · exfalso
          apply T2_not_three_ones (true :: rest) (k + 1)
          have hlen3 : (T3 (true :: rest)).length = (T2 (true :: rest)).length + 3 := by
            rw [T3_length, T2_length]
          refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
          · simpa [T3] using b0
          · simpa [T3] using b1
          · simpa [T3] using b2
      · rintro rfl
        refine ⟨by rw [hpre]; simp, by rw [hpre]; simp, by rw [hpre]; simp, ?_, ?_, ?_⟩ <;>
          simp [hpre]

/-- A single atomic chunk of an `AlgorithmFootprint` tape: either a `T₃(L)` copy in `Bₖ`
or a `T₂(W)` copy in `Fₖ`. -/
inductive TapeChunk where
  /-- A `cⱼᵏ = T₃(L)` copy in `Bₖ`. -/
  | c (L : List Bool)
  /-- A `fₖ = T₂(W)` copy in `Fₖ`. -/
  | f (W : List Bool)
  deriving DecidableEq

namespace TapeChunk

/-- Bit string represented by a tape chunk. -/
def bits : TapeChunk → List Bool
  | .c L => T3 L
  | .f W => T2 W

/-- Bit string of a `c`-chunk is `T3 L`. -/
@[simp]
theorem bits_c (L : List Bool) : (TapeChunk.c L).bits = T3 L := by
  simp [bits]

/-- Bit string of an `f`-chunk is `T2 W`. -/
@[simp]
theorem bits_f (W : List Bool) : (TapeChunk.f W).bits = T2 W := by
  simp [bits]

/-- A tape chunk is well-formed if every `c` chunk's input starts with `1` (`true`). -/
def WellFormed : TapeChunk → Prop
  | .c L => L.head? = some true
  | .f _ => True

/-- Well-formedness of a `c`-chunk is `L.head? = some true`. -/
@[simp]
theorem wellFormed_c (L : List Bool) : (TapeChunk.c L).WellFormed ↔ L.head? = some true := by
  simp [WellFormed]

/-- Every `f`-chunk is well-formed. -/
@[simp]
theorem wellFormed_f (W : List Bool) : (TapeChunk.f W).WellFormed := by
  simp [WellFormed]

/-- Every tape chunk has length at least `4`. -/
theorem four_le_length (ch : TapeChunk) : 4 ≤ ch.bits.length := by
  cases ch with
  | c L => simp [bits, T3_length]
  | f W => simp [bits, T2_length]

/-- Every tape chunk ends with bit `0` (`false`). -/
theorem getLast_eq_false (ch : TapeChunk) :
    ch.bits[ch.bits.length - 1]'(by have := ch.four_le_length; omega) = false := by
  cases ch with
  | c L => exact T3_getLast L
  | f W => exact T2_getLast W

end TapeChunk

/-- Because `s₁` ends with `false`, no `111` substring can straddle the boundary of `s₁ ++ s₂`. -/
theorem hasThreeOnesAt_append_of_last_false {s₁ s₂ : List Bool}
    (hne : 0 < s₁.length) (hlast : s₁[s₁.length - 1] = false) (i : ℕ) :
    HasThreeOnesAt (s₁ ++ s₂) i ↔
      HasThreeOnesAt s₁ i ∨ (s₁.length ≤ i ∧ HasThreeOnesAt s₂ (i - s₁.length)) := by
  constructor
  · rintro ⟨h0, h1, h2, b0, b1, b2⟩
    by_cases hi : i + 2 < s₁.length
    · left
      refine ⟨by omega, by omega, hi, ?_, ?_, ?_⟩
      · rwa [List.getElem_append_left (by omega)] at b0
      · rwa [List.getElem_append_left (by omega)] at b1
      · rwa [List.getElem_append_left hi] at b2
    · by_cases hge : s₁.length ≤ i
      · right
        simp only [List.length_append] at h0 h1 h2
        refine ⟨hge, by omega, by omega, by omega, ?_, ?_, ?_⟩
        · rwa [List.getElem_append_right hge] at b0
        · rw [List.getElem_append_right (by omega)] at b1
          have hsub : i + 1 - s₁.length = i - s₁.length + 1 := by omega
          simpa [hsub] using b1
        · rw [List.getElem_append_right (by omega)] at b2
          have hsub : i + 2 - s₁.length = i - s₁.length + 2 := by omega
          simpa [hsub] using b2
      · exfalso
        have hcase : i = s₁.length - 1 ∨ i + 1 = s₁.length - 1 ∨ i + 2 = s₁.length - 1 := by
          omega
        rcases hcase with h | h | h
        · rw [List.getElem_append_left (by omega)] at b0
          simp only [h] at b0
          rw [hlast] at b0
          simp at b0
        · rw [List.getElem_append_left (by omega)] at b1
          simp only [h] at b1
          rw [hlast] at b1
          simp at b1
        · rw [List.getElem_append_left (by omega)] at b2
          simp only [h] at b2
          rw [hlast] at b2
          simp at b2
  · rintro (⟨h0, h1, h2, b0, b1, b2⟩ | ⟨hge, h0, h1, h2, b0, b1, b2⟩)
    · refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_left h0] using b0
      · simpa [List.getElem_append_left h1] using b1
      · simpa [List.getElem_append_left h2] using b2
    · refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · simpa [List.getElem_append_right hge] using b0
      · rw [List.getElem_append_right (by omega)]
        have hsub : i + 1 - s₁.length = i - s₁.length + 1 := by omega
        simpa [hsub] using b1
      · rw [List.getElem_append_right (by omega)]
        have hsub : i + 2 - s₁.length = i - s₁.length + 2 := by omega
        simpa [hsub] using b2

/-- **Global `111`-localization across any list of well-formed tape chunks**:
`HasThreeOnesAt (cs.flatMap TapeChunk.bits) i` holds if and only if there is a decomposition
`cs = pre ++ TapeChunk.c L :: suf` with `i = (pre.flatMap TapeChunk.bits).length + 1`. -/
theorem chunkList_three_ones_iff (cs : List TapeChunk) (hwf : ∀ ch ∈ cs, ch.WellFormed) (i : ℕ) :
    HasThreeOnesAt (cs.flatMap TapeChunk.bits) i ↔
      ∃ pre L suf, cs = pre ++ TapeChunk.c L :: suf ∧
        i = (pre.flatMap TapeChunk.bits).length + 1 := by
  induction cs generalizing i with
  | nil =>
      constructor
      · rintro ⟨h0, _⟩
        simp at h0
      · rintro ⟨pre, L, suf, h, _⟩
        simp at h
  | cons ch rest ih =>
      have hch : ch.WellFormed := hwf ch List.mem_cons_self
      have hrest : ∀ c ∈ rest, c.WellFormed := fun c hc ↦ hwf c (List.mem_cons_of_mem ch hc)
      simp only [List.flatMap_cons]
      rw [hasThreeOnesAt_append_of_last_false (by have := ch.four_le_length; omega)
        ch.getLast_eq_false]
      constructor
      · rintro (hleft | ⟨hge, hright⟩)
        · cases ch with
          | f W => exact absurd hleft (T2_not_three_ones W i)
          | c L =>
              have hi : i = 1 := (T3_three_ones_iff hch i).1 hleft
              exact ⟨[], L, rest, rfl, by simp [hi]⟩
        · rcases (ih hrest (i - ch.bits.length)).1 hright with ⟨pre, L, suf, hcs, hoff⟩
          refine ⟨ch :: pre, L, suf, by simp [hcs], ?_⟩
          simp only [List.flatMap_cons, List.length_append]
          omega
      · rintro ⟨pre, L, suf, hcs, hi⟩
        cases pre with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hcs
            rcases hcs with ⟨rfl, rfl⟩
            simp only [List.flatMap_nil, List.length_nil, zero_add] at hi
            left
            exact (T3_three_ones_iff hch i).2 hi
        | cons ch' pre' =>
            simp only [List.cons_append, List.cons.injEq] at hcs
            rcases hcs with ⟨rfl, rfl⟩
            simp only [List.flatMap_cons, List.length_append] at hi
            right
            refine ⟨by omega, (ih hrest (i - ch.bits.length)).2 ⟨pre', L, suf, rfl, by omega⟩⟩

/-! ### Worked example (`main.tex:178`) -/

/-- **Worked example** (`main.tex:178`): for `L = 10`,
`T₁(L) = 100111`, `T₂(L) = 100101101010`, and `T₃(L) = 011100101101010`. -/
theorem example_L10 :
    T1 [true, false] = [true, false, false, true, true, true] ∧
    T2 [true, false] =
      [true, false, false, true, false, true, true, false, true, false, true, false] ∧
    T3 [true, false] =
      [false, true, true, true, false, false, true, false, true, true, false, true, false, true,
        false] := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### Binary encodings of natural numbers and port-pair paths (`main.tex:189`) -/

/-- Standard MSB-first binary representation of a positive natural number. -/
def natToBinAux : ℕ → List Bool
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      natToBinAux ((n + 1) / 2) ++ [((n + 1) % 2 == 1)]

/-- Standard binary representation of `n : ℕ` (`0 ↦ [false]`, positive `n ↦ natToBinAux n`). -/
def natToBin (n : ℕ) : List Bool :=
  if n = 0 then [false] else natToBinAux n

/-- Evaluate an MSB-first binary list as a natural number. -/
def binToNat (L : List Bool) : ℕ :=
  L.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

/-- `binToNat` distributes over appending a single bit. -/
private theorem binToNat_append_singleton (L : List Bool) (b : Bool) :
    binToNat (L ++ [b]) = 2 * binToNat L + if b then 1 else 0 := by
  simp [binToNat, List.foldl_append]

/-- `binToNat (natToBinAux n) = n` for all `n`. -/
private theorem binToNat_natToBinAux (n : ℕ) : binToNat (natToBinAux n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToBinAux, binToNat]
      | succ m =>
          rw [natToBinAux, binToNat_append_singleton]
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
          rw [ih _ hlt]
          have hmod : (if ((m + 1) % 2 == 1) = true then 1 else 0) = (m + 1) % 2 := by
            rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hmod]
          omega

/-- `binToNat` is a left inverse to `natToBin`. -/
theorem binToNat_natToBin (n : ℕ) : binToNat (natToBin n) = n := by
  unfold natToBin
  split_ifs with h0
  · subst h0
    simp [binToNat]
  · exact binToNat_natToBinAux n

/-- `natToBin` is injective. -/
theorem natToBin_injective : Function.Injective natToBin := by
  intro a b h
  have := congrArg binToNat h
  rwa [binToNat_natToBin, binToNat_natToBin] at this

/-- Literal concatenation of binary representations of the port numbers in `π` (`main.tex:189`). -/
def naivePathEncode (π : PortPath) : List Bool :=
  π.flatMap fun pq ↦ natToBin pq.1 ++ natToBin pq.2

/-- **Formalization note witness (`main.tex:189`)**: literal binary concatenation of path `[(0, 0)]`
starts with bit `0` (`false`), violating the precondition `l₁ = 1` of Property 3. -/
theorem naivePathEncode_starts_zero :
    (naivePathEncode [(0, 0)]).head? = some false := by
  simp [naivePathEncode, natToBin]

/-- **Formalization note witness (`main.tex:189`)**: literal binary concatenation is not injective:
distinct length-1 paths `[(1, 2)]` and `[(3, 0)]` both encode to `110`. -/
theorem naivePathEncode_not_injective :
    ([(1, 2)] : PortPath) ≠ [(3, 0)] ∧
    naivePathEncode [(1, 2)] = naivePathEncode [(3, 0)] := by
  have h0 : natToBin 0 = [false] := by simp [natToBin]
  have h1 : natToBin 1 = [true] := by simp [natToBin, natToBinAux]
  have h2 : natToBin 2 = [true, false] := by simp [natToBin, natToBinAux]
  have h3 : natToBin 3 = [true, true] := by simp [natToBin, natToBinAux]
  refine ⟨by decide, ?_⟩
  simp [naivePathEncode, h0, h1, h2, h3]

/-- Canonical `1`-prefixed, self-delimiting, injective binary encoding of any port-pair path `π`:
prepend bit `1` to the concatenation of `T₁(natToBin p) ++ T₁(natToBin q)` over `(p, q) ∈ π`. -/
def injectivePathEncode (π : PortPath) : List Bool :=
  true :: π.flatMap fun pq ↦ T1 (natToBin pq.1) ++ T1 (natToBin pq.2)

/-- `injectivePathEncode π` always starts with bit `1` (`true`), satisfying the `l₁ = 1`
precondition of Property 3 for every path `π`. -/
theorem injectivePathEncode_head (π : PortPath) :
    (injectivePathEncode π).head? = some true := by
  simp [injectivePathEncode]

/-- `injectivePathEncode` is injective across all port-pair paths of all lengths. -/
theorem injectivePathEncode_injective : Function.Injective injectivePathEncode := by
  intro π₁ π₂ h
  simp only [injectivePathEncode, List.cons.injEq, true_and] at h
  induction π₁ generalizing π₂ with
  | nil =>
      cases π₂ with
      | nil => rfl
      | cons pq rest =>
          have hlen := congrArg List.length h
          simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append,
            T1_length] at hlen
          omega
  | cons pq₁ rest₁ ih =>
      cases π₂ with
      | nil =>
          have hlen := congrArg List.length h
          simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append,
            T1_length] at hlen
          omega
      | cons pq₂ rest₂ =>
          simp only [List.flatMap_cons, List.append_assoc] at h
          rcases T1_append_inj h with ⟨hp, hrest⟩
          rcases T1_append_inj hrest with ⟨hq, htail⟩
          have hp' : pq₁.1 = pq₂.1 := natToBin_injective hp
          have hq' : pq₁.2 = pq₂.2 := natToBin_injective hq
          have hpq : pq₁ = pq₂ := Prod.ext hp' hq'
          rw [hpq, ih htail]

end Papers.arxiv_2608_08981
