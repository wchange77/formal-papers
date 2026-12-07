module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Vin, Kyle A. Miller, Daniel J.
   Fremont, "LeanLTL: A unifying framework for linear temporal logics in Lean",
   arXiv:2507.01780, https://arxiv.org/abs/2507.01780. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# LeanLTL Core Traces

Formalizes the core `Trace` type and trace operations from Section 3.1
of Eric Vin, Kyle A. Miller, and Daniel J. Fremont, *LeanLTL: A unifying framework for linear
temporal logics in Lean* (`arXiv:2507.01780`).

## Main definitions

* `Papers.arxiv_2507_01780.Trace`: nonempty finite or infinite sequences over a state type `σ`,
  represented by `toFun? : ℕ → Option σ` and `length : ℕ∞`.
* `Papers.arxiv_2507_01780.Trace.toFun`: totalized indexing at valid positions `i < t.length`.
* `Papers.arxiv_2507_01780.Trace.Infinite`, `Papers.arxiv_2507_01780.Trace.Finite`:
  predicates distinguishing infinite traces (`length = ⊤`) from finite traces (`length ≠ ⊤`).
* `Papers.arxiv_2507_01780.Trace.shift`, `Papers.arxiv_2507_01780.Trace.shift?`:
  time-shift operators dropping `k` leading states.
* `Papers.arxiv_2507_01780.Trace.ofFn`, `Trace.ofOmegaSequence`, `Trace.ofList`,
  `Trace.singleton`, `Trace.map`: canonical trace constructors and maps.

## Main results

* `Papers.arxiv_2507_01780.Trace.ext`: extensionality from equality of `toFun?`.
* `Papers.arxiv_2507_01780.Trace.shift_zero`, `Trace.shift_shift`: monoidal shift laws.
* `Papers.arxiv_2507_01780.Trace.infiniteEquivOmegaSequence`: equivalence between infinite
  traces and `Cslib.ωSequence σ`.
* `Papers.arxiv_2507_01780.Trace.finiteEquivNonemptyList`: equivalence between finite traces
  and nonempty lists `{ l : List σ // l ≠ [] }`.
-/

public section

namespace Papers.arxiv_2507_01780

/-- A nonempty finite or infinite linear-time trace over a state type `σ`.

Matches Section 3.1 of `arXiv:2507.01780`: `toFun?` returns `some s`
strictly below `length : ℕ∞` and `none` from `length` onward, with `0 < length`. -/
structure Trace (σ : Type*) where
  /-- Option-valued state lookup at discrete time `i : ℕ`. -/
  toFun? : ℕ → Option σ
  /-- Length of the trace in `ℕ∞` (`⊤` for infinite traces). -/
  length : ℕ∞
  /-- Traces are nonempty, ensuring present-state propositions are always defined. -/
  nempty : 0 < length
  /-- `toFun? i` is `some` if and only if `i < length`. -/
  defined : ∀ i : ℕ, (i : ℕ∞) < length ↔ (toFun? i).isSome

namespace Trace

variable {σ τ : Type*}

private lemma succ_le_iff_lt (m : ℕ) (a : ℕ∞) :
    ((m + 1 : ℕ) : ℕ∞) ≤ a ↔ (m : ℕ∞) < a := by
  cases a with
  | top => simp
  | coe k =>
    rw [ENat.natCast_le_natCast, ENat.natCast_lt_natCast]
    omega

private lemma length_eq_of_forall_lt_iff {a b : ℕ∞}
    (h : ∀ i : ℕ, (i : ℕ∞) < a ↔ (i : ℕ∞) < b) : a = b := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  cases n with
  | zero =>
    cases a <;> cases b <;> simp [ENat.natCast_le_natCast]
  | succ m =>
    rw [succ_le_iff_lt, succ_le_iff_lt]
    exact h m

/-- Two traces are equal if they agree on `toFun?` at every index. -/
@[ext]
theorem ext {t₁ t₂ : Trace σ} (h : ∀ i : ℕ, t₁.toFun? i = t₂.toFun? i) : t₁ = t₂ := by
  have hlen : t₁.length = t₂.length := by
    apply length_eq_of_forall_lt_iff
    intro i
    rw [t₁.defined i, t₂.defined i, h i]
  cases t₁
  cases t₂
  simp only [Trace.mk.injEq]
  exact ⟨funext h, hlen⟩

/-- State of trace `t` at a valid timestep `i < t.length`. -/
def toFun (t : Trace σ) (i : ℕ) (hi : (i : ℕ∞) < t.length) : σ :=
  (t.toFun? i).get ((t.defined i).mp hi)

/-- Initial state of a nonempty trace `t` at timestep `0`. -/
def head (t : Trace σ) : σ :=
  t.toFun 0 (by rw [ENat.natCast_zero]; exact t.nempty)

/-- `toFun? i` equals `some (t.toFun i hi)` whenever `i < t.length`. -/
@[simp]
theorem toFun?_eq_some (t : Trace σ) {i : ℕ} (hi : (i : ℕ∞) < t.length) :
    t.toFun? i = some (t.toFun i hi) := by
  unfold toFun
  exact (Option.some_get ((t.defined i).mp hi)).symm

/-- `toFun? i` equals `none` whenever `t.length ≤ i`. -/
theorem toFun?_eq_none (t : Trace σ) {i : ℕ} (hi : t.length ≤ (i : ℕ∞)) :
    t.toFun? i = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro s hs
  have hsome : (t.toFun? i).isSome := by simp [hs]
  have hlt : (i : ℕ∞) < t.length := (t.defined i).mpr hsome
  exact not_lt_of_ge hi hlt

/-- `toFun? i = some s` implies `i < t.length` and `t.toFun i _ = s`. -/
theorem toFun?_eq_some_iff (t : Trace σ) (i : ℕ) (s : σ) :
    t.toFun? i = some s ↔ ∃ hi : (i : ℕ∞) < t.length, t.toFun i hi = s := by
  constructor
  · intro h
    have hi : (i : ℕ∞) < t.length := (t.defined i).mpr (by simp [h])
    refine ⟨hi, ?_⟩
    have hEq := t.toFun?_eq_some hi
    rw [h] at hEq
    exact Option.some.inj hEq.symm
  · rintro ⟨hi, rfl⟩
    exact t.toFun?_eq_some hi

/-- `t.toFun i hi` is independent of the proof `hi`. -/
theorem toFun_congr {t : Trace σ} {i j : ℕ} (hij : i = j)
    (hi : (i : ℕ∞) < t.length) (hj : (j : ℕ∞) < t.length) :
    t.toFun i hi = t.toFun j hj := by
  subst hij
  rfl

/-- A trace is infinite if its length is `⊤ : ℕ∞`. -/
def Infinite (t : Trace σ) : Prop :=
  t.length = ⊤

/-- A trace is finite if its length is not `⊤ : ℕ∞`. -/
def Finite (t : Trace σ) : Prop :=
  t.length ≠ ⊤

/-- A trace is infinite iff every natural number index is strictly below `t.length`. -/
theorem infinite_iff_forall_lt (t : Trace σ) :
    t.Infinite ↔ ∀ i : ℕ, (i : ℕ∞) < t.length := by
  unfold Infinite
  exact ENat.eq_top_iff_forall_gt

/-- Every index `i : ℕ` is valid on an infinite trace. -/
theorem lt_length_of_infinite {t : Trace σ} (ht : t.Infinite) (i : ℕ) :
    (i : ℕ∞) < t.length :=
  (t.infinite_iff_forall_lt).mp ht i

/-- A trace is finite iff its length is a positive natural number. -/
theorem finite_iff_exists_pos (t : Trace σ) :
    t.Finite ↔ ∃ n : ℕ, 0 < n ∧ t.length = n := by
  unfold Finite
  constructor
  · intro hfin
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    refine ⟨n, ?_, hn.symm⟩
    have hpos : ((0 : ℕ) : ℕ∞) < (n : ℕ∞) := by
      rw [ENat.natCast_zero, hn]
      exact t.nempty
    exact ENat.natCast_lt_natCast.mp hpos
  · rintro ⟨n, _, hn⟩
    rw [hn]
    exact ENat.natCast_ne_top n

/-- A trace is finite iff it is not infinite. -/
theorem finite_iff_not_infinite (t : Trace σ) : t.Finite ↔ ¬ t.Infinite := by
  rfl

private lemma lt_sub_natCast_iff {L : ℕ∞} {k i : ℕ} (hk : (k : ℕ∞) < L) :
    (i : ℕ∞) < L - (k : ℕ∞) ↔ ((k + i : ℕ) : ℕ∞) < L := by
  cases L with
  | top =>
    simp
  | coe n =>
    rw [← ENat.natCast_sub, ENat.natCast_lt_natCast, ENat.natCast_lt_natCast]
    rw [ENat.natCast_lt_natCast] at hk
    omega

/-- Shift a trace `t` forward by `k` timesteps, given `k < t.length`. -/
def shift (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length) : Trace σ where
  toFun? i := t.toFun? (k + i)
  length := t.length - (k : ℕ∞)
  nempty := by
    have h0 : ((k + 0 : ℕ) : ℕ∞) < t.length := by simpa only [Nat.add_zero] using hk
    have h1 := (lt_sub_natCast_iff hk).mpr h0
    rwa [ENat.natCast_zero] at h1
  defined i := by
    rw [lt_sub_natCast_iff hk, t.defined (k + i)]

/-- Length of a shifted trace. -/
@[simp]
theorem shift_length (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length) :
    (t.shift k hk).length = t.length - (k : ℕ∞) := by
  rfl

/-- `toFun?` of a shifted trace. -/
@[simp]
theorem shift_toFun? (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length) (i : ℕ) :
    (t.shift k hk).toFun? i = t.toFun? (k + i) := by
  rfl

/-- Index bound characterization for a shifted trace. -/
theorem lt_shift_length_iff {t : Trace σ} {k : ℕ} (hk : (k : ℕ∞) < t.length) {i : ℕ} :
    (i : ℕ∞) < (t.shift k hk).length ↔ ((k + i : ℕ) : ℕ∞) < t.length := by
  rw [shift_length]
  exact lt_sub_natCast_iff hk

/-- `toFun` of a shifted trace at index `i`. -/
theorem shift_toFun (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length)
    (i : ℕ) (hi : (i : ℕ∞) < (t.shift k hk).length) :
    (t.shift k hk).toFun i hi =
      t.toFun (k + i) ((lt_shift_length_iff hk).mp hi) := by
  have h1 := (t.shift k hk).toFun?_eq_some hi
  have h2 := t.toFun?_eq_some ((lt_shift_length_iff hk).mp hi)
  rw [shift_toFun?, h2] at h1
  exact Option.some.inj h1.symm

/-- The initial state of `t.shift k hk` is `t.toFun k hk`. -/
@[simp]
theorem shift_head (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length) :
    (t.shift k hk).head = t.toFun k hk := by
  unfold head
  rw [shift_toFun]
  exact toFun_congr (Nat.add_zero k) _ hk

/-- Shifting by `0` leaves a trace unchanged. -/
@[simp]
theorem shift_zero (t : Trace σ) (h0 : ((0 : ℕ) : ℕ∞) < t.length) :
    t.shift 0 h0 = t := by
  apply Trace.ext
  intro i
  rw [shift_toFun?, Nat.zero_add]

/-- Shifting by `k` and then by `m` equals shifting by `k + m`. -/
theorem shift_shift (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length)
    (m : ℕ) (hm : (m : ℕ∞) < (t.shift k hk).length) :
    (t.shift k hk).shift m hm = t.shift (k + m) ((lt_shift_length_iff hk).mp hm) := by
  apply Trace.ext
  intro i
  rw [shift_toFun?, shift_toFun?, shift_toFun?, Nat.add_assoc]

/-- Shifting preserves infinitude. -/
theorem shift_infinite_iff (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length) :
    (t.shift k hk).Infinite ↔ t.Infinite := by
  unfold Infinite
  rw [shift_length, ENat.sub_eq_top_iff]
  simp [ENat.natCast_ne_top]

/-- Shifting preserves finiteness. -/
theorem shift_finite_iff (t : Trace σ) (k : ℕ) (hk : (k : ℕ∞) < t.length) :
    (t.shift k hk).Finite ↔ t.Finite := by
  rw [finite_iff_not_infinite, finite_iff_not_infinite, shift_infinite_iff]

/-- Partial shift returning `some (t.shift k hk)` when `k < t.length` and `none` otherwise. -/
def shift? (t : Trace σ) (k : ℕ) : Option (Trace σ) :=
  match h : t.toFun? k with
  | some _ => some (t.shift k ((t.defined k).mpr (by simp [h])))
  | none => none

/-- `shift? k` returns `some (t.shift k hk)` when `k < t.length`. -/
theorem shift?_eq_some (t : Trace σ) {k : ℕ} (hk : (k : ℕ∞) < t.length) :
    t.shift? k = some (t.shift k hk) := by
  unfold shift?
  have hs : t.toFun? k = some (t.toFun k hk) := t.toFun?_eq_some hk
  split
  · rfl
  · rename_i hnone
    rw [hs] at hnone
    cases hnone

/-- `shift? k` returns `none` when `t.length ≤ k`. -/
theorem shift?_eq_none (t : Trace σ) {k : ℕ} (hk : t.length ≤ (k : ℕ∞)) :
    t.shift? k = none := by
  unfold shift?
  have hn : t.toFun? k = none := t.toFun?_eq_none hk
  split
  · rename_i _ hsome
    rw [hn] at hsome
    cases hsome
  · rfl

/-- Characterization of `t.shift? k = some t'`. -/
theorem shift?_eq_some_iff (t : Trace σ) (k : ℕ) (t' : Trace σ) :
    t.shift? k = some t' ↔ ∃ hk : (k : ℕ∞) < t.length, t.shift k hk = t' := by
  constructor
  · intro h
    unfold shift? at h
    split at h
    · rename_i _ hsome
      have hk : (k : ℕ∞) < t.length := (t.defined k).mpr (by simp [hsome])
      exact ⟨hk, Option.some.inj h⟩
    · cases h
  · rintro ⟨hk, rfl⟩
    exact t.shift?_eq_some hk

/-- Shifting by `0` with `shift?` always returns `some t`. -/
@[simp]
theorem shift?_zero (t : Trace σ) : t.shift? 0 = some t := by
  have h0 : ((0 : ℕ) : ℕ∞) < t.length := by rw [ENat.natCast_zero]; exact t.nempty
  rw [shift?_eq_some t h0, shift_zero t h0]

/-- Construct an infinite trace from a total sequence `ℕ → σ`. -/
def ofFn (f : ℕ → σ) : Trace σ where
  toFun? i := some (f i)
  length := ⊤
  nempty := ENat.top_pos
  defined i := by simp

/-- Length of `ofFn f` is `⊤`. -/
@[simp]
theorem ofFn_length (f : ℕ → σ) : (ofFn f).length = ⊤ := by
  rfl

/-- `ofFn f` is always infinite. -/
theorem ofFn_infinite (f : ℕ → σ) : (ofFn f).Infinite := by
  rfl

/-- `toFun?` of `ofFn f`. -/
theorem ofFn_toFun? (f : ℕ → σ) (i : ℕ) : (ofFn f).toFun? i = some (f i) := by
  rfl

/-- `toFun` of `ofFn f`. -/
@[simp]
theorem ofFn_toFun (f : ℕ → σ) (i : ℕ) (hi : (i : ℕ∞) < (ofFn f).length) :
    (ofFn f).toFun i hi = f i := by
  rfl

/-- Initial state of `ofFn f` is `f 0`. -/
@[simp]
theorem ofFn_head (f : ℕ → σ) : (ofFn f).head = f 0 := by
  rfl

/-- Construct an infinite trace from a `Cslib.ωSequence σ`. -/
def ofOmegaSequence (s : Cslib.ωSequence σ) : Trace σ :=
  ofFn s

/-- Length of `ofOmegaSequence s` is `⊤`. -/
@[simp]
theorem ofOmegaSequence_length (s : Cslib.ωSequence σ) : (ofOmegaSequence s).length = ⊤ := by
  rfl

/-- `ofOmegaSequence s` is infinite. -/
theorem ofOmegaSequence_infinite (s : Cslib.ωSequence σ) : (ofOmegaSequence s).Infinite := by
  rfl

/-- `toFun?` of `ofOmegaSequence s`. -/
theorem ofOmegaSequence_toFun? (s : Cslib.ωSequence σ) (i : ℕ) :
    (ofOmegaSequence s).toFun? i = some (s i) := by
  rfl

/-- `toFun` of `ofOmegaSequence s`. -/
@[simp]
theorem ofOmegaSequence_toFun (s : Cslib.ωSequence σ) (i : ℕ)
    (hi : (i : ℕ∞) < (ofOmegaSequence s).length) :
    (ofOmegaSequence s).toFun i hi = s i := by
  rfl

/-- Initial state of `ofOmegaSequence s` is `s 0`. -/
@[simp]
theorem ofOmegaSequence_head (s : Cslib.ωSequence σ) : (ofOmegaSequence s).head = s 0 := by
  rfl

/-- Shifting `ofOmegaSequence s` by `k` drops `k` elements from `s`. -/
theorem ofOmegaSequence_shift (s : Cslib.ωSequence σ) (k : ℕ)
    (hk : (k : ℕ∞) < (ofOmegaSequence s).length) :
    (ofOmegaSequence s).shift k hk = ofOmegaSequence (s.drop k) := by
  apply Trace.ext
  intro i
  rw [shift_toFun?, ofOmegaSequence_toFun?, ofOmegaSequence_toFun?]
  change some (s (k + i)) = some (s (i + k))
  rw [Nat.add_comm]

/-- Convert an infinite trace into a `Cslib.ωSequence σ`. -/
def toOmegaSequence (t : Trace σ) (ht : t.Infinite) : Cslib.ωSequence σ :=
  ⟨fun i ↦ t.toFun i (t.lt_length_of_infinite ht i)⟩

/-- Indexing `toOmegaSequence` recovers `toFun`. -/
@[simp]
theorem toOmegaSequence_apply (t : Trace σ) (ht : t.Infinite) (i : ℕ) :
    t.toOmegaSequence ht i = t.toFun i (t.lt_length_of_infinite ht i) := by
  rfl

/-- Equivalence between infinite traces and `Cslib.ωSequence σ`. -/
def infiniteEquivOmegaSequence (σ : Type*) :
    { t : Trace σ // t.Infinite } ≃ Cslib.ωSequence σ where
  toFun t := t.1.toOmegaSequence t.2
  invFun s := ⟨ofOmegaSequence s, ofOmegaSequence_infinite s⟩
  left_inv t := by
    apply Subtype.ext
    apply Trace.ext
    intro i
    rw [ofOmegaSequence_toFun?, toOmegaSequence_apply]
    exact (t.1.toFun?_eq_some (t.1.lt_length_of_infinite t.2 i)).symm
  right_inv s := by
    cases s
    rfl

/-- Round-trip: `ofOmegaSequence (t.toOmegaSequence ht) = t`. -/
theorem ofOmegaSequence_toOmegaSequence (t : Trace σ) (ht : t.Infinite) :
    ofOmegaSequence (t.toOmegaSequence ht) = t := by
  have h := (infiniteEquivOmegaSequence σ).left_inv ⟨t, ht⟩
  exact congrArg Subtype.val h

/-- Round-trip: `(ofOmegaSequence s).toOmegaSequence _ = s`. -/
theorem toOmegaSequence_ofOmegaSequence (s : Cslib.ωSequence σ) :
    (ofOmegaSequence s).toOmegaSequence (ofOmegaSequence_infinite s) = s :=
  (infiniteEquivOmegaSequence σ).right_inv s

/-- Construct a finite trace from a nonempty list `l : List σ`. -/
def ofList (l : List σ) (hl : l ≠ []) : Trace σ where
  toFun? i := l[i]?
  length := l.length
  nempty := by
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
    rw [← ENat.natCast_zero]
    exact ENat.natCast_lt_natCast.mpr hpos
  defined i := by
    rw [ENat.natCast_lt_natCast]
    constructor
    · intro hi
      simp [List.getElem?_eq_getElem hi]
    · intro hsome
      by_contra hge
      have hnone : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      simp [hnone] at hsome

/-- Length of `ofList l hl` equals `l.length`. -/
@[simp]
theorem ofList_length (l : List σ) (hl : l ≠ []) : (ofList l hl).length = l.length := by
  rfl

/-- `ofList l hl` is finite. -/
theorem ofList_finite (l : List σ) (hl : l ≠ []) : (ofList l hl).Finite :=
  ENat.natCast_ne_top l.length

/-- `toFun?` of `ofList l hl`. -/
@[simp]
theorem ofList_toFun? (l : List σ) (hl : l ≠ []) (i : ℕ) : (ofList l hl).toFun? i = l[i]? := by
  rfl

/-- `toFun` of `ofList l hl`. -/
theorem ofList_toFun (l : List σ) (hl : l ≠ []) (i : ℕ) (hi : i < l.length) :
    (ofList l hl).toFun i (by rw [ofList_length]; exact ENat.natCast_lt_natCast.mpr hi) = l[i] := by
  have h1 := (ofList l hl).toFun?_eq_some (i := i)
    (by rw [ofList_length]; exact ENat.natCast_lt_natCast.mpr hi)
  rw [ofList_toFun?, List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1.symm

/-- Initial state of `ofList l hl` is `l[0]`. -/
theorem ofList_head (l : List σ) (hl : l ≠ []) :
    (ofList l hl).head = l[0]'(List.length_pos_of_ne_nil hl) :=
  ofList_toFun l hl 0 (List.length_pos_of_ne_nil hl)

/-- Shifting `ofList l hl` by `k < l.length` corresponds to `l.drop k`. -/
theorem ofList_shift (l : List σ) (hl : l ≠ []) (k : ℕ) (hk : k < l.length) :
    (ofList l hl).shift k (by rw [ofList_length]; exact ENat.natCast_lt_natCast.mpr hk) =
      ofList (l.drop k) (by
        intro hnil
        have hlen : (l.drop k).length = 0 := by simp [hnil]
        rw [List.length_drop] at hlen
        omega) := by
  apply Trace.ext
  intro i
  rw [shift_toFun?, ofList_toFun?, ofList_toFun?, List.getElem?_drop]

/-- Convert a finite trace into a list of states. -/
def toList (t : Trace σ) (ht : t.Finite) : List σ :=
  List.ofFn fun i : Fin t.length.toNat ↦
    t.toFun i.val (lt_of_lt_of_eq (ENat.natCast_lt_natCast.mpr i.isLt)
      (ENat.natCast_toNat_eq_self.mpr ht))

/-- Length of `toList t ht` equals `t.length.toNat`. -/
@[simp]
theorem toList_length (t : Trace σ) (ht : t.Finite) :
    (t.toList ht).length = t.length.toNat := by
  unfold toList
  simp

/-- `toList t ht` is nonempty. -/
theorem toList_ne_nil (t : Trace σ) (ht : t.Finite) : t.toList ht ≠ [] := by
  intro hnil
  have hlen : (t.toList ht).length = 0 := by simp [hnil]
  rw [toList_length] at hlen
  have hpos : 0 < t.length.toNat := ENat.toNat_pos (ne_of_gt t.nempty) ht
  omega

/-- Equivalence between finite traces and nonempty lists. -/
def finiteEquivNonemptyList (σ : Type*) :
    { t : Trace σ // t.Finite } ≃ { l : List σ // l ≠ [] } where
  toFun t := ⟨t.1.toList t.2, t.1.toList_ne_nil t.2⟩
  invFun l := ⟨ofList l.1 l.2, ofList_finite l.1 l.2⟩
  left_inv t := by
    apply Subtype.ext
    apply Trace.ext
    intro i
    rw [ofList_toFun?]
    have hcast : (t.1.length.toNat : ℕ∞) = t.1.length := ENat.natCast_toNat_eq_self.mpr t.2
    by_cases hi : i < t.1.length.toNat
    · have hi' : (i : ℕ∞) < t.1.length :=
        lt_of_lt_of_eq (ENat.natCast_lt_natCast.mpr hi) hcast
      rw [List.getElem?_eq_getElem (by simpa [toList_length] using hi)]
      simp only [toList, List.getElem_ofFn]
      exact (t.1.toFun?_eq_some hi').symm
    · have hi' : t.1.length ≤ (i : ℕ∞) :=
        le_of_eq_of_le hcast.symm (ENat.natCast_le_natCast.mpr (Nat.le_of_not_lt hi))
      rw [List.getElem?_eq_none (by simpa [toList_length] using Nat.le_of_not_lt hi)]
      exact (t.1.toFun?_eq_none hi').symm
  right_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [toList_length]
    · intro i h1 h2
      simp only [toList, List.getElem_ofFn]
      exact ofList_toFun l.1 l.2 i h2

/-- Round-trip: `ofList (t.toList ht) _ = t`. -/
theorem ofList_toList (t : Trace σ) (ht : t.Finite) :
    ofList (t.toList ht) (t.toList_ne_nil ht) = t := by
  have h := (finiteEquivNonemptyList σ).left_inv ⟨t, ht⟩
  exact congrArg Subtype.val h

/-- Round-trip: `(ofList l hl).toList _ = l`. -/
theorem toList_ofList (l : List σ) (hl : l ≠ []) :
    (ofList l hl).toList (ofList_finite l hl) = l := by
  have h := (finiteEquivNonemptyList σ).right_inv ⟨l, hl⟩
  exact congrArg Subtype.val h

/-- A singleton trace of length `1` containing state `a`. -/
def singleton (a : σ) : Trace σ :=
  ofList [a] (List.cons_ne_nil a [])

/-- Length of a singleton trace is `1`. -/
@[simp]
theorem singleton_length (a : σ) : (singleton a).length = 1 := by
  rfl

/-- Head of a singleton trace is `a`. -/
@[simp]
theorem singleton_head (a : σ) : (singleton a).head = a := by
  rfl

/-- Map a state function `f : σ → τ` pointwise over a trace. -/
def map (f : σ → τ) (t : Trace σ) : Trace τ where
  toFun? i := (t.toFun? i).map f
  length := t.length
  nempty := t.nempty
  defined i := by
    rw [t.defined i, Option.isSome_map]

/-- `map` preserves trace length. -/
@[simp]
theorem map_length (f : σ → τ) (t : Trace σ) : (t.map f).length = t.length := by
  rfl

/-- `map` commutes with `toFun`. -/
@[simp]
theorem map_toFun (f : σ → τ) (t : Trace σ) (i : ℕ) (hi : (i : ℕ∞) < t.length) :
    (t.map f).toFun i (by rw [map_length]; exact hi) = f (t.toFun i hi) := by
  have h1 := (t.map f).toFun?_eq_some (by rw [map_length]; exact hi)
  have h2 := t.toFun?_eq_some hi
  change (t.toFun? i).map f = some ((t.map f).toFun i (by rw [map_length]; exact hi)) at h1
  rw [h2] at h1
  exact Option.some.inj h1.symm

end Trace

end Papers.arxiv_2507_01780
