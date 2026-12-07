module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh-Hai Tran, Igor Konnov, Josef Widder,
   "A case study on parametric verification of failure detectors", arXiv:2112.08826,
   https://arxiv.org/abs/2112.08826, DOI: https://doi.org/10.46298/lmcs-19(1:17)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Temporal.Syntax
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Ring

/-!
# Message Buffer Encodings, Timer Bounds, and Liveness-to-Safety Reductions

This module formalizes, proved under standard Lean axioms, the message-buffer encodings,
age-capping abstractions, relative-speed timer encodings, and liveness-to-safety reductions for
parametric verification of the Chandra–Toueg eventually perfect failure detector
(`arXiv:2112.08826v1`).

## Main declarations

- Predicate buffer encoding: `existsMsgOfAge`, `bufferOfPred`, `AddFreshMsgPred`,
  `IvySendFreshMsgPred`, `MsgDeliveryPred`, `IncMsgAgeUnboundedPred`, and bridges to
  age-tagged message buffer sets `Set (Msg × ℕ)`.
- Counter buffer encoding: `counterAgePred`, fresh-message insertion `buf + 1` (with sharpness for
  non-empty age-0 bit), unbounded age shift `buf * 2`, bitwise delivery characterization, and
  concrete buffer benchmarks.
- Old-message abstraction: `abstractOldPred`, `IncMsgAgeAbstractPred`, `int_sub_two_range_iff`,
  abstraction commutation and delivery soundness theorems, and the bounded bit-level counter
  update `incMsgAgeCounter` with invariant preservation.
- Relative process speed timers: `TimerStep`, `TimerStepTLA`, bound preservation, and guaranteed
  zero-reset within every contiguous window.
- Liveness-to-safety reductions over `LTL.Formula`: Eventual Strong Accuracy (`esaAtom`,
  `esaFormula`, `esaSafetyFormula`, `esa_bounded_timeout_direct`, `esa_bounded_timeout_ltl`,
  `esa_safety_implies_liveness`) and Strong Completeness (`psi2`, `scAtom`, `scFormula`,
  `scSafetyFormula`, `sc_bounded_hlfsc_direct`, `sc_bounded_hlfsc_ltl`,
  `sc_safety_implies_liveness`).

## Source correspondence

- `forte21/encoding.tex`:
  - Section 7.2.1 (`\label{eq:add1}`,
    `\label{eq:msgDel1-noabstraction}`–`\label{eq:msgDel4-noabstraction}`): `existsMsgOfAge`,
    `AddFreshMsgPred`, `MsgDeliveryPred`, `IncMsgAgeUnboundedPred`.
  - Section 7.2.2: `counterAgePred`,
    `addFreshMsgPred_counterAgePred`, `incMsgAgeUnboundedPred_counterAgePred_mul_two`,
    `figure_incMsgAge_six_twelve`, `delivery_example_three_one`, `delivery_example_two_one`.
  - Section 7.2.3 (`\label{fig:incMsgAge-abstraction}`,
    `\label{eq:inc1}`–`\label{eq:inc4}`): `abstractOldPred`, `IncMsgAgeAbstractPred`,
    `int_sub_two_range_iff`, `incMsgAgeAbstractPred_comm`, `incMsgAgeCounter`,
    `incMsgAgeCounter_spec`.
  - Section 7.3: `TimerStep`, `timerStep_preserves_le`, `timerTrace_exists_zero_in_window`.
- `forte21/experiments-unknown.tex`:
  `IvySendFreshMsgPred`, `ivySendFreshMsgPred_iff_addFreshMsgPred`.
- `forte21/experiments-fixed.tex`: `addFreshMsgPred_after_mul_two`,
  `addFreshMsgPred_after_incMsgAgeCounter`, `TimerStepTLA`, `timerTraceTLA_exists_zero_in_window`.
- `forte21/reduction.tex`:
  - Section 8.1: `esaFormula`, `esaSafetyFormula`,
    `esa_bounded_timeout_direct`, `esa_bounded_timeout_ltl`, `esa_safety_implies_liveness`.
  - Section 8.2: `psi2`, `scFormula`,
    `scSafetyFormula`, `sc_bounded_hlfsc_direct`, `sc_bounded_hlfsc_ltl`,
    `sc_safety_implies_liveness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_08826

/-! ### Predicate encoding of the message buffer -/

section PredicateEncoding

/-- Age-existence predicate extracted from an age-tagged in-transit message buffer `B`. -/
def existsMsgOfAge {Msg : Type*} (B : Set (Msg × ℕ)) (k : ℕ) : Prop := ∃ m : Msg, (m, k) ∈ B
/-- Definitional unfolding of `existsMsgOfAge`. -/
lemma existsMsgOfAge_def {Msg : Type*} (B : Set (Msg × ℕ)) (k : ℕ) :
    existsMsgOfAge B k = ∃ m : Msg, (m, k) ∈ B := rfl

/-- Canonical age-tagged message buffer associated with an age predicate `p : ℕ → Prop`. -/
def bufferOfPred {Msg : Type*} (p : ℕ → Prop) : Set (Msg × ℕ) := {q | p q.2}
/-- Definitional unfolding of `bufferOfPred`. -/
lemma bufferOfPred_def {Msg : Type*} (p : ℕ → Prop) :
    bufferOfPred (Msg := Msg) p = {q | p q.2} := rfl
@[simp, grind =] lemma mem_bufferOfPred_iff {Msg : Type*} (p : ℕ → Prop) (q : Msg × ℕ) :
    q ∈ bufferOfPred p ↔ p q.2 := Iff.rfl

/-- Extracting `existsMsgOfAge` from `bufferOfPred p` recovers `p` for any nonempty type. -/
@[simp, grind =] theorem existsMsgOfAge_bufferOfPred {Msg : Type*} [Nonempty Msg]
    (p : ℕ → Prop) : existsMsgOfAge (bufferOfPred (Msg := Msg) p) = p := by
  funext k; exact propext ⟨fun ⟨_, hm⟩ => hm, fun hk => let ⟨m⟩ := ‹Nonempty Msg›; ⟨m, hk⟩⟩

/-- For singleton payload `Unit`, `bufferOfPred` is right-inverse to `existsMsgOfAge`. -/
@[simp, grind =] theorem bufferOfPred_existsMsgOfAge_unit (B : Set (Unit × ℕ)) :
    bufferOfPred (existsMsgOfAge B) = B := by
  ext ⟨u, k⟩; cases u; exact ⟨fun ⟨(), hm⟩ => hm, fun hm => ⟨(), hm⟩⟩

/-- Transition relation on age predicates for sending a fresh message of age `0`. -/
def AddFreshMsgPred (p p' : ℕ → Prop) : Prop := p' 0 ∧ ∀ x > 0, (p' x ↔ p x)
/-- Definitional unfolding of `AddFreshMsgPred`. -/
lemma addFreshMsgPred_def (p p' : ℕ → Prop) :
    AddFreshMsgPred p p' = (p' 0 ∧ ∀ x > 0, (p' x ↔ p x)) := rfl

/-- Pointwise characterization of `AddFreshMsgPred p p'`. -/
theorem addFreshMsgPred_iff_eq (p p' : ℕ → Prop) :
    AddFreshMsgPred p p' ↔ p' = fun k => k = 0 ∨ p k := by
  refine ⟨fun ⟨h0, hpos⟩ => ?_, fun h => h ▸ ⟨Or.inl rfl, fun x hx => by simp [Nat.ne_of_gt hx]⟩⟩
  funext k; exact propext (match k with
    | 0 => by simp [h0]
    | m + 1 => by simpa using hpos (m + 1) (Nat.succ_pos m))

/-- Adding a fresh message `(m, 0)` to a buffer `B` satisfies `AddFreshMsgPred`. -/
theorem existsMsgOfAge_insert_fresh {Msg : Type*} (B : Set (Msg × ℕ)) (m : Msg) :
    AddFreshMsgPred (existsMsgOfAge B) (existsMsgOfAge (insert (m, 0) B)) := by
  refine ⟨⟨m, by simp⟩, fun x hx => ⟨fun ⟨m', hm'⟩ => ?_, fun ⟨m', hm'⟩ => ⟨m', Or.inr hm'⟩⟩⟩
  simp only [Set.mem_insert_iff, Prod.mk.injEq] at hm'
  exact hm'.elim (fun ⟨_, h0⟩ => False.elim (Nat.lt_irrefl 0 (h0 ▸ hx))) fun hm' => ⟨m', hm'⟩

/-- Equivalence between `AddFreshMsgPred` on `existsMsgOfAge B` and inserting `(m, 0)`. -/
theorem addFreshMsgPred_existsMsgOfAge_iff {Msg : Type*} (B : Set (Msg × ℕ)) (m : Msg)
    (p' : ℕ → Prop) :
    AddFreshMsgPred (existsMsgOfAge B) p' ↔ p' = existsMsgOfAge (insert (m, 0) B) :=
  ⟨fun hp' => ((addFreshMsgPred_iff_eq _ _).mp hp').trans
    ((addFreshMsgPred_iff_eq _ _).mp (existsMsgOfAge_insert_fresh B m)).symm,
   fun h => h ▸ existsMsgOfAge_insert_fresh B m⟩

/-- Two-step imperative fresh-message encoding using a temporary predicate variable `tmp`. -/
def IvySendFreshMsgPred (p p' : ℕ → Prop) : Prop :=
  ∃ tmp : ℕ → Prop, tmp 0 ∧ (∀ x, 0 < x → (p x ↔ tmp x)) ∧ p' = tmp
/-- Definitional unfolding of `IvySendFreshMsgPred`. -/
lemma ivySendFreshMsgPred_def (p p' : ℕ → Prop) : IvySendFreshMsgPred p p' =
    (∃ tmp : ℕ → Prop, tmp 0 ∧ (∀ x, 0 < x → (p x ↔ tmp x)) ∧ p' = tmp) := rfl

/-- The two-step temporary-predicate encoding is equivalent to `AddFreshMsgPred`. -/
theorem ivySendFreshMsgPred_iff_addFreshMsgPred (p p' : ℕ → Prop) :
    IvySendFreshMsgPred p p' ↔ AddFreshMsgPred p p' :=
  ⟨fun ⟨_, h0, hpos, hEq⟩ => hEq ▸ ⟨h0, fun x hx => (hpos x hx).symm⟩,
   fun ⟨h0, hpos⟩ => ⟨p', h0, fun x hx => (hpos x hx).symm, rfl⟩⟩

/-- Transition relation on age predicates for message delivery with delay bound `Δ`. -/
def MsgDeliveryPred (Δ : ℕ) (p p' : ℕ → Prop) : Prop :=
  (∃ x, p x) ∧ (∀ x ≥ Δ, ¬ p' x) ∧ (∀ x, p' x → p x) ∧ (∃ x, ¬ (p' x ↔ p x))
/-- Definitional unfolding of `MsgDeliveryPred`. -/
lemma msgDeliveryPred_def (Δ : ℕ) (p p' : ℕ → Prop) : MsgDeliveryPred Δ p p' =
    ((∃ x, p x) ∧ (∀ x ≥ Δ, ¬ p' x) ∧ (∀ x, p' x → p x) ∧ (∃ x, ¬ (p' x ↔ p x))) := rfl

private lemma witness_diff_of_imp {a b : Prop} (hneq : ¬ (a ↔ b)) (himp : a → b) : b ∧ ¬ a := by
  classical
  exact if ha : a then False.elim (hneq ⟨fun _ => himp ha, fun _ => ha⟩)
    else if hb : b then ⟨hb, ha⟩
    else False.elim (hneq ⟨fun h => False.elim (ha h), fun h => False.elim (hb h)⟩)

/-- Every `MsgDeliveryPred` transition out of `existsMsgOfAge B` is realized by a strict
sub-buffer `B' ⊂ B` whose remaining messages all have age `< Δ`. -/
theorem msgDeliveryPred_exists_strict_subbuffer {Msg : Type*} (Δ : ℕ) (B : Set (Msg × ℕ))
    {p' : ℕ → Prop} (hdel : MsgDeliveryPred Δ (existsMsgOfAge B) p') :
    ∃ B' ⊂ B, (∀ q ∈ B', q.2 < Δ) ∧ existsMsgOfAge B' = p' := by
  rcases hdel with ⟨_, hlt, hsub, ⟨x, hneq⟩⟩
  let B' : Set (Msg × ℕ) := {q ∈ B | p' q.2}
  have hxp := witness_diff_of_imp hneq (hsub x); obtain ⟨_, hm⟩ := hxp.1
  refine ⟨B', ⟨fun _ hq => hq.1, fun hsubB => hxp.2 (hsubB hm).2⟩,
    fun q hq => by by_contra hge; exact hlt q.2 (Nat.le_of_not_lt hge) hq.2, ?_⟩
  funext k; exact propext ⟨fun ⟨_, hm'⟩ => hm'.2, fun hk =>
    let ⟨m', hm'⟩ := hsub k hk; ⟨m', hm', hk⟩⟩

/-- On `Set (Unit × ℕ)`, `MsgDeliveryPred` holds iff `B' ⊂ B` with all ages `< Δ`. -/
theorem msgDeliveryPred_unit_subbuffer_iff (Δ : ℕ) (B B' : Set (Unit × ℕ)) :
    MsgDeliveryPred Δ (existsMsgOfAge B) (existsMsgOfAge B') ↔ B' ⊂ B ∧ ∀ q ∈ B', q.2 < Δ := by
  constructor
  · intro hdel; obtain ⟨B'', hss, hage, heq⟩ := msgDeliveryPred_exists_strict_subbuffer Δ B hdel
    exact ((bufferOfPred_existsMsgOfAge_unit B').symm.trans
      (heq ▸ bufferOfPred_existsMsgOfAge_unit B'')) ▸ ⟨hss, hage⟩
  · rintro ⟨⟨hsub, hnsub⟩, hage⟩
    have hex : ∃ q, q ∈ B ∧ q ∉ B' := by by_contra hall; push Not at hall; exact hnsub hall
    rcases hex with ⟨⟨⟨⟩, x⟩, hxB, hxB'⟩
    refine ⟨⟨x, ⟨(), hxB⟩⟩, fun y hy ⟨⟨⟩, hyB'⟩ => Nat.not_le_of_lt (hage ((), y) hyB') hy,
      fun y ⟨⟨⟩, hyB'⟩ => ⟨(), hsub hyB'⟩, ⟨x, fun heq => hxB' (heq.mpr ⟨(), hxB⟩).choose_spec⟩⟩

/-- Unabstracted age-increment transition on age predicates. -/
def IncMsgAgeUnboundedPred (p p' : ℕ → Prop) : Prop := ¬ p' 0 ∧ ∀ x, (p' (x + 1) ↔ p x)
/-- Definitional unfolding of `IncMsgAgeUnboundedPred`. -/
lemma incMsgAgeUnboundedPred_def (p p' : ℕ → Prop) :
    IncMsgAgeUnboundedPred p p' = (¬ p' 0 ∧ ∀ x, (p' (x + 1) ↔ p x)) := rfl

/-- Functional characterization of `IncMsgAgeUnboundedPred p p'`. -/
theorem incMsgAgeUnboundedPred_iff_eq (p p' : ℕ → Prop) :
    IncMsgAgeUnboundedPred p p' ↔ p' = fun k => match k with | 0 => False | x + 1 => p x := by
  refine ⟨fun ⟨h0, hsucc⟩ => ?_, fun h => h ▸ ⟨id, fun _ => Iff.rfl⟩⟩
  funext k; exact propext (match k with | 0 => by simp [h0] | x + 1 => hsucc x)

/-- Incrementing every message age in `B` by `1` realizes `IncMsgAgeUnboundedPred`. -/
theorem incMsgAgeUnboundedPred_image_succ {Msg : Type*} (B : Set (Msg × ℕ)) :
    IncMsgAgeUnboundedPred (existsMsgOfAge B)
      (existsMsgOfAge ((fun q => (q.1, q.2 + 1)) '' B)) := by
  refine ⟨fun ⟨m, q, _, hq⟩ => absurd (congrArg Prod.snd hq) (by simp), fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨m', _⟩, hyB, hqy⟩
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hqy; exact hqy.2 ▸ ⟨m', hyB⟩
  · rintro ⟨m, hmB⟩; exact ⟨m, (m, x), hmB, rfl⟩

/-- `IncMsgAgeUnboundedPred` on `existsMsgOfAge B` uniquely equals the shifted image buffer. -/
theorem incMsgAgeUnboundedPred_existsMsgOfAge_iff {Msg : Type*} (B : Set (Msg × ℕ))
    (p' : ℕ → Prop) :
    IncMsgAgeUnboundedPred (existsMsgOfAge B) p' ↔
      p' = existsMsgOfAge ((fun q => (q.1, q.2 + 1)) '' B) :=
  ⟨fun hp' => ((incMsgAgeUnboundedPred_iff_eq _ _).mp hp').trans
    ((incMsgAgeUnboundedPred_iff_eq _ _).mp (incMsgAgeUnboundedPred_image_succ B)).symm,
   fun h => h ▸ incMsgAgeUnboundedPred_image_succ B⟩

end PredicateEncoding

/-! ### Counter encoding of the message buffer -/

section CounterEncoding

/-- Age predicate encoded in LSB-first binary by a natural-number counter `buf`. -/
def counterAgePred (buf k : ℕ) : Prop := buf.testBit k = true
/-- Definitional unfolding of `counterAgePred`. -/
lemma counterAgePred_def (buf k : ℕ) : counterAgePred buf k = (buf.testBit k = true) := rfl
@[simp] lemma counterAgePred_zero (k : ℕ) : ¬ counterAgePred 0 k := by simp [counterAgePred]

private lemma testBit_eq_decide_mod_two (n k : ℕ) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with | inl h => simp [h] | inr h => simp [h]

private lemma testBit_mul_two_succ (n k : ℕ) : (n * 2).testBit (k + 1) = n.testBit k := by
  rw [testBit_eq_decide_mod_two, testBit_eq_decide_mod_two, Nat.pow_succ,
    Nat.mul_div_mul_right n (2 ^ k) (by omega)]

private lemma mod_two_zero_of_testBit_zero_false {n : ℕ} (h0 : n.testBit 0 = false) :
    n % 2 = 0 := by
  rw [testBit_eq_decide_mod_two, Nat.pow_zero, Nat.div_one] at h0
  cases Nat.mod_two_eq_zero_or_one n with | inl h => exact h | inr h => simp [h] at h0

private lemma testBit_add_one_of_even {n k : ℕ} (h0 : n.testBit 0 = false) :
    (n + 1).testBit k = if k = 0 then true else n.testBit k := by
  have hmod := mod_two_zero_of_testBit_zero_false h0
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
  cases k with
  | zero => rw [testBit_eq_decide_mod_two]; simp [(by omega : (2 * q + 1) % 2 = 1)]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [testBit_eq_decide_mod_two, testBit_eq_decide_mod_two, Nat.pow_succ',
      ← Nat.div_div_eq_div_mul, (by omega : (2 * q + 1) / 2 = q),
      Nat.mul_div_mul_left q (2 ^ m) (by omega)]

private lemma testBit_two_pow_add_of_lt {Δ r k : ℕ} (hk : k < Δ) :
    (2 ^ Δ + r).testBit k = r.testBit k := by
  rw [testBit_eq_decide_mod_two, testBit_eq_decide_mod_two]
  have hpow : 2 ^ Δ = 2 ^ k * (2 * 2 ^ (Δ - k - 1)) := by
    conv_lhs => rw [show Δ = k + (1 + (Δ - k - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k),
    (by omega : (2 * 2 ^ (Δ - k - 1) + r / 2 ^ k) % 2 = (r / 2 ^ k) % 2)]

private lemma testBit_two_pow_add_self {Δ r : ℕ} (hr : r < 2 ^ Δ) :
    (2 ^ Δ + r).testBit Δ = true := by
  rw [testBit_eq_decide_mod_two, (by ring : 2 ^ Δ + r = 2 ^ Δ * 1 + r),
    Nat.mul_add_div (Nat.two_pow_pos Δ), Nat.div_eq_of_lt hr]; rfl

/-- A counter has no active bit at age `≥ Δ` iff it is strictly less than `2 ^ Δ`. -/
theorem counterAgePred_bounded_iff (Δ buf : ℕ) :
    (∀ x ≥ Δ, ¬ counterAgePred buf x) ↔ buf < 2 ^ Δ := by
  constructor
  · intro hall; induction Δ generalizing buf with
    | zero =>
      simp [Nat.zero_of_testBit_eq_false fun x => Bool.eq_false_iff.mpr (hall x (Nat.zero_le x))]
    | succ d ih =>
      have hlt : buf / 2 < 2 ^ d := ih (buf / 2) fun y hy hyb => hall (y + 1) (by omega) (by
        simpa [counterAgePred, testBit_eq_decide_mod_two, Nat.pow_succ',
          Nat.div_div_eq_div_mul] using hyb)
      rw [Nat.pow_succ']; omega
  · intro hlt x hx
    simp [counterAgePred, Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hx))]

/-- A counter encodes at least one in-transit message iff it is nonzero. -/
theorem counterAgePred_nonempty_iff (buf : ℕ) : (∃ x, counterAgePred buf x) ↔ buf ≠ 0 :=
  ⟨fun ⟨x, hx⟩ h0 => counterAgePred_zero x (h0 ▸ hx),
   fun hne => let ⟨i, hi, _⟩ := Nat.exists_most_significant_bit hne; ⟨i, hi⟩⟩

/-- Incrementing `buf` by `1` implements `AddFreshMsgPred` whenever bit `0` of `buf` is off. -/
theorem addFreshMsgPred_counterAgePred {buf : ℕ} (h0 : ¬ counterAgePred buf 0) :
    AddFreshMsgPred (counterAgePred buf) (counterAgePred (buf + 1)) := by
  have hb0 : buf.testBit 0 = false := Bool.eq_false_iff.mpr h0
  exact ⟨by simp [counterAgePred, testBit_add_one_of_even hb0],
    fun x hx => by simp [counterAgePred, testBit_add_one_of_even hb0, Nat.ne_of_gt hx]⟩

/-- Sharpness of `buf + 1`: if bit `0` of `buf` is on, adding `1` fails `AddFreshMsgPred`. -/
theorem not_addFreshMsgPred_counterAgePred_of_bit_zero {buf : ℕ} (h0 : counterAgePred buf 0) :
    ¬ AddFreshMsgPred (counterAgePred buf) (counterAgePred (buf + 1)) := by
  intro ⟨h0', _⟩
  rw [counterAgePred, testBit_eq_decide_mod_two, Nat.pow_zero, Nat.div_one] at h0 h0'
  have hm1 := of_decide_eq_true h0; have hm2 := of_decide_eq_true h0'; omega

/-- Concrete sharpness witness (`buf = 1`): adding `1` carries out of bit `0` into bit `1`. -/
theorem sharpness_counterAgePred_one :
    counterAgePred 1 0 ∧ ¬ counterAgePred (1 + 1) 0 ∧ ¬ counterAgePred 1 1 ∧
      counterAgePred (1 + 1) 1 ∧ ¬ AddFreshMsgPred (counterAgePred 1) (counterAgePred (1 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, not_addFreshMsgPred_counterAgePred_of_bit_zero ?_⟩ <;>
    (simp only [counterAgePred]; decide)

/-- Multiplying `buf` by `2` implements `IncMsgAgeUnboundedPred` for every counter `buf`. -/
theorem incMsgAgeUnboundedPred_counterAgePred_mul_two (buf : ℕ) :
    IncMsgAgeUnboundedPred (counterAgePred buf) (counterAgePred (buf * 2)) :=
  ⟨by simp [counterAgePred], fun x => by simp [counterAgePred, testBit_mul_two_succ]⟩

/-- Immediately after multiplying by `2`, bit `0` of the counter is always `false`. -/
theorem not_counterAgePred_mul_two_zero (buf : ℕ) : ¬ counterAgePred (buf * 2) 0 :=
  (incMsgAgeUnboundedPred_counterAgePred_mul_two buf).1

/-- Sending a fresh message immediately after age increment (`buf * 2 + 1`) satisfies
`AddFreshMsgPred`. -/
theorem addFreshMsgPred_after_mul_two (buf : ℕ) :
    AddFreshMsgPred (counterAgePred (buf * 2)) (counterAgePred (buf * 2 + 1)) :=
  addFreshMsgPred_counterAgePred (not_counterAgePred_mul_two_zero buf)

/-- Concrete age-increment benchmark (`buf = 6`, `buf' = 12`): ages `1, 2` shift to `2, 3`. -/
theorem figure_incMsgAge_six_twelve :
    (∀ k, counterAgePred 6 k ↔ k = 1 ∨ k = 2) ∧
      (∀ k, counterAgePred 12 k ↔ k = 2 ∨ k = 3) ∧
      IncMsgAgeUnboundedPred (counterAgePred 6) (counterAgePred 12) := by
  refine ⟨fun k => ?_, fun k => ?_, incMsgAgeUnboundedPred_counterAgePred_mul_two 6⟩
  · match k with
    | 0 | 1 | 2 => simp only [counterAgePred]; decide
    | k + 3 => simp [(counterAgePred_bounded_iff 3 6).mpr (by norm_num) (k + 3) (by omega)]
  · match k with
    | 0 | 1 | 2 | 3 => simp only [counterAgePred]; decide
    | k + 4 => simp [(counterAgePred_bounded_iff 4 12).mpr (by norm_num) (k + 4) (by omega)]

/-- Exact arithmetic/bitwise characterization of `MsgDeliveryPred` on counters. -/
theorem msgDeliveryPred_counterAgePred_iff (Δ buf buf' : ℕ) :
    MsgDeliveryPred Δ (counterAgePred buf) (counterAgePred buf') ↔
      buf ≠ 0 ∧ buf' < 2 ^ Δ ∧ (∀ k, buf'.testBit k = true → buf.testBit k = true) ∧
        buf' ≠ buf := by
  rw [msgDeliveryPred_def, counterAgePred_nonempty_iff, counterAgePred_bounded_iff]
  refine ⟨fun ⟨hne, hlt, hsub, ⟨_, hx⟩⟩ => ⟨hne, hlt, hsub, fun heq => hx (heq ▸ Iff.rfl)⟩,
    fun ⟨hne, hlt, hsub, hne'⟩ => ⟨hne, hlt, hsub, ?_⟩⟩
  by_contra hall; push Not at hall
  exact hne' (Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr (hall k))

/-- Delivery example (`buf = 3`, `Δ = 1`): post-delivery counters are precisely `0` or `1`. -/
theorem delivery_example_three_one (buf' : ℕ) :
    MsgDeliveryPred 1 (counterAgePred 3) (counterAgePred buf') ↔ buf' = 0 ∨ buf' = 1 := by
  rw [msgDeliveryPred_counterAgePred_iff]; constructor
  · rintro ⟨_, hlt, _, _⟩; have : buf' < 2 := by simpa using hlt
    omega
  · rintro (rfl | rfl)
    · exact ⟨by decide, by norm_num, fun _ h => by simp at h, by decide⟩
    · refine ⟨by decide, by norm_num, fun k hk => ?_, by decide⟩
      match k with
      | 0 => decide
      | k + 1 =>
        have hlt : 1 < 2 ^ (k + 1) :=
          lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k + 1))
        rw [Nat.testBit_eq_false_of_lt hlt] at hk; contradiction

/-- Delivery example (`buf = 2`, `Δ = 1`): post-delivery counter must be `0`. -/
theorem delivery_example_two_one (buf' : ℕ) :
    MsgDeliveryPred 1 (counterAgePred 2) (counterAgePred buf') ↔ buf' = 0 := by
  rw [msgDeliveryPred_counterAgePred_iff]; constructor
  · rintro ⟨_, hlt, hsub, _⟩; have hlt2 : buf' < 2 := by simpa using hlt
    have h0 : buf'.testBit 0 = false := Bool.eq_false_iff.mpr fun h => by
      have : (2 : ℕ).testBit 0 = true := hsub 0 h; contradiction
    have hmod := mod_two_zero_of_testBit_zero_false h0; omega
  · rintro rfl; exact ⟨by decide, by norm_num, fun _ h => by simp at h, by decide⟩

end CounterEncoding

/-! ### Abstraction of old messages and bounded counter update -/

section OldMessageAbstraction

/-- Age-capping abstraction map with threshold `Δ`. -/
def abstractOldPred (Δ : ℕ) (p : ℕ → Prop) : ℕ → Prop :=
  fun k => if k < Δ then p k else if k = Δ then ∃ x ≥ Δ, p x else False
/-- Definitional unfolding of `abstractOldPred`. -/
lemma abstractOldPred_def (Δ : ℕ) (p : ℕ → Prop) (k : ℕ) : abstractOldPred Δ p k =
    (if k < Δ then p k else if k = Δ then ∃ x ≥ Δ, p x else False) := rfl
@[simp, grind =] lemma abstractOldPred_lt {Δ k : ℕ} (p : ℕ → Prop) (hk : k < Δ) :
    abstractOldPred Δ p k ↔ p k := by simp [abstractOldPred, hk]
@[simp, grind =] lemma abstractOldPred_eq (Δ : ℕ) (p : ℕ → Prop) :
    abstractOldPred Δ p Δ ↔ ∃ x ≥ Δ, p x := by simp [abstractOldPred]
@[simp] lemma abstractOldPred_gt {Δ k : ℕ} (p : ℕ → Prop) (hk : Δ < k) :
    ¬ abstractOldPred Δ p k := by simp [abstractOldPred, Nat.not_lt_of_gt hk, Nat.ne_of_gt hk]

private lemma abstractOldPred_witness {Δ x : ℕ} {p : ℕ → Prop} (hax : abstractOldPred Δ p x) :
    ∃ z, p z ∧ (Δ ≤ x → Δ ≤ z) :=
  if hlt : x < Δ then
    ⟨x, (abstractOldPred_lt p hlt).mp hax, fun h => absurd h (Nat.not_le_of_lt hlt)⟩
  else if heq : x = Δ then
    let ⟨z, hz, hpz⟩ := (abstractOldPred_eq Δ p).mp (heq ▸ hax); ⟨z, hpz, fun _ => hz⟩
  else False.elim (abstractOldPred_gt p (by omega) hax)

/-- Applying `abstractOldPred Δ` twice has no further effect. -/
@[simp, grind =] theorem abstractOldPred_idemp (Δ : ℕ) (p : ℕ → Prop) :
    abstractOldPred Δ (abstractOldPred Δ p) = abstractOldPred Δ p := by
  funext k; apply propext; by_cases hlt : k < Δ
  · simp [hlt]
  · by_cases heq : k = Δ
    · subst heq; simp only [abstractOldPred_eq]
      exact ⟨fun ⟨x, hx, hax⟩ => let ⟨z, hpz, hxz⟩ := abstractOldPred_witness hax; ⟨z, hxz hx, hpz⟩,
        fun h => ⟨k, le_rfl, (abstractOldPred_eq k p).mpr h⟩⟩
    · simp [abstractOldPred_gt _ (by omega : Δ < k)]

/-- On counters bounded by `2 ^ (Δ + 1)`, `abstractOldPred Δ` is the identity. -/
theorem abstractOldPred_counterAgePred_of_lt {Δ buf : ℕ} (hbuf : buf < 2 ^ (Δ + 1)) :
    abstractOldPred Δ (counterAgePred buf) = counterAgePred buf := by
  have hcap := (counterAgePred_bounded_iff (Δ + 1) buf).mpr hbuf
  funext k; apply propext; by_cases hlt : k < Δ
  · simp [hlt]
  · by_cases heq : k = Δ
    · subst heq; simp only [abstractOldPred_eq]
      exact ⟨fun ⟨x, hx, hbx⟩ =>
        if hxe : x = k then hxe ▸ hbx else False.elim (hcap x (by omega) hbx),
        fun h => ⟨k, le_rfl, h⟩⟩
    · simp [abstractOldPred_gt _ (by omega : Δ < k), hcap k (by omega)]

/-- Abstracted age-increment relation on age predicates with threshold `Δ`. -/
def IncMsgAgeAbstractPred (Δ : ℕ) (p p' : ℕ → Prop) : Prop :=
  ¬ p' 0 ∧ (∀ x, x + 2 ≤ Δ → (p' (x + 1) ↔ p x)) ∧
    (p' Δ ↔ p Δ ∨ p (Δ - 1)) ∧ (∀ x > Δ, ¬ p' x)
/-- Definitional unfolding of `IncMsgAgeAbstractPred`. -/
lemma incMsgAgeAbstractPred_def (Δ : ℕ) (p p' : ℕ → Prop) : IncMsgAgeAbstractPred Δ p p' =
    (¬ p' 0 ∧ (∀ x, x + 2 ≤ Δ → (p' (x + 1) ↔ p x)) ∧
      (p' Δ ↔ p Δ ∨ p (Δ - 1)) ∧ (∀ x > Δ, ¬ p' x)) := rfl

/-- Exact equivalence between `0 ≤ x ≤ Δ - 2` over `ℤ` and `x + 2 ≤ Δ` over `ℕ`. -/
theorem int_sub_two_range_iff (x Δ : ℕ) :
    ((0 : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (Δ : ℤ) - 2) ↔ x + 2 ≤ Δ := by omega

/-- When `Δ ≥ 2`, `x + 2 ≤ Δ` agrees with natural-number subtraction `x ≤ Δ - 2`. -/
theorem incMsgAgeAbstractPred_iff_nat_sub {Δ : ℕ} (hΔ : 2 ≤ Δ) (p p' : ℕ → Prop) :
    IncMsgAgeAbstractPred Δ p p' ↔
      ¬ p' 0 ∧ (∀ x ≤ Δ - 2, (p' (x + 1) ↔ p x)) ∧ (p' Δ ↔ p Δ ∨ p (Δ - 1)) ∧
        (∀ x > Δ, ¬ p' x) := by
  have hrange : ∀ x : ℕ, x + 2 ≤ Δ ↔ x ≤ Δ - 2 := fun x => by omega
  simp only [IncMsgAgeAbstractPred, hrange]

/-- Edge-case witness at `Δ = 1` distinguishing `x + 2 ≤ Δ` from `x ≤ Δ - 2` in `ℕ`. -/
theorem incMsgAgeAbstractPred_one_vs_nat_sub :
    let p : ℕ → Prop := fun k => k = 1; let p' : ℕ → Prop := fun k => k = 1
    IncMsgAgeAbstractPred 1 p p' ∧ ¬ (∀ x ≤ 1 - 2, (p' (x + 1) ↔ p x)) :=
  ⟨⟨by omega, fun _ _ => by omega, by simp, fun _ _ => by omega⟩,
   fun h => by have h0 := (h 0 (by omega)).mp rfl; omega⟩

/-- Abstraction commutation theorem: for every `Δ ≥ 1`, abstracting both sides of an
unbounded age-increment transition yields an `IncMsgAgeAbstractPred Δ` transition. -/
theorem incMsgAgeAbstractPred_comm {Δ : ℕ} (hΔ : 1 ≤ Δ) {p p' : ℕ → Prop}
    (hinc : IncMsgAgeUnboundedPred p p') :
    IncMsgAgeAbstractPred Δ (abstractOldPred Δ p) (abstractOldPred Δ p') := by
  rcases hinc with ⟨h0, hsucc⟩
  refine ⟨by simpa [abstractOldPred_lt p' hΔ] using h0, fun x hx => ?_, ?_, fun x hx =>
    abstractOldPred_gt p' hx⟩
  · rw [abstractOldPred_lt p' (by omega), abstractOldPred_lt p (by omega)]; exact hsucc x
  · rw [abstractOldPred_eq, abstractOldPred_eq, abstractOldPred_lt p (by omega : Δ - 1 < Δ)]
    refine ⟨fun ⟨y, hy, hy'⟩ => ?_, fun h => ?_⟩
    · have hpy : p (y - 1) := (hsucc (y - 1)).mp ((by omega : (y - 1) + 1 = y) ▸ hy')
      exact if hyΔ : y = Δ then Or.inr (hyΔ ▸ hpy) else Or.inl ⟨y - 1, by omega, hpy⟩
    · rcases h with ⟨y, hy, hpy⟩ | hprev
      · exact ⟨y + 1, by omega, (hsucc y).mpr hpy⟩
      · exact ⟨Δ, le_rfl, (by omega : (Δ - 1) + 1 = Δ) ▸ (hsucc (Δ - 1)).mpr hprev⟩

/-- Delivery predicates commute identically with old-message abstraction. -/
theorem msgDeliveryPred_abstractOldPred_iff (Δ : ℕ) (p q' : ℕ → Prop) :
    MsgDeliveryPred Δ (abstractOldPred Δ p) q' ↔ MsgDeliveryPred Δ p q' := by
  have hsub_iff : ∀ hlt : ∀ x ≥ Δ, ¬ q' x,
      (∀ x, q' x → abstractOldPred Δ p x) ↔ ∀ x, q' x → p x := fun hlt =>
    ⟨fun h x hx => (abstractOldPred_lt p (by by_contra hge; exact hlt x (by omega) hx)).mp (h x hx),
     fun h x hx =>
       (abstractOldPred_lt p (by by_contra hge; exact hlt x (by omega) hx)).mpr (h x hx)⟩
  constructor
  · rintro ⟨⟨_, hax⟩, hlt, hsub, ⟨y, hy⟩⟩
    obtain ⟨z₀, hpz₀, _⟩ := abstractOldPred_witness hax
    have hya := witness_diff_of_imp hy (hsub y)
    refine ⟨⟨z₀, hpz₀⟩, hlt, (hsub_iff hlt).mp hsub, ?_⟩
    by_cases hylt : y < Δ
    · exact ⟨y, fun heq => hya.2 (heq.mpr ((abstractOldPred_lt p hylt).mp hya.1))⟩
    · obtain ⟨z₁, hpz₁, hyz⟩ := abstractOldPred_witness hya.1
      exact ⟨z₁, fun heq => hlt z₁ (hyz (Nat.le_of_not_lt hylt)) (heq.mpr hpz₁)⟩
  · rintro ⟨⟨x, hpx⟩, hlt, hsub, ⟨y, hy⟩⟩
    have hex : ∃ z, abstractOldPred Δ p z :=
      if hxlt : x < Δ then ⟨x, (abstractOldPred_lt p hxlt).mpr hpx⟩
      else ⟨Δ, (abstractOldPred_eq Δ p).mpr ⟨x, Nat.le_of_not_lt hxlt, hpx⟩⟩
    have hyp := witness_diff_of_imp hy (hsub y)
    refine ⟨hex, hlt, (hsub_iff hlt).mpr hsub, ?_⟩
    exact if hylt : y < Δ then
      ⟨y, fun heq => hyp.2 (heq.mpr ((abstractOldPred_lt p hylt).mpr hyp.1))⟩
    else ⟨Δ, fun heq => hlt Δ le_rfl
      (heq.mpr ((abstractOldPred_eq Δ p).mpr ⟨y, Nat.le_of_not_lt hylt, hyp.1⟩))⟩

/-- Delivery soundness (forward): concrete delivery implies abstract delivery. -/
theorem msgDeliveryPred_to_abstractOldPred {Δ : ℕ} {p p' : ℕ → Prop}
    (hdel : MsgDeliveryPred Δ p p') : ∃ q', MsgDeliveryPred Δ (abstractOldPred Δ p) q' :=
  ⟨p', (msgDeliveryPred_abstractOldPred_iff Δ p p').mpr hdel⟩

/-- Delivery soundness (backward): abstract delivery lifts back to concrete delivery. -/
theorem msgDeliveryPred_from_abstractOldPred {Δ : ℕ} {p q' : ℕ → Prop}
    (hdel : MsgDeliveryPred Δ (abstractOldPred Δ p) q') : ∃ p', MsgDeliveryPred Δ p p' :=
  ⟨q', (msgDeliveryPred_abstractOldPred_iff Δ p q').mp hdel⟩

/-- Fresh-message insertion commutes with old-message abstraction whenever `Δ ≥ 1`. -/
theorem addFreshMsgPred_abstractOldPred {Δ : ℕ} (hΔ : 1 ≤ Δ) {p p' : ℕ → Prop}
    (hadd : AddFreshMsgPred p p') :
    AddFreshMsgPred (abstractOldPred Δ p) (abstractOldPred Δ p') := by
  rcases hadd with ⟨h0, hpos⟩; refine ⟨(abstractOldPred_lt p' hΔ).mpr h0, fun x hx => ?_⟩
  by_cases hxlt : x < Δ
  · rw [abstractOldPred_lt p' hxlt, abstractOldPred_lt p hxlt]; exact hpos x hx
  · by_cases hxeq : x = Δ
    · subst hxeq; rw [abstractOldPred_eq, abstractOldPred_eq]
      exact ⟨fun ⟨z, hz, hp'z⟩ => ⟨z, hz, (hpos z (by omega)).mp hp'z⟩,
        fun ⟨z, hz, hpz⟩ => ⟨z, hz, (hpos z (by omega)).mpr hpz⟩⟩
    · simp [abstractOldPred_gt _ (by omega : Δ < x)]

/-- Bounded counter update for age increment with old-message threshold `Δ`. -/
def incMsgAgeCounter (Δ buf : ℕ) : ℕ :=
  if buf < 2 ^ Δ then buf * 2
  else if buf ≥ 2 ^ Δ + 2 ^ (Δ - 1) then buf * 2 - 2 ^ (Δ + 1)
  else buf * 2 - 2 ^ (Δ + 1) + 2 ^ Δ
/-- Definitional unfolding of `incMsgAgeCounter`. -/
lemma incMsgAgeCounter_def (Δ buf : ℕ) : incMsgAgeCounter Δ buf =
    (if buf < 2 ^ Δ then buf * 2
    else if buf ≥ 2 ^ Δ + 2 ^ (Δ - 1) then buf * 2 - 2 ^ (Δ + 1)
    else buf * 2 - 2 ^ (Δ + 1) + 2 ^ Δ) := rfl

/-- `incMsgAgeCounter` preserves the counter bound `< 2 ^ (Δ + 1)` for `Δ ≥ 1`. -/
theorem incMsgAgeCounter_lt {Δ buf : ℕ} (hΔ : 1 ≤ Δ) (hbuf : buf < 2 ^ (Δ + 1)) :
    incMsgAgeCounter Δ buf < 2 ^ (Δ + 1) := by
  have h2d : 2 ^ (Δ + 1) = 2 * 2 ^ Δ := by rw [Nat.pow_succ']
  have h2dm1 : 2 ^ Δ = 2 * 2 ^ (Δ - 1) := by
    conv_lhs => rw [show Δ = (Δ - 1) + 1 by omega, Nat.pow_succ']
  unfold incMsgAgeCounter; split_ifs <;> omega

/-- Bit-level equivalence theorem for the bounded counter update: for all `Δ ≥ 1` and
`buf < 2 ^ (Δ + 1)`, `incMsgAgeCounter Δ buf` stays below `2 ^ (Δ + 1)` and satisfies
`IncMsgAgeAbstractPred Δ`. -/
theorem incMsgAgeCounter_spec {Δ buf : ℕ} (hΔ : 1 ≤ Δ) (hbuf : buf < 2 ^ (Δ + 1)) :
    incMsgAgeCounter Δ buf < 2 ^ (Δ + 1) ∧
      IncMsgAgeAbstractPred Δ (counterAgePred buf)
        (counterAgePred (incMsgAgeCounter Δ buf)) := by
  have hbound := incMsgAgeCounter_lt hΔ hbuf; refine ⟨hbound, ?_⟩
  have h2d : 2 ^ (Δ + 1) = 2 * 2 ^ Δ := by rw [Nat.pow_succ']
  have h2dm1 : 2 ^ Δ = 2 * 2 ^ (Δ - 1) := by
    conv_lhs => rw [show Δ = (Δ - 1) + 1 by omega, Nat.pow_succ']
  have hΔ1 : (Δ - 1) + 1 = Δ := by omega
  unfold incMsgAgeCounter; split_ifs with h1 h2
  · have hhi : ∀ x > Δ, ¬ counterAgePred (buf * 2) x :=
      fun x hx => (counterAgePred_bounded_iff (Δ + 1) (buf * 2)).mpr (by omega) x (by omega)
    refine ⟨by simp [counterAgePred], fun x _ => by simp [counterAgePred, testBit_mul_two_succ],
      ?_, hhi⟩
    have hbΔ : buf.testBit Δ = false := Nat.testBit_eq_false_of_lt h1
    simp only [counterAgePred]; conv_lhs => rw [← hΔ1, testBit_mul_two_succ]
    simp [hbΔ]
  · obtain ⟨r, hr_eq⟩ : ∃ r, buf = 2 ^ Δ + r := ⟨buf - 2 ^ Δ, by omega⟩
    have hr_lt : r < 2 ^ Δ := by omega
    have hr_ge : 2 ^ (Δ - 1) ≤ r := by omega
    rw [show buf * 2 - 2 ^ (Δ + 1) = r * 2 by omega]
    have hhi : ∀ x > Δ, ¬ counterAgePred (r * 2) x :=
      fun x hx => (counterAgePred_bounded_iff (Δ + 1) (r * 2)).mpr (by omega) x (by omega)
    have hbrprev : r.testBit (Δ - 1) = true := by
      rw [show r = 2 ^ (Δ - 1) + (r - 2 ^ (Δ - 1)) by omega]
      exact testBit_two_pow_add_self (by omega)
    refine ⟨by simp [counterAgePred], fun x hx => ?_, ?_, hhi⟩
    · simp only [counterAgePred, testBit_mul_two_succ, hr_eq,
        testBit_two_pow_add_of_lt (by omega : x < Δ)]
    · simp only [counterAgePred, hr_eq, testBit_two_pow_add_self hr_lt, true_or, iff_true]
      conv_lhs => rw [← hΔ1, testBit_mul_two_succ]; exact hbrprev
  · obtain ⟨r, hr_eq⟩ : ∃ r, buf = 2 ^ Δ + r := ⟨buf - 2 ^ Δ, by omega⟩
    have hr_ltm1 : r < 2 ^ (Δ - 1) := by omega
    have hr_lt : r < 2 ^ Δ := by omega
    have hr2_lt : r * 2 < 2 ^ Δ := by omega
    rw [show buf * 2 - 2 ^ (Δ + 1) + 2 ^ Δ = 2 ^ Δ + r * 2 by omega]
    have hhi : ∀ x > Δ, ¬ counterAgePred (2 ^ Δ + r * 2) x :=
      fun x hx => (counterAgePred_bounded_iff (Δ + 1) (2 ^ Δ + r * 2)).mpr (by omega) x (by omega)
    refine ⟨by simp [counterAgePred, testBit_two_pow_add_of_lt hΔ], fun x hx => ?_, ?_, hhi⟩
    · simp only [counterAgePred, hr_eq, testBit_two_pow_add_of_lt (by omega : x + 1 < Δ),
        testBit_two_pow_add_of_lt (by omega : x < Δ), testBit_mul_two_succ]
    · simp [counterAgePred, hr_eq, testBit_two_pow_add_self hr_lt, testBit_two_pow_add_self hr2_lt]

/-- Immediately after `incMsgAgeCounter Δ buf` (`Δ ≥ 1`, `buf < 2 ^ (Δ + 1)`), bit `0` is
`false`. -/
theorem not_counterAgePred_incMsgAgeCounter_zero {Δ buf : ℕ} (hΔ : 1 ≤ Δ)
    (hbuf : buf < 2 ^ (Δ + 1)) : ¬ counterAgePred (incMsgAgeCounter Δ buf) 0 :=
  (incMsgAgeCounter_spec hΔ hbuf).2.1

/-- Sending a fresh message immediately after `incMsgAgeCounter` (`+ 1`) satisfies both
`AddFreshMsgPred` and `< 2 ^ (Δ + 1)`. -/
theorem addFreshMsgPred_after_incMsgAgeCounter {Δ buf : ℕ} (hΔ : 1 ≤ Δ)
    (hbuf : buf < 2 ^ (Δ + 1)) :
    incMsgAgeCounter Δ buf + 1 < 2 ^ (Δ + 1) ∧
      AddFreshMsgPred (counterAgePred (incMsgAgeCounter Δ buf))
        (counterAgePred (incMsgAgeCounter Δ buf + 1)) := by
  have hspec := incMsgAgeCounter_spec hΔ hbuf; have hlt := hspec.1
  have heven := mod_two_zero_of_testBit_zero_false (Bool.eq_false_iff.mpr hspec.2.1)
  have hpow_even : 2 ^ (Δ + 1) % 2 = 0 := by rw [Nat.pow_succ']; omega
  exact ⟨by omega, addFreshMsgPred_counterAgePred hspec.2.1⟩

/-- Concrete bounded age-increment example: `Δ = 2`, `buf = 6 ↦ 4`, matching abstraction of
`6 * 2 = 12`. -/
theorem figure_abstract_six_four :
    incMsgAgeCounter 2 6 = 4 ∧ IncMsgAgeAbstractPred 2 (counterAgePred 6) (counterAgePred 4) ∧
      abstractOldPred 2 (counterAgePred 12) = counterAgePred 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · simpa [show incMsgAgeCounter 2 6 = 4 by decide] using
      (incMsgAgeCounter_spec (Δ := 2) (buf := 6) (by omega) (by norm_num)).2
  · funext k; apply propext; match k with
    | 0 => simp [counterAgePred]
    | 1 => simp only [abstractOldPred_lt _ (by omega : 1 < 2), counterAgePred]; decide
    | 2 => simp only [abstractOldPred_eq, counterAgePred]
           exact ⟨fun _ => by decide, fun _ => ⟨2, le_rfl, by decide⟩⟩
    | k + 3 => simp [(counterAgePred_bounded_iff 3 4).mpr (by norm_num) (k + 3) (by omega)]

/-- Concrete bounded age-increment example: `Δ = 2`, `buf = 5 ↦ 6`. -/
theorem figure_abstract_five_six :
    incMsgAgeCounter 2 5 = 6 ∧ IncMsgAgeAbstractPred 2 (counterAgePred 5) (counterAgePred 6) :=
  ⟨by decide, by simpa [show incMsgAgeCounter 2 5 = 6 by decide] using
    (incMsgAgeCounter_spec (Δ := 2) (buf := 5) (by omega) (by norm_num)).2⟩

end OldMessageAbstraction

/-! ### Encoding relative process speed with timers -/

section RelativeSpeedTimers

/-- Single-step timer transition relation with upper bound `Φ`. -/
def TimerStep (Φ t t' : ℕ) : Prop := t' = 0 ∨ (t < Φ ∧ t' = t + 1)
/-- Definitional unfolding of `TimerStep`. -/
lemma timerStep_def (Φ t t' : ℕ) : TimerStep Φ t t' = (t' = 0 ∨ (t < Φ ∧ t' = t + 1)) := rfl

/-- Bounded-increment variant of `TimerStep` using the strict guard `t < Φ - 1`. -/
def TimerStepTLA (Φ t t' : ℕ) : Prop := t' = 0 ∨ (t < Φ - 1 ∧ t' = t + 1)
/-- Definitional unfolding of `TimerStepTLA`. -/
lemma timerStepTLA_def (Φ t t' : ℕ) :
    TimerStepTLA Φ t t' = (t' = 0 ∨ (t < Φ - 1 ∧ t' = t + 1)) := rfl
@[simp, grind =] theorem timerStepTLA_iff_timerStep (Φ t t' : ℕ) :
    TimerStepTLA Φ t t' ↔ TimerStep (Φ - 1) t t' := Iff.rfl

/-- `TimerStep Φ` preserves the invariant `t ≤ Φ`. -/
theorem timerStep_preserves_le {Φ t t' : ℕ} (_ht : t ≤ Φ) (hstep : TimerStep Φ t t') :
    t' ≤ Φ := by rcases hstep with rfl | ⟨hlt, rfl⟩ <;> omega

/-- Any execution of `TimerStep Φ` starting at `timer 0 ≤ Φ` satisfies `timer k ≤ Φ`. -/
theorem timerTrace_le {Φ : ℕ} {timer : ℕ → ℕ} (h0 : timer 0 ≤ Φ)
    (hstep : ∀ k, TimerStep Φ (timer k) (timer (k + 1))) (k : ℕ) : timer k ≤ Φ := by
  induction k with | zero => exact h0 | succ n ih => exact timerStep_preserves_le ih (hstep n)

/-- Every contiguous interval `[k, k + Φ]` of a `TimerStep Φ` execution with `timer 0 ≤ Φ`
contains an index `m` where `timer m = 0`. -/
theorem timerTrace_exists_zero_in_window {Φ : ℕ} {timer : ℕ → ℕ} (h0 : timer 0 ≤ Φ)
    (hstep : ∀ k, TimerStep Φ (timer k) (timer (k + 1))) (k : ℕ) :
    ∃ m, k ≤ m ∧ m ≤ k + Φ ∧ timer m = 0 := by
  by_contra hnone; push Not at hnone
  have hincr : ∀ j ≤ Φ, timer (k + j) = timer k + j := by
    intro j hj; induction j with
    | zero => simp
    | succ d ih =>
      have hd := ih (by omega); have hnz := hnone (k + (d + 1)) (by omega) (by omega)
      rcases hstep (k + d) with hz | ⟨_, hnext⟩
      · exact False.elim (hnz (by simpa [Nat.add_assoc] using hz))
      · rw [← Nat.add_assoc, hnext, hd]; omega
  have hstart := hnone k le_rfl (Nat.le_add_right k Φ)
  have hend := hincr Φ le_rfl; have hle := timerTrace_le h0 hstep (k + Φ); omega

/-- Under `TimerStepTLA Φ` (`Φ ≥ 1`) with `timer 0 < Φ`, every contiguous block
`[k, k + (Φ - 1)]` of `Φ` steps contains a reset `timer m = 0`. -/
theorem timerTraceTLA_exists_zero_in_window {Φ : ℕ} (_hΦ : 1 ≤ Φ) {timer : ℕ → ℕ}
    (h0 : timer 0 < Φ) (hstep : ∀ k, TimerStepTLA Φ (timer k) (timer (k + 1))) (k : ℕ) :
    ∃ m, k ≤ m ∧ m ≤ k + (Φ - 1) ∧ timer m = 0 :=
  timerTrace_exists_zero_in_window (by omega)
    (fun n => (timerStepTLA_iff_timerStep Φ _ _).mp (hstep n)) k

end RelativeSpeedTimers

/-! ### Liveness-to-safety reductions over LTL traces -/

section LivenessToSafety

/-- Canonical state-predicate valuation evaluating `p : State → Prop` directly at `s : State`. -/
def stateVal {State : Type*} (s : State) (p : State → Prop) : Prop := p s
@[simp, grind =] lemma stateVal_def {State : Type*} (s : State) (p : State → Prop) :
    stateVal s p = p s := rfl

/-- LTL satisfaction of `□ ◇ rcv` coincides with infinitely-often delivery. -/
theorem satisfies_always_eventually_atom {State : Type*} (π : ℕ → State)
    (p : State → Prop) :
    LTL.Formula.Satisfies stateVal π (LTL.Formula.atom p).eventually.always ↔
      ∀ t, ∃ t' ≥ t, p (π t') := by rw [LTL.Formula.satisfies_always_eventually]; simp

private theorem bounded_monotone_stabilizes :
    ∀ C : ℕ, ∀ f : ℕ → ℕ, (∀ t, f t ≤ f (t + 1)) → (∀ t, f t < C) →
      ∃ t₀, ∀ t ≥ t₀, f t = f t₀ := by
  intro C; induction C with
  | zero => intro f _ hlt; exact False.elim (Nat.not_lt_zero (f 0) (hlt 0))
  | succ c ih =>
    intro f hmono hlt; by_cases hbelow : ∀ t, f t < c
    · exact ih f hmono hbelow
    · push Not at hbelow; obtain ⟨t₀, ht₀⟩ := hbelow; refine ⟨t₀, fun t ht => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
      have hge : f t₀ ≤ f (t₀ + k) := by
        induction k with | zero => simp | succ d ihd => exact le_trans ihd (hmono (t₀ + d))
      have hlt' := hlt (t₀ + k); omega

private theorem permanent_of_step {P : ℕ → Prop} (hstep : ∀ t, P t → P (t + 1)) {t₀ : ℕ}
    (ht₀ : P t₀) : ∀ t ≥ t₀, P t := by
  intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
  induction k with | zero => exact ht₀ | succ d ih => exact hstep (t₀ + d) ih

/-! #### Eventual Strong Accuracy reduction -/

section EventualStrongAccuracy

/-- State predicate formula `(Correct(1) ∧ Correct(2)) → ¬ Suspected(2, 1)`. -/
def esaAtom {State : Type*} (c₁ c₂ s₂₁ : State → Prop) : LTL.Formula (State → Prop) :=
  ((LTL.Formula.atom c₁).and (LTL.Formula.atom c₂)).imp (LTL.Formula.atom s₂₁).neg
/-- Definitional unfolding of `esaAtom`. -/
lemma esaAtom_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) : esaAtom c₁ c₂ s₂₁ =
    ((LTL.Formula.atom c₁).and (LTL.Formula.atom c₂)).imp (LTL.Formula.atom s₂₁).neg := rfl

/-- Eventual Strong Accuracy formula `◇ □ ((Correct(1) ∧ Correct(2)) → ¬ Suspected(2, 1))`. -/
def esaFormula {State : Type*} (c₁ c₂ s₂₁ : State → Prop) : LTL.Formula (State → Prop) :=
  (esaAtom c₁ c₂ s₂₁).always.eventually
/-- Definitional unfolding of `esaFormula`. -/
lemma esaFormula_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) :
    esaFormula c₁ c₂ s₂₁ = (esaAtom c₁ c₂ s₂₁).always.eventually := rfl

/-- Safety guard formula `□ (timeout ≥ g → (Correct(1) ∧ Correct(2) → ¬ Suspected(2, 1)))`. -/
def esaSafetyFormula {State : Type*} (c₁ c₂ s₂₁ : State → Prop)
    (to₂₁ : State → ℕ) (g : ℕ) : LTL.Formula (State → Prop) :=
  ((LTL.Formula.atom fun s => g ≤ to₂₁ s).imp (esaAtom c₁ c₂ s₂₁)).always
/-- Definitional unfolding of `esaSafetyFormula`. -/
lemma esaSafetyFormula_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) (to₂₁ : State → ℕ)
    (g : ℕ) : esaSafetyFormula c₁ c₂ s₂₁ to₂₁ g =
      ((LTL.Formula.atom fun s => g ≤ to₂₁ s).imp (esaAtom c₁ c₂ s₂₁)).always := rfl

/-- Trace semantics equivalence for `esaFormula`. -/
@[simp, grind =] theorem satisfies_esaFormula_iff {State : Type*} (π : ℕ → State)
    (c₁ c₂ s₂₁ : State → Prop) :
    LTL.Formula.Satisfies stateVal π (esaFormula c₁ c₂ s₂₁) ↔
      ∃ t₀, ∀ t ≥ t₀, c₁ (π t) ∧ c₂ (π t) → ¬ s₂₁ (π t) := by
  rw [esaFormula, LTL.Formula.satisfies_eventually_always]; simp [esaAtom]

/-- Trace semantics equivalence for `esaSafetyFormula`. -/
@[simp, grind =] theorem satisfies_esaSafetyFormula_iff {State : Type*} (π : ℕ → State)
    (c₁ c₂ s₂₁ : State → Prop) (to₂₁ : State → ℕ) (g : ℕ) :
    LTL.Formula.Satisfies stateVal π (esaSafetyFormula c₁ c₂ s₂₁ to₂₁ g) ↔
      ∀ t, g ≤ to₂₁ (π t) → c₁ (π t) ∧ c₂ (π t) → ¬ s₂₁ (π t) := by
  simp [esaSafetyFormula, esaAtom]

private theorem esa_of_non_always_correct {State : Type*} (π : ℕ → State)
    (c₁ c₂ s₂₁ : State → Prop) (hc1 : ∀ t, ¬ c₁ (π t) → ¬ c₁ (π (t + 1)))
    (hc2 : ∀ t, ¬ c₂ (π t) → ¬ c₂ (π (t + 1))) (hnot : ¬ ∀ t, c₁ (π t) ∧ c₂ (π t)) :
    ∃ t₀, ∀ t ≥ t₀, c₁ (π t) ∧ c₂ (π t) → ¬ s₂₁ (π t) := by
  push Not at hnot; obtain ⟨t₀, ht₀⟩ := hnot; classical
  exact if h1 : c₁ (π t₀) then
    ⟨t₀, fun t ht ⟨_, hc2t⟩ => False.elim (permanent_of_step hc2 (ht₀ h1) t ht hc2t)⟩
  else ⟨t₀, fun t ht ⟨hc1t, _⟩ => False.elim (permanent_of_step hc1 h1 t ht hc1t)⟩

section
variable {State : Type*} (π : ℕ → State)
  (correct₁ correct₂ suspected₂₁ rcvMsg₂₁ : State → Prop) (timeout₂₁ : State → ℕ)
  (hc1 : ∀ t, ¬ correct₁ (π t) → ¬ correct₁ (π (t + 1)))
  (hc2 : ∀ t, ¬ correct₂ (π t) → ¬ correct₂ (π (t + 1)))
  (hrel : (∀ t, correct₁ (π t) ∧ correct₂ (π t)) → ∀ t, ∃ t' ≥ t, rcvMsg₂₁ (π t'))
  (hsusp : ∀ t, correct₁ (π t) → correct₂ (π t) → suspected₂₁ (π t) → ¬ rcvMsg₂₁ (π t) →
    suspected₂₁ (π (t + 1)))
  (hmono : ∀ t, correct₁ (π t) → correct₂ (π t) → timeout₂₁ (π t) ≤ timeout₂₁ (π (t + 1)))
  (hinc : ∀ t, rcvMsg₂₁ (π t) ∧ correct₁ (π t) ∧ correct₂ (π t) ∧ suspected₂₁ (π t) →
    timeout₂₁ (π (t + 1)) = timeout₂₁ (π t) + 1)

include hc1 hc2 hrel hsusp hmono hinc in
/-- Bounded-timeout lemma (direct trace form): under crash permanence, reliable delivery when
always correct, suspicion persistence, timeout monotonicity, and timeout increment on suspected
delivery, any uniform upper bound on `timeout₂₁` implies Eventual Strong Accuracy. -/
theorem esa_bounded_timeout_direct (hbnd : ∃ C, ∀ t, timeout₂₁ (π t) < C) :
    ∃ t₀, ∀ t ≥ t₀, correct₁ (π t) ∧ correct₂ (π t) → ¬ suspected₂₁ (π t) := by
  by_cases hall : ∀ t, correct₁ (π t) ∧ correct₂ (π t)
  · obtain ⟨C, hC⟩ := hbnd
    obtain ⟨t₀, hstab⟩ := bounded_monotone_stabilizes C (fun t => timeout₂₁ (π t))
      (fun t => hmono t (hall t).1 (hall t).2) hC
    refine ⟨t₀, fun t ht ⟨_, _⟩ hst => ?_⟩
    have hex : ∃ k, rcvMsg₂₁ (π (t + k)) :=
      let ⟨t', ht', _⟩ := hrel hall t; ⟨t' - t, by rwa [Nat.add_sub_cancel' ht']⟩
    classical
    let k := Nat.find hex
    have hk_susp : ∀ j ≤ k, suspected₂₁ (π (t + j)) := by
      intro j hj; induction j with
      | zero => simpa using hst
      | succ d ih =>
        simpa [Nat.add_assoc] using hsusp (t + d) (hall _).1 (hall _).2
          (ih (by omega)) (Nat.find_min hex (by omega))
    have hup := hinc (t + k) ⟨Nat.find_spec hex, (hall _).1, (hall _).2, hk_susp k le_rfl⟩
    have h1 := hstab (t + k) (by omega); have h2 := hstab (t + k + 1) (by omega); omega
  · exact esa_of_non_always_correct π correct₁ correct₂ suspected₂₁ hc1 hc2 hall

include hc1 hc2 hrel hsusp hmono hinc in
/-- Bounded-timeout lemma expressed via `LTL.Formula.Satisfies` for `esaFormula`. -/
theorem esa_bounded_timeout_ltl (hbnd : ∃ C, ∀ t, timeout₂₁ (π t) < C) :
    LTL.Formula.Satisfies stateVal π (esaFormula correct₁ correct₂ suspected₂₁) :=
  (satisfies_esaFormula_iff π correct₁ correct₂ suspected₂₁).mpr
    (esa_bounded_timeout_direct π correct₁ correct₂ suspected₂₁ rcvMsg₂₁ timeout₂₁
      hc1 hc2 hrel hsusp hmono hinc hbnd)

include hc1 hc2 hsusp hinc in
/-- Safety guard `g ≤ timeout₂₁` preventing suspicion while correct bounds `timeout₂₁` above by
`max (timeout₂₁ (π 0)) g` on all correct prefixes of the trace. -/
theorem esa_safety_timeout_bound (g : ℕ)
    (hstable : ∀ t, correct₁ (π t) → correct₂ (π t) → ¬ suspected₂₁ (π t) →
      timeout₂₁ (π (t + 1)) = timeout₂₁ (π t))
    (hsafe : ∀ t, g ≤ timeout₂₁ (π t) → correct₁ (π t) ∧ correct₂ (π t) → ¬ suspected₂₁ (π t)) :
    ∀ t, correct₁ (π t) → correct₂ (π t) → timeout₂₁ (π t) ≤ max (timeout₂₁ (π 0)) g := by
  intro t; induction t with
  | zero => intro _ _; exact le_max_left _ _
  | succ n ih =>
    intro hc1' hc2'
    have hcn1 : correct₁ (π n) := by by_contra h; exact hc1 n h hc1'
    have hcn2 : correct₂ (π n) := by by_contra h; exact hc2 n h hc2'
    have ihn := ih hcn1 hcn2
    by_cases hge : g ≤ timeout₂₁ (π n)
    · rw [hstable n hcn1 hcn2 (hsafe n hge ⟨hcn1, hcn2⟩)]; exact ihn
    · by_cases hs : suspected₂₁ (π n)
      · by_cases hrcv : rcvMsg₂₁ (π n)
        · rw [hinc n ⟨hrcv, hcn1, hcn2, hs⟩]; omega
        · have hlt' : ¬ g ≤ timeout₂₁ (π (n + 1)) :=
            fun h => hsafe (n + 1) h ⟨hc1', hc2'⟩ (hsusp n hcn1 hcn2 hs hrcv)
          omega
      · rw [hstable n hcn1 hcn2 hs]; exact ihn

include hc1 hc2 hrel hsusp hmono hinc in
/-- Safety-to-liveness reduction theorem for Eventual Strong Accuracy: the safety invariant
implies the uniform timeout bound while correct and therefore implies `esaFormula`. -/
theorem esa_safety_implies_liveness (g : ℕ)
    (hstable : ∀ t, correct₁ (π t) → correct₂ (π t) → ¬ suspected₂₁ (π t) →
      timeout₂₁ (π (t + 1)) = timeout₂₁ (π t))
    (hsafe : LTL.Formula.Satisfies stateVal π
      (esaSafetyFormula correct₁ correct₂ suspected₂₁ timeout₂₁ g)) :
    (∀ t, correct₁ (π t) → correct₂ (π t) → timeout₂₁ (π t) ≤ max (timeout₂₁ (π 0)) g) ∧
      LTL.Formula.Satisfies stateVal π (esaFormula correct₁ correct₂ suspected₂₁) := by
  have hbound := esa_safety_timeout_bound π correct₁ correct₂ suspected₂₁ rcvMsg₂₁ timeout₂₁
    hc1 hc2 hsusp hinc g hstable ((satisfies_esaSafetyFormula_iff ..).mp hsafe)
  refine ⟨hbound, ?_⟩
  by_cases hall : ∀ t, correct₁ (π t) ∧ correct₂ (π t)
  · exact esa_bounded_timeout_ltl π correct₁ correct₂ suspected₂₁ rcvMsg₂₁ timeout₂₁
      hc1 hc2 hrel hsusp hmono hinc
      ⟨max (timeout₂₁ (π 0)) g + 1, fun t => Nat.lt_succ_of_le (hbound t (hall t).1 (hall t).2)⟩
  · exact (satisfies_esaFormula_iff π correct₁ correct₂ suspected₂₁).mpr
      (esa_of_non_always_correct π correct₁ correct₂ suspected₂₁ hc1 hc2 hall)

end

/-- Non-vacuity witness showing all hypotheses of `esa_safety_implies_liveness` are jointly
satisfiable on an execution where suspicion is corrected once `timeout` reaches `1`. -/
theorem esa_witness_satisfiable :
    let c₁ : ℕ → Prop := fun _ => True; let c₂ : ℕ → Prop := fun _ => True
    let s₂₁ : ℕ → Prop := fun t => t = 0; let to₂₁ : ℕ → ℕ := fun t => if t = 0 then 0 else 1
    LTL.Formula.Satisfies stateVal id (esaSafetyFormula c₁ c₂ s₂₁ to₂₁ 1) ∧
      LTL.Formula.Satisfies stateVal id (esaFormula c₁ c₂ s₂₁) := by
  have hsafe : LTL.Formula.Satisfies stateVal id
      (esaSafetyFormula (fun _ => True) (fun _ => True) (fun t => t = 0)
        (fun t => if t = 0 then 0 else 1) 1) := by
    rw [satisfies_esaSafetyFormula_iff]; intro t hg _ ht0
    have : t = 0 := ht0; subst this; simp at hg
  refine ⟨hsafe, (esa_safety_implies_liveness id (fun _ => True) (fun _ => True)
    (fun t => t = 0) (fun _ => True) (fun t => if t = 0 then 0 else 1)
    (fun _ h => h) (fun _ h => h) (fun _ t => ⟨t, le_rfl, trivial⟩)
    (fun _ _ _ _ h => False.elim (h trivial)) (fun t _ _ => by cases t <;> simp)
    (fun t ⟨_, _, _, ht0⟩ => by subst ht0; rfl) 1
    (fun t _ _ hnt0 => by cases t with | zero => exact False.elim (hnt0 rfl) | succ _ => simp)
    hsafe).2⟩

end EventualStrongAccuracy

/-! #### Strong Completeness reduction -/

section StrongCompleteness

/-- Ghost-variable increment condition `¬ Correct(1) ∧ Correct(2) ∧ ¬ Suspected(2, 1)`. -/
def psi2 {State : Type*} (c₁ c₂ s₂₁ : State → Prop) (s : State) : Prop :=
  ¬ c₁ s ∧ c₂ s ∧ ¬ s₂₁ s
/-- Definitional unfolding of `psi2`. -/
lemma psi2_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) (s : State) :
    psi2 c₁ c₂ s₂₁ s = (¬ c₁ s ∧ c₂ s ∧ ¬ s₂₁ s) := rfl

/-- State predicate formula `(¬ Correct(1) ∧ Correct(2)) → Suspected(2, 1)`. -/
def scAtom {State : Type*} (c₁ c₂ s₂₁ : State → Prop) : LTL.Formula (State → Prop) :=
  ((LTL.Formula.atom c₁).neg.and (LTL.Formula.atom c₂)).imp (LTL.Formula.atom s₂₁)
/-- Definitional unfolding of `scAtom`. -/
lemma scAtom_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) : scAtom c₁ c₂ s₂₁ =
    ((LTL.Formula.atom c₁).neg.and (LTL.Formula.atom c₂)).imp (LTL.Formula.atom s₂₁) := rfl

/-- Strong Completeness formula `◇ □ ((¬ Correct(1) ∧ Correct(2)) → Suspected(2, 1))`. -/
def scFormula {State : Type*} (c₁ c₂ s₂₁ : State → Prop) : LTL.Formula (State → Prop) :=
  (scAtom c₁ c₂ s₂₁).always.eventually
/-- Definitional unfolding of `scFormula`. -/
lemma scFormula_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) :
    scFormula c₁ c₂ s₂₁ = (scAtom c₁ c₂ s₂₁).always.eventually := rfl

/-- Safety guard formula `□ (hLFSC = g' → (¬ Correct(1) ∧ Correct(2) → Suspected(2, 1)))`. -/
def scSafetyFormula {State : Type*} (c₁ c₂ s₂₁ : State → Prop)
    (hLFSC : State → ℕ) (g' : ℕ) : LTL.Formula (State → Prop) :=
  ((LTL.Formula.atom fun s => hLFSC s = g').imp (scAtom c₁ c₂ s₂₁)).always
/-- Definitional unfolding of `scSafetyFormula`. -/
lemma scSafetyFormula_def {State : Type*} (c₁ c₂ s₂₁ : State → Prop) (hLFSC : State → ℕ)
    (g' : ℕ) : scSafetyFormula c₁ c₂ s₂₁ hLFSC g' =
      ((LTL.Formula.atom fun s => hLFSC s = g').imp (scAtom c₁ c₂ s₂₁)).always := rfl

/-- Trace semantics equivalence for `scFormula`. -/
@[simp, grind =] theorem satisfies_scFormula_iff {State : Type*} (π : ℕ → State)
    (c₁ c₂ s₂₁ : State → Prop) :
    LTL.Formula.Satisfies stateVal π (scFormula c₁ c₂ s₂₁) ↔
      ∃ t₀, ∀ t ≥ t₀, ¬ c₁ (π t) ∧ c₂ (π t) → s₂₁ (π t) := by
  rw [scFormula, LTL.Formula.satisfies_eventually_always]; simp [scAtom]

/-- Trace semantics equivalence for `scSafetyFormula`. -/
@[simp, grind =] theorem satisfies_scSafetyFormula_iff {State : Type*} (π : ℕ → State)
    (c₁ c₂ s₂₁ : State → Prop) (hLFSC : State → ℕ) (g' : ℕ) :
    LTL.Formula.Satisfies stateVal π (scSafetyFormula c₁ c₂ s₂₁ hLFSC g') ↔
      ∀ t, hLFSC (π t) = g' → ¬ c₁ (π t) ∧ c₂ (π t) → s₂₁ (π t) := by
  simp [scSafetyFormula, scAtom]

section
variable {State : Type*} (π : ℕ → State)
  (correct₁ correct₂ suspected₂₁ : State → Prop) (hLFSC : State → ℕ)
  (hc1 : ∀ t, ¬ correct₁ (π t) → ¬ correct₁ (π (t + 1)))
  (hc2 : ∀ t, ¬ correct₂ (π t) → ¬ correct₂ (π (t + 1)))
  (hinc : ∀ t, psi2 correct₁ correct₂ suspected₂₁ (π t) → hLFSC (π (t + 1)) = hLFSC (π t) + 1)

include hc1 hc2 hinc in
private theorem sc_bounded_hlfsc_on_crashed
    (hmono : ∀ t, ¬ correct₁ (π t) → correct₂ (π t) → hLFSC (π t) ≤ hLFSC (π (t + 1)))
    (hbnd : ∃ C, ∀ t, ¬ correct₁ (π t) → hLFSC (π t) < C) :
    ∃ t₀, ∀ t ≥ t₀, ¬ correct₁ (π t) ∧ correct₂ (π t) → suspected₂₁ (π t) := by
  by_cases h1 : ∀ t, correct₁ (π t)
  · exact ⟨0, fun t _ ⟨hnc1, _⟩ => False.elim (hnc1 (h1 t))⟩
  · push Not at h1; obtain ⟨t₁, ht₁⟩ := h1; have hperm1 := permanent_of_step hc1 ht₁
    by_cases h2 : ∀ t, correct₂ (π t)
    · obtain ⟨C, hC⟩ := hbnd
      obtain ⟨k₀, hstab⟩ := bounded_monotone_stabilizes C (fun k => hLFSC (π (t₁ + k)))
        (fun k => hmono (t₁ + k) (hperm1 _ (Nat.le_add_right t₁ k)) (h2 _))
        (fun k => hC (t₁ + k) (hperm1 _ (Nat.le_add_right t₁ k)))
      refine ⟨t₁ + k₀, fun t ht ⟨hnc1, hc2⟩ => ?_⟩
      by_contra hns; have hup := hinc t ⟨hnc1, hc2, hns⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right t₁ k₀) ht)
      have h1' := hstab k (by omega); have h2' := hstab (k + 1) (by omega)
      rw [← Nat.add_assoc] at h2'; omega
    · push Not at h2; obtain ⟨t₂, ht₂⟩ := h2; have hperm2 := permanent_of_step hc2 ht₂
      exact ⟨t₂, fun t ht ⟨_, hc2t⟩ => False.elim (hperm2 t ht hc2t)⟩

include hc1 hc2 hinc in
/-- Bounded-`hLFSC` lemma (direct trace form): under permanent crashes, monotonicity after sender
crash, transition invariant on `psi2`, and a uniform upper bound on `hLFSC`, Strong Completeness
holds. -/
theorem sc_bounded_hlfsc_direct
    (hmono : ∀ t, ¬ correct₁ (π t) → correct₂ (π t) → hLFSC (π t) ≤ hLFSC (π (t + 1)))
    (hbnd : ∃ C, ∀ t, hLFSC (π t) < C) :
    ∃ t₀, ∀ t ≥ t₀, ¬ correct₁ (π t) ∧ correct₂ (π t) → suspected₂₁ (π t) :=
  sc_bounded_hlfsc_on_crashed π correct₁ correct₂ suspected₂₁ hLFSC hc1 hc2 hinc hmono
    (let ⟨C, hC⟩ := hbnd; ⟨C, fun t _ => hC t⟩)

include hc1 hc2 hinc in
/-- Bounded-`hLFSC` lemma expressed via `LTL.Formula.Satisfies` for `scFormula`. -/
theorem sc_bounded_hlfsc_ltl
    (hmono : ∀ t, ¬ correct₁ (π t) → correct₂ (π t) → hLFSC (π t) ≤ hLFSC (π (t + 1)))
    (hbnd : ∃ C, ∀ t, hLFSC (π t) < C) :
    LTL.Formula.Satisfies stateVal π (scFormula correct₁ correct₂ suspected₂₁) :=
  (satisfies_scFormula_iff π correct₁ correct₂ suspected₂₁).mpr
    (sc_bounded_hlfsc_direct π correct₁ correct₂ suspected₂₁ hLFSC hc1 hc2 hinc hmono hbnd)

include hinc in
/-- Guard `hLFSC = g'` forcing suspicion after sender crash bounds `hLFSC` above by `g'` on all
crashed steps when `hLFSC` enters every crash step bounded by `g'` and stutters otherwise. -/
theorem sc_safety_hlfsc_bound (g' : ℕ)
    (hinit : ¬ correct₁ (π 0) → hLFSC (π 0) ≤ g')
    (hcrash : ∀ t, correct₁ (π t) → ¬ correct₁ (π (t + 1)) → hLFSC (π (t + 1)) ≤ g')
    (hstutter : ∀ t, ¬ correct₁ (π t) → ¬ psi2 correct₁ correct₂ suspected₂₁ (π t) →
      hLFSC (π (t + 1)) = hLFSC (π t))
    (hsafe : ∀ t, hLFSC (π t) = g' → ¬ correct₁ (π t) ∧ correct₂ (π t) → suspected₂₁ (π t)) :
    ∀ t, ¬ correct₁ (π t) → hLFSC (π t) ≤ g' := by
  intro t; induction t with
  | zero => exact hinit
  | succ n ih =>
    intro hnc1'; by_cases hc1 : correct₁ (π n)
    · exact hcrash n hc1 hnc1'
    · have ihn := ih hc1; by_cases hpsi : psi2 correct₁ correct₂ suspected₂₁ (π n)
      · have hne : hLFSC (π n) ≠ g' := fun heq => hpsi.2.2 (hsafe n heq ⟨hpsi.1, hpsi.2.1⟩)
        rw [hinc n hpsi]; omega
      · rw [hstutter n hc1 hpsi]; exact ihn

include hc1 hc2 hinc in
/-- Safety-to-liveness reduction theorem for Strong Completeness: when `hLFSC` starts/resets at
`≤ g'` upon sender crash, increments on `psi2`, and stutters on other crashed states, the safety
guard `hLFSC = g'` implies `∀ t, ¬ correct₁ (π t) → hLFSC (π t) ≤ g'` and hence `scFormula`. -/
theorem sc_safety_implies_liveness (g' : ℕ)
    (hinit : ¬ correct₁ (π 0) → hLFSC (π 0) ≤ g')
    (hcrash : ∀ t, correct₁ (π t) → ¬ correct₁ (π (t + 1)) → hLFSC (π (t + 1)) ≤ g')
    (hstutter : ∀ t, ¬ correct₁ (π t) → ¬ psi2 correct₁ correct₂ suspected₂₁ (π t) →
      hLFSC (π (t + 1)) = hLFSC (π t))
    (hsafe : LTL.Formula.Satisfies stateVal π
      (scSafetyFormula correct₁ correct₂ suspected₂₁ hLFSC g')) :
    (∀ t, ¬ correct₁ (π t) → hLFSC (π t) ≤ g') ∧
      LTL.Formula.Satisfies stateVal π (scFormula correct₁ correct₂ suspected₂₁) := by
  have hbound := sc_safety_hlfsc_bound π correct₁ correct₂ suspected₂₁ hLFSC hinc g'
    hinit hcrash hstutter ((satisfies_scSafetyFormula_iff ..).mp hsafe)
  refine ⟨hbound, (satisfies_scFormula_iff π correct₁ correct₂ suspected₂₁).mpr ?_⟩
  refine sc_bounded_hlfsc_on_crashed π correct₁ correct₂ suspected₂₁ hLFSC hc1 hc2 hinc ?_
    ⟨g' + 1, fun t hnc => Nat.lt_succ_of_le (hbound t hnc)⟩
  intro t hnc1 _; by_cases hpsi : psi2 correct₁ correct₂ suspected₂₁ (π t)
  · rw [hinc t hpsi]; exact Nat.le_succ _
  · rw [hstutter t hnc1 hpsi]

include hc1 hc2 hinc in
/-- Specialization of `sc_safety_implies_liveness` when `hLFSC` stays `0` while `correct₁` holds
and is reset to `0` at crash entry, giving a global bound `hLFSC ≤ g'`. -/
theorem sc_safety_implies_liveness_zero_reset (g' : ℕ)
    (hwhile : ∀ t, correct₁ (π t) → hLFSC (π t) = 0)
    (hinit : ¬ correct₁ (π 0) → hLFSC (π 0) = 0)
    (hcrash : ∀ t, correct₁ (π t) → ¬ correct₁ (π (t + 1)) → hLFSC (π (t + 1)) = 0)
    (hstutter : ∀ t, ¬ correct₁ (π t) → ¬ psi2 correct₁ correct₂ suspected₂₁ (π t) →
      hLFSC (π (t + 1)) = hLFSC (π t))
    (hsafe : LTL.Formula.Satisfies stateVal π
      (scSafetyFormula correct₁ correct₂ suspected₂₁ hLFSC g')) :
    (∀ t, hLFSC (π t) ≤ g') ∧
      LTL.Formula.Satisfies stateVal π (scFormula correct₁ correct₂ suspected₂₁) := by
  have hmain := sc_safety_implies_liveness π correct₁ correct₂ suspected₂₁ hLFSC hc1 hc2 hinc g'
    (fun h => by rw [hinit h]; exact Nat.zero_le g')
    (fun t hc hnc => by rw [hcrash t hc hnc]; exact Nat.zero_le g') hstutter hsafe
  classical
  exact ⟨fun t => if hc : correct₁ (π t) then (hwhile t hc).symm ▸ Nat.zero_le g' else hmain.1 t hc,
    hmain.2⟩

end

/-- Non-vacuity witness showing all hypotheses of `sc_safety_implies_liveness_zero_reset` are
jointly satisfiable on a trace where the sender crashes at step `1` and `hLFSC` reaches `2`. -/
theorem sc_witness_satisfiable :
    let c₁ : ℕ → Prop := fun t => t = 0; let c₂ : ℕ → Prop := fun _ => True
    let s₂₁ : ℕ → Prop := fun t => 3 ≤ t
    let hLFSC : ℕ → ℕ := fun t => if t = 0 then 0 else if t ≤ 3 then t - 1 else 2
    LTL.Formula.Satisfies stateVal id (scSafetyFormula c₁ c₂ s₂₁ hLFSC 2) ∧
      LTL.Formula.Satisfies stateVal id (scFormula c₁ c₂ s₂₁) := by
  have hsafe : LTL.Formula.Satisfies stateVal id
      (scSafetyFormula (fun t => t = 0) (fun _ => True) (fun t => 3 ≤ t)
        (fun t => if t = 0 then 0 else if t ≤ 3 then t - 1 else 2) 2) := by
    rw [satisfies_scSafetyFormula_iff]; intro t hg _
    match t with | 0 | 1 | 2 => simp at hg | _ + 3 => dsimp; omega
  refine ⟨hsafe, (sc_safety_implies_liveness_zero_reset id (fun t => t = 0) (fun _ => True)
    (fun t => 3 ≤ t) (fun t => if t = 0 then 0 else if t ≤ 3 then t - 1 else 2)
    (fun _ h1 => by dsimp; omega) (fun _ h => h)
    (fun t ⟨hnc1, _, hns⟩ => by match t with
      | 0 => exact False.elim (hnc1 rfl) | 1 | 2 => rfl
      | _ + 3 => dsimp at hns; exact False.elim (hns (by omega))) 2
    (fun t ht => by subst ht; rfl) (fun h => False.elim (h rfl))
    (fun t ht _ => by subst ht; rfl)
    (fun t hnc1 hnpsi => by match t with
      | 0 => exact False.elim (hnc1 rfl)
      | 1 | 2 => exact False.elim (hnpsi ⟨hnc1, trivial, by dsimp; omega⟩)
      | 3 => rfl | _ + 4 => simp)
    hsafe).2⟩

end StrongCompleteness

end LivenessToSafety

end Papers.arxiv_2112_08826
