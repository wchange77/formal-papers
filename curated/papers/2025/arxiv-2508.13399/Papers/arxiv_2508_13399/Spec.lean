module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiota Fatourou, Eric Ruppert, Ioannis
   Xiradakis, "Concurrent Double-Ended Priority Queues", arXiv:2508.13399,
   https://arxiv.org/abs/2508.13399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Mathlib.Data.Finset.Max
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Data.List.Pairwise

/-!
# Sequential DEPQ and Priority Queue Specifications and Linearization-Points Criterion

This module defines the sequential specifications of a double-ended priority queue (DEPQ) and
single-ended priority queue over a linearly ordered key type `Key` for `arXiv:2508.13399`
("Concurrent Double-Ended Priority Queues" by Panagiota Fatourou, Eric Ruppert, and Ioannis
Xiradakis), built directly on `Cslib.Distributed.ConcurrentObjects` (`SeqSpec`, `History`,
`IsLinearizable`).

It also provides a reusable linearization-points theorem `isLinearizable_of_linPoints` that turns
an injective timestamp assignment `(step, tieBreaker) : ℕ × ℕ` satisfying Observations 1–2 and
sequential legality into a full Herlihy–Wing linearizability proof (`IsLinearizable`).

## Main definitions

* `Papers.arxiv_2508_13399.End`, `Papers.arxiv_2508_13399.before`: the two DEPQ ends
  (`Min` and `Max`) and the oriented comparison predicate `Before` (Algorithm 3).
* `Papers.arxiv_2508_13399.DEPQOp`, `Papers.arxiv_2508_13399.DEPQResp`,
  `Papers.arxiv_2508_13399.depqStep`, `Papers.arxiv_2508_13399.depqSeqSpec`: sequential
  specification of a double-ended priority queue over `Multiset Key`.
* `Papers.arxiv_2508_13399.PQOp`, `Papers.arxiv_2508_13399.PQResp`,
  `Papers.arxiv_2508_13399.pqSeqSpec`: sequential specification of an item-storing single-ended
  priority queue supporting `Insert`, `ExtractMin`, and optional `Delete`.
* `Papers.arxiv_2508_13399.EvalCalls`: sequential evaluation of a list of completed `OpCall`s
  against a deterministic state machine.

## Main results

* `Papers.arxiv_2508_13399.isLinearizable_of_linPoints`: general linearization-points criterion
  yielding `Cslib.Distributed.ConcurrentObjects.IsLinearizable`.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### DEPQ Ends and Oriented Key Comparison (`Before`) -/

/-- The two ends of a double-ended priority queue (`MIN = 0` and `MAX = 1` in Algorithm 2). -/
inductive End where
  /-- Minimum end (`L_min`, ordered by `<`). -/
  | min
  /-- Maximum end (`L_max`, ordered by `>`). -/
  | max
  deriving @[expose] DecidableEq

namespace End

/-- Opposite end of the DEPQ (`min ↔ max`). -/
@[expose]
def other : End → End
  | .min => .max
  | .max => .min

@[simp]
theorem other_min : End.min.other = .max := rfl

@[simp]
theorem other_max : End.max.other = .min := rfl

@[simp]
theorem other_other (e : End) : e.other.other = e := by
  cases e <;> rfl

theorem other_ne (e : End) : e.other ≠ e := by
  cases e <;> decide

end End

/-- Oriented strict key comparison `Before(k₁, k₂, type)` from Algorithm 3: `k₁ < k₂` for `End.min`
and `k₂ < k₁` for `End.max`. -/
@[expose]
def before {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) : End → Bool
  | .min => decide (k₁ < k₂)
  | .max => decide (k₂ < k₁)

/-- Oriented non-strict key order: `k₁ ≤ k₂` for `End.min` and `k₂ ≤ k₁` for `End.max`. -/
@[expose]
def beforeLe {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) : End → Prop
  | .min => k₁ ≤ k₂
  | .max => k₂ ≤ k₁

@[simp]
theorem before_min {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) :
    before k₁ k₂ .min = decide (k₁ < k₂) := rfl

@[simp]
theorem before_max {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) :
    before k₁ k₂ .max = decide (k₂ < k₁) := rfl

@[simp]
theorem beforeLe_min {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) :
    beforeLe k₁ k₂ .min ↔ k₁ ≤ k₂ := Iff.rfl

@[simp]
theorem beforeLe_max {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) :
    beforeLe k₁ k₂ .max ↔ k₂ ≤ k₁ := Iff.rfl

theorem before_eq_true_iff {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) (e : End) :
    before k₁ k₂ e = true ↔ (match e with | .min => k₁ < k₂ | .max => k₂ < k₁) := by
  cases e <;> simp [before]

theorem before_min_iff {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) :
    before k₁ k₂ .min = true ↔ k₁ < k₂ := by
  simp [before]

theorem before_max_iff {Key : Type u} [LinearOrder Key] (k₁ k₂ : Key) :
    before k₁ k₂ .max = true ↔ k₂ < k₁ := by
  simp [before]

theorem before_irrefl {Key : Type u} [LinearOrder Key] (k : Key) (e : End) :
    before k k e = false := by
  cases e <;> simp [before]

theorem before_trans {Key : Type u} [LinearOrder Key] {k₁ k₂ k₃ : Key} {e : End}
    (h₁ : before k₁ k₂ e = true) (h₂ : before k₂ k₃ e = true) :
    before k₁ k₃ e = true := by
  cases e
  · rw [before_min_iff] at h₁ h₂ ⊢; exact lt_trans h₁ h₂
  · rw [before_max_iff] at h₁ h₂ ⊢; exact lt_trans h₂ h₁

theorem before_asymm {Key : Type u} [LinearOrder Key] {k₁ k₂ : Key} {e : End}
    (h : before k₁ k₂ e = true) : before k₂ k₁ e = false := by
  cases e
  · rw [before_min_iff] at h; simp [before, not_lt.mpr (le_of_lt h)]
  · rw [before_max_iff] at h; simp [before, not_lt.mpr (le_of_lt h)]

theorem before_of_false_of_ne {Key : Type u} [LinearOrder Key] {k₁ k₂ : Key} {e : End}
    (hf : before k₁ k₂ e = false) (hne : k₁ ≠ k₂) : before k₂ k₁ e = true := by
  cases e
  · simp only [before, decide_eq_false_iff_not, not_lt] at hf
    rw [before_min_iff]
    exact lt_of_le_of_ne hf hne.symm
  · simp only [before, decide_eq_false_iff_not, not_lt] at hf
    rw [before_max_iff]
    exact lt_of_le_of_ne hf hne

theorem beforeLe_of_before {Key : Type u} [LinearOrder Key] {k₁ k₂ : Key} {e : End}
    (h : before k₁ k₂ e = true) : beforeLe k₁ k₂ e := by
  cases e
  · exact le_of_lt ((before_min_iff k₁ k₂).mp h)
  · exact le_of_lt ((before_max_iff k₁ k₂).mp h)

theorem beforeLe_refl {Key : Type u} [LinearOrder Key] (k : Key) (e : End) :
    beforeLe k k e := by
  cases e <;> exact le_refl k

theorem beforeLe_trans {Key : Type u} [LinearOrder Key] {k₁ k₂ k₃ : Key} {e : End}
    (h₁ : beforeLe k₁ k₂ e) (h₂ : beforeLe k₂ k₃ e) : beforeLe k₁ k₃ e := by
  cases e
  · exact le_trans h₁ h₂
  · exact le_trans h₂ h₁

theorem beforeLe_antisymm {Key : Type u} [LinearOrder Key] {k₁ k₂ : Key} {e : End}
    (h₁ : beforeLe k₁ k₂ e) (h₂ : beforeLe k₂ k₁ e) : k₁ = k₂ := by
  cases e
  · exact le_antisymm h₁ h₂
  · exact le_antisymm h₂ h₁

/-! ### Sequential Specification of a Double-Ended Priority Queue (DEPQ) -/

/-- Operations supported by a double-ended priority queue over `Key`. -/
inductive DEPQOp (Key : Type u) where
  /-- Insert key `k` into the DEPQ. -/
  | insert (k : Key)
  /-- Extract and return an extremal key at end `e` (`ExtractMin` or `ExtractMax`). -/
  | extract (e : End)
  deriving @[expose] DecidableEq

namespace DEPQOp

/-- Shorthand for `ExtractMin`. -/
abbrev extractMin {Key : Type u} : DEPQOp Key := .extract .min

/-- Shorthand for `ExtractMax`. -/
abbrev extractMax {Key : Type u} : DEPQOp Key := .extract .max

end DEPQOp

/-- Responses returned by a double-ended priority queue over `Key`. -/
inductive DEPQResp (Key : Type u) where
  /-- Acknowledgement for `Insert`. -/
  | insertAck
  /-- Result of `ExtractMin` / `ExtractMax`: `some k` for extracted key `k`, `none` for `nil`. -/
  | extractRet (val : Option Key)
  deriving @[expose] DecidableEq

/-- Deterministic sequential transition function of a DEPQ storing `Multiset Key`. -/
@[expose]
def depqStep {Key : Type u} [LinearOrder Key] (s : Multiset Key) :
    DEPQOp Key → Multiset Key × DEPQResp Key
  | .insert k => (k ::ₘ s, .insertAck)
  | .extract .min =>
    if h : s.toFinset.Nonempty then
      let m := s.toFinset.min' h
      (s.erase m, .extractRet (some m))
    else
      (s, .extractRet none)
  | .extract .max =>
    if h : s.toFinset.Nonempty then
      let m := s.toFinset.max' h
      (s.erase m, .extractRet (some m))
    else
      (s, .extractRet none)

@[simp]
theorem depqStep_insert {Key : Type u} [LinearOrder Key] (s : Multiset Key) (k : Key) :
    depqStep s (.insert k) = (k ::ₘ s, .insertAck) := rfl

@[simp]
theorem depqStep_extract_zero {Key : Type u} [LinearOrder Key] (e : End) :
    depqStep (0 : Multiset Key) (.extract e) = (0, .extractRet none) := by
  cases e <;> simp [depqStep]

theorem depqStep_extract_of_extremal {Key : Type u} [LinearOrder Key]
    {s : Multiset Key} {m : Key} {e : End}
    (hmem : m ∈ s) (hext : ∀ x ∈ s, beforeLe m x e) :
    depqStep s (.extract e) = (s.erase m, .extractRet (some m)) := by
  have hne : s.toFinset.Nonempty := ⟨m, Multiset.mem_toFinset.mpr hmem⟩
  cases e
  · simp only [depqStep, hne, ↓reduceDIte]
    have hmin : s.toFinset.min' hne = m := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hmem)
      · exact Finset.le_min' _ _ _ fun x hx => hext x (Multiset.mem_toFinset.mp hx)
    rw [hmin]
  · simp only [depqStep, hne, ↓reduceDIte]
    have hmax : s.toFinset.max' hne = m := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ fun x hx => hext x (Multiset.mem_toFinset.mp hx)
      · exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hmem)
    rw [hmax]

/-- Sequential specification of a double-ended priority queue over `Key` initialized to empty. -/
@[expose]
def depqSeqSpec {P : Type*} (Key : Type u) [LinearOrder Key] :
    SeqSpec P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key) () :=
  SeqSpec.ofMachine () (0 : Multiset Key) depqStep

theorem mem_depqSeqSpec_allowed {P : Type*} {Key : Type u} [LinearOrder Key]
    {H : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)} :
    H ∈ (depqSeqSpec (P := P) Key).allowed ↔
      SeqSpec.evalMachine () (depqStep (Key := Key)) (0 : Multiset Key) H := by
  unfold depqSeqSpec
  exact SeqSpec.mem_ofMachine_allowed () (0 : Multiset Key) depqStep H

/-! ### Sequential Specification of an Item-Storing Priority Queue (`PQ(R)`) -/

/-- Item stored in the underlying single-ended priority queues of Algorithm 1. -/
@[ext]
structure PQItem (Key : Type u) where
  /-- Unique allocation identifier of the item. -/
  id : ℕ
  /-- Key stored in the item. -/
  key : Key
  deriving @[expose] DecidableEq

/-- Operations supported by an underlying single-ended priority queue storing `PQItem Key`s. -/
inductive PQOp (Key : Type u) where
  /-- Insert item `it` into the priority queue. -/
  | insert (it : PQItem Key)
  /-- Remove and return a minimal (or maximal, for `End.max`) item, or `none` if empty. -/
  | extractMin
  /-- Optional deletion of item with identifier `id` (lines `mindel`/`maxdel` of Algorithm 1). -/
  | delete (id : ℕ)
  deriving @[expose] DecidableEq

/-- Responses of an underlying single-ended priority queue. -/
inductive PQResp (Key : Type u) where
  /-- Acknowledgement for `Insert` or `Delete`. -/
  | ack
  /-- Returned item (or `none` if empty) for `ExtractMin`. -/
  | item (val : Option (PQItem Key))
  deriving @[expose] DecidableEq

/-- Relational single-step semantics of an item-storing priority queue oriented by `e : End`:
`ExtractMin` may remove any item whose key is extremal with respect to `beforeLe · · e`.
State is a `Finset (PQItem Key)` of currently stored items. -/
inductive PQStepRel {Key : Type u} [LinearOrder Key] (e : End) :
    Finset (PQItem Key) → PQOp Key → Finset (PQItem Key) → PQResp Key → Prop
  | insert (s : Finset (PQItem Key)) (it : PQItem Key) :
      PQStepRel e s (.insert it) (insert it s) .ack
  | extractEmpty :
      PQStepRel e ∅ .extractMin ∅ (.item none)
  | extractSome (s : Finset (PQItem Key)) (it : PQItem Key)
      (hmem : it ∈ s) (hext : ∀ y ∈ s, beforeLe it.key y.key e) :
      PQStepRel e s .extractMin (s.erase it) (.item (some it))
  | delete (s : Finset (PQItem Key)) (id : ℕ) :
      PQStepRel e s (.delete id) (s.filter fun it => it.id ≠ id) .ack

/-- Relational evaluation of a single-object sequential history on object `x` against a step
relation `Rel`. -/
@[expose]
def evalRel {P Obj State : Type*} {Op Resp : Obj → Type*} (x : Obj)
    (Rel : State → Op x → State → Resp x → Prop) :
    State → History P Op Resp → Prop
  | _, [] => True
  | _, [.inv _ y _] => y = x
  | s, .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    ∃ (hx₁ : y₁ = x) (hx₂ : y₂ = x) (s' : State),
      p₁ = p₂ ∧ Rel s (hx₁ ▸ op) s' (hx₂ ▸ res) ∧ evalRel x Rel s' rest
  | _, _ => False

private theorem evalRel_obj_eq {P Obj State : Type*} {Op Resp : Obj → Type*} {x : Obj}
    {Rel : State → Op x → State → Resp x → Prop} {s : State} {H : History P Op Resp}
    (h : evalRel x Rel s H) : ∀ e ∈ H, e.obj = x := by
  match H with
  | [] => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | [.inv _ _ _] => intro e hm; rw [List.mem_singleton.mp hm]; exact h
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: rest =>
    obtain ⟨rfl, rfl, _, _, _, hrest⟩ := h
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · rfl
      · exact evalRel_obj_eq hrest e hm''

private theorem evalRel_isSequential {P Obj State : Type*} {Op Resp : Obj → Type*} {x : Obj}
    {Rel : State → Op x → State → Resp x → Prop} {s : State} {H : History P Op Resp}
    (h : evalRel x Rel s H) : History.IsSequential H := by
  match H with
  | [] | [.inv _ _ _] => trivial
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ => exact False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: _ =>
    obtain ⟨rfl, rfl, _, hp, _, hrest⟩ := h
    exact ⟨hp, rfl, evalRel_isSequential hrest⟩

private theorem evalRel_prefix_closed {P Obj State : Type*} {Op Resp : Obj → Type*} {x : Obj}
    {Rel : State → Op x → State → Resp x → Prop} {s : State} {H₁ H₂ : History P Op Resp}
    (hpre : H₁ <+: H₂) (h : evalRel x Rel s H₂) : evalRel x Rel s H₁ := by
  match H₁ with
  | [] => trivial
  | [e₁] =>
    obtain ⟨t, rfl⟩ := hpre
    cases e₁ with
    | resp _ _ _ => cases t <;> exact False.elim h
    | inv _ _ _ =>
      cases t with
      | nil => exact h
      | cons e₂ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ => exact h.1
  | e₁ :: e₂ :: rest₁ =>
    obtain ⟨t, ht⟩ := hpre
    simp only [List.cons_append] at ht
    rcases H₂ with _ | ⟨a, _ | ⟨b, rest₂⟩⟩
    · nomatch ht
    · injection ht with _ htail; nomatch htail
    · injection ht with ha htail
      injection htail with hb hrest
      subst ha hb
      cases e₁ with
      | resp _ _ _ => exact False.elim h
      | inv _ _ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ =>
          obtain ⟨rfl, rfl, s', hp, hrel, hrest₂⟩ := h
          exact ⟨rfl, rfl, s', hp, hrel, evalRel_prefix_closed ⟨t, hrest⟩ hrest₂⟩

/-- Construct a `SeqSpec` from a relational state-machine transition relation `Rel`. -/
def seqSpecOfRel {P Obj State : Type*} {Op Resp : Obj → Type*} (x : Obj) (init : State)
    (Rel : State → Op x → State → Resp x → Prop) : SeqSpec P Op Resp x where
  allowed := { H | evalRel x Rel init H }
  nil_mem := trivial
  obj_eq := evalRel_obj_eq
  isSequential := evalRel_isSequential
  prefix_closed := evalRel_prefix_closed

/-- Relational sequential specification of an item-storing priority queue oriented by `e : End`. -/
def pqSeqSpec {P Obj : Type*} {Op Resp : Obj → Type u} {Key : Type u} [LinearOrder Key]
    (x : Obj) (e : End) (hOp : Op x = PQOp Key) (hResp : Resp x = PQResp Key) :
    SeqSpec P Op Resp x :=
  seqSpecOfRel x (∅ : Finset (PQItem Key))
    (fun s op s' res => PQStepRel e s (hOp ▸ op) s' (hResp ▸ res))

/-! ### Sequential Call-List Evaluation Helper -/

/-- Evaluation of a list of completed single-object `OpCall`s against a deterministic state machine
`step`, producing final state `fin`. -/
inductive EvalCalls {P State Op Resp : Type*} (step : State → Op → State × Resp) :
    State → List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)) → State → Prop
  | nil (s : State) : EvalCalls step s [] s
  | cons {s s₁ s₂ : State} {c : OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)}
      {rest : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
      (hstep : step s c.op = (s₁, c.res)) (hrest : EvalCalls step s₁ rest s₂) :
      EvalCalls step s (c :: rest) s₂

theorem EvalCalls.append {P State Op Resp : Type*} {step : State → Op → State × Resp}
    {s₀ s₁ s₂ : State} {cs₁ cs₂ : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    (h₁ : EvalCalls step s₀ cs₁ s₁) (h₂ : EvalCalls step s₁ cs₂ s₂) :
    EvalCalls step s₀ (cs₁ ++ cs₂) s₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hstep _ ih => exact EvalCalls.cons hstep (ih h₂)

theorem EvalCalls.snoc {P State Op Resp : Type*} {step : State → Op → State × Resp}
    {s₀ s₁ s₂ : State} {cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    {c : OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)}
    (h₁ : EvalCalls step s₀ cs s₁) (hstep : step s₁ c.op = (s₂, c.res)) :
    EvalCalls step s₀ (cs ++ [c]) s₂ :=
  h₁.append (EvalCalls.cons hstep (EvalCalls.nil _))

theorem EvalCalls.mem_ofMachine_allowed {P State Op Resp : Type*}
    {step : State → Op → State × Resp} {init fin : State}
    {cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    (h : EvalCalls step init cs fin) :
    cs.flatMap OpCall.toEvents ∈ (SeqSpec.ofMachine (P := P) () init step).allowed := by
  induction h with
  | nil =>
    rw [SeqSpec.mem_ofMachine_allowed]
    trivial
  | @cons s s₁ s₂ c rest hstep _ ih =>
    rw [SeqSpec.mem_ofMachine_allowed] at ih ⊢
    rw [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.singleton_append]
    dsimp only [SeqSpec.evalMachine]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [hstep]
    · rw [hstep]; exact ih

/-! ### Reusable Linearization-Points Theorem -/

/-- Strict lexicographic order on linearization timestamps `(step, sub) : ℕ × ℕ`. -/
@[expose]
def linKeyLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem linKeyLt_iff (a b : ℕ × ℕ) :
    linKeyLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := Iff.rfl

theorem linKeyLt_of_fst_lt {a b : ℕ × ℕ} (h : a.1 < b.1) : linKeyLt a b := Or.inl h

theorem linKeyLt_of_fst_eq {a b : ℕ × ℕ} (h₁ : a.1 = b.1) (h₂ : a.2 < b.2) : linKeyLt a b :=
  Or.inr ⟨h₁, h₂⟩

theorem linKeyLt_irrefl (a : ℕ × ℕ) : ¬ linKeyLt a a := by
  rintro (h | ⟨_, h⟩) <;> omega

theorem linKeyLt_trans {a b c : ℕ × ℕ} (h₁ : linKeyLt a b) (h₂ : linKeyLt b c) :
    linKeyLt a c := by
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨e₁.trans e₂, by omega⟩

theorem linKeyLt_asymm {a b : ℕ × ℕ} (h : linKeyLt a b) : ¬ linKeyLt b a :=
  fun h' => linKeyLt_irrefl a (linKeyLt_trans h h')

/-- Decidable total `≤` on `ℕ × ℕ` matching `linKeyLt` (for sorting linearization points). -/
@[expose]
def linKeyLe (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

theorem linKeyLe_of_lt {a b : ℕ × ℕ} (h : linKeyLt a b) : linKeyLe a b = true := by
  simp only [linKeyLe, decide_eq_true_eq]
  rcases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, Nat.le_of_lt h⟩

theorem linKeyLt_of_le_of_ne {a b : ℕ × ℕ} (hle : linKeyLe a b = true) (hne : a ≠ b) :
    linKeyLt a b := by
  simp only [linKeyLe, decide_eq_true_eq] at hle
  rcases hle with h | ⟨e, h⟩
  · exact Or.inl h
  · right
    refine ⟨e, Nat.lt_of_le_of_ne h fun h2 => hne (Prod.ext e h2)⟩

private theorem list_filter_map_comm {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).filter p = (l.filter (fun x => p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem pairwise_lt_of_pairwise_linKeyLt {α : Type*} {key : α → ℕ × ℕ}
    {l : List α} (hsort : l.Pairwise (fun a b => linKeyLt (key a) (key b)))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hlt : linKeyLt (key l[i]) (key l[j])) : i < j := by
  by_contra hge
  push Not at hge
  rcases Nat.eq_or_lt_of_le hge with rfl | hji
  · exact linKeyLt_irrefl _ hlt
  · have hji_key : linKeyLt (key l[j]) (key l[i]) :=
      (List.pairwise_iff_getElem.mp hsort) j i hj hi hji
    exact linKeyLt_asymm hlt hji_key

private theorem list_eq_of_perm_of_pairwise_lt :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => False.elim (List.cons_ne_nil _ _ hp.nil_eq.symm)
  | _ :: _, [], hp, _, _ => False.elim (List.cons_ne_nil _ _ hp.symm.nil_eq.symm)
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    obtain ⟨ha, ht₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb, ht₂⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      have ha_in : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb_in : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha_in with rfl | ha_t₂
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_t₁
        · rfl
        · exfalso; exact Nat.lt_asymm (ha b hb_t₁) (hb a ha_t₂)
    subst hab
    exact congrArg (a :: ·) (list_eq_of_perm_of_pairwise_lt (hp.cons_inv) ht₁ ht₂)

private theorem proc_calls_match_of_linPoints {P Op Resp : Type*} [DecidableEq P]
    {linOps : List (OpId P × OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    {linKey : OpId P → ℕ × ℕ}
    (hproc : ∀ x ∈ linOps, x.2.proc = x.1.proc)
    (hnodup : (linOps.map Prod.fst).Nodup)
    (hsort : linOps.Pairwise (fun a b => linKeyLt (linKey a.1) (linKey b.1)))
    (p : P) (cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)))
    (hidx_mem : ∀ k (hk : k < cs.length), (⟨p, k⟩, cs[k]) ∈ linOps)
    (hmem_lt : ∀ x ∈ linOps, x.1.proc = p → x.1.idx < cs.length)
    (hmono : ∀ i j, i < j → j < cs.length → linKeyLt (linKey ⟨p, i⟩) (linKey ⟨p, j⟩)) :
    (linOps.map Prod.snd).filter (fun c => decide (c.proc = p)) = cs := by
  set filt := linOps.filter (fun x => decide (x.1.proc = p))
  have hfilt_eq : (linOps.map Prod.snd).filter (fun c => decide (c.proc = p)) =
      filt.map Prod.snd := by
    rw [list_filter_map_comm]
    congr 1
    exact List.filter_congr fun x hx => by rw [hproc x hx]
  rw [hfilt_eq]
  have hfilt_sort : filt.Pairwise (fun a b => linKeyLt (linKey a.1) (linKey b.1)) :=
    hsort.filter _
  have hfilt_mem_eq : ∀ x ∈ filt,
      ∃ (hk : x.1.idx < cs.length), x = (⟨p, x.1.idx⟩, cs[x.1.idx]) := by
    intro x hx
    have ⟨hx_in, hxp⟩ := List.mem_filter.mp hx
    have hp : x.1.proc = p := of_decide_eq_true hxp
    have hlt : x.1.idx < cs.length := hmem_lt x hx_in hp
    have hx_id : x.1 = ⟨p, x.1.idx⟩ := OpId.ext hp rfl
    have hcs_in : (⟨p, x.1.idx⟩, cs[x.1.idx]) ∈ linOps := hidx_mem x.1.idx hlt
    have heq_pair : x = (⟨p, x.1.idx⟩, cs[x.1.idx]) := by
      have hfst_eq : x.1 = (⟨p, x.1.idx⟩, cs[x.1.idx]).1 := hx_id
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_in
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hcs_in
      have hij : i = j := by
        have hnd := List.pairwise_iff_getElem.mp hnodup
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt_ij | hgt_ij
        · exact hnd i j (by simpa using hi) (by simpa using hj) hlt_ij
            (by simpa [List.getElem_map, hj_eq] using hfst_eq)
        · exact hnd j i (by simpa using hj) (by simpa using hi) hgt_ij
            (by simpa [List.getElem_map, hj_eq] using hfst_eq.symm)
      subst hij
      exact hj_eq
    exact ⟨hlt, heq_pair⟩
  have hidxs_strict : (filt.map (fun x => x.1.idx)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hfilt_sort.imp_of_mem ?_
    intro a b ha hb hkey_lt
    have ⟨ha_lt, ha_eq⟩ := hfilt_mem_eq a ha
    have ⟨hb_lt, hb_eq⟩ := hfilt_mem_eq b hb
    have hap : a.1 = ⟨p, a.1.idx⟩ := congrArg Prod.fst ha_eq
    have hbp : b.1 = ⟨p, b.1.idx⟩ := congrArg Prod.fst hb_eq
    by_contra hge
    push Not at hge
    rcases Nat.eq_or_lt_of_le hge with heq | hba
    · have : a.1 = b.1 := by rw [hap, hbp, heq]
      exact linKeyLt_irrefl _ (this ▸ hkey_lt)
    · have hrev : linKeyLt (linKey b.1) (linKey a.1) := by
        rw [hap, hbp]; exact hmono b.1.idx a.1.idx hba ha_lt
      exact linKeyLt_asymm hkey_lt hrev
  have hidxs_mem : ∀ k, k ∈ filt.map (fun x => x.1.idx) ↔ k < cs.length := by
    intro k
    constructor
    · intro hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact (hfilt_mem_eq x hx).1
    · intro hk
      refine List.mem_map.mpr ⟨(⟨p, k⟩, cs[k]), ?_, rfl⟩
      exact List.mem_filter.mpr ⟨hidx_mem k hk, decide_eq_true rfl⟩
  have hidxs_eq : filt.map (fun x => x.1.idx) = List.range cs.length := by
    have hperm : (filt.map (fun x => x.1.idx)).Perm (List.range cs.length) := by
      refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun k => ?_
      · exact hidxs_strict.imp (fun h => Nat.ne_of_lt h)
      · rw [hidxs_mem, List.mem_range]
    exact list_eq_of_perm_of_pairwise_lt hperm hidxs_strict List.pairwise_lt_range
  have hlen : filt.length = cs.length := by
    have := congrArg List.length hidxs_eq
    simpa only [List.length_map, List.length_range] using this
  apply List.ext_getElem (by simpa only [List.length_map] using hlen)
  intro k hk₁ hk₂
  have hk_filt : k < filt.length := by simpa only [List.length_map] using hk₁
  have hidx_k : filt[k].1.idx = k := by
    have hget := congrArg (fun l => l[k]?) hidxs_eq
    rw [List.getElem?_map, List.getElem?_eq_getElem hk_filt, Option.map_some,
      List.getElem?_range hk₂] at hget
    exact Option.some.inj hget
  obtain ⟨_, heq⟩ := hfilt_mem_eq filt[k] (List.getElem_mem hk_filt)
  simp only [List.getElem_map]
  have := congrArg Prod.snd heq
  simpa only [hidx_k] using this

/-- **Master Linearization-Points Criterion**: for any well-formed single-object concurrent history
`H` and sorted duplicate-free list `linOps` of linearized operations `(opId, opCall)` ordered by
timestamps `linKey : OpId P → ℕ × ℕ`, if:
1. every completed operation in `H` appears in `linOps` with its exact `(op, res)` (Observation 1),
2. every pending operation in `linOps` matches the trailing pending invocation of its process,
3. real-time precedence `<_H` strictly increases `linKey` (Observation 2), and
4. the resulting sequential history `S` is legal for `spec` (Lemma 1),

then `H` is Herlihy–Wing linearizable with respect to `spec`. -/
theorem isLinearizable_of_linPoints {P Op Resp : Type*} [DecidableEq P]
    {spec : SeqSpec P (fun _ : Unit => Op) (fun _ : Unit => Resp) ()}
    {H : History P (fun _ : Unit => Op) (fun _ : Unit => Resp)}
    (hwf : History.WellFormed H)
    (linOps : List (OpId P × OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)))
    (linKey : OpId P → ℕ × ℕ)
    (hproc : ∀ x ∈ linOps, x.2.proc = x.1.proc)
    (hnodup : (linOps.map Prod.fst).Nodup)
    (hsort : linOps.Pairwise (fun a b => linKeyLt (linKey a.1) (linKey b.1)))
    (hmatch : ∀ p : P,
      (∀ (cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents →
        (∀ k (hk : k < cs.length), (⟨p, k⟩, cs[k]) ∈ linOps) ∧
        (∀ x ∈ linOps, x.1.proc = p → x.1.idx < cs.length)) ∧
      (∀ (cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))) (op : Op),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () op] →
        (∀ k (hk : k < cs.length), (⟨p, k⟩, cs[k]) ∈ linOps) ∧
        (∀ x ∈ linOps, x.1.proc = p →
          x.1.idx < cs.length ∨ (x.1.idx = cs.length ∧ x.2.op = op))))
    (hprec : ∀ e₀ e₁, e₀ ∈ linOps.map Prod.fst → e₁ ∈ linOps.map Prod.fst →
      History.prec H e₀ e₁ → linKeyLt (linKey e₀) (linKey e₁))
    (hlegal : (linOps.map Prod.snd).flatMap OpCall.toEvents ∈ spec.allowed) :
    IsLinearizable (fun _ : Unit => spec) H := by
  classical
  -- Build the response extension `R` for pending operations that appear in `linOps`.
  let pendOps := linOps.filter fun x => decide (¬ History.IsCompletedOp H x.1)
  let R : History P (fun _ : Unit => Op) (fun _ : Unit => Resp) :=
    pendOps.map fun x => Event.resp x.2.proc () x.2.res
  let H' := H ++ R
  let S_calls := linOps.map Prod.snd
  let S := S_calls.flatMap OpCall.toEvents
  have hR_resp : History.IsRespList R := by
    intro e hm
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    rfl
  -- Helper: compute `R | p` and `(H ++ R) | p` for each process `p`.
  have hproc_H' : ∀ p : P,
      ∃ cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
        (∀ c ∈ cs, c.proc = p) ∧
        History.IsSequential (History.procSubhistory H' p) ∧
        History.procSubhistory (History.complete H') p = cs.flatMap OpCall.toEvents ∧
        (∀ k (hk : k < cs.length), (⟨p, k⟩, cs[k]) ∈ linOps) ∧
        (∀ x ∈ linOps, x.1.proc = p → x.1.idx < cs.length) := by
    intro p
    have hRp_eq : History.procSubhistory R p =
        (pendOps.filter fun x => decide (x.1.proc = p)).map
          (fun x => Event.resp x.2.proc () x.2.res) := by
      dsimp only [History.procSubhistory, R]
      rw [list_filter_map_comm]
      congr 1
      exact List.filter_congr fun x hx => by
        have hx_in := (List.mem_filter.mp hx).1
        simp [hproc x hx_in]
    rcases History.isSequential_decomp (hwf p) with ⟨cs, hHp⟩ | ⟨cs, q, ⟨⟩, op, hHp⟩
    · -- Process `p` has no pending invocation in `H`.
      have hcs_proc : ∀ c ∈ cs, c.proc = p := by
        intro c hc
        have hmem : Event.inv c.proc () c.op ∈ History.procSubhistory H p := by
          rw [hHp]
          exact List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      obtain ⟨h_in, h_lt⟩ := (hmatch p).1 cs hHp
      have hpend_nil : pendOps.filter (fun x => decide (x.1.proc = p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hp_eq
        have hx_lin := (List.mem_filter.mp hx).1
        have hnotc : ¬ History.IsCompletedOp H x.1 := of_decide_eq_true (List.mem_filter.mp hx).2
        have hxp : x.1.proc = p := of_decide_eq_true hp_eq
        have hlt := h_lt x hx_lin hxp
        apply hnotc
        rw [History.isCompletedOp_iff_lt_length, hxp, hHp, History.length_flatMap_toEvents]
        omega
      have hRp : History.procSubhistory R p = [] := by rw [hRp_eq, hpend_nil]; rfl
      refine ⟨cs, hcs_proc, ?_, ?_, h_in, h_lt⟩
      · simp only [H', History.procSubhistory_append, hHp, hRp, List.append_nil]
        exact History.isSequential_flatMap_toEvents cs
      · rw [History.procSubhistory_complete]
        simp only [H', History.procSubhistory_append, hHp, hRp, List.append_nil]
        exact History.complete_eq_self_of_isSequential_even
          (History.isSequential_flatMap_toEvents cs)
          (by rw [History.length_flatMap_toEvents]; omega)
    · -- Process `p` has a trailing pending invocation `inv q () op` in `H`.
      have hqp : q = p := by
        have hmem : Event.inv q () op ∈ History.procSubhistory H p := by
          rw [hHp]; exact List.mem_append_right _ List.mem_cons_self
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      subst q
      have hcs_proc : ∀ c ∈ cs, c.proc = p := by
        intro c hc
        have hmem : Event.inv c.proc () c.op ∈ History.procSubhistory H p := by
          rw [hHp]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩)
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      obtain ⟨h_in, h_cases⟩ := (hmatch p).2 cs op hHp
      have hlen_Hp : (History.procSubhistory H p).length = 2 * cs.length + 1 := by
        rw [hHp, List.length_append, History.length_flatMap_toEvents, List.length_singleton]
      set pend_p := pendOps.filter (fun x => decide (x.1.proc = p))
      have hpend_elem : ∀ x ∈ pend_p, x.1 = ⟨p, cs.length⟩ ∧ x.2.op = op ∧ x.2.proc = p := by
        intro x hx
        have ⟨hx_pend, hxp⟩ := List.mem_filter.mp hx
        have ⟨hx_lin, hx_nc⟩ := List.mem_filter.mp hx_pend
        have hp_eq : x.1.proc = p := of_decide_eq_true hxp
        have hnc : ¬ History.IsCompletedOp H x.1 := of_decide_eq_true hx_nc
        rcases h_cases x hx_lin hp_eq with hlt | ⟨heq_idx, hop_eq⟩
        · exfalso
          apply hnc
          rw [History.isCompletedOp_iff_lt_length, hp_eq, hlen_Hp]
          omega
        · exact ⟨OpId.ext hp_eq heq_idx, hop_eq, (hproc x hx_lin).trans hp_eq⟩
      have hpend_nodup : (pend_p.map Prod.fst).Nodup := by
        have h1 : (pendOps.map Prod.fst).Nodup := by
          dsimp only [pendOps]
          rw [← list_filter_map_comm Prod.fst
            (fun id : OpId P => decide (¬ History.IsCompletedOp H id))]
          exact hnodup.filter _
        dsimp only [pend_p]
        rw [← list_filter_map_comm Prod.fst (fun id : OpId P => decide (id.proc = p))]
        exact h1.filter _
      cases hpp : pend_p with
      | nil =>
        have hRp : History.procSubhistory R p = [] := by rw [hRp_eq, hpp]; rfl
        refine ⟨cs, hcs_proc, ?_, ?_, h_in, ?_⟩
        · simp only [H', History.procSubhistory_append, hHp, hRp, List.append_nil]
          exact History.isSequential_flatMap_toEvents_append_inv cs p () op
        · rw [History.procSubhistory_complete]
          simp only [H', History.procSubhistory_append, hHp, hRp, List.append_nil]
          exact History.complete_flatMap_append_inv cs p () op
        · intro x hx hxp
          rcases h_cases x hx hxp with hlt | ⟨heq_idx, _⟩
          · exact hlt
          · exfalso
            have hx_nc : ¬ History.IsCompletedOp H x.1 := by
              rw [History.isCompletedOp_iff_lt_length, hxp, hlen_Hp, heq_idx]; omega
            have hx_in_pend : x ∈ pend_p :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx, decide_eq_true hx_nc⟩,
                decide_eq_true hxp⟩
            rw [hpp] at hx_in_pend
            exact List.not_mem_nil hx_in_pend
      | cons x rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons y _ =>
            exfalso
            have hx_id := (hpend_elem x (hpp ▸ List.mem_cons_self)).1
            have hy_id := (hpend_elem y (hpp ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
            rw [hpp, List.map_cons, List.map_cons, List.nodup_cons] at hpend_nodup
            exact hpend_nodup.1 (hx_id.trans hy_id.symm ▸ List.mem_cons_self)
        subst hrest_nil
        obtain ⟨hx_id, hx_op, hx_proc⟩ := hpend_elem x (hpp ▸ List.mem_cons_self)
        have hx_lin : x ∈ linOps := by
          have := (List.mem_filter.mp (hpp ▸ List.mem_cons_self)).1
          exact (List.mem_filter.mp this).1
        have hRp : History.procSubhistory R p = [.resp p () x.2.res] := by
          rw [hRp_eq, hpp]; simp [hx_proc]
        have hx_call : x.2 = ⟨p, (), op, x.2.res⟩ := by
          rcases x with ⟨id, ⟨pr, ⟨⟩, op', res'⟩⟩
          dsimp only at hx_proc hx_op
          subst hx_proc hx_op
          rfl
        refine ⟨cs ++ [x.2], ?_, ?_, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hcs_proc c h1
          · rw [List.mem_singleton.mp h2]; exact hx_proc
        · simp only [H', History.procSubhistory_append, hHp, hRp, List.append_assoc,
            List.singleton_append]
          exact History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
            (by rw [History.length_flatMap_toEvents]; omega) p () op x.2.res
        · rw [History.procSubhistory_complete]
          simp only [H', History.procSubhistory_append, hHp, hRp, List.append_assoc,
            List.singleton_append]
          have hpair : cs.flatMap OpCall.toEvents ++ [.inv p () op, .resp p () x.2.res] =
              (cs ++ [x.2]).flatMap OpCall.toEvents := by
            rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hx_call, OpCall.toEvents]
          rw [hpair]
          exact History.complete_eq_self_of_isSequential_even
            (History.isSequential_flatMap_toEvents _)
            (by rw [History.length_flatMap_toEvents]; omega)
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k < cs.length
          · rw [List.getElem_append_left hlt]; exact h_in k hlt
          · have hk_eq : k = cs.length := by omega
            subst hk_eq
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
            exact hx_id ▸ hx_lin
        · intro y hy hyp
          rw [List.length_append, List.length_singleton]
          rcases h_cases y hy hyp with hlt | ⟨heq_idx, _⟩ <;> omega
  have hwf' : History.WellFormed H' := fun p => (hproc_H' p).choose_spec.2.1
  -- Any operation `(p, k)` appearing in `linOps` has its invocation inside `H | p`.
  have hinv_lt_H : ∀ {p : P} {k : ℕ} {c}, (⟨p, k⟩, c) ∈ linOps →
      2 * k < (History.procSubhistory H p).length := by
    intro p k c hmem
    rcases History.isSequential_decomp (hwf p) with ⟨cs0, hHp0⟩ | ⟨cs0, q0, ⟨⟩, op0, hHp0⟩
    · have hlt := ((hmatch p).1 cs0 hHp0).2 _ hmem rfl
      dsimp only at hlt
      rw [hHp0, History.length_flatMap_toEvents]; omega
    · have hq0 : q0 = p := by
        have hm : Event.inv q0 () op0 ∈ History.procSubhistory H p := by
          rw [hHp0]; exact List.mem_append_right _ List.mem_cons_self
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      subst q0
      have hcases := ((hmatch p).2 cs0 op0 hHp0).2 _ hmem rfl
      dsimp only at hcases
      rw [hHp0, List.length_append, History.length_flatMap_toEvents, List.length_singleton]
      rcases hcases with h1 | ⟨h2, _⟩ <;> omega
  -- Show `S` is equivalent to `complete H'`.
  have heqS : History.Equivalent (History.complete H') S := by
    intro p
    obtain ⟨cs, _, _, hcomp_p, h_in, h_lt⟩ := hproc_H' p
    rw [hcomp_p]
    dsimp only [S]
    rw [History.procSubhistory_flatMap_toEvents]
    congr 1
    symm
    refine proc_calls_match_of_linPoints hproc hnodup hsort p cs h_in h_lt ?_
    intro i j hij hj
    have hi_in : ⟨p, i⟩ ∈ linOps.map Prod.fst :=
      List.mem_map.mpr ⟨(⟨p, i⟩, cs[i]), h_in i (lt_trans hij hj), rfl⟩
    have hj_in : ⟨p, j⟩ ∈ linOps.map Prod.fst :=
      List.mem_map.mpr ⟨(⟨p, j⟩, cs[j]), h_in j hj, rfl⟩
    apply hprec ⟨p, i⟩ ⟨p, j⟩ hi_in hj_in
    have hlen_Hp := hinv_lt_H (h_in j hj)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      ((History.nthProcPos_isSome_iff p H (2 * i + 1)).mpr (by omega))
    obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.mp
      ((History.nthProcPos_isSome_iff p H (2 * j)).mpr hlen_Hp)
    exact ⟨r, iv, hr, hiv, History.nthProcPos_strictMono (by omega) hr hiv⟩
  -- For every `j < linOps.length`, `opIdAt S_calls j = linOps[j].1`.
  have hopIdAt_eq : ∀ (j : ℕ) (hj : j < S_calls.length),
      opIdAt S_calls j hj = (linOps[j]'(by simpa only [S_calls, List.length_map] using hj)).1 := by
    intro j hj
    have hj' : j < linOps.length := by simpa only [S_calls, List.length_map] using hj
    set x := linOps[j]'hj'
    have hx_proc : (S_calls[j]'hj).proc = x.1.proc := by
      simp only [S_calls, List.getElem_map]
      exact hproc x (List.getElem_mem hj')
    apply OpId.ext hx_proc
    dsimp only [opIdAt]
    rw [hx_proc]
    -- Count how many entries before `j` in `linOps` have `proc = x.1.proc`.
    obtain ⟨cs, _, _, _, h_in, h_lt⟩ := hproc_H' x.1.proc
    have hidx_lt : x.1.idx < cs.length := h_lt x (List.getElem_mem hj') rfl
    have hcount_eq : countProcCalls x.1.proc (S_calls.take j) =
        ((linOps.take j).filter fun y => decide (y.1.proc = x.1.proc)).length := by
      dsimp only [countProcCalls, S_calls]
      rw [← List.map_take, list_filter_map_comm, List.length_map]
      congr 1
      exact List.filter_congr fun y hy => by
        rw [hproc y (List.mem_of_mem_take hy)]
    rw [hcount_eq]
    -- The filtered prefix consists of exactly `{⟨x.1.proc, 0⟩, ..., ⟨x.1.proc, x.1.idx - 1⟩}`.
    have hmono_p : ∀ a b, a < b → b < cs.length →
        linKeyLt (linKey ⟨x.1.proc, a⟩) (linKey ⟨x.1.proc, b⟩) := by
      intro a b hab hb
      have ha_in : ⟨x.1.proc, a⟩ ∈ linOps.map Prod.fst :=
        List.mem_map.mpr ⟨(⟨x.1.proc, a⟩, cs[a]), h_in a (lt_trans hab hb), rfl⟩
      have hb_in : ⟨x.1.proc, b⟩ ∈ linOps.map Prod.fst :=
        List.mem_map.mpr ⟨(⟨x.1.proc, b⟩, cs[b]), h_in b hb, rfl⟩
      apply hprec _ _ ha_in hb_in
      have hlen_Hp := hinv_lt_H (h_in b hb)
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff x.1.proc H (2 * a + 1)).mpr (by omega))
      obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff x.1.proc H (2 * b)).mpr hlen_Hp)
      exact ⟨r, iv, hr, hiv, History.nthProcPos_strictMono (by omega) hr hiv⟩
    set pref := (linOps.take j).filter fun y => decide (y.1.proc = x.1.proc)
    have hpref_nodup : (pref.map (fun y => y.1.idx)).Nodup := by
      have h1 : ((linOps.take j).map Prod.fst).Nodup := by
        rw [List.map_take]; exact hnodup.take
      have h2 : (pref.map Prod.fst).Nodup := by
        dsimp only [pref]
        rw [← list_filter_map_comm Prod.fst (fun id : OpId P => decide (id.proc = x.1.proc))]
        exact h1.filter _
      have hinj : ∀ a ∈ pref.map Prod.fst, ∀ b ∈ pref.map Prod.fst, a.idx = b.idx → a = b := by
        intro a ha b hb heq
        obtain ⟨ya, hya, rfl⟩ := List.mem_map.mp ha
        obtain ⟨yb, hyb, rfl⟩ := List.mem_map.mp hb
        exact OpId.ext ((of_decide_eq_true (List.mem_filter.mp hya).2).trans
          (of_decide_eq_true (List.mem_filter.mp hyb).2).symm) heq
      rw [show pref.map (fun y => y.1.idx) = (pref.map Prod.fst).map OpId.idx by
        rw [List.map_map]; rfl]
      exact h2.map_on hinj
    have hpref_mem : ∀ k, k ∈ pref.map (fun y => y.1.idx) ↔ k < x.1.idx := by
      intro k
      constructor
      · intro hk
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
        obtain ⟨hy_take, hyp⟩ := List.mem_filter.mp hy
        have hyp' : y.1.proc = x.1.proc := of_decide_eq_true hyp
        obtain ⟨i, hi, hy_eq⟩ := List.getElem_of_mem hy_take
        rw [List.length_take] at hi
        have hi_lt_j : i < j := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        have hi_lt : i < linOps.length := lt_trans hi_lt_j hj'
        have hy_get : linOps[i] = y := by
          simpa only [List.getElem_take] using hy_eq
        have hkey_lt : linKeyLt (linKey y.1) (linKey x.1) := by
          rw [← hy_get]
          exact (List.pairwise_iff_getElem.mp hsort) i j hi_lt hj' hi_lt_j
        by_contra hge
        push Not at hge
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · have : y.1 = x.1 := OpId.ext hyp' heq.symm
          exact linKeyLt_irrefl _ (this ▸ hkey_lt)
        · have hrev := hmono_p x.1.idx y.1.idx hgt (h_lt y (List.mem_of_mem_take hy_take) hyp')
          have hx1 : x.1 = ⟨x.1.proc, x.1.idx⟩ := OpId.ext rfl rfl
          have hy1 : y.1 = ⟨x.1.proc, y.1.idx⟩ := OpId.ext hyp' rfl
          rw [hx1, hy1] at hkey_lt
          exact linKeyLt_asymm hkey_lt hrev
      · intro hk
        have hk_lt : k < cs.length := lt_trans hk hidx_lt
        have hk_in : (⟨x.1.proc, k⟩, cs[k]) ∈ linOps := h_in k hk_lt
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hk_in
        have hkey_lt : linKeyLt (linKey (linOps[i]).1) (linKey x.1) := by
          rw [hi_eq]
          have hx1 : x.1 = ⟨x.1.proc, x.1.idx⟩ := OpId.ext rfl rfl
          rw [hx1]
          exact hmono_p k x.1.idx hk hidx_lt
        have hi_lt_j : i < j := pairwise_lt_of_pairwise_linKeyLt hsort hi hj' hkey_lt
        refine List.mem_map.mpr ⟨(⟨x.1.proc, k⟩, cs[k]), ?_, rfl⟩
        refine List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩
        have hi_take : i < (linOps.take j).length := by rw [List.length_take]; omega
        have hmem_take : (linOps.take j)[i]'hi_take ∈ linOps.take j := List.getElem_mem hi_take
        simpa only [List.getElem_take, hi_eq] using hmem_take
    have hperm : (pref.map (fun y => y.1.idx)).Perm (List.range x.1.idx) :=
      (List.perm_ext_iff_of_nodup hpref_nodup List.nodup_range).mpr fun k => by
        rw [hpref_mem, List.mem_range]
    have hlen_eq := hperm.length_eq
    simpa only [List.length_map, List.length_range] using hlen_eq
  -- Assemble the `IsLinearizable` witness.
  refine ⟨H', ⟨R, hR_resp, rfl, hwf'⟩, S, History.isSequential_flatMap_toEvents S_calls, ?_,
    heqS, ?_⟩
  · rintro ⟨⟩
    rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl]
    exact hlegal
  · intro e₀ e₁ hc₀ hc₁ hprec_H
    have hc₀_S : History.IsCompletedOp S e₀ :=
      (heqS.isCompletedOp_iff e₀).mp ((History.isCompletedOp_complete_iff hwf' e₀).mpr hc₀)
    have hc₁_S : History.IsCompletedOp S e₁ :=
      (heqS.isCompletedOp_iff e₁).mp ((History.isCompletedOp_complete_iff hwf' e₁).mpr hc₁)
    have hlt₀ : e₀.idx < countProcCalls e₀.proc S_calls := by
      have hlen := (History.isCompletedOp_iff_lt_length S e₀).mp hc₀_S
      dsimp only [S] at hlen
      rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents] at hlen
      dsimp only [countProcCalls]; omega
    have hlt₁ : e₁.idx < countProcCalls e₁.proc S_calls := by
      have hlen := (History.isCompletedOp_iff_lt_length S e₁).mp hc₁_S
      dsimp only [S] at hlen
      rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents] at hlen
      dsimp only [countProcCalls]; omega
    obtain ⟨j₀, hj₀, he₀_eq⟩ := exists_opIdAt_of_lt_countProcCalls S_calls e₀ hlt₀
    obtain ⟨j₁, hj₁, he₁_eq⟩ := exists_opIdAt_of_lt_countProcCalls S_calls e₁ hlt₁
    have hj₀' : j₀ < linOps.length := by simpa only [S_calls, List.length_map] using hj₀
    have hj₁' : j₁ < linOps.length := by simpa only [S_calls, List.length_map] using hj₁
    have he₀_lin : e₀ = (linOps[j₀]'hj₀').1 := he₀_eq.symm.trans (hopIdAt_eq j₀ hj₀)
    have he₁_lin : e₁ = (linOps[j₁]'hj₁').1 := he₁_eq.symm.trans (hopIdAt_eq j₁ hj₁)
    have he₀_mem : e₀ ∈ linOps.map Prod.fst :=
      he₀_lin ▸ List.mem_map.mpr ⟨linOps[j₀]'hj₀', List.getElem_mem hj₀', rfl⟩
    have he₁_mem : e₁ ∈ linOps.map Prod.fst :=
      he₁_lin ▸ List.mem_map.mpr ⟨linOps[j₁]'hj₁', List.getElem_mem hj₁', rfl⟩
    have hkey_lt : linKeyLt (linKey (linOps[j₀]'hj₀').1) (linKey (linOps[j₁]'hj₁').1) := by
      rw [← he₀_lin, ← he₁_lin]
      exact hprec e₀ e₁ he₀_mem he₁_mem hprec_H
    have hj_lt : j₀ < j₁ := pairwise_lt_of_pairwise_linKeyLt hsort hj₀' hj₁' hkey_lt
    rw [← he₀_eq, ← he₁_eq]
    exact (prec_flatMap_toEvents_opIdAt_iff S_calls hj₀ hj₁).mpr hj_lt

end Papers.arxiv_2508_13399
