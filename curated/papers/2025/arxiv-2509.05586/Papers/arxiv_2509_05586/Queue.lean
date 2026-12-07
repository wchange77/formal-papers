module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Zheng Han, Umang Mathur, "Fixed
   Parameter Tractable Linearizability Monitoring", arXiv:2509.05586,
   https://arxiv.org/abs/2509.05586, DOI: https://doi.org/10.1145/3808315. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05586.Stack

import Mathlib.Tactic.Linarith

/-!
# Queue Specification and Relational Rewrite System (Section 6.1 & Appendix C.1)

Formalization of the Figure 1 `Queue` sequential specification, its non-order-obliviousness across
all finite state bounds `α`, the relational rewrite system $R_{v_\bot}$ of Section 6.1, and the
invariant characterization of Appendix C.1 of *Fixed Parameter Tractable Linearizability Monitoring*
(`arXiv:2509.05586`, `prelim.tex:179-193`, `queue.tex`, `queue-rewrite-system.tex`,
`app/app_queue_rewrite.tex`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Figure 1 `Queue` LTS (`queueSpec`) & Non-`α`-OODT Proof**:
   `QueueMethod`, `QueueRet`, `QueueAlpha`, `queueSpec`, `instDeterministicQueueSpec`, and
   `not_isAlphaOODT_queueSpec` (showing `queueSpec V` is not an `α`-OODT for any `α : ℕ` when
   `Nontrivial V`).
2. **Relational Rewrite System $R_{v_\bot}$ (`QueueRewrite`, `queue-rewrite-system.tex:160-199`)**:
   Exact 9-clause inductive family `QueueRewrite v_bot α β` over `v_bot : Option V`.
3. **Surviving-Enqueue Invariant (`QueueSurvives`), Boundary Witnesses, Lemma C.1 & Lemma 6.1**:
   `QueueSurvives`, **Lemma C.1** (`lem_C_1_queue_rewrite_invariant`), boundary witnesses
   `not_queueRewrite_double_fail_suffix` (`app_queue_rewrite.tex:42-43, 218-220`) and
   `queueRewrite_some_of_deq_last` (`app_queue_rewrite.tex:231-236`), and **Lemma 6.1**
   (`lem_6_1_queue_rewrite_correctness` and `lem_6_1_queue_rewrite_values`).
-/

public section

namespace Papers.arxiv_2509_05586

open PaperLib
open PaperLib.IntervalOrder
open PaperLib.FormalLanguage

section QueueSpecification

variable {Id P V : Type*}

/-- Method names `M_queue = {enq, deq, peek}` of the `Queue` ADT (`prelim.tex:180`). -/
inductive QueueMethod : Type where
  | enq
  | deq
  | peek
  deriving DecidableEq

/-- Return values `{ok, fail} ∪ V` of the `Queue` ADT (`prelim.tex:180-196`). -/
inductive QueueRet (V : Type*) : Type _ where
  | ok
  | fail
  | val (v : V)
  deriving DecidableEq

/-- Abstract alphabet `Σ_queue` of `Queue` operations (`prelim.tex:179-193`). -/
abbrev QueueAlpha (V : Type*) :=
  AbstractOp QueueMethod (Option V) (QueueRet V)

/-- Abstract `enq(v)_ok` operation. -/
@[expose] def mkEnq (v : V) : QueueAlpha V := ⟨.enq, some v, .ok⟩

/-- Abstract successful `deq()_v` operation. -/
@[expose] def mkDeq (v : V) : QueueAlpha V := ⟨.deq, none, .val v⟩

/-- Abstract successful `peek()_v` operation. -/
@[expose] def mkQPeek (v : V) : QueueAlpha V := ⟨.peek, none, .val v⟩

/-- Abstract failed `deq()_fail` operation on an empty queue. -/
@[expose] def mkDeqFail : QueueAlpha V := ⟨.deq, none, .fail⟩

/-- Abstract failed `peek()_fail` operation on an empty queue. -/
@[expose] def mkQPeekFail : QueueAlpha V := ⟨.peek, none, .fail⟩

@[simp] theorem mkEnq_method (v : V) : (mkEnq v).method = .enq := rfl
@[simp] theorem mkEnq_arg (v : V) : (mkEnq v).arg = some v := rfl
@[simp] theorem mkEnq_ret (v : V) : (mkEnq v).ret = .ok := rfl
@[simp] theorem mkDeq_method (v : V) : (mkDeq v).method = .deq := rfl
@[simp] theorem mkDeq_arg (v : V) : (mkDeq v).arg = none := rfl
@[simp] theorem mkDeq_ret (v : V) : (mkDeq v).ret = .val v := rfl
@[simp] theorem mkQPeek_method (v : V) : (mkQPeek v).method = .peek := rfl
@[simp] theorem mkQPeek_arg (v : V) : (mkQPeek v).arg = none := rfl
@[simp] theorem mkQPeek_ret (v : V) : (mkQPeek v).ret = .val v := rfl
@[simp] theorem mkDeqFail_method : (mkDeqFail : QueueAlpha V).method = .deq := rfl
@[simp] theorem mkDeqFail_arg : (mkDeqFail : QueueAlpha V).arg = none := rfl
@[simp] theorem mkDeqFail_ret : (mkDeqFail : QueueAlpha V).ret = .fail := rfl
@[simp] theorem mkQPeekFail_method : (mkQPeekFail : QueueAlpha V).method = .peek := rfl
@[simp] theorem mkQPeekFail_arg : (mkQPeekFail : QueueAlpha V).arg = none := rfl
@[simp] theorem mkQPeekFail_ret : (mkQPeekFail : QueueAlpha V).ret = .fail := rfl

/-- Well-formed Figure 1 `Queue` abstract alphabet symbol predicate (`prelim.tex:180-193`). -/
@[expose]
def IsQueueAlpha (op : QueueAlpha V) : Prop :=
  (∃ v, op = mkEnq v) ∨ (∃ v, op = mkDeq v) ∨ (∃ v, op = mkQPeek v) ∨
    op = mkDeqFail ∨ op = mkQPeekFail

@[simp] theorem isQueueAlpha_mkEnq (v : V) : IsQueueAlpha (mkEnq v) := Or.inl ⟨v, rfl⟩
@[simp] theorem isQueueAlpha_mkDeq (v : V) : IsQueueAlpha (mkDeq v) := Or.inr (Or.inl ⟨v, rfl⟩)
@[simp] theorem isQueueAlpha_mkQPeek (v : V) : IsQueueAlpha (mkQPeek v) :=
  Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
@[simp] theorem isQueueAlpha_mkDeqFail : IsQueueAlpha (mkDeqFail : QueueAlpha V) :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))
@[simp] theorem isQueueAlpha_mkQPeekFail : IsQueueAlpha (mkQPeekFail : QueueAlpha V) :=
  Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Well-formed Figure 1 `Queue` concurrent history predicate. -/
@[expose]
def IsQueueHistory (H : History Id P QueueMethod (Option V) (QueueRet V)) : Prop :=
  ∀ o ∈ H, IsQueueAlpha o.abs

/-- Active values `Vals_H` occurring in a `Queue` history `H`. -/
@[expose]
def queueHistoryValues [DecidableEq V]
    (H : History Id P QueueMethod (Option V) (QueueRet V)) : Finset V :=
  H.biUnion fun o ↦
    (match o.arg with | some v => {v} | none => ∅) ∪
    (match o.ret with | .val v => {v} | _ => ∅)

/-- Membership in `queueHistoryValues H`. -/
theorem mem_queueHistoryValues_iff [DecidableEq V]
    {H : History Id P QueueMethod (Option V) (QueueRet V)} {v : V} :
    v ∈ queueHistoryValues H ↔ ∃ o ∈ H, o.arg = some v ∨ o.ret = .val v := by
  simp only [queueHistoryValues, Finset.mem_biUnion, Finset.mem_union]
  refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
  cases o.arg <;> cases o.ret <;> simp [eq_comm]

/-- **Figure 1 `Queue` sequential specification (`QueueSpec`)** (`prelim.tex:179-193`):
states are lists `s : List V` with initial state `[]`, where `enq(v)_ok` prepends `v` at the back
(`s' = v :: s`), `deq()_v` removes `v` from the front (`s = s' ++ [v]`), `peek()_v` reads `v` at
the front (`s' = s ∧ ∃ s'', s = s'' ++ [v]`), and `deq()_fail` / `peek()_fail` require
`s = s' = []`. -/
@[expose]
def queueSpec (V : Type*) : ADTSpec (List V) (QueueAlpha V) where
  init := []
  lts :=
    { Tr := fun s op s' ↦
        match op.method, op.arg, op.ret with
        | .enq, some v, .ok => s' = v :: s
        | .deq, none, .val v => s = s' ++ [v]
        | .peek, none, .val v => s' = s ∧ ∃ s'', s = s'' ++ [v]
        | .deq, none, .fail => s = [] ∧ s' = []
        | .peek, none, .fail => s = [] ∧ s' = []
        | _, _, _ => False }

/-- Characterization of transitions in `queueSpec V`. -/
theorem queueSpec_tr_iff {s s' : List V} {op : QueueAlpha V} :
    (queueSpec V).lts.Tr s op s' ↔
      match op.method, op.arg, op.ret with
      | .enq, some v, .ok => s' = v :: s
      | .deq, none, .val v => s = s' ++ [v]
      | .peek, none, .val v => s' = s ∧ ∃ s'', s = s'' ++ [v]
      | .deq, none, .fail => s = [] ∧ s' = []
      | .peek, none, .fail => s = [] ∧ s' = []
      | _, _, _ => False :=
  Iff.rfl

/-- Every valid transition of `queueSpec V` carries a Figure 1 `IsQueueAlpha` label. -/
theorem isQueueAlpha_of_tr {s s' : List V} {op : QueueAlpha V}
    (htr : (queueSpec V).lts.Tr s op s') : IsQueueAlpha op := by
  dsimp only [queueSpec] at htr
  rcases op with ⟨mth, arg, ret⟩
  cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
  · rename_i v
    exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rename_i v
    exact Or.inr (Or.inl ⟨v, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rename_i v
    exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))

/-- `queueSpec V` is deterministic. -/
instance instDeterministicQueueSpec (V : Type*) : (queueSpec V).lts.Deterministic where
  deterministic s op s₁ s₂ h₁ h₂ := by
    dsimp only [queueSpec] at h₁ h₂
    rcases op with ⟨mth, arg, ret⟩
    cases mth <;> cases arg <;> cases ret <;> try exact False.elim h₁
    · exact h₁.trans h₂.symm
    · exact h₁.2.trans h₂.2.symm
    · exact List.append_inj_left' (h₁.symm.trans h₂) rfl
    · exact h₁.2.trans h₂.2.symm
    · exact h₁.1.trans h₂.1.symm

/-- For any value domain `V` with at least two distinct values (`Nontrivial V`), `queueSpec V` is
not an `α`-order-oblivious data type for any `α : ℕ` (`queue.tex:10`). -/
theorem not_isAlphaOODT_queueSpec [Nontrivial V] (α : ℕ) :
    ¬ IsAlphaOODT α (queueSpec V) := by
  rw [isAlphaOODT_iff, isAlphaOrderOblivious_iff_fin]
  rintro ⟨A, q₀, hA⟩
  rw [isAutomatonOrderOblivious_iff] at hA
  obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne V
  let vals (i : Fin (α + 1)) : List V :=
    List.replicate i.val v₁ ++ v₂ :: List.replicate (α - i.val) v₁
  let w (i : Fin (α + 1)) : List (QueueAlpha V) := (vals i).map mkEnq
  have hm_enq : ∀ (l s : List V),
      (queueSpec V).lts.MTr s (l.map mkEnq) (l.reverse ++ s) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons x xs ih =>
      intro s
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact .stepL rfl (ih (x :: s))
  have hm_deq : ∀ l : List V, (queueSpec V).lts.MTr l.reverse (l.map mkDeq) [] := by
    intro l
    induction l with
    | nil => exact .refl
    | cons x xs ih =>
      simp only [List.reverse_cons, List.map_cons]
      exact .stepL rfl ih
  have hdeq_unique : ∀ {l₁ l₂ : List V} {s_end : List V},
      (queueSpec V).lts.MTr l₂.reverse (l₁.map mkDeq) s_end →
      l₂.length = l₁.length → l₂ = l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hlen
      exact List.eq_nil_of_length_eq_zero hlen
    | cons x xs ih =>
      intro l₂ s_end hm hlen
      rcases l₂ with _ | ⟨y, ys⟩
      · simp at hlen
      · simp only [List.reverse_cons, List.map_cons] at hm
        cases hm with
        | @stepL _ _ s₁ _ _ htr hm_rest =>
          have heq : ys.reverse ++ [y] = s₁ ++ [x] := htr
          have hyx : y = x :=
            List.singleton_injective (List.append_inj_right' heq rfl)
          have hs₁ : ys.reverse = s₁ := List.append_inj_left' heq rfl
          subst hyx
          rw [← hs₁] at hm_rest
          simp only [List.length_cons] at hlen
          exact congrArg (y :: ·) (ih hm_rest (by omega))
  have hrep_inj : ∀ {a b c d : ℕ},
      List.replicate a v₁ ++ v₂ :: List.replicate b v₁ =
        List.replicate c v₁ ++ v₂ :: List.replicate d v₁ → a = c := by
    intro a
    induction a with
    | zero =>
      intro b c d h
      rcases c with _ | c'
      · rfl
      · simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
          List.cons.injEq] at h
        exact absurd h.1.symm hne
    | succ a' ih =>
      intro b c d h
      rcases c with _ | c'
      · simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append,
          List.cons.injEq] at h
        exact absurd h.1 hne
      · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        exact congrArg Nat.succ (ih h.2)
  have hw_mtr : ∀ i : Fin (α + 1), (queueSpec V).lts.MTr [] (w i) (vals i).reverse := by
    intro i
    simpa using hm_enq (vals i) []
  have hw_mem : ∀ i : Fin (α + 1), w i ∈ (queueSpec V).seqSpec :=
    fun i ↦ ⟨(vals i).reverse, hw_mtr i⟩
  have hvals_perm : ∀ i : Fin (α + 1), (vals i).Perm (v₂ :: List.replicate α v₁) := by
    intro i
    have h1 : (List.replicate i.val v₁ ++ v₂ :: List.replicate (α - i.val) v₁).Perm
        (v₂ :: (List.replicate i.val v₁ ++ List.replicate (α - i.val) v₁)) :=
      List.perm_middle
    have hadd : i.val + (α - i.val) = α := by have := i.isLt; omega
    rwa [← List.replicate_add, hadd] at h1
  have hnot_inj : ¬ Function.Injective (fun k : Fin (α + 1) ↦ A.mtr q₀ (w k)) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hstate, hij⟩ := hnot_inj
  have hperm : (w i).Perm (w j) := ((hvals_perm i).trans (hvals_perm j).symm).map mkEnq
  have hind := hA (hw_mem i) (hw_mem j) hperm hstate
  have hin_i : w i ++ (vals i).map mkDeq ∈ (queueSpec V).seqSpec :=
    ⟨[], (hw_mtr i).comp (queueSpec V).lts (hm_deq (vals i))⟩
  have hin_j : w j ++ (vals i).map mkDeq ∈ (queueSpec V).seqSpec :=
    ((indistinguishable_iff.mp hind) ((vals i).map mkDeq)).mp hin_i
  obtain ⟨s_end, hm_j⟩ := hin_j
  obtain ⟨s_mid, hm_wj, hm_deqj⟩ := hm_j.split
  have hmid : s_mid = (vals j).reverse := Cslib.LTS.Deterministic.eq_of_mTr hm_wj (hw_mtr j)
  rw [hmid] at hm_deqj
  have hlen_eq : (vals j).length = (vals i).length := by
    have := i.isLt; have := j.isLt
    simp only [vals, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hvals_eq : vals j = vals i := hdeq_unique hm_deqj hlen_eq
  exact hij (Fin.ext (hrep_inj hvals_eq).symm)

end QueueSpecification

section QueueRewriteSystem

variable {V : Type*}

/-- **Relational rewrite system $R_{v_\bot} \subseteq \Sigma_{\mathsf{queue}}^* \times
\Sigma_{\mathsf{queue}}^*$** (`queue-rewrite-system.tex:160-199`), indexed by
`v_bot : Option V` (`none` = $\bot$, `some v` = $v \in \mathcal{V}$). -/
inductive QueueRewrite : Option V → List (QueueAlpha V) → List (QueueAlpha V) → Prop where
  | base : QueueRewrite none [] []
  | peek_fail {α} : QueueRewrite none α [] → QueueRewrite none α [mkQPeekFail]
  | deq_fail {α} : QueueRewrite none α [] → QueueRewrite none α [mkDeqFail]
  | peek_front {v α β} :
      QueueRewrite (some v) α β → QueueRewrite (some v) α (β ++ [mkQPeek v])
  | deq_front {v α β} :
      QueueRewrite (some v) α β → QueueRewrite none α (β ++ [mkDeq v])
  | enq_defer {v_bot v α β} :
      QueueRewrite v_bot α β → QueueRewrite v_bot α (β ++ [mkEnq v])
  | enq_reg {v α β} :
      QueueRewrite none α (mkEnq v :: β) → QueueRewrite (some v) (α ++ [mkEnq v]) β
  | peek_skip_val {v_bot u α β} :
      QueueRewrite v_bot α (mkQPeek u :: β) → QueueRewrite v_bot (α ++ [mkQPeek u]) β
  | peek_skip_fail {v_bot α β} :
      QueueRewrite v_bot α (mkQPeekFail :: β) → QueueRewrite v_bot (α ++ [mkQPeekFail]) β
  | deq_skip_val {v_bot u α β} :
      QueueRewrite v_bot α (mkDeq u :: β) → QueueRewrite v_bot (α ++ [mkDeq u]) β
  | deq_skip_fail {v_bot α β} :
      QueueRewrite v_bot α (mkDeqFail :: β) → QueueRewrite v_bot (α ++ [mkDeqFail]) β

/-- Values of `enq(v)_ok` operations in `w` in order of appearance. -/
@[expose]
def enqVals (w : List (QueueAlpha V)) : List V :=
  w.filterMap fun op ↦
    match op.method, op.arg, op.ret with
    | .enq, some v, .ok => some v
    | _, _, _ => none

/-- Values of successful `deq()_v` operations in `w` in order of appearance. -/
@[expose]
def deqVals (w : List (QueueAlpha V)) : List V :=
  w.filterMap fun op ↦
    match op.method, op.arg, op.ret with
    | .deq, none, .val v => some v
    | _, _, _ => none

/-- Boolean test for `enq(v)_ok` operations. -/
@[expose]
def isEnqOp (op : QueueAlpha V) : Bool :=
  match op.method, op.arg, op.ret with
  | .enq, some _, .ok => true
  | _, _, _ => false

/-- Boolean test for failed queue operations (`ret = .fail`). -/
@[expose]
def isQueueFailOp (op : QueueAlpha V) : Bool :=
  match op.ret with
  | .fail => true
  | _ => false

/-- Subsequence of non-enqueue operations in `w`. -/
@[expose]
def nonEnq (w : List (QueueAlpha V)) : List (QueueAlpha V) :=
  w.filter fun op ↦ !isEnqOp op

/-- Queue state `[v]` or `[]` corresponding to `v_bot : Option V`. -/
@[expose]
def optToList : Option V → List V
  | none => []
  | some v => [v]

@[simp] theorem enqVals_nil : enqVals ([] : List (QueueAlpha V)) = [] := rfl
@[simp] theorem enqVals_append (w₁ w₂ : List (QueueAlpha V)) :
    enqVals (w₁ ++ w₂) = enqVals w₁ ++ enqVals w₂ := List.filterMap_append
@[simp] theorem deqVals_nil : deqVals ([] : List (QueueAlpha V)) = [] := rfl
@[simp] theorem deqVals_append (w₁ w₂ : List (QueueAlpha V)) :
    deqVals (w₁ ++ w₂) = deqVals w₁ ++ deqVals w₂ := List.filterMap_append
@[simp] theorem nonEnq_nil : nonEnq ([] : List (QueueAlpha V)) = [] := rfl
@[simp] theorem nonEnq_append (w₁ w₂ : List (QueueAlpha V)) :
    nonEnq (w₁ ++ w₂) = nonEnq w₁ ++ nonEnq w₂ := by simp [nonEnq]

@[simp] theorem optToList_none : optToList (none : Option V) = [] := rfl
@[simp] theorem optToList_some (v : V) : optToList (some v) = [v] := rfl

@[simp] theorem isEnqOp_mkEnq (v : V) : isEnqOp (mkEnq v) = true := rfl
@[simp] theorem isEnqOp_mkDeq (v : V) : isEnqOp (mkDeq v) = false := rfl
@[simp] theorem isEnqOp_mkQPeek (v : V) : isEnqOp (mkQPeek v) = false := rfl
@[simp] theorem isEnqOp_mkDeqFail : isEnqOp (mkDeqFail : QueueAlpha V) = false := rfl
@[simp] theorem isEnqOp_mkQPeekFail : isEnqOp (mkQPeekFail : QueueAlpha V) = false := rfl

@[simp] theorem isQueueFailOp_mkEnq (v : V) : isQueueFailOp (mkEnq v) = false := rfl
@[simp] theorem isQueueFailOp_mkDeq (v : V) : isQueueFailOp (mkDeq v) = false := rfl
@[simp] theorem isQueueFailOp_mkQPeek (v : V) : isQueueFailOp (mkQPeek v) = false := rfl
@[simp] theorem isQueueFailOp_mkDeqFail : isQueueFailOp (mkDeqFail : QueueAlpha V) = true := rfl
@[simp] theorem isQueueFailOp_mkQPeekFail : isQueueFailOp (mkQPeekFail : QueueAlpha V) = true := rfl

@[simp]
theorem nonEnq_cons (op : QueueAlpha V) (rest : List (QueueAlpha V)) :
    nonEnq (op :: rest) = if !isEnqOp op then op :: nonEnq rest else nonEnq rest :=
  List.filter_cons

@[simp] theorem enqVals_mkEnq_cons (v : V) (rest : List (QueueAlpha V)) :
    enqVals (mkEnq v :: rest) = v :: enqVals rest := rfl
@[simp] theorem enqVals_mkDeq_cons (v : V) (rest : List (QueueAlpha V)) :
    enqVals (mkDeq v :: rest) = enqVals rest := rfl
@[simp] theorem enqVals_mkQPeek_cons (v : V) (rest : List (QueueAlpha V)) :
    enqVals (mkQPeek v :: rest) = enqVals rest := rfl
@[simp] theorem enqVals_mkDeqFail_cons (rest : List (QueueAlpha V)) :
    enqVals (mkDeqFail :: rest : List (QueueAlpha V)) = enqVals rest := rfl
@[simp] theorem enqVals_mkQPeekFail_cons (rest : List (QueueAlpha V)) :
    enqVals (mkQPeekFail :: rest : List (QueueAlpha V)) = enqVals rest := rfl

/-- `nonEnq w = w` iff `w` contains no `enq(v)_ok` operation. -/
theorem nonEnq_eq_self_iff {w : List (QueueAlpha V)} :
    nonEnq w = w ↔ ∀ a ∈ w, isEnqOp a = false := by
  simp [nonEnq, List.filter_eq_self]

/-- Every element of `nonEnq w` belongs to `w`. -/
theorem mem_of_mem_nonEnq {a : QueueAlpha V} {w : List (QueueAlpha V)} (h : a ∈ nonEnq w) :
    a ∈ w :=
  List.mem_of_mem_filter h

/-- `enqVals w = []` iff `w` contains no `enq(v)_ok` operation. -/
theorem enqVals_eq_nil_iff {w : List (QueueAlpha V)} :
    enqVals w = [] ↔ ∀ a ∈ w, isEnqOp a = false := by
  rw [enqVals, List.filterMap_eq_nil_iff]
  refine forall₂_congr fun a _ ↦ ?_
  rcases a with ⟨m, arg, ret⟩
  cases m <;> cases arg <;> cases ret <;> simp [isEnqOp]

/-- `nonEnq w` contains no enqueue operations, so `enqVals (nonEnq w) = []`. -/
theorem enqVals_nonEnq_eq_nil (w : List (QueueAlpha V)) :
    enqVals (nonEnq w) = [] := by
  rw [enqVals_eq_nil_iff]
  intro a ha
  simp only [nonEnq, List.mem_filter, Bool.not_eq_true'] at ha
  exact ha.2

/-- `nonEnq w` preserves all dequeue values: `deqVals (nonEnq w) = deqVals w`. -/
theorem deqVals_nonEnq_eq (w : List (QueueAlpha V)) :
    deqVals (nonEnq w) = deqVals w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    rw [nonEnq_cons]
    have hsplit_r : deqVals (a :: as) = deqVals [a] ++ deqVals as := deqVals_append [a] as
    rw [hsplit_r]
    by_cases he : isEnqOp a = true
    · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ha_deq : deqVals [a] = [] := by
        rcases a with ⟨m, arg, ret⟩
        cases m <;> cases arg <;> cases ret <;> simp [isEnqOp] at he
        rfl
      rw [ha_deq, List.nil_append, ih]
    · have hf : isEnqOp a = false := Bool.eq_false_iff.mpr he
      simp only [hf, Bool.not_false, ↓reduceIte]
      have hsplit_l : deqVals (a :: nonEnq as) = deqVals [a] ++ deqVals (nonEnq as) :=
        deqVals_append [a] (nonEnq as)
      rw [hsplit_l, ih]

/-- Multiset of enqueue values in an operation finset `I`. -/
def idealEnqMultiset {Id P : Type*}
    (I : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) : Multiset V :=
  I.val.filterMap fun o ↦
    match o.method, o.arg, o.ret with
    | .enq, some v, .ok => some v
    | _, _, _ => none

/-- Multiset of successful dequeue values in an operation finset `I`. -/
def idealDeqMultiset {Id P : Type*}
    (I : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))) : Multiset V :=
  I.val.filterMap fun o ↦
    match o.method, o.arg, o.ret with
    | .deq, none, .val v => some v
    | _, _, _ => none

theorem idealEnqMultiset_eq_of_filter_eq {Id P : Type*}
    {I : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    {ops : List (Operation Id P QueueMethod (Option V) (QueueRet V))}
    (hnd : (ops.filter fun o ↦ isEnqOp o.abs).Nodup)
    (henq : ∀ o, (o ∈ ops ∧ isEnqOp o.abs = true) ↔ (o ∈ I ∧ isEnqOp o.abs = true)) :
    idealEnqMultiset I = Multiset.ofList (enqVals (ops.map Operation.abs)) := by
  classical
  let fEnq (o : Operation Id P QueueMethod (Option V) (QueueRet V)) : Option V :=
    match o.method, o.arg, o.ret with
    | .enq, some v, .ok => some v
    | _, _, _ => none
  have hfEnq_iff : ∀ o, isEnqOp o.abs = false → fEnq o = none := by
    intro o hf
    rcases o with ⟨_, _, mth, arg, ret, _, _, _⟩
    cases mth <;> cases arg <;> cases ret <;> simp [isEnqOp] at hf <;> rfl
  have hperm_enq : (I.filter fun o ↦ isEnqOp o.abs = true).val =
      Multiset.ofList (ops.filter fun o ↦ isEnqOp o.abs) := by
    have heq_fs : (I.filter fun o ↦ isEnqOp o.abs = true) =
        (ops.filter fun o ↦ isEnqOp o.abs).toFinset := by
      ext z; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
      exact (henq z).symm
    rw [heq_fs, List.toFinset_val, hnd.dedup]
  have h1 : idealEnqMultiset I =
      ((I.filter fun o ↦ isEnqOp o.abs = true).val).filterMap fEnq := by
    change I.val.filterMap fEnq = (I.val.filter fun o ↦ isEnqOp o.abs = true).filterMap fEnq
    generalize I.val = m
    induction m using Multiset.induction_on with
    | empty => rfl
    | cons a s ih =>
      rw [Multiset.filterMap_cons, Multiset.filter_cons]
      by_cases ha : isEnqOp a.abs = true
      · simp only [ha, ↓reduceIte, ih, Multiset.singleton_add, Multiset.filterMap_cons]
      · have haf : isEnqOp a.abs = false := Bool.eq_false_iff.mpr ha
        simp [haf, hfEnq_iff a haf, ih]
  have h2 : ∀ l : List (Operation Id P QueueMethod (Option V) (QueueRet V)),
      (Multiset.ofList (l.filter fun o ↦ isEnqOp o.abs)).filterMap fEnq =
      Multiset.ofList (enqVals (l.map Operation.abs)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      rw [List.filter_cons]
      have hcons_r : enqVals ((a :: as).map Operation.abs) =
          enqVals [a.abs] ++ enqVals (as.map Operation.abs) :=
        enqVals_append [a.abs] (as.map Operation.abs)
      rw [hcons_r]
      by_cases ha : isEnqOp a.abs = true
      · simp only [ha, ↓reduceIte]
        change (a ::ₘ Multiset.ofList (as.filter fun o ↦ isEnqOp o.abs)).filterMap fEnq = _
        rw [Multiset.filterMap_cons, ih]
        rcases a with ⟨_, _, mth, arg, ret, _, _, _⟩
        cases mth <;> cases arg <;> cases ret <;> simp [isEnqOp] at ha
        rfl
      · have haf : isEnqOp a.abs = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte, ih]
        have ha_nil : enqVals [a.abs] = [] :=
          enqVals_eq_nil_iff.mpr (fun _ hx ↦ by simp only [List.mem_singleton] at hx; rwa [hx])
        rw [ha_nil, List.nil_append]
  rw [h1, hperm_enq, h2]

theorem idealDeqMultiset_eq_of_mem_iff {Id P : Type*}
    {I : Finset (Operation Id P QueueMethod (Option V) (QueueRet V))}
    {ops : List (Operation Id P QueueMethod (Option V) (QueueRet V))}
    (hnd : ops.Nodup) (hmem : ∀ z, z ∈ I ↔ z ∈ ops) :
    idealDeqMultiset I = Multiset.ofList (deqVals (ops.map Operation.abs)) := by
  classical
  have hI_val : I.val = Multiset.ofList ops := by
    have heq_fs : I = ops.toFinset := by ext z; simp [hmem z]
    rw [heq_fs, List.toFinset_val, hnd.dedup]
  let fDeq (o : Operation Id P QueueMethod (Option V) (QueueRet V)) : Option V :=
    match o.method, o.arg, o.ret with
    | .deq, none, .val v => some v
    | _, _, _ => none
  have h1 : ∀ l : List (Operation Id P QueueMethod (Option V) (QueueRet V)),
      (Multiset.ofList l).filterMap fDeq = Multiset.ofList (deqVals (l.map Operation.abs)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      change (a ::ₘ Multiset.ofList as).filterMap fDeq = _
      rw [Multiset.filterMap_cons, ih]
      have hcons_r : deqVals ((a :: as).map Operation.abs) =
          deqVals [a.abs] ++ deqVals (as.map Operation.abs) :=
        deqVals_append [a.abs] (as.map Operation.abs)
      rw [hcons_r]
      rcases a with ⟨_, _, mth, arg, ret, _, _, _⟩
      cases mth <;> cases arg <;> cases ret <;> rfl
  change I.val.filterMap fDeq = _
  rw [hI_val, h1]

/-- Exact FIFO conservation law along any `queueSpec V` multi-step execution:
`s₁.reverse ++ enqVals w = deqVals w ++ s₂.reverse`. -/
theorem queue_mtr_fifo :
    ∀ {s₁ s₂ : List V} {w : List (QueueAlpha V)},
      (queueSpec V).lts.MTr s₁ w s₂ →
      s₁.reverse ++ enqVals w = deqVals w ++ s₂.reverse := by
  intro s₁ s₂ w hm
  induction hm with
  | refl => simp
  | @stepL u op s' rest s_end htr _ ih =>
    dsimp only [queueSpec] at htr
    rcases op with ⟨mth, arg, ret⟩
    cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
    · rename_i v
      subst htr
      simp only [enqVals, deqVals, List.filterMap_cons, List.reverse_cons,
        List.append_assoc] at ih ⊢
      exact ih
    · rcases htr with ⟨rfl, rfl⟩
      simpa [enqVals, deqVals] using ih
    · rename_i v
      subst htr
      simp only [enqVals, deqVals, List.filterMap_cons, List.reverse_append,
        List.reverse_singleton, List.cons_append] at ih ⊢
      exact congrArg (v :: ·) ih
    · rcases htr with ⟨rfl, rfl⟩
      simpa [enqVals, deqVals] using ih
    · rcases htr with ⟨rfl, _, _⟩
      simpa [enqVals, deqVals] using ih

/-- An enqueue-free execution never increases queue length. -/
theorem queue_mtr_length_le_of_no_enq :
    ∀ {s₁ s₂ : List V} {γ : List (QueueAlpha V)},
      (queueSpec V).lts.MTr s₁ γ s₂ →
      (∀ op ∈ γ, isEnqOp op = false) →
      s₂.length ≤ s₁.length := by
  intro s₁ s₂ γ hm
  induction hm with
  | refl => intro _; exact le_rfl
  | @stepL u op s' rest s_end htr _ ih =>
    intro hno
    have hop_no : isEnqOp op = false := hno op List.mem_cons_self
    have hrest_no : ∀ x ∈ rest, isEnqOp x = false :=
      fun x hx ↦ hno x (List.mem_cons_of_mem _ hx)
    have hle_rest := ih hrest_no
    dsimp only [queueSpec] at htr
    rcases op with ⟨mth, arg, ret⟩
    cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
    · simp [isEnqOp] at hop_no
    · rcases htr with ⟨rfl, rfl⟩; exact hle_rest
    · subst htr; simp only [List.length_append, List.length_singleton]; omega
    · rcases htr with ⟨rfl, rfl⟩; exact hle_rest
    · rcases htr with ⟨rfl, _, _⟩; exact hle_rest

/-- Prepending arbitrary newer values `p` at the back of the queue preserves any enqueue-free,
fail-free `queueSpec V` execution. -/
theorem queue_mtr_prepend_of_no_enq_no_fail (p : List V) :
    ∀ {s₁ s₂ : List V} {γ : List (QueueAlpha V)},
      (queueSpec V).lts.MTr s₁ γ s₂ →
      (∀ op ∈ γ, isEnqOp op = false) →
      (∀ op ∈ γ, isQueueFailOp op = false) →
      (queueSpec V).lts.MTr (p ++ s₁) γ (p ++ s₂) := by
  intro s₁ s₂ γ hm
  induction hm with
  | refl => intro _ _; exact .refl
  | @stepL u op s' rest s_end htr _ ih =>
    intro hno_enq hno_fail
    have hop_enq : isEnqOp op = false := hno_enq op List.mem_cons_self
    have hop_fail : isQueueFailOp op = false := hno_fail op List.mem_cons_self
    have hrest := ih (fun x hx ↦ hno_enq x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hno_fail x (List.mem_cons_of_mem _ hx))
    dsimp only [queueSpec] at htr
    rcases op with ⟨mth, arg, ret⟩
    cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
    · simp [isEnqOp] at hop_enq
    · simp [isQueueFailOp] at hop_fail
    · rename_i v
      subst htr
      have hstep : (queueSpec V).lts.Tr (p ++ (s' ++ [v])) ⟨.deq, none, .val v⟩ (p ++ s') := by
        simp [queueSpec, List.append_assoc]
      exact .stepL hstep hrest
    · simp [isQueueFailOp] at hop_fail
    · rename_i v
      rcases htr with ⟨rfl, s'', rfl⟩
      have hstep : (queueSpec V).lts.Tr (p ++ (s'' ++ [v])) ⟨.peek, none, .val v⟩
          (p ++ (s'' ++ [v])) :=
        ⟨rfl, p ++ s'', (List.append_assoc _ _ _).symm⟩
      exact .stepL hstep hrest

/-- Dropping a single back element `u` from `(u :: s₀) →^γ (w :: t)` along an enqueue-free word `γ`
when `t ≠ []` forces `u = w` and `s₀ →^γ t`. -/
theorem queue_mtr_drop_left_of_no_enq {u w : V} {t : List V} (ht : t ≠ []) :
    ∀ {γ : List (QueueAlpha V)} {s₀ : List V},
      (queueSpec V).lts.MTr (u :: s₀) γ (w :: t) →
      (∀ op ∈ γ, isEnqOp op = false) →
      u = w ∧ (queueSpec V).lts.MTr s₀ γ t := by
  intro γ
  induction γ with
  | nil =>
    intro s₀ hm _
    have heq := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm
    simp only [List.cons.injEq] at heq
    exact ⟨heq.1, heq.2 ▸ .refl⟩
  | cons op γ' ih =>
    intro s₀ hm hno_enq
    have hop_enq : isEnqOp op = false := hno_enq op List.mem_cons_self
    have hrest_enq : ∀ x ∈ γ', isEnqOp x = false :=
      fun x hx ↦ hno_enq x (List.mem_cons_of_mem _ hx)
    cases hm with
    | @stepL _ _ s₁ _ _ htr hm_rest =>
      have hlen_rest := queue_mtr_length_le_of_no_enq hm_rest hrest_enq
      have ht_pos : 1 ≤ t.length := List.length_pos_iff_ne_nil.mpr ht
      have hs₁_ge2 : 2 ≤ s₁.length := by simp only [List.length_cons] at hlen_rest; omega
      dsimp only [queueSpec] at htr
      rcases op with ⟨mth, arg, ret⟩
      cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
      · simp [isEnqOp] at hop_enq
      · simp at htr
      · rename_i x
        rcases s₀.eq_nil_or_concat with rfl | ⟨init₀, last₀, hconcat⟩
        · exfalso
          have hlen := congrArg List.length htr
          simp only [List.length_singleton, List.length_append] at hlen
          omega
        · rw [List.concat_eq_append] at hconcat
          have heq : (u :: init₀) ++ [last₀] = s₁ ++ [x] := by simpa [hconcat] using htr
          have hlast : last₀ = x :=
            List.singleton_injective (List.append_inj_right' heq rfl)
          have hs₁ : u :: init₀ = s₁ := List.append_inj_left' heq rfl
          rw [hlast] at hconcat
          rw [← hs₁] at hm_rest
          obtain ⟨huw, hm_init⟩ := ih hm_rest hrest_enq
          have hstep₀ : (queueSpec V).lts.Tr s₀ (mkDeq x) init₀ := hconcat
          exact ⟨huw, .stepL hstep₀ hm_init⟩
      · simp at htr
      · rename_i x
        rcases htr with ⟨rfl, s'', hs''⟩
        rcases s₀.eq_nil_or_concat with rfl | ⟨init₀, last₀, hconcat⟩
        · simp at hs₁_ge2
        · rw [List.concat_eq_append] at hconcat
          have heq : (u :: init₀) ++ [last₀] = s'' ++ [x] := by simpa [hconcat] using hs''
          have hlast : last₀ = x :=
            List.singleton_injective (List.append_inj_right' heq rfl)
          rw [hlast] at hconcat
          obtain ⟨huw, hm_s₀⟩ := ih hm_rest hrest_enq
          have hstep₀ : (queueSpec V).lts.Tr s₀ (mkQPeek x) s₀ := ⟨rfl, init₀, hconcat⟩
          exact ⟨huw, .stepL hstep₀ hm_s₀⟩

/-- **Surviving-enqueue invariant $\mathsf{Survives}_{v_\bot}(\alpha, \beta)$**
(`app_queue_rewrite.tex:32-58`, with the explicit index-`0` leading-fail condition used at
`app_queue_rewrite.tex:218-220`). -/
@[expose]
def QueueSurvives (v_bot : Option V) (α β : List (QueueAlpha V)) : Prop :=
  ∃ s_α s_end : List V,
    (queueSpec V).lts.MTr [] α s_α ∧
    (queueSpec V).lts.MTr s_α β s_end ∧
    (queueSpec V).lts.MTr s_α (nonEnq β) (optToList v_bot) ∧
    s_end = (enqVals β).reverse ++ optToList v_bot ∧
    ∀ x rest, β = x :: rest → ∀ y ∈ rest, isQueueFailOp y = false

/-- Every `(α, β)` satisfying `QueueSurvives v_bot α β` yields a legal sequential queue trace
`α ++ β ∈ (queueSpec V).seqSpec`. -/
theorem QueueSurvives.mem_seqSpec {v_bot : Option V} {α β : List (QueueAlpha V)}
    (h : QueueSurvives v_bot α β) :
    α ++ β ∈ (queueSpec V).seqSpec := by
  obtain ⟨s_α, s_end, hm₁, hm₂, _, _, _⟩ := h
  exact ⟨s_end, hm₁.comp (queueSpec V).lts hm₂⟩

/-- When `v_bot = some w`, `QueueSurvives (some w) α β` implies that `β` contains no failed
operations at all (`s_α ≠ []` at the start of `β`, and the tail of `β` is fail-free). -/
theorem QueueSurvives.no_fail_of_some {w : V} {α β : List (QueueAlpha V)}
    (h : QueueSurvives (some w) α β) :
    ∀ y ∈ β, isQueueFailOp y = false := by
  obtain ⟨s_α, s_end, _, hm_β, hm_non, _, htail⟩ := h
  have hno_enq : ∀ op ∈ nonEnq β, isEnqOp op = false := by
    intro op hop
    simp only [nonEnq, List.mem_filter, Bool.not_eq_true'] at hop
    exact hop.2
  have hlen_ge1 : 1 ≤ s_α.length :=
    queue_mtr_length_le_of_no_enq hm_non hno_enq
  rcases β with _ | ⟨x, rest⟩
  · intro y hy; cases hy
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy_rest
    · cases hm_β with
      | @stepL _ _ s₁ _ _ htr _ =>
        dsimp only [queueSpec] at htr
        rcases y with ⟨mth, arg, ret⟩
        cases mth <;> cases arg <;> cases ret <;> try exact False.elim htr
        · rfl
        · exfalso; rw [htr.1] at hlen_ge1; simp at hlen_ge1
        · rfl
        · exfalso; rw [htr.1] at hlen_ge1; simp at hlen_ge1
        · rfl
    · exact htail x rest rfl y hy_rest

/-- Helper preserving the index-`0` leading-fail property when appending a non-fail operation `op`
(`isQueueFailOp op = false`) to `β`. -/
private theorem tail_no_fail_snoc {β : List (QueueAlpha V)} {op : QueueAlpha V}
    (htail : ∀ x rest, β = x :: rest → ∀ y ∈ rest, isQueueFailOp y = false)
    (hop : isQueueFailOp op = false) :
    ∀ x rest, β ++ [op] = x :: rest → ∀ y ∈ rest, isQueueFailOp y = false := by
  intro x rest h y hy
  rcases β with _ | ⟨b₀, bs⟩
  · simp only [List.nil_append, List.cons.injEq] at h
    rw [← h.2] at hy
    cases hy
  · simp only [List.cons_append, List.cons.injEq] at h
    rw [← h.2] at hy
    rcases List.mem_append.mp hy with hy_bs | hy_end
    · exact htail b₀ bs rfl y hy_bs
    · simp only [List.mem_singleton] at hy_end
      rw [hy_end]
      exact hop

/-- **Lemma C.1 (Queue rewrite invariant)** (`app_queue_rewrite.tex:61-68`):
for every `v_bot : Option V` and `α, β : List (QueueAlpha V)`,
`QueueRewrite v_bot α β ↔ QueueSurvives v_bot α β`. -/
theorem lem_C_1_queue_rewrite_invariant {v_bot : Option V} {α β : List (QueueAlpha V)} :
    QueueRewrite v_bot α β ↔ QueueSurvives v_bot α β := by
  constructor
  · intro hr
    induction hr with
    | base =>
      exact ⟨[], [], .refl, .refl, .refl, rfl, fun _ _ h ↦ by simp at h⟩
    | peek_fail _ ih =>
      obtain ⟨s_α, _, hm_α, _, hm_non, _, _⟩ := ih
      have hs_α : s_α = [] := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_non
      rw [hs_α] at hm_α
      have hstep : (queueSpec V).lts.MTr [] [mkQPeekFail] [] := .stepL ⟨rfl, rfl⟩ .refl
      refine ⟨[], [], hm_α, hstep, hstep, rfl, fun _ rest h y hy ↦ ?_⟩
      simp only [List.cons.injEq] at h
      rw [← h.2] at hy; cases hy
    | deq_fail _ ih =>
      obtain ⟨s_α, _, hm_α, _, hm_non, _, _⟩ := ih
      have hs_α : s_α = [] := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_non
      rw [hs_α] at hm_α
      have hstep : (queueSpec V).lts.MTr [] [mkDeqFail] [] := .stepL ⟨rfl, rfl⟩ .refl
      refine ⟨[], [], hm_α, hstep, hstep, rfl, fun _ rest h y hy ↦ ?_⟩
      simp only [List.cons.injEq] at h
      rw [← h.2] at hy; cases hy
    | @peek_front v α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hstep_end : (queueSpec V).lts.MTr s_end [mkQPeek v] s_end :=
        .stepL ⟨rfl, (enqVals β).reverse, hs_end⟩ .refl
      have hstep_v : (queueSpec V).lts.MTr [v] [mkQPeek v] [v] :=
        .stepL ⟨rfl, [], rfl⟩ .refl
      have hnon_eq : nonEnq (β ++ [mkQPeek v]) = nonEnq β ++ [mkQPeek v] := by
        simp [nonEnq, isEnqOp, mkQPeek]
      have henq_eq : enqVals (β ++ [mkQPeek v]) = enqVals β := by simp [enqVals, mkQPeek]
      refine ⟨s_α, s_end, hm_α, hm_β.comp (queueSpec V).lts hstep_end, ?_, ?_,
        tail_no_fail_snoc htail rfl⟩
      · rw [hnon_eq]
        exact hm_non.comp (queueSpec V).lts hstep_v
      · rw [henq_eq]
        exact hs_end
    | @deq_front v α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hstep_end : (queueSpec V).lts.MTr s_end [mkDeq v] (enqVals β).reverse :=
        .stepL hs_end .refl
      have htr_v : (queueSpec V).lts.Tr [v] (mkDeq v) [] := rfl
      have hstep_v : (queueSpec V).lts.MTr [v] [mkDeq v] [] :=
        .stepL htr_v .refl
      have hnon_eq : nonEnq (β ++ [mkDeq v]) = nonEnq β ++ [mkDeq v] := by
        simp [nonEnq, isEnqOp, mkDeq]
      have henq_eq : enqVals (β ++ [mkDeq v]) = enqVals β := by simp [enqVals, mkDeq]
      refine ⟨s_α, (enqVals β).reverse, hm_α, hm_β.comp (queueSpec V).lts hstep_end, ?_, ?_,
        tail_no_fail_snoc htail rfl⟩
      · rw [hnon_eq]
        exact hm_non.comp (queueSpec V).lts hstep_v
      · simp [henq_eq, optToList]
    | @enq_defer v_bot v α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hstep_end : (queueSpec V).lts.MTr s_end [mkEnq v] (v :: s_end) :=
        .stepL rfl .refl
      have hnon_eq : nonEnq (β ++ [mkEnq v]) = nonEnq β := by simp [nonEnq, isEnqOp, mkEnq]
      have henq_eq : enqVals (β ++ [mkEnq v]) = enqVals β ++ [v] := by simp [enqVals, mkEnq]
      refine ⟨s_α, v :: s_end, hm_α, hm_β.comp (queueSpec V).lts hstep_end, ?_, ?_,
        tail_no_fail_snoc htail rfl⟩
      · rwa [hnon_eq]
      · rw [henq_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, hs_end,
          List.cons_append]
    | @enq_reg v α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      cases hm_β with
      | @stepL _ _ s₁ _ _ htr hm_β_rest =>
        have hs₁ : s₁ = v :: s_α := htr
        rw [hs₁] at hm_β_rest
        have hnon_cons : nonEnq (mkEnq v :: β) = nonEnq β := by simp [nonEnq, isEnqOp, mkEnq]
        rw [hnon_cons] at hm_non
        have hβ_no_fail : ∀ y ∈ β, isQueueFailOp y = false := htail (mkEnq v) β rfl
        have hnon_no_enq : ∀ y ∈ nonEnq β, isEnqOp y = false := by
          intro y hy; simp only [nonEnq, List.mem_filter, Bool.not_eq_true'] at hy; exact hy.2
        have hnon_no_fail : ∀ y ∈ nonEnq β, isQueueFailOp y = false := by
          intro y hy; exact hβ_no_fail y (List.mem_of_mem_filter hy)
        have hm_non_v := queue_mtr_prepend_of_no_enq_no_fail [v] hm_non hnon_no_enq hnon_no_fail
        simp only [List.singleton_append, optToList, List.append_nil] at hm_non_v
        have hm_α' : (queueSpec V).lts.MTr [] (α ++ [mkEnq v]) (v :: s_α) :=
          hm_α.comp (queueSpec V).lts (.stepL rfl .refl)
        refine ⟨v :: s_α, s_end, hm_α', hm_β_rest, hm_non_v, ?_, ?_⟩
        · simpa [enqVals, mkEnq, optToList] using hs_end
        · intro x rest h y hy
          exact hβ_no_fail y (h ▸ List.mem_cons_of_mem _ hy)
    | @peek_skip_val v_bot u α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hnon_cons : nonEnq (mkQPeek u :: β) = mkQPeek u :: nonEnq β := by simp
      rw [hnon_cons] at hm_non
      cases hm_β with
      | @stepL _ _ s₁ _ _ htr₁ hm_β_rest =>
        cases hm_non with
        | @stepL _ _ s₂ _ _ htr₂ hm_non_rest =>
          rw [(instDeterministicQueueSpec V).deterministic _ _ _ _ htr₂ htr₁] at hm_non_rest
          exact ⟨s₁, s_end, hm_α.comp (queueSpec V).lts (.stepL htr₁ .refl), hm_β_rest,
            hm_non_rest, by simpa using hs_end,
            fun _ _ h y hy ↦ htail (mkQPeek u) β rfl y (h ▸ List.mem_cons_of_mem _ hy)⟩
    | @peek_skip_fail v_bot α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hnon_cons : nonEnq (mkQPeekFail :: β) = mkQPeekFail :: nonEnq β := by simp
      rw [hnon_cons] at hm_non
      cases hm_β with
      | @stepL _ _ s₁ _ _ htr₁ hm_β_rest =>
        cases hm_non with
        | @stepL _ _ s₂ _ _ htr₂ hm_non_rest =>
          rw [(instDeterministicQueueSpec V).deterministic _ _ _ _ htr₂ htr₁] at hm_non_rest
          exact ⟨s₁, s_end, hm_α.comp (queueSpec V).lts (.stepL htr₁ .refl), hm_β_rest,
            hm_non_rest, by simpa using hs_end,
            fun _ _ h y hy ↦ htail mkQPeekFail β rfl y (h ▸ List.mem_cons_of_mem _ hy)⟩
    | @deq_skip_val v_bot u α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hnon_cons : nonEnq (mkDeq u :: β) = mkDeq u :: nonEnq β := by simp
      rw [hnon_cons] at hm_non
      cases hm_β with
      | @stepL _ _ s₁ _ _ htr₁ hm_β_rest =>
        cases hm_non with
        | @stepL _ _ s₂ _ _ htr₂ hm_non_rest =>
          rw [(instDeterministicQueueSpec V).deterministic _ _ _ _ htr₂ htr₁] at hm_non_rest
          exact ⟨s₁, s_end, hm_α.comp (queueSpec V).lts (.stepL htr₁ .refl), hm_β_rest,
            hm_non_rest, by simpa using hs_end,
            fun _ _ h y hy ↦ htail (mkDeq u) β rfl y (h ▸ List.mem_cons_of_mem _ hy)⟩
    | @deq_skip_fail v_bot α β _ ih =>
      obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := ih
      have hnon_cons : nonEnq (mkDeqFail :: β) = mkDeqFail :: nonEnq β := by simp
      rw [hnon_cons] at hm_non
      cases hm_β with
      | @stepL _ _ s₁ _ _ htr₁ hm_β_rest =>
        cases hm_non with
        | @stepL _ _ s₂ _ _ htr₂ hm_non_rest =>
          rw [(instDeterministicQueueSpec V).deterministic _ _ _ _ htr₂ htr₁] at hm_non_rest
          exact ⟨s₁, s_end, hm_α.comp (queueSpec V).lts (.stepL htr₁ .refl), hm_β_rest,
            hm_non_rest, by simpa using hs_end,
            fun _ _ h y hy ↦ htail mkDeqFail β rfl y (h ▸ List.mem_cons_of_mem _ hy)⟩
  · -- Backward direction by strong induction on `3 * α.length + 2 * β.length`.
    have hback : ∀ (M : ℕ) {v_bot : Option V} {α β : List (QueueAlpha V)},
        3 * α.length + 2 * β.length = M →
        QueueSurvives v_bot α β →
        QueueRewrite v_bot α β := by
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ih =>
        intro v_bot α β hM hsurv
        obtain ⟨s_α, s_end, hm_α, hm_β, hm_non, hs_end, htail⟩ := hsurv
        rcases β.eq_nil_or_concat with rfl | ⟨β', o_β, hβ_concat⟩
        · -- `β = []`
          rcases α.eq_nil_or_concat with rfl | ⟨α', o_α, hα_concat⟩
          · -- `α = [], β = []`
            have hs_α : [] = s_α := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_α
            rw [← hs_α] at hm_non
            have hopt : [] = optToList v_bot := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_non
            cases v_bot with
            | none => exact .base
            | some v => simp [optToList] at hopt
          · -- `α = α' ++ [o_α], β = []`
            rw [List.concat_eq_append] at hα_concat
            subst hα_concat
            have hopt : s_α = optToList v_bot := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_non
            obtain ⟨s₀, hm_α', hm_last⟩ := hm_α.split
            cases hm_last with
            | @stepL _ _ s₁ _ _ htr_α hm_nil_α =>
              have hs₁ : s₁ = s_α := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_nil_α
              rw [hs₁] at htr_α
              have hmeas : 3 * α'.length + 2 * [o_α].length < M := by
                rw [← hM]; simp only [List.length_append, List.length_singleton]; omega
              have hsingle_tail : ∀ (op : QueueAlpha V) (x : QueueAlpha V)
                  (rest : List (QueueAlpha V)),
                  [op] = x :: rest → ∀ y ∈ rest, isQueueFailOp y = false := by
                intro _ _ rest h y hy
                simp only [List.cons.injEq] at h
                rw [← h.2] at hy; cases hy
              rcases isQueueAlpha_of_tr htr_α with
                ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
              · -- `o_α = mkEnq v`
                have hv_s₀ : v :: s₀ = optToList v_bot := htr_α.symm.trans hopt
                cases v_bot with
                | none => simp [optToList] at hv_s₀
                | some w =>
                  simp only [optToList, List.cons.injEq] at hv_s₀
                  rcases hv_s₀ with ⟨rfl, hs₀_nil⟩
                  rw [hs₀_nil] at hm_α'
                  have hsurv' : QueueSurvives none α' [mkEnq v] :=
                    ⟨[], [v], hm_α', .stepL rfl .refl, .refl, rfl, hsingle_tail (mkEnq v)⟩
                  exact .enq_reg (ih _ hmeas rfl hsurv')
              · -- `o_α = mkDeq u`
                have hsurv' : QueueSurvives v_bot α' [mkDeq u] := by
                  refine ⟨s₀, s_α, hm_α', .stepL htr_α .refl, ?_, ?_, hsingle_tail (mkDeq u)⟩
                  · simp only [nonEnq, List.filter_cons, isEnqOp, mkDeq, Bool.not_false, ↓reduceIte,
                      List.filter_nil, ← hopt]
                    exact .stepL htr_α .refl
                  · simp [enqVals, mkDeq, hopt]
                exact .deq_skip_val (ih _ hmeas rfl hsurv')
              · -- `o_α = mkQPeek u`
                have hsurv' : QueueSurvives v_bot α' [mkQPeek u] := by
                  refine ⟨s₀, s_α, hm_α', .stepL htr_α .refl, ?_, ?_, hsingle_tail (mkQPeek u)⟩
                  · simp only [nonEnq, List.filter_cons, isEnqOp, mkQPeek, Bool.not_false,
                      ↓reduceIte, List.filter_nil, ← hopt]
                    exact .stepL htr_α .refl
                  · simp [enqVals, mkQPeek, hopt]
                exact .peek_skip_val (ih _ hmeas rfl hsurv')
              · -- `o_α = mkDeqFail`
                have hsurv' : QueueSurvives v_bot α' [mkDeqFail] := by
                  refine ⟨s₀, s_α, hm_α', .stepL htr_α .refl, ?_, ?_, hsingle_tail mkDeqFail⟩
                  · simp only [nonEnq, List.filter_cons, isEnqOp, mkDeqFail, Bool.not_false,
                      ↓reduceIte, List.filter_nil, ← hopt]
                    exact .stepL htr_α .refl
                  · simp [enqVals, mkDeqFail, hopt]
                exact .deq_skip_fail (ih _ hmeas rfl hsurv')
              · -- `o_α = mkQPeekFail`
                have hsurv' : QueueSurvives v_bot α' [mkQPeekFail] := by
                  refine ⟨s₀, s_α, hm_α', .stepL htr_α .refl, ?_, ?_, hsingle_tail mkQPeekFail⟩
                  · simp only [nonEnq, List.filter_cons, isEnqOp, mkQPeekFail, Bool.not_false,
                      ↓reduceIte, List.filter_nil, ← hopt]
                    exact .stepL htr_α .refl
                  · simp [enqVals, mkQPeekFail, hopt]
                exact .peek_skip_fail (ih _ hmeas rfl hsurv')
        · -- `β = β' ++ [o_β]`
          rw [List.concat_eq_append] at hβ_concat
          subst hβ_concat
          obtain ⟨s_mid, hm_β', hm_last_β⟩ := hm_β.split
          cases hm_last_β with
          | @stepL _ _ s_last _ _ htr_β hm_nil_β =>
            have hslast : s_last = s_end := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_nil_β
            rw [hslast] at htr_β
            have htail_β' : ∀ x rest, β' = x :: rest → ∀ y ∈ rest, isQueueFailOp y = false := by
              intro x rest h y hy
              exact htail x (rest ++ [o_β]) (by simp [h]) y (List.mem_append_left _ hy)
            have hmeas_β' : 3 * α.length + 2 * β'.length < M := by
              rw [← hM]; simp only [List.length_append, List.length_singleton]; omega
            rcases isQueueAlpha_of_tr htr_β with
              ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl
            · -- `o_β = mkEnq v`
              have hs_end_eq : s_end = v :: s_mid := htr_β
              have henq_eq : (enqVals (β' ++ [mkEnq v])).reverse ++ optToList v_bot =
                  v :: ((enqVals β').reverse ++ optToList v_bot) := by
                simp [enqVals, mkEnq]
              have hs_mid_eq : s_mid = (enqVals β').reverse ++ optToList v_bot := by
                have := hs_end_eq.symm.trans (hs_end.trans henq_eq)
                exact (List.cons.inj this).2
              have hnon_eq : nonEnq (β' ++ [mkEnq v]) = nonEnq β' := by
                simp [nonEnq, isEnqOp, mkEnq]
              rw [hnon_eq] at hm_non
              have hsurv' : QueueSurvives v_bot α β' :=
                ⟨s_α, s_mid, hm_α, hm_β', hm_non, hs_mid_eq, htail_β'⟩
              exact .enq_defer (ih _ hmeas_β' rfl hsurv')
            · -- `o_β = mkDeq v`
              have hnon_eq : nonEnq (β' ++ [mkDeq v]) = nonEnq β' ++ [mkDeq v] := by
                simp [nonEnq, isEnqOp, mkDeq]
              rw [hnon_eq] at hm_non
              obtain ⟨s_rem, hm_non', hm_rem⟩ := hm_non.split
              cases hm_rem with
              | @stepL _ _ s_opt _ _ htr_rem hm_nil_rem =>
                have hsopt : s_opt = optToList v_bot :=
                  Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_nil_rem
                rw [hsopt] at htr_rem
                have hs_rem_eq : s_rem = optToList v_bot ++ [v] := htr_rem
                cases v_bot with
                | none =>
                  simp only [optToList, List.nil_append] at hs_rem_eq hs_end
                  rw [hs_rem_eq] at hm_non'
                  have henq_eq : enqVals (β' ++ [mkDeq v]) = enqVals β' := by simp [enqVals, mkDeq]
                  rw [henq_eq, List.append_nil] at hs_end
                  have hs_mid_eq : s_mid = (enqVals β').reverse ++ optToList (some v) := by
                    rw [htr_β, hs_end]; rfl
                  have hsurv' : QueueSurvives (some v) α β' :=
                    ⟨s_α, s_mid, hm_α, hm_β', hm_non', hs_mid_eq, htail_β'⟩
                  exact .deq_front (ih _ hmeas_β' rfl hsurv')
                | some w =>
                  simp only [optToList, List.singleton_append] at hs_rem_eq
                  rw [hs_rem_eq] at hm_non'
                  have hnon_no_enq : ∀ op ∈ nonEnq β', isEnqOp op = false := by
                    intro op hop
                    simp only [nonEnq, List.mem_filter, Bool.not_eq_true'] at hop
                    exact hop.2
                  have hs_α_ge2 : 2 ≤ s_α.length :=
                    queue_mtr_length_le_of_no_enq hm_non' hnon_no_enq
                  have hβ_no_fail : ∀ y ∈ β' ++ [mkDeq v], isQueueFailOp y = false :=
                    QueueSurvives.no_fail_of_some
                      ⟨s_α, s_end, hm_α, hm_β, (hnon_eq.symm ▸ hm_non), hs_end, htail⟩
                  rcases α.eq_nil_or_concat with rfl | ⟨α', o_α, hα_concat⟩
                  · have hs_α_nil := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_α
                    rw [← hs_α_nil] at hs_α_ge2; simp at hs_α_ge2
                  · rw [List.concat_eq_append] at hα_concat
                    subst hα_concat
                    have hmeas_shift :
                        3 * α'.length + 2 * (o_α :: (β' ++ [mkDeq v])).length < M := by
                      rw [← hM]
                      simp only [List.length_append, List.length_cons]
                      omega
                    obtain ⟨s₀, hm_α', hm_last_α⟩ := hm_α.split
                    cases hm_last_α with
                    | @stepL _ _ s₁ _ _ htr_α hm_nil_α =>
                      have hs₁ : s₁ = s_α := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_nil_α
                      rw [hs₁] at htr_α
                      rcases isQueueAlpha_of_tr htr_α with
                        ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
                      · -- `o_α = mkEnq u`
                        have hs_α_eq : s_α = u :: s₀ := htr_α
                        rw [hs_α_eq] at hm_non' hm_β
                        obtain ⟨rfl, hm_s₀_v⟩ :=
                          queue_mtr_drop_left_of_no_enq (by simp : [v] ≠ []) hm_non' hnon_no_enq
                        have hm_s₀_nil :
                            (queueSpec V).lts.MTr s₀ (nonEnq (mkEnq u :: (β' ++ [mkDeq v]))) []
                              := by
                          have h1 : nonEnq (mkEnq u :: (β' ++ [mkDeq v])) =
                              nonEnq β' ++ [mkDeq v] := by
                            simp [nonEnq, isEnqOp, mkEnq, mkDeq]
                          have htr_v : (queueSpec V).lts.Tr [v] (mkDeq v) [] := rfl
                          rw [h1]
                          exact hm_s₀_v.comp (queueSpec V).lts (.stepL htr_v .refl)
                        have hm_s₀_β :
                            (queueSpec V).lts.MTr s₀ (mkEnq u :: (β' ++ [mkDeq v])) s_end :=
                          .stepL rfl hm_β
                        have hs_end_none :
                            s_end = (enqVals (mkEnq u :: (β' ++ [mkDeq v]))).reverse ++
                              optToList none := by
                          simpa [enqVals, mkEnq, optToList] using hs_end
                        have htail_cons : ∀ x rest,
                            mkEnq u :: (β' ++ [mkDeq v]) = x :: rest →
                            ∀ y ∈ rest, isQueueFailOp y = false := by
                          intro _ rest h y hy
                          simp only [List.cons.injEq] at h
                          exact hβ_no_fail y (h.2 ▸ hy)
                        have hsurv' : QueueSurvives none α' (mkEnq u :: (β' ++ [mkDeq v])) :=
                          ⟨s₀, s_end, hm_α', hm_s₀_β, hm_s₀_nil, hs_end_none, htail_cons⟩
                        exact .enq_reg (ih _ hmeas_shift rfl hsurv')
                      · -- `o_α = mkDeq u`
                        have hsurv' : QueueSurvives (some w) α' (mkDeq u :: (β' ++ [mkDeq v])) := by
                          refine ⟨s₀, s_end, hm_α', .stepL htr_α hm_β, ?_, ?_, ?_⟩
                          · have h1 : nonEnq (mkDeq u :: (β' ++ [mkDeq v])) =
                                mkDeq u :: (nonEnq β' ++ [mkDeq v]) := by
                              simp [nonEnq, isEnqOp, mkDeq]
                            rw [h1]
                            exact .stepL htr_α hm_non
                          · simpa [enqVals, mkDeq] using hs_end
                          · intro _ rest h y hy
                            simp only [List.cons.injEq] at h
                            exact hβ_no_fail y (h.2 ▸ hy)
                        exact .deq_skip_val (ih _ hmeas_shift rfl hsurv')
                      · -- `o_α = mkQPeek u`
                        have hsurv' :
                            QueueSurvives (some w) α' (mkQPeek u :: (β' ++ [mkDeq v])) := by
                          refine ⟨s₀, s_end, hm_α', .stepL htr_α hm_β, ?_, ?_, ?_⟩
                          · have h1 : nonEnq (mkQPeek u :: (β' ++ [mkDeq v])) =
                                mkQPeek u :: (nonEnq β' ++ [mkDeq v]) := by
                              simp [nonEnq, isEnqOp, mkQPeek, mkDeq]
                            rw [h1]
                            exact .stepL htr_α hm_non
                          · simpa [enqVals, mkQPeek] using hs_end
                          · intro _ rest h y hy
                            simp only [List.cons.injEq] at h
                            exact hβ_no_fail y (h.2 ▸ hy)
                        exact .peek_skip_val (ih _ hmeas_shift rfl hsurv')
                      · rw [htr_α.2] at hs_α_ge2; simp at hs_α_ge2
                      · rw [htr_α.2] at hs_α_ge2; simp at hs_α_ge2
            · -- `o_β = mkQPeek v`
              have hnon_eq : nonEnq (β' ++ [mkQPeek v]) = nonEnq β' ++ [mkQPeek v] := by
                simp [nonEnq, isEnqOp, mkQPeek]
              rw [hnon_eq] at hm_non
              obtain ⟨s_rem, hm_non', hm_rem⟩ := hm_non.split
              cases hm_rem with
              | @stepL _ _ s_opt _ _ htr_rem hm_nil_rem =>
                have hsopt : s_opt = optToList v_bot :=
                  Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_nil_rem
                rw [hsopt] at htr_rem
                rcases htr_rem with ⟨hs_opt_eq, s'', hs''⟩
                cases v_bot with
                | none =>
                  simp only [optToList] at hs_opt_eq
                  rw [← hs_opt_eq] at hs''
                  have := congrArg List.length hs''; simp at this
                | some w =>
                  simp only [optToList] at hs_opt_eq
                  rw [← hs_opt_eq] at hs''
                  have hlen := congrArg List.length hs''
                  simp only [List.length_singleton, List.length_append] at hlen
                  have hs''_nil : s'' = [] := List.eq_nil_of_length_eq_zero (by omega)
                  rw [hs''_nil, List.nil_append] at hs''
                  have hww : w = v := List.singleton_inj.mp hs''
                  subst hww
                  rw [← hs_opt_eq] at hm_non'
                  have hs_mid_eq : s_mid = (enqVals β').reverse ++ optToList (some w) := by
                    rw [← htr_β.1, hs_end]
                    simp [enqVals, mkQPeek]
                  have hsurv' : QueueSurvives (some w) α β' :=
                    ⟨s_α, s_mid, hm_α, hm_β', hm_non', hs_mid_eq, htail_β'⟩
                  exact .peek_front (ih _ hmeas_β' rfl hsurv')
            · -- `o_β = mkDeqFail`
              rcases β' with _ | ⟨b₀, bs⟩
              · rcases htr_β with ⟨hs_mid_nil, hs_end_nil⟩
                have hs_α_eq : s_α = s_mid := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_β'
                rw [hs_mid_nil] at hs_α_eq
                rw [hs_α_eq] at hm_α
                rw [hs_end_nil] at hs_end
                simp only [List.nil_append, enqVals, mkDeqFail, List.filterMap_cons,
                  List.filterMap_nil, List.reverse_nil] at hs_end
                cases v_bot with
                | some w => simp [optToList] at hs_end
                | none =>
                  have hsurv' : QueueSurvives none α [] :=
                    ⟨[], [], hm_α, .refl, .refl, rfl, fun _ _ h ↦ by simp at h⟩
                  exact .deq_fail (ih _ hmeas_β' rfl hsurv')
              · exfalso
                have hf := htail b₀ (bs ++ [mkDeqFail]) rfl mkDeqFail (by simp)
                simp [isQueueFailOp, mkDeqFail] at hf
            · -- `o_β = mkQPeekFail`
              rcases β' with _ | ⟨b₀, bs⟩
              · rcases htr_β with ⟨hs_mid_nil, hs_end_nil⟩
                have hs_α_eq : s_α = s_mid := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_β'
                rw [hs_mid_nil] at hs_α_eq
                rw [hs_α_eq] at hm_α
                rw [hs_end_nil] at hs_end
                simp only [List.nil_append, enqVals, mkQPeekFail, List.filterMap_cons,
                  List.filterMap_nil, List.reverse_nil] at hs_end
                cases v_bot with
                | some w => simp [optToList] at hs_end
                | none =>
                  have hsurv' : QueueSurvives none α [] :=
                    ⟨[], [], hm_α, .refl, .refl, rfl, fun _ _ h ↦ by simp at h⟩
                  exact .peek_fail (ih _ hmeas_β' rfl hsurv')
              · exfalso
                have hf := htail b₀ (bs ++ [mkQPeekFail]) rfl mkQPeekFail (by simp)
                simp [isQueueFailOp, mkQPeekFail] at hf
    exact hback (3 * α.length + 2 * β.length) rfl

/-- Public boundary witness for `app_queue_rewrite.tex:42-43, 218-220`: two consecutive failed
operations `[peek()_fail, peek()_fail]` in `β` are legal on an empty queue and have no successful
operations, yet `([], [peek()_fail, peek()_fail]) ∉ QueueRewrite none` because `QueueRewrite`
permits at most a single leading failed operation at index `0` of `β` before shifting into `α`. -/
theorem not_queueRewrite_double_fail_suffix :
    ([] ++ [mkQPeekFail, mkQPeekFail] : List (QueueAlpha ℕ)) ∈ (queueSpec ℕ).seqSpec ∧
    ¬ QueueRewrite none ([] : List (QueueAlpha ℕ)) [mkQPeekFail, mkQPeekFail] := by
  refine ⟨⟨[], .stepL ⟨rfl, rfl⟩ (.stepL ⟨rfl, rfl⟩ .refl)⟩, fun hr ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, htail⟩ := lem_C_1_queue_rewrite_invariant.mp hr
  have h := htail mkQPeekFail [mkQPeekFail] rfl mkQPeekFail List.mem_cons_self
  simp [isQueueFailOp, mkQPeekFail] at h

/-- Public witness for Case 5 of `app_queue_rewrite.tex:231-236`: when `β = β' ++ [mkDeq v]`,
`v_bot` need not be `none` (`⊥`) because `enq_reg` can shift a subsequent surviving enqueue into `α`
after `deq_front` (`([mkEnq 1, mkEnq 2], [mkDeq 1]) ∈ QueueRewrite (some 2)`). -/
theorem queueRewrite_some_of_deq_last :
    QueueRewrite (some (2 : ℕ)) [mkEnq 1, mkEnq 2] [mkDeq 1] :=
  .enq_reg (.deq_front (.enq_defer (v := 2) (.enq_reg (.enq_defer (v := 1) .base))))

/-- Shifting any prefix `γ` of valid non-enqueue operations from the suffix to the prefix preserves
`QueueRewrite v_bot`. -/
private theorem queueRewrite_shift_nonEnq :
    ∀ (γ : List (QueueAlpha V)) {v_bot : Option V} {α β : List (QueueAlpha V)},
      (∀ op ∈ γ, IsQueueAlpha op ∧ isEnqOp op = false) →
      QueueRewrite v_bot α (γ ++ β) →
      QueueRewrite v_bot (α ++ γ) β := by
  intro γ
  induction γ with
  | nil =>
    intro _ α β _ hr
    simpa using hr
  | cons op rest ih =>
    intro v_bot α β hγ hr
    obtain ⟨hop_q, hop_no_enq⟩ := hγ op List.mem_cons_self
    have hrest : ∀ x ∈ rest, IsQueueAlpha x ∧ isEnqOp x = false :=
      fun x hx ↦ hγ x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append] at hr
    have hr1 : QueueRewrite v_bot (α ++ [op]) (rest ++ β) := by
      rcases hop_q with ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
      · simp [isEnqOp, mkEnq] at hop_no_enq
      · exact .deq_skip_val hr
      · exact .peek_skip_val hr
      · exact .deq_skip_fail hr
      · exact .peek_skip_fail hr
    have hr2 := ih hrest hr1
    rwa [List.append_assoc, List.singleton_append] at hr2

/-- Explicit state-indexed completeness of `QueueRewrite` for every `[] →^τ s_end`:
- when `s_end = []`, `QueueRewrite none τ []`;
- when `s_end = s_newer ++ [v]`, `τ = α ++ β` with `QueueRewrite (some v) α β`,
  `enqVals β = s_newer.reverse`, and `mkEnq v ∈ α`. -/
theorem queueRewrite_of_mtr :
    ∀ (τ : List (QueueAlpha V)) (s_end : List V),
      (queueSpec V).lts.MTr [] τ s_end →
      (s_end = [] → QueueRewrite none τ []) ∧
      (∀ s_newer v, s_end = s_newer ++ [v] →
        ∃ α β, τ = α ++ β ∧ QueueRewrite (some v) α β ∧
          enqVals β = s_newer.reverse ∧ mkEnq v ∈ α) := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil =>
    intro s_end hm
    have hs : [] = s_end := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm
    rw [← hs]
    refine ⟨fun _ ↦ .base, fun s_newer v h ↦ ?_⟩
    have := congrArg List.length h
    simp at this
  | append_singleton τ₀ op ih =>
    intro s_end hm
    obtain ⟨s_mid, hm₀, hm_last⟩ := hm.split
    cases hm_last with
    | @stepL _ _ s_last _ _ htr hm_nil =>
      have hslast : s_last = s_end := Cslib.LTS.MTr.nil_eq (queueSpec V).lts hm_nil
      rw [hslast] at htr
      have hτ₀_valid : ∀ x ∈ τ₀, IsQueueAlpha x := by
        have hall : ∀ {s₁ s₂} {w : List (QueueAlpha V)},
            (queueSpec V).lts.MTr s₁ w s₂ → ∀ x ∈ w, IsQueueAlpha x := by
          intro s₁ s₂ w h
          induction h with
          | refl => intro x hx; cases hx
          | stepL ht _ ih_w =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact isQueueAlpha_of_tr ht
            · exact ih_w x hxr
        exact hall hm₀
      obtain ⟨ih_nil, ih_non⟩ := ih s_mid hm₀
      rcases isQueueAlpha_of_tr htr with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl
      · -- `op = mkEnq u` (`s_end = u :: s_mid`)
        have hs_end_eq : s_end = u :: s_mid := htr
        refine ⟨fun hnil ↦ by rw [hs_end_eq] at hnil; simp at hnil,
          fun s_newer v hnew ↦ ?_⟩
        rcases s_mid.eq_nil_or_concat with hmid_nil | ⟨init_m, front_m, hmid_concat⟩
        · rw [hmid_nil] at hs_end_eq
          rw [hs_end_eq] at hnew
          have hlen := congrArg List.length hnew
          simp only [List.length_singleton, List.length_append] at hlen
          have hsn_nil : s_newer = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hsn_nil, List.nil_append] at hnew
          have huv : u = v := List.singleton_inj.mp hnew
          subst huv
          have hr₀ := ih_nil hmid_nil
          exact ⟨τ₀ ++ [mkEnq u], [], by simp,
            .enq_reg (.enq_defer (v := u) hr₀), by simp [hsn_nil], by simp⟩
        · rw [List.concat_eq_append] at hmid_concat
          obtain ⟨α₀, β₀, hsplit₀, hr₀, henq₀, hmem₀⟩ := ih_non init_m front_m hmid_concat
          have heq : (u :: init_m) ++ [front_m] = s_newer ++ [v] := by
            rw [List.cons_append, ← hmid_concat, ← hs_end_eq, hnew]
          have hfv : front_m = v :=
            List.singleton_injective (List.append_inj_right' heq rfl)
          have hsn : u :: init_m = s_newer := List.append_inj_left' heq rfl
          subst hfv
          rw [← hsn]
          refine ⟨α₀, β₀ ++ [mkEnq u], by simp [hsplit₀, List.append_assoc],
            .enq_defer (v := u) hr₀, ?_, hmem₀⟩
          rw [enqVals_append, henq₀]
          simp [enqVals, mkEnq]
      · -- `op = mkDeq u` (`s_mid = s_end ++ [u]`)
        obtain ⟨α₀, β₀, hsplit₀, hr₀, henq₀, _⟩ := ih_non s_end u htr
        have hr_deq : QueueRewrite none α₀ (β₀ ++ [mkDeq u]) := .deq_front hr₀
        have henq_deq : enqVals (β₀ ++ [mkDeq u]) = s_end.reverse := by
          rw [enqVals_append, henq₀]
          simp [enqVals, mkDeq]
        have hβ_valid : ∀ x ∈ β₀ ++ [mkDeq u], IsQueueAlpha x := by
          intro x hx
          rcases List.mem_append.mp hx with hxβ | hxd
          · exact hτ₀_valid x (hsplit₀ ▸ List.mem_append_right _ hxβ)
          · simp only [List.mem_singleton] at hxd; subst hxd; exact Or.inr (Or.inl ⟨u, rfl⟩)
        refine ⟨fun hnil ↦ ?_, fun s_newer v hnew ↦ ?_⟩
        · rw [hnil, List.reverse_nil] at henq_deq
          have hno_enq : ∀ x ∈ β₀ ++ [mkDeq u], IsQueueAlpha x ∧ isEnqOp x = false := by
            intro x hx
            refine ⟨hβ_valid x hx, ?_⟩
            rcases hβ_valid x hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | rfl | rfl
            · exfalso
              have hmem_enq : w ∈ enqVals (β₀ ++ [mkDeq u]) := by
                rw [enqVals, List.mem_filterMap]
                exact ⟨mkEnq w, hx, rfl⟩
              rw [henq_deq] at hmem_enq
              cases hmem_enq
            · rfl
            · rfl
            · rfl
            · rfl
          have hr_shift := queueRewrite_shift_nonEnq (β₀ ++ [mkDeq u]) hno_enq
            (by simpa using hr_deq)
          rwa [← List.append_assoc, ← hsplit₀] at hr_shift
        · have henq_cons : enqVals (β₀ ++ [mkDeq u]) = v :: s_newer.reverse := by
            rw [henq_deq, hnew, List.reverse_append, List.reverse_singleton, List.singleton_append]
          have hsplit_first : ∀ (l : List (QueueAlpha V)),
              (∀ x ∈ l, IsQueueAlpha x) →
              enqVals l = v :: s_newer.reverse →
              ∃ γ β₁, l = γ ++ mkEnq v :: β₁ ∧
                (∀ x ∈ γ, IsQueueAlpha x ∧ isEnqOp x = false) ∧
                enqVals β₁ = s_newer.reverse := by
            intro l
            induction l with
            | nil => intro _ h; simp [enqVals] at h
            | cons x xs ih_l =>
              intro hval henq_l
              have hx_q := hval x List.mem_cons_self
              have hxs_q : ∀ y ∈ xs, IsQueueAlpha y :=
                fun y hy ↦ hval y (List.mem_cons_of_mem _ hy)
              rcases hx_q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | rfl | rfl
              · simp only [enqVals, mkEnq, List.filterMap_cons, List.cons.injEq] at henq_l
                rcases henq_l with ⟨rfl, hxs_enq⟩
                exact ⟨[], xs, rfl, fun _ h ↦ False.elim (List.not_mem_nil h), hxs_enq⟩
              · simp only [enqVals, mkDeq, List.filterMap_cons] at henq_l
                obtain ⟨γ, β₁, hxs_eq, hγ_no, hβ₁⟩ := ih_l hxs_q henq_l
                refine ⟨mkDeq w :: γ, β₁, by simp [hxs_eq], ?_, hβ₁⟩
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hyγ
                · exact ⟨Or.inr (Or.inl ⟨w, rfl⟩), rfl⟩
                · exact hγ_no y hyγ
              · simp only [enqVals, mkQPeek, List.filterMap_cons] at henq_l
                obtain ⟨γ, β₁, hxs_eq, hγ_no, hβ₁⟩ := ih_l hxs_q henq_l
                refine ⟨mkQPeek w :: γ, β₁, by simp [hxs_eq], ?_, hβ₁⟩
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hyγ
                · exact ⟨Or.inr (Or.inr (Or.inl ⟨w, rfl⟩)), rfl⟩
                · exact hγ_no y hyγ
              · simp only [enqVals, mkDeqFail, List.filterMap_cons] at henq_l
                obtain ⟨γ, β₁, hxs_eq, hγ_no, hβ₁⟩ := ih_l hxs_q henq_l
                refine ⟨mkDeqFail :: γ, β₁, by simp [hxs_eq], ?_, hβ₁⟩
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hyγ
                · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
                · exact hγ_no y hyγ
              · simp only [enqVals, mkQPeekFail, List.filterMap_cons] at henq_l
                obtain ⟨γ, β₁, hxs_eq, hγ_no, hβ₁⟩ := ih_l hxs_q henq_l
                refine ⟨mkQPeekFail :: γ, β₁, by simp [hxs_eq], ?_, hβ₁⟩
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hyγ
                · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
                · exact hγ_no y hyγ
          obtain ⟨γ, β₁, hl_eq, hγ_no, hβ₁_enq⟩ := hsplit_first _ hβ_valid henq_cons
          rw [hl_eq] at hr_deq
          have hr_γ := queueRewrite_shift_nonEnq γ hγ_no hr_deq
          have hr_v : QueueRewrite (some v) ((α₀ ++ γ) ++ [mkEnq v]) β₁ := .enq_reg hr_γ
          refine ⟨(α₀ ++ γ) ++ [mkEnq v], β₁, ?_, hr_v, hβ₁_enq, by simp⟩
          calc
            τ₀ ++ [mkDeq u] = α₀ ++ (β₀ ++ [mkDeq u]) := by simp [hsplit₀, List.append_assoc]
            _ = α₀ ++ (γ ++ mkEnq v :: β₁) := by rw [hl_eq]
            _ = ((α₀ ++ γ) ++ [mkEnq v]) ++ β₁ := by simp [List.append_assoc]
      · -- `op = mkQPeek u` (`s_end = s_mid` and `s_mid = s'' ++ [u]`)
        rcases htr with ⟨hs_eq, s'', hs''⟩
        rw [hs_eq] at *
        refine ⟨fun hnil ↦ by rw [hnil] at hs''; have := congrArg List.length hs''; simp at this,
          fun s_newer v hnew ↦ ?_⟩
        have heq : s'' ++ [u] = s_newer ++ [v] := hs''.symm.trans hnew
        have huv : u = v := List.singleton_injective (List.append_inj_right' heq rfl)
        subst huv
        obtain ⟨α₀, β₀, hsplit₀, hr₀, henq₀, hmem₀⟩ := ih_non s_newer u hnew
        refine ⟨α₀, β₀ ++ [mkQPeek u], by simp [hsplit₀, List.append_assoc],
          .peek_front hr₀, ?_, hmem₀⟩
        rw [enqVals_append, henq₀]
        simp [enqVals, mkQPeek]
      · -- `op = mkDeqFail` (`s_mid = [] ∧ s_end = []`)
        rcases htr with ⟨hmid_nil, hend_nil⟩
        rw [hend_nil]
        refine ⟨fun _ ↦ .deq_skip_fail (.deq_fail (ih_nil hmid_nil)),
          fun s_newer v h ↦ by have := congrArg List.length h; simp at this⟩
      · -- `op = mkQPeekFail` (`s_mid = [] ∧ s_end = []`)
        rcases htr with ⟨hmid_nil, hend_nil⟩
        rw [hend_nil]
        refine ⟨fun _ ↦ .peek_skip_fail (.peek_fail (ih_nil hmid_nil)),
          fun s_newer v h ↦ by have := congrArg List.length h; simp at this⟩

/-- **Lemma 6.1 (Correctness of the queue relational rewrite system)**
(`queue-rewrite-system.tex:222-225`):
`(queueSpec V).seqSpec = {τ | ∃ v_bot α β, τ = α ++ β ∧ QueueRewrite v_bot α β}`. -/
theorem lem_6_1_queue_rewrite_correctness :
    ((queueSpec V).seqSpec : Set (List (QueueAlpha V))) =
      {τ | ∃ (v_bot : Option V) (α β : List (QueueAlpha V)),
        τ = α ++ β ∧ QueueRewrite v_bot α β} := by
  ext τ
  constructor
  · rintro ⟨s_end, hm⟩
    obtain ⟨h_nil, h_non⟩ := queueRewrite_of_mtr τ s_end hm
    rcases s_end.eq_nil_or_concat with rfl | ⟨s_newer, v, hconcat⟩
    · exact ⟨none, τ, [], (List.append_nil τ).symm, h_nil rfl⟩
    · rw [List.concat_eq_append] at hconcat
      obtain ⟨α, β, hsplit, hr, _, _⟩ := h_non s_newer v hconcat
      exact ⟨some v, α, β, hsplit, hr⟩
  · rintro ⟨v_bot, α, β, rfl, hr⟩
    exact (lem_C_1_queue_rewrite_invariant.mp hr).mem_seqSpec

/-- History-scoped form of **Lemma 6.1** (`queue-language-reachability.tex:205`):
for any trace `τ ∈ (queueSpec V).seqSpec` over `H.alpha`, the witnessing control value `v_bot`
belongs to `{none} ∪ {some v | v ∈ queueHistoryValues H}`. -/
theorem lem_6_1_queue_rewrite_values {Id P : Type*} [DecidableEq V]
    {H : History Id P QueueMethod (Option V) (QueueRet V)} {τ : List (QueueAlpha V)}
    (hτ : τ ∈ (queueSpec V).seqSpec) (halpha : τ ∈ wordsOver H.alpha) :
    ∃ (v_bot : Option V) (α β : List (QueueAlpha V)),
      (∀ v, v_bot = some v → v ∈ queueHistoryValues H) ∧
      τ = α ++ β ∧ QueueRewrite v_bot α β := by
  obtain ⟨s_end, hm⟩ := hτ
  obtain ⟨h_nil, h_non⟩ := queueRewrite_of_mtr τ s_end hm
  rcases s_end.eq_nil_or_concat with rfl | ⟨s_newer, v, hconcat⟩
  · exact ⟨none, τ, [], fun _ h ↦ by simp at h, (List.append_nil τ).symm, h_nil rfl⟩
  · rw [List.concat_eq_append] at hconcat
    obtain ⟨α, β, hsplit, hr, _, hmem_α⟩ := h_non s_newer v hconcat
    refine ⟨some v, α, β, ?_, hsplit, hr⟩
    intro w hw
    simp only [Option.some.injEq] at hw
    subst hw
    have hmem_τ : mkEnq v ∈ τ := hsplit ▸ List.mem_append_left _ hmem_α
    have hmem_Halpha : mkEnq v ∈ H.alpha := (mem_wordsOver.mp halpha) (mkEnq v) hmem_τ
    obtain ⟨o, hoH, habs⟩ := Finset.mem_image.mp hmem_Halpha
    have harg : o.arg = some v := congrArg AbstractOp.arg habs
    exact Finset.mem_biUnion.mpr ⟨o, hoH, Finset.mem_union_left _ (by simp [harg])⟩

end QueueRewriteSystem

end Papers.arxiv_2509_05586
