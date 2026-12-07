module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Fasse, Bart Jacobs, "Modular
   termination verification with a higher-order concurrent separation logic (Intermediate
   report)", arXiv:2212.14126, https://arxiv.org/abs/2212.14126. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14126.Mailbox

/-!
# Concurrent Stack with Helping: Invariant, `new_stack`, `push_inner`, and `stack_push`

This module formalizes the concurrent stack with helping case study from Chapter 4 of
`arXiv:2212.14126` (Figures 14–17):

## Main definitions

- `stackInvBody`, `stackInv`, `isStack` (**Figure 15**): modified stack invariant tracking
  the linked-list head `l`, upper-bound counter `l'`, `in_progress` authoritative multiset,
  and compensating `CP_TRY` permissions for every invalidated thread `[x ∈ in_progress | x ≠ v]`.
- `newStackVal`, `pushInnerVal` (**Figure 16**), `stackPushVal` (**Figure 17**): concrete
  HeapLang^< implementations with explicit `Burn` and `AtomicBlock` instructions.

## Main results

- `enoughBurnsVal_newStack`, `enoughBurnsVal_pushInner`, `enoughBurnsVal_stackPush`:
  syntactic burn-check witnesses (`enoughBurnsVal = true`).
- `wp_stack_register`: atomic registration helper (`AtomicBlock ("ln" ← !"ln" + #1 ;; !"s")`).
- `newStack_spec` (**Figure 14**): HoCAP specification for `new_stack #()`.
- `pushInner_spec` (**Figure 16**): Löb-inductive proof of `push_inner` using helping,
  registration, manual CAS in `AtomicBlock`, `burn CP_SUCCESS receive !"ln" times CP_TRY`,
  and compensation withdrawal on interference.
- `stackPush_spec` (**Figure 14 & Figure 17**): modular client-facing specification for
  `stack_push s v` requiring only `◯ [STACK_OP]`.
-/

public section

namespace Papers.arxiv_2212_14126

local instance instStdAssocIPropStack : Std.Associative iSep where
  assoc := iSep_assoc

local instance instStdCommIPropStack : Std.Commutative iSep where
  comm := iSep_comm

/-- Local `Inhabited Val` witness used for `later_exists_equiv`. -/
local instance instInhabitedValStack : Inhabited Val := ⟨unitV⟩

/-! ### Heap disjointness helper and Figure 15 modified stack invariant -/

/-- Two separating points-to assertions refer to distinct locations. -/
public theorem pointsTo_ne (l₁ l₂ : Loc) (v₁ v₂ : Val) :
    Entails (iSep (pointsTo l₁ v₁) (pointsTo l₂ v₂)) (iPure (l₁ ≠ l₂)) := by
  refine entails_trans (own_op_equiv _ _).mpr ?_
  refine entails_trans (own_valid _) ?_
  refine pure_elim' fun hv => pure_intro ?_
  have hheap := hv.1
  change Auth.Valid (Auth.op (Auth.fragElem (HeapFrag.singleton l₁ v₁))
    (Auth.fragElem (HeapFrag.singleton l₂ v₂))) at hheap
  exact HeapFrag.disjoint_singleton_ne hheap

/-- Timeless physical/ghost resources of `stackInv` for logical stack contents `xs` (Figure 15). -/
public noncomputable def stackInvBody (l l' : Loc) (γ : GName) (xs : List Val) : IProp :=
  iExists fun v : Val => iExists fun n : ℕ => iExists fun inProg : Multiset Val =>
    iSep (pointsTo l v)
      (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg)
          (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))))))

/-- Unfolding equation for `stackInvBody`. -/
public theorem stackInvBody_eq (l l' : Loc) (γ : GName) (xs : List Val) :
    stackInvBody l l' γ xs =
      iExists fun v : Val => iExists fun n : ℕ => iExists fun inProg : Multiset Val =>
        iSep (pointsTo l v)
          (iSep (isList xs v)
            (iSep (ownInProgAuth γ inProg)
              (iSep (pointsTo l' (intV n))
                (iSep (iPure (inProg.card ≤ n))
                  (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))) := by
  rfl

/-- `stackInvBody` is timeless. -/
public theorem isTimeless_stackInvBody (l l' : Loc) (γ : GName) (xs : List Val) :
    IsTimeless (stackInvBody l l' γ xs) :=
  isTimeless_iExists fun v => isTimeless_iExists fun n => isTimeless_iExists fun inProg =>
    isTimeless_iSep (isTimeless_pointsTo l v)
      (isTimeless_iSep (isTimeless_isList xs v)
        (isTimeless_iSep (isTimeless_ownInProgAuth γ inProg)
          (isTimeless_iSep (isTimeless_pointsTo l' (intV n))
            (isTimeless_iSep (isTimeless_iPure _) (isTimeless_ownCPFrag _)))))

/-- Figure 15: Modified stack invariant `stack_inv P l l' γ`. -/
public noncomputable def stackInv (P : List Val → IProp) (l l' : Loc) (γ : GName) : IProp :=
  iExists fun xs : List Val => iSep (stackInvBody l l' γ xs) (P xs)

/-- Unfolding equation for `stackInv`. -/
public theorem stackInv_eq (P : List Val → IProp) (l l' : Loc) (γ : GName) :
    stackInv P l l' γ = iExists fun xs : List Val => iSep (stackInvBody l l' γ xs) (P xs) := by
  rfl

/-- Figure 15: Persistent stack representation predicate `is_stack N P v`, bundling the helping
mailbox `mb`, linked-list location `l`, upper-bound counter location `l'`, ghost name `γ`,
and disjoint sub-namespaces `N_mb ⊆ N` and `i_s ∈ N \ N_mb`. -/
public noncomputable def isStack (N : Mask) (P : List Val → IProp) (v : Val) : IProp :=
  iExists fun mb : Val => iExists fun l : Loc => iExists fun l' : Loc =>
    iExists fun γ : GName => iExists fun N_mb : Mask => iExists fun i_s : InvId =>
      iSep (iPure (v = .pairV (.pairV mb (locV l)) (locV l') ∧
          N_mb.Infinite ∧ N_mb ⊆ N ∧ i_s ∈ N ∧ i_s ∉ N_mb))
        (iSep (isMailbox N_mb N P mb) (knowInv i_s (stackInv P l l' γ)))

/-- Unfolding equation for `isStack`. -/
public theorem isStack_eq (N : Mask) (P : List Val → IProp) (v : Val) :
    isStack N P v =
      iExists fun mb : Val => iExists fun l : Loc => iExists fun l' : Loc =>
        iExists fun γ : GName => iExists fun N_mb : Mask => iExists fun i_s : InvId =>
          iSep (iPure (v = .pairV (.pairV mb (locV l)) (locV l') ∧
              N_mb.Infinite ∧ N_mb ⊆ N ∧ i_s ∈ N ∧ i_s ∉ N_mb))
            (iSep (isMailbox N_mb N P mb) (knowInv i_s (stackInv P l l' γ))) := by
  rfl

/-- Packing helper for `isStack`. -/
public theorem isStack_intro {N N_mb : Mask} {P : List Val → IProp} {v mb : Val}
    {l l' : Loc} {γ : GName} {i_s : InvId}
    (hp : v = .pairV (.pairV mb (locV l)) (locV l') ∧
      N_mb.Infinite ∧ N_mb ⊆ N ∧ i_s ∈ N ∧ i_s ∉ N_mb) :
    Entails (iSep (isMailbox N_mb N P mb) (knowInv i_s (stackInv P l l' γ)))
      (isStack N P v) := by
  unfold isStack
  refine entails_trans ?_ (exists_intro _ mb)
  refine entails_trans ?_ (exists_intro _ l)
  refine entails_trans ?_ (exists_intro _ l')
  refine entails_trans ?_ (exists_intro _ γ)
  refine entails_trans ?_ (exists_intro _ N_mb)
  refine entails_trans ?_ (exists_intro _ i_s)
  exact pure_sep_intro hp

/-- `isStack` is persistent and duplicable. -/
public theorem isStack_dup (N : Mask) (P : List Val → IProp) (v : Val) :
    Entails (isStack N P v) (iSep (isStack N P v) (isStack N P v)) := by
  refine exists_elim fun mb => exists_elim fun l => exists_elim fun l' =>
    exists_elim fun γ => exists_elim fun N_mb => exists_elim fun i_s => ?_
  refine pure_elim fun hp => ?_
  refine entails_trans (sep_mono (isMailbox_dup N_mb N P mb) (knowInv_dup i_s _)) ?_
  rw [show iSep (iSep (isMailbox N_mb N P mb) (isMailbox N_mb N P mb))
      (iSep (knowInv i_s (stackInv P l l' γ)) (knowInv i_s (stackInv P l l' γ))) =
    iSep (iSep (isMailbox N_mb N P mb) (knowInv i_s (stackInv P l l' γ)))
      (iSep (isMailbox N_mb N P mb) (knowInv i_s (stackInv P l l' γ))) by ac_rfl]
  exact sep_mono (isStack_intro hp) (isStack_intro hp)

/-! ### HeapLang^< stack implementations (Figures 14, 16, 17) -/

/-- HeapLang^< value `new_stack` (Figure 14): allocates a helping mailbox, empty linked-list
pointer `ref NONE`, and concurrency upper-bound counter `ref #0`. -/
@[expose] public def newStackVal : Val :=
  .recV .anon .anon
    (.burn
      (letE "mb" (.app (.val mkMailboxVal) (.val unitV))
        (burnZeroE cpMailboxStep
          (letE "s" (refE noneE)
            (burnZeroE cpMailboxStep
              (.pair (.pair (.var "mb") (.var "s")) (refE (.val (intV 0))))))))
      stackOp (.val (intV 2)) cpMailboxStep)

/-- Figure 16 (`push_inner`): attempts helping via `mailboxPutVal`; if unhelped, registers in
`in_progress` while incrementing `ln` in an `AtomicBlock`, allocates a new node, runs manual CAS
with `burn CP_SUCCESS receive !"ln" times CP_TRY` in an `AtomicBlock`, and retries on interference
using the compensated `CP_TRY` permission. -/
@[expose] public def pushInnerVal : Val :=
  .recV (.named "push_inner") (.named "p")
    (lamE (.named "v")
      (.burn
        (.burn
          (letE "mailbox" (.fst (.fst (.var "p")))
            (burnZeroE cpMailboxStep
              (letE "s" (.snd (.fst (.var "p")))
                (burnZeroE cpMailboxStep
                  (letE "ln" (.snd (.var "p"))
                    (burnZeroE cpMailboxStep
                      (.case (.app (.app (.val mailboxPutVal) (.var "mailbox")) (.var "v"))
                        (lamE .anon (.val unitV))
                        (lamE (.named "v'")
                          (burnZeroE cpMailboxStep
                            (letE "tail"
                              (.atomicBlock
                                (seqE
                                  (.store (.var "ln")
                                    (.binOp .plus (.load (.var "ln")) (.val (intV 1))))
                                  (.load (.var "s"))))
                              (burnZeroE cpMailboxStep
                                (letE "new"
                                  (someE (refE (.pair (.var "v'") (.var "tail"))))
                                  (burnZeroE cpMailboxStep
                                    (.ite
                                      (.atomicBlock
                                        (letE "vl" (.load (.var "s"))
                                          (.ite (.binOp .eq (.var "vl") (.var "tail"))
                                            (.burn
                                              (seqE (.store (.var "s") (.var "new"))
                                                (.val (boolV true)))
                                              cpSuccess (.load (.var "ln")) cpTry)
                                            (.val (boolV false)))))
                                      (.val unitV)
                                      (burnZeroE cpPut
                                        (.app (.app (.var "push_inner") (.var "p"))
                                          (.var "v'")))))))))))))))))
          cpPut (.val (intV 6)) cpMailboxStep)
        cpTry (.val (intV 3)) cpPut))

/-- Figure 17 (`push` / `stack_push`): modular wrapper burning `STACK_OP` into `STACK_OP - 1`
copies and then into `CP_TRY` and `CP_SUCCESS` before invoking `push_inner`. -/
@[expose] public def stackPushVal : Val :=
  .recV (.named "push") (.named "s")
    (lamE (.named "v")
      (.burn
        (.burn
          (.burn
            (.app (.app (.val pushInnerVal) (.var "s")) (.var "v"))
            stackOpPrev (.val (intV 1)) cpSuccess)
          stackOpPrev (.val (intV 1)) cpTry)
        stackOp (.val (intV 2)) stackOpPrev))

/-- Syntactic burn check for `newStackVal`. -/
public theorem enoughBurnsVal_newStack : enoughBurnsVal newStackVal = true := by rfl

/-- Syntactic burn check for `pushInnerVal`. -/
public theorem enoughBurnsVal_pushInner : enoughBurnsVal pushInnerVal = true := by rfl

/-- Syntactic burn check for `stackPushVal`. -/
public theorem enoughBurnsVal_stackPush : enoughBurnsVal stackPushVal = true := by rfl

/-! ### Figure 14: `newStack_spec` -/

/-- Figure 14 specification for `new_stack #()`:
`P [] ∗ ◯ [STACK_OP] ⊢ wp ⊤ (new_stack #()) (isStack N P)`. -/
public theorem newStack_spec {N : Mask} (hinf : N.Infinite) (P : List Val → IProp) :
    Entails (iSep (P []) (ownCPFrag ({stackOp} : Multiset CP)))
      (wp Set.univ (.app (.val newStackVal) (.val unitV)) (isStack N P)) := by
  obtain ⟨N_s, N_mb, hinf_s, hinf_mb, hdisj, hsub_s, hsub_mb⟩ := mask_infinite_split hinf
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ .anon .anon _ unitV (isStack N P))
  refine later_mono ?_
  rw [subst'_anon, subst'_anon]
  -- Burn `stackOp` into `2` copies of `cpMailboxStep`.
  rw [show iSep (P []) (ownCPFrag ({stackOp} : Multiset CP)) =
    iSep (ownCPFrag ({stackOp} : Multiset CP)) (P []) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 2 (by decide : cpMailboxStep < stackOp) (isStack N P))
  refine entails_trans (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 cpMailboxStep).mp) ?_
  -- Step 1: `let: "mb" := mkMailboxVal #() in ...`
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE (.named "mb") _) .hole))
      (.app (.val mkMailboxVal) (.val unitV)) (isStack N P))
  refine entails_trans (sep_true_left_intro _) ?_
  refine entails_trans (sep_mono (mkMailbox_spec (N := N) hinf_mb P) (entails_refl _)) ?_
  refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun mb => ?_)
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_let_val Set.univ "mb" mb _ (isStack N P))
  refine later_mono (later_mono ?_)
  conv => arg 2; arg 2; simp
  -- Burn 1st `cpMailboxStep`.
  rw [show iSep (isMailbox N_mb N P mb)
      (iSep (P []) (iSep (ownCPFrag (Multiset.replicate 1 cpMailboxStep))
        (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (isMailbox N_mb N P mb) (iSep (P []) (ownCPFrag ({cpMailboxStep} : Multiset CP)))) by
    simp only [Multiset.replicate_one]; ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) (isStack N P))
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Step 2: `let: "s" := ref NONE in ...`
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE (.named "s") _) .hole)) (refE noneE) (isStack N P))
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_alloc_one Set.univ noneV _)
  refine later_mono (forall_intro fun l => wand_intro ?_)
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_let_val Set.univ "s" (locV l) _ (isStack N P))
  refine later_mono (later_mono ?_)
  conv => arg 2; arg 2; simp
  -- Burn 2nd `cpMailboxStep`.
  rw [show iSep (iSep (isMailbox N_mb N P mb)
        (iSep (P []) (ownCPFrag ({cpMailboxStep} : Multiset CP)))) (pointsTo l noneV) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (isMailbox N_mb N P mb) (iSep (P []) (pointsTo l noneV))) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) (isStack N P))
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Step 3: `(("mb", "s"), ref #0)` — right-to-left: `ref #0`, then `(mb, l)`, then outer pair!
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.pairR (.pair (.val mb) (.val (locV l))) .hole))
      (refE (.val (intV 0))) (isStack N P))
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_alloc_one Set.univ (intV 0) _)
  refine later_mono (forall_intro fun l' => wand_intro ?_)
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.pairL .hole (locV l')))
      (.pair (.val mb) (.val (locV l))) (isStack N P))
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_pair Set.univ mb (locV l) _)
  refine later_mono ?_
  refine entails_trans ?_ (wp_fupd_post Set.univ _ (isStack N P))
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_
    (wp_pair Set.univ (.pairV mb (locV l)) (locV l')
      (fun r => fupd Set.univ Set.univ (isStack N P r)))
  refine later_mono ?_
  -- Allocate empty `in_progress` ghost multiset and `stackInv P l l' γ` in `N_s`!
  refine entails_trans (sep_true_left_intro _) ?_
  refine entails_trans
    (sep_mono (fupd_alloc_inProg Set.univ (0 : Multiset Val)) (entails_refl _)) ?_
  refine fupd_bind (fupd_frame_r Set.univ Set.univ _ _) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun γ => ?_)
  rw [show iSep (ownInProgAuth γ 0)
      (iSep (iSep (isMailbox N_mb N P mb) (iSep (P []) (pointsTo l noneV)))
        (pointsTo l' (intV 0))) =
    iSep (iSep (pointsTo l noneV)
      (iSep (ownInProgAuth γ 0) (iSep (pointsTo l' (intV 0)) (P []))))
      (isMailbox N_mb N P mb) by ac_rfl]
  have hinv_init : Entails
      (iSep (pointsTo l noneV) (iSep (ownInProgAuth γ 0) (iSep (pointsTo l' (intV 0)) (P []))))
      (iLater (stackInv P l l' γ)) := by
    refine entails_trans ?_ (later_intro _)
    unfold stackInv
    refine entails_trans ?_ (exists_intro _ [])
    rw [show iSep (pointsTo l noneV)
        (iSep (ownInProgAuth γ 0) (iSep (pointsTo l' (intV 0)) (P []))) =
      iSep (iSep (pointsTo l noneV) (iSep (ownInProgAuth γ 0) (pointsTo l' (intV 0)))) (P []) by
      ac_rfl]
    refine sep_mono ?_ (entails_refl _)
    unfold stackInvBody
    refine entails_trans ?_ (exists_intro _ noneV)
    refine entails_trans ?_ (exists_intro _ (0 : ℕ))
    refine entails_trans ?_ (exists_intro _ (0 : Multiset Val))
    have h0 : (inProgInvalid noneV (0 : Multiset Val)).card = 0 := by
      rw [inProgInvalid_zero]; rfl
    have hcp0 : Entails iTrue (ownCPFrag (Multiset.replicate 0 cpTry)) := by
      have heq : HeapLangRes.ofCP (Auth.fragElem (Multiset.replicate 0 cpTry)) =
          ResourceAlgebra.unit := rfl
      change Entails iTrue (iOwn (HeapLangRes.ofCP (Auth.fragElem (Multiset.replicate 0 cpTry))))
      rw [heq]
      exact own_unit_intro
    rw [h0, isList_nil_eq]
    refine sep_mono (entails_refl _) ?_
    refine entails_trans (pure_sep_intro rfl) (sep_mono (entails_refl _) ?_)
    refine sep_mono (entails_refl _) ?_
    refine entails_trans (sep_true_right_intro _) ?_
    refine sep_mono (entails_refl _) ?_
    exact entails_trans (pure_sep_intro (le_refl 0))
      (sep_mono (entails_refl _) (entails_trans (true_intro _) hcp0))
  refine fupd_bind (entails_trans (sep_mono (entails_trans hinv_init
    (inv_alloc hinf_s Set.univ (stackInv P l l' γ))) (entails_refl _))
    (fupd_frame_r Set.univ Set.univ _ _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun i_s => ?_)
  refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun his => ?_)
  refine entails_trans ?_ (fupd_intro Set.univ _)
  have his_not : i_s ∉ N_mb := Set.disjoint_left.mp hdisj his
  refine entails_trans (sep_comm_entails _ _) ?_
  exact isStack_intro ⟨rfl, hinf_mb, hsub_mb, hsub_s his, his_not⟩

/-! ### Shared AtomicBlock 1: Registration (`"ln" ← !"ln" + #1 ;; !"s"`) -/

/-- Linked-list head pointers are always either `NONE` or `SOME #node`. -/
public theorem isList_val_shape (xs : List Val) (v : Val) :
    Entails (isList xs v) (iPure (v = noneV ∨ ∃ node : Loc, v = someV (locV node))) := by
  cases xs with
  | nil =>
    rw [isList_nil_eq]
    exact pure_elim' fun hv => pure_intro (Or.inl hv)
  | cons x tl =>
    rw [isList_cons_eq]
    exact exists_elim fun node => exists_elim fun _ =>
      pure_elim fun hv => pure_intro (Or.inr ⟨node, hv⟩)

/-- Figure 16 lines 854–858: atomically increments upper bound `l'`, reads stack head `l`,
and registers the observed head `tail` in `in_progress`, returning `◯ [tail]` and its shape. -/
public theorem wp_stack_register {P : List Val → IProp} {l l' : Loc} {γ : GName} {i_s : InvId} :
    Entails (knowInv i_s (stackInv P l l' γ))
      (wp Set.univ
        (.atomicBlock
          (seqE (.store (.val (locV l')) (.binOp .plus (.load (.val (locV l'))) (.val (intV 1))))
            (.load (.val (locV l)))))
        (fun tail =>
          iSep (iPure (tail = noneV ∨ ∃ node : Loc, tail = someV (locV node)))
            (ownInProgFrag γ {tail}))) := by
  let e_reg : Expr :=
    seqE (.store (.val (locV l')) (.binOp .plus (.load (.val (locV l'))) (.val (intV 1))))
      (.load (.val (locV l)))
  let Post : Val → IProp := fun tail =>
    iSep (iPure (tail = noneV ∨ ∃ node : Loc, tail = someV (locV node)))
      (ownInProgFrag γ {tail})
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_s}) (isAtomic_atomicBlock e_reg) Post)
  refine entails_trans (inv_open (Set.mem_univ i_s) _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro (Set.univ \ {i_s}) _ _)
  -- Unpack `▷ stackInv` via Figure 18 (`later_exists_equiv` + `later_sep_equiv`), stripping `▷`
  -- from the timeless `stackInvBody` while keeping `▷ (P xs)` intact.
  refine entails_trans (sep_mono (later_exists_equiv _).mp (entails_refl _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun xs => ?_)
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans
    (fupd_strip_later_timeless (isTimeless_stackInvBody l l' γ xs) (Set.univ \ {i_s}) _)
    (fupd_mono _ _ ?_)
  -- Unpack `stackInvBody l l' γ xs`.
  refine entails_trans (sep_exists_left _ _) (exists_elim fun v => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun n => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun inProg => ?_)
  -- Extract pure facts `l ≠ l'`, `v.isUnboxed = true`, and `inProg.card ≤ n`.
  have hne_ll' : Entails
      (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
      (iPure (l ≠ l')) := by
    rw [show iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))) =
      iSep (iSep (pointsTo l v) (pointsTo l' (intV n)))
        (iSep (isList xs v) (iSep (ownInProgAuth γ inProg)
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (pointsTo_ne l l' v (intV n))
  refine pure_extract (entails_trans (sep_elim_l _ _) hne_ll') fun hne => ?_
  refine pure_extract (entails_trans (sep_elim_l _ _)
    (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_l _ _) (isList_val_shape xs v))))
    fun hunb => ?_
  refine pure_extract (entails_trans (sep_elim_l _ _)
    (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _) (sep_elim_l _ _))))))
    fun hle => ?_
  -- Apply `wp_atomicBlock`!
  refine wp_atomicBlock (Set.univ \ {i_s}) e_reg _ _ (fun σ₁ => ?_)
  -- Extract `σ₁.heap.lookup l = some v` and `σ₁.heap.lookup l' = some (intV n)`.
  have hlookup_l : Entails
      (iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))))
        (stateInterp σ₁))
      (iPure (σ₁.heap.lookup l = some v)) := by
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))))))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l v)
  have hlookup_l' : Entails
      (iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))))
        (stateInterp σ₁))
      (iPure (σ₁.heap.lookup l' = some (intV n))) := by
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l' (intV n)))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg)
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))))))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l' (intV n))
  refine pure_extract hlookup_l fun hl => pure_extract hlookup_l' fun hl' => ?_
  let σ₂ : State := { σ₁ with heap := σ₁.heap.insert l' (intV ((n + 1 : ℕ) : ℤ)) }
  have hbig : BigStep e_reg σ₁ v σ₂ := by
    have hadd : binOpEval .plus (intV n) (intV 1) = some (intV ((n + 1 : ℕ) : ℤ)) := by
      rw [binOpEval_plus_int, Int.natCast_succ]
    have hstore : BigStep
        (.store (.val (locV l')) (.binOp .plus (.load (.val (locV l'))) (.val (intV 1))))
        σ₁ unitV σ₂ :=
      BigStep.store
        (BigStep.binOp (BigStep.val _ _) (BigStep.load (BigStep.val _ _) hl') hadd)
        (BigStep.val _ _) hl'
    have hl2 : σ₂.heap.lookup l = some v := by
      simp only [σ₂, Heap.lookup_insert_ne hne, hl]
    exact BigStep.app hstore (BigStep.recE _ _ _ _) (BigStep.load (BigStep.val _ _) hl2)
  refine entails_trans ?_ (exists_intro _ v)
  refine entails_trans ?_ (exists_intro _ σ₂)
  refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
  -- Move everything under `▷`, update `●_heap σ₁.heap ∗ l' ↦ n` to `●_heap σ₂.heap ∗ l' ↦ (n+1)`
  -- and `● inProg` to `● (inProg + {v}) ∗ ◯ {v}`!
  refine entails_trans (later_intro _) (later_mono ?_)
  have hupd_heap : Entails (iSep (ownHeapAuth σ₁.heap) (pointsTo l' (intV n)))
      (fupd ∅ ∅ (iSep (ownHeapAuth σ₂.heap) (pointsTo l' (intV ((n + 1 : ℕ) : ℤ))))) := by
    refine entails_trans (own_op_equiv _ _).mpr ?_
    rw [← HeapLangRes.ofHeap_op]
    refine entails_trans (fupd_own_update ∅
      (HeapLangRes.frameUpdate_ofHeap (HeapFrag.auth_update_store σ₁.heap l' (intV n)
        (intV ((n + 1 : ℕ) : ℤ))))) ?_
    refine fupd_mono ∅ ∅ ?_
    rw [HeapLangRes.ofHeap_op]
    exact (own_op_equiv _ _).mp
  rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
      (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
        (iSep (iPure (inProg.card ≤ n))
          (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
      (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
        (fupd (Set.univ \ {i_s}) Set.univ iTrue))))
      (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
    iSep (iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l' (intV n)))
        (iSep (ownInProgAuth γ inProg)
          (iSep (ownCPAuth σ₁.callPerms)
            (iSep (pointsTo l v) (iSep (isList xs v)
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue)))))))))
      (iPure (inProg.card ≤ n)) by ac_rfl]
  refine entails_trans (sep_elim_l _ _) ?_
  refine fupd_bind (entails_trans (sep_mono hupd_heap (entails_refl _)) (fupd_frame_r ∅ ∅ _ _)) ?_
  refine fupd_bind (entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (fupd_inProg_insert ∅ γ inProg v) (entails_refl _))
      (fupd_frame_r ∅ ∅ _ _))) (fupd_frame_l ∅ ∅ _ _)) ?_
  refine entails_trans ?_ (fupd_intro ∅ _)
  -- Reassemble `stateInterp σ₂ ∗ (|={⊤ \ {i_s}, ⊤}=> Post v)`.
  rw [show iSep (iSep (ownHeapAuth σ₂.heap) (pointsTo l' (intV ((n + 1 : ℕ) : ℤ))))
      (iSep (iSep (ownInProgAuth γ (inProg + {v})) (ownInProgFrag γ {v}))
        (iSep (ownCPAuth σ₁.callPerms)
          (iSep (pointsTo l v) (iSep (isList xs v)
            (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
              (iSep (iLater (P xs)) (iWand (iLater (stackInv P l l' γ))
                (fupd (Set.univ \ {i_s}) Set.univ iTrue)))))))) =
    iSep (iSep (ownHeapAuth σ₂.heap) (ownCPAuth σ₂.callPerms))
      (iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (iSep (pointsTo l v) (iSep (isList xs v)
            (iSep (ownInProgAuth γ (inProg + {v}))
              (iSep (pointsTo l' (intV ((n + 1 : ℕ) : ℤ)))
                (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))))))
            (iLater (P xs))))
        (ownInProgFrag γ {v})) by ac_rfl]
  refine sep_mono (entails_refl _) ?_
  have hreclose : Entails
      (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ (inProg + {v}))
          (iSep (pointsTo l' (intV ((n + 1 : ℕ) : ℤ)))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))))))
        (iLater (P xs)))
      (iLater (stackInv P l l' γ)) := by
    refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    unfold stackInv
    refine entails_trans ?_ (exists_intro _ xs)
    refine sep_mono ?_ (entails_refl _)
    unfold stackInvBody
    refine entails_trans ?_ (exists_intro _ v)
    refine entails_trans ?_ (exists_intro _ (n + 1))
    refine entails_trans ?_ (exists_intro _ (inProg + {v}))
    have hcard : (inProg + {v}).card ≤ n + 1 := by simp; omega
    have hinv_eq : (inProgInvalid v (inProg + {v})).card = (inProgInvalid v inProg).card :=
      inProgInvalid_add_self v inProg
    rw [hinv_eq]
    refine sep_mono (entails_refl _) (sep_mono (entails_refl _)
      (sep_mono (entails_refl _) (sep_mono (entails_refl _) (pure_sep_intro hcard))))
  refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
    (wand_elim_l _ _)) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
  exact entails_trans (sep_elim_r _ _) (pure_sep_intro hunb)

/-! ### AtomicBlock 2 of `push_inner`: Manual CAS + Compensation Burn (Figure 16 lines 862–875) -/

/-- Figure 16 lines 862–875: manual CAS `AtomicBlock` inside `push_inner`.
- On success (`#true`): atomically burns `CP_SUCCESS` into `!"ln"` copies of `CP_TRY` to compensate
  all interfered-with threads, updates `l ← SOME new_node`, executes the HoCAP push update `U`,
  and returns `Ψ #()`.
- On failure (`#false`): removes registration `◯ [tail]` from `in_progress`, withdraws one
  compensating `CP_TRY` permission from `stackInv`, and returns `U ∗ ◯ [CP_SUCCESS] ∗ ◯ [CP_TRY]`
  for the Löb-inductive retry. -/
private theorem wp_push_cas {N : Mask} {P : List Val → IProp}
    {l l' node : Loc} {γ : GName} {i_s : InvId} (hi_s : i_s ∈ N)
    {v' tail : Val} (htail_unb : tail.isUnboxed = true) (Ψ : Val → IProp) :
    let U : IProp := iForall fun xs =>
      iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v' :: xs)) (Ψ unitV)))
    let e_cas : Expr :=
      letE "vl" (.load (.val (locV l)))
        (.ite (.binOp .eq (.var "vl") (.val tail))
          (.burn (seqE (.store (.val (locV l)) (.val (someV (locV node)))) (.val (boolV true)))
            cpSuccess (.load (.val (locV l'))) cpTry)
          (.val (boolV false)))
    Entails
      (iSep (knowInv i_s (stackInv P l l' γ))
        (iSep U
          (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))
      (wp Set.univ (.atomicBlock e_cas)
        (fun res =>
          iOr (iSep (iPure (res = boolV true)) (Ψ unitV))
              (iSep (iPure (res = boolV false))
                (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (ownCPFrag ({cpTry} : Multiset CP))))))) := by
  intro U e_cas
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = boolV true)) (Ψ unitV))
        (iSep (iPure (res = boolV false))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (ownCPFrag ({cpTry} : Multiset CP)))))
  have hmask_sub : Set.univ \ N ⊆ Set.univ \ {i_s} := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hx ⊢
    intro heq; exact hx (heq ▸ hi_s)
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_s}) (isAtomic_atomicBlock e_cas) Post)
  refine entails_trans (sep_mono (inv_open (Set.mem_univ i_s) _) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro (Set.univ \ {i_s}) _ _)
  -- Open `▷ stackInv` into timeless `stackInvBody` and `▷ (P xs)`.
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (later_exists_equiv _).mp (entails_refl _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun xs => ?_)
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans
    (fupd_strip_later_timeless (isTimeless_stackInvBody l l' γ xs) (Set.univ \ {i_s}) _)
    (fupd_mono _ _ ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun v => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun n => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun inProg => ?_)
  -- Extract pure facts: `inProg.card ≤ n`, `tail ∈ inProg`.
  refine pure_extract (entails_trans (sep_elim_l _ _)
    (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _) (sep_elim_l _ _))))))
    fun hle => ?_
  have htail_mem : Entails
      (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))
      (iPure ({tail} ≤ inProg)) := by
    rw [show iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))) =
      iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {tail}))
        (iSep (pointsTo l v) (iSep (isList xs v) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
              (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
                (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (pointsTo node (.pairV v' tail))))))))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownInProg_auth_frag_valid γ inProg {tail})
  refine pure_extract htail_mem fun hsub_tail => ?_
  have hmem_tail : tail ∈ inProg := Multiset.singleton_le.mp hsub_tail
  -- Apply `wp_atomicBlock` and case-split on `v = tail`!
  refine wp_atomicBlock (Set.univ \ {i_s}) e_cas _ _ (fun σ₁ => ?_)
  let LHS : IProp :=
    iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
      (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
        (iSep (iPure (inProg.card ≤ n))
          (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
      (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
        (fupd (Set.univ \ {i_s}) Set.univ iTrue))
        (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
          (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))
      (stateInterp σ₁)
  have hhl : Entails LHS (iPure (σ₁.heap.lookup l = some v)) := by
    change Entails (iSep _ (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms))) _
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                  (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))))))) by
      ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l v)
  have hhl' : Entails LHS (iPure (σ₁.heap.lookup l' = some (intV n))) := by
    change Entails (iSep _ (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms))) _
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l' (intV n)))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg)
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                  (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))))))) by
      ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l' (intV n))
  have hhcp : Entails LHS (iPure (({cpSuccess} : Multiset CP) ≤ σ₁.callPerms)) := by
    change Entails (iSep _ (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms))) _
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (ownCPAuth σ₁.callPerms) (ownCPFrag ({cpSuccess} : Multiset CP)))
        (iSep (ownHeapAuth σ₁.heap) (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                  (iSep U (iSep (ownInProgFrag γ {tail})
                    (pointsTo node (.pairV v' tail))))))))))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownCP_auth_frag_valid σ₁.callPerms {cpSuccess})
  refine pure_extract hhl fun hl => pure_extract hhl' fun hl' => pure_extract hhcp fun hcp_le => ?_
  have hcp_mem : cpSuccess ∈ σ₁.callPerms := Multiset.singleton_le.mp hcp_le
  by_cases hveq : v = tail
  · -- SUCCESS (`v = tail`): burn `cpSuccess` into `n * cpTry`, store `l ← SOME node`, execute `U`!
    subst hveq
    let σ_burn : State := σ₁.burnCallPerm cpSuccess n cpTry
    let σ₂ : State := { σ_burn with heap := σ_burn.heap.insert l (someV (locV node)) }
    have hbig : BigStep e_cas σ₁ (boolV true) σ₂ := by
      have heq_eval : binOpEval .eq v v = some (boolV true) :=
        binOpEval_eq_self htail_unb
      let body := Expr.ite (.binOp .eq (.var "vl") (.val v))
        (.burn (seqE (.store (.val (locV l)) (.val (someV (locV node)))) (.val (boolV true)))
          cpSuccess (.load (.val (locV l'))) cpTry)
        (.val (boolV false))
      have hbody_sub : subst' .anon (.recV .anon (.named "vl") body) (subst' (.named "vl") v body) =
          .ite (.binOp .eq (.val v) (.val v))
            (.burn (seqE (.store (.val (locV l)) (.val (someV (locV node)))) (.val (boolV true)))
              cpSuccess (.load (.val (locV l'))) cpTry)
            (.val (boolV false)) := by
        simp [body]
      refine BigStep.app (BigStep.load (BigStep.val _ _) hl) (BigStep.recE _ _ _ _) ?_
      rw [hbody_sub]
      refine BigStep.iteTrue (BigStep.binOp (BigStep.val _ _) (BigStep.val _ _) heq_eval) ?_
      have htoNat : ((n : ℤ).toNat) = n := Int.toNat_natCast n
      have hstore_burn : BigStep
          (seqE (.store (.val (locV l)) (.val (someV (locV node)))) (.val (boolV true)))
          (σ₁.burnCallPerm cpSuccess (n : ℤ).toNat cpTry) (boolV true) σ₂ := by
        rw [htoNat]
        have hl_b : σ_burn.heap.lookup l = some v := by
          simpa [σ_burn, State.burnCallPerm_heap] using hl
        exact BigStep.app (BigStep.store (BigStep.val _ _) (BigStep.val _ _) hl_b)
          (BigStep.recE _ _ _ _) (BigStep.val _ _)
      exact BigStep.burn (BigStep.load (BigStep.val _ _) hl') (Int.natCast_nonneg n)
        (by decide : cpTry < cpSuccess) hcp_mem hstore_burn
    refine entails_trans ?_ (exists_intro _ (boolV true))
    refine entails_trans ?_ (exists_intro _ σ₂)
    refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
    -- Drop unused `iPure` and old compensations (replaced by freshly burned `n * cpTry`),
    -- then strip `▷` from `▷ (P xs)` by moving the rest under `▷`.
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {v}) (pointsTo node (.pairV v' v))))))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (iLater (P xs))
          (iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
            (iSep (iSep (ownCPAuth σ₁.callPerms) (ownCPFrag ({cpSuccess} : Multiset CP)))
              (iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {v}))
                (iSep (pointsTo node (.pairV v' v))
                  (iSep (isList xs v)
                    (iSep (pointsTo l' (intV n))
                      (iSep U (iWand (iLater (stackInv P l l' γ))
                        (fupd (Set.univ \ {i_s}) Set.univ iTrue))))))))))
        (iSep (iPure (inProg.card ≤ n))
          (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))) by ac_rfl]
    refine entails_trans (sep_elim_l _ _) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    -- Execute 3 ghost updates at `fupd ∅ ∅`: heap store, CP burn, and `inProg` erase.
    have hupd_heap : Entails (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (fupd ∅ ∅ (iSep (ownHeapAuth σ₂.heap) (pointsTo l (someV (locV node))))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofHeap_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofHeap (HeapFrag.auth_update_store σ₁.heap l v
          (someV (locV node))))) ?_
      refine fupd_mono ∅ ∅ ?_
      have hh2 : σ₂.heap = σ₁.heap.insert l (someV (locV node)) := by
        simp [σ₂, σ_burn, State.burnCallPerm_heap]
      rw [HeapLangRes.ofHeap_op, hh2]
      exact (own_op_equiv _ _).mp
    have hupd_cp : Entails
        (iSep (ownCPAuth σ₁.callPerms) (ownCPFrag ({cpSuccess} : Multiset CP)))
        (fupd ∅ ∅ (iSep (ownCPAuth σ₂.callPerms) (ownCPFrag (Multiset.replicate n cpTry)))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofCP_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofCP
          (Auth.multiset_update_burn σ₁.callPerms cpSuccess cpTry n))) ?_
      refine fupd_mono ∅ ∅ ?_
      have hcp2 : σ₂.callPerms = σ₁.callPerms.erase cpSuccess + Multiset.replicate n cpTry := by
        simp [σ₂, σ_burn, State.burnCallPerm_callPerms]
      rw [HeapLangRes.ofCP_op, hcp2]
      exact (own_op_equiv _ _).mp
    refine fupd_bind (entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono hupd_heap (entails_refl _)) (fupd_frame_r ∅ ∅ _ _)))
      (fupd_frame_l ∅ ∅ _ _)) ?_
    refine fupd_bind (entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono (entails_refl _)
        (entails_trans (sep_mono hupd_cp (entails_refl _)) (fupd_frame_r ∅ ∅ _ _)))
        (fupd_frame_l ∅ ∅ _ _)))
      (fupd_frame_l ∅ ∅ _ _)) ?_
    refine fupd_bind (entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono (entails_refl _)
        (entails_trans (sep_mono (entails_refl _)
          (entails_trans (sep_mono (fupd_inProg_erase ∅ γ inProg v) (entails_refl _))
            (fupd_frame_r ∅ ∅ _ _)))
          (fupd_frame_l ∅ ∅ _ _)))
        (fupd_frame_l ∅ ∅ _ _)))
      (fupd_frame_l ∅ ∅ _ _)) ?_
    refine entails_trans ?_ (fupd_intro ∅ _)
    -- Rearrange into `stateInterp σ₂ ∗ (|={⊤ \ {i_s}, ⊤}=> Post #true)`.
    have hcard_le' : (inProg.erase v).card ≤ n :=
      (Multiset.card_le_card (Multiset.erase_le v inProg)).trans hle
    have hcomp_le : (inProgInvalid (someV (locV node)) (inProg.erase v)).card ≤ n :=
      (inProgInvalid_card_le (someV (locV node)) (inProg.erase v)).trans hcard_le'
    rw [show iSep (P xs)
        (iSep (iSep (ownHeapAuth σ₂.heap) (pointsTo l (someV (locV node))))
          (iSep (iSep (ownCPAuth σ₂.callPerms) (ownCPFrag (Multiset.replicate n cpTry)))
            (iSep (ownInProgAuth γ (inProg.erase v))
              (iSep (pointsTo node (.pairV v' v))
                (iSep (isList xs v)
                  (iSep (pointsTo l' (intV n))
                    (iSep U (iWand (iLater (stackInv P l l' γ))
                      (fupd (Set.univ \ {i_s}) Set.univ iTrue))))))))) =
      iSep (stateInterp σ₂)
        (iSep (iSep U (P xs))
          (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
            (iSep (pointsTo l (someV (locV node)))
              (iSep (iSep (pointsTo node (.pairV v' v)) (isList xs v))
                (iSep (ownInProgAuth γ (inProg.erase v))
                  (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry)))))))) by
      rw [stateInterp_eq]; ac_rfl]
    refine sep_mono (entails_refl _) ?_
    -- Execute `U xs` on `P xs` at mask `Set.univ \ N ⊆ Set.univ \ {i_s}`!
    refine fupd_bind (entails_trans (sep_mono
      (entails_trans (sep_mono (forall_elim _ xs) (entails_refl _))
        (entails_trans (wand_elim_l _ _) (fupd_mask_mono hmask_sub _)))
      (entails_refl _)) (fupd_frame_r _ _ _ _)) ?_
    -- Re-close `stackInv P l l' γ` at `v' :: xs` with head `someV (locV node)`!
    rw [show iSep (iSep (P (v' :: xs)) (Ψ unitV))
        (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (pointsTo l (someV (locV node)))
            (iSep (iSep (pointsTo node (.pairV v' v)) (isList xs v))
              (iSep (ownInProgAuth γ (inProg.erase v))
                (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry))))))) =
      iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (iSep (pointsTo l (someV (locV node)))
              (iSep (iSep (pointsTo node (.pairV v' v)) (isList xs v))
                (iSep (ownInProgAuth γ (inProg.erase v))
                  (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry))))))
            (P (v' :: xs))))
        (Ψ unitV) by ac_rfl]
    have hreclose : Entails
        (iSep (iSep (pointsTo l (someV (locV node)))
            (iSep (iSep (pointsTo node (.pairV v' v)) (isList xs v))
              (iSep (ownInProgAuth γ (inProg.erase v))
                (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry))))))
          (P (v' :: xs)))
        (iLater (stackInv P l l' γ)) := by
      refine entails_trans ?_ (later_intro _)
      unfold stackInv
      refine entails_trans ?_ (exists_intro _ (v' :: xs))
      refine sep_mono ?_ (entails_refl _)
      unfold stackInvBody
      refine entails_trans ?_ (exists_intro _ (someV (locV node)))
      refine entails_trans ?_ (exists_intro _ n)
      refine entails_trans ?_ (exists_intro _ (inProg.erase v))
      refine sep_mono (entails_refl _) ?_
      refine sep_mono (isList_cons_intro v' xs node v) ?_
      refine sep_mono (entails_refl _) ?_
      refine sep_mono (entails_refl _) ?_
      exact entails_trans (pure_sep_intro hcard_le')
        (sep_mono (entails_refl _) (ownCPFrag_replicate_le hcomp_le cpTry))
    refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
      (wand_elim_l _ _)) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    exact entails_trans (sep_elim_r _ _)
      (entails_trans (pure_sep_intro rfl) (or_intro_left _ _))
  · -- FAILURE (`v ≠ tail`): withdraw `cpTry` from `stackInv` and erase `tail` from `in_progress`!
    let σ₂ : State := σ₁
    have hbig : BigStep e_cas σ₁ (boolV false) σ₂ := by
      have heq_eval : binOpEval .eq v tail = some (boolV false) :=
        binOpEval_eq_ne_right htail_unb hveq
      let body := Expr.ite (.binOp .eq (.var "vl") (.val tail))
        (.burn (seqE (.store (.val (locV l)) (.val (someV (locV node)))) (.val (boolV true)))
          cpSuccess (.load (.val (locV l'))) cpTry)
        (.val (boolV false))
      have hbody_sub : subst' .anon (.recV .anon (.named "vl") body) (subst' (.named "vl") v body) =
          .ite (.binOp .eq (.val v) (.val tail))
            (.burn (seqE (.store (.val (locV l)) (.val (someV (locV node)))) (.val (boolV true)))
              cpSuccess (.load (.val (locV l'))) cpTry)
            (.val (boolV false)) := by
        simp [body]
      refine BigStep.app (BigStep.load (BigStep.val _ _) hl) (BigStep.recE _ _ _ _) ?_
      rw [hbody_sub]
      exact BigStep.iteFalse (BigStep.binOp (BigStep.val _ _) (BigStep.val _ _) heq_eval)
        (BigStep.val _ _)
    refine entails_trans ?_ (exists_intro _ (boolV false))
    refine entails_trans ?_ (exists_intro _ σ₂)
    refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
    refine entails_trans (later_intro _) (later_mono ?_)
    -- Erase `tail` from `inProg` and split off one `cpTry` from `inProgInvalid v inProg`!
    have hcard_split : (inProgInvalid v inProg).card =
        (inProgInvalid v (inProg.erase tail)).card + 1 :=
      inProgInvalid_erase_ne hmem_tail (Ne.symm hveq)
    have hcard_le' : (inProg.erase tail).card ≤ n :=
      (Multiset.card_le_card (Multiset.erase_le tail inProg)).trans hle
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v' tail))))))))
        (iSep (ownHeapAuth σ₁.heap) (ownCPAuth σ₁.callPerms)) =
      iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {tail}))
        (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
          (iSep (stateInterp σ₁)
            (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
              (iSep (iSep (pointsTo l v) (iSep (isList xs v)
                (iSep (pointsTo l' (intV n)) (iLater (P xs)))))
                (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (iSep (iPure (inProg.card ≤ n)) (pointsTo node (.pairV v' tail))))))))) by
      rw [stateInterp_eq]; ac_rfl]
    refine fupd_bind (entails_trans (sep_mono (fupd_inProg_erase ∅ γ inProg tail)
      (entails_refl _)) (fupd_frame_r ∅ ∅ _ _)) ?_
    refine entails_trans ?_ (fupd_intro ∅ _)
    rw [hcard_split]
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (ownCPFrag_replicate_add _ 1 cpTry).mp (entails_refl _))) ?_
    rw [Multiset.replicate_one]
    rw [show iSep (ownInProgAuth γ (inProg.erase tail))
        (iSep (iSep (ownCPFrag
              (Multiset.replicate (inProgInvalid v (inProg.erase tail)).card cpTry))
            (ownCPFrag ({cpTry} : Multiset CP)))
          (iSep (stateInterp σ₁)
            (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
              (iSep (iSep (pointsTo l v) (iSep (isList xs v)
                (iSep (pointsTo l' (intV n)) (iLater (P xs)))))
                (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (iSep (iPure (inProg.card ≤ n)) (pointsTo node (.pairV v' tail))))))))) =
      iSep (stateInterp σ₂)
        (iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
            (iSep (iSep (pointsTo l v) (iSep (isList xs v)
              (iSep (ownInProgAuth γ (inProg.erase tail))
                (iSep (pointsTo l' (intV n))
                  (ownCPFrag
                    (Multiset.replicate (inProgInvalid v (inProg.erase tail)).card cpTry))))))
              (iLater (P xs))))
          (iSep (iSep U (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (ownCPFrag ({cpTry} : Multiset CP))))
            (iSep (iPure (inProg.card ≤ n)) (pointsTo node (.pairV v' tail))))) by ac_rfl]
    refine sep_mono (entails_refl _) ?_
    have hreclose : Entails
        (iSep (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ (inProg.erase tail))
            (iSep (pointsTo l' (intV n))
              (ownCPFrag
                (Multiset.replicate (inProgInvalid v (inProg.erase tail)).card cpTry))))))
          (iLater (P xs)))
        (iLater (stackInv P l l' γ)) := by
      refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
      refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
      unfold stackInv
      refine entails_trans ?_ (exists_intro _ xs)
      refine sep_mono ?_ (entails_refl _)
      unfold stackInvBody
      refine entails_trans ?_ (exists_intro _ v)
      refine entails_trans ?_ (exists_intro _ n)
      refine entails_trans ?_ (exists_intro _ (inProg.erase tail))
      refine sep_mono (entails_refl _) (sep_mono (entails_refl _)
        (sep_mono (entails_refl _) (sep_mono (entails_refl _) (pure_sep_intro hcard_le'))))
    refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
      (wand_elim_l _ _)) (sep_elim_l _ _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    exact entails_trans (sep_elim_r _ _)
      (entails_trans (pure_sep_intro rfl) (or_intro_right _ _))

/-! ### Figure 16 (`pushInner_spec`) and Figure 17 (`stackPush_spec`) -/

/-- Figure 16 specification for `push_inner p v`, proved via Löb induction:
`isStack N P p ∗ (∀ xs, P xs -∗ |={⊤ \ N}=> P (v :: xs) ∗ Ψ #()) ∗ ◯ [CP_TRY] ∗ ◯ [CP_SUCCESS]
 ⊢ wp ⊤ (push_inner p v) (fun r => ⌜r = #()⌝ ∗ Ψ #())`. -/
public theorem pushInner_spec {N : Mask} (P : List Val → IProp) (p v : Val) (Ψ : Val → IProp) :
    let U : IProp := iForall fun xs =>
      iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) (Ψ unitV)))
    Entails
      (iSep (isStack N P p)
        (iSep U (iSep (ownCPFrag ({cpTry} : Multiset CP))
          (ownCPFrag ({cpSuccess} : Multiset CP)))))
      (wp Set.univ (.app (.app (.val pushInnerVal) (.val p)) (.val v))
        (fun r => iSep (iPure (r = unitV)) (Ψ unitV))) := by
  intro U
  -- Prove universally quantified over `p`, `v`, `Ψ` by Löb induction so recursive retry matches!
  let Goal : IProp :=
    iForall fun p => iForall fun v => iForall fun Ψ : Val → IProp =>
      iWand
        (iSep (isStack N P p)
          (iSep (iForall fun xs =>
              iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) (Ψ unitV))))
            (iSep (ownCPFrag ({cpTry} : Multiset CP))
              (ownCPFrag ({cpSuccess} : Multiset CP)))))
        (wp Set.univ (.app (.app (.val pushInnerVal) (.val p)) (.val v))
          (fun r => iSep (iPure (r = unitV)) (Ψ unitV)))
  have hGoal : ValidIProp Goal := by
    refine loeb_valid (forall_intro fun p => forall_intro fun v => forall_intro fun Ψ =>
      wand_intro ?_)
    let Uv : IProp := iForall fun xs =>
      iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) (Ψ unitV)))
    let Post : Val → IProp := fun r => iSep (iPure (r = unitV)) (Ψ unitV)
    -- Duplicate `isStack` so one copy survives for the recursive retry!
    refine entails_trans
      (sep_mono (entails_refl _) (sep_mono (isStack_dup N P p) (entails_refl _))) ?_
    rw [show iSep (iLater Goal)
        (iSep (iSep (isStack N P p) (isStack N P p))
          (iSep Uv (iSep (ownCPFrag ({cpTry} : Multiset CP))
            (ownCPFrag ({cpSuccess} : Multiset CP))))) =
      iSep (isStack N P p)
        (iSep (iLater Goal)
          (iSep (isStack N P p)
            (iSep Uv (iSep (ownCPFrag ({cpTry} : Multiset CP))
              (ownCPFrag ({cpSuccess} : Multiset CP)))))) by ac_rfl]
    -- Unpack one copy of `isStack`.
    refine entails_trans (sep_exists_left _ _) (exists_elim fun mb => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun l => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun l' => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun γ => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun N_mb => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun i_s => ?_)
    refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hp => ?_)
    rcases hp with ⟨rfl, hinf_mb, hsub_mb, his_N, _⟩
    -- Duplicate `knowInv i_s`: one copy for registration, one copy for manual CAS!
    refine entails_trans
      (sep_mono (sep_mono (entails_refl _) (knowInv_dup i_s _)) (entails_refl _)) ?_
    -- Beta-reduce `pushInnerVal ((mb, l), l') v`.
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appL .hole v))
        (.app (.val pushInnerVal) (.val (.pairV (.pairV mb (locV l)) (locV l')))) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_beta Set.univ (.named "push_inner") (.named "p") _ _ _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_rec Set.univ .anon (.named "v") _ _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_beta Set.univ .anon (.named "v") _ v Post)
    refine later_mono ?_
    conv => arg 2; arg 2; simp
    -- Burn `cpTry` into `3` copies of `cpPut`.
    rw [show iSep (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ)) (knowInv i_s (stackInv P l l' γ))))
        (iSep (iLater Goal)
          (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
            (iSep Uv (iSep (ownCPFrag ({cpTry} : Multiset CP))
              (ownCPFrag ({cpSuccess} : Multiset CP)))))) =
      iSep (ownCPFrag ({cpTry} : Multiset CP))
        (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep (iLater Goal)
                (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                  (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP)))))))) by ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
      (wp_burn_nat Set.univ _ 3 (by decide : cpPut < cpTry) Post)
    -- Split `3 * cpPut` into `1 + 1 + 1`, burn 1st `cpPut` into `6` copies of `cpMailboxStep`!
    refine entails_trans (sep_mono (entails_refl _)
      (entails_trans (ownCPFrag_replicate_add 1 2 cpPut).mp
        (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 cpPut).mp))) ?_
    rw [Multiset.replicate_one]
    rw [show iSep (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep (iLater Goal)
                (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                  (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP))))))))
        (iSep (ownCPFrag ({cpPut} : Multiset CP))
          (iSep (ownCPFrag ({cpPut} : Multiset CP)) (ownCPFrag ({cpPut} : Multiset CP)))) =
      iSep (ownCPFrag ({cpPut} : Multiset CP))
        (iSep (ownCPFrag ({cpPut} : Multiset CP))
          (iSep (ownCPFrag ({cpPut} : Multiset CP))
            (iSep (isMailbox N_mb N P mb)
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) by ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
      (wp_burn_nat Set.univ _ 6 (by decide : cpMailboxStep < cpPut) Post)
    -- Split `6 * cpMailboxStep` into `1 + 1 + 1 + 1 + 1 + 1`.
    refine entails_trans (sep_mono (entails_refl _)
      (entails_trans (ownCPFrag_replicate_add 1 5 cpMailboxStep).mp
        (sep_mono (entails_refl _) (entails_trans (ownCPFrag_replicate_add 1 4 cpMailboxStep).mp
          (sep_mono (entails_refl _) (entails_trans (ownCPFrag_replicate_add 1 3 cpMailboxStep).mp
            (sep_mono (entails_refl _) (entails_trans (ownCPFrag_replicate_add 1 2 cpMailboxStep).mp
              (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 cpMailboxStep).mp))))))))) ?_
    rw [Multiset.replicate_one]
    -- Unpack `let: "mailbox" := Fst (Fst p)`, burn 1st `cpMailboxStep`.
    refine entails_trans ?_
      (wp_bind Set.univ
        (.cons (.appR (lamE (.named "mailbox") _) (.cons (.fst .hole))))
        (.fst (.val (.pairV (.pairV mb (locV l)) (locV l')))) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ (.pairV mb (locV l)) (locV l') _)
    refine later_mono ?_
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "mailbox") _) .hole))
        (.fst (.val (.pairV mb (locV l)))) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ mb (locV l) _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "mailbox" mb _ Post)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    -- Helper shorthand for remaining context after burning 3 unpack steps:
    refine entails_trans (sep_comm_entails _ _) ?_
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Unpack `let: "s" := Snd (Fst p)`, burn 2nd `cpMailboxStep`.
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "s") _) (.cons (.snd .hole))))
        (.fst (.val (.pairV (.pairV mb (locV l)) (locV l')))) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ (.pairV mb (locV l)) (locV l') _)
    refine later_mono ?_
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "s") _) .hole))
        (.snd (.val (.pairV mb (locV l)))) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_snd Set.univ mb (locV l) _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "s" (locV l) _ Post)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Unpack `let: "ln" := Snd p`, burn 3rd `cpMailboxStep`.
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "ln") _) .hole))
        (.snd (.val (.pairV (.pairV mb (locV l)) (locV l')))) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_snd Set.univ (.pairV mb (locV l)) (locV l') _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "ln" (locV l') _ Post)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    refine entails_trans (sep_assoc_left _ _ _) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Call `mailboxPutVal mb v` inside `.case`!
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.case .hole _ _))
        (.app (.app (.val mailboxPutVal) (.val mb)) (.val v)) Post)
    rw [show iSep (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (ownCPFrag ({cpMailboxStep} : Multiset CP))))
        (iSep (ownCPFrag ({cpPut} : Multiset CP))
          (iSep (ownCPFrag ({cpPut} : Multiset CP))
            (iSep (isMailbox N_mb N P mb)
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) =
      iSep (iSep (isMailbox N_mb N P mb) (iSep Uv (ownCPFrag ({cpPut} : Multiset CP))))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (iLater Goal)
                      (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                        (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) by ac_rfl]
    refine entails_trans (sep_mono (mailboxPut_spec hinf_mb P mb v (Ψ unitV)) (entails_refl _)) ?_
    refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun mres => ?_)
    -- Case split on `mres = NONE` (helped!) vs `mres = SOME v` (fall back to linked list!).
    refine entails_trans (sep_comm_entails _ _) ?_
    refine wand_elim_r_of (or_elim ?_ ?_)
    · -- Helped (`mres = noneV`, got `Ψ #()`): return `#()`!
      refine pure_elim fun hm => wand_intro ?_
      subst hm
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_case_inl Set.univ unitV _ _ Post)
      refine later_mono ?_
      refine entails_trans ?_
        (wp_bind Set.univ (.cons (.appL .hole unitV)) (lamE .anon (.val unitV)) Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_rec Set.univ .anon .anon (.val unitV) _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_beta Set.univ .anon .anon (.val unitV) unitV Post)
      refine later_mono ?_
      refine entails_trans (sep_elim_l _ _) ?_
      exact entails_trans (pure_sep_intro rfl) (wp_val Set.univ unitV Post)
    · -- Unhelped (`mres = someV v`, recovered `Uv`): execute linked-list push!
      refine pure_elim fun hm => wand_intro ?_
      subst hm
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_case_inr Set.univ v _ _ Post)
      refine later_mono ?_
      refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole v)) _ Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_rec Set.univ .anon (.named "v'") _ _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_beta Set.univ .anon (.named "v'") _ v Post)
      refine later_mono ?_
      conv => arg 2; arg 2; simp
      -- Burn 4th `cpMailboxStep`.
      rw [show iSep Uv
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
                (iSep (ownCPFrag ({cpPut} : Multiset CP))
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (knowInv i_s (stackInv P l l' γ))
                      (iSep (iLater Goal)
                        (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                          (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) =
        iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
                (iSep (ownCPFrag ({cpPut} : Multiset CP))
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (iLater Goal)
                      (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                        (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) by ac_rfl]
      refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
      refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
      refine sep_mono (entails_refl _) (later_mono ?_)
      -- Step A (AtomicBlock 1): `let: "tail" := AtomicBlock ("ln" ← !"ln" + #1 ;; !"s") in ...`
      refine entails_trans ?_
        (wp_bind Set.univ (.cons (.appR (lamE (.named "tail") _) .hole)) _ Post)
      refine entails_trans (sep_mono (wp_stack_register (P := P) (l := l) (l' := l') (γ := γ)
        (i_s := i_s)) (entails_refl _)) ?_
      refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun tail => ?_)
      refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun htail_shape => ?_)
      have htail_unb : tail.isUnboxed = true := by
        rcases htail_shape with rfl | ⟨_, rfl⟩ <;> rfl
      refine entails_trans (later_intro _) ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_let_val Set.univ "tail" tail _ Post)
      refine later_mono (later_mono ?_)
      conv => arg 2; arg 2; simp
      -- Burn 5th `cpMailboxStep`.
      rw [show iSep (ownInProgFrag γ {tail})
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP))))))))) =
        iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownInProgFrag γ {tail})
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP))))))))) by ac_rfl]
      refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
      refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
      refine sep_mono (entails_refl _) (later_mono ?_)
      -- Step B: `let: "new" := SOME (ref (v, tail)) in ...`
      refine entails_trans ?_
        (wp_bind Set.univ
          (.cons (.appR (lamE (.named "new") _)
            (.cons (.injR (.cons (.allocR (.val (intV 1)) .hole))))))
          (.pair (.val v) (.val tail)) Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_pair Set.univ v tail _)
      refine later_mono ?_
      refine entails_trans ?_
        (wp_bind Set.univ (.cons (.appR (lamE (.named "new") _) (.cons (.injR .hole))))
          (refE (.val (.pairV v tail))) Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_alloc_one Set.univ (.pairV v tail) _)
      refine later_mono (forall_intro fun node => wand_intro ?_)
      refine entails_trans ?_
        (wp_bind Set.univ (.cons (.appR (lamE (.named "new") _) .hole))
          (someE (.val (locV node))) Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_injR Set.univ (locV node) _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_let_val Set.univ "new" (someV (locV node)) _ Post)
      refine later_mono (later_mono ?_)
      conv => arg 2; arg 2; simp
      -- Burn 6th `cpMailboxStep`.
      rw [show iSep (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownInProgFrag γ {tail})
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Uv (ownCPFrag ({cpSuccess} : Multiset CP)))))))))
          (pointsTo node (.pairV v tail)) =
        iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep Uv (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                (iSep (ownInProgFrag γ {tail}) (pointsTo node (.pairV v tail))))))
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (iLater Goal) (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))))) by
        ac_rfl]
      refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
      refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
      refine sep_mono (entails_refl _) (later_mono ?_)
      -- Step C (AtomicBlock 2): manual CAS via `wp_push_cas`!
      refine entails_trans ?_ (wp_bind Set.univ (.cons (.ite .hole _ _)) _ Post)
      refine entails_trans (sep_mono (wp_push_cas his_N htail_unb Ψ) (entails_refl _)) ?_
      refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun cres => ?_)
      refine entails_trans (sep_comm_entails _ _) ?_
      refine wand_elim_r_of (or_elim ?_ ?_)
      · -- CAS succeeded (`cres = #true`, got `Ψ #()`): return `#()`!
        refine pure_elim fun hc => wand_intro ?_
        subst hc
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_ite_true Set.univ (.val unitV) _ Post)
        refine later_mono ?_
        refine entails_trans (sep_elim_l _ _) ?_
        exact entails_trans (pure_sep_intro rfl) (wp_val Set.univ unitV Post)
      · -- CAS failed (`cres = #false`, got `Uv ∗ ◯ [cpSuccess] ∗ ◯ [cpTry]`): burn `cpPut` and
        -- apply Löb induction hypothesis `▷ Goal` to retry `push_inner p v`!
        refine pure_elim fun hc => wand_intro ?_
        subst hc
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_ite_false Set.univ (.val unitV) _ Post)
        refine later_mono ?_
        rw [show iSep (iSep Uv (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
              (ownCPFrag ({cpTry} : Multiset CP))))
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (iLater Goal) (isStack N P (.pairV (.pairV mb (locV l)) (locV l'))))) =
          iSep (ownCPFrag ({cpPut} : Multiset CP))
            (iSep (iLater Goal)
              (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                (iSep Uv (iSep (ownCPFrag ({cpTry} : Multiset CP))
                  (ownCPFrag ({cpSuccess} : Multiset CP)))))) by ac_rfl]
        refine entails_trans (sep_mono (entails_refl _)
          (entails_trans (sep_mono (entails_refl _) (later_intro _))
            (entails_trans (later_sep_equiv _ _).mpr (later_mono ?_))))
          (wp_burn_zero Set.univ _ (by decide : 0 < cpPut) Post)
        -- Inside `▷`: apply `Goal` to `p`, `v`, `Ψ`!
        refine entails_trans (sep_mono
          (entails_trans (forall_elim _ (.pairV (.pairV mb (locV l)) (locV l')))
            (entails_trans (forall_elim _ v) (forall_elim _ Ψ)))
          (entails_refl _)) ?_
        exact wand_elim_l _ _
  -- Instantiate `hGoal` at `p`, `v`, `Ψ`.
  refine entails_trans (sep_true_left_intro _) ?_
  exact entails_trans (sep_mono (entails_trans hGoal
    (entails_trans (forall_elim _ p) (entails_trans (forall_elim _ v) (forall_elim _ Ψ))))
    (entails_refl _)) (wand_elim_l _ _)

/-- Figure 14 & Figure 17 specification for `stack_push s v`:
`isStack N P s ∗ (∀ xs, P xs -∗ |={⊤ \ N}=> P (v :: xs) ∗ Ψ #()) ∗ ◯ [STACK_OP]
 ⊢ wp ⊤ (stack_push s v) (fun r => ⌜r = #()⌝ ∗ Ψ #())`. -/
public theorem stackPush_spec {N : Mask} (P : List Val → IProp) (s v : Val) (Ψ : Val → IProp) :
    let U : IProp := iForall fun xs =>
      iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) (Ψ unitV)))
    Entails
      (iSep (isStack N P s) (iSep U (ownCPFrag ({stackOp} : Multiset CP))))
      (wp Set.univ (.app (.app (.val stackPushVal) (.val s)) (.val v))
        (fun r => iSep (iPure (r = unitV)) (Ψ unitV))) := by
  intro U
  let Post : Val → IProp := fun r => iSep (iPure (r = unitV)) (Ψ unitV)
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appL .hole v)) (.app (.val stackPushVal) (.val s)) Post)
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ (.named "push") (.named "s") _ s _)
  refine later_mono ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_rec Set.univ .anon (.named "v") _ _)
  refine later_mono ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ .anon (.named "v") _ v Post)
  refine later_mono ?_
  conv => arg 2; arg 2; simp
  -- Burn `stackOp` into `2` `stackOpPrev`, then `1` `cpTry` + `1` `cpSuccess` (Figure 17).
  rw [show iSep (isStack N P s) (iSep U (ownCPFrag ({stackOp} : Multiset CP))) =
    iSep (ownCPFrag ({stackOp} : Multiset CP)) (iSep (isStack N P s) U) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 2 (by decide : stackOpPrev < stackOp) Post)
  refine entails_trans (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 stackOpPrev).mp) ?_
  rw [Multiset.replicate_one]
  rw [show iSep (iSep (isStack N P s) U)
      (iSep (ownCPFrag ({stackOpPrev} : Multiset CP)) (ownCPFrag ({stackOpPrev} : Multiset CP))) =
    iSep (ownCPFrag ({stackOpPrev} : Multiset CP))
      (iSep (ownCPFrag ({stackOpPrev} : Multiset CP)) (iSep (isStack N P s) U)) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 1 (by decide : cpTry < stackOpPrev) Post)
  rw [Multiset.replicate_one]
  rw [show iSep (iSep (ownCPFrag ({stackOpPrev} : Multiset CP)) (iSep (isStack N P s) U))
      (ownCPFrag ({cpTry} : Multiset CP)) =
    iSep (ownCPFrag ({stackOpPrev} : Multiset CP))
      (iSep (isStack N P s) (iSep U (ownCPFrag ({cpTry} : Multiset CP)))) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 1 (by decide : cpSuccess < stackOpPrev) Post)
  rw [Multiset.replicate_one]
  rw [show iSep (iSep (isStack N P s) (iSep U (ownCPFrag ({cpTry} : Multiset CP))))
      (ownCPFrag ({cpSuccess} : Multiset CP)) =
    iSep (isStack N P s) (iSep U (iSep (ownCPFrag ({cpTry} : Multiset CP))
      (ownCPFrag ({cpSuccess} : Multiset CP)))) by ac_rfl]
  exact pushInner_spec P s v Ψ

end Papers.arxiv_2212_14126
