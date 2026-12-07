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

public import Papers.arxiv_2212_14126.ConcurrentStack

/-!
# Concurrent Stack with Helping: `pop_inner` and `stack_pop`

This module completes the concurrent stack case study from Chapter 4 of `arXiv:2212.14126`
(Figure 14) by formalizing and verifying `pop_inner` and `stack_pop`, discharging the footnote in
Section 4 where `pop` was left admitted in the companion Coq development.

## Main definitions

- `popInnerVal`, `stackPopVal` (**Figure 14**): concrete HeapLang^< implementations of the
  helping-enabled concurrent stack `pop` operation with explicit `Burn` and `AtomicBlock` steps.

## Main results

- `enoughBurnsVal_popInner`, `enoughBurnsVal_stackPop`: syntactic burn-check witnesses
  (`enoughBurnsVal = true`).
- `popInner_spec`: Löb-inductive proof of `pop_inner` with helping (`mailboxGet_spec`),
  registration (`wp_stack_register`), empty/non-empty atomic pop blocks, compensation burns, and
  compensation withdrawal on interference.
- `stackPop_spec` (**Figure 14**): modular client-facing HoCAP specification for `stack_pop s`
  requiring only `◯ [STACK_OP]`.
-/

public section

namespace Papers.arxiv_2212_14126

local instance instStdAssocIPropPop : Std.Associative iSep where
  assoc := iSep_assoc

local instance instStdCommIPropPop : Std.Commutative iSep where
  comm := iSep_comm

/-- Local `Inhabited Val` witness used for `later_exists_equiv`. -/
local instance instInhabitedValPop : Inhabited Val := ⟨unitV⟩

/-- Erasing `v` itself from `in_progress` leaves the count of invalidated entries (`x ≠ v`)
unchanged. -/
private theorem inProgInvalid_erase_self (v : Val) (M : Multiset Val) :
    (inProgInvalid v (M.erase v)).card = (inProgInvalid v M).card := by
  by_cases h : v ∈ M
  · have hadd : M.erase v + {v} = M := by
      rw [add_comm]
      exact Multiset.cons_erase h
    have heq := inProgInvalid_add_self v (M.erase v)
    rw [hadd] at heq
    exact heq.symm
  · rw [Multiset.erase_of_notMem h]

/-! ### HeapLang^< `pop_inner` and `stack_pop` implementations (Figure 14) -/

/-- Inner recursive pop function `pop_inner` (Chapter 4 / Figure 14): attempts helping via
`mailboxGetVal`; if unhelped, registers via `AtomicBlock ("ln" ← !"ln" + #1 ;; !"s")` and
attempts an atomic empty or non-empty pop, burning `CP_SUCCESS` into `!"ln"` copies of `CP_TRY`
on non-empty pop and retrying on interference using the compensated `CP_TRY` permission. -/
@[expose] public def popInnerVal : Val :=
  .recV (.named "pop_inner") (.named "p")
    (.burn
      (.burn
        (letE "mailbox" (.fst (.fst (.var "p")))
          (burnZeroE cpMailboxStep
            (letE "s" (.snd (.fst (.var "p")))
              (burnZeroE cpMailboxStep
                (letE "ln" (.snd (.var "p"))
                  (burnZeroE cpMailboxStep
                    (.case (.app (.val mailboxGetVal) (.var "mailbox"))
                      (lamE .anon
                        (burnZeroE cpMailboxStep
                          (letE "head"
                            (.atomicBlock
                              (seqE
                                (.store (.var "ln")
                                  (.binOp .plus (.load (.var "ln")) (.val (intV 1))))
                                (.load (.var "s"))))
                            (burnZeroE cpMailboxStep
                              (.case (.var "head")
                                (lamE .anon
                                  (burnZeroE cpMailboxStep
                                    (.ite
                                      (.atomicBlock
                                        (letE "vl" (.load (.var "s"))
                                          (.ite (.binOp .eq (.var "vl") noneE)
                                            (.val (boolV true))
                                            (.val (boolV false)))))
                                      noneE
                                      (burnZeroE cpPut
                                        (.app (.var "pop_inner") (.var "p"))))))
                                (lamE (.named "node")
                                  (burnZeroE cpMailboxStep
                                    (.case
                                      (.atomicBlock
                                        (letE "vl" (.load (.var "s"))
                                          (.ite
                                            (.binOp .eq (.var "vl") (someE (.var "node")))
                                            (.burn
                                              (seqE
                                                (.store (.var "s") (.snd (.load (.var "node"))))
                                                (someE (.fst (.load (.var "node")))))
                                              cpSuccess (.load (.var "ln")) cpTry)
                                            noneE)))
                                      (lamE .anon
                                        (burnZeroE cpPut
                                          (.app (.var "pop_inner") (.var "p"))))
                                      (lamE (.named "x")
                                        (someE (.var "x")))))))))))
                      (lamE (.named "v")
                        (someE (.var "v"))))))))))
        cpPut (.val (intV 6)) cpMailboxStep)
      cpTry (.val (intV 3)) cpPut)

/-- Client-facing `stack_pop` wrapper (Figure 14): burns `STACK_OP` into `CP_TRY` and
`CP_SUCCESS` before invoking `pop_inner`. -/
@[expose] public def stackPopVal : Val :=
  .recV (.named "pop") (.named "s")
    (.burn
      (.burn
        (.burn
          (.app (.val popInnerVal) (.var "s"))
          stackOpPrev (.val (intV 1)) cpSuccess)
        stackOpPrev (.val (intV 1)) cpTry)
      stackOp (.val (intV 2)) stackOpPrev)

/-- Syntactic burn check for `popInnerVal`. -/
public theorem enoughBurnsVal_popInner : enoughBurnsVal popInnerVal = true := by rfl

/-- Syntactic burn check for `stackPopVal`. -/
public theorem enoughBurnsVal_stackPop : enoughBurnsVal stackPopVal = true := by rfl

/-! ### AtomicBlock 2a: Empty-stack pop attempt (`head = NONE`) -/

/-- Atomic empty-stack check inside `pop_inner`:
- If `l` still holds `NONE`, then `xs = []`; removes registration `◯ [NONE]`, executes the
  empty-stack HoCAP update `Upop_nil`, and returns `#true` with `Ψ NONE`.
- If `l` changed (`v ≠ NONE`), removes registration `◯ [NONE]`, withdraws one compensating
  `CP_TRY` from `stackInv`, and returns `#false` with `Upop ∗ ◯ [CP_TRY]` for retry. -/
private theorem wp_pop_empty {N : Mask} {P : List Val → IProp}
    {l l' : Loc} {γ : GName} {i_s : InvId} (hi_s : i_s ∈ N)
    (Ψ : Val → IProp) (Upop : IProp)
    (huse_nil : Entails Upop
      (iWand (P []) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P []) (Ψ noneV))))) :
    let e_emp : Expr :=
      letE "vl" (.load (.val (locV l)))
        (.ite (.binOp .eq (.var "vl") noneE) (.val (boolV true)) (.val (boolV false)))
    Entails
      (iSep (knowInv i_s (stackInv P l l' γ))
        (iSep Upop (ownInProgFrag γ {noneV})))
      (wp Set.univ (.atomicBlock e_emp)
        (fun res =>
          iOr (iSep (iPure (res = boolV true)) (Ψ noneV))
              (iSep (iPure (res = boolV false))
                (iSep Upop (ownCPFrag ({cpTry} : Multiset CP)))))) := by
  intro e_emp
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = boolV true)) (Ψ noneV))
        (iSep (iPure (res = boolV false))
          (iSep Upop (ownCPFrag ({cpTry} : Multiset CP))))
  have hmask_sub : Set.univ \ N ⊆ Set.univ \ {i_s} := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hx ⊢
    intro heq; exact hx (heq ▸ hi_s)
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_s}) (isAtomic_atomicBlock e_emp) Post)
  refine entails_trans (sep_mono (inv_open (Set.mem_univ i_s) _) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro (Set.univ \ {i_s}) _ _)
  -- Open `▷ stackInv` into timeless `stackInvBody` and `▷ (P xs)` without unfolding the wand.
  have hopen : Entails (iLater (stackInv P l l' γ))
      (iLater (iExists fun xs => iSep (stackInvBody l l' γ xs) (P xs))) := by
    rw [stackInv_eq]; exact entails_refl _
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_trans hopen (later_exists_equiv _).mp)
    (entails_refl _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun xs => ?_)
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans
    (fupd_strip_later_timeless (isTimeless_stackInvBody l l' γ xs) (Set.univ \ {i_s}) _)
    (fupd_mono _ _ ?_)
  rw [stackInvBody_eq]
  refine entails_trans (sep_exists_left _ _) (exists_elim fun v => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun n => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun inProg => ?_)
  let Close : IProp := iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue)
  -- Extract `inProg.card ≤ n` and `noneV ∈ inProg`.
  refine pure_extract (entails_trans (sep_elim_l _ _)
    (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _) (sep_elim_l _ _))))))
    fun hle => ?_
  have hmem_ent : Entails
      (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep Close (iSep Upop (ownInProgFrag γ {noneV})))))
      (iPure ({noneV} ≤ inProg)) := by
    rw [show iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep Close (iSep Upop (ownInProgFrag γ {noneV})))) =
      iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {noneV}))
        (iSep (pointsTo l v) (iSep (isList xs v) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
              (iSep (iLater (P xs)) (iSep Close Upop))))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownInProg_auth_frag_valid γ inProg {noneV})
  refine pure_extract hmem_ent fun hsub_none => ?_
  have hmem_none : noneV ∈ inProg := Multiset.singleton_le.mp hsub_none
  refine wp_atomicBlock (Set.univ \ {i_s}) e_emp _ _ (fun σ₁ => ?_)
  let LHS : IProp :=
    iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
      (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
        (iSep (iPure (inProg.card ≤ n))
          (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
      (iSep (iLater (P xs)) (iSep Close (iSep Upop (ownInProgFrag γ {noneV})))))
      (stateInterp σ₁)
  have hhl : Entails LHS (iPure (σ₁.heap.lookup l = some v)) := by
    rw [show LHS =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep Close (iSep Upop (ownInProgFrag γ {noneV})))))))))) by
      unfold LHS; rw [stateInterp_eq]; ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l v)
  refine pure_extract hhl fun hl => ?_
  by_cases hveq : v = noneV
  · -- SUCCESS (`v = noneV`): extract `xs = []`, execute `Upop_nil`, return `#true` with `Ψ NONE`!
    subst hveq
    have hxs_nil : Entails LHS (iPure (xs = [])) :=
      entails_trans (sep_elim_l _ _) (entails_trans (sep_elim_l _ _)
        (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_l _ _)
          (isList_none_eq_nil xs))))
    refine pure_extract hxs_nil fun hxs => ?_
    subst hxs
    have hbig : BigStep e_emp σ₁ (boolV true) σ₁ := by
      have heq_eval : binOpEval .eq noneV noneV = some (boolV true) :=
        binOpEval_eq_self isUnboxed_noneV
      let body := Expr.ite (.binOp .eq (.var "vl") noneE) (.val (boolV true)) (.val (boolV false))
      have hsub : subst' .anon (.recV .anon (.named "vl") body) (subst' (.named "vl") noneV body) =
          .ite (.binOp .eq (.val noneV) noneE) (.val (boolV true)) (.val (boolV false)) := by
        simp [body]
      refine BigStep.app (BigStep.load (BigStep.val _ _) hl) (BigStep.recE _ _ _ _) ?_
      rw [hsub]
      exact BigStep.iteTrue (BigStep.binOp (BigStep.val _ _) (BigStep.val _ _) heq_eval)
        (BigStep.val _ _)
    refine entails_trans ?_ (exists_intro _ (boolV true))
    refine entails_trans ?_ (exists_intro _ σ₁)
    refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
    -- Move under `▷`, stripping `▷` from `P []`!
    rw [show iSep (iSep (iSep (pointsTo l noneV) (iSep (isList [] noneV)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry)))))))
        (iSep (iLater (P [])) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep Upop (ownInProgFrag γ {noneV})))))
        (stateInterp σ₁) =
      iSep (iLater (P []))
        (iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {noneV}))
          (iSep (stateInterp σ₁)
            (iSep Upop
              (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                (iSep (pointsTo l noneV) (iSep (isList [] noneV)
                  (iSep (pointsTo l' (intV n))
                    (iSep (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry))
                      (iPure (inProg.card ≤ n)))))))))) by ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    -- Erase `noneV` from `inProg`.
    refine fupd_bind (entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono (fupd_inProg_erase ∅ γ inProg noneV) (entails_refl _))
        (fupd_frame_r ∅ ∅ _ _))) (fupd_frame_l ∅ ∅ _ _)) ?_
    refine entails_trans ?_ (fupd_intro ∅ _)
    have hcard_le' : (inProg.erase noneV).card ≤ n :=
      (Multiset.card_le_card (Multiset.erase_le noneV inProg)).trans hle
    have hinv_eq : (inProgInvalid noneV (inProg.erase noneV)).card =
        (inProgInvalid noneV inProg).card :=
      inProgInvalid_erase_self noneV inProg
    rw [show iSep (P [])
        (iSep (ownInProgAuth γ (inProg.erase noneV))
          (iSep (stateInterp σ₁)
            (iSep Upop
              (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                (iSep (pointsTo l noneV) (iSep (isList [] noneV)
                  (iSep (pointsTo l' (intV n))
                    (iSep (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry))
                      (iPure (inProg.card ≤ n)))))))))) =
      iSep (stateInterp σ₁)
        (iSep (iSep Upop (P []))
          (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
            (iSep (pointsTo l noneV) (iSep (isList [] noneV)
              (iSep (ownInProgAuth γ (inProg.erase noneV))
                (iSep (pointsTo l' (intV n))
                  (iSep (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry))
                    (iPure (inProg.card ≤ n))))))))) by ac_rfl]
    refine sep_mono (entails_refl _) ?_
    -- Execute `huse_nil` on `P []` at mask `Set.univ \ N ⊆ Set.univ \ {i_s}`!
    refine fupd_bind (entails_trans (sep_mono
      (entails_trans (sep_mono huse_nil (entails_refl _))
        (entails_trans (wand_elim_l _ _) (fupd_mask_mono hmask_sub _)))
      (entails_refl _)) (fupd_frame_r _ _ _ _)) ?_
    -- Re-close `stackInv P l l' γ` at `[]`, `noneV`, `n`, `inProg.erase noneV`.
    rw [show iSep (iSep (P []) (Ψ noneV))
        (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (pointsTo l noneV) (iSep (isList [] noneV)
            (iSep (ownInProgAuth γ (inProg.erase noneV))
              (iSep (pointsTo l' (intV n))
                (iSep (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry))
                  (iPure (inProg.card ≤ n)))))))) =
      iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (iSep (pointsTo l noneV) (iSep (isList [] noneV)
            (iSep (ownInProgAuth γ (inProg.erase noneV))
              (iSep (pointsTo l' (intV n))
                (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry))))))
            (P [])))
        (iSep (Ψ noneV) (iPure (inProg.card ≤ n))) by ac_rfl]
    have hreclose : Entails
        (iSep (iSep (pointsTo l noneV) (iSep (isList [] noneV)
          (iSep (ownInProgAuth γ (inProg.erase noneV))
            (iSep (pointsTo l' (intV n))
              (ownCPFrag (Multiset.replicate (inProgInvalid noneV inProg).card cpTry))))))
          (P []))
        (iLater (stackInv P l l' γ)) := by
      refine entails_trans ?_ (later_intro _)
      rw [stackInv_eq]
      refine entails_trans ?_ (exists_intro _ [])
      refine sep_mono ?_ (entails_refl _)
      rw [stackInvBody_eq]
      refine entails_trans ?_ (exists_intro _ noneV)
      refine entails_trans ?_ (exists_intro _ n)
      refine entails_trans ?_ (exists_intro _ (inProg.erase noneV))
      rw [hinv_eq]
      refine sep_mono (entails_refl _) (sep_mono (entails_refl _)
        (sep_mono (entails_refl _) (sep_mono (entails_refl _) (pure_sep_intro hcard_le'))))
    refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
      (wand_elim_l _ _)) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    exact entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_l _ _) (entails_trans (pure_sep_intro rfl) (or_intro_left _ _)))
  · -- FAILURE (`v ≠ noneV`): withdraw `cpTry` from `stackInv`, keep `Upop` intact!
    have hbig : BigStep e_emp σ₁ (boolV false) σ₁ := by
      have heq_eval : binOpEval .eq v noneV = some (boolV false) :=
        binOpEval_eq_ne_right isUnboxed_noneV hveq
      let body := Expr.ite (.binOp .eq (.var "vl") noneE) (.val (boolV true)) (.val (boolV false))
      have hsub : subst' .anon (.recV .anon (.named "vl") body) (subst' (.named "vl") v body) =
          .ite (.binOp .eq (.val v) noneE) (.val (boolV true)) (.val (boolV false)) := by
        simp [body]
      refine BigStep.app (BigStep.load (BigStep.val _ _) hl) (BigStep.recE _ _ _ _) ?_
      rw [hsub]
      exact BigStep.iteFalse (BigStep.binOp (BigStep.val _ _) (BigStep.val _ _) heq_eval)
        (BigStep.val _ _)
    refine entails_trans ?_ (exists_intro _ (boolV false))
    refine entails_trans ?_ (exists_intro _ σ₁)
    refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
    refine entails_trans (later_intro _) (later_mono ?_)
    have hcard_split : (inProgInvalid v inProg).card =
        (inProgInvalid v (inProg.erase noneV)).card + 1 :=
      inProgInvalid_erase_ne hmem_none (Ne.symm hveq)
    have hcard_le' : (inProg.erase noneV).card ≤ n :=
      (Multiset.card_le_card (Multiset.erase_le noneV inProg)).trans hle
    rw [show iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep Upop (ownInProgFrag γ {noneV})))))
        (stateInterp σ₁) =
      iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {noneV}))
        (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
          (iSep (stateInterp σ₁)
            (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
              (iSep (iSep (pointsTo l v) (iSep (isList xs v)
                (iSep (pointsTo l' (intV n)) (iLater (P xs)))))
                (iSep Upop (iPure (inProg.card ≤ n))))))) by ac_rfl]
    refine fupd_bind (entails_trans (sep_mono (fupd_inProg_erase ∅ γ inProg noneV)
      (entails_refl _)) (fupd_frame_r ∅ ∅ _ _)) ?_
    refine entails_trans ?_ (fupd_intro ∅ _)
    rw [hcard_split]
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (ownCPFrag_replicate_add _ 1 cpTry).mp (entails_refl _))) ?_
    rw [Multiset.replicate_one]
    rw [show iSep (ownInProgAuth γ (inProg.erase noneV))
        (iSep (iSep (ownCPFrag
              (Multiset.replicate (inProgInvalid v (inProg.erase noneV)).card cpTry))
            (ownCPFrag ({cpTry} : Multiset CP)))
          (iSep (stateInterp σ₁)
            (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
              (iSep (iSep (pointsTo l v) (iSep (isList xs v)
                (iSep (pointsTo l' (intV n)) (iLater (P xs)))))
                (iSep Upop (iPure (inProg.card ≤ n))))))) =
      iSep (stateInterp σ₁)
        (iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
            (iSep (iSep (pointsTo l v) (iSep (isList xs v)
              (iSep (ownInProgAuth γ (inProg.erase noneV))
                (iSep (pointsTo l' (intV n))
                  (ownCPFrag
                    (Multiset.replicate (inProgInvalid v (inProg.erase noneV)).card cpTry))))))
              (iLater (P xs))))
          (iSep (iSep Upop (ownCPFrag ({cpTry} : Multiset CP)))
            (iPure (inProg.card ≤ n)))) by ac_rfl]
    refine sep_mono (entails_refl _) ?_
    have hreclose : Entails
        (iSep (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ (inProg.erase noneV))
            (iSep (pointsTo l' (intV n))
              (ownCPFrag
                (Multiset.replicate (inProgInvalid v (inProg.erase noneV)).card cpTry))))))
          (iLater (P xs)))
        (iLater (stackInv P l l' γ)) := by
      refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
      refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
      rw [stackInv_eq]
      refine entails_trans ?_ (exists_intro _ xs)
      refine sep_mono ?_ (entails_refl _)
      rw [stackInvBody_eq]
      refine entails_trans ?_ (exists_intro _ v)
      refine entails_trans ?_ (exists_intro _ n)
      refine entails_trans ?_ (exists_intro _ (inProg.erase noneV))
      refine sep_mono (entails_refl _) (sep_mono (entails_refl _)
        (sep_mono (entails_refl _) (sep_mono (entails_refl _) (pure_sep_intro hcard_le'))))
    refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
      (wand_elim_l _ _)) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    exact entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_l _ _) (entails_trans (pure_sep_intro rfl) (or_intro_right _ _)))

/-! ### AtomicBlock 2b: Non-empty stack pop attempt (`head = SOME #node`) -/

/-- Atomic non-empty-stack CAS + compensation burn inside `pop_inner`:
- If `l` still holds `SOME #node`, then `xs = x :: tl` with `node ↦ (x, t)`; atomically burns
  `CP_SUCCESS` into `!"ln"` copies of `CP_TRY`, stores `l ← t`, executes `Upop_cons x tl`, and
  returns `SOME x` with `Ψ (SOME x)`.
- If `l` changed (`v ≠ SOME #node`), erases registration, withdraws one compensating `CP_TRY`
  from `stackInv`, and returns `NONE` with `Upop ∗ ◯ [CP_SUCCESS] ∗ ◯ [CP_TRY]`. -/
private theorem wp_pop_nonempty {N : Mask} {P : List Val → IProp}
    {l l' node : Loc} {γ : GName} {i_s : InvId} (hi_s : i_s ∈ N)
    (Ψ : Val → IProp) (Upop : IProp)
    (huse_cons : Entails Upop (iForall fun x => iForall fun tl =>
      iWand (P (x :: tl)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P tl) (Ψ (someV x)))))) :
    let e_pop : Expr :=
      letE "vl" (.load (.val (locV l)))
        (.ite (.binOp .eq (.var "vl") (someE (.val (locV node))))
          (.burn
            (seqE (.store (.val (locV l)) (.snd (.load (.val (locV node)))))
              (someE (.fst (.load (.val (locV node))))))
            cpSuccess (.load (.val (locV l'))) cpTry)
          noneE)
    Entails
      (iSep (knowInv i_s (stackInv P l l' γ))
        (iSep Upop
          (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (ownInProgFrag γ {someV (locV node)}))))
      (wp Set.univ (.atomicBlock e_pop)
        (fun res =>
          iOr (iSep (iPure (res = noneV))
                (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (ownCPFrag ({cpTry} : Multiset CP)))))
              (iExists fun x => iSep (iPure (res = someV x)) (Ψ (someV x))))) := by
  intro e_pop
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = noneV))
          (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (ownCPFrag ({cpTry} : Multiset CP)))))
        (iExists fun x => iSep (iPure (res = someV x)) (Ψ (someV x)))
  have hmask_sub : Set.univ \ N ⊆ Set.univ \ {i_s} := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff] at hx ⊢
    intro heq; exact hx (heq ▸ hi_s)
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_s}) (isAtomic_atomicBlock e_pop) Post)
  refine entails_trans (sep_mono (inv_open (Set.mem_univ i_s) _) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro (Set.univ \ {i_s}) _ _)
  -- Open `▷ stackInv` into timeless `stackInvBody` and `▷ (P xs)` without unfolding the wand.
  have hopen : Entails (iLater (stackInv P l l' γ))
      (iLater (iExists fun xs => iSep (stackInvBody l l' γ xs) (P xs))) := by
    rw [stackInv_eq]; exact entails_refl _
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_trans hopen (later_exists_equiv _).mp)
    (entails_refl _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun xs => ?_)
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans
    (fupd_strip_later_timeless (isTimeless_stackInvBody l l' γ xs) (Set.univ \ {i_s}) _)
    (fupd_mono _ _ ?_)
  rw [stackInvBody_eq]
  refine entails_trans (sep_exists_left _ _) (exists_elim fun v => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun n => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun inProg => ?_)
  let Close : IProp := iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue)
  -- Extract `inProg.card ≤ n` and `someV (locV node) ∈ inProg`.
  refine pure_extract (entails_trans (sep_elim_l _ _)
    (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_r _ _) (entails_trans (sep_elim_r _ _) (sep_elim_l _ _))))))
    fun hle => ?_
  have hmem_ent : Entails
      (iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep Close (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
          (ownInProgFrag γ {someV (locV node)}))))))
      (iPure ({someV (locV node)} ≤ inProg)) := by
    rw [show iSep (iSep (pointsTo l v) (iSep (isList xs v)
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep Close (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
          (ownInProgFrag γ {someV (locV node)}))))) =
      iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {someV (locV node)}))
        (iSep (pointsTo l v) (iSep (isList xs v) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
              (iSep (iLater (P xs)) (iSep Close
                (iSep Upop (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) by ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownInProg_auth_frag_valid γ inProg {someV (locV node)})
  refine pure_extract hmem_ent fun hsub_node => ?_
  have hmem_node : someV (locV node) ∈ inProg := Multiset.singleton_le.mp hsub_node
  refine wp_atomicBlock (Set.univ \ {i_s}) e_pop _ _ (fun σ₁ => ?_)
  let LHS : IProp :=
    iSep (iSep (iSep (pointsTo l v) (iSep (isList xs v)
      (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
        (iSep (iPure (inProg.card ≤ n))
          (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry)))))))
      (iSep (iLater (P xs)) (iSep Close
        (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
          (ownInProgFrag γ {someV (locV node)}))))))
      (stateInterp σ₁)
  have hhl : Entails LHS (iPure (σ₁.heap.lookup l = some v)) := by
    rw [show LHS =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l v))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep Close (iSep Upop
                  (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (ownInProgFrag γ {someV (locV node)}))))))))))) by
      unfold LHS; rw [stateInterp_eq]; ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l v)
  have hhl' : Entails LHS (iPure (σ₁.heap.lookup l' = some (intV n))) := by
    rw [show LHS =
      iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l' (intV n)))
        (iSep (ownCPAuth σ₁.callPerms) (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (iPure (inProg.card ≤ n))
            (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
              (iSep (iLater (P xs)) (iSep Close (iSep Upop
                (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (ownInProgFrag γ {someV (locV node)}))))))))))) by
      unfold LHS; rw [stateInterp_eq]; ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap l' (intV n))
  have hhcp : Entails LHS (iPure ({cpSuccess} ≤ σ₁.callPerms)) := by
    rw [show LHS =
      iSep (iSep (ownCPAuth σ₁.callPerms) (ownCPFrag ({cpSuccess} : Multiset CP)))
        (iSep (ownHeapAuth σ₁.heap) (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep Close
                  (iSep Upop (ownInProgFrag γ {someV (locV node)}))))))))))) by
      unfold LHS; rw [stateInterp_eq]; ac_rfl]
    exact entails_trans (sep_elim_l _ _) (ownCP_auth_frag_valid σ₁.callPerms {cpSuccess})
  refine pure_extract hhl fun hl => pure_extract hhl' fun hl' => pure_extract hhcp fun hcp_le => ?_
  have hcp_mem : cpSuccess ∈ σ₁.callPerms := Multiset.singleton_le.mp hcp_le
  by_cases hveq : v = someV (locV node)
  · -- SUCCESS (`v = SOME #node`): unpack `isList`, pop head node, burn compensation, run `Upop`!
    subst hveq
    -- Unpack `isList xs (someV (locV node))` into `x, tl, t` with `xs = x :: tl` & `node ↦ (x, t)`.
    rw [show iSep (iSep (iSep (pointsTo l (someV (locV node))) (iSep (isList xs (someV (locV node)))
        (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag
              (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry)))))))
        (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
          (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (ownInProgFrag γ {someV (locV node)}))))))
        (stateInterp σ₁) =
      iSep (isList xs (someV (locV node)))
        (iSep (pointsTo l (someV (locV node)))
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag
                  (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry))
                (iSep (iLater (P xs)) (iSep (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                  (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (iSep (ownInProgFrag γ {someV (locV node)}) (stateInterp σ₁))))))))))) by
      ac_rfl]
    refine entails_trans (sep_mono (isList_some_elim xs node) (entails_refl _)) ?_
    refine entails_trans (sep_exists_left _ _) (exists_elim fun x => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun tl => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun t => ?_)
    refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hxs => ?_)
    subst hxs
    -- Extract `l ≠ node` and `σ₁.heap.lookup node = some (x, t)`.
    let LHS2 : IProp :=
      iSep (iSep (pointsTo node (.pairV x t)) (isList tl t))
        (iSep (pointsTo l (someV (locV node)))
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag
                  (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry))
                (iSep (iLater (P (x :: tl))) (iSep Close
                  (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (iSep (ownInProgFrag γ {someV (locV node)}) (stateInterp σ₁)))))))))))
    have hne_ent : Entails LHS2 (iPure (l ≠ node)) := by
      rw [show LHS2 =
        iSep (iSep (pointsTo l (someV (locV node))) (pointsTo node (.pairV x t)))
          (iSep (isList tl t) (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag
                  (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry))
                (iSep (iLater (P (x :: tl))) (iSep Close
                  (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (iSep (ownInProgFrag γ {someV (locV node)}) (stateInterp σ₁))))))))))) by
        unfold LHS2; ac_rfl]
      exact entails_trans (sep_elim_l _ _) (pointsTo_ne l node _ _)
    have hnode_ent : Entails LHS2 (iPure (σ₁.heap.lookup node = some (.pairV x t))) := by
      rw [show LHS2 =
        iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo node (.pairV x t)))
          (iSep (ownCPAuth σ₁.callPerms) (iSep (isList tl t)
            (iSep (pointsTo l (someV (locV node)))
              (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
                (iSep (iPure (inProg.card ≤ n))
                  (iSep (ownCPFrag
                      (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry))
                    (iSep (iLater (P (x :: tl))) (iSep Close
                      (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                        (ownInProgFrag γ {someV (locV node)})))))))))))) by
        unfold LHS2; rw [stateInterp_eq]; ac_rfl]
      exact entails_trans (sep_elim_l _ _) (ownHeap_pointsTo_valid σ₁.heap node (.pairV x t))
    refine pure_extract hne_ent fun hne_lnode => pure_extract hnode_ent fun hnode => ?_
    let σ_burn : State := σ₁.burnCallPerm cpSuccess n cpTry
    let σ₂ : State := { σ_burn with heap := σ_burn.heap.insert l t }
    have hbig : BigStep e_pop σ₁ (someV x) σ₂ := by
      have heq_eval : binOpEval .eq (someV (locV node)) (someV (locV node)) =
          some (boolV true) :=
        binOpEval_eq_self (isUnboxed_someV_locV node)
      let body := Expr.ite (.binOp .eq (.var "vl") (someE (.val (locV node))))
        (.burn
          (seqE (.store (.val (locV l)) (.snd (.load (.val (locV node)))))
            (someE (.fst (.load (.val (locV node))))))
          cpSuccess (.load (.val (locV l'))) cpTry)
        noneE
      have hsub : subst' .anon (.recV .anon (.named "vl") body)
          (subst' (.named "vl") (someV (locV node)) body) =
          .ite (.binOp .eq (.val (someV (locV node))) (someE (.val (locV node))))
            (.burn
              (seqE (.store (.val (locV l)) (.snd (.load (.val (locV node)))))
                (someE (.fst (.load (.val (locV node))))))
              cpSuccess (.load (.val (locV l'))) cpTry)
            noneE := by
        simp [body]
      refine BigStep.app (BigStep.load (BigStep.val _ _) hl) (BigStep.recE _ _ _ _) ?_
      rw [hsub]
      refine BigStep.iteTrue
        (BigStep.binOp (BigStep.injR (BigStep.val _ _)) (BigStep.val _ _) heq_eval) ?_
      have htoNat : ((n : ℤ).toNat) = n := Int.toNat_natCast n
      have hinner : BigStep
          (seqE (.store (.val (locV l)) (.snd (.load (.val (locV node)))))
            (someE (.fst (.load (.val (locV node))))))
          (σ₁.burnCallPerm cpSuccess (n : ℤ).toNat cpTry) (someV x) σ₂ := by
        rw [htoNat]
        have hl_b : σ_burn.heap.lookup l = some (someV (locV node)) := by
          simpa [σ_burn, State.burnCallPerm_heap] using hl
        have hnode_b : σ_burn.heap.lookup node = some (.pairV x t) := by
          simpa [σ_burn, State.burnCallPerm_heap] using hnode
        have hnode_2 : σ₂.heap.lookup node = some (.pairV x t) := by
          simp only [σ₂, Heap.lookup_insert_ne (Ne.symm hne_lnode), hnode_b]
        exact BigStep.app
          (BigStep.store (BigStep.snd (BigStep.load (BigStep.val _ _) hnode_b))
            (BigStep.val _ _) hl_b)
          (BigStep.recE _ _ _ _)
          (BigStep.injR (BigStep.fst (BigStep.load (BigStep.val _ _) hnode_2)))
      exact BigStep.burn (BigStep.load (BigStep.val _ _) hl')
        (Int.natCast_nonneg n) (by decide : cpTry < cpSuccess) hcp_mem hinner
    refine entails_trans ?_ (exists_intro _ (someV x))
    refine entails_trans ?_ (exists_intro _ σ₂)
    refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
    -- Move under `▷`, stripping `▷` from `P (x :: tl)`!
    rw [show iSep (iSep (pointsTo node (.pairV x t)) (isList tl t))
        (iSep (pointsTo l (someV (locV node)))
          (iSep (ownInProgAuth γ inProg) (iSep (pointsTo l' (intV n))
            (iSep (iPure (inProg.card ≤ n))
              (iSep (ownCPFrag
                  (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry))
                (iSep (iLater (P (x :: tl))) (iSep (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue))
                  (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                    (iSep (ownInProgFrag γ {someV (locV node)}) (stateInterp σ₁))))))))))) =
      iSep (iSep (iLater (P (x :: tl)))
          (iSep (iSep (ownHeapAuth σ₁.heap) (pointsTo l (someV (locV node))))
            (iSep (iSep (ownCPAuth σ₁.callPerms) (ownCPFrag ({cpSuccess} : Multiset CP)))
              (iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {someV (locV node)}))
                (iSep (isList tl t) (iSep (pointsTo l' (intV n))
                  (iSep Upop (iWand (iLater (stackInv P l l' γ))
                    (fupd (Set.univ \ {i_s}) Set.univ iTrue)))))))))
        (iSep (pointsTo node (.pairV x t))
          (iSep (iPure (inProg.card ≤ n))
            (ownCPFrag
              (Multiset.replicate (inProgInvalid (someV (locV node)) inProg).card cpTry)))) by
      rw [stateInterp_eq]; ac_rfl]
    refine entails_trans (sep_elim_l _ _) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
    -- Ghost updates: heap store `l ← t`, burn `cpSuccess → n * cpTry`, erase `SOME #node`.
    have hupd_heap : Entails (iSep (ownHeapAuth σ₁.heap) (pointsTo l (someV (locV node))))
        (fupd ∅ ∅ (iSep (ownHeapAuth σ₂.heap) (pointsTo l t))) := by
      refine entails_trans (own_op_equiv _ _).mpr ?_
      rw [← HeapLangRes.ofHeap_op]
      refine entails_trans (fupd_own_update ∅
        (HeapLangRes.frameUpdate_ofHeap
          (HeapFrag.auth_update_store σ₁.heap l (someV (locV node)) t))) ?_
      refine fupd_mono ∅ ∅ ?_
      have hh2 : σ₂.heap = σ₁.heap.insert l t := by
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
        (fupd_frame_l ∅ ∅ _ _))) (fupd_frame_l ∅ ∅ _ _)) ?_
    refine fupd_bind (entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono (entails_refl _)
        (entails_trans (sep_mono (entails_refl _)
          (entails_trans (sep_mono (fupd_inProg_erase ∅ γ inProg (someV (locV node)))
            (entails_refl _)) (fupd_frame_r ∅ ∅ _ _)))
          (fupd_frame_l ∅ ∅ _ _)))
        (fupd_frame_l ∅ ∅ _ _))) (fupd_frame_l ∅ ∅ _ _)) ?_
    refine entails_trans ?_ (fupd_intro ∅ _)
    have hcard_le' : (inProg.erase (someV (locV node))).card ≤ n :=
      (Multiset.card_le_card (Multiset.erase_le (someV (locV node)) inProg)).trans hle
    have hcomp_le : (inProgInvalid t (inProg.erase (someV (locV node)))).card ≤ n :=
      (inProgInvalid_card_le t (inProg.erase (someV (locV node)))).trans hcard_le'
    rw [show iSep (P (x :: tl))
        (iSep (iSep (ownHeapAuth σ₂.heap) (pointsTo l t))
          (iSep (iSep (ownCPAuth σ₂.callPerms) (ownCPFrag (Multiset.replicate n cpTry)))
            (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
              (iSep (isList tl t) (iSep (pointsTo l' (intV n))
                (iSep Upop (iWand (iLater (stackInv P l l' γ))
                  (fupd (Set.univ \ {i_s}) Set.univ iTrue)))))))) =
      iSep (stateInterp σ₂)
        (iSep (iSep Upop (P (x :: tl)))
          (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
            (iSep (pointsTo l t) (iSep (isList tl t)
              (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
                (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry)))))))) by
      rw [stateInterp_eq]; ac_rfl]
    refine sep_mono (entails_refl _) ?_
    -- Execute `huse_cons` at `x, tl` on `P (x :: tl)` at mask `Set.univ \ N ⊆ Set.univ \ {i_s}`!
    refine fupd_bind (entails_trans (sep_mono
      (entails_trans (sep_mono
        (entails_trans huse_cons (entails_trans (forall_elim _ x) (forall_elim _ tl)))
        (entails_refl _))
        (entails_trans (wand_elim_l _ _) (fupd_mask_mono hmask_sub _)))
      (entails_refl _)) (fupd_frame_r _ _ _ _)) ?_
    -- Re-close `stackInv P l l' γ` at `tl`, `t`, `n`, `inProg.erase (SOME #node)`.
    rw [show iSep (iSep (P tl) (Ψ (someV x)))
        (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (pointsTo l t) (iSep (isList tl t)
            (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
              (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry))))))) =
      iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
          (iSep (iSep (pointsTo l t) (iSep (isList tl t)
            (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
              (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry))))))
            (P tl)))
        (Ψ (someV x)) by ac_rfl]
    have hreclose : Entails
        (iSep (iSep (pointsTo l t) (iSep (isList tl t)
          (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
            (iSep (pointsTo l' (intV n)) (ownCPFrag (Multiset.replicate n cpTry))))))
          (P tl))
        (iLater (stackInv P l l' γ)) := by
      refine entails_trans ?_ (later_intro _)
      rw [stackInv_eq]
      refine entails_trans ?_ (exists_intro _ tl)
      refine sep_mono ?_ (entails_refl _)
      rw [stackInvBody_eq]
      refine entails_trans ?_ (exists_intro _ t)
      refine entails_trans ?_ (exists_intro _ n)
      refine entails_trans ?_ (exists_intro _ (inProg.erase (someV (locV node))))
      refine sep_mono (entails_refl _) (sep_mono (entails_refl _)
        (sep_mono (entails_refl _) (sep_mono (entails_refl _)
          (entails_trans (pure_sep_intro hcard_le')
            (sep_mono (entails_refl _) (ownCPFrag_replicate_le hcomp_le cpTry))))))
    refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
      (wand_elim_l _ _)) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    refine entails_trans (sep_elim_r _ _) ?_
    refine entails_trans ?_ (or_intro_right _ _)
    refine entails_trans ?_ (exists_intro _ x)
    exact pure_sep_intro rfl
  · -- FAILURE (`v ≠ SOME #node`): withdraw `cpTry` from `stackInv`, return `NONE`!
    have hbig : BigStep e_pop σ₁ noneV σ₁ := by
      have heq_eval : binOpEval .eq v (someV (locV node)) = some (boolV false) :=
        binOpEval_eq_ne_right (isUnboxed_someV_locV node) hveq
      let body := Expr.ite (.binOp .eq (.var "vl") (someE (.val (locV node))))
        (.burn
          (seqE (.store (.val (locV l)) (.snd (.load (.val (locV node)))))
            (someE (.fst (.load (.val (locV node))))))
          cpSuccess (.load (.val (locV l'))) cpTry)
        noneE
      have hsub : subst' .anon (.recV .anon (.named "vl") body) (subst' (.named "vl") v body) =
          .ite (.binOp .eq (.val v) (someE (.val (locV node))))
            (.burn
              (seqE (.store (.val (locV l)) (.snd (.load (.val (locV node)))))
                (someE (.fst (.load (.val (locV node))))))
              cpSuccess (.load (.val (locV l'))) cpTry)
            noneE := by
        simp [body]
      refine BigStep.app (BigStep.load (BigStep.val _ _) hl) (BigStep.recE _ _ _ _) ?_
      rw [hsub]
      exact BigStep.iteFalse
        (BigStep.binOp (BigStep.injR (BigStep.val _ _)) (BigStep.val _ _) heq_eval)
        (BigStep.val _ _)
    refine entails_trans ?_ (exists_intro _ noneV)
    refine entails_trans ?_ (exists_intro _ σ₁)
    refine entails_trans (pure_sep_intro hbig) (sep_mono (entails_refl _) ?_)
    refine entails_trans (later_intro _) (later_mono ?_)
    have hcard_split : (inProgInvalid v inProg).card =
        (inProgInvalid v (inProg.erase (someV (locV node)))).card + 1 :=
      inProgInvalid_erase_ne hmem_node (Ne.symm hveq)
    have hcard_le' : (inProg.erase (someV (locV node))).card ≤ n :=
      (Multiset.card_le_card (Multiset.erase_le (someV (locV node)) inProg)).trans hle
    change Entails LHS _
    rw [show LHS =
      iSep (iSep (ownInProgAuth γ inProg) (ownInProgFrag γ {someV (locV node)}))
        (iSep (ownCPFrag (Multiset.replicate (inProgInvalid v inProg).card cpTry))
          (iSep (stateInterp σ₁)
            (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
              (iSep (iSep (pointsTo l v) (iSep (isList xs v)
                (iSep (pointsTo l' (intV n)) (iLater (P xs)))))
                (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (iPure (inProg.card ≤ n)))))))) by
      unfold LHS Close; ac_rfl]
    refine fupd_bind (entails_trans (sep_mono
      (fupd_inProg_erase ∅ γ inProg (someV (locV node))) (entails_refl _))
      (fupd_frame_r ∅ ∅ _ _)) ?_
    refine entails_trans ?_ (fupd_intro ∅ _)
    rw [hcard_split]
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (ownCPFrag_replicate_add _ 1 cpTry).mp (entails_refl _))) ?_
    rw [Multiset.replicate_one]
    rw [show iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
        (iSep (iSep (ownCPFrag
              (Multiset.replicate (inProgInvalid v (inProg.erase (someV (locV node)))).card cpTry))
            (ownCPFrag ({cpTry} : Multiset CP)))
          (iSep (stateInterp σ₁)
            (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
              (iSep (iSep (pointsTo l v) (iSep (isList xs v)
                (iSep (pointsTo l' (intV n)) (iLater (P xs)))))
                (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                  (iPure (inProg.card ≤ n)))))))) =
      iSep (stateInterp σ₁)
        (iSep (iSep (iWand (iLater (stackInv P l l' γ)) (fupd (Set.univ \ {i_s}) Set.univ iTrue))
            (iSep (iSep (pointsTo l v) (iSep (isList xs v)
              (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
                (iSep (pointsTo l' (intV n))
                  (ownCPFrag
                    (Multiset.replicate
                      (inProgInvalid v (inProg.erase (someV (locV node)))).card cpTry))))))
              (iLater (P xs))))
          (iSep (iSep Upop (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
            (ownCPFrag ({cpTry} : Multiset CP)))) (iPure (inProg.card ≤ n)))) by ac_rfl]
    refine sep_mono (entails_refl _) ?_
    have hreclose : Entails
        (iSep (iSep (pointsTo l v) (iSep (isList xs v)
          (iSep (ownInProgAuth γ (inProg.erase (someV (locV node))))
            (iSep (pointsTo l' (intV n))
              (ownCPFrag
                (Multiset.replicate
                  (inProgInvalid v (inProg.erase (someV (locV node)))).card cpTry))))))
          (iLater (P xs)))
        (iLater (stackInv P l l' γ)) := by
      refine entails_trans (sep_mono (later_intro _) (entails_refl _)) ?_
      refine entails_trans (later_sep_equiv _ _).mpr (later_mono ?_)
      rw [stackInv_eq]
      refine entails_trans ?_ (exists_intro _ xs)
      refine sep_mono ?_ (entails_refl _)
      rw [stackInvBody_eq]
      refine entails_trans ?_ (exists_intro _ v)
      refine entails_trans ?_ (exists_intro _ n)
      refine entails_trans ?_ (exists_intro _ (inProg.erase (someV (locV node))))
      refine sep_mono (entails_refl _) (sep_mono (entails_refl _)
        (sep_mono (entails_refl _) (sep_mono (entails_refl _) (pure_sep_intro hcard_le'))))
    refine entails_trans (sep_mono (entails_trans (sep_mono (entails_refl _) hreclose)
      (wand_elim_l _ _)) (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    exact entails_trans (sep_elim_r _ _)
      (entails_trans (sep_elim_l _ _) (entails_trans (pure_sep_intro rfl) (or_intro_left _ _)))

/-! ### Löb-inductive proof of `pop_inner` and Figure 14 `stack_pop` -/

/-- Löb-inductive verification of `popInnerVal`: discharges the admitted `pop` proof noted in
Chapter 4 of `arXiv:2212.14126`. -/
public theorem popInner_spec {N : Mask} (P : List Val → IProp) (p : Val) (Ψ : Val → IProp) :
    let Upop_cons : IProp := iForall fun v => iForall fun xs =>
      iWand (P (v :: xs)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P xs) (Ψ (someV v))))
    let Upop_nil : IProp :=
      iWand (P []) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P []) (Ψ noneV)))
    let Upop : IProp := iAnd Upop_cons Upop_nil
    Entails
      (iSep (isStack N P p)
        (iSep Upop
          (iSep (ownCPFrag ({cpTry} : Multiset CP)) (ownCPFrag ({cpSuccess} : Multiset CP)))))
      (wp Set.univ (.app (.val popInnerVal) (.val p)) Ψ) := by
  intro Upop_cons Upop_nil Upop
  let Goal : IProp := iForall fun p : Val => iForall fun Ψ : Val → IProp =>
    let Upop_c : IProp := iForall fun v => iForall fun xs =>
      iWand (P (v :: xs)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P xs) (Ψ (someV v))))
    let Upop_n : IProp :=
      iWand (P []) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P []) (Ψ noneV)))
    iWand
      (iSep (isStack N P p)
        (iSep (iAnd Upop_c Upop_n)
          (iSep (ownCPFrag ({cpTry} : Multiset CP)) (ownCPFrag ({cpSuccess} : Multiset CP)))))
      (wp Set.univ (.app (.val popInnerVal) (.val p)) Ψ)
  have hGoal : ValidIProp Goal := by
    refine loeb_valid ?_
    refine forall_intro fun p => forall_intro fun Ψ => wand_intro ?_
    let Upop_c : IProp := iForall fun v => iForall fun xs =>
      iWand (P (v :: xs)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P xs) (Ψ (someV v))))
    let Upop_n : IProp :=
      iWand (P []) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P []) (Ψ noneV)))
    let Up : IProp := iAnd Upop_c Upop_n
    -- Duplicate `isStack` so one copy survives for the recursive retry!
    refine entails_trans
      (sep_mono (entails_refl _) (sep_mono (isStack_dup N P p) (entails_refl _))) ?_
    rw [show iSep (iLater Goal)
        (iSep (iSep (isStack N P p) (isStack N P p))
          (iSep Up (iSep (ownCPFrag ({cpTry} : Multiset CP))
            (ownCPFrag ({cpSuccess} : Multiset CP))))) =
      iSep (isStack N P p)
        (iSep (iLater Goal)
          (iSep (isStack N P p)
            (iSep Up (iSep (ownCPFrag ({cpTry} : Multiset CP))
              (ownCPFrag ({cpSuccess} : Multiset CP)))))) by ac_rfl]
    -- Unpack one copy of `isStack` without unfolding the second copy.
    have hunpack : Entails (isStack N P p)
        (iExists fun mb : Val => iExists fun l : Loc => iExists fun l' : Loc =>
          iExists fun γ : GName => iExists fun N_mb : Mask => iExists fun i_s : InvId =>
            iSep (iPure (p = .pairV (.pairV mb (locV l)) (locV l') ∧
                N_mb.Infinite ∧ N_mb ⊆ N ∧ i_s ∈ N ∧ i_s ∉ N_mb))
              (iSep (isMailbox N_mb N P mb) (knowInv i_s (stackInv P l l' γ)))) := by
      rw [isStack_eq]; exact entails_refl _
    refine entails_trans (sep_mono hunpack (entails_refl _)) ?_
    refine entails_trans (sep_exists_left _ _) (exists_elim fun mb => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun l => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun l' => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun γ => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun N_mb => ?_)
    refine entails_trans (sep_exists_left _ _) (exists_elim fun i_s => ?_)
    refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hp => ?_)
    rcases hp with ⟨rfl, hinf_mb, hsub_mb, his_N, his_not⟩
    -- Duplicate `knowInv i_s` into 3 copies: `mailboxGet`, `wp_stack_register`, `wp_pop_*`!
    refine entails_trans
      (sep_mono (sep_mono (entails_refl _)
        (entails_trans (knowInv_dup i_s _) (sep_mono (entails_refl _) (knowInv_dup i_s _))))
        (entails_refl _)) ?_
    -- Beta-reduce `popInnerVal ((mb, l), l')`.
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_beta Set.univ (.named "pop_inner") (.named "p") _ _ Ψ)
    refine later_mono ?_
    conv => arg 2; arg 2; simp
    -- Burn `cpTry` into `3 * cpPut`, then 1st `cpPut` into `6 * cpMailboxStep`.
    rw [show iSep (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep (knowInv i_s (stackInv P l l' γ)) (knowInv i_s (stackInv P l l' γ)))))
        (iSep (iLater Goal)
          (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
            (iSep Up (iSep (ownCPFrag ({cpTry} : Multiset CP))
              (ownCPFrag ({cpSuccess} : Multiset CP)))))) =
      iSep (ownCPFrag ({cpTry} : Multiset CP))
        (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (iLater Goal)
                  (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                    (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))))) by ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
      (wp_burn_nat Set.univ _ 3 (by decide : cpPut < cpTry) Ψ)
    refine entails_trans (sep_mono (entails_refl _)
      (entails_trans (ownCPFrag_replicate_add 1 2 cpPut).mp
        (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 cpPut).mp))) ?_
    rw [Multiset.replicate_one]
    rw [show iSep (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (iLater Goal)
                  (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                    (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP)))))))))
        (iSep (ownCPFrag ({cpPut} : Multiset CP))
          (iSep (ownCPFrag ({cpPut} : Multiset CP)) (ownCPFrag ({cpPut} : Multiset CP)))) =
      iSep (ownCPFrag ({cpPut} : Multiset CP))
        (iSep (ownCPFrag ({cpPut} : Multiset CP))
          (iSep (ownCPFrag ({cpPut} : Multiset CP))
            (iSep (isMailbox N_mb N P mb)
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (iLater Goal)
                      (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                        (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))))))) by ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
      (wp_burn_nat Set.univ _ 6 (by decide : cpMailboxStep < cpPut) Ψ)
    refine entails_trans (sep_mono (entails_refl _)
      (entails_trans (ownCPFrag_replicate_add 1 5 cpMailboxStep).mp
        (sep_mono (entails_refl _)
          (entails_trans (ownCPFrag_replicate_add 1 4 cpMailboxStep).mp
            (sep_mono (entails_refl _)
              (entails_trans (ownCPFrag_replicate_add 1 3 cpMailboxStep).mp
                (sep_mono (entails_refl _)
                  (entails_trans (ownCPFrag_replicate_add 1 2 cpMailboxStep).mp
                    (sep_mono (entails_refl _)
                      (ownCPFrag_replicate_add 1 1 cpMailboxStep).mp))))))))) ?_
    rw [Multiset.replicate_one]
    -- Unpack `let: "mailbox" := Fst (Fst p) in ...`
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "mailbox") _) (.cons (.fst .hole))))
        (.fst (.val (.pairV (.pairV mb (locV l)) (locV l')))) Ψ)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ (.pairV mb (locV l)) (locV l') _)
    refine later_mono ?_
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "mailbox") _) .hole))
        (.fst (.val (.pairV mb (locV l)))) Ψ)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ mb (locV l) _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "mailbox" mb _ Ψ)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    -- Burn 1st `cpMailboxStep`.
    rw [show iSep (iSep (ownCPFrag ({cpPut} : Multiset CP))
          (iSep (ownCPFrag ({cpPut} : Multiset CP))
            (iSep (isMailbox N_mb N P mb)
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (iLater Goal)
                      (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                        (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP)))))))))))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
                (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
                  (ownCPFrag ({cpMailboxStep} : Multiset CP))))))) =
      iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
                (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
                  (iSep (ownCPFrag ({cpPut} : Multiset CP))
                    (iSep (ownCPFrag ({cpPut} : Multiset CP))
                      (iSep (isMailbox N_mb N P mb)
                        (iSep (knowInv i_s (stackInv P l l' γ))
                          (iSep (knowInv i_s (stackInv P l l' γ))
                            (iSep (knowInv i_s (stackInv P l l' γ))
                              (iSep (iLater Goal)
                                (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                                  (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP)))))))))))))))) by
      ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Unpack `let: "s" := Snd (Fst p) in ...`
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "s") _) (.cons (.snd .hole))))
        (.fst (.val (.pairV (.pairV mb (locV l)) (locV l')))) Ψ)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ (.pairV mb (locV l)) (locV l') _)
    refine later_mono ?_
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "s") _) .hole))
        (.snd (.val (.pairV mb (locV l)))) Ψ)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_snd Set.univ mb (locV l) _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "s" (locV l) _ Ψ)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    -- Burn 2nd `cpMailboxStep`.
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Unpack `let: "ln" := Snd p in ...`
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "ln") _) .hole))
        (.snd (.val (.pairV (.pairV mb (locV l)) (locV l')))) Ψ)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_snd Set.univ (.pairV mb (locV l)) (locV l') _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "ln" (locV l') _ Ψ)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    -- Burn 3rd `cpMailboxStep`.
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Step 1: Helping attempt via `mailboxGet_spec`!
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.case .hole _ _)) (.app (.val mailboxGetVal) (.val mb)) Ψ)
    rw [show iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (isMailbox N_mb N P mb)
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (knowInv i_s (stackInv P l l' γ))
                      (iSep (knowInv i_s (stackInv P l l' γ))
                        (iSep (iLater Goal)
                          (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                            (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))))))))) =
      iSep (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep Up (ownCPFrag ({cpPut} : Multiset CP)))))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (knowInv i_s (stackInv P l l' γ))
                    (iSep (iLater Goal)
                      (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                        (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) by ac_rfl]
    have hget : Entails
        (iSep (isMailbox N_mb N P mb)
          (iSep (knowInv i_s (stackInv P l l' γ))
            (iSep Up (ownCPFrag ({cpPut} : Multiset CP)))))
        (wp Set.univ (.app (.val mailboxGetVal) (.val mb))
          (fun res =>
            iOr (iSep (iPure (res = noneV)) Up)
                (iExists fun v => iSep (iPure (res = someV v)) (Ψ (someV v))))) := by
      rw [stackInv_eq]
      exact mailboxGet_spec hsub_mb P (stackInvBody l l' γ) mb his_N his_not Ψ Up
        (and_elim_left Upop_c Upop_n)
    refine entails_trans (sep_mono hget (entails_refl _)) ?_
    refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun mres => ?_)
    refine entails_trans (sep_comm_entails _ _) ?_
    refine wand_elim_r_of (or_elim ?_ ?_)
    · -- Unhelped (`mres = NONE`, recovered `Up`): execute linked-list pop!
      refine pure_elim fun hm => wand_intro ?_
      subst hm
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_case_inl Set.univ unitV _ _ Ψ)
      refine later_mono ?_
      refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole unitV)) _ Ψ)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_rec Set.univ .anon .anon _ _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_beta Set.univ .anon .anon _ unitV Ψ)
      refine later_mono ?_
      rw [subst'_anon, subst'_anon]
      -- Burn 4th `cpMailboxStep`.
      rw [show iSep Up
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
                        (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP)))))))))) by ac_rfl]
      refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
      refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
      refine sep_mono (entails_refl _) (later_mono ?_)
      -- Step A (AtomicBlock 1): register via `wp_stack_register`!
      refine entails_trans ?_
        (wp_bind Set.univ (.cons (.appR (lamE (.named "head") _) .hole)) _ Ψ)
      refine entails_trans (sep_mono (wp_stack_register (P := P) (l := l) (l' := l') (γ := γ)
        (i_s := i_s)) (entails_refl _)) ?_
      refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun head => ?_)
      refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hhead_shape => ?_)
      refine entails_trans (later_intro _) ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_let_val Set.univ "head" head _ Ψ)
      refine later_mono (later_mono ?_)
      conv => arg 2; arg 2; simp
      -- Burn 5th `cpMailboxStep`.
      rw [show iSep (ownInProgFrag γ {head})
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))))) =
        iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
            (iSep (ownInProgFrag γ {head})
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (knowInv i_s (stackInv P l l' γ))
                  (iSep (iLater Goal)
                    (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                      (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))))) by ac_rfl]
      refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
      refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
      refine sep_mono (entails_refl _) (later_mono ?_)
      -- Case-split on `head = NONE` vs `head = SOME #node`!
      rcases hhead_shape with rfl | ⟨node, rfl⟩
      · -- Branch 1: `head = NONE` (`wp_pop_empty`)
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_case_inl Set.univ unitV _ _ Ψ)
        refine later_mono ?_
        refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole unitV)) _ Ψ)
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_rec Set.univ .anon .anon _ _)
        refine later_mono ?_
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_beta Set.univ .anon .anon _ unitV Ψ)
        refine later_mono ?_
        rw [subst'_anon, subst'_anon]
        -- Burn 6th `cpMailboxStep`.
        refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
        refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
        refine sep_mono (entails_refl _) (later_mono ?_)
        refine entails_trans ?_ (wp_bind Set.univ (.cons (.ite .hole _ _)) _ Ψ)
        rw [show iSep (ownInProgFrag γ {noneV})
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (iLater Goal)
                  (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                    (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))) =
          iSep (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep Up (ownInProgFrag γ {noneV})))
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (iLater Goal)
                (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                  (ownCPFrag ({cpSuccess} : Multiset CP))))) by ac_rfl]
        refine entails_trans
          (sep_mono (wp_pop_empty his_N Ψ Up (and_elim_right Upop_c Upop_n)) (entails_refl _)) ?_
        refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun cres => ?_)
        refine entails_trans (sep_comm_entails _ _) ?_
        refine wand_elim_r_of (or_elim ?_ ?_)
        · -- Empty pop succeeded (`cres = #true`, got `Ψ NONE`): return `NONE`!
          refine pure_elim fun hc => wand_intro ?_
          subst hc
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_ite_true Set.univ noneE _ Ψ)
          refine later_mono ?_
          exact entails_trans (sep_elim_l _ _) (wp_val Set.univ noneV Ψ)
        · -- Interfered (`cres = #false`, got `Up ∗ ◯ [cpTry]`): burn `cpPut` and retry via Löb!
          refine pure_elim fun hc => wand_intro ?_
          subst hc
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_ite_false Set.univ noneE _ Ψ)
          refine later_mono ?_
          rw [show iSep (iSep Up (ownCPFrag ({cpTry} : Multiset CP)))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (iLater Goal)
                  (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                    (ownCPFrag ({cpSuccess} : Multiset CP))))) =
            iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (iLater Goal)
                (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                  (iSep Up (iSep (ownCPFrag ({cpTry} : Multiset CP))
                    (ownCPFrag ({cpSuccess} : Multiset CP)))))) by ac_rfl]
          refine entails_trans (sep_mono (entails_refl _)
            (entails_trans (sep_mono (entails_refl _) (later_intro _))
              (entails_trans (later_sep_equiv _ _).mpr (later_mono ?_))))
            (wp_burn_zero Set.univ _ (by decide : 0 < cpPut) Ψ)
          refine entails_trans (sep_mono
            (entails_trans (forall_elim _ (.pairV (.pairV mb (locV l)) (locV l')))
              (forall_elim _ Ψ))
            (entails_refl _)) ?_
          exact wand_elim_l _ _
      · -- Branch 2: `head = SOME #node` (`wp_pop_nonempty`)
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_case_inr Set.univ (locV node) _ _ Ψ)
        refine later_mono ?_
        refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole (locV node))) _ Ψ)
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_rec Set.univ .anon (.named "node") _ _)
        refine later_mono ?_
        refine entails_trans (later_intro _) ?_
        refine entails_trans ?_ (wp_beta Set.univ .anon (.named "node") _ (locV node) Ψ)
        refine later_mono ?_
        conv => arg 2; arg 2; simp
        -- Burn 6th `cpMailboxStep`.
        refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
        refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Ψ)
        refine sep_mono (entails_refl _) (later_mono ?_)
        refine entails_trans ?_ (wp_bind Set.univ (.cons (.case .hole _ _)) _ Ψ)
        rw [show iSep (ownInProgFrag γ {someV (locV node)})
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (knowInv i_s (stackInv P l l' γ))
                (iSep (iLater Goal)
                  (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                    (iSep Up (ownCPFrag ({cpSuccess} : Multiset CP))))))) =
          iSep (iSep (knowInv i_s (stackInv P l l' γ))
              (iSep Up (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                (ownInProgFrag γ {someV (locV node)}))))
            (iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (iLater Goal) (isStack N P (.pairV (.pairV mb (locV l)) (locV l'))))) by
          ac_rfl]
        refine entails_trans
          (sep_mono (wp_pop_nonempty his_N Ψ Up (and_elim_left Upop_c Upop_n)) (entails_refl _)) ?_
        refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun pres => ?_)
        refine entails_trans (sep_comm_entails _ _) ?_
        refine wand_elim_r_of (or_elim ?_ ?_)
        · -- Interfered (`pres = NONE`, got `Up ∗ ◯ [cpSuccess] ∗ ◯ [cpTry]`): retry via Löb!
          refine pure_elim fun hp => wand_intro ?_
          subst hp
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_case_inl Set.univ unitV _ _ Ψ)
          refine later_mono ?_
          refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole unitV)) _ Ψ)
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_rec Set.univ .anon .anon _ _)
          refine later_mono ?_
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_beta Set.univ .anon .anon _ unitV Ψ)
          refine later_mono ?_
          rw [subst'_anon, subst'_anon]
          rw [show iSep (iSep Up (iSep (ownCPFrag ({cpSuccess} : Multiset CP))
                (ownCPFrag ({cpTry} : Multiset CP))))
              (iSep (ownCPFrag ({cpPut} : Multiset CP))
                (iSep (iLater Goal) (isStack N P (.pairV (.pairV mb (locV l)) (locV l'))))) =
            iSep (ownCPFrag ({cpPut} : Multiset CP))
              (iSep (iLater Goal)
                (iSep (isStack N P (.pairV (.pairV mb (locV l)) (locV l')))
                  (iSep Up (iSep (ownCPFrag ({cpTry} : Multiset CP))
                    (ownCPFrag ({cpSuccess} : Multiset CP)))))) by ac_rfl]
          refine entails_trans (sep_mono (entails_refl _)
            (entails_trans (sep_mono (entails_refl _) (later_intro _))
              (entails_trans (later_sep_equiv _ _).mpr (later_mono ?_))))
            (wp_burn_zero Set.univ _ (by decide : 0 < cpPut) Ψ)
          refine entails_trans (sep_mono
            (entails_trans (forall_elim _ (.pairV (.pairV mb (locV l)) (locV l')))
              (forall_elim _ Ψ))
            (entails_refl _)) ?_
          exact wand_elim_l _ _
        · -- Non-empty pop succeeded (`pres = SOME x`, got `Ψ (SOME x)`): return `SOME x`!
          refine exists_elim fun x => pure_elim fun hp => wand_intro ?_
          subst hp
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_case_inr Set.univ x _ _ Ψ)
          refine later_mono ?_
          refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole x)) _ Ψ)
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_rec Set.univ .anon (.named "x") _ _)
          refine later_mono ?_
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_beta Set.univ .anon (.named "x") _ x Ψ)
          refine later_mono ?_
          conv => arg 2; arg 2; simp
          refine entails_trans (later_intro _) ?_
          refine entails_trans ?_ (wp_injR Set.univ x Ψ)
          refine later_mono ?_
          exact sep_elim_l _ _
    · -- Helped (`mres = SOME v`, got `Ψ (SOME v)`): return `SOME v`!
      refine exists_elim fun v => pure_elim fun hm => wand_intro ?_
      subst hm
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_case_inr Set.univ v _ _ Ψ)
      refine later_mono ?_
      refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole v)) _ Ψ)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_rec Set.univ .anon (.named "v") _ _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_beta Set.univ .anon (.named "v") _ v Ψ)
      refine later_mono ?_
      conv => arg 2; arg 2; simp
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_injR Set.univ v Ψ)
      refine later_mono ?_
      exact sep_elim_l _ _
  -- Instantiate `hGoal` at `p`, `Ψ`.
  refine entails_trans (sep_true_left_intro _) ?_
  exact entails_trans (sep_mono (entails_trans hGoal
    (entails_trans (forall_elim _ p) (forall_elim _ Ψ)))
    (entails_refl _)) (wand_elim_l _ _)

/-- Figure 14 specification for `stack_pop s`:
`isStack N P s ∗ ((∀ v xs, P (v :: xs) -∗ |={⊤ \ N}=> P xs ∗ Ψ (SOME v)) ∧
  (P [] -∗ |={⊤ \ N}=> P [] ∗ Ψ NONE)) ∗ ◯ [STACK_OP] ⊢ wp ⊤ (stack_pop s) Ψ`. -/
public theorem stackPop_spec {N : Mask} (P : List Val → IProp) (s : Val) (Ψ : Val → IProp) :
    let Upop_cons : IProp := iForall fun v => iForall fun xs =>
      iWand (P (v :: xs)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P xs) (Ψ (someV v))))
    let Upop_nil : IProp :=
      iWand (P []) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P []) (Ψ noneV)))
    Entails
      (iSep (isStack N P s)
        (iSep (iAnd Upop_cons Upop_nil) (ownCPFrag ({stackOp} : Multiset CP))))
      (wp Set.univ (.app (.val stackPopVal) (.val s)) Ψ) := by
  intro Upop_cons Upop_nil
  let Upop : IProp := iAnd Upop_cons Upop_nil
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ (.named "pop") (.named "s") _ s Ψ)
  refine later_mono ?_
  conv => arg 2; arg 2; simp
  -- Burn `stackOp` into `2 * stackOpPrev`, then `1 * cpTry` + `1 * cpSuccess`.
  rw [show iSep (isStack N P s) (iSep Upop (ownCPFrag ({stackOp} : Multiset CP))) =
    iSep (ownCPFrag ({stackOp} : Multiset CP)) (iSep (isStack N P s) Upop) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 2 (by decide : stackOpPrev < stackOp) Ψ)
  refine entails_trans (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 stackOpPrev).mp) ?_
  rw [Multiset.replicate_one]
  rw [show iSep (iSep (isStack N P s) Upop)
      (iSep (ownCPFrag ({stackOpPrev} : Multiset CP)) (ownCPFrag ({stackOpPrev} : Multiset CP))) =
    iSep (ownCPFrag ({stackOpPrev} : Multiset CP))
      (iSep (ownCPFrag ({stackOpPrev} : Multiset CP)) (iSep (isStack N P s) Upop)) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 1 (by decide : cpTry < stackOpPrev) Ψ)
  rw [Multiset.replicate_one]
  rw [show iSep (iSep (ownCPFrag ({stackOpPrev} : Multiset CP)) (iSep (isStack N P s) Upop))
      (ownCPFrag ({cpTry} : Multiset CP)) =
    iSep (ownCPFrag ({stackOpPrev} : Multiset CP))
      (iSep (isStack N P s) (iSep Upop (ownCPFrag ({cpTry} : Multiset CP)))) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 1 (by decide : cpSuccess < stackOpPrev) Ψ)
  rw [Multiset.replicate_one]
  rw [show iSep (iSep (isStack N P s) (iSep Upop (ownCPFrag ({cpTry} : Multiset CP))))
      (ownCPFrag ({cpSuccess} : Multiset CP)) =
    iSep (isStack N P s) (iSep Upop (iSep (ownCPFrag ({cpTry} : Multiset CP))
      (ownCPFrag ({cpSuccess} : Multiset CP)))) by ac_rfl]
  exact popInner_spec P s Ψ

end Papers.arxiv_2212_14126
