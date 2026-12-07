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

public import Papers.arxiv_2212_14126.ConcurrentStackPop

/-!
# End-to-End Safe-Termination Client Witness

This module provides an unconditional, concrete HeapLang^< client witness exercising the full
formalization stack of `arXiv:2212.14126`: `new_stack`, `stack_push`, and `stack_pop` (Figure 14),
call-permission burning (Lemma 3), Iris-style adequacy (`wp_adequacy`), and Theorem 1
(`no_infinite_executions` via `safe_termination_of_wp_and_enoughBurns`).

## Main definitions

- `stackClientExpr`: concrete HeapLang^< program allocating a concurrent stack, pushing `#42`,
  and popping it back from a single initial call permission `stackOp + 1`.

## Main results

- `enoughBurnsExpr_stackClient`: syntactic burn-check witness (`enoughBurnsExpr = true`).
- `stackClient_wp`: weakest-precondition verification returning `SOME #42`.
- `stackClient_safe_termination`: unconditional end-to-end total-correctness witness showing
  non-divergence, safety of all reachable configurations, and existence of a finite terminal
  all-values execution whose main thread evaluates to `SOME #42`.
-/

public section

namespace Papers.arxiv_2212_14126

local instance instStdAssocIPropClient : Std.Associative iSep where
  assoc := iSep_assoc

local instance instStdCommIPropClient : Std.Commutative iSep where
  comm := iSep_comm

/-- Concrete HeapLang^< client program allocating a concurrent stack, pushing `#42`, and popping
it back using a single top-level call permission `stackOp + 1`. -/
@[expose] public def stackClientExpr : Expr :=
  .burn
    (.burn
      (letE "st" (.app (.val newStackVal) (.val unitV))
        (burnZeroE cpMailboxStep
          (seqE (.app (.app (.val stackPushVal) (.var "st")) (.val (intV 42)))
            (burnZeroE cpMailboxStep
              (.app (.val stackPopVal) (.var "st"))))))
      stackOp (.val (intV 2)) cpMailboxStep)
    (stackOp + 1) (.val (intV 4)) stackOp

/-- `stackClientExpr` passes the syntactic burn check. -/
public theorem enoughBurnsExpr_stackClient : enoughBurnsExpr stackClientExpr = true := by rfl

/-- Weakest-precondition verification of `stackClientExpr` using `newStack_spec`, `stackPush_spec`,
and `stackPop_spec` with ghost-multiset tracking of the logical stack contents. -/
public theorem stackClient_wp :
    Entails (ownCPFrag ({stackOp + 1} : Multiset CP))
      (wp Set.univ stackClientExpr (fun r => iPure (r = someV (intV 42)))) := by
  let Post : Val → IProp := fun r => iPure (r = someV (intV 42))
  -- Allocate ghost multiset `γ_c` at `0` before stepping.
  refine entails_trans ?_ (wp_fupd_intro Set.univ stackClientExpr Post)
  refine entails_trans (sep_true_left_intro _) ?_
  refine entails_trans
    (sep_mono (fupd_alloc_inProg Set.univ (0 : Multiset Val)) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r Set.univ Set.univ _ _) (fupd_mono Set.univ Set.univ ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun γ_c => ?_)
  let P : List Val → IProp := fun xs =>
    iSep (ownInProgAuth γ_c (Multiset.ofList xs)) (iPure (∀ y ∈ xs, y = intV 42))
  -- Burn `stackOp + 1` → `4 * stackOp`, then 1st `stackOp` → `2 * cpMailboxStep`.
  rw [show iSep (ownInProgAuth γ_c 0) (ownCPFrag ({stackOp + 1} : Multiset CP)) =
    iSep (ownCPFrag ({stackOp + 1} : Multiset CP)) (ownInProgAuth γ_c 0) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 4 (by decide : stackOp < stackOp + 1) Post)
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (ownCPFrag_replicate_add 1 3 stackOp).mp
      (sep_mono (entails_refl _)
        (entails_trans (ownCPFrag_replicate_add 1 2 stackOp).mp
          (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 stackOp).mp))))) ?_
  rw [Multiset.replicate_one]
  rw [show iSep (ownInProgAuth γ_c 0)
      (iSep (ownCPFrag ({stackOp} : Multiset CP))
        (iSep (ownCPFrag ({stackOp} : Multiset CP))
          (iSep (ownCPFrag ({stackOp} : Multiset CP)) (ownCPFrag ({stackOp} : Multiset CP))))) =
    iSep (ownCPFrag ({stackOp} : Multiset CP))
      (iSep (ownInProgAuth γ_c 0)
        (iSep (ownCPFrag ({stackOp} : Multiset CP))
          (iSep (ownCPFrag ({stackOp} : Multiset CP)) (ownCPFrag ({stackOp} : Multiset CP))))) by
    ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 2 (by decide : cpMailboxStep < stackOp) Post)
  refine entails_trans (sep_mono (entails_refl _)
    (ownCPFrag_replicate_add 1 1 cpMailboxStep).mp) ?_
  rw [Multiset.replicate_one]
  -- Step 1: `let: "st" := newStackVal #() in ...`
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE (.named "st") _) .hole))
      (.app (.val newStackVal) (.val unitV)) Post)
  rw [show iSep (iSep (ownInProgAuth γ_c 0)
        (iSep (ownCPFrag ({stackOp} : Multiset CP))
          (iSep (ownCPFrag ({stackOp} : Multiset CP)) (ownCPFrag ({stackOp} : Multiset CP)))))
      (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (ownCPFrag ({cpMailboxStep} : Multiset CP))) =
    iSep (iSep (ownInProgAuth γ_c 0) (ownCPFrag ({stackOp} : Multiset CP)))
      (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({stackOp} : Multiset CP)) (ownCPFrag ({stackOp} : Multiset CP))))) by
    ac_rfl]
  have hP0 : Entails (ownInProgAuth γ_c 0) (P []) := by
    change Entails (ownInProgAuth γ_c 0)
      (iSep (ownInProgAuth γ_c (Multiset.ofList [])) (iPure (∀ y ∈ ([] : List Val), y = intV 42)))
    have hvac : ∀ y ∈ ([] : List Val), y = intV 42 := fun _ hy => (List.not_mem_nil hy).elim
    refine entails_trans (pure_sep_intro hvac) ?_
    exact sep_comm_entails _ _
  refine entails_trans (sep_mono (entails_trans (sep_mono hP0 (entails_refl _))
    (newStack_spec Set.infinite_univ P)) (entails_refl _)) ?_
  refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun st => ?_)
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_let_val Set.univ "st" st _ Post)
  refine later_mono (later_mono ?_)
  conv => arg 2; arg 2; simp
  -- Burn 1st `cpMailboxStep` and duplicate `isStack Set.univ P st`.
  refine entails_trans (sep_mono (isStack_dup Set.univ P st) (entails_refl _)) ?_
  rw [show iSep (iSep (isStack Set.univ P st) (isStack Set.univ P st))
      (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (ownCPFrag ({stackOp} : Multiset CP)) (ownCPFrag ({stackOp} : Multiset CP))))) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (iSep (isStack Set.univ P st) (ownCPFrag ({stackOp} : Multiset CP)))
        (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
          (iSep (isStack Set.univ P st) (ownCPFrag ({stackOp} : Multiset CP))))) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Step 2: `stackPushVal st #42` with `Ψ_push _ := ownInProgFrag γ_c {intV 42}`!
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE .anon _) .hole))
      (.app (.app (.val stackPushVal) (.val st)) (.val (intV 42))) Post)
  have hU_push : ValidIProp (iForall fun xs =>
      iWand (P xs) (fupd (Set.univ \ Set.univ) (Set.univ \ Set.univ)
        (iSep (P (intV 42 :: xs)) (ownInProgFrag γ_c {intV 42})))) := by
    refine forall_intro fun xs => wand_intro ?_
    refine entails_trans (sep_elim_r _ _) ?_
    change Entails
      (iSep (ownInProgAuth γ_c (Multiset.ofList xs)) (iPure (∀ y ∈ xs, y = intV 42))) _
    refine entails_trans (sep_comm_entails _ _) (pure_elim fun hall => ?_)
    have hsdiff : (Set.univ \ Set.univ : Mask) = ∅ := Set.sdiff_self
    rw [hsdiff]
    refine entails_trans (fupd_inProg_insert ∅ γ_c (Multiset.ofList xs) (intV 42))
      (fupd_mono ∅ ∅ ?_)
    have hms : Multiset.ofList xs + {intV 42} = Multiset.ofList (intV 42 :: xs) := by
      rw [add_comm, Multiset.singleton_add]
      rfl
    rw [hms]
    refine sep_mono ?_ (entails_refl _)
    have hall' : ∀ y ∈ intV 42 :: xs, y = intV 42 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · rfl
      · exact hall y hmem
    exact entails_trans (pure_sep_intro hall') (sep_comm_entails _ _)
  have hpush_call : Entails (iSep (isStack Set.univ P st) (ownCPFrag ({stackOp} : Multiset CP)))
      (wp Set.univ (.app (.app (.val stackPushVal) (.val st)) (.val (intV 42)))
        (fun r => iSep (iPure (r = unitV)) (ownInProgFrag γ_c {intV 42}))) := by
    refine entails_trans (sep_true_left_intro _) ?_
    refine entails_trans (sep_mono hU_push (entails_refl _)) ?_
    rw [show iSep (iForall fun xs => iWand (P xs)
          (fupd (Set.univ \ Set.univ) (Set.univ \ Set.univ)
            (iSep (P (intV 42 :: xs)) (ownInProgFrag γ_c {intV 42}))))
        (iSep (isStack Set.univ P st) (ownCPFrag ({stackOp} : Multiset CP))) =
      iSep (isStack Set.univ P st)
        (iSep (iForall fun xs => iWand (P xs)
          (fupd (Set.univ \ Set.univ) (Set.univ \ Set.univ)
            (iSep (P (intV 42 :: xs)) (ownInProgFrag γ_c {intV 42}))))
          (ownCPFrag ({stackOp} : Multiset CP))) by ac_rfl]
    exact stackPush_spec P st (intV 42) (fun _ => ownInProgFrag γ_c {intV 42})
  refine entails_trans (sep_mono hpush_call (entails_refl _)) ?_
  refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun r_p => ?_)
  refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun _ => ?_)
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_seq_val Set.univ r_p _ Post)
  refine later_mono (later_mono ?_)
  -- Burn 2nd `cpMailboxStep`, then invoke `stackPop_spec`!
  rw [show iSep (ownInProgFrag γ_c {intV 42})
      (iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (isStack Set.univ P st) (ownCPFrag ({stackOp} : Multiset CP)))) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (isStack Set.univ P st)
        (iSep (ownInProgFrag γ_c {intV 42}) (ownCPFrag ({stackOp} : Multiset CP)))) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Build `iAnd Upop_cons Upop_nil` from `ownInProgFrag γ_c {intV 42}`!
  have hUpop : Entails (ownInProgFrag γ_c {intV 42})
      (iAnd
        (iForall fun v => iForall fun xs =>
          iWand (P (v :: xs)) (fupd (Set.univ \ Set.univ) (Set.univ \ Set.univ)
            (iSep (P xs) (Post (someV v)))))
        (iWand (P []) (fupd (Set.univ \ Set.univ) (Set.univ \ Set.univ)
          (iSep (P []) (Post noneV))))) := by
    have hsdiff : (Set.univ \ Set.univ : Mask) = ∅ := Set.sdiff_self
    rw [hsdiff]
    refine and_intro ?_ ?_
    · -- Cons branch: `v = intV 42`, erase `{intV 42}` from `γ_c`, conclude `someV v = someV #42`!
      refine forall_intro fun v => forall_intro fun xs => wand_intro ?_
      change Entails
        (iSep (ownInProgFrag γ_c {intV 42})
          (iSep (ownInProgAuth γ_c (Multiset.ofList (v :: xs)))
            (iPure (∀ y ∈ v :: xs, y = intV 42)))) _
      rw [show iSep (ownInProgFrag γ_c {intV 42})
          (iSep (ownInProgAuth γ_c (Multiset.ofList (v :: xs)))
            (iPure (∀ y ∈ v :: xs, y = intV 42))) =
        iSep (iPure (∀ y ∈ v :: xs, y = intV 42))
          (iSep (ownInProgAuth γ_c (Multiset.ofList (v :: xs)))
            (ownInProgFrag γ_c {intV 42})) by ac_rfl]
      refine pure_elim fun hall => ?_
      have hv : v = intV 42 := hall v (List.mem_cons_self ..)
      have hall_xs : ∀ y ∈ xs, y = intV 42 :=
        fun y hy => hall y (List.mem_cons_of_mem v hy)
      subst hv
      refine entails_trans (fupd_inProg_erase ∅ γ_c (Multiset.ofList (intV 42 :: xs)) (intV 42))
        (fupd_mono ∅ ∅ ?_)
      have herase : (Multiset.ofList (intV 42 :: xs)).erase (intV 42) = Multiset.ofList xs := by
        simp
      rw [herase]
      refine entails_trans (pure_sep_intro (rfl : someV (intV 42) = someV (intV 42))) ?_
      refine entails_trans (sep_comm_entails _ _) (sep_mono ?_ (entails_refl _))
      exact entails_trans (pure_sep_intro hall_xs) (sep_comm_entails _ _)
    · -- Nil branch: `{intV 42} ≤ 0` is impossible (`False`), so `false_elim` closes!
      refine wand_intro ?_
      change Entails
        (iSep (ownInProgFrag γ_c {intV 42})
          (iSep (ownInProgAuth γ_c (Multiset.ofList []))
            (iPure (∀ y ∈ ([] : List Val), y = intV 42)))) _
      rw [show iSep (ownInProgFrag γ_c {intV 42})
          (iSep (ownInProgAuth γ_c (Multiset.ofList []))
            (iPure (∀ y ∈ ([] : List Val), y = intV 42))) =
        iSep (iSep (ownInProgAuth γ_c 0) (ownInProgFrag γ_c {intV 42}))
          (iPure (∀ y ∈ ([] : List Val), y = intV 42)) by ac_rfl]
      refine entails_trans (sep_elim_l _ _) ?_
      refine entails_trans (ownInProg_auth_frag_valid γ_c 0 {intV 42}) ?_
      refine pure_elim' fun hle => ?_
      have hmem : intV 42 ∈ (0 : Multiset Val) := Multiset.singleton_le.mp hle
      exact nomatch hmem
  refine entails_trans (sep_mono (entails_refl _) (sep_mono hUpop (entails_refl _))) ?_
  exact stackPop_spec P st Post

/-- Unconditional end-to-end total-correctness witness combining `newStack_spec`, `stackPush_spec`,
`stackPop_spec`, `wp_adequacy`, and Theorem 1 (`safe_termination_of_wp_and_enoughBurns`):
starting from `⟨[stackClientExpr], State.withCallPerms {stackOp + 1}⟩`, execution never diverges,
every reachable configuration is safe, and there exists a finite terminal all-values execution
whose main thread returns `SOME #42`. -/
public theorem stackClient_safe_termination :
    let ρ₀ : Cfg := ⟨[stackClientExpr], State.withCallPerms ({stackOp + 1} : Multiset CP)⟩
    (¬ Diverges ρ₀) ∧
    (∀ ρ', TpSteps ρ₀ ρ' →
      SafeCfg ρ' ∧ ∀ v rest, ρ'.threads = .val v :: rest → v = someV (intV 42)) ∧
    (∃ ρ_fin v rest, TpSteps ρ₀ ρ_fin ∧ TerminalCfg ρ_fin ∧
      ρ_fin.threads = .val v :: rest ∧ v = someV (intV 42)) :=
  safe_termination_of_wp_and_enoughBurns enoughBurnsExpr_stackClient stackClient_wp

end Papers.arxiv_2212_14126
