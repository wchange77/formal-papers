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

import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2212_14126.Adequacy

/-!
# Helping Mailbox, Linked Lists, and Call-Permission Hierarchy (Chapter 4)

This module formalizes the supporting infrastructure for Chapter 4 of `arXiv:2212.14126`
(the concurrent stack with helping):

## Main definitions

- `cpMailboxStep`, `cpPut`, `cpTry`, `cpSuccess`, `stackOpPrev`, `stackOp`: well-founded call
  permission hierarchy (Figure 13 / Figure 14 / Figure 16 / Figure 17).
- `isList`: linked-list separation logic representation predicate (Section 6.2).
- `inProgInvalid`: multiset filter `[x ∈ in_progress | x ≠ v]` tracking invalidated threads
  needing a `CP_TRY` compensation permission (Figure 15).
- `offerInv`, `mailboxInv`, `isMailbox`: side-channel helping mailbox invariant using `OneShot`
  ghost tokens and impredicative invariants.
- `mkMailboxVal`, `mailboxPutVal`, `mailboxGetVal`: concrete HeapLang^< helping mailbox code.

## Main results

- `inProgInvalid_add_self`, `inProgInvalid_card_le`, `inProgInvalid_erase_ne`: compensation
  accounting arithmetic for `stackInv`.
- `isTimeless_isList`, `isList_isUnboxed`: timelessness and unboxed-head safety for linked lists.
- `enoughBurnsVal_mkMailbox`, `enoughBurnsVal_mailboxPut`, `enoughBurnsVal_mailboxGet`:
  syntactic burn-check witnesses (`enoughBurnsVal = true`).
- `mkMailbox_spec`, `mailboxPut_spec`, `mailboxGet_spec`: HoCAP-style specifications with
  call permissions for the helping side-channel.
-/

public section

namespace Papers.arxiv_2212_14126

/-! ### AC equality for `iSep` (`Std.Associative` / `Std.Commutative`) -/

/-- Exact equality `iSep P Q = iSep Q P` (enabling `ac_rfl` on `IProp` contexts). -/
public theorem iSep_comm (P Q : IProp) : iSep P Q = iSep Q P := by
  apply IProp.ext
  funext k w r
  apply propext
  simp only [iSep_holds_iff]
  constructor <;> rintro ⟨r₁, r₂, hr, h₁, h₂⟩
  · exact ⟨r₂, r₁, hr.trans (ResourceAlgebra.op_comm r₁ r₂), h₂, h₁⟩
  · exact ⟨r₂, r₁, hr.trans (ResourceAlgebra.op_comm r₁ r₂), h₂, h₁⟩

/-- Exact equality `iSep (iSep P Q) R = iSep P (iSep Q R)`. -/
public theorem iSep_assoc (P Q R : IProp) : iSep (iSep P Q) R = iSep P (iSep Q R) := by
  apply IProp.ext
  funext k w r
  apply propext
  simp only [iSep_holds_iff]
  constructor
  · rintro ⟨r₁₂, r₃, hr, ⟨r₁, r₂, hr₁₂, h₁, h₂⟩, h₃⟩
    exact ⟨r₁, ResourceAlgebra.op r₂ r₃, by rw [hr, hr₁₂, ResourceAlgebra.op_assoc],
      h₁, ⟨r₂, r₃, rfl, h₂, h₃⟩⟩
  · rintro ⟨r₁, r₂₃, hr, h₁, ⟨r₂, r₃, hr₂₃, h₂, h₃⟩⟩
    exact ⟨ResourceAlgebra.op r₁ r₂, r₃, by rw [hr, hr₂₃, ResourceAlgebra.op_assoc],
      ⟨r₁, r₂, rfl, h₁, h₂⟩, h₃⟩

local instance instStdAssocIProp : Std.Associative iSep where
  assoc := iSep_assoc

local instance instStdCommIProp : Std.Commutative iSep where
  comm := iSep_comm

/-- Local `Inhabited Val` witness used for `later_exists_equiv`. -/
local instance instInhabitedVal : Inhabited Val := ⟨unitV⟩

/-! ### Call-permission hierarchy (Figures 13–17) -/

/-- Internal mailbox / let-binding step permission level (`1`). -/
@[expose] public def cpMailboxStep : CP := 1

/-- Call permission level for mailbox operations `put`/`get` and retries (`CP_PUT = 2`). -/
@[expose] public def cpPut : CP := 2

/-- Call permission level for retrying a stack operation (`CP_TRY = 3`). -/
@[expose] public def cpTry : CP := 3

/-- Call permission level burned upon successful CAS (`CP_SUCCESS = 4`). -/
@[expose] public def cpSuccess : CP := 4

/-- Intermediate stack wrapper permission (`STACK_OP - 1 = 5`, Figure 17). -/
@[expose] public def stackOpPrev : CP := 5

/-- Top-level client-facing stack operation permission (`STACK_OP = 6`, Figures 14 & 17). -/
@[expose] public def stackOp : CP := 6

/-! ### Namespace splitting, multiset compensation, and ghost-update lemmas -/

/-- Every infinite invariant namespace `N : Mask` splits into two disjoint infinite sub-namespaces
`N₁, N₂ ⊆ N` (used to separate the stack invariant namespace from the mailbox namespace inside
a single client-facing namespace `N`). -/
public theorem mask_infinite_split {N : Mask} (hinf : N.Infinite) :
    ∃ N₁ N₂ : Mask, N₁.Infinite ∧ N₂.Infinite ∧ Disjoint N₁ N₂ ∧ N₁ ⊆ N ∧ N₂ ⊆ N := by
  let f : ℕ → InvId := Nat.nth (· ∈ N)
  have hf_strict : StrictMono f := Nat.nth_strictMono hinf
  have hf_mem : ∀ k, f k ∈ N := fun k => Nat.nth_mem_of_infinite hinf k
  let N₁ : Mask := Set.range fun k => f (2 * k)
  let N₂ : Mask := Set.range fun k => f (2 * k + 1)
  have h1_inj : Function.Injective (fun k => f (2 * k)) :=
    hf_strict.injective.comp (fun a b hab => by omega)
  have h2_inj : Function.Injective (fun k => f (2 * k + 1)) :=
    hf_strict.injective.comp (fun a b hab => by omega)
  refine ⟨N₁, N₂, Set.infinite_range_of_injective h1_inj, Set.infinite_range_of_injective h2_inj,
    ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    have := hf_strict.injective hb
    omega
  · rintro x ⟨a, rfl⟩; exact hf_mem (2 * a)
  · rintro x ⟨b, rfl⟩; exact hf_mem (2 * b + 1)

/-- Invalidated registrations `[x ∈ M | x ≠ v]` (Figure 15). -/
public noncomputable def inProgInvalid (v : Val) (M : Multiset Val) : Multiset Val :=
  M.filter (· ≠ v)

/-- Empty `in_progress` multiset has zero invalidated registrations. -/
public theorem inProgInvalid_zero (v : Val) : inProgInvalid v 0 = 0 := by
  simp [inProgInvalid]

/-- Registering the current head `v` into `in_progress` adds no invalidated entries. -/
public theorem inProgInvalid_add_self (v : Val) (M : Multiset Val) :
    (inProgInvalid v (M + {v})).card = (inProgInvalid v M).card := by
  simp [inProgInvalid, Multiset.filter_add]

/-- The number of invalidated registrations never exceeds the total size of `in_progress`. -/
public theorem inProgInvalid_card_le (v : Val) (M : Multiset Val) :
    (inProgInvalid v M).card ≤ M.card :=
  Multiset.card_le_card (Multiset.filter_le _ M)

/-- Removing an invalidated registration `tail ∈ M` (`tail ≠ v`) decreases the invalidated count
by exactly `1`. -/
public theorem inProgInvalid_erase_ne {v tail : Val} {M : Multiset Val}
    (hmem : tail ∈ M) (hne : tail ≠ v) :
    (inProgInvalid v M).card = (inProgInvalid v (M.erase tail)).card + 1 := by
  have hcons : M = tail ::ₘ M.erase tail := (Multiset.cons_erase hmem).symm
  conv_lhs => rw [hcons]
  simp [inProgInvalid, hne]

/-- Splitting replicated call permissions: `◯ [(a + b) · cp] ⊣⊢ ◯ [a · cp] ∗ ◯ [b · cp]`. -/
public theorem ownCPFrag_replicate_add (a b : ℕ) (cp : CP) :
    IPropEquiv (ownCPFrag (Multiset.replicate (a + b) cp))
      (iSep (ownCPFrag (Multiset.replicate a cp)) (ownCPFrag (Multiset.replicate b cp))) := by
  rw [Multiset.replicate_add]
  exact ownCPFrag_add _ _

/-- Weakening replicated call permissions in affine BI (`a ≤ b`). -/
public theorem ownCPFrag_replicate_le {a b : ℕ} (hab : a ≤ b) (cp : CP) :
    Entails (ownCPFrag (Multiset.replicate b cp)) (ownCPFrag (Multiset.replicate a cp)) := by
  have heq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [heq]
  exact entails_trans (ownCPFrag_replicate_add a (b - a) cp).mp (sep_elim_l _ _)

/-- Inserting a registration `v` into `in_progress` inside `fupd`. -/
public theorem fupd_inProg_insert (E : Mask) (γ : GName) (M : Multiset Val) (v : Val) :
    Entails (ownInProgAuth γ M)
      (fupd E E (iSep (ownInProgAuth γ (M + {v})) (ownInProgFrag γ {v}))) := by
  have hunit : ResourceAlgebra.op (Auth.full M) (Auth.fragElem (0 : Multiset Val)) =
      Auth.full M := ResourceAlgebra.op_unit _
  have hupd := HeapLangRes.frameUpdate_ofInProg γ (Auth.multiset_update_add M 0 {v})
  rw [hunit, zero_add] at hupd
  refine entails_trans (fupd_own_update E hupd) (fupd_mono E E ?_)
  rw [HeapLangRes.ofInProg_op]
  exact (own_op_equiv _ _).mp

/-- Removing a registered receipt `◯ {v}` from `● M` inside `fupd`. -/
public theorem fupd_inProg_erase (E : Mask) (γ : GName) (M : Multiset Val) (v : Val) :
    Entails (iSep (ownInProgAuth γ M) (ownInProgFrag γ {v}))
      (fupd E E (ownInProgAuth γ (M.erase v))) := by
  refine entails_trans (own_op_equiv _ _).mpr ?_
  rw [← HeapLangRes.ofInProg_op]
  have hupd := HeapLangRes.frameUpdate_ofInProg γ
    (Auth.multiset_update_sub (M := M) (N := {v}) (K := {v}) (le_refl _))
  have hsub0 : ({v} : Multiset Val) - {v} = 0 := by simp
  have hsubM : M - {v} = M.erase v := Multiset.sub_singleton v M
  rw [hsub0, hsubM, show ResourceAlgebra.op (Auth.full (M.erase v))
      (Auth.fragElem (0 : Multiset Val)) = Auth.full (M.erase v) from
    ResourceAlgebra.op_unit _] at hupd
  exact fupd_own_update E hupd

/-- Irreversibly deciding a pending one-shot offer token to `b : Bool`. -/
public theorem fupd_offer_shoot (E : Mask) (γ : GName) (b : Bool) :
    Entails (ownOfferPending γ) (fupd E E (ownOfferShot γ b)) :=
  fupd_own_update E (HeapLangRes.frameUpdate_ofOffer γ (OneShot.update_pending_to_shot b))

/-- A pending offer token cannot coexist with a decided offer token at the same ghost name `γ`. -/
public theorem ownOffer_pending_shot_false (γ : GName) (b : Bool) :
    Entails (iSep (ownOfferPending γ) (ownOfferShot γ b)) iFalse := by
  refine entails_trans (own_op_equiv _ _).mpr ?_
  refine entails_trans (own_valid _) ?_
  refine pure_elim' fun hv => ?_
  have hg := hv.2.2.2.1 γ
  change ResourceAlgebra.valid
    (ResourceAlgebra.op ((GhostMap.singleton γ (OneShot.pending : OneShot Bool)).lookup γ)
      ((GhostMap.singleton γ (OneShot.shot b)).lookup γ)) at hg
  rw [GhostMap.lookup_singleton_self, GhostMap.lookup_singleton_self] at hg
  exact False.elim hg

/-! ### Linked-list representation predicate `isList` (Section 6.2) -/

/-- Linked-list predicate `is_list xs v` (Section 6.2): represents a functional list `xs` in the
HeapLang^< heap starting at head value `v` (`NONE` or `SOME #l`). -/
public noncomputable def isList : List Val → Val → IProp
  | [], v => iPure (v = noneV)
  | x :: xs, v =>
      iExists fun l : Loc =>
        iExists fun t : Val =>
          iSep (iPure (v = someV (locV l)))
            (iSep (pointsTo l (.pairV x t)) (isList xs t))

/-- `isList xs v` is timeless for every `xs` and `v`. -/
public theorem isTimeless_isList (xs : List Val) (v : Val) : IsTimeless (isList xs v) := by
  induction xs generalizing v with
  | nil => exact isTimeless_iPure _
  | cons x xs ih =>
    refine isTimeless_iExists fun l => isTimeless_iExists fun t => ?_
    exact isTimeless_iSep (isTimeless_iPure _)
      (isTimeless_iSep (isTimeless_pointsTo l (.pairV x t)) (ih t))

/-- Every linked-list head value `v` satisfying `isList xs v` is unboxed (`NONE` or `SOME #l`),
guaranteeing `valsCompareSafe` for equality comparisons in CAS / `AtomicBlock`. -/
public theorem isList_isUnboxed (xs : List Val) (v : Val) :
    Entails (isList xs v) (iPure (v.isUnboxed = true)) := by
  cases xs with
  | nil =>
    refine pure_elim' fun hv => ?_
    subst hv
    exact pure_intro rfl
  | cons x xs =>
    refine exists_elim fun l => exists_elim fun t => ?_
    refine pure_elim fun hv => ?_
    subst hv
    exact pure_intro rfl

/-- Empty-list characterization: `isList [] v ⊣⊢ ⌜v = noneV⌝`. -/
public theorem isList_nil_eq (v : Val) : isList [] v = iPure (v = noneV) := by rfl

/-- Cons-list unfolding equation. -/
public theorem isList_cons_eq (x : Val) (xs : List Val) (v : Val) :
    isList (x :: xs) v =
      iExists fun l : Loc =>
        iExists fun t : Val =>
          iSep (iPure (v = someV (locV l)))
            (iSep (pointsTo l (.pairV x t)) (isList xs t)) := by rfl

/-- Introducing `isList (x :: xs) (someV (locV l))` from `l ↦ (x, t) ∗ isList xs t`. -/
public theorem isList_cons_intro (x : Val) (xs : List Val) (l : Loc) (t : Val) :
    Entails (iSep (pointsTo l (.pairV x t)) (isList xs t))
      (isList (x :: xs) (someV (locV l))) := by
  rw [isList_cons_eq]
  refine entails_trans ?_ (exists_intro _ l)
  refine entails_trans ?_ (exists_intro _ t)
  exact pure_sep_intro rfl

/-- If `isList xs noneV`, then `xs = []`. -/
public theorem isList_none_eq_nil (xs : List Val) :
    Entails (isList xs noneV) (iPure (xs = [])) := by
  cases xs with
  | nil => exact pure_intro rfl
  | cons x xs =>
    refine exists_elim fun l => exists_elim fun t => ?_
    refine pure_elim fun h => ?_
    cases h

/-- If `isList xs (someV (locV l))`, then `xs = x :: tl` with `l ↦ (x, t) ∗ isList tl t`. -/
public theorem isList_some_elim (xs : List Val) (l : Loc) :
    Entails (isList xs (someV (locV l)))
      (iExists fun x => iExists fun tl => iExists fun t =>
        iSep (iPure (xs = x :: tl)) (iSep (pointsTo l (.pairV x t)) (isList tl t))) := by
  cases xs with
  | nil =>
    refine pure_elim' fun h => ?_
    cases h
  | cons x tl =>
    refine exists_elim fun l' => exists_elim fun t => ?_
    refine pure_elim fun h => ?_
    cases h
    refine entails_trans ?_ (exists_intro _ x)
    refine entails_trans ?_ (exists_intro _ tl)
    refine entails_trans ?_ (exists_intro _ t)
    exact pure_sep_intro rfl

/-! ### Helping mailbox invariants and HeapLang^< implementation -/

/-- Auxiliary helper for stripping `▷` from a timeless proposition inside a separating conjunction
inside `fupd`: `▷ T ∗ R ⊢ |={E, E}=> T ∗ R`. -/
public theorem fupd_strip_later_timeless {T : IProp} (hT : IsTimeless T) (E : Mask) (R : IProp) :
    Entails (iSep (iLater T) R) (fupd E E (iSep T R)) :=
  entails_trans (sep_mono (later_timeless_fupd hT E) (entails_refl R)) (fupd_frame_r E E T R)

/-- Helper combining `wp_burn` when burning `cp` into `0` copies of `0` (`burnZeroE`). -/
public theorem wp_burn_zero (E : Mask) (e : Expr) {cp : CP} (hpos : 0 < cp) (Φ : Val → IProp) :
    Entails (iSep (ownCPFrag ({cp} : Multiset CP)) (iLater (wp E e Φ)))
      (wp E (burnZeroE cp e) Φ) := by
  refine entails_trans (sep_mono (entails_refl _)
    (later_mono (wand_intro (sep_elim_l (wp E e Φ) (ownCPFrag (Multiset.replicate 0 0)))))) ?_
  exact wp_burn E e (le_refl 0) hpos Φ

/-- Helper burning `cp` into `k` copies of `cp'` (with `k : ℕ`, `cp' < cp`). -/
public theorem wp_burn_nat (E : Mask) (e : Expr) {cp cp' : CP} (k : ℕ) (hlt : cp' < cp)
    (Φ : Val → IProp) :
    Entails (iSep (ownCPFrag ({cp} : Multiset CP))
      (iLater (iWand (ownCPFrag (Multiset.replicate k cp')) (wp E e Φ))))
      (wp E (.burn e cp (.val (intV k)) cp') Φ) := by
  have hk : (k : ℤ).toNat = k := Int.toNat_natCast k
  have h := wp_burn E e (Int.natCast_nonneg k) hlt Φ
  rwa [hk] at h

/-- Offer invariant for a single helping offer at immutable pair cell `o` and atomic flag
`fl`: starts pending (`fl ↦ #false` with pusher's update `U`), transitions via `CmpXchg`
either to accepted (`fl ↦ #true`, holding `Q` until pusher claims it with `γ`) or revoked
(`fl ↦ #true`, witnessed by `ownOfferShot γ false`). -/
public noncomputable def offerInv (N : Mask) (P : List Val → IProp) (v : Val) (Q : IProp)
    (γ : GName) (o fl : Loc) : IProp :=
  iSep (pointsTo o (.pairV (locV fl) v))
    (iExists fun b : Bool =>
      iSep (pointsTo fl (boolV b))
        (match b with
         | false => iForall fun xs =>
             iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q))
         | true => iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false)))

/-- Mailbox invariant at location `l_mb`: either `NONE`, or `SOME #o` accompanied by the
persistent invariant of a live/past offer at `o` in namespace `N_mb`. -/
public noncomputable def mailboxInv (N_mb N : Mask) (P : List Val → IProp) (l_mb : Loc) : IProp :=
  iExists fun w : Val =>
    iSep (pointsTo l_mb w)
      (iOr (iPure (w = noneV))
        (iExists fun o : Loc => iExists fun fl : Loc => iExists fun v : Val =>
          iExists fun Q : IProp => iExists fun γ : GName => iExists fun i_o : InvId =>
            iSep (iPure (w = someV (locV o) ∧ i_o ∈ N_mb))
              (knowInv i_o (offerInv N P v Q γ o fl))))

/-- Persistent representation predicate `is_mailbox` for a helping mailbox `m` with sub-namespace
`N_mb ⊆ N`. -/
public noncomputable def isMailbox (N_mb N : Mask) (P : List Val → IProp) (m : Val) : IProp :=
  iExists fun l_mb : Loc => iExists fun i_mb : InvId =>
    iSep (iPure (m = locV l_mb ∧ i_mb ∈ N_mb))
      (knowInv i_mb (mailboxInv N_mb N P l_mb))

/-- `isMailbox` is persistent and duplicable. -/
public theorem isMailbox_dup (N_mb N : Mask) (P : List Val → IProp) (m : Val) :
    Entails (isMailbox N_mb N P m) (iSep (isMailbox N_mb N P m) (isMailbox N_mb N P m)) := by
  refine exists_elim fun l_mb => exists_elim fun i_mb => ?_
  refine pure_elim fun hm => ?_
  have hpack : Entails (knowInv i_mb (mailboxInv N_mb N P l_mb)) (isMailbox N_mb N P m) := by
    refine entails_trans (pure_sep_intro hm) ?_
    refine entails_trans
      (exists_intro (fun i => iSep (iPure (m = locV l_mb ∧ i ∈ N_mb))
        (knowInv i (mailboxInv N_mb N P l_mb))) i_mb) ?_
    exact exists_intro (fun l => iExists fun i =>
      iSep (iPure (m = locV l ∧ i ∈ N_mb)) (knowInv i (mailboxInv N_mb N P l))) l_mb
  exact entails_trans (knowInv_dup i_mb _) (sep_mono hpack hpack)

/-- HeapLang^< value `mk_mailbox`: allocates a fresh empty mailbox `ref NONE`. -/
@[expose] public def mkMailboxVal : Val :=
  .recV .anon .anon (refE noneE)

/-- HeapLang^< value `mailbox_put`: posts an offer `(fl, v)` in mailbox `m`, attempts to revoke
it via `CmpXchg fl #false #true`, and returns `SOME v` on revocation or `NONE` if helped. -/
@[expose] public def mailboxPutVal : Val :=
  .recV .anon (.named "m")
    (lamE (.named "v")
      (.burn
        (letE "fl" (refE (.val (boolV false)))
          (burnZeroE cpMailboxStep
            (letE "o" (refE (.pair (.var "fl") (.var "v")))
              (burnZeroE cpMailboxStep
                (seqE (.store (.var "m") (someE (.var "o")))
                  (burnZeroE cpMailboxStep
                    (.ite (.snd (.cmpXchg (.var "fl") (.val (boolV false)) (.val (boolV true))))
                      (someE (.var "v"))
                      noneE)))))))
        cpPut (.val (intV 3)) cpMailboxStep))

/-- HeapLang^< value `mailbox_get`: reads the current offer from `m` (if any) and tries to
claim it via `CmpXchg fl #false #true`, returning `SOME v` on success or `NONE` otherwise. -/
@[expose] public def mailboxGetVal : Val :=
  .recV .anon (.named "m")
    (.burn
      (.case (.load (.var "m"))
        (lamE .anon noneE)
        (lamE (.named "o")
          (burnZeroE cpMailboxStep
            (letE "p" (.load (.var "o"))
              (burnZeroE cpMailboxStep
                (.ite (.snd (.cmpXchg (.fst (.var "p")) (.val (boolV false)) (.val (boolV true))))
                  (someE (.snd (.var "p")))
                  noneE))))))
      cpPut (.val (intV 2)) cpMailboxStep)

/-- Syntactic burn check for `mkMailboxVal`. -/
public theorem enoughBurnsVal_mkMailbox : enoughBurnsVal mkMailboxVal = true := by rfl

/-- Syntactic burn check for `mailboxPutVal`. -/
public theorem enoughBurnsVal_mailboxPut : enoughBurnsVal mailboxPutVal = true := by rfl

/-- Syntactic burn check for `mailboxGetVal`. -/
public theorem enoughBurnsVal_mailboxGet : enoughBurnsVal mailboxGetVal = true := by rfl

/-! ### Mailbox HoCAP specifications -/

/-- Specification of `mkMailboxVal #()`: allocates an empty mailbox invariant in any infinite
namespace `N_mb`. -/
public theorem mkMailbox_spec {N_mb N : Mask} (hinf : N_mb.Infinite) (P : List Val → IProp) :
    ValidIProp (wp Set.univ (.app (.val mkMailboxVal) (.val unitV)) (isMailbox N_mb N P)) := by
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ .anon .anon (refE noneE) unitV (isMailbox N_mb N P))
  refine later_mono ?_
  refine entails_trans ?_ (wp_fupd_post Set.univ (refE noneE) (isMailbox N_mb N P))
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_
    (wp_alloc_one Set.univ noneV (fun v => fupd Set.univ Set.univ (isMailbox N_mb N P v)))
  refine later_mono (forall_intro fun l_mb => wand_intro ?_)
  refine entails_trans (sep_elim_r _ _) ?_
  have hinv_init : Entails (pointsTo l_mb noneV) (iLater (mailboxInv N_mb N P l_mb)) := by
    refine entails_trans ?_ (later_intro _)
    refine entails_trans ?_ (exists_intro _ noneV)
    refine entails_trans (sep_true_right_intro _) ?_
    exact sep_mono (entails_refl _) (entails_trans (pure_intro rfl) (or_intro_left _ _))
  refine entails_trans hinv_init ?_
  refine entails_trans (inv_alloc hinf Set.univ (mailboxInv N_mb N P l_mb)) (fupd_mono _ _ ?_)
  refine exists_elim fun i_mb => pure_elim fun hi => ?_
  refine entails_trans (pure_sep_intro (⟨rfl, hi⟩ : locV l_mb = locV l_mb ∧ i_mb ∈ N_mb)) ?_
  refine entails_trans
    (exists_intro (fun i => iSep (iPure (locV l_mb = locV l_mb ∧ i ∈ N_mb))
      (knowInv i (mailboxInv N_mb N P l_mb))) i_mb) ?_
  exact exists_intro (fun l => iExists fun i =>
    iSep (iPure (locV l_mb = locV l ∧ i ∈ N_mb)) (knowInv i (mailboxInv N_mb N P l))) l_mb

/-- Introducing the `SOME #o` branch of `mailboxInv`. -/
private theorem mailboxInv_some_intro {N_mb N : Mask} {P : List Val → IProp}
    {o fl : Loc} {v : Val} {Q : IProp} {γ : GName} {i_o : InvId} {w : Val}
    (hp : w = someV (locV o) ∧ i_o ∈ N_mb) :
    Entails (knowInv i_o (offerInv N P v Q γ o fl))
      (iOr (iPure (w = noneV))
        (iExists fun o : Loc => iExists fun fl : Loc => iExists fun v : Val =>
          iExists fun Q : IProp => iExists fun γ : GName => iExists fun i_o : InvId =>
            iSep (iPure (w = someV (locV o) ∧ i_o ∈ N_mb))
              (knowInv i_o (offerInv N P v Q γ o fl)))) := by
  refine entails_trans ?_ (or_intro_right _ _)
  refine entails_trans ?_ (exists_intro _ o)
  refine entails_trans ?_ (exists_intro _ fl)
  refine entails_trans ?_ (exists_intro _ v)
  refine entails_trans ?_ (exists_intro _ Q)
  refine entails_trans ?_ (exists_intro _ γ)
  refine entails_trans ?_ (exists_intro _ i_o)
  exact pure_sep_intro hp

/-- Atomic store into the mailbox location `l_mb` publishing a new offer invariant. -/
private theorem wp_mailbox_publish {N_mb N : Mask} {P : List Val → IProp}
    {l_mb o fl : Loc} {v : Val} {Q : IProp} {γ : GName} {i_mb i_o : InvId}
    (_hi_mb : i_mb ∈ N_mb) (hi_o : i_o ∈ N_mb) :
    Entails
      (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb))
        (knowInv i_o (offerInv N P v Q γ o fl)))
      (wp Set.univ (.store (.val (locV l_mb)) (.val (someV (locV o))))
        (fun r => iPure (r = unitV))) := by
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_mb}) (isAtomic_store l_mb (someV (locV o))) _)
  refine entails_trans (sep_mono (inv_open (Set.mem_univ i_mb) _) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
  -- Unpack `▷ mailboxInv` using Figure 18 (`later_exists_equiv` + `later_sep_equiv`) for `l_mb`.
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (later_exists_equiv _).mp (entails_refl _)) ?_
  refine entails_trans (sep_exists_left _ _) ?_
  refine entails_trans ?_ (wp_fupd_intro _ _ _)
  refine exists_elim fun w => ?_
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (sep_elim_r _ _)) ?_
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo l_mb w) _ _)
    (fupd_mono _ _ ?_)
  -- Execute `wp_store` on `l_mb ↦ w` and re-close `mailboxInv` with `someV (locV o)`.
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_store (Set.univ \ {i_mb}) l_mb w (someV (locV o)) _)
  have hclose_body : Entails
      (iSep (pointsTo l_mb (someV (locV o))) (knowInv i_o (offerInv N P v Q γ o fl)))
      (iLater (mailboxInv N_mb N P l_mb)) := by
    refine entails_trans ?_ (later_intro _)
    unfold mailboxInv
    refine entails_trans ?_ (exists_intro _ (someV (locV o)))
    exact sep_mono (entails_refl _) (mailboxInv_some_intro ⟨rfl, hi_o⟩)
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_comm_entails _ _) hclose_body)) ?_
  exact entails_trans (wand_elim_l _ _) (fupd_mono _ _ (pure_intro rfl))

/-- Atomic revocation check in `mailboxPut`: opens `offerInv`, runs `CmpXchg fl #false #true`,
and returns either `(true, U)` (offer revoked, recover update) or `(false, Q)` (helped!). -/
private theorem wp_offer_revoke {N : Mask} {P : List Val → IProp}
    {o fl : Loc} {v : Val} {Q : IProp} {γ : GName} {i_o : InvId} :
    Entails
      (iSep (knowInv i_o (offerInv N P v Q γ o fl)) (ownOfferPending γ))
      (wp Set.univ (.cmpXchg (.val (locV fl)) (.val (boolV false)) (.val (boolV true)))
        (fun res =>
          iOr
            (iSep (iPure (res = .pairV (boolV false) (boolV true)))
              (iForall fun xs =>
                iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q))))
            (iSep (iPure (res = .pairV (boolV true) (boolV false))) Q))) := by
  let U : IProp := iForall fun xs =>
    iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q))
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = .pairV (boolV false) (boolV true))) U)
        (iSep (iPure (res = .pairV (boolV true) (boolV false))) Q)
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_o}) (isAtomic_cmpXchg fl (boolV false) (boolV true)) Post)
  refine entails_trans (sep_mono (inv_open (Set.mem_univ i_o) _) (entails_refl _)) ?_
  refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro _ _ _)
  -- Unpack `▷ offerInv` into `o ↦ (fl, v)`, `b : Bool`, `fl ↦ b`, and `▷ (branch b)`.
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo o _) _ _)
    (fupd_mono _ _ ?_)
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (later_exists_equiv _).mp (entails_refl _))
      (sep_exists_left _ _))) ?_
  refine entails_trans (sep_exists_right _ _) (exists_elim fun b => ?_)
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _))
      (sep_assoc_left _ _ _))) ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (sep_comm_entails _ _)) ?_
  refine entails_trans ?_ (wp_fupd_intro (Set.univ \ {i_o}) _ _)
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo fl (boolV b)) _ _)
    (fupd_mono _ _ ?_)
  -- Case split on `b : Bool`.
  cases b with
  | false =>
    -- Pending offer: `CmpXchg` succeeds, shoot `γ` to `false` (revoked), recover `U`.
    refine entails_trans (sep_mono (entails_refl _) ?_)
      (wp_cmpXchg_suc (Set.univ \ {i_o}) fl (boolV false) (boolV false) (boolV true)
        (Or.inl rfl) rfl _)
    -- Move `o ↦ _`, `closing_wand`, `ownOfferPending γ` under `▷` alongside `▷ U`.
    refine entails_trans (sep_mono (later_intro _)
      (sep_mono (entails_refl _) (later_intro _))) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_sep_equiv _ _).mpr) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono (wand_intro ?_))
    -- Inside `▷`: shoot `ownOfferPending γ ⇝ ownOfferShot γ false`, re-close `offerInv`, keep `U`.
    rw [show iSep (iSep (pointsTo o (.pairV (locV fl) v))
        (iSep U (iSep (iWand (iLater (offerInv N P v Q γ o fl))
          (fupd (Set.univ \ {i_o}) Set.univ iTrue)) (ownOfferPending γ))))
        (pointsTo fl (boolV true)) =
      iSep (ownOfferPending γ)
        (iSep U (iSep (iWand (iLater (offerInv N P v Q γ o fl))
          (fupd (Set.univ \ {i_o}) Set.univ iTrue))
          (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true))))) by ac_rfl]
    refine fupd_bind (entails_trans (sep_mono (fupd_offer_shoot _ γ false) (entails_refl _))
      (fupd_frame_r _ _ _ _)) ?_
    rw [show iSep (ownOfferShot γ false)
        (iSep U (iSep (iWand (iLater (offerInv N P v Q γ o fl))
          (fupd (Set.univ \ {i_o}) Set.univ iTrue))
          (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true))))) =
      iSep (iSep (iWand (iLater (offerInv N P v Q γ o fl))
        (fupd (Set.univ \ {i_o}) Set.univ iTrue))
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (pointsTo fl (boolV true)) (ownOfferShot γ false)))) U by ac_rfl]
    have hclose : Entails
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (pointsTo fl (boolV true)) (ownOfferShot γ false)))
        (iLater (offerInv N P v Q γ o fl)) := by
      refine entails_trans ?_ (later_intro _)
      refine sep_mono (entails_refl _) ?_
      refine entails_trans ?_ (exists_intro _ true)
      exact sep_mono (entails_refl _) (or_intro_right _ _)
    refine entails_trans (sep_mono
      (entails_trans (sep_mono (entails_refl _) hclose) (wand_elim_l _ _))
      (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
    exact entails_trans (sep_elim_r _ _) (entails_trans (pure_sep_intro rfl) (or_intro_left _ _))
  | true =>
    -- Already taken/revoked: `CmpXchg` fails; `ownOfferPending γ` rules out `shot` branches → `Q`!
    refine entails_trans (sep_mono (entails_refl _) ?_)
      (wp_cmpXchg_fail (Set.univ \ {i_o}) fl (boolV true) (boolV false) (boolV true)
        (Or.inl rfl) (by intro h; cases h) _)
    refine entails_trans (sep_mono (later_intro _)
      (sep_mono (entails_refl _) (later_intro _))) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_sep_equiv _ _).mpr) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono (wand_intro ?_))
    rw [show iSep (iSep (pointsTo o (.pairV (locV fl) v))
        (iSep (iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false))
          (iSep (iWand (iLater (offerInv N P v Q γ o fl))
            (fupd (Set.univ \ {i_o}) Set.univ iTrue)) (ownOfferPending γ))))
        (pointsTo fl (boolV true)) =
      iSep (iSep (ownOfferPending γ)
        (iSep (iWand (iLater (offerInv N P v Q γ o fl))
          (fupd (Set.univ \ {i_o}) Set.univ iTrue))
          (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true)))))
        (iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false)) by ac_rfl]
    refine wand_elim_r_of (or_elim (or_elim ?_ ?_) ?_)
    · -- Branch `Q`: shoot `pending ⇝ shot true`, re-close `offerInv`, keep `Q`!
      refine wand_intro ?_
      rw [show iSep Q
          (iSep (ownOfferPending γ)
            (iSep (iWand (iLater (offerInv N P v Q γ o fl))
              (fupd (Set.univ \ {i_o}) Set.univ iTrue))
              (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true))))) =
        iSep (ownOfferPending γ)
          (iSep Q (iSep (iWand (iLater (offerInv N P v Q γ o fl))
            (fupd (Set.univ \ {i_o}) Set.univ iTrue))
            (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true))))) by ac_rfl]
      refine fupd_bind (entails_trans (sep_mono (fupd_offer_shoot _ γ true) (entails_refl _))
        (fupd_frame_r _ _ _ _)) ?_
      rw [show iSep (ownOfferShot γ true)
          (iSep Q (iSep (iWand (iLater (offerInv N P v Q γ o fl))
            (fupd (Set.univ \ {i_o}) Set.univ iTrue))
            (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true))))) =
        iSep (iSep (iWand (iLater (offerInv N P v Q γ o fl))
          (fupd (Set.univ \ {i_o}) Set.univ iTrue))
          (iSep (pointsTo o (.pairV (locV fl) v))
            (iSep (pointsTo fl (boolV true)) (ownOfferShot γ true)))) Q by ac_rfl]
      have hclose : Entails
          (iSep (pointsTo o (.pairV (locV fl) v))
            (iSep (pointsTo fl (boolV true)) (ownOfferShot γ true)))
          (iLater (offerInv N P v Q γ o fl)) := by
        refine entails_trans ?_ (later_intro _)
        refine sep_mono (entails_refl _) ?_
        refine entails_trans ?_ (exists_intro _ true)
        exact sep_mono (entails_refl _) (entails_trans (or_intro_right Q _) (or_intro_left _ _))
      refine entails_trans (sep_mono
        (entails_trans (sep_mono (entails_refl _) hclose) (wand_elim_l _ _))
        (entails_refl _)) ?_
      refine entails_trans (fupd_frame_r _ _ _ _) (fupd_mono _ _ ?_)
      exact entails_trans (sep_elim_r _ _)
        (entails_trans (pure_sep_intro rfl) (or_intro_right _ _))
    · -- Branch `ownOfferShot γ true`: impossible with `ownOfferPending γ`!
      refine wand_intro ?_
      refine entails_trans (sep_mono (entails_refl _) (sep_elim_l _ _)) ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      exact entails_trans (ownOffer_pending_shot_false γ true) (false_elim _)
    · -- Branch `ownOfferShot γ false`: impossible with `ownOfferPending γ`!
      refine wand_intro ?_
      refine entails_trans (sep_mono (entails_refl _) (sep_elim_l _ _)) ?_
      refine entails_trans (sep_comm_entails _ _) ?_
      exact entails_trans (ownOffer_pending_shot_false γ false) (false_elim _)

/-- Specification of `mailboxPutVal m v`: consumes `◯ [CP_PUT]` and an atomic push update `U`,
returning either `NONE` with `Q` (helped by a concurrent popper) or `SOME v` with `U` intact. -/
public theorem mailboxPut_spec {N_mb N : Mask} (hinf : N_mb.Infinite) (P : List Val → IProp)
    (m v : Val) (Q : IProp) :
    let U : IProp := iForall fun xs =>
      iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q))
    Entails
      (iSep (isMailbox N_mb N P m) (iSep U (ownCPFrag ({cpPut} : Multiset CP))))
      (wp Set.univ (.app (.app (.val mailboxPutVal) (.val m)) (.val v))
        (fun res => iOr (iSep (iPure (res = noneV)) Q) (iSep (iPure (res = someV v)) U))) := by
  intro U
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = noneV)) Q) (iSep (iPure (res = someV v)) U)
  -- Unpack `isMailbox`.
  refine entails_trans (sep_exists_left _ _) (exists_elim fun l_mb => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun i_mb => ?_)
  refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hm => ?_)
  rcases hm with ⟨rfl, hi_mb⟩
  -- Step 1: evaluate `mailboxPutVal (locV l_mb)` then apply to `v`.
  have hfill1 : Expr.app (.app (.val mailboxPutVal) (.val (locV l_mb))) (.val v) =
      (Ectx.cons (.appL .hole v)).fill (.app (.val mailboxPutVal) (.val (locV l_mb))) := rfl
  rw [hfill1]
  refine entails_trans ?_ (wp_bind Set.univ (.cons (.appL .hole v)) _ Post)
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ .anon (.named "m") _ (locV l_mb) _)
  refine later_mono ?_
  -- `subst "m" (locV l_mb)` evaluates the outer `lamE "v" ...`.
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_rec Set.univ .anon (.named "v") _ _)
  refine later_mono ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ .anon (.named "v") _ v Post)
  refine later_mono ?_
  -- Step 2: burn `cpPut` into `3` copies of `cpMailboxStep`.
  conv => arg 2; arg 2; simp
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 3 (by decide : cpMailboxStep < cpPut) Post)
  -- Split `3 * cpMailboxStep` into `1 + 1 + 1`.
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (ownCPFrag_replicate_add 1 2 cpMailboxStep).mp
      (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 cpMailboxStep).mp))) ?_
  -- Step 3: `let: "fl" := ref #false in ...`
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE (.named "fl") _) .hole))
      (refE (.val (boolV false))) Post)
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_alloc_one Set.univ (boolV false) _)
  refine later_mono (forall_intro fun fl => wand_intro ?_)
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_let_val Set.univ "fl" (locV fl) _ Post)
  refine later_mono (later_mono ?_)
  -- Step 4: burn 1st `cpMailboxStep`.
  conv => arg 2; arg 2; simp
  rw [show iSep (iSep (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb)) U)
      (iSep (ownCPFrag (Multiset.replicate 1 cpMailboxStep))
        (iSep (ownCPFrag (Multiset.replicate 1 cpMailboxStep))
          (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))))
      (pointsTo fl (boolV false)) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (iSep (pointsTo fl (boolV false)) (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb)) U))
        (iSep (ownCPFrag (Multiset.replicate 1 cpMailboxStep))
          (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))) by
    simp only [Multiset.replicate_one]; ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Step 5: `let: "o" := ref (fl, v) in ...`
  refine entails_trans ?_
    (wp_bind Set.univ
      (.cons (.appR (lamE (.named "o") _) (.cons (.allocR (.val (intV 1)) .hole))))
      (.pair (.val (locV fl)) (.val v)) Post)
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_pair Set.univ (locV fl) v _)
  refine later_mono ?_
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE (.named "o") _) .hole))
      (refE (.val (.pairV (locV fl) v))) Post)
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_alloc_one Set.univ (.pairV (locV fl) v) _)
  refine later_mono (forall_intro fun o => wand_intro ?_)
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_let_val Set.univ "o" (locV o) _ Post)
  refine later_mono (later_mono ?_)
  -- Step 6: burn 2nd `cpMailboxStep`.
  conv => arg 2; arg 2; simp
  rw [show iSep (iSep (iSep (pointsTo fl (boolV false))
        (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb)) U))
      (iSep (ownCPFrag (Multiset.replicate 1 cpMailboxStep))
        (ownCPFrag (Multiset.replicate 1 cpMailboxStep))))
      (pointsTo o (.pairV (locV fl) v)) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (pointsTo o (.pairV (locV fl) v))
        (iSep (iSep (pointsTo fl (boolV false)) (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb)) U))
          (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))) by
    simp only [Multiset.replicate_one]; ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Step 7: allocate `γ` pending offer token and `offerInv` in `N_mb` inside `wp_fupd_intro`!
  refine entails_trans ?_ (wp_fupd_intro Set.univ _ Post)
  refine entails_trans (sep_true_left_intro _) ?_
  refine entails_trans (sep_mono (fupd_alloc_offer Set.univ) (entails_refl _)) ?_
  refine fupd_bind (fupd_frame_r Set.univ Set.univ _ _) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun γ => ?_)
  -- Allocate `offerInv N P v Q γ o fl` from `o ↦ (fl, v) ∗ fl ↦ #false ∗ U`, keeping `pending γ`.
  -- Context: `ownOfferPending γ ∗ (o ↦ _ ∗ ((fl ↦ #false ∗ (knowInv i_mb ∗ U)) ∗ 1_cp))`.
  have hsplit_offer : Entails
      (iSep (ownOfferPending γ)
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (iSep (pointsTo fl (boolV false))
            (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb)) U))
            (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))))
      (iSep (iLater (offerInv N P v Q γ o fl))
        (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb))
          (iSep (ownOfferPending γ) (ownCPFrag (Multiset.replicate 1 cpMailboxStep))))) := by
    rw [show iSep (ownOfferPending γ)
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (iSep (pointsTo fl (boolV false))
            (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb)) U))
            (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))) =
      iSep (iSep (pointsTo o (.pairV (locV fl) v)) (iSep (pointsTo fl (boolV false)) U))
        (iSep (knowInv i_mb (mailboxInv N_mb N P l_mb))
          (iSep (ownOfferPending γ) (ownCPFrag (Multiset.replicate 1 cpMailboxStep)))) by ac_rfl]
    refine sep_mono ?_ (entails_refl _)
    refine entails_trans ?_ (later_intro _)
    refine sep_mono (entails_refl _) ?_
    exact exists_intro (fun b : Bool => iSep (pointsTo fl (boolV b))
      (match b with
       | false => U
       | true => iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false))) false
  refine entails_trans hsplit_offer ?_
  refine fupd_bind (entails_trans (sep_mono (inv_alloc hinf Set.univ _) (entails_refl _))
    (fupd_frame_r Set.univ Set.univ _ _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun i_o => ?_)
  refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hi_o => ?_)
  refine entails_trans ?_ (fupd_intro Set.univ _)
  -- Duplicate `knowInv i_o`: one copy for publishing to `l_mb`, one copy for revoking!
  refine entails_trans (sep_mono (knowInv_dup i_o _) (entails_refl _)) ?_
  -- Step 8: evaluate `l_mb ← SOME o` inside `seqE`.
  refine entails_trans ?_
    (wp_bind Set.univ
      (.cons (.appR (lamE .anon _) (.cons (.storeR (.val (locV l_mb)) .hole))))
      (someE (.val (locV o))) Post)
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_injR Set.univ (locV o) _)
  refine later_mono ?_
  refine entails_trans ?_
    (wp_bind Set.univ (.cons (.appR (lamE .anon _) .hole))
      (.store (.val (locV l_mb)) (.val (someV (locV o)))) Post)
  -- Frame `(knowInv i_o ∗ (ownOfferPending γ ∗ 1_cp))` around `wp_mailbox_publish`.
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (sep_assoc_right _ _ _)) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _)) (sep_assoc_left _ _ _))) ?_
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _)) ?_
  refine entails_trans (sep_mono (wp_mailbox_publish hi_mb hi_o) (entails_refl _)) ?_
  refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun r => ?_)
  refine pure_elim fun hr => ?_
  subst hr
  refine entails_trans (later_intro _) ?_
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_seq_val Set.univ unitV _ Post)
  refine later_mono (later_mono ?_)
  -- Step 9: burn 3rd `cpMailboxStep`.
  rw [show iSep (knowInv i_o (offerInv N P v Q γ o fl))
      (iSep (ownOfferPending γ) (ownCPFrag (Multiset.replicate 1 cpMailboxStep))) =
    iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
      (iSep (ownOfferPending γ) (knowInv i_o (offerInv N P v Q γ o fl))) by
    simp only [Multiset.replicate_one]; ac_rfl]
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
  refine sep_mono (entails_refl _) (later_mono ?_)
  -- Step 10: `if: Snd (CmpXchg fl #false #true) then SOME v else NONE`!
  have hfill_cas : Expr.ite
      (.snd (.cmpXchg (.val (locV fl)) (.val (boolV false)) (.val (boolV true))))
      (someE (.val v)) noneE =
      (Ectx.cons (.ite (.cons (.snd .hole)) (someE (.val v)) noneE)).fill
        (.cmpXchg (.val (locV fl)) (.val (boolV false)) (.val (boolV true))) := rfl
  rw [hfill_cas]
  refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
  refine entails_trans (sep_comm_entails _ _) ?_
  refine entails_trans (wp_offer_revoke (N := N) (P := P) (o := o) (fl := fl) (v := v) (Q := Q)
    (γ := γ) (i_o := i_o)) (wp_mono Set.univ _ fun res => ?_)
  refine or_elim ?_ ?_
  · -- Revoked (`res = (#false, #true)`): return `SOME v` with `U`!
    refine pure_elim fun hres => ?_
    subst hres
    have hfill_snd : (Ectx.cons (.ite (.cons (.snd .hole)) (someE (.val v)) noneE)).fill
        (.val (.pairV (boolV false) (boolV true))) =
        (Ectx.cons (.ite .hole (someE (.val v)) noneE)).fill
          (.snd (.val (.pairV (boolV false) (boolV true)))) := rfl
    rw [hfill_snd]
    refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_snd Set.univ (boolV false) (boolV true) _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_ite_true Set.univ (someE (.val v)) noneE Post)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_injR Set.univ v Post)
    exact later_mono (entails_trans (pure_sep_intro rfl) (or_intro_right _ _))
  · -- Helped (`res = (#true, #false)`): return `NONE` with `Q`!
    refine pure_elim fun hres => ?_
    subst hres
    have hfill_snd : (Ectx.cons (.ite (.cons (.snd .hole)) (someE (.val v)) noneE)).fill
        (.val (.pairV (boolV true) (boolV false))) =
        (Ectx.cons (.ite .hole (someE (.val v)) noneE)).fill
          (.snd (.val (.pairV (boolV true) (boolV false)))) := rfl
    rw [hfill_snd]
    refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_snd Set.univ (boolV true) (boolV false) _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_ite_false Set.univ (someE (.val v)) noneE Post)
    refine later_mono ?_
    exact entails_trans (entails_trans (pure_sep_intro rfl) (or_intro_left _ _))
      (wp_val Set.univ noneV Post)

/-- Atomic load from `l_mb` inside `mailboxGet`: returns either `noneV` or `someV (locV o)`
accompanied by the persistent offer invariant `knowInv i_o (offerInv ...)`. -/
private theorem wp_mailbox_peek {N_mb N : Mask} {P : List Val → IProp}
    {l_mb : Loc} {i_mb : InvId} :
    Entails (knowInv i_mb (mailboxInv N_mb N P l_mb))
      (wp Set.univ (.load (.val (locV l_mb)))
        (fun w =>
          iOr (iPure (w = noneV))
            (iExists fun o : Loc => iExists fun fl : Loc => iExists fun v : Val =>
              iExists fun Q : IProp => iExists fun γ : GName => iExists fun i_o : InvId =>
                iSep (iPure (w = someV (locV o) ∧ i_o ∈ N_mb))
                  (knowInv i_o (offerInv N P v Q γ o fl))))) := by
  let Post : Val → IProp := fun w =>
    iOr (iPure (w = noneV))
      (iExists fun o : Loc => iExists fun fl : Loc => iExists fun v : Val =>
        iExists fun Q : IProp => iExists fun γ : GName => iExists fun i_o : InvId =>
          iSep (iPure (w = someV (locV o) ∧ i_o ∈ N_mb))
            (knowInv i_o (offerInv N P v Q γ o fl)))
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_mb}) (isAtomic_load l_mb) Post)
  refine entails_trans (inv_open (Set.mem_univ i_mb) _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro _ _ _)
  refine entails_trans (sep_mono (later_exists_equiv _).mp (entails_refl _)) ?_
  refine entails_trans (sep_exists_left _ _) (exists_elim fun w => ?_)
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo l_mb w) _ _)
    (fupd_mono _ _ ?_)
  -- Execute `wp_load`, leaving `▷ (Post w)` and closing wand in the continuation.
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (entails_refl _) (later_intro _))
      (entails_trans (later_sep_equiv _ _).mpr (later_mono (wand_intro ?_)))))
    (wp_load (Set.univ \ {i_mb}) l_mb w _)
  -- Inside `▷`: have `(Post w ∗ closing_wand) ∗ l_mb ↦ w`. Duplicate `Post w` (it is persistent!).
  have hdup : Entails (Post w) (iSep (Post w) (Post w)) := by
    refine or_elim
      (pure_elim' fun h => entails_trans (pure_sep_intro h)
        (sep_mono (or_intro_left _ _) (entails_trans (pure_intro h) (or_intro_left _ _))))
      (exists_elim fun o => exists_elim fun fl => exists_elim fun v =>
        exists_elim fun Q => exists_elim fun γ => exists_elim fun i_o =>
          pure_elim fun hp => entails_trans (knowInv_dup i_o _)
            (sep_mono (mailboxInv_some_intro hp) (mailboxInv_some_intro hp)))
  refine entails_trans (sep_mono (sep_mono hdup (entails_refl _)) (entails_refl _)) ?_
  -- Close `mailboxInv` using one copy of `Post w` and `l_mb ↦ w`, returning the other `Post w`.
  rw [show iSep (iSep (iSep (Post w) (Post w))
      (iWand (iLater (mailboxInv N_mb N P l_mb)) (fupd (Set.univ \ {i_mb}) Set.univ iTrue)))
      (pointsTo l_mb w) =
    iSep (Post w)
      (iSep (iWand (iLater (mailboxInv N_mb N P l_mb)) (fupd (Set.univ \ {i_mb}) Set.univ iTrue))
        (iSep (pointsTo l_mb w) (Post w))) by ac_rfl]
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (entails_refl _)
      (entails_trans (exists_intro (fun u => iSep (pointsTo l_mb u) (Post u)) w) (later_intro _)))
      (wand_elim_l _ _))) ?_
  exact entails_trans (fupd_frame_l _ _ _ _) (fupd_mono _ _ (sep_elim_l _ _))

/-- Atomic load of the immutable offer cell `o` from `knowInv i_o (offerInv N P v Q γ o fl)`. -/
private theorem wp_offer_load {N : Mask} {P : List Val → IProp}
    {o fl : Loc} {v : Val} {Q : IProp} {γ : GName} {i_o : InvId} :
    Entails (knowInv i_o (offerInv N P v Q γ o fl))
      (wp Set.univ (.load (.val (locV o))) (fun res => iPure (res = .pairV (locV fl) v))) := by
  refine entails_trans ?_
    (wp_atomic Set.univ (Set.univ \ {i_o}) (isAtomic_load o) _)
  refine entails_trans (inv_open (Set.mem_univ i_o) _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro _ _ _)
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo o _) _ _)
    (fupd_mono _ _ ?_)
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (entails_refl _) (later_intro _))
      (entails_trans (later_sep_equiv _ _).mpr (later_mono (wand_intro ?_)))))
    (wp_load (Set.univ \ {i_o}) o (.pairV (locV fl) v) _)
  refine entails_trans (sep_mono (sep_comm_entails _ _) (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_comm_entails _ _) (later_intro _))) ?_
  exact entails_trans (wand_elim_l _ _) (fupd_mono _ _ (pure_intro rfl))

/-- Atomic helping step inside `mailboxGet`: opens both `offerInv` (`i_o ∈ N_mb`) and the stack
invariant (`i_s ∈ N \ N_mb`) around `CmpXchg fl #false #true`; on success, atomically executes
both the pusher's update and the popper's update on `P xs` and deposits `Q` into `offerInv`. -/
private theorem wp_offer_accept {N_mb N : Mask} {P R : List Val → IProp}
    {o fl : Loc} {v : Val} {Q Upop : IProp} {γ : GName} {i_o i_s : InvId}
    (hsub : N_mb ⊆ N) (hi_o : i_o ∈ N_mb) (hi_s : i_s ∈ N) (hne : i_s ≠ i_o)
    (Ψ : Val → IProp)
    (huse : Entails Upop (iForall fun w => iForall fun xs =>
      iWand (P (w :: xs)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P xs) (Ψ (someV w)))))) :
    Entails
      (iSep (knowInv i_o (offerInv N P v Q γ o fl))
        (iSep (knowInv i_s (iExists fun xs => iSep (R xs) (P xs))) Upop))
      (wp Set.univ (.cmpXchg (.val (locV fl)) (.val (boolV false)) (.val (boolV true)))
        (fun res =>
          iOr (iSep (iPure (res = .pairV (boolV false) (boolV true))) (Ψ (someV v)))
              (iSep (iPure (res = .pairV (boolV true) (boolV false))) Upop))) := by
  let SInv : IProp := iExists fun xs => iSep (R xs) (P xs)
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = .pairV (boolV false) (boolV true))) (Ψ (someV v)))
        (iSep (iPure (res = .pairV (boolV true) (boolV false))) Upop)
  let E₁ : Mask := Set.univ \ {i_o}
  let E₂ : Mask := E₁ \ {i_s}
  have his_E1 : i_s ∈ E₁ := by simp [E₁, hne]
  have hmask_sub : Set.univ \ N ⊆ E₂ := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and] at hx
    simp only [E₂, E₁, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun h => hx (h ▸ hsub hi_o), fun h => hx (h ▸ hi_s)⟩
  refine entails_trans ?_
    (wp_atomic Set.univ E₂ (isAtomic_cmpXchg fl (boolV false) (boolV true)) Post)
  -- Open `offerInv` (`⊤ → E₁`), then open `SInv` (`E₁ → E₂`).
  refine fupd_bind (entails_trans (sep_mono (inv_open (Set.mem_univ i_o) _) (entails_refl _))
    (fupd_frame_r _ _ _ _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (entails_refl _)
      (entails_trans (sep_mono (inv_open his_E1 SInv) (entails_refl _))
        (fupd_frame_r _ _ _ _)))
      (fupd_frame_l _ _ _ _))) ?_
  refine entails_trans (fupd_frame_l _ _ _ _) (fupd_mono _ _ ?_)
  refine entails_trans ?_ (wp_fupd_intro E₂ _ _)
  -- Unpack `▷ offerInv` into `o ↦ _`, `b`, `fl ↦ b`, `▷ (branch b)`.
  refine entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _)) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo o _) E₂ _)
    (fupd_mono _ _ ?_)
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (later_exists_equiv _).mp (entails_refl _))
      (sep_exists_left _ _))) ?_
  refine entails_trans (sep_exists_right _ _) (exists_elim fun b => ?_)
  refine entails_trans (sep_mono (entails_refl _)
    (entails_trans (sep_mono (later_sep_equiv _ _).mp (entails_refl _))
      (sep_assoc_left _ _ _))) ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (sep_comm_entails _ _)) ?_
  refine entails_trans ?_ (wp_fupd_intro E₂ _ _)
  refine entails_trans (fupd_strip_later_timeless (isTimeless_pointsTo fl (boolV b)) E₂ _)
    (fupd_mono _ _ ?_)
  -- Helper closing `SInv` then `offerInv` back from `E₂ → E₁ → Set.univ`.
  cases b with
  | false =>
    -- Pending offer: `CmpXchg` succeeds! Strip `▷` from BOTH `U_push` and `SInv`!
    refine entails_trans (sep_mono (entails_refl _) ?_)
      (wp_cmpXchg_suc E₂ fl (boolV false) (boolV false) (boolV true) (Or.inl rfl) rfl _)
    -- Context: `o ↦ _ ∗ (▷ U_push ∗ (close_o ∗ ((▷ SInv ∗ close_s) ∗ Upop)))`.
    refine entails_trans (sep_mono (later_intro _)
      (sep_mono (entails_refl _)
        (sep_mono (later_intro _)
          (sep_mono (sep_mono (entails_refl _) (later_intro _)) (later_intro _))))) ?_
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (entails_refl _)
        (sep_mono (entails_refl _)
          (entails_trans (sep_mono (later_sep_equiv _ _).mpr (entails_refl _))
            (later_sep_equiv _ _).mpr)))) ?_
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (entails_refl _) (later_sep_equiv _ _).mpr)) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_sep_equiv _ _).mpr) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono (wand_intro ?_))
    -- Inside `▷`: pull out `xs` from `SInv`, run `U_push` + `Upop`, re-close `SInv` + `offerInv`!
    rw [show iSep (iSep (pointsTo o (.pairV (locV fl) v))
        (iSep (iForall fun xs =>
            iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q)))
          (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
            (iSep (iSep SInv (iWand (iLater SInv) (fupd E₂ E₁ iTrue))) Upop))))
        (pointsTo fl (boolV true)) =
      iSep SInv
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (pointsTo fl (boolV true))
            (iSep (iForall fun xs =>
                iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q)))
              (iSep Upop
                (iSep (iWand (iLater SInv) (fupd E₂ E₁ iTrue))
                  (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))))))) by
      ac_rfl]
    refine entails_trans (sep_exists_left _ _) (exists_elim fun xs => ?_)
    have hrun : Entails
        (iSep (iSep (iForall fun xs =>
            iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q)))
          Upop) (P xs))
        (fupd E₂ E₂ (iSep (P xs) (iSep Q (Ψ (someV v))))) := by
      refine entails_trans (sep_rotate_right _ _ _) ?_
      refine entails_trans (sep_mono
        (entails_trans (sep_mono (forall_elim _ xs) (entails_refl _))
          (entails_trans (wand_elim_l _ _) (fupd_mask_mono hmask_sub _)))
        (entails_refl _)) ?_
      refine fupd_bind (fupd_frame_r E₂ E₂ _ _) ?_
      refine entails_trans (sep_assoc_left _ _ _) ?_
      refine entails_trans (sep_mono (entails_refl _) (sep_comm_entails _ _)) ?_
      refine entails_trans (sep_assoc_right _ _ _) ?_
      refine entails_trans (sep_mono (sep_mono (entails_refl _)
        (entails_trans huse (entails_trans (forall_elim _ v) (forall_elim _ xs))))
        (entails_refl _)) ?_
      refine entails_trans (sep_mono (entails_trans (wand_elim_r _ _)
        (fupd_mask_mono hmask_sub _)) (entails_refl _)) ?_
      refine entails_trans (fupd_frame_r E₂ E₂ _ _) (fupd_mono E₂ E₂ ?_)
      refine entails_trans (sep_assoc_left _ _ _) ?_
      exact sep_mono (entails_refl _) (sep_comm_entails _ _)
    rw [show iSep (iSep (R xs) (P xs))
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (pointsTo fl (boolV true))
            (iSep (iForall fun xs =>
                iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q)))
              (iSep Upop
                (iSep (iWand (iLater SInv) (fupd E₂ E₁ iTrue))
                  (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))))))) =
      iSep (iSep (iSep (iForall fun xs =>
          iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q)))
        Upop) (P xs))
        (iSep (R xs)
          (iSep (iWand (iLater SInv) (fupd E₂ E₁ iTrue))
            (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
              (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true)))))) by ac_rfl]
    refine fupd_bind (entails_trans (sep_mono hrun (entails_refl _)) (fupd_frame_r E₂ E₂ _ _)) ?_
    rw [show iSep (iSep (P xs) (iSep Q (Ψ (someV v))))
        (iSep (R xs)
          (iSep (iWand (iLater SInv) (fupd E₂ E₁ iTrue))
            (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
              (iSep (pointsTo o (.pairV (locV fl) v)) (pointsTo fl (boolV true)))))) =
      iSep (iSep (iWand (iLater SInv) (fupd E₂ E₁ iTrue)) (iSep (R xs) (P xs)))
        (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
          (iSep (iSep (pointsTo o (.pairV (locV fl) v)) (iSep (pointsTo fl (boolV true)) Q))
            (Ψ (someV v)))) by ac_rfl]
    refine fupd_bind (entails_trans (sep_mono
      (entails_trans (sep_mono (entails_refl _)
        (entails_trans (exists_intro (fun l => iSep (R l) (P l)) xs) (later_intro _)))
        (wand_elim_l _ _)) (entails_refl _)) (fupd_frame_r E₂ E₁ _ _)) ?_
    refine entails_trans (sep_elim_r _ _) ?_
    rw [show iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
        (iSep (iSep (pointsTo o (.pairV (locV fl) v)) (iSep (pointsTo fl (boolV true)) Q))
          (Ψ (someV v))) =
      iSep (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
        (iSep (pointsTo o (.pairV (locV fl) v)) (iSep (pointsTo fl (boolV true)) Q)))
        (Ψ (someV v)) by ac_rfl]
    have hclose_off : Entails
        (iSep (pointsTo o (.pairV (locV fl) v)) (iSep (pointsTo fl (boolV true)) Q))
        (iLater (offerInv N P v Q γ o fl)) := by
      refine entails_trans ?_ (later_intro _)
      refine sep_mono (entails_refl _) ?_
      refine entails_trans ?_ (exists_intro _ true)
      exact sep_mono (entails_refl _) (entails_trans (or_intro_left Q _) (or_intro_left _ _))
    refine entails_trans (sep_mono
      (entails_trans (sep_mono (entails_refl _) hclose_off) (wand_elim_l _ _))
      (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r E₁ Set.univ _ _) (fupd_mono E₁ Set.univ ?_)
    exact entails_trans (sep_elim_r _ _) (entails_trans (pure_sep_intro rfl) (or_intro_left _ _))
  | true =>
    -- Already taken/revoked: `CmpXchg` fails; close `SInv` and `offerInv` unchanged, keep `Upop`.
    refine entails_trans (sep_mono (entails_refl _) ?_)
      (wp_cmpXchg_fail E₂ fl (boolV true) (boolV false) (boolV true) (Or.inl rfl)
        (by intro h; cases h) _)
    refine entails_trans (sep_mono (later_intro _)
      (sep_mono (entails_refl _)
        (sep_mono (later_intro _)
          (sep_mono (sep_mono (entails_refl _) (later_intro _)) (later_intro _))))) ?_
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (entails_refl _)
        (sep_mono (entails_refl _)
          (entails_trans (sep_mono (later_sep_equiv _ _).mpr (entails_refl _))
            (later_sep_equiv _ _).mpr)))) ?_
    refine entails_trans (sep_mono (entails_refl _)
      (sep_mono (entails_refl _) (later_sep_equiv _ _).mpr)) ?_
    refine entails_trans (sep_mono (entails_refl _) (later_sep_equiv _ _).mpr) ?_
    refine entails_trans (later_sep_equiv _ _).mpr (later_mono (wand_intro ?_))
    rw [show iSep (iSep (pointsTo o (.pairV (locV fl) v))
        (iSep (iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false))
          (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
            (iSep (iSep SInv (iWand (iLater SInv) (fupd E₂ E₁ iTrue))) Upop))))
        (pointsTo fl (boolV true)) =
      iSep (iSep (iWand (iLater SInv) (fupd E₂ E₁ iTrue)) SInv)
        (iSep (iSep (iWand (iLater (offerInv N P v Q γ o fl)) (fupd E₁ Set.univ iTrue))
          (iSep (pointsTo o (.pairV (locV fl) v))
            (iSep (pointsTo fl (boolV true))
              (iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false))))) Upop) by ac_rfl]
    refine fupd_bind (entails_trans (sep_mono
      (entails_trans (sep_mono (entails_refl _) (later_intro _)) (wand_elim_l _ _))
      (entails_refl _)) (fupd_frame_r E₂ E₁ _ _)) ?_
    refine entails_trans (sep_elim_r _ _) ?_
    have hclose_off : Entails
        (iSep (pointsTo o (.pairV (locV fl) v))
          (iSep (pointsTo fl (boolV true))
            (iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false))))
        (iLater (offerInv N P v Q γ o fl)) := by
      refine entails_trans ?_ (later_intro _)
      refine sep_mono (entails_refl _) ?_
      exact exists_intro (fun b : Bool => iSep (pointsTo fl (boolV b))
        (match b with
         | false => iForall fun xs =>
             iWand (P xs) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P (v :: xs)) Q))
         | true => iOr (iOr Q (ownOfferShot γ true)) (ownOfferShot γ false))) true
    refine entails_trans (sep_mono
      (entails_trans (sep_mono (entails_refl _) hclose_off) (wand_elim_l _ _))
      (entails_refl _)) ?_
    refine entails_trans (fupd_frame_r E₁ Set.univ _ _) (fupd_mono E₁ Set.univ ?_)
    exact entails_trans (sep_elim_r _ _) (entails_trans (pure_sep_intro rfl) (or_intro_right _ _))

/-- Specification of `mailboxGetVal m`: given a stack invariant `knowInv i_s (∃ xs, R xs ∗ P xs)`
with `i_s ∈ N \ N_mb`, a pop capability `Upop` entailing the non-empty pop view-shift, and
`◯ [CP_PUT]`, returns either `SOME v` with `Ψ (someV v)` (successfully helped a concurrent pusher)
or `NONE` with `Upop` intact. -/
public theorem mailboxGet_spec {N_mb N : Mask} (hsub : N_mb ⊆ N)
    (P R : List Val → IProp) (m : Val) {i_s : InvId} (hi_s : i_s ∈ N) (his_not : i_s ∉ N_mb)
    (Ψ : Val → IProp) (Upop : IProp)
    (huse : Entails Upop (iForall fun w => iForall fun xs =>
      iWand (P (w :: xs)) (fupd (Set.univ \ N) (Set.univ \ N) (iSep (P xs) (Ψ (someV w)))))) :
    Entails
      (iSep (isMailbox N_mb N P m)
        (iSep (knowInv i_s (iExists fun xs => iSep (R xs) (P xs)))
          (iSep Upop (ownCPFrag ({cpPut} : Multiset CP)))))
      (wp Set.univ (.app (.val mailboxGetVal) (.val m))
        (fun res =>
          iOr (iSep (iPure (res = noneV)) Upop)
              (iExists fun v => iSep (iPure (res = someV v)) (Ψ (someV v))))) := by
  let SInv : IProp := iExists fun xs => iSep (R xs) (P xs)
  let Post : Val → IProp := fun res =>
    iOr (iSep (iPure (res = noneV)) Upop)
        (iExists fun v => iSep (iPure (res = someV v)) (Ψ (someV v)))
  -- Unpack `isMailbox`.
  refine entails_trans (sep_exists_left _ _) (exists_elim fun l_mb => ?_)
  refine entails_trans (sep_exists_left _ _) (exists_elim fun i_mb => ?_)
  refine entails_trans (sep_assoc_left _ _ _) (pure_elim fun hm => ?_)
  rcases hm with ⟨rfl, hi_mb⟩
  -- Beta-reduce `mailboxGetVal (locV l_mb)`.
  refine entails_trans (later_intro _) ?_
  refine entails_trans ?_ (wp_beta Set.univ .anon (.named "m") _ (locV l_mb) Post)
  refine later_mono ?_
  conv => arg 2; arg 2; simp
  -- Burn `cpPut` into `2` copies of `cpMailboxStep`.
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_assoc_right _ _ _) ?_
  refine entails_trans (sep_comm_entails _ _) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
  refine entails_trans (sep_mono (entails_refl _) (later_mono (wand_intro ?_)))
    (wp_burn_nat Set.univ _ 2 (by decide : cpMailboxStep < cpPut) Post)
  -- Split `2 * cpMailboxStep` into `1 + 1`.
  refine entails_trans (sep_mono (entails_refl _) (ownCPFrag_replicate_add 1 1 cpMailboxStep).mp) ?_
  -- Evaluate `!(locV l_mb)` inside `.case`.
  have hfill_load : ∀ e₁ e₂, Expr.case (.load (.val (locV l_mb))) e₁ e₂ =
      (Ectx.cons (.case .hole e₁ e₂)).fill (.load (.val (locV l_mb))) := fun _ _ => rfl
  rw [hfill_load]
  refine entails_trans ?_ (wp_bind Set.univ _ (.load (.val (locV l_mb))) Post)
  -- Move `knowInv i_mb` to the left to apply `wp_mailbox_peek`.
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_assoc_left _ _ _) ?_
  refine entails_trans (sep_mono (wp_mailbox_peek (N_mb := N_mb) (N := N) (P := P)
    (l_mb := l_mb) (i_mb := i_mb)) (entails_refl _)) ?_
  refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun w => ?_)
  -- Case split on `w = noneV` vs `w = someV (locV o)`.
  refine entails_trans (sep_comm_entails _ _) ?_
  refine wand_elim_r_of (or_elim ?_ ?_)
  · -- `w = noneV`: take `Inl` branch, return `NONE` with `Upop`.
    refine pure_elim' fun hw => wand_intro ?_
    subst hw
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_case_inl Set.univ unitV _ _ Post)
    refine later_mono ?_
    have hfill_l : Expr.app (lamE .anon noneE) (.val unitV) =
        (Ectx.cons (.appL .hole unitV)).fill (lamE .anon noneE) := rfl
    rw [hfill_l]
    refine entails_trans ?_ (wp_bind Set.univ _ (lamE .anon noneE) Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_rec Set.univ .anon .anon noneE _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_beta Set.univ .anon .anon noneE unitV Post)
    refine later_mono ?_
    refine entails_trans (sep_elim_r _ _) ?_
    refine entails_trans (sep_elim_r _ _) ?_
    refine entails_trans (sep_elim_l _ _) ?_
    exact entails_trans (entails_trans (pure_sep_intro rfl) (or_intro_left _ _))
      (wp_val Set.univ noneV Post)
  · -- `w = someV (locV o)` with `knowInv i_o (offerInv N P v Q γ o fl)`.
    refine exists_elim fun o => exists_elim fun fl => exists_elim fun v =>
      exists_elim fun Q => exists_elim fun γ => exists_elim fun i_o =>
        pure_elim fun hp => wand_intro ?_
    rcases hp with ⟨rfl, hi_o⟩
    have hne_io : i_s ≠ i_o := fun heq => his_not (heq ▸ hi_o)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_case_inr Set.univ (locV o) _ _ Post)
    refine later_mono ?_
    have hfill_r : ∀ body, Expr.app (lamE (.named "o") body) (.val (locV o)) =
        (Ectx.cons (.appL .hole (locV o))).fill (lamE (.named "o") body) := fun _ => rfl
    rw [hfill_r]
    refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_rec Set.univ .anon (.named "o") _ _)
    refine later_mono ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_beta Set.univ .anon (.named "o") _ (locV o) Post)
    refine later_mono ?_
    conv => arg 2; arg 2; simp
    -- Burn 1st `cpMailboxStep` using `ac_rfl`.
    rw [show iSep (knowInv i_o (offerInv N P v Q γ o fl))
        (iSep (knowInv i_s SInv)
          (iSep Upop (iSep (ownCPFrag (Multiset.replicate 1 cpMailboxStep))
            (ownCPFrag (Multiset.replicate 1 cpMailboxStep))))) =
      iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (knowInv i_o (offerInv N P v Q γ o fl))
          (iSep (knowInv i_s SInv) (iSep Upop (ownCPFrag ({cpMailboxStep} : Multiset CP))))) by
      simp only [Multiset.replicate_one]; ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Duplicate `knowInv i_o`: one copy for `wp_offer_load`, one copy for `wp_offer_accept`.
    refine entails_trans (sep_mono (knowInv_dup i_o _) (entails_refl _)) ?_
    refine entails_trans ?_
      (wp_bind Set.univ (.cons (.appR (lamE (.named "p") _) .hole)) (.load (.val (locV o))) Post)
    rw [show iSep (iSep (knowInv i_o (offerInv N P v Q γ o fl))
        (knowInv i_o (offerInv N P v Q γ o fl)))
        (iSep (knowInv i_s SInv) (iSep Upop (ownCPFrag ({cpMailboxStep} : Multiset CP)))) =
      iSep (knowInv i_o (offerInv N P v Q γ o fl))
        (iSep (knowInv i_o (offerInv N P v Q γ o fl))
          (iSep (knowInv i_s SInv) (iSep Upop (ownCPFrag ({cpMailboxStep} : Multiset CP))))) by
      ac_rfl]
    refine entails_trans (sep_mono (wp_offer_load (N := N) (P := P) (o := o) (fl := fl) (v := v)
      (Q := Q) (γ := γ) (i_o := i_o)) (entails_refl _)) ?_
    refine entails_trans (wp_frame_r Set.univ _ _ _) (wp_mono Set.univ _ fun pval => ?_)
    refine pure_elim fun hpval => ?_
    subst hpval
    refine entails_trans (later_intro _) ?_
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_let_val Set.univ "p" (.pairV (locV fl) v) _ Post)
    refine later_mono (later_mono ?_)
    conv => arg 2; arg 2; simp
    -- Burn 2nd `cpMailboxStep`.
    rw [show iSep (knowInv i_o (offerInv N P v Q γ o fl))
        (iSep (knowInv i_s SInv) (iSep Upop (ownCPFrag ({cpMailboxStep} : Multiset CP)))) =
      iSep (ownCPFrag ({cpMailboxStep} : Multiset CP))
        (iSep (knowInv i_o (offerInv N P v Q γ o fl)) (iSep (knowInv i_s SInv) Upop)) by ac_rfl]
    refine entails_trans (sep_mono (entails_refl _) (later_intro _)) ?_
    refine entails_trans ?_ (wp_burn_zero Set.univ _ (by decide : 0 < cpMailboxStep) Post)
    refine sep_mono (entails_refl _) (later_mono ?_)
    -- Evaluate `Fst (fl, v)` inside `CmpXchg`, then run `wp_offer_accept`!
    have hfill_fst : Expr.ite
        (.snd (.cmpXchg (.fst (.val (.pairV (locV fl) v))) (.val (boolV false))
          (.val (boolV true))))
        (someE (.snd (.val (.pairV (locV fl) v)))) noneE =
      (Ectx.cons (.ite (.cons (.snd (.cons (.cmpXchgL .hole (boolV false) (boolV true)))))
        (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
        (.fst (.val (.pairV (locV fl) v))) := rfl
    rw [hfill_fst]
    refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
    refine entails_trans (later_intro _) ?_
    refine entails_trans ?_ (wp_fst Set.univ (locV fl) v _)
    refine later_mono ?_
    have hfill_cas : (Ectx.cons (.ite (.cons (.snd (.cons (.cmpXchgL .hole (boolV false)
        (boolV true))))) (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
        (.val (locV fl)) =
      (Ectx.cons (.ite (.cons (.snd .hole))
        (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
        (.cmpXchg (.val (locV fl)) (.val (boolV false)) (.val (boolV true))) := rfl
    rw [hfill_cas]
    refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
    refine entails_trans (wp_offer_accept hsub hi_o hi_s hne_io Ψ huse)
      (wp_mono Set.univ _ fun res => ?_)
    refine or_elim ?_ ?_
    · -- Accepted! Evaluate `Snd (#false, #true) = #true`, then `SOME (Snd (fl, v)) = SOME v`.
      refine pure_elim fun hres => ?_
      subst hres
      have hfill_snd : (Ectx.cons (.ite (.cons (.snd .hole))
          (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
          (.val (.pairV (boolV false) (boolV true))) =
        (Ectx.cons (.ite .hole (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
          (.snd (.val (.pairV (boolV false) (boolV true)))) := rfl
      rw [hfill_snd]
      refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_snd Set.univ (boolV false) (boolV true) _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_ite_true Set.univ _ noneE Post)
      refine later_mono ?_
      have hfill_v : someE (.snd (.val (.pairV (locV fl) v))) =
          (Ectx.cons (.injR .hole)).fill (.snd (.val (.pairV (locV fl) v))) := rfl
      rw [hfill_v]
      refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_snd Set.univ (locV fl) v _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_injR Set.univ v Post)
      refine later_mono ?_
      refine entails_trans ?_ (or_intro_right _ _)
      refine entails_trans ?_ (exists_intro _ v)
      exact pure_sep_intro rfl
    · -- Already taken: evaluate `Snd (#true, #false) = #false`, return `NONE` with `Upop`.
      refine pure_elim fun hres => ?_
      subst hres
      have hfill_snd : (Ectx.cons (.ite (.cons (.snd .hole))
          (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
          (.val (.pairV (boolV true) (boolV false))) =
        (Ectx.cons (.ite .hole (someE (.snd (.val (.pairV (locV fl) v)))) noneE)).fill
          (.snd (.val (.pairV (boolV true) (boolV false)))) := rfl
      rw [hfill_snd]
      refine entails_trans ?_ (wp_bind Set.univ _ _ Post)
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_snd Set.univ (boolV true) (boolV false) _)
      refine later_mono ?_
      refine entails_trans (later_intro _) ?_
      refine entails_trans ?_ (wp_ite_false Set.univ _ noneE Post)
      refine later_mono ?_
      exact entails_trans (entails_trans (pure_sep_intro rfl) (or_intro_left _ _))
        (wp_val Set.univ noneV Post)

end Papers.arxiv_2212_14126
